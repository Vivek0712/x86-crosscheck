import Covered

/-!
# There are states

The hypotheses of `Covers` can be met: every Rattle state has a related Kraken state (`krakenOf`), and `example64` is a
state of a 64-bit user process. So `Covers` is not true for want of states. The refutations use these states too.

The system registers of `example64` are those of `harness/RattleSide.lean`, which has them from `x86-user/lean/X86User/Exec`
of the Rattle x86 model, Copyright 2026 Anthropic PBC, Apache-2.0.
-/

namespace XForms
open X86 (Bits Regs)
open Kraken.X64 (MachineData MachineState Reg64)

/-- A Kraken state for a Rattle state. Memory and vector registers, of which nothing is asked, are empty and zero. -/
def krakenOf (r : Regs) : MachineState :=
  let g := fun a => UInt64.ofBitVec (r.gpr.get (gprOf a))
  { data :=
      { regs :=
          { rax := g .rax, rbx := g .rbx, rcx := g .rcx, rdx := g .rdx, rsi := g .rsi, rdi := g .rdi, rsp := g .rsp
            rbp := g .rbp, r8 := g .r8, r9 := g .r9, r10 := g .r10, r11 := g .r11, r12 := g .r12, r13 := g .r13
            r14 := g .r14, r15 := g .r15 }
        zmms := {}
        status := ⟨r.flags.cf, r.flags.pf, r.flags.af, r.flags.zf, r.flags.sf, r.flags.of⟩
        df := r.flags.df
        dmem := ∅ }
    pc := Int64.ofUInt64 (UInt64.ofBitVec r.rip) }

theorem krakenOf_related (r : Regs) : Related (krakenOf r) r :=
  ⟨fun g => by cases g <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def exampleSystem : X86.SystemRegs :=
  { ldtr := .empty (.null X86.ring0), tr := ⟨.empty (.null X86.ring0), .b32⟩
    gdtr := ⟨0xFFFFFE0000001000#64, 0x37#16⟩
    idtr := ⟨0xFFFFFE0000000000#64, 0xFFF#16⟩, cpl := X86.ring3
    cr0 := .ofBits 0x80050033#64, cr2 := 0#64
    cr3 := ⟨0#12, .ofNat 40 1, false, false⟩
    cr4 := .ofBits 0x40620#64
    cr8 := 0#4
    xcr0 :=
      { x87 := true, sse := true, avx := true, bndregs := false, bndcsr := false, opmask := false
        zmmHi256 := false, hi16Zmm := false, pkru := false, tilecfg := false, tiledata := false
        apx := false }
    xss := 0#64, xfd := 0#64, xfdErr := 0#64
    efer := .known 0xD01#64, debug := .initial
    star := .ofBits 0#64, lstar := .allOnes 64, cstar := 0#64, fmask := 0#64, kernelGsBase := 0#64
    sysenter := ⟨.null X86.ring0, 0#64, 0#64, 0#16⟩, tscAux := 0#32, tscAdjust := 0#64, pat := 6#64
    pkrs := 0#32, pasid := 0#64, userMsrCtl := 0#64
    cet := .initial, fred := .initial, uintr := .initial, virt := .initial }

/-- A 64-bit user process at address 0x401000 with the registers `gpr` and the flags `flags`. -/
def example64 (gpr : X86.Gpr → Bits 64) (flags : X86.Flags) : Regs :=
  { user :=
      { gpr := .ofFn gpr, rip := 0x401000#64, flags := flags, systemFlags := .ofBits 0x200#64
        cs := .flatCode64 (.ofBits 0x33#16) X86.ring3
        ss := .flatData (.ofBits 0x2B#16) X86.ring3
        es := .null X86.ring0, ds := .null X86.ring0
        fs := .null X86.ring0, gs := .null X86.ring0
        vec := .const 0#512, mask := .const 0#64
        x87 := .initial, mxcsr := .initial, tiles := .initial, pkru := 0#32, ssp := 0#64 }
    system := exampleSystem
    hidden := .initial }

theorem example64_mode (gpr : X86.Gpr → Bits 64) (flags : X86.Flags) : Mode (example64 gpr flags) := ⟨rfl, rfl⟩

def noFlags : X86.Flags := { cf := false, pf := false, af := false, zf := false, sf := false, of := false, df := false }

/-! ## To show that a statement `Covers` is false

It is enough to find one state and a narrower profile under which every end of Rattle is one that Kraken does not allow. -/

theorem rallows_mono {p' p : X86.Profile} (h : ∀ d b, (p' d).admits b = true → (p d).admits b = true) {α : Type}
    {t : X86.Prog α} {o : REnd α} (ho : RAllows p' t o) : RAllows p t o := by
  induction ho with
  | ret a => exact .ret a
  | exit x => exact .exit x
  | ask a ha _ ih =>
    rename_i q _ _ _
    refine .ask a ?_ ih
    cases q <;> first | exact h _ _ ha | exact ha

/-- One end of Rattle from the state `r`, allowed by the profile `p`, that Kraken does not allow. -/
def Differs (p : X86.Profile) (c : X86.CpuModel) (d : Doppio.Bytes.Decoded) (i : X86.Instr) (len : Nat) (s : MachineData)
    (pc : Int64) (r : Regs) : Prop :=
  ∃ o, RAllows p (rattle c i len r) o ∧
    ∀ o', KAllows (kraken d s pc (pc + Int64.ofNat len)) o' → ¬ SameEnd s r o o'

theorem differs_of_wp {p p' : X86.Profile} (hp : ∀ d b, (p' d).admits b = true → (p d).admits b = true)
    {c : X86.CpuModel} {d : Doppio.Bytes.Decoded} {i : X86.Instr} {len : Nat} {s : MachineData} {pc : Int64} {r : Regs}
    (mode : Mode r) (Q : REnd Regs → Prop)
    (h : Wp p' ⟨c, r⟩ i.dispatch (fetched r len) fun o => Q (match o with | .ret x => .ret x.2 | .exit x => .exit x))
    (hQ : ∀ o, Q o → ∀ o', KAllows (kraken d s pc (pc + Int64.ofNat len)) o' → ¬ SameEnd s r o o') :
    Differs p c d i len s pc r := by
  obtain ⟨⟨o, ho⟩, hall⟩ := ends_iff (rattle_ends mode h)
  exact ⟨o, rallows_mono hp ho, hQ o (hall o ho)⟩

theorem not_covers {p : X86.Profile} {c : X86.CpuModel} {d : Doppio.Bytes.Decoded} {i : X86.Instr} {len : Nat}
    {s : MachineData} {pc : Int64} {r : Regs} (rel : Related ⟨s, pc⟩ r) (mode : Mode r) (inside : Inside p i len r)
    (h : Differs p c d i len s pc r) : ¬ Covers p c d i len := by
  intro hc
  obtain ⟨o, ho, hno⟩ := h
  obtain ⟨o', hk, same⟩ := (hc s pc r rel mode inside).2 o ho
  exact hno o' hk same

end XForms
