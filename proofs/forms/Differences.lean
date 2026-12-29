import States

/-!
# Where the models differ, and two false statements

`Covers` leaves out two kinds of states (`Inside`). Here is why: in both, Rattle allows an end that Kraken does not, for
every such state and not only for one. Then two statements that look like the theorems but are false, with their
refutations. They show that the statement can fail, and that flags count in it.
-/

set_option linter.unusedSimpArgs false

namespace XForms
open X86 (Bits Regs Sem)
open X86.Insn
open Kraken.X64 (Width Reg64 Reg64s MachineData StatusFlags)

open Classical in
/-- The profile `p` with the answer to one choice fixed to yes. -/
noncomputable def shown (p : X86.Profile) (d₀ : X86.Choice) : X86.Profile := fun d => if d = d₀ then .always else p d

theorem shown_le {p : X86.Profile} {d₀ : X86.Choice} (h : (p d₀).admits true = true) (d : X86.Choice) (b : Bool)
    (hb : (shown p d₀ d).admits b = true) : (p d).admits b = true := by
  unfold shown at hb
  split at hb
  · rename_i hd; subst hd
    cases b
    · exact absurd hb (by decide)
    · exact h
  · exact hb

/-! ## BSR of a 32-bit zero -/

theorem zext32_high (x : BitVec 32) : (x.setWidth 64) >>> 32 = 0#64 := by
  have := x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  show _ = 0
  omega

theorem high_after_write (k : Reg64s) (a : Reg64) (v : BitVec 32) :
    (k.set (w := .W32) (.low a .W32) v).get64 a >>> 32 = 0#64 := by
  rw [set_low, get64_set64, ite_eq_left rfl]
  exact zext32_high v

theorem kraken_bsr_zero (a b : Reg64) (s : MachineData) (pc next : Int64) (h : s.regs.get (.low b .W32) = 0) (o : KEnd)
    (ho : KAllows (kraken (.instr (.regular .W64 .W32 (.bsr (.low a _) (.reg (.low b _))))) s pc next) o) :
    ∃ m, o = .next m ∧ m.data.regs = s.regs := by
  unfold kraken at ho
  simp only [Kraken.X64.Instr.interp, Kraken.X64.Operation.interp, Kraken.X64.RegOrMem.interp] at ho
  rw [h] at ho
  obtain ⟨st, ho⟩ := ho
  exact ⟨_, ho, rfl⟩

/-- **Difference 1.** `bsrl %eb, %ea` with a zero source, on a processor that may clear the upper half (Intel's manual
says so, SDM 2A BSF note 1): from every state in which the upper half of the destination is not zero, Rattle allows an
end that Kraken does not. Rattle clears bits 32 to 63 of the destination there; Kraken always keeps them. -/
theorem bsrl_zero_differs {p : X86.Profile} (hp : (p .zeroScanClearsUpperHalf).admits true = true) (c : X86.CpuModel)
    (len : Nat) (a b : Reg64) {s : MachineData} {pc : Int64} {r : Regs} (rel : Related ⟨s, pc⟩ r) (mode : Mode r)
    (zero : s.regs.get (.low b .W32) = 0) (upper : (r.gpr.get (gprOf a)) >>> 32 ≠ 0#64) :
    Differs p c (.instr (.regular .W64 .W32 (.bsr (.low a _) (.reg (.low b _)))))
      (.bitOps (.scan .high .b32 (gprOf a) (.reg (.low (gprOf b))))) len s pc r := by
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  refine differs_of_wp (shown_le hp) mode
    (fun o => ∃ t : Regs, o = .ret t ∧ t.gpr.get (gprOf a) >>> 32 = 0#64) ?_ ?_
  · rw [run_bitOps]
    unfold BitOps.run
    dsimp only [RegMem.read]
    rw [wp_bind]
    refine (wp_readGpr (k := s.regs) hg .b32 b).2 ?_
    rw [next_ret, wp_bind]
    unfold writeIndex
    rw [wp_bind, wp_readGpr (k := s.regs) hg .b32 a, next_ret]
    have hz : ((upz (z := .b32) (s.regs.get (.low b (wOf .b32)))).toNat == 0) = true := by
      rw [show s.regs.get (.low b (wOf .b32)) = 0 from zero]; rfl
    rw [hz]
    simp only [ite_true]
    change Wp (shown p _) _ (do Sem.when (← Sem.shows .zeroScanClearsUpperHalf) _) _ _
    rw [wp_bind]
    refine wp_shows _ fun x hx => ?_
    rw [next_ret]
    have : x = true := by
      cases x
      · simp [shown] at hx; exact absurd hx (by decide)
      · rfl
    subst this
    simp only [Sem.when, ite_true]
    refine wp_writeGpr (k := s.regs) hg .b32 a _ fun g hg' _ => ?_
    rw [next_ret]
    refine wp_scanFlags _ _ _ fun f _ _ => ?_
    refine ⟨_, rfl, ?_⟩
    show g.get (gprOf a) >>> 32 = 0#64
    rw [← hg' a]
    exact high_after_write s.regs a (s.regs.get (.low a .W32))
  · rintro o ⟨t, rfl, ht⟩ o' hk same
    obtain ⟨m, rfl, hm⟩ := kraken_bsr_zero a b s pc _ zero o' hk
    refine upper ?_
    rw [← ht, ← same.1.regs a, hm]
    exact congrArg (fun x : BitVec 64 => x >>> 32) (rel.regs a).symm

/-- Intel's manual admits it and AMD's does not. -/
theorem intel_may_clear : (X86.Vendor.intel.profile .zeroScanClearsUpperHalf).admits true = true := by decide
theorem amd_never_clears : (X86.Vendor.amd.profile .zeroScanClearsUpperHalf).admits true = false := by decide

/-- So under AMD's manual profile the theorem has no exception for BSR: `Inside` asks only about the target of a jump. -/
theorem amd_inside {i : X86.Instr} {len : Nat} {r : Regs}
    (h : ∀ a, jumpTarget i len r = some a → X86.Segmentation.canonical r a = true) :
    Inside X86.Vendor.amd.profile i len r :=
  { jump := h
    scan := by intro a b _ hp; exact absurd hp (by decide) }

/-- The smallest state: `bsr eax, ebx` (0f bd c3) with `rbx = 0` and `rax = 0xffffffffffffffff`. -/
def bsrState : Regs := example64 (fun g => if g = .rax then .allOnes 64 else 0#64) noFlags

theorem bsrl_not_covered (c : X86.CpuModel) :
    Differs X86.Vendor.intel.profile c (.instr (.regular .W64 .W32 (.bsr (.low .rax _) (.reg (.low .rbx _)))))
      (.bitOps (.scan .high .b32 .rax (.reg (.low .rbx)))) 3 (krakenOf bsrState).data (krakenOf bsrState).pc bsrState :=
  bsrl_zero_differs intel_may_clear c 3 .rax .rbx (krakenOf_related _) (example64_mode _ _) (by decide +kernel)
    (by decide +kernel)

/-! ## A jump to an address that is not canonical -/

theorem wp_jump_fault {p : X86.Profile} {e : Sem.Env} {r : Regs} (long : r.in64BitMode = true) (a : BitVec 64)
    (hc : X86.Segmentation.canonical r a = false) :
    Wp p e (Sem.jump a) r fun o => ∃ x, o = .exit x := by
  have hm : r.mode = .long64 := by
    simpa only [Regs.in64BitMode, X86.Mode.is64Bit, beq_iff_eq] using long
  have hs : X86.Segmentation.start r .cs a = a := by
    have h64 : r.addressWidth = .b64 := by simp only [X86.Regs.addressWidth, long]; rfl
    have hw : ∀ z : X86.Size32Up, z = .b64 → z.wrap a = a := by
      rintro _ rfl; simp [X86.Size32Up.wrap, X86.Bits.zext, X86.Size32Up.size, X86.Size.bits]
    simp only [X86.Segmentation.start, long, X86.Segmentation.longModeBase]
    simpa using hw _ h64
  have hl : X86.Segmentation.linear r .cs a 1 .execute = X86.Segmentation.refuse .cs := by
    simp only [X86.Segmentation.linear, hm, X86.Segmentation.flat, hs, X86.Segmentation.checked,
      X86.Segmentation.canonicalRange, hc]
    rfl
  unfold Sem.jump
  rw [wp_bind]
  unfold Sem.checkTarget Sem.void
  rw [wp_bind]
  unfold Sem.linearAddress
  rw [wp_bind, wp_regs, next_ret, wp_bind]
  change Ends p (X86.Prog.bind (X86.Segmentation.linear r .cs a 1 .execute) _) _
  rw [hl]
  exact ⟨_, rfl⟩

/-- **Difference 2.** A near jump to an address that is not canonical: from every such state Rattle allows a fault at
the jump and Kraken does not. Kraken, as Doppio uses it, goes on to that address. -/
theorem jmp_noncanonical_differs (p : X86.Profile) (c : X86.CpuModel) (len : Nat) (d : Int64) {s : MachineData} {pc : Int64}
    {r : Regs} (mode : Mode r)
    (h : X86.Segmentation.canonical r (r.rip + BitVec.ofNat 64 len + d.toBitVec) = false) :
    Differs p c (.instr (.regular .W64 .W64 (.jmp (.rel (.int64 d))))) (.branch (.jmp .b64 d.toBitVec)) len s pc r := by
  refine differs_of_wp (p' := p) (fun _ _ h => h) mode (fun o => ∃ x, o = .exit x) ?_ ?_
  · rw [run_branch]
    unfold Branch.run
    dsimp only
    rw [wp_bind]
    change Wp p _ (relativeTarget X86.Size16Up.b64.size d.toBitVec) (fetched r len) _
    rw [wp_relative, next_ret]
    unfold jumpTo
    rw [zext_twice]
    refine wp_mono (fun o => ?_) (wp_jump_fault (r := fetched r len) mode.long _ h)
    rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro o ⟨x, rfl⟩ o' hk same
    unfold kraken at hk
    simp only [Kraken.X64.Instr.interp, Kraken.X64.Operation.interp, Kraken.X64.RelRegOrMem.interp, KAllows] at hk
    subst hk
    cases x with
    | raise e => cases e <;> exact same
    | _ => exact same

/-- Arithmetic is neither a jump nor BSR, so `Inside` asks nothing. -/
theorem no_inside {p : X86.Profile} {i : Arithmetic} {len : Nat} {r : Regs} : Inside p (.arithmetic i) len r :=
  { jump := by intro a h; cases h
    scan := by intro a b h; cases h }

/-! ## Two false statements, refuted

They have the form of the theorems, but each pairs two instructions that are not the same. -/

/-- False statement 1: "Kraken's `inc` covers Rattle's `add` of 1". The registers and all flags but CF agree. -/
def IncIsAddOne : Prop := ∀ (p : X86.Profile) (c : X86.CpuModel) (len : Nat) (a : Reg64),
  Covers p c (.instr (.regular .W64 .W64 (.inc (.reg (.low a _)))))
    (.arithmetic (.alu .add .b64 (.inPlace (.reg (.low (gprOf a)) (.imm 1#64))) .set)) len

theorem inc_is_not_add_one : ¬ IncIsAddOne := by
  intro h
  let r := example64 (fun _ => .allOnes 64) noFlags
  let c : X86.CpuModel := ⟨.intel, fun _ _ => ⟨0, 0, 0, 0⟩, fun _ n _ => 0#n, fun _ => true, fun _ => false, .absent⟩
  have rel : Related (krakenOf r) r := krakenOf_related r
  refine not_covers (len := 3) (r := r) rel (example64_mode _ _) no_inside ?_
    (h X86.Vendor.intel.profile c 3 .rax)
  refine differs_of_wp (p' := X86.Vendor.intel.profile) (fun _ _ h => h) (example64_mode _ _)
    (fun o => ∃ t : Regs, o = .ret t ∧ t.flags.cf = true) ?_ ?_
  · exact ⟨_, rfl, by decide +kernel⟩
  · rintro o ⟨t, rfl, ht⟩ o' hk same
    unfold kraken at hk
    simp only [Kraken.X64.Instr.interp, Kraken.X64.Operation.interp] at hk
    cases hk
    have := same.1.cf
    rw [ht] at this
    exact absurd this (by decide +kernel)

/-- False statement 2: "Kraken's `sub` of 0 covers Rattle's `and` with itself". Registers, CF, OF, ZF, SF and PF agree.
AF does not: `and` leaves it undefined, so that Rattle allows both values, and `sub` of 0 clears it. -/
def SubZeroIsAndSelf : Prop := ∀ (p : X86.Profile) (c : X86.CpuModel) (len : Nat) (a : Reg64),
  Covers p c (.instr (.regular .W64 .W64 (.sub (.reg (.low a _)) (.imm (.int64 0)))))
    (.arithmetic (.alu .and .b64 (.inPlace (.reg (.low (gprOf a)) (.reg (.low (gprOf a))))) .set)) len

/-- A path that Rattle may take, found by giving its answers. -/
theorem sub_zero_is_not_and_self : ¬ SubZeroIsAndSelf := by
  intro h
  let r := example64 (fun _ => 0#64) noFlags
  let c : X86.CpuModel := ⟨.intel, fun _ _ => ⟨0, 0, 0, 0⟩, fun _ n _ => 0#n, fun _ => true, fun _ => false, .absent⟩
  have rel : Related (krakenOf r) r := krakenOf_related r
  refine not_covers (len := 3) (r := r) rel (example64_mode _ _) no_inside ?_
    (h X86.Vendor.intel.profile c 3 .rax)
  -- The choice "AF is free" is answered yes, and AF is then set.
  refine ⟨.ret _, .ask (q := .choice (.free .logic)) true (show X86.Policy.admits _ _ = true by decide) (.ask (q := .any 1) 1 (Nat.le_refl 1) (.ret _)), ?_⟩
  intro o' hk same
  unfold kraken at hk
  simp only [Kraken.X64.Instr.interp, Kraken.X64.Operation.interp] at hk
  cases hk
  exact absurd same.1.af (by decide +kernel)

end XForms
