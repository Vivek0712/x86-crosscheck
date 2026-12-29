import Covered

/-!
# From bytes to instructions, through both decoders

`Agrees c bs`: Doppio's decoder reads all of `bs` as one instruction `d`, Rattle's decoder on the processor `c` reads all
of `bs` as one instruction `i`, and `conv d = some i`. With the main theorem this gives `Covers` for the bytes.
-/

namespace XForms
open Lean Elab Tactic Meta in
/-- Close `a = b` by reflexivity, checked by the kernel alone. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, l, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl l)

open X86 (Byte)
open Kraken.X64 (Reg64 Width)

/-- 64-bit code on the processor `c`, without APX, where only FS and GS prefixes count. -/
def dialect (c : X86.CpuModel) : X86.Decode.Dialect := ⟨c, .long64, false, false⟩

/-- What Doppio's decoder reads from all of `bs`, as an instruction of Rattle. -/
def viaDoppio (bs : List Byte) : Option X86.Instr :=
  (Doppio.Bytes.decode (bs.map BitVec.toNat)).bind fun (d, n) => if n = bs.length then conv d else none

def Agrees (c : X86.CpuModel) (bs : List Byte) : Prop :=
  ∃ d i, Doppio.Bytes.decode (bs.map BitVec.toNat) = some (d, bs.length) ∧ X86.decodeBytes (dialect c) bs = some i ∧
    conv d = some i

theorem agree_of {c : X86.CpuModel} {bs : List Byte} {i : X86.Instr} (h : viaDoppio bs = some i)
    (h' : X86.decodeBytes (dialect c) bs = some i) : Agrees c bs := by
  unfold viaDoppio at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨d, n⟩, h1, h2⟩ := h
  split at h2
  · rename_i hn; subst hn; exact ⟨d, i, h1, h', h2⟩
  · cases h2

theorem agree_same {c : X86.CpuModel} {bs : List Byte} (h : (viaDoppio bs).isSome = true)
    (h' : X86.decodeBytes (dialect c) bs = viaDoppio bs) : Agrees c bs := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 h
  exact agree_of hi (h'.trans hi)

/-! ## Encodings with registers only -/

def num (a : Reg64) : Nat := (gprOf a).number

/-- The REX byte if one is needed. -/
def rex (w : Width) (r b : Nat) : List Byte :=
  if w = .W64 ∨ 8 ≤ r ∨ 8 ≤ b then [BitVec.ofNat 8 (0x40 + (if w = .W64 then 8 else 0) + r / 8 * 4 + b / 8)] else []

def pre (w : Width) : List Byte := if w = .W16 then [0x66] else []

/-- ModRM with two registers. -/
def modrm (r b : Nat) : Byte := BitVec.ofNat 8 (0xC0 + r % 8 * 8 + b % 8)

/-- An instruction of the width `w` with the opcode `op`, the register field `r` and the register operand `b`. -/
def rr (w : Width) (op : List Byte) (r b : Nat) : List Byte := pre w ++ rex w r b ++ op ++ [modrm r b]

/-! ## Encodings with an immediate

The immediate stays symbolic: both decoders are run on bytes that are variables. What they make of these bytes looks
different (Doppio adds up numbers, Rattle concatenates bits), and the lemmas below say that it is the same value. -/

/-- The number in the bytes, lowest first. -/
def value (bs : List Byte) : Nat := bs.foldr (fun x v => x.toNat + 2 ^ 8 * v) 0

/-- Doppio's reading of an immediate of `n` bytes, at the width `w`. -/
def immD (n : Nat) (w : Width) (bs : List Byte) : X86.Bits (sizeOf w).bits :=
  immOf w (Int64.ofNat (Doppio.Bytes.signed n w.bits (value bs)))

/-- Rattle's reading of a signed immediate, and of an unsigned one. -/
def immS (n : Nat) (w : Width) (bs : List Byte) : X86.Bits (sizeOf w).bits :=
  X86.Bits.zext _ (X86.Bits.sext 64 (X86.Bits.ofBytes (8 * n) bs))

def immU (w : Width) (bs : List Byte) : X86.Bits (sizeOf w).bits := X86.Bits.zext _ (X86.Bits.ofBytes 64 bs)

theorem value_lt (bs : List Byte) : value bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => decide
  | cons b rest ih =>
    have : BitVec.toNat b < 2 ^ 8 := b.isLt
    have h : 2 ^ (8 * (b :: rest).length) = 2 ^ 8 * 2 ^ (8 * rest.length) := by
      rw [← Nat.pow_add]; congr 1; simp only [List.length_cons]; omega
    show BitVec.toNat b + 2 ^ 8 * value rest < _
    rw [h]; omega

theorem signed_same (n : Nat) (w : Width) (V : Nat) (hV : V < 2 ^ (8 * n)) (hn : n = 1 ∨ n = 2 ∨ n = 4)
    (hw : 8 * n ≤ w.bits) :
    (BitVec.ofNat 64 (Doppio.Bytes.signed n w.bits V)).setWidth w.bits =
      ((BitVec.ofNat (8 * n) V).signExtend 64).setWidth w.bits := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  unfold Doppio.Bytes.signed
  rcases hn with rfl | rfl | rfl <;> cases w <;> simp only [Width.bits] at hw ⊢ <;>
    first | (exact absurd hw (by decide)) | (split <;> simp only [decide_eq_true_eq] <;> split <;> omega)

theorem immD_immS (n : Nat) (w : Width) (bs : List Byte) (hl : bs.length = n) (hn : n = 1 ∨ n = 2 ∨ n = 4)
    (hw : 8 * n ≤ w.bits) : immD n w bs = immS n w bs := by
  have := signed_same n w (value bs) (hl ▸ value_lt bs) hn hw
  cases w <;> exact this

/-- An immediate of the full width. -/
theorem immD_immU (n : Nat) (w : Width) (bs : List Byte) (hl : bs.length = n) (hw : w.bits = 8 * n) :
    immD n w bs = immU w bs := by
  have hV := hl ▸ value_lt bs
  have : (BitVec.ofNat 64 (Doppio.Bytes.signed n w.bits (value bs))).setWidth w.bits =
      (BitVec.ofNat 64 (value bs)).setWidth w.bits := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold Doppio.Bytes.signed
    generalize value bs = V at hV ⊢
    rw [← hw] at hV ⊢
    clear hl
    cases w <;> simp only [Width.bits] at hV hw ⊢ <;> split <;> omega
  cases w <;> exact this

theorem agree_imm {c : X86.CpuModel} {bs : List Byte} {n : Nat} (T : X86.Bits n → X86.Instr) {x y : X86.Bits n}
    (h : viaDoppio bs = some (T x)) (h' : X86.decodeBytes (dialect c) bs = some (T y)) (hxy : x = y) : Agrees c bs :=
  agree_of h (hxy ▸ h')

/-- The register field `k` is part of the opcode; `b` is the operand. -/
def ext (w : Width) (op : List Byte) (k : Nat) (b : Reg64) (rest : List Byte) : List Byte :=
  pre w ++ rex w 0 (num b) ++ op ++ [modrm k (num b)] ++ rest

/-- The operation of number `k` in the opcodes `00..3F`, `80`, `81` and `83`. -/
def alu (sz : X86.Size) (k : Nat) (d : X86.Insn.Reg sz) (v : X86.Insn.RegMemImm sz) : X86.Instr :=
  match k with
  | 0 => .arithmetic (.alu .add sz (.inPlace (.reg d v)) .set)
  | 1 => .arithmetic (.alu .or sz (.inPlace (.reg d v)) .set)
  | 2 => .arithmetic (.withCarry .adc sz (.inPlace (.reg d v)))
  | 3 => .arithmetic (.withCarry .sbb sz (.inPlace (.reg d v)))
  | 4 => .arithmetic (.alu .and sz (.inPlace (.reg d v)) .set)
  | 5 => .arithmetic (.alu .sub sz (.inPlace (.reg d v)) .set)
  | 6 => .arithmetic (.alu .xor sz (.inPlace (.reg d v)) .set)
  | _ => .arithmetic (.cmp sz (.reg d v))

/-- To show something of every processor with CMOV: the vendor and that feature are known, all else is a variable. -/
theorem with_cmov {P : X86.CpuModel → Prop}
    (h : ∀ v cpuid result lacks (g : X86.Feature → Bool) vmx, P ⟨v, cpuid, result, lacks, fun f => decide (f = .cmov) || g f, vmx⟩)
    (c : X86.CpuModel) (hc : c.has .cmov = true) : P c := by
  obtain ⟨v, cpuid, result, lacks, g, vmx⟩ := c
  have : g = fun f => decide (f = .cmov) || g f := by
    funext f
    by_cases hf : f = .cmov
    · subst hf; have : g .cmov = true := hc; simp [this]
    · simp [hf]
  rw [this]
  exact h v cpuid result lacks g vmx

/-! ## From agreement of the decoders to the main theorem -/

/-- **Kraken covers Rattle on these bytes**: on every processor of the model that has CMOV (every 64-bit processor does)
and under every profile, both decoders read all of `bs` as one instruction, and Kraken covers Rattle on it. -/
def BytesCovered (bs : List Byte) : Prop :=
  ∀ (p : X86.Profile) (c : X86.CpuModel), c.has .cmov = true → ∃ d i, Doppio.Bytes.decode (bs.map BitVec.toNat) = some (d, bs.length) ∧
    X86.decodeBytes (dialect c) bs = some i ∧ Covers p c d i bs.length

theorem bytes_covered {bs : List Byte} (h : ∀ c : X86.CpuModel, c.has .cmov = true → Agrees c bs) : BytesCovered bs :=
  fun p c hc =>
  let ⟨d, i, h1, h2, h3⟩ := h c hc
  ⟨d, i, h1, h2, kraken_covers_rattle p c _ h3⟩

/-! ## Byte registers

Without a REX byte the numbers 4 to 7 are ah, ch, dh and bh; with one, they are the low bytes of rsp, rbp, rsi and rdi. -/

/-- The byte registers of an instruction without a REX byte. -/
inductive Legacy8 | al | cl | dl | bl | ah | ch | dh | bh

def Legacy8.num : Legacy8 → Nat
  | .al => 0 | .cl => 1 | .dl => 2 | .bl => 3 | .ah => 4 | .ch => 5 | .dh => 6 | .bh => 7

def Legacy8.reg : Legacy8 → X86.Insn.Reg .b8
  | .al => .low .rax | .cl => .low .rcx | .dl => .low .rdx | .bl => .low .rbx
  | .ah => .high .ah | .ch => .high .ch | .dh => .high .dh | .bh => .high .bh

/-- A REX byte without W, there even if it says nothing. -/
def rex8 (r b : Nat) : Byte := BitVec.ofNat 8 (0x40 + r / 8 * 4 + b / 8)

/-! ## Distances of jumps -/

def relD (n : Nat) (bs : List Byte) : BitVec 64 := (Int64.ofNat (Doppio.Bytes.signed n 64 (value bs))).toBitVec
def relS (n : Nat) (bs : List Byte) : BitVec 64 := X86.Bits.sext 64 (X86.Bits.ofBytes (8 * n) bs)

theorem relD_relS (n : Nat) (bs : List Byte) (hl : bs.length = n) (hn : n = 1 ∨ n = 2 ∨ n = 4) : relD n bs = relS n bs := by
  have := signed_same n .W64 (value bs) (hl ▸ value_lt bs) hn (by rcases hn with rfl | rfl | rfl <;> decide)
  simp only [Width.bits, BitVec.setWidth_eq] at this
  exact this

/-- Rattle multiplies the one-byte distance of an address by a scale, which is 1 but for EVEX. -/
def dispS (n : Nat) (bs : List Byte) : BitVec 64 := if n = 1 then relS n bs * X86.Bits.ofNat 64 1 else relS n bs

theorem relD_dispS (n : Nat) (bs : List Byte) (hl : bs.length = n) (hn : n = 1 ∨ n = 2 ∨ n = 4) : relD n bs = dispS n bs := by
  rw [relD_relS n bs hl hn, dispS]
  split
  · exact (BitVec.mul_one _).symm
  · rfl

/-! ## The proof of every form: run both decoders on the bytes, for each register -/

open Lean Elab Tactic in
/-- Split on each of the variables, one after another. -/
elab "each " xs:ident,* " then " t:tacticSeq : tactic => do
  let rec go : List (TSyntax `ident) → TacticM Unit
    | [] => evalTactic t
    | x :: rest => do
      evalTactic (← `(tactic| cases $x:ident))
      let gs ← getUnsolvedGoals
      let mut out := []
      for g in gs do
        setGoals [g]
        go rest
        out := out ++ (← getUnsolvedGoals)
      setGoals out
  go xs.getElems.toList

/-- No immediate: the decoders agree outright. -/
macro "decode_all " xs:ident,* : tactic => `(tactic| (
  refine bytes_covered (with_cmov fun v x1 x2 x3 x4 x5 => ?_)
  refine agree_same ?_ ?_
  · each $xs,* then kernel_rfl
  · cases v <;> (each $xs,* then kernel_rfl)))

/-- An immediate: they agree up to the reading of the immediate, which is the equation `h`. -/
macro "decode_imm " T:term " by " h:term " over " xs:ident,* : tactic => `(tactic| (
  refine bytes_covered (with_cmov fun v x1 x2 x3 x4 x5 => ?_)
  refine agree_imm $T ?_ ?_ $h
  · each $xs,* then kernel_rfl
  · cases v <;> (each $xs,* then kernel_rfl)))

end XForms
