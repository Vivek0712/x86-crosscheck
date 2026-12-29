import Arith
import Moves
import Shifts
import MulDiv

/-!
# The main theorem

`conv` says which Rattle instruction is the same instruction as a decoded instruction of Kraken. It is defined for every
operation of the register-only forms, at every width that both models have, for all registers and all immediates.
The theorem is that Kraken covers Rattle for all of them.
-/

set_option linter.unusedSimpArgs false

namespace XForms
open X86.Insn
open Kraken.X64 (Width Reg64 Operation)
open Doppio.Bytes (Decoded)

def zOf : Width → Option X86.Size16Up
  | .W8 => none | .W16 => some .b16 | .W32 => some .b32 | .W64 => some .b64

/-- The source of MOVZX or MOVSX. -/
def narrow : {w : Width} → Kraken.X64.Reg w → Option ((y : X86.Size32Down) × RegMem y.size)
  | .W8, b => some ⟨.b8, .reg (regOf b)⟩
  | .W16, b => some ⟨.b16, .reg (regOf b)⟩
  | .W32, b => some ⟨.b32, .reg (regOf b)⟩
  | .W64, _ => none

/-- The Rattle instruction for an operation on registers and immediates, or on an address that is not accessed. -/
def convOp {w : Width} : Operation w → Option X86.Instr
  | .mov (.reg d) o => (srcOf o).map fun x => .move (.mov (sizeOf w) (.reg (regOf d) x))
  | .movzx (.reg (.low a _)) (.reg b) =>
    (zOf w).bind fun z => (narrow b).map fun s => .move (.extend .unsigned z (gprOf a) s.1 s.2)
  | .movsx (.reg (.low a _)) (.reg b) =>
    (zOf w).bind fun z => (narrow b).map fun s => .move (.extend .signed z (gprOf a) s.1 s.2)
  | .lea (.low d _) a => (zOf w).bind fun z => (addrOf a).map fun x => .move (.lea z (gprOf d) x)
  | .cmovcc cc (.low a _) (.reg (.low b _)) =>
    (zOf w).map fun z => .move (.cmovcc (condOf cc) z (.inPlace (gprOf a)) (.reg (.low (gprOf b))))
  | .bswap r => match w, r with
    | .W32, .low a _ => some (.move (.bswap .b32 (gprOf a)))
    | .W64, .low a _ => some (.move (.bswap .b64 (gprOf a)))
    | _, _ => none
  | .add (.reg d) o => (srcOf o).map fun x => .arithmetic (.alu .add (sizeOf w) (.inPlace (.reg (regOf d) x)) .set)
  | .sub (.reg d) o => (srcOf o).map fun x => .arithmetic (.alu .sub (sizeOf w) (.inPlace (.reg (regOf d) x)) .set)
  | .and (.reg d) o => (srcOf o).map fun x => .arithmetic (.alu .and (sizeOf w) (.inPlace (.reg (regOf d) x)) .set)
  | .or (.reg d) o => (srcOf o).map fun x => .arithmetic (.alu .or (sizeOf w) (.inPlace (.reg (regOf d) x)) .set)
  | .xor (.reg d) o => (srcOf o).map fun x => .arithmetic (.alu .xor (sizeOf w) (.inPlace (.reg (regOf d) x)) .set)
  | .adc (.reg d) o => (srcOf o).map fun x => .arithmetic (.withCarry .adc (sizeOf w) (.inPlace (.reg (regOf d) x)))
  | .sbb (.reg d) o => (srcOf o).map fun x => .arithmetic (.withCarry .sbb (sizeOf w) (.inPlace (.reg (regOf d) x)))
  | .cmp (.reg d) o => (srcOf o).map fun x => .arithmetic (.cmp (sizeOf w) (.reg (regOf d) x))
  | .test (.reg d) o => (riOf o).map fun x => .arithmetic (.test (sizeOf w) (.reg (regOf d)) x)
  | .inc (.reg d) => some (.arithmetic (.unary .inc (sizeOf w) (.inPlace (.reg (regOf d))) .set))
  | .dec (.reg d) => some (.arithmetic (.unary .dec (sizeOf w) (.inPlace (.reg (regOf d))) .set))
  | .neg (.reg d) => some (.arithmetic (.unary .neg (sizeOf w) (.inPlace (.reg (regOf d))) .set))
  | .not (.reg d) => some (.arithmetic (.not (sizeOf w) (.inPlace (.reg (regOf d)))))
  | .mul (.reg (.low a _)) => (zOf w).map fun z => .arithmetic (.mul .unsigned z.size (.reg (.low (gprOf a))) .set)
  | .div (.reg (.low a _)) => (zOf w).map fun z => .arithmetic (.div .unsigned z.size (.reg (.low (gprOf a))) .set)
  | .imul none (.reg (.low a _)) (.regOrMem (.reg (.low b _))) =>
    (zOf w).map fun z => .arithmetic (.imul z (.inPlace (gprOf a)) (.reg (.low (gprOf b))) .set)
  | .imul (some (.reg (.low a _))) (.reg (.low b _)) (.imm (.int64 i)) =>
    (zOf w).map fun z => .arithmetic (.imulImm z (gprOf a) (.reg (.low (gprOf b))) (i.toBitVec.setWidth _) .set)
  | .shl (.reg d) o => (countOf o).map fun x => .shift (.shift .shl (sizeOf w) (.inPlace (.reg (regOf d))) x .set)
  | .shr (.reg d) o => (countOf o).map fun x => .shift (.shift .shr (sizeOf w) (.inPlace (.reg (regOf d))) x .set)
  | .sar (.reg d) o => (countOf o).map fun x => .shift (.shift .sar (sizeOf w) (.inPlace (.reg (regOf d))) x .set)
  | .bsr (.low a _) (.reg (.low b _)) =>
    (zOf w).map fun z => .bitOps (.scan .high z (gprOf a) (.reg (.low (gprOf b))))
  | .setcc cc (.reg d) => match w, d with
    | .W8, d => some (.bitOps (.setcc (condOf cc) (.reg (regOf d))))
    | _, _ => none
  | .xchg (.reg a) b => some (.exchange (.xchg (sizeOf w) (.reg (regOf a)) (regOf b)))
  | .jmp (.rel (.int64 d)) => some (.branch (.jmp .b64 d.toBitVec))
  | .prefetch .t0 a => (addrOf a).map fun x => .cache (.prefetch .t0 x)
  | _ => none

def conv : Decoded → Option X86.Instr
  | .instr (.regular .W64 _ op) => convOp op
  | .jcc cc d => some (.branch (.jcc (condOf cc) .b64 d.toBitVec))
  | _ => none

theorem zOf_eq {w : Width} {z : X86.Size16Up} (h : zOf w = some z) : w = wOf z := by cases w <;> cases h <;> rfl

theorem narrow_covers (p : X86.Profile) (c : X86.CpuModel) (len : Nat) {z : X86.Size16Up} {w : Width} (a : Reg64)
    (b : Kraken.X64.Reg w) {x : (y : X86.Size32Down) × RegMem y.size} (h : narrow b = some x) {sign : Sign}
    {op : Operation (wOf z)}
    (hop : (sign = .unsigned ∧ op = .movzx (.reg (.low a _)) (.reg b)) ∨
      (sign = .signed ∧ op = .movsx (.reg (.low a _)) (.reg b))) :
    Covers p c (.instr (.regular .W64 (wOf z) op)) (.move (.extend sign z (gprOf a) x.1 x.2)) len := by
  cases w
  · cases h; exact cover_extend p c len (y := .b8) a b hop
  · cases h; exact cover_extend p c len (y := .b16) a b hop
  · cases h; exact cover_extend p c len (y := .b32) a b hop
  · cases h

theorem convOp_covers (p : X86.Profile) (c : X86.CpuModel) (len : Nat) {w : Width} (op : Operation w) {i : X86.Instr}
    (h : convOp op = some i) : Covers p c (.instr (.regular .W64 w op)) i len := by
  unfold convOp at h
  split at h
  all_goals
    try simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at h
  · obtain ⟨x, hx, rfl⟩ := h; exact cover_mov p c len _ hx
  · obtain ⟨z, hz, x, hx, rfl⟩ := h; obtain rfl := zOf_eq hz; exact narrow_covers p c len _ _ hx (.inl ⟨rfl, rfl⟩)
  · obtain ⟨z, hz, x, hx, rfl⟩ := h; obtain rfl := zOf_eq hz; exact narrow_covers p c len _ _ hx (.inr ⟨rfl, rfl⟩)
  · obtain ⟨z, hz, x, hx, rfl⟩ := h; obtain rfl := zOf_eq hz; exact cover_lea p c len _ hx
  · obtain ⟨z, hz, rfl⟩ := h; obtain rfl := zOf_eq hz; exact cover_cmovcc p c len _ _ _
  · split at h
    · cases h; exact cover_bswap32 p c len _
    · cases h; exact cover_bswap64 p c len _
    · cases h
  · obtain ⟨x, hx, rfl⟩ := h; exact cover_add p c len _ hx
  · obtain ⟨x, hx, rfl⟩ := h; exact cover_sub p c len _ hx
  · obtain ⟨x, hx, rfl⟩ := h; exact cover_logic p c len _ hx (.inl ⟨rfl, rfl⟩)
  · obtain ⟨x, hx, rfl⟩ := h; exact cover_logic p c len _ hx (.inr (.inl ⟨rfl, rfl⟩))
  · obtain ⟨x, hx, rfl⟩ := h; exact cover_logic p c len _ hx (.inr (.inr ⟨rfl, rfl⟩))
  · obtain ⟨x, hx, rfl⟩ := h; exact cover_adc p c len _ hx
  · obtain ⟨x, hx, rfl⟩ := h; exact cover_sbb p c len _ hx
  · obtain ⟨x, hx, rfl⟩ := h; exact cover_cmp p c len _ hx
  · obtain ⟨x, hx, rfl⟩ := h; exact cover_test p c len _ hx
  · subst h; exact cover_unary p c len _ (.inl ⟨rfl, rfl⟩)
  · subst h; exact cover_unary p c len _ (.inr (.inl ⟨rfl, rfl⟩))
  · subst h; exact cover_unary p c len _ (.inr (.inr ⟨rfl, rfl⟩))
  · subst h; exact cover_not p c len _
  · obtain ⟨z, hz, rfl⟩ := h; obtain rfl := zOf_eq hz; exact cover_mul p c len _
  · obtain ⟨z, hz, rfl⟩ := h; obtain rfl := zOf_eq hz; exact cover_div p c len _
  · obtain ⟨z, hz, rfl⟩ := h; obtain rfl := zOf_eq hz; exact cover_imul2 p c len _ _
  · obtain ⟨z, hz, rfl⟩ := h; obtain rfl := zOf_eq hz; exact cover_imul3 p c len _ _ _
  · obtain ⟨x, hx, rfl⟩ := h; exact cover_shift p c len _ hx (.inl ⟨rfl, rfl⟩)
  · obtain ⟨x, hx, rfl⟩ := h; exact cover_shift p c len _ hx (.inr (.inl ⟨rfl, rfl⟩))
  · obtain ⟨x, hx, rfl⟩ := h; exact cover_shift p c len _ hx (.inr (.inr ⟨rfl, rfl⟩))
  · obtain ⟨z, hz, rfl⟩ := h; obtain rfl := zOf_eq hz; exact cover_bsr p c len _ _
  · split at h
    · cases h; exact cover_setcc p c len _ _
    · cases h
  · subst h; exact cover_xchg p c len _ _
  · subst h; exact cover_jmp p c len _
  · obtain ⟨x, hx, rfl⟩ := h; exact cover_prefetch p c len

/-- **Main theorem.** For every instruction in the domain of `conv`, every processor model and every profile: Kraken
covers Rattle. -/
theorem kraken_covers_rattle (p : X86.Profile) (c : X86.CpuModel) (len : Nat) {d : Decoded} {i : X86.Instr}
    (h : conv d = some i) : Covers p c d i len := by
  unfold conv at h
  split at h
  · exact convOp_covers p c len _ h
  · cases h; exact cover_jcc p c len _ _
  · cases h

/-- The main theorem for the profile of either vendor's manual. -/
theorem kraken_covers_both_manuals (v : X86.Vendor) (c : X86.CpuModel) (len : Nat) {d : Decoded} {i : X86.Instr}
    (h : conv d = some i) : Covers v.profile c d i len := kraken_covers_rattle v.profile c len h

end XForms
