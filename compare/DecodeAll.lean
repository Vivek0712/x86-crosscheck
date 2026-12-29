import RattleSide
import KrakenSide

/-!
# Doppio's decoder against Rattle's

    decode_all walk BASE FILE     every instruction of the raw code in FILE, which starts at address BASE. The walk goes
                                  on by the length that Doppio's decoder gives and stops where that decoder has no answer.
    decode_all pairs FILE         lines `BYTES` or `BYTES BYTES` in hex: the first for Doppio's decoder, the second (the
                                  same if left out) for Rattle's. Different bytes are how errors are planted.

One JSON object on a line for each instruction and vendor's dialect. Two readings are the same if

* the lengths are equal,
* `asRattle`, Doppio's reading written in Rattle's syntax, is equal to Rattle's reading (`sameInstr`), and
* the two printed texts are equal (RULES.md, section 8).

The second does not go through a printer, so a printer that hides an operand cannot hide a difference.
-/

open Lean (Json)

deriving instance DecidableEq for X86.Size32Down
namespace X86.Insn
deriving instance DecidableEq for Scale, Index, AddrOrigin, Address, HighByte, Reg, RegMem, RegImm, RegMemImm, TwoOperands,
  RmwDest, RmwOperands, Ndd, ShiftCount, Cond, Sign, AluOp, CarryOp, UnaryOp, FlagEffect, ShiftOp, PrefetchHint, Half
end X86.Insn

namespace XCheck.DecodeAll

open Kraken.X64
open Doppio.Bytes (Decoded decode)
open X86.Insn (Ndd RmwDest RmwOperands TwoOperands RegMemImm RegMem RegImm)

/-! ## Doppio's reading in Rattle's syntax -/

def gpr (r : Reg64) : X86.Gpr :=
  match r with
  | .rax => .rax | .rcx => .rcx | .rdx => .rdx | .rbx => .rbx | .rsp => .rsp | .rbp => .rbp | .rsi => .rsi | .rdi => .rdi
  | .r8 => .r8 | .r9 => .r9 | .r10 => .r10 | .r11 => .r11 | .r12 => .r12 | .r13 => .r13 | .r14 => .r14 | .r15 => .r15

@[reducible] def size : Width → X86.Size
  | .W8 => .b8 | .W16 => .b16 | .W32 => .b32 | .W64 => .b64

def size16 : (w : Width) → Option { s : X86.Size16Up // s.size = size w }
  | .W8 => none | .W16 => some ⟨.b16, rfl⟩ | .W32 => some ⟨.b32, rfl⟩ | .W64 => some ⟨.b64, rfl⟩

def reg : {w : Width} → Reg w → X86.Insn.Reg (size w)
  | _, .low r _ => .low (gpr r)
  | _, .ah => .high .ah | _, .bh => .high .bh | _, .ch => .high .ch | _, .dh => .high .dh

/-- A full register, not `ah` to `dh`. -/
def low {w : Width} : Reg w → Option X86.Gpr
  | .low r _ => some (gpr r)
  | _ => none

def const : ConstExpr → Option (BitVec 64)
  | .int64 i => some i.toBitVec
  | _ => none

/-- The segment that an address uses without a prefix is SS for a base of RSP or RBP and DS else (SDM 1, 3.7.4). -/
def addr (a : AddrExpr) : Option X86.Insn.Address := do
  let disp ← const a.disp
  let seg : X86.Seg := match a.base with | some (.reg .rsp) | some (.reg .rbp) => .ss | _ => .ds
  let index := a.idx.map fun ⟨r, s⟩ =>
    (⟨gpr r, match s with | .W8 => .x1 | .W16 => .x2 | .W32 => .x4 | .W64 => .x8⟩ : X86.Insn.Index)
  match a.base, index with
  | some .rip, none => some ⟨seg, .rip, disp, .b64⟩
  | some .rip, some _ => none
  | some (.reg b), i => some ⟨seg, .regs (some (gpr b)) i, disp, .b64⟩
  | none, i => some ⟨seg, .regs none i, disp, .b64⟩

def imm (w : Width) (c : ConstExpr) : Option (BitVec (size w).bits) := (const c).map (·.setWidth _)

def rm {w : Width} : RegOrMem w → Option (RegMem (size w))
  | .reg r => some (.reg (reg r))
  | .mem a => (addr a).map .mem

def rmi {w : Width} : Operand w → Option (RegMemImm (size w))
  | .regOrMem (.reg r) => some (.reg (reg r))
  | .regOrMem (.mem a) => (addr a).map .mem
  | .imm c => (imm w c).map .imm

def ri {w : Width} (o : Operand w) : Option (RegImm (size w)) := do
  match ← rmi o with
  | .reg r => some (.reg r)
  | .imm v => some (.imm v)
  | .mem _ => none

def two {w : Width} (d : RegOrMem w) (s : Operand w) : Option (TwoOperands (size w)) := do
  match d with
  | .reg r => return .reg (reg r) (← rmi s)
  | .mem a => return .mem (← addr a) (← ri s)

def update {w : Width} (d : RegOrMem w) (s : Operand w) :
    Option (Ndd (RmwOperands (size w)) (TwoOperands (size w))) := do
  match d with
  | .reg r => return .inPlace (.reg (reg r) (← rmi s))
  | .mem a => return .inPlace (.mem .unlocked (← addr a) (← ri s))

def dest {w : Width} (d : RegOrMem w) : Option (Ndd (RmwDest (size w)) (RegMem (size w))) := do
  match d with
  | .reg r => return .inPlace (.reg (reg r))
  | .mem a => return .inPlace (.mem .unlocked (← addr a))

def cond : CondCode → X86.Insn.Cond
  | .o => .overflow | .no => .noOverflow | .c => .below | .nc => .aboveOrEqual | .z => .equal | .nz => .notEqual
  | .be => .belowOrEqual | .a => .above | .s => .negative | .ns => .nonNegative | .p => .parityEven | .np => .parityOdd
  | .l => .less | .ge => .greaterOrEqual | .le => .lessOrEqual | .g => .greater

def shiftCount : ShiftCountExpr → Option X86.Insn.ShiftCount
  | .cl => some .cl
  | .imm8 c => (const c).map fun v => .imm (v.setWidth 8)

def target : RelRegOrMem → Option (BitVec 64)
  | .rel c => const c
  | _ => none

def shift {w : Width} (op : X86.Insn.ShiftOp) (d : RegOrMem w) (c : ShiftCountExpr) : Option X86.Instr :=
  return .shift (.shift op (size w) (.inPlace (← rm d)) (← shiftCount c) .set)

def operation {w : Width} (op : Operation w) : Option X86.Instr := do
  match op with
  | .mov d s => return .move (.mov (size w) (← two d s))
  | .movsx (w' := v) d s => extend .signed v d s
  | .movzx (w' := v) d s => extend .unsigned v d s
  | .push s => let ⟨z, h⟩ ← size16 w; return .stack (.push z (h ▸ (← rmi s)))
  | .pop d => let ⟨z, h⟩ ← size16 w; return .stack (.pop z (h ▸ (← rm d)))
  | .setcc k d => match w, d with
    | .W8, d => return .bitOps (.setcc (cond k) (← rm d))
    | _, _ => none
  | .cmovcc k d s => let ⟨z, h⟩ ← size16 w; return .move (.cmovcc (cond k) z (.inPlace (← low d)) (h ▸ (← rm s)))
  | .lea d a => let ⟨z, _⟩ ← size16 w; return .move (.lea z (← low d) (← addr a))
  | .add d s => return .arithmetic (.alu .add (size w) (← update d s) .set)
  | .sub d s => return .arithmetic (.alu .sub (size w) (← update d s) .set)
  | .and d s => return .arithmetic (.alu .and (size w) (← update d s) .set)
  | .or d s => return .arithmetic (.alu .or (size w) (← update d s) .set)
  | .xor d s => return .arithmetic (.alu .xor (size w) (← update d s) .set)
  | .adc d s => return .arithmetic (.withCarry .adc (size w) (← update d s))
  | .sbb d s => return .arithmetic (.withCarry .sbb (size w) (← update d s))
  | .cmp a b => return .arithmetic (.cmp (size w) (← two a b))
  | .test a b => return .arithmetic (.test (size w) (← rm a) (← ri b))
  | .inc d => return .arithmetic (.unary .inc (size w) (← dest d) .set)
  | .dec d => return .arithmetic (.unary .dec (size w) (← dest d) .set)
  | .neg d => return .arithmetic (.unary .neg (size w) (← dest d) .set)
  | .not d => return .arithmetic (.not (size w) (← dest d))
  | .mul s => return .arithmetic (.mul .unsigned (size w) (← rm s) .set)
  | .div s => return .arithmetic (.div .unsigned (size w) (← rm s) .set)
  | .imul none (.reg d) (.regOrMem s) =>
    let ⟨z, h⟩ ← size16 w; return .arithmetic (.imul z (.inPlace (← low d)) (h ▸ (← rm s)) .set)
  | .imul (some (.reg d)) s (.imm f) =>
    let ⟨z, h⟩ ← size16 w
    return .arithmetic (.imulImm z (← low d) (h ▸ (← rm s)) ((← const f).setWidth _) .set)
  | .imul .. => none
  | .shl d c => shift .shl d c
  | .shr d c => shift .shr d c
  | .sar d c => shift .sar d c
  | .bswap r => let ⟨z, _⟩ ← size16 w; return .move (.bswap z (← low r))
  | .bsr d s => let ⟨z, h⟩ ← size16 w; return .bitOps (.scan .high z (← low d) (h ▸ (← rm s)))
  | .xchg a b => return .exchange (.xchg (size w) (← rm a) (reg b))
  | .jmp t => return .branch (.jmp .b64 (← target t))
  | .call t => return .branch (.call .b64 (← target t))
  | .ret => return .branch (.ret .b64 0)
  | .prefetch .t0 a => return .cache (.prefetch .t0 (← addr a))
  | _ => none
where
  extend (sign : X86.Insn.Sign) (v : Width) (d : RegOrMem w) (s : RegOrMem v) : Option X86.Instr := do
    let ⟨z, _⟩ ← size16 w
    let .reg d := d | none
    let d ← low d
    match v, s with
    | .W8, s => return .move (.extend sign z d .b8 (← rm s))
    | .W16, s => return .move (.extend sign z d .b16 (← rm s))
    | .W32, s => return .move (.extend sign z d .b32 (← rm s))
    | .W64, _ => none

def asRattle : Decoded → Option X86.Instr
  | .syscall => some (.far .syscall)
  | .jcc k d => some (.branch (.jcc (cond k) .b64 d.toBitVec))
  | .instr (.regular .W64 _ op) => operation op
  | .instr _ => none

/-! ## Equality of the instructions that `asRattle` can give -/

section
open X86

def eqAt {ι : Type} [DecidableEq ι] {F : ι → Type} [∀ i, DecidableEq (F i)] {i j : ι} (a : F i) (b : F j) : Bool :=
  if h : i = j then decide (h ▸ a = b) else false

def sameInstr : X86.Instr → X86.Instr → Bool
  | .move (.mov s a), .move (.mov t b) => eqAt (F := TwoOperands) (i := s) (j := t) a b
  | .move (.extend g s d f a), .move (.extend g' s' d' f' a') =>
    g = g' && s = s' && d = d' && eqAt (F := fun x : Size32Down => RegMem x.size) (i := f) (j := f') a a'
  | .move (.bswap s d), .move (.bswap s' d') => s = s' && d = d'
  | .move (.lea s d a), .move (.lea s' d' a') => s = s' && d = d' && a = a'
  | .move (.cmovcc c s d a), .move (.cmovcc c' s' d' a') =>
    c = c' && d = d' && eqAt (F := fun x : Size16Up => RegMem x.size) (i := s) (j := s') a a'
  | .exchange (.xchg s a b), .exchange (.xchg s' a' b') =>
    eqAt (F := RegMem) (i := s) (j := s') a a' && eqAt (F := X86.Insn.Reg) (i := s) (j := s') b b'
  | .stack (.push s a), .stack (.push s' a') => eqAt (F := fun x : Size16Up => RegMemImm x.size) (i := s) (j := s') a a'
  | .stack (.pop s a), .stack (.pop s' a') => eqAt (F := fun x : Size16Up => RegMem x.size) (i := s) (j := s') a a'
  | .arithmetic (.alu o s a e), .arithmetic (.alu o' s' a' e') =>
    o = o' && e = e' && eqAt (F := fun x => Ndd (RmwOperands x) (TwoOperands x)) (i := s) (j := s') a a'
  | .arithmetic (.withCarry o s a), .arithmetic (.withCarry o' s' a') =>
    o = o' && eqAt (F := fun x => Ndd (RmwOperands x) (TwoOperands x)) (i := s) (j := s') a a'
  | .arithmetic (.unary o s a e), .arithmetic (.unary o' s' a' e') =>
    o = o' && e = e' && eqAt (F := fun x => Ndd (RmwDest x) (RegMem x)) (i := s) (j := s') a a'
  | .arithmetic (.not s a), .arithmetic (.not s' a') =>
    eqAt (F := fun x => Ndd (RmwDest x) (RegMem x)) (i := s) (j := s') a a'
  | .arithmetic (.cmp s a), .arithmetic (.cmp s' a') => eqAt (F := TwoOperands) (i := s) (j := s') a a'
  | .arithmetic (.test s a b), .arithmetic (.test s' a' b') =>
    eqAt (F := RegMem) (i := s) (j := s') a a' && eqAt (F := RegImm) (i := s) (j := s') b b'
  | .arithmetic (.mul g s a e), .arithmetic (.mul g' s' a' e')
  | .arithmetic (.div g s a e), .arithmetic (.div g' s' a' e') =>
    g = g' && e = e' && eqAt (F := RegMem) (i := s) (j := s') a a'
  | .arithmetic (.imul s d a e), .arithmetic (.imul s' d' a' e') =>
    d = d' && e = e' && eqAt (F := fun x : Size16Up => RegMem x.size) (i := s) (j := s') a a'
  | .arithmetic (.imulImm s d a f e), .arithmetic (.imulImm s' d' a' f' e') =>
    d = d' && e = e' && eqAt (F := fun x : Size16Up => RegMem x.size) (i := s) (j := s') a a' && f.toNat = f'.toNat
  | .shift (.shift o s a c e), .shift (.shift o' s' a' c' e') =>
    o = o' && c = c' && e = e' && eqAt (F := fun x => Ndd (RegMem x) (RegMem x)) (i := s) (j := s') a a'
  | .bitOps (.scan h s d a), .bitOps (.scan h' s' d' a') =>
    h = h' && d = d' && eqAt (F := fun x : Size16Up => RegMem x.size) (i := s) (j := s') a a'
  | .bitOps (.setcc c a), .bitOps (.setcc c' a') => c = c' && a = a'
  | .branch (.jcc c s d), .branch (.jcc c' s' d') => c = c' && s = s' && d = d'
  | .branch (.jmp s d), .branch (.jmp s' d') | .branch (.call s d), .branch (.call s' d') => s = s' && d = d'
  | .branch (.ret s d), .branch (.ret s' d') => s = s' && d = d'
  | .cache (.prefetch h a), .cache (.prefetch h' a') => h = h' && a = a'
  | .far .syscall, .far .syscall => true
  | _, _ => false

end

/-! ## Running it -/

def readHex : List Char → Option (List UInt8)
  | [] => some []
  | [_] => none
  | a :: b :: rest => do return .ofNat (16 * (← digit a) + (← digit b)) :: (← readHex rest)
where digit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48) else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87) else none

/-- The verdict: `same`, or what differs. -/
def verdict (d : Option (Decoded × Nat)) (r : Except String (X86.Instr × Nat)) : String :=
  match d, r with
  | none, .error _ => "neither"
  | none, .ok _ => "only-rattle"
  | some _, .error _ => "only-doppio"
  | some (d, n), .ok (i, m) =>
    if n != m then "length"
    else match asRattle d with
      | none => "no-translation"
      | some t =>
        if !sameInstr t i then "meaning"
        else if KrakenSide.text d != Rattle.text i then "text" else "same"

def row (address : Option Nat) (a b : List UInt8) : List String :=
  let d := decode ((a.take 15).map UInt8.toNat)
  [("intel", X86.Vendor.intel), ("amd", .amd)].map fun (name, v) =>
    let r := Rattle.decodeAt v (b.take 15)
    let n := match d with | some (_, n) => n | none => 15
    let (rt, rn) := match r with | .ok (i, m) => (Rattle.text i, m) | .error e => ("none: " ++ e, 0)
    let j : List (String × Json) :=
      (match address with | some x => [("address", .str (hex (.ofNat x)))] | none => []) ++
      [("bytes", .str (hexBytes (a.take n)))] ++ (if a == b then [] else [("rattle_bytes", .str (hexBytes b))]) ++
      [("dialect", .str name), ("verdict", .str (verdict d r)),
       ("doppio", .str (match d with | some (d, _) => KrakenSide.text d | none => "none")),
       ("doppio_length", Lean.toJson (match d with | some (_, n) => n | none => 0)),
       ("rattle", .str rt), ("rattle_length", Lean.toJson rn)]
    (Json.mkObj j).compress

partial def walk (code : ByteArray) (base : Nat) (out : IO.FS.Stream) (i count : Nat) : IO Nat := do
  if i ≥ code.size then
    IO.eprintln s!"walked {hex (.ofNat base)} to {hex (.ofNat (base + i))}, {count} instructions, every byte covered"
    return 0
  let bytes := (code.extract i (min code.size (i + 15))).toList
  for l in row (some (base + i)) bytes bytes do out.putStrLn l
  match decode (bytes.map UInt8.toNat) with
  | some (_, n) => walk code base out (i + n) (count + 1)
  | none =>
    IO.eprintln s!"stopped at {hex (.ofNat (base + i))}: Doppio's decoder has no answer"
    return 1

def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  match args with
  | ["walk", base, file] =>
    let some base := base.toNat? | throw (.userError "BASE is a decimal number")
    return .ofNat (← walk (← IO.FS.readBinFile file) base out 0 0)
  | ["pairs", file] =>
    for l in (← IO.FS.lines file) do
      match (l.splitOn " ").mapM fun x => readHex x.toList with
      | some [a] => for r in row none a a do out.putStrLn r
      | some [a, b] => for r in row none a b do out.putStrLn r
      | _ => throw (.userError s!"not a line of hex bytes: {l}")
    return 0
  | _ => IO.eprintln "usage: decode_all walk BASE FILE | pairs FILE"; return 2

end XCheck.DecodeAll

def main (args : List String) : IO UInt32 := XCheck.DecodeAll.main args
