"""The planted errors K.., R.. and D.. of notes/PLANTED.tsv as text replacements on a COPY of the sources.

Number of an error: K01 is 1, R01 is 101, D01 is 201. Each old text must occur exactly as often as stated (once).
"""
K, X = "src/kraken-f354d1e3/", "src/rattle-x86-model/x86/lean/"
HOOK = '''
set_option compiler.extract_closed false
@[extern "xcheck_planted"] opaque plantedIs (n : UInt32) : Bool
@[noinline] def planted {T : Type} [BEq T] (n : UInt32) (right wrong : T) : T :=
  if right != wrong && plantedIs n then wrong else right
'''


def hook(name):
    return HOOK.replace("plantedIs", name + "Is").replace("def planted ", f"def {name} ")


PATCHES = {
    K + "Kraken/X64/Semantics.lean": [
        ("def MachineData.store (s : MachineData)",
         "/-- K19: eight bytes, going round inside the page of the first. -/\n"
         "def wrapStore (m : DataMem) (addr : BitVec 64) (v : Nat) : DataMem :=\n"
         "  (List.range 8).foldl (fun m i =>\n"
         "    Mem.storeInt m (BitVec.ofNat 64 (addr.toNat / 4096 * 4096 + (addr.toNat + i) % 4096)) 1 (Int.ofNat (v / 2 ^ (8 * i) % 256))) m\n\n"
         "def MachineData.store (s : MachineData)"),
        ("namespace Kraken.X64\n\n-- injective", "namespace Kraken.X64\n" + hook("planted") + "\n-- injective"),
        # K01, K02
        ("      cf := v.unsigned != a.unsigned + b.unsigned + c\n",
         "      cf := planted 1 (v.unsigned != a.unsigned + b.unsigned + c) (v.toNat < b.toNat)\n"),
        ("      cf := v.unsigned != b.unsigned - a.unsigned - c\n",
         "      cf := planted 2 (v.unsigned != b.unsigned - a.unsigned - c) (b.toNat < a.toNat)\n"),
        # K03, in shl and shr
        ("    -- A zero count leaves flags unchanged but still writes dst, zero-extending 32-bit registers.\n"
         "    if count == 0 then s.set dst a p next else\n",
         "    if count == 0 then (if keepsUpper dst s && plantedIs 3 then next s else s.set dst a p next) else\n"),
        ("    if count == 0 then s.set dst a p next else\n    let v := a.ushiftRight count\n",
         "    if count == 0 then (if keepsUpper dst s && plantedIs 3 then next s else s.set dst a p next) else\n"
         "    let v := a.ushiftRight count\n"),
        ("set_option maxHeartbeats 1000000\n@[kstep] def Operation.interp",
         "/-- A 32-bit register whose upper half is not zero. -/\n"
         "def keepsUpper {w} (d : Dst w) (s : MachineData) : Bool :=\n"
         "  match d with | .reg r => w == .W32 && (s.regs.get64 r.base).toNat ≥ 2 ^ 32 | _ => false\n\n"
         "set_option maxHeartbeats 1000000\n@[kstep] def Operation.interp"),
        # K04
        ("  (c.interp s p).toNat &&& match w with | .W64 => 0x3f | _ => 0x1f --",
         "  let c := (c.interp s p).toNat\n  match w with | .W64 => planted 4 (c &&& 0x3f) (c &&& 0x1f) | _ => c &&& 0x1f --"),
        # K05
        ("    let s := if zf then s else s.setReg dst (BitVec.ofNat w.bits (w.bits - 1) - a.clz)\n",
         "    let s := if zf then (if plantedIs 5 then s.setReg dst (BitVec.allOnes _) else s)\n"
         "      else s.setReg dst (BitVec.ofNat w.bits (w.bits - 1) - a.clz)\n"),
        # K06
        ("    let v := a - 1\n    let status := .from_result v {\n      cf := s.status.cf\n",
         "    let v := a - 1\n    let status := .from_result v {\n      cf := planted 6 s.status.cf (a == 0)\n"),
        # K07
        ("      of := v.signed != - b.signed }", "      of := planted 7 (v.signed != - b.signed) false }"),
        # K08
        ("    let v := a &&& b\n    undefined (fun af =>\n    let status := .from_result v { cf := false, af, of := false}",
         "    let v := a &&& b\n    (fun k => if plantedIs 8 then k false else undefined k) (fun af =>\n"
         "    let status := .from_result v { cf := false, af, of := false}"),
        # K09, K20
        ("    let cf := v.signed != a.signed * b.signed\n    undefined (λ sf => undefined (λ zf => undefined",
         "    let least := BitVec.intMin w.bits\n"
         "    let cf := planted 20 (v.signed != a.signed * b.signed)\n"
         "      (!((a == least && b == BitVec.allOnes _) || (b == least && a == BitVec.allOnes _)) && v.signed != a.signed * b.signed)\n"
         "    undefined (λ sf => (fun k => if plantedIs 9 then k sf else undefined k) (λ zf => undefined"),
        # K10
        ("  | .cmp a b =>\n    a.interp s p (fun a s =>\n    b.interp s p (fun b s =>\n    let v := a - b\n",
         "  | .cmp a b =>\n    let mem := match a with | .mem _ => true | _ => false\n"
         "    a.interp s p (fun a s =>\n    b.interp s p (fun b s =>\n"
         "    let swap := mem && a != b && plantedIs 10\n"
         "    let (a, b) := if swap then (b, a) else (a, b)\n    let v := a - b\n"),
        # K11
        ("    let rsp := s.regs.get64 .rsp - w.bytesv\n",
         "    let rsp := s.regs.get64 .rsp - w.bytesv\n"
         "    let itself := match src with | .regOrMem (.reg r) => r.base == .rsp | _ => false\n"
         "    let v := if itself && plantedIs 11 then BitVec.setWidth w.bits rsp else v\n"),
        # K12, K19
        ("        ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }\n"
         "    | .none => nonmem_store",
         "        ret { s with dmem :=\n"
         "          if w == .W32 && plantedIs 12 then Mem.storeInt s.dmem addr 8 v.toInt\n"
         "          else if w == .W64 && addr.toNat % 4096 > 4088 && plantedIs 19 then\n"
         "            wrapStore s.dmem addr v.toNat\n"
         "          else Mem.storeInt s.dmem addr w.bytes v.toInt }\n"
         "    | .none => nonmem_store"),
        # K13
        ("    | .none => nonmem_load s.dmem",
         "    | .none => if plantedIs 13 then ret (.ofInt _ 0) s else nonmem_load s.dmem"),
        # K14, K15
        ("    if b == 0 || (BitVec.ofNat w.bits q).toNat != q then .divide_error else",
         "    if b == 0 || ((BitVec.ofNat w.bits q).toNat != q && !plantedIs 14) ||\n"
         "      (q + 1 == 2 ^ w.bits && plantedIs 15) then .divide_error else"),
        # K16
        ("              | .some .rip => p.upper.toInt", "              | .some .rip => planted 16 p.upper.toInt p.lower.toInt"),
        # K17
        ("  | .low r .W32 => s.set64 r (v.zeroExtend _)\n",
         "  | .low r .W32 =>\n    if r == .r13 && (s.get64 r).toNat ≥ 2 ^ 32 && plantedIs 17 then s.set64 r ((s.get64 r).replaceLow v)\n"
         "    else s.set64 r (v.zeroExtend _)\n"),
        # K18
        ("| .g  => !s.zf && (s.sf == s.of)", "| .g  => planted 18 (!s.zf && (s.sf == s.of)) (s.sf == s.of)"),
        # K21
        ("    src.interp s p (fun src s =>\n    let v := if cc.interp s.status then src else s.regs.get dst\n",
         "    src.interp s p (fun src s =>\n    if !cc.interp s.status && keepsUpper (.reg dst) s && plantedIs 21 then next s else\n"
         "    let v := if cc.interp s.status then src else s.regs.get dst\n"),
    ],
    "harness/DoppioDecode.lean": [
        ("namespace Doppio.Bytes\n", "namespace Doppio.Bytes\n" + hook("dplanted")),
        # D01
        ("let idx := if index = 4 then none", "let idx := if index = 4 || (index = 12 && dplantedIs 201) then none"),
        # D02
        ("    if p.rex then .low (reg64 n) .W8\n", "    if p.rex && !(4 ≤ n && n < 8 && dplantedIs 202) then .low (reg64 n) .W8\n"),
        # D03
        ("      (rel n bs).map fun (d, rest) => (r, RM.mem ⟨base, idx, .int64 d⟩, rest)\n",
         "      (rel n bs).map fun (d, rest) =>\n"
         "        let d := if n = 1 && d == -128 && dplantedIs 203 then 128 else d\n"
         "        (r, RM.mem ⟨base, idx, .int64 d⟩, rest)\n"),
        # D04
        ("    else if rest.length < bs.length then some (d, bs.length - rest.length) else none\n",
         "    else if rest.length < bs.length then\n"
         "      some (d, bs.length - rest.length + (if p.w && bs.length - rest.length == 10 && dplantedIs 204 then 1 else 0))\n"
         "    else none\n"),
        # D05
        ("def imm (n : Nat) (w : Width) (bs : List Nat) : Option (ConstExpr × List Nat) :=\n",
         "def immSbb (bad : Bool) (n : Nat) (w : Width) (bs : List Nat) : Option (ConstExpr × List Nat) :=\n"
         "  (num n bs).map fun (v, rest) =>\n"
         "    (.int64 (Int64.ofNat (if bad && w == .W64 && v ≥ 2 ^ 31 && dplantedIs 205 then v else signed n w.bits v)), rest)\n\n"
         "def imm (n : Nat) (w : Width) (bs : List Nat) : Option (ConstExpr × List Nat) :=\n"),
        ("    | 5 => (imm p.immBytes v bs)", "    | 5 => (immSbb (k == 3) p.immBytes v bs)"),
        ("  | 0x81 => (modrm p bs).bind fun (k, m, rest) => (imm p.immBytes v rest)",
         "  | 0x81 => (modrm p bs).bind fun (k, m, rest) => (immSbb (k % 8 == 3) p.immBytes v rest)"),
    ],
    X + "X86/Insn/General/Arithmetic.lean": [
        ("open Sem\n", "open Sem\n" + hook("aplanted") +
         "\n/-- R04. PF from 16 bits of the result. -/\n"
         "def pfWide {n : Nat} (x : Bits n) (f : Flags) : Flags :=\n"
         "  { f with pf := aplanted 104 f.pf (((List.range 16).filter (Bits.bit x)).length % 2 == 0) }\n"),
        # R04, R09
        ("  .leaving (fun f => { resultFlags x f with cf := false, of := false }) [.af] .logic [x]",
         "  .leaving (fun f => pfWide x { resultFlags x f with cf := false, of := false })\n"
         "    (if aplantedIs 109 then [] else [.af]) .logic [x]"),
        ("  | .add => .exact (addFlags a b x)\n  | .sub => .exact (subFlags a b x)",
         "  | .add => .exact fun f => pfWide x (addFlags a b x f)\n  | .sub => .exact fun f => pfWide x (subFlags a b x f)"),
        ("  setFlags (compareFlags a b)\n", "  setFlags fun f => pfWide (a - b) (compareFlags a b f)\n"),
        # R01
        ("    setFlags fun f => op.flags a b (op.apply carry a b) f\n",
         "    setFlags fun f =>\n"
         "      let g := pfWide (op.apply carry a b) (op.flags a b (op.apply carry a b) f)\n"
         "      match op with\n"
         "      | .sbb => { g with af := aplanted 101 g.af (a.toNat % 16 < b.toNat % 16) }\n"
         "      | _ => g\n"),
        # R11
        ("      effect.write (.exact fun f => op.flags a x f)\n",
         "      effect.write (.exact fun f =>\n"
         "        let g := pfWide x (op.flags a x f)\n"
         "        match op with | .dec => { g with of := aplanted 111 g.of false } | _ => g)\n"),
        # R08
        ("    raiseIf (b.toNat == 0 || sign.overflows size.bits quotient) .divideError\n",
         "    raiseIf (b.toNat == 0 || (sign.overflows size.bits quotient && !(size == .b32 && aplantedIs 108))) .divideError\n"),
    ],
    X + "X86/Insn/General/Shift.lean": [
        ("open Sem\n", "open Sem\n" + hook("splanted")),
        # R03
        ("  pure (Bits.field (← count.read) 0 (countBits size))",
         "  let c ← count.read\n"
         "  pure (if size == .b32 then splanted 103 (Bits.field c 0 5) (Bits.field c 0 6) else Bits.field c 0 (countBits size))"),
        # R10
        ("  let of := if freeOverflow && k != 1 then", "  let of := if freeOverflow && (k != 1 || splantedIs 110) then"),
        # R02
        ("      effect.write (op.flags a x k (op.carry a x k) (count.isDirect dst) (← op.loose size.bits k))",
         "      let carry := match op with\n"
         "        | .shr => if k + 1 == size.bits then splanted 102 (op.carry a x k) (a.bit k) else op.carry a x k\n"
         "        | _ => op.carry a x k\n"
         "      effect.write (op.flags a x k carry (count.isDirect dst) (← op.loose size.bits k))"),
    ],
    X + "X86/Insn/General/BitOps.lean": [
        ("open Sem\n", "open Sem\n" + hook("bplanted")),
        # R05
        ("  if x.toNat == 0 then do\n    whenShownIf",
         "  if x.toNat == 0 && size == .b64 && old.toNat != 0 && bplantedIs 105 then writeGpr size dst 0#_\n"
         "  else if x.toNat == 0 then do\n    whenShownIf"),
    ],
    X + "X86/Insn/General/Move.lean": [
        ("open Sem\n", "open Sem\n" + hook("mplanted")),
        # R12
        ("  | .mov _ p => do p.left.write (← p.readRight)\n",
         "  | .mov size p => do\n"
         "    let v ← p.readRight\n"
         "    match p.left with\n"
         "    | .mem a => if size == .b16 && mplantedIs 112 then writeMem .b8 a (Bits.zext 8 v) else p.left.write v\n"
         "    | _ => p.left.write v\n"),
        # R06
        ("    writeGpr size.size dst (sign.extend size.bits (← src.read))",
         "    let v ← src.read\n"
         "    let signed := match sign with | .signed => true | _ => false\n"
         "    writeGpr size.size dst (if signed && Bits.msb v && size.bits == 64 && mplantedIs 106 then Bits.zext size.bits v\n"
         "      else sign.extend size.bits v)"),
        # R16
        ("  | .bswap size dst => do writeGpr size.size dst (reverseLanes 8 (← readGpr size.size dst))",
         "  | .bswap size dst => do\n"
         "    let v := reverseLanes 8 (← readGpr size.size dst)\n"
         "    let old ← gpr dst\n"
         "    if size.bits == 32 && old.toNat ≥ 2 ^ 32 && mplantedIs 116 then setGpr dst (Bits.splice old 0 v)\n"
         "    else writeGpr size.size dst v"),
    ],
    X + "X86/Insn/General/StackInstr.lean": [
        ("open Sem\n", "open Sem\n" + hook("tplanted")),
        # R07, R17
        ("  | .reg r => do writeReg r (← popValue size.bits)\n",
         "  | .reg r => do\n"
         "    let sp ← gpr .rsp\n"
         "    let v ← popValue size.bits\n"
         "    raiseIf ((sp + 8#64).toNat == 2 ^ 47 && tplantedIs 117) (.stackFault .zero)\n"
         "    let itself := match r with | .low g => g == .rsp | _ => false\n"
         "    writeReg r (if itself && tplantedIs 107 then v + 8#_ else v)\n"),
        # R15
        ("  | .push _ src => do pushValue (← src.read)\n",
         "  | .push _ src => do\n"
         "    let itself := match src with\n"
         "      | .mem a => (match a.origin with | .regs (some .rsp) _ => true | _ => false) && tplantedIs 115\n"
         "      | _ => false\n"
         "    let r ← regs\n"
         "    if itself then do\n"
         "      let v ← withRegs { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp - 8#64) } src.read\n"
         "      pushValue v\n"
         "    else pushValue (← src.read)\n"),
    ],
    X + "X86/Insn/General/Branch.lean": [
        ("open Sem\n", "open Sem\n" + hook("jplanted")),
        # R14
        ("  | .call size offset => do callTo size.size",
         "  | .call size offset => do\n    if offset == 0#64 && jplantedIs 114 then pure () else callTo size.size"),
    ],
    X + "X86/Insn/ReadWrite.lean": [
        ("open Sem\n", "open Sem\n" + hook("wplanted")),
        # R13
        ("      (index.map fun i => r.gpr.get i.reg <<< i.scale.shift).getD 0#64",
         "      (index.map fun i =>\n"
         "        let x := r.gpr.get i.reg\n"
         "        if i.scale.shift == 3 then wplanted 113 (x <<< 3) (x <<< 2) else x <<< i.scale.shift).getD 0#64"),
    ],
    X + "X86/Decode/DecodeM.lean": [
        ("namespace X86.Decode\n", "namespace X86.Decode\n" + hook("gplanted")),
        # D06
        ("         base := if noBase then none else some",
         "         base := if noBase && !(hasSib && h.b == 8 && gplantedIs 206) then none else some"),
    ],
    X + "X86/Decode/Field.lean": [
        ("namespace Field\n", "namespace Field\n" + hook("fplanted")),
        # D07
        ("def condOf (code : Nat) : Cond :=\n",
         "def condOf (code : Nat) : Cond :=\n  let code := if (code == 14 || code == 15) && fplantedIs 207 then 29 - code else code\n"),
        # D08
        ("def signedImm8 (sz : Size) : DecodeM (Bits sz.bits) := do return Bits.zext sz.bits (← signedFor .b8)",
         "def signedImm8 (sz : Size) : DecodeM (Bits sz.bits) := do\n"
         "  let v ← signedFor .b8\n"
         "  return Bits.zext sz.bits (if v.toNat ≥ 128 && sz != .b8 && fplantedIs 208 then v &&& 0xFF#64 else v)"),
        # D09
        ("    let high := if (← head).rex then none else List.lookup n highBytes\n",
         "    let high := if (← head).rex || (4 ≤ n && n < 8 && fplantedIs 209) then none else List.lookup n highBytes\n"),
    ],
}
# Not needed in the copy: a theorem about the length, which D04 makes false.
CUT = {"harness/DoppioDecode.lean": ("/-- An instruction that `decode` reads takes at least one byte", "end Doppio.Bytes")}
