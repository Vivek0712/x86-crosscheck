import Basic

/-! # MOV, MOVZX, MOVSX, LEA, CMOVcc, SETcc, XCHG, PREFETCHT0 and the relative jumps -/

set_option linter.unusedSimpArgs false

namespace XForms
open X86 (Bits Regs Sem)
open X86.Insn
open Kraken.X64 (Width Reg64 Reg64s MachineData StatusFlags CondCode)

def wOfDown : X86.Size32Down → Width
  | .b8 => .W8 | .b16 => .W16 | .b32 => .W32

/-- A register operand of a source that is at most 32 bits wide. -/
def regDown : {y : X86.Size32Down} → Kraken.X64.Reg (wOfDown y) → X86.Insn.Reg y.size
  | .b8, x => regOf x
  | .b16, x => regOf x
  | .b32, x => regOf x

theorem wOfDown_bits (y : X86.Size32Down) : (wOfDown y).bits = y.size.bits := by cases y <;> rfl

abbrev upd {y : X86.Size32Down} (v : (wOfDown y).type) : Bits y.size.bits := BitVec.cast (wOfDown_bits y) v

theorem wp_readDown {p : X86.Profile} {e : Sem.Env} {k : Reg64s} {r : Regs} (h : GprRel k r.gpr) {y : X86.Size32Down}
    (b : Kraken.X64.Reg (wOfDown y)) {Q : REnd (Bits y.size.bits × Regs) → Prop} :
    Wp p e (X86.Insn.readReg (regDown b)) r Q ↔ Q (.ret (upd (k.get b), r)) := by
  cases y <;> exact wp_readReg h b

def condOf : CondCode → Cond
  | .o => .overflow | .no => .noOverflow | .c => .below | .nc => .aboveOrEqual | .z => .equal | .nz => .notEqual
  | .be => .belowOrEqual | .a => .above | .s => .negative | .ns => .nonNegative | .p => .parityEven | .np => .parityOdd
  | .l => .less | .ge => .greaterOrEqual | .le => .lessOrEqual | .g => .greater

/-- Both models read every condition code the same way. -/
theorem cond_eq {k : StatusFlags} {f : X86.Flags} (h : FlagsRel k f) (cc : CondCode) :
    (condOf cc).holds f = cc.interp k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases cc <;> simp only [condOf, Cond.holds, CondCode.interp, h1, h2, h3, h4, h5, h6] <;>
    cases f.cf <;> cases f.zf <;> cases f.sf <;> cases f.of <;> rfl

section
variable (p : X86.Profile) (c : X86.CpuModel) (len : Nat)

theorem cover_mov {w : Width} (d : Kraken.X64.Reg w) {o : Kraken.X64.Operand w} {x : RegMemImm (sizeOf w)}
    (ho : srcOf o = some x) :
    Covers p c (.instr (.regular .W64 w (.mov (.reg d) o))) (.move (.mov (sizeOf w) (.reg (regOf d) x))) len := by
  refine covers_op (run_move _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  letI := noLabels
  letI : Kraken.X64.AddressSize := ⟨.W64⟩
  obtain ⟨b, h1, h2⟩ := src_value (e := ⟨c, r⟩) (r := fetched r len) (s := s) hg ho ⟨pc, pc + Int64.ofNat len⟩
  unfold Goal Move.run
  dsimp only [TwoOperands.left, TwoOperands.readRight, RegMem.write]
  rw [wp_bind]
  refine (wp_ret h1).2 ?_
  rw [next_ret]
  refine wp_writeReg (k := s.regs) hg d b fun g hg' hh => ?_
  exact goal_end (f := r.flags) rel hg' hh rel.flags rfl
    (by simp only [Kraken.X64.Operation.interp]; rw [h2]; exact rfl)

theorem cover_extend {z : X86.Size16Up} {y : X86.Size32Down} (a : Reg64) (b : Kraken.X64.Reg (wOfDown y)) {sign : Sign}
    {kop : Kraken.X64.Operation (wOf z)}
    (hop : (sign = .unsigned ∧ kop = .movzx (.reg (.low a _)) (.reg b)) ∨
      (sign = .signed ∧ kop = .movsx (.reg (.low a _)) (.reg b))) :
    Covers p c (.instr (.regular .W64 (wOf z) kop)) (.move (.extend sign z (gprOf a) y (.reg (regDown b)))) len := by
  refine covers_op (run_move _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  unfold Goal Move.run
  dsimp only [RegMem.read]
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hv : (Sign.extend z.size.bits (upd (s.regs.get b)) .unsigned) = upz ((s.regs.get b).zeroExtend _) := by
      cases y <;> cases z <;> rfl
    rw [wp_bind, wp_readDown (k := s.regs) hg b, next_ret, hv]
    refine wp_writeGpr (k := s.regs) hg z a _ fun g hg' hh => ?_
    exact goal_end (f := r.flags) rel hg' hh rel.flags rfl (by simp only [Kraken.X64.Operation.interp]; exact rfl)
  · have hv : (Sign.extend z.size.bits (upd (s.regs.get b)) .signed) = upz ((s.regs.get b).signExtend _) := by
      cases y <;> cases z <;> rfl
    rw [wp_bind, wp_readDown (k := s.regs) hg b, next_ret, hv]
    refine wp_writeGpr (k := s.regs) hg z a _ fun g hg' hh => ?_
    exact goal_end (f := r.flags) rel hg' hh rel.flags rfl (by simp only [Kraken.X64.Operation.interp]; exact rfl)

theorem cover_cmovcc {z : X86.Size16Up} (cc : CondCode) (a b : Reg64) :
    Covers p c (.instr (.regular .W64 (wOf z) (.cmovcc cc (.low a _) (.reg (.low b _)))))
      (.move (.cmovcc (condOf cc) z (.inPlace (gprOf a)) (.reg (.low (gprOf b))))) len := by
  refine covers_op (run_move _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  have hc : (condOf cc).holds (fetched r len).flags = cc.interp s.status := cond_eq rel.flags cc
  unfold Goal Move.run
  dsimp only [RegMem.read, Ndd.left, Ndd.write]
  rw [wp_bind, wp_regs, next_ret, hc]
  -- The end, whichever value is written.
  have write (v : (wOf z).type) (hv : v = if cc.interp s.status then s.regs.get (.low b _) else s.regs.get (.low a _)) :
      Wp p ⟨c, r⟩ (writeGpr z.size (gprOf a) (upz v)) (fetched r len) fun o =>
        ∃ o', KAllows (@Kraken.X64.Operation.interp noLabels ⟨.W64⟩ (wOf z) (.cmovcc cc (.low a _) (.reg (.low b _)))
          ⟨pc, pc + Int64.ofNat len⟩ s (fun data => .done ⟨data, pc + Int64.ofNat len⟩)
          (fun target data => .done ⟨data, target⟩)) o' ∧
          SameEnd s r (match o with | .ret x => .ret x.2 | .exit x => .exit x) o' := by
    refine wp_writeGpr (k := s.regs) hg z a v fun g hg' hh => ?_
    refine goal_end (f := r.flags) rel hg' hh rel.flags rfl ?_
    subst hv
    simp only [Kraken.X64.Operation.interp]
    exact rfl
  cases hcc : cc.interp s.status <;> simp only [hcc, ite_true, ite_false, Bool.false_eq_true] at write ⊢
  -- Rattle may skip the read of the source. The result is the same.
  · rw [wp_bind]
    refine wp_shows _ fun skip _ => ?_
    rw [next_ret, wp_bind, wp_readGpr (k := s.regs) hg z a, next_ret]
    cases skip
    · simp only [ite_false, Bool.false_eq_true]
      rw [wp_bind]
      refine (wp_readGpr (k := s.regs) hg z b).2 ?_
      rw [next_ret]
      exact write _ rfl
    · simp only [ite_true]
      rw [wp_bind, wp_pure, next_ret]
      exact write _ rfl
  · rw [wp_bind, wp_pure, next_ret, wp_bind, wp_readGpr (k := s.regs) hg z a, next_ret]
    simp only [ite_false, Bool.false_eq_true]
    rw [wp_bind]
    refine (wp_readGpr (k := s.regs) hg z b).2 ?_
    rw [next_ret]
    exact write _ rfl

theorem cover_setcc (cc : CondCode) (d : Kraken.X64.Reg .W8) :
    Covers p c (.instr (.regular .W64 .W8 (.setcc cc (.reg d)))) (.bitOps (.setcc (condOf cc) (.reg (regOf d)))) len := by
  refine covers_op (run_bitOps _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  have hc : (condOf cc).holds (fetched r len).flags = cc.interp s.status := cond_eq rel.flags cc
  unfold Goal BitOps.run
  dsimp only [RegMem.write]
  rw [wp_bind, wp_regs, next_ret, hc]
  have hv : (X86.Bits.ofBool 8 (cc.interp s.status)) = up (w := .W8) (BitVec.ofNat _ (cc.interp s.status).toNat) := by
    cases cc.interp s.status <;> rfl
  rw [hv]
  refine wp_writeReg (k := s.regs) hg d _ fun g hg' hh => ?_
  exact goal_end (f := r.flags) rel hg' hh rel.flags rfl (by simp only [Kraken.X64.Operation.interp]; exact rfl)

theorem cover_xchg {w : Width} (a b : Kraken.X64.Reg w) :
    Covers p c (.instr (.regular .W64 w (.xchg (.reg a) b)))
      (.exchange (.xchg (sizeOf w) (.reg (regOf a)) (regOf b))) len := by
  refine covers_op (run_exchange _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  unfold Goal Exchange.run
  dsimp only [RegMem.rmwDest, RmwDest.modify]
  rw [wp_bind, wp_readReg (k := s.regs) hg, next_ret, wp_bind, wp_bind, wp_readReg (k := s.regs) hg, next_ret, wp_bind]
  refine wp_writeReg (k := s.regs) hg a _ fun g hg' hh => ?_
  rw [next_ret, wp_pure, next_ret]
  refine wp_writeReg (k := s.regs.set a (s.regs.get b)) (r := { fetched r len with gpr := g }) hg' b _ fun g' hg'' hh' => ?_
  exact goal_end (f := r.flags) rel hg'' (hh.trans hh') rel.flags rfl
    (by simp only [Kraken.X64.Operation.interp]; exact rfl)

/-! ## LEA and PREFETCHT0: an address, but no access -/

def scaleOf : Width → Scale
  | .W8 => .x1 | .W16 => .x2 | .W32 => .x4 | .W64 => .x8

/-- A 64-bit address with a number as displacement. The segment is the one that the base register implies; it does not
matter for `lea`. -/
def addrOf : Kraken.X64.AddrExpr → Option Address
  | ⟨base, idx, .int64 d⟩ =>
    let index := idx.map fun i => Index.mk (gprOf i.reg) (scaleOf i.scale)
    match base, idx with
    | some .rip, none => some ⟨.ds, .rip, d.toBitVec, .b64⟩
    | some .rip, some _ => none
    | some (.reg b), _ => some ⟨if b = .rsp ∨ b = .rbp then .ss else .ds, .regs (some (gprOf b)) index, d.toBitVec, .b64⟩
    | none, _ => some ⟨.ds, .regs none index, d.toBitVec, .b64⟩
  | _ => none

theorem ofInt_signed (x : BitVec 64) : BitVec.ofInt 64 x.signed = x := BitVec.ofInt_toInt

theorem scaled (x : BitVec 64) (y : Width) :
    BitVec.ofInt 64 (x.signed * (y.bytes : Nat)) = x <<< (scaleOf y).shift := by
  rw [BitVec.ofInt_mul, ofInt_signed]
  apply BitVec.eq_of_toNat_eq
  cases y <;> simp only [Width.bytes, scaleOf, Scale.shift, BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq] <;> rfl

theorem toAddress (x : BitVec 64) : @BitVec.toAddressSize ⟨.W64⟩ x = x := by
  show x.take 64 = x
  rw [take_eq, BitVec.setWidth_eq]

/-- Both models compute the same 64-bit address. -/
theorem address_eq {s : MachineData} {pc : Int64} {r : Regs} (rel : Related ⟨s, pc⟩ r) (len : Nat)
    {a : Kraken.X64.AddrExpr} {x : Address} (h : addrOf a = some x) (e : Sem.Env) :
    effectiveAddress x e (fetched r len) =
      .ret (@Kraken.X64.AddrExpr.interp noLabels ⟨.W64⟩ a s.regs ⟨pc, pc + Int64.ofNat len⟩, fetched r len) := by
  have hg : ∀ g, s.regs.get64 g = (fetched r len).gpr.get (gprOf g) := rel.regs
  have hr : (fetched r len).rip = (pc + Int64.ofNat len).toBitVec := by rw [next_rip, rel.rip]; rfl
  obtain ⟨base, idx, disp⟩ := a
  have full (u : BitVec 64) : X86.Bits.zext 64 (X86.Bits.zext 64 u) = u := by simp [X86.Bits.zext]
  have key (o : AddrOrigin) (sg : X86.Seg) (d : Int64) :
      effectiveAddress ⟨sg, o, d.toBitVec, .b64⟩ e (fetched r len) =
        .ret (o.value (fetched r len) + d.toBitVec, fetched r len) :=
    congrArg (fun u => X86.Prog.ret (u, fetched r len)) (full _)
  have split (i j : Int) (d : Int64) : BitVec.ofInt 64 (i + j + d.toInt) = BitVec.ofInt 64 i + BitVec.ofInt 64 j + d.toBitVec := by
    rw [BitVec.ofInt_add, BitVec.ofInt_add]; congr 1; exact BitVec.ofInt_toInt
  cases disp <;> simp only [addrOf] at h <;> try exact absurd h (by simp)
  rename_i d
  match base, idx, h with
  | some .rip, none, h =>
    cases h
    rw [key]
    congr 2
    refine .trans ?_ (split _ _ d).symm
    simp only [AddrOrigin.value, hr]
    rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    congr 1
    exact BitVec.ofInt_toInt.symm
  | some (.reg b), none, h =>
    cases h
    rw [key]
    congr 2
    refine .trans ?_ (split _ _ d).symm
    simp only [AddrOrigin.value, toAddress, ofInt_signed, hg, Option.map, Option.getD]
    rfl
  | some (.reg b), some i, h =>
    cases h
    rw [key]
    congr 2
    refine .trans ?_ (split _ _ d).symm
    simp only [AddrOrigin.value, toAddress, ofInt_signed, scaled, hg, Option.map, Option.getD]
  | none, none, h =>
    cases h
    rw [key]
    congr 2
    refine .trans ?_ (split _ _ d).symm
    rfl
  | none, some i, h =>
    cases h
    rw [key]
    congr 2
    refine .trans ?_ (split _ _ d).symm
    simp only [AddrOrigin.value, toAddress, scaled, hg, Option.map, Option.getD]
    rfl

theorem cover_lea {z : X86.Size16Up} (d : Reg64) {a : Kraken.X64.AddrExpr} {x : Address} (h : addrOf a = some x) :
    Covers p c (.instr (.regular .W64 (wOf z) (.lea (.low d _) a))) (.move (.lea z (gprOf d) x)) len := by
  refine covers_op (run_move _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  unfold Goal Move.run
  dsimp only
  rw [wp_bind]
  refine (wp_ret (address_eq rel len h _)).2 ?_
  rw [next_ret]
  have hv (x : BitVec 64) : X86.Bits.zext z.size.bits x = upz (BitVec.setWidth (wOf z).bits x) := by cases z <;> rfl
  rw [hv]
  refine wp_writeGpr (k := s.regs) hg z d _ fun g hg' hh => ?_
  exact goal_end (f := r.flags) rel hg' hh rel.flags rfl (by simp only [Kraken.X64.Operation.interp]; exact rfl)

theorem cover_prefetch {w : Width} {a : Kraken.X64.AddrExpr} {x : Address} :
    Covers p c (.instr (.regular .W64 w (.prefetch .t0 a))) (.cache (.prefetch .t0 x)) len := by
  refine covers_op (run_cache _) fun s pc r rel _ _ => ?_
  unfold Goal CacheInstr.run
  refine (wp_ret (a := ()) (r' := _) rfl).2 ?_
  exact goal_end (g := r.gpr) (f := r.flags) rel rel.regs (.refl _) rel.flags rfl
    (by simp only [Kraken.X64.Operation.interp]; exact rfl)

/-! ## Jumps -/

/-- A jump to a canonical address in 64-bit code succeeds, and changes `rip` only. -/
theorem wp_jump {e : Sem.Env} {r : Regs} (long : r.in64BitMode = true) (a : BitVec 64)
    (hc : X86.Segmentation.canonical r a = true) {Q : REnd (Unit × Regs) → Prop} (hQ : Q (.ret ((), { r with rip := a }))) :
    Wp p e (Sem.jump a) r Q := by
  have hm : r.mode = .long64 := by
    simpa only [Regs.in64BitMode, X86.Mode.is64Bit, beq_iff_eq] using long
  have hs : X86.Segmentation.start r .cs a = a := by
    have h64 : r.addressWidth = .b64 := by simp only [X86.Regs.addressWidth, long]; rfl
    have hw : ∀ z : X86.Size32Up, z = .b64 → z.wrap a = a := by
      rintro _ rfl; simp [X86.Size32Up.wrap, X86.Bits.zext, X86.Size32Up.size, X86.Size.bits]
    simp only [X86.Segmentation.start, long, X86.Segmentation.longModeBase]
    simpa using hw _ h64
  have hl : X86.Segmentation.linear r .cs a 1 .execute = .ret a := by
    have h1 : X86.Segmentation.lastByte a 1 = a := by simp [X86.Segmentation.lastByte]
    simp only [X86.Segmentation.linear, hm, X86.Segmentation.flat, hs, X86.Segmentation.checked,
      X86.Segmentation.canonicalRange, h1, hc]
    rfl
  have ht : Sem.checkTarget a e r = .ret ((), r) := by
    unfold Sem.checkTarget Sem.void
    change X86.Prog.bind (Sem.linearAddress .cs a 1 .execute e r) _ = _
    have : Sem.linearAddress .cs a 1 .execute e r = .ret (a, r) := by
      unfold Sem.linearAddress
      change X86.Prog.bind (X86.Prog.bind (X86.Segmentation.linear r .cs a 1 .execute) _) _ = _
      rw [hl]
      rfl
    rw [this]
    rfl
  unfold Sem.jump
  rw [wp_bind]
  refine (wp_ret ht).2 ?_
  rw [next_ret, wp_bind]
  refine wp_fence _ ?_
  rw [next_ret]
  exact hQ

theorem jump_end {s : MachineData} {pc : Int64} {r : Regs} (rel : Related ⟨s, pc⟩ r) (len : Nat) (d : Int64) :
    SameEnd s r (.ret { fetched r len with rip := r.rip + BitVec.ofNat 64 len + d.toBitVec })
      (.next ⟨s, pc + Int64.ofNat len + d⟩) :=
  ⟨⟨rel.regs, by show (pc + Int64.ofNat len).toBitVec + d.toBitVec = _; rw [next_rip, rel.rip],
    rel.cf, rel.pf, rel.af, rel.zf, rel.sf, rel.of, rel.df⟩, ⟨rfl, fun _ _ => rfl⟩, rfl, rfl⟩

theorem zext_twice (a : BitVec 64) : X86.Bits.zext 64 (X86.Bits.zext (X86.Size16Up.b64).size.bits a) = a := by
  simp [X86.Bits.zext]

theorem canonical_fetched (r : Regs) (len : Nat) (a : BitVec 64) :
    X86.Segmentation.canonical (fetched r len) a = X86.Segmentation.canonical r a := rfl

theorem wp_relative {e : Sem.Env} {r : Regs} (d : BitVec 64) {Q : REnd (Bits X86.Size16Up.b64.size.bits × Regs) → Prop} :
    Wp p e (relativeTarget X86.Size16Up.b64.size d) r Q ↔ Q (.ret (X86.Bits.zext _ (r.rip + d), r)) := .rfl

theorem kraken_jcc (cc : CondCode) (d : Int64) (s : MachineData) (pc next : Int64) :
    kraken (.jcc cc d) s pc next = .done ⟨s, if cc.interp s.status then next + d else next⟩ := rfl

theorem cover_jmp {w : Width} (d : Int64) :
    Covers p c (.instr (.regular .W64 w (.jmp (.rel (.int64 d))))) (.branch (.jmp .b64 d.toBitVec)) len := by
  refine covers_op (run_branch _) fun s pc r rel mode inside => ?_
  have hc : X86.Segmentation.canonical (fetched r len) (r.rip + BitVec.ofNat 64 len + d.toBitVec) = true := by
    rw [canonical_fetched]
    exact inside.jump _ (by simp only [jumpTarget])
  unfold Goal Branch.run
  dsimp only
  rw [wp_bind, wp_relative, next_ret]
  unfold jumpTo
  rw [zext_twice]
  refine wp_jump p (r := fetched r len) mode.long _ hc ?_
  exact ⟨_, by simp only [Kraken.X64.Operation.interp]; exact rfl, jump_end rel len d⟩

theorem cover_jcc (cc : CondCode) (d : Int64) :
    Covers p c (.jcc cc d) (.branch (.jcc (condOf cc) .b64 d.toBitVec)) len := by
  refine covers_of_wp fun s pc r rel mode inside => ?_
  have hc : (condOf cc).holds (fetched r len).flags = cc.interp s.status := cond_eq rel.flags cc
  rw [run_branch]
  change Wp p _ _ (fetched r len) _
  unfold Branch.run
  dsimp only [Branch.taken]
  rw [wp_bind, wp_bind, wp_regs, next_ret, wp_pure, next_ret, hc]
  unfold jumpIf
  rw [wp_bind, wp_regs, next_ret, kraken_jcc]
  cases hcc : cc.interp s.status
  · exact ⟨_, rfl, finish (g := r.gpr) (f := r.flags) rel len rel.regs (.refl _) rel.flags rfl⟩
  · have long : (fetched r len).in64BitMode = true := mode.long
    have hcan : X86.Segmentation.canonical (fetched r len) (r.rip + BitVec.ofNat 64 len + d.toBitVec) = true := by
      rw [canonical_fetched]
      refine inside.jump _ ?_
      simp only [jumpTarget]
      rw [show (condOf cc).holds r.flags = true from hc.trans hcc]
      rfl
    simp only [Sem.when, ite_true, long, Bool.not_true, Bool.false_and]
    rw [wp_bind]
    refine (wp_ret (a := ()) (r' := fetched r len) rfl).2 ?_
    rw [next_ret, wp_bind, wp_relative, next_ret]
    unfold jumpTo
    rw [zext_twice]
    refine wp_jump p (r := fetched r len) mode.long _ hcan ?_
    exact ⟨_, rfl, jump_end rel len d⟩

end
end XForms
