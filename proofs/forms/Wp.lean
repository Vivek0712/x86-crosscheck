import Spec

/-!
# Rules to walk Rattle's request trees

`Ends p t Q`: every end of `t` has `Q`, and there is one. It is equal to the statement about `RAllows`
(`ends_iff`), and it has one rule for each step of an instruction.
-/

namespace XForms
open X86 (Prog Regs Req Sem Profile Bits)

/-- What the rest of an instruction must do for `Q`: `Q` itself is applied to ends. -/
def Ends (p : Profile) {α : Type} : Prog α → (REnd α → Prop) → Prop
  | .ret a, Q => Q (.ret a)
  | .exit x, Q => Q (.exit x)
  | .ask q k, Q => (∃ a, Admits p q a) ∧ ∀ a, Admits p q a → Ends p (k a) Q

theorem ends_iff {p : Profile} {α : Type} {t : Prog α} {Q : REnd α → Prop} (h : Ends p t Q) :
    (∃ o, RAllows p t o) ∧ ∀ o, RAllows p t o → Q o := by
  induction t with
  | ret a => exact ⟨⟨_, .ret a⟩, fun o ho => by cases ho; exact h⟩
  | exit x => exact ⟨⟨_, .exit x⟩, fun o ho => by cases ho; exact h⟩
  | ask q k ih =>
    obtain ⟨⟨a, ha⟩, h⟩ := h
    obtain ⟨⟨o, ho⟩, -⟩ := ih a (h a ha)
    refine ⟨⟨o, .ask a ha ho⟩, fun o ho => ?_⟩
    cases ho with
    | ask a ha rest => exact (ih a (h a ha)).2 o rest

/-- `Q` after a normal end, passed through an exit. -/
def Then {α β : Type} (p : Profile) (f : α → Prog β) (Q : REnd β → Prop) : REnd α → Prop
  | .ret a => Ends p (f a) Q
  | .exit x => Q (.exit x)

theorem ends_bind {p : Profile} {α β : Type} (t : Prog α) (f : α → Prog β) (Q : REnd β → Prop) :
    Ends p (t.bind f) Q ↔ Ends p t (Then p f Q) := by
  induction t with
  | ret a => rfl
  | exit x => rfl
  | ask q k ih => simp only [Prog.bind, Ends, ih]

theorem ends_mono {p : Profile} {α : Type} {t : Prog α} {Q Q' : REnd α → Prop} (h : ∀ o, Q o → Q' o) :
    Ends p t Q → Ends p t Q' := by
  induction t with
  | ret a => exact h _
  | exit x => exact h _
  | ask q k ih => exact fun ⟨e, g⟩ => ⟨e, fun a ha => ih a (g a ha)⟩

/-- The same for `Sem`: from the working registers `r`, every end has `Q`, which gets the value and the registers. -/
def Wp (p : Profile) (e : Sem.Env) {α : Type} (m : Sem α) (r : Regs) (Q : REnd (α × Regs) → Prop) : Prop :=
  Ends p (m e r) Q

/-- `Q` for a normal end `(a, r)` only through `Wp`; for an exit as it is. -/
def Next {α β : Type} (p : Profile) (e : Sem.Env) (f : α → Sem β) (Q : REnd (β × Regs) → Prop) :
    REnd (α × Regs) → Prop
  | .ret x => Wp p e (f x.1) x.2 Q
  | .exit x => Q (.exit x)

section
variable {p : Profile} {e : Sem.Env} {α β : Type} {r : Regs} {Q : REnd (α × Regs) → Prop}

theorem wp_pure (a : α) : Wp p e (pure a) r Q ↔ Q (.ret (a, r)) := .rfl

theorem wp_bind (m : Sem α) (f : α → Sem β) {Q : REnd (β × Regs) → Prop} :
    Wp p e (m >>= f) r Q ↔ Wp p e m r (Next p e f Q) := by
  refine (ends_bind (m e r) _ Q).trans ?_
  have : Then p (fun x : α × Regs => f x.1 e x.2) Q = Next p e f Q := by
    funext o; cases o <;> rfl
  unfold Wp
  rw [← this]

theorem next_ret (f : α → Sem β) {Q : REnd (β × Regs) → Prop} (a : α) (r : Regs) :
    Next p e f Q (.ret (a, r)) ↔ Wp p e (f a) r Q := .rfl

theorem next_exit (f : α → Sem β) {Q : REnd (β × Regs) → Prop} (x : X86.Exit) :
    Next p e f Q (.exit x) ↔ Q (.exit x) := .rfl

theorem wp_ite (b : Prop) [Decidable b] (m n : Sem α) :
    Wp p e (if b then m else n) r Q ↔ if b then Wp p e m r Q else Wp p e n r Q := by
  split <;> rfl

theorem wp_regs {Q : REnd (Regs × Regs) → Prop} : Wp p e Sem.regs r Q ↔ Q (.ret (r, r)) := .rfl
theorem wp_startRegs {Q : REnd (Regs × Regs) → Prop} : Wp p e Sem.startRegs r Q ↔ Q (.ret (e.start, r)) := .rfl
theorem wp_cpu {Q : REnd (X86.CpuModel × Regs) → Prop} : Wp p e Sem.cpu r Q ↔ Q (.ret (e.cpu, r)) := .rfl
theorem wp_modifyRegs {Q : REnd (Unit × Regs) → Prop} (f : Regs → Regs) :
    Wp p e (Sem.modifyRegs f) r Q ↔ Q (.ret ((), f r)) := .rfl
theorem wp_raise (x : X86.Exception) : Wp p e (Sem.raise x : Sem α) r Q ↔ Q (.exit (.raise x)) := .rfl

/-- A choice of the processor: both answers that the profile admits, in one of two ways. -/
theorem wp_shows {Q : REnd (Bool × Regs) → Prop} (d : X86.Choice) (h : ∀ b, (p d).admits b = true → Q (.ret (b, r))) :
    Wp p e (Sem.shows d) r Q :=
  ⟨admits_some _, h⟩

theorem wp_anyBool {Q : REnd (Bool × Regs) → Prop} (h : ∀ b, Q (.ret (b, r))) : Wp p e Sem.anyBool r Q :=
  ⟨⟨0, Nat.zero_le _⟩, fun _ _ => h _⟩

theorem wp_fence {Q : REnd (Unit × Regs) → Prop} (f : X86.Fence) (h : Q (.ret ((), r))) :
    Wp p e (Sem.fence f) r Q :=
  ⟨⟨(), trivial⟩, fun _ _ => h⟩

theorem wp_mono {m : Sem α} {Q Q' : REnd (α × Regs) → Prop} (h : ∀ o, Q o → Q' o) : Wp p e m r Q → Wp p e m r Q' :=
  ends_mono h

end

/-! ## Undefined flags -/

/-- `g` agrees with `f` on every flag outside `l`, and on DF. -/
structure Agree (l : List X86.Flag) (f g : X86.Flags) : Prop where
  cf : .cf ∈ l ∨ g.cf = f.cf
  pf : .pf ∈ l ∨ g.pf = f.pf
  af : .af ∈ l ∨ g.af = f.af
  zf : .zf ∈ l ∨ g.zf = f.zf
  sf : .sf ∈ l ∨ g.sf = f.sf
  of : .of ∈ l ∨ g.of = f.of
  df : g.df = f.df

theorem Agree.refl (l : List X86.Flag) (f : X86.Flags) : Agree l f f :=
  ⟨.inr rfl, .inr rfl, .inr rfl, .inr rfl, .inr rfl, .inr rfl, rfl⟩

theorem Agree.step {l : List X86.Flag} {f g : X86.Flags} (x : X86.Flag) (b : Bool) (h : Agree l (f.set b x) g) :
    Agree (x :: l) f g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  constructor <;> cases x <;> simp_all [X86.Flags.set]

/-- Setting the flags of `l` one after another, each to a value from `m`, ends in flags that agree outside `l`. -/
theorem wp_setEach {p : Profile} {e : Sem.Env} (m : X86.Flag → Sem Bool)
    (hm : ∀ x r (Q : REnd (Bool × Regs) → Prop), (∀ b, Q (.ret (b, r))) → Wp p e (m x) r Q) (l : List X86.Flag) (r : Regs)
    {Q : REnd (Unit × Regs) → Prop} (h : ∀ g, Agree l r.flags g → Q (.ret ((), { r with flags := g }))) :
    Wp p e (Sem.forM (fun x => do Sem.setFlag x (← m x)) l) r Q := by
  induction l generalizing r with
  | nil => exact h r.flags (.refl _ _)
  | cons x rest ih =>
    unfold Sem.forM
    rw [wp_bind, wp_bind]
    refine hm x r _ fun b => ?_
    rw [next_ret]
    refine ih { r with flags := r.flags.set b x } fun g hg => ?_
    exact h g (hg.step x b)

/-- **Undefined flags.** Whether they are free or the processor's own function `c.result`, whatever that is, they end
in some flags that agree with the old ones outside the list. -/
theorem wp_undefine {p : Profile} {e : Sem.Env} (u : X86.ChipResult) {n : Nat} (operands : List (Bits n))
    (l : List X86.Flag) (r : Regs) {Q : REnd (Unit × Regs) → Prop}
    (h : ∀ g, Agree l r.flags g → Q (.ret ((), { r with flags := g }))) :
    Wp p e (Sem.undefine u operands l) r Q := by
  unfold Sem.undefine
  rw [wp_bind]
  refine wp_shows _ fun b _ => ?_
  rw [next_ret]
  cases b
  · exact wp_setEach (fun x => pure ((X86.Flags.ofBits (e.cpu.result u 64
      (e.start.flags.toBits.toNat :: n :: operands.map Bits.toNat))).get x)) (fun x r Q hQ => hQ _) l r h
  · exact wp_setEach (fun _ => Sem.anyBool) (fun x r Q hQ => wp_anyBool hQ) l r h

/-! ## From `Wp` to `Covers` -/

/-- One whole instruction of Rattle is `dispatch` after the fetch: the check for ENDBR does nothing in `Mode`. -/
theorem rattle_ends {p : Profile} {c : X86.CpuModel} {i : X86.Instr} {len : Nat} {r : Regs} (mode : Mode r)
    {Q : REnd Regs → Prop}
    (h : Wp p ⟨c, r⟩ i.dispatch { r with rip := r.rip + BitVec.ofNat 64 len } fun o =>
      Q (match o with | .ret x => .ret x.2 | .exit x => .exit x)) :
    Ends p (rattle c i len r) Q := by
  unfold rattle
  rw [ends_bind]
  have hn := mode.noWait
  suffices h' : Wp p ⟨c, r⟩ i.run { r with rip := r.rip + BitVec.ofNat 64 len } _ from h'
  unfold X86.Instr.run
  rw [wp_bind, wp_regs, next_ret]
  have skip : ∀ b (r' : Regs) (Q : REnd (Unit × Regs) → Prop), Q (.ret ((), r')) →
      Wp p ⟨c, r⟩ (Sem.when b Sem.checkEndbranch) r' Q := by
    intro b r' Q hQ
    unfold Sem.when
    cases b
    · exact hQ
    · unfold Sem.checkEndbranch
      simp only [ite_true]
      rw [wp_bind, wp_startRegs, next_ret]
      simp only [hn, Sem.when]
      exact hQ
  rw [wp_bind]
  refine skip _ _ _ ?_
  rw [next_ret]
  refine wp_mono (fun o ho => ?_) h
  cases o <;> exact ho

/-- To prove `Covers`, walk Rattle's tree with a postcondition that finds Kraken's end. -/
theorem covers_of_wp {p : Profile} {c : X86.CpuModel} {d : Doppio.Bytes.Decoded} {i : X86.Instr} {len : Nat}
    (h : ∀ (s : Kraken.X64.MachineData) (pc : Int64) (r : Regs), Related ⟨s, pc⟩ r → Mode r → Inside p i len r →
      Wp p ⟨c, r⟩ i.dispatch { r with rip := r.rip + BitVec.ofNat 64 len } fun o =>
        ∃ o', KAllows (kraken d s pc (pc + Int64.ofNat len)) o' ∧
          SameEnd s r (match o with | .ret x => .ret x.2 | .exit x => .exit x) o') :
    Covers p c d i len := fun s pc r rel mode inside =>
  ends_iff (rattle_ends (Q := fun o => ∃ o', KAllows (kraken d s pc (pc + Int64.ofNat len)) o' ∧ SameEnd s r o o')
    mode (h s pc r rel mode inside))

end XForms
