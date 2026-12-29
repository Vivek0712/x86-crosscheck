import Common
import X86.Model
import X86.Chip.Standing
import X86.Decode.Encodable

/-!
# Rattle's side of the cross-check

`rattle vendor shapes` is an adapter of type `XCheck.Model`, and `rattleFull` is the same with tags.
It decodes with Rattle's `decode`, runs `Instr.run`, answers every request as RULES.md section 5
says, and collects the set of outcomes. It holds no meaning of any instruction of its own.

`outcomes_complete` below: if the set is marked complete, each path through the tree of requests, with
answers from `answers`, ends in an outcome of the set. What is trusted is `answers`, `startRegs`,
`coreOf`, `faultOf` and the printer.

The processor tables and the start registers are copied from `x86-user/lean/X86User/Exec`
(`PlainHost.lean`, `SystemRegs.lean`, `Load.lean`) of the Rattle x86 model, Copyright 2026 Anthropic
PBC, Apache-2.0, with the vendor made a parameter.
-/

namespace XCheck.Rattle

open X86 (Bits Gpr Regs Req Prog Choice Vendor PAddr Byte Instr)

/-! ## The processor -/

/-- `plainLeaves .manual`, for either vendor. -/
def leaves (v : Vendor) (leaf subleaf : Nat) : X86.CpuidResult :=
  if leaf == 0 then ⟨0xD#32, v.signature, v.signatureEnd.slice 32 32, v.signatureEnd.slice 0 32⟩
  else if leaf == 1 then ⟨0#32, 0#32, 0x34D83201#32, 0x789A37D#32⟩
  else if leaf == 7 then
    let features := if v == .amd then 0x800128#32 else 0x802168#32
    ⟨0#32, if subleaf == 0 then features else 0#32, 0#32, 0#32⟩
  else if leaf == 0xB then ⟨0#32, if subleaf == 0 then 1#32 else 0#32, 0#32, 0#32⟩
  else if leaf == 0xD then
    if subleaf == 0 then ⟨7#32, 832#32, 832#32, 0#32⟩
    else if subleaf == 2 then ⟨256#32, 576#32, 0#32, 0#32⟩ else ⟨0#32, 0#32, 0#32, 0#32⟩
  else if leaf == 0x80000000 then ⟨0x80000008#32, 0#32, 0#32, 0#32⟩
  else if leaf == 0x80000001 then
    ⟨0#32, 0#32, if v == .amd then 0xA1#32 else 0x21#32, 0x20100800#32⟩
  else if leaf == 0x80000008 then ⟨0x3034#32, if v == .amd then 4#32 else 0#32, 0#32, 0#32⟩
  else ⟨0#32, 0#32, 0#32, 0#32⟩

def cpu (v : Vendor) : X86.CpuModel :=
  .asReported
    { vendor := v, cpuid := leaves v, result := fun _ n _ => 0#n
      lacksMsr := fun _ => true, features := fun _ => false, vmx := .absent }

def profile (v : Vendor) : X86.Profile := v.profile

def dialect (v : Vendor) : X86.Decode.Dialect :=
  { cpu := cpu v, mode := .long64, apxEnabled := false, allSegments := false }

/-! ## The start state -/

def systemRegs : X86.SystemRegs :=
  { ldtr := .empty (.null X86.ring0), tr := ⟨.empty (.null X86.ring0), .b32⟩
    gdtr := ⟨0xFFFFFE0000001000#64, 0x37#16⟩
    idtr := ⟨0xFFFFFE0000000000#64, 0xFFF#16⟩, cpl := X86.ring3
    cr0 := .ofBits 0x80050033#64, cr2 := 0#64
    cr3 := ⟨0#12, .ofNat 40 1, false, false⟩
    -- PAE OSFXSR OSXMMEXCPT OSXSAVE
    cr4 := .ofBits 0x40620#64
    cr8 := 0#4
    xcr0 :=
      { x87 := true, sse := true, avx := true, bndregs := false, bndcsr := false, opmask := false
        zmmHi256 := false, hi16Zmm := false, pkru := false, tilecfg := false, tiledata := false
        apx := false }
    xss := 0#64, xfd := 0#64, xfdErr := 0#64
    -- SCE LME LMA NXE
    efer := .known 0xD01#64, debug := .initial
    star := .ofBits 0#64, lstar := .allOnes 64, cstar := 0#64, fmask := 0#64, kernelGsBase := 0#64
    sysenter := ⟨.null X86.ring0, 0#64, 0#64, 0#16⟩, tscAux := 0#32, tscAdjust := 0#64, pat := 6#64
    pkrs := 0#32, pasid := 0#64, userMsrCtl := 0#64
    cet := .initial, fred := .initial, uintr := .initial, virt := .initial }

/-- A value that no instruction under test would write by accident, to fill what the frame covers. -/
def marked (k : Nat) : Nat := 0x2AC3_96E1_7B2D_4F81 + k * 0x0001_0101_0101_0101

def startVec : X86.Table X86.VReg (Bits 512) :=
  (List.range 32).foldl (fun t k => t.set (.ofNat 5 k) (.ofNat 512 (marked (100 + k) ^ 8))) (.const 0#512)

def startMask : X86.Table X86.KReg (Bits 64) :=
  (List.range 8).foldl (fun t k => t.set ⟨.ofNat 3 k⟩ (.ofNat 64 (marked (200 + k)))) (.const 0#64)

/-- `rip` is that of the instruction. The parts outside the shared state hold distinct values where
the mode allows any, so that a change is seen. -/
def startRegs (s : State) : Regs :=
  { user :=
      { gpr := .ofFn fun g =>
          if h : g.number < 16 then (s.regs[g.number]).toBitVec else .ofNat 64 (marked g.number)
        rip := s.rip.toBitVec
        flags :=
          { cf := s.flags.cf, pf := s.flags.pf, af := s.flags.af, zf := s.flags.zf
            sf := s.flags.sf, of := s.flags.of, df := s.df }
        systemFlags := .ofBits 0x200#64
        cs := .flatCode64 (.ofBits 0x33#16) X86.ring3
        ss := .flatData (.ofBits 0x2B#16) X86.ring3
        es := .null X86.ring0, ds := .null X86.ring0
        fs := .null X86.ring0, gs := .null X86.ring0
        vec := startVec, mask := startMask
        x87 := .initial, mxcsr := .initial, tiles := .initial, pkru := 0#32
        ssp := .ofNat 64 (marked 300) }
    system := systemRegs
    hidden := .initial }

/-! ## The frame

Compared: r16 to r31, all of RFLAGS but the seven shared flags, the six segments, the vector and mask
registers, x87 state, MXCSR, PKRU, `ssp`, the tile configuration, `cpl`, CR0, CR2, CR3, CR4, CR8, XCR0,
XSS, XFD, XFD_ERR, EFER, the user and kernel CET controls, the MSRs held as plain words, the debug
control word, DR6, DR7, the user-interrupt words, whether the processor is bare, GIF, and the hidden
interrupt shadow, NMI block, pending breakpoint, pending bus lock, delivery and monitor.
Not compared: `ldtr`, `tr`, `gdtr`, `idtr`, `star`, `sysenter`, `fred`, the stack pointers in `cet`, the
rest of `virt`, `xrstorInfo`, the debug addresses and the rows of the tiles. -/

def segmentKey (s : X86.Segment) : List Nat :=
  [s.selector.toBits.toNat, s.base.toNat, s.limit.toNat, s.dpl.toNat, s.spareBits.toNat,
   match s.kind with
   | .unusable => 0
   | .codeSegment size r c =>
     1 + 2 * r.toNat + 4 * c.toNat +
       8 * (match size with | .code16 => 0 | .code32 => 1 | .code64 => 2 | .reserved => 3)
   | .dataSegment b w e => 64 + b.toNat + 2 * w.toNat + 4 * e.toNat]

def x87Key (x : X86.X87) : List Nat :=
  ((List.range 8).map fun k => (x.reg.get (.ofNat 3 k)).toNat) ++
  [x.shortTags.toNat, x.control.toBits.toNat, x.statusWord.toNat, x.lastOpcode.toNat, x.lastIp.toNat,
   x.lastData.toNat, x.lastCs.toNat, x.lastDs.toNat]

def systemKey (r : X86.SystemRegs) : List Nat :=
  [r.cpl.toNat, r.cr0.toBits.toNat, r.cr2.toNat, r.cr3.toBits.toNat, r.cr4.toBits.toNat, r.cr8.toNat,
   r.xcr0.toBits.toNat, r.xss.toNat, r.xfd.toNat, r.xfdErr.toNat, r.efer.toBits.toNat,
   r.cet.user.toBits.toNat, r.cet.kernel.toBits.toNat, r.lstar.toNat, r.cstar.toNat, r.fmask.toNat,
   r.kernelGsBase.toNat, r.tscAux.toNat, r.tscAdjust.toNat, r.pat.toNat, r.pkrs.toNat, r.pasid.toNat,
   r.userMsrCtl.toNat, r.debug.debugCtl.toBits.toNat, r.debug.dr6.toBits.toNat,
   r.debug.dr7.toBits.toNat, r.uintr.uirr.toNat, r.uintr.uif.toNat, r.uintr.handler.toNat,
   r.uintr.stackAdjust.toNat, r.virt.isBare.toNat, r.virt.gif.toNat]

def hiddenKey (r : X86.HiddenRegs) : List Nat :=
  [match r.interruptShadow with | .none => 0 | .sti => 1 | .movSs => 2, r.nmiBlocked.toNat,
   (r.breakpointDue != .no).toNat, r.busLockDue.toNat, r.delivering.isSome.toNat] ++ r.monitored

def flagsKey (f : X86.SystemFlags) : List Nat := [f.toBits.toNat]
def vecKey (t : X86.Table X86.VReg (Bits 512)) : List Nat := (List.range 32).map fun k => (t.get (.ofNat 5 k)).toNat
def maskKey (t : X86.Table X86.KReg (Bits 64)) : List Nat := (List.range 8).map fun k => (t.get ⟨.ofNat 3 k⟩).toNat
def mxcsrKey (m : X86.Mxcsr) : List Nat := [m.toBits.toNat]
def tilesKey (t : X86.Tiles) : List Nat := [t.config.toNat]

theorem key_of_eq {α : Type} (key : α → List Nat) {a b : α} (h : a = b) : (key a == key b) = true := by
  subst h; exact beq_self_eq_true _

/-- `sameBy key a b` is `key a == key b`. Compiled code first looks whether both are the same object, which is most
often so. It is a macro because `withPtrEq` wants to know the type. -/
local macro "sameBy" k:term:max a:term:max b:term:max : term =>
  `(withPtrEq $a $b (fun _ => $k $a == $k $b) (key_of_eq $k))

/-- What the frame covers is the same in both. -/
def sameFrame (a b : Regs) : Bool :=
  ((List.range' 16 16).all fun k => a.gpr.get (.ofNumber k) == b.gpr.get (.ofNumber k)) &&
  (sameBy flagsKey a.systemFlags b.systemFlags) &&
  (X86.Seg.all.all fun s => sameBy segmentKey (a.segment s) (b.segment s)) &&
  (sameBy vecKey a.vec b.vec) &&
  (sameBy maskKey a.mask b.mask) &&
  (sameBy x87Key a.x87 b.x87) &&
  (sameBy mxcsrKey a.mxcsr b.mxcsr) &&
  (sameBy tilesKey a.tiles b.tiles) &&
  a.pkru == b.pkru && a.ssp == b.ssp &&
  (sameBy systemKey a.system b.system) && (sameBy hiddenKey a.hidden b.hidden)

/-! ## Answers to requests -/

/-- Choices about how one access is cut up, ordered or repeated. RULES.md, section 5. -/
def isShape : Choice → Bool
  | .tearInLine | .tearUnpromised | .tearInsideLine | .storeTearsMidLine | .tearInsideWord
  | .tearIntoBytes | .loadsReorder | .storesReorder | .accessesReorder | .linesTranslatedApart
  | .pagesTranslatedTwice | .laterFaultFirst | .rmwTranslatesTwice | .partialStoreOnFault => true
  | _ => false

inductive Shapes
  /-- Shape choices are answered "no" where the profile admits it. -/
  | fixed
  /-- No choice is fixed. Beyond the budget, 200 random paths from this seed are added. -/
  | free (seed : Nat)
  deriving Repr

def Shapes.areFixed : Shapes → Bool
  | .fixed => true
  | .free _ => false

/-- The answers to a choice. An undefined result always gets "yes" as well, which puts in every value
of the processor's own function. -/
def choices (p : X86.Profile) (sh : Shapes) (d : Choice) : List Bool :=
  let open_ := match d with | .free _ => true | _ => false
  if sh.areFixed && isShape d && (p d).admits false then [false]
  else [false, true].filter fun b => (p d).admits b || (open_ && b)

/-- A shape choice that the profile leaves open was answered "no" only. -/
def fixes (p : X86.Profile) (sh : Shapes) : Req → Bool
  | .choice d => sh.areFixed && isShape d && (p d).admits false && (p d).admits true
  | _ => false

/-- Bytes written so far, latest first. -/
abbrev Writes := List (UInt64 × UInt8)

def byteNow (m : Mem) (w : Writes) (a : PAddr) : Option Byte :=
  let a := UInt64.ofNat a
  ((w.lookup a).or (m.byte? a)).map (·.toBitVec)

def readNow (m : Mem) (w : Writes) (loc : X86.Loc) : Option loc.Value :=
  (loc.mapM (byteNow m w)).map fun bs => Bits.ofBytes _ bs

def write (w : Writes) (bytes : X86.Bytes) : Writes :=
  bytes.foldl (fun w x => (UInt64.ofNat x.1, ⟨x.2⟩) :: w) w

/-- Every address is mapped to itself. -/
def translate (m : Mem) (la : Bits 64) (kind : X86.AccessKind) : X86.Translation :=
  match m.page? ⟨la⟩ with
  | none => .pageFault .notPresent
  | some p =>
    let ok := match kind with
      | .read => p.readable
      | .write => p.writable
      | .execute => p.executable
      | .shadowRead | .shadowWrite => false
    if ok then .ok la.toNat else .pageFault .permissions

inductive Answers (α : Type)
  /-- Each answer with the writes after it. -/
  | all (l : List (α × Writes))
  | refused (why : Skip) (note : String)

/-- RULES.md, section 5, "How requests are answered". -/
def answers (p : X86.Profile) (sh : Shapes) (m : Mem) (w : Writes) : (q : Req) → Answers q.Ans
  | .choice d => .all ((choices p sh d).map (·, w))
  | .any b =>
    if b ≤ 64 then .all ((List.range (b + 1)).map (·, w))
    else .refused .tooWide s!"any number up to {b}"
  | .translate la acc => .all [(translate m la acc.kind, w)]
  | .load loc =>
    match readNow m w loc with
    | some v => .all [(v, w)]
    | none => .refused .outsideRules "load from an address that is not mapped"
  | .store _ bytes => .all [((), write w bytes)]
  | .rmw _ loc f =>
    match readNow m w loc with
    | some v => .all [(v, write w (loc.place (f v)))]
    | none => .refused .outsideRules "update of an address that is not mapped"
  | .fence _ => .all [((), w)]
  | .changeTlb _ => .all [((), w)]
  | .persist _ => .all [((), w)]
  | .translatePhysical _ _ => .refused .unimplemented "request translatePhysical"
  | .fetch _ => .refused .unimplemented "request fetch"
  | .readApic => .refused .unimplemented "request readApic"
  | .writeApic _ => .refused .unimplemented "request writeApic"
  | .platform _ => .refused .unimplemented "request platform"
  | .virt _ => .refused .unimplemented "request virt"

/-! ## Walking the tree -/

inductive Leaf
  | next (r : Regs) (w : Writes)
  | exit (x : X86.Exit)
  | refused (why : Skip) (note : String)

/-- What one end of a path adds to the set. -/
inductive Effect
  | state (c : Core) (f : Flags)
  | fault (f : Fault) (tag : String)
  | stuck
  | refused (why : Skip) (note : String)

def coreOf (m : Mem) (frame : Regs) (r : Regs) (w : Writes) : Core :=
  { regs := .ofFn fun i => ⟨r.gpr.get (.ofNumber i.val)⟩
    rip := ⟨r.rip⟩
    df := r.flags.df
    changed := changedBytes m w.reverse
    frameKept := sameFrame r frame }

def flagsOf (f : X86.Flags) : Flags := ⟨f.cf, f.pf, f.af, f.zf, f.sf, f.of⟩

/-- RULES.md, section 3. The tag tells the kinds of memory fault apart. -/
def faultOf : X86.Exception → Fault × String
  | .divideError => (.divide, "rattle-de")
  | .pageFault _ _ _ => (.memory, "rattle-pf")
  | .stackFault _ => (.memory, "rattle-ss")
  | .generalProtection ⟨.none, _⟩ => (.memory, "rattle-gp")
  | .generalProtection _ => (.other "generalProtection", "rattle-gp-code")
  | .debug _ => (.other "debug", "rattle-db")
  | .boundRange => (.other "boundRange", "rattle-br")
  | .invalidOpcode => (.other "invalidOpcode", "rattle-ud")
  | .deviceNotAvailable => (.other "deviceNotAvailable", "rattle-nm")
  | .xfd _ => (.other "xfd", "rattle-nm")
  | .doubleFault => (.other "doubleFault", "rattle-df")
  | .invalidTss _ => (.other "invalidTss", "rattle-ts")
  | .segmentNotPresent _ => (.other "segmentNotPresent", "rattle-np")
  | .x87Error => (.other "x87Error", "rattle-mf")
  | .alignmentCheck _ => (.other "alignmentCheck", "rattle-ac")
  | .simdError => (.other "simdError", "rattle-xm")
  | .virtualization => (.other "virtualization", "rattle-ve")
  | .controlProtection _ => (.other "controlProtection", "rattle-cp")

def Leaf.effect (m : Mem) (frame : Regs) : Leaf → Effect
  | .next r w => .state (coreOf m frame r w) (flagsOf r.flags)
  | .exit (.raise e) => .fault (faultOf e).1 (faultOf e).2
  | .exit (.stuck _) => .stuck
  | .exit (.stop _) => .refused .unimplemented "stop"
  | .exit .resume => .refused .unimplemented "resume"
  | .refused why note => .refused why note

structure Acc where
  nexts : List Next := []
  faults : List Fault := []
  /-- Leaves that may still be visited. -/
  left : Nat
  /-- Some path was not followed. -/
  over : Bool := false
  stuck : Bool := false
  refused : Option (Skip × String) := none
  /-- A shape choice was answered "no" only. -/
  fixed : Bool := false
  tags : List String := []

def Acc.apply (a : Acc) : Effect → Acc
  | .state c f => { a with nexts := addNext c (flagBit f) a.nexts }
  | .fault f tag =>
    { a with
      faults := if a.faults.contains f then a.faults else f :: a.faults
      tags := if a.tags.contains tag then a.tags else tag :: a.tags }
  | .stuck => { a with stuck := true }
  | .refused why note => { a with refused := a.refused.or (some (why, note)) }

section Walk
variable (p : X86.Profile) (sh : Shapes) (m : Mem) (frame : Regs)

def Acc.leaf (a : Acc) (l : Leaf) : Acc :=
  if a.left = 0 then { a with over := true }
  else { a with left := a.left - 1 }.apply (l.effect m frame)

/-- Visit every path, until the budget is spent. -/
def walk : Prog Regs → Writes → Acc → Acc
  | .ret r, w, a => a.leaf m frame (.next r w)
  | .exit x, _, a => a.leaf m frame (.exit x)
  | .ask q k, w, a =>
    if a.left = 0 then { a with over := true } else
    let a := if fixes p sh q then { a with fixed := true } else a
    match answers p sh m w q with
    | .refused why note => a.leaf m frame (.refused why note)
    | .all l => l.foldl (fun a x => walk (k x.1) x.2 a) a

def nextRandom (g : Nat) : Nat := (g * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- One random path. Only the budget is not looked at. -/
def randomPath : Prog Regs → Writes → (rand : Nat) → Acc → Acc
  | .ret r, w, _, a => a.apply (Leaf.effect m frame (.next r w))
  | .exit x, _, _, a => a.apply (Leaf.effect m frame (.exit x))
  | .ask q k, w, g, a =>
    match answers p sh m w q with
    | .refused why note => a.apply (.refused why note)
    | .all l =>
      let g := nextRandom g
      match l[g / 2 ^ 32 % l.length]? with
      | some x => randomPath (k x.1) x.2 g a
      | none => a

def randomPaths (t : Prog Regs) (count : Nat) (seed : Nat) (a : Acc) : Acc :=
  ((List.range count).foldl (fun (x : Nat × Acc) _ =>
    (nextRandom x.1, randomPath p sh m frame t [] (nextRandom (x.1 + 1)) x.2)) (seed, a)).2

end Walk

def Acc.outcomes (a : Acc) : Outcomes := ⟨a.nexts, a.faults, !(a.over || a.stuck)⟩

/-- RULES.md, section 5, "Budget". -/
def budget : Nat := 20000

/-- What `startRegs` becomes once the instruction has been fetched. -/
def fetched (s : State) (length : Nat) : Regs :=
  let r := startRegs s
  { r with rip := r.rip + .ofNat 64 length }

/-- `Sem.run`, with the registers from before the fetch as those that a fault restores, as in Rattle's
own instruction cycle. -/
def tree (v : Vendor) (i : Instr) (length : Nat) (s : State) : Prog Regs :=
  (i.run ⟨cpu v, startRegs s⟩ (fetched s length)).bind fun x => .ret x.2

/-! ## Decoding -/

/-- The instruction at the front of the bytes and its length. A choice is not followed. -/
def decodeFront : X86.Decode.Parser Instr → List Byte → Nat → Except String (Instr × Nat)
  | .ret i, _, n => .ok (i, n)
  | .next k, b :: rest, n => decodeFront (k b) rest (n + 1)
  | .next _, [], _ => .error "bytes end inside the instruction"
  | .invalid, _, _ => .error "invalid"
  | .tooLong, _, _ => .error "too long"
  | .unmodelled, _, _ => .error "unmodelled"
  | .mayReject _ _, _, _ => .error "decodes only on some processors"
  | .reserved _ _, _, _ => .error "decodes only on some processors"

/-- `decodeFront` is Rattle's `decodeBytes` on the bytes that it takes. -/
theorem decodeFront_eq {q : X86.Decode.Parser Instr} {bs : List Byte} {n k : Nat} {i : Instr}
    (h : decodeFront q bs n = .ok (i, k)) : n ≤ k ∧ q.run (bs.take (k - n)) = some i := by
  induction bs generalizing q n with
  | nil =>
    cases q <;> simp [decodeFront] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [X86.Decode.Parser.run]
  | cons b rest ih =>
    cases q <;> simp [decodeFront] at h
    case ret =>
      obtain ⟨rfl, rfl⟩ := h
      simp [X86.Decode.Parser.run]
    case next f =>
      obtain ⟨h1, h2⟩ := ih h
      refine ⟨by omega, ?_⟩
      obtain ⟨d, hd⟩ : ∃ d, k - n = d + 1 := ⟨k - n - 1, by omega⟩
      have : k - (n + 1) = d := by omega
      rw [this] at h2
      rw [hd, List.take_succ_cons]
      simpa [X86.Decode.Parser.run] using h2

def decodeAt (v : Vendor) (bytes : List UInt8) : Except String (Instr × Nat) :=
  decodeFront (X86.decode (dialect v)) (bytes.map (·.toBitVec)) 0

theorem decodeAt_eq {v : Vendor} {bytes : List UInt8} {i : Instr} {k : Nat}
    (h : decodeAt v bytes = .ok (i, k)) :
    X86.decodeBytes (dialect v) ((bytes.take k).map (·.toBitVec)) = some i := by
  have := (decodeFront_eq h).2
  simpa [X86.decodeBytes, List.map_take] using this

/-! ## The search leaves nothing out and adds nothing -/

/-- `l` ends a path through the tree, with answers from `answers`. -/
inductive Path (p : X86.Profile) (sh : Shapes) (m : Mem) : Prog Regs → Writes → Leaf → Prop
  | ret (r : Regs) (w : Writes) : Path p sh m (.ret r) w (.next r w)
  | exit (x : X86.Exit) (w : Writes) : Path p sh m (.exit x) w (.exit x)
  | refused {q : Req} {k : q.Ans → Prog Regs} {w : Writes} {why : Skip} {note : String}
      (h : answers p sh m w q = .refused why note) : Path p sh m (.ask q k) w (.refused why note)
  | ask {q : Req} {k : q.Ans → Prog Regs} {w : Writes} {l : List (q.Ans × Writes)}
      {x : q.Ans × Writes} {leaf : Leaf} (h : answers p sh m w q = .all l) (hx : x ∈ l)
      (rest : Path p sh m (k x.1) x.2 leaf) : Path p sh m (.ask q k) w leaf

/-- What an end of a path adds is in the set. -/
def Acc.Has (a : Acc) : Effect → Prop
  | .state c f => a.outcomes.Allows c f.index
  | .fault f _ => f ∈ a.outcomes.faults
  | .stuck => a.stuck = true
  | .refused _ _ => a.refused.isSome = true

theorem flagBit_iff (f g : Flags) : (flagBit f).getLsbD g.index = true ↔ g = f := by
  obtain ⟨a, b, c, d, e, h⟩ := f
  obtain ⟨a', b', c', d', e', h'⟩ := g
  revert a b c d e h a' b' c' d' e' h'
  decide +kernel

theorem addNext_allows (c c' : Core) (b : BitVec 64) (i : Nat) (l : List Next) :
    (∃ n ∈ addNext c b l, n.core = c' ∧ n.flags.getLsbD i = true) ↔
      (c = c' ∧ b.getLsbD i = true) ∨ ∃ n ∈ l, n.core = c' ∧ n.flags.getLsbD i = true := by
  induction l with
  | nil => simp [addNext]
  | cons n rest ih =>
    unfold addNext
    split
    next h =>
      subst h
      simp only [List.mem_cons, exists_eq_or_imp, BitVec.getLsbD_or, Bool.or_eq_true]
      grind
    next h =>
      simp only [List.mem_cons, exists_eq_or_imp, ih]
      grind

theorem has_apply (a : Acc) (e : Effect) : (a.apply e).Has e := by
  cases e with
  | state c f => exact (addNext_allows c c _ _ _).2 (.inl ⟨rfl, (flagBit_iff f f).2 rfl⟩)
  | fault f tag =>
    simp only [Acc.apply, Acc.Has, Acc.outcomes]
    split <;> simp_all
  | stuck => rfl
  | refused why note =>
    simp only [Acc.apply, Acc.Has]
    cases a.refused <;> rfl

theorem has_mono (a : Acc) (e e' : Effect) (h : a.Has e) : (a.apply e').Has e := by
  cases e <;> cases e' <;> simp_all [Acc.apply, Acc.Has, Acc.outcomes, Outcomes.Allows]
  · rename_i c f c' f'
    exact (addNext_allows c' c _ _ _).2 (.inr h)
  · split <;> simp_all

/-- `b` was reached from `a`: it has no less, and has not forgotten that it left something out. -/
def Acc.Le (a b : Acc) : Prop := (b.over = false → a.over = false) ∧ ∀ e, a.Has e → b.Has e

theorem Acc.Le.rfl {a : Acc} : a.Le a := ⟨id, fun _ => id⟩

theorem Acc.Le.trans {a b c : Acc} (h : a.Le b) (h' : b.Le c) : a.Le c :=
  ⟨fun x => h.1 (h'.1 x), fun e x => h'.2 e (h.2 e x)⟩

section
variable {p : X86.Profile} {sh : Shapes} {m : Mem} {frame : Regs}

theorem has_congr {a b : Acc} (h1 : a.nexts = b.nexts) (h2 : a.faults = b.faults)
    (h3 : a.stuck = b.stuck) (h4 : a.refused = b.refused) (e : Effect) : a.Has e → b.Has e := by
  cases e <;> simp_all [Acc.Has, Acc.outcomes, Outcomes.Allows]

theorem apply_over (a : Acc) (e : Effect) : (a.apply e).over = a.over := by cases e <;> rfl

theorem le_leaf (a : Acc) (l : Leaf) : a.Le (a.leaf m frame l) := by
  unfold Acc.leaf
  split
  · exact ⟨fun h => absurd h (by simp), fun e => has_congr rfl rfl rfl rfl e⟩
  · refine ⟨fun h => ?_, fun e h => has_mono _ _ _ (has_congr (a := a) rfl rfl rfl rfl e h)⟩
    rwa [apply_over] at h

theorem has_leaf (a : Acc) (l : Leaf) (h : (a.leaf m frame l).over = false) :
    (a.leaf m frame l).Has (l.effect m frame) := by
  unfold Acc.leaf at h ⊢
  split at h
  · simp at h
  · next hn => simp only [hn, ↓reduceIte]; exact has_apply _ _

theorem le_foldl {α : Type} (f : Acc → α → Acc) (l : List α) (h : ∀ x (a : Acc), a.Le (f a x)) (a : Acc) :
    a.Le (l.foldl f a) := by
  induction l generalizing a with
  | nil => exact .rfl
  | cons x rest ih => exact (h x a).trans (ih _)

theorem le_fixed (a : Acc) (b : Bool) : a.Le (if b then { a with fixed := true } else a) := by
  split
  · exact ⟨id, fun e => has_congr rfl rfl rfl rfl e⟩
  · exact .rfl

theorem le_walk (t : Prog Regs) (w : Writes) (a : Acc) : a.Le (walk p sh m frame t w a) := by
  induction t generalizing w a with
  | ret r => exact le_leaf _ _
  | exit x => exact le_leaf _ _
  | ask q k ih =>
    unfold walk
    split
    · exact ⟨fun h => absurd h (by simp), fun e => has_congr rfl rfl rfl rfl e⟩
    · refine (le_fixed a (fixes p sh q)).trans ?_
      generalize (if fixes p sh q = true then { a with fixed := true } else a) = b
      dsimp only
      cases answers p sh m w q with
      | refused why note => exact le_leaf _ _
      | all l =>
        exact le_foldl (fun a x => walk p sh m frame (k x.1) x.2 a) l (fun x a => ih x.1 x.2 a) _

/-- If the search did not run out of its budget, the end of every path is in the set. -/
theorem walk_complete (t : Prog Regs) (w : Writes) (a : Acc)
    (done : (walk p sh m frame t w a).over = false) (leaf : Leaf) (path : Path p sh m t w leaf) :
    (walk p sh m frame t w a).Has (leaf.effect m frame) := by
  induction path generalizing a with
  | ret r w => exact has_leaf _ _ done
  | exit x w => exact has_leaf _ _ done
  | @refused q k w why note h =>
    unfold walk at done ⊢
    split at done
    · simp at done
    · next hn =>
      simp only [hn, ↓reduceIte]
      simp only [h] at done ⊢
      exact has_leaf _ _ done
  | @ask q k w l x leaf h hx rest ih =>
    unfold walk at done ⊢
    split at done
    · simp at done
    · next hn =>
      simp only [hn, ↓reduceIte]
      simp only [h] at done ⊢
      generalize (if fixes p sh q = true then { a with fixed := true } else a) = b at done ⊢
      clear h
      induction l generalizing b with
      | nil => simp at hx
      | cons y ys ihl =>
        simp only [List.foldl_cons] at done ⊢
        rcases List.mem_cons.1 hx with rfl | hx
        · have mono := le_foldl (fun a x => walk p sh m frame (k x.1) x.2 a) ys
            (fun x a => le_walk _ _ _) (walk p sh m frame (k x.1) x.2 b)
          exact mono.2 _ (ih b (mono.1 done))
        · exact ihl hx _ done

/-- The set holds only what it held before and ends of paths. -/
theorem leaf_sound (a : Acc) (l : Leaf) (e : Effect) (h : (a.leaf m frame l).Has e) :
    a.Has e ∨ (∃ why note, l.effect m frame = .refused why note) ∨ l.effect m frame = e ∨
      ∃ f t t', l.effect m frame = .fault f t ∧ e = .fault f t' := by
  unfold Acc.leaf at h
  split at h
  · exact .inl (has_congr rfl rfl rfl rfl e h)
  · generalize l.effect m frame = e' at h ⊢
    cases e <;> cases e' <;> simp_all [Acc.apply, Acc.Has, Acc.outcomes, Outcomes.Allows]
    · rename_i c f c' f'
      rcases (addNext_allows c' c _ _ _).1 h with ⟨hc, hf⟩ | h
      · exact .inr ⟨hc, ((flagBit_iff _ _).1 hf).symm⟩
      · exact .inl h
    · split at h
      · exact .inl h
      · rcases List.mem_cons.1 h with h | h
        · subst h; exact .inr (.inr rfl)
        · exact .inl h

/-- Every end state and fault in the set is the end of some path, if it was not there before. -/
theorem walk_sound (t : Prog Regs) (w : Writes) (a : Acc) (e : Effect)
    (he : match e with | .state _ _ | .fault _ _ => True | _ => False)
    (h : (walk p sh m frame t w a).Has e) :
    a.Has e ∨ ∃ leaf, Path p sh m t w leaf ∧ (leaf.effect m frame = e ∨
      ∃ f t t', leaf.effect m frame = .fault f t ∧ e = .fault f t') := by
  have one (a : Acc) (l : Leaf) (h : (a.leaf m frame l).Has e) : a.Has e ∨ (l.effect m frame = e ∨
      ∃ f t t', l.effect m frame = .fault f t ∧ e = .fault f t') := by
    rcases leaf_sound a l e h with h | ⟨why, note, h'⟩ | h
    · exact .inl h
    · unfold Acc.leaf at h
      split at h
      · exact .inl (has_congr rfl rfl rfl rfl e h)
      · rw [h'] at h
        cases e <;> simp at he <;> exact .inl h
    · exact .inr h
  induction t generalizing w a with
  | ret r => exact (one a _ h).imp id fun h => ⟨_, .ret r w, h⟩
  | exit x => exact (one a _ h).imp id fun h => ⟨_, .exit x w, h⟩
  | ask q k ih =>
    unfold walk at h
    split at h
    · exact .inl (has_congr rfl rfl rfl rfl e h)
    · have back (a : Acc) (b : Bool) (h : (if b then { a with fixed := true } else a).Has e) :
          a.Has e := by
        split at h
        · exact has_congr rfl rfl rfl rfl e h
        · exact h
      dsimp only at h
      split at h
      · next why note hr =>
        rcases one _ _ h with h | h
        · exact .inl (back _ _ h)
        · exact .inr ⟨_, .refused hr, h⟩
      · next l hl =>
        have key : ∀ (ys : List (q.Ans × Writes)) (b : Acc), (∀ y ∈ ys, y ∈ l) →
            (ys.foldl (fun a x => walk p sh m frame (k x.1) x.2 a) b).Has e →
            b.Has e ∨ ∃ leaf, Path p sh m (.ask q k) w leaf ∧ (leaf.effect m frame = e ∨
              ∃ f t t', leaf.effect m frame = .fault f t ∧ e = .fault f t') := by
          intro ys
          induction ys with
          | nil => exact fun b _ h => .inl h
          | cons y ys ihl =>
            intro b sub h
            rcases ihl _ (fun z hz => sub z (List.mem_cons_of_mem _ hz)) h with h | h
            · rcases ih y.1 y.2 b h with h | ⟨leaf, path, h⟩
              · exact .inl h
              · exact .inr ⟨leaf, .ask hl (sub y (List.mem_cons_self ..)) path, h⟩
            · exact .inr h
        exact (key l _ (fun _ h => h) h).imp (back _ _) id

end

/-! ## The decoded text. RULES.md, section 8, and notes/TEXT-FORM.md -/

open X86.Insn

def gprText (size : X86.Size) (g : Gpr) : String :=
  let n := g.number
  let name := if n < 16 then regNames[n]! else s!"r{n}"
  let two := ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"][n]?
  match size, two with
  | .b64, _ => name
  | .b32, some t => "e" ++ t
  | .b32, none => name ++ "d"
  | .b16, some t => t
  | .b16, none => name ++ "w"
  | .b8, some t => (["al", "cl", "dl", "bl"][n]?).getD (t ++ "l")
  | .b8, none => name ++ "b"

def regText : {size : X86.Size} → Reg size → String
  | size, .low g => gprText size g
  | _, .high .ah => "ah"
  | _, .high .ch => "ch"
  | _, .high .dh => "dh"
  | _, .high .bh => "bh"

def segText : X86.Seg → String
  | .es => "es" | .cs => "cs" | .ss => "ss" | .ds => "ds" | .fs => "fs" | .gs => "gs"

/-- The segment that an address names without a prefix. -/
def plainSeg (a : Address) : X86.Seg :=
  match a.origin with
  | .regs (some .rsp) _ | .regs (some .rbp) _ => .ss
  | _ => .ds

/-- A segment that is not the usual one, or an address that is not 64 bits wide, is shown in front. -/
def addrText (a : Address) : String :=
  let front := match a.origin with
    | .rip => "rip"
    | .regs base index =>
      let b := (base.map (gprText .b64)).getD ""
      let i := (index.map fun x => (if b == "" then "" else "+") ++
        s!"{gprText .b64 x.reg}*{2 ^ x.scale.shift}").getD ""
      b ++ i
  let d := a.disp.toInt
  let disp := if front == "" then toString d
    else if d == 0 then "" else if d < 0 then toString d else s!"+{d}"
  let seg := if a.seg == plainSeg a then "" else segText a.seg ++ ":"
  let width := if a.addressSize == .b64 then "" else s!"addr{a.width} "
  s!"{width}{seg}[{front}{disp}]"

def immText {n : Nat} (v : Bits n) : String := hex (UInt64.ofNat v.toNat)

def relText (offset : Bits 64) : String := s!"rel={offset.toInt}"

variable {size : X86.Size}

def rmText : RegMem size → String
  | .reg r => regText r
  | .mem a => addrText a

def riText : RegImm size → String
  | .reg r => regText r
  | .imm v => immText v

def rmiText : RegMemImm size → String
  | .reg r => regText r
  | .mem a => addrText a
  | .imm v => immText v

def twoText : TwoOperands size → String
  | .reg a b => s!"{regText a}, {rmiText b}"
  | .mem a b => s!"{addrText a}, {riText b}"

def lockText : Lock → String
  | .unlocked => ""
  | .locked => "lock "

def rmwText : RmwDest size → String
  | .reg r => regText r
  | .mem l a => lockText l ++ addrText a

def countText : ShiftCount → String
  | .cl => "cl"
  | .imm k => immText k

def condText : Cond → String
  | .overflow => "o" | .noOverflow => "no" | .below => "c" | .aboveOrEqual => "nc" | .equal => "z"
  | .notEqual => "nz" | .belowOrEqual => "be" | .above => "a" | .negative => "s" | .nonNegative => "ns"
  | .parityEven => "p" | .parityOdd => "np" | .less => "l" | .greaterOrEqual => "ge"
  | .lessOrEqual => "le" | .greater => "g"

/-- Every instruction outside Doppio's families prints as this, which no other text equals. -/
def otherText : String := "outside the forms"

def aluText (name : String) (size : X86.Size) : Ndd (RmwOperands size) (TwoOperands size) → String
  | .inPlace (.reg a b) => s!"{name}.{size.bits} {regText a}, {rmiText b}"
  | .inPlace (.mem l a b) => s!"{name}.{size.bits} {lockText l}{addrText a}, {riText b}"
  | .into _ _ => otherText

def oneText (name : String) (size : X86.Size) : Ndd (RmwDest size) (RegMem size) → String
  | .inPlace a => s!"{name}.{size.bits} {rmwText a}"
  | .into _ _ => otherText

def text : Instr → String
  | .move (.mov size p) => s!"mov.{size.bits} {twoText p}"
  | .move (.extend sign size dst from_ src) =>
    let name := match sign with | .unsigned => "movzx" | .signed => "movsx"
    s!"{name}.{size.bits}.{from_.size.bits} {gprText size.size dst}, {rmText src}"
  | .move (.bswap size dst) => s!"bswap.{size.bits} {gprText size.size dst}"
  | .move (.lea size dst src) => s!"lea.{size.bits} {gprText size.size dst}, {addrText src}"
  | .move (.cmovcc c size (.inPlace dst) src) =>
    s!"cmov{condText c}.{size.bits} {gprText size.size dst}, {rmText src}"
  | .exchange (.xchg size (.reg a) b) =>
    let key : Reg size → Nat := fun
      | .low g => 2 * g.number
      | .high h => 2 * h.gpr.number + 1
    let (a, b) := if key b < key a then (b, a) else (a, b)
    s!"xchg.{size.bits} {regText a}, {regText b}"
  | .exchange (.xchg size (.mem a) b) => s!"xchg.{size.bits} {addrText a}, {regText b}"
  | .stack (.push size src) => s!"push.{size.bits} {rmiText src}"
  | .stack (.pop size dst) => s!"pop.{size.bits} {rmText dst}"
  | .arithmetic (.alu op size p .set) =>
    let name := match op with
      | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .xor => "xor"
    aluText name size p
  | .arithmetic (.withCarry op size p) =>
    aluText (match op with | .adc => "adc" | .sbb => "sbb") size p
  | .arithmetic (.unary op size p .set) =>
    oneText (match op with | .inc => "inc" | .dec => "dec" | .neg => "neg") size p
  | .arithmetic (.not size p) => oneText "not" size p
  | .arithmetic (.cmp size p) => s!"cmp.{size.bits} {twoText p}"
  | .arithmetic (.test size a b) => s!"test.{size.bits} {rmText a}, {riText b}"
  | .arithmetic (.mul .unsigned size src .set) => s!"mul.{size.bits} {rmText src}"
  | .arithmetic (.div .unsigned size src .set) => s!"div.{size.bits} {rmText src}"
  | .arithmetic (.imul size (.inPlace dst) src .set) =>
    s!"imul.{size.bits} {gprText size.size dst}, {rmText src}"
  | .arithmetic (.imulImm size dst src factor .set) =>
    s!"imul.{size.bits} {gprText size.size dst}, {rmText src}, {immText factor}"
  | .shift (.shift op size (.inPlace dst) count .set) =>
    let name := match op with
      | .shl => "shl" | .shr => "shr" | .sar => "sar" | .rol => "rol" | .ror => "ror"
    s!"{name}.{size.bits} {rmText dst}, {countText count}"
  | .bitOps (.scan .high size dst src) => s!"bsr.{size.bits} {gprText size.size dst}, {rmText src}"
  | .bitOps (.setcc c dst) => s!"set{condText c}.8 {rmText dst}"
  | .branch (.jcc c .b64 offset) => s!"j{condText c} {relText offset}"
  | .branch (.jmp .b64 offset) => s!"jmp {relText offset}"
  | .branch (.call .b64 offset) => s!"call {relText offset}"
  | .branch (.ret .b64 0#16) => "ret"
  | .cache (.prefetch .t0 a) => s!"prefetcht0 {addrText a}"
  | .far .syscall => "syscall"
  | _ => otherText

/-! ## The adapter -/

/-- The conditions that hold in every stratum, as on Kraken's side: the direction flag is clear, and no
page is listed twice or lies outside the address space. -/
def stateOk (s : State) : Bool :=
  !s.df && s.mem.all (·.number < 0x10000000000000) &&
    (s.mem.map (·.number)).eraseDups.length == s.mem.length

/-- The search from one state. -/
def search (v : Vendor) (sh : Shapes) (i : Instr) (length : Nat) (s : State)
    (limit : Nat := budget) : Acc :=
  let frame := startRegs s
  let t := tree v i length s
  let a := walk (profile v) sh s.mem frame t [] { left := limit }
  match sh with
  | .free seed => if a.over then randomPaths (profile v) sh s.mem frame t 200 seed a else a
  | .fixed => a

def resultOf (a : Acc) : Result :=
  match a.refused with
  | some (why, note) => .notCompared why note
  | none =>
    if a.stuck && a.nexts.isEmpty && a.faults.isEmpty then .notCompared .unimplemented "stuck"
    else .allowed a.outcomes

/-- The reply and the tags that `Common.tagsOf` does not know. -/
def rattleFull (v : Vendor) (sh : Shapes) (bytes : List UInt8) (s : State) (limit : Nat := budget) :
    Reply × List String :=
  match decodeAt v (bytes.take 15) with
  | .error e => (⟨none, 0, .notCompared .undecodable e⟩, [])
  | .ok (i, n) =>
    let skip (why : Skip) (note : String) := (⟨some (text i), n, .notCompared why note⟩, [])
    if !stateOk s then skip .outsideRules "direction flag set, or a page twice or out of range"
    else match i with
    | .far .syscall => skip .syscall "enters the kernel"
    | _ =>
      let a := search v sh i n s limit
      (⟨some (text i), n, resultOf a⟩,
        a.tags.reverse ++ (if a.fixed then ["shape-fixed"] else []) ++
        (if a.over then ["rattle-budget"] else []) ++ (if a.stuck then ["rattle-stuck"] else []))

/-- **A set marked complete holds the end of every path through Rattle's tree**, and only ends of paths
(`walk_sound`). -/
theorem outcomes_complete {v : Vendor} {i : Instr} {length : Nat} {s : State} {limit : Nat}
    {o : Outcomes} (h : resultOf (search v .fixed i length s limit) = .allowed o)
    (c : o.complete = true) (leaf : Leaf)
    (path : Path (profile v) .fixed s.mem (tree v i length s) [] leaf) :
    match leaf.effect s.mem (startRegs s) with
    | .state core f => o.Allows core f.index
    | .fault f _ => f ∈ o.faults
    | .stuck | .refused _ _ => False := by
  have all := walk_complete (frame := startRegs s) (tree v i length s) []
    { left := limit } (leaf := leaf) (path := path)
  simp only [search] at h
  generalize walk (profile v) .fixed s.mem (startRegs s) (tree v i length s) []
    { left := limit } = a at h all
  unfold resultOf at h
  split at h
  · simp at h
  · next hr =>
    split at h
    · simp at h
    · simp only [Result.allowed.injEq] at h
      subst h
      simp only [Acc.outcomes, Bool.not_eq_true', Bool.or_eq_false_iff] at c
      have := all c.1
      revert this
      cases leaf.effect s.mem (startRegs s) <;> simp_all [Acc.Has, Acc.outcomes, Outcomes.Allows]

end Rattle

/-- Rattle as a `Model`, with the shape choices fixed. -/
def rattle (v : X86.Vendor) : Model := fun bytes s => (Rattle.rattleFull v .fixed bytes s).1

/-- Rattle with no choice fixed. `seed` is for the random paths beyond the budget. -/
def rattleShapes (v : X86.Vendor) (seed : Nat) : Model :=
  fun bytes s => (Rattle.rattleFull v (.free seed) bytes s).1

end XCheck
