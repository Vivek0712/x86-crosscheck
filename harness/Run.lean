import RattleSide
import KrakenSide

/-!
# Runs both models on cases and writes the groups

Input: one JSON object on a line, with `bytes` and `state` as `XCheck.line` writes them, so every record of a
result file can be run again. All other fields may be left out:

    {"bytes":"4801d8","state":{"regs":{"rax":"0x5","rbx":"0x7"},"rip":"0x401000","flags":0,
      "mem":[{"base":"0x20000","perm":"rw-","fill":0,"over":[["0x20010",255]]}]}}

`form`, `stratum`, `seed` and `case` are copied to the output. `profile` is `intel` or `amd`; without it the case
runs under both. A register that is not named is zero. In the stratum `shape` no shape choice is fixed.

Output: the lines of `XCheck.line`, in the order of the input and first Intel, then AMD. A line that cannot be read
gives a record with `error`, and the program ends with status 2.
-/

open Lean (Json)

namespace XCheck.Run

/-! ## Reading a case -/

def hexDigit (c : Char) : Except String Nat :=
  if '0' ≤ c ∧ c ≤ '9' then .ok (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then .ok (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then .ok (c.toNat - 55)
  else .error s!"not a hex digit: {c}"

def hexNat (cs : List Char) : Except String Nat :=
  if cs.isEmpty then .error "no digits" else cs.foldlM (fun n c => return 16 * n + (← hexDigit c)) 0

def readBytes : List Char → Except String (List UInt8)
  | [] => .ok []
  | ' ' :: rest => readBytes rest
  | a :: b :: rest => do return .ofNat (16 * (← hexDigit a) + (← hexDigit b)) :: (← readBytes rest)
  | [_] => .error "odd number of hex digits"

/-- A number, or text such as "0x1f" or "31". -/
def readNumber (limit : Nat) (j : Json) : Except String Nat := do
  let n ← match j with
    | .str s =>
      match s.toList with
      | '0' :: 'x' :: cs => hexNat cs
      | _ => match s.toNat? with
        | some n => pure n
        | none => throw s!"not a number: {s}"
    | _ => j.getNat?
  if n < limit then pure n else throw s!"number too large: {n}"

def read64 (j : Json) : Except String UInt64 := return .ofNat (← readNumber (2 ^ 64) j)

def field? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok .null | .error _ => none
  | .ok v => some v

def optional {α : Type} (j : Json) (k : String) (default : α) (f : Json → Except String α) :
    Except String α :=
  match field? j k with
  | none => .ok default
  | some v => (f v).mapError (s!"{k}: " ++ ·)

/-- A misspelt field must not be taken for one that was left out. -/
def onlyFields (j : Json) (allowed : List String) : Except String Unit := do
  for (k, _) in (← j.getObj?).toList do
    unless allowed.contains k do throw s!"unknown field: {k}"

def readRegs (j : Json) : Except String (Vector UInt64 16) := do
  onlyFields j regNames
  regNames.zipIdx.foldlM (init := .replicate 16 0) fun v (n, i) => do
    let x ← optional j n 0 read64
    return if h : i < 16 then v.set i x else v

def readPage (j : Json) : Except String Page := do
  onlyFields j ["base", "perm", "fill", "over"]
  let base ← read64 (← j.getObjVal? "base")
  unless base % 4096 == 0 do throw "base: not a multiple of 4096"
  let perm ← optional j "perm" "rw-" (·.getStr?)
  unless perm.length == 3 && perm.toList.all "rwx-".toList.contains do throw s!"perm: {perm}"
  let over ← optional j "over" [] fun l => do
    (← l.getArr?).toList.mapM fun x => do
      match (← x.getArr?).toList with
      | [a, b] =>
        let a ← read64 a
        unless a / 4096 == base / 4096 do throw "an address on another page"
        return (a, UInt8.ofNat (← readNumber 256 b))
      | _ => throw "not a pair"
  return { number := base / 4096, readable := perm.contains 'r', writable := perm.contains 'w'
           executable := perm.contains 'x'
           fill := .ofNat (← optional j "fill" 0 (readNumber 256)), over }

def readState (j : Json) : Except String State := do
  onlyFields j ["regs", "rip", "flags", "df", "mem"]
  return { regs := ← optional j "regs" (.replicate 16 0) readRegs
           rip := ← optional j "rip" 0x401000 read64
           flags := .ofIndex (← optional j "flags" 0 (readNumber 64))
           df := ← optional j "df" false (·.getBool?)
           mem := ← optional j "mem" [] fun l => do (← l.getArr?).toList.mapM readPage }

/-- The profile is empty if the case names none. -/
def readCase (j : Json) : Except String Case := do
  let bytes ← readBytes (← (← j.getObjVal? "bytes").getStr?).toList
  let profile ← optional j "profile" "" (·.getStr?)
  unless ["", "intel", "amd"].contains profile do throw s!"profile: {profile}"
  return { form := ← optional j "form" "" (·.getStr?), profile
           stratum := ← optional j "stratum" "" (·.getStr?)
           seed := ← optional j "seed" 0 (readNumber (2 ^ 64)), number := ← optional j "case" 0 (readNumber (2 ^ 64))
           bytes, state := ← readState (← j.getObjVal? "state") }

/-! ## Running it -/

/-- The two sides. Rattle's also gives tags. The planted-error runs can put others here. -/
structure Sides where
  kraken : Model
  rattle : X86.Vendor → Rattle.Shapes → List UInt8 → State → Reply × List String

structure Options where
  /-- Write the state and both sets for the group `same` too. -/
  full : Bool := false
  /-- Read back only the bytes that Kraken's path asked to write. RULES.md, section 2. -/
  fast : Bool := false
  /-- Fix no shape choice in any stratum. -/
  shapes : Bool := false
  limit : Nat := Rattle.budget

def Options.sides (o : Options) : Sides :=
  { kraken := if o.fast then krakenFast else kraken
    rattle := fun v sh bytes s => Rattle.rattleFull v sh bytes s o.limit }

/-- One line of output with its group. -/
structure Record where
  group : Group
  text : String

def record (o : Options) (c : Case) (k r : Reply) (tags : List String) : Record :=
  let g := compare k.result r.result
  let short := line c k r tags
  let text := if g == .same && o.full then
      match Json.parse short with
      | .ok j => ((((j.setObjVal! "state" c.state.toJson).setObjVal! "kraken" k.result.toJson).setObjVal!
          "rattle" r.result.toJson)).compress
      | .error _ => short
    else short
  ⟨g, text⟩

def runCase (sides : Sides) (o : Options) (c : Case) : List Record :=
  let k := sides.kraken c.bytes c.state
  let sh : Rattle.Shapes :=
    if o.shapes || c.stratum == "shape" then .free (c.seed * 1000003 + c.number) else .fixed
  let one (v : X86.Vendor) (name : String) : Record :=
    let (r, tags) := sides.rattle v sh c.bytes c.state
    record o { c with profile := name } k r tags
  match c.profile with
  | "intel" => [one .intel "intel"]
  | "amd" => [one .amd "amd"]
  | _ => [one .intel "intel", one .amd "amd"]

def runLine (sides : Sides) (o : Options) (number : Nat) (l : String) : Except String (List Record) :=
  match Json.parse l >>= readCase with
  | .ok c => .ok (runCase sides o c)
  | .error e => .error (Json.mkObj [("error", .str e), ("line", Lean.toJson number)]).compress

structure Counts where
  same : Nat := 0
  krakenMore : Nat := 0
  rattleMore : Nat := 0
  conflict : Nat := 0
  notCompared : Nat := 0
  errors : Nat := 0

def Counts.add (n : Counts) : Group → Counts
  | .same => { n with same := n.same + 1 }
  | .krakenAllowsMore => { n with krakenMore := n.krakenMore + 1 }
  | .rattleAllowsMore => { n with rattleMore := n.rattleMore + 1 }
  | .conflict => { n with conflict := n.conflict + 1 }
  | .notCompared _ => { n with notCompared := n.notCompared + 1 }

def Counts.text (n : Counts) : String :=
  s!"same {n.same}, kraken-allows-more {n.krakenMore}, rattle-allows-more {n.rattleMore}, \
     conflict {n.conflict}, not-compared {n.notCompared}, unreadable lines {n.errors}"

/-- Up to `n` lines that are not blank, with their numbers, and whether the input has ended. -/
partial def nextLines (h : IO.FS.Stream) (n number : Nat) (acc : Array (Nat × String)) :
    IO (Array (Nat × String) × Nat × Bool) := do
  if n == 0 then return (acc, number, false)
  let l ← h.getLine
  if l.isEmpty then return (acc, number, true)
  if l.all Char.isWhitespace then nextLines h n (number + 1) acc
  else nextLines h (n - 1) (number + 1) (acc.push (number + 1, l))

partial def loop (sides : Sides) (o : Options) (input output : IO.FS.Stream) (number : Nat) (n : Counts) :
    IO Counts := do
  let (lines, number, ended) ← nextLines input 256 number #[]
  let tasks := lines.map fun (k, l) => Task.spawn fun _ => runLine sides o k l
  let mut n := n
  for t in tasks do
    match t.get with
    | .ok rs =>
      for r in rs do
        output.putStrLn r.text
        n := n.add r.group
    | .error e =>
      output.putStrLn e
      n := { n with errors := n.errors + 1 }
  output.flush
  if ended then return n else loop sides o input output number n

def usage : String :=
  "usage: run.sh [--full] [--fast] [--shapes] [--limit N] [--out FILE] [CASES.jsonl | -]\n\
   \x20      run.sh --bytes HEX [--state JSON]      one instruction, both answers shown\n\
   --full    write the state and both sets for every case, not only where the models differ\n\
   --fast    read back only the memory that Kraken's path asked to write\n\
   --shapes  fix no choice about how an access is cut up, in any stratum\n\
   --limit   leaves of Rattle's tree to visit for one case (20000)\n\
   Input and output: one JSON object on a line. The comment at the top of harness/Run.lean has an example."

structure Args where
  options : Options := {}
  input : Option String := none
  output : Option String := none
  bytes : Option String := none
  state : String := "{\"regs\":{\"rsp\":\"0x20800\",\"rsi\":\"0x20000\"},\"mem\":[{\"base\":\"0x20000\"}]}"

def parseArgs : List String → Args → Except String Args
  | [], a => .ok a
  | "--full" :: rest, a => parseArgs rest { a with options.full := true }
  | "--fast" :: rest, a => parseArgs rest { a with options.fast := true }
  | "--shapes" :: rest, a => parseArgs rest { a with options.shapes := true }
  | "--limit" :: n :: rest, a =>
    match n.toNat? with
    | some n => parseArgs rest { a with options.limit := n }
    | none => .error s!"--limit {n}"
  | "--out" :: f :: rest, a => parseArgs rest { a with output := some f }
  | "--bytes" :: b :: rest, a => parseArgs rest { a with bytes := some b, options.full := true }
  | "--state" :: s :: rest, a => parseArgs rest { a with state := s }
  | f :: rest, a =>
    if f.startsWith "--" || a.input.isSome then .error s!"unexpected: {f}" else parseArgs rest { a with input := some f }

def main (sides : Options → Sides) (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .error e =>
    IO.eprintln s!"{e}\n{usage}"
    return 2
  | .ok a =>
    let o := a.options
    if let some b := a.bytes then
      match runLine (sides o) o 1 s!"\{\"bytes\":{(Json.str b).compress},\"state\":{a.state}}" with
      | .ok rs =>
        for r in rs do IO.println (((Json.parse r.text).toOption.map Json.pretty).getD r.text)
        return 0
      | .error e =>
        IO.println e
        return 2
    if a.input.isNone then
      IO.eprintln usage
      return 2
    let input ← match a.input with
      | some "-" | none => IO.getStdin
      | some f => return ← run a o (.ofHandle (← IO.FS.Handle.mk f .read))
    run a o input
where
  run (a : Args) (o : Options) (input : IO.FS.Stream) : IO UInt32 := do
    let output ← match a.output with
      | some f => pure (IO.FS.Stream.ofHandle (← IO.FS.Handle.mk f .write))
      | none => IO.getStdout
    let n ← loop (sides o) o input output 0 {}
    IO.eprintln n.text
    return if n.errors == 0 then 0 else 2

end XCheck.Run

def main (args : List String) : IO UInt32 := XCheck.Run.main XCheck.Run.Options.sides args
