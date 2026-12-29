import RunLib

/-! usage: bench CASES.jsonl REPEATS    one thread. Reads all cases first, then times each model on them.
Prints CSV: mode, repeat, form, cases, nanoseconds. Reading and printing of records are not in these times. -/

open Lean (Json)
namespace XCheck.Bench

def size (r : Reply) : Nat := match r.result with | .allowed o => o.nexts.length + o.faults.length | _ => 0

/-- Not inlined, so that the work stays between the two readings of the clock. -/
@[noinline] def one (mode : String) (c : Case) : BaseIO Nat := do
  let rattle v := size (Rattle.rattleFull v .fixed c.bytes c.state).1
  match mode with
  | "kraken-full" => return size (kraken c.bytes c.state)
  | "kraken-fast" => return size (krakenFast c.bytes c.state)
  | "rattle-intel" => return rattle .intel
  | "rattle-amd" => return rattle .amd
  | "pair-fast" =>        -- what run.sh --fast does for one case: Kraken once, Rattle twice, two comparisons
    let k := krakenFast c.bytes c.state
    let i := (Rattle.rattleFull .intel .fixed c.bytes c.state).1
    let a := (Rattle.rattleFull .amd .fixed c.bytes c.state).1
    return (if compare k.result i.result == .same then 1 else 0) + (if compare k.result a.result == .same then 1 else 0)
  | _ => return 0

def modes : List String := ["empty", "kraken-fast", "kraken-full", "rattle-intel", "rattle-amd", "pair-fast"]

def groups (cs : List Case) : List (String × List Case) :=
  let names := cs.foldl (fun (l : List String) c => if l.head? == some c.form then l else c.form :: l) []
  names.eraseDups.reverse.map fun n => (n, cs.filter (·.form == n))

end XCheck.Bench

open XCheck XCheck.Bench in
def main (args : List String) : IO UInt32 := do
  let [file, repeats] := args | IO.eprintln "usage: bench CASES.jsonl REPEATS"; return 2
  let mut cases : Array Case := #[]
  for l in ← IO.FS.lines file do
    match Json.parse l >>= Run.readCase with
    | .ok c => cases := cases.push c
    | .error e => throw (.userError e)
  let gs := groups cases.toList
  let mut sum := 0
  IO.println "mode,repeat,form,cases,ns"
  for r in List.range (repeats.toNat?.getD 5) do
    for m in modes do
      for (form, cs) in gs do
        let start ← IO.monoNanosNow
        for c in cs do sum := sum + (← one m c)
        let stop ← IO.monoNanosNow
        IO.println s!"{m},{r + 1},\"{form}\",{cs.length},{stop - start}"
      (← IO.getStdout).flush
  IO.eprintln s!"checksum {sum}"
  return 0
