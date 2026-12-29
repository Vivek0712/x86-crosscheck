import Lean
import X86
open Lean
run_cmd do
  let h := (← getEnv).header
  for (n,d) in h.moduleNames.zip h.moduleData do
    if (`X86).isPrefixOf n then
      for (ext, es) in d.entries do
        if [``Compiler.implementedByAttr, ``externAttr, ``exportAttr, ``regularInitAttr, ``builtinInitAttr].contains ext && !es.isEmpty then
          logInfo m!"{n} {ext} {es.size}"
      for c in d.constants do
        if let some i := Compiler.getImplementedBy? (← getEnv) c.name then logInfo m!"{c.name} implemented_by {i}"
