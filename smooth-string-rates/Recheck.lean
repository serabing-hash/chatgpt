import Lean
import Lean.Replay
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut data : Std.HashMap Name ConstantInfo := {}
  let mut foundation : Array Import := #[]
  let mut skipped := 0
  for file in args do
    let (md, _) ← readModuleData (file ++ ".olean")
    for imp in md.imports do
      if !args.contains imp.module.toString && !(foundation.any (·.module == imp.module)) then
        foundation := foundation.push imp
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"Excluded by Lean.Replay: {ci.name}"
        skipped := skipped + 1
      if ci.isAxiom then throw <| IO.userError s!"Project axiom: {ci.name}"
      data := data.insert ci.name ci
  IO.println s!"modules={args.length}, declarations={data.size}, unsafe or partial={skipped}"
  for imp in foundation do
    unless imp.module.toString.startsWith "Mathlib." || imp.module == `Init do
      throw <| IO.userError s!"unexpected import {imp.module}"
  let base ← importModules foundation {} 0
  let env ← Environment.replay data base
  for n in [`Rate.evenFamily, `Rate.oddFamily, `Rate.firstMode, `Rate.smoothEven, `Rate.smoothOdd, `Rate.sturm, `Rate.makeWell,
      `Rate.checkList, `Rate.explicitEven, `Rate.explicitOdd, `Rate.explicitFirst,
      `Rate.contrastCheck, `Rate.squaredCheck] do
    if base.contains n || !(env.contains n) then throw <| IO.userError s!"failed: {n}"
    IO.println s!"Kernel accepted {n}"
  let mut checked := 0
  for (n,ci) in data.toList do
    unless ci.isUnsafe || ci.isPartial do
      if base.contains n || !(env.contains n) then throw <| IO.userError s!"missing or shadowed {n}"
      checked := checked + 1
  IO.println s!"Safe declarations present after replay: {checked}"
  IO.println "Kernel replay PASS"
