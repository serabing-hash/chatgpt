import Lean
import Lean.Replay
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut data : Std.HashMap Name ConstantInfo := {}
  let mut foundation : Array Import := #[]
  for file in args do
    let (md, _) ← readModuleData (file ++ ".olean")
    for imp in md.imports do
      if !args.contains imp.module.toString && !(foundation.any (·.module == imp.module)) then
        unless imp.module.toString.startsWith "Mathlib." || imp.module == `Init do
          throw <| IO.userError s!"bad import {imp.module}"
        foundation := foundation.push imp
    for ci in md.constants do
      if ci.isAxiom || data.contains ci.name then throw <| IO.userError s!"axiom or duplicate {ci.name}"
      data := data.insert ci.name ci
  let base ← importModules foundation {} 0
  let env ← Environment.replay data base
  let mut safe := 0
  let mut skipped := 0
  for (n,ci) in data.toList do
    if ci.isUnsafe || ci.isPartial then
      skipped := skipped + 1
    else
      if base.contains n || !(env.contains n) then throw <| IO.userError s!"missing or shadowed {n}"
      safe := safe + 1
  IO.println s!"{args.length} modules, {data.size} declarations, safe present {safe}, skipped {skipped}"
  for n in [`Rate.evenFamily,`Rate.oddFamily,`Rate.firstMode,`Rate.smoothEven,`Rate.smoothOdd,
    `Rate.explicitEven,`Rate.explicitOdd,`Rate.explicitFirst,`Rate.checkList,`Rate.contrastCheck,`Rate.squaredCheck,
    `Rate.panelBounds,
    `Rate.exactPanels,
    `Rate.crossPanels,
    `Rate.tightFrequencies,
    `Rate.adjacentLengths,
    `Rate.familyLengths,
    `Rate.slopeBounds,
    `Rate.affineEnergy,
    `Rate.minmaxOrder,
    `Rate.energyMass,
    `Rate.layerMinMax,
    `Rate.massMinMax,
    `Rate.endpointProduct,
    `Rate.threeAbs,
    `Rate.convertContrast,
    `Rate.smallParam,
    `Rate.corEven,
    `Rate.corOdd,
    `Rate.earlyRegular,
    `Rate.earlyLarger,
    `Rate.growAngle,
    `Rate.traceEarly,
    `Rate.actualUnique,
    `Rate.shiftedCheck,
    `Rate.threeRoots,
    `Rate.threeLimit,
    `Rate.newFrame,
    `Rate.tightLayer,
    `Rate.combine,
    `Rate.jointEven,
    `Rate.jointOdd,
    `Rate.Variation.subint,
    `Rate.Variation.Path.sub,
    `Rate.Variation.Path.cs,
    `Rate.Variation.primitiveCt,
    `Rate.Variation.Path.inc,
    `Rate.Variation.Weight.sub,
    `Rate.Variation.massInt,
    `Rate.Variation.massDer,
    `Rate.Variation.Motion.sub,
    `Rate.Variation.Path.trace,
    `Rate.Variation.contactCt,
    `Rate.Variation.tangent,
    `Rate.Variation.localBound,
    `Rate.Variation.gapLower,
    `Rate.Variation.singleMode,
    `Rate.Variation.onOpen,
    `Rate.Variation.intChange,
    `Rate.Variation.pathChange,
    `Rate.Variation.joinPath,
    `Rate.Variation.merge,
    `Rate.Variation.gluePath,
    `Rate.Variation.assemble,
    `Rate.Variation.nodalSides,
    `Rate.Variation.minmax,
    `Rate.Variation.fromNodes,
    `Rate.Variation.actualMinMax,
    `Rate.Variation.actualRayleigh,
    `Rate.Variation.moveInt,
    `Rate.Variation.affinePath,
    `Rate.Variation.openChange,
    `Rate.Variation.affineMass,
    `Rate.Variation.massNN,
    `Rate.Variation.moveFrame,
    `Rate.Variation.joinTransfer,
    `Rate.Variation.Matched.ordered,
    `Rate.Variation.layerTransfer,
    `Rate.Variation.bothWays,
    `Rate.Variation.transportLevels,
    `Rate.Variation.compareMatched,
    `Rate.Variation.spl,
    `Rate.Variation.spr,
    `Rate.Variation.spliceCont,
    `Rate.Variation.spliceMono,
    `Rate.Variation.seamDer,
    `Rate.Variation.launch,
    `Rate.Variation.resetFrame,
    `Rate.Variation.fly,
    `Rate.Variation.nodeCount,
    `Rate.Variation.stepRayleigh,
    `Rate.Variation.Stair.start,
    `Rate.Variation.Stair.congr,
    `Rate.Variation.widthPos,
    `Rate.Variation.buildStair,
    `Rate.Variation.Chunk.join,
    `Rate.Variation.chunkOf,
    `Rate.Variation.Plate.flip,
    `Rate.Variation.Plate.chunks,
    `Rate.Variation.Stair.chunk,
    `Rate.Variation.Stair.weight,
    `Rate.Variation.travel,
    `Rate.Variation.stairMinMax,
    `Rate.Variation.pairTile,
    `Rate.Variation.aligned,
    `Rate.Variation.orderValues,
    `Rate.Variation.zeroShift,
    `Rate.Variation.findEarly,
    `Rate.Variation.upperLower,
    `Rate.Variation.bothHalves,
    `Rate.Variation.liftWeight,
    `Rate.Variation.liftPlate,
    `Rate.Variation.raiseTo,
    `Rate.Variation.upperMinMax,
    `Rate.Variation.minmaxComparison,
    `Rate.Variation.remark63,
    `Rate.Variation.chartBase,
    `Rate.Variation.Change.join,
    `Rate.Variation.glueInverse,
    `Rate.Variation.charts,
    `Rate.Variation.roundTrip,
    `Rate.Variation.rayUnique,
    `Rate.Variation.integerShift,
    `Rate.Variation.extraRoot,
    `Rate.Variation.signedAux,
    `Rate.Variation.signedOdd,
    `Rate.Variation.signedEven,
    `Rate.Variation.layerBudget,
    `Rate.Variation.literalSymmetry,
    `Rate.Variation.plateAE,
    `Rate.Variation.stairAE,
    `Rate.Variation.levelsAE,
    `Rate.Variation.literalBracket,
    `Rate.Variation.reflectedValues,
    `Rate.Variation.full63,
    `Rate.Variation.even63,
    `Rate.Variation.odd63,
    `Rate.Variation.first63,
    `Rate.Variation.minSup,
    `Rate.Variation.minSupActual,
    `Rate.Variation.unboundedTarget,
    `Rate.Variation.evenLimit] do
    if !data.contains n then throw <| IO.userError s!"missing {n}"
    let mut seen : NameSet := {}
    let mut todo := [n]
    while !todo.isEmpty do
      let a := todo.head!
      todo := todo.tail!
      if !seen.contains a then
        if let some ci := data[a]? then
          if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"runtime in proof: {a}"
          seen := seen.insert a
          for dep in ci.getUsedConstantsAsSet do
            if dep == `sorryAx then throw <| IO.userError "sorry"
            todo := dep :: todo
    IO.println s!"{n} {seen.toList.length} project names"
    for a in seen do
      IO.println s!"  {a}"
  IO.println "ALL SAFE REPLAY PASS"
