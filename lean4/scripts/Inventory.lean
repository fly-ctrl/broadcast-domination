import Broadcast
import Lean.Util.CollectAxioms
/-! Extra audit outside the mathematical library. Inspect every project
constant from the imported module tables, then walk all dependencies
directly using the kernel environment, without the axiom-result cache. -/
open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut stack : Array Name := #[]
  let mut modules := 0
  let mut declarations := 0
  let mut theorems := 0
  let mut aux := 0
  let mut partials := 0
  let mut unsafeCount := 0
  let mut deps : NameSet := {}
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if Name.isPrefixOf `Broadcast mod then
      modules := modules+1
      let mut n := 0
      let mut thms := 0
      for ci in md.constants do
        if ci.isAxiom then throwError "fresh axiom {ci.name}"
        if ci.isPartial then
          unless ci.name.toString.endsWith "._unsafe_rec" do throwError "unexpected partial declaration {ci.name}"
          partials := partials+1
          IO.println s!"PARTIAL {mod} {ci.name}"
        if ci.isUnsafe then
          unsafeCount := unsafeCount+1
          IO.println s!"UNSAFE {mod} {ci.name}"
        if ci.isTheorem then
          thms := thms+1
          if isPrivateName ci.name then aux := aux+1
        n := n+1
        if !ci.isUnsafe && !ci.isPartial then
          stack := stack.push ci.name
          for ax in (← collectAxioms ci.name) do
            unless allowed.contains ax do throwError "dependency {ax} of {ci.name}"
            deps := deps.insert ax
      IO.println s!"MODULE {mod} constants={n} theoremEntries={thms}"
      declarations := declarations+n
      theorems := theorems+thms
  if modules == 0 || theorems == 0 then throwError "no project declarations"
  if unsafeCount != 0 then throwError "unexpected unsafe declarations"
  let kernel := env.toKernelEnv
  let mut seen : NameSet := {}
  let mut raw : NameSet := {}
  let mut total := 0
  while !stack.isEmpty do
    let x := stack.back!
    stack := stack.pop
    unless seen.contains x do
      seen := seen.insert x
      total := total+1
      let some ci := kernel.find? x | throwError "missing declaration {x}"
      if ci.isPartial || ci.isUnsafe then throwError "unsafe or partial dependency {x}"
      if ci.isAxiom then
        unless allowed.contains x do throwError "unexpected dependency {x}"
        raw := raw.insert x
      for d in ci.getUsedConstantsAsSet do
        if !seen.contains d then stack := stack.push d
  for ax in allowed do
    unless raw.contains ax == deps.contains ax do throwError "disagreement for {ax}"
  IO.println s!"TABLES {modules} entries={declarations} theorems={theorems} privateTheorems={aux} partial={partials} unsafe={unsafeCount}"
  IO.println s!"DEPENDENCIES {total} raw={raw.toList} cached={deps.toList}"
  IO.println "INVENTORY OK"

/- Module provenance from the actual declaration graph. Stop at constants
from upstream packages. The axiom check above did not stop at that boundary. -/
#eval show CoreM Unit from do
  let env ← getEnv
  let mut owner : NameMap Name := {}
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if Name.isPrefixOf `Broadcast mod then
      for ci in md.constants do
        owner := owner.insert ci.name mod
  let kernel := env.toKernelEnv
  let roots := #[`Broadcast.Paper.A, `Broadcast.Paper.B, `Broadcast.Paper.C,
    `Broadcast.Paper.D, `Broadcast.Paper.E, `Broadcast.Paper.F, `Broadcast.Paper.G,
    `Broadcast.Paper.H, `Broadcast.Paper.I, `Broadcast.Text.A_grid, `Broadcast.Text.A_plane,
    `Broadcast.Text.B, `Broadcast.Text.C, `Broadcast.Text.D, `Broadcast.Text.E,
    `Broadcast.Text.F, `Broadcast.Text.G, `Broadcast.Text.H, `Broadcast.Text.I,
    `Broadcast.Grid.exact_A, `Broadcast.Plane.exact_A, `Broadcast.Grid.exact33,
    `Broadcast.Grid.exact34, `Broadcast.Grid.exact43, `Broadcast.Grid.exact44,
    `Broadcast.Grid.stability33, `Broadcast.Board.square_minimum,
    `Broadcast.Board.lower_C, `Broadcast.Board.upper_C, `Broadcast.Grid.exact_D,
    `Broadcast.Grid.raw_criterion, `Broadcast.Grid.strict_capped, `Broadcast.Grid.two_blocks,
    `Broadcast.Grid.Inverse.inverse_strength, `Broadcast.Grid.classes_I,
    `Broadcast.Grid.separation_G, `Broadcast.Text.grid_strict, `Broadcast.Text.plane_strict,
    `Broadcast.Grid.Hermite.confirm, `Broadcast.Grid.Hermite.exampleEight,
    `Broadcast.Grid.Hermite.exampleNine]
  for root in roots do
    unless owner.contains root do throwError "missing audit root {root}"
    let mut seen : NameSet := {}
    let mut used : NameSet := {}
    let mut stack := #[root]
    while !stack.isEmpty do
      let x := stack.back!
      stack := stack.pop
      unless seen.contains x do
        let some m := owner.find? x | throwError "unknown owner of {x}"
        used := used.insert m
        seen := seen.insert x
        let some ci := kernel.find? x | throwError "missing {x}"
        for d in ci.getUsedConstantsAsSet do
          if owner.contains d && !seen.contains d then stack := stack.push d
    let files := (used.toList.map Name.toString).mergeSort
    IO.println s!"USES {root} {String.intercalate " " files}"
  IO.println "PROVENANCE OK"
