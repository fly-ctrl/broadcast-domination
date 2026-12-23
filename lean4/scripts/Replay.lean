import LeanChecker
/-! Call the same entry point used for one module by Lean 4.33.1's
leanchecker CLI. No project module is imported by this driver.
A separate process runs for each selected name. -/
open Lean
#eval show IO Unit from do
  let some s ← IO.getEnv "BROADCAST_MODULE" | throw <| IO.userError "missing BROADCAST_MODULE"
  let m := s.toName
  unless Name.isPrefixOf `Broadcast m do
    throw <| IO.userError "expected a Broadcast module"
  replayFromImports m
  IO.println s!"REPLAY OK {m}"
