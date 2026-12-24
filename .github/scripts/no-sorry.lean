
/-! check-lean.sh puts the imports above this. Fails if a declaration in one of `MODULES` uses
`sorry` or is an axiom. The axioms that `native_decide` generates are allowed. -/

open Lean in
run_cmd
  let env ← getEnv
  let modules := ((← IO.getEnv "MODULES").getD "").splitOn " " |>.map String.toName
  let mut seen := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if modules.contains name then
      seen := seen + 1
      for c in data.constants do
        if c.getUsedConstantsAsSet.contains ``sorryAx then
          logError m!"{name}: {c.name} uses sorry"
        if c matches .axiomInfo _ && !c.name.components.contains `_native then
          logError m!"{name}: {c.name} is an axiom"
  if seen != modules.length then
    logError m!"looked at {seen} modules, expected {modules.length}"
  logInfo m!"no-sorry: checked {seen} modules"
