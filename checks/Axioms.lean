import Overconfidence
import Overprecision.Applications

/-!
Audit the transitive kernel axioms of all declarations owned by the library
modules, including private helpers and generated declarations.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[
    `Overconfidence.Basic, `Overconfidence.Estimation, `Overconfidence.Placement,
    `Overconfidence.Precision, `Overconfidence.Risk, `Overconfidence.Counterexamples,
    `Overconfidence.Combination, `Overconfidence.Winning, `Overconfidence.WinningIntervals,
    `Overconfidence, `Overprecision, `Overprecision.Applications]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  let mut used : Array Name := #[]
  for modName in modules do
    unless env.header.moduleNames.contains modName do
      throwError m!"Missing imported library module: {modName}"
  let mut owned : Array (Name × Name × ConstantInfo) := #[]
  for (declName, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? declName then
      let modName := env.header.moduleNames[idx.toNat]!
      if modules.contains modName then
        owned := owned.push (modName, declName, info)
  for modName in modules do
    let declarations := (owned.filter (fun entry => entry.1 == modName)).qsort
      (fun a b => Name.lt a.2.1 b.2.1)
    for (_, declName, info) in declarations do
      if info.isUnsafe then
        throwError m!"Unsafe library declaration: {declName}"
      if info.isPartial then
        throwError m!"Partial library declaration: {declName}"
      if let .axiomInfo _ := info then
        throwError m!"Library-defined axiom: {declName}"
      let axioms ← collectAxioms declName
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected axiom {axiomName} used by {declName}"
        unless used.contains axiomName do
          used := used.push axiomName
      logInfo m!"{declName}: {axioms.toList}"
    logInfo m!"{modName}: {declarations.size} declarations"
    total := total + declarations.size
  logInfo m!"PASS: {total} library declarations, transitive axioms: {(used.qsort Name.lt).toList}"
