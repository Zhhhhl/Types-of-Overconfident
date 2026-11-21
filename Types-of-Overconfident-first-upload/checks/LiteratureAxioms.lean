import Overprecision.Literature

/-! Audit all declarations owned by the literature modules and their entry point. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[
    `Overprecision.Literature.Foundations.MooreHealy2008,
    `Overprecision.Literature.Theory.DanielHirshleiferSubrahmanyam1998,
    `Overprecision.Literature.Theory.Odean1998,
    `Overprecision.Literature.Measurement.SollKlayman2004,
    `Overprecision.Literature.Measurement.BenDavidGrahamHarvey2013,
    `Overprecision.Literature.Learning.MerkleSchreiber2025,
    `Overprecision.Literature.Learning.MooreSmall2007,
    `Overprecision.Literature.Measurement.HaranMooreMorewedge2010,
    `Overprecision.Literature.Measurement.MannesMoore2013,
    `Overprecision.Literature.Learning.CrossBiasInterventions,
    `Overprecision.Literature]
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
