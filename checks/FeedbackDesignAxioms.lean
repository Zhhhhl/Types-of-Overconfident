import Overprecision.FeedbackDesign

/-! Enumerate and audit every declaration provided by the feedback design module. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let target := `Overprecision.FeedbackDesign
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == target then
        count := count + 1
        if info.isUnsafe || info.isPartial then
          throwError m!"Unsafe or partial declaration: {name}"
        if let .axiomInfo _ := info then
          throwError m!"Custom axiom: {name}"
        let axioms ← collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError m!"Unexpected axiom {ax} in {name}"
        logInfo m!"{name}: {axioms.toList}"
  if count == 0 then
    throwError "No declarations found for the target module"
  logInfo m!"PASS: {count} owned declarations; standard foundations only"
