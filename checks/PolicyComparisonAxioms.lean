import Overprecision.PeerBenchmark.PolicyComparison

/-! 核查三种纠偏策略及其比较定理所用的传递公理，范围包括私有和自动生成的声明。 -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[
    `Overprecision.PeerBenchmark.CenterPolicy,
    `Overprecision.PeerBenchmark.WidthSaving,
    `Overprecision.PeerBenchmark.CenterRisk,
    `Overprecision.PeerBenchmark.PolicyComparison]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts := modules.map (fun _ => 0)
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[idx.toNat]!
      if let some i := modules.idxOf? owner then
        counts := counts.modify i (· + 1)
        if info.isUnsafe || info.isPartial then
          throwError m!"Unsafe or partial declaration: {name}"
        if let .axiomInfo _ := info then
          throwError m!"Library-defined axiom: {name}"
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError m!"Unexpected axiom {ax} used by {name}"
  for (name, count) in modules.zip counts do
    if count == 0 then
      throwError m!"No owned declarations for {name}"
    logInfo m!"{name}: {count} declarations"
  let total : Nat := counts.foldl (· + ·) 0
  logInfo m!"PASS: {total} owned declarations; standard foundations only"
