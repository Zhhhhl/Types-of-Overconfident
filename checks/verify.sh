#!/bin/sh
set -eu

cd "$(dirname "$0")/.."

for source in \
  checks/Core.lean \
  checks/Applications.lean \
  checks/Axioms.lean \
  checks/LiteratureAxioms.lean \
  checks/FeedbackDesignAxioms.lean \
  checks/NoisyBenchmarkAxioms.lean \
  checks/PeerBenchmarkAxioms.lean \
  checks/ConditionalCoverageAxioms.lean \
  checks/WidthRepairAxioms.lean \
  checks/PolicyComparisonAxioms.lean
do
  printf 'Checking %s\n' "$source"
  lake env lean -DwarningAsError=true "$source"
done
