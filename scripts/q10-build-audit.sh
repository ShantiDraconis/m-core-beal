#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
git rev-parse HEAD
cat lean-toolchain
lean --version
lake exe cache get
mkdir -p audit-logs
for m in PrimitiveFamilyClosure FLT3Integration Mod16 Mod4 FourthFactorization CubeValuation FactorCoprime DarmonMerel QuarticDifferenceExternal T53ExternalClosure T54ExternalClosure T55SquareTransfer; do
  target="MCore.OpenMath.BealQ10${m}"
  lake build "$target" 2>&1 | tee "audit-logs/${m}.log"
  lake env lean "lean/MCore/OpenMath/BealQ10${m}.lean" 2>&1 | tee "audit-logs/${m}-axioms.log"
  if grep -Ei 'sorryAx|declaration uses .sorry.' "audit-logs/${m}.log" "audit-logs/${m}-axioms.log"; then
    exit 1
  fi
done
echo 'BUILD_PASS (conditional modules only; no terminal claim)'
