#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
git rev-parse HEAD
cat lean-toolchain
lean --version
if [ ! -f lake-manifest.json ]; then
  lake update
fi
lake exe cache get
mkdir -p audit-logs
for f in lean/MCore/OpenMath/BealQ10*.lean; do
  m="$(basename "$f" .lean)"
  lake build "MCore.OpenMath.$m" 2>&1 | tee "audit-logs/$m.log"
  lake env lean "$f" 2>&1 | tee "audit-logs/$m-axioms.log"
  if grep -Ei 'sorryAx|declaration uses .sorry.' "audit-logs/$m.log" "audit-logs/$m-axioms.log"; then
    exit 1
  fi
done
echo 'BUILD_PASS (module compilation only; no terminal claim)'
