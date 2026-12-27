#!/usr/bin/env bash
# Invoke with lake env from the pinned upstream lean directory after building the imports.
# A prepared LEAN_PATH with absolute paths works too.
set -eu -o pipefail
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
version="$(lean --version)"
printf '%s\n' "$version"
[[ "$version" == *"version 4.34.1,"* ]]
modules=(Completion Guard SlotComparison Reduction Tiles Triangle Recenter Boundary QuotientAtTop Widen Cells Chop MassConv Tent Window Signal FourierProduct Spectrum PathTrace Cancellation Costs UniformMesh Assemble Divisor)
for name in "${modules[@]}"; do
  echo "Checking $name"
  lean -j2 -DautoImplicit=false -DwarningAsError=true --root="$here" -o "$build/$name.olean" "$here/$name.lean"
  LEAN_NUM_THREADS=1 leanchecker -v "$name"
done
echo "All ${#modules[@]} core modules passed."
for name in BumpSquare SignWitness; do
  echo "Checking $name"
  lean -j2 -DautoImplicit=false -DwarningAsError=true --root="$here" -o "$build/$name.olean" "$here/$name.lean"
  LEAN_NUM_THREADS=1 leanchecker -v "$name"
done
echo "Both witness modules passed."
echo 'Checking Arithmetic'
lean -j2 -DautoImplicit=false -DwarningAsError=true --root="$here" -o "$build/Arithmetic.olean" "$here/Arithmetic.lean"
LEAN_NUM_THREADS=1 leanchecker -v Arithmetic
echo 'Checking Examples'
lean -j2 -DautoImplicit=false -DwarningAsError=true --root="$here" -o "$build/Examples.olean" "$here/Examples.lean"
LEAN_NUM_THREADS=1 leanchecker -v Examples
lean -j2 -DautoImplicit=false -DwarningAsError=true --root="$here" "$here/Axioms.lean" | tee "$build/audit"
python3 - "$build/audit" <<'PY'
from pathlib import Path
import re, sys
report = Path(sys.argv[1]).read_text()
entries = re.findall(r"'(SACPlus\.[^']+)' depends on axioms:\s*\[([^\]]*)\]", report)
allowed = {"propext", "Classical.choice", "Quot.sound"}
if len(entries) != 100 or len(set(n for n, _ in entries)) != 100:
    raise SystemExit("Incomplete axiom report")
for name, names in entries:
    unexpected = set(map(str.strip, names.split(','))) - allowed
    if unexpected:
        raise SystemExit(f"Unexpected dependencies of {name} {unexpected}")
if "sorryAx" in report:
    raise SystemExit("Found a placeholder proof")
print(f"Checked dependencies of {len(entries)} declarations.")
PY
echo 'All 28 project modules replayed against their imports.'
