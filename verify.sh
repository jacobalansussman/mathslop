#!/usr/bin/env bash
set -euo pipefail
lake env lean --version
lake exe cache get Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.LinearAlgebra.Dimension.Constructions Mathlib.Tactic.Ring
lake build Solution Challenge
python3 - <<'PY' > .lake/Report.lean
import json
print("import Solution")
for name in json.load(open("comparator.json"))["theorem_names"]:
    print("#print axioms " + name)
PY
lake env lean .lake/Report.lean
lake env leanchecker Solution
lake comparator --config comparator.json --paranoid
