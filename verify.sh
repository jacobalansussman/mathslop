#!/usr/bin/env bash
set -euo pipefail
lake env lean --version
lake exe cache get Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean Mathlib/LinearAlgebra/Dimension/Constructions.lean Mathlib/Tactic.lean
lake build Solution Challenge
lake env leanchecker Solution
python3 - <<'PY' > .lake/Report.lean
import json
print("import Solution")
for name in json.load(open("comparator.json"))["theorem_names"]:
    print("#print axioms " + name)
PY
lake env lean .lake/Report.lean
