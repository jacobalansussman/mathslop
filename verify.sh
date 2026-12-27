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
prefix="$(lean --print-prefix)"
export PATH="$prefix/bin:$PATH"
test -x "$prefix/bin/nanoda_bin"
test -x "$prefix/bin/con-ron"
cfg="$(mktemp)"
trap 'rm -f "$cfg"' EXIT
python3 - "$cfg" "$prefix" <<'PY'
import json,sys
path,root = sys.argv[1:]
cfg = json.load(open("comparator.json"))
cfg.pop("enable_nanoda",None)
cfg["external_kernels"] = {"nanoda":[root+"/bin/nanoda_bin"], "con-ron":[root+"/bin/con-ron"]}
with open(path,"w") as out:
    json.dump(cfg,out)
PY
lake comparator --config "$cfg"
