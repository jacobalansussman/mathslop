#!/usr/bin/env bash
set -euo pipefail
# From the isolated formalization checkout. The destination must be new.
dest="${1:?pass a new working directory}"
mkdir "$dest"
cp Solution.lean "$dest"/SchmidtRoutes.lean
cp comparator.json "$dest"/targets.json
cp prepare_prove2me.py nodes.json "$dest"/
cp Prove2Me.md "$dest"/README.md
cd "$dest"
echo 'leanprover/lean4:v4.33.1' > lean-toolchain
cat > lakefile.toml <<'TOML'
name = "SchmidtProject"
version = "0.1.0"
defaultTargets = ["SchmidtRoutes"]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "0df444a360eaa60ab8c11dca51a86af692955474"

[[lean_lib]]
name = "SchmidtRoutes"
TOML
elan toolchain install "$(cat lean-toolchain)"
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "0df444a360eaa60ab8c11dca51a86af692955474"
lake env lean --version
lake exe cache get Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.LinearAlgebra.Dimension.Constructions Mathlib.Tactic.Ring
lake build SchmidtRoutes
python3 - <<'PY' > .lake/Audit.lean
import json
print("import SchmidtRoutes")
for name in json.load(open("targets.json"))["theorem_names"]:
    print("#print axioms " + name)
PY
lake env lean .lake/Audit.lean
base=https://raw.githubusercontent.com/prove2me/prove2me_workspace/af64a40be3f3c4a7437e512028e4b1b14be7b5eb/scripts
for s in extract_decl_graph extract_sketch_info; do
  curl -fsSL --retry 3 "$base/$s.lean" -o "$s.lean"
done
sed -i.bak 's/SumSquares/SchmidtRoutes/g' extract_decl_graph.lean
lake env lean extract_decl_graph.lean
lake env lean --run extract_sketch_info.lean SchmidtRoutes.lean SchmidtRoutes > sketch_info.jsonl
python3 - <<'PY'
import json
g = [json.loads(z) for z in open("decl_graph.jsonl")]
s = [json.loads(z) for z in open("sketch_info.jsonl") if z.lstrip().startswith("{")]
t = set(json.load(open("targets.json"))["theorem_names"])
assert t <= {z["name"] for z in g if z["startLine"] > 0}
assert sum(z["kind"]=="decl" for z in s) >= len(t)
print("Graph and source positions",len(g),len(s))
for z in g:
    print("GRAPH",json.dumps(z,separators=(",",":")))
for z in s:
    print("SPAN",json.dumps(z,separators=(",",":")))
PY
python3 prepare_prove2me.py
