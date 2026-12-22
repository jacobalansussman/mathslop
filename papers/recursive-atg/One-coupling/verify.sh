#!/usr/bin/env bash
# From the project root. The default mode fetches pinned dependencies.
# --cached is for a prepared Lake workspace or an offline review.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
case "${1:-}" in
  ''|--cached) ;;
  *) echo 'Usage: bash verify.sh [--cached]' >&2; exit 2;;
esac
python3 check_sources.py
lakecmd=(lake)
if [[ -n "${LOCAL_PACKAGES:-}" ]]; then lakecmd+=("--packages=$LOCAL_PACKAGES"); fi
if [[ "${1:-}" != --cached ]]; then
  mapfile -t modules < <(sed -n 's/^import \(Mathlib\..*\)$/\1/p' EntropyCover/Finite.lean Statement.lean | sort -u)
  "${lakecmd[@]}" exe cache get "${modules[@]}"
fi
# No project compilation artifacts are inherited. Use a new directory
# and reject any existing project build files on the dependency search path.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/EntropyCover"
deps=$("${lakecmd[@]}" env printenv LEAN_PATH)
clean=""
IFS=: read -ra pieces <<< "$deps"
for p in "${pieces[@]}"; do
  [[ -z "$p" || "$p" == *"/.lake/build/lib/lean" && "$(realpath -m "$p")" == "$PWD/.lake/build/lib/lean" ]] && continue
  if [[ -e "$p/EntropyCover.olean" || -e "$p/EntropyCover" || -e "$p/Statement.olean" || -e "$p/Compare.olean" ]]; then
    echo "Unexpected module on dependency path: $p" >&2; exit 1
  fi
  clean="$clean:$p"
done
export LEAN_PATH="$tmp$clean"
lean --version
build_one() {
  echo "Checking $1.lean"
  lean -DwarningAsError=true -o "$tmp/$1.olean" "$1.lean"
}
build_one Statement
for name in Finite Glue Maximum Cover Paths Matching Theorem; do build_one "EntropyCover/$name"; done
build_one EntropyCover
build_one Compare | tee "$tmp/comparison.log"
lean -DwarningAsError=true Audit.lean | tee "$tmp/audit.log"
python3 check_reports.py "$tmp/audit.log" "$tmp/comparison.log"
echo 'Replaying project declarations with the Lean kernel'
leanchecker -v EntropyCover Statement Compare 2>&1 | tee "$tmp/replay.log"
for module in EntropyCover EntropyCover.{Finite,Glue,Maximum,Cover,Paths,Matching,Theorem} Statement Compare; do
  grep -Fxq "replaying $module" "$tmp/replay.log"
done
echo 'PASS: sources, reference statement, axiom lists and kernel replay'
if [[ "${CHECK_FRESH:-0}" == 1 ]]; then
  leanchecker -v --fresh Compare
  echo 'PASS: fresh replay of Compare and its imports'
fi
