#!/usr/bin/env bash
# Run from "lake env" in the pinned OpenAI lean/ workspace after building
# the imports. Also accepts an already prepared absolute LEAN_PATH.
set -eu -o pipefail
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
version="$(lean --version)"
printf '%s\n' "$version"
[[ "$version" == *"version 4.34.1,"* ]]
export LEAN_PATH="$build:${LEAN_PATH:-}"
modules=(Completion Guard SlotComparison Reduction Tiles Triangle)
for name in "${modules[@]}"; do
  echo "Checking $name"
  lean -j2 -DautoImplicit=false -DwarningAsError=true --root="$here" -o "$build/$name.olean" "$here/$name.lean"
done
lean -j2 -DautoImplicit=false -DwarningAsError=true --root="$here" "$here/Axioms.lean" | tee "$build/audit"
if grep -q 'sorryAx' "$build/audit"; then exit 1; fi
test "$(grep -c 'depends on axioms:' "$build/audit")" -eq 22
for name in "${modules[@]}"; do
  leanchecker -v "$name"
done
echo 'All six project modules replayed successfully against their imports.'
