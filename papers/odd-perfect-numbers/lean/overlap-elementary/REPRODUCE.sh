#!/usr/bin/env bash
set -euo pipefail
package_root="$(cd "$(dirname "$0")" && pwd)"
mathlib_root="${1:?Pass the absolute path of a mathlib v4.37.1 checkout}"
test "$(git -C "$mathlib_root" rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
mkdir -p "$package_root/rebuild"
export LEAN_PATH="$package_root/rebuild"
cd "$mathlib_root"
lake env lean --version
for module in OddPerfectConditional OverlapElementary OverlapPairEstimates OverlapBlocks OverlapReduction OverlapPairData OverlapDeltaOne OverlapFromPrimePowers OverlapTwoPrime OverlapBlockCorollary OverlapWeights OverlapTenDeletionBounds OverlapAudit; do
  lake env lean --root="$package_root/src" -o "$package_root/rebuild/$module.olean" "$package_root/src/$module.lean" > "$package_root/rebuild/$module.log" 2>&1
  printf '%s: exit 0\n' "$module"
done
if grep -E 'sorryAx|error:' "$package_root/rebuild/"*.log; then exit 1; fi
cat "$package_root/rebuild/OverlapAudit.log"
