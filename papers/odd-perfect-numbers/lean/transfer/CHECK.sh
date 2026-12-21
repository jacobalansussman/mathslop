#!/bin/sh
set -eu
# Use the pinned authorised Linux Lean/Mathlib installation; no shared default changes.
bundle_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
: "${MATHLIB_DIR:?Set MATHLIB_DIR to the pinned Mathlib checkout}"
: "${LEAN_BIN_DIR:?Set LEAN_BIN_DIR to Lean 4.37.1 bin}"
export PATH="$LEAN_BIN_DIR:$PATH"
export LEAN_PATH="$bundle_dir/src"
mkdir -p "$bundle_dir/recheck-logs"
cd "$MATHLIB_DIR"
for unit in MultiplierTransferRepeatedCompleteV85 MultiplierTransferCubicABCV86 MultiplierTransferCubicPowersV87 MultiplierTransferCubicSmallV88 MultiplierTransferCubicConnectionsV89 MultiplierTransferCubicSupplierV90 MultiplierTransferCubicCanonicalV91 MultiplierTransferCubicCompleteV92 MultiplierTransferCorollariesV93
do
  lake env lean -R "$bundle_dir/src" -o "$bundle_dir/src/$unit.olean" "$bundle_dir/src/$unit.lean" > "$bundle_dir/recheck-logs/$unit.log" 2>&1
done
