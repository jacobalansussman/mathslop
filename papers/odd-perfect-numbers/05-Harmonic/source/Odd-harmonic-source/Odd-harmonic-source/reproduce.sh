#!/usr/bin/env bash
# Run from anywhere. A temporary directory holds binaries and outputs.
set -euo pipefail
cd "$(dirname "$0")/checks"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
verify_run() {
    local log="$1"
    shift
    "$@" > "$work/$log.log"
    diff -u "$log.log" "$work/$log.log"
    printf '%s\n' "$log matches"
}
verify_run comparisons python3 -B check_comparisons.py
verify_run unconditional python3 -B check_unconditional.py
verify_run identity python3 -B check_square_identity.py
verify_run multiplier python3 -B check_multiplier.py
verify_run transfer python3 -B check_transfers.py
verify_run pairs python3 -B verify_square_pairs.py
g++ -std=c++17 -O3 -fopenmp verify_square_residues.cpp -o "$work/residues"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-5}"
verify_run search "$work/residues" 1000000000
