#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
workdir=$(mktemp -d)
trap 'rm -rf "$workdir"' EXIT
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-5}"
g++ -O3 -std=c++17 -fopenmp inverse.cpp -o "$workdir/inverse"
g++ -O3 -std=c++17 -fopenmp tail.cpp -o "$workdir/tail"
sed 's/splitbits=26/splitbits=10/' tail.cpp > "$workdir/control.cpp"
g++ -O3 -std=c++17 -fopenmp "$workdir/control.cpp" -o "$workdir/control"
{
    "$workdir/inverse" 26
    "$workdir/tail" 63
    python3 crosscheck.py
    "$workdir/control" 22
} | tee "$workdir/replay.txt"
diff -u replay.txt "$workdir/replay.txt"
