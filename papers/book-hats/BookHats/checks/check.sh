#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 verify.py > "$tmp/python.txt"
diff -u expected.txt "$tmp/python.txt"
printf '%s\n' 'PASS  Python projection, partition, strict transfer and construction checks'
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -pedantic independent.cpp -o "$tmp/projections"
"$tmp/projections" > "$tmp/cpp.txt"
diff -u independent.txt "$tmp/cpp.txt"
printf '%s\n' 'PASS  C++ slicing and majority checks through dimension 6'
python3 finite.py > "$tmp/finite.txt"
diff -u finite.txt "$tmp/finite.txt"
printf '%s\n' 'PASS  Two-spine counts and all 262144 eight-color page vectors by matching'
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -pedantic components.cpp -o "$tmp/components"
"$tmp/components" > "$tmp/components.txt"
diff -u components.txt "$tmp/components.txt"
printf '%s\n' 'PASS  All 262144 vectors by component counts with a second field implementation'
