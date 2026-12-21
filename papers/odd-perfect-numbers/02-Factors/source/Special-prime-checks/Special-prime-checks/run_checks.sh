#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
mkdir -p reproduced
python3 check_special_prime.py > reproduced/specialrun.log
g++ -std=c++17 -O3 -fopenmp count_wide.cpp -o reproduced/short
g++ -std=c++17 -O3 -fopenmp count_prime_squares.cpp -o reproduced/long
reproduced/short > reproduced/wide.log
reproduced/long > reproduced/squares.log
python3 verify_counts.py reproduced/wide.log reproduced/squares.log reproduced/specialrun.log
for name in specialrun wide squares; do
    diff -u "expected/$name.log" "reproduced/$name.log"
done
echo 'All finite outputs match.'
