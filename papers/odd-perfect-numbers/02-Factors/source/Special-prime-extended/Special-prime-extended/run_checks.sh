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
echo 'Initial outputs match.'
g++ -std=c++17 -O3 -fopenmp count_progressions.cpp -o reproduced/progressions
reproduced/progressions > reproduced/progressions.log
diff -u expected/progressions.log reproduced/progressions.log
python3 broaden.py reproduced > reproduced/broaden.log
cat reproduced/broaden.log
diff -u expected/broaden.log reproduced/broaden.log
echo 'Extended comparisons match.'
python3 total_count.py reproduced > reproduced/total_count.log
cat reproduced/total_count.log
diff -u expected/total_count.log reproduced/total_count.log
