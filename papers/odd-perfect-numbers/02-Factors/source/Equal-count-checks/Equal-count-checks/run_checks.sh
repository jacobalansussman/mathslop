#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
mkdir -p reproduced
python3 -c 'import sys; assert __debug__; print(sys.version)'
python3 eq_small.py > reproduced/small.log
python3 check_special_prime.py > reproduced/base.log
python3 equal_tail.py > reproduced/tail_equal.log
for id in small base tail_equal; do
    diff -u "expected/$id.log" "reproduced/$id.log"
done
echo 'Short denominator tests and tail bounds passed.'
if [ "${1:-}" = short ]; then exit 0; fi
python3 check_factor_counts.py 1000000 > reproduced/links.log
diff -u expected/links.log reproduced/links.log
g++ -O3 -std=c++17 -fopenmp sieve_equal.cpp -o reproduced/sieve
g++ -O3 -std=c++17 -fopenmp audit_equal.cpp -o reproduced/second
reproduced/sieve > reproduced/eq_sum.log 2>reproduced/stripes.log
diff -u expected/eq_sum.log reproduced/eq_sum.log
reproduced/second > reproduced/audit_equal.log
diff -u expected/audit_equal.log reproduced/audit_equal.log
tail -1 reproduced/audit_equal.log | diff -u reproduced/eq_sum.log -
echo 'Two full sieves agree.'
