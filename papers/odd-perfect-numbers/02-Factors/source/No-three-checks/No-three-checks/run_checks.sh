#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
mkdir -p reproduced
python3 -c 'import sys; assert __debug__; print(sys.version)'
python3 check_no_three.py > reproduced/no_three_run.log
diff -u expected/no_three_run.log reproduced/no_three_run.log
echo 'Prime certificates, search and total comparisons passed.'
if [ "${1:-}" = small ]; then exit 0; fi
python3 check_special_prime.py > reproduced/base.log
python3 equal_tail.py > reproduced/tail_equal.log
for id in base tail_equal; do
    diff -u "expected/$id.log" "reproduced/$id.log"
done
echo 'Base denominator tests and tail bounds passed.'
if [ "${1:-}" = short ]; then exit 0; fi
g++ -O3 -std=c++17 -fopenmp sieve_allx.cpp -o reproduced/sieve
g++ -O3 -std=c++17 -fopenmp audit_allx.cpp -o reproduced/second
reproduced/sieve > reproduced/allx.log 2>reproduced/stripes.log
diff -u expected/allx.log reproduced/allx.log
reproduced/second > reproduced/audit_allx.log
diff -u expected/audit_allx.log reproduced/audit_allx.log
tail -1 reproduced/audit_allx.log | diff -u reproduced/allx.log -
echo 'Two full sieves agree.'
