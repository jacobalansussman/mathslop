#!/bin/sh
# Run from the study directory. Save only under the ignored local directory.
set -eu
export OPENBLAS_NUM_THREADS=1
mkdir -p local
python3 -m unittest -v
python3 -m finite.audit
python3 run.py --jobs "${JOBS:-2}"
python3 refine.py
python3 lift.py
python3 evaluate.py
python3 stress.py
python3 memory.py study
python3 diversity.py
python3 extrapolate.py freeze
python3 extrapolate.py evaluate
python3 scorecard.py local
for path in results/*.json
do
    cmp "$path" "local/${path##*/}"
done
python3 tactics/fallback.py report > local/tactics.json
python3 tactics/memory.py report > local/online.json
cmp tactics/results.json local/tactics.json
cmp tactics/online.json local/online.json
echo "All stored experiments reproduced."
