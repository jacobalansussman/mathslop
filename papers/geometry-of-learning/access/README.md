# When can a learner find a proof?

Geometry of Learning · Note 2 · 22 December 2026

This research draft studies the cost of reaching a useful predictor and the cost of searching for a checked proof with it. It gives an initialization criterion for continuous gradient flow in a restricted scalar network, an information identity for partially observed proposals, and a search guarantee for combining proof histories. Pages 17–18 distinguish short proofs, randomized discovery and deterministic discovery.

## Reproduce the checks

Use Python 3.12 with the pinned packages below. The reference run used Python 3.12.16 on Linux. From this directory in a fresh virtual environment run

~~~sh
python -m pip install -r requirements.txt
export OPENBLAS_NUM_THREADS=1
for t in flow laws attention
do
    python "$t.py" > "$t.new" || exit 1
    diff -u "$t.json" "$t.new" || exit 1
done
~~~

- **flow.py** runs the scalar and parallel gradient flow checks on pages 2–4. Numerical rounding in ODE integration can vary across platforms.
- **laws.py** checks the repeated-demand construction, the product inequality and its optimizer, the rank example and the pruning bounds on 3,125 finite systems.
- **attention.py** trains a positional attention head and a small nonlinear predictor on generated labels. It runs the checker and the deterministic search on all 4,096 goals in the first run. It repeats the held-out probability check for seven additional seeds. No external data, weights or network access are needed. Training is floating point. The search uses exact rational arithmetic after quantization.

The JSON files record the expected outputs. Figures can be regenerated from these files by running the first command below. The ZIP also includes the four rendered figures so the paper can be built directly with a standard TeX Live installation.

~~~sh
python figures.py
pdflatex -interaction=nonstopmode -halt-on-error Proof-access.tex
pdflatex -interaction=nonstopmode -halt-on-error Proof-access.tex
~~~

## Scope

A goal in the experiment supplies 12 visible bits. The policy learns which slot to read and how to use a supplied running parity. The checker, grammar, block boundaries and merge rule are specified in advance. A direct program can solve the same problem. This is a controlled test of probability aggregation. It gives no evidence of a complexity-class collapse or general mathematical discovery. The continuous-time bound concerns a different architecture. The mathematical arguments in the paper have not been formally verified.
