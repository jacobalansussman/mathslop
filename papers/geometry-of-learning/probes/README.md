# Which measurements reveal hidden interactions?

MathSlop · The Geometry of Learning · Research note 6 · 22 December 2026

AI-assisted mathematical draft for independent review. See [the paper](../Probes.pdf), [the complete archive](../Probes-checks.zip) and [the preceding note](../Couplings.pdf). The paper defines the model and normalization from scratch.

## Main claims and scope

For products of powers of sums over simple equal-size sets, four input values suffice at and above the degree threshold of Note 5. Three can fail even if the learner changes them between probes. In the four-coordinate example the learner chooses a probe alphabet from a supplied menu and identifies the correct response power from three alternatives. Signed real coefficients are allowed. Exact recovery under bounded noise means identifying the support with a specified minimum magnitude, together with approximate weight estimates.

The guaranteed procedure on pages 9–12 has large worst-case query costs. The cheaper runs on pages 14–16 are synthetic tests. Their stopping rules and sample counts have no worst-case guarantee. The local measurement rule and the class of possible powers are supplied to the learner.

## Reproduction

Tested with Python 3.12, the pinned packages and pdfLaTeX. Run the following in this folder with a standard TeX Live installation including mathpazo and helvet.

~~~sh
python -m pip install -r requirements.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
for name in selectprobe certify localproof collision noisy series nested
do
    python "$name.py" > "$name.new" || exit 1
    diff -u "$name.json" "$name.new" || exit 1
done
python figures.py
pdflatex -interaction=nonstopmode -halt-on-error Probes.tex
pdflatex -interaction=nonstopmode -halt-on-error Probes.tex
~~~

Each check emits JSON. Some read the recorded menu choice from selectprobe.json. Run the selection comparison first. Floating-point diagnostics can vary across platforms. Exact matrix certificates require the integer positivity tests to pass. A proposed basis that fails the test produces an error even when the true matrix is positive. The numerical search treats very small eigenvalues as unresolved. It does not prove rank deficiency by rounding.

| Program | Check |
| --- | --- |
| selectprobe.py | Scores 12 alphabets on 15 projected blocks and selects the strongest worst-case numerical score |
| certify.py | Proves a lower bound for the selected alphabet on all 15 complete-row blocks with exact integers |
| localproof.py | Proves two matrix inequalities for each of 15 blocks allowing restricted outside rows |
| collision.py | Computes exact gaps for the two 144-term systems and varying fourth letters |
| noisy.py | Recovers the power and the seven active pairs from noisy observations in 256 dimensions |
| series.py | Repeats power and support discovery on 36 additional hidden tasks |
| nested.py | Tests a targeted local readout with noise chosen to maximize error for its weights |

The numerical fit in noisy.py explicitly pads a residual estimate for rounding. It serves as a diagnostic under the usual floating-point model. The tests of the exact matrix inequalities use a different argument, described on page 12. The proofs are mathematical arguments without proof-assistant verification.
