# When constraints interact

MathSlop · The Geometry of Learning · Note 5 · 22 December 2026

AI-assisted mathematical draft for independent review. This folder accompanies [the paper](../Couplings.pdf). The [archive](../Couplings-checks.zip) also contains the three rendered figures. The paper defines its model from scratch. [Note 4](../Interactions.pdf) gives the original additive experiment.

## What is being learned?

A scalar measurement reports a function of constraint responses. The learner infers coefficients by fitting a linear readout in products of candidate responses. The paper specifies the candidate family, scaling rules and measurement interface. It distinguishes using the constraints, predicting the observable score and uniquely explaining it. Full polynomial identification assumes a known degree ceiling. A mixed probe requires combining independent internal response vectors before the last function acts.

The sharp pair theorem applies to distinct coordinates in each row, a common row size and a power of a row sum. Pure powers are observed on the zero auxiliary slice. The paper separately treats the full response used in Note 4. The bounds concern identifiability and information, with no general efficiency or neural training claim.

## Reproduce

Use Python 3.11 or later with the packages in requirements.txt. Use a standard TeX Live installation with pdfLaTeX, the Palatino and Helvetica packages and the packages in the preamble. Run in this directory. Each check emits JSON to standard output. The diff commands compare against the supplied results.

~~~sh
python -m pip install -r requirements.txt
export OPENBLAS_NUM_THREADS=1
for name in symmetry blocks boundary recover silent tangent states sparse
do
    python "$name.py" > "$name.new" || exit 1
    diff -u "$name.json" "$name.new" || exit 1
done
python figures.py
pdflatex -interaction=nonstopmode -halt-on-error Couplings.tex
pdflatex -interaction=nonstopmode -halt-on-error Couplings.tex
~~~

## Check guide

| Program | What it tests |
| --- | --- |
| symmetry.py | Alternating sums over membership patterns and cancellation under the specified probes |
| blocks.py | Exact ranks on fixed unions and signs of the central coefficients |
| boundary.py | The 72-column example, its rank defect and recovery after a single mixed measurement |
| recover.py | Eighteen tasks with an unknown row list and polynomial responses through degree two or three |
| silent.py | Five joint effects hidden among 120 candidates with no linear signal |
| tangent.py | Certified scales and rounding in a nonpolynomial example with added measurement error |
| states.py | Merging histories under signed products and comparison with explicit suffix scores |
| sparse.py | Sparse discovery on 256 coordinates with no linear signal, signed integer coefficients and bounded noise |

The check programs use fixed seeds where they sample. The rank and recovery checks use exact arithmetic. Plotting uses floating point. The scripts illustrate and test special cases of the arguments. They do not formally verify the universal theorems.
