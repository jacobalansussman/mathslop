# Can a learner escape?

Geometry of Learning · Note 3 · 22 December 2026

The paper gives a smooth family of training losses with a supplied global fit. A strict local minimum at the origin and a local direction of improvement are complementary alternatives. Pages 5–6 use this family to translate Cook–Reckhow and several complexity hypotheses. Pages 7–14 analyze exactly which observations preserve the useful directions and what changes when a learner sees only binary feedback.

## Reproduce the checks

Use Python 3.12 in a fresh virtual environment. The reference run used Python 3.12.16. The scripts create their own small instances. They need no trained model, outside data or downloaded weights. With Python assertions enabled, run

~~~sh
python -m pip install -r requirements.txt
for t in landscape order measurements
do
    python "$t.py" > "$t.new" || exit 1
    diff -u "$t.json" "$t.new" || exit 1
done
~~~

- **landscape.py** implements the general smooth loss, sign directions and radial formula. It tests the gap on integer and rational points and the sign formula and endpoint values on generated tasks.
- **order.py** compares all projected tables below the cutoff on the two parity constructions. It also checks the six-index example with identical sign scores and different continuous values.
- **measurements.py** interpolates exact sign scores from a fixed set of scalar loss probes, checks ranks by symbolic determinants, and exhausts the small binary feedback examples.
- **figures.py** draws the three sets of analytic curves. No measured learning rates appear in them.

Generate the figures and build with a standard TeX Live installation. The ZIP includes the three vector figures, so its first command is optional.

~~~sh
python figures.py
pdflatex -interaction=nonstopmode -halt-on-error Basin.tex
pdflatex -interaction=nonstopmode -halt-on-error Basin.tex
~~~

## Interpretation

The order cutoff concerns a specific observation channel consisting of aggregated joint counts of row positions. The measurement count lower bound concerns exact recovery of the entire sign score at unbounded multiplicity. The binary feedback bound concerns the first successful reply with no other access to the task. These restrictions are different.

The equivalences are reductions. They give no proof of a class collapse or separation. A meta network in this note is a bounded bit computation implemented with neural gates. No claim is made that training will automatically produce such a controller. This is an AI-assisted draft with exact finite checks and mathematical arguments for independent review. There is no proof-assistant verification or priority claim.
