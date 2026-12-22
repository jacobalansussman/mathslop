# The Geometry of Learning

## When does a cheap representation learn quickly?

MathSlop, Learning Note 1, 22 December 2026. AI-assisted draft for review.

The paper compares a fixed mixture of linear updates with a learning rule that may change the mixture during training. The cost is the area under the squared training-error curve. Pages 2–9 prove a sharp bound and give three ways to reach or approach it. Pages 10–13 study update order, a recursive search, greedy step counts and access to a model's features. Page 14 applies the bounds to the EndBit table. Pages 15–17 show why the initial Jacobian, finite derivative data and a good training fit have different limitations.

Only page 14 depends on the exponent bounds in [EndBit Note 14](https://github.com/jacobalansussman/mathslop/blob/95e338348afcd13521d78d5cc2c038309826f7b0/papers/endbit/EndBit-angles.pdf). Those estimates are research drafts. The iteration counts concern fitting the full table. No decision-time or general transformer claim is made.

[Paper](Learning-geometry.pdf) · [Full source archive with figures](Learning-geometry-checks.zip) · [Research agenda](../../RESEARCH-GOAL.md)

## How to reproduce

Tested with Python 3.12.16. The requirements file pins the packages used. Work inside the extracted directory with assertions enabled.

    python3 -m venv .venv
    . .venv/bin/activate
    python3 -m pip install -r requirements.txt
    export OPENBLAS_NUM_THREADS=1
    for t in area models orders
    do
        python3 "$t.py" > "$t.new" && diff -u "$t.json" "$t.new" || exit 1
    done
    python3 figures.py

Download the archive for the vector figures or generate them with the commands above. The saved JSON files are example outputs. The numerical last digit can vary with platform and library versions. The derivative identities in models.py and the interval in orders.py use symbolic or rational arithmetic. The numerical integrations illustrate the analytic arguments. No computer proof assistant was used.

- area.py checks the planar construction, the coordinate allocation rule and finite grids through 1,025 coordinates. The two planar columns are the witness cosine and the attained ratio. The diagonal output adds the applicable bound as a third column.
- orders.py checks the ordered improvement, the greedy inequalities including the shortened last step, and a recursive search against 2,187 explicit words. The latter uses a prescribed terminal kernel and a grid of three choices.
- models.py checks seven derivative orders, integrates the two slow and fast models and checks the smooth approximation to the sharp example. Both delay tables list the slower time first.
- figures.py regenerates the four included vector figures. Building the paper does not require rerunning the figures.

With pdfLaTeX and the TeX packages in the preamble, compile twice.

    pdflatex -interaction=nonstopmode -halt-on-error Learning-geometry.tex
    pdflatex -interaction=nonstopmode -halt-on-error Learning-geometry.tex

## Open targets

Determine when switching cannot improve on a fixed mixture for a noncommuting dictionary. For trainable feature maps, find sufficient conditions on data and initialization that imply the directional access estimate on page 13. Any test should distinguish the two initializations on page 15.
