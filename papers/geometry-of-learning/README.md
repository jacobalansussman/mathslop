# The Geometry of Learning

## Which measurements reveal hidden interactions?

MathSlop, Learning Note 6, 22 December 2026. AI-assisted draft for review.

For products of powers of equal-size row sums with at least three distinct vertices per row, the learner needs four input values per measurement in the worst case. Three can fail forever. Four well-chosen values suffice whenever unrestricted probes identify every coefficient in all dimensions. Pages 3–6 prove the threshold and extend the counting argument to higher orders. Pages 7–12 give a local readout, a recursive search and noise guarantees.

The controller compares 12 candidate alphabets, then identifies a hidden response power and seven real-valued effects in 12,889 noisy readings on a synthetic task. The fast run uses a shorter stopping rule than the proof. The paper reports the worst-case assumptions, exact integer matrix checks, 36 additional tasks and a two-system ambiguity threshold.

[Paper](Probes.pdf) · [Archive with figures](Probes-checks.zip) · [Source and reproduction instructions](probes/) · [Research agenda](../../RESEARCH-GOAL.md)

## When constraints interact

MathSlop, Learning Note 5, 22 December 2026. AI-assisted draft for review.

The outer response in Note 4 can now contain products of hidden row responses. Pages 3–5 show what survives a nonlinear response near the origin. Pages 6–8 prove a sharp threshold for identifying pair effects in the simple row model. Pages 9–14 show how alternating symmetries can hide three-way and higher effects. Some cases require mixing multiple internal response vectors before the final operation. Separate scalar queries cannot substitute for this access.

Pages 20–22 turn the local rank test into an algorithm for sparse discovery. In a high-precision synthetic example the learner finds seven signed pairs among more than 15 quadrillion candidates using 39,476 scalar readings. All first-order effects vanish. The learner knows the individual feature rule, interaction order and a sparsity bound. The note gives no guarantee for general neural network training.

[Paper](Couplings.pdf) · [Archive with figures](Couplings-checks.zip) · [Source and reproduction instructions](couplings/) · [Research agenda](../../RESEARCH-GOAL.md)

## Which interactions should a learner measure?

MathSlop, Learning Note 4, 22 December 2026. AI-assisted draft for review.

A controller probes the smooth loss of Note 3 without the hidden row list, row size or support counts. It identifies the row size, fits a linear readout to single-row responses, and uses recursive tests to identify every support and its multiplicity. A second algorithm works with exact sign scores alone. Pages 7–8 bound the precision needed after normalization. Pages 12–15 build the smallest layered machine preserving every future score in a fixed order and test the result. Page 16 gives a transfer certificate for noisy examples of an unknown additive response.

The experiments include 128 noisy discovery tasks and an exhaustive sign test on 32,768 small systems. The measurement template, learning rule and recursive procedures are supplied. Finding the relevant interactions can still leave an expensive search.

[Paper](Interactions.pdf) · [Archive with figures](Interactions-checks.zip) · [Source and reproduction instructions](interactions/) · [Research agenda](../../RESEARCH-GOAL.md)

## Can a learner escape?

MathSlop, Learning Note 3, 22 December 2026. AI-assisted draft for review.

The same smooth network can have a known perfect fit and a difficult local question. In the constructed family, a short checkable certificate for every trapped origin is equivalent to NP = coNP. A uniform polynomial-time controller that always finds a nearby improvement when one exists is equivalent to P = NP. Pages 5–6 and 13 distinguish randomized and nonuniform variants.

Pages 7–14 separate what the learner can observe from what it can compute. Pair counts preserve every improving sign choice for triples. For rows of four, even the complete collection of three-position counts can leave the required answers disjoint. This is a sharp limit in a specified observation model. The paper proves equivalences and finite bounds. It does not resolve a complexity-class equality or train a general neural prover.

[Paper](Basin.pdf) · [Archive with figures](Basin-checks.zip) · [Source and reproduction instructions](basin/) · [Research agenda](../../RESEARCH-GOAL.md)

## When can a learner find a proof?

MathSlop, Learning Note 2, 22 December 2026. AI-assisted draft for review.

The first result gives matching bounds up to constants at fixed accuracy for training time in a family of parallel scalar networks. It distinguishes the two initializations in Note 1. The rest of the paper studies when sharing information between different proof histories makes verified search efficient.

A single proof can have exponentially small probability while valid proofs together carry substantial probability. Pages 11–12 give a deterministic search guarantee when enough of that probability passes through a small family of compatible states. Pages 13–14 test it with a trained attention head on a synthetic proof language. Pages 15–18 bound the effects of prediction error and distinguish short proofs from efficient discovery. The proof grammar and the state used for merging were supplied in the experiment. No complexity-class collapse is claimed.

[Paper](Proof-access.pdf) · [Archive with figures](Proof-access-checks.zip) · [Source and reproduction instructions](access/) · [Research agenda](../../RESEARCH-GOAL.md)

## When does a cheap representation learn quickly?

MathSlop, Learning Note 1, 22 December 2026. AI-assisted draft for review.

The paper compares a fixed mixture of linear updates with a learning rule that may change the mixture during training. The cost is the area under the squared training-error curve. Pages 2–9 prove a sharp bound and give three ways to reach or approach it. Pages 10–13 study update order, a recursive search, greedy step counts and access to a model's features. Page 14 applies the bounds to the EndBit table. Pages 15–17 show why the initial Jacobian, finite derivative data and a good training fit have different limitations.

Only page 14 depends on the exponent bounds in [EndBit Note 14](https://github.com/jacobalansussman/mathslop/blob/95e338348afcd13521d78d5cc2c038309826f7b0/papers/endbit/EndBit-angles.pdf). Those estimates are research drafts. The iteration counts concern fitting the full table. No decision-time or general transformer claim is made.

[Paper](Learning-geometry.pdf) · [Full source archive with figures](Learning-geometry-checks.zip) · [Research agenda](../../RESEARCH-GOAL.md)

## How to reproduce Note 1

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

Determine when switching cannot improve on a fixed mixture for a noncommuting dictionary. Extend the initialization test of Note 2 to networks that share parameters. For proof discovery, learn when two histories can safely share a state, then compare against exact formal states under the same computation budget. The first experiment to try is on page 19 of Note 2.
