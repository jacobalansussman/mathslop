# Learning to Choose a Representation

Note 11 in [The Geometry of Mathematical Representations](https://github.com/jacobalansussman/mathslop/tree/main/papers/geometry-of-representations). The [paper](https://github.com/jacobalansussman/mathslop/blob/main/papers/geometry-of-representations/Routing.pdf) gives the models and proofs. All commands below run in the directory containing this file. Tested with Python 3.12.

## What the numbers certify

Write $R$ for the unrestricted single-swap optimum of Notes 6–8. Write $B_{\rm orb}$ for the adaptive single-letter entropy budget on page 2. The two claims have different scopes.

- $R \le B_{\rm orb} < 1.613840$ bits per trace. The previous upper bound was 1.629394693. Note 8's unrestricted lower bound $\log_2 3+0.0000115$ still applies.
- $B_{\rm orb} > 1.61383975$ even with arbitrarily many finite labels. A better analysis of the same labels or a different block code could still improve the bound on $R$.

The checks cover the finite inequalities behind these claims. The passage from an entropy budget to a code, the broadcast transition and the switching results rely on the written proofs. This is a research draft for independent review.

## Reproduce the exact checks

Only the Python standard library is needed. Optimized mode is fine. Failed inequalities raise exceptions.

```sh
python3 -O check.py > actual.json
diff -u results.json actual.json
python3 -O examples.py > more.json
diff -u examples.json more.json
```

- `directed.py` supplies rational upper bounds on logs and powers, adapted from Note 8. Reciprocal arguments or subtraction give lower bounds where needed.
- `check.py` checks the 65 channels and 3 direct choices, verifies coverage of the price rectangle and checks 6,000 mixed coefficients. It runs `lower.py` to cover a segment and a triangle with rational simplices. This second check uses no fitted tables.
- `examples.py` checks the two local modes, the prism incidence example and rational intervals for the scaled improvement from changing updates.
- For a readable copy of the certificate run `gzip -dc certificate.json.gz | python3 -m json.tool > tables.json`. Each element of `heads` is a list of four tables giving channel probabilities and three sets of reference probabilities. Divide rows by their sums. The pair order is lexicographic on unequal ordered pairs from 0 through 3. Each entry in `cells` gives two indices, a depth and four mixtures in corner order (0,0), (0,1), (1,0), (1,1). The paper gives the scaling on page 19.

## Try the numerical search and selector

```sh
python3 -m pip install -r demo-requirements.txt
export OPENBLAS_NUM_THREADS=1
python3 learn.py
python3 select_channel.py --help
python3 select_channel.py
python3 select_channel.py 4 1 0 2 0 0 5 2 4 1 2 1
```

`learn.py` starts from the structural mask with a fixed seed. It compares uniform, adversarial and half-uniform fitting for one price. Its reference output is `demo.json`. It illustrates the feedback step and does not generate the proof certificate. Numerical results can vary with the solver. No neural network training is required.

`select_channel.py` takes 12 nonnegative integer counts of the aligned pairs (A,Y) with positive sum. The default is uniform, recorded in `selection.json`. The program symmetrizes the frequencies, solves a linear program and checks the resulting mixture with rational bounds. Divide the integer weights in the output by their sum. Indices 0, 1, 2 mean constant, A, Y. Larger indices select `heads[index-3]`. The result chooses a channel for the given type. The full block coding procedure is an existence argument on page 3.

## Build the paper

```sh
python3 -m pip install -r requirements.txt
python3 paper.py
```

This writes `Routing.pdf` using the supplied numerical records. The companion [Geometry of Learning paper](https://github.com/jacobalansussman/mathslop/blob/d574f697648650ee9cafe43f8c3ae01073aa0097/papers/geometry-of-learning/Learning-geometry.pdf) poses the question addressed on pages 15–16.
