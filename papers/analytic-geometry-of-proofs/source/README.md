# Reproducing Note 1

[Track](../README.md) · [Paper](../Proof-continuation.pdf)

## Try the closed loop

From this directory run the decoder with Python 3.10 or newer. It uses only the standard library. The tests were run with CPython 3.12.16.

```sh
python3 decode.py
python3 decode.py ROOT L R LL LR RL RR RRL LRR
python3 -O run_all.py
```

The first two commands print 2 and 3 respectively. The second input changes nine decisions and lies outside the sampling ball. Each argument is a path from the root, with L for left and R for right. Supply the set of positions where the rule is one. All remaining choices are zero. ROOT denotes the root.

The decoder uses [cycle.json](cycle.json) and [answers.json](answers.json). The first list records which bit to toggle on each move, starting from the zero word. The empty string denotes the root. The second gives the two-bit goal as a decimal integer **before** each move. The final move returns to the origin. The command disables the original rule and evaluator functions before reconstructing the tables. It uses the specified height, ordering, sharing promise and query locations from the paper.

The reconstruction assumes an upper bound on linear dimension at each height. A successful fit to the observations cannot certify that promise for an arbitrary black box. The independent target comparison in the verifier uses the original supplied finite model.

## What the checks establish

| Program | Record | Test |
| --- | --- | --- |
| [proof_derivatives.py](proof_derivatives.py) | [Derivatives](proof_derivatives.json) | Count mixed differences by size. Check the leading coefficient against output-count parity and literal inversion through height four. |
| [exhaustive.py](exhaustive.py) | [Four-site check](exhaustive.json) | Test Theorem 2 for all 65,536 functions and 16 rank profiles on a four-site path. Compare each feasible case against literal uniqueness. |
| [continuation.py](continuation.py) | [Recovery](continuation.json) | Build the fixed probe plan, invert binary pivot matrices, reconstruct all joins and check paired states for heights 5 to 12. |
| [radii.py](radii.py) | [Radii and competing words](radii.json) | Verify the finite span calculations, compute costs at every node and independently find the first disagreement with each modified rule by minimum-cost recursion. |
| [circuit.py](circuit.py) | [Loop audit](circuit.json) | Check the simple cycle, observations, required vertices, error-free recovery and exact goal counts. |
| [typed.py](typed.py) | [Type matching](typed.json) | Evaluate all binary endpoint assignments on eight arrows. Verify the two first-loss distances and check the endpoint formulas for one to six bits. |

The [runner](run_all.py) compares each JSON record, compares the three vectors of goal counts and regenerates the coordinates of the figure. Algorithmic checks remain active with Python optimization. No package installation is needed for these tests.

### Why a small computation can check all inputs

Each child state is a pair of outputs from the reference and reconstructed rules on the same subtree. For each ordered pair of child pairs and each rule bit, apply both transitions. Add the product of the two child multiplicities. Induction accounts for every input exactly once. At the root the verifier tests equality of both readout bits for each reachable pair. Matching only the frequencies would be insufficient.

The four integer counts at height eight agree with [Representation Note 12](https://github.com/jacobalansussman/mathslop/blob/75ff82b1e3260989484ed4b85ad94c201a7e8a45/papers/geometry-of-representations/learning/proof_results.json). The four relevant bits are taken before the coordinate change in that experiment. The six additional history bits never affect them.

### How the loop was found

The search used the 464 required vertices and optional vertices within distance five adjacent to at least two required vertices. Candidate edges toggle one bit and have at least one required endpoint. An integer program requests degree two on each required vertex and degree zero or two elsewhere. It penalizes extra vertices and adds small tie-breaking costs. When several cycles occur, require at least two edges leaving each component and solve again. The checked list of moves is the witness. The search is unnecessary for verification and no optimal length is claimed.

## Rebuild the paper

```sh
python3 draw_loop.py > loop.tex
tectonic Proof-continuation.tex
```

The [LaTeX source](Proof-continuation.tex) uses Libertine, newtxmath and TikZ. Tectonic may need to download packages on the first build. [draw_loop.py](draw_loop.py) derives the plot from the checked cycle. The resulting 14-page PDF may differ at the byte level across builds. The archive contains the source and data. The paper and track links in this guide refer to the repository layout.
