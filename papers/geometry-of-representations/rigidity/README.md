# Structural Rigidity and Phase Transitions

Reproduction materials for Note 10 of MathSlop’s Geometry of Optimal Representations series. The paper is an AI-assisted draft for independent review. The tests below check finite examples. They do not formally verify the proofs or establish priority.

## Run the finite checks

In this directory, with Python 3.11 or later, run

```sh
python3 -O check.py > actual.json
diff -u results.json actual.json
```

The checker uses the standard library. An explicit failure raises an exception even when Python assertions are disabled. A successful comparison produces no differences.

- `hierarchy` enumerates the maximal boxes in each tag of the example on pages 11–12, checks the projected products and recomputes the neighbor fractions including inactive-coordinate slices. The seven tables have 5, 15, 40, 100, 240, 560 and 1,280 legal tuples. The test uses integer counts and exact fractions.
- `parity` compares every projection onto all but two positions for both parity tables on three through ten bits, for 164 choices in total. It checks the last-coordinate fiber sizes.
- `finite_block` tries all products of size-two lists for two-copy unequal ternary pairs and two-copy even parity triples. The products with the largest intersections contain four legal blocks in each test.
- `mixture` uses decimal arithmetic at precision 76 to recompute marginal and joint entropies from all tuple probabilities for an example at depth three. It checks cancellation and reports rounded values. This is a numerical illustration, without a certified rounding enclosure.

## Rebuild the paper

With Python 3.12 in a fresh environment, run

```sh
python3 -m pip install -r requirements.txt
python3 paper.py
```

The generator reads `results.json` from the working directory and writes `Rigidity.pdf`. PDF bytes may depend on the environment. The distributed archive was rebuilt and checked against the paper in the same environment.

## Scope

Theorem 2 classifies straight crossings for asymptotic list-intersection loss on fixed finite relations. Theorem 13 gives a uniform bound using the distance to the set of zero loss. Proposition 7 explains when the loss equals the extra common rate in a zero-error broadcast. Proposition 8 limits how that connection can extend. Theorems 10–12 concern the general offline network with finite affine counting bounds. The earlier papers linked on page 21 supply the network dual and the three-color example.
