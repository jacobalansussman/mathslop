# When Interval Counts Suffice

Note 5 in the Geometry of Mathematical Representations series. AI-assisted research draft for independent review, 22 December 2026.

For each interval, let its two overlapping halves share the observation at the cut. Compute the connected component in the bipartite support graph of these halves. Theorem 1 characterizes sharpness for every weighting at a fixed law by conditional independence given the component. It also constructs a compatible path of partitions. The stronger question of whether the randomized one-copy formula is always exact remains open.

## Reproduce

Python 3.12.16 was used. The checks use only the standard library. Allow roughly 15 seconds on a typical recent machine.

```sh
python3 check.py > actual.json
diff -u results.json actual.json
```

To run only the two numerical certificates, use `python3 certify.py`. Its output is the certificates array in results.json. The certificate uses Python Decimal with explicitly directed operations and correct nearest rounding for ln and exp. The comparison covers the full sorted ternary probability simplex. The parameter search is unnecessary for verification. The finite partition tests use exact rational comparisons.

The program files serve different roles.

| File | Purpose |
| --- | --- |
| cuts.py | Ordered intervals, common parts, conditional dependence, explicit states, bounds and first endpoint test |
| strategies.py | Original Note 3 partition enumerator and dynamic program for comparison |
| check.py | Exhaustive small supports, seeded longer chains, strict witnesses, endpoint checks and rate certificates |
| certify.py | Upper and lower rate bounds using tangent majorants, recursive subdivision and rational posterior tables |
| paper.py | Full text and typesetting of the 14-page draft |

To rebuild the PDF from results.json in the current directory, install the optional typesetting dependencies first.

```sh
python3 -m pip install -r requirements.txt
python3 paper.py
```

## Two small examples

A trace is a row of visible observations. A dictionary maps pairs of inclusive stage indices to nonnegative integer weights. The exact cost returned is 2 raised to the product of total input mass and the unnormalized weighted entropy in bits, before packet credits.

```python
from itertools import product
from cuts import Chain, ordered
from strategies import Graph, bits

rows = [(x,y,x,y) for x,y in product(range(2),repeat=2)]
chain = Chain(rows)
weights = {(0,3):1, (1,2):1}
states = chain.construct(weights)
print(ordered(3, weights))
print(states)
cost = chain.cost(weights,states)
assert chain.clean() and cost == chain.baseline(ordered(3,weights))
print(bits(cost, len(rows)))
```

This next chain passes every consecutive three-stage check and fails at both cuts of the whole interval. The exact dynamic program tests the deterministic one-copy comparison. Page 6 gives the argument for the stronger lower bound over all block lengths.

```python
from cuts import Chain
from strategies import Graph

rows = [(0,0,0,0), (0,0,0,1), (1,0,0,0)]
chain = Chain(rows)
print([k for k,d in chain.delta.items() if d>1])
weights = {(0,1):1, (1,3):1, (0,3):1}
best, path = Graph(rows).solve(weights, reduced=False)
assert best > chain.baseline(weights)
```

## Interpretation

The sharp weighted criterion compares the interval lower bound with the optimum over all compatible states. Failure produces some weights with a gap. A single fixed packet schedule may still give a sharp peak rate. Cases I and II on pages 9–12 separately establish gaps at explicit packet sizes. Computational checks are not formal proof verification.
