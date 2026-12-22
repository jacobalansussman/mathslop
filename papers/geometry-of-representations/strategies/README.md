# Compression strategies in sequence

Source for Note 3 of *The Geometry of Mathematical Representations*. The repository carries the PDF and the checks archive in the parent folder. The archive contains this source folder.

The question is how much memory an exact decoder needs to move through a finite sequence of representations. The sender knows the full trace. Only the receiver's current visible word, a stored label, a fresh packet and the public time index are available at the next step. The limiting rate counts bits of peak label storage per copy, conditional on the visible word.

## Main results

- Pages 2–5 give the regularized formula for every fixed finite chain. A backward recursion groups partitions according to their future costs. It preserves the optimization at a fixed block size and source law.
- Pages 6–8 and 14 compare the block formula with two one-copy bounds. An unrestricted one-copy characterization for general chains remains open in this draft.
- Pages 9–12 give an explicit example for any number of stages from three onward. Every proper marginal agrees in the two systems. The memory ratio tends to 4/3 as the field size grows.
- Page 13 gives an independent way to use a matrix norm bound as a certificate in the interval dual.

## Reproduce the checks

Use Python 3.10 or later in this directory. Only the standard library is needed for the checks.

```sh
python3 check.py > actual.json
diff -u results.json actual.json
```

`strategies.py` enumerates refining partitions and minimizes a fixed nonnegative combination of interval costs using exact rational comparisons. For a fixed source law and block size the optimization has a finite strategy graph. Represent several copies by passing grouped observations as the columns of the traces. Enumeration can grow rapidly.

```python
from itertools import product
from strategies import Graph, bits

traces = [(a, b, c, a ^ b ^ c) for a, b, c in product(range(2), repeat=3)]
g = Graph(traces)
print(g.compress())                       # [1, 28, 25, 1]
v, path = g.solve({(0, 3): 1})
print(bits(v, g.total), path)             # 2.0 [0, 18, 164, 0]
print([g.rows[i][j] for i, j in enumerate(path)])
```

The weights in the example put all mass on the full interval. A path entry is the index of an actual partition. The reported bit cost is the weighted sum **before** subtracting packet credits. To obtain the normalized dual cost, subtract the sum of the weighted packet rates and divide by the sum of interval weights, using consistent units per block. The code assumes positive integer counts for the trace law and nonnegative integer weights on intervals.

`planes.py` contains the field encoders, a receiver step that does not see the original data, and the proved rate bounds. Use an odd prime and at least one middle stage. The parabolic code works on a multiple of three copies.

```python
from planes import bounds, make_trace, encode, step

p = 101
words = tuple(make_trace(p, ((i, 7), (8, i), (9, 1)), 2*i, True)
              for i in range(3))
label, packets = encode(p, words, True)
visible = tuple(t[0] for t in words)
for i, packet in enumerate(packets):
    visible, label = step(p, True, i, 2, visible, label, packet)
    assert visible == tuple(t[i+1] for t in words)
print(bounds(p))
```

`check.py` compares the two graph algorithms with full path enumeration, checks packet scheduling, verifies deletion multiplicities and decoder outputs, and tests the cubic inequality with exact integers. The small exhaustive plane checks place each trace in all three roles, then seeded tests mix independent traces. `results.json` is the expected output.

## Rebuild the PDF

```sh
python3 -m pip install -r requirements.txt
python3 paper.py
```

The generator reads the check totals from `results.json` and produces `Strategies-in-sequence.pdf` in this directory. The checks do not prove convergence, certify an optimum over all block sizes or constitute a formal verification. The proofs are an AI-assisted research draft for independent review.
