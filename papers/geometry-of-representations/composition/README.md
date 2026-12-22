# When do local compressions compose?

Note 2 in *The Geometry of Mathematical Representations*. The PDF and the archive are in the parent directory of the repository. The archive contains this directory and everything needed to regenerate the text, equations and tables using the dependencies below.

A sender sees an entire legal trace. At each step the receiver has only the visible value, its retained label, the time index and a fresh packet. Recovery must be exact for every legal trace. Initial loading is free up to the first label budget. Packet costs, persistent storage and execution time are separate quantities.

## Reproduce the finite checks

Use Python 3.10 or later from this directory. No external packages are needed for these checks.

```sh
python3 check.py > actual.json
diff -u results.json actual.json
```

- `compose.py` computes binary interval ranks, minimum stored widths, an optimal packet schedule, its disjoint interval certificate and the actual linear transformations. It also implements the graph recursion and the backward classification by legal future sets.
- `cosets.py` enumerates all subgroups of the additive group of integers modulo four times integers modulo two. It checks the sizes of the refined cosets and the packet budgets.
- `check.py` exhaustively checks the small cases described on page 14, runs seeded larger examples and checks both constructions for the ternary counterexample. For two copies the lower bound is the counting argument on page 7. The program checks its numerical inequality and the covering construction.
- `results.json` records the expected counts. These tests cover specific finite instances. The limiting rates and stability claims rely on the proofs in the draft.

## Try an example

Represent a binary linear form by a nonnegative integer. Bit j selects coordinate j. An empty tuple of rows is a constant observation. Use one entry in the memory tuple per stage, including a terminal zero, and one entry in the packet tuple per transition.

```python
from compose import interval_demands, min_packets, column_codes, linear_map, apply

visible = ((1,), (2,), (4,), (8,))
demands = interval_demands(visible)
rates, witness = min_packets(demands, (1, 1, 1, 0))
print(rates, witness)  # (0, 1, 1) ((0, 3),)
codes = column_codes(visible, rates)
print(codes)  # (((2,), ()), ((), (4,)), ((), (8,)), ((), ()))

source = 0b1011
state = apply(visible[0] + codes[0][0], source)
for i in range(len(rates)):
    local = visible[i] + codes[i][0]
    packet = codes[i][1]
    target = visible[i + 1] + codes[i + 1][0]
    decoder = linear_map(local + packet, target)
    fresh = apply(packet, source)  # sender
    state = apply(decoder, state | (fresh << len(local)))  # receiver
    assert state == apply(target, source)  # independent check
```

The witness uses the whole interval from stage 0 through stage 3. After the first bit is fixed, there are eight futures. One saved bit and two fresh bits distinguish them all. Changing the observations to `((1,), (2,), (1,), (2,))` makes the optimum zero fresh bits.

## Rebuild the PDF

Use an isolated environment if desired. The versions in `requirements.txt` were used to produce the repository copy.

```sh
python3 -m pip install -r requirements.txt
python3 paper.py
```

The output is `When-compressions-compose.pdf` in the working directory. The generator reads `results.json` for the check counts. It prints the bottom position on each page and flags layout overflow. The mathematical development is an AI-assisted research draft for independent review.
