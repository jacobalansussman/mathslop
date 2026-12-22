# The Geometry of Optimal Representations

Note 4 in the Geometry of Mathematical Representations series. AI-assisted research draft for independent review, 22 December 2026.

How much extra storage is needed if one collection of labels must work for every allowed operation? The full input is available to an offline encoder. Each operation reads specified states and receives a packet with a fixed number of choices. Its outputs must agree with the states that any other path would produce. Every input must decode correctly.

The paper gives an exact finite feasibility criterion and a limiting storage formula. The proofs also give bounds on the number and sizes of auxiliary variables in a particular construction. They do not give a general bound on computation time or on the block size needed to approach the limiting optimum.

## Reading guide

| Pages | Question |
| --- | --- |
| 2–5 | What must a state distinguish, which states work together, and what lower bound matches the best storage rate? |
| 6–7 | How can one reuse searches related by symmetry and rule out impossible correlations? |
| 8–10 | How many shared choices are needed to describe the construction from Note 3? |
| 11–15 | Why do one-copy bounds differ, and how many bits must be grouped to attain the optimum for pair or triple recovery? |
| 16–17 | Can a complicated private label improve on keeping part of the requested message? |
| 18–19 | What was checked, which questions remain, and how does this relate to prior work? |

## Reproduce the experiments

From this directory, run the following with Python 3.10 or later. The mathematical tests use the standard library. The recorded environment used CPython 3.12.16.

```sh
python3 check.py > actual.json
diff -u results.json actual.json
```

The checks include independent partition enumeration, exhaustive search versus variable elimination, exact conditional support calculations, small hitting sets, field codes and a scheme for five receivers. The random examples use fixed seeds. These tests check finite instances. The paper contains the arguments for arbitrary sizes.

To regenerate the PDF from the paper source and the recorded results, run these commands in a Python environment with the pinned packages available.

```sh
python3 -m pip install -r requirements.txt
python3 paper.py
```

The output is Optimal-representations.pdf in the working directory. The repository keeps its published copy one level above this directory.

## Try the four-object example

In finite.py each column has one value per object. The first three vertices have constant views. The last one must output the object. A packet with one possible value carries zero bits.

```python
from finite import solve, valid

constant = (0, 0, 0, 0)
identity = (0, 1, 2, 3)
views = [constant] * 3 + [identity]
edges = [((i, j), (3,), 1) for i, j in [(0, 1), (0, 2), (1, 2)]]
caps = [2, 2, 2, 1]
states = solve(views, views, caps, edges)
assert states is not None and valid(views, views, caps, edges, states)
print(states)
```

The three binary partitions give the first bit, the second bit and their parity, up to renaming. Set the first capacity to one and no feasible system remains. The solver enumerates partitions and is intended for small inputs.

## Recover eight bits from any two of 17 summaries

```python
from designs import Field, min_pair_block, min_triple_block

k = min_pair_block(17)
field = Field(k // 2)
directions = field.rows(17, 2)
rows = [directions[i] for i in (3, 11)]
source = (7, 13)
labels = [field.dot(row, source) for row in rows]
assert field.decode(rows, labels) == source
print(k, labels, field.decode(rows, labels))

k = min_triple_block(18)
field = Field(k // 3)
directions = field.hyperoval(18)
rows = [directions[i] for i in (0, 4, 15)]
source = (7, 13, 1)
labels = [field.dot(row, source) for row in rows]
assert field.decode(rows, labels) == source
print(k, labels, field.decode(rows, labels))
```

The pair and triple formulas require at least three and four summaries respectively. They concern exact recovery at the optimal rate with binary input. The stochastic lower bound is for the ancestor-closed class defined on page 8. General correlated random descriptions obey different rules. The open question for chains with only single-input actions remains separate.
