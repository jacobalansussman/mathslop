# Two Switches and a Storage Gap

[Note 6](../Two-switches.pdf) · [Series](../README.md) · [Research goal](../../../RESEARCH-GOAL.md)

A four-stage chain can have a larger limiting supplementary storage cost than the arbitrary correlated one-copy bound of Note 3. This directory includes the paper source, a decision procedure for the family and checks of the examples. The analytic proof covers all block sizes. The code checks finite cases and arithmetic. This is an AI-assisted draft for review.

## Reproduce the checks

Run these commands in the directory containing this README using CPython 3.10 or later. The checks have no third-party dependencies. Python 3.12 was used for the archived output.

```sh
python3 check.py > actual.json
diff -u results.json actual.json
```

An empty diff indicates agreement. The checks raise explicit exceptions and also run under Python's optimization flag. Seeded examples and floating-point display values can depend on the Python version. The numerical contradiction uses exact integers and fractions.

## Try three cases

The paper labels colors from 1. Python uses image tuples starting at 0. The table has one permutation per pair of switch settings. The number of rows must be positive and even, the number of columns positive and the color count even and at least four. The packet alphabet sizes are half the row count, the column count and half the color count.

```python
from switches import make_table, classify, edge_components

for p in [(0,1,2,3), (1,0,2,3), (1,0,3,2)]:
    table = make_table(p)
    print(p, classify(table), edge_components(table))
```

The answers in order are `attains`, `fixed point` and `attains`. The second case exchanges only the first two colors. The third exchanges the last two as well. The lists from `edge_components` count edges in the connected components on page 9.

| Function | Purpose |
| --- | --- |
| `normalize` | Relabel endpoints and return a table with identity first row and column |
| `classify` | Test equality by checking the generated group and orbit count |
| `stable_cuts`, `sign_rank`, `exact_weights` | Independently enumerate splits and check the proof on small alphabets. Call the weights routine only on positive cases |
| `greedy_list`, `roundtrip` | Construct a public covering list and run the four-color binary-switch code on a positive case |
| `check.constants` | Bound the error terms in the four-color contradiction by rational arithmetic |

The decision procedure is polynomial in the explicit switch table size. Exhaustive enumeration of splits is for cross-checks. The cover search grows exponentially in subblock length. Page 5 gives a polynomial-time construction in total input length for a fixed qualifying table using logarithmic subblocks.

## Scope of the tests

- All 331,776 four-color binary-switch tables normalize to 24 possibilities. Exactly 55,296 tables satisfy the equality criterion.
- The rank cross-check covers every permutation cycle type for 4, 6, 8, 10 and 12 colors plus 203 two-generator examples.
- The decoder checks exhaust all 451,776 legal blocks of lengths one through three combined over the four good normalized cases, plus 120 relabeled length-four samples.
- The quantitative proof gives a positive gap for the bad four-color cases. The actual limiting rate is unknown.
- The separate three-stage analysis on pages 14–16 uses the enclosure from [Note 5](../When-intervals-suffice.pdf) and its [certificate](../cuts/certify.py). That earlier certificate is not rerun by this script.

## Rebuild the paper

With the archived results present, run in a Python environment with the packages in requirements.txt.

```sh
python3 -m pip install -r requirements.txt
python3 paper.py
```

The output is Two-switches.pdf. Fonts for equations come from Matplotlib. Different font or rendering library versions may change the PDF bytes. The script prints the bottom position of each page as a layout check. A larger value gives more space above the footer.

The links above use the repository layout. The [series directory on GitHub](https://github.com/jacobalansussman/mathslop/tree/main/papers/geometry-of-representations) also contains all preceding notes.
