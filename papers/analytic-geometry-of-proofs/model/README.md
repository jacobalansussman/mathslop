# Can a learner discover its own assumptions?

Reproduction materials for Note 3 of the Analytic Geometry of Proofs. The Python programs use only the standard library and were tested on CPython 3.12.16. The paper source is self-contained.

## Reproduce

From this directory run

```sh
python3 -O audit.py
python3 -O check_pivots.py
python3 -O repair.py
tectonic Assumptions.tex
```

The first command regenerates results.json and pivots.json. The second independently checks the rank witnesses in pivots.json. The third regenerates repair.json. Only the last command needs a TeX installation. None of the checks relies on Python assertions.

The tree has a bit at every site. Strings use preorder, with the root first, then the left subtree, then the right. An answer is an integer encoding a vector over the binary field. A width profile lists the minimum linear dimensions from the leaves upward, omitting the final output. All inputs are legal in this model.

## Learn with a ceiling

```python
from structure import learn

def parity(w):
    return w.count("1") % 2

program, report = learn(4, 3, parity)
print(program.widths, report["queries"])
# (2, 2, 2) 19328
```

An integer ceiling applies at each proper height. A tuple gives a separate ceiling for each height. The routine learn_union accepts a list of alternative tuples and shares the query cache. The learner reads exactly the inputs whose counts of distinct subtrees fit an allowed tuple. Recovery is guaranteed only inside that promise. The function size(H, K) counts the probes by a recurrence and remains practical beyond the sizes that can be enumerated. A theoretical optimum can be extremely expensive.

## Learn with a checker

```python
from feedback import discover, compare
from examples import reference

teacher = reference(8)
program, report = discover(8, teacher.run, lambda p: compare(teacher, p))
print(program.widths, report["failures"], report["membership"])
# (2, 4, 4, 4, 4, 4, 4) 26 620
```

The learner sees two callbacks. One returns the final answer for an input. The other returns a counterexample to a proposed program or confirms equality. The laboratory checker has the reference implementation. The learner starts with empty bases and receives no widths. The reported point query count excludes the checker calls. Each run includes one final successful call.

## Files and coverage

| File | Role |
| --- | --- |
| [structure.py](structure.py) | Exact experiment counts, binary basis exchange, recursive collapse and budget unions. |
| [feedback.py](feedback.py) | Counterexample descent, inversion of observed minors and the laboratory equivalence checker. |
| [examples.py](examples.py) | The reference law, seeded examples and construction of a one-input change. |
| [audit.py](audit.py) | Compare learned laws, independently compute ranks, check the two possible allocations and classify the one-input changes. |
| [results.json](results.json) | Deterministic results, including exact counts, suites and all checker runs in the paper. |
| [pivots.json](pivots.json) | Ordered witnesses for the height-eight all-ones change. Each test stores the prefix, suffix and output bit. |
| [check_pivots.py](check_pivots.py) | Rebuild every witnessed minor and verify the insertion position and rank with 108 distinct inputs. |
| [note2.py](note2.py) | Unmodified adaptive learner from Note 2, included so this archive can run independently. |
| [repair.py](repair.py) | Protect the original probes, infer possible exceptions from the learned coordinates and check those locations. |
| [repair.json](repair.json) | Six runs with no exception, the all-ones change and the all-zero change at heights five and eight. |
| [Assumptions.tex](Assumptions.tex) | Paper and proofs. |

The budget checks cover all 288 possible point indicators in the worked example plus twelve other targets. At height four the program also compares every input of one seeded example per ceiling against the learned program. It compares additional examples by the paired-span checker. The one-input calculation checks all 4,096 height-eight candidates surviving the first structural restriction. The proof explains why all other candidates are excluded. The tests give evidence for the algorithms and examples. They do not constitute formal proofs of the general theorems.
