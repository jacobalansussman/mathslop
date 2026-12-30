# Finite witness search on two MathSlop projects

Both adapters use [snapshot 6a828dfe](https://github.com/jacobalansussman/mathslop/tree/6a828dfe2e2e74ac70c5ae5bb6412553767d1599). The files in `reference` are the unmodified checkers, with the first renamed to avoid a Python module conflict.

| Source | Local module | Git blob |
|---|---|---|
| [BookHats finite checks](https://github.com/jacobalansussman/mathslop/blob/6a828dfe2e2e74ac70c5ae5bb6412553767d1599/papers/book-hats/BookHats/checks/finite.py) | finite.reference.hats | cae0535e1e0da4cbb376faa3572786280f843981 |
| [Noisy W equality](https://github.com/jacobalansussman/mathslop/blob/6a828dfe2e2e74ac70c5ae5bb6412553767d1599/papers/binary-triangle/noisy-w/equality.py) | finite.reference.equality | f34219d6723573f8d8f10b7e76a98c0b4c41314a |

## Run the checks

From the directory containing the finite package, use standard Python without optimization flags. The upstream BookHats checker requires assertions.

```sh
python3 -m finite.reference.hats
python3 -m finite.reference.equality
python3 -m finite.audit
```

The adapter exposes `finite.generate()`, `finite.generate("book-hats")` and `finite.generate("noisy-w")`. Each task has a canonical ID, project, family, 12-dimensional numeric feature dictionaries for candidates, Boolean success labels and reconstruction metadata. The baseline ranker sees only the feature dictionaries. The structural adapters use the graph, assignment or observation planes to derive new features. The search policies never receive raw identifiers, labels or action codes as input features. A deterministic shuffle independent of labels prevents sorting by checker enumeration order.

| Task | Canonical tasks | Candidates | Valid candidates |
|---|---:|---:|---:|
| BookHats spine rescue | 78 | 9,356 | 1,189 |
| Noisy W source completion | 305 | 12,710 | 1,970 |

Every included task contains at least one valid and one invalid candidate. These are newly defined search problems over already studied objects. The selection of mixed-outcome tasks deliberately excludes trivial menus. Scores on them measure the ability to prioritize witnesses when one exists. They do not estimate prevalence, prove a new theorem or measure time saved by the original checkers. Enumerating features, fitting and independent checks have costs in addition to attempted candidates.

## BookHats

The upstream construction tests 262,144 color vectors on a six-page book with eight colors. A page guesses from the two spine colors using the field operation in the checker. Surviving pairs need a rescue by one of the two spine vertices. The experiment asks which complete assignment of pairs to rows or columns rescues every pair.

Translate and scale color labels to put the first entry at zero and the first nonzero entry at one when present. This gives 4,682 representatives. For each representative, form a bipartite graph on visible row and column labels. Canonicalize it under independent permutations of rows and columns and transposition. Every graph is retained at most once. There are 82 distinct graphs with at least two edges. Four disjoint unions of isolated edges admit every orientation, leaving 78 mixed cases.

An action is a bit string in the metadata's edge order. Zero commits an edge to its row and one commits it to its column. The pre-check features summarize original degrees, pressure differences across edges, neighborhood degrees and row imbalance. None counts collisions between chosen owners. The checker enforces that each visible position receives at most one pair and replays the resulting rescue. A separate verifier uses injectivity of the owner list and a second implementation of the field arithmetic. It checks every affine map against every page mask and normalizes every input vector.

## Noisy W

The upstream construction has three source supports of cardinalities three, three and five. Three copies per source induce three binary 3-by-3 planes. The source checker identifies 416 orbits of arrays on which a sharp endpoint certificate of the specified form must give equality. The experiment asks how to recover a realization of such an array.

For each canonical triple of planes A, B, C, select the source role order and the first source's three support labels. Retain an action when the other two sources can separately reproduce A and B. An action is stored as the role indices i, j, k followed by the first triple. The pre-check observations summarize the widths and overlap of six unary domains and aggregate densities of individual constraints from C. These are genuine local consistency probes. They do not enumerate joint completions. The evaluator checks that the same second and third triples can also realize C simultaneously. Of the 416 orbits, 305 have mixed menus.

The independent audit transcribes the endpoint truth tables directly. It enumerates all 546,750 ordered triples over all six source role orders. For each retained target, it verifies the entire candidate menu and the complete set of successful actions. Symmetry copies of a target are absent from the task list. Distinct valid actions can represent physically equivalent witnesses within a single menu. The ranking task charges one attempt per listed action. No conclusion about a sharp noisy W threshold follows from these checks.

## Interpretation

A family key denotes one canonical mathematical object. Programs using task splits should keep all observations of that object together. A split by canonical object still mixes nearby structures from a common construction. Keeping an entire project out of training tests a stronger form of transfer. Feature dimensions match but their mathematical meanings differ by project. Cross-project experiments should specify whether they transfer a discovery method or transfer the same scoring formula unchanged.
