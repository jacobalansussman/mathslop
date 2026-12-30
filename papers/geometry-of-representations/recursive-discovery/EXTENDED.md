# Four-copy Noisy W transfer test

The original Noisy W ranking problem uses three copies of each source. We kept the same three support alphabets, with 3, 3 and 5 symbols, and the [same pairwise response tables](https://github.com/jacobalansussman/mathslop/blob/6a828dfe2e2e74ac70c5ae5bb6412553767d1599/papers/binary-triangle/noisy-w/equality.py). We increased the copy count to four and required that some source have four observably distinct copies. The generator never consults the learned scores.

## What makes a case new?

Each copy has an eight-bit signature of responses to the four copies of each other source. Repeating a copy in a three-copy instance can produce at most three different signatures per source. The four-signature test excludes every such duplication, including after reordering the sources or copies. Only the five-symbol source can pass.

Each source word can be sorted before generating the three planes, since the same permutation acts on both planes incident to that source. To remove the remaining symmetry, minimize the tuple (A, C, B) over the six role orders and all independent copy orders. This follows the three-copy checker's priority for the first plane and then its packed integer. The generator enumerates row and column permutations minimizing A. For each of these, the third ordering minimizing C and then B sorts columns by descending (C column, B column), assigning the larger signatures to cheaper low-order bits. The independent audit instead enumerates every distinct reordering of each source word.

| Enumeration step | Count |
|---|---:|
| Triples of sorted source words | 15,750 |
| With four distinct incident signatures in some role | 573 |
| Distinct orbits after canonicalization | 210 |
| Orbits with both valid and invalid actions | 119 |
| Actions on those orbits | 7,610 |
| Valid actions | 288 |

All 119 mixed orbits are included. This is an exhaustive finite slice. It shares the original response tables and can share smaller substructures with training data. It measures transfer to larger instances of the same construction. It cannot establish transfer to unrelated problems or a result about the Noisy W threshold.

## Interface and verification

Run from the directory containing `extended.py`.

```sh
python3 -m unittest -v test_extended
python3 -c "import extended; print(len(list(extended.generate())))"
```

The generator returns the same schema as `finite.noisy()`, with project `extended`. In `metadata.planes`, the entries A, B and C encode ordered role pairs (i, j), (i, k) and (j, k). Row r and column c use bit 4r + c. Each action specifies (i, j, k, first), where first is an ordered four-symbol word. The candidate menu contains every such action for which A and B can be realized separately. The twelve features use eight remaining unary domains and sixteen pair constraints. Width imbalance and the first-to-last row density difference are normalized by four. The other means and fractions use the expanded counts. Candidate order is shuffled reproducibly per target. Labels, task IDs, action IDs and globally checked completions are excluded from these features.

The evaluator accepts an action if there is one pair of remaining words producing all three planes at once. It searches over one of these words and checks column feasibility of the other. The audit uses the separately transcribed truth tables in `finite.audit`. It constructs every ordered word pair, groups exact matches for A and B and enumerates their full Cartesian product to check C directly. It compares the entire set of eligible orbits, the mixed subset, each action menu and every success label.
