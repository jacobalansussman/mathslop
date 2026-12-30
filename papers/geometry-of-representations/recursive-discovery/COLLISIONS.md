# What information did the original features lose?

On the original BookHats menus, **even a perfect choice of formula over the 12 summaries cannot exceed 86.90% expected first-choice success** under uniform tie breaking. Two actions can have the same inputs and opposite outcomes. Giving the search more generations cannot separate such actions. Noisy W also has collisions, but their direct effect on this metric is much smaller.

## A finite bound

Within each task group all actions with identical exact feature vectors. If a group contains $g$ valid actions out of $n$, choosing uniformly in that group succeeds with probability $g/n$. Every scorer of those features keeps each group tied. Its highest-scoring set is a union of groups, whose success rate is a weighted average of their fractions. Thus the best possible first-choice rate on this task is bounded by the largest $g/n$. The same argument covers randomization over scorers and a rule that can see the whole set of vectors while treating indistinguishable actions symmetrically. For binary classification, predicting a common label in each group gets at most $\max(g,n-g)$ right.

The diagnostic gives a hypothetical scorer the labels in hindsight and lets it choose a different optimum for every task. This yields an upper bound for learned formulas. It does not supply the learner with a way to attain it.

| Original 12 inputs | BookHats | Noisy W |
|---|---:|---:|
| Tasks | 78 | 305 |
| Actions | 9,356 | 12,710 |
| Within-task groups | 2,743 | 1,837 |
| Groups mixing valid and invalid actions | 148 | 23 |
| Tasks containing a mixed group | 58 | 23 |
| Tasks with no all-valid group | 18 | 5 |
| First-choice ceiling, equal weight per task | 7117/8190 ≈ 86.90% | 121/122 ≈ 99.18% |
| Classification ceiling, equal weight per action | 8901/9356 ≈ 95.14% | 12648/12710 ≈ 99.51% |

A mixed group only limits first-choice success if every group with a valid option also contains an invalid option. The two ceilings answer different questions. Both refer to [these finite menus](finite/README.md). Neither applies to a rule with additional information such as the action itself, a tie breaker that inspects its identity, or feedback from a failed verification. A ceiling also says nothing about computation time.

## Smallest menus without a guaranteed successful choice

The examples minimize the number of actions among affected tasks in each benchmark. Among ties the script takes the lexicographically first task ID.

**BookHats, `book-hats/1-3-3`.** The ordered row-column pairs are (2,5), (2,6), (3,2), (3,5), (3,6). Each bit chooses a row (0) or column (1) to rescue that pair. Of 32 actions, just two work, `01110` and `10101`. Both have exactly the same feature vector as `01101` and `10110`, which fail. For example, `01110` assigns the pairs to R2, C6, C2, C5, R3. Changing the last two bits gives R2, C6, C2, R3, C6, repeating C6. The degree summaries miss this distinction. The best group succeeds half the time.

**Noisy W, `noisy-w/16543751`.** The packed planes are (7,56,63). Fix the source order (2,0,1) and compare first triples (1,0,2) and (1,0,3). Every one of the nine local constraints permits half of its candidate pairs in both instances, and all twelve inputs agree.

- With (1,0,2), every row has choices {0,2} and each column is fixed to 0. Choosing rows (0,0,2) works.
- With (1,0,3), every row is fixed to 0 and each column has choices {0,2}. Each column must equal 0 to satisfy the first two rows and 2 to satisfy the third. No common value works.

Across all 18 actions the only group containing successful actions has two valid and two invalid members. This identifies a concrete missing distinction, whether a shared variable can meet several constraints simultaneously.

## Reproduce and extend

Run `python3 collisions.py` and `python3 -m unittest -v test_collisions` from the study directory. The script reconstructs all 12 inputs independently using integers and rational arithmetic, checks the supplied values to absolute error $10^{-12}$, and groups by exact equality. Tests also check the same totals using the original floating-point tuples.

`exact_keys(row)` returns one alphabetically ordered tuple per action. It supports BookHats and the three- and four-copy Noisy W tasks. `audit(rows)` streams one task at a time. To examine a new representation, provide a dictionary mapping each task ID to a sequence of hashable keys in the original candidate order.

```python
from collisions import audit, exact_keys
from finite import generate

rows = list(generate("book-hats"))
base = {r["id"]: exact_keys(r) for r in rows}
# Demonstration only. Replace the constant by a label-free structural key.
feature = {r["id"]: [0] * len(r["candidates"]) for r in rows}
original = audit(rows, keys=base)
augmented = audit(rows, extra=feature, keys=base)
standalone = audit(rows, keys=feature)
assert original == augmented
```

Appending a key can only refine groups, so either ceiling can stay unchanged or rise. An increase means that a distinction became available. Whether the learner actually uses it requires a separate evaluation. Exact structural keys avoid mistaking roundoff artifacts for information.

## Two structural controls

The following arguments are **retrospective analysis by the researchers**. They characterize what becomes possible once the inputs expose more structure. No claim about a learner independently deriving a proof or finding these specific expressions follows from these checks.

### BookHats has an exact rule in the enlarged language

Orient every edge toward its chosen owner. In the unscaled program `relative_step:sum:min:min`, a path of length $m$ contributes

$$
T=\sum_{s=0}^{m-1} (2s+1-m) a_s,
$$

where $a_s=1$ for an arrow along the path and $-1$ otherwise. The program takes the minimum over both directions and all simple paths of lengths two through four.

If a vertex owns two edges, the two-edge path through it has signs $(1,-1)$ and score $-2$. If no vertex owns two edges, there is no adjacent $(1,-1)$ anywhere on a path. The signs are a run of $k$ negatives followed by $m-k$ positives, giving $T=2k(m-k)\geq 0$. Therefore the unscaled minimum is nonnegative exactly for valid assignments. This proof works for any simple graph containing a two-edge path. On the finite menus the test accepts all 1,189 valid actions and rejects all 8,167 invalid ones.

The path observation already encodes position and orientation. This helps explain why even simple search over the expanded language can perform well. A direct check for repeated owners is cheaper than enumerating paths.

### Noisy W still has a gap between local and global consistency

The unscaled program `available:min:max:min` is positive if each variable has some value with support at every adjacent constraint. Each test of a constraint can pick a different value for its neighbor. The test accepts all 1,970 valid three-copy actions and 238 invalid ones.

For example, on `noisy-w/25127936` use roles $(1,0,2)$ and first triple $(1,1,2)$. The only allowed pair in each of cells $(1,2),(1,3),(2,2)$ is $(2,4)$, using one-based cell indices. These choices force $(2,4)$ in cell $(2,3)$, where it is forbidden. Yet each row and column has a value individually supported at all its cells.

## A direct exact Noisy W comparator for any number of copies

The failure just described suggests retaining the entire incident bit pattern of a variable. The following argument is specific to **finding a realization over the three fixed support tables**. It does not address the visibility threshold or change the support tables.

**Claim.** Given three $n$-by-$n$ binary planes in the adapter's order, there is an exact search inspecting at most 216 pairs of compressed label assignments. For an already fixed action there are at most six candidate assignments of one further source to inspect. Both procedures use $O(n^2)$ table operations and storage per input, with constants depending on the fixed support sizes. These are bounds on this comparator, independent of the cost of constructing or training a heuristic.

**Proof.** At a source, a copy's profile concatenates its two incident length-$n$ bit vectors. Different profiles force different labels, since a fixed label would see the same opposite labels and hence the same bits. Equal profiles may be assigned one common label in a witness. Copy any one member's label to all members of the group. Every incident bit stays unchanged, and there are no within-source constraints. Repeat at any other unfixed source. In particular, the procedure preserves a designated input action if we never compress its fixed source.

Each of the two sources with support size three thus has at most three distinct profiles in a realizable instance. Assigning distinct labels to $d\le 3$ profiles takes at most $3!/(3-d)!\le 6$ trials. For each of six possible source orders, try these assignments for both small sources, giving at most $6\cdot 6\cdot 6=216$ pairs in total. Check the plane between them. Every copy at the remaining source can now choose its label independently by matching both incident vectors. When one source and its labels are already fixed, at least one remaining source has support size three. Compress only this source, test at most six assignments, then fill the last source as before. Every returned assignment realizes all prescribed bits, and compression preserves at least one witness whenever any exists.

Each check scans a bounded number of labels per cell. Even without hashing, collecting profiles needs at most three distinct representatives before rejecting on a fourth, so direct comparisons suffice for the quadratic bound. The implementation stores at most these three representatives and compares bit-vector pairs directly.

**Check.** `collisions.profile_solve((A,B,C), n)` returns the role order and three label words, or `None`. Pass the optional third argument `(i,j,k,first)` to fix the action. Planes use bit $nr+c$ for zero-based row $r$ and column $c$. Tests compare unrestricted search on all 4,096 binary triples with two copies per source against exhaustive label enumeration. They also check the 305 mixed three-copy targets, compare every one of the 12,710 fixed-action decisions with the existing benchmark, and rebuild all three planes from every returned witness.

## Connection to the saved BookHats winner

The [stored runs](results/book-hats.json) contain the rule `relative_step:mean:mean:min` with positive polarity in seeds 397002, 417000 and 417001. This is the most frequent signed winner, with a frequency of just three. Two of these three runs still used a random controller. The rule itself supplies no evidence that recursive training was necessary.

The path calculation above also proves the zero-threshold claim for this precise program. Reversing a path negates each arrow sign and reverses the order, which negates the corresponding coefficient. The two totals agree. Taking their mean after averaging over steps gives $T/m$. Thus a collision produces a two-edge path with mean $-1$, the smallest possible value for the two-edge path. A valid orientation gives a nonnegative mean on every path. The program takes the minimum over the paths, so its unscaled score is nonnegative exactly when the assignment works. A within-task affine normalization preserves this ranking. The sign test must be made before normalization. A graph with no path of length two needs no such calculation, since every orientation works.
