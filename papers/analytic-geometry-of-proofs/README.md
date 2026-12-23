# The Analytic Geometry of Proofs

**When do the responses near one proof determine what happens everywhere else?**

This research track studies unique continuation for a specified proof observable. We change a small number of choices in a fixed proof tree and record the final answer. We ask which structural assumptions let us recover the answer under every possible change.

[Research goal](../../RESEARCH-GOAL.md) · [Representation series](../geometry-of-representations/) · [Recursive ATG](../recursive-atg/) · [Project index](../../README.md)

## Note 3 · Can a learner discover its own assumptions?

[Paper](Assumptions.pdf) · [Source and reproduction guide](model/) · [Source ZIP](Assumptions-checks.zip) · [Rank witnesses](model/pivots.json)

**22 December 2026** · AI-assisted research draft for independent review. This note studies ordered binary trees, exact final answers and shared bilinear rules over the binary field. Experiments may change any number of sites.

### The budget tells us which experiments matter

The width at a given height is the number of independent linear coordinates needed to preserve everything the rest of the tree can observe. Give the learner a list of allowed width profiles, with any smaller profile also permitted. The list can specify a total budget without saying how to allocate it.

**Theorem 2** gives a fixed optimal experiment list. Count the distinct labeled subtrees at every proper height of each input. Read an input precisely when its counts fit the same budget. The [recursive learner](model/structure.py) can recover all minimum widths and an equivalent program from these answers. On the all-zero law, omitting any required word leaves a hidden one-input change possible. Feedback alone cannot reduce the deterministic worst-case count for this class.

At height four, allowing either $(2,1,2)$ or $(2,2,1)$ costs exactly 288 observations. Replacing them with $(2,2,2)$ costs 3,200. The full input space has 32,768 words.

### Two ways to test a structural assumption

- **Point queries with an outer promise.** Exactly 1,792 one-input changes in the height-eight reference can raise its width from four to five while staying within that ceiling. A [protected learner](model/repair.py) handles an unknown member of Note 2's broad family with at most one such change. The height-eight reference runs used 2,255 queries.
- **Counterexamples without a supplied ceiling.** A [second learner](model/feedback.py) starts with no coordinates and converts each failed prediction returned by a checker into an invertible minor. The original height-eight example took 26 failed checks and 620 point queries. Changing the all-ones answer took 32 failed checks and 1,186 point queries. Each run also needs one successful global check. A [short audit](model/check_pivots.py) verifies the 32 lower bounds from 108 distinct inputs.

The second interface gives the learner evidence that no prediction error remains. The laboratory checker has the reference program. With only point queries and no structural budget, every input may be necessary even to determine the widths. The next target is to derive a budget or a suitable checker from a proof calculus with shared witnesses.

## Note 2 · How can a learner find the right tests?

[Paper](Discovery.pdf) · [Learner](search/learner.py) · [Reproduction guide](search/) · [Source ZIP](Discovery-checks.zip) · [Recorded experiment](search/transcript.json)

**22 December 2026** · AI-assisted research draft for independent review. The exact-learning and rank methods have established precedents cited in the paper. The following bounds concern the specified tree families.

A teacher can hand over an informative list of tests. How many queries does the learner need to **find** one? We hid the child order independently at each height of Note 1's example, added a five-site interaction and allowed 45 free coefficients at each of $H-4$ levels. The adaptive learner sees the tree shape, a shared linear width bound and the final two-bit answer to each experiment. It searches for useful positions from the top and builds a basis of partial words from the bottom. Full-rank observations certify a program that gives the right answer on every input under the width promise.

| Model of discovery | Worst-case exact query cost for the varying tables |
| --- | --- |
| One batch | $\Theta(2^{H-3})$ |
| Fixed number $r$ of feedback rounds | $2^{(H-3)/r+o(H)}$ |
| Fully adaptive | $\Theta(H)$ |

Each query changes at most five sites from the all-zero input. Height $H$ is logarithmic in the number of sites. Theorem 8 also bounds randomized strategies with bounded error. A separate width-two example has a one-query teaching certificate within its family yet requires $2^{H-1}-1$ queries in the worst case even with full feedback.

In the height-eight experiment the old list missed 29 of 32 hidden addresses when asked to distinguish the extra interaction. The new learner used 464 to 580 queries across two suites of 256 cases each. The [recorded run](search/replay.py) reconstructs its tests from the answers in order. See [the results](search/results.json) for larger heights and the finite checks.

Note 3 examines what evidence can replace the tight width cap. Noisy answers and derivations with shared witnesses remain open directions.

## Note 1 · What can one proof tell us about the others?

[Paper](Proof-continuation.pdf) · [Source and reproduction guide](source/) · [Complete source ZIP](Proof-continuation-checks.zip) · [Loop certificate](source/cycle.json) · [Decoder](source/decode.py)

**22 December 2026** · AI-assisted mathematical draft for independent review. The rank methods draw on hierarchical tensor interpolation and weighted tree automata. The paper cites related work. There is no claim of priority.

### A proposed finite analogue of holomorphicity

The first ingredient is a law governing which answers can occur together. Cut a tree in two and put partial proofs on the rows, outside continuations and readouts on the columns. Bound the rank of this matrix. Repeat at every cut. These bounds express polynomial equations on the observable.

The second ingredient is access to all the distinctions that matter. Find a basis of partial proofs near the starting point and enough nearby continuations to distinguish them. A nonsingular matrix of their responses lets us infer the effect of a new join. Reapply this step recursively. Theorem 2 gives an exact radius for independent local maps, even if some cuts have unused capacity. Theorem 8 gives a local test for continuation from every point when all bounds are tight.

A small radius limits the number of simultaneous changes per observation. The total number of observations is a separate cost.

### A sharp example

The [previous two-rule experiment](../geometry-of-representations/Third-pillar.pdf) has 255 binary choices and four possible goals. The output bits both have degree 255. At the all-zero tree, the same function has three different exact reconstruction radii depending on the class of possible alternatives.

| Alternative rule systems | Radius | Why |
| --- | ---: | --- |
| Four binary linear coordinates, rules shared at each height | 5 | Copies supply different tests of the same operation |
| Four coordinates, rules can vary by position | 8 | A modification on the rightmost path is hard to see |
| Five coordinates, rules shared at each height | 255 | One extra coordinate can detect the unique all-one input |

For height $H\ge5$ the first radius stays five, the second becomes $5+\lceil(H-3)/2\rceil$ and the third is $2^H-1$. The fixed query plan in the shared four-coordinate case uses a number of observations linear in $H$. It is tailored to this example.

At height eight, 464 selected observations suffice. A simple cycle of 498 one-bit moves visits all 464 within radius five. The [recorded answers](source/answers.json) allow reconstruction without further access to the original rules. The verifier propagates pairs of original and decoded states for the same input and confirms agreement on every one of the $2^{255}$ trees.

### How the three pillars enter

- **Representation** measures the number of independent effects a partial derivation can have on future judgments.
- **Compatibility** determines which tests can be combined. An example with typed implications rejects mismatched joins and distinguishes radius five from six.
- **Learning** accounts for the observations needed to identify a compatible representation. Note 2 gives sufficient conditions for finding the observations without a supplied template.

### Next questions

1. Can a proof calculus with shared witnesses supply a provable rank bound without enumerating the proof space?
2. Can a learner use counterexamples to refine its width estimate when the initial rank promise fails?
3. Which rule systems support continuation from every center, and how stable is reconstruction with partial observations?
4. How do the radius and query count change for shared proof graphs with repeated uses of the same lemma?

The loop is a certificate of sampling coverage. Its existence alone does not imply reconstruction. The results concern the answer function within a stated model. They do not recover the unique syntax of a proof, settle general theorem proving, or establish a calculus of all homotopy types.
