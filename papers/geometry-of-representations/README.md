# The Geometry of Mathematical Representations

What information must survive a change of representation so that the next operation can still give the right answer?

This track studies three related problems. Which distinctions can we discard? Which summaries can coexist when two tasks draw on the same object? How much work does it take to change from one useful representation to another?

## Research notes

| # | Note | Result | Reproduce |
| --- | --- | --- | --- |
| 1 | [What must survive the next operation?](What-must-survive.pdf) | Exact supplementary storage for a change of task, two composition laws and a worked example with power sums | [Source and checks](source/) · [ZIP](What-must-survive-checks.zip) · [Results](source/results.json) |

**Status** · AI-assisted research drafts for review, begun 22 December 2026. We use established ideas from automata, information theory and tensor methods. We make no priority claim.

## Where compression and impossibility meet

Fix the questions that may be asked later. Within each group of inputs sharing the saved summary, count how many different lists of correct answers remain possible. Let the largest count be $d$.

- **Compression.** An encoder that still sees the input saves the index of its answer list within that group.
- **Lower bound.** Fewer than $d$ labels must confuse two lists in the largest group. Some permitted question distinguishes them.

With the saved summary available to the decoder, the exact extra cost is $\lceil\log_2 d\rceil$ bits in this finite, deterministic, fixed-length model. It is a storage result. Computing the index efficiently is a further problem.

A duality gives both sides of a bound under specified rules. This track also studies what happens when the rules change. One bit is enough to answer a known coordinate query about a binary string. If the coordinate is chosen only after the original string disappears, the summary must distinguish every possible string.

## Related work in this repository

| Existing series | Where to start | What it contributes |
| --- | --- | --- |
| [EndBit and classical decoding](../endbit/) | [Note 6, pages 1 and 16](../endbit/EndBit-duality.pdf) | The same cut data give a representation and a lower bound in a specified model. Computing a single output can be a different task. |
| [Recursive arithmetic tensor geometry](../recursive-atg/) | [Note 38](../recursive-atg/Bridge.pdf) | Two separately useful reductions can place conflicting demands on a shared tensor factor. |
| [Distribution examples](../universal-one-way-functions/) | [Pages 5–6](../universal-one-way-functions/Symmetry-and-universality.pdf) | Moment summaries that agree can leave many different sorted probability lists possible. |

The next question is whether nearly minimal summaries at adjacent stages admit efficient conversion under a shared time and memory budget. A complete result would count any access to the original data and specify which future questions remain legal.
