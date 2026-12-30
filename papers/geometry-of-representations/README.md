# The Geometry of Mathematical Representations

What information must survive a change of representation so that the next operation can still give the right answer?

The three foundational pillars are **representation**, **compatibility** and **learning**. Which distinctions can we discard? Which summaries can coexist? How can we discover and update them, and what does that cost?

[Research goal and five open directions](../../RESEARCH-GOAL.md) · [Project index](../../README.md)

[Can a search procedure learn to invent better rules?](recursive-discovery/) tests how mathematical representations, failure records and feedback affect discovery on BookHats, Noisy W and Lean proofs.

## Research notes

| # | Note | Result | Reproduce |
| --- | --- | --- | --- |
| 1 | [What must survive the next operation?](What-must-survive.pdf) | Exact supplementary storage for a change of task, two composition laws and a worked example with power sums | [Source and checks](source/) · [ZIP](What-must-survive-checks.zip) · [Results](source/results.json) |
| 2 | [When do local compressions compose?](When-compressions-compose.pdf) | Exact criterion and optimal communication schedule for linear observations, a counterexample with a persistent gap, and an exact limiting rate for three stages | [Source and checks](composition/) · [ZIP](When-compressions-compose-checks.zip) · [Results](composition/results.json) |
| 3 | [Compression strategies in sequence](Strategies-in-sequence.pdf) | Exact block entropy formula for any fixed finite chain, recursive reduction of the strategy graph and two systems that agree after every single deletion | [Source and checks](strategies/) · [ZIP](Strategies-in-sequence-checks.zip) · [Results](strategies/results.json) |
| 4 | [The Geometry of Optimal Representations](Optimal-representations.pdf) | Representation, compatibility and storage duality for finite networks, with sharp block sizes for pair and triple recovery | [Source and checks](unified/) · [ZIP](Optimal-representations-checks.zip) · [Results](unified/results.json) |
| 5 | [When Interval Counts Suffice](When-intervals-suffice.pdf) | Exact criterion for all interval weights, an endpoint reduction and two computer-assisted rate bounds | [Source and checks](cuts/) · [ZIP](When-intervals-suffice-checks.zip) · [Results](cuts/results.json) |
| 6 | [Two Switches and a Storage Gap](Two-switches.pdf) | Counterexample to the correlated one-copy bound being exact, a symmetry test for every even color count, and the budget region for three-stage unequal colors | [Source and checks](budgets/) · [ZIP](Two-switches-checks.zip) · [Results](budgets/results.json) |
| 7 | [When neighboring states can be chosen separately](Adjacent-states.pdf) | A separator rule for any chain length, a sharp bound on the effect of distant dependence, and a stronger lower bound for the single exchange in Note 6 | [Source and checks](Adjacent-states-checks.zip) |
| 8 | [The Cost of Carrying a Choice](Transport.pdf) | A quantitative test for compatibility, the sharp eight-cycle entropy constant and tighter single-swap storage bounds | [Source and checks](transport/) · [ZIP](Transport-checks.zip) · [Results](transport/results.json) |
| 9 | [How a Compatibility Cost Vanishes](Contact.pdf) | Zero slope along the three open sides of a storage region, a one-third slope at its origin, and a test for finite incidence tables | [Source and checks](contact/) · [ZIP](Contact-checks.zip) · [Results](contact/results.json) |
| 10 | [Structural Rigidity and Phase Transitions](Rigidity.pdf) | Sharp laws for crossing a compatibility boundary in finite list problems, a symmetry bound and thresholds for packet networks | [Source and checks](rigidity/) · [ZIP](Rigidity-checks.zip) · [Results](rigidity/results.json) |
| 11 | [Learning to Choose a Representation](Routing.pdf) | Adaptive single-swap storage, a broadcast law beyond tuple symmetry and an exact threshold for changing learning updates | [Source and checks](routing/) · [ZIP](Routing-checks.zip) · [Results](routing/results.json) |
| 12 | [Learning as a Third Pillar](Third-pillar.pdf) | An improved single-swap bound, groups of updates that help only together, learned proof summaries and a broadcast crossover law | [Source and checks](learning/) · [ZIP](Third-pillar-checks.zip) · [Results](learning/results.json) |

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
| [Shared linear observations](../recursive-atg/Joint.pdf) | [Note 45, pages 2 and 9](../recursive-atg/Joint.pdf) · [Checks](../recursive-atg/Joint-checks.zip) | Exact rank loss when two groups of linear tests are combined. Shared answers exclude a candidate six-party tensor profile in dimension eight. |
| [Common lifts](../recursive-atg/Lifts.pdf) | [Note 46, pages 2–6 and 9](../recursive-atg/Lifts.pdf) · [Checks](../recursive-atg/Lifts-checks.zip) | All linear tests for two descriptions to have a common lift. Counting the dimensions lost on each side gives the two-layer rank bound in dimension eight. |
| [Distribution examples](../universal-one-way-functions/) | [Pages 5–6](../universal-one-way-functions/Symmetry-and-universality.pdf) | Moment summaries that agree can leave many different sorted probability lists possible. |

## When do local choices work together?

Note 2 lets the sender see the complete sequence. The decoder keeps only its current visible value and a label, then receives a packet at each transition. The question is whether independently optimal budgets can be attained by one compatible choice of labels.

- **Linear observations, pages 4–5.** Test every interval. Its starting label and packets must cover the dimension added by the observations in that interval. A backward choice of bases reaches all the bounds simultaneously. A collection of disjoint intervals certifies the minimum total communication.
- **Arbitrary triples, pages 7–11.** A binary middle observation between two ternary observations gives a persistent gap. One saved bit per copy passes every interval count, yet a lower bound of $1 + \log_2(4/3)/8$ bits per copy holds. The note gives an entropy formula for the limiting rate of any finite triple.
- **Longer chains, pages 12–13.** Under the regular branching and packet assumptions there, count the distinct sets of permitted futures at each visible value. With transitive symmetry, sublinear extra initial storage cannot improve these rates.

## What happens beyond three stages?

[Note 3](Strategies-in-sequence.pdf) answers the limiting-rate question for any fixed finite chain by allowing strategies on blocks of copies. An interior partition is the same on its incoming and outgoing edges. The recursive step groups candidate partitions that have the same storage cost and the same cheapest transition into every class of future strategies.

- **Pages 2–5** give the exact limit and its dual. A single source law and one set of interval weights suffice for a certificate that holds at every block size.
- **Pages 6–8 and 14** give one-copy bounds. They coincide for three stages and for certain interval weights in longer chains. [Note 6](Two-switches.pdf) gives a four-stage case where the lower bound cannot be attained.
- **Pages 9–13** exhibit two chains of any length from three onward. Under the uniform laws, deleting any one stage leaves identical distributions. Even the full joint entropies agree. The optimal memory ratio tends to $4/3$ as the field size grows. The construction and lower bound use the same geometry of translated sets.

The [finite checks](strategies/results.json) compare full and reduced searches, verify the two encoders and test the tensor inequality. They do not establish the general limiting claims by computation.

## The Geometry of Optimal Representations

[Note 4](Optimal-representations.pdf) proposes this name for the common theory. The first three theorems ask what a state must distinguish, which states can satisfy every operation simultaneously, and how to certify the minimum peak storage. The same system of partitions answers all three questions. Actions can branch, recombine and form cycles. The encoder sees the whole object and a vertex must have the same state along every route.

- **Pages 2–7** give an exact finite test, a recursive way to construct witnesses and a matching storage dual in the limit over block lengths. The rate counts supplementary storage with specified packet budgets. Finding or computing a representation can require additional resources.
- **Pages 8–10** reduce the shared-variable construction of Note 3 to one bounded variable per connected set. On a path those sets are intervals. This bounds the search within the construction. For a simple chain, [Note 6](Two-switches.pdf) separates the unrestricted random-state lower bound from the limiting rate.
- **Pages 11–15** ask how much to save if any two of three summaries must recover a bit. Unrestricted random descriptions can yield a lower bound of zero. The one-copy construction with shared variables and exact recovery costs $2/3$. The true rate is $1/2$, attained by saving the first bit, second bit and parity in separate summaries of two bits.
- **Pages 16–17** reduce a private and shared storage problem to ordinary index coding. On the five-cycle with unit messages the exact common cap is $5/7$.

For binary inputs, the minimum numbers of bits to group at the optimal rate for all pairs or all triples among $m$ summaries are

$$
k_{\mathrm{pair}}=2\lceil\log_2(m-1)\rceil \quad(m\ge 3),\qquad
k_{\mathrm{triple}}=3\lceil\log_2(m-2)\rceil \quad(m\ge 4).
$$

The lower bounds apply also to the stochastic construction under the ancestor condition on page 8. The matching deterministic schemes use standard finite field constructions. The [examples](unified/) include a four-object partition search and recovery from two of 17 or three of 18 summaries.

## When is the price of compatibility zero?

[Note 5](When-intervals-suffice.pdf) studies simple chains at a fixed trace law. In every interval, cut the observation string into overlapping left and right halves at an interior stage. The connected component of their bipartite support graph is the most informative quantity both halves determine separately.

- **Pages 2–6** show that the ordered interval entropy bound is sharp for every choice of interval weights exactly when the two halves at every cut are independent given that component. The proof builds one system of states for each weighting. A failed cut supplies three intervals witnessing a loss.
- **Page 7** gives the test for all input laws. Every connected component at each split must be a star. This is sufficient for the zero-error peak rate to equal the largest interval count after packet credits. One fixed packet schedule may still have a sharp rate when this stronger test fails.
- **Page 8** shows how to remove an endpoint when its useful dependence on the remaining trace is captured by a common function available at the first two transitions. This can settle the one-copy question even when interval counts fail.
- **Pages 9–12** give the numerical certificates below. The examples here leave the general one-copy question from Note 3 open. [Note 6](Two-switches.pdf) addresses it with a different example.

| Example | Interval lower bound | Strict enclosure of the limiting bits per trace |
| --- | ---: | ---: |
| Unequal ternary symbols from Note 2 | 1 | (1.10358757, 1.10358758) |
| Two unequal pairs in a four-stage chain | $2\log_2(3/2)$ | (1.59932690, 1.59932692) |

The [verifier](cuts/certify.py) recursively covers the entire sorted probability triangle with outward bounds. The [finite checks](cuts/check.py) include all 2,516 nonempty supports of up to four distinct binary traces of length four.

## Can both stages keep the same random choice?

[Note 6](Two-switches.pdf) gives a negative answer to the general equality question in Note 3, page 14. Consider a first color, two binary switches and a last color. The last color must differ from the first after applying the permutation specified by the switches. The three packets carry zero, one and one bits respectively. The cost is peak supplementary storage per trace in the limit of joint coding, with zero errors.

| Change applied when both switches are on | Correlated one-copy lower bound | Limiting rate as bounded in Note 6 |
| --- | ---: | ---: |
| Leave all four colors alone | $\log_2 3$ | $\log_2 3$ |
| Exchange 1 and 2 | $\log_2 3$ | At least $\log_2 3 + 10^{-13}$ and at most $4/(4-\log_2 3)$ |
| Exchange 1 and 2, and also 3 and 4 | $\log_2 3$ | $\log_2 3$ |

- **Pages 2–5** define the switch family, classify equality for any even number of colors at least four and construct codes. A greedy construction on short blocks approaches the rate in polynomial time for each fixed qualifying table.
- **Pages 6–13** show that near equality forces balanced splits of the colors. Looking at how the switches transform those splits gives the obstruction. The numerical lower bound proves the excess is positive. Its actual size is open.
- **Pages 14–16** classify all packet rates where the interval count is exact in the three-stage unequal-color family. The diagram on page 16 shows the largest penalty and the earlier example of Note 2.
- **Pages 17–18** give the polynomial-time decision procedure, computational scope and implications. The [finite checks](budgets/) cover all 331,776 four-color binary-switch tables and 451,776 exhaustive block decodings in the passing normalized cases.

The exact block formula in Note 3 still applies. Whether some other finite description can always compute that limit remains open. The [research goal](../../RESEARCH-GOAL.md) gives the next test.

## When local choices suffice

[Note 7](Adjacent-states.pdf) gives two ways to measure the compatibility of neighboring states.

- **Pages 2–7** show that independent choices on consecutive triples suffice for a second-order Markov law. Every longer-range conditional dependence is charged at the cheapest internal transition separating its endpoints. For a support determined by its triples, consistent triple marginals suffice for the exact fixed-schedule optimization.
- **Pages 8–10** interleave two independent unequal ternary pairs. With one bit per transition, the saved rate lies strictly between 0.9198136642 and 0.9198136647 bits per trace. The interval count gives only 0.5849625… bits. With packet alphabet sizes 2, 3 and 3 that count becomes sharp.
- **Pages 11–15** improve the single-exchange row of the Note 6 table above. The lower bound rises to $\log_2 3+1.5\times10^{-6}$. The earlier upper bound still applies. The proof uses a separate estimate on the cycles of the switch graph because the support is not determined by its triples.

The [source archive](Adjacent-states-checks.zip) includes all three checks and expected results. [EndBit Note 13](../endbit/EndBit-escape.pdf) studies how the same question about compatibility plays out for matrix layouts.

## How much does the conflict cost?

[Note 8](Transport.pdf) improves both bounds for the exchange of colors 1 and 2. The encoder knows the entire block in advance. All rates are limiting peak saved bits per trace with zero errors.

$$
\log_2 3+0.0000115 < R < 1.629394693.
$$

The uncertainty interval is about 38% narrower than in Note 7. The minimum guaranteed excess rises from 0.0000015 to 0.0000115 bits. The exact optimum is open.

- **Pages 2–4** give a relative entropy minimum $\Lambda$ with certificates in both directions. The switches group the balanced halves of the colors into orbits. Within one orbit, two different halves may cover the same ordered pair. For the single swap the repeated pairs are (3,4) and (4,3). Counting each only once gives $\Lambda=1/6$ bit. A double swap gives zero.
- **Pages 5–12** prove a bound that applies to all block lengths. The sharp entropy constant for the eight-cycle is $2+\sqrt{2}$. In the even-color switch family $\Lambda=0$ exactly when the baseline is attainable. The value of $\Lambda$ measures a coverage conflict. The extra storage for a single swap is below 0.044433 bits, so adding $1/6$ to the baseline would overcharge it.
- **Pages 13–15** use eight labels grouped into six orbits. The encoder can retain the same orbit across both switches and update the label inside it. The certified cost formula for this construction lies strictly between 1.629394692 and 1.629394693.
- **Pages 16–17** show why the obstruction adds for a product of two fixed families of measures, distinguish that result from a claim about all possible codes, and document the verification.

The [verifier](transport/verify.py) uses integer and rational arithmetic. It checks all 24 normalized four-color permutations, both recursive probability covers and all 272 supported local label transitions. The [reproduction guide](transport/) separates these checks from the analytic proofs.

## How does a compatibility cost reach zero?

[Note 9](Contact.pdf) returns to the three-stage triangle from Note 6. Its interior has a strictly positive penalty. The approach to zero depends on where the boundary is crossed.

- **Pages 2 and 5–8** give the three-color storage calculation. Across each open side the penalty meets zero with a horizontal tangent. For example, let the two packet rates sum to $1+d$ with each at most one. The extra storage is asymptotic to $d/\log_2(1/d)$ as $d$ decreases to zero. At the opposite corner, when both packets fall short of a full color by $t$ bits, the extra storage is $t/3+O(t^2)$.
- **Pages 3–4 and 11** give a separate result for the least mutual information needed to increase a weighted sum of marginal entropies on a finite table. An outside row or column touching part of an optimal rectangle gives zero initial slope. Isolated optimal rectangles with other allowed pairs give a positive initial slope. Dense and sparse random tables can favor different cases.
- **Pages 9–10** extend the rectangle calculation to every fixed number of colors at least three. Additional constraints at corners change the leading cost even when the previously known inequalities locate its zero set exactly.

The [checks](contact/) include all 511 nonempty three-by-three tables and an integer expansion for the one-third slope. The exact four-stage single-swap rate is still open.

## How many kinds of threshold can occur?

[Note 10](Rigidity.pdf) studies a finite table of allowed tuples. Each coordinate has a list of possible words. How many legal blocks fit all the lists together? The loss $\Gamma$ compares the sum of the list rates with the limiting log number of surviving blocks per position.

- **Pages 2–10** locate the zero set by the sizes of Cartesian products in the table. Along a fixed straight direction leaving that set, the loss is asymptotic to a positive constant times $t$ or $t/L_k(t)$, where $L_1(t)=\log_2(1/t)$ and $L_{j+1}(t)=\log_2 L_j(t)$. A finite recursion on the supporting inequalities determines the case. A linear program gives the leading coefficient for every logarithmic case.
- **Pages 11–15** realize every depth through $m-1$ for $m$ coordinates. Constant fiber sizes in each coordinate limit the recursion to one step. If relabelings act transitively on legal tuples, the loss also measures the excess common rate over the full-tuple count for zero-error broadcast. Covering all inputs limits how far this transfer extends. Two parity examples show why bounded-order projections can miss the transition.
- **Pages 16–18** prove that varying a single packet in a chain gives at most one interval of excess above any tolerance. For the three-color model of Note 6 the accepted budgets have the homotopy type of a circle up to, but excluding, the peak penalty. At and above the peak the full square is accepted.
- **Pages 19–21** give a uniform lower bound in terms of distance to compatibility, identify a limitation for real-valued representations and map the open problems. The [finite checks](rigidity/) include exact enumeration of the first seven depths.

The deeper logarithms are proved for list intersections. Their appearance in a general zero-error network remains an open question.

## When should the representation change?

[Note 11](Routing.pdf) uses the inputs where a candidate is most expensive to guide the next search. A masked softmax gives an exact local optimizer for a fixed cost and reference probabilities. Refitting those probabilities has a computable linearization. At one perfectly uniform fixed point the update is zero even though a legal perturbation lowers the cost.

- **Pages 2–8** let the encoder choose a mixture using observed pair frequencies. For the single swap, the unrestricted rate satisfies $\log_2 3+0.0000115 < R < 1.613840$ bits per trace. For the specific entropy budget of page 2 we prove $1.61383975 < B_{\rm orb} < 1.613840$. The second lower bound holds for any number of finite labels under the orbit rules. It leaves open both tighter accounting and different codes.
- **Pages 9–14** give an explicit finite-block error bound for a common label with private packets on any finite relation. At interior points of the fiber face, regular fibers and a strict inequality on other boxes give an exact leading term proportional to $t/\log_2(1/t)$. The vertex-edge incidence table of the triangular prism illustrates why this goes beyond tuple transitivity.
- **Pages 15–18** take up the update-order question in [Learning Note 1](https://github.com/jacobalansussman/mathslop/blob/d574f697648650ee9cafe43f8c3ae01073aa0097/papers/geometry-of-learning/Learning-geometry.pdf). A quadratic sign test is necessary and sufficient in an invariant planar sector swept by the fixed trajectory. For one family of noncommuting updates the first improvement comes at $q>3/4$ and grows quadratically above that threshold.

The [verification guide](routing/) separates exact arithmetic from the [small search experiment](routing/learn.py). The [selector](routing/select_channel.py) takes twelve counts and checks a mixture for those frequencies. The global proof covers all frequencies independently of the numerical search. [Note 12](Third-pillar.pdf) takes up the proposed test on two traces and extends it to arbitrary block length.

## Learning as a third pillar

[Note 12](Third-pillar.pdf) asks what has to be discovered before a good representation can be used. Its results concern separate models with explicit restrictions.

- **Pages 2–7.** A subgroup fixing the joint label identifies exactly which orientations are free. Under the orbit rules of Note 11 grouping any number of traces leaves the optimized entropy budget unchanged. Using both switches to choose a label gives $\log_2 3+0.0000115 < R < 1.606832$ in the original storage problem. This closes about 24.3% of the preceding interval. [Rank checks](learning/pivots.py) · [Certificate](learning/check.py) · [Mixture selector](learning/select_channel.py)
- **Pages 8–12.** In dimension $m+2$ a short mixture of all $m$ extra updates can improve the best fixed strategy, even when every proper subset fails for every schedule. The decision problem with a limit on the number of distinct updates is NP-hard. A separate bound tests a library of schedules against unrestricted switching. [Exact matrix checks](learning/switching.py)
- **Pages 13–16.** Under bilinearity and free pairing, basis probes learn the coarsest partition preserving all future outputs. A second recursion prices sets of obligations when a lemma can be used twice. A synthetic two-rule example retains eight states at peak, matches all four exact counts and finds minimum shared proofs of sizes 9, 10, 9 and 10. [Experiment](learning/proof_lab.py) · [Counts and costs](learning/proof_results.json)
- **Pages 17–22.** For regular two-sided tables under a partition condition, the leading cost of leaving a compatibility boundary depends on how rapidly the starting rate approaches zero. In one example it changes formula at the square-root scale. [Finite example](learning/broadcast.py)

The [reproduction guide](learning/) distinguishes exact numerical certificates, finite examples and the general proofs. Priority and independent verification remain open.
