# The Geometry of Optimal Representations

### A bidirectional theory of compression, compatibility and impossibility

**Research goal · 22 December 2026**  
Find the least mathematical structure that must survive a sequence of operations so that every required answer can still be recovered. Determine when locally optimal representations fit together, measure the extra cost when they conflict, and give a way to find the best compatible construction.

The working hypothesis is that a large part of the difficulty of some problems lies in the incompatibility of individually efficient solutions. A useful theory must also say when that explanation fails.

## One experiment to keep us honest

A device sees a color, then an unrelated binary signal, then a different color. There are three colors. An encoder knows the whole sequence. The device gets no new message at the first change and one bit at the second. It must always recover the required observations.

Counting possible continuations on each interval gives a lower bound of one saved bit per sequence. In the model of [Note 5, pages 9–12](papers/geometry-of-representations/When-intervals-suffice.pdf), even with many sequences coded together, the limiting cost lies strictly between 1.10358757 and 1.10358758 bits. The first and last colors share a constraint, and the middle state has to preserve enough of it to help with the last step.

Now allow two bits at the second change. One saved bit suffices. Use it to reproduce the binary signal, then send the last color directly. The relationship between the colors is unchanged. Its cost depends on the available operations and resources.

## Work in both directions

| Direction | Start with | Produce |
| --- | --- | --- |
| Top down | Every answer that must remain possible and every resource limit | A necessary condition that rules out all cheaper strategies |
| Bottom up | Explicit local states, encoders and allowed updates | A working strategy with a measured cost |
| At the interface | All locally affordable alternatives and the contexts in which they will be used | A compatible choice or a specific witness that the choices conflict |

Fix the input family, the allowed operations, what each participant can see, the required accuracy and the cost before comparing answers. For a minimization problem use

$$
L \le C^* \le U.
$$

Here $L$ is a proved lower bound, $U$ is the cost of a verified construction and $C^*$ is the optimum under those same rules. The uncertainty $U-L$ measures how much remains to prove. The compatibility cost $C^*-C_{\rm local}$ measures the loss from enforcing joint feasibility against a specified local relaxation. A loose proof can create uncertainty even when the compatibility cost is zero.

1. **Preserve alternatives.** Keep a family of locally efficient strategies when they differ in which continuations they support. Record what must agree at each shared state.
2. **Try to assemble them.** Test the whole configuration. If a choice fails, isolate the smallest useful conflicting conditions and the resources that could repair them.
3. **Apply the question recursively.** Treat the remaining strategies or obstruction witnesses as the new objects. Merge two only after proving that every relevant continuation has the same attainable costs, or control the loss explicitly. This is the role of recursive arithmetic tensor geometry in this program.
4. **Use symmetry on configurations.** Relabel all linked choices together. Preserve their relative positions. Independent relabelings can erase a distinction needed for recovery.
5. **Close or quantify the gap.** Seek matching bounds, an explicit approximation guarantee or a counterexample to the proposed principle. A failed search alone proves no impossibility.

## Five questions to pursue

| Track | Target | What would count as a result? |
| --- | --- | --- |
| Representation | Which distinctions must survive? | A smallest sufficient state, or a precise tradeoff among incomparable states |
| Compatibility | When can local optima coexist? | A criterion with a construction in the positive case and an obstruction in the negative case |
| Duality | When do top-down and bottom-up bounds meet? | An equality with all domain, limit and resource assumptions stated |
| Recursive obstructions | Can we compress the space of failed approaches? | A reduction preserving the optimum, a bound on information lost, or an example showing why the reduction fails |
| Computational realizability | What does it cost to find and execute the strategy? | An algorithm with separate setup, storage and update costs, or a lower bound in a stated model |

## Where to test the goal

The [representation series](papers/geometry-of-representations/) is the first testing ground. Read [Note 4](papers/geometry-of-representations/Optimal-representations.pdf) for the common model and [Note 5](papers/geometry-of-representations/When-intervals-suffice.pdf) for the classification at all interval weights.

## First results and next test

[Note 6, Two Switches and a Storage Gap](papers/geometry-of-representations/Two-switches.pdf) addresses two questions in this program.

- **Which conflicts raise the cost under a fixed budget?** For the three-stage unequal-color family, pages 14–16 classify every pair of packet rates. In the example above the extra cost disappears when the final packet reaches about 1.216 bits per sequence with joint coding. The larger two-bit allowance is a simple way to see the effect on one sequence.
- **Can a calculation on one random input always predict the cost of a long block?** For the particular correlated random descriptions in Note 3, the draft gives a counterexample with four colors and two switches. The lower bound forces a structure on the possible divisions of the colors. The construction shows exactly when that structure suffices. The [code and checks](papers/geometry-of-representations/budgets/) include a polynomial-time test of the condition.

## A quantitative test for compatibility

[Representation Note 7](papers/geometry-of-representations/Adjacent-states.pdf) proves that when the legal traces are determined by their consecutive triples, optimizing those triples with consistent pair marginals suffices for the fixed-schedule rate. The interval count can still underestimate the rate. On more general supports, the paper bounds the possible gain from joint optimization by a sum of long-range conditional dependences, each charged at the cheapest intervening transition.

[EndBit Note 13](papers/endbit/EndBit-escape.pdf) applies the same research strategy to a different model. For prescribed projections and row spaces, the exact cost is the sum of the individual minimum energies plus the cost of canceling their residual. This last term depends on which eigenspaces the residual occupies. A shared construction reduces the cancellation exponent upper bound to 0.12270. The estimates concern table representations. An implication for running time would require a separate reduction.

[EndBit Note 14](papers/endbit/EndBit-angles.pdf) shows why compatibility must be measured relative to the target. Two arrangements can have the same local rank allocations and every principal angle in common, yet leave different amounts of the target unreachable. For fixed row spaces, the target’s weight in each eigenspace of the sum of row projections determines the minimum energy for exact assembly. In this model, symmetry lets us turn an average energy bound into a guarantee for every target direction with only polynomial overhead in rank. The resulting interval for the cancellation exponent is [0.10820, 0.12200]. A general question is which symmetries permit this upgrade under the original cost constraint.

These examples suggest a sharper test for future work. Identify the choices left after local optimization, price the remaining conflict for those choices, and prove how much the price can fall when the choices vary. Distinguish an unavoidable cost in the model from the uncertainty left by a particular bound.

[Note 8, The Cost of Carrying a Choice](papers/geometry-of-representations/Transport.pdf) narrows the gap for the four-color single swap by about 38% compared with Note 7. Its two directions meet at a precise test. Group the balanced halves of the colors according to how the switches move them. Count a pair covered by a group only once. The resulting relative entropy minimum $\Lambda$ vanishes exactly when the baseline rate is attainable in this family. The single swap gives $\Lambda=1/6$ bit. The actual extra storage is smaller. The [proof and checks](papers/geometry-of-representations/transport/) give

$$
\log_2 3+0.0000115 < R < 1.629394693.
$$

## Structural rigidity and phase transitions

[Note 10](papers/geometry-of-representations/Rigidity.pdf) separates the location of a transition from the rate at which its cost vanishes. For products of lists on finite relations the zero set is a polyhedron. A recursion on its supporting inequalities gives every straight crossing a positive linear slope or a leading term proportional to the displacement divided by an iterated logarithm. Every depth through the number of coordinates minus one occurs. Page 19 proves a bound even along curved approaches when the parameter is actual distance to the zero set.

The next transfer test concerns a common label and private packets. If simultaneous relabelings can carry each legal tuple to every other one, list loss equals the excess common rate over the full-tuple count, and at most one logarithm occurs. Without symmetry, Proposition 8 shows why the deep list examples cannot be imported at a zero of that excess. Determine whether every such broadcast still has a linear or single-logarithm onset, or find a different mechanism. The [source and checks](papers/geometry-of-representations/rigidity/) separate example computations from the proof.

For general packet networks, the shape of the accepted region has finitely many possible changes as tolerance increases against a fixed finite maximum of affine bounds on a compact budget polytope. A useful algorithm would certify the transition values with effective error bounds. The threshold witnesses on page 18 still quantify over arbitrary block lengths.

## The geometry of learning

The [learning research branch](https://github.com/jacobalansussman/mathslop/tree/geometry-of-learning/papers/geometry-of-learning/) separates the cost of a representation from the cost of reaching it. In [Learning Note 1](https://github.com/jacobalansussman/mathslop/blob/geometry-of-learning/papers/geometry-of-learning/Learning-geometry.pdf), the best fixed mixture of linear updates has an integrated squared error equal to half the squared minimum total coefficient norm. The angle between the target and its shortest optimal dual witness gives a sharp limit on how much changing the mixture can save. A two-dimensional example reaches the limit.

For nonlinear training, record which directions the current parameters can supply. Two starts of one three-weight network have identical outputs and initial Jacobians, yet take exponentially different times to halve the error. The task is to bound access to useful directions from data and initialization. For prediction on unseen inputs, track how the same coefficients act on the observed and unobserved outputs.

[Learning Note 2](https://github.com/jacobalansussman/mathslop/blob/geometry-of-learning/papers/geometry-of-learning/Proof-access.pdf) gives a training-time test for parallel scalar networks and a criterion for deterministic proof search by merging histories. The criterion measures how much probability reaches acceptance while staying inside the same small family of states across all steps. A trained attention head tests the idea on a finite proof language with a supplied state. The next test is to learn which histories can share a state without losing the continuations needed for a checked proof. Count the training, representation, search and verification costs together. [Code and checks](https://github.com/jacobalansussman/mathslop/tree/geometry-of-learning/papers/geometry-of-learning/access)

[Learning Note 3](https://github.com/jacobalansussman/mathslop/blob/geometry-of-learning/papers/geometry-of-learning/Basin.pdf) translates Cook–Reckhow into a question about certifying strict local minima of a smooth training loss. The global fit is supplied. In this family, finding a nearby improvement whenever one exists with a uniform deterministic polynomial-time controller is equivalent to P = NP. A separate theorem determines which joint observations keep all useful sign choices. For rows of three, pair counts suffice. For rows of four, even all three-position counts can fail. This raises the question of learning the sufficient observations on unseen sizes. [Source and checks](https://github.com/jacobalansussman/mathslop/tree/geometry-of-learning/papers/geometry-of-learning/basin)

[Learning Note 4](https://github.com/jacobalansussman/mathslop/blob/geometry-of-learning/papers/geometry-of-learning/Interactions.pdf) answers this question for active probes in the previous note’s loss family. A readout fitted to single-row examples discovers which coordinates participate together in larger tasks. Higher-order symmetry gives another method when the learner can only flip signs. A second recursion identifies which histories can share a state while preserving every future score. Both the precision of feedback and the number of distinct future scores matter. This raises the question of what can be recovered when responses do not add. [Experiments](https://github.com/jacobalansussman/mathslop/tree/geometry-of-learning/papers/geometry-of-learning/interactions)

[Learning Note 5](https://github.com/jacobalansussman/mathslop/blob/geometry-of-learning/papers/geometry-of-learning/Couplings.pdf) separates finding a valid direction, predicting a score and identifying the interactions that produced it. For powers of sums over equal-size sets, it proves a sharp threshold for identifying pair effects. Higher-order symmetries explain when even unlimited scalar observations are ambiguous. When the local rank test succeeds, a recursive search can discover sparse products with no first-order signal. The integer example leaves open how much precision a learner needs for real weights. [Code and checks](https://github.com/jacobalansussman/mathslop/tree/geometry-of-learning/papers/geometry-of-learning/couplings)

[Learning Note 6](https://github.com/jacobalansussman/mathslop/blob/geometry-of-learning/papers/geometry-of-learning/Probes.pdf) treats the measurement as a design choice. For the identifiable pair model with at least three coordinates per row, three input values can fail even adaptively, while a fixed set of four suffices. Local projections give a bounded-noise recovery theorem for real weights in a model with an unknown power. The next problem is to certify how often a practical probe produces a signal large enough to distinguish from noise. [Programs and certificates](https://github.com/jacobalansussman/mathslop/tree/geometry-of-learning/papers/geometry-of-learning/probes)

## The four-color test

**Next target.** Find the exact single-swap rate. The entropy inequality for an arbitrary distribution on the eight-cycle is sharp. Determine which distributions a working code can actually induce, and bound the cost of correcting mismatches using those restrictions. In parallel, test whether a joint choice over several coordinates can beat the eight-label construction. A useful result would either reduce the interval above or show that one of these proposed improvements is impossible.

Potential transfers include [proof representations](papers/recursive-atg/), [prime cancellation](papers/odd-perfect-numbers/) and [recursive multiplication](papers/masked-rectangles/). For each transfer, first specify its objects, allowable transformations, shared constraints and cost. Prove that a reduction preserves those costs before importing a conclusion. A storage bound alone does not settle a question about proof length or running time.

This is a research agenda. The linked papers are AI-assisted drafts for independent review. Counterexamples, earlier references and corrections are welcome.
