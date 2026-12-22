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

The [representation series](papers/geometry-of-representations/) is the first testing ground. Read [Note 4](papers/geometry-of-representations/Optimal-representations.pdf) for the common model and [Note 5](papers/geometry-of-representations/When-intervals-suffice.pdf) for the classification at all interval weights. The immediate task is to decide which conflicts actually raise the optimum under a fixed communication schedule.

The next open test is a four-stage chain with two adjacent hidden states where neither endpoint can be removed by the reduction in Note 5. Can the best randomized descriptions of a single trace always be implemented at the same asymptotic cost? An example where interval counts fail does not settle this stronger question.

Potential transfers include [proof representations](papers/recursive-atg/), [prime cancellation](papers/odd-perfect-numbers/) and [recursive multiplication](papers/masked-rectangles/). For each transfer, first specify its objects, allowable transformations, shared constraints and cost. Prove that a reduction preserves those costs before importing a conclusion. A storage bound alone does not settle a question about proof length or running time.

This is a research agenda. The linked papers are AI-assisted drafts for independent review. Counterexamples, earlier references and corrections are welcome.
