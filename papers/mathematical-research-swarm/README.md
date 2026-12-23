# A mathematical research swarm

**How should workers choose the next proof attempt?** Keep a shared record of which lemmas would finish each route, which witnesses must agree, and which assumptions a counterexample rules out. Ask a scheduler to allocate the next batch of attempts. Require independent verification before accepting the result.

[Read the ten-page paper](MathSlop-Swarm.pdf) · [Download the reproducibility kit](MathSlop-Swarm-kit.zip) · [Browse the code and outputs](source/) · [Worker instructions](source/Protocol.md)

AI-assisted design and proof draft for independent review, 22 December 2026.

## Applying the swarm to odd perfect numbers

[Read the Gemini protocol and copy the `/goal` command](OPN-Swarm.md) · [Read the PDF](OPN-Swarm.pdf)

Begin with the [existing results](../odd-perfect-numbers/), [cancellation notes](../odd-perfect-numbers/12-Cancellation/) and [Lean audits](../odd-perfect-numbers/lean/). The protocol shows how to choose an open step, test it independently and carry checked progress into the next session.

## What was tested

In a six-piece exercise inspired by [Representation Note 8](../geometry-of-representations/Transport.pdf), workers have four rounds of two attempts to finish a certificate. Each piece has a known probability of success per independent attempt. The experiment holds out 55 of 220 symmetry classes of probability assignments. Both neural schedulers use the same architecture, labels and training budget.

| Scheduling rule | Mean completion probability |
| --- | ---: |
| Exact dynamic program | 63.49% |
| Neural scheduler with complementary pairs preserved | 63.33% |
| Handwritten rule using the best remaining route | 60.73% |
| Greedy coverage | 56.50% |
| Neural scheduler with the pairing erased | 46.86% |

The neural scores average three training seeds. All fits reached the 60-epoch budget. The task uses one fixed certificate structure. Performance on open mathematical problems with language-model workers remains untested.

**Why pairing matters.** With 12, 34 and 13 already checked, two independent attempts at 24 with success rate 1/2 give a 3/4 chance of finishing. Two attempts at 14 give zero. Erasing the pairing produces the same input for both actions.

## What the paper argues

- **Pages 3–5.** Inclusion-minimal sets of missing pieces characterize all future completion queries in a frozen proof library. Under independent retries with a common success probability, batches of two can match the best sequential completion probability for the same number of attempts.
- **Pages 7–8.** For the continuous linear model of [Learning Note 1](https://github.com/jacobalansussman/mathslop/blob/geometry-of-learning/papers/geometry-of-learning/Learning-geometry.pdf), the draft gives an all-target test for a finite family of positive semidefinite update matrices whose ranges span the space. Switching never improves integrated squared error for any target exactly when one positive definite family member $D$ satisfies $2D^2-DM-MD\succeq 0$ for every member $M$. The proof allows noncommuting matrices. The general single-target question remains separate. See also the planar result in [Representation Note 11](../geometry-of-representations/Routing.pdf).
- **Pages 9–10.** A proposed first campaign divides the dimension-nine profile in [Recursive ATG Note 46](../recursive-atg/Lifts.pdf) among four workers. The calculation measures how much the existing bound would have to improve. The profile remains unresolved.

## Reproduce the results

Run these commands from the paper directory with Python 3.10 or newer. The example and exact planner use the standard library.

```sh
cd source
python3 plan.py example.json
python3 planner.py
```

The [reproduction guide](source/README.md) covers training and audit dependencies. See the [example decision](source/recommendation.json), [exact schedules](source/exact.json), [neural runs](source/router-results.json) and [audit results](source/audit-results.json). These finite checks leave the general arguments open for review.
