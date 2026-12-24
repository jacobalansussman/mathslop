# A two-step sieve and a limit of bounded tree tests

23 December 2026 · MathSlop · AI-assisted proof drafts for independent review

[Odd perfect numbers](../../README.md) · [Series](../README.md) · [Sieve proof](Sieve.md) · [Graph proof](Trees.md) · [Exact tests](check.py) · [Output](checks.log)

An odd perfect number would satisfy $\sigma(N)=2N$. In its directed graph, $p\to q$ means that $q$ divides $\sigma(p^{a_p})$, where $p^{a_p}\parallel N$. The incoming multiplicities at $q$ sum to $a_q$. The two questions here concern different ranges of those exponents.

| Question | Result | Scope |
| --- | --- | --- |
| Does the three-tier model survive square-root cancellation? | A two-step sieve excludes the dense low-repeat model and a single fully supplied target at scale $P^8$ under the weaker exponent $0.52$. | Conditional on an unproved exponential sum bound. The alternative in [Theorem 1](Sieve.md) is unconditional. |
| Can two distinct fifth-order suppliers have a common prime target much larger than their product? | $q<3xy$ by a short polynomial identity. | Unconditional, including all exceptional subvarieties for this particular star. |
| Can height balance and the degree constraints alone force a bounded set of positive excess at arbitrary scales? | No. There are finite, strongly connected, high-girth weighted graphs with no such set up to any prescribed size. | A counterexample for a precisely specified relaxation. The graphs fail a prime test modulo 7. |

## What to carry into another proof attempt

[Follow-up on both exceptional masses](../prime-progressions/) gives the frequency averages and the reduction to arithmetic Kakeya for the dense model with negligible repeats.

For the three-tier problem, keep the congruence on the **middle supplier** imposed by its own inputs. Count prime roots at the large-length target after imposing that congruence. The saving comes before the step where a Fourier bound hits the square-root threshold. The proof permits cross-tier and within-tier arrows. It also charges the Euler row and repeated powers explicitly.

For the tree problem, use arithmetic while constructing a witness. The example in [Trees.md](Trees.md) identifies why a proof using only local height balance, even with the stated degree restrictions, would fail. The last section gives a prime-chain restriction to add. The example does not disprove any estimate for actual odd perfect numbers.

## Provenance and limits

These questions arose from the December 23 three-tier and tree proposals. Both models and all assumptions used here are restated in full. Public starting points at MathSlop revision [4349f94](https://github.com/jacobalansussman/mathslop/commit/4349f948cb9a9fa924ef3cb0734445d18fa7f0da) include [FM51](../Mixed-branching-2026-12-23-FM51.md), [FM52](../Shared-prime-paths-2026-12-23-FM52.md), [ASN5](../Shared-generations-2026-12-23-ASN5.md) and the [height-inequality note](../../06-Overlap/Odd-perfect-Vojta-denominator.md). We use the row and column bookkeeping from this series. None of its unproved finiteness claims are inputs.

There is no proof here that every infinite family reduces to these models. Neither general odd-perfect-number finiteness nor nonexistence follows. No priority or formal verification claim is made.

Run `python3 -B check.py` with assertions enabled from this directory. The finite calculations illustrate the identities and test the construction. The asymptotic proofs are separate.

The graph test computes the maximum excess on the universal covering tree for each size, by exact integer dynamic programming after clearing all height denominators. The small cyclic sample first becomes positive at six vertices. In the second sample the two sets of edge shifts have different pairwise differences, removing four-cycles in each original top block. The first positive tree then has nine vertices. These are finite controls for the test. The proof for arbitrary sizes uses the separate large-girth construction in [Theorem 2](Trees.md).
