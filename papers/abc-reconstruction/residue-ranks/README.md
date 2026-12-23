# What survives reduction

**Four subspaces, one integral lattice and a finite set of primes**  
MathSlop · 23 December 2026 · AI-assisted research draft for review

[18-page paper](Reduction.pdf) · [Source guide](Sources.md) · [TeX](source/Reduction.tex) · [Integer certificates](source/certificate.py) · [Results](source/certificate.json)

Which compatibility requirement excludes the four-space obstruction from [the preceding paper](../kernel-obstruction/)? We traced the joint estimate in the readable public Lean development and derived a necessary test using only ranks. The same allocation must cover the costs visible across all primes.

**Follow-up.** [Symmetry and the choice of lattice](../integral-symmetry/) treats arbitrary mixing of copies and all primes. It proves an obstruction for the exact family at 53,567 sites and constructs a symmetric alternative with controlled pair ranks.

## Main findings

* At each prime, reduce the original inputs and run the column operations. Compare the rank after each prefix with its rational counterpart. The weighted sum over primes of the largest loss at each prime must fit the entropy budget. This is a necessary condition even if higher layers of the local lattices are unknown.
* For the four-space family with positive limiting block proportions, the first reductions alone recover the leading square-root term of the full cost. The remaining cost is bounded by a constant times the fourth root of the tensor length. One fixed finite set of primes also suffices to force failure for all sufficiently large lengths. The existence proof gives no practical cutoff for that set.
* A measured example has exactly the bivariate tails of independent standard Gaussians at every pair of thresholds, before and after reduction. Frobenius preserves all its residue matrix ranks. The construction still violates the joint bound. Its fourfold intersection also fails the independence test that would apply to disjoint labels.
* Keeping the rational inputs and adapting their common lattice restores the full index inequality for every integer column sequence on these inputs. Requiring the lattice to preserve all independent line permutations at the tensor sites rules out that repair, even for identical copies with trivial action on the copy index.

The last symmetry requirement is specific to the majority model. The examples do not satisfy the full upstream framework. The note makes no claim against the abc proofs.

## Two integer certificates

| Test | Primes retained | Weighted rank loss above | Entropy budget below |
| --- | --- | ---: | ---: |
| Original example at 65,535 factors | Through 397, excluding 3 | 5.41050 | 5.3 |
| Measured Gaussian example, using a 999,999-factor component of weight one half | 5 through 1,201 | 6.18845 | 5.8 |

The units are bits per dimension. The first certificate omits 3 because the matrix algebra argument proving symmetry rigidity has an exception there. The factors of a single determinant are never needed to run these tests.

## Reading guide

| Sections | Contents |
| --- | --- |
| 1–2 | Public proof dependencies and a necessary rank test for every finite set of primes |
| 3–5 | The four inputs, integral quotient and classical inclusion rank formula |
| 6–8 | Construction of modular kernels, the counting formula and the size of the higher-power remainder |
| 9–11 | A fixed finite set of primes, and two independent finite bounds |
| 12–13 | Exact Gaussian pair laws and the missing higher independence |
| 14–16 | A criterion for integral decomposition, the common lattice repair and its symmetry obstruction |
| 17 | Verification and references |

## Reproduce

Run from this folder with Python 3.10 or newer and assertions enabled. The scripts require only the standard library.

```sh
python3 -B source/certificate.py | diff -u source/certificate.json -
python3 -B source/checks.py | diff -u source/checks.json -
```

The [certificate program](source/certificate.py) uses integer binomial recurrences, outward bounds on probabilities, and integer powers to bound logarithms. The [cross-checks](source/checks.py) compare 216 modular ranks with the lower bound, check output cancellations at two scales, and test 3,579 telescoped expressions. Their [results](source/checks.json) include eight strictly larger rank losses than the lower bound.

To typeset the paper, run `tectonic --outdir . source/Reduction.tex` with the URW Base 35 OpenType fonts at the Debian path in the preamble and DejaVu Sans Mono installed.

The general arguments have not been formalized in Lean. The [source guide](Sources.md) distinguishes the upstream formalization from the new results.

[Previous paper](../kernel-obstruction/) · [ABC reconstruction](../) · [Research goal](../../../RESEARCH-GOAL.md) · [MathSlop](../../../)
