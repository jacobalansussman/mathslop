# mathslop

Small mathematical research notes, half-finished arguments and reproducible experiments. Maybe a lemma here saves someone an afternoon.

These are AI-assisted working drafts. A passing computation checks the example it ran. The general arguments are open for review, and some results may already be known.

## Research goal

[The Geometry of Optimal Representations](RESEARCH-GOAL.md) asks when locally efficient solutions can work together and how much it costs when they conflict. Follow the [papers and reproducible experiments](papers/geometry-of-representations/) for the first concrete tests.

The program has three foundational pillars. **Representation** asks what information must survive. **Compatibility** asks which choices can work together. **Learning** asks what it costs to find and revise those choices. [Learning as a Third Pillar](papers/geometry-of-representations/Third-pillar.pdf) develops all three through storage, linear updates and proof search. [Experiments and checks](papers/geometry-of-representations/learning/)

## Papers

| Note | Files | Status |
| --- | --- | --- |
| [The greedy product tree contains every positive integer](papers/greedy-product-tree/) | [PDF](papers/greedy-product-tree/Greedy-product-tree.pdf) · [Browse source](papers/greedy-product-tree/source/) | Proof draft · 21 Dec 2026 |
| [Three Greek constructions across geometries and topoi](papers/greek-constructions/) | [PDF](papers/greek-constructions/Greek-constructions.pdf) · [Source ZIP](papers/greek-constructions/Greek-constructions-source.zip) · [Browse source](papers/greek-constructions/source/) | Proof draft · 21 Dec 2026 |
| [Recursive arithmetic tensor geometry](papers/recursive-atg/) | [Research notes and checks](papers/recursive-atg/README.md) | Research series · 21 Dec 2026 |
| [The Geometry of Mathematical Representations](papers/geometry-of-representations/) | [Opening note](papers/geometry-of-representations/What-must-survive.pdf) · [Source and checks](papers/geometry-of-representations/source/) | Research series · 22 Dec 2026 |
| [What the abc proofs remember](papers/abc-reconstruction/) | [PDF](papers/abc-reconstruction/What-abc-remembers.pdf) · [Lean source guide](papers/abc-reconstruction/Sources.md) · [Source and checks](papers/abc-reconstruction/source/) | Reconstruction and proof draft · 23 Dec 2026 |
| [Frobenius at every depth](papers/abc-reconstruction/absolute-shtuka/) | [PDF](papers/abc-reconstruction/absolute-shtuka/Frobenius.pdf) · [Lean source guide](papers/abc-reconstruction/absolute-shtuka/Sources.md) · [Exact checks](papers/abc-reconstruction/absolute-shtuka/source/checks.py) | Absolute shtuka reconstruction draft · 23 Dec 2026 |
| [One height across all primes](papers/abc-reconstruction/adelic-geometry/) | [PDF](papers/abc-reconstruction/adelic-geometry/One-height.pdf) · [Upstream sources](papers/abc-reconstruction/adelic-geometry/Sources.md) · [Checks](papers/abc-reconstruction/adelic-geometry/source/checks.py) | Adelic geometry and tensor bounds · 23 Dec 2026 |
| [Four spaces break the bound](papers/abc-reconstruction/kernel-obstruction/) | [PDF](papers/abc-reconstruction/kernel-obstruction/Four-spaces.pdf) · [Certificate](papers/abc-reconstruction/kernel-obstruction/source/certificate.py) · [Checks](papers/abc-reconstruction/kernel-obstruction/source/) | Majority spaces and integral kernels · 23 Dec 2026 |
| [What survives reduction](papers/abc-reconstruction/residue-ranks/) | [PDF](papers/abc-reconstruction/residue-ranks/Reduction.pdf) · [Source guide](papers/abc-reconstruction/residue-ranks/Sources.md) · [Certificates](papers/abc-reconstruction/residue-ranks/source/certificate.py) | Residue ranks and integral compatibility · 23 Dec 2026 |
| [Symmetry and the choice of lattice](papers/abc-reconstruction/integral-symmetry/) | [PDF](papers/abc-reconstruction/integral-symmetry/Symmetry.pdf) · [Certificate](papers/abc-reconstruction/integral-symmetry/source/certificate.py) · [Source and checks](papers/abc-reconstruction/integral-symmetry/source/) | Integral representations and full symmetry · 23 Dec 2026 |
| [When pair ranks force majority](papers/abc-reconstruction/pair-geometry/) | [PDF](papers/abc-reconstruction/pair-geometry/Pairs.pdf) · [Cube checks](papers/abc-reconstruction/pair-geometry/source/checks.py) · [Five-site examples](papers/abc-reconstruction/pair-geometry/source/layers.py) | Exact pair ranks and ternary symmetry · 23 Dec 2026 |
| [How much symmetry must act?](papers/abc-reconstruction/action-geometry/) | [PDF](papers/abc-reconstruction/action-geometry/Actions.pdf) · [Dimension certificate](papers/abc-reconstruction/action-geometry/source/rigidity.py) · [Source and checks](papers/abc-reconstruction/action-geometry/source/) | Finite reconstruction through 10,000 times the tensor dimension · 23 Dec 2026 |
| [When do digits force derivatives?](papers/abc-reconstruction/digit-jets/) | [PDF](papers/abc-reconstruction/digit-jets/Digit-jets.pdf) · [Tensor ranks](papers/abc-reconstruction/digit-jets/source/tensors.py) · [Source and checks](papers/abc-reconstruction/digit-jets/source/) | Polynomial digit towers, global degree costs and jet recovery · 23 Dec 2026 |
| [The Analytic Geometry of Proofs](papers/analytic-geometry-of-proofs/) | [What can one proof tell us about the others?](papers/analytic-geometry-of-proofs/Proof-continuation.pdf) · [Decoder and checks](papers/analytic-geometry-of-proofs/source/) · [ZIP](papers/analytic-geometry-of-proofs/Proof-continuation-checks.zip) | Research series · 22 Dec 2026 |
| [The Geometry of Learning](https://github.com/jacobalansussman/mathslop/tree/geometry-of-learning/papers/geometry-of-learning/) | [When does a cheap representation learn quickly?](https://github.com/jacobalansussman/mathslop/blob/geometry-of-learning/papers/geometry-of-learning/Learning-geometry.pdf) · [Source and checks](https://github.com/jacobalansussman/mathslop/blob/geometry-of-learning/papers/geometry-of-learning/Learning-geometry-checks.zip) | Research branch · 22 Dec 2026 |
| [A mathematical research swarm](papers/mathematical-research-swarm/) | [PDF](papers/mathematical-research-swarm/MathSlop-Swarm.pdf) · [Source and checks](papers/mathematical-research-swarm/source/) · [Kit ZIP](papers/mathematical-research-swarm/MathSlop-Swarm-kit.zip) | Design, synthetic experiment and proof draft · 22 Dec 2026 |
| [A small swarm for odd perfect numbers](papers/mathematical-research-swarm/OPN-Swarm.md) | [Gemini instructions and replay](papers/mathematical-research-swarm/OPN-Swarm.md) · [PDF](papers/mathematical-research-swarm/OPN-Swarm.pdf) | Research protocol · 23 Dec 2026 |
| [Odd perfect numbers](papers/odd-perfect-numbers/) | [Papers and checks](papers/odd-perfect-numbers/README.md) · [Lean proofs and audits](papers/odd-perfect-numbers/lean/) | Research series · 21 Dec 2026 |
| [Masked rectangles for recursive integer multiplication](papers/masked-rectangles/) | [PDF](papers/masked-rectangles/Masked-rectangles.pdf) · [Checks ZIP](papers/masked-rectangles/Masked-rectangles-checks.zip) · [Browse source](papers/masked-rectangles/source/) | Conditional research draft · 21 Dec 2026 |
| [Elliptic curve discrete logarithms & congruent numbers](papers/ecc/) | [Overview, links & proofs](papers/ecc/README.md) · [Experiments](papers/ecc/experiments/) | Published papers, Lean 4 formalizations & experiments · 22 Dec 2026 |
| [Post-Zhang PQC, ECDLP & optimal-representation cryptanalysis](papers/pqc-atg/) | [Paper PDF](papers/pqc-atg/paper/PQCATG-Paper.pdf) · [LaTeX](papers/pqc-atg/paper/PQCATG-Paper.tex) · [Overview & Lean 4 proofs](papers/pqc-atg/README.md) · [Experiments](papers/pqc-atg/experiments/) | 8-page draft, 75 Lean 4 theorems (`leanchecker --fresh`) & 19 experiments · 22 Dec 2026 |
| [EndBit and classical decoding](papers/endbit/) | [Research notes and checks](papers/endbit/README.md) | Research series · 22 Dec 2026 |
| [Symmetry in a universal one-way function](papers/universal-one-way-functions/) | [PDF](papers/universal-one-way-functions/Symmetry-and-universality.pdf) · [Checks ZIP](papers/universal-one-way-functions/Symmetry-and-universality-checks.zip) · [Browse source](papers/universal-one-way-functions/source/) | Conditional construction and limits · 22 Dec 2026 |

## Corrections and related work

If you spot a gap, know an earlier reference or find a counterexample, please open an issue with the paper title and page number. A short explanation or a reproducible example is especially helpful.
