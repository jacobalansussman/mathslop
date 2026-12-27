# Intermediate spaces and sharp local bounds for six-party Schmidt ranks

**Jacob A. Sussman · 27 December 2026 · Preprint preparation**

This is the publication revision of [Note 56](https://github.com/jacobalansussman/mathslop/blob/a85de6ef34d9f00d0a73cbb67b6bebf7b1774fcb/papers/recursive-atg/schmidt/Routes.pdf). The unrestricted seven-term exponent-four inequality remains open in this work. The principal result for dissemination is Theorem 9 on the simultaneous failure of four local comparisons near equality.

| Venue | Material | Status |
|---|---|---|
| [Hexagon](https://hexagonmath.org/about) | [Schmidt-Hexagon.zip](Schmidt-Hexagon.zip) contains just [main.tex](main.tex). [Schmidt-ranks.pdf](Schmidt-ranks.pdf) is the review copy. | Three pdfLaTeX passes succeeded. Contributor, ORCID and distribution license need final confirmation on the site. |
| [Palomar](https://palomar-registry.org/how-to-submit) | [Isolated Lean branch](https://github.com/jacobalansussman/mathslop/tree/schmidt-rank-formalization) with Challenge, Solution, Comparator, Lake pins, metadata and the replay scripts. | The proof comparison passed. The root license and matching metadata are pending the owner's license choice. Do not submit main or the unlicensed snapshot. |
| [Prove2Me](https://prove2.me/references/upload_full_project.md) | [Schmidt-Prove2Me.zip](Schmidt-Prove2Me.zip) with one definition, eight targets, their solutions, upload bodies, dependency order, types and source facts. | All eight targets and answers compiled and matched the original types on the published default pin. Live availability, name checks and service verification require an authenticated session. |

No external deposit has been made. Public release here means an archive on MathSlop. The [prior-art and scope audit](Novelty.md) explains the strongest claim, dependencies, and unformalized steps. [Venue notes](Venues.md) give the submission text and checks.

## Reproducibility

* [Paper and numerical run](https://github.com/jacobalansussman/mathslop/actions/runs/52143444148) built the [manuscript snapshot](https://github.com/jacobalansussman/mathslop/tree/6076d6da12be3b13ee9f5b1376de99f7317c0af4), with no unresolved cross-references, and compared the [Python calculations](https://github.com/jacobalansussman/mathslop/blob/a85de6ef34d9f00d0a73cbb67b6bebf7b1774fcb/papers/recursive-sac/schmidt/routes/check.py) to the archived output. Run pdfLaTeX three times on main.tex. No bibliography tool or local style file is needed.
* [Lean and comparator run](https://github.com/jacobalansussman/mathslop/actions/runs/52143371855/job/161237273383) checked [the exact formal project](https://github.com/jacobalansussman/mathslop/tree/3ba3a30a86fcc4a9f7807b34877238e309ef5057) with Lean 4.37.1. The permitted axioms are propext, Classical.choice and Quot.sound. Each compared proof is complete. Only the statement mirror has deliberate placeholders.
* [Prove2Me build](https://github.com/jacobalansussman/mathslop/actions/runs/52143371855/job/161237273095) used Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The statement modules deliberately have gaps in the service format. The original proof development in SchmidtRoutes.lean is complete. Separate solution files may refer to earlier nodes. The service needs their verified status in dependency order.
* [Verification record](Verification.txt) preserves the essential results independently of runner log retention. The declared scope is finite-dimensional linear algebra and an elementary product estimate. The six-party tensor construction and classification have written proofs.

## Integrity

The exact run produced the following SHA-256 digests.

```
f8896492a7b58aeea199cbf7385113066e9573a3eca9b69b45738fa7ef7c20e3  main.tex
a3812ac9803733717c5cc84f9ed7c640dd86cd7f9dc4f2c9f199da2afe6a6f32  Schmidt-ranks.pdf
```
