# Noisy W publication package

[Manuscript](Noisy-W.pdf) · [pdfLaTeX](hexagon/main.tex) · [Prior work and scope](NOVELTY.md) · [Exact certificate and programs](../) · [Verification output](checks.txt)

The unrestricted classical visibility is at least the known 0.60632429357911… construction and strictly below 0.6164934. The paper combines this exclusion with previous quantum realizations to exhibit separation throughout [0.6164934, 0.6245]. It does not decide 0.61. The result is a computer-assisted proof with a partial Lean formalization.

## Packages

| Destination | Files | State |
|---|---|---|
| [Hexagon](https://hexagonmath.org/about) | [Noisy-W-Hexagon.zip](Noisy-W-Hexagon.zip) · [submission fields](Hexagon.md) | Only main.tex in the source ZIP. Three pdfLaTeX passes with shell escape disabled. |
| [Palomar](https://submit.palomar-registry.org/) | [Noisy-W-Palomar-draft.zip](Noisy-W-Palomar-draft.zip) · [project](palomar/) · [release decisions](palomar/RELEASE.md) | Four theorems accepted by a sandboxed local Comparator run on a hosted Linux runner. The standalone repository and the proposed license await the contributor's decision. |
| [Prove2Me](https://prove2.me/my-missions/propose) | [Noisy-W-Prove2Me.zip](Noisy-W-Prove2Me.zip) · [mission and proofs](prove2me/) | Four pairs compiled on Lean 4.33.1. No platform upload or server-side acceptance is claimed. |

No submission, registration or contributor attestation has been made on any of these platforms. The three archives have different purposes. The Palomar draft includes proposed license text only. It does not license MathSlop.

## What Lean checked

The two proof files [Challenge](palomar/Challenge.lean) and [Solution](palomar/Solution.lean) are independent modules importing Std. The Challenge contains four intentional placeholders. There are zero unresolved proof holes in the Solution. [Sandboxed Comparator](palomar/comparator-report.json) accepted the statements and axiom sets on Lean 4.37.1. The default kernel, Lean paranoid, lean4lean, nanoda, con-leche and con-ron all reported success. The separate [Lean replay](replay/) independently computes both finite maxima. The uniform bound in the main Lean theorem is a hypothesis. The replay is a compiled program, so it cannot discharge that hypothesis inside the kernel.

[Build run](https://github.com/jacobalansussman/mathslop/actions/runs/52142495318) · [Audited source](https://github.com/jacobalansussman/mathslop/tree/f239a53f0d2821a1afdbe2547d19c1be0ea7de86/papers/binary-triangle/noisy-w/release) · [Original certificate bundle](https://github.com/jacobalansussman/mathslop/tree/14692e8743291072d57735ba9972f2edbadf6679/papers/binary-triangle/noisy-w)

The exact pointwise check, the probability interpretation and visibility descent are separate parts of the argument. Do not label the full inequality as kernel-verified. There has been no external peer review.

[Submission fields](Hexagon.md) · [SHA-256 digests](SHA256SUMS) · [Verified package build](https://github.com/jacobalansussman/mathslop/actions/runs/52143270656)
