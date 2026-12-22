# One coupling for fractional Plünnecke inequalities

Verification kit • 22 December 2026 • Lean 4.28.0

Read [the paper](paper/One-coupling.pdf) or [its LaTeX source](paper/One-coupling.tex). The proof uses one maximum-entropy law for every cut, a fractional bound with a monotone majorant, and Hall's marriage theorem. It is independent of the finite-set recursion in the earlier research note.

**First review target.** Compare [Statement.lean](Statement.lean) with Madiman, Marcus and Tetali, [arXiv:0901.0055v3, pp. 16–17](https://arxiv.org/pdf/0901.0055v3#page=17), Theorem 3.6 and Conjecture 3.8. This file imports only Mathlib. Its definition is separated from the implementation. [Compare.lean](Compare.lean) applies the public theorem to that definition. Both files were prepared as part of this project. A second reviewer should write their own statement as an additional check.

## Reproduce

Use a Linux environment with Bash 4+, Python 3, Git, curl, GNU coreutils and Lean's elan toolchain manager. Run in the extracted One-coupling directory. Check the scripts before execution. The initial dependency installation requires network access and several GB of disk. No precompiled project objects are included.

~~~sh
sha256sum -c SHA256SUMS
bash verify.sh
~~~

The project pins Mathlib v4.28.0 at **8f9d9cff6bd728b17a24e163c9402775d9e6a365** and Lean at **leanprover/lean4:v4.28.0**. The script requests the Mathlib cache for the actual imports. It uses Lake to resolve dependencies, compiles each file into a new temporary directory with warnings as errors, checks six axiom reports and runs leanchecker on the proof and comparison modules. The final line on success is

~~~text
PASS: sources, reference statement, axiom lists and kernel replay
~~~

For a prepared local project use `bash verify.sh --cached`. To also run the slower replay from an empty environment, set `CHECK_FRESH=1` before the command. To use an existing Mathlib checkout with populated .lake/packages and the necessary compiled objects, supply its absolute path as follows.

~~~sh
python3 use_checkout.py /absolute/path/to/mathlib4 > /tmp/entropy-cover-packages.json
LOCAL_PACKAGES=/tmp/entropy-cover-packages.json bash verify.sh --cached
~~~

The helper checks transitive dependency revisions and the toolchain against the manifests. Independently check the Mathlib checkout's own revision. The recorded runs used this local checkout route with the official v4.28.0 source archive and release cache. Git access in the original workspace failed certificate validation. The standard network bootstrap was not exercised there. See [the environment record](records/ENVIRONMENT.md).

## How to inspect this project

| File | Role |
| --- | --- |
| [Statement.lean](Statement.lean) | Standalone proposition with a finite family and arbitrary real fractional covering |
| [EntropyCover.lean](EntropyCover.lean) | Public theorem with no custom definitions in its type |
| [Compare.lean](Compare.lean) | Direct proof of the reference proposition |
| [Audit.lean](Audit.lean) | Displays formal statements, entropy definitions and axiom dependencies |
| [EntropyCover/Finite.lean](EntropyCover/Finite.lean) | Fiber masses, entropy, cross-entropy bound and support bound |
| [EntropyCover/Glue.lean](EntropyCover/Glue.lean) | Strong subadditivity and the conditional product construction |
| [EntropyCover/Maximum.lean](EntropyCover/Maximum.lean) | Compactness, maximization across a family of marginal constraints, cut bound and four-corner inequality |
| [EntropyCover/Cover.lean](EntropyCover/Cover.lean) | Fractional covers, signed chain increments and a monotone upper bound |
| [EntropyCover/Paths.lean](EntropyCover/Paths.lean) | Path splicing and simultaneous submodularity with every input marginal preserved |
| [EntropyCover/Matching.lean](EntropyCover/Matching.lean) | A finite Hall matching with copies and the empirical endpoint law |
| [EntropyCover/Theorem.lean](EntropyCover/Theorem.lean) | Sumset support, arbitrary input laws, minimum ratio and one subset for every cover |

The proof library has 892 lines across eight modules. Three additional Lean files are for the statement comparison and diagnostics. [REVIEW.md](REVIEW.md) gives a suggested review procedure. [The captured log](records/verification.log) shows the theorem types, six axiom reports and replayed modules. Logs are evidence of a past run. Recompute them from source.

To typeset the paper use pdfLaTeX twice in the paper directory on One-coupling.tex. The source includes its bibliography and uses the standard TeX Live mathpazo, Helvetica, Latin Modern, AMS, microtype, xcolor, titlesec, fancyhdr, geometry and hyperref packages.

This is an AI-assisted research draft. Formal checking establishes the Lean proposition relative to the definitions and dependencies. It does not certify historical priority, the correct identification of the source question, or every sentence of the exposition.
