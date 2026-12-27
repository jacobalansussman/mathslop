# Research-paper mission draft

Public target proposed for human review — `IngletonMission.dependentInputBound` in [Goal.lean](Goal.lean). The sole intentional hole in this project is the remaining universal bound. The file is separate from the Palomar project. No mission, theorem or proposal has been submitted.

[proposal.json](proposal.json) supplies the proposed title, type and description. It omits server-assigned field IDs and the environment pin. The account workflow needs a confirmed live field and toolchain. This is a research paper, even though the exact normalized supremum is an open problem.

## Read-back of the target

The sample space consists of n labelled atoms with arbitrary nonnegative real weights summing to one. Any finite joint distribution is represented by one atom per joint outcome, coding each finite alphabet into the natural numbers. Summing over each fibre of Y gives its mass times the negative logarithm of that mass. Null fibres contribute zero. The target uses no division by entropy. It applies to one-point laws and includes positive, zero and negative violations. The exact supremum would additionally require a matching construction or a sharper theorem.

## Local build and scope

The files were compiled directly with Lean 4.37.0 and cached compiled modules for [Mathlib b19a33d](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a). That is the version available for local checking. It is distinct from the Std-only project on 4.37.1. The supplied Lake configuration pins the same release for a fresh checkout. Recheck it at the platform's selected pin. No build against the live server is claimed.

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker Bridge
lake env lean Goal.lean
```

The first three proof files use no holes. The final command intentionally reports one open goal.

- `FiniteEntropy.lean` proves twelve statements, including a finite Gibbs inequality, subadditivity, conditional mutual information nonnegativity, the threshold identity and its strict form, both bounds on the input budget, and the last normalization.
- `Solution.lean` is the scalar development from the companion package.
- `Bridge.lean` instantiates the ordered-ring proof on real numbers, proves the nonpositive case and derives the target and normalized score **given** the two-stage bound, a nonnegative retained loss, the transfer relations and a uniformly bounded incoming potential. It does not extract those hypotheses from the joint law.
- `Goal.lean` imports the finished modules and states the open universal theorem. No finished module imports it. All seventeen new helper declarations audited in `Audit.lean` use only the permitted standard axioms.

## Proposed milestones

| Order | Statement to formalize | Where it enters |
| --- | --- | --- |
| 1 | Prove the fibre formula agrees with finite Shannon entropy, prove the conditional chain rule, submodularity and invariance under relabelling | All later stages |
| 2 | Construct the random-bin limits simultaneously on finitely many entries, preserving violation and budget when the violation is positive | Reduction in Section 2 |
| 3 | Realize the six overlapping tables, marked reversals and posterior samples at finite block lengths | Section 2 and the archive volumes 02–03 |
| 4 | Derive the observation comparisons including all finite errors, the asymmetric inequality and the five-variable row | Sections 2 and 4 |
| 5 | Prove the corrected retirement identity and interval inequalities. Deduce the three projections using the proposed scalar lemmas | Sections 3–6 |
| 6 | Construct a successor, derive the dependence correction, and justify bounded iteration on common limit tables | Section 7 |
| 7 | Formalize row expansion, identify the four dependence entries and prove the two-stage identity. Invoke the remainder and closure lemmas | Section 8 |
| 8 | Discharge the nonpositive case and map the reduced quantities back to the initial law | Theorem 1 |

These milestones are mathematical dependencies, not an exported Lean dependency graph. Local kernel checks passed for the reusable scalar and finite-law lemmas. The construction of the auxiliary experiments and derivation of the weighted stage comparison from those experiments remain open in Lean.

## Before any upload

Check existing missions, reusable declarations and the [live environment](https://prove2.me/api/v1/environments). Recompile the goal with that Mathlib pin and audit the statement independently. Use the [project import instructions](https://prove2.me/references/upload_full_project.md) for any verified subset. Run the platform declaration graph and sketch extractors over the compiled solution, carry over real dependency edges and immutable source spans, and recompile the staged nodes in the server environment. Do not import Challenge.lean or the goal hole as solutions. Follow the [mission instructions](https://prove2.me/references/mission_captain.md) for human self-audit and submission. There is no blind review receipt or server verification yet.
