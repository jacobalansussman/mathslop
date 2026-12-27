# Research-paper mission draft

Public target proposed for human review — `IngletonMission.dependentInputBound` in [Goal.lean](Goal.lean). Its one intentional hole represents the entire open formalization. The file is separate from the Palomar project. No mission, theorem or proposal has been submitted.

[proposal.json](proposal.json) supplies the proposed title, type and description. It omits server-assigned field IDs and the environment pin. The account workflow needs a confirmed live field and toolchain. This is a research paper, even though the exact normalized supremum is an open problem.

## Read-back of the target

The sample space consists of n labelled atoms with arbitrary nonnegative real weights summing to one. Any finite joint distribution is represented by one atom per joint outcome, coding each finite alphabet into the natural numbers. Summing over each fibre of Y gives its mass times the negative logarithm of that mass. Null fibres contribute zero. The target uses no division by entropy. It applies to one-point laws and includes positive, zero and negative violations. The exact supremum would additionally require a matching construction or a sharper theorem.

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

These milestones are mathematical dependencies, not an exported Lean dependency graph. The supplied scalar project is a potential source of reusable solved nodes only once validated. The probability argument is unsolved in Lean.

## Before any upload

Check existing missions, reusable declarations and the [live environment](https://prove2.me/api/v1/environments). Compile the goal with that Mathlib pin and audit the statement independently. Use the [project import instructions](https://prove2.me/references/upload_full_project.md) for any verified subset. Run the platform declaration graph and sketch extractors over the compiled solution, carry over real dependency edges and immutable source spans, and recompile the staged nodes in the server environment. Do not import Challenge.lean or the goal hole as solutions. Follow the [mission instructions](https://prove2.me/references/mission_captain.md) for human self-audit and submission. There is no blind review receipt or server verification yet.
