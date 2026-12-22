# Post-Zhang PQC & Recursive-ATG Cryptanalysis (`pqc-atg`)

Offensive and structural-barrier investigations applying our [`mathslop`](../../) mathematical toolkit—level-2 genus-2 Riemann theta / blind recovery, lattice covering geometry, and [recursive arithmetic tensor geometry](../recursive-atg/) (`recursive-atg`)—to the three post-Zhang cryptographic targets identified in [`papers/ecc/FUTURE_TARGETS_SURVEY.md`](../ecc/FUTURE_TARGETS_SURVEY.md).

**Status** — All 3 target probes implemented with assertions (`experiments/run_all.py`) and 4 core theorems formalized in Lean 4 (`lean/`, `PQCATG`, Lean `v4.37.1`, Mathlib `58f6e1ab`, 15 headline theorems audited via `#print axioms` and `leanchecker --verbose --fresh`). Working research repository in `mathslop` only.

## Headline Results Across Targets 1–3

| Target | Focus | Outcome | Lean 4 Module | Experiment |
| --- | --- | --- | --- | --- |
| **Target 1A (Offensive)** | Blind, sign-flipped, $V_4$-permuted, projectively rescaled genus-2 Kummer $(2,2)$-isogeny points (SQIsign2D / FESTA / masked theta-null model) | **Complete $O(1)$ closed-form recovery:** 10-variable linearization recovers secret Kummer constants $(F, G, H, E^2)$ with 100% invariance under $V_4 \times \{\pm 1\}^4 \times K^\times$; exact Hadamard duality inversion then recovers the secret $(2,2)$-isogeny dual theta-null squares $(A^2:B^2:C^2:D^2)$ in closed form (zero search, 5/5 trials exact). | [`BlindKummerIsogeny.lean`](lean/PQCATG/BlindKummerIsogeny.lean) | [`target1_isogeny_blind_kummer_quat.py`](experiments/target1_isogeny_blind_kummer_quat.py) |
| **Target 1B (Quaternion Geometry)** | Rank-4 definite quaternion covering geometry for SQIsign's base curve $E_0 : y^2 = x^3 + x$ (Hurwitz maximal order $\mathcal{O}_{\mathrm{Hur}} = D_4$ vs. Lipschitz $\mathbb{Z}^4$) | **Exact sharp covering advantage:** Hurwitz $\mathcal{O}_{\mathrm{Hur}}$ forces deep-hole norm $2k^2 = \frac{1}{2} M^{1/2}$ vs. Lipschitz $4k^2 = M^{1/2}$ mod $2k$ (exact **50.0% raw-norm / 29.3% volume-normalized** $1/\sqrt{2} < 1$ advantage), with full arbitrary-complex-weight covering lower bounds over $\mathcal{O}_{\mathrm{Hur}}^d$ and $\mathbb{Z}^{4d}$. | [`QuaternionCoveringBarriers.lean`](lean/PQCATG/QuaternionCoveringBarriers.lean) | [`target1_isogeny_blind_kummer_quat.py`](experiments/target1_isogeny_blind_kummer_quat.py) |
| **Target 2 (Offensive + Phase Transition)** | UOV, whipped MAYO (NIST Round 2), and MinRank under `recursive-atg` 4-way cross-cut tensor $C = \sum_a F_a \otimes F_a$ | **One-shot singular-UOV Oil recovery + sharp phase transition:** $C = \sum_a F_a \otimes F_a$ is 100% $\mathrm{GL}_n$-equivariant; when $o > v$, EVERY public form $F_a$ is singular (breaking naive Kipnis–Shamir $F_1^{-1}F_2$), yet $\dim\ker(C) \ge o^2 - v^2 = n(2o - n)$ inside $O \otimes O$, recovering the exact $o$-dim Oil subspace in one linear solve (`3/3`, `4/4`, `4/4`, 100% isotropic). For unbalanced UOV ($v \ge o$), whipped MAYO, and MinRank, $C$ saturates at full rank $n^2$. | [`UOVCrossCutAttack.lean`](lean/PQCATG/UOVCrossCutAttack.lean) | [`target2_minrank_uov_mayo_atg.py`](experiments/target2_minrank_uov_mayo_atg.py) |
| **Target 3 (Decisive Semaev Test)** | $S_m$-symmetrized (`e1, e2, e3`) + Frobenius-orbit-quotiented (`x -> x^2`) Semaev $f_3, f_4$ over $\mathbb{F}_{2^n}$ on Koblitz curves ($n = 6\dots 10$) | **Decisive negative barrier:** Exact algebraic factorization through $(e_1, e_2)$ and Frobenius equivariance proven in Lean 4, while empirical cut ranks STILL saturate at **94–100%** (`rk(e1|e2,xQ) = 100%`, Frobenius-quotiented $f_3 = 94\text{–}98\%$, $S_3$-symmetrized $f_4 = 100\%$). Closes the Semaev witness-orbit / cut-rank angle for ECDLP. | [`SemaevSymmetrization.lean`](lean/PQCATG/SemaevSymmetrization.lean) | [`target3_semaev_symmetrized_orbits.py`](experiments/target3_semaev_symmetrized_orbits.py) |

## Machine-Verified Lean 4 Suite: `PQCATG`

Under [`lean/`](lean/) (Lean `v4.37.1`, Mathlib `58f6e1ab`, 4 submodules + root export = 5 `.lean` files, **~740 lines total**):

| Module | Headline Verified Theorems |
| --- | --- |
| [`BlindKummerIsogeny.lean`](lean/PQCATG/BlindKummerIsogeny.lean) | `kummer_blind_v4_sign_scale_invariant`, `kummer_hadamard_duality_exact`, `blind_kummer_recovers_dual_theta_null_sq`, `gaudry_kummer_E_dual_identity` |
| [`QuaternionCoveringBarriers.lean`](lean/PQCATG/QuaternionCoveringBarriers.lean) | `lipschitz_deep_hole_lb`, `lipschitz_arbitrary_weight_covering_lb`, `hurwitz_deep_hole_lb`, `hurwitz_arbitrary_weight_covering_lb`, `hurwitz_beats_lipschitz_covering_constant` |
| [`UOVCrossCutAttack.lean`](lean/PQCATG/UOVCrossCutAttack.lean) | `uov_crossCut_gl_equivariant`, `uov_every_form_singular_when_o_gt_v`, `uov_crossCut_oil_tensor_kernel_lb` |
| [`SemaevSymmetrization.lean`](lean/PQCATG/SemaevSymmetrization.lean) | `semaev_f3_char2_sym_factor`, `semaev_f3_char2_frob_comm`, `semaev_f3_char2_zero_iff_frob` |

Verification record ([`lean/verification.log`](lean/verification.log), reproducible via [`lean/scripts/verify.sh`](lean/scripts/verify.sh)):
- `lake build PQCATG` — 0 errors, 0 warnings.
- Strict `lean -DautoImplicit=false -DwarningAsError=true` on all 5 files — 0 warnings.
- Zero `sorry`, `admit`, custom `axiom`, `unsafe`, `implemented_by`, or `native_decide`.
- `#print axioms` on all 15 headline theorems — `[propext, Classical.choice, Quot.sound]` only.
- Fresh independent kernel replay `lake env leanchecker --verbose --fresh PQCATG` — exit 0.

## Reproducing All Experiments

All 3 scripts under [`experiments/`](experiments/) use Python 3.9+ standard library only with assertions enabled:

```bash
python3 papers/pqc-atg/experiments/run_all.py
```

### Honest Scope & Caveats

- **Target 1A (Blind Kummer):** Recovers the secret $(2,2)$-isogeny dual theta-null squares $(A^2:B^2:C^2:D^2)$ (and Kummer constants $(F, G, H, E^2)$) whenever an implementation leaks $\ge 10$ blind, sign-flipped, $V_4$-permuted, projectively rescaled Kummer points on the same secret surface (relevant to side-channel / masked Kummer ladders and blind theta-null protocols); it does **not** break full unmasked SQIsign or FESTA public keys without such leakage.
- **Target 2 (UOV Cross-Cut):** Breaks singular/over-oiled UOV ($o > v$, where naive $F_1^{-1}F_2$ fails) in one linear solve, while explicitly confirming that unbalanced UOV ($v \ge o$), NIST Round 2 whipped MAYO, and generic MinRank saturate at full cross-cut rank $n^2$.
- **Target 3 (Semaev):** Confirms that even combined $S_m \times \mathrm{Gal}(\mathbb{F}_{2^n}/\mathbb{F}_2)$ quotienting does not break the cut-rank saturation wall on Semaev $f_3, f_4$.
