# Elliptic curve discrete logarithms & congruent numbers

Living hub for our elliptic-curve discrete logarithm (ECDLP), structural barrier, and congruent-number formalizations, plus reproducible experiments and Lean 4 upgrades built alongside [recursive arithmetic tensor geometry](../recursive-atg/).

**Status** — Three published preprints, machine-verified Lean 4 formalizations (including the new 6-module `BlindRecoveryV2` upgrade verified with `leanchecker --verbose --fresh`), and 5 assertion-checked Python experiments (`experiments/`).

## Published papers & verified formalizations

| # | Work | Preprint | Formalization / Registries | Source |
| --- | --- | --- | --- | --- |
| 1 | Tightening the $o(1)$ Overhead in $L[1/2, 2]$ Elliptic Curve Discrete Logarithms: Five Machine-Verified Improvements and a 256-Bit Structural Barrier | [hexagon:2612.03397v1](https://hexagonmath.org/abs/2612.03397) | Lean 4 (`ec-dlog-lhalf2-lean`) | — |
| 2 | Multidimensional Theta Identities, Blind Complex Hyperplane Recovery, and Structural Barriers for $L[1/2, 2]$ Elliptic Curve Discrete Logarithms | [hexagon:2612.05203v1](https://hexagonmath.org/abs/2612.05203) | [Prove2.me Mission (Proved)](https://prove2.me/missions/Multidimensional_Theta_Identities%2C_Blind_Complex_Hyperplane_Recovery%2C_and_the_Integer_Hyperbola_Polytope_Lower_Bound) · Palomar `pi51d2r5t107` *(awaiting alternate review)* | [ec-dlog-palomar](https://github.com/jacobalansussman/ec-dlog-palomar) |
| 3 | Congruent numbers in three residue classes under weak BSD in Lean 4 | [hexagon:2612.05207v1](https://hexagonmath.org/abs/2612.05207) | [Palomar `PALOMAR-2026-12-22-000001` v1 (0 warnings)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000001&version=1) · [Prove2.me DAG (12/12 Proved)](https://prove2.me/theorems/d8f70cfe-9298-5bfe-a57f-49f6c5c74e99) | [congruent-numbers-lean](https://github.com/jacobalansussman/congruent-numbers-lean) · [congruent-numbers-palomar](https://github.com/jacobalansussman/congruent-numbers-palomar) |

## Machine-verified Lean 4 upgrade: `BlindRecoveryV2` (22 Dec 2026)

Under [`lean/`](lean/) (Lean `v4.37.1`, Mathlib `58f6e1ab`, 6 modules, 1,231 lines total, every module $\le 274$ lines), we formally proved the complete Stage 2/3 blind-recovery upgrade for BOTH the generic 4D $E^4$ pipeline and the unified CM 2D $E^2$ pipeline (all imaginary quadratic orders $\mathcal{O}_K = \mathbb{Z}[\omega]/(\omega^2 - t\omega + n)$, including `secp256k1` $D = -3$ and congruent-number curves $D = -4$).

**Verification record** ([`lean/verification.log`](lean/verification.log), reproducible via [`lean/scripts/verify.sh`](lean/scripts/verify.sh)):
- `lake build BlindRecoveryV2` — **0 errors, 0 warnings** (4,119 jobs).
- Strict elaboration `lean -DautoImplicit=false -DwarningAsError=true` on all 6 files — **0 warnings**.
- Zero `sorry`, `admit`, custom `axiom`, `unsafe`, `implemented_by`, or `native_decide`.
- `#print axioms` on all 9 headline theorems — **`[propext, Classical.choice, Quot.sound]` only**.
- Fresh independent kernel replay `lake env leanchecker --verbose --fresh BlindRecoveryV2` — **exit 0**.

| Module | Lines | Headline verified theorems | What it upgrades over Paper 2 (`hexagon:2612.05203`) |
| --- | ---: | --- | --- |
| [`PigeonholeHyperplanes.lean`](lean/BlindRecoveryV2/PigeonholeHyperplanes.lean) | 179 | `line_hits_five_implies_subset_hyperplane`, `two_points_three_interior_same_hyperplane`, `cm_2d_one_line_recovers_normal` | Proves 5 collinear hits on a union of 4 hyperplanes forces containment in one hyperplane (yielding the $3r + O(1)$ blind finder vs. $O(r^3)$ brute force), and proves a single $(r+1)$-point projective line scan recovers both 2D CM normals with zero matching step. |
| [`QuarticMoment4D.lean`](lean/BlindRecoveryV2/QuarticMoment4D.lean) | 267 | `quadMoment4D_eq_ell_norm_sq`, `blindQuarticMod_eq_map`, `quarticMoment4D_coeff_bound` | Proves degree 4 is minimal ($p_1(Z) = \ell \|Z\|^2$ is independent of $M, x$), proves $p_2(Z) = \sum_{i=0}^3 (m_i \cdot Z)^4 \bmod r$ (35 monomials vs. 660) is 100% blind to row permutations and rescalings, and proves the sharp $O(\ell^2)$ coefficient bound $|c_\alpha| \le 64\,\ell^2$ (halving CRT bit-length from $O(\ell^4)$ to $O(\ell^2)$). |
| [`SymTensor4.lean`](lean/BlindRecoveryV2/SymTensor4.lean) | 241 | `four_vec_sym2_zero_sym3_linear_inj` | Self-contained Vandermonde / $\mathrm{Sym}^2 \to \mathrm{Sym}^3$ linear-independence engine handling both generic (4 distinct directions) and degenerate (2 proportional pairs with $1+c^2=0 \implies 1+c^4=2\neq 0$) configurations over any field of characteristic $\neq 2$. |
| [`LinearD3Recovery.lean`](lean/BlindRecoveryV2/LinearD3Recovery.lean) | 244 | `d3Tensor4D_linear_recovery` | Proves unconditionally for every odd prime $\ell$, every $a_0^2+b_0^2=-1$, every secret $x \in \mathbb{F}_\ell$, and every orthogonal $M$ cutting out $K_x$: $\exists (a,b,c)$ with $T_{a,b,c}(d_2) \neq 0$, and every nonzero entry recovers $x = -T_{a,b,c}(e_1) \cdot T_{a,b,c}(d_2)^{-1}$ in $O(1)$ (replacing Paper 2's $O(\ell)$ scan). |
| [`CM2DRecovery.lean`](lean/BlindRecoveryV2/CM2DRecovery.lean) | 274 | `blindCM2D_invariants_exact`, `cm2D_blind_O1_recovery` | Unifies all imaginary quadratic orders $\mathbb{Z}[\omega]/(\omega^2 - t\omega + n)$ (including `secp256k1` $D=-3$, $D=-4$, and all 9 Heegner discriminants): from unordered, arbitrarily rescaled blind 2D normals $\{w_0, w_1\}$ at split primes $r$, extracts 3 sign-free, scaling- and swap-invariant scalars $(\mathrm{invA}^2, \mathrm{invA}\cdot b_0, \mathrm{invA}\cdot b_1) \bmod r$, and recovers $x = -\mathrm{invA}^2 \cdot (2\,\mathrm{eval}(\mathrm{invA}\cdot \overline{\mathrm{invB}}, \lambda))^{-1} \bmod \ell$ in $O(1)$ with zero square roots and zero search. |
| [`BlindRecoveryV2.lean`](lean/BlindRecoveryV2.lean) | 26 | Root export module | Re-exports all 5 verified modules for single-target `lake build` and `leanchecker --verbose --fresh`. |

## Reproducible Python experiments

All 5 scripts under [`experiments/`](experiments/) use Python 3.9+ standard library only with assertions enabled. Reproduce everything from `papers/ecc/` with:

```bash
python3 experiments/run_all.py
```

| Experiment | Target | Outcome | Script |
| --- | --- | --- | --- |
| Assault 1 | Koblitz & binary-curve Semaev $f_3, f_4$ over $\mathbb{F}_{2^n}$ ($n=5\dots 10$, normal & polynomial bases, minimal-expansion windows) | **Hard wall:** projected $m$-decomposability predicate $P(x_Q)$ saturates cut rank $\approx 2^{n/2}$ and Semaev $f_4$ $y$-cut rank saturates at 96–100% of active pairs; normal-basis Frobenius symmetry gives no rank collapse. | [`assault1_semaev_koblitz.py`](experiments/assault1_semaev_koblitz.py) |
| Assault 2 | Zhang's 4D blind-hyperplane recovery tensor (`ec-dlog-palomar` / Paper 2) | **Provable Stage 2/3 upgrade (now formalized in `BlindRecoveryV2`):** Boolean zero-union indicator $B_r$ has full quadratic cut rank $(r-1)^2$, but 5-point pigeonhole cuts probing from $O(r^3)$ to **$O(r)$** (19,821× measured speedup at $r=251$), quartic $p_2(Z)$ halves CRT bit-length to $O(\ell^2)$ (35 vs 660 monomials, max $|c_\alpha|/\ell^2 = 3.918$), and $D^3(p_2)$ recovers $x$ in **$O(1)$** (276/276 instances, 0 failures for $5 \le \ell \le 43$). | [`assault2_zhang_4d.py`](experiments/assault2_zhang_4d.py) |
| Assault 3 | Weakening operators on low-Hamming-weight ECDLP, CM curves ($\mu_4, \mu_6$), & biased-nonce ECDSA / HNP | **Hard wall:** non-homomorphic weakening predicates ($\mathrm{lsb}(x), x<p/2, \mathrm{Leg}(x), \mathrm{lsb}(x^3), \mathrm{lsb}(x^2), y<p/2$) saturate at 75–100% of maximum cut rank (except the known 2-isogeny Legendre homomorphism on $y^2=x^3-x$), and single-sample HNP saturates at 53–88% of $2^{\text{bits}/2}$. | [`assault3_weakening_ecc.py`](experiments/assault3_weakening_ecc.py) |
| **Exp #2 (Analytic Prony)** | Complex-valued `complexBlindProbe` along stepped zero-wrap 1D lines ($r = 1009, 10^5+3, 10^7+19$) | **$O(1)$ probes in the complex-value oracle model:** evaluating `complexBlindProbe` at 33 stepped integer points per coordinate ($4 \times 33 = \mathbf{132}$ total probes, independent of $r$) recovers all 4 columns' exact signed integer frequency spectra (`max_err` $\le 3.95\times 10^{-7}$) plus exact pairwise unit-step slices (`err` $\le 6.06\times 10^{-10}$) even at $r = 10{,}000{,}019$ (vs. $10^{21}$ brute force). *(See caveats below.)* | [`exp2_analytic_prony_probe.py`](experiments/exp2_analytic_prony_probe.py) |
| **Exp #3 (Unified CM 2D)** | Paper 2 `CMCollapse` 2×2 Hermitian blind recovery across $D = -4, -3\text{ (secp256k1)}, -7, -163$ | **100% exact blind recovery (matching `CM2DRecovery.lean`):** 1-line scan ($r+1$ probes per split prime, zero matching step) + adversarial random swap & rescaling + 3-scalar sign-free CRT + $O(1)$ closed-form secret extraction succeeds across all 4 orders in 50–146 total probes. | [`exp3_cm_2d_blind_recovery.py`](experiments/exp3_cm_2d_blind_recovery.py) |

### Exact boundaries & caveats

- **Stage 1 $L_\ell[1/2, 2]$ wall unchanged:** Both `BlindRecoveryV2` (4D & CM 2D) and the 132-probe analytic Prony recovery strictly improve the Stage 2/3 CRT & blind-probing overhead (from $\tilde{O}(\log^4 \ell)$ to $\tilde{O}(\log^2 \ell)$ zero-bit probes, or $O(1)$ complex probes per prime); none of them alters the Stage 1 per-probe theta-summation complexity $L_\ell[1/2, 2]$.
- **Analytic Prony (`exp2_analytic_prony_probe.py`) caveats:**
  1. **Oracle model:** Requires the complex-valued `complexBlindProbe` with consistent global scale; a 0/1 zero-indicator bit oracle still requires $\Omega(r)$ probes along a line.
  2. **Zero wrap-around mandatory:** Because $\theta_1(\ell\tau, z+1) = -\theta_1(\ell\tau, z)$ is antiperiodic, crossing $r$ flips signs and breaks Prony (explicitly verified in Part C); lines must satisfy $0 \le p_0[j] + 32\,v[j] < r$.
  3. **Numerical conditioning:** Standard IEEE `float64` (53-bit) cleanly resolves $\le 10$ well-spaced poles (all 4 stepped coordinate slices + sparse pairwise slices); resolving dense 13–16 pole generic slices requires $O(d \log(1/\Delta\omega))$ working precision.

## Future roadmap

1. **Packaging `BlindRecoveryV2`:** Optionally publish `BlindRecoveryV2` as a standalone Palomar / Prove2.me entry or integrate it into a `v2` update of Paper 2 (`hexagon:2612.05203`).
2. **Congruent-number formalization extensions (Paper 3):**
   - Complete the converse of `Algebraic.lean` and the torsion classification $E_n(\mathbb{Q})_{\mathrm{tors}} \cong \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ to obtain an exact equivalence `IsCongruentNumber n ↔ 0 < finrank ℤ E_n(ℚ)`.
   - Link `CongruentNumbers` directly to an unconditional external BSD proof module (e.g., `openai/math`) once available, and explore Tunnell's criterion for the remaining residue classes $n \equiv 1, 2, 3 \pmod 8$.
3. **Genus-2 RM executable prototype:** Wire an end-to-end numerical prototype and blind recovery for the genus-2 real-multiplication $L_\ell[1/2, 2]$ pipeline from Paper 2.
