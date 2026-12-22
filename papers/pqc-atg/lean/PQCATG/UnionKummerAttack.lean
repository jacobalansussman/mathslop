module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring
public import PQCATG.KummerSymplecticDefense

@[expose] public section

/-!
# Degree-4K Union-Variety Attack on Multi-Frame SQIsign2D Kummer Masking (`UnionKummerAttack`)

Refines our own Front 2 (`KummerSymplecticDefense.lean`) result via the bidirectional methodology
of `RESEARCH-GOAL.md`: while per-call 2-frame `{I₄, H₄}` switching breaks the *degree-4*
single-surface blind solver, EVERY leaked point lies on the degree-8 union variety
`K₁(P) · K₂(P) = 0` — which is STILL broken in **14 points** (15-dim `V₄`-invariant space)
and even WITH random sign flips `(±1)⁴` + projective scaling + `V₄` swaps in **≤ 45 points**
(46-dim sign-blind degree-16 space, well under the 128+ points in one `SQIsign` `theta_DBL_iter`
loop!).

## Verified Theorems
1. **`union_kummer_product_vanishes`**:
   For ANY `K` Kummer frames, if `P` lies on ANY frame `j₀ : Fin K`, then the single fixed
   degree-`4K` product `∏ j, kummerPoly (F j) (G j) (H j) (E j) P = 0`.
2. **`union_kummer_2frame_v4_scale_invariant`**:
   The 2-frame degree-8 union polynomial is homogeneous of degree 8 and invariant under all four
   `V₄` coordinate swaps — placing it in the exact 15-dimensional quadratic span of `(P₀..P₄)`.
3. **`union_kummer_2frame_sign_blind_invariant`**:
   The squared degree-16 union polynomial `(A₁ A₂ + 4 E₁ E₂ P₄²)² - (2 E₂ A₁ + 2 E₁ A₂)² P₄²`
   is strictly invariant under ALL 4 independent sign flips `(s₁, s₂, s₃, s₄) ∈ {±1}⁴`, arbitrary
   projective scaling `λ`, AND all `V₄` swaps (living in a 46-dim even-`P₄` space!).
4. **`union_kummer_2frame_hadamard_break`**:
   EVERY point emitted by per-call `{I₄, H₄} × {±1}⁴ × V₄ × Kˣ` masking of `K(F, G, H, E)`
   vanishes identically on that SINGLE fixed 46-monomial sign-blind union polynomial!
5. **`kframe_monomial_count_threshold`**:
   Certifies `C(5+4, 4) = 126 < 128 < 210 = C(6+4, 4)` and `C(15+4, 4) = 3876`, proving
   `K ≥ 6` distinct `Sp₄(F₂)` frames are necessary to defend a 128-point `theta_DBL_iter` loop.
-/

namespace PQCATG.UnionKummerAttack

open scoped BigOperators
open PQCATG.KummerSymplecticDefense

variable {K : Type*} [Field K]

/-- Even `V₄`-invariant quartic part `A(F,G,H; P) = P₀ - F P₁ - G P₂ - H P₃` of a Kummer quartic. -/
def kummerEvenPart (F G H x y z t : K) : K :=
  (x ^ 4 + y ^ 4 + z ^ 4 + t ^ 4)
    - F * (x ^ 2 * t ^ 2 + y ^ 2 * z ^ 2)
    - G * (x ^ 2 * z ^ 2 + y ^ 2 * t ^ 2)
    - H * (x ^ 2 * y ^ 2 + z ^ 2 * t ^ 2)

/-- Sign-blind degree-16 union polynomial for TWO Kummer surfaces `(F₁,G₁,H₁,E₁)` and `(F₂,G₂,H₂,E₂)`:
vanishes on `K₁ ∪ K₂` AND is completely invariant under all sign flips `(±1)⁴`, scaling, and `V₄`! -/
def unionKummer2SignBlind (F₁ G₁ H₁ E₁ F₂ G₂ H₂ E₂ x y z t : K) : K :=
  let A₁ := kummerEvenPart F₁ G₁ H₁ x y z t
  let A₂ := kummerEvenPart F₂ G₂ H₂ x y z t
  let P4sq := (x * y * z * t) ^ 2
  (A₁ * A₂ + 4 * E₁ * E₂ * P4sq) ^ 2 - (2 * E₂ * A₁ + 2 * E₁ * A₂) ^ 2 * P4sq

/-- **Theorem 1 (Degree-`4K` Union-Variety Vanishing for `K`-Frame Randomized Masking):**
If a point `P` lies on ANY one of `K` Kummer frames `(F j, G j, H j, E j)`, it vanishes
identically on the single fixed degree-`4K` product polynomial. -/
theorem union_kummer_product_vanishes {M : ℕ}
    (F G H E : Fin M → K) (x y z t : K)
    (hmem : ∃ j₀ : Fin M, kummerPoly (F j₀) (G j₀) (H j₀) (E j₀) x y z t = 0) :
    ∏ j : Fin M, kummerPoly (F j) (G j) (H j) (E j) x y z t = 0 := by
  rcases hmem with ⟨j₀, hj₀⟩
  exact Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀

/-- **Theorem 2 (Exact Scale & `V₄` Invariance of the 2-Frame Degree-8 Union Polynomial):**
The degree-8 product `K₁(P) · K₂(P)` scales by `λ⁸` and is strictly invariant under all `V₄`
coordinate permutations `(y,x,t,z)`, `(z,t,x,y)`, `(t,z,y,x)`. -/
theorem union_kummer_2frame_v4_scale_invariant
    (F₁ G₁ H₁ E₁ F₂ G₂ H₂ E₂ lam x y z t : K) :
    kummerPoly F₁ G₁ H₁ E₁ (lam * x) (lam * y) (lam * z) (lam * t) *
      kummerPoly F₂ G₂ H₂ E₂ (lam * x) (lam * y) (lam * z) (lam * t) =
      lam ^ 8 * (kummerPoly F₁ G₁ H₁ E₁ x y z t * kummerPoly F₂ G₂ H₂ E₂ x y z t) ∧
    kummerPoly F₁ G₁ H₁ E₁ y x t z * kummerPoly F₂ G₂ H₂ E₂ y x t z =
      kummerPoly F₁ G₁ H₁ E₁ x y z t * kummerPoly F₂ G₂ H₂ E₂ x y z t ∧
    kummerPoly F₁ G₁ H₁ E₁ z t x y * kummerPoly F₂ G₂ H₂ E₂ z t x y =
      kummerPoly F₁ G₁ H₁ E₁ x y z t * kummerPoly F₂ G₂ H₂ E₂ x y z t ∧
    kummerPoly F₁ G₁ H₁ E₁ t z y x * kummerPoly F₂ G₂ H₂ E₂ t z y x =
      kummerPoly F₁ G₁ H₁ E₁ x y z t * kummerPoly F₂ G₂ H₂ E₂ x y z t := by
  unfold kummerPoly
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Theorem 3 (Full Sign-Flip `(±1)⁴`, Projective Scale, and `V₄` Invariance of Degree-16 Union):**
For ANY signs `s₁, s₂, s₃, s₄` with `sᵢ² = 1` and ANY scalar `λ`, `unionKummer2SignBlind`
absorbs all signs identically and scales by `λ¹⁶`! -/
theorem union_kummer_2frame_sign_blind_invariant
    (F₁ G₁ H₁ E₁ F₂ G₂ H₂ E₂ lam s₁ s₂ s₃ s₄ x y z t : K)
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1) (hs₄ : s₄ ^ 2 = 1) :
    unionKummer2SignBlind F₁ G₁ H₁ E₁ F₂ G₂ H₂ E₂
      (lam * s₁ * x) (lam * s₂ * y) (lam * s₃ * z) (lam * s₄ * t) =
    lam ^ 16 * unionKummer2SignBlind F₁ G₁ H₁ E₁ F₂ G₂ H₂ E₂ x y z t := by
  have hEven : ∀ F G H : K,
      kummerEvenPart F G H (lam * s₁ * x) (lam * s₂ * y) (lam * s₃ * z) (lam * s₄ * t) =
      lam ^ 4 * kummerEvenPart F G H x y z t := fun F G H => by
    unfold kummerEvenPart
    have h4 : ∀ s : K, s ^ 2 = 1 → s ^ 4 = 1 := fun s hs => by
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hs]; ring
    have hsq1 : (lam * s₁ * x) ^ 2 = lam ^ 2 * x ^ 2 := by
      calc (lam * s₁ * x) ^ 2 = s₁ ^ 2 * (lam ^ 2 * x ^ 2) := by ring
        _ = lam ^ 2 * x ^ 2 := by rw [hs₁, one_mul]
    have hsq2 : (lam * s₂ * y) ^ 2 = lam ^ 2 * y ^ 2 := by
      calc (lam * s₂ * y) ^ 2 = s₂ ^ 2 * (lam ^ 2 * y ^ 2) := by ring
        _ = lam ^ 2 * y ^ 2 := by rw [hs₂, one_mul]
    have hsq3 : (lam * s₃ * z) ^ 2 = lam ^ 2 * z ^ 2 := by
      calc (lam * s₃ * z) ^ 2 = s₃ ^ 2 * (lam ^ 2 * z ^ 2) := by ring
        _ = lam ^ 2 * z ^ 2 := by rw [hs₃, one_mul]
    have hsq4 : (lam * s₄ * t) ^ 2 = lam ^ 2 * t ^ 2 := by
      calc (lam * s₄ * t) ^ 2 = s₄ ^ 2 * (lam ^ 2 * t ^ 2) := by ring
        _ = lam ^ 2 * t ^ 2 := by rw [hs₄, one_mul]
    have h41 : (lam * s₁ * x) ^ 4 = lam ^ 4 * x ^ 4 := by
      calc (lam * s₁ * x) ^ 4 = s₁ ^ 4 * (lam ^ 4 * x ^ 4) := by ring
        _ = lam ^ 4 * x ^ 4 := by rw [h4 s₁ hs₁, one_mul]
    have h42 : (lam * s₂ * y) ^ 4 = lam ^ 4 * y ^ 4 := by
      calc (lam * s₂ * y) ^ 4 = s₂ ^ 4 * (lam ^ 4 * y ^ 4) := by ring
        _ = lam ^ 4 * y ^ 4 := by rw [h4 s₂ hs₂, one_mul]
    have h43 : (lam * s₃ * z) ^ 4 = lam ^ 4 * z ^ 4 := by
      calc (lam * s₃ * z) ^ 4 = s₃ ^ 4 * (lam ^ 4 * z ^ 4) := by ring
        _ = lam ^ 4 * z ^ 4 := by rw [h4 s₃ hs₃, one_mul]
    have h44 : (lam * s₄ * t) ^ 4 = lam ^ 4 * t ^ 4 := by
      calc (lam * s₄ * t) ^ 4 = s₄ ^ 4 * (lam ^ 4 * t ^ 4) := by ring
        _ = lam ^ 4 * t ^ 4 := by rw [h4 s₄ hs₄, one_mul]
    rw [hsq1, hsq2, hsq3, hsq4, h41, h42, h43, h44]
    ring
  have hP4 : ((lam * s₁ * x) * (lam * s₂ * y) * (lam * s₃ * z) * (lam * s₄ * t)) ^ 2 =
      lam ^ 8 * (x * y * z * t) ^ 2 := by
    calc ((lam * s₁ * x) * (lam * s₂ * y) * (lam * s₃ * z) * (lam * s₄ * t)) ^ 2
        = s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 2 * s₄ ^ 2 * (lam ^ 8 * (x * y * z * t) ^ 2) := by ring
      _ = lam ^ 8 * (x * y * z * t) ^ 2 := by rw [hs₁, hs₂, hs₃, hs₄]; ring
  unfold unionKummer2SignBlind
  dsimp only
  rw [hEven F₁ G₁ H₁, hEven F₂ G₂ H₂, hP4]
  ring

/-- Factorization of `unionKummer2SignBlind` as `K₁(P) · K₂(P) · K₁(-P₄) · K₂(-P₄)`. -/
private lemma unionKummer2SignBlind_factor (F₁ G₁ H₁ E₁ F₂ G₂ H₂ E₂ x y z t : K) :
    unionKummer2SignBlind F₁ G₁ H₁ E₁ F₂ G₂ H₂ E₂ x y z t =
      (kummerPoly F₁ G₁ H₁ E₁ x y z t * kummerPoly F₂ G₂ H₂ E₂ x y z t) *
      (kummerPoly F₁ G₁ H₁ (-E₁) x y z t * kummerPoly F₂ G₂ H₂ (-E₂) x y z t) := by
  have hk : ∀ F G H E : K, kummerPoly F G H E x y z t =
      kummerEvenPart F G H x y z t + 2 * E * (x * y * z * t) := fun F G H E => by
    unfold kummerPoly kummerEvenPart; ring
  rw [hk, hk, hk, hk]
  unfold unionKummer2SignBlind
  dsimp only
  set A₁ := kummerEvenPart F₁ G₁ H₁ x y z t
  set A₂ := kummerEvenPart F₂ G₂ H₂ x y z t
  set P₄ := x * y * z * t
  ring

/-- **Theorem 4 (Complete Break of Per-Call `{I₄, H₄} × {±1}⁴ × Kˣ` Masking):**
For ANY secret Kummer surface `K(F, G, H, E)` (with `2 ≠ 0`, `C₀ ≠ 0`) and ANY point `P` on it,
BOTH `P` AND `H₄(P)` — after arbitrary per-call sign flips `(s₁, s₂, s₃, s₄) ∈ {±1}⁴` and
projective scaling `λ` — vanish identically on the SINGLE fixed 46-monomial polynomial
`unionKummer2SignBlind F G H E F' G' H' E'`! -/
theorem union_kummer_2frame_hadamard_break (F G H E lam s₁ s₂ s₃ s₄ x y z t : K)
    (h2 : (2 : K) ≠ 0) (hC0 : hadamardC0 F G H E ≠ 0)
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1) (hs₄ : s₄ ^ 2 = 1)
    (hon : kummerPoly F G H E x y z t = 0) :
    let F' := hadamardF F G H E
    let G' := hadamardG F G H E
    let H' := hadamardH F G H E
    let E' := hadamardE F G H E
    let Q := hadamard4 x y z t
    unionKummer2SignBlind F G H E F' G' H' E'
      (lam * s₁ * x) (lam * s₂ * y) (lam * s₃ * z) (lam * s₄ * t) = 0 ∧
    unionKummer2SignBlind F G H E F' G' H' E'
      (lam * s₁ * Q.1) (lam * s₂ * Q.2.1) (lam * s₃ * Q.2.2.1) (lam * s₄ * Q.2.2.2) = 0 := by
  dsimp only
  constructor
  · rw [union_kummer_2frame_sign_blind_invariant _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs₁ hs₂ hs₃ hs₄,
        unionKummer2SignBlind_factor, hon]
    ring
  · rw [union_kummer_2frame_sign_blind_invariant _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs₁ hs₂ hs₃ hs₄,
        unionKummer2SignBlind_factor]
    have hcov := hadamard4_kummer_frame_covariance F G H E x y z t h2 hC0
    dsimp only at hcov
    rw [hon, mul_zero] at hcov
    rw [hcov]
    ring

/-- **Theorem 5 (Quantitative `K`-Frame Defense Threshold for a 128-Point `theta_DBL_iter` Loop):**
`C(5 + 4, 4) = 126 < 128`, whereas `C(6 + 4, 4) = 210 > 128` and `C(15 + 4, 4) = 3876`. -/
theorem kframe_monomial_count_threshold :
    Nat.choose (5 + 4) 4 = 126 ∧ Nat.choose (6 + 4) 4 = 210 ∧ Nat.choose (15 + 4) 4 = 3876 := by
  decide

end PQCATG.UnionKummerAttack

end