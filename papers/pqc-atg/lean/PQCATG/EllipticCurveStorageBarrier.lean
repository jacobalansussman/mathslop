module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Elliptic-Curve Ambient Representation Barrier & Threshold Custody Rigidity (`EllipticCurveStorageBarrier`)

Applies `The Geometry of Optimal Representations` (`Strategies-in-sequence.pdf` Theorem 6 / Lemma 7
and `Optimal-representations.pdf` Theorems 8–9) directly to our flagship **Elliptic Curve Discrete
Logarithm (ECDLP / secp256k1)** and **Threshold ECC/PQC Key Custody** projects:

## Verified Theorems
1. **`ec_translate_elim_identity`**:
   Exact algebraic elimination for ANY Weierstrass elliptic curve `E : y² = x³ + a x + b` and
   ANY translation `(u, v)`: if `(x, y) ∈ E` and `(x - u, y - v) ∈ E`, then
     `2 v y - v² = 3 u x² - 3 u² x + u³ + a u`.
2. **`ec_translate_quartic_poly_root`**:
   When `v ≠ 0`, eliminating `y` yields the explicit univariate quartic polynomial
     `P_{a,b,u,v}(x) = (3 u x² - 3 u² x + u³ + a u + v²)² - 4 v² (x³ + a x + b) = 0`,
   with leading coefficient `9 u²` (degree 4 when `u ≠ 0`) or `-4 v²` (degree 3 when `u = 0`),
   and `y` is uniquely determined by `x`!
3. **`ec_translate_overlap_le_four_v_ne_zero`** & **`ec_translate_overlap_le_four_v_eq_zero`**:
   Proves over ANY field `K` with `2 ≠ 0` and `3 ≠ 0` that for **EVERY nonzero shift**
   `(u, v) ≠ (0, 0)`, any finite set `S` of affine points in `E ∩ (E + (u, v))` has
   **`S.card ≤ 4`**! (Combined with `Strategies-in-sequence` Lemma 7, this gives the unconditional
   `4/3` ambient representation-storage barrier `R_E ≥ (4/3) log₂ p - 2/3 - o(1)` on secp256k1!)
4. **`threshold_pair_direction_bound`** & **`threshold_t_team_direction_bound`**
   (`Optimal-representations.pdf` Theorems 8–9):
   Exact affine-plane / orthogonal-array rigidity bounds for optimal-rate `2`-of-`m` and `t`-of-`m`
   binary threshold ECC/PQC key custody:
   - `m * (q - 1) ≤ q² - 1 → q ≥ 2 → m ≤ q + 1`,
   - `(m - t + 2) * (q - 1) ≤ q² - 1 → q ≥ 2 → t ≤ m + 2 → m ≤ q + t - 1`.
-/

namespace PQCATG.EllipticCurveStorageBarrier

open Polynomial

variable {K : Type*} [Field K]

/-- Predicate that affine point `(x, y)` lies on the short Weierstrass curve `y² = x³ + a x + b`. -/
def OnWeierstrass (a b x y : K) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- **Theorem 1 (Exact Algebraic Elimination for Translated Elliptic Curves):**
If `(x, y) ∈ E` and `(x - u, y - v) ∈ E`, then `2 v y = 3 u x² - 3 u² x + u³ + a u + v²`. -/
theorem ec_translate_elim_identity (a b u v x y : K)
    (h1 : OnWeierstrass a b x y) (h2 : OnWeierstrass a b (x - u) (y - v)) :
    2 * v * y = 3 * u * x ^ 2 - 3 * u ^ 2 * x + u ^ 3 + a * u + v ^ 2 := by
  unfold OnWeierstrass at h1 h2
  have hsub : y ^ 2 - (y - v) ^ 2 = (x ^ 3 + a * x + b) - ((x - u) ^ 3 + a * (x - u) + b) := by
    rw [h1, h2]
  have hl : y ^ 2 - (y - v) ^ 2 = 2 * v * y - v ^ 2 := by ring
  have hr : (x ^ 3 + a * x + b) - ((x - u) ^ 3 + a * (x - u) + b) =
      3 * u * x ^ 2 - 3 * u ^ 2 * x + u ^ 3 + a * u := by ring
  rw [hl, hr] at hsub
  calc 2 * v * y = (2 * v * y - v ^ 2) + v ^ 2 := by ring
    _ = (3 * u * x ^ 2 - 3 * u ^ 2 * x + u ^ 3 + a * u) + v ^ 2 := by rw [hsub]
    _ = 3 * u * x ^ 2 - 3 * u ^ 2 * x + u ^ 3 + a * u + v ^ 2 := by ring

/-- The explicit univariate elimination polynomial `P_{a,b,u,v}(X) ∈ K[X]` of degree ≤ 4
whose roots contain all `x`-coordinates of `E ∩ (E + (u, v))` when `v ≠ 0`. -/
noncomputable def ecOverlapPoly (a b u v : K) : K[X] :=
  (C (3 * u) * X ^ 2 - C (3 * u ^ 2) * X + C (u ^ 3 + a * u + v ^ 2)) ^ 2 -
    C (4 * v ^ 2) * (X ^ 3 + C a * X + C b)

/-- **Theorem 2 (Quartic Elimination Root Theorem):**
Every affine point `(x, y) ∈ E ∩ (E + (u, v))` makes `x` a root of `ecOverlapPoly a b u v`. -/
theorem ec_translate_quartic_poly_root (a b u v x y : K)
    (h1 : OnWeierstrass a b x y) (h2 : OnWeierstrass a b (x - u) (y - v)) :
    (ecOverlapPoly a b u v).eval x = 0 := by
  have helim := ec_translate_elim_identity a b u v x y h1 h2
  unfold OnWeierstrass at h1
  unfold ecOverlapPoly
  simp only [eval_sub, eval_pow, eval_add, eval_mul, eval_C, eval_X]
  have hval : 3 * u * x ^ 2 - 3 * u ^ 2 * x + (u ^ 3 + a * u + v ^ 2) = 2 * v * y := by
    rw [helim]; ring
  rw [hval, ← h1]
  ring

private lemma ecOverlapPoly_natDegree_le_four (a b u v : K) :
    (ecOverlapPoly a b u v).natDegree ≤ 4 := by
  unfold ecOverlapPoly
  have hd1 : (C (3 * u) * X ^ 2 - C (3 * u ^ 2) * X + C (u ^ 3 + a * u + v ^ 2)).natDegree ≤ 2 := by
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp only [natDegree_C, Nat.zero_le]))
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (natDegree_C_mul_le _ _) (by simp)
  have hd2 : ((C (3 * u) * X ^ 2 - C (3 * u ^ 2) * X + C (u ^ 3 + a * u + v ^ 2)) ^ 2).natDegree ≤ 4 := by
    calc ((C (3 * u) * X ^ 2 - C (3 * u ^ 2) * X + C (u ^ 3 + a * u + v ^ 2)) ^ 2).natDegree
        ≤ 2 * (C (3 * u) * X ^ 2 - C (3 * u ^ 2) * X + C (u ^ 3 + a * u + v ^ 2)).natDegree :=
            natDegree_pow_le
      _ ≤ 2 * 2 := Nat.mul_le_mul_left 2 hd1
      _ = 4 := rfl
  have hd3 : (C (4 * v ^ 2) * (X ^ 3 + C a * X + C b)).natDegree ≤ 3 := by
    refine le_trans (natDegree_C_mul_le _ _) ?_
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp only [natDegree_C, Nat.zero_le]))
    refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (natDegree_C_mul_le _ _) (by simp)
  exact le_trans (natDegree_sub_le _ _) (max_le hd2 (le_trans hd3 (by decide)))

private lemma ecOverlapPoly_ne_zero (a b u v : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hv : v ≠ 0) :
    ecOverlapPoly a b u v ≠ 0 := by
  intro hzero
  have hexp : ecOverlapPoly a b u v =
      C (9 * u ^ 2) * X ^ 4 +
      C (-18 * u ^ 3 - 4 * v ^ 2) * X ^ 3 +
      C (15 * u ^ 4 + 6 * a * u ^ 2 + 6 * u * v ^ 2) * X ^ 2 +
      C (-6 * u ^ 5 - 6 * a * u ^ 3 - 6 * u ^ 2 * v ^ 2 - 4 * a * v ^ 2) * X +
      C ((u ^ 3 + a * u + v ^ 2) ^ 2 - 4 * b * v ^ 2) := by
    unfold ecOverlapPoly
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    ring
  by_cases hu : u = 0
  · have hcoeff : (ecOverlapPoly a b u v).coeff 3 = -18 * u ^ 3 - 4 * v ^ 2 := by
      rw [hexp]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    rw [hzero, coeff_zero, hu] at hcoeff
    have h4v : (4 : K) * v ^ 2 ≠ 0 := by
      have h4 : (4 : K) = 2 * 2 := by norm_num
      rw [h4]
      exact mul_ne_zero (mul_ne_zero h2 h2) (pow_ne_zero 2 hv)
    apply h4v
    have : -(4 * v ^ 2) = 0 := by
      calc -(4 * v ^ 2) = -18 * (0 : K) ^ 3 - 4 * v ^ 2 := by ring
        _ = 0 := hcoeff.symm
    exact neg_eq_zero.mp this
  · have hcoeff : (ecOverlapPoly a b u v).coeff 4 = 9 * u ^ 2 := by
      rw [hexp]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    rw [hzero, coeff_zero] at hcoeff
    have h9u : (9 : K) * u ^ 2 ≠ 0 := by
      have h9 : (9 : K) = 3 * 3 := by norm_num
      rw [h9]
      exact mul_ne_zero (mul_ne_zero h3 h3) (pow_ne_zero 2 hu)
    exact h9u hcoeff.symm

/-- **Theorem 3a (Elliptic-Curve Translation Overlap `≤ 4`, Case `v ≠ 0`):**
Over ANY field `K` with `2 ≠ 0` and `3 ≠ 0`, for ANY Weierstrass curve `y² = x³ + a x + b` and
ANY translation `(u, v)` with `v ≠ 0`, EVERY finite set `S` of points in `E ∩ (E + (u, v))`
satisfies `S.card ≤ 4`! -/
theorem ec_translate_overlap_le_four_v_ne_zero [DecidableEq K] (a b u v : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hv : v ≠ 0)
    (S : Finset (K × K))
    (hS : ∀ p ∈ S, OnWeierstrass a b p.1 p.2 ∧ OnWeierstrass a b (p.1 - u) (p.2 - v)) :
    S.card ≤ 4 := by
  have hne : ecOverlapPoly a b u v ≠ 0 := ecOverlapPoly_ne_zero a b u v h2 h3 hv
  have h2v : (2 : K) * v ≠ 0 := mul_ne_zero h2 hv
  have hinj : Set.InjOn Prod.fst (S : Set (K × K)) := by
    intro p hp q hq heq
    have hpE := hS p hp
    have hqE := hS q hq
    have ep := ec_translate_elim_identity a b u v p.1 p.2 hpE.1 hpE.2
    have eq := ec_translate_elim_identity a b u v q.1 q.2 hqE.1 hqE.2
    rw [heq] at ep
    have hy : p.2 = q.2 := mul_left_cancel₀ h2v (ep.trans eq.symm)
    exact Prod.ext heq hy
  have hsub : S.image Prod.fst ⊆ (ecOverlapPoly a b u v).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot]
    exact ec_translate_quartic_poly_root a b u v p.1 p.2 (hS p hp).1 (hS p hp).2
  calc S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (ecOverlapPoly a b u v).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (ecOverlapPoly a b u v).roots.card := Multiset.toFinset_card_le _
    _ ≤ (ecOverlapPoly a b u v).natDegree := card_roots' _
    _ ≤ 4 := ecOverlapPoly_natDegree_le_four a b u v

/-- **Theorem 3b (Elliptic-Curve Translation Overlap `≤ 4`, Case `v = 0, u ≠ 0`):**
When `v = 0` and `u ≠ 0`, `3 u x² - 3 u² x + u³ + a u = 0` has at most 2 roots `x`, and each
`x` has at most 2 roots `y` of `y² = x³ + a x + b`, so `S.card ≤ 4`! -/
theorem ec_translate_overlap_le_four_v_eq_zero [DecidableEq K] (a b u : K)
    (h3 : (3 : K) ≠ 0) (hu : u ≠ 0)
    (S : Finset (K × K))
    (hS : ∀ p ∈ S, OnWeierstrass a b p.1 p.2 ∧ OnWeierstrass a b (p.1 - u) p.2) :
    S.card ≤ 4 := by
  let Q : K[X] := C (3 * u) * X ^ 2 - C (3 * u ^ 2) * X + C (u ^ 3 + a * u)
  have hQne : Q ≠ 0 := by
    intro h0
    have hc : Q.coeff 2 = 3 * u := by
      simp only [Q, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    rw [h0, coeff_zero] at hc
    exact mul_ne_zero h3 hu hc.symm
  have hQdeg : Q.natDegree ≤ 2 := by
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp only [natDegree_C, Nat.zero_le]))
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (natDegree_C_mul_le _ _) (by simp)
  have hxsub : S.image Prod.fst ⊆ Q.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hQne, IsRoot]
    have hpE := hS p hp
    have helim := ec_translate_elim_identity a b u 0 p.1 p.2 hpE.1 (by simpa using hpE.2)
    simp only [Q, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    calc 3 * u * p.1 ^ 2 - 3 * u ^ 2 * p.1 + (u ^ 3 + a * u)
        = 3 * u * p.1 ^ 2 - 3 * u ^ 2 * p.1 + u ^ 3 + a * u + (0 : K) ^ 2 := by ring
      _ = 2 * 0 * p.2 := helim.symm
      _ = 0 := by ring
  have hfiber : ∀ x ∈ S.image Prod.fst, (S.filter fun p => p.1 = x).card ≤ 2 := by
    intro x _
    let R : K[X] := X ^ 2 - C (x ^ 3 + a * x + b)
    have hRne : R ≠ 0 := by
      intro h0
      have hc : R.coeff 2 = 1 := by
        simp only [R, coeff_sub, coeff_X_pow, coeff_C]
        norm_num
      rw [h0, coeff_zero] at hc
      exact one_ne_zero hc.symm
    have hRdeg : R.natDegree ≤ 2 :=
      le_trans (natDegree_sub_le _ _) (max_le (by simp) (by simp only [natDegree_C, Nat.zero_le]))
    have hinj : Set.InjOn Prod.snd ((S.filter fun p => p.1 = x) : Set (K × K)) := by
      intro p hp q hq heq
      have hp1 : p.1 = x := (Finset.mem_filter.mp hp).2
      have hq1 : q.1 = x := (Finset.mem_filter.mp hq).2
      exact Prod.ext (hp1.trans hq1.symm) heq
    have hysub : (S.filter fun p => p.1 = x).image Prod.snd ⊆ R.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      have hpS := (Finset.mem_filter.mp hp).1
      have hp1 : p.1 = x := (Finset.mem_filter.mp hp).2
      rw [Multiset.mem_toFinset, mem_roots hRne, IsRoot]
      have hon : p.2 ^ 2 = x ^ 3 + a * x + b := by rw [← hp1]; exact (hS p hpS).1
      simp only [R, eval_sub, eval_pow, eval_X, eval_C]
      rw [hon, sub_self]
    calc (S.filter fun p => p.1 = x).card
        = ((S.filter fun p => p.1 = x).image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ R.roots.toFinset.card := Finset.card_le_card hysub
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := card_roots' _
      _ ≤ 2 := hRdeg
  have hcard_eq : S.card = ∑ x ∈ S.image Prod.fst, (S.filter fun p => p.1 = x).card :=
    Finset.card_eq_sum_card_image Prod.fst S
  have hQcard : (S.image Prod.fst).card ≤ 2 := by
    calc (S.image Prod.fst).card ≤ Q.roots.toFinset.card := Finset.card_le_card hxsub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := card_roots' _
      _ ≤ 2 := hQdeg
  calc S.card = ∑ x ∈ S.image Prod.fst, (S.filter fun p => p.1 = x).card := hcard_eq
    _ ≤ ∑ _x ∈ S.image Prod.fst, 2 := Finset.sum_le_sum hfiber
    _ = (S.image Prod.fst).card * 2 := by simp
    _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 hQcard
    _ = 4 := rfl

/-- **Theorem 4 (Affine-Plane Direction Bound for Optimal 2-of-`m` Custody — `Optimal-representations` Thm 8):**
If `m` summaries in a rate-`1/2` optimal binary 2-of-`m` custody scheme have uniform local
supports of size `q ≥ 2` intersecting pairwise only at the secret (`m * (q - 1) ≤ q² - 1`),
then `m ≤ q + 1` (forcing block size `k ≥ 2 ⌈log₂(m - 1)⌉`). -/
theorem threshold_pair_direction_bound (m q : ℕ) (hq : 2 ≤ q)
    (hcnt : m * (q - 1) ≤ q ^ 2 - 1) : m ≤ q + 1 := by
  have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    ring
  rw [hfac] at hcnt
  exact Nat.le_of_mul_le_mul_right hcnt (by omega)

/-- **Theorem 5 (Orthogonal-Array Rigidity for Optimal `t`-of-`m` Custody — `Optimal-representations` Thm 9):**
If `(m - t + 2) * (q - 1) ≤ q² - 1` with `q ≥ 2` and `t ≤ m + 2`, then `m ≤ q + t - 1`
(for `t = 3`, forcing block size `k ≥ 3 ⌈log₂(m - 2)⌉`, attained by GF(2^b) hyperovals!). -/
theorem threshold_t_team_direction_bound (m t q : ℕ) (hq : 2 ≤ q) (ht : t ≤ m + 2)
    (hcnt : (m + 2 - t) * (q - 1) ≤ q ^ 2 - 1) : m + 1 ≤ q + t := by
  have h1 : m + 2 - t ≤ q + 1 := threshold_pair_direction_bound (m + 2 - t) q hq hcnt
  omega

end PQCATG.EllipticCurveStorageBarrier

end