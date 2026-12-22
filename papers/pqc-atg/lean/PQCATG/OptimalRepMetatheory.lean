module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Bridge 9: Domain-Independent Optimal Representations Metatheory

Formalizes the reusable bidirectional theorem schema extracted from
Bridges 7–8 (`PQCATG/UnionKummerAttack.lean`, `PQCATG/EllipticCurvePhaseDiagram.lean`):

1. **Union-of-Representations Degree-Blowup & Sharp Repair Threshold `K*(N, m)`:**
   Any `K`-frame randomized representation pool whose frames lie in an `m`-generator
   linear family is annihilated by a single degree-`K` union polynomial in `Sym^K(F^m)`
   of dimension `C(K + m - 1, m - 1)`. Instantiates cleanly to:
   - SQIsign2D Kummer (`m = 5, N = 128 => K* = 6`),
   - Short Weierstrass / Montgomery / Twisted Edwards `K`-curve ECC pools
     (`m = 3, N = 256 => K* = 22`),
   - Quadratic / UOV 3-generator pools (`m = 3, N = 64 => K* = 10`).

2. **Piecewise-Linear Bidirectional Resource-Repair Phase Transition:**
   For any conflict lower bound `L_floor(α) = max(c0, a - b*α - ε)` and matching
   upper construction `U(α) = max(c0, a - b*α)` (`b > 0, c0 < a, 0 ≤ ε`), proves:
   - Exact sharp critical repair threshold `α* = (a - c0) / b` where compatibility
     cost `Δ(α) = U(α) - c0` drops from strictly positive to identically `0`,
   - Universal bidirectional uncertainty `0 ≤ U(α) - L_floor(α) ≤ ε` everywhere,
     with exact zero gap `L_floor(α) = U(α)` for `α ≥ α*`.
-/

namespace PQCATG.OptimalRepMetatheory

open scoped BigOperators

/-- Symmetric-power monomial dimension `dim Sym^K(F^m) = C(K + m - 1, m - 1)`. -/
def symMonomialDim (K m : ℕ) : ℕ :=
  Nat.choose (K + m - 1) (m - 1)

/-- **Theorem 9.1 (Universal Union-of-Representations Annihilation):**
For any commutative ring `R`, any `K` linear frames `L_i(g) = ∑_j c_{i,j} g_j` over
an `m`-generator vector `g`, the degree-`K` union product `∏_i L_i(g)` vanishes
identically whenever *any* single frame `i₀` vanishes on `g`. -/
theorem union_variety_annihilates_all_frames
    {R : Type*} [CommRing R] {m K : ℕ}
    (c : Fin K → Fin m → R) (g : Fin m → R)
    (h : ∃ i₀ : Fin K, (∑ j : Fin m, c i₀ j * g j) = 0) :
    (∏ i : Fin K, (∑ j : Fin m, c i j * g j)) = 0 := by
  rcases h with ⟨i₀, hi₀⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀

/-- Step monotonicity: for `m ≥ 2`, adding one frame strictly increases `C(K + m - 1, m - 1)`. -/
private lemma symMonomialDim_lt_succ {K m : ℕ} (hm : 2 ≤ m) :
    symMonomialDim K m < symMonomialDim (K + 1) m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have h1 : K + (r + 2) - 1 = K + r + 1 := by omega
  have h2 : K + 1 + (r + 2) - 1 = (K + r + 1) + 1 := by omega
  have h3 : r + 2 - 1 = r + 1 := by omega
  simp only [symMonomialDim, h1, h2, h3, Nat.choose_succ_succ]
  have hpos : 0 < Nat.choose (K + r + 1) r := Nat.choose_pos (by omega)
  omega

/-- **Theorem 9.2 (Strict Monotonicity of Symmetric-Power Capacity):**
For every `m ≥ 2`, `K ↦ symMonomialDim K m = C(K + m - 1, m - 1)` is strictly
increasing in `K`, guaranteeing a unique sharp repair threshold `K*(N, m)`. -/
theorem sym_monomial_dim_strict_mono {m K₁ K₂ : ℕ} (hm : 2 ≤ m) (hlt : K₁ < K₂) :
    symMonomialDim K₁ m < symMonomialDim K₂ m := by
  induction hlt with
  | refl => exact symMonomialDim_lt_succ hm
  | @step k _ ih => exact lt_trans ih (symMonomialDim_lt_succ hm)

/-- **Theorem 9.3 (Universal Cryptographic Orbit Repair Thresholds):**
Simultaneously certifies the exact sharp threshold `K*(N, m)` across three distinct
cryptographic domains:
1. SQIsign2D Kummer (`m = 5, N = 128`): `K* = 6` (`126 ≤ 128 < 210`),
2. Weierstrass / Montgomery / Twisted Edwards ECC pools (`m = 3, N = 256`): `K* = 22` (`253 ≤ 256 < 276`),
3. Quadratic / UOV 3-generator pools (`m = 3, N = 64`): `K* = 10` (`55 ≤ 64 < 66`). -/
theorem universal_orbit_repair_thresholds :
    (symMonomialDim 5 5 ≤ 128 ∧ 128 < symMonomialDim 6 5) ∧
    (symMonomialDim 21 3 ≤ 256 ∧ 256 < symMonomialDim 22 3) ∧
    (symMonomialDim 9 3 ≤ 64 ∧ 64 < symMonomialDim 10 3) := by
  unfold symMonomialDim
  decide

/-- **Theorem 9.4 (Unified 3-Generator ECC Curve-Pool Union Annihilation):**
Covers Short Weierstrass `(g0, g1, g2) = (y² - x³, x, 1)`, Montgomery `(x³ + x, x², y²)`,
and Twisted Edwards `(y² - 1, x², x² y²)` simultaneously: any point from any of `K`
precomputed curves vanishes on the single degree-`K` homogeneous union polynomial
in `Sym^K(F³)` of dimension `C(K + 2, 2)`. -/
theorem curve_pool_3gen_union_vanishes
    {R : Type*} [CommRing R] {K : ℕ}
    (α β : Fin K → R) (g0 g1 g2 : R)
    (h : ∃ i₀ : Fin K, g0 - α i₀ * g1 - β i₀ * g2 = 0) :
    (∏ i : Fin K, (g0 - α i * g1 - β i * g2)) = 0 := by
  rcases h with ⟨i₀, hi₀⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀

/-- General piecewise-linear upper construction envelope `U(α) = max(c0, a - b * α)`. -/
noncomputable def upperEnvelope (c0 a b α : ℝ) : ℝ :=
  max c0 (a - b * α)

/-- General compatibility cost `Δ(α) = U(α) - c0` (global vs local optimum gap). -/
noncomputable def compatCost (c0 a b α : ℝ) : ℝ :=
  upperEnvelope c0 a b α - c0

/-- General top-down lower envelope with local floor `L_floor(α) = max(c0, a - b * α - ε)`. -/
noncomputable def lowerFloorEnvelope (c0 a b ε α : ℝ) : ℝ :=
  max c0 (a - b * α - ε)

/-- **Theorem 9.5 (General Bidirectional Critical Repair Phase Transition):**
For any `c0 < a` and `b > 0`, the critical budget `α* = (a - c0) / b` is the exact
sharp phase-transition point where compatibility cost `Δ(α) = max(c0, a - b*α) - c0`
switches from strictly positive linear decay (`(a - c0) - b*α > 0`) to identically `0`. -/
theorem bidirectional_critical_threshold
    {c0 a b α : ℝ} (hb : 0 < b) :
    (α < (a - c0) / b →
      compatCost c0 a b α = (a - c0) - b * α ∧ 0 < compatCost c0 a b α) ∧
    ((a - c0) / b ≤ α →
      compatCost c0 a b α = 0) := by
  constructor
  · intro hlt
    have hba : b * α < a - c0 := by
      have hmul := mul_lt_mul_of_pos_left hlt hb
      rwa [mul_div_cancel₀ _ (ne_of_gt hb)] at hmul
    have hmax : max c0 (a - b * α) = a - b * α := max_eq_right (by linarith)
    unfold compatCost upperEnvelope
    rw [hmax]
    constructor <;> linarith
  · intro hge
    have hba : a - c0 ≤ b * α := by
      have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hb)
      rwa [mul_div_cancel₀ _ (ne_of_gt hb)] at hmul
    have hmax : max c0 (a - b * α) = c0 := max_eq_left (by linarith)
    unfold compatCost upperEnvelope
    rw [hmax, sub_self]

/-- **Theorem 9.6 (Universal Bidirectional Sandwich & Exact Repaired Regime):**
For every `α`, `L_floor(α) ≤ U(α)` and `U(α) - L_floor(α) ≤ ε`, with exact collapse
`L_floor(α) = U(α)` throughout the repaired regime `α ≥ (a - c0) / b`.
Instantiating `(c0, a, b, ε) = (β, 2β, 2/3, 2/3)` immediately recovers Bridge 8's
elliptic-curve phase diagram (`α* = 3β/2`, `U - L ≤ 2/3`) for any start budget `β`. -/
theorem bidirectional_sandwich_uncertainty
    {c0 a b ε α : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) :
    lowerFloorEnvelope c0 a b ε α ≤ upperEnvelope c0 a b α ∧
    upperEnvelope c0 a b α - lowerFloorEnvelope c0 a b ε α ≤ ε ∧
    ((a - c0) / b ≤ α → lowerFloorEnvelope c0 a b ε α = upperEnvelope c0 a b α) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold lowerFloorEnvelope upperEnvelope
    exact max_le_max_left c0 (by linarith)
  · unfold lowerFloorEnvelope upperEnvelope
    rcases le_total c0 (a - b * α) with h1 | h1
    · rw [max_eq_right h1]
      have hle : a - b * α - ε ≤ max c0 (a - b * α - ε) := le_max_right _ _
      linarith
    · rw [max_eq_left h1]
      have hle : c0 ≤ max c0 (a - b * α - ε) := le_max_left _ _
      linarith
  · intro hge
    have hba : a - c0 ≤ b * α := by
      have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hb)
      rwa [mul_div_cancel₀ _ (ne_of_gt hb)] at hmul
    unfold lowerFloorEnvelope upperEnvelope
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]

end PQCATG.OptimalRepMetatheory

end
