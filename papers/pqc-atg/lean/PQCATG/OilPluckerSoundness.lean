module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PQCATG.ExteriorCartanSyzygies

@[expose] public section

/-!
# Oil-Subspace Plücker Soundness & Koszul Exterior-Square Syzygy (`OilPluckerSoundness`)

Defines the `r`-plane Plücker exterior vector `pluckerVec u ∈ Λ^r(K^n)` for any `r`-tuple
`u : Fin r → Fin n → K` inside a secret UOV/MAYO Oil subspace `O`, and proves:
  1. `plucker_wedge_zero_of_mem_span` (`x ∧ ω = 0` — Grassmannian Incidence),
  2. `plucker_interior_zero_of_ortho` (`ι_ℓ(ω) = 0` — Support-Minors Polar),
  3. `plucker_alt2_zero_of_isotropic` (`ι_{Ω_Q}(ω) = 0` — Lars Ran Char-2 Wedge Kernel `W_0`),
  4. `koszul_wedge_square_zero` (`x ∧ (x ∧ ω) = 0` — all `C(n, o+2)` incidence syzygies),
  5. `oil_plucker_vanishing_all_four` (all four equation families vanish simultaneously on `O`).
-/

namespace PQCATG.OilPluckerSoundness
open scoped BigOperators Matrix
open PQCATG.ExteriorOperators PQCATG.ExteriorCartanSyzygies
variable {K : Type*} [CommRing K] {n : ℕ}

/-- Linear evaluation map sending a covector `α : Fin n → K` to the row `(α · u_0, …, α · u_{r-1})`. -/
def evalRow {r : ℕ} (u : Fin r → Fin n → K) : (Fin n → K) →ₗ[K] (Fin r → K) where
  toFun α j := dotProduct α (u j)
  map_add' α β := by ext j; exact add_dotProduct α β (u j)
  map_smul' c α := by ext j; exact smul_dotProduct c α (u j)
/-- The Plücker `r`-vector `u_1 ∧ ... ∧ u_r ∈ Λ^r(K^n)` evaluated on `α : Fin r → V*` via `det_{i,j}(α_i · u_j)`. -/
def pluckerVec {r : ℕ} (u : Fin r → Fin n → K) : ExtVec K n r :=
  (Matrix.detRowAlternating (R := K) (n := Fin r)).compLinearMap (evalRow u)
@[simp] lemma pluckerVec_apply {r : ℕ} (u : Fin r → Fin n → K) (α : Fin r → Fin n → K) :
    pluckerVec u α = (Matrix.of fun i j => dotProduct (α i) (u j)).det := rfl
/-- **Soundness Part 1 (`Incidence`):** If `x = ∑ j, c_j • u_j ∈ span(u)`, then `x ∧ pluckerVec u = 0`. -/
theorem plucker_wedge_zero_of_mem_span {r : ℕ} (u : Fin r → Fin n → K) (c : Fin r → K) :
    wedge (∑ j : Fin r, c j • u j) (pluckerVec u) = 0 := by
  ext α
  change ∑ p : Fin (r + 1), ((-1 : K) ^ (p : ℕ)) *
      dotProduct (α p) (∑ j : Fin r, c j • u j) *
      (Matrix.of fun i j => dotProduct ((α ∘ p.succAbove) i) (u j)).det = 0
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
    Matrix.of fun p q => Fin.cases (dotProduct (α p) (∑ j : Fin r, c j • u j)) (fun j => dotProduct (α p) (u j)) q
  have hdet0 : M.det = 0 := by
    rw [← Matrix.det_transpose]
    let rows : Fin (r + 1) → Fin (r + 1) → K := fun p q => M q p
    have hrow : rows 0 = ∑ j : Fin r, c j • rows j.succ := by
      ext p; simp only [rows, M, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct_sum, dotProduct_smul]
    have hupd : rows = Function.update rows 0 (∑ j : Fin r, c j • rows j.succ) := by
      ext p q; by_cases hp : p = 0
      · subst hp; simpa [Function.update_self] using congrFun hrow q
      · simp [Function.update_of_ne hp]
    change (Matrix.detRowAlternating (R := K) (n := Fin (r + 1))) rows = 0
    have hsum : ∀ (S : Finset (Fin r)),
        (Matrix.detRowAlternating (R := K) (n := Fin (r + 1)))
          (Function.update rows 0 (∑ j ∈ S, c j • rows j.succ)) = 0 := by
      intro S; induction S using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        exact Matrix.det_eq_zero_of_row_eq_zero 0 (by simp [Function.update_self])
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, AlternatingMap.map_update_add, ih, add_zero,
          AlternatingMap.map_update_smul, smul_eq_mul]
        have h0 : (Matrix.detRowAlternating (R := K) (n := Fin (r + 1)))
            (Function.update rows 0 (rows j.succ)) = 0 :=
          (Matrix.detRowAlternating (R := K) (n := Fin (r + 1))).map_eq_zero_of_eq _
            (i := 0) (j := j.succ) (by simp [Function.update_self])
            (Fin.succ_ne_zero j).symm
        rw [h0, mul_zero]
    rw [hupd]; exact hsum Finset.univ
  have hlap : M.det = ∑ p : Fin (r + 1), ((-1 : K) ^ (p : ℕ)) *
      dotProduct (α p) (∑ j : Fin r, c j • u j) *
      (Matrix.of fun i j => dotProduct ((α ∘ p.succAbove) i) (u j)).det := by
    rw [Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [M, Matrix.submatrix, Function.comp]
  rw [← hlap, hdet0]

/-- **Soundness Part 2 (`Polar`):** If `ℓ · u_j = 0` for all `j`, then `ι_ℓ(pluckerVec u) = 0`. -/
theorem plucker_interior_zero_of_ortho {r : ℕ} (u : Fin (r + 1) → Fin n → K) (ℓ : Fin n → K)
    (hortho : ∀ j : Fin (r + 1), dotProduct ℓ (u j) = 0) :
    interior ℓ (pluckerVec u) = 0 := by
  ext α
  rw [interior_apply, pluckerVec_apply]
  exact Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (r + 1)) fun j => by simpa using hortho j

private lemma det_expand_top2 {r : ℕ} (u : Fin (r + 2) → Fin n → K) (α : Fin r → Fin n → K)
    (r' s' : Fin n) :
    let β : Fin (r + 2) → Fin n → K := Fin.cons (stdCovec r') (Fin.cons (stdCovec s') α)
    (Matrix.of fun p q => dotProduct (β p) (u q)).det =
    ∑ a : Fin (r + 2), ∑ b : Fin (r + 1),
      ((-1 : K) ^ (a : ℕ)) * ((-1 : K) ^ (b : ℕ)) * (u a r' * u (a.succAbove b) s') *
        (Matrix.of fun i j => dotProduct (α i) (u (a.succAbove (b.succAbove j)))).det := by
  intro β
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.of_apply, β, Fin.cons_zero,
    show dotProduct (stdCovec r') (u a) = u a r' by simp [stdCovec, dotProduct, Pi.single_apply]]
  rw [Matrix.det_succ_row_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero,
    show dotProduct (stdCovec s') (u (a.succAbove b)) = u (a.succAbove b) s' by
      simp [stdCovec, dotProduct, Pi.single_apply]]
  rw [show (Matrix.submatrix (Matrix.submatrix
      (Matrix.of fun p q => dotProduct (β p) (u q))
      Fin.succ a.succAbove) Fin.succ b.succAbove) =
      Matrix.of fun i j => dotProduct (α i) (u (a.succAbove (b.succAbove j))) by ext i j; simp [β]]
  ring

/-- **Soundness Part 3 (`Alt2` — Lars Ran Wedge Kernel `W_0` in Char 2):**
If `Q` is upper-triangular and `u_iᵀ (Q + Qᵀ) u_j = 0` for all `i, j`, then `alt2Contr Q (pluckerVec u) = 0`. -/
theorem plucker_alt2_zero_of_isotropic [CharP K 2] {r : ℕ} (u : Fin (r + 2) → Fin n → K)
    (Q : Matrix (Fin n) (Fin n) K) (hupper : ∀ a b : Fin n, b < a → Q a b = 0)
    (hiso : ∀ i j : Fin (r + 2), dotProduct (u i) ((Q + Qᵀ).mulVec (u j)) = 0) :
    alt2Contr Q (pluckerVec u) = 0 := by
  ext α
  have hstep0 : (alt2Contr Q (pluckerVec u)) α =
      ∑ r' : Fin n, ∑ s' ∈ Finset.univ.filter (fun s' : Fin n => r' < s'),
        Q r' s' * (Matrix.of fun p q =>
          dotProduct ((Fin.cons (stdCovec s') (Fin.cons (stdCovec r') α) : Fin (r + 2) → Fin n → K) p) (u q)).det := by
    unfold alt2Contr; simp_rw [extVec_sum_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl
  change (alt2Contr Q (pluckerVec u)) α = 0
  rw [hstep0]
  simp_rw [det_expand_top2 u α, Finset.mul_sum]
  have hcomm1 : ∀ r' : Fin n,
      ∑ s' ∈ Finset.univ.filter (fun s' : Fin n => r' < s'),
        ∑ a : Fin (r + 2), ∑ b : Fin (r + 1),
          Q r' s' * (((-1 : K) ^ (a : ℕ)) * ((-1 : K) ^ (b : ℕ)) * (u a s' * u (a.succAbove b) r') *
            (Matrix.of fun i j => dotProduct (α i) (u (a.succAbove (b.succAbove j)))).det) =
      ∑ a : Fin (r + 2), ∑ b : Fin (r + 1), ∑ s' ∈ Finset.univ.filter (fun s' : Fin n => r' < s'),
        Q r' s' * (((-1 : K) ^ (a : ℕ)) * ((-1 : K) ^ (b : ℕ)) * (u a s' * u (a.succAbove b) r') *
          (Matrix.of fun i j => dotProduct (α i) (u (a.succAbove (b.succAbove j)))).det) := fun r' => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [hcomm1]; rw [Finset.sum_comm]
  have hcomm2 : ∑ a : Fin (r + 2), ∑ r' : Fin n, ∑ b : Fin (r + 1),
      ∑ s' ∈ Finset.univ.filter (fun s' : Fin n => r' < s'),
        Q r' s' * (((-1 : K) ^ (a : ℕ)) * ((-1 : K) ^ (b : ℕ)) * (u a s' * u (a.succAbove b) r') *
          (Matrix.of fun i j => dotProduct (α i) (u (a.succAbove (b.succAbove j)))).det) =
      ∑ a : Fin (r + 2), ∑ b : Fin (r + 1),
        (((-1 : K) ^ (a : ℕ)) * ((-1 : K) ^ (b : ℕ)) *
          (Matrix.of fun i j => dotProduct (α i) (u (a.succAbove (b.succAbove j)))).det) *
        (∑ r' : Fin n, ∑ s' ∈ Finset.univ.filter (fun s' : Fin n => r' < s'),
          Q r' s' * u (a.succAbove b) r' * u a s') := by
    refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hcomm2]
  have h2zero : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have hneg1 : (-1 : K) = 1 := by
    have h2 : (1 : K) + 1 = 0 := by calc (1 : K) + 1 = (2 : K) := by ring
      _ = 0 := h2zero
    exact eq_neg_of_add_eq_zero_left h2 |>.symm
  simp only [hneg1, one_pow, one_mul]
  let B : Fin (r + 2) → Fin (r + 2) → K := fun i j =>
    ∑ r' : Fin n, ∑ s' ∈ Finset.univ.filter (fun s' : Fin n => r' < s'), Q r' s' * u i r' * u j s'
  have hBsym : ∀ i j : Fin (r + 2), B i j + B j i = 0 := by
    intro i j
    have hpol : dotProduct (u i) ((Q + Qᵀ).mulVec (u j)) = B i j + B j i := by
      simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.transpose_apply, B]
      have hterm : ∀ r' s' : Fin n, u i r' * ((Q r' s' + Q s' r') * u j s') =
          (if r' < s' then Q r' s' * u i r' * u j s' else 0) +
          (if s' < r' then Q s' r' * u j s' * u i r' else 0) := by
        intro r' s'; rcases lt_trichotomy r' s' with hlt | rfl | hgt
        · simp [hlt, lt_asymm hlt, hupper s' r' hlt]; ring
        · have h2 : Q r' r' + Q r' r' = 0 := by
            calc Q r' r' + Q r' r' = (2 : K) * Q r' r' := by ring
              _ = 0 := by rw [h2zero, zero_mul]
          simp [h2]
        · simp [hgt, lt_asymm hgt, hupper r' s' hgt]; ring
      calc ∑ r' : Fin n, u i r' * ∑ s' : Fin n, (Q r' s' + Q s' r') * u j s'
          = ∑ r' : Fin n, ∑ s' : Fin n, u i r' * ((Q r' s' + Q s' r') * u j s') :=
            Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        _ = (∑ r' : Fin n, ∑ s' : Fin n, if r' < s' then Q r' s' * u i r' * u j s' else 0) +
            (∑ r' : Fin n, ∑ s' : Fin n, if s' < r' then Q s' r' * u j s' * u i r' else 0) := by
            simp_rw [hterm, Finset.sum_add_distrib]
        _ = B i j + B j i := by
            congr 1
            · exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_filter]
            · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_filter]
    rw [← hpol, hiso i j]
  let G : Fin (r + 2) → Fin (r + 1) → K := fun a b =>
    (Matrix.of fun i j => dotProduct (α i) (u (a.succAbove (b.succAbove j)))).det * B (a.succAbove b) a
  change ∑ a : Fin (r + 2), ∑ b : Fin (r + 1), G a b = 0
  let ι : Fin (r + 2) × Fin (r + 1) → Fin (r + 2) × Fin (r + 1) := fun ⟨p, q⟩ =>
    if h : (q : ℕ) < (p : ℕ) then
      ⟨q.castSucc, p.pred (Fin.ne_zero_of_lt (show (0 : Fin (r + 2)) < p by change 0 < (p : ℕ); omega))⟩
    else
      ⟨q.succ, p.castPred (Fin.ne_last_of_lt (show p < Fin.last (r + 1) by
        change (p : ℕ) < r + 1; have := q.isLt; omega))⟩
  have hinv : ∀ z, ι (ι z) = z := by
    rintro ⟨p, q⟩; by_cases h : (q : ℕ) < (p : ℕ)
    · simp only [ι, h, ↓reduceDIte]; rw [dite_eq_right (by simp; omega)]; ext <;> simp
    · simp only [ι, h, ↓reduceDIte]; rw [dite_eq_left (by simp; omega)]; ext <;> simp
  have hpair : ∀ z, (z.2 : ℕ) < (z.1 : ℕ) → G z.1 z.2 + G (ι z).1 (ι z).2 = 0 := by
    rintro ⟨p, q⟩ h; dsimp only at h
    simp only [ι, h, ↓reduceDIte, G]
    have hp0 : p ≠ 0 := Fin.ne_zero_of_lt (show (0 : Fin (r + 2)) < p by change 0 < (p : ℕ); omega)
    have hp1 : p.succAbove q = q.castSucc := Fin.succAbove_of_castSucc_lt p q h
    have hq1 : q.castSucc.succAbove (p.pred hp0) = p := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by change (q.castSucc : ℕ) ≤ (p.pred hp0 : ℕ); simp; omega)]; simp
    have hcomp : ∀ j, q.castSucc.succAbove ((p.pred hp0).succAbove j) = p.succAbove (q.succAbove j) :=
      succAbove_comm_lt p q h hp0
    simp_rw [hp1, hq1, hcomp]; rw [← mul_add, hBsym q.castSucc p, mul_zero]
  rw [← Fintype.sum_prod_type',
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Fin (r + 2) × Fin (r + 1) => (z.2 : ℕ) < (z.1 : ℕ))]
  have hbij : ∑ z ∈ Finset.univ.filter (fun z : Fin (r + 2) × Fin (r + 1) => ¬ ((z.2 : ℕ) < (z.1 : ℕ))),
      G z.1 z.2 =
      ∑ z ∈ Finset.univ.filter (fun z : Fin (r + 2) × Fin (r + 1) => (z.2 : ℕ) < (z.1 : ℕ)),
        G (ι z).1 (ι z).2 := by
    refine Finset.sum_bij (fun z _ => ι z) ?_ ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      simp [ι, hz]; omega
    · intro z₁ _ z₂ _ h; have := congrArg ι h; rwa [hinv, hinv] at this
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨ι w, ?_, hinv w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ι, hw, ↓reduceDIte]; simp; omega
    · intro z _; rw [hinv]
  rw [hbij, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun z hz => hpair z (Finset.mem_filter.mp hz).2

/-- **Koszul Exterior-Square Syzygy (`x ∧ (x ∧ ω) = 0`, all `C(n, o+2)` incidence syzygies):** -/
theorem koszul_wedge_square_zero {k : ℕ} (x : Fin n → K) (ω : ExtVec K n k) :
    wedge x (wedge x ω) = 0 := by
  ext α
  change ∑ p : Fin (k + 2), ((-1 : K) ^ (p : ℕ)) * dotProduct (α p) x *
      (∑ q : Fin (k + 1), ((-1 : K) ^ (q : ℕ)) * dotProduct (α (p.succAbove q)) x *
        ω ((α ∘ p.succAbove) ∘ q.succAbove)) = 0
  simp_rw [Finset.mul_sum]
  let F : Fin (k + 2) → Fin (k + 1) → K := fun p q =>
    ((-1 : K) ^ (p : ℕ)) * dotProduct (α p) x *
      (((-1 : K) ^ (q : ℕ)) * dotProduct (α (p.succAbove q)) x * ω ((α ∘ p.succAbove) ∘ q.succAbove))
  change ∑ p : Fin (k + 2), ∑ q : Fin (k + 1), F p q = 0
  let ι : Fin (k + 2) × Fin (k + 1) → Fin (k + 2) × Fin (k + 1) := fun ⟨p, q⟩ =>
    if h : (q : ℕ) < (p : ℕ) then
      ⟨q.castSucc, p.pred (Fin.ne_zero_of_lt (show (0 : Fin (k + 2)) < p by change 0 < (p : ℕ); omega))⟩
    else
      ⟨q.succ, p.castPred (Fin.ne_last_of_lt (show p < Fin.last (k + 1) by
        change (p : ℕ) < k + 1; have := q.isLt; omega))⟩
  have hinv : ∀ z, ι (ι z) = z := by
    rintro ⟨p, q⟩; by_cases h : (q : ℕ) < (p : ℕ)
    · simp only [ι, h, ↓reduceDIte]; rw [dite_eq_right (by simp; omega)]; ext <;> simp
    · simp only [ι, h, ↓reduceDIte]; rw [dite_eq_left (by simp; omega)]; ext <;> simp
  have hneg : ∀ z, (z.2 : ℕ) < (z.1 : ℕ) → F (ι z).1 (ι z).2 = -F z.1 z.2 := by
    rintro ⟨p, q⟩ h; dsimp only at h
    simp only [ι, h, ↓reduceDIte, F]
    have hp0 : p ≠ 0 := Fin.ne_zero_of_lt (show (0 : Fin (k + 2)) < p by change 0 < (p : ℕ); omega)
    have hp1 : p.succAbove q = q.castSucc := Fin.succAbove_of_castSucc_lt p q h
    have hq1 : q.castSucc.succAbove (p.pred hp0) = p := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by change (q.castSucc : ℕ) ≤ (p.pred hp0 : ℕ); simp; omega)]
      simp
    have hcomp : (α ∘ q.castSucc.succAbove) ∘ (p.pred hp0).succAbove = (α ∘ p.succAbove) ∘ q.succAbove := by
      ext t; simp only [Function.comp_apply]; congr 1; exact succAbove_comm_lt p q h hp0 t
    have hpowp : (-1 : K) ^ (p : ℕ) = (-1 : K) ^ (p.pred hp0 : ℕ) * (-1) := by
      rw [show (p : ℕ) = (p.pred hp0 : ℕ) + 1 by simp; omega, pow_succ]
    rw [hp1, hq1, hcomp, hpowp, Fin.val_castSucc]; ring
  rw [← Fintype.sum_prod_type',
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Fin (k + 2) × Fin (k + 1) => (z.2 : ℕ) < (z.1 : ℕ))]
  have hbij : ∑ z ∈ Finset.univ.filter (fun z : Fin (k + 2) × Fin (k + 1) => ¬ ((z.2 : ℕ) < (z.1 : ℕ))),
      F z.1 z.2 =
      ∑ z ∈ Finset.univ.filter (fun z : Fin (k + 2) × Fin (k + 1) => (z.2 : ℕ) < (z.1 : ℕ)), (-F z.1 z.2) := by
    refine Finset.sum_bij (fun z _ => ι z) ?_ ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      simp [ι, hz]; omega
    · intro z₁ _ z₂ _ h; have := congrArg ι h; rwa [hinv, hinv] at this
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨ι w, ?_, hinv w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ι, hw, ↓reduceDIte]; simp; omega
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hlt : ((ι z).2 : ℕ) < ((ι z).1 : ℕ) := by simp [ι, hz]; omega
      have h1 := hneg (ι z) hlt; rw [hinv] at h1; exact h1
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

/-- **Complete Oil-Subspace Soundness for ALL FOUR Equation Families in Char 2:**
Every `r+2`-plane Plücker vector `ω = pluckerVec u` inside a secret Oil subspace and every
`x = ∑ j, c_j • u_j` simultaneously satisfies `Inc`, `Polar`, `Alt2` (`W_0`), and `Quad`. -/
theorem oil_plucker_vanishing_all_four [CharP K 2] {r : ℕ}
    (Q : Matrix (Fin n) (Fin n) K) (hupper : ∀ a b : Fin n, b < a → Q a b = 0)
    (u : Fin (r + 2) → Fin n → K) (c : Fin (r + 2) → K)
    (hquad : dotProduct (∑ j, c j • u j) (Q.mulVec (∑ j, c j • u j)) = 0)
    (hpol : ∀ i j : Fin (r + 2), dotProduct (u i) ((Q + Qᵀ).mulVec (u j)) = 0) :
    let x := ∑ j : Fin (r + 2), c j • u j
    let ω := pluckerVec u
    wedge x ω = 0 ∧
    interior ((Q + Qᵀ).mulVec x) ω = 0 ∧
    alt2Contr Q ω = 0 ∧
    (dotProduct x (Q.mulVec x)) • ω = 0 := by
  refine ⟨plucker_wedge_zero_of_mem_span u c, ?_, plucker_alt2_zero_of_isotropic u Q hupper hpol, ?_⟩
  · exact char2_inc_implies_polar_on_W0 Q hupper _ _
      (plucker_alt2_zero_of_isotropic u Q hupper hpol) (plucker_wedge_zero_of_mem_span u c)
  · rw [hquad, zero_smul]

end PQCATG.OilPluckerSoundness
end
