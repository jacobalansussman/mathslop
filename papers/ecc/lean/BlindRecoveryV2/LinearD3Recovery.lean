module

public import BlindRecoveryV2.QuarticMoment4D
public import BlindRecoveryV2.SymTensor4

@[expose] public section

/-!
# Unconditional `O(1)` Linear `D³(p₂)` Recovery Theorem

Proves **`d3Tensor4D_linear_recovery`** for EVERY odd prime `ℓ`, EVERY `a₀^2 + b₀^2 = -1`,
EVERY secret `x : ZMod ℓ`, and EVERY orthogonal integer matrix `M` (`Mᵀ M = ℓ I₄`) cutting out
the 2D isotropic plane `planeV a₀ b₀ x`:
1. `∃ a b c : Fin 4, d3Tensor4D M (d₂ a₀ b₀) a b c ≠ 0`, and
2. For EVERY `(a, b, c)` with `d3Tensor4D M (d₂ a₀ b₀) a b c ≠ 0`,
   `x = -(d3Tensor4D M (e₁ a₀ b₀) a b c) * (d3Tensor4D M (d₂ a₀ b₀) a b c)⁻¹`.
-/

namespace BlindRecoveryV2.LinearD3Recovery

open scoped BigOperators Matrix
open BlindRecoveryV2.QuarticMoment4D
open BlindRecoveryV2.SymTensor4

/-- Dual-basis inner-product identities for `e₁, e₂, d₁, d₂` over `ZMod ℓ` (`ℓ` odd prime). -/
private lemma dual_basis_dots {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (x : ZMod ℓ) :
    dotProduct (uVec a₀ b₀ x) (d₁ a₀ b₀) = 1 ∧
    dotProduct (uVec a₀ b₀ x) (d₂ a₀ b₀) = 0 ∧
    dotProduct (vVec a₀ b₀ x) (d₁ a₀ b₀) = 0 ∧
    dotProduct (vVec a₀ b₀ x) (d₂ a₀ b₀) = 1 ∧
    dotProduct (d₁ a₀ b₀) (d₁ a₀ b₀) = 0 ∧
    dotProduct (d₁ a₀ b₀) (d₂ a₀ b₀) = 0 ∧
    dotProduct (d₂ a₀ b₀) (d₂ a₀ b₀) = 0 := by
  have h2ne : (2 : ZMod ℓ) ≠ 0 := by
    intro h
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h)
    exact hodd (le_antisymm (Nat.le_of_dvd (by decide) hdvd) (Fact.out : ℓ.Prime).two_le)
  have hsq : a₀ ^ 2 + b₀ ^ 2 + 1 = 0 := by linear_combination hab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_four, uVec, e₁, d₁, d₂]
    field_simp [h2ne]; linear_combination -2 * hsq
  · simp [dotProduct, Fin.sum_univ_four, uVec, e₁, d₂]
    field_simp [h2ne]; linear_combination x * hsq
  · simp [dotProduct, Fin.sum_univ_four, vVec, e₂, d₁]
    field_simp [h2ne]; linear_combination -x * hsq
  · simp [dotProduct, Fin.sum_univ_four, vVec, e₂, d₁, d₂]
    field_simp [h2ne]; linear_combination -2 * hsq
  · simp [dotProduct, Fin.sum_univ_four, d₁]
    field_simp [h2ne]; linear_combination hsq
  · simp [dotProduct, Fin.sum_univ_four, d₁, d₂]
    field_simp [h2ne]; ring
  · simp [dotProduct, Fin.sum_univ_four, d₂]
    field_simp [h2ne]; linear_combination hsq

/-- **Unconditional `O(1)` Linear `D³(p₂)` Recovery Theorem**:
For EVERY odd prime `ℓ`, EVERY `a₀^2 + b₀^2 = -1`, EVERY secret `x : ZMod ℓ`, and EVERY
orthogonal matrix `M` (`Mᵀ * M = ℓ • 1`) whose mod-`ℓ` rows lie in and cut out `planeV a₀ b₀ x`:
1. There exists `(a, b, c) : (Fin 4)³` with `d3Tensor4D M (d₂ a₀ b₀) a b c ≠ 0`, and
2. For EVERY such `(a, b, c)`, `x = -(d3Tensor4D M (e₁ a₀ b₀) a b c) * (d3Tensor4D M (d₂ a₀ b₀) a b c)⁻¹`. -/
theorem d3Tensor4D_linear_recovery {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (x : ZMod ℓ)
    {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMtM : Mᵀ * M = (ℓ : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    (hrows : ∀ i : Fin 4, (fun j => (M i j : ZMod ℓ)) ∈ planeV a₀ b₀ x)
    (hker : ∀ z : Fin 4 → ZMod ℓ, (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x) :
    (∃ a b c : Fin 4, d3Tensor4D M (d₂ a₀ b₀) a b c ≠ 0) ∧
    (∀ a b c : Fin 4, d3Tensor4D M (d₂ a₀ b₀) a b c ≠ 0 →
      x = -(d3Tensor4D M (e₁ a₀ b₀) a b c) * (d3Tensor4D M (d₂ a₀ b₀) a b c)⁻¹) := by
  have h2ne : (2 : ZMod ℓ) ≠ 0 := by
    intro h
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h)
    exact hodd (le_antisymm (Nat.le_of_dvd (by decide) hdvd) (Fact.out : ℓ.Prime).two_le)
  have hdots := dual_basis_dots hodd hab x
  have hlin_all : ∀ a b c : Fin 4,
      d3Tensor4D M (e₁ a₀ b₀) a b c + x * d3Tensor4D M (d₂ a₀ b₀) a b c = 0 := by
    intro a b c
    have hu_in : uVec a₀ b₀ x ∈ planeV a₀ b₀ x := ⟨1, 0, by ext j; simp⟩
    have hMu : (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec (uVec a₀ b₀ x) = 0 := (hker _).mpr hu_in
    have hdot0 : ∀ i : Fin 4, dotProduct (fun j => (M i j : ZMod ℓ)) (e₁ a₀ b₀) +
        x * dotProduct (fun j => (M i j : ZMod ℓ)) (d₂ a₀ b₀) = 0 := fun i => by
      have hi := congrFun hMu i
      simp only [Matrix.mulVec, Matrix.map_apply, Pi.zero_apply] at hi
      have hadd : dotProduct (fun j => (M i j : ZMod ℓ)) (uVec a₀ b₀ x) =
          dotProduct (fun j => (M i j : ZMod ℓ)) (e₁ a₀ b₀) +
            x * dotProduct (fun j => (M i j : ZMod ℓ)) (d₂ a₀ b₀) := by
        simp [uVec, dotProduct, Fin.sum_univ_four]; ring
      rw [← hadd]; exact hi
    unfold d3Tensor4D
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 := hdot0 i
    linear_combination (M i a : ZMod ℓ) * (M i b : ZMod ℓ) * (M i c : ZMod ℓ) * h0
  have hex : ∃ a b c : Fin 4, d3Tensor4D M (d₂ a₀ b₀) a b c ≠ 0 := by
    by_contra hnone
    push Not at hnone
    choose α β hαβ using hrows
    have hm_d1 : ∀ i : Fin 4, dotProduct (fun j => (M i j : ZMod ℓ)) (d₁ a₀ b₀) = α i := fun i => by
      rw [hαβ i, add_dotProduct, smul_dotProduct, smul_dotProduct, hdots.1, hdots.2.2.1]; simp
    have hm_d2 : ∀ i : Fin 4, dotProduct (fun j => (M i j : ZMod ℓ)) (d₂ a₀ b₀) = β i := fun i => by
      rw [hαβ i, add_dotProduct, smul_dotProduct, smul_dotProduct, hdots.2.1, hdots.2.2.2.1]; simp
    have hMtM_mod : ∀ j k : Fin 4, ∑ i : Fin 4, (M i j : ZMod ℓ) * (M i k : ZMod ℓ) = 0 := by
      intro j k
      have h := congrFun (congrFun hMtM j) k
      have hcast := congrArg (Int.cast : ℤ → ZMod ℓ) h
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        Int.cast_sum, Int.cast_mul, smul_eq_mul, Int.cast_natCast, CharP.cast_eq_zero,
        zero_mul] at hcast
      exact hcast
    have hbilin : ∀ w₁ w₂ : Fin 4 → ZMod ℓ,
        ∑ i : Fin 4, dotProduct (fun j => (M i j : ZMod ℓ)) w₁ *
          dotProduct (fun k => (M i k : ZMod ℓ)) w₂ = 0 := by
      intro w₁ w₂
      calc ∑ i : Fin 4, dotProduct (fun j => (M i j : ZMod ℓ)) w₁ *
              dotProduct (fun k => (M i k : ZMod ℓ)) w₂
          = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
              ((M i j : ZMod ℓ) * (M i k : ZMod ℓ)) * (w₁ j * w₂ k) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                unfold dotProduct
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ j : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4,
              ((M i j : ZMod ℓ) * (M i k : ZMod ℓ)) * (w₁ j * w₂ k) := Finset.sum_comm
        _ = ∑ j : Fin 4, ∑ k : Fin 4, (∑ i : Fin 4, (M i j : ZMod ℓ) * (M i k : ZMod ℓ)) *
              (w₁ j * w₂ k) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
        _ = 0 := by simp [hMtM_mod]
    have h20 : ∑ i : Fin 4, α i ^ 2 = 0 := by
      simpa [sq, hm_d1] using hbilin (d₁ a₀ b₀) (d₁ a₀ b₀)
    have h21 : ∑ i : Fin 4, α i * β i = 0 := by
      simpa [hm_d1, hm_d2] using hbilin (d₁ a₀ b₀) (d₂ a₀ b₀)
    have h22 : ∑ i : Fin 4, β i ^ 2 = 0 := by
      simpa [sq, hm_d2] using hbilin (d₂ a₀ b₀) (d₂ a₀ b₀)
    have htrilin : ∀ w₁ w₂ w₃ : Fin 4 → ZMod ℓ,
        ∑ i : Fin 4, β i *
          (dotProduct (fun j => (M i j : ZMod ℓ)) w₁ *
           dotProduct (fun j => (M i j : ZMod ℓ)) w₂ *
           dotProduct (fun j => (M i j : ZMod ℓ)) w₃) = 0 := by
      intro w₁ w₂ w₃
      have hterm : ∀ a b c : Fin 4,
          (∑ i : Fin 4, β i * (M i a : ZMod ℓ) * (M i b : ZMod ℓ) * (M i c : ZMod ℓ)) *
            (w₁ a * w₂ b * w₃ c) = 0 := fun a b c => by
        have h0 := hnone a b c
        unfold d3Tensor4D at h0
        simp only [hm_d2] at h0
        rw [h0, zero_mul]
      calc ∑ i : Fin 4, β i *
              (dotProduct (fun j => (M i j : ZMod ℓ)) w₁ *
               dotProduct (fun j => (M i j : ZMod ℓ)) w₂ *
               dotProduct (fun j => (M i j : ZMod ℓ)) w₃)
          = ∑ i : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
              (β i * (M i a : ZMod ℓ) * (M i b : ZMod ℓ) * (M i c : ZMod ℓ)) *
                (w₁ a * w₂ b * w₃ c) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                unfold dotProduct
                rw [mul_assoc (∑ j : Fin 4, (M i j : ZMod ℓ) * w₁ j)]
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ a : Fin 4, ∑ i : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
              (β i * (M i a : ZMod ℓ) * (M i b : ZMod ℓ) * (M i c : ZMod ℓ)) *
                (w₁ a * w₂ b * w₃ c) := Finset.sum_comm
        _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin 4, ∑ c : Fin 4,
              (β i * (M i a : ZMod ℓ) * (M i b : ZMod ℓ) * (M i c : ZMod ℓ)) *
                (w₁ a * w₂ b * w₃ c) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
              (∑ i : Fin 4, β i * (M i a : ZMod ℓ) * (M i b : ZMod ℓ) * (M i c : ZMod ℓ)) *
                (w₁ a * w₂ b * w₃ c) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
        _ = 0 := by simp [hterm]
    have h30 : ∑ i : Fin 4, (α i * 0 + β i * 1) * α i ^ 3 = 0 := by
      simpa [hm_d1, pow_succ, mul_assoc] using htrilin (d₁ a₀ b₀) (d₁ a₀ b₀) (d₁ a₀ b₀)
    have h31 : ∑ i : Fin 4, (α i * 0 + β i * 1) * (α i ^ 2 * β i) = 0 := by
      simpa [hm_d1, hm_d2, sq, mul_assoc] using htrilin (d₁ a₀ b₀) (d₁ a₀ b₀) (d₂ a₀ b₀)
    have h32 : ∑ i : Fin 4, (α i * 0 + β i * 1) * (α i * β i ^ 2) = 0 := by
      simpa [hm_d1, hm_d2, sq, mul_assoc] using htrilin (d₁ a₀ b₀) (d₂ a₀ b₀) (d₂ a₀ b₀)
    have h33 : ∑ i : Fin 4, (α i * 0 + β i * 1) * β i ^ 3 = 0 := by
      simpa [hm_d2, pow_succ, mul_assoc] using htrilin (d₂ a₀ b₀) (d₂ a₀ b₀) (d₂ a₀ b₀)
    have hd21 : dotProduct (d₂ a₀ b₀) (d₁ a₀ b₀) = 0 := by
      rw [dotProduct_comm, hdots.2.2.2.2.2.1]
    have hnot_in_plane : ∀ (r' s' : ZMod ℓ), (r' ≠ 0 ∨ s' ≠ 0) →
        r' • d₁ a₀ b₀ + s' • d₂ a₀ b₀ ∉ planeV a₀ b₀ x := by
      intro r' s' hne ⟨s1, s2, hs⟩
      have hd1_dot := congrArg (dotProduct · (d₁ a₀ b₀)) hs
      have hd2_dot := congrArg (dotProduct · (d₂ a₀ b₀)) hs
      simp only [add_dotProduct, smul_dotProduct, hdots.1, hdots.2.1, hdots.2.2.1, hdots.2.2.2.1,
        hdots.2.2.2.2.1, hdots.2.2.2.2.2.1, hd21, hdots.2.2.2.2.2.2,
        smul_eq_mul, mul_zero, mul_one, add_zero, zero_add] at hd1_dot hd2_dot
      have h0 : r' • d₁ a₀ b₀ + s' • d₂ a₀ b₀ = 0 := by
        rw [hs, ← hd1_dot, ← hd2_dot]; simp
      have h0_0 := congrFun h0 0
      have h0_1 := congrFun h0 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, d₁, d₂,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add] at h0_0 h0_1
      rcases hne with hr' | hs'
      · exact mul_ne_zero hr' (inv_ne_zero h2ne) h0_0
      · exact mul_ne_zero hs' (inv_ne_zero h2ne) h0_1
    have h2dim : ∃ i j : Fin 4, α i * β j - β i * α j ≠ 0 := by
      by_contra hall0
      push Not at hall0
      by_cases hzero_all : ∀ i : Fin 4, α i = 0 ∧ β i = 0
      · have hMd1 : (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec (d₁ a₀ b₀) = 0 := by
          ext i; simp only [Matrix.mulVec, Matrix.map_apply, Pi.zero_apply]
          rw [hm_d1 i, (hzero_all i).1]
        exact hnot_in_plane 1 0 (Or.inl one_ne_zero) (by simpa using (hker (d₁ a₀ b₀)).mp hMd1)
      · push Not at hzero_all
        obtain ⟨i₀, hi₀⟩ := hzero_all
        have hnz : (-β i₀ ≠ 0 ∨ α i₀ ≠ 0) := by
          by_cases hα0 : α i₀ = 0
          · exact Or.inl (neg_ne_zero.mpr (hi₀ hα0))
          · exact Or.inr hα0
        let z : Fin 4 → ZMod ℓ := (-β i₀) • d₁ a₀ b₀ + (α i₀) • d₂ a₀ b₀
        have hMz : (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 := by
          ext i
          simp only [Matrix.mulVec, Matrix.map_apply, Pi.zero_apply, z,
            dotProduct_add, dotProduct_smul, smul_eq_mul]
          rw [hm_d1 i, hm_d2 i]
          linear_combination hall0 i₀ i
        exact hnot_in_plane (-β i₀) (α i₀) hnz ((hker z).mp hMz)
    have hβ0 : ∀ i : Fin 4, β i = 0 := fun i => by
      have h := four_vec_sym2_zero_sym3_linear_inj h2ne α β 0 1 h2dim h20 h21 h22 h30 h31 h32 h33 i
      simpa using h
    have hMd2 : (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec (d₂ a₀ b₀) = 0 := by
      ext i; simp only [Matrix.mulVec, Matrix.map_apply, Pi.zero_apply]
      rw [hm_d2 i, hβ0 i]
    exact hnot_in_plane 0 1 (Or.inr one_ne_zero) (by simpa using (hker (d₂ a₀ b₀)).mp hMd2)
  refine ⟨hex, fun a b c hne => ?_⟩
  have hlin := hlin_all a b c
  field_simp [hne]
  linear_combination hlin

end BlindRecoveryV2.LinearD3Recovery

end
