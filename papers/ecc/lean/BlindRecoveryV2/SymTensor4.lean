module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Symmetric Tensor Non-Degeneracy Lemma on 4 Vectors in `K²`

Proves **`four_vec_sym2_zero_sym3_linear_inj`** over any field `K` of characteristic `≠ 2`:
If 4 vectors `v_i = (α_i, β_i) ∈ K²` span `K²` (`∃ i j, α_i β_j - β_i α_j ≠ 0`) and satisfy
`∑ v_i^{⊗2} = 0`, then any linear form `c_i = α_i r + β_i s` satisfying `∑ c_i v_i^{⊗3} = 0`
must vanish on all 4 vectors (`∀ i, c_i = 0`).
-/

namespace BlindRecoveryV2.SymTensor4

open scoped BigOperators

theorem four_vec_sym2_zero_sym3_linear_inj {K : Type*} [Field K] (hchar2 : (2 : K) ≠ 0)
    (α β : Fin 4 → K) (r s : K)
    (h2dim : ∃ i j : Fin 4, α i * β j - β i * α j ≠ 0)
    (h20 : ∑ i : Fin 4, α i ^ 2 = 0)
    (h21 : ∑ i : Fin 4, α i * β i = 0)
    (h22 : ∑ i : Fin 4, β i ^ 2 = 0)
    (h30 : ∑ i : Fin 4, (α i * r + β i * s) * α i ^ 3 = 0)
    (h31 : ∑ i : Fin 4, (α i * r + β i * s) * (α i ^ 2 * β i) = 0)
    (h32 : ∑ i : Fin 4, (α i * r + β i * s) * (α i * β i ^ 2) = 0)
    (h33 : ∑ i : Fin 4, (α i * r + β i * s) * β i ^ 3 = 0) :
    ∀ i : Fin 4, α i * r + β i * s = 0 := by
  let c : Fin 4 → K := fun i => α i * r + β i * s
  let D : Fin 4 → Fin 4 → K := fun i j => α i * β j - β i * α j
  have hpoly3 : ∀ (p0 p1 p2 p3 : K),
      ∑ i : Fin 4, c i * (p0 * α i ^ 3 + p1 * α i ^ 2 * β i + p2 * α i * β i ^ 2 + p3 * β i ^ 3) = 0 := by
    intro p0 p1 p2 p3
    calc ∑ i : Fin 4, c i * (p0 * α i ^ 3 + p1 * α i ^ 2 * β i + p2 * α i * β i ^ 2 + p3 * β i ^ 3)
        = p0 * (∑ i : Fin 4, c i * α i ^ 3) + p1 * (∑ i : Fin 4, c i * (α i ^ 2 * β i)) +
          p2 * (∑ i : Fin 4, c i * (α i * β i ^ 2)) + p3 * (∑ i : Fin 4, c i * β i ^ 3) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by simp only [c]; ring
      _ = 0 := by rw [h30, h31, h32, h33]; ring
  have hpoly2 : ∀ (q0 q1 q2 : K),
      ∑ i : Fin 4, (q0 * α i ^ 2 + q1 * (α i * β i) + q2 * β i ^ 2) = 0 := by
    intro q0 q1 q2
    calc ∑ i : Fin 4, (q0 * α i ^ 2 + q1 * (α i * β i) + q2 * β i ^ 2)
        = q0 * (∑ i : Fin 4, α i ^ 2) + q1 * (∑ i : Fin 4, α i * β i) + q2 * (∑ i : Fin 4, β i ^ 2) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = 0 := by rw [h20, h21, h22]; ring
  have hkill3 : ∀ i₀ j₁ j₂ j₃ : Fin 4,
      ({i₀, j₁, j₂, j₃} : Finset (Fin 4)) = Finset.univ →
      c i₀ * (D i₀ j₁ * D i₀ j₂ * D i₀ j₃) = 0 := by
    intro i₀ j₁ j₂ j₃ huniv
    have hp := hpoly3
      (β j₁ * β j₂ * β j₃)
      (-(α j₁ * β j₂ * β j₃ + β j₁ * α j₂ * β j₃ + β j₁ * β j₂ * α j₃))
      (α j₁ * α j₂ * β j₃ + α j₁ * β j₂ * α j₃ + β j₁ * α j₂ * α j₃)
      (-(α j₁ * α j₂ * α j₃))
    have hfac : ∀ i : Fin 4,
        (β j₁ * β j₂ * β j₃) * α i ^ 3 +
        (-(α j₁ * β j₂ * β j₃ + β j₁ * α j₂ * β j₃ + β j₁ * β j₂ * α j₃)) * α i ^ 2 * β i +
        (α j₁ * α j₂ * β j₃ + α j₁ * β j₂ * α j₃ + β j₁ * α j₂ * α j₃) * α i * β i ^ 2 +
        (-(α j₁ * α j₂ * α j₃)) * β i ^ 3 = D i j₁ * D i j₂ * D i j₃ := fun i => by
      simp only [D]; ring
    simp only [hfac] at hp
    rw [Finset.sum_eq_single i₀] at hp
    · exact hp
    · intro i _ hi
      have hmem : i ∈ ({i₀, j₁, j₂, j₃} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd rfl hi
      · simp only [D]; ring
      · simp only [D]; ring
      · simp only [D]; ring
    · simp
  have hkill2 : ∀ i₁ i₂ j₁ j₂ : Fin 4,
      i₁ ≠ i₂ → ({i₁, i₂, j₁, j₂} : Finset (Fin 4)) = Finset.univ →
      D i₁ j₁ * D i₁ j₂ + D i₂ j₁ * D i₂ j₂ = 0 := by
    intro i₁ i₂ j₁ j₂ hne huniv
    have hq := hpoly2 (β j₁ * β j₂) (-(α j₁ * β j₂ + β j₁ * α j₂)) (α j₁ * α j₂)
    have hfac : ∀ i : Fin 4,
        (β j₁ * β j₂) * α i ^ 2 + (-(α j₁ * β j₂ + β j₁ * α j₂)) * (α i * β i) +
        (α j₁ * α j₂) * β i ^ 2 = D i j₁ * D i j₂ := fun i => by
      simp only [D]; ring
    simp only [hfac] at hq
    have hsub : ∀ i ∈ (Finset.univ : Finset (Fin 4)), i ∉ ({i₁, i₂} : Finset (Fin 4)) →
        D i j₁ * D i j₂ = 0 := by
      intro i _ hnot
      have hmem : i ∈ ({i₁, i₂, j₁, j₂} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hnot
      push Not at hnot
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd rfl hnot.1
      · exact absurd rfl hnot.2
      · simp only [D]; ring
      · simp only [D]; ring
    rw [← Finset.sum_subset (Finset.subset_univ {i₁, i₂}) hsub, Finset.sum_pair hne] at hq
    exact hq
  have hkill3_pair : ∀ i₁ i₂ j₁ j₂ : Fin 4,
      i₁ ≠ i₂ → ({i₁, i₂, j₁, j₂} : Finset (Fin 4)) = Finset.univ →
      c i₁ * (D i₁ j₁ ^ 2 * D i₁ j₂) + c i₂ * (D i₂ j₁ ^ 2 * D i₂ j₂) = 0 := by
    intro i₁ i₂ j₁ j₂ hne huniv
    have hp := hpoly3
      (β j₁ ^ 2 * β j₂)
      (-(2 * α j₁ * β j₁ * β j₂ + β j₁ ^ 2 * α j₂))
      (α j₁ ^ 2 * β j₂ + 2 * α j₁ * β j₁ * α j₂)
      (-(α j₁ ^ 2 * α j₂))
    have hfac : ∀ i : Fin 4,
        (β j₁ ^ 2 * β j₂) * α i ^ 3 +
        (-(2 * α j₁ * β j₁ * β j₂ + β j₁ ^ 2 * α j₂)) * α i ^ 2 * β i +
        (α j₁ ^ 2 * β j₂ + 2 * α j₁ * β j₁ * α j₂) * α i * β i ^ 2 +
        (-(α j₁ ^ 2 * α j₂)) * β i ^ 3 = D i j₁ ^ 2 * D i j₂ := fun i => by
      simp only [D]; ring
    simp only [hfac] at hp
    have hsub : ∀ i ∈ (Finset.univ : Finset (Fin 4)), i ∉ ({i₁, i₂} : Finset (Fin 4)) →
        c i * (D i j₁ ^ 2 * D i j₂) = 0 := by
      intro i _ hnot
      have hmem : i ∈ ({i₁, i₂, j₁, j₂} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hnot
      push Not at hnot
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd rfl hnot.1
      · exact absurd rfl hnot.2
      · simp only [D]; ring
      · simp only [D]; ring
    rw [← Finset.sum_subset (Finset.subset_univ {i₁, i₂}) hsub, Finset.sum_pair hne] at hp
    exact hp
  have hprop : ∀ i j : Fin 4, D i j = 0 → (α i ≠ 0 ∨ β i ≠ 0) →
      ∃ lam : K, α j = lam * α i ∧ β j = lam * β i ∧ c j = lam * c i := by
    intro i j hd hnz
    rcases hnz with hα | hβ
    · refine ⟨α j / α i, by field_simp [hα], ?_, ?_⟩
      · have h : α i * β j = β i * α j := sub_eq_zero.mp hd
        field_simp [hα]; linear_combination h
      · have h : α i * β j = β i * α j := sub_eq_zero.mp hd
        simp only [c]; field_simp [hα]; linear_combination s * h
    · refine ⟨β j / β i, ?_, by field_simp [hβ], ?_⟩
      · have h : α i * β j = β i * α j := sub_eq_zero.mp hd
        field_simp [hβ]; linear_combination -h
      · have h : α i * β j = β i * α j := sub_eq_zero.mp hd
        simp only [c]; field_simp [hβ]; linear_combination -r * h
  have hno_three : ∀ (a x y z : Fin 4),
      ({a, x, y, z} : Finset (Fin 4)) = Finset.univ →
      (α a ≠ 0 ∨ β a ≠ 0) → D a x = 0 → D a y = 0 → False := by
    intro a x y z huniv hnza hdax hday
    obtain ⟨lam, hαx, hβx, _⟩ := hprop a x hdax hnza
    obtain ⟨μ, hαy, hβy, _⟩ := hprop a y hday hnza
    have hqz := hpoly2 (β a ^ 2) (-(2 * α a * β a)) (α a ^ 2)
    have hfz : ∀ i : Fin 4,
        β a ^ 2 * α i ^ 2 + -(2 * α a * β a) * (α i * β i) + α a ^ 2 * β i ^ 2 = D i a ^ 2 :=
      fun i => by simp only [D]; ring
    simp only [hfz] at hqz
    rw [Finset.sum_eq_single z] at hqz
    · have hdza : D z a = 0 := mul_self_eq_zero.mp (by simpa [sq] using hqz)
      have hdaz : D a z = 0 := by
        have : D a z = -D z a := by simp only [D]; ring
        rw [this, hdza, neg_zero]
      obtain ⟨ν, hαz, hβz, _⟩ := hprop a z hdaz hnza
      have hall : ∀ i : Fin 4, ∃ t : K, α i = t * α a ∧ β i = t * β a := fun i => by
        have hm : i ∈ ({a, x, y, z} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact ⟨1, by ring, by ring⟩
        · exact ⟨lam, hαx, hβx⟩
        · exact ⟨μ, hαy, hβy⟩
        · exact ⟨ν, hαz, hβz⟩
      obtain ⟨i, j, hij⟩ := h2dim
      obtain ⟨ti, hαi, hβi⟩ := hall i
      obtain ⟨tj, hαj, hβj⟩ := hall j
      exact hij (by rw [hαi, hβi, hαj, hβj]; ring)
    · intro i _ hiz
      have hm : i ∈ ({a, x, y, z} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · simp only [D]; ring
      · simp [D, hαx, hβx]; ring
      · simp [D, hαy, hβy]; ring
      · exact absurd rfl hiz
    · simp
  have hpair : ∀ (a x y z : Fin 4),
      ({a, x, y, z} : Finset (Fin 4)) = Finset.univ →
      a ≠ x → c a ≠ 0 → (α a ≠ 0 ∨ β a ≠ 0) → D a x = 0 → False := by
    intro a x y z huniv hax hca hnza hdax
    by_cases hday : D a y = 0
    · exact hno_three a x y z huniv hnza hdax hday
    · by_cases hdaz : D a z = 0
      · have huniv' : ({a, x, z, y} : Finset (Fin 4)) = Finset.univ := by
          ext u; rw [← huniv]; simp [or_comm]
        exact hno_three a x z y huniv' hnza hdax hdaz
      · obtain ⟨lam, hαx, hβx, hcx⟩ := hprop a x hdax hnza
        have hDx : ∀ u : Fin 4, D x u = lam * D a u := fun u => by simp only [D, hαx, hβx]; ring
        have hq := hkill2 a x y z hax huniv
        rw [hDx y, hDx z] at hq
        have hq' : (1 + lam ^ 2) * (D a y * D a z) = 0 := by linear_combination hq
        have hlam2 : 1 + lam ^ 2 = 0 :=
          (mul_eq_zero.mp hq').resolve_right (mul_ne_zero hday hdaz)
        have h14 : 1 + lam ^ 4 = (2 : K) := by
          have : lam ^ 2 = -1 := by linear_combination hlam2
          calc 1 + lam ^ 4 = 1 + (lam ^ 2) ^ 2 := by ring
            _ = 1 + (-1 : K) ^ 2 := by rw [this]
            _ = 2 := by ring
        have hp := hkill3_pair a x y z hax huniv
        rw [hcx, hDx y, hDx z] at hp
        have hp' : (1 + lam ^ 4) * (c a * (D a y ^ 2 * D a z)) = 0 := by linear_combination hp
        rw [h14] at hp'
        have hzero : c a * (D a y ^ 2 * D a z) = 0 := (mul_eq_zero.mp hp').resolve_left hchar2
        exact mul_ne_zero hca (mul_ne_zero (pow_ne_zero 2 hday) hdaz) hzero
  have hmain : ∀ (a b d e : Fin 4),
      ({a, b, d, e} : Finset (Fin 4)) = Finset.univ →
      a ≠ b → a ≠ d → a ≠ e → c a = 0 := by
    intro a b d e huniv hab had hae
    by_contra hca
    have hnza : α a ≠ 0 ∨ β a ≠ 0 := by
      by_contra h; push Not at h; exact hca (by simp [c, h.1, h.2])
    have hk3 := hkill3 a b d e huniv
    have hprod0 : D a b * D a d * D a e = 0 := (mul_eq_zero.mp hk3).resolve_left hca
    rcases mul_eq_zero.mp hprod0 with hbd0 | hdae
    · rcases mul_eq_zero.mp hbd0 with hdab | hdad
      · exact hpair a b d e huniv hab hca hnza hdab
      · have huniv' : ({a, d, b, e} : Finset (Fin 4)) = Finset.univ := by
          ext u; rw [← huniv]; simp [or_left_comm]
        exact hpair a d b e huniv' had hca hnza hdad
    · have huniv' : ({a, e, b, d} : Finset (Fin 4)) = Finset.univ := by
        ext u; rw [← huniv]; simp [or_comm, or_left_comm]
      exact hpair a e b d huniv' hae hca hnza hdae
  intro i₀
  fin_cases i₀
  · exact hmain 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  · exact hmain 1 0 2 3 (by decide) (by decide) (by decide) (by decide)
  · exact hmain 2 0 1 3 (by decide) (by decide) (by decide) (by decide)
  · exact hmain 3 0 1 2 (by decide) (by decide) (by decide) (by decide)

end BlindRecoveryV2.SymTensor4

end
