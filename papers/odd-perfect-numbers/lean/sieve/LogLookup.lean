import FiniteSound

namespace OPN

/-- Binary range reduction for the logarithm table. Given a valid mantissa
enclosure and an enclosure of log(2), this justifies recombination. -/
theorem log_range_reduce {n : ℕ} (hn : 0 < n) (k : ℕ)
    {l₂ u₂ l u : ℝ}
    (h₂l : l₂ ≤ Real.log 2) (h₂u : Real.log 2 ≤ u₂)
    (hl : l ≤ Real.log ((n:ℝ)/2^k)) (hu : Real.log ((n:ℝ)/2^k) ≤ u) :
    k*l₂+l ≤ Real.log (n:ℝ) ∧ Real.log (n:ℝ) ≤ k*u₂+u := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := Real.log_div hn'.ne' (by positivity : (2:ℝ)^k ≠ 0)
  rw [Real.log_pow] at h
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₂l hk]
  · linarith [mul_le_mul_of_nonneg_left h₂u hk]

theorem componentwise_sum_error {ι : Type*} (s : Finset ι)
    (lo trueValue err : ι → ℝ)
    (h : ∀ i ∈ s, lo i ≤ trueValue i ∧ trueValue i ≤ lo i+err i) :
    (∑ i ∈ s, lo i) ≤ (∑ i ∈ s, trueValue i) ∧
      (∑ i ∈ s, trueValue i) ≤ (∑ i ∈ s, lo i)+(∑ i ∈ s, err i) := by
  constructor
  · exact Finset.sum_le_sum (fun i hi => (h i hi).1)
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i hi => (h i hi).2)

#print axioms log_range_reduce
end OPN

namespace OPN
theorem mantissa_division {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hnm : n ≤ 2*m) :
    let z := ((n:ℝ)-(m:ℝ))/((n:ℝ)+(m:ℝ))
    0 ≤ z ∧ z ≤ 1/3 ∧ (1+z)/(1-z) = (n:ℝ)/(m:ℝ) := by
  intro z
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hnm' : (n:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hnm
  have hp : 0 < (n:ℝ)+(m:ℝ) := by linarith
  have h0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr hmn') hp.le
  have h1 : z ≤ 1/3 := (div_le_iff₀ hp).mpr (by linarith)
  refine ⟨h0,h1,?_⟩
  have hz : 1-z ≠ 0 := by linarith
  apply (div_eq_div_iff hz hm'.ne').mpr
  dsimp [z]
  field_simp [hp.ne']
  <;> ring

#print axioms mantissa_division
end OPN

namespace OPN
/-- The fixed-point contraction used in the mantissa series, separated
from the loop so the invariant can be carried through all fifteen terms. -/
theorem mantissa_power_step {D a b w : ℕ} {z x : ℝ}
    (hb : 0 < b) (hz : z = (a:ℝ)/(b:ℝ)) (hz0 : 0 ≤ z) (hz1 : z ≤ 1/3)
    (h₀ : (w:ℝ) ≤ x) (h₁ : x ≤ (w:ℝ)+9/8) :
    let y := w*a^2/b^2
    (y:ℝ) ≤ x*z^2 ∧ x*z^2 ≤ (y:ℝ)+9/8 := by
  intro y
  have h := floor_mul_error (a := a^2) (b := b^2)
    (pow_pos hb _) h₀ h₁
  have hr : (((a^2:ℕ):ℝ)/((b^2:ℕ):ℝ)) = z^2 := by
    rw [hz, div_pow]
    push_cast
    rfl
  change (y:ℝ) ≤ x*(((a^2:ℕ):ℝ)/((b^2:ℕ):ℝ)) ∧
    x*(((a^2:ℕ):ℝ)/((b^2:ℕ):ℝ)) ≤ (y:ℝ)+(1+(9/8:ℝ)*(((a^2:ℕ):ℝ)/((b^2:ℕ):ℝ))) at h
  rw [hr] at h
  exact ⟨h.1, by nlinarith [pow_le_pow_left₀ hz0 hz1 2,h.2]⟩

#print axioms mantissa_power_step
end OPN

namespace OPN
theorem mantissa_series_term {w i : ℕ} {x : ℝ}
    (h₀ : (w:ℝ) ≤ x) (h₁ : x ≤ (w:ℝ)+9/8) :
    let t := 2*w/(2*i+1)
    (t:ℝ) ≤ 2*x/((2*i+1:ℕ):ℝ) ∧
      2*x/((2*i+1:ℕ):ℝ) ≤ (t:ℝ)+4 := by
  intro t
  have h := floor_mul_error (a := 2) (b := 2*i+1) (by omega) h₀ h₁
  have hb : (1:ℝ) ≤ ((2*i+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*i+1 by omega)
  have hr : (2:ℝ)/((2*i+1:ℕ):ℝ) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have he : x*((2:ℝ)/((2*i+1:ℕ):ℝ)) = 2*x/((2*i+1:ℕ):ℝ) := by ring
  simp only [Nat.cast_ofNat] at h
  rw [he] at h
  have ht : w*2/(2*i+1) = t := by dsimp [t]; rw [mul_comm w 2]
  rw [ht] at h
  exact ⟨h.1,by linarith [h.2,hr]⟩

#print axioms mantissa_series_term
end OPN

namespace OPN
theorem finite_cutoff_from_gap {B : ℕ → ℝ} {X : ℕ} {d b : ℝ}
    (hd : 0 ≤ d)
    (hgap : ∀ n, 1 ≤ n → n < X → d*Real.log ((n:ℝ)+1)-b ≤ B n)
    (hend : d*Real.log (X:ℝ)-b ≤ B X)
    {x : ℝ} (hx : 1 ≤ x) (hxX : x ≤ X) :
    d*Real.log x-b ≤ B ⌊x⌋₊ := by
  have hmin : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hx)
  have hmax : ⌊x⌋₊ ≤ X := Nat.floor_le_floor hxX |>.trans_eq (Nat.floor_natCast X)
  by_cases h : ⌊x⌋₊ = X
  · rw [h]
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith) hxX) hd) b).trans hend
  · have hg := hgap ⌊x⌋₊ hmin (lt_of_le_of_ne hmax h)
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith) (Nat.lt_floor_add_one x).le) hd) b).trans hg

#print axioms finite_cutoff_from_gap
end OPN
