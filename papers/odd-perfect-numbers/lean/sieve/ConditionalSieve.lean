import PaperConstants
import SieveGlue

open MeasureTheory Set
namespace OPN
/-- Explicit mathematical inputs for the restricted sieve. This keeps the
published large-sieve claim separate from the local estimates. -/
structure RestrictedSieveInput (N : ℕ) (count : ℕ → ℝ → ℝ) where
  intervalSieve : ∀ j ∈ ({3,5} : Finset ℕ), ∀ t : ℝ, Real.exp (241/5) ≤ t →
    ∃ full modified : ℝ,
      let u := Real.exp (-2)*Real.sqrt t
      let shape := (Real.log t+2*(if j=3 then 3283/1000 else 3520/1000)-4)^(399/200:ℝ)
      let K := if j=3 then (128175/10000:ℝ) else 21715/1000
      let L := if t < Real.exp (2*(241/5)+4) then 0 else ((j-1:ℕ):ℝ)/10^15
      shape/K ≤ full ∧ (1-L)*full ≤ modified ∧
        count j t ≤ 5*u+((1018316/1000000:ℝ)*t-Real.exp (241/5)+1)/modified

#print RestrictedSieveInput
end OPN

namespace OPN
theorem restricted_sieve_shape_pos {t : ℝ} (ht : Real.exp (241/5) ≤ t) {j : ℕ}
    (hj : j=3 ∨ j=5) :
    0 < (Real.log t+2*(if j=3 then 3283/1000 else 3520/1000)-4)^(399/200:ℝ) := by
  have h := Real.log_le_log (Real.exp_pos _) ht
  rw [Real.log_exp] at h
  apply Real.rpow_pos_of_pos _ _
  rcases hj with rfl | rfl <;> norm_num <;> linarith

theorem restricted_sieve_envelope {N j : ℕ} {count : ℕ → ℝ → ℝ}
    (h : RestrictedSieveInput N count) (hj : j=3 ∨ j=5)
    {t : ℝ} (ht : Real.exp (241/5) ≤ t) :
    let y := Real.exp (241/5)
    let u := Real.exp (-2)*Real.sqrt t
    let shape := (Real.log t+2*(if j=3 then 3283/1000 else 3520/1000)-4)^(399/200:ℝ)
    let K := if j=3 then (128175/10000:ℝ) else 21715/1000
    let L := if t < Real.exp (2*(241/5)+4) then 0 else ((j-1:ℕ):ℝ)/10^15
    let A := (1018316/1000000:ℝ)
    count j t ≤ 5*u + (K/shape)*(A*t-(y-1)) +
      (K/shape)*(L/(1-L)*(A*t)) := by
  dsimp only
  have hj' : j ∈ ({3,5} : Finset ℕ) := by simpa using hj
  obtain ⟨full,modified,hf,hm,hc⟩ := h.intervalSieve j hj' t ht
  have hy : 1 ≤ Real.exp (241/5) := Real.one_le_exp (by norm_num)
  have ht' : 0 ≤ t := (Real.exp_pos (241/5)).le.trans ht
  have hnum : 0 ≤ (1018316/1000000:ℝ)*t-Real.exp (241/5)+1 := by
    nlinarith only [ht,ht']
  have hK : 0 < (if j=3 then (128175/10000:ℝ) else 21715/1000) := by
    split_ifs <;> norm_num
  have hL₀ : 0 ≤ (if t < Real.exp (2*(241/5)+4) then 0 else ((j-1:ℕ):ℝ)/10^15) := by
    split_ifs <;> positivity
  have hL : (if t < Real.exp (2*(241/5)+4) then 0 else ((j-1:ℕ):ℝ)/10^15) < 1 := by
    rcases hj with rfl | rfl <;> split_ifs <;> norm_num
  exact sieve_count_after_retention hy hL₀ hL (restricted_sieve_shape_pos ht hj) hK hnum hf hm hc

#print axioms restricted_sieve_envelope
end OPN

namespace OPN
/-- For the pure restricted case, only the special prime is removed.
The exact local fractional loss is bounded by the small rational budget. -/
theorem special_loss_bound {r j : ℝ} (hr : (10:ℝ)^16 ≤ r)
    (hj : j=3 ∨ j=5) :
    (j-1)/(r-1) ≤ (j-1)/10^15 := by
  have h : (10:ℝ)^15 ≤ r-1 := by norm_num at hr ⊢; linarith
  have hn : 0 ≤ j-1 := by rcases hj with rfl | rfl <;> norm_num
  exact div_le_div_of_nonneg_left hn (by positivity) h

theorem exp482_ge_ten16 : (10:ℝ)^16 ≤ Real.exp (241/5) := by
  have h : Real.log 10 < (3:ℝ) := by
    have h16 : Real.log 10 ≤ Real.log ((2:ℝ)^4) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h16
    norm_num at h16
    linarith [Real.log_two_lt_d9]
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_pow, Real.log_exp]
  norm_num
  linarith

#print axioms special_loss_bound
#print axioms exp482_ge_ten16
end OPN

namespace OPN
theorem special_loss_exact {r j : ℝ} (hjr : j < r) (hr : 1 < r) :
    (1+1/(r-1))/(1+j/(r-j)) = 1-(j-1)/(r-1) := by
  have hs : r-j ≠ 0 := (sub_pos.mpr hjr).ne'
  have ht : r-1 ≠ 0 := (sub_pos.mpr hr).ne'
  have h : 1+j/(r-j) = r/(r-j) := by field_simp [hs]; ring
  rw [h]
  field_simp [hs,ht,show r ≠ 0 by linarith]
  <;> ring

theorem no_special_loss_before {t : ℝ}
    (ht : 0 < t) (h : t < Real.exp (2*(241/5)+4)) :
    Real.exp (-2)*Real.sqrt t < Real.exp (241/5) := by
  have hsq := Real.sqrt_lt_sqrt ht.le h
  have he : Real.exp (-2)*Real.sqrt (Real.exp (2*(241/5)+4)) = Real.exp (241/5) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]
    congr 1 <;> ring
  exact he ▸ mul_lt_mul_of_pos_left hsq (Real.exp_pos _)

#print axioms special_loss_exact
#print axioms no_special_loss_before
end OPN
