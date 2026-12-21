import OverlapCertEngine
import DenCertLTE
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
set_option backward.isDefEq.respectTransparency false
namespace OverlapCert

abbrev toOld (e : Entry) : DenCert.OrdEntry := ⟨e.q,e.w,e.d,e.c⟩
theorem valFuel_eq_old (q f n : ℕ) : valFuel q f n = DenCert.valFuel q f n := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih => simp only [valFuel, DenCert.valFuel, ih]
theorem val_eq_old (q n : ℕ) : val q n = DenCert.val q n := by
  exact valFuel_eq_old q _ n
theorem orderCheck_eq_old (p : ℕ) (e : Entry) :
    orderCheck p e = DenCert.orderCheck p (toOld e) := by
  simp only [orderCheck, DenCert.orderCheck, toOld, val_eq_old]

/-- The checked order/LTE model is the actual sigma valuation, at every exponent. -/
theorem modelVal_eq_sigma (p : ℕ) (e : Entry) (hp : p.Prime)
    (hq : e.q.Prime) (hqodd : Odd e.q) (hne : e.q ≠ p)
    (hc : orderCheck p e = true) (a : ℕ) :
    modelVal e a = (ArithmeticFunction.sigma 1 (p^a)).factorization e.q := by
  have hqp : ¬ e.q ∣ p := by
    intro h
    exact hne ((Nat.dvd_prime hp).mp h |>.resolve_left hq.ne_one)
  have hh := DenCert.checked_geom_valuation p (toOld e) hp.one_lt hq hqodd hqp (by rwa [← orderCheck_eq_old]) a
  rw [DenCert.sigmaPower_eq_sigma_prime_pow hp] at hh
  simpa [modelVal, toOld, ← Nat.dvd_iff_mod_eq_zero,
    val_eq_old, DenCert.val_spec e.q (a+1) hq (by omega)] using hh.symm

theorem fifth_step (a : ℕ) (ha : 4 ≤ a) :
    (a+2)^5 ≤ 4*(a+1)^5 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
  have h : 4*(4+k+1)^5 = (4+k+2)^5 +
      (3*k^5+70*k^4+640*k^3+2840*k^2+6020*k+4724) := by ring
  omega

theorem fourth_step (a : ℕ) (ha : 4 ≤ a) :
    (a+2)^4 ≤ 4*(a+1)^4 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
  have h : 4*(4+k+1)^4 = (4+k+2)^4 +
      (3*k^4+56*k^3+384*k^2+1136*k+1204) := by ring
  omega

/-- Kernel-checked propagation, with no upper bound on the exponent. -/
theorem cutoff_sound (K B A : ℕ) (hB : B=4 ∨ B=5) (hA : 4 ≤ A)
    (hcut : K*(A+1)^B ≤ 4^A) :
    ∀ a, A ≤ a → K*(a+1)^B ≤ 4^a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => exact hcut
  | succ a ha ih =>
    have hstep : (a+2)^B ≤ 4*(a+1)^B := by
      rcases hB with rfl | rfl
      · exact fourth_step a (by omega)
      · exact fifth_step a (by omega)
    calc
      K*(a+1+1)^B ≤ K*(4*(a+1)^B) := Nat.mul_le_mul_left K hstep
      _ = 4*(K*(a+1)^B) := by ring
      _ ≤ 4*4^a := Nat.mul_le_mul_left 4 ih
      _ = 4^(a+1) := by ring

#print axioms modelVal_eq_sigma
#print axioms cutoff_sound
end OverlapCert
