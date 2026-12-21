import OverlapCertCharging
import DenCertComposition
open scoped BigOperators
namespace OverlapCert

def zProd (S : Finset ℕ) (z : ℕ → ℕ → ℚ) (q : ℕ) : ℚ := ∏ r ∈ S,z q r
def qWeight (S : Finset ℕ) (a : ℕ → ℕ) (f : ℕ → ℕ → ℕ)
    (w : ℕ → ℚ) (z : ℕ → ℕ → ℚ) (q : ℕ) : ℚ :=
  w q^(∑ r ∈ S,f q r) *
    zProd S z q^(a q%2+∑ r ∈ S,f q r%2) /
    (w q^a q * (∏ r ∈ S,z q r^(2*(f q r%2))))

def localCore (S : Finset ℕ) (a : ℕ → ℕ) (f : ℕ → ℕ → ℕ)
    (w : ℕ → ℚ) (z : ℕ → ℕ → ℚ) (p : ℕ) : ℚ :=
  (p:ℚ)^(2*(a p-1))*zProd S z p^(a p%2)/w p^a p *
    ∏ q ∈ S,w q^f q p*zProd S z q^(f q p%2)/z q p^(2*(f q p%2))

theorem core_product_identity (S : Finset ℕ) (a : ℕ → ℕ) (f : ℕ → ℕ → ℕ)
    (w : ℕ → ℚ) (z : ℕ → ℕ → ℚ) :
    (∏ p ∈ S,localCore S a f w z p) =
      (∏ p ∈ S,(p:ℚ)^(2*(a p-1))) * ∏ q ∈ S,qWeight S a f w z q := by
  have hW : (∏ p ∈ S,∏ q ∈ S,w q^f q p) = ∏ q ∈ S,w q^(∑ p ∈ S,f q p) := by
    rw [Finset.prod_comm]
    simp_rw [Finset.prod_pow_eq_pow_sum]
  have hZ : (∏ p ∈ S,∏ q ∈ S,zProd S z q^(f q p%2)) =
      ∏ q ∈ S,zProd S z q^(∑ p ∈ S,f q p%2) := by
    rw [Finset.prod_comm]
    simp_rw [Finset.prod_pow_eq_pow_sum]
  have hDen : (∏ p ∈ S,∏ q ∈ S,z q p^(2*(f q p%2))) =
      ∏ q ∈ S,∏ p ∈ S,z q p^(2*(f q p%2)) := Finset.prod_comm
  simp only [localCore,qWeight,pow_add,Finset.prod_mul_distrib,Finset.prod_div_distrib]
  rw [hW,hZ,hDen]
  ring

theorem qWeight_nonneg (S : Finset ℕ) (a : ℕ → ℕ) (f : ℕ → ℕ → ℕ)
    (w : ℕ → ℚ) (z : ℕ → ℕ → ℚ) (q : ℕ)
    (hw : 1 ≤ w q) (hz : ∀ r ∈ S,1 ≤ z q r) :
    0 ≤ qWeight S a f w z q := by
  have hzp : 0 ≤ zProd S z q := Finset.prod_nonneg (fun r hr => by linarith [hz r hr])
  have hd : 0 ≤ ∏ r ∈ S,z q r^(2*(f q r%2)) :=
    Finset.prod_nonneg (fun r hr => pow_nonneg (by linarith [hz r hr]) _)
  unfold qWeight
  positivity

theorem qWeight_bound (S : Finset ℕ) (a : ℕ → ℕ) (f : ℕ → ℕ → ℕ)
    (w : ℕ → ℚ) (z : ℕ → ℕ → ℚ) (q B : ℕ)
    (hw : 1 ≤ w q) (hz : ∀ r ∈ S,1 ≤ z q r)
    (hzw : zProd S z q ≤ w q) (hwz : w q*zProd S z q ≤ (q:ℚ)^B) :
    1 ≤ ((q:ℚ)^(a q-∑ r ∈ S,f q r))^B*qWeight S a f w z q := by
  have hh := charging_one_prime S (f q) (z q) (a q) B (w q) (q:ℚ) hz hw hzw hwz
  have hd : 0 < w q^a q * ∏ r ∈ S,z q r^(2*(f q r%2)) := by
    apply mul_pos (pow_pos (by linarith) _)
    exact Finset.prod_pos (fun r hr => pow_pos (by linarith [hz r hr]) _)
  unfold qWeight
  rw [←mul_div_assoc]
  apply (le_div_iff₀ hd).2
  simpa only [one_mul,zProd,mul_assoc] using hh

/-- Global parity-charging inequality for arbitrary finite valuation matrices. -/
theorem global_charging (S : Finset ℕ) (a : ℕ → ℕ) (f : ℕ → ℕ → ℕ)
    (w : ℕ → ℚ) (z : ℕ → ℕ → ℚ) (B : ℕ)
    (hw : ∀ q ∈ S,1 ≤ w q) (hz : ∀ q ∈ S,∀ r ∈ S,1 ≤ z q r)
    (hzw : ∀ q ∈ S,zProd S z q ≤ w q)
    (hwz : ∀ q ∈ S,w q*zProd S z q ≤ (q:ℚ)^B) :
    (∏ p ∈ S,(p:ℚ)^(2*(a p-1))) ≤
      (∏ q ∈ S,(q:ℚ)^(a q-∑ r ∈ S,f q r))^B *
        ∏ p ∈ S,localCore S a f w z p := by
  have hprod : 1 ≤ ∏ q ∈ S,
      ((q:ℚ)^(a q-∑ r ∈ S,f q r))^B*qWeight S a f w z q :=
    Finset.one_le_prod₀ (fun q hq => qWeight_bound S a f w z q B
      (hw q hq) (hz q hq) (hzw q hq) (hwz q hq))
  rw [Finset.prod_mul_distrib,Finset.prod_pow] at hprod
  have hN : 0 ≤ ∏ p ∈ S,(p:ℚ)^(2*(a p-1)) :=
    Finset.prod_nonneg (fun p _ => pow_nonneg (Nat.cast_nonneg p) _)
  have hh := mul_le_mul_of_nonneg_left hprod hN
  rw [core_product_identity]
  simpa only [mul_one,mul_assoc,mul_left_comm] using hh

#print axioms global_charging
end OverlapCert
