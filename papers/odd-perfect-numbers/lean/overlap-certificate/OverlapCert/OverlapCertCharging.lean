import OverlapCertSemantic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
open scoped BigOperators
namespace OverlapCert

/-- A parity correction can lose at most one factor Z; no loss is needed when a=b. -/
theorem parity_correction_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (z : ι → ℚ) (a : ℕ)
    (hz : ∀ r ∈ S, 1 ≤ z r) :
    (∏ r ∈ S, z r^(2*(f r%2))) ≤
      (∏ r ∈ S, z r)^(a%2 + ∑ r ∈ S, f r%2 + if a=∑ r ∈ S, f r then 0 else 1) := by
  rw [←Finset.prod_pow]
  apply Finset.prod_le_prod₀
  · intro r hr; exact pow_nonneg (le_trans (by norm_num) (hz r hr)) _
  · intro r hr
    apply pow_le_pow_right₀ (hz r hr)
    have hn : f r%2 ≤ ∑ j ∈ S, f j%2 :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (f j%2)) hr
    have hpar := Finset.sum_nat_mod S 2 f
    split_ifs with heq
    · rw [←heq] at hpar
      omega
    · omega

theorem weight_gap (W Z Q : ℚ) (a b B : ℕ)
    (hW : 1 ≤ W) (hZ : 1 ≤ Z) (hZW : Z ≤ W) (hWZ : W*Z ≤ Q^B) :
    W^a * Z^(if a=b then 0 else 1) ≤ (Q^(a-b))^B*W^b := by
  have hW0 : 0 ≤ W := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  by_cases he : a=b
  · subst b; simp
  simp only [he, if_false, pow_one]
  by_cases hab : a ≤ b
  · simp only [Nat.sub_eq_zero_of_le hab,pow_zero,one_pow,one_mul]
    calc
      W^a*Z ≤ W^a*W := mul_le_mul_of_nonneg_left hZW (pow_nonneg hW0 _)
      _ = W^(a+1) := (pow_succ _ _).symm
      _ ≤ W^b := pow_le_pow_right₀ hW (by omega)
  · have hd : 1 ≤ a-b := by omega
    have ha : a=(a-b)+b := by omega
    calc
      W^a*Z = W^(a-b)*W^b*Z := by conv_lhs => rw [ha,pow_add]
      _ ≤ W^(a-b)*W^b*Z^(a-b) :=
        mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hZ hd) (by positivity)
      _ = (W*Z)^(a-b)*W^b := by rw [mul_pow]; ring
      _ ≤ (Q^B)^(a-b)*W^b :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hWZ _) (by positivity)
      _ = (Q^(a-b))^B*W^b := by rw [←pow_mul,←pow_mul,Nat.mul_comm B]

/-- Page-4 charging inequality for one receiving prime, with arbitrary suppliers. -/
theorem charging_one_prime {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (z : ι → ℚ) (a B : ℕ) (W Q : ℚ)
    (hz : ∀ r ∈ S, 1 ≤ z r) (hW : 1 ≤ W)
    (hZW : (∏ r ∈ S,z r) ≤ W)
    (hWZ : W*(∏ r ∈ S,z r) ≤ Q^B) :
    W^a*(∏ r ∈ S,z r^(2*(f r%2))) ≤
      (Q^(a-∑ r ∈ S,f r))^B * W^(∑ r ∈ S,f r) *
        (∏ r ∈ S,z r)^(a%2+∑ r ∈ S,f r%2) := by
  let Z := ∏ r ∈ S,z r
  let b := ∑ r ∈ S,f r
  let k := a%2+∑ r ∈ S,f r%2
  have hZ : 1 ≤ Z := Finset.one_le_prod₀ (fun r hr => hz r hr)
  have hgap := weight_gap W Z Q a b B hW hZ hZW hWZ
  have hpar := parity_correction_bound S f z a hz
  change (∏ r ∈ S,z r^(2*(f r%2))) ≤ Z^(k+if a=b then 0 else 1) at hpar
  calc
    _ ≤ W^a*Z^(k+if a=b then 0 else 1) :=
      mul_le_mul_of_nonneg_left hpar (by positivity)
    _ = (W^a*Z^(if a=b then 0 else 1))*Z^k := by rw [pow_add]; ring
    _ ≤ ((Q^(a-b))^B*W^b)*Z^k := mul_le_mul_of_nonneg_right hgap (by positivity)
    _ = _ := rfl

#print axioms charging_one_prime
end OverlapCert
