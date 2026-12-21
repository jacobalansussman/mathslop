import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat
namespace DenCert

theorem local_envelope (p w z B : ℚ) (a : ℕ)
    (hp : 0 < p) (hw : 2*p ≤ w)
    (hB0 : 0 ≤ B) (hB : B ≤ z^3) (ha : 1 ≤ a) :
    p^(a-1)*B / w^a ≤ z^3/(p*2^a) := by
  have hw0 : 0 < w := by linarith
  have hp2 : 0 ≤ 2*p := by linarith
  have hpow : (2*p)^a ≤ w^a := pow_le_pow_left₀ hp2 hw a
  have hid : p^(a-1)*p = p^a := by
    rw [← pow_succ]
    congr 1
    omega
  apply (div_le_div_iff₀ (pow_pos hw0 a) (mul_pos hp (pow_pos (by norm_num) a))).2
  calc
    p^(a-1)*B*(p*2^a) = B*(2*p)^a := by
      rw [mul_pow]
      calc
        _ = B * (p^(a-1)*p) * 2^a := by ring
        _ = _ := by rw [hid]; ring
    _ ≤ z^3*w^a := mul_le_mul hB hpow (pow_nonneg hp2 a) (le_trans hB0 hB)

theorem envelope_le_one (T K p : ℚ) (a : ℕ)
    (hp : 0 < p) (hT : T ≤ K*(a+1)^3/(p*2^a))
    (hcut : K*(a+1)^3 ≤ p*2^a) : T ≤ 1 := by
  apply le_trans hT
  exact (div_le_iff₀ (mul_pos hp (pow_pos (by norm_num) a))).2 (by simpa using hcut)

#print axioms local_envelope
#print axioms envelope_le_one
end DenCert

