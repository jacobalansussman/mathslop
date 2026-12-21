import LogLookup
import FiniteTable

namespace OPNTable

def fixedPower (a b : ℕ) : ℕ → ℕ
  | 0 => D*a/b
  | i+1 => fixedPower a b i*a^2/b^2

theorem fixedPower_sound {a b : ℕ} (hb : 0 < b) (hz' : (a:ℝ)/(b:ℝ) ≤ 1/3) (i : ℕ) :
    let z := (a:ℝ)/(b:ℝ)
    (fixedPower a b i:ℝ) ≤ (D:ℝ)*z^(2*i+1) ∧
      (D:ℝ)*z^(2*i+1) ≤ (fixedPower a b i:ℝ)+9/8 := by
  intro z
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hz0 : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) hb'.le
  induction i with
  | zero =>
    have hh := OPN.floor_mul_error (a := a) (b := b) (w := D) hb
      (x := (D:ℝ)) (E := 0) le_rfl (by simp)
    simp only [fixedPower, Nat.mul_zero, Nat.zero_add, pow_one, zero_mul, add_zero] at hh ⊢
    exact ⟨hh.1, by linarith only [hh.2]⟩
  | succ i ih =>
    have hz : z = (a:ℝ)/(b:ℝ) := rfl
    have hh := OPN.mantissa_power_step (D := D) hb hz hz0 hz' ih.1 ih.2
    have he : (D:ℝ)*z^(2*(i+1)+1) = ((D:ℝ)*z^(2*i+1))*z^2 := by
      rw [show 2*(i+1)+1 = (2*i+1)+2 by omega,pow_add,mul_assoc]
    rw [he]
    exact hh

#print axioms fixedPower_sound
end OPNTable

namespace OPNTable
def mantissaSum (n m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 15, 2*fixedPower (n-m) (n+m) i/(2*i+1)

theorem mantissaSum_enclosure {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hnm : n ≤ 2*m) :
    (mantissaSum n m:ℝ) ≤ (D:ℝ)*Real.log ((n:ℝ)/(m:ℝ)) ∧
      (D:ℝ)*Real.log ((n:ℝ)/(m:ℝ)) ≤ (mantissaSum n m:ℝ)+100 := by
  let z := ((n-m:ℕ):ℝ)/((n+m:ℕ):ℝ)
  have hz : z = ((n:ℝ)-(m:ℝ))/((n:ℝ)+(m:ℝ)) := by
    dsimp [z]
    rw [Nat.cast_sub hmn, Nat.cast_add]
  have hp := OPN.mantissa_division hm hmn hnm
  rw [← hz] at hp
  have hs := OPN.log_series_enclosure hp.1 hp.2.1
  dsimp only at hs
  rw [hp.2.2] at hs
  have hh (i : ℕ) (hi : i ∈ Finset.range 15) :=
    fixedPower_sound (a := n-m) (b := n+m) (by omega) hp.2.1 i
  have hterms := OPN.componentwise_sum_error (Finset.range 15)
    (fun i => ((2*fixedPower (n-m) (n+m) i/(2*i+1):ℕ):ℝ))
    (fun i => 2*((D:ℝ)*z^(2*i+1))/((2*i+1:ℕ):ℝ))
    (fun _ => (4:ℝ))
    (fun i hi => OPN.mantissa_series_term (hh i hi).1 (hh i hi).2)
  have he : (∑ i ∈ Finset.range 15, 2*((D:ℝ)*z^(2*i+1))/((2*i+1:ℕ):ℝ)) =
    (D:ℝ)*(2*∑ i ∈ Finset.range 15, z^(2*i+1)/(2*i+1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  rw [he] at hterms
  have ha := mul_le_mul_of_nonneg_left hs.1 (Nat.cast_nonneg D)
  have hb := mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg D)
  rw [mul_add] at hb
  have hsmall : (D:ℝ)*(4/10^15) = 4 := by norm_num [D]
  rw [hsmall] at hb
  have hsum : (∑ _ ∈ Finset.range 15, (4:ℝ)) = 60 := by norm_num
  unfold mantissaSum
  rw [Nat.cast_sum]
  exact ⟨hterms.1.trans ha, by linarith only [hterms.2,hb,hsum]⟩

#print axioms mantissaSum_enclosure
end OPNTable

namespace OPNTable
def logsPure (n : ℕ) : ℕ × ℕ :=
  let k := n.log2
  let lo := k*mantissaSum 2 1+mantissaSum n (2^k)
  (lo,lo+100*(k+1))

theorem logsPure_enclosure {n : ℕ} (hn : 0 < n) :
    ((logsPure n).1 : ℝ) ≤ (D:ℝ)*Real.log (n:ℝ) ∧
      (D:ℝ)*Real.log (n:ℝ) ≤ ((logsPure n).2 : ℝ) := by
  let k := n.log2
  have hmn : 2^k ≤ n := Nat.log2_self_le hn.ne'
  have hnm : n ≤ 2*(2^k) := by
    have hh := n.lt_log2_self
    change n < 2 ^ (k+1) at hh
    rw [pow_succ, mul_comm (2^k) 2] at hh
    exact hh.le
  have hm : (0:ℕ) < 2^k := by positivity
  have hl := mantissaSum_enclosure hm hmn hnm
  have h₂ := mantissaSum_enclosure (n := 2) (m := 1) (by decide) (by decide) (by decide)
  norm_num at h₂
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he := Real.log_div hn'.ne' (by positivity : (2:ℝ)^k ≠ 0)
  rw [Real.log_pow] at he
  have hsc : (D:ℝ)*Real.log ((n:ℝ)/(2^k:ℕ)) =
    (D:ℝ)*Real.log (n:ℝ) - (k:ℝ)*((D:ℝ)*Real.log 2) := by
    push_cast
    rw [he]
    ring
  rw [hsc] at hl
  have hh₀ := mul_le_mul_of_nonneg_left h₂.1 (Nat.cast_nonneg (α := ℝ) k)
  have hh₁ := mul_le_mul_of_nonneg_left h₂.2 (Nat.cast_nonneg (α := ℝ) k)
  unfold logsPure
  dsimp
  push_cast
  change (k:ℝ)*mantissaSum 2 1+mantissaSum n (2^k) ≤ _ ∧
    _ ≤ (k:ℝ)*mantissaSum 2 1+mantissaSum n (2^k)+100*((k:ℝ)+1)
  constructor <;> linarith only [hl.1,hl.2,hh₀,hh₁]

#print axioms logsPure_enclosure
end OPNTable

namespace OPNTable
def logsMatch : Bool :=
  (List.range (X+1)).all (fun n => if 0 < n then logs n == logsPure n else true)

theorem logsMatch_sound (h : logsMatch = true) {n : ℕ} (hn : 0 < n) (hX : n ≤ X) :
    ((logs n).1 : ℝ) ≤ (D:ℝ)*Real.log (n:ℝ) ∧ (D:ℝ)*Real.log (n:ℝ) ≤ ((logs n).2 : ℝ) := by
  have hh := List.all_eq_true.mp h n (List.mem_range.mpr (by omega))
  have he : logs n = logsPure n := by simpa [hn] using hh
  rw [he]
  exact logsPure_enclosure hn

theorem checked_logs_match : logsMatch = true := by native_decide

#print axioms logsMatch_sound
#print axioms checked_logs_match
end OPNTable
