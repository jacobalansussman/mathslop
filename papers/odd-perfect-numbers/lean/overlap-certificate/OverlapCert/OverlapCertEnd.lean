import OverlapCertComposition
import OverlapCertTransfer
open scoped BigOperators
namespace OverlapCert

theorem I_ge_one {m : ℕ} (hm : m ≠ 0) : 1 ≤ I m := by
  have hs : m ≤ ArithmeticFunction.sigma 1 m := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (fun d _ => Nat.zero_le d) (Nat.mem_divisors_self m hm)
  unfold I
  apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hm)).2
  simpa using (show (m:ℚ) ≤ (ArithmeticFunction.sigma 1 m:ℚ) by exact_mod_cast hs)

theorem I_mul {s T : ℕ} (hcop : s.Coprime T) : I (s*T)=I s*I T := by
  simp only [I,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    Nat.cast_mul]
  ring

theorem R_mul {s T : ℕ} (hcop : s.Coprime T) : R (s*T)=R s*R T := by
  simp only [R,hcop.primeFactors_mul,Finset.prod_union hcop.disjoint_primeFactors]

theorem split_estimate {c : Cert} (hc : TableOK c) (hk : CanonicalOK c)
    (hf : FiniteOK c) (hB : c.B=4 ∨ c.B=5)
    (hrows : c.rows.all (rowCheck c.B c.h)=true)
    {s T : ℕ} (hs : s ≠ 0) (hT : T ≠ 0) (hcop : s.Coprime T)
    (hS : s.primeFactors ⊆ support c)
    (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 (s*T)) (hI : I (s*T)<2) :
    ((s:ℚ)/(R s:ℚ))^2 ≤ (c.C:ℚ)^2 *
      (Nat.gcd T (ArithmeticFunction.sigma 1 (s*T)):ℚ)^c.B * (D (s*T):ℚ)^c.B := by
  have hfourS : ¬4 ∣ ArithmeticFunction.sigma 1 s := by
    intro hd
    apply hfour
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    exact dvd_mul_of_dvd_left hd _
  have hsmall := small_prime_estimate hc hk hf hB hrows hs hS hfourS
  have htr := denominator_transfer (u:=ArithmeticFunction.sigma 1 s) hs hT (ArithmeticFunction.sigma_pos 1 T hT).ne' hcop
  have hden : (D s:ℚ) ≤ I T *
      (Nat.gcd T (ArithmeticFunction.sigma 1 (s*T)):ℚ) * (D (s*T):ℚ) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    have hcast : (D s:ℚ)*(T:ℚ) ≤ (ArithmeticFunction.sigma 1 T:ℚ) *
        (Nat.gcd T (ArithmeticFunction.sigma 1 s*ArithmeticFunction.sigma 1 T):ℚ) *
        (denom (s*T) (ArithmeticFunction.sigma 1 s*ArithmeticFunction.sigma 1 T):ℚ) := by
      exact_mod_cast htr.1
    have hdiv := (le_div_iff₀ (show (0:ℚ)<T by exact_mod_cast Nat.pos_of_ne_zero hT)).2 hcast
    convert hdiv using 1 <;> simp only [I,D,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop] <;> ring
  have hM : 0 ≤ aggregate c := by
    unfold aggregate
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun p hp => le_trans (by norm_num) (hk.2.1 p hp).2.2.2.1)
    · linarith [hk.2.2.1]
  exact local_to_denominator hM (I_ge_one hs) (I_ge_one hT)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by rw [←I_mul hcop]; exact hI.le) hsmall hden hk.2.2.2.2

theorem tail_denominator {s T : ℕ} (hs : s ≠ 0) (hT : T ≠ 0) (hcop : s.Coprime T) :
    (T:ℚ) ≤ (Nat.gcd T (ArithmeticFunction.sigma 1 (s*T)):ℚ)*(D (s*T):ℚ) := by
  have hh := (denominator_transfer (u:=ArithmeticFunction.sigma 1 s) hs hT (ArithmeticFunction.sigma_pos 1 T hT).ne' hcop).2
  rw [D,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
  exact_mod_cast hh

theorem restore_radical {s T : ℕ}
    (hcop : s.Coprime T)
    (h : (s:ℚ)/(R s:ℚ)*(T:ℚ) ≤ 10^16*(R T:ℚ)*(D (s*T):ℚ)^3) :
    s*T ≤ 10^16*R (s*T)*(D (s*T))^3 := by
  have hr : (0:ℚ)<R s := by exact_mod_cast radical_pos s
  have hh := mul_le_mul_of_nonneg_left h hr.le
  have hh' : ((s*T:ℕ):ℚ) ≤ 10^16*(R (s*T):ℚ)*(D (s*T):ℚ)^3 := by
    simp only [R_mul hcop,Nat.cast_mul]
    convert hh using 1 <;> field_simp <;> ring
  exact_mod_cast hh'

theorem split_test4 {c : Cert} (hc : TableOK c) (hk : CanonicalOK c)
    (hf : FiniteOK c) (hB : c.B=4)
    (hrows : c.rows.all (rowCheck c.B c.h)=true)
    {s T : ℕ} (hs : s ≠ 0) (hT : T ≠ 0) (hcop : s.Coprime T)
    (hS : s.primeFactors ⊆ support c)
    (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 (s*T)) (hI : I (s*T)<2)
    (k : ℕ) (htest : (Nat.gcd T (ArithmeticFunction.sigma 1 (s*T)):ℚ)^3 ≤ (k:ℚ)*(R T:ℚ))
    (hnum : c.C*k ≤ 10^16) :
    s*T ≤ 10^16*R (s*T)*(D (s*T))^3 := by
  have he := split_estimate hc hk hf (Or.inl hB) hrows hs hT hcop hS hfour hI
  rw [hB] at he
  apply restore_radical hcop
  exact sufficient_test4 (Nat.cast_nonneg T) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg k)
    he (tail_denominator hs hT hcop) htest (by exact_mod_cast hnum)

theorem split_test5 {c : Cert} (hc : TableOK c) (hk : CanonicalOK c)
    (hf : FiniteOK c) (hB : c.B=5)
    (hrows : c.rows.all (rowCheck c.B c.h)=true)
    {s T : ℕ} (hs : s ≠ 0) (hT : T ≠ 0) (hcop : s.Coprime T)
    (hS : s.primeFactors ⊆ support c)
    (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 (s*T)) (hI : I (s*T)<2)
    (k : ℕ) (htest : (Nat.gcd T (ArithmeticFunction.sigma 1 (s*T)):ℚ)^6*(T:ℚ) ≤ (k:ℚ)*(R T:ℚ)^2)
    (hnum : c.C^2*k ≤ 10^32) :
    s*T ≤ 10^16*R (s*T)*(D (s*T))^3 := by
  have he := split_estimate hc hk hf (Or.inr hB) hrows hs hT hcop hS hfour hI
  rw [hB] at he
  apply restore_radical hcop
  exact sufficient_test5 (Nat.cast_nonneg T) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg k)
    he (tail_denominator hs hT hcop) htest (by exact_mod_cast hnum)

#print axioms split_test4
#print axioms split_test5
end OverlapCert
