/- Standalone conditional implications from Odd-perfect-denominators.pdf.
Lean/mathlib 4.37.1. External research inputs are explicit theorem arguments.
The OddPerfectABC namespace contains reused elementary lemmas only; no abc assumption is used. -/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

import Mathlib.Data.Rat.Lemmas

namespace OPN
theorem normalized_geom_le (p : ℝ) (hp : 1 < p) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), p^k) / p^n ≤ p/(p-1) := by
  have hpp : 0 < p := by linarith
  have hn : 0 < p^n := pow_pos hpp _
  have hm : 0 < p-1 := by linarith
  apply (div_le_div_iff₀ hn hm).2
  rw [geom_sum_mul, pow_succ]
  nlinarith

end OPN



open ArithmeticFunction
namespace OddPerfectABC

def g (p a : ℕ) : ℕ := ∑ i ∈ Finset.range (a+1), p^i

lemma g_pos (p a : ℕ) : 0 < g p a := by
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩

lemma g_gt {p a : ℕ} (hp : 0 < p) (ha : 0 < a) : p^a < g p a := by
  cases a with
  | zero => omega
  | succ a =>
    unfold g
    rw [Finset.sum_range_succ]
    exact Nat.lt_add_of_pos_left (g_pos p a)

lemma g_geom (p a : ℕ) : (p:ℤ)^ (a+1) - 1 = ((p:ℤ)-1)*(g p a:ℤ) := by
  simpa [g,mul_comm] using (geom_sum_mul (p:ℤ) (a+1)).symm

lemma g_le_two_mul {p a : ℕ} (hp : 2 ≤ p) : g p a ≤ 2*p^a := by
  have h1 : (1:ℝ)<(p:ℝ) := by exact_mod_cast (show 1<p by omega)
  have h2 : (p:ℝ)/(p-1) ≤ 2 := by
    rw [div_le_iff₀ (sub_pos.mpr h1)]
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have h3 := (OPN.normalized_geom_le (p:ℝ) h1 a).trans h2
  have h4 := (div_le_iff₀ (pow_pos (by linarith : (0:ℝ)<p) a)).mp h3
  exact_mod_cast h4

lemma g_coprime {p a : ℕ} (hp : p.Prime) : p.Coprime (g p a) := by
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have hz : (g p a : ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have ho : (g p a : ZMod p)=1 := by
    simp only [g,Nat.cast_sum,Nat.cast_pow,ZMod.natCast_self]
    rw [Finset.sum_range_succ']
    simp [zero_pow]
  letI : Fact p.Prime := ⟨hp⟩
  exact zero_ne_one (hz.symm.trans ho)

lemma g_mod_two {p a : ℕ} (hp : ¬ 2 ∣ p) : (g p a : ZMod 2) = (a+1:ℕ) := by
  have h1 : (p : ZMod 2)=1 := by
    have hh : p%2=1 := by omega
    have hh' : ((p%2:ℕ):ZMod 2)=(p:ZMod 2) := ZMod.natCast_mod _ _
    rw [hh] at hh'
    exact hh'.symm
  simp [g,h1]

lemma component_sigma_split {p a A : ℕ} (hp : p.Prime) (hpA : p.Coprime A) :
    sigma 1 (p^a*A)=g p a * sigma 1 A := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hpA.pow_left _),sigma_apply_prime_pow hp]
  simp [g]

lemma component_sigma_dvd {p a A : ℕ} (hp : p.Prime) (hpA : p.Coprime A)
    (hperf : sigma 1 (p^a*A)=2*(p^a*A)) : g p a ∣ 2*A := by
  apply ((g_coprime (a:=a) hp).symm.pow_right a).dvd_of_dvd_mul_left
  refine ⟨sigma 1 A,?_⟩
  rw [← component_sigma_split hp hpA,hperf]
  ring

lemma component_power_bound {p a A : ℕ} (hp : p.Prime) (hpA : p.Coprime A)
    (hA : 0 < A) (hperf : sigma 1 (p^a*A)=2*(p^a*A)) :
    (p^a)^2 ≤ 2*(p^a*A) := by
  obtain ha | ha := Nat.eq_zero_or_pos a
  · subst a
    simp
    omega
  · have hg := g_gt hp.pos ha
    have hh := Nat.le_of_dvd (by positivity : 0<2*A) (component_sigma_dvd hp hpA hperf)
    calc
      (p^a)^2 = p^a * p^a := by ring
      _ ≤ p^a * (2*A) := Nat.mul_le_mul_left _ (hg.le.trans hh)
      _ = 2*(p^a*A) := by ring

end OddPerfectABC

open ArithmeticFunction
namespace OddPerfectABC

lemma split_component {N P : ℕ} (hN : N ≠ 0) (hP : P.Prime) :
    ∃ A, 0<A ∧ P.Coprime A ∧ N=P^N.factorization P*A := by
  let A := N / P^N.factorization P
  have hd : P^N.factorization P ∣ N := (hP.pow_dvd_iff_le_factorization hN).2 le_rfl
  have he : N=P^N.factorization P*A := (Nat.mul_div_cancel' hd).symm
  have hA : A ≠ 0 := by
    intro h
    apply hN
    rw [he,h,mul_zero]
  refine ⟨A,Nat.pos_of_ne_zero hA,hP.coprime_iff_not_dvd.mpr ?_,he⟩
  intro h
  have hv := congrArg (fun n : ℕ => n.factorization P) he
  rw [Nat.factorization_mul (pow_ne_zero _ hP.ne_zero) hA, Finsupp.add_apply,
      Nat.factorization_pow_self hP] at hv
  have := hP.factorization_pos_of_dvd hA h
  omega

lemma prod_eq_sigma (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, g p (n.factorization p) = sigma 1 n := by
  simpa [g] using (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) hn).symm

lemma dvd_supplier {A P : ℕ} (hA : A ≠ 0) (hP : P.Prime) (h : P ∣ sigma 1 A) :
    ∃ p∈A.primeFactors, P ∣ g p (A.factorization p) := by
  rw [← prod_eq_sigma A hA] at h
  classical
  generalize A.primeFactors = S at h ⊢
  induction S using Finset.induction_on with
  | empty => simp [hP.not_dvd_one] at h
  | insert p S hp ih =>
    rw [Finset.prod_insert hp, hP.dvd_mul] at h
    rcases h with h | h
    · exact ⟨p,Finset.mem_insert_self _ _,h⟩
    · obtain ⟨r,hr,hh⟩ := ih h
      exact ⟨r,Finset.mem_insert_of_mem hr,hh⟩

lemma not_two_dvd_g_of_even {p a : ℕ} (hp : ¬2∣p) (ha : Even a) : ¬2∣g p a := by
  intro hd
  have hz : (g p a : ZMod 2)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [g_mod_two hp] at hz
  have hdiv := (ZMod.natCast_eq_zero_iff (a+1) 2).mp hz
  obtain ⟨k,hk⟩ := ha
  omega

lemma even_of_not_two_dvd_g {p a : ℕ} (hp : ¬2∣p) (hg : ¬2∣g p a) : Even a := by
  have h : ¬ 2 ∣ (a+1) := by
    intro hd
    apply hg
    apply (ZMod.natCast_eq_zero_iff (g p a) 2).mp
    rw [g_mod_two hp]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  exact ⟨a/2, by omega⟩

lemma square_of_odd_sigma {A : ℕ} (hA : A ≠ 0) (hodd : ¬2∣A)
    (hsig : ¬2∣sigma 1 A) : IsSquare A := by
  rw [Nat.isSquare_iff_even_factorization]
  intro p hp
  by_cases hpd : p∣A
  · have hmem : p∈A.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpd,hA⟩
    have hgod : ¬2∣g p (A.factorization p) := by
      intro hh
      apply hsig
      rw [← prod_eq_sigma A hA]
      exact hh.trans (Finset.dvd_prod_of_mem (fun p => g p (A.factorization p)) hmem)
    exact even_of_not_two_dvd_g (fun h => hodd (h.trans hpd)) hgod
  · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
    exact ⟨0, rfl⟩

lemma sigma_strict_ratio {B T : ℕ} (hB : 0<B) (hT : 1<T) (hperf : sigma 1 (B*T)=2*(B*T)) :
    sigma 1 B + 1 ≤ 2*B := by
  have hBT : 0<B*T := by positivity
  have hproper : B < B*T := by nlinarith
  have hemb : ∀ x∈B.divisors, x*T∈(B*T).divisors.erase 1 := by
    intro x hx
    have hd := (Nat.mem_divisors.mp hx).1
    have hx0 : 0<x := Nat.pos_of_dvd_of_pos hd hB
    apply Finset.mem_erase.mpr
    exact ⟨by nlinarith, Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right hd T,by omega⟩⟩
  have hh : (∑ x∈B.divisors, x*T) ≤ ∑ y∈(B*T).divisors.erase 1,y := by
    have h1 : (∑ x∈B.divisors, x*T) = ∑ y∈B.divisors.image (·*T),y := by
      rw [Finset.sum_image]
      intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_right (by omega) h
    rw [h1]
    apply Finset.sum_le_sum_of_subset
    intro b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    exact hemb x hx
  rw [← Finset.sum_mul, ← sigma_one_apply] at hh
  have h1 : 1 ∈ (B*T).divisors := Nat.one_mem_divisors.mpr (by omega)
  have he := Finset.sum_erase_add ((B*T).divisors) (fun x => x) h1
  rw [← sigma_one_apply,hperf] at he
  apply Nat.succ_le_iff.mpr
  by_contra! hneg
  nlinarith only [Nat.mul_le_mul_right T hneg,he,hh]

end OddPerfectABC


open ArithmeticFunction OddPerfectABC
namespace OddPerfectDenominators
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def S (n : ℕ) : ℕ := sigma 1 n
def R (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p
def D (n : ℕ) : ℕ := n / Nat.gcd n (S n)
def OPN (n : ℕ) : Prop := 0 < n ∧ ¬ 2 ∣ n ∧ S n = 2*n

theorem denominator_as_rat {n : ℕ} (hn : n ≠ 0) :
    ((S n : ℚ) / n).den = D n := by
  simpa [Rat.divInt_eq_div, D, hn, Nat.gcd_comm] using (Rat.den_divInt (S n) n)

theorem component_denominator {p a m : ℕ} (hp : p.Prime)
    (hm : 0 < m) (hpm : p.Coprime m)
    (hperf : S (p^a*m) = 2*(p^a*m)) :
    D m = g p a / Nat.gcd 2 (g p a) := by
  have hmul : g p a * S m = 2*(p^a*m) := by
    simpa [S, component_sigma_split hp hpm] using hperf
  have heq : (S m : ℚ) / m = (2*(p:ℚ)^a) / g p a := by
    have hh : (g p a:ℚ) * S m = 2*((p:ℚ)^a*m) := by exact_mod_cast hmul
    apply (div_eq_div_iff (by positivity) (by exact_mod_cast (g_pos p a).ne')).mpr
    nlinarith [hh]
  rw [← denominator_as_rat (Nat.ne_of_gt hm), heq]
  have he : (2*(p:ℚ)^a) = ((2*p^a:ℕ):ℤ) := by norm_cast
  have hh := Rat.den_divInt ((2*p^a:ℕ):ℤ) (g p a)
  simp only [Rat.divInt_eq_div, Int.cast_natCast] at hh
  rw [show 2*(p:ℚ)^a = (2*p^a:ℕ) by push_cast; rfl, hh]
  have hc : (p^a).Coprime (g p a) := (g_coprime hp).pow_left _
  simp only [Int.natCast_eq_zero, ne_eq, (g_pos p a).ne', not_false_eq_true, if_false,
    Int.natAbs_natCast, Int.gcd_natCast_natCast]
  rw [Nat.gcd_comm, hc.gcd_mul_right_cancel]

theorem component_deficient {p a m : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hm : 0 < m) (hpm : p.Coprime m)
    (hperf : S (p^a*m) = 2*(p^a*m)) : S m < 2*m := by
  exact sigma_strict_ratio hm (one_lt_pow₀ hp.one_lt ha.ne') (by simpa [S, mul_comm] using hperf)

theorem component_not_four {p a m : ℕ} (hp : p.Prime) (hpm : p.Coprime m)
    (hodd : ¬ 2 ∣ p^a*m) (hperf : S (p^a*m) = 2*(p^a*m)) :
    ¬ 4 ∣ S m := by
  intro h
  have hh : 4 ∣ 2*(p^a*m) := by
    rw [← hperf, S, component_sigma_split hp hpm]
    exact h.trans (dvd_mul_left _ _)
  have h2 : 2 ∣ p^a*m := by omega
  exact hodd h2

def harmonic (n : ℕ) : ℚ :=
  (n.divisors.card : ℚ) / (∑ d ∈ n.divisors, (1 : ℚ) / d)

theorem reciprocal_divisor_sum {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, (1 : ℚ) / d) = (S n : ℚ) / n := by
  have h := Nat.sum_div_divisors n (fun d => d)
  have he : (∑ d ∈ n.divisors, (n / d : ℕ)) = S n := by
    exact h.trans (by simp [S, sigma_one_apply])
  rw [← he, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdiv := (Nat.mem_divisors.mp hd).1
  have hd0 := Nat.pos_of_dvd_of_pos hdiv hn
  rw [Nat.cast_div hdiv (by exact_mod_cast (Nat.ne_of_gt hd0))]
  field_simp
  <;> positivity

theorem harmonic_formula {n : ℕ} (hn : 0 < n) :
    harmonic n = (n:ℚ)*n.divisors.card / S n := by
  rw [harmonic, reciprocal_divisor_sum hn]
  field_simp
  <;> ring

theorem tau_even {n : ℕ} (h : OPN n) : Even n.divisors.card := by
  have ho (d : ℕ) (hd : d ∈ n.divisors) : (d : ZMod 2) = 1 := by
    have hn : ¬ 2 ∣ d := fun hh => h.2.1 (hh.trans (Nat.mem_divisors.mp hd).1)
    have hd1 : d % 2 = 1 := by omega
    have he := ZMod.natCast_mod d 2
    rw [hd1] at he
    exact he.symm
  have hs : (S n : ZMod 2) = n.divisors.card := by
    simp only [S, sigma_one_apply, Nat.cast_sum]
    simp_rw [Finset.sum_congr rfl ho]
    simp
  rw [h.2.2] at hs
  have hz : (n.divisors.card : ZMod 2) = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, (by decide : (2:ZMod 2)=0), zero_mul] using hs.symm
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  exact even_iff_two_dvd.mpr hd

/-- Ore's conjecture is the sole external input here, with harmonic mean defined by reciprocals. -/
theorem ore_implies_no_opn
    (ore : ∀ n : ℕ, 0 < n → ¬ 2 ∣ n →
      (∃ z : ℤ, harmonic n = z) → n = 1) :
    ∀ n : ℕ, ¬ OPN n := by
  intro n h
  obtain ⟨k, hk⟩ := tau_even h
  have he : harmonic n = (k : ℤ) := by
    rw [harmonic_formula h.1, h.2.2, hk]
    push_cast
    field_simp [Nat.ne_of_gt h.1]
    <;> ring
  have hn := ore n h.1 h.2.1 ⟨k, he⟩
  subst n
  norm_num [OPN, S, sigma_one_apply] at h

set_option exponentiation.threshold 5000 in
theorem exact_bounds :
    (2:ℕ)^234*(10^16)^260 < 10^4233 ∧
    (2:ℕ)^234*(10^17)^260 < 10^4491 ∧
    (2:ℕ)^78*7^234 < 10^222 ∧
    13*6*57 > 2*9*5*49 := by norm_num

#print axioms component_denominator
#print axioms component_deficient
#print axioms component_not_four
#print axioms harmonic_formula
#print axioms tau_even
#print axioms ore_implies_no_opn
#print axioms exact_bounds

theorem square_dvd_of_four_dvd_successor {n p : ℕ} (h : OPN n)
    (hp : p.Prime) (hpn : p ∣ n) (h4 : 4 ∣ p+1) : p^2 ∣ n := by
  have hn := Nat.ne_of_gt h.1
  apply (hp.pow_dvd_iff_le_factorization hn).mpr
  have ha := hp.factorization_pos_of_dvd hn hpn
  by_contra! hh
  have he : n.factorization p = 1 := by omega
  obtain ⟨m, hm, hpm, hnm⟩ := split_component hn hp
  have hs : S (p^1*m) = 2*(p^1*m) := by
    have hh := h.2.2
    rw [hnm, he] at hh
    exact hh
  have hmul : g p 1 * S m = 2*(p^1*m) := by
    change sigma 1 (p^1*m) = _ at hs
    rw [component_sigma_split hp hpm] at hs
    exact hs
  have hg : 4 ∣ g p 1 := by simpa [g, Finset.sum_range_succ, add_comm] using h4
  have hd : 4 ∣ 2*n := by
    rw [hnm, he, ← hmul]
    exact hg.trans (dvd_mul_right _ _)
  apply h.2.1
  omega

theorem sigma_2205 : S 2205 = 4446 := by
  unfold S
  rw [show 2205 = 3^2*(5*7^2) by norm_num]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime (3^2) (5*7^2)),
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime 5 (7^2))]
  rw [sigma_apply_prime_pow (by decide : Nat.Prime 3), sigma_apply_prime_pow (by decide : Nat.Prime 7)]
  have h5 : sigma 1 5 = 6 := by rw [← pow_one 5, sigma_apply_prime_pow (by decide : Nat.Prime 5)]; norm_num [Finset.sum_range_succ]
  rw [h5]
  norm_num [Finset.sum_range_succ]

theorem missing_prime {n : ℕ} (h : OPN n) :
    ∃ r ∈ ({3,5,7} : Finset ℕ), ¬ r ∣ n := by
  by_contra! hh
  have h3 := hh 3 (by simp)
  have h5 := hh 5 (by simp)
  have h7 := hh 7 (by simp)
  have h9 := square_dvd_of_four_dvd_successor h (by decide : Nat.Prime 3) h3 (by norm_num)
  have h49 := square_dvd_of_four_dvd_successor h (by decide : Nat.Prime 7) h7 (by norm_num)
  have hd : 2205 ∣ n := by
    exact (show Nat.Coprime (3^2*5) (7^2) by norm_num).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime (3^2) 5 by norm_num).mul_dvd_of_dvd_of_dvd h9 h5) h49
  obtain ⟨t, ht⟩ := hd
  have ht0 : 0 < t := by nlinarith [h.1]
  by_cases ht1 : t = 1
  · have hn : n = 2205 := by simpa [ht1] using ht
    have hs := h.2.2
    rw [hn, sigma_2205] at hs
    omega
  · have hs := sigma_strict_ratio (by norm_num : 0<2205) (by omega : 1<t)
        (by simpa [← ht, S] using h.2.2)
    change S 2205 + 1 ≤ 2*2205 at hs
    rw [sigma_2205] at hs
    omega

#print axioms missing_prime


theorem radical_pos (n : ℕ) : 0 < R n := by
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

theorem radical_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    R (a*b) = R a * R b := by
  simp only [R, Nat.primeFactors_mul ha hb]
  exact Finset.prod_union hab.disjoint_primeFactors

theorem radical_prime_pow {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    R (p^a) = p := by simp [R, Nat.primeFactors_prime_pow ha hp]

theorem gcd_two_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h4 : ¬ 4 ∣ ∏ i ∈ s, f i) :
    (∏ i ∈ s, Nat.gcd 2 (f i)) = Nat.gcd 2 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha] at *
    have hb : ¬ 4 ∣ ∏ i ∈ s, f i := fun hd => h4 (hd.trans (dvd_mul_left _ _))
    rw [ih hb]
    by_cases he : 2 ∣ f a
    · have ho : ¬ 2 ∣ ∏ i ∈ s, f i := by
        intro hd
        exact h4 (by simpa using Nat.mul_dvd_mul he hd)
      rw [Nat.gcd_eq_left he,
          (Nat.prime_two.coprime_iff_not_dvd.mpr ho).gcd_eq_one,
          Nat.gcd_eq_left (he.trans (dvd_mul_right _ _))]
      simp
    · have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr he)
      rw [hc.gcd_eq_one, one_mul, Nat.gcd_comm 2 (f a * ∏ i ∈ s, f i),
          hc.symm.gcd_mul_left_cancel, Nat.gcd_comm]

theorem denominator_product {n : ℕ} (h : OPN n) :
    (∏ p ∈ n.primeFactors,
      D (n / p^n.factorization p)) = n := by
  have hn := Nat.ne_of_gt h.1
  have hs : (∏ p ∈ n.primeFactors, g p (n.factorization p)) = 2*n := by
    simpa [S] using (prod_eq_sigma n hn).trans h.2.2
  have hg : (∏ p ∈ n.primeFactors, Nat.gcd 2 (g p (n.factorization p))) = 2 := by
    rw [gcd_two_prod]
    · rw [hs, Nat.gcd_eq_left (dvd_mul_right _ _)]
    · rw [hs]
      intro hh
      apply h.2.1
      omega
  have he (p : ℕ) (hp : p ∈ n.primeFactors) :
      D (n / p^n.factorization p) * Nat.gcd 2 (g p (n.factorization p))
        = g p (n.factorization p) := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    obtain ⟨m, hm, hpm, hnm⟩ := split_component hn hp'
    have hm' : n / p^n.factorization p = m := by
      nth_rw 1 [hnm]
      exact Nat.mul_div_cancel_left _ (pow_pos hp'.pos _)
    rw [hm', component_denominator hp' hm hpm (by rw [← hnm]; exact h.2.2)]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hall := Finset.prod_congr rfl he
  rw [Finset.prod_mul_distrib, hg, hs] at hall
  omega
#print axioms denominator_product


theorem component_data {n p : ℕ} (h : OPN n) (hp : p ∈ n.primeFactors) :
    let m := n / p^n.factorization p
    0 < m ∧ ¬ 2 ∣ m ∧ S m < 2*m ∧ ¬ 4 ∣ S m ∧
    p^n.factorization p*m = n ∧ p*R m = R n := by
  have hn := Nat.ne_of_gt h.1
  have hp' := Nat.prime_of_mem_primeFactors hp
  have ha := hp'.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨m, hm, hpm, hnm⟩ := split_component hn hp'
  have hm' : n / p^n.factorization p = m := by
    nth_rw 1 [hnm]
    exact Nat.mul_div_cancel_left _ (pow_pos hp'.pos _)
  dsimp only
  rw [hm']
  have hperf : S (p^n.factorization p*m) = 2*(p^n.factorization p*m) := by
    rw [← hnm]; exact h.2.2
  have hodd : ¬ 2 ∣ p^n.factorization p*m := by rw [← hnm]; exact h.2.1
  refine ⟨hm, (fun hd => hodd (hd.trans (dvd_mul_left _ _))),
    component_deficient hp' ha hm hpm hperf,
    component_not_four hp' hpm hodd hperf, hnm.symm, ?_⟩
  rw [hnm]
  rw [radical_mul (pow_ne_zero _ hp'.ne_zero) hm.ne' (hpm.pow_left _),
    radical_prime_pow hp' ha.ne']

theorem log_two_bound : 234*Real.log 2 < 71*Real.log 10 := by
  have hh : (2:ℝ)^234 < 10^71 := by norm_num
  have hl := Real.log_lt_log (by positivity : (0:ℝ)<2^234) hh
  simpa only [Real.log_pow, Nat.cast_ofNat] using hl

theorem log_radical_bound {n : ℕ} (hn : 0 < n)
    (hR : (R n : ℝ) < 2*(n:ℝ)^((17:ℝ)/26)) :
    Real.log (R n) < Real.log 2 + (17:ℝ)/26 * Real.log n := by
  have hh := Real.log_lt_log (by exact_mod_cast radical_pos n) hR
  simpa [Real.log_mul, Real.log_rpow (by exact_mod_cast hn : (0:ℝ)<n), (by positivity : (n:ℝ) ≠ 0)] using hh

def DeficientProposal (c : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ¬ 2 ∣ m → S m < 2*m → ¬ 4 ∣ S m →
    m ≤ 10^c * R m * (D m)^3

theorem log_proposal_product {n c : ℕ} (h : OPN n) (hc : DeficientProposal c) :
    ((n.primeFactors.card:ℝ)-4)*Real.log n ≤
      c*n.primeFactors.card*Real.log 10 +
      ((n.primeFactors.card:ℝ)-1)*Real.log (R n) := by
  let m := fun p => n / p^n.factorization p
  have hm p (hp : p ∈ n.primeFactors) := component_data h hp
  have hmpos p (hp : p ∈ n.primeFactors) : 0 < m p := (hm p hp).1
  have hD p (hp : p ∈ n.primeFactors) : 0 < D (m p) := by
    have hx := Nat.div_pos (Nat.le_of_dvd (hmpos p hp) (Nat.gcd_dvd_left (m p) (S (m p)))) (Nat.gcd_pos_of_pos_left _ (hmpos p hp))
    exact hx
  have hineq p (hp : p ∈ n.primeFactors) :
      Real.log (m p) ≤ c*Real.log 10 + Real.log (R (m p)) + 3*Real.log (D (m p)) := by
    have hd := hc (m p) (hm p hp).1 (hm p hp).2.1 (hm p hp).2.2.1 (hm p hp).2.2.2.1
    have hh := Real.log_le_log (by exact_mod_cast hmpos p hp) (show (m p:ℝ) ≤ 10^c * R (m p) * (D (m p):ℝ)^3 by exact_mod_cast hd)
    simpa [Real.log_mul, Real.log_pow, (by positivity : (10:ℝ)^c ≠ 0),
      (by exact_mod_cast (radical_pos (m p)).ne' : (R (m p):ℝ) ≠ 0),
      (by exact_mod_cast (hD p hp).ne' : (D (m p):ℝ) ≠ 0)] using hh
  have hlog p (hp : p ∈ n.primeFactors) :
      Real.log (m p) + (n.factorization p:ℝ)*Real.log p = Real.log n := by
    have he := congrArg (fun z : ℕ => Real.log (z:ℝ)) (hm p hp).2.2.2.2.1
    simp only [Nat.cast_mul, Nat.cast_pow] at he
    change Real.log ((p:ℝ)^n.factorization p * (m p:ℝ)) = Real.log n at he
    simpa [Real.log_mul,
      (by exact_mod_cast (hmpos p hp).ne' : (m p:ℝ) ≠ 0),
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero : (p:ℝ) ≠ 0),
      Real.log_pow, add_comm] using he
  have hrad p (hp : p ∈ n.primeFactors) :
      Real.log (R (m p)) + Real.log p = Real.log (R n) := by
    have he := congrArg (fun z : ℕ => Real.log (z:ℝ)) (hm p hp).2.2.2.2.2
    simp only [Nat.cast_mul] at he
    change Real.log ((p:ℝ)*(R (m p):ℝ)) = Real.log (R n) at he
    simpa [Real.log_mul,
      (by exact_mod_cast (radical_pos (m p)).ne' : (R (m p):ℝ) ≠ 0),
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero : (p:ℝ) ≠ 0),
      add_comm] using he
  have hsx : (∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*Real.log p) = Real.log n := by
    have he := congrArg (fun z : ℕ => Real.log (z:ℝ)) (Nat.prod_primeFactors_pow_factorization h.1.ne')
    rw [Nat.cast_prod, Real.log_prod] at he
    · simpa [Nat.cast_pow, Real.log_pow] using he.symm
    · intro p hp
      exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hsr : (∑ p ∈ n.primeFactors, Real.log p) = Real.log (R n) := by
    unfold R
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hsd : (∑ p ∈ n.primeFactors, Real.log (D (m p))) = Real.log n := by
    have he := congrArg (fun z : ℕ => Real.log (z:ℝ)) (denominator_product h)
    rw [Nat.cast_prod, Real.log_prod] at he
    · exact he
    · intro p hp
      exact_mod_cast (hD p hp).ne'
  have hmSum := Finset.sum_congr rfl hlog
  have hrSum := Finset.sum_congr rfl hrad
  have hi := Finset.sum_le_sum hineq
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hsx, hsr] at hmSum hrSum
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsd] at hi
  nlinarith

theorem numeric_log_bound {k L T : ℝ} (hk : 10 ≤ k)
    (hR : T < Real.log 2 + 17/26*L)
    (hc : (k-4)*L ≤ 16*k*Real.log 10 + (k-1)*T) :
    L < 1411*Real.log 10 := by
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h2 := log_two_bound
  by_contra! hh
  have hmul := mul_pos (by linarith : 0<k-1) (sub_pos.mpr hR)
  have hmul2 := mul_nonneg (by linarith : 0≤k-10) (sub_nonneg.mpr hh)
  have hmulA := mul_pos (by linarith : 0<k-1) (sub_pos.mpr h2)
  have hmul3 := mul_nonneg (by linarith : 0≤k-10) h10.le
  nlinarith

theorem log_nat_pow_lower {n b k : ℕ} (hb : 0 < b) (h : b^k < n) :
    (k:ℝ)*Real.log b < Real.log n := by
  have hh : ((b^k:ℕ):ℝ) < n := Nat.cast_lt.mpr h
  rw [Nat.cast_pow] at hh
  have hl := Real.log_lt_log (pow_pos (by exact_mod_cast hb : (0:ℝ)<b) k) hh
  rwa [Real.log_pow] at hl

theorem deficient_implies_no_opn
    (conjecture : DeficientProposal 16)
    (nielsen : ∀ n : ℕ, OPN n → 10 ≤ n.primeFactors.card)
    (luca_pomerance : ∀ n : ℕ, OPN n → (R n:ℝ) < 2*(n:ℝ)^((17:ℝ)/26))
    (ochem_rao : ∀ n : ℕ, OPN n → (10:ℕ)^1500 < n) :
    ∀ n : ℕ, ¬ OPN n := by
  intro n h
  have hb := numeric_log_bound (by exact_mod_cast nielsen n h)
    (log_radical_bound h.1 (luca_pomerance n h))
    (log_proposal_product h conjecture)
  have hl := log_nat_pow_lower (b:=10) (k:=1500) (by decide) (ochem_rao n h)
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  norm_num at hl
  linarith

#print axioms log_proposal_product
#print axioms deficient_implies_no_opn


def MultipleProposal : Prop :=
  ∀ u : ℕ, 0 < u → ¬ 2 ∣ u → 1 < D u →
    (u:ℝ) ≤ (R u:ℝ)^((3:ℝ)/2) * (D u:ℝ)^4

theorem multiple_data {n r : ℕ} (h : OPN n) (hr : r ∈ ({3,5,7}:Finset ℕ))
    (hrn : ¬ r ∣ n) :
    0 < r*n ∧ ¬ 2 ∣ r*n ∧ 1 < r ∧ D (r*n) = r ∧ R (r*n) = r*R n := by
  have hp : r.Prime := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  have hodd : ¬ 2 ∣ r := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  have hc := hp.coprime_iff_not_dvd.mpr hrn
  have hmul : S (r*n) = (r+1)*(2*n) := by
    unfold S
    rw [isMultiplicative_sigma.map_mul_of_coprime hc]
    have hs : sigma 1 r = r+1 := by
      rw [← pow_one r, sigma_apply_prime_pow hp]
      simp [Finset.sum_range_succ, add_comm]
    rw [hs]
    change (r+1)*S n = _
    rw [h.2.2]
  refine ⟨Nat.mul_pos hp.pos h.1, ?_, hp.one_lt, ?_, ?_⟩
  · intro hd
    rcases Nat.prime_two.dvd_mul.mp hd with hd | hd
    · exact hodd hd
    · exact h.2.1 hd
  · rw [← denominator_as_rat (Nat.mul_pos hp.pos h.1).ne']
    have he : (S (r*n):ℚ)/(r*n:ℕ) = (2*(r+1):ℕ)/(r:ℚ) := by
      rw [hmul]
      push_cast
      field_simp [hp.ne_zero, h.1.ne']
      <;> ring
    rw [he]
    have hd := Rat.den_divInt ((2*(r+1):ℕ):ℤ) (r:ℤ)
    simp only [Rat.divInt_eq_div, Int.cast_natCast] at hd
    rw [hd]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  · rw [radical_mul hp.ne_zero h.1.ne' hc]
    simp [R, hp]

theorem log_multiple_sharp {n : ℕ} (h : OPN n) (conjecture : MultipleProposal)
    (luca : (R n:ℝ) < 2*(n:ℝ)^((17:ℝ)/26)) :
    Real.log n < 78*Real.log 2 + 234*Real.log 7 := by
  obtain ⟨r, hr, hrn⟩ := missing_prime h
  obtain ⟨hpos, hodd, hr1, hd, hrad⟩ := multiple_data h hr hrn
  have hr0 : 0 < r := by omega
  have hr7 : r ≤ 7 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> omega
  have hproposal := conjecture (r*n) hpos hodd (by rw [hd]; exact hr1)
  rw [hd, hrad] at hproposal
  push_cast at hproposal
  have hl := Real.log_le_log (show (0:ℝ)<r*n by exact_mod_cast hpos) hproposal
  have hrR : (0:ℝ)<R n := by exact_mod_cast radical_pos n
  have hrp : (0:ℝ)<r := by exact_mod_cast hr0
  have hnp : (0:ℝ)<n := by exact_mod_cast h.1
  rw [Real.log_mul hrp.ne' hnp.ne',
      Real.log_mul (Real.rpow_pos_of_pos (mul_pos hrp hrR) _).ne' (pow_pos hrp _).ne',
      Real.log_rpow (mul_pos hrp hrR), Real.log_pow,
      Real.log_mul hrp.ne' hrR.ne'] at hl
  have hR := log_radical_bound h.1 luca
  have h7 := Real.log_le_log hrp (show (r:ℝ) ≤ 7 by exact_mod_cast hr7)
  norm_num at hl
  linarith

theorem log_multiple_bound {n : ℕ} (h : OPN n) (conjecture : MultipleProposal)
    (luca : (R n:ℝ) < 2*(n:ℝ)^((17:ℝ)/26)) :
    Real.log n < 222*Real.log 10 := by
  have hnum : 78*Real.log 2 + 234*Real.log 7 < 222*Real.log 10 := by
    have hh : (2:ℝ)^78*7^234 < 10^222 := by exact_mod_cast exact_bounds.2.2.1
    have hlog := Real.log_lt_log (by positivity : (0:ℝ)<2^78*7^234) hh
    simpa [Real.log_mul, Real.log_pow] using hlog
  exact (log_multiple_sharp h conjecture luca).trans hnum

theorem multiple_implies_no_opn
    (conjecture : MultipleProposal)
    (luca_pomerance : ∀ n : ℕ, OPN n → (R n:ℝ) < 2*(n:ℝ)^((17:ℝ)/26))
    (ochem_rao : ∀ n : ℕ, OPN n → (10:ℕ)^1500 < n) :
    ∀ n : ℕ, ¬ OPN n := by
  intro n h
  have hb := log_multiple_bound h conjecture (luca_pomerance n h)
  have hl := log_nat_pow_lower (b:=10) (k:=1500) (by decide) (ochem_rao n h)
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  norm_num at hl
  linarith

#print axioms multiple_data
#print axioms multiple_implies_no_opn


/-- The strict exponent in the draft, expressed through logarithms. -/
theorem strict_exponent {k L T A Z : ℝ} (hk : 1 < k)
    (hR : T < A + 17/26*L) (hc : (k-4)*L ≤ k*Z+(k-1)*T) :
    (9*k-87)*L < 26*(k-1)*A+26*k*Z := by
  have hm := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hR)
  nlinarith

theorem sharp_log_bound {k L T A Z : ℝ} (hk : 10 ≤ k) (hA : 0 ≤ A) (hZ : 0 ≤ Z)
    (hR : T < A + 17/26*L) (hc : (k-4)*L ≤ k*Z+(k-1)*T) :
    3*L < 234*A+260*Z := by
  have he := strict_exponent (by linarith : 1<k) hR hc
  by_contra! hh
  have hm := mul_nonneg (by linarith : 0≤k-10) (sub_nonneg.mpr hh)
  have hmA := mul_nonneg (by linarith : 0≤k-10) hA
  have hmZ := mul_nonneg (by linarith : 0≤k-10) hZ
  nlinarith

theorem deficient_log_bounds {n : ℕ} (h : OPN n)
    (nielsen : 10 ≤ n.primeFactors.card)
    (luca : (R n:ℝ) < 2*(n:ℝ)^((17:ℝ)/26)) :
    (DeficientProposal 16 → Real.log n < 1411*Real.log 10) ∧
    (DeficientProposal 17 → Real.log n < 1497*Real.log 10) := by
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hrad := log_radical_bound h.1 luca
  have hk : (10:ℝ) ≤ n.primeFactors.card := by exact_mod_cast nielsen
  constructor
  · intro hc
    exact numeric_log_bound hk hrad (log_proposal_product h hc)
  · intro hc
    have hp := log_proposal_product h hc
    norm_num only [Nat.cast_ofNat] at hp
    have hz : 0 ≤ 17*Real.log 10 := by positivity
    have hb := sharp_log_bound hk h2 hz hrad (by nlinarith [hp])
    have ha := log_two_bound
    linarith

theorem size_of_log_bound {x b : ℝ} {k : ℕ} (hx : 0<x) (hb : 0<b)
    (hlog : Real.log x < k*Real.log b) : x < b^k := by
  apply (Real.log_lt_log_iff hx (pow_pos hb k)).mp
  rwa [Real.log_pow]

theorem multiple_size_bound {n : ℕ} (h : OPN n) (hc : MultipleProposal)
    (luca : (R n:ℝ) < 2*(n:ℝ)^((17:ℝ)/26)) :
    (n:ℝ) < 10^222 := by
  apply (Real.log_lt_log_iff (by exact_mod_cast h.1) (by positivity)).mp
  rw [Real.log_pow]
  exact log_multiple_bound h hc luca

#print axioms strict_exponent
#print axioms sharp_log_bound
#print axioms deficient_log_bounds
#print axioms multiple_size_bound


theorem deficient_sharp_bound {n c : ℕ} (h : OPN n) (hc : DeficientProposal c)
    (nielsen : 10 ≤ n.primeFactors.card)
    (luca : (R n:ℝ) < 2*(n:ℝ)^((17:ℝ)/26)) :
    (n:ℝ)^3 < 2^234*(10^c)^260 := by
  have hp := log_proposal_product h hc
  have h10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hz : 0 ≤ (c:ℝ)*Real.log 10 := mul_nonneg (Nat.cast_nonneg _) h10
  have hb := sharp_log_bound (k:=(n.primeFactors.card:ℝ)) (by exact_mod_cast nielsen) h2 hz
    (log_radical_bound h.1 luca) (by nlinarith [hp])
  have hn : (0:ℝ)<n := by exact_mod_cast h.1
  apply (Real.log_lt_log_iff (pow_pos hn 3) (by positivity : (0:ℝ)<2^234*(10^c)^260)).mp
  simpa [Real.log_mul, Real.log_pow] using hb

theorem multiple_sharp_bound {n : ℕ} (h : OPN n) (hc : MultipleProposal)
    (luca : (R n:ℝ) < 2*(n:ℝ)^((17:ℝ)/26)) :
    (n:ℝ) < 2^78*7^234 := by
  apply (Real.log_lt_log_iff (by exact_mod_cast h.1) (by positivity)).mp
  simpa [Real.log_mul, Real.log_pow] using log_multiple_sharp h hc luca

#print axioms deficient_sharp_bound
#print axioms multiple_sharp_bound

end OddPerfectDenominators

