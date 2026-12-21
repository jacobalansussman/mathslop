import MultiplierTransferCubicSupplierV90
namespace MultiplierTransferCubic
open Nat Finset ArithmeticFunction MultiplierTransfer
theorem odd_sigma_euler_exponents (n : ℕ) (hn : 0<n) (ho : n%2=1) (hmod : sigma 1 n%4=2) :
 ∃ q∈n.primeFactors, q%4=1 ∧ n.factorization q%4=1 ∧
 ∀ r∈n.primeFactors, r≠q → n.factorization r%2=0 := by
 rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne'] at hmod
 simp only [Nat.mul_one] at hmod
 obtain ⟨q,hq,hqg,hr⟩ := product_classification n.primeFactors
   (fun r => ∑ i∈Finset.range (n.factorization r+1), r^i) hmod
 have hqo := odd_primeFactor n q ho hq
 have hg := odd_geom_mod4 q (n.factorization q) hqo
 have hqe : q%4=1 ∧ n.factorization q%4=1 := by
   split_ifs at hg <;> omega
 refine ⟨q,hq,hqe.1,hqe.2,?_⟩
 intro r hrr hne
 have hrmod := hr r hrr hne
 have hrg := odd_geom_mod4 r (n.factorization r) (odd_primeFactor n r ho hrr)
 split_ifs at hrg <;> omega
#print axioms odd_sigma_euler_exponents
theorem odd_sigma_simple_prime_complement_square (N P : ℕ)
 (hN : 0<N) (hOdd : N%2=1) (hmod : sigma 1 N%4=2)
 (hP : P.Prime) (hPN : P∣N) (hval : N.factorization P=1) :
 IsSquare (ordCompl[P] N) := by
 obtain ⟨q,hq,hqmod,hqval,hothers⟩ := odd_sigma_euler_exponents N hN hOdd hmod
 have hPmem : P∈N.primeFactors := Nat.mem_primeFactors.mpr ⟨hP,hPN,hN.ne'⟩
 have hPeq : P=q := by
  by_contra hne
  have hh := hothers P hPmem hne
  rw [hval] at hh
  omega
 subst q
 apply Nat.isSquare_iff_even_factorization.mpr
 intro r hr
 rw [Nat.factorization_ordCompl]
 by_cases heq : r=P
 · subst r
   simp
 · rw [Finsupp.erase_ne heq]
   by_cases hrmem : r∈N.primeFactors
   · have hh := hothers r hrmem heq
     exact ⟨N.factorization r/2,by omega⟩
   · have hnd : ¬r∣N := by
      intro hd
      exact hrmem (Nat.mem_primeFactors.mpr ⟨hr,hd,hN.ne'⟩)
     rw [Nat.factorization_eq_zero_of_not_dvd hnd]
     exact ⟨0,by omega⟩
#print axioms odd_sigma_simple_prime_complement_square
end MultiplierTransferCubic

namespace MultiplierTransferCubic
open Nat Finset ArithmeticFunction
open MultiplierTransferGlobal MultiplierTransferRadical MultiplierTransferCorollaries

theorem reduced_numerator_positive (n : ℕ) (hn : 0<n) : 0<reducedNumerator n := by
 have hs := sigma_pos 1 n hn.ne'
 rw [←numerator_factor n] at hs
 by_contra hh
 have hz : reducedNumerator n=0 := Nat.eq_zero_of_not_pos hh
 rw [hz,mul_zero] at hs
 omega

theorem reduced_sigma_balance (n : ℕ) (hn : 0<n) :
 reducedNumerator n*n=reducedDenominator n*sigma 1 n := by
 have hh := canonical_multiplier_equation n (sigma 1 n) n hn (by ring)
 nlinarith only [hh]

theorem reduced_deficiency (n : ℕ) (hn : 0<n) (hd : sigma 1 n<2*n) :
 reducedNumerator n<2*reducedDenominator n := by
 have hg := shared_positive n hn
 have hcmp : sharedGcd n*reducedNumerator n<2*(sharedGcd n*reducedDenominator n) := by
  rw [numerator_factor,denominator_factor]
  exact hd
 by_contra hh
 have hle : 2*reducedDenominator n≤reducedNumerator n := by omega
 have hm := Nat.mul_le_mul_left (sharedGcd n) hle
 nlinarith only [hcmp,hm]

theorem reduced_denominator_dvd_self (n : ℕ) : reducedDenominator n∣n := by
 refine ⟨sharedGcd n,?_⟩
 calc
  n=sharedGcd n*reducedDenominator n := (denominator_factor n).symm
  _=reducedDenominator n*sharedGcd n := Nat.mul_comm _ _

theorem reduced_denominator_le_numerator (n : ℕ) (hn : 0<n) :
 reducedDenominator n≤reducedNumerator n :=
 Nat.div_le_div_right (positive_self_le_sigma n hn)
#print axioms reduced_sigma_balance
#print axioms reduced_deficiency

theorem simple_prime_sigma (n P : ℕ) (hn : 0<n) (hP : P.Prime)
 (hv : n.factorization P=1) :
 n=P*(ordCompl[P] n) ∧ sigma 1 n=(P+1)*sigma 1 (ordCompl[P] n) := by
 have he : P*(ordCompl[P] n)=n := by
  calc
   P*(ordCompl[P] n)=P^(n.factorization P)*(ordCompl[P] n) := by rw [hv,pow_one]
   _=n := Nat.ordProj_mul_ordCompl_eq_self n P
 have hsig : sigma 1 n=(P+1)*sigma 1 (ordCompl[P] n) := by
  calc
   sigma 1 n=sigma 1 (P^1)*sigma 1 (ordCompl[P] n) := by
    rw [←isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hP hn.ne').pow_left 1)]
    simpa using congrArg (sigma 1) he.symm
   _=(P+1)*sigma 1 (ordCompl[P] n) := by
    rw [sigma_one_apply_prime_pow hP]
    simp [Finset.sum_range_succ,add_comm]
 exact ⟨he.symm,hsig⟩
#print axioms simple_prime_sigma

theorem simple_prime_sigma_two_mod_four (n P : ℕ) (hn : 0<n) (ho : n%2=1)
 (hP : P.Prime) (hPn : P∣n) (hv : n.factorization P=1)
 (h4 : ¬4∣sigma 1 n) : sigma 1 n%4=2 := by
 have hPo := odd_divisor_mod_two n P ho hPn
 have hPe : 2∣P+1 := by omega
 have hsig := (simple_prime_sigma n P hn hP hv).2
 have h2 : 2∣sigma 1 n := by rw [hsig]; exact dvd_mul_of_dvd_left hPe _
 have hmod := Nat.mod_eq_zero_of_dvd h2
 have hmod4 : sigma 1 n%4≠0 := fun hh => h4 (Nat.dvd_of_mod_eq_zero hh)
 omega
#print axioms simple_prime_sigma_two_mod_four

theorem denominator_in_simple_complement (n P : ℕ) (hn : 0<n) (hP : P.Prime)
 (hv : n.factorization P=1) (hUP : reducedNumerator n<P) :
 reducedDenominator n∣ordCompl[P] n := by
 have hD := denominator_positive n hn
 have hDU := reduced_denominator_le_numerator n hn
 have hc : P.Coprime (reducedDenominator n) := hP.coprime_iff_not_dvd.mpr
  (Nat.not_dvd_of_pos_of_lt hD (by omega))
 have hd := reduced_denominator_dvd_self n
 have hd1 : reducedDenominator n∣P*(ordCompl[P] n) := by
  rw [←(simple_prime_sigma n P hn hP hv).1]
  exact hd
 exact hc.symm.dvd_of_dvd_mul_left hd1
#print axioms denominator_in_simple_complement

theorem prime_failure_denominator (n P D : ℕ) (hn : 0<n) (hP : P.Prime) (hPn : P∣n)
 (hf : radical n*D^3≤n) : P*D^3≤n := by
 have hr := rad_dvd_of_dvd hn.ne' hPn
 have hrP : radical P=P := by simpa using rad_prime_pow hP (by decide : (1:ℕ)≠0)
 rw [hrP] at hr
 exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd (rad_pos n) hr)).trans hf
#print axioms prime_failure_denominator

theorem small_prime_cubic_bound (n P U D : ℕ) (hP : 1≤P) (hPU : P≤U)
 (hdef : U≤2*D) (hf : P*D^3≤n) : P^8≤8^3*n^3 := by
 have hp := Nat.pow_le_pow_left (hPU.trans hdef) 3
 have hh : P^4≤8*n := by
  calc
   P^4=P*P^3 := by ring
   _≤P*(2*D)^3 := Nat.mul_le_mul_left _ hp
   _=8*(P*D^3) := by ring
   _≤8*n := Nat.mul_le_mul_left _ hf
 exact exponent_transfer_eighths P n 8 4 1 hP (by omega) (by omega) (by omega) (by simpa using hh)
#print axioms small_prime_cubic_bound

theorem repeated_prime_cubic_bound (n P U D j A : ℕ)
 (hP : P.Prime) (hA : 0<A) (hD : 0<D) (hc : P.Coprime A)
 (hn : n=P^j*A) (hj : 2≤j) (hb : U*n=D*sigma 1 n)
 (hdef : U≤2*D) (hf : P*D^3≤n) : P^8≤8^3*n^3 := by
 have hp:=component_power_bound n U D P j A hP hA hD hc hn hb
 have hp4 : P^4≤2*D*n := by
  calc
   P^4≤P^(2*j) := natural_power_mono P _ _ hP.one_le (by omega)
   _≤U*n := hp
   _≤2*D*n := Nat.mul_le_mul_right _ hdef
 have hp13 : P^13≤8*n^4 := by
  calc
   P^13=P*(P^4)^3 := by ring
   _≤P*(2*D*n)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp4 3)
   _=8*n^3*(P*D^3) := by ring
   _≤8*n^3*n := Nat.mul_le_mul_left _ hf
   _=8*n^4 := by ring
 exact exponent_transfer_eighths P n 8 13 4 hP.one_le (by omega) (by omega) (by omega) hp13
#print axioms repeated_prime_cubic_bound
end MultiplierTransferCubic
