import OverlapFromPrimePowers
import OverlapDeltaOne
open scoped BigOperators
open OddPerfectABC OddPerfectDenominators
namespace OverlapElementary
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem denominator_pos {n : ℕ} (hn : 0<n) : 0<D n :=
  Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hn)

theorem two_prime_powers {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : p%2=1) (hqo : q%2=1) (hpq : p<q) (ha : 0<a) (hb : 0<b) :
    p^a*q^b < R (p^a*q^b)*(D (p^a*q^b))^3 := by
  have hf := (pairOfPrimePowers p q a b hp hq hpo hqo hpq ha hb).all_branches
  rw [← prime_power_value p q a b hp hq hpo hqo hpq ha hb] at hf
  have hr : (0:ℝ)<R (p^a*q^b) := Nat.cast_pos.mpr (radical_pos _)
  have hd : (0:ℝ)<D (p^a*q^b) := Nat.cast_pos.mpr (denominator_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)))
  rw [div_lt_one (by positivity : (0:ℝ)<(R (p^a*q^b):ℝ)*(D (p^a*q^b):ℝ)^3)] at hf
  exact_mod_cast hf

theorem prime_power_denominator {p a : ℕ} (hp : p.Prime) : D (p^a)=p^a := by
  have hs : S (p^a)=g p a := by simp [S,ArithmeticFunction.sigma_apply_prime_pow hp,g]
  rw [D,hs,((g_coprime hp).pow_left a).gcd_eq_one,Nat.div_one]

theorem one_prime_power {p a : ℕ} (hp : p.Prime) (ha : 0<a) :
    p^a < R (p^a)*(D (p^a))^3 := by
  rw [radical_prime_pow hp ha.ne',prime_power_denominator hp]
  have hx : 0<p^a := pow_pos hp.pos _
  have hx2 : p^a≤p^a*p^a := Nat.le_mul_self _
  have hx3 : p^a≤(p^a)^3 := by nlinarith only [hx2,Nat.mul_le_mul_left (p^a) hx2]
  nlinarith only [hx3,Nat.mul_le_mul_right ((p^a)^3) hp.two_le,pow_pos hx 3]

/-- The page 2 theorem, with actual radical and reduced-denominator definitions. -/
theorem at_most_two_primes {n : ℕ} (hn : 1<n) (ho : Odd n)
    (hc : n.primeFactors.card≤2) : n<R n*(D n)^3 := by
  have hn0 : n≠0 := by omega
  have hnon : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  have hcardpos := Finset.card_pos.mpr hnon
  have hodd : ¬2 ∣ n := by obtain ⟨k,hk⟩ := ho; omega
  have pdata p (hp : p∈n.primeFactors) : p.Prime ∧ p%2=1 ∧ 0<n.factorization p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    have hp2 : ¬2 ∣ p := fun hh => hodd (hh.trans hpdvd)
    exact ⟨hprime,by omega,hprime.factorization_pos_of_dvd hn0 hpdvd⟩
  by_cases hc1 : n.primeFactors.card=1
  · obtain ⟨p,hs⟩ := Finset.card_eq_one.mp hc1
    have hmem : p∈n.primeFactors := by rw [hs]; simp
    have hd := pdata p hmem
    have he := Nat.prod_primeFactors_pow_factorization hn0
    rw [hs,Finset.prod_singleton] at he
    simpa only [← he] using one_prime_power hd.1 hd.2.2
  · have hc2 : n.primeFactors.card=2 := by omega
    obtain ⟨p,q,hpq,hs⟩ := Finset.card_eq_two.mp hc2
    have hpmem : p∈n.primeFactors := by rw [hs]; simp
    have hqmem : q∈n.primeFactors := by rw [hs]; simp
    have hpd := pdata p hpmem
    have hqd := pdata q hqmem
    have he := Nat.prod_primeFactors_pow_factorization hn0
    rw [hs,Finset.prod_pair hpq] at he
    rcases lt_or_gt_of_ne hpq with hpql | hqpl
    · simpa only [← he] using two_prime_powers hpd.1 hqd.1 hpd.2.1 hqd.2.1 hpql hpd.2.2 hqd.2.2
    · have he' : n=q^n.factorization q*p^n.factorization p := he.trans (mul_comm _ _)
      simpa only [← he'] using two_prime_powers hqd.1 hpd.1 hqd.2.1 hpd.2.1 hqpl hqd.2.2 hpd.2.2

theorem F_lt_one {n : ℕ} (hn : 1<n) (ho : Odd n)
    (hc : n.primeFactors.card≤2) : F n<1 := by
  have hr : (0:ℚ)<R n := Nat.cast_pos.mpr (radical_pos n)
  have hd : (0:ℚ)<D n := Nat.cast_pos.mpr (denominator_pos (by omega))
  rw [F,div_lt_one (by positivity : (0:ℚ)<(R n:ℚ)*(D n:ℚ)^3)]
  exact_mod_cast at_most_two_primes hn ho hc

theorem F_le_one {n : ℕ} (hn : 0<n) (ho : Odd n)
    (hc : n.primeFactors.card≤2) : F n≤1 := by
  by_cases hn1 : n=1
  · subst n
    norm_num [F,R,D,S,ArithmeticFunction.sigma_one_apply]
  · exact (F_lt_one (by omega) ho hc).le

#print axioms two_prime_powers
#print axioms one_prime_power
#print axioms at_most_two_primes
#print axioms F_lt_one
#print axioms F_le_one
end OverlapElementary
