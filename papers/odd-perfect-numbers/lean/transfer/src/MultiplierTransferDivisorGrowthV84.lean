import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.Coprime.Lemmas
namespace MultiplierTransferDivisorGrowth
open Nat Finset ArithmeticFunction
theorem power_mono (K a b : ℕ) (hK : 1≤K) (hab : a≤b) : K^a≤K^b := by
 calc
  K^a=K^a*1 := by ring
  _≤K^a*K^(b-a) := Nat.mul_le_mul_left _ (one_le_pow₀ hK)
  _=K^b := by rw [←pow_add,Nat.add_sub_of_le hab]
theorem successor_le_binary (a : ℕ) : a+1≤2^a := by
 induction a with
 | zero => simp
 | succ a ih =>
   rw [pow_succ]
   have hh : 1≤2^a := one_le_pow₀ (by omega)
   omega

theorem local_subpower (a k p : ℕ) (hk : 0<k) (hp : 2≤p) :
 (a+1)^k≤(if p<2^k then k^k else 1)*p^a := by
 by_cases hsmall : p<2^k
 · rw [if_pos hsmall]
   have hr := Nat.mod_lt a hk
   have he := Nat.mod_add_div a k
   have ha : a+1≤k*(a/k+1) := by nlinarith
   calc
    (a+1)^k≤(k*(a/k+1))^k := Nat.pow_le_pow_left ha k
    _=k^k*(a/k+1)^k := by rw [mul_pow]
    _≤k^k*(2^(a/k))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (successor_le_binary (a/k)) k)
    _=k^k*2^((a/k)*k) := by rw [pow_mul]
    _≤k^k*2^a := Nat.mul_le_mul_left _ (power_mono 2 _ _ (by omega) (Nat.div_mul_le_self a k))
    _≤k^k*p^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp a)
 · rw [if_neg hsmall,one_mul]
   calc
    (a+1)^k≤(2^a)^k := Nat.pow_le_pow_left (successor_le_binary a) k
    _=(2^k)^a := by rw [←pow_mul,←pow_mul]; congr 1; ring
    _≤p^a := Nat.pow_le_pow_left (by omega) a
#print axioms local_subpower

def divisorGrowthConstant (k : ℕ) : ℕ := (k^k)^(2^k)

theorem divisor_count_subpower (n k : ℕ) (hn : 0<n) (hk : 0<k) :
 (sigma 0 n)^k≤divisorGrowthConstant k*n := by
 let s:=n.primeFactors
 have htau : sigma 0 n=∏p∈s,(n.factorization p+1) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
  simp [s]
 have hprod : (sigma 0 n)^k≤(∏p∈s,if p<2^k then k^k else 1)*n := by
  calc
   (sigma 0 n)^k=(∏p∈s,(n.factorization p+1)^k) := by rw [htau,Finset.prod_pow]
   _≤∏p∈s,((if p<2^k then k^k else 1)*p^(n.factorization p)) := by
    apply Finset.prod_le_prod
    intro p hp
    exact local_subpower _ _ _ hk (Nat.prime_of_mem_primeFactors hp).two_le
   _=(∏p∈s,if p<2^k then k^k else 1)*n := by
    rw [Finset.prod_mul_distrib]
    rw [←Nat.prod_primeFactors_pow_factorization hn.ne']
 have hcard : (s.filter (fun p=>p<2^k)).card≤2^k := by
  calc
   (s.filter (fun p=>p<2^k)).card≤(Finset.range (2^k)).card := by
    apply Finset.card_le_card
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
   _=2^k := Finset.card_range _
 have hconst : (∏p∈s,if p<2^k then k^k else 1)≤divisorGrowthConstant k := by
  rw [←Finset.prod_filter]
  simp only [Finset.prod_const]
  exact power_mono (k^k) _ _ (one_le_pow₀ hk) hcard
 exact hprod.trans (Nat.mul_le_mul_right n hconst)
#print axioms divisor_count_subpower
end MultiplierTransferDivisorGrowth
