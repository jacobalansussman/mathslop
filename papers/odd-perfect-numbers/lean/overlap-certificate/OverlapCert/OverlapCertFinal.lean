import OverlapCertCanonical100
import OverlapCertCanonical450
import OverlapCertCanonical1000
import OverlapCertCanonical1600
import OverlapCertPartition
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OverlapCert
theorem supportOK100 : SupportOK cert100 := by unfold SupportOK; native_decide

def Test100 (m : ℕ) : Prop := (Nat.gcd (highPart 100 m) (ArithmeticFunction.sigma 1 m))^3 ≤ 2624697*R (highPart 100 m)
theorem criterion100 (m : ℕ) (hm : 0<m) (ho : Odd m)
    (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m) (hI : I m<2)
    (ht : Test100 m) :
    m ≤ 10^16*R m*(D m)^3 := by
  exact test4_m tableOK100 canonicalOK100 finiteOK100 supportOK100
    (by decide) finite100 hm.ne' ho hfour hI 2624697
    (by exact_mod_cast ht) (by decide)
#print axioms criterion100
theorem supportOK450 : SupportOK cert450 := by unfold SupportOK; native_decide

def Test450 (m : ℕ) : Prop := (Nat.gcd (highPart 450 m) (ArithmeticFunction.sigma 1 m))^3 ≤ 46*R (highPart 450 m)
theorem criterion450 (m : ℕ) (hm : 0<m) (ho : Odd m)
    (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m) (hI : I m<2)
    (ht : Test450 m) :
    m ≤ 10^16*R m*(D m)^3 := by
  exact test4_m tableOK450 canonicalOK450 finiteOK450 supportOK450
    (by decide) finite450 hm.ne' ho hfour hI 46
    (by exact_mod_cast ht) (by decide)
#print axioms criterion450
theorem supportOK1000 : SupportOK cert1000 := by unfold SupportOK; native_decide

def Test1000 (m : ℕ) : Prop := (Nat.gcd (highPart 1000 m) (ArithmeticFunction.sigma 1 m))^6*highPart 1000 m ≤ 32067875*(R (highPart 1000 m))^2
theorem criterion1000 (m : ℕ) (hm : 0<m) (ho : Odd m)
    (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m) (hI : I m<2)
    (ht : Test1000 m) :
    m ≤ 10^16*R m*(D m)^3 := by
  exact test5_m tableOK1000 canonicalOK1000 finiteOK1000 supportOK1000
    (by decide) finite1000 hm.ne' ho hfour hI 32067875
    (by exact_mod_cast ht) (by decide)
#print axioms criterion1000
theorem supportOK1600 : SupportOK cert1600 := by unfold SupportOK; native_decide

def Test1600 (m : ℕ) : Prop := (Nat.gcd (highPart 1600 m) (ArithmeticFunction.sigma 1 m))^6*highPart 1600 m ≤ 92*(R (highPart 1600 m))^2
theorem criterion1600 (m : ℕ) (hm : 0<m) (ho : Odd m)
    (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m) (hI : I m<2)
    (ht : Test1600 m) :
    m ≤ 10^16*R m*(D m)^3 := by
  exact test5_m tableOK1600 canonicalOK1600 finiteOK1600 supportOK1600
    (by decide) finite1600 hm.ne' ho hfour hI 92
    (by exact_mod_cast ht) (by decide)
#print axioms criterion1600

theorem four_sufficient_tests (m : ℕ) (hm : 0<m) (ho : Odd m)
    (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m) (hI : I m<2)
    (ht : Test100 m ∨ Test450 m ∨ Test1000 m ∨ Test1600 m) :
    m ≤ 10^16*R m*(D m)^3 := by
  rcases ht with h | h | h | h
  · exact criterion100 m hm ho hfour hI h
  · exact criterion450 m hm ho hfour hI h
  · exact criterion1000 m hm ho hfour hI h
  · exact criterion1600 m hm ho hfour hI h

theorem shared_prime_cutoff450 (m : ℕ) (hm : 0<m) (ho : Odd m)
    (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m) (hI : I m<2)
    (hcommon : ∀ p ∈ (Nat.gcd m (ArithmeticFunction.sigma 1 m)).primeFactors,p≤450) :
    m ≤ 10^16*R m*(D m)^3 := by
  apply criterion450 m hm ho hfour hI
  unfold Test450
  rw [shared_cutoff_gcd 450 hm.ne' hcommon]
  have hr := radical_pos (highPart 450 m)
  simp only [one_pow]
  omega

theorem prime_factor_cutoff1600 (m : ℕ) (hm : 0<m) (ho : Odd m)
    (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m) (hI : I m<2)
    (hprimes : ∀ p ∈ m.primeFactors,p≤1600) :
    m ≤ 10^16*R m*(D m)^3 := by
  apply criterion1600 m hm ho hfour hI
  have ht := highPart_eq_one 1600 m hprimes
  norm_num [Test1600,ht,R]

#print axioms four_sufficient_tests
#print axioms shared_prime_cutoff450
#print axioms prime_factor_cutoff1600
#check four_sufficient_tests
#check shared_prime_cutoff450
#check prime_factor_cutoff1600
end OverlapCert
