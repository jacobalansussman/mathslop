import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
open Finset ArithmeticFunction
namespace MultiplierTransfer
theorem geometric_double (q h : ℕ) :
 (∑ i ∈ range (2*h+2), q^i) =
 (1+q^(h+1)) * ∑ i ∈ range (h+1), q^i := by
 rw [show 2*h+2=(h+1)+(h+1) by omega, sum_range_add]
 simp only [pow_add]
 rw [← mul_sum]
 ring

theorem matched_sigma (q h A : ℕ) (hq : q.Prime) (hc : q.Coprime A) :
 sigma 1 (q^(2*h+1)*A) =
 (1+q^(h+1))*sigma 1 (q^h*A) := by
 rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
   isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
   sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq]
 rw [show 2*h+1+1=2*h+2 by omega, geometric_double]
 ring

theorem matched_tau (q h A : ℕ) (hq : q.Prime) (hc : q.Coprime A) :
 sigma 0 (q^(2*h+1)*A) = 2*sigma 0 (q^h*A) := by
 rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
   isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
   sigma_zero_apply_prime_pow hq, sigma_zero_apply_prime_pow hq]
 ring

theorem matched_number (q h A : ℕ) :
 (q^h*A)*q^(h+1)=q^(2*h+1)*A := by
 rw [mul_right_comm, ← pow_add, show h+(h+1)=2*h+1 by omega]

#print axioms geometric_double
#print axioms matched_sigma
#print axioms matched_tau
#print axioms matched_number
def HarmonicDiv (n : ℕ) : Prop := sigma 1 n ∣ n * sigma 0 n

theorem matched_harmonic_iff (q h A : ℕ) (hq : q.Prime) (hc : q.Coprime A) :
 HarmonicDiv (q^(2*h+1)*A) ↔
 (1+q^(h+1))*sigma 1 (q^h*A) ∣
 2*q^(h+1)*((q^h*A)*sigma 0 (q^h*A)) := by
 unfold HarmonicDiv
 rw [matched_sigma q h A hq hc, matched_tau q h A hq hc]
 have hn := matched_number q h A
 rw [← hn]
 congr 1 <;> ring

#print axioms matched_harmonic_iff
theorem normalized_formal_iff (A B G x d S T : ℕ)
 (hG : 0<G) (hS : S=G*B) (hT : T=G*A)
 (hd : 1+x=2*d) (hAB : A.Coprime B) (hdx : d.Coprime x) :
 (1+x)*S ∣ 2*x*T ↔ d ∣ A ∧ B ∣ x := by
 rw [hS, hT, hd]
 have he : 2*d*(G*B) = (2*G)*(d*B) := by ring
 have hf : 2*x*(G*A) = (2*G)*(x*A) := by ring
 rw [he, hf, Nat.mul_dvd_mul_iff_left (Nat.mul_pos (by decide) hG)]
 constructor
 · intro h
   have ha : d ∣ x*A := dvd_trans (dvd_mul_right d B) h
   have hb : B ∣ x*A := dvd_trans (dvd_mul_left B d) h
   exact ⟨hdx.dvd_mul_right.mp (by simpa [Nat.mul_comm] using ha), hAB.symm.dvd_mul_right.mp hb⟩
 · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
   use b*a
   ring
#print axioms normalized_formal_iff
end MultiplierTransfer
