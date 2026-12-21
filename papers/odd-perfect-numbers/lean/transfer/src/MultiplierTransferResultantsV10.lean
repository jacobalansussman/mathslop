import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
namespace MultiplierTransferResultants
def F (z d p : ℤ) : ℤ := z*(1+p+p^2+p^3+p^4)+d
def R1 (z d T : ℤ) : ℤ := (z+d)*T^4+z*T^3+z*T^2+z*T+z
def B1 (z T p : ℤ) : ℤ :=
 z*((T*p)^3+(T*p)^2+T*p+1+T*((T*p)^2+T*p+1)+T^2*(T*p+1)+T^3)
theorem certificate_k1 (z d T p : ℤ) :
 T^4*F z d p-R1 z d T=(T*p-1)*B1 z T p := by
 unfold F R1 B1
 ring
theorem weighted_resultant_k1 (M E z d T p : ℤ)
 (hF : M∣E*F z d p) (hT : M∣T*p-1) : M∣E*R1 z d T := by
 have he : E*R1 z d T=T^4*(E*F z d p)-E*((T*p-1)*B1 z T p) := by
   have hi := certificate_k1 z d T p
   calc
    E*R1 z d T=E*(T^4*F z d p-(T*p-1)*B1 z T p) := by rw [←hi]; ring
    _=T^4*(E*F z d p)-E*((T*p-1)*B1 z T p) := by ring
 rw [he]
 exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hT _) _)

def T1 (h : ℤ) := h^3+2*h^2+3*h+4
def T2 (h : ℤ) := h^3+3*h^2+6*h+10
def CarryQ (r h z d : ℤ) := - 20*h^4*z + 45*r*h^4*z - 36*r^2*h^4*z + 10*r^3*h^4*z - 20*h^4*d + 45*r*h^4*d - 36*r^2*h^4*d + 10*r^3*h^4*d - 19*h^3*z + 26*r*h^3*z - 10*r^2*h^3*z - 16*h^2*z + 10*r*h^2*z - 10*h*z
theorem third_carry_identity (r h z d : ℤ) :
 R1 z d ((1-r)*h)*(1+4*r+10*r^2)=
 R1 z d h+r*z*T1 h+r^2*z*T2 h+r^3*CarryQ r h z d := by
 unfold R1 T1 T2 CarryQ
 ring
theorem third_carry_divisibility (r h z d : ℤ)
 (hd : r^3∣R1 z d ((1-r)*h)) :
 r^3∣R1 z d h+r*z*T1 h+r^2*z*T2 h := by
 have hm := dvd_mul_of_dvd_left hd (1+4*r+10*r^2)
 have hs := dvd_sub hm (dvd_mul_right (r^3) (CarryQ r h z d))
 rw [third_carry_identity] at hs
 simpa using hs
#print axioms certificate_k1
#print axioms weighted_resultant_k1
#print axioms third_carry_identity
#print axioms third_carry_divisibility
end MultiplierTransferResultants

namespace MultiplierTransferResultants
open Finset ArithmeticFunction
theorem numerator_gt_denominator (m x U D : ℕ) (hm : 0<m) (hD : 0<D)
 (he : U*(x*m)=D*((x+1)*sigma 1 m)) : D<U := by
 have hs : m≤sigma 1 m := by
   rw [sigma_one_apply]
   exact Finset.single_le_sum (fun i hi => Nat.zero_le i) (Nat.mem_divisors.mpr ⟨dvd_rfl,hm.ne'⟩)
 by_contra h
 have hud : U≤D := by omega
 have h1 := Nat.mul_le_mul_right (x*m) hud
 have h2 := Nat.mul_le_mul_left (D*(x+1)) hs
 have h3 := Nat.mul_pos hD hm
 nlinarith
theorem multiplier_prime_divides_sigma (m x U D P : ℕ) (hm : 0<m) (hD : 0<D)
 (hP : P.Prime) (hPx : P∣x) (hUP : U<P)
 (he : U*(x*m)=D*((x+1)*sigma 1 m)) : P∣sigma 1 m := by
 have hdu := numerator_gt_denominator m x U D hm hD he
 have hnotD : ¬P∣D := fun hh => by have := Nat.le_of_dvd hD hh; omega
 have hnotx : ¬P∣x+1 := by
   intro hh
   have h1 : P∣1 := by simpa using Nat.dvd_sub hh hPx
   exact hP.not_dvd_one h1
 have hpbal : P∣D*((x+1)*sigma 1 m) := by
   rw [←he]
   exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hPx m) U
 exact (hP.dvd_mul.mp ((hP.dvd_mul.mp hpbal).resolve_left hnotD)).resolve_left hnotx

theorem prime_dvd_product {α : Type*} [DecidableEq α] (s : Finset α)
 (f : α→ℕ) (P : ℕ) (hP : P.Prime) (hd : P∣∏r∈s,f r) :
 ∃r∈s,P∣f r := by
 induction s using Finset.induction_on with
 | empty => simp [hP.not_dvd_one] at hd
 | @insert a s ha ih =>
   rw [prod_insert ha,hP.dvd_mul] at hd
   rcases hd with h | h
   · exact ⟨a,by simp,h⟩
   · obtain ⟨r,hr,hh⟩ := ih h
     exact ⟨r,by simp [hr],hh⟩
theorem supplier_exists (m x U D P : ℕ) (hm : 0<m) (hD : 0<D)
 (hP : P.Prime) (hPx : P∣x) (hUP : U<P)
 (he : U*(x*m)=D*((x+1)*sigma 1 m)) :
 ∃p∈m.primeFactors,P∣sigma 1 (p^(m.factorization p)) := by
 have hs := multiplier_prime_divides_sigma m x U D P hm hD hP hPx hUP he
 rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm.ne'] at hs
 simp only [Nat.mul_one] at hs
 obtain ⟨p,hp,hd⟩ := prime_dvd_product m.primeFactors
   (fun p => ∑i∈range (m.factorization p+1),p^i) P hP hs
 refine ⟨p,hp,?_⟩
 rwa [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
#print axioms numerator_gt_denominator
#print axioms multiplier_prime_divides_sigma
#print axioms supplier_exists
end MultiplierTransferResultants

namespace MultiplierTransferResultants
open ArithmeticFunction
theorem supplier_data (m x U D P : ℕ) (hm : 0<m) (hD : 0<D) (hsq : IsSquare m)
 (hP : P.Prime) (hPx : P∣x) (hUP : U<P)
 (he : U*(x*m)=D*((x+1)*sigma 1 m)) :
 ∃p a d A : ℕ, p.Prime ∧ 0<a ∧ Even a ∧ 0<d ∧ 0<A ∧
 IsSquare A ∧ p.Coprime A ∧ m=p^a*A ∧ sigma 1 (p^a)=d*P := by
 obtain ⟨p,hp,hd⟩ := supplier_exists m x U D P hm hD hP hPx hUP he
 have hpp := Nat.prime_of_mem_primeFactors hp
 obtain ⟨d,hd⟩ := hd
 have ha := hpp.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hp)
 have hdpos : 0<d := by
   have hpows := sigma_pos 1 (p^m.factorization p) (pow_ne_zero _ hpp.ne_zero)
   rw [hd] at hpows
   by_contra hz
   have : d=0 := by omega
   simp [this] at hpows
 refine ⟨p,m.factorization p,d,ordCompl[p] m,hpp,ha,
   Nat.isSquare_iff_even_factorization.mp hsq p hpp,hdpos,
   Nat.ordCompl_pos p hm.ne',?_,Nat.coprime_ordCompl hpp hm.ne',
   (Nat.ordProj_mul_ordCompl_eq_self m p).symm,by simpa [Nat.mul_comm] using hd⟩
 apply Nat.isSquare_iff_even_factorization.mpr
 intro r hr
 rw [Nat.factorization_ordCompl]
 by_cases hh : r=p
 · subst r
   simp
 · rw [Finsupp.erase_ne hh]
   exact Nat.isSquare_iff_even_factorization.mp hsq r hr
#print axioms supplier_data
end MultiplierTransferResultants
