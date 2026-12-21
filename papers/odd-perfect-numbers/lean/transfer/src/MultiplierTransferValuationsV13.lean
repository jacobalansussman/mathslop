import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
namespace MultiplierTransferCertificates
def RA21 (p T z d : ℤ) : ℤ := (-1)*p*T*z + (-1)*T*z + (-1)*z
def RB21 (p T z d : ℤ) : ℤ := 1*T^2
def RR21 (T z d : ℤ) : ℤ := 1*T^2*z + 1*T^2*d + 1*T*z + 1*z
set_option maxHeartbeats 2000000 in
theorem certificate21 (p T z d : ℤ) :
 RR21 T z d = RA21 p T z d*(T*p^1-1)+RB21 p T z d*(1*p^2*z + 1*p*z + 1*z + 1*d) := by
 unfold RR21 RA21 RB21
 ring
#print axioms certificate21
def RA22 (p T z d : ℤ) : ℤ := 1*p*T*z^2 + (-1)*T*z*d + (-1)*z^2
def RB22 (p T z d : ℤ) : ℤ := (-1)*p*T^2*z + 1*T^2*z + 1*T^2*d + 1*T*z
def RR22 (T z d : ℤ) : ℤ := 1*T^2*z^2 + 2*T^2*z*d + 1*T^2*d^2 + 1*T*z^2 + 2*T*z*d + 1*z^2
set_option maxHeartbeats 2000000 in
theorem certificate22 (p T z d : ℤ) :
 RR22 T z d = RA22 p T z d*(T*p^2-1)+RB22 p T z d*(1*p^2*z + 1*p*z + 1*z + 1*d) := by
 unfold RR22 RA22 RB22
 ring
#print axioms certificate22
def RA41 (p T z d : ℤ) : ℤ := (-1)*p^3*T^3*z + (-1)*p^2*T^3*z + (-1)*p^2*T^2*z + (-1)*p*T^3*z + (-1)*p*T^2*z + (-1)*p*T*z + (-1)*T^3*z + (-1)*T^2*z + (-1)*T*z + (-1)*z
def RB41 (p T z d : ℤ) : ℤ := 1*T^4
def RR41 (T z d : ℤ) : ℤ := 1*T^4*z + 1*T^4*d + 1*T^3*z + 1*T^2*z + 1*T*z + 1*z
set_option maxHeartbeats 2000000 in
theorem certificate41 (p T z d : ℤ) :
 RR41 T z d = RA41 p T z d*(T*p^1-1)+RB41 p T z d*(1*p^4*z + 1*p^3*z + 1*p^2*z + 1*p*z + 1*z + 1*d) := by
 unfold RR41 RA41 RB41
 ring
#print axioms certificate41
def RA42 (p T z d : ℤ) : ℤ := 1*p^3*T^3*z^2 + 1*p^3*T^2*z^2 + (-1)*p^2*T^3*z*d + (-1)*p^2*T*z^2 + (-1)*p*T^3*z*d + 1*p*T^2*z^2 + (-1)*T^3*z*d + (-1)*T^2*z*d + (-1)*T*z^2 + (-1)*z^2
def RB42 (p T z d : ℤ) : ℤ := (-1)*p*T^4*z + (-1)*p*T^3*z + 1*T^4*z + 1*T^4*d + 1*T^3*z + 1*T^2*z
def RR42 (T z d : ℤ) : ℤ := 1*T^4*z^2 + 2*T^4*z*d + 1*T^4*d^2 + 1*T^3*z^2 + 2*T^3*z*d + 1*T^2*z^2 + 2*T^2*z*d + 1*T*z^2 + 1*z^2
set_option maxHeartbeats 2000000 in
theorem certificate42 (p T z d : ℤ) :
 RR42 T z d = RA42 p T z d*(T*p^2-1)+RB42 p T z d*(1*p^4*z + 1*p^3*z + 1*p^2*z + 1*p*z + 1*z + 1*d) := by
 unfold RR42 RA42 RB42
 ring
#print axioms certificate42
def RA43 (p T z d : ℤ) : ℤ := 1*p^3*T^3*z^2*d + (-1)*p^3*T^2*z^3 + (-1)*p^3*T*z^3 + 1*p^2*T^3*z^3 + 2*p^2*T^3*z^2*d + 1*p^2*T^2*z^2*d + (-1)*p*T^3*z*d^2 + (-1)*p*T^2*z^3 + (-1)*p*T^2*z^2*d + (-1)*T^3*z*d^2 + (-1)*T^2*z^3 + (-1)*T*z^3 + (-1)*z^3
def RB43 (p T z d : ℤ) : ℤ := (-1)*p^2*T^4*z*d + 1*p^2*T^3*z^2 + 1*p^2*T^2*z^2 + (-1)*p*T^4*z^2 + (-1)*p*T^4*z*d + (-1)*p*T^3*z^2 + (-1)*p*T^3*z*d + (-1)*p*T^2*z^2 + 1*T^4*z^2 + 2*T^4*z*d + 1*T^4*d^2 + 1*T^3*z^2 + 2*T^3*z*d
def RR43 (T z d : ℤ) : ℤ := 1*T^4*z^3 + 3*T^4*z^2*d + 3*T^4*z*d^2 + 1*T^4*d^3 + 1*T^3*z^3 + 3*T^3*z^2*d + 3*T^3*z*d^2 + 1*T^2*z^3 + 1*T*z^3 + 1*z^3
set_option maxHeartbeats 2000000 in
theorem certificate43 (p T z d : ℤ) :
 RR43 T z d = RA43 p T z d*(T*p^3-1)+RB43 p T z d*(1*p^4*z + 1*p^3*z + 1*p^2*z + 1*p*z + 1*z + 1*d) := by
 unfold RR43 RA43 RB43
 ring
#print axioms certificate43
def RA44 (p T z d : ℤ) : ℤ := 1*p^3*T^3*z^2*d^2 + 2*p^3*T^2*z^3*d + 1*p^3*T*z^4 + 1*p^2*T^3*z^3*d + 2*p^2*T^3*z^2*d^2 + 1*p^2*T^2*z^4 + 3*p^2*T^2*z^3*d + 1*p^2*T*z^4 + 1*p*T^3*z^4 + 3*p*T^3*z^3*d + 3*p*T^3*z^2*d^2 + 1*p*T^2*z^4 + 3*p*T^2*z^3*d + 1*p*T*z^4 + (-1)*T^3*z*d^3 + (-3)*T^2*z^2*d^2 + (-3)*T*z^3*d + (-1)*z^4
def RB44 (p T z d : ℤ) : ℤ := (-1)*p^3*T^4*z*d^2 + (-2)*p^3*T^3*z^2*d + (-1)*p^3*T^2*z^3 + (-1)*p^2*T^4*z^2*d + (-1)*p^2*T^4*z*d^2 + (-1)*p^2*T^3*z^3 + (-1)*p^2*T^3*z^2*d + (-1)*p*T^4*z^3 + (-2)*p*T^4*z^2*d + (-1)*p*T^4*z*d^2 + 1*T^4*z^3 + 3*T^4*z^2*d + 3*T^4*z*d^2 + 1*T^4*d^3 + 1*T^3*z^3 + 3*T^3*z^2*d + 3*T^3*z*d^2 + 1*T^2*z^3 + 3*T^2*z^2*d + 1*T*z^3
def RR44 (T z d : ℤ) : ℤ := 1*T^4*z^4 + 4*T^4*z^3*d + 6*T^4*z^2*d^2 + 4*T^4*z*d^3 + 1*T^4*d^4 + 1*T^3*z^4 + 4*T^3*z^3*d + 6*T^3*z^2*d^2 + 4*T^3*z*d^3 + 1*T^2*z^4 + 4*T^2*z^3*d + 6*T^2*z^2*d^2 + 1*T*z^4 + 4*T*z^3*d + 1*z^4
set_option maxHeartbeats 2000000 in
theorem certificate44 (p T z d : ℤ) :
 RR44 T z d = RA44 p T z d*(T*p^4-1)+RB44 p T z d*(1*p^4*z + 1*p^3*z + 1*p^2*z + 1*p*z + 1*z + 1*d) := by
 unfold RR44 RA44 RB44
 ring
#print axioms certificate44
end MultiplierTransferCertificates

namespace MultiplierTransferCertificates
theorem weighted_certificate (M E R A B G F : ℤ) (he : R=A*G+B*F)
 (hG : M∣G) (hF : M∣E*F) : M∣E*R := by
 rw [he, mul_add]
 exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hG A) E) (by
   simpa [mul_assoc,mul_comm,mul_left_comm] using dvd_mul_of_dvd_left hF B)
theorem weighted21 (M E p T z d : ℤ)
 (hG : M∣T*p^1-1) (hF : M∣E*(z*(1+p+p^2)+d)) : M∣E*RR21 T z d := by
 apply weighted_certificate M E _ _ _ _ _ (certificate21 p T z d) hG
 convert hF using 1 <;> ring
#print axioms weighted21
theorem weighted22 (M E p T z d : ℤ)
 (hG : M∣T*p^2-1) (hF : M∣E*(z*(1+p+p^2)+d)) : M∣E*RR22 T z d := by
 apply weighted_certificate M E _ _ _ _ _ (certificate22 p T z d) hG
 convert hF using 1 <;> ring
#print axioms weighted22
theorem weighted41 (M E p T z d : ℤ)
 (hG : M∣T*p^1-1) (hF : M∣E*(z*(1+p+p^2+p^3+p^4)+d)) : M∣E*RR41 T z d := by
 apply weighted_certificate M E _ _ _ _ _ (certificate41 p T z d) hG
 convert hF using 1 <;> ring
#print axioms weighted41
theorem weighted42 (M E p T z d : ℤ)
 (hG : M∣T*p^2-1) (hF : M∣E*(z*(1+p+p^2+p^3+p^4)+d)) : M∣E*RR42 T z d := by
 apply weighted_certificate M E _ _ _ _ _ (certificate42 p T z d) hG
 convert hF using 1 <;> ring
#print axioms weighted42
theorem weighted43 (M E p T z d : ℤ)
 (hG : M∣T*p^3-1) (hF : M∣E*(z*(1+p+p^2+p^3+p^4)+d)) : M∣E*RR43 T z d := by
 apply weighted_certificate M E _ _ _ _ _ (certificate43 p T z d) hG
 convert hF using 1 <;> ring
#print axioms weighted43
theorem weighted44 (M E p T z d : ℤ)
 (hG : M∣T*p^4-1) (hF : M∣E*(z*(1+p+p^2+p^3+p^4)+d)) : M∣E*RR44 T z d := by
 apply weighted_certificate M E _ _ _ _ _ (certificate44 p T z d) hG
 convert hF using 1 <;> ring
#print axioms weighted44
theorem table41 (T z d : ℤ) : RR41 T z d=(z+d)*T^4+z*T^3+z*T^2+z*T+z := by unfold RR41; ring
#print axioms table41
theorem table42 (T z d : ℤ) : RR42 T z d=(z+d)^2*T^4+((z+d)^2-d^2)*T^3+((z+d)^2-d^2)*T^2+z^2*T+z^2 := by unfold RR42; ring
#print axioms table42
theorem table43 (T z d : ℤ) : RR43 T z d=(z+d)^3*T^4+((z+d)^3-d^3)*T^3+z^3*T^2+z^3*T+z^3 := by unfold RR43; ring
#print axioms table43
theorem table44 (T z d : ℤ) : RR44 T z d=(z+d)^4*T^4+((z+d)^4-d^4)*T^3+z^2*(6*d^2+4*d*z+z^2)*T^2+z^3*(4*d+z)*T+z^4 := by unfold RR44; ring
#print axioms table44
end MultiplierTransferCertificates

namespace MultiplierTransferCertificates
theorem supplier_resultant21 (r h e E p z d : ℤ) (v : ℕ)
(hc : IsCoprime r h) (he : e=h*E)
(hgeo : (1-r)*h*p^1=1-r^(v+1))
(hbal : r^v∣e*(z*(1+p+p^2)+d)) : r^v∣E*RR21 ((1-r)*h) z d := by
 apply weighted21
 · use -r
   rw [hgeo,pow_succ]
   ring
 · apply (hc.pow_left : IsCoprime (r^v) h).dvd_of_dvd_mul_left
   simpa only [he,mul_assoc] using hbal
#print axioms supplier_resultant21
theorem supplier_resultant22 (r h e E p z d : ℤ) (v : ℕ)
(hc : IsCoprime r h) (he : e=h*E)
(hgeo : (1-r)*h*p^2=1-r^(v+1))
(hbal : r^v∣e*(z*(1+p+p^2)+d)) : r^v∣E*RR22 ((1-r)*h) z d := by
 apply weighted22
 · use -r
   rw [hgeo,pow_succ]
   ring
 · apply (hc.pow_left : IsCoprime (r^v) h).dvd_of_dvd_mul_left
   simpa only [he,mul_assoc] using hbal
#print axioms supplier_resultant22
theorem supplier_resultant41 (r h e E p z d : ℤ) (v : ℕ)
(hc : IsCoprime r h) (he : e=h*E)
(hgeo : (1-r)*h*p^1=1-r^(v+1))
(hbal : r^v∣e*(z*(1+p+p^2+p^3+p^4)+d)) : r^v∣E*RR41 ((1-r)*h) z d := by
 apply weighted41
 · use -r
   rw [hgeo,pow_succ]
   ring
 · apply (hc.pow_left : IsCoprime (r^v) h).dvd_of_dvd_mul_left
   simpa only [he,mul_assoc] using hbal
#print axioms supplier_resultant41
theorem supplier_resultant42 (r h e E p z d : ℤ) (v : ℕ)
(hc : IsCoprime r h) (he : e=h*E)
(hgeo : (1-r)*h*p^2=1-r^(v+1))
(hbal : r^v∣e*(z*(1+p+p^2+p^3+p^4)+d)) : r^v∣E*RR42 ((1-r)*h) z d := by
 apply weighted42
 · use -r
   rw [hgeo,pow_succ]
   ring
 · apply (hc.pow_left : IsCoprime (r^v) h).dvd_of_dvd_mul_left
   simpa only [he,mul_assoc] using hbal
#print axioms supplier_resultant42
theorem supplier_resultant43 (r h e E p z d : ℤ) (v : ℕ)
(hc : IsCoprime r h) (he : e=h*E)
(hgeo : (1-r)*h*p^3=1-r^(v+1))
(hbal : r^v∣e*(z*(1+p+p^2+p^3+p^4)+d)) : r^v∣E*RR43 ((1-r)*h) z d := by
 apply weighted43
 · use -r
   rw [hgeo,pow_succ]
   ring
 · apply (hc.pow_left : IsCoprime (r^v) h).dvd_of_dvd_mul_left
   simpa only [he,mul_assoc] using hbal
#print axioms supplier_resultant43
theorem supplier_resultant44 (r h e E p z d : ℤ) (v : ℕ)
(hc : IsCoprime r h) (he : e=h*E)
(hgeo : (1-r)*h*p^4=1-r^(v+1))
(hbal : r^v∣e*(z*(1+p+p^2+p^3+p^4)+d)) : r^v∣E*RR44 ((1-r)*h) z d := by
 apply weighted44
 · use -r
   rw [hgeo,pow_succ]
   ring
 · apply (hc.pow_left : IsCoprime (r^v) h).dvd_of_dvd_mul_left
   simpa only [he,mul_assoc] using hbal
#print axioms supplier_resultant44
theorem cancel_exact_valuation (r e0 R : ℤ) (v ν : ℕ)
 (hr : r≠0) (hv : ν≤v) (hc : IsCoprime r e0)
 (hd : r^v∣(r^ν*e0)*R) : r^(v-ν)∣R := by
 apply (hc.pow_left : IsCoprime (r^(v-ν)) e0).dvd_of_dvd_mul_left
 obtain ⟨k,hk⟩ := hd
 refine ⟨k,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero ν hr)
 calc
  r^ν*(e0*R)=(r^ν*e0)*R := by ring
  _=r^v*k := hk
  _=r^ν*(r^(v-ν)*k) := by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hv]
#print axioms cancel_exact_valuation
end MultiplierTransferCertificates
