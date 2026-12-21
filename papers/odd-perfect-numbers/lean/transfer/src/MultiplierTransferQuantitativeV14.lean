import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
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

namespace MultiplierTransferCertificates
theorem quartic_upper (h B c0 c1 c2 c3 c4 : ℤ) (hh : 1≤h) (hB : 0≤B)
 (h0 : c0≤B) (h1 : c1≤B) (h2 : c2≤B) (h3 : c3≤B) (h4 : c4≤B) :
 c4*h^4+c3*h^3+c2*h^2+c1*h+c0≤5*B*h^4 := by
 have hh0 : 0≤h := by omega
 have a : 1≤h^2 := by nlinarith
 have b : h≤h^2 := by nlinarith
 have c : h^2≤h^3 := by nlinarith [mul_nonneg (by omega : 0≤h-1) (sq_nonneg h)]
 have d : h^3≤h^4 := by nlinarith [mul_nonneg (by omega : 0≤h-1) (pow_nonneg hh0 3)]
 have b0 := h0.trans (by nlinarith [mul_nonneg hB (show 0≤h^4-1 by nlinarith)] : B≤B*h^4)
 have b1 := (mul_le_mul_of_nonneg_right h1 hh0).trans (mul_le_mul_of_nonneg_left (b.trans (c.trans d)) hB)
 have b2 := (mul_le_mul_of_nonneg_right h2 (sq_nonneg h)).trans (mul_le_mul_of_nonneg_left (c.trans d) hB)
 have b3 := (mul_le_mul_of_nonneg_right h3 (pow_nonneg hh0 3)).trans (mul_le_mul_of_nonneg_left d hB)
 have b4 := mul_le_mul_of_nonneg_right h4 (pow_nonneg hh0 4)
 nlinarith only [b0,b1,b2,b3,b4]
theorem carry_upper (h B c0 c1 c2 c3 : ℤ) (hh : 1≤h) (hB : 0≤B)
 (h0 : c0≤B) (h1 : c1≤B) (h2 : c2≤B) (h3 : c3≤B) :
 c3*h^3+2*c2*h^2+3*c1*h+4*c0≤10*B*h^3 := by
 have hh0 : 0≤h := by omega
 have a : 1≤h^2 := by nlinarith
 have b : h≤h^2 := by nlinarith
 have c : h^2≤h^3 := by nlinarith [mul_nonneg (by omega : 0≤h-1) (sq_nonneg h)]
 have b0 := h0.trans (by nlinarith [mul_nonneg hB (show 0≤h^3-1 by nlinarith)] : B≤B*h^3)
 have b1 := (mul_le_mul_of_nonneg_right h1 hh0).trans (mul_le_mul_of_nonneg_left (b.trans c) hB)
 have b2 := (mul_le_mul_of_nonneg_right h2 (sq_nonneg h)).trans (mul_le_mul_of_nonneg_left c hB)
 have b3 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hh0 3)
 nlinarith only [b0,b1,b2,b3]

def WW41 (h z d : ℤ) : ℤ := 1*h^3*z + 2*h^2*z + 3*h*z + 4*z
theorem positive_bounds41 (h z d : ℤ) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d) :
 0<RR41 h z d ∧ RR41 h z d≤5*h^4*(z+d)^1 ∧
 0<WW41 h z d ∧ WW41 h z d≤10*h^3*(z+d)^1 := by
 have hc0 : (1*z)≤(z+d)^1 := by
   have he : (0:ℤ)≤1*d := by positivity
   nlinarith only [he]
 have hc1 : (1*z)≤(z+d)^1 := by
   have he : (0:ℤ)≤1*d := by positivity
   nlinarith only [he]
 have hc2 : (1*z)≤(z+d)^1 := by
   have he : (0:ℤ)≤1*d := by positivity
   nlinarith only [he]
 have hc3 : (1*z)≤(z+d)^1 := by
   have he : (0:ℤ)≤1*d := by positivity
   nlinarith only [he]
 have hc4 : (1*z + 1*d)≤(z+d)^1 := by
   have he : (0:ℤ)≤0 := by positivity
   nlinarith only [he]
 have hR := quartic_upper h ((z+d)^1) (1*z) (1*z) (1*z) (1*z) (1*z + 1*d) hh (by positivity) hc0 hc1 hc2 hc3 hc4
 have hW := carry_upper h ((z+d)^1) (1*z) (1*z) (1*z) (1*z) hh (by positivity) hc0 hc1 hc2 hc3
 unfold RR41 WW41
 refine ⟨by positivity,?_,by positivity,?_⟩
 · nlinarith only [hR]
 · nlinarith only [hW]
#print axioms positive_bounds41
def WW42 (h z d : ℤ) : ℤ := 1*h^3*z^2 + 2*h^3*z*d + 2*h^2*z^2 + 4*h^2*z*d + 3*h*z^2 + 4*z^2
theorem positive_bounds42 (h z d : ℤ) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d) :
 0<RR42 h z d ∧ RR42 h z d≤5*h^4*(z+d)^2 ∧
 0<WW42 h z d ∧ WW42 h z d≤10*h^3*(z+d)^2 := by
 have hc0 : (1*z^2)≤(z+d)^2 := by
   have he : (0:ℤ)≤2*z*d + 1*d^2 := by positivity
   nlinarith only [he]
 have hc1 : (1*z^2)≤(z+d)^2 := by
   have he : (0:ℤ)≤2*z*d + 1*d^2 := by positivity
   nlinarith only [he]
 have hc2 : (1*z^2 + 2*z*d)≤(z+d)^2 := by
   have he : (0:ℤ)≤1*d^2 := by positivity
   nlinarith only [he]
 have hc3 : (1*z^2 + 2*z*d)≤(z+d)^2 := by
   have he : (0:ℤ)≤1*d^2 := by positivity
   nlinarith only [he]
 have hc4 : (1*z^2 + 2*z*d + 1*d^2)≤(z+d)^2 := by
   have he : (0:ℤ)≤0 := by positivity
   nlinarith only [he]
 have hR := quartic_upper h ((z+d)^2) (1*z^2) (1*z^2) (1*z^2 + 2*z*d) (1*z^2 + 2*z*d) (1*z^2 + 2*z*d + 1*d^2) hh (by positivity) hc0 hc1 hc2 hc3 hc4
 have hW := carry_upper h ((z+d)^2) (1*z^2) (1*z^2) (1*z^2 + 2*z*d) (1*z^2 + 2*z*d) hh (by positivity) hc0 hc1 hc2 hc3
 unfold RR42 WW42
 refine ⟨by positivity,?_,by positivity,?_⟩
 · nlinarith only [hR]
 · nlinarith only [hW]
#print axioms positive_bounds42
def WW43 (h z d : ℤ) : ℤ := 1*h^3*z^3 + 3*h^3*z^2*d + 3*h^3*z*d^2 + 2*h^2*z^3 + 3*h*z^3 + 4*z^3
theorem positive_bounds43 (h z d : ℤ) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d) :
 0<RR43 h z d ∧ RR43 h z d≤5*h^4*(z+d)^3 ∧
 0<WW43 h z d ∧ WW43 h z d≤10*h^3*(z+d)^3 := by
 have hc0 : (1*z^3)≤(z+d)^3 := by
   have he : (0:ℤ)≤3*z^2*d + 3*z*d^2 + 1*d^3 := by positivity
   nlinarith only [he]
 have hc1 : (1*z^3)≤(z+d)^3 := by
   have he : (0:ℤ)≤3*z^2*d + 3*z*d^2 + 1*d^3 := by positivity
   nlinarith only [he]
 have hc2 : (1*z^3)≤(z+d)^3 := by
   have he : (0:ℤ)≤3*z^2*d + 3*z*d^2 + 1*d^3 := by positivity
   nlinarith only [he]
 have hc3 : (1*z^3 + 3*z^2*d + 3*z*d^2)≤(z+d)^3 := by
   have he : (0:ℤ)≤1*d^3 := by positivity
   nlinarith only [he]
 have hc4 : (1*z^3 + 3*z^2*d + 3*z*d^2 + 1*d^3)≤(z+d)^3 := by
   have he : (0:ℤ)≤0 := by positivity
   nlinarith only [he]
 have hR := quartic_upper h ((z+d)^3) (1*z^3) (1*z^3) (1*z^3) (1*z^3 + 3*z^2*d + 3*z*d^2) (1*z^3 + 3*z^2*d + 3*z*d^2 + 1*d^3) hh (by positivity) hc0 hc1 hc2 hc3 hc4
 have hW := carry_upper h ((z+d)^3) (1*z^3) (1*z^3) (1*z^3) (1*z^3 + 3*z^2*d + 3*z*d^2) hh (by positivity) hc0 hc1 hc2 hc3
 unfold RR43 WW43
 refine ⟨by positivity,?_,by positivity,?_⟩
 · nlinarith only [hR]
 · nlinarith only [hW]
#print axioms positive_bounds43
def WW44 (h z d : ℤ) : ℤ := 1*h^3*z^4 + 4*h^3*z^3*d + 6*h^3*z^2*d^2 + 4*h^3*z*d^3 + 2*h^2*z^4 + 8*h^2*z^3*d + 12*h^2*z^2*d^2 + 3*h*z^4 + 12*h*z^3*d + 4*z^4
theorem positive_bounds44 (h z d : ℤ) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d) :
 0<RR44 h z d ∧ RR44 h z d≤5*h^4*(z+d)^4 ∧
 0<WW44 h z d ∧ WW44 h z d≤10*h^3*(z+d)^4 := by
 have hc0 : (1*z^4)≤(z+d)^4 := by
   have he : (0:ℤ)≤4*z^3*d + 6*z^2*d^2 + 4*z*d^3 + 1*d^4 := by positivity
   nlinarith only [he]
 have hc1 : (1*z^4 + 4*z^3*d)≤(z+d)^4 := by
   have he : (0:ℤ)≤6*z^2*d^2 + 4*z*d^3 + 1*d^4 := by positivity
   nlinarith only [he]
 have hc2 : (1*z^4 + 4*z^3*d + 6*z^2*d^2)≤(z+d)^4 := by
   have he : (0:ℤ)≤4*z*d^3 + 1*d^4 := by positivity
   nlinarith only [he]
 have hc3 : (1*z^4 + 4*z^3*d + 6*z^2*d^2 + 4*z*d^3)≤(z+d)^4 := by
   have he : (0:ℤ)≤1*d^4 := by positivity
   nlinarith only [he]
 have hc4 : (1*z^4 + 4*z^3*d + 6*z^2*d^2 + 4*z*d^3 + 1*d^4)≤(z+d)^4 := by
   have he : (0:ℤ)≤0 := by positivity
   nlinarith only [he]
 have hR := quartic_upper h ((z+d)^4) (1*z^4) (1*z^4 + 4*z^3*d) (1*z^4 + 4*z^3*d + 6*z^2*d^2) (1*z^4 + 4*z^3*d + 6*z^2*d^2 + 4*z*d^3) (1*z^4 + 4*z^3*d + 6*z^2*d^2 + 4*z*d^3 + 1*d^4) hh (by positivity) hc0 hc1 hc2 hc3 hc4
 have hW := carry_upper h ((z+d)^4) (1*z^4) (1*z^4 + 4*z^3*d) (1*z^4 + 4*z^3*d + 6*z^2*d^2) (1*z^4 + 4*z^3*d + 6*z^2*d^2 + 4*z*d^3) hh (by positivity) hc0 hc1 hc2 hc3
 unfold RR44 WW44
 refine ⟨by positivity,?_,by positivity,?_⟩
 · nlinarith only [hR]
 · nlinarith only [hW]
#print axioms positive_bounds44
end MultiplierTransferCertificates
