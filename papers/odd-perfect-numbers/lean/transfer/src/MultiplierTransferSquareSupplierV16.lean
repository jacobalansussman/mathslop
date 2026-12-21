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

namespace MultiplierTransferCertificates
theorem second_carry_bound (r R W Q V : ℤ) (hr : 0<r) (hR : 0<R) (hW : 0<W)
 (hid : V*(1+4*r)=R+r*W+r^2*Q) (hd : r^2∣V) :
 r^2≤2*R ∨ r≤2*W := by
 obtain ⟨k,hk⟩ := hd
 have hj : r∣R := by
  refine ⟨r*k*(1+4*r)-W-r*Q,?_⟩
  nlinarith [hid]
 obtain ⟨j,hj⟩ := hj
 have hjp : 0<j := by nlinarith
 have hdj : r∣j+W := by
  refine ⟨k*(1+4*r)-Q,?_⟩
  have he : r*(j+W)=r*(r*(k*(1+4*r)-Q)) := by nlinarith [hid]
  exact mul_left_cancel₀ (ne_of_gt hr) he
 have hb := Int.le_of_dvd (show 0<j+W by omega) hdj
 by_cases hs : r≤2*W
 · exact Or.inr hs
 · left
   nlinarith
#print axioms second_carry_bound
end MultiplierTransferCertificates

namespace MultiplierTransferCertificates
def QQ41 (r h z d : ℤ) : ℤ := 4*r^3*h^4*z + 4*r^3*h^4*d - 15*r^2*h^4*z - 15*r^2*h^4*d - 4*r^2*h^3*z + 20*r*h^4*z + 20*r*h^4*d + 11*r*h^3*z + 4*r*h^2*z - 10*h^4*z - 10*h^4*d - 9*h^3*z - 7*h^2*z - 4*h*z
theorem carry_identity41 (r h z d : ℤ) :
 RR41 ((1-r)*h) z d*(1+4*r)=RR41 h z d+r*WW41 h z d+r^2*QQ41 r h z d := by
 unfold RR41 WW41 QQ41
 ring
#print axioms carry_identity41
theorem second_carry41 (r h z d : ℤ) (hr : 0<r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (hv : r^2∣RR41 ((1-r)*h) z d) :
 r^2≤10*h^4*(z+d)^1 ∨ r≤20*h^3*(z+d)^1 := by
 obtain ⟨hRp,hRb,hWp,hWb⟩ := positive_bounds41 h z d hh hz hd
 have hc := second_carry_bound r (RR41 h z d) (WW41 h z d) (QQ41 r h z d)
   (RR41 ((1-r)*h) z d) hr hRp hWp (carry_identity41 r h z d) hv
 rcases hc with hc | hc
 · left; linarith
 · right; linarith
#print axioms second_carry41
def QQ42 (r h z d : ℤ) : ℤ := 4*r^3*h^4*z^2 + 8*r^3*h^4*z*d + 4*r^3*h^4*d^2 - 15*r^2*h^4*z^2 - 30*r^2*h^4*z*d - 15*r^2*h^4*d^2 - 4*r^2*h^3*z^2 - 8*r^2*h^3*z*d + 20*r*h^4*z^2 + 40*r*h^4*z*d + 20*r*h^4*d^2 + 11*r*h^3*z^2 + 22*r*h^3*z*d + 4*r*h^2*z^2 + 8*r*h^2*z*d - 10*h^4*z^2 - 20*h^4*z*d - 10*h^4*d^2 - 9*h^3*z^2 - 18*h^3*z*d - 7*h^2*z^2 - 14*h^2*z*d - 4*h*z^2
theorem carry_identity42 (r h z d : ℤ) :
 RR42 ((1-r)*h) z d*(1+4*r)=RR42 h z d+r*WW42 h z d+r^2*QQ42 r h z d := by
 unfold RR42 WW42 QQ42
 ring
#print axioms carry_identity42
theorem second_carry42 (r h z d : ℤ) (hr : 0<r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (hv : r^2∣RR42 ((1-r)*h) z d) :
 r^2≤10*h^4*(z+d)^2 ∨ r≤20*h^3*(z+d)^2 := by
 obtain ⟨hRp,hRb,hWp,hWb⟩ := positive_bounds42 h z d hh hz hd
 have hc := second_carry_bound r (RR42 h z d) (WW42 h z d) (QQ42 r h z d)
   (RR42 ((1-r)*h) z d) hr hRp hWp (carry_identity42 r h z d) hv
 rcases hc with hc | hc
 · left; linarith
 · right; linarith
#print axioms second_carry42
def QQ43 (r h z d : ℤ) : ℤ := 4*r^3*h^4*z^3 + 12*r^3*h^4*z^2*d + 12*r^3*h^4*z*d^2 + 4*r^3*h^4*d^3 - 15*r^2*h^4*z^3 - 45*r^2*h^4*z^2*d - 45*r^2*h^4*z*d^2 - 15*r^2*h^4*d^3 - 4*r^2*h^3*z^3 - 12*r^2*h^3*z^2*d - 12*r^2*h^3*z*d^2 + 20*r*h^4*z^3 + 60*r*h^4*z^2*d + 60*r*h^4*z*d^2 + 20*r*h^4*d^3 + 11*r*h^3*z^3 + 33*r*h^3*z^2*d + 33*r*h^3*z*d^2 + 4*r*h^2*z^3 - 10*h^4*z^3 - 30*h^4*z^2*d - 30*h^4*z*d^2 - 10*h^4*d^3 - 9*h^3*z^3 - 27*h^3*z^2*d - 27*h^3*z*d^2 - 7*h^2*z^3 - 4*h*z^3
theorem carry_identity43 (r h z d : ℤ) :
 RR43 ((1-r)*h) z d*(1+4*r)=RR43 h z d+r*WW43 h z d+r^2*QQ43 r h z d := by
 unfold RR43 WW43 QQ43
 ring
#print axioms carry_identity43
theorem second_carry43 (r h z d : ℤ) (hr : 0<r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (hv : r^2∣RR43 ((1-r)*h) z d) :
 r^2≤10*h^4*(z+d)^3 ∨ r≤20*h^3*(z+d)^3 := by
 obtain ⟨hRp,hRb,hWp,hWb⟩ := positive_bounds43 h z d hh hz hd
 have hc := second_carry_bound r (RR43 h z d) (WW43 h z d) (QQ43 r h z d)
   (RR43 ((1-r)*h) z d) hr hRp hWp (carry_identity43 r h z d) hv
 rcases hc with hc | hc
 · left; linarith
 · right; linarith
#print axioms second_carry43
def QQ44 (r h z d : ℤ) : ℤ := 4*r^3*h^4*z^4 + 16*r^3*h^4*z^3*d + 24*r^3*h^4*z^2*d^2 + 16*r^3*h^4*z*d^3 + 4*r^3*h^4*d^4 - 15*r^2*h^4*z^4 - 60*r^2*h^4*z^3*d - 90*r^2*h^4*z^2*d^2 - 60*r^2*h^4*z*d^3 - 15*r^2*h^4*d^4 - 4*r^2*h^3*z^4 - 16*r^2*h^3*z^3*d - 24*r^2*h^3*z^2*d^2 - 16*r^2*h^3*z*d^3 + 20*r*h^4*z^4 + 80*r*h^4*z^3*d + 120*r*h^4*z^2*d^2 + 80*r*h^4*z*d^3 + 20*r*h^4*d^4 + 11*r*h^3*z^4 + 44*r*h^3*z^3*d + 66*r*h^3*z^2*d^2 + 44*r*h^3*z*d^3 + 4*r*h^2*z^4 + 16*r*h^2*z^3*d + 24*r*h^2*z^2*d^2 - 10*h^4*z^4 - 40*h^4*z^3*d - 60*h^4*z^2*d^2 - 40*h^4*z*d^3 - 10*h^4*d^4 - 9*h^3*z^4 - 36*h^3*z^3*d - 54*h^3*z^2*d^2 - 36*h^3*z*d^3 - 7*h^2*z^4 - 28*h^2*z^3*d - 42*h^2*z^2*d^2 - 4*h*z^4 - 16*h*z^3*d
theorem carry_identity44 (r h z d : ℤ) :
 RR44 ((1-r)*h) z d*(1+4*r)=RR44 h z d+r*WW44 h z d+r^2*QQ44 r h z d := by
 unfold RR44 WW44 QQ44
 ring
#print axioms carry_identity44
theorem second_carry44 (r h z d : ℤ) (hr : 0<r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (hv : r^2∣RR44 ((1-r)*h) z d) :
 r^2≤10*h^4*(z+d)^4 ∨ r≤20*h^3*(z+d)^4 := by
 obtain ⟨hRp,hRb,hWp,hWb⟩ := positive_bounds44 h z d hh hz hd
 have hc := second_carry_bound r (RR44 h z d) (WW44 h z d) (QQ44 r h z d)
   (RR44 ((1-r)*h) z d) hr hRp hWp (carry_identity44 r h z d) hv
 rcases hc with hc | hc
 · left; linarith
 · right; linarith
#print axioms second_carry44
end MultiplierTransferCertificates

namespace MultiplierTransferCertificates
theorem square_supplier_numeric (r h L P : ℤ) (hr : 0≤r) (hh : 1≤h) (hL : 1≤L)
 (hs : 2*h*P≤3*r^2)
 (hc : r^2≤10*h^4*L ∨ r≤20*h^3*L) :
 P≤600*h^5*L^2 := by
 have hh0 : 0<h := by omega
 have hL0 : 0<L := by omega
 rcases hc with hc | hc
 · have hp : P≤15*h^3*L := by
     nlinarith only [hs,hc,hh0]
   have ha : 1≤h^2 := by nlinarith
   have hb : L≤h^2*L^2 := by
     nlinarith [mul_nonneg (show 0≤h^2-1 by omega) (sq_nonneg L)]
   have hm := mul_le_mul_of_nonneg_left hb (show 0≤h^3 by positivity)
   have hn : 0≤h^5*L^2 := by positivity
   nlinarith only [hp,hm,hn]
 · have hb : 0≤20*h^3*L := by positivity
   have hsq : r^2≤400*h^6*L^2 := by nlinarith only [sq_nonneg (20*h^3*L-r),hc,hr,hb]
   nlinarith only [hs,hsq,hh0]
#print axioms square_supplier_numeric
theorem square_supplier_geometric_bound (r h P : ℤ) (hr : 3≤r)
 (he : h*P=r^2+r+1) : 2*h*P≤3*r^2 := by
 nlinarith
#print axioms square_supplier_geometric_bound
end MultiplierTransferCertificates

namespace MultiplierTransferCertificates

theorem square_supplier41 (r h z d p : ℤ) (hr : 3≤r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (he : h*p^1=r^2+r+1) (hv : r^2∣RR41 ((1-r)*h) z d) :
 p^1≤600*h^5*(z+d)^2 := by
 have hc := second_carry41 r h z d (by omega) hh hz hd hv
 have hb := square_supplier_numeric r h ((z+d)^1) (p^1) (by omega) hh
   (by exact one_le_pow₀ (by omega : (1:ℤ)≤z+d))
   (square_supplier_geometric_bound r h (p^1) hr he) hc
 convert hb using 1 <;> ring
#print axioms square_supplier41
theorem weighted_square_supplier41 (r h z d p E : ℤ) (hr : 3≤r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (he : h*p^1=r^2+r+1) (hc : IsCoprime r E)
 (hv : r^2∣E*RR41 ((1-r)*h) z d) :
 p^1≤600*h^5*(z+d)^2 :=
 square_supplier41 r h z d p hr hh hz hd he (hc.pow_left.dvd_of_dvd_mul_left hv)
#print axioms weighted_square_supplier41

theorem square_supplier42 (r h z d p : ℤ) (hr : 3≤r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (he : h*p^2=r^2+r+1) (hv : r^2∣RR42 ((1-r)*h) z d) :
 p^2≤600*h^5*(z+d)^4 := by
 have hc := second_carry42 r h z d (by omega) hh hz hd hv
 have hb := square_supplier_numeric r h ((z+d)^2) (p^2) (by omega) hh
   (by exact one_le_pow₀ (by omega : (1:ℤ)≤z+d))
   (square_supplier_geometric_bound r h (p^2) hr he) hc
 convert hb using 1 <;> ring
#print axioms square_supplier42
theorem weighted_square_supplier42 (r h z d p E : ℤ) (hr : 3≤r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (he : h*p^2=r^2+r+1) (hc : IsCoprime r E)
 (hv : r^2∣E*RR42 ((1-r)*h) z d) :
 p^2≤600*h^5*(z+d)^4 :=
 square_supplier42 r h z d p hr hh hz hd he (hc.pow_left.dvd_of_dvd_mul_left hv)
#print axioms weighted_square_supplier42

theorem square_supplier43 (r h z d p : ℤ) (hr : 3≤r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (he : h*p^3=r^2+r+1) (hv : r^2∣RR43 ((1-r)*h) z d) :
 p^3≤600*h^5*(z+d)^6 := by
 have hc := second_carry43 r h z d (by omega) hh hz hd hv
 have hb := square_supplier_numeric r h ((z+d)^3) (p^3) (by omega) hh
   (by exact one_le_pow₀ (by omega : (1:ℤ)≤z+d))
   (square_supplier_geometric_bound r h (p^3) hr he) hc
 convert hb using 1 <;> ring
#print axioms square_supplier43
theorem weighted_square_supplier43 (r h z d p E : ℤ) (hr : 3≤r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (he : h*p^3=r^2+r+1) (hc : IsCoprime r E)
 (hv : r^2∣E*RR43 ((1-r)*h) z d) :
 p^3≤600*h^5*(z+d)^6 :=
 square_supplier43 r h z d p hr hh hz hd he (hc.pow_left.dvd_of_dvd_mul_left hv)
#print axioms weighted_square_supplier43

theorem square_supplier44 (r h z d p : ℤ) (hr : 3≤r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (he : h*p^4=r^2+r+1) (hv : r^2∣RR44 ((1-r)*h) z d) :
 p^4≤600*h^5*(z+d)^8 := by
 have hc := second_carry44 r h z d (by omega) hh hz hd hv
 have hb := square_supplier_numeric r h ((z+d)^4) (p^4) (by omega) hh
   (by exact one_le_pow₀ (by omega : (1:ℤ)≤z+d))
   (square_supplier_geometric_bound r h (p^4) hr he) hc
 convert hb using 1 <;> ring
#print axioms square_supplier44
theorem weighted_square_supplier44 (r h z d p E : ℤ) (hr : 3≤r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (he : h*p^4=r^2+r+1) (hc : IsCoprime r E)
 (hv : r^2∣E*RR44 ((1-r)*h) z d) :
 p^4≤600*h^5*(z+d)^8 :=
 square_supplier44 r h z d p hr hh hz hd he (hc.pow_left.dvd_of_dvd_mul_left hv)
#print axioms weighted_square_supplier44
end MultiplierTransferCertificates
