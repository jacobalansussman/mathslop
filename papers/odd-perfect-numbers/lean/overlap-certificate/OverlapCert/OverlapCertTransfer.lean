import OverlapCertSplit
import Mathlib.Tactic.Positivity
namespace OverlapCert
theorem mixed_powers {x y : ℚ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxy : x*y ≤ 2) (h B : ℕ) :
    x^h*y^B ≤ 2^(max h B) := by
  calc
    x^h*y^B ≤ x^(max h B)*y^(max h B) :=
      mul_le_mul (pow_le_pow_right₀ hx (le_max_left h B))
        (pow_le_pow_right₀ hy (le_max_right h B))
        (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    _ = (x*y)^(max h B) := (mul_pow _ _ _).symm
    _ ≤ 2^(max h B) := pow_le_pow_left₀ (by positivity) hxy _

/-- Transfer a certified small-prime bound through the denominator inequalities.
This lemma explicitly assumes the small-prime bound; it is not itself that certificate bridge. -/
theorem local_to_denominator {X M I J Ds G D C : ℚ} {B h : ℕ}
    (hM : 0 ≤ M) (hI : 1 ≤ I) (hJ : 1 ≤ J)
    (hDs : 0 ≤ Ds) (hG : 0 ≤ G) (hD : 0 ≤ D)
    (hIJ : I*J ≤ 2) (hsmall : X^2 ≤ M*I^h*Ds^B)
    (hden : Ds ≤ J*G*D) (hC : M*2^(max h B) ≤ C^2) :
    X^2 ≤ C^2*G^B*D^B := by
  have hpow := pow_le_pow_left₀ hDs hden B
  have hmix := mixed_powers hI hJ hIJ h B
  calc
    X^2 ≤ M*I^h*Ds^B := hsmall
    _ ≤ M*I^h*(J*G*D)^B :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = M*(I^h*J^B)*G^B*D^B := by ring
    _ ≤ M*2^(max h B)*G^B*D^B := by gcongr
    _ ≤ C^2*G^B*D^B := by gcongr

theorem remove_tail_denominator4 {X T G D C : ℚ}
    (hT : 0 ≤ T) (hG : 0 ≤ G) (hD : 0 ≤ D)
    (hlocal : X^2 ≤ C^2*G^4*D^4) (hden : T ≤ G*D) :
    (X*T)^2 ≤ C^2*G^6*D^6 := by
  have ht2 := pow_le_pow_left₀ hT hden 2
  calc
    (X*T)^2 = X^2*T^2 := by ring
    _ ≤ (C^2*G^4*D^4)*(G*D)^2 :=
      mul_le_mul hlocal ht2 (sq_nonneg _) (by positivity)
    _ = _ := by ring

theorem remove_tail_denominator5 {X T G D C : ℚ}
    (hT : 0 ≤ T) (hG : 0 ≤ G) (hD : 0 ≤ D)
    (hlocal : X^2 ≤ C^2*G^5*D^5) (hden : T ≤ G*D) :
    (X*T)^2 ≤ C^2*G^6*T*D^6 := by
  calc
    (X*T)^2 = X^2*T*T := by ring
    _ ≤ (C^2*G^5*D^5)*(G*D)*T := by
      apply mul_le_mul_of_nonneg_right _ hT
      exact mul_le_mul hlocal hden hT (by positivity)
    _ = _ := by ring

theorem sufficient_test4 {X T G D R C k : ℚ}
    (hT : 0 ≤ T) (hG : 0 ≤ G) (hD : 0 ≤ D)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hlocal : X^2 ≤ C^2*G^4*D^4) (hden : T ≤ G*D)
    (htest : G^3 ≤ k*R) (hnum : C*k ≤ 10^16) :
    X*T ≤ 10^16*R*D^3 := by
  have htail := remove_tail_denominator4 hT hG hD hlocal hden
  have hcgr : C*G^3 ≤ 10^16*R := by
    calc
      C*G^3 ≤ C*(k*R) := mul_le_mul_of_nonneg_left htest hC
      _ = (C*k)*R := by ring
      _ ≤ 10^16*R := mul_le_mul_of_nonneg_right hnum hR
  have hs : (X*T)^2 ≤ (10^16*R*D^3)^2 := by
    calc
      _ ≤ C^2*G^6*D^6 := htail
      _ = (C*G^3)^2*(D^3)^2 := by ring
      _ ≤ (10^16*R)^2*(D^3)^2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcgr 2) (sq_nonneg _)
      _ = _ := by ring
  have hr : 0 ≤ 10^16*R*D^3 := by positivity
  nlinarith

theorem sufficient_test5 {X T G D R C k : ℚ}
    (hT : 0 ≤ T) (hG : 0 ≤ G) (hD : 0 ≤ D)
    (hR : 0 ≤ R) (hk : 0 ≤ k)
    (hlocal : X^2 ≤ C^2*G^5*D^5) (hden : T ≤ G*D)
    (htest : G^6*T ≤ k*R^2) (hnum : C^2*k ≤ 10^32) :
    X*T ≤ 10^16*R*D^3 := by
  have htail := remove_tail_denominator5 hT hG hD hlocal hden
  have hn : C^2*G^6*T ≤ 10^32*R^2 := by
    calc
      _ = C^2*(G^6*T) := by ring
      _ ≤ C^2*(k*R^2) := mul_le_mul_of_nonneg_left htest (sq_nonneg _)
      _ = (C^2*k)*R^2 := by ring
      _ ≤ 10^32*R^2 := mul_le_mul_of_nonneg_right hnum (sq_nonneg _)
  have hs : (X*T)^2 ≤ (10^16*R*D^3)^2 := by
    calc
      _ ≤ C^2*G^6*T*D^6 := htail
      _ ≤ 10^32*R^2*D^6 := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := by ring
  have hr : 0 ≤ 10^16*R*D^3 := by positivity
  nlinarith

#print axioms local_to_denominator
#print axioms sufficient_test4
#print axioms sufficient_test5
end OverlapCert
