import DenCertGlobal
import Mathlib.Tactic.FieldSimp
namespace OverlapCert
abbrev denom := DenCert.denom

/-- Exact cross-multiplied denominator identity for two coprime blocks. -/
theorem denominator_split {s T u v : ℕ} (hs : s ≠ 0) (hT : T ≠ 0)
    (hcop : s.Coprime T) :
    denom (s*T) (u*v) * Nat.gcd (denom s u) v * Nat.gcd T (u*v) =
      denom s u * T := by
  let g := Nat.gcd s u
  let D := denom s u
  let N := u/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left u (Nat.pos_of_ne_zero hs)
  have hs' : g*D=s := Nat.mul_div_cancel' (Nat.gcd_dvd_left s u)
  have hu' : g*N=u := Nat.mul_div_cancel' (Nat.gcd_dvd_right s u)
  have hc : D.Coprime N := Nat.coprime_div_gcd_div_gcd hg
  have hgs : Nat.gcd s (u*v) = g*Nat.gcd D v := by
    conv_lhs => rw [← hs', ← hu']
    rw [mul_assoc, Nat.gcd_mul_left, hc.symm.gcd_mul_left_cancel_right]
  have hgm : Nat.gcd (s*T) (u*v) = g*Nat.gcd D v*Nat.gcd T (u*v) := by
    rw [Nat.gcd_comm, hcop.gcd_mul, Nat.gcd_comm (u*v) s,
      Nat.gcd_comm (u*v) T, hgs]
  have hd : denom (s*T) (u*v) * Nat.gcd (s*T) (u*v) = s*T :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left (s*T) (u*v))
  rw [hgm] at hd
  apply Nat.eq_of_mul_eq_mul_left hg
  change g * (denom (s*T) (u*v) * Nat.gcd D v * Nat.gcd T (u*v)) = g*(D*T)
  calc
    _ = denom (s*T) (u*v) * (g*Nat.gcd D v*Nat.gcd T (u*v)) := by ring
    _ = (g*D)*T := by simpa only [hs'] using hd
    _ = _ := by ring

theorem sigma_denominator_split {s T : ℕ} (hs : s ≠ 0) (hT : T ≠ 0)
    (hcop : s.Coprime T) :
    denom (s*T) (ArithmeticFunction.sigma 1 (s*T)) *
      Nat.gcd (denom s (ArithmeticFunction.sigma 1 s)) (ArithmeticFunction.sigma 1 T) *
      Nat.gcd T (ArithmeticFunction.sigma 1 (s*T)) =
    denom s (ArithmeticFunction.sigma 1 s)*T := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
  exact denominator_split hs hT hcop

/-- The two denominator inequalities, expressed without rational division. -/
theorem denominator_transfer {s T u v : ℕ} (hs : s ≠ 0) (hT : T ≠ 0)
    (hv : v ≠ 0) (hcop : s.Coprime T) :
    denom s u*T ≤ v*Nat.gcd T (u*v)*denom (s*T) (u*v) ∧
    T ≤ Nat.gcd T (u*v)*denom (s*T) (u*v) := by
  let J := Nat.gcd (denom s u) v
  let G := Nat.gcd T (u*v)
  let D := denom (s*T) (u*v)
  have hi : D*J*G=denom s u*T := denominator_split hs hT hcop
  have hJv : J ≤ v := Nat.gcd_le_right _ (Nat.pos_of_ne_zero hv)
  have hJD : J ≤ denom s u := Nat.gcd_le_left _ (DenCert.denom_pos hs)
  constructor
  · calc
      denom s u*T = D*J*G := hi.symm
      _ ≤ D*v*G := Nat.mul_le_mul_right G (Nat.mul_le_mul_left D hJv)
      _ = v*G*D := by ring
  · have hz := DenCert.denom_pos (s:=u) hs
    have h : denom s u*T ≤ denom s u*(G*D) := by
      calc
        _ = D*J*G := hi.symm
        _ ≤ D*denom s u*G := Nat.mul_le_mul_right G (Nat.mul_le_mul_left D hJD)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h hz

#print axioms denominator_split
#print axioms sigma_denominator_split
#print axioms denominator_transfer
end OverlapCert
