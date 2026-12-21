import DenCertSigma
import DenCertProduct
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open scoped BigOperators
namespace DenCert

def denom (m s : ℕ) : ℕ := m / Nat.gcd m s

theorem denom_pos {m s : ℕ} (hm : m ≠ 0) : 0 < denom m s :=
  Nat.div_pos (Nat.gcd_le_left s (Nat.pos_of_ne_zero hm))
    (Nat.gcd_pos_of_pos_left s (Nat.pos_of_ne_zero hm))

theorem denom_factorization {m s : ℕ} (hm : m ≠ 0) (hs : s ≠ 0) (p : ℕ) :
    (denom m s).factorization p = m.factorization p - s.factorization p := by
  rw [denom, Nat.factorization_div (Nat.gcd_dvd_left m s),
    Nat.factorization_gcd hm hs]
  change m.factorization p - min (m.factorization p) (s.factorization p) = _
  omega

theorem denom_product {m s : ℕ} (hm : m ≠ 0) (hs : s ≠ 0) :
    denom m s = ∏ p ∈ m.primeFactors, p^(m.factorization p-s.factorization p) := by
  have hd := (denom_pos (s:=s) hm).ne'
  calc
    denom m s = ∏ p ∈ (denom m s).primeFactors, p^(denom m s).factorization p :=
      Nat.prod_primeFactors_pow_factorization hd
    _ = ∏ p ∈ m.primeFactors, p^(denom m s).factorization p := by
      apply Finset.prod_subset
      · exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m s)) hm
      · intro p _ hp
        have hz : (denom m s).factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa using hp)
        simp [hz]
    _ = _ := by simp_rw [denom_factorization hm hs]

theorem radical_repetition {m : ℕ} (hm : m ≠ 0) :
    m = m.primeFactors.prod id *
      ∏ p ∈ m.primeFactors, p^(m.factorization p-1) := by
  calc
    m = ∏ p ∈ m.primeFactors, p^m.factorization p :=
      Nat.prod_primeFactors_pow_factorization hm
    _ = ∏ p ∈ m.primeFactors, p*p^(m.factorization p-1) := by
      apply Finset.prod_congr rfl
      intro p hp
      have ha : m.factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp (by simpa using hp)
      rw [← pow_succ']
      congr 1
      omega
    _ = _ := by rw [Finset.prod_mul_distrib]; rfl

theorem weight_power (p w : ℚ) (a b : ℕ) (hw : 1 ≤ w) (hwp : w ≤ p^3) :
    w^a ≤ (p^(a-b))^3*w^b := by
  have hw0 : 0 ≤ w := by linarith
  by_cases hab : a ≤ b
  · simp only [Nat.sub_eq_zero_of_le hab, pow_zero, one_pow, one_mul]
    exact pow_le_pow_right₀ hw hab
  · have ha : a = (a-b)+b := by omega
    calc
      w^a = w^(a-b)*w^b := by conv_lhs => rw [ha, pow_add]
      _ ≤ (p^3)^(a-b)*w^b :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 hwp _) (pow_nonneg hw0 _)
      _ = _ := by rw [← pow_mul, ← pow_mul]; congr 2; omega

def diagonal (m s : ℕ) (w : ℕ → ℚ) : ℚ :=
  ∏ p ∈ m.primeFactors,
    (p:ℚ)^(m.factorization p-1) *
      w p ^ s.factorization p / w p ^ m.factorization p

theorem denominator_weight_product {m s : ℕ} (hm : m ≠ 0) (hs : s ≠ 0)
    (w : ℕ → ℚ) (hw : ∀ p ∈ m.primeFactors, 1 ≤ w p)
    (hwp : ∀ p ∈ m.primeFactors, w p ≤ (p:ℚ)^3) :
    (∏ p ∈ m.primeFactors, w p ^ m.factorization p) ≤
      (denom m s : ℚ)^3 * ∏ p ∈ m.primeFactors, w p ^ s.factorization p := by
  have hd : (denom m s : ℚ) =
      ∏ p ∈ m.primeFactors, (p:ℚ)^(m.factorization p-s.factorization p) := by
    exact_mod_cast denom_product hm hs
  rw [hd, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro p hp
    exact pow_nonneg (by linarith [hw p hp]) _
  · intro p hp
    exact weight_power _ _ _ _ (hw p hp) (hwp p hp)

theorem global_diagonal_bound {m s : ℕ} (hm : m ≠ 0) (hs : s ≠ 0)
    (w : ℕ → ℚ) (hw : ∀ p ∈ m.primeFactors, 1 ≤ w p)
    (hwp : ∀ p ∈ m.primeFactors, w p ≤ (p:ℚ)^3) :
    (m:ℚ) ≤ (m.primeFactors.prod id : ℕ) *
      (denom m s : ℚ)^3 * diagonal m s w := by
  let R : ℚ := (m.primeFactors.prod id : ℕ)
  let N : ℚ := ∏ p ∈ m.primeFactors, (p:ℚ)^(m.factorization p-1)
  let A : ℚ := ∏ p ∈ m.primeFactors, w p ^ m.factorization p
  let B : ℚ := ∏ p ∈ m.primeFactors, w p ^ s.factorization p
  have hN0 : 0 ≤ N := Finset.prod_nonneg (fun p _ => pow_nonneg (Nat.cast_nonneg p) _)
  have hA0 : 0 < A := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (by linarith [hw p hp]) _
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  have hprod : (m:ℚ) = R*N := by
    dsimp [R,N]
    exact_mod_cast radical_repetition hm
  have hweight : A ≤ (denom m s : ℚ)^3*B := denominator_weight_product hm hs w hw hwp
  have hnle : N ≤ N*((denom m s : ℚ)^3*B)/A :=
    (le_div_iff₀ hA0).2 (mul_le_mul_of_nonneg_left hweight hN0)
  have hdiag : diagonal m s w = N*B/A := by
    simp only [diagonal, N, B, A, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  calc
    (m:ℚ) = R*N := hprod
    _ ≤ R*(N*((denom m s : ℚ)^3*B)/A) := mul_le_mul_of_nonneg_left hnle hR0
    _ = _ := by rw [hdiag]; dsimp [R]; ring

#print axioms global_diagonal_bound
end DenCert

