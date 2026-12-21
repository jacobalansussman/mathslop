import OverlapPairEstimates
import OverlapBlocks
open scoped BigOperators
open ArithmeticFunction OddPerfectABC OddPerfectDenominators
namespace OverlapElementary
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem cross_gcd {x y s t : ℕ} (hxs : x.Coprime s) (hyt : y.Coprime t) :
    Nat.gcd (x*y) (s*t) = Nat.gcd x t * Nat.gcd y s := by
  apply Nat.dvd_antisymm
  · have hd := Nat.gcd_mul_left_dvd_mul_gcd (s*t) x y
    rw [hxs.symm.gcd_mul_left_cancel_right, hyt.symm.gcd_mul_right_cancel_right] at hd
    exact hd
  · exact Nat.dvd_gcd
      (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      (by simpa [mul_comm] using Nat.mul_dvd_mul (Nat.gcd_dvd_right x t) (Nat.gcd_dvd_right y s))

theorem two_prime_denominator {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    D (p^a*q^b) =
      (p^a / Nat.gcd (p^a) (g q b)) * (q^b / Nat.gcd (q^b) (g p a)) := by
  have hpq : p.Coprime q := (Nat.coprime_primes hp hq).2 hne
  have hs : S (p^a*q^b) = g p a * g q b := by
    simp only [S]
    rw [isMultiplicative_sigma.map_mul_of_coprime ((hpq.pow_left a).pow_right b)]
    simp [sigma_apply_prime_pow hp,sigma_apply_prime_pow hq,g]
  rw [D,hs,cross_gcd ((g_coprime hp).pow_left a) ((g_coprime hq).pow_left b)]
  exact Nat.mul_div_mul_comm (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)

theorem reduced_prime_power {p a s : ℕ} (hp : p.Prime) :
    ∃ i j : ℕ, i+j=a ∧ Nat.gcd (p^a) s = p^i ∧
      p^a / Nat.gcd (p^a) s = p^j := by
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_left (p^a) s)
  refine ⟨i,a-i,by omega,he,?_⟩
  rw [he, Nat.pow_div hi hp.pos]

theorem reduction_equations {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) :
    let h := Nat.gcd (p^a) (g q b)
    let k := Nat.gcd (q^b) (g p a)
    let A := p^a/h
    let B := q^b/k
    let u := g p a/k
    let v := g q b/h
    (p:ℤ)*A*h = (p-1)*u*k+1 ∧
    (q:ℤ)*B*k = (q-1)*v*h+1 := by
  dsimp only
  have hx := Nat.div_mul_cancel (Nat.gcd_dvd_left (p^a) (g q b))
  have hy := Nat.div_mul_cancel (Nat.gcd_dvd_left (q^b) (g p a))
  have hs := Nat.div_mul_cancel (Nat.gcd_dvd_right (q^b) (g p a))
  have ht := Nat.div_mul_cancel (Nat.gcd_dvd_right (p^a) (g q b))
  have hx' := congrArg (fun n : ℕ => (n:ℤ)) hx
  have hy' := congrArg (fun n : ℕ => (n:ℤ)) hy
  have hs' := congrArg (fun n : ℕ => (n:ℤ)) hs
  have ht' := congrArg (fun n : ℕ => (n:ℤ)) ht
  simp only [Nat.cast_mul, Nat.cast_pow] at hx' hy' hs' ht'
  constructor
  · have hg := g_geom p a
    rw [pow_succ] at hg
    nlinarith only [hg, congrArg (fun z : ℤ => (p:ℤ)*z) hx',
      congrArg (fun z : ℤ => ((p:ℤ)-1)*z) hs']
  · have hg := g_geom q b
    rw [pow_succ] at hg
    nlinarith only [hg, congrArg (fun z : ℤ => (q:ℤ)*z) hy',
      congrArg (fun z : ℤ => ((q:ℤ)-1)*z) ht']

#print axioms cross_gcd
#print axioms two_prime_denominator
#print axioms reduced_prime_power
#print axioms reduction_equations

/-- The determinant identities are consequences of the two geometric equations. -/
theorem determinant_identities {p q A B h k u v : ℤ}
    (he1 : p*A*h=(p-1)*u*k+1) (he2 : q*B*k=(q-1)*v*h+1) :
    let δ := p*q*A*B-(p-1)*(q-1)*u*v
    δ*h=q*B+(p-1)*u ∧ δ*k=p*A+(q-1)*v := by
  dsimp only
  constructor
  · nlinarith only [congrArg (fun z : ℤ => q*B*z) he1,
      congrArg (fun z : ℤ => (p-1)*u*z) he2]
  · nlinarith only [congrArg (fun z : ℤ => p*A*z) he2,
      congrArg (fun z : ℤ => (q-1)*v*z) he1]

theorem power_sub_one (p : ℤ) (a : ℕ) : p-1 ∣ p^a-1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨p*t+1,?_⟩
    rw [pow_succ]
    nlinarith only [congrArg (fun z : ℤ => p*z) ht]

theorem determinant_divisibility {p q A B h k u v δ : ℤ}
    (hi : ∃ i : ℕ, h=p^i) (hj : ∃ j : ℕ, k=q^j)
    (hh : δ*h=q*B+(p-1)*u) (hk : δ*k=p*A+(q-1)*v) :
    q-1 ∣ p*A-δ ∧ p-1 ∣ q*B-δ := by
  constructor
  · have hd : q-1 ∣ k-1 := by obtain ⟨j,rfl⟩ := hj; exact power_sub_one q j
    have he : p*A-δ = δ*(k-1)-(q-1)*v := by nlinarith only [hk]
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_right _ _)
  · have hd : p-1 ∣ h-1 := by obtain ⟨i,rfl⟩ := hi; exact power_sub_one p i
    have he : q*B-δ = δ*(h-1)-(p-1)*u := by nlinarith only [hh]
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_right _ _)

theorem divisibility_max_bound {q x y : ℤ} (hq : 1<q) (hx : 1≤x) (hy : 1≤y)
    (hne : x≠y) (hd : q-1 ∣ x-y) : q≤max x y := by
  obtain ⟨t,ht⟩ := hd
  have ht0 : t≠0 := by intro he; subst t; simp at ht; exact hne (by omega)
  rcases lt_or_gt_of_ne ht0 with hh | hh
  · have hm := mul_le_mul_of_nonneg_left (show t≤ -1 by omega) (show 0≤q-1 by omega)
    have : q≤y := by nlinarith only [hm,ht,hx]
    exact this.trans (le_max_right _ _)
  · have hm := mul_le_mul_of_nonneg_left (show 1≤t by omega) (show 0≤q-1 by omega)
    have : q≤x := by nlinarith only [hm,ht,hy]
    exact this.trans (le_max_left _ _)

theorem divisibility_half_bound {q x : ℤ} (hq : 1<q) (hx : 1<x)
    (hne : q≠x) (hd : q-1 ∣ x-1) : 2*q≤x+1 := by
  obtain ⟨t,ht⟩ := hd
  have htpos : 0<t := by
    by_contra! hn
    have hm := mul_nonpos_of_nonneg_of_nonpos (show 0≤q-1 by omega) hn
    nlinarith only [hm,ht,hx]
  have htne : t≠1 := by intro he; subst t; simp at ht; exact hne (by omega)
  have hm := mul_le_mul_of_nonneg_left (show 2≤t by omega) (show 0≤q-1 by omega)
  nlinarith only [hm,ht]

theorem power_gap {q B k : ℕ} (hq : 1<q) (hB : ∃ b : ℕ, B=q^b)
    (hk : ∃ j : ℕ, k=q^j) (hgap : k<q*B) : k≤B := by
  obtain ⟨b,rfl⟩ := hB
  obtain ⟨j,rfl⟩ := hk
  have hj : j≤b := by
    by_contra! hn
    have hh := Nat.pow_le_pow_right (by omega : 0<q) (show b+1≤j by omega)
    rw [pow_succ] at hh
    nlinarith only [hh,hgap]
  exact Nat.pow_le_pow_right (by omega) hj

#print axioms determinant_identities
#print axioms determinant_divisibility
#print axioms divisibility_max_bound
#print axioms divisibility_half_bound
#print axioms power_gap

end OverlapElementary
