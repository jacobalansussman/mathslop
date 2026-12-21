import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
namespace MultiplierTransferRadical
def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p
lemma rad_pos (n : ℕ) : 0<radical n := by
  unfold radical
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

lemma rad_dvd (n : ℕ) (hn : n ≠ 0) : radical n ∣ n := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have h := (Nat.mem_primeFactors.mp hp)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (h.1.factorization_pos_of_dvd hn h.2.1).ne'
  rw [hk,pow_succ]
  exact dvd_mul_left _ _

lemma rad_le {n : ℕ} (hn : 0<n) : radical n ≤ n := Nat.le_of_dvd hn (rad_dvd n hn.ne')

lemma rad_dvd_of_dvd {m n : ℕ} (hn : n ≠ 0) (h : m∣n) :
    radical m ∣ radical n :=
  Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (Nat.primeFactors_mono h hn)

lemma rad_mul_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    radical (m*n) ≤ radical m*radical n := by
  unfold radical
  rw [Nat.primeFactors_mul hm hn]
  have h := Finset.prod_union_inter (s₁:=m.primeFactors) (s₂:=n.primeFactors) (f:=fun p=>p)
  rw [← h]
  refine Nat.le_mul_of_pos_right _ (Finset.prod_pos ?_)
  exact fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos

lemma rad_sq_le {A : ℕ} (hA : 0<A) (h : IsSquare A) : radical A ^ 2 ≤ A := by
  obtain ⟨a,rfl⟩ := h
  rw [← pow_two] at hA ⊢ 
  have ha : 0<a := by
    by_contra! hzero
    have hz : a=0 := by omega
    simp [hz] at hA
  simpa [radical,Nat.primeFactors_pow _ (by decide : (2:ℕ)≠0)] using
    (Nat.pow_le_pow_left (rad_le ha) 2)

lemma rad_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) : radical (p^k)=p := by
  simp [radical,Nat.primeFactors_pow p hk,hp.primeFactors]

theorem multiplier_radical_bound (p b t v U A d : ℕ)
 (hp : p.Prime) (hv : 0<v) (hU : 0<U) (hA : 0<A)
 (hw : p^(b+1)+v ∣ (p-1)*U*A) (hval : p^t*v ≤ p*d) :
 p^t*radical (p^(b+1)*v*(p^(b+1)+v)) ≤ p^3*d*U*radical A := by
 have hpw : 0<p^(b+1) := pow_pos hp.pos _
 have hsum : 0<p^(b+1)+v := by omega
 have hp1 : 0<p-1 := by have := hp.one_lt; omega
 have hc : 0<(p-1)*U := Nat.mul_pos hp1 hU
 have hca : 0<(p-1)*U*A := Nat.mul_pos hc hA
 have hrw := (Nat.le_of_dvd (rad_pos _) (rad_dvd_of_dvd hca.ne' hw)).trans
   ((rad_mul_le hc.ne' hA.ne').trans (Nat.mul_le_mul_right _ (rad_le hc)))
 have hruv := rad_mul_le hpw.ne' hv.ne'
 rw [rad_prime_pow hp (by omega)] at hruv
 have hr := (rad_mul_le (Nat.mul_pos hpw hv).ne' hsum.ne').trans
   (Nat.mul_le_mul (hruv.trans (Nat.mul_le_mul_left _ (rad_le hv))) hrw)
 calc
  p^t*radical (p^(b+1)*v*(p^(b+1)+v)) ≤ p^t*((p*v)*((p-1)*U*radical A)) :=
    Nat.mul_le_mul_left _ hr
  _ = (p^t*v)*(p*(p-1)*U*radical A) := by ring
  _ ≤ (p*d)*(p*(p-1)*U*radical A) := Nat.mul_le_mul_right _ hval
  _ = (p-1)*(p^2*d*U*radical A) := by ring
  _ ≤ p*(p^2*d*U*radical A) := Nat.mul_le_mul_right _ (Nat.sub_le p 1)
  _ = p^3*d*U*radical A := by ring

def ABC1001At (C : ℕ) : Prop :=
 ∀ a b : ℕ, 0<a → 0<b → a.Coprime b →
 (a+b)^1000 ≤ C*(radical (a*b*(a+b)))^1001

theorem multiplier_abc_radical (C p b t v U A d : ℕ)
 (habc : ABC1001At C) (hp : p.Prime) (hv : 0<v) (hU : 0<U) (hA : 0<A)
 (hw : p^(b+1)+v ∣ (p-1)*U*A) (hval : p^t*v ≤ p*d)
 (hcop : (p^(b+1)).Coprime v) :
 (p^(b+1))^1000*(p^t)^1001 ≤ C*(p^3*d*U*radical A)^1001 := by
 have ha := habc _ _ (pow_pos hp.pos _) hv hcop
 have hu : (p^(b+1))^1000 ≤ (p^(b+1)+v)^1000 :=
   Nat.pow_le_pow_left (Nat.le_add_right _ _) _
 have hr := multiplier_radical_bound p b t v U A d hp hv hU hA hw hval
 calc
  (p^(b+1))^1000*(p^t)^1001 ≤
    (C*(radical (p^(b+1)*v*(p^(b+1)+v)))^1001)*(p^t)^1001 :=
      Nat.mul_le_mul_right _ (hu.trans ha)
  _ = C*(p^t*radical (p^(b+1)*v*(p^(b+1)+v)))^1001 := by
    rw [mul_pow]; ring
  _ ≤ C*(p^3*d*U*radical A)^1001 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)
#print axioms multiplier_radical_bound
#print axioms multiplier_abc_radical
theorem radical_from_reduction (C p b t v U A d e : ℕ)
 (habc : ABC1001At C) (hp : p.Prime) (hv : 0<v) (hU : 0<U) (hA : 0<A)
 (hbalance : e*(p^(b+1)+v)=(p-1)*U*A)
 (hlocal : p^t*v+1=(p-1)*d)
 (hprimitive : ¬p∣p^(b+1)+v) :
 (p^(b+1))^1000*(p^t)^1001 ≤ C*(p^3*d*U*radical A)^1001 := by
 apply multiplier_abc_radical C p b t v U A d habc hp hv hU hA
 · exact ⟨e,by rw [←hbalance]; ring⟩
 · have hh := Nat.mul_le_mul_right d (Nat.sub_le p 1)
   omega
 · apply Nat.Coprime.pow_left
   apply hp.coprime_iff_not_dvd.mpr
   intro hd
   apply hprimitive
   exact Nat.dvd_add (dvd_pow_self p (by omega : b+1≠0)) hd

theorem square_radical_saving (L C B R Q A : ℕ)
 (h : L ≤ C*(B*R)^1001) (hA : R^2*Q^2=A) :
 L^2*Q^2002 ≤ C^2*B^2002*A^1001 := by
 have hs : R^2002*Q^2002=A^1001 := by
   calc
    R^2002*Q^2002=(R^2*Q^2)^1001 := by simp only [mul_pow,←pow_mul]
    _=A^1001 := by rw [hA]
 calc
  L^2*Q^2002 ≤ (C*(B*R)^1001)^2*Q^2002 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
  _ = C^2*B^2002*(R^2002*Q^2002) := by simp only [mul_pow,←pow_mul]; ring
  _ = C^2*B^2002*A^1001 := by rw [hs]
#print axioms radical_from_reduction
#print axioms square_radical_saving
theorem second_carry_congruence (r j R D W : ℤ) (hr : r≠0)
 (hR : R=r*j) (hW : W=4*R-D) (hdiv : r^2∣R-r*D) : r∣j+W := by
 obtain ⟨k,hk⟩ := hdiv
 have he : j-D=r*k := by
   apply mul_left_cancel₀ hr
   rw [hR] at hk
   nlinarith [hk]
 use k+4*j
 rw [hW,hR]
 nlinarith [he]
theorem second_carry_dichotomy (r j W : ℕ) (hpos : 0<j+W)
 (hdiv : r∣j+W) : r^2≤2*r*j ∨ r≤2*W := by
 have hb := Nat.le_of_dvd hpos hdiv
 by_cases hj : r≤2*j
 · left
   nlinarith [Nat.mul_le_mul_left r hj]
 · right
   omega
#print axioms second_carry_congruence
#print axioms second_carry_dichotomy
end MultiplierTransferRadical


