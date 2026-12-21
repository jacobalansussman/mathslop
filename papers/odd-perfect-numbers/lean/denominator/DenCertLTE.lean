import DenCertOrder
import DenCertSigma
import Mathlib.NumberTheory.Multiplicity
namespace DenCert

theorem sigmaPower_pos (p a : ℕ) : 0 < sigmaPower p a := by
  cases a <;> simp [sigmaPower]

theorem geom_identity (p a : ℕ) (hp : 1 < p) :
    (p-1)*sigmaPower p a+1 = p^(a+1) := by
  have hs : p-1+1=p := by omega
  induction a with
  | zero => simp [sigmaPower]; omega
  | succ a ih =>
    rw [sigmaPower, pow_succ]
    have hh := congrArg (fun x : ℕ => p*x) ih
    nlinarith

theorem geom_factorization (p a q : ℕ) (hp : 1 < p) :
    (sigmaPower p a).factorization q + (p-1).factorization q =
      (p^(a+1)-1).factorization q := by
  have hid : p^(a+1)-1 = sigmaPower p a*(p-1) := by
    rw [← geom_identity p a hp]
    simp [mul_comm]
  rw [hid, Nat.factorization_mul (sigmaPower_pos p a).ne' (by omega)]
  rfl

theorem pow_sub_dvd_iff_order (p : ℕ) (e : OrdEntry) (hp : 1 < p)
    (hq : 1 < e.q) (hc : orderCheck p e = true) (k : ℕ) :
    e.q ∣ p^k-1 ↔ e.d ∣ k := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ (by omega : 1 ≤ p)),
    Nat.cast_pow, Nat.cast_one, sub_eq_zero]
  exact (checked_order_dvd_iff p e hq hc k).symm

theorem pow_sub_valuation {p q d k : ℕ} (hp : 1 < p)
    (hq : q.Prime) (hqodd : Odd q) (hqp : ¬q ∣ p)
    (hd : 0 < d) (hdq : d ∣ q-1) (hdk : d ∣ k) (hk : 0 < k)
    (hpow : q ∣ p^d-1) :
    (p^k-1).factorization q =
      (p^d-1).factorization q + k.factorization q := by
  let : Fact q.Prime := ⟨hq⟩
  have hq2 := hq.two_le
  have hqd : ¬q ∣ d := by
    apply Nat.not_dvd_of_pos_of_lt hd
    have hle := Nat.le_of_dvd (by omega : 0 < q-1) hdq
    omega
  have hqdp : ¬q ∣ p^d := fun h => hqp (hq.dvd_of_dvd_pow h)
  have hkd : 0 < k/d := Nat.div_pos (Nat.le_of_dvd hk hdk) hd
  have hb : 1 < p^d := Nat.one_lt_pow hd.ne' hp
  have he : p^k = (p^d)^(k/d) := by
    rw [← pow_mul, Nat.mul_div_cancel' hdk]
  have hquot : (k/d).factorization q = k.factorization q := by
    rw [Nat.factorization_div hdk]
    simp [Nat.factorization_eq_zero_of_not_dvd hqd]
  have h := Nat.multiplicity_pow_sub_pow (p:=q) (x:=p^d) (y:=1)
    hqodd hb (by simpa using hpow) hqdp hkd.ne'
  simp only [one_pow, ← Nat.factorization_def _ hq] at h
  rw [← he, hquot] at h
  exact h

theorem checked_geom_valuation (p : ℕ) (e : OrdEntry)
    (hp : 1 < p) (hq : e.q.Prime) (hqodd : Odd e.q)
    (hqp : ¬e.q ∣ p) (hc : orderCheck p e = true) (a : ℕ) :
    (sigmaPower p a).factorization e.q =
      if e.d ∣ a+1 then e.c + (a+1).factorization e.q else 0 := by
  have hc' := hc
  simp only [orderCheck, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    decide_eq_true_eq] at hc'
  have hd : 0 < e.d := by tauto
  have hdq : e.d ∣ e.q-1 := Nat.dvd_of_mod_eq_zero (by tauto)
  have hcval : e.c = if e.d=1 then 0 else val e.q (p^e.d-1) := by tauto
  have hbase : e.q ∣ p^e.d-1 :=
    (pow_sub_dvd_iff_order p e hp hq.one_lt hc e.d).2 (dvd_refl _)
  have hfac := geom_factorization p a e.q hp
  by_cases hdiv : e.d ∣ a+1
  · rw [ite_eq_left hdiv]
    have h := pow_sub_valuation hp hq hqodd hqp hd hdq hdiv (by omega) hbase
    by_cases he : e.d=1
    · have hc0 : e.c=0 := by simpa [he] using hcval
      rw [he, pow_one] at h
      omega
    · have hnot : ¬ e.q ∣ p-1 := by
        intro hx
        have hx' : e.d ∣ 1 :=
          (pow_sub_dvd_iff_order p e hp hq.one_lt hc 1).1 (by simpa using hx)
        exact he (Nat.eq_one_of_dvd_one hx')
      have hz := Nat.factorization_eq_zero_of_not_dvd hnot
      have hpw : p^e.d-1 ≠ 0 := by
        have := Nat.one_lt_pow hd.ne' hp
        omega
      have hcv : e.c=(p^e.d-1).factorization e.q := by
        simpa [he, val_spec e.q _ hq hpw] using hcval
      omega
  · rw [ite_eq_right hdiv]
    have hnot : ¬ e.q ∣ p^(a+1)-1 := by
      exact fun h => hdiv ((pow_sub_dvd_iff_order p e hp hq.one_lt hc (a+1)).1 h)
    have hz := Nat.factorization_eq_zero_of_not_dvd hnot
    omega

#print axioms checked_geom_valuation
end DenCert

