import OverlapCertLocalAll
import OverlapCertGlobalCharging
import DenCertProduct
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
namespace OverlapCert

def support (c : Cert) : Finset ℕ := (c.rows.map (·.p)).toFinset
def lookupRow (c : Cert) (p : ℕ) : Option Row := c.rows.find? (fun r => r.p==p)
def W (c : Cert) (p : ℕ) : ℚ := ((lookupRow c p).map weight).getD 1
def E (c : Cert) (p : ℕ) : ℚ := ((lookupRow c p).map (·.evenMax)).getD 1
def O (c : Cert) (p : ℕ) : ℚ := ((lookupRow c p).map (·.oddMax)).getD 1
def Zpair (c : Cert) (q p : ℕ) : ℚ :=
  ((lookupRow c p).bind (fun r => (r.orders.find? (fun e => e.q==q)).map (·.zp))).getD 1
def multiplier (c : Cert) : ℚ :=
  (c.rows.map (fun r => O c r.p/E c r.p)).foldl max 1
def aggregate (c : Cert) : ℚ := (∏ p ∈ support c,E c p)*multiplier c

def CanonicalOK (c : Cert) : Prop :=
  (∀ r ∈ c.rows,
    weight r=W c r.p ∧ r.z=zProd (support c) (Zpair c) r.p ∧
    r.evenMax=E c r.p ∧ r.oddMax=O c r.p ∧
    (r.orders.map (·.q)).Nodup ∧
    (r.orders.map (·.q)).toFinset=(support c).erase r.p ∧
    ∀ e ∈ r.orders, eweight e=W c e.q ∧
      e.z=zProd (support c) (Zpair c) e.q ∧ e.zp=Zpair c e.q r.p) ∧
  (∀ p ∈ support c,
    p.Prime ∧ Odd p ∧ 1 ≤ W c p ∧ 1 ≤ E c p ∧ 1 ≤ O c p ∧
    zProd (support c) (Zpair c) p ≤ W c p ∧
    W c p*zProd (support c) (Zpair c) p ≤ (p:ℚ)^c.B ∧
    ∀ q ∈ support c,1 ≤ Zpair c p q) ∧
  1 ≤ multiplier c ∧
  (∀ p ∈ support c,O c p ≤ E c p*multiplier c) ∧
  aggregate c*2^(max c.h c.B) ≤ (c.C:ℚ)^2

def localFactor (c : Cert) (p a : ℕ) : ℚ :=
  (p:ℚ)^(2*(a-1))*zProd (support c) (Zpair c) p^(a%2) *
    (∏ q ∈ support c,
      W c q^((ArithmeticFunction.sigma 1 (p^a)).factorization q) *
      zProd (support c) (Zpair c) q^(((ArithmeticFunction.sigma 1 (p^a)).factorization q)%2) /
      Zpair c q p^(2*(((ArithmeticFunction.sigma 1 (p^a)).factorization q)%2))) /
    (W c p^a*((ArithmeticFunction.sigma 1 (p^a):ℚ)/(p:ℚ)^a)^c.h)

theorem self_sigma_factorization {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (ArithmeticFunction.sigma 1 (p^a)).factorization p=0 := by
  rw [←DenCert.sigmaPower_eq_sigma_prime_pow hp]
  have hm : DenCert.sigmaPower p a%p=1 := by
    cases a <;> simp [DenCert.sigmaPower,Nat.add_mod,Nat.mod_eq_of_lt hp.one_lt]
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have := Nat.mod_eq_zero_of_dvd hd
  omega

theorem actualT_eq_local {c : Cert} (hc : TableOK c) (hk : CanonicalOK c)
    {r : Row} (hr : r ∈ c.rows) (a : ℕ) :
    actualT r c.h a=localFactor c r.p a := by
  have hh := hk.1 r hr
  let F := fun q => W c q^((ArithmeticFunction.sigma 1 (r.p^a)).factorization q) *
      zProd (support c) (Zpair c) q^(((ArithmeticFunction.sigma 1 (r.p^a)).factorization q)%2) /
      Zpair c q r.p^(2*(((ArithmeticFunction.sigma 1 (r.p^a)).factorization q)%2))
  have hprod : (r.orders.map (fun e => charge e
      ((ArithmeticFunction.sigma 1 (r.p^a)).factorization e.q))).prod =
      ∏ q ∈ support c,F q := by
    have heq : (r.orders.map (fun e => charge e
        ((ArithmeticFunction.sigma 1 (r.p^a)).factorization e.q))).prod =
        ((r.orders.map (·.q)).map F).prod := by
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro e he
      have he' := hh.2.2.2.2.2.2 e he
      simp only [charge,he'.1,he'.2.1,he'.2.2,F,Function.comp_apply]
    rw [heq,←List.prod_toFinset F hh.2.2.2.2.1,hh.2.2.2.2.2.1]
    apply Finset.prod_subset (Finset.erase_subset _ _)
    intro q hq hn
    have he : q=r.p := by simpa [hq] using hn
    subst q
    simp [F,self_sigma_factorization (hc r hr).1]
  simp only [actualT,localFactor,hh.1,hh.2.1,hprod,F]

theorem local_zero (c : Cert) (p : ℕ) : localFactor c p 0=1 := by simp [localFactor]

theorem local_bound {c : Cert} (hc : TableOK c) (hk : CanonicalOK c)
    (hf : FiniteOK c) (hB : c.B=4 ∨ c.B=5)
    (hrows : c.rows.all (rowCheck c.B c.h)=true)
    {p : ℕ} (hp : p ∈ support c) (a : ℕ) (ha : admissible p a=true) :
    localFactor c p a ≤ if a%2=0 then E c p else O c p := by
  have hex : ∃ r ∈ c.rows,r.p=p := by
    simpa only [support,List.mem_toFinset,List.mem_map] using hp
  obtain ⟨r,hr,rfl⟩ := hex
  have hh := hk.1 r hr
  by_cases hz : a=0
  · subst a
    simpa only [local_zero,Nat.zero_mod,ite_true] using (hk.2.1 r.p hp).2.2.2.1
  · have hb := actual_local_all_exponents hc hf hB hrows hr a (by omega) ha
    rw [actualT_eq_local hc hk hr] at hb
    simpa only [caseMax,hh.2.2.1,hh.2.2.2.1] using hb

#print axioms local_bound
end OverlapCert
