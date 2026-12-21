import OverlapCertBridges
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.Positivity
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
namespace OverlapCert

def weight (r : Row) : ℚ := (r.w : ℚ)/scale
def eweight (e : Entry) : ℚ := (e.w : ℚ)/scale
def modelZ (r : Row) (a : ℕ) : ℕ :=
  (r.orders.map (fun e => e.q^modelVal e a)).prod
def charge (e : Entry) (v : ℕ) : ℚ :=
  eweight e ^ v * e.z^(v%2) / e.zp^(2*(v%2))
def modelB (r : Row) (a : ℕ) : ℚ :=
  (r.orders.map (fun e => charge e (modelVal e a))).prod
def abundancyPower (p a : ℕ) : ℚ :=
  ((p : ℚ)^(a+1)-1)/((p : ℚ)^a*(p-1))
def modelT (r : Row) (h a : ℕ) : ℚ :=
  (r.p : ℚ)^(2*(a-1))*r.z^(a%2)*modelB r a /
    (weight r^a * abundancyPower r.p a^h)
def caseMax (r : Row) (a : ℕ) : ℚ := if a%2=0 then r.evenMax else r.oddMax

def TableOK (c : Cert) : Prop :=
  ∀ r ∈ c.rows,
    r.p.Prime ∧ Odd r.p ∧ (2*(r.p:ℚ))^2 ≤ weight r ∧
    1 ≤ r.z ∧ r.z ≤ weight r ∧ weight r*r.z ≤ (r.p:ℚ)^c.B ∧
    1 ≤ r.evenMax ∧ 1 ≤ r.oddMax ∧
    (r.orders.map (·.q)).Nodup ∧
    ∀ e ∈ r.orders, e.q.Prime ∧ Odd e.q ∧ e.q ≠ r.p ∧
      orderCheck r.p e = true ∧
      1 ≤ eweight e ∧ 1 ≤ e.z ∧ 1 ≤ e.zp ∧
      eweight e*e.z ≤ (e.q:ℚ)^c.B

def FiniteOK (c : Cert) : Prop :=
  ∀ r ∈ c.rows, ∀ a ∈ (List.range r.cutoff).drop 1,
    admissible r.p a = true →
    r.p^(c.B-2)*modelZ r a^c.B ≤ 4^a ∨
    modelT r c.h a ≤ caseMax r a

theorem charge_nonneg (e : Entry) (v : ℕ)
    (hw : 0 ≤ eweight e) (hz : 0 ≤ e.z) (hzp : 0 ≤ e.zp) :
    0 ≤ charge e v := by unfold charge; positivity

theorem charge_bound (e : Entry) (v B : ℕ)
    (hw : 1 ≤ eweight e) (hz : 1 ≤ e.z) (hzp : 1 ≤ e.zp)
    (hbound : eweight e*e.z ≤ (e.q:ℚ)^B) :
    charge e v ≤ ((e.q:ℚ)^v)^B := by
  have hv : v%2 ≤ v := Nat.mod_le _ _
  have hp := pow_le_pow_right₀ hz hv
  have hd : 1 ≤ e.zp^(2*(v%2)) := one_le_pow₀ hzp
  have hn : 0 ≤ eweight e^v*e.z^(v%2) := by positivity
  calc
    charge e v ≤ eweight e^v*e.z^(v%2) := (div_le_iff₀ (by linarith)).2 (le_mul_of_one_le_right hn hd)
    _ ≤ eweight e^v*e.z^v := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (eweight e*e.z)^v := (mul_pow _ _ _).symm
    _ ≤ ((e.q:ℚ)^B)^v := pow_le_pow_left₀ (by positivity) hbound _
    _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; exact Nat.mul_comm _ _

theorem list_prod_pow (xs : List ℚ) (B : ℕ) :
    (xs.map (fun x => x^B)).prod = xs.prod^B := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_pow]

theorem modelB_bound {c : Cert} (hc : TableOK c) {r : Row}
    (hr : r ∈ c.rows) (a : ℕ) :
    0 ≤ modelB r a ∧ modelB r a ≤ (modelZ r a : ℚ)^c.B := by
  have hentries := (hc r hr).2.2.2.2.2.2.2.2.2
  have hnn : ∀ e ∈ r.orders, 0 ≤ charge e (modelVal e a) := by
    intro e he
    have hh := hentries e he
    apply charge_nonneg <;> linarith [hh.2.2.2.2.1, hh.2.2.2.2.2.1, hh.2.2.2.2.2.2.1]
  constructor
  · apply List.prod_nonneg
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact hnn e he
  · have hle := List.prod_map_le_prod_map₀
      (fun e : Entry => charge e (modelVal e a))
      (fun e : Entry => ((e.q:ℚ)^modelVal e a)^c.B) hnn
      (fun e he => by
        have hh := hentries e he
        exact charge_bound e _ _ hh.2.2.2.2.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2)
    have hpw := list_prod_pow (r.orders.map (fun e => (e.q:ℚ)^modelVal e a)) c.B
    simp only [List.map_map, Function.comp_def] at hpw
    rw [hpw] at hle
    simpa [modelB, modelZ, Nat.cast_list_prod, List.map_map, Function.comp_def] using hle

theorem abundancyPower_ge_one (p a : ℕ) (hp : p.Prime) :
    1 ≤ abundancyPower p a := by
  have hp1 : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have ha : (1:ℚ) ≤ (p:ℚ)^a := one_le_pow₀ hp1.le
  unfold abundancyPower
  apply (le_div_iff₀ (by positivity)).2
  rw [pow_succ]
  nlinarith

theorem modelT_envelope {c : Cert} (hc : TableOK c) {r : Row}
    (hr : r ∈ c.rows) (hB : 2 ≤ c.B) (a : ℕ) (ha : 1 ≤ a) :
    modelT r c.h a ≤ (r.p:ℚ)^(c.B-2)*(modelZ r a:ℚ)^c.B / 4^a := by
  have hh := hc r hr
  have hp : (0:ℚ) < r.p := by exact_mod_cast hh.1.pos
  have hp1 : (1:ℚ) ≤ r.p := by exact_mod_cast hh.1.one_le
  have hw : 0 < weight r := lt_of_lt_of_le (by positivity) hh.2.2.1
  have hz : 1 ≤ r.z := hh.2.2.2.1
  have hzw : r.z ≤ weight r := hh.2.2.2.2.1
  have hwz : weight r*r.z ≤ (r.p:ℚ)^c.B := hh.2.2.2.2.2.1
  have hwi : 1 ≤ weight r := hz.trans hzw
  have hzp : r.z ≤ (r.p:ℚ)^c.B :=
    (le_mul_of_one_le_left (by linarith) hwi).trans hwz
  have heps : r.z^(a%2) ≤ (r.p:ℚ)^c.B := by
    calc
      _ ≤ r.z^1 := pow_le_pow_right₀ hz (by omega)
      _ = r.z := pow_one _
      _ ≤ _ := hzp
  have hi := abundancyPower_ge_one r.p a hh.1
  have hden : (4*(r.p:ℚ)^2)^a ≤ weight r^a * abundancyPower r.p a^c.h := by
    calc
      _ ≤ weight r^a := pow_le_pow_left₀ (by positivity) (by nlinarith [hh.2.2.1]) _
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hi)
  have hb := modelB_bound hc hr a
  have hnum : (r.p:ℚ)^(2*(a-1))*r.z^(a%2)*modelB r a ≤
      (r.p:ℚ)^(2*(a-1))*(r.p:ℚ)^c.B*(modelZ r a:ℚ)^c.B := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left heps (by positivity)) hb.2 hb.1 (by positivity)
  have heq : (r.p:ℚ)^(2*(a-1))*(r.p:ℚ)^c.B =
      (r.p:ℚ)^(c.B-2)*((r.p:ℚ)^2)^a := by
    rw [←pow_mul, ←pow_add, ←pow_add]
    congr 1
    omega
  calc
    modelT r c.h a ≤
        ((r.p:ℚ)^(2*(a-1))*(r.p:ℚ)^c.B*(modelZ r a:ℚ)^c.B) /
          (weight r^a*abundancyPower r.p a^c.h) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ ((r.p:ℚ)^(2*(a-1))*(r.p:ℚ)^c.B*(modelZ r a:ℚ)^c.B) /
          (4*(r.p:ℚ)^2)^a :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by rw [heq, mul_pow]; field_simp

#print axioms modelT_envelope
end OverlapCert
