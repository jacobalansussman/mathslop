import DenCertSemanticChecks
import DenCertCombined
import Mathlib.Algebra.BigOperators.Group.List.Basic
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace DenCert

theorem support_exists {p : ℕ} (hp : p ∈ support) : ∃ r ∈ rows, r.p=p := by
  simpa only [support, List.mem_toFinset, List.mem_map] using hp

theorem row_mem_support {r : Row} (hr : r ∈ rows) : r.p ∈ support := by
  simp only [support, List.mem_toFinset, List.mem_map]
  exact ⟨r,hr,rfl⟩

theorem support_properties {p : ℕ} (hp : p ∈ support) :
    p.Prime ∧ Odd p ∧ 2*(p:ℚ) ≤ weight p ∧ weight p ≤ (p:ℚ)^3 ∧
      1 ≤ evenMax p ∧ 1 ≤ oddMax p := by
  obtain ⟨r,hr,rfl⟩ := support_exists hp
  have h := semantic_table.2 r hr
  tauto

theorem weight_ge_one {p : ℕ} (hp : p ∈ support) : 1 ≤ weight p := by
  have h := support_properties hp
  have hp2 := h.1.two_le
  have hp2' : (2:ℚ) ≤ p := by exact_mod_cast hp2
  linarith [h.2.2.1]

theorem order_entry_support {r : Row} (hr : r ∈ rows) {e : OrdEntry}
    (he : e ∈ r.orders) : e.q ≠ r.p ∧ e.q ∈ support := by
  have h := semantic_table.2 r hr
  have hqs : (r.orders.map (·.q)).toFinset = support.erase r.p := by tauto
  have hm : e.q ∈ (r.orders.map (·.q)).toFinset := by
    simp only [List.mem_toFinset,List.mem_map]
    exact ⟨e,he,rfl⟩
  rw [hqs] at hm
  exact Finset.mem_erase.mp hm

theorem order_entry_checked {r : Row} (hr : r ∈ rows) {e : OrdEntry}
    (he : e ∈ r.orders) : orderCheck r.p e = true := by
  have hc := List.all_eq_true.mp finite_verified r hr
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hall : r.orders.all (orderCheck r.p) = true := by tauto
  exact List.all_eq_true.mp hall e he

theorem modelV_actual {r : Row} (hr : r ∈ rows) {e : OrdEntry}
    (he : e ∈ r.orders) (a : ℕ) :
    modelV e a = (ArithmeticFunction.sigma 1 (r.p^a)).factorization e.q := by
  have hp := (support_properties (row_mem_support hr)).1
  have hsup := order_entry_support hr he
  have hq := support_properties hsup.2
  have hnot : ¬ e.q ∣ r.p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h1 | h2
    · exact hq.1.ne_one h1
    · exact hsup.1 h2
  have h := checked_geom_valuation r.p e hp.one_lt hq.1 hq.2.1 hnot
    (order_entry_checked hr he) a
  rw [sigmaPower_eq_sigma_prime_pow hp] at h
  simpa only [modelV, val_spec e.q (a+1) hq.1 (by omega)] using h.symm

theorem self_sigma_factorization {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (ArithmeticFunction.sigma 1 (p^a)).factorization p = 0 := by
  rw [← sigmaPower_eq_sigma_prime_pow hp]
  have hm : sigmaPower p a % p = 1 := by
    cases a <;> simp [sigmaPower,Nat.add_mod,Nat.mod_eq_of_lt hp.one_lt]
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have := Nat.mod_eq_zero_of_dvd hd
  omega

theorem modelB_actual {r : Row} (hr : r ∈ rows) (a : ℕ) :
    modelB r a = ∏ q ∈ support,
      weight q ^ (ArithmeticFunction.sigma 1 (r.p^a)).factorization q := by
  let f : ℕ → ℚ := fun q =>
    weight q ^ (ArithmeticFunction.sigma 1 (r.p^a)).factorization q
  have h := semantic_table.2 r hr
  have hn : (r.orders.map (·.q)).Nodup := by tauto
  have hqs : (r.orders.map (·.q)).toFinset = support.erase r.p := by tauto
  have heq : modelB r a = ((r.orders.map (·.q)).map f).prod := by
    simp only [modelB,List.map_map]
    congr 1
    apply List.map_congr_left
    intro e he
    simp only [Function.comp_apply,f,modelV_actual hr he a]
  rw [heq, ← List.prod_toFinset f hn, hqs]
  apply Finset.prod_subset (Finset.erase_subset _ _)
  intro q _ hnot
  have hqp : q=r.p := by
    by_contra hne
    exact hnot (Finset.mem_erase.mpr ⟨hne, by assumption⟩)
  subst q
  simp [self_sigma_factorization (support_properties (row_mem_support hr)).1]

theorem modelT_actual {r : Row} (hr : r ∈ rows) (a : ℕ) :
    modelT r a = localActual support weight r.p a := by
  rw [modelT,localActual,modelB_actual hr a]

theorem weighted_list_bound (es : List OrdEntry) (v : OrdEntry → ℕ)
    (hw : ∀ e ∈ es, 0 ≤ weight e.q ∧ weight e.q ≤ (e.q:ℚ)^3) :
    (es.map (fun e => weight e.q ^ v e)).prod ≤
      ((es.map (fun e => e.q ^ v e)).prod : ℚ)^3 := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := hw e (by simp)
    have ht : ∀ x ∈ es, 0 ≤ weight x.q ∧ weight x.q ≤ (x.q:ℚ)^3 :=
      fun x hx => hw x (by simp [hx])
    have hbase : weight e.q ^ v e ≤ ((e.q:ℚ)^v e)^3 := by
      calc
        _ ≤ ((e.q:ℚ)^3)^v e := pow_le_pow_left₀ he.1 he.2 _
        _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; omega
    simp only [List.map_cons,List.prod_cons,Nat.cast_mul,Nat.cast_pow,mul_pow]
    apply mul_le_mul hbase (ih ht)
    · apply List.prod_nonneg
      intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      exact pow_nonneg (ht u hu).1 _
    · exact pow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _

theorem modelB_bound {r : Row} (hr : r ∈ rows) (a : ℕ) :
    0 ≤ modelB r a ∧ modelB r a ≤ (modelZ r a : ℚ)^3 := by
  have hw : ∀ e ∈ r.orders, 0 ≤ weight e.q ∧ weight e.q ≤ (e.q:ℚ)^3 := by
    intro e he
    have hs := (order_entry_support hr he).2
    exact ⟨le_trans (by norm_num) (weight_ge_one hs), (support_properties hs).2.2.2.1⟩
  constructor
  · apply List.prod_nonneg
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact pow_nonneg (hw e he).1 _
  · exact weighted_list_bound r.orders (fun e => modelV e a) hw

theorem modelT_le_one {r : Row} (hr : r ∈ rows) (a : ℕ) (ha : 1 ≤ a)
    (hz : modelZ r a ^ 3 ≤ r.p*2^a) : modelT r a ≤ 1 := by
  have hs := support_properties (row_mem_support hr)
  have hp : (0:ℚ) < r.p := by exact_mod_cast hs.1.pos
  have hB := modelB_bound hr a
  have h := local_envelope (r.p:ℚ) (weight r.p) (modelZ r a : ℚ) (modelB r a) a
    hp hs.2.2.1 hB.1 hB.2 ha
  apply h.trans
  apply (div_le_iff₀ (mul_pos hp (pow_pos (by norm_num : (0:ℚ)<2) a))).2
  have hz' : (modelZ r a : ℚ)^3 ≤ (r.p:ℚ)*2^a := by exact_mod_cast hz
  simpa using hz'

#print axioms modelT_actual
#print axioms modelT_le_one
end DenCert

