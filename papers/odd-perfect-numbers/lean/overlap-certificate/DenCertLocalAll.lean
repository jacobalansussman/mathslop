import DenCertLocal
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace DenCert

theorem primePart_le (S : Finset ℕ) (n : ℕ) (hn : 0 < n) :
    (∏ q ∈ S, q^n.factorization q) ≤ n := by
  have he : (∏ q ∈ S ∩ n.primeFactors, q^n.factorization q) =
      ∏ q ∈ S, q^n.factorization q := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro q hq hnq
    have hnot : q ∉ n.primeFactors := fun h => hnq (Finset.mem_inter.mpr ⟨hq,h⟩)
    have hz : n.factorization q=0 :=
      Finsupp.notMem_support_iff.mp (by simpa using hnot)
    simp [hz]
  rw [← he]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn.ne']
  apply Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_right
  · intro q _
    exact Nat.zero_le _
  · intro q hq _
    exact one_le_pow₀ (Nat.prime_of_mem_primeFactors hq).one_le

theorem modelV_le {r : Row} (hr : r ∈ rows) {e : OrdEntry}
    (he : e ∈ r.orders) (a : ℕ) :
    modelV e a ≤ e.c + (a+1).factorization e.q := by
  have hq := (support_properties (order_entry_support hr he).2).1
  unfold modelV
  split_ifs
  · rw [val_spec e.q (a+1) hq (by omega)]
  · omega

theorem constant_cube (es : List OrdEntry) :
    ((es.map (fun e => e.q^e.c)).prod)^3 =
      (es.map (fun e => e.q^(3*e.c))).prod := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.prod_cons,mul_pow,ih]
    congr 1
    rw [←pow_mul]
    congr 1
    omega

theorem modelZ_cubic_bound {r : Row} (hr : r ∈ rows) (a : ℕ) :
    modelZ r a ^ 3 ≤ tailK r*(a+1)^3 := by
  let C := (r.orders.map (fun e => e.q^e.c)).prod
  let P := (r.orders.map (fun e => e.q^(a+1).factorization e.q)).prod
  have hz : modelZ r a ≤ C*P := by
    have hpow : ∀ e ∈ r.orders,
        e.q^modelV e a ≤ e.q^e.c * e.q^(a+1).factorization e.q := by
      intro e he
      rw [←pow_add]
      exact pow_le_pow_right₀
        (support_properties (order_entry_support hr he).2).1.one_le (modelV_le hr he a)
    have h := List.prod_map_le_prod_map₀
      (fun e : OrdEntry => e.q^modelV e a)
      (fun e : OrdEntry => e.q^e.c * e.q^(a+1).factorization e.q)
      (fun _ _ => Nat.zero_le _) hpow
    simpa only [List.prod_map_mul, modelZ, C, P] using h
  have hP : P ≤ a+1 := by
    have h := semantic_table.2 r hr
    have hnodup : (r.orders.map (·.q)).Nodup := by tauto
    have hmap : P = ((r.orders.map (·.q)).map
        (fun q => q^(a+1).factorization q)).prod := by
      simp only [P,List.map_map,Function.comp_def]
    rw [hmap, ← List.prod_toFinset _ hnodup]
    exact primePart_le _ _ (by omega)
  have hza : modelZ r a ≤ C*(a+1) := hz.trans (Nat.mul_le_mul_left C hP)
  calc
    modelZ r a ^ 3 ≤ (C*(a+1))^3 := pow_le_pow_left₀ (Nat.zero_le _) hza _
    _ = C^3*(a+1)^3 := mul_pow _ _ _
    _ = tailK r*(a+1)^3 := by rw [constant_cube]; rfl

theorem local_all_exponents {r : Row} (hr : r ∈ rows) (a : ℕ)
    (ha : admissible r.p a = true) :
    localActual support weight r.p a ≤ caseMax r a := by
  have hs := support_properties (row_mem_support hr)
  have hM : 1 ≤ caseMax r a := by
    unfold caseMax
    split_ifs <;> tauto
  by_cases hz : a=0
  · subst a
    simpa only [localActual_zero] using hM
  rw [← modelT_actual hr a]
  by_cases hsmall : a < r.cutoff
  · have hmem : a ∈ (List.range r.cutoff).drop 1 := by
      simp only [List.mem_drop_iff_getElem]
      exact ⟨a-1, by simp; omega, by simp; omega⟩
    rcases semantic_finite r hr a hmem ha with hc | hc
    · exact (modelT_le_one hr a (by omega) hc).trans hM
    · exact hc
  · have htail := checked_cutoffs_all_exponents r hr a (by omega)
    exact (modelT_le_one hr a (by omega) ((modelZ_cubic_bound hr a).trans htail)).trans hM

#print axioms local_all_exponents
end DenCert

