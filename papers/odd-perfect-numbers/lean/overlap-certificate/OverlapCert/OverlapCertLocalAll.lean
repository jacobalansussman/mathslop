import OverlapCertSemantic
import Mathlib.Algebra.BigOperators.Group.List.Basic
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
namespace OverlapCert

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
  · intro q _; exact Nat.zero_le _
  · intro q hq _; exact one_le_pow₀ (Nat.prime_of_mem_primeFactors hq).one_le

theorem constant_power (es : List Entry) (B : ℕ) :
    ((es.map (fun e => e.q^e.c)).prod)^B =
      (es.map (fun e => e.q^(B*e.c))).prod := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.prod_cons,mul_pow,ih]
    congr 1
    rw [←pow_mul]
    congr 1
    exact Nat.mul_comm _ _

theorem modelZ_bound {c : Cert} (hc : TableOK c) {r : Row}
    (hr : r ∈ c.rows) (a : ℕ) :
    r.p^(c.B-2)*modelZ r a^c.B ≤ tailK c.B r*(a+1)^c.B := by
  have hh := hc r hr
  have hentries := hh.2.2.2.2.2.2.2.2.2
  let C := (r.orders.map (fun e => e.q^e.c)).prod
  let P := (r.orders.map (fun e => e.q^(a+1).factorization e.q)).prod
  have hz : modelZ r a ≤ C*P := by
    have hpow : ∀ e ∈ r.orders,
        e.q^modelVal e a ≤ e.q^e.c * e.q^(a+1).factorization e.q := by
      intro e he
      rw [←pow_add]
      apply pow_le_pow_right₀ (hentries e he).1.one_le
      unfold modelVal
      split_ifs
      · rw [val_eq_old, DenCert.val_spec e.q (a+1) (hentries e he).1 (by omega)]
      · omega
    have h := List.prod_map_le_prod_map₀
      (fun e : Entry => e.q^modelVal e a)
      (fun e : Entry => e.q^e.c * e.q^(a+1).factorization e.q)
      (fun _ _ => Nat.zero_le _) hpow
    simpa only [List.prod_map_mul, modelZ, C, P] using h
  have hP : P ≤ a+1 := by
    have hnodup : (r.orders.map (·.q)).Nodup := hh.2.2.2.2.2.2.2.2.1
    have hmap : P = ((r.orders.map (·.q)).map
        (fun q => q^(a+1).factorization q)).prod := by
      simp only [P,List.map_map,Function.comp_def]
    rw [hmap, ← List.prod_toFinset _ hnodup]
    exact primePart_le _ _ (by omega)
  have hza : modelZ r a ≤ C*(a+1) := hz.trans (Nat.mul_le_mul_left C hP)
  calc
    r.p^(c.B-2)*modelZ r a^c.B ≤ r.p^(c.B-2)*(C*(a+1))^c.B :=
      Nat.mul_le_mul_left _ (pow_le_pow_left₀ (Nat.zero_le _) hza _)
    _ = tailK c.B r*(a+1)^c.B := by
      rw [mul_pow, constant_power]
      simp only [tailK]
      ring

theorem modelT_le_one {c : Cert} (hc : TableOK c) {r : Row}
    (hr : r ∈ c.rows) (hB : 2 ≤ c.B) (a : ℕ) (ha : 1 ≤ a)
    (hz : r.p^(c.B-2)*modelZ r a^c.B ≤ 4^a) :
    modelT r c.h a ≤ 1 := by
  apply (modelT_envelope hc hr hB a ha).trans
  apply (div_le_iff₀ (by positivity : (0:ℚ)<4^a)).2
  have hz' : (r.p:ℚ)^(c.B-2)*(modelZ r a:ℚ)^c.B ≤ 4^a := by exact_mod_cast hz
  simpa using hz'

/-- All positive admissible exponents; no exponent bound remains. -/
theorem local_all_exponents {c : Cert} (hc : TableOK c) (hf : FiniteOK c)
    (hB : c.B=4 ∨ c.B=5) (hrows : c.rows.all (rowCheck c.B c.h) = true)
    {r : Row} (hr : r ∈ c.rows) (a : ℕ) (ha0 : 1 ≤ a)
    (ha : admissible r.p a = true) :
    modelT r c.h a ≤ caseMax r a := by
  have hh := hc r hr
  have hM : 1 ≤ caseMax r a := by
    unfold caseMax
    split_ifs <;> tauto
  have hB2 : 2 ≤ c.B := by omega
  by_cases hsmall : a < r.cutoff
  · have hmem : a ∈ (List.range r.cutoff).drop 1 := by
      simp only [List.mem_drop_iff_getElem]
      exact ⟨a-1, by simp; omega, by simp; omega⟩
    rcases hf r hr a hmem ha with hb | hb
    · exact (modelT_le_one hc hr hB2 a ha0 hb).trans hM
    · exact hb
  · have hcheck := List.all_eq_true.mp hrows r hr
    simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    have hA : 4 ≤ r.cutoff := by tauto
    have hcut : tailK c.B r*(r.cutoff+1)^c.B ≤ 4^r.cutoff := by tauto
    have htail := cutoff_sound (tailK c.B r) c.B r.cutoff hB hA hcut a (by omega)
    exact (modelT_le_one hc hr hB2 a ha0 ((modelZ_bound hc hr a).trans htail)).trans hM

theorem abundancyPower_eq_sigma (p a : ℕ) (hp : p.Prime) :
    abundancyPower p a = (ArithmeticFunction.sigma 1 (p^a):ℚ)/(p:ℚ)^a := by
  have hp1 : (1:ℚ)<p := by exact_mod_cast hp.one_lt
  have hid := congrArg (fun n : ℕ => (n:ℚ)) (DenCert.geom_identity p a hp.one_lt)
  rw [DenCert.sigmaPower_eq_sigma_prime_pow hp] at hid
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one,Nat.cast_pow] at hid
  unfold abundancyPower
  rw [show (p:ℚ)^(a+1)-1 = ((p:ℚ)-1)*(ArithmeticFunction.sigma 1 (p^a):ℚ) by linarith]
  field_simp

/-- Actual sigma-based local factor for the certified row (positive exponent). -/
def actualT (r : Row) (h a : ℕ) : ℚ :=
  (r.p:ℚ)^(2*(a-1))*r.z^(a%2)*
    (r.orders.map (fun e => charge e ((ArithmeticFunction.sigma 1 (r.p^a)).factorization e.q))).prod /
    (weight r^a * ((ArithmeticFunction.sigma 1 (r.p^a):ℚ)/(r.p:ℚ)^a)^h)

theorem modelT_eq_actualT {c : Cert} (hc : TableOK c) {r : Row}
    (hr : r ∈ c.rows) (a : ℕ) : modelT r c.h a = actualT r c.h a := by
  have hh := hc r hr
  have hb : modelB r a =
      (r.orders.map (fun e => charge e ((ArithmeticFunction.sigma 1 (r.p^a)).factorization e.q))).prod := by
    unfold modelB
    congr 1
    apply List.map_congr_left
    intro e he
    have hh' := hh.2.2.2.2.2.2.2.2.2 e he
    rw [modelVal_eq_sigma r.p e hh.1 hh'.1 hh'.2.1 hh'.2.2.1 hh'.2.2.2.1]
  simp only [modelT,actualT,hb,abundancyPower_eq_sigma r.p a hh.1]

theorem actual_local_all_exponents {c : Cert} (hc : TableOK c) (hf : FiniteOK c)
    (hB : c.B=4 ∨ c.B=5) (hrows : c.rows.all (rowCheck c.B c.h) = true)
    {r : Row} (hr : r ∈ c.rows) (a : ℕ) (ha0 : 1 ≤ a)
    (ha : admissible r.p a = true) :
    actualT r c.h a ≤ caseMax r a := by
  rw [←modelT_eq_actualT hc hr]
  exact local_all_exponents hc hf hB hrows hr a ha0 ha

#print axioms actual_local_all_exponents
end OverlapCert
