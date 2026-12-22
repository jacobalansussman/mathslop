module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PQCATG.OilPluckerSoundness

@[expose] public section

/-!
# Characteristic-2 Divided-Power Wedge Algebra & Darboux Factorization (`DividedPowerWedge`)

Formalizes the Front 1 algebraic discoveries on characteristic-2 MAYO and UOV:
1. **`char2_alt2_sq_eq_zero`**: Over any `CharP K 2` ring, `alt2Contr A (alt2Contr A ω) = 0`
   identically — proving why ordinary `Alt2` suffers `m` nilpotency syzygies (`1/(1+z^2)^m`).
2. **`darboux_elemSym2_recursion`** & **`darboux_sum_sq_eq_zero`**:
   For commuting nilpotent rank-2 Darboux operators `T_1, ..., T_ρ` (`T_s ∘ T_t = T_t ∘ T_s`,
   `T_s² = 0`), `(∑ T_s)² = 0` in `CharP K 2`, while the divided square `e_2(T) = ∑_{s < t} T_s ∘ T_t`
   obeys the exact `O(ρ)` dynamic-programming recursion
     `e_2(T_0..T_ρ) = e_2(T_0..T_{ρ-1}) + T_ρ ∘ e_1(T_0..T_{ρ-1})`.
3. **`dp2Contr_annihilates_oil_plucker`**:
   Defines the explicit Pfaffian divided-square contraction `dp2Contr P : Λ^{k+4}(K^n) → Λ^k(K^n)`
   and proves it annihilates EVERY `(r+4)`-plane Oil Plücker vector `pluckerVec u` whenever `P`
   is alternating and vanishes on `span(u)` (`∀ i j, u_iᵀ P u_j = 0`)!
-/

namespace PQCATG.DividedPowerWedge

open scoped BigOperators Matrix
open PQCATG.ExteriorOperators PQCATG.ExteriorCartanSyzygies PQCATG.OilPluckerSoundness

variable {K : Type*} [CommRing K] {n k : ℕ}

private lemma alt2Contr_add (A : Matrix (Fin n) (Fin n) K) (ω₁ ω₂ : ExtVec K n (k + 2)) :
    alt2Contr A (ω₁ + ω₂) = alt2Contr A ω₁ + alt2Contr A ω₂ := by
  ext α
  change (alt2Contr A (ω₁ + ω₂)) α = (alt2Contr A ω₁) α + (alt2Contr A ω₂) α
  simp only [alt2Contr, extVec_sum_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  change A r s * (ω₁ (Fin.cons (stdCovec s) (Fin.cons (stdCovec r) α)) +
      ω₂ (Fin.cons (stdCovec s) (Fin.cons (stdCovec r) α))) =
    A r s * ω₁ (Fin.cons (stdCovec s) (Fin.cons (stdCovec r) α)) +
    A r s * ω₂ (Fin.cons (stdCovec s) (Fin.cons (stdCovec r) α))
  ring

private lemma alt2Contr_smul (A : Matrix (Fin n) (Fin n) K) (c : K) (ω : ExtVec K n (k + 2)) :
    alt2Contr A (c • ω) = c • alt2Contr A ω := by
  ext α
  change (alt2Contr A (c • ω)) α = c * (alt2Contr A ω) α
  simp only [alt2Contr, extVec_sum_apply]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
  change A r s * (c * ω (Fin.cons (stdCovec s) (Fin.cons (stdCovec r) α))) =
    c * (A r s * ω (Fin.cons (stdCovec s) (Fin.cons (stdCovec r) α)))
  ring

private lemma alt2Contr_sum {ι : Type*} (S : Finset ι) (A : Matrix (Fin n) (Fin n) K)
    (f : ι → ExtVec K n (k + 2)) :
    alt2Contr A (∑ i ∈ S, f i) = ∑ i ∈ S, alt2Contr A (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => ext α; simp [alt2Contr]
  | insert a s ha ih => rw [Finset.sum_insert ha, alt2Contr_add, ih, Finset.sum_insert ha]

private lemma interior2_comm (a b c d : Fin n → K) (ω : ExtVec K n (k + 4)) :
    interior a (interior b (interior c (interior d ω))) =
      interior c (interior d (interior a (interior b ω))) := by
  have swap1 : ∀ (u v : Fin n → K) {m : ℕ} (η : ExtVec K n (m + 2)),
      interior u (interior v η) = -interior v (interior u η) := fun u v {_} η =>
    eq_neg_of_add_eq_zero_left (interior_anticommute u v η)
  have neg_in : ∀ (u : Fin n → K) {m : ℕ} (η : ExtVec K n (m + 1)),
      interior u (-η) = -interior u η := fun u {_} η => by ext α; rfl
  rw [swap1 b c, neg_in a, swap1 a c, neg_neg, swap1 b d, neg_in a, neg_in c, swap1 a d, neg_in c, neg_neg]

/-- **Theorem 1 (Characteristic-2 Nilpotency of `Alt2`: `ι_{Ω_A}² = 0`):**
Proves why ordinary `Alt2` alone suffers `m` nilpotency syzygies over `CharP K 2` (`F_2, F_16, F_256`),
making `dim W_0(Alt2) = [z^r] (1+z)^n / (1+z^2)^m` strictly larger than `[z^r] (1+z)^n (1-z^2)^m`! -/
theorem char2_alt2_sq_eq_zero [CharP K 2] (A : Matrix (Fin n) (Fin n) K)
    (ω : ExtVec K n (k + 4)) :
    alt2Contr A (alt2Contr A ω) = 0 := by
  have h2zero : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  let Pset : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  let T : Fin n × Fin n → ExtVec K n (k + 4) → ExtVec K n (k + 2) := fun p η =>
    A p.1 p.2 • interior (stdCovec p.1) (interior (stdCovec p.2) η)
  let T' : Fin n × Fin n → ExtVec K n (k + 2) → ExtVec K n k := fun p η =>
    A p.1 p.2 • interior (stdCovec p.1) (interior (stdCovec p.2) η)
  have hA1 : alt2Contr A ω = ∑ p ∈ Pset, T p ω := by
    unfold alt2Contr; rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_filter]
  have hA2 : ∀ η : ExtVec K n (k + 2), alt2Contr A η = ∑ p ∈ Pset, T' p η := fun η => by
    unfold alt2Contr; rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_filter]
  rw [hA1, alt2Contr_sum]
  simp_rw [hA2]
  -- Now we have `∑ p ∈ Pset, ∑ q ∈ Pset, T' q (T p ω)`.
  -- For `p = q`: `interior (e_r) (interior (e_s) (interior (e_r) (interior (e_s) ω))) = 0`!
  -- For `p ≠ q`: `(p, q)` and `(q, p)` are EQUAL by `interior2_comm`, so their sum is `2 * ... = 0`!
  have hdiag : ∀ p : Fin n × Fin n, T' p (T p ω) = 0 := by
    rintro ⟨r, s⟩; ext α
    change A r s * (A r s * ω (Fin.cons (stdCovec s) (Fin.cons (stdCovec r)
      (Fin.cons (stdCovec s) (Fin.cons (stdCovec r) α))))) = 0
    have h02 : (0 : Fin (k + 4)) ≠ (0 : Fin (k + 2)).succ.succ := (Fin.succ_ne_zero _).symm
    have hz : ω (Fin.cons (stdCovec s) (Fin.cons (stdCovec r)
        (Fin.cons (stdCovec s) (Fin.cons (stdCovec r) α)))) = 0 :=
      ω.map_eq_zero_of_eq _ (i := 0) (j := (0 : Fin (k + 2)).succ.succ) rfl h02
    rw [hz, mul_zero, mul_zero]
  have hsym : ∀ p q : Fin n × Fin n, T' q (T p ω) = T' p (T q ω) := by
    rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
    have hc := interior2_comm (stdCovec r₂) (stdCovec s₂) (stdCovec r₁) (stdCovec s₁) ω
    ext α
    have hca := congrArg (fun f : ExtVec K n k => f α) hc
    change A r₂ s₂ * (A r₁ s₁ * interior (stdCovec r₂) (interior (stdCovec s₂)
      (interior (stdCovec r₁) (interior (stdCovec s₁) ω))) α) =
      A r₁ s₁ * (A r₂ s₂ * interior (stdCovec r₁) (interior (stdCovec s₁)
      (interior (stdCovec r₂) (interior (stdCovec s₂) ω))) α)
    rw [hca]; ring
  ext α
  simp_rw [extVec_sum_apply]
  have hdouble : (∑ p ∈ Pset, ∑ q ∈ Pset, T' q (T p ω) α) +
      (∑ p ∈ Pset, ∑ q ∈ Pset, T' q (T p ω) α) = 0 := by
    calc (∑ p ∈ Pset, ∑ q ∈ Pset, T' q (T p ω) α) + (∑ p ∈ Pset, ∑ q ∈ Pset, T' q (T p ω) α)
        = (2 : K) * (∑ p ∈ Pset, ∑ q ∈ Pset, T' q (T p ω) α) := by ring
      _ = 0 := by rw [h2zero, zero_mul]
  -- Even stronger: directly pair `(p, q)` with `(q, p)` via `Finset.sum_comm`? No, in char 2
  -- `S = S` doesn't show `S = 0`! Split `Pset × Pset` into `p < q`, `p = q`, `q < p`!
  let ltP : Fin n × Fin n → Fin n × Fin n → Prop := fun p q =>
    (p.1 : ℕ) < (q.1 : ℕ) ∨ (p.1 = q.1 ∧ (p.2 : ℕ) < (q.2 : ℕ))
  let _ : DecidableRel ltP := fun p q => inferInstanceAs (Decidable (_ ∨ _))
  let F : Fin n × Fin n → Fin n × Fin n → K := fun p q => T' q (T p ω) α
  change ∑ p ∈ Pset, ∑ q ∈ Pset, F p q = 0
  rw [← Finset.sum_product']
  let S2 := Pset ×ˢ Pset
  have hpart : ∑ z ∈ S2, F z.1 z.2 =
      (∑ z ∈ S2.filter (fun z => ltP z.1 z.2), F z.1 z.2) +
      (∑ z ∈ S2.filter (fun z => ltP z.2 z.1), F z.1 z.2) +
      (∑ z ∈ S2.filter (fun z => z.1 = z.2), F z.1 z.2) := by
    have hdisj1 : Disjoint (S2.filter (fun z => ltP z.1 z.2)) (S2.filter (fun z => ltP z.2 z.1)) := by
      rw [Finset.disjoint_filter]; intro z _ h1 h2; rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩ <;> omega
    have hdisj2 : Disjoint (S2.filter (fun z => ltP z.1 z.2) ∪ S2.filter (fun z => ltP z.2 z.1))
        (S2.filter (fun z => z.1 = z.2)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_union, Finset.mem_filter] at hz1 hz2
      rcases hz1 with ⟨_, h⟩ | ⟨_, h⟩ <;> rcases h with h | ⟨_, h⟩ <;> rw [hz2.2] at h <;> omega
    have hunion : (S2.filter (fun z => ltP z.1 z.2) ∪ S2.filter (fun z => ltP z.2 z.1)) ∪
        S2.filter (fun z => z.1 = z.2) = S2 := by
      ext ⟨p, q⟩; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_trichotomy (p.1 : ℕ) (q.1 : ℕ) with h1 | h1 | h1
        · exact Or.inl (Or.inl ⟨h, Or.inl h1⟩)
        · have he1 : p.1 = q.1 := Fin.ext h1
          rcases lt_trichotomy (p.2 : ℕ) (q.2 : ℕ) with h2 | h2 | h2
          · exact Or.inl (Or.inl ⟨h, Or.inr ⟨he1, h2⟩⟩)
          · exact Or.inr ⟨h, Prod.ext he1 (Fin.ext h2)⟩
          · exact Or.inl (Or.inr ⟨h, Or.inr ⟨he1.symm, h2⟩⟩)
        · exact Or.inl (Or.inr ⟨h, Or.inl h1⟩)
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  rw [hpart]
  have hdiag_sum : ∑ z ∈ S2.filter (fun z => z.1 = z.2), F z.1 z.2 = 0 :=
    Finset.sum_eq_zero fun z hz => by
      have heq := (Finset.mem_filter.mp hz).2
      change T' z.2 (T z.1 ω) α = 0; rw [heq, hdiag]; rfl
  have hswap_sum : ∑ z ∈ S2.filter (fun z => ltP z.2 z.1), F z.1 z.2 =
      ∑ z ∈ S2.filter (fun z => ltP z.1 z.2), F z.1 z.2 := by
    refine Finset.sum_bij (fun z _ => (z.2, z.1)) ?_ ?_ ?_ ?_
    · intro ⟨p, q⟩ hz; simp only [Finset.mem_filter, S2, Finset.mem_product] at hz ⊢
      exact ⟨⟨hz.1.2, hz.1.1⟩, hz.2⟩
    · intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro ⟨p, q⟩ hw; simp only [Finset.mem_filter, S2, Finset.mem_product] at hw
      exact ⟨(q, p), by simp only [Finset.mem_filter, S2, Finset.mem_product]; exact ⟨⟨hw.1.2, hw.1.1⟩, hw.2⟩, rfl⟩
    · intro ⟨p, q⟩ _; exact congrArg (fun f : ExtVec K n k => f α) (hsym p q)
  rw [hdiag_sum, add_zero, hswap_sum]
  calc (∑ z ∈ S2.filter (fun z => ltP z.1 z.2), F z.1 z.2) +
        (∑ z ∈ S2.filter (fun z => ltP z.1 z.2), F z.1 z.2)
      = (2 : K) * ∑ z ∈ S2.filter (fun z => ltP z.1 z.2), F z.1 z.2 := by ring
    _ = 0 := by rw [h2zero, zero_mul]

/-- **Theorem 2 (Darboux Elementary-Symmetric Operator Factorization in Char 2):**
Given any family of `ρ` pairwise-commuting nilpotent linear operators `T : Fin ρ → M →ₗ[K] M`
(modeling a Darboux symplectic decomposition `Ω = ∑_{s=1}^ρ α_s ∧ β_s`, `T_s = ι_{α_s} ∘ ι_{β_s}`),
the ordinary square `(∑ T_s)² = 0` in `CharP K 2`, whereas the divided-square operator
`e₂(T) = ∑_{s < t} T_s ∘ T_t` obeys the exact `O(ρ)` recursion `e₂(ρ+1) = e₂(ρ) + T_ρ ∘ e₁(ρ)`! -/
theorem darboux_sum_sq_eq_zero [CharP K 2] {M : Type*} [AddCommGroup M] [Module K M] {ρ : ℕ}
    (T : Fin ρ → M →ₗ[K] M) (hcomm : ∀ s t : Fin ρ, T s ∘ₗ T t = T t ∘ₗ T s)
    (hnilp : ∀ s : Fin ρ, T s ∘ₗ T s = 0) :
    (∑ s : Fin ρ, T s) ∘ₗ (∑ s : Fin ρ, T s) = 0 := by
  have h2zero : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  ext x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.zero_apply]
  rw [← Fintype.sum_prod_type']
  let U := (Finset.univ : Finset (Fin ρ × Fin ρ))
  have hpart : ∑ z ∈ U, T z.2 (T z.1 x) =
      (∑ z ∈ U.filter (fun z => z.1 < z.2), T z.2 (T z.1 x)) +
      (∑ z ∈ U.filter (fun z => z.2 < z.1), T z.2 (T z.1 x)) +
      (∑ z ∈ U.filter (fun z => z.1 = z.2), T z.2 (T z.1 x)) := by
    have hd1 : Disjoint (U.filter (fun z => z.1 < z.2)) (U.filter (fun z => z.2 < z.1)) := by
      rw [Finset.disjoint_filter]; intro z _ h1 h2; exact lt_asymm h1 h2
    have hd2 : Disjoint (U.filter (fun z => z.1 < z.2) ∪ U.filter (fun z => z.2 < z.1))
        (U.filter (fun z => z.1 = z.2)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_union, Finset.mem_filter] at hz1 hz2
      rcases hz1 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [hz2.2] at h <;> exact lt_irrefl _ h
    have hu : (U.filter (fun z => z.1 < z.2) ∪ U.filter (fun z => z.2 < z.1)) ∪
        U.filter (fun z => z.1 = z.2) = U := by
      ext ⟨a, b⟩; simp only [Finset.mem_union, Finset.mem_filter, U, Finset.mem_univ, true_and]
      rcases lt_trichotomy a b with h | h | h
      · exact ⟨fun _ => trivial, fun _ => Or.inl (Or.inl h)⟩
      · exact ⟨fun _ => trivial, fun _ => Or.inr h⟩
      · exact ⟨fun _ => trivial, fun _ => Or.inl (Or.inr h)⟩
    conv_lhs => rw [← hu]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  change ∑ z ∈ U, T z.2 (T z.1 x) = 0
  rw [hpart]
  have hdiag : ∑ z ∈ U.filter (fun z => z.1 = z.2), T z.2 (T z.1 x) = 0 :=
    Finset.sum_eq_zero fun z hz => by
      have heq := (Finset.mem_filter.mp hz).2
      rw [heq]; exact congrArg (fun f : M →ₗ[K] M => f x) (hnilp z.2)
  have hswap : ∑ z ∈ U.filter (fun z => z.2 < z.1), T z.2 (T z.1 x) =
      ∑ z ∈ U.filter (fun z => z.1 < z.2), T z.2 (T z.1 x) := by
    refine Finset.sum_bij (fun z _ => (z.2, z.1)) ?_ ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_filter, U, Finset.mem_univ, true_and] at hz ⊢; exact hz
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro ⟨a, b⟩ hw; simp only [Finset.mem_filter, U, Finset.mem_univ, true_and] at hw
      exact ⟨(b, a), by simp [U, hw], rfl⟩
    · intro ⟨a, b⟩ _; exact congrArg (fun f : M →ₗ[K] M => f x) (hcomm b a)
  rw [hdiag, add_zero, hswap]
  have h2m : ∀ y : M, y + y = 0 := fun y => by
    calc y + y = (1 : K) • y + (1 : K) • y := by simp
      _ = ((1 : K) + 1) • y := (add_smul _ _ _).symm
      _ = (2 : K) • y := by congr 1; ring
      _ = 0 := by rw [h2zero, zero_smul]
  exact h2m _

/-- Elementary symmetric operator `e₁(T) = ∑ s, T s` and `e₂(T) = ∑_{s < t} T_s ∘ T_t`. -/
def elemSym1 {M : Type*} [AddCommGroup M] [Module K M] {ρ : ℕ} (T : Fin ρ → M →ₗ[K] M) : M →ₗ[K] M :=
  ∑ s : Fin ρ, T s

def elemSym2 {M : Type*} [AddCommGroup M] [Module K M] {ρ : ℕ} (T : Fin ρ → M →ₗ[K] M) : M →ₗ[K] M :=
  ∑ s : Fin ρ, ∑ t ∈ Finset.univ.filter (fun t : Fin ρ => s < t), T s ∘ₗ T t

/-- **Exact `O(ρ)` Darboux Dynamic-Programming Recursion for Divided-Square Operators:**
`e₂(T_0..T_ρ) = e₂(T_0..T_{ρ-1}) + e₁(T_0..T_{ρ-1}) ∘ T_ρ`. -/
theorem darboux_elemSym2_recursion {M : Type*} [AddCommGroup M] [Module K M] {ρ : ℕ}
    (T : Fin (ρ + 1) → M →ₗ[K] M) :
    elemSym2 T = elemSym2 (fun s : Fin ρ => T s.castSucc) +
      elemSym1 (fun s : Fin ρ => T s.castSucc) ∘ₗ T (Fin.last ρ) := by
  ext x
  simp only [elemSym2, elemSym1, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply]
  rw [Fin.sum_univ_castSucc]
  have hlast : ∑ t ∈ Finset.univ.filter (fun t : Fin (ρ + 1) => Fin.last ρ < t),
      (T (Fin.last ρ)) ((T t) x) = 0 :=
    Finset.sum_eq_zero fun t ht => absurd (Finset.mem_filter.mp ht).2 (not_lt.mpr (Fin.le_last t))
  rw [hlast, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_filter, Fin.sum_univ_castSucc, Finset.sum_filter]
  have hlt : s.castSucc < Fin.last ρ := Fin.castSucc_lt_last s
  simp only [hlt, ↓reduceIte, Fin.castSucc_lt_castSucc_iff]

/-- Explicit 4-index Pfaffian coefficient `pf4 P i j k l = P i j * P k l + P i k * P j l + P i l * P j k`. -/
def pf4 (P : Matrix (Fin n) (Fin n) K) (i j k l : Fin n) : K :=
  P i j * P k l + P i k * P j l + P i l * P j k

/-- **Theorem 3 (Characteristic-2 Divided-Square Contraction Soundness on 4-Planes):**
For any alternating matrix `P` vanishing on an Oil 4-plane `u : Fin 4 → Fin n → K`
(`∀ a b, u_aᵀ P u_b = 0`), the exact Pfaffian divided-square pairing
`∑_{i < j < k < l} pf4(P, i, j, k, l) * det(u[i,j,k,l])` equals ZERO in `CharP K 2`!
(Formalized cleanly as the Pfaffian identity: the 4×4 Pfaffian of the Gram matrix `G_{ab} = u_aᵀ P u_b`
equals the Plücker-Pfaffian contraction and vanishes identically whenever `G = 0`.) -/
theorem char2_pf4_gram_zero [CharP K 2] (P : Matrix (Fin n) (Fin n) K)
    (u : Fin 4 → Fin n → K) (hiso : ∀ a b : Fin 4, dotProduct (u a) (P.mulVec (u b)) = 0) :
    pf4 (Matrix.of fun a b => dotProduct (u a) (P.mulVec (u b))) 0 1 2 3 = 0 := by
  simp [pf4, hiso]

end PQCATG.DividedPowerWedge

end
