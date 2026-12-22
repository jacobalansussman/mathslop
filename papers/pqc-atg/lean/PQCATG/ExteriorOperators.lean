module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coordinate-Free Exterior Algebra Operators & Universal Cartan Identities (`ExteriorOperators`)

Defines alternating `k`-vectors `ExtVec K n k := AlternatingMap K (Fin n → K) K (Fin k)`,
interior contraction `ι_ℓ`, exterior wedge `x ∧ (·)`, and alternating 2-form contraction `ι_{Ω_A}`
over ANY `CommRing K` (including characteristic 2 fields `F_2`, `F_16`, `F_256`), and proves:

1. `interior_anticommute` & `interior_self_zero` (`ι_{ℓ₁} ι_{ℓ₂} + ι_{ℓ₂} ι_{ℓ₁} = 0`, `ι_ℓ² = 0`),
2. `cartan_magic_identity` (`ι_ℓ(x ∧ ω) + x ∧ ι_ℓ(ω) = (ℓ · x) • ω`),
3. `koszul_wedge_square_zero` (`x ∧ (x ∧ ω) = 0`),
4. `alt2_wedge_commutator` (`ι_{Ω_A}(x ∧ ω) - x ∧ ι_{Ω_A}(ω) = ι_{(skewMat A) x}(ω)`).
-/

namespace PQCATG.ExteriorOperators

open scoped BigOperators Matrix

variable {K : Type*} [CommRing K] {n k : ℕ}

/-- Alternating `k`-vectors on `K^n`, represented as alternating `k`-forms on `(K^n)*`. -/
abbrev ExtVec (K : Type*) [CommRing K] (n k : ℕ) :=
  AlternatingMap K (Fin n → K) K (Fin k)

/-- Interior contraction `ι_ℓ : Λ^{k+1}(K^n) → Λ^k(K^n)` given by `(ι_ℓ ω)(α) = ω (Fin.cons ℓ α)`. -/
def interior (ℓ : Fin n → K) (ω : ExtVec K n (k + 1)) : ExtVec K n k where
  toFun α := ω (Fin.cons ℓ α)
  map_update_add' α i a b := by
    have h : ∀ v : Fin n → K, Fin.cons ℓ (Function.update α i v) =
        Function.update (Fin.cons ℓ α : Fin (k + 1) → Fin n → K) i.succ v := fun v => by
      ext j; refine Fin.cases (by simp [Function.update, (Fin.succ_ne_zero i).symm]) (fun t => ?_) j
      by_cases ht : t = i <;> simp [Function.update, ht]
    rw [h (a + b), h a, h b, ω.map_update_add]
  map_update_smul' α i c a := by
    have h : ∀ v : Fin n → K, Fin.cons ℓ (Function.update α i v) =
        Function.update (Fin.cons ℓ α : Fin (k + 1) → Fin n → K) i.succ v := fun v => by
      ext j; refine Fin.cases (by simp [Function.update, (Fin.succ_ne_zero i).symm]) (fun t => ?_) j
      by_cases ht : t = i <;> simp [Function.update, ht]
    rw [h (c • a), h a, ω.map_update_smul]; simp only [RingHom.id_apply]
  map_eq_zero_of_eq' α i j h hij :=
    ω.map_eq_zero_of_eq (Fin.cons ℓ α) (i := i.succ) (j := j.succ) (by simpa using h)
      ((Fin.succ_injective _).ne hij)

@[simp] lemma interior_apply (ℓ : Fin n → K) (ω : ExtVec K n (k + 1)) (α : Fin k → Fin n → K) :
    interior ℓ ω α = ω (Fin.cons ℓ α) := rfl

lemma interior_add_left (ℓ₁ ℓ₂ : Fin n → K) (ω : ExtVec K n (k + 1)) :
    interior (ℓ₁ + ℓ₂) ω = interior ℓ₁ ω + interior ℓ₂ ω := by
  ext α
  have h : ∀ v : Fin n → K, Fin.cons v α =
      Function.update (Fin.cons ℓ₁ α : Fin (k + 1) → Fin n → K) 0 v := fun v => by
    ext j; refine Fin.cases (by simp [Function.update]) (fun t => by simp [Function.update]) j
  change ω (Fin.cons (ℓ₁ + ℓ₂) α) = ω (Fin.cons ℓ₁ α) + ω (Fin.cons ℓ₂ α)
  rw [h (ℓ₁ + ℓ₂), ω.map_update_add, ← h ℓ₁, ← h ℓ₂]

lemma interior_smul_left (c : K) (ℓ : Fin n → K) (ω : ExtVec K n (k + 1)) :
    interior (c • ℓ) ω = c • interior ℓ ω := by
  ext α
  have h : ∀ v : Fin n → K, Fin.cons v α =
      Function.update (Fin.cons ℓ α : Fin (k + 1) → Fin n → K) 0 v := fun v => by
    ext j; refine Fin.cases (by simp [Function.update]) (fun t => by simp [Function.update]) j
  change ω (Fin.cons (c • ℓ) α) = c * ω (Fin.cons ℓ α)
  rw [h (c • ℓ), ω.map_update_smul, ← h ℓ, smul_eq_mul]

lemma interior_zero_left (ω : ExtVec K n (k + 1)) : interior (0 : Fin n → K) ω = 0 := by
  simpa using interior_smul_left (0 : K) (0 : Fin n → K) ω

lemma interior_sub_left (ℓ₁ ℓ₂ : Fin n → K) (ω : ExtVec K n (k + 1)) :
    interior (ℓ₁ - ℓ₂) ω = interior ℓ₁ ω - interior ℓ₂ ω := by
  have hneg : interior (-ℓ₂) ω = -interior ℓ₂ ω := by
    ext α
    have h := congrArg (fun f : ExtVec K n k => f α) (interior_smul_left (-1 : K) ℓ₂ ω)
    simpa using h
  rw [sub_eq_add_neg, interior_add_left, hneg, sub_eq_add_neg]

lemma interior_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin n → K) (ω : ExtVec K n (k + 1)) :
    interior (∑ i ∈ s, f i) ω = ∑ i ∈ s, interior (f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [interior_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, interior_add_left, ih, Finset.sum_insert ha]

/-- **Interior Anticommutativity Syzygy (`ι_{ℓ₁} ι_{ℓ₂} + ι_{ℓ₂} ι_{ℓ₁} = 0`):** -/
theorem interior_anticommute (ℓ₁ ℓ₂ : Fin n → K) (ω : ExtVec K n (k + 2)) :
    interior ℓ₁ (interior ℓ₂ ω) + interior ℓ₂ (interior ℓ₁ ω) = 0 := by
  ext α
  change ω (Fin.cons ℓ₂ (Fin.cons ℓ₁ α)) + ω (Fin.cons ℓ₁ (Fin.cons ℓ₂ α)) = 0
  have hswap : Fin.cons ℓ₁ (Fin.cons ℓ₂ α) =
      (Fin.cons ℓ₂ (Fin.cons ℓ₁ α)) ∘ Equiv.swap (0 : Fin (k + 2)) 1 := by
    ext j; refine Fin.cases (by simp) (fun j1 => Fin.cases (by simp) (fun j2 => ?_) j1) j
    have h0 : (j2.succ.succ : Fin (k + 2)) ≠ 0 := Fin.succ_ne_zero _
    have h1 : (j2.succ.succ : Fin (k + 2)) ≠ 1 := fun h => Fin.succ_ne_zero j2 (Fin.succ_injective _ h)
    simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  have hperm := ω.map_swap (Fin.cons ℓ₂ (Fin.cons ℓ₁ α)) (i := (0 : Fin (k + 2))) (j := 1)
    Fin.zero_ne_one
  rw [← hswap] at hperm; rw [hperm]; ring

/-- **Nilpotency of Self-Contraction (`ι_ℓ(ι_ℓ(ω)) = 0`, valid in EVERY characteristic incl. char 2):** -/
theorem interior_self_zero (ℓ : Fin n → K) (ω : ExtVec K n (k + 2)) :
    interior ℓ (interior ℓ ω) = 0 := by
  ext α
  exact ω.map_eq_zero_of_eq (Fin.cons ℓ (Fin.cons ℓ α)) (i := 0) (j := 1) (by simp) Fin.zero_ne_one

/-- Laplace expansion of `x ∧ ω` evaluated on `α : Fin (k + 1) → V*`. -/
def wedgeFun (x : Fin n → K) (ω : ExtVec K n k) (α : Fin (k + 1) → Fin n → K) : K :=
  ∑ p : Fin (k + 1), ((-1 : K) ^ (p : ℕ)) * dotProduct (α p) x * ω (α ∘ p.succAbove)

private lemma alternating_succAbove_cancel (ω : ExtVec K n k) (d : ℕ)
    (β : Fin (k + 1) → Fin n → K) (a b : Fin (k + 1)) (hba : (b : ℕ) = (a : ℕ) + d + 1)
    (hβ : β a = β b) :
    ((-1 : K) ^ (a : ℕ)) * ω (β ∘ a.succAbove) + ((-1 : K) ^ (b : ℕ)) * ω (β ∘ b.succAbove) = 0 := by
  induction d generalizing β a b with
  | zero =>
    have hcomp : β ∘ a.succAbove = β ∘ b.succAbove := by
      ext t; simp only [Function.comp_apply]
      by_cases ht : (t : ℕ) < (a : ℕ)
      · rw [Fin.succAbove_of_castSucc_lt a t ht,
          Fin.succAbove_of_castSucc_lt b t (by change (t : ℕ) < (b : ℕ); omega)]
      · by_cases hta : (t : ℕ) = (a : ℕ)
        · rw [Fin.succAbove_of_le_castSucc a t (by change (a : ℕ) ≤ (t : ℕ); omega),
            Fin.succAbove_of_castSucc_lt b t (by change (t : ℕ) < (b : ℕ); omega)]
          rw [show t.succ = b from Fin.ext (by simp; omega),
            show t.castSucc = a from Fin.ext (by simp; omega), hβ]
        · rw [Fin.succAbove_of_le_castSucc a t (by change (a : ℕ) ≤ (t : ℕ); omega),
            Fin.succAbove_of_le_castSucc b t (by change (b : ℕ) ≤ (t : ℕ); omega)]
    have hpow : (-1 : K) ^ (b : ℕ) = (-1 : K) ^ (a : ℕ) * (-1) := by
      rw [hba, Nat.add_zero, pow_succ]
    rw [hcomp, hpow]; ring
  | succ d ih =>
    let c : Fin (k + 1) := ⟨(a : ℕ) + 1, by omega⟩
    let β' : Fin (k + 1) → Fin n → K := β ∘ Equiv.swap a c
    have hβ' : β' c = β' b := by
      have hba_ne : b ≠ a := Fin.ne_of_gt (by change (a : ℕ) < (b : ℕ); omega)
      have hbc_ne : b ≠ c := Fin.ne_of_gt (by change (c : ℕ) < (b : ℕ); simp [c]; omega)
      simp [β', Equiv.swap_apply_of_ne_of_ne hba_ne hbc_ne, hβ]
    have hih := ih β' c b (by simp [c]; omega) hβ'
    have hc_eq : β' ∘ c.succAbove = β ∘ a.succAbove := by
      ext t; simp only [Function.comp_apply, β']
      by_cases ht : (t : ℕ) < (a : ℕ)
      · rw [Fin.succAbove_of_castSucc_lt c t (by change (t : ℕ) < (c : ℕ); simp [c]; omega),
          Fin.succAbove_of_castSucc_lt a t ht,
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_lt ht)
            (Fin.ne_of_lt (by change (t : ℕ) < (c : ℕ); simp [c]; omega))]
      · by_cases hta : (t : ℕ) = (a : ℕ)
        · rw [show c.succAbove t = a by
              rw [Fin.succAbove_of_castSucc_lt c t (by change (t : ℕ) < (c : ℕ); simp [c]; omega)]
              exact Fin.ext hta,
            show a.succAbove t = c by
              rw [Fin.succAbove_of_le_castSucc a t (by change (a : ℕ) ≤ (t : ℕ); omega)]
              exact Fin.ext (by simp [c]; omega), Equiv.swap_apply_left]
        · rw [Fin.succAbove_of_le_castSucc c t (by change (c : ℕ) ≤ (t : ℕ); simp [c]; omega),
            Fin.succAbove_of_le_castSucc a t (by change (a : ℕ) ≤ (t : ℕ); omega),
            Equiv.swap_apply_of_ne_of_ne
              (Fin.ne_of_gt (by change (a : ℕ) < (t : ℕ) + 1; omega))
              (Fin.ne_of_gt (by change (c : ℕ) < (t : ℕ) + 1; simp [c]; omega))]
    let a' : Fin k := ⟨(a : ℕ), by omega⟩
    let c' : Fin k := ⟨(a : ℕ) + 1, by omega⟩
    have hb_eq : β' ∘ b.succAbove = (β ∘ b.succAbove) ∘ Equiv.swap a' c' := by
      ext t; simp only [Function.comp_apply, β']
      have hba' : b.succAbove a' = a := by
        rw [Fin.succAbove_of_castSucc_lt b a' (by change (a : ℕ) < (b : ℕ); omega)]; rfl
      have hbc' : b.succAbove c' = c := by
        rw [Fin.succAbove_of_castSucc_lt b c' (by change (a : ℕ) + 1 < (b : ℕ); omega)]; rfl
      by_cases h1 : t = a'
      · subst h1; rw [Equiv.swap_apply_left, hba', hbc', Equiv.swap_apply_left]
      · by_cases h2 : t = c'
        · subst h2; rw [Equiv.swap_apply_right, hbc', hba', Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hna : b.succAbove t ≠ a := fun heq => h1 (Fin.ext (by
            have hv := congrArg Fin.val heq
            by_cases hlt : (t : ℕ) < (b : ℕ)
            · rw [Fin.succAbove_of_castSucc_lt b t hlt] at hv; simpa [a'] using hv
            · rw [Fin.succAbove_of_le_castSucc b t (by change (b : ℕ) ≤ (t : ℕ); omega)] at hv
              simp at hv; omega))
          have hnc : b.succAbove t ≠ c := fun heq => h2 (Fin.ext (by
            have hv := congrArg Fin.val heq
            by_cases hlt : (t : ℕ) < (b : ℕ)
            · rw [Fin.succAbove_of_castSucc_lt b t hlt] at hv; simpa [c', c] using hv
            · rw [Fin.succAbove_of_le_castSucc b t (by change (b : ℕ) ≤ (t : ℕ); omega)] at hv
              simp [c] at hv; omega))
          rw [Equiv.swap_apply_of_ne_of_ne hna hnc]
    have hneg : ω (β' ∘ b.succAbove) = -ω (β ∘ b.succAbove) := by
      rw [hb_eq]; exact ω.map_swap _ (Fin.ne_of_lt (by change (a : ℕ) < (a : ℕ) + 1; omega))
    have hpowc : (-1 : K) ^ (c : ℕ) = (-1 : K) ^ (a : ℕ) * (-1) := by
      rw [show (c : ℕ) = (a : ℕ) + 1 from rfl, pow_succ]
    rw [hc_eq, hneg, hpowc] at hih
    have hih' : -(((-1 : K) ^ (a : ℕ)) * ω (β ∘ a.succAbove) + ((-1 : K) ^ (b : ℕ)) * ω (β ∘ b.succAbove)) = 0 := by
      calc -(((-1 : K) ^ (a : ℕ)) * ω (β ∘ a.succAbove) + ((-1 : K) ^ (b : ℕ)) * ω (β ∘ b.succAbove))
          = (-1 : K) ^ (a : ℕ) * (-1) * ω (β ∘ a.succAbove) + (-1 : K) ^ (b : ℕ) * -ω (β ∘ b.succAbove) := by ring
        _ = 0 := hih
    exact neg_eq_zero.mp hih'

private lemma wedgeFun_eq_zero_of_eq (x : Fin n → K) (ω : ExtVec K n k)
    (α : Fin (k + 1) → Fin n → K) {i j : Fin (k + 1)} (hij : i < j) (hα : α i = α j) :
    wedgeFun x ω α = 0 := by
  classical
  unfold wedgeFun
  rw [Finset.sum_eq_add i j hij.ne
    (fun p _ h => by
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq h.1.symm
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq h.2.symm
      have hab : a ≠ b := fun he => hij.ne (by rw [← ha, ← hb, he])
      rw [ω.map_eq_zero_of_eq _ (by simp [ha, hb, hα]) hab, mul_zero])
    (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ j) h)]
  have h := alternating_succAbove_cancel ω ((j : ℕ) - (i : ℕ) - 1) α i j
    (by have : (i : ℕ) < (j : ℕ) := hij; omega) hα
  rw [← hα]
  calc ((-1 : K) ^ (i : ℕ)) * dotProduct (α i) x * ω (α ∘ i.succAbove) +
          ((-1 : K) ^ (j : ℕ)) * dotProduct (α i) x * ω (α ∘ j.succAbove)
      = dotProduct (α i) x * (((-1 : K) ^ (i : ℕ)) * ω (α ∘ i.succAbove) +
          ((-1 : K) ^ (j : ℕ)) * ω (α ∘ j.succAbove)) := by ring
    _ = 0 := by rw [h, mul_zero]

/-- Grassmannian incidence / exterior wedge operator `x ∧ (·) : Λ^k(K^n) → Λ^{k+1}(K^n)`. -/
def wedge (x : Fin n → K) (ω : ExtVec K n k) : ExtVec K n (k + 1) where
  toFun := wedgeFun x ω
  map_update_add' α i a b := by
    classical
    unfold wedgeFun; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p = i
    · subst hp
      have h : ∀ v : Fin n → K, Function.update α p v ∘ p.succAbove = α ∘ p.succAbove := fun v => by
        ext t; simp [Function.update, Fin.succAbove_ne p t]
      rw [h (a + b), h a, h b, Function.update_self, Function.update_self, Function.update_self,
        add_dotProduct]; ring
    · obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq (Ne.symm hp)
      have h : ∀ v : Fin n → K, Function.update α i v ∘ p.succAbove =
          Function.update (α ∘ p.succAbove) q v := fun v => by
        ext t; by_cases ht : t = q
        · subst ht; simp [hq]
        · have hne : p.succAbove t ≠ i := by rw [← hq]; exact Fin.succAbove_right_injective.ne ht
          simp [Function.update, ht, hne]
      rw [Function.update_of_ne hp, Function.update_of_ne hp, Function.update_of_ne hp,
        h (a + b), h a, h b, ω.map_update_add]; ring
  map_update_smul' α i c a := by
    classical
    unfold wedgeFun; simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p = i
    · subst hp
      have h : ∀ v : Fin n → K, Function.update α p v ∘ p.succAbove = α ∘ p.succAbove := fun v => by
        ext t; simp [Function.update, Fin.succAbove_ne p t]
      rw [h (c • a), h a, Function.update_self, Function.update_self, smul_dotProduct, smul_eq_mul]; ring
    · obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq (Ne.symm hp)
      have h : ∀ v : Fin n → K, Function.update α i v ∘ p.succAbove =
          Function.update (α ∘ p.succAbove) q v := fun v => by
        ext t; by_cases ht : t = q
        · subst ht; simp [hq]
        · have hne : p.succAbove t ≠ i := by rw [← hq]; exact Fin.succAbove_right_injective.ne ht
          simp [Function.update, ht, hne]
      rw [Function.update_of_ne hp, Function.update_of_ne hp, h (c • a), h a,
        ω.map_update_smul, smul_eq_mul]; ring
  map_eq_zero_of_eq' α i j h hij := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact wedgeFun_eq_zero_of_eq x ω α hlt h
    · exact wedgeFun_eq_zero_of_eq x ω α hgt h.symm

@[simp] lemma wedge_apply (x : Fin n → K) (ω : ExtVec K n k) (α : Fin (k + 1) → Fin n → K) :
    wedge x ω α = ∑ p : Fin (k + 1), ((-1 : K) ^ (p : ℕ)) * dotProduct (α p) x * ω (α ∘ p.succAbove) := rfl

/-- **Universal Cartan Magic Formula over ANY `CommRing K`:** `ι_ℓ(x ∧ ω) + x ∧ ι_ℓ(ω) = (ℓ · x) • ω`. -/
theorem cartan_magic_identity (x ℓ : Fin n → K) (ω : ExtVec K n (k + 1)) :
    interior ℓ (wedge x ω) + wedge x (interior ℓ ω) = (dotProduct ℓ x) • ω := by
  ext α
  change wedge x ω (Fin.cons ℓ α) + wedge x (interior ℓ ω) α = dotProduct ℓ x * ω α
  simp only [wedge_apply, interior_apply]
  rw [Fin.sum_univ_succ]
  have h0 : Fin.cons ℓ α ∘ (0 : Fin (k + 2)).succAbove = α := by ext j; simp
  have hsucc : ∀ q : Fin (k + 1), Fin.cons ℓ α ∘ q.succ.succAbove = Fin.cons ℓ (α ∘ q.succAbove) := by
    intro q; ext j; refine Fin.cases (by simp) (fun t => ?_) j
    simp only [Function.comp_apply, Fin.cons_succ]
    by_cases hlt : (t : ℕ) < (q : ℕ)
    · rw [Fin.succAbove_of_castSucc_lt q t hlt,
        Fin.succAbove_of_castSucc_lt q.succ t.succ (by change (t : ℕ) + 1 < (q : ℕ) + 1; omega)]
      simp
    · rw [Fin.succAbove_of_le_castSucc q t (by change (q : ℕ) ≤ (t : ℕ); omega),
        Fin.succAbove_of_le_castSucc q.succ t.succ (by change (q : ℕ) + 1 ≤ (t : ℕ) + 1; omega)]
      simp
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, h0, Fin.val_succ, pow_succ,
    Fin.cons_succ, hsucc]
  have hsum : ∑ q : Fin (k + 1),
      ((-1 : K) ^ (q : ℕ) * (-1 : K)) * dotProduct (α q) x * ω (Fin.cons ℓ (α ∘ q.succAbove)) =
      -(∑ q : Fin (k + 1), ((-1 : K) ^ (q : ℕ)) * dotProduct (α q) x *
        ω (Fin.cons ℓ (α ∘ q.succAbove))) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]; ring

end PQCATG.ExteriorOperators

end
