import EntropyCover.Finite

/-! The endpoint construction uses cloned vertices, Hall's theorem and an empirical law. -/
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace EntropyCover

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A D : Finset G} {s t : ℕ}

/-- The first component of the injection is the matched endpoint.
The second component witnesses the capacity constraint. -/
theorem clone_matching (bound : ∀ Y ⊆ A, Y.card * s ≤ (Y + D).card * t) :
    ∃ m : ↥A × Fin s → G × Fin t, Function.Injective m ∧
       ∀ z, ∃ b ∈ D, z.1.val + b = (m z).1 := by
  let N := fun z : ↥A × Fin s =>
    (D.image (fun b => z.1.val + b)) ×ˢ (univ : Finset (Fin t))
  suffices h : ∀ u, (u : Finset (↥A × Fin s)).card ≤ (u.biUnion N).card by
    obtain ⟨m,hm,he⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp h
    exact ⟨m,hm, fun z => mem_image.mp (mem_product.mp (he z)).1⟩
  intro u
  let Y := u.image fun z => z.1.val
  have sub : Y ⊆ A := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact z.1.property
  have left : u.card ≤ (Y ×ˢ (univ : Finset (Fin s))).card := by
    refine card_le_card_of_injOn (fun z => (z.1.val, z.2)) ?_ ?_
    · intro z hz
      exact mem_product.mpr ⟨mem_image_of_mem _ hz, mem_univ _⟩
    · intro z _ w _ e
      exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) ((Prod.mk.inj e).2)
  have right : (Y + D) ×ˢ (univ : Finset (Fin t)) ⊆ u.biUnion N := by
    intro v hv
    obtain ⟨a,ha,b,hb,e⟩ := mem_add.mp (mem_product.mp hv).1
    obtain ⟨z,hz,ez⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨z,hz,mem_product.mpr
      ⟨mem_image.mpr ⟨b,hb,(congrArg (· + b) ez).trans e⟩, mem_univ _⟩⟩
  have rr := card_le_card right
  simp only [card_product, card_univ, Fintype.card_fin] at left rr
  exact left.trans ((bound Y sub).trans rr)

variable {Ω κ α : Type*} [Fintype Ω] [Fintype κ]

def empirical (T : κ → Ω) (x : Ω) : ℝ :=
  ∑ z, if T z = x then (Fintype.card κ : ℝ)⁻¹ else 0

theorem empirical_law (T : κ → Ω) (hk : 0 < (Fintype.card κ : ℝ)) :
    Law (empirical T) := by
  constructor
  · intro x
    exact sum_nonneg fun _ _ => by split <;> positivity
  · unfold empirical
    rw [sum_comm]
    simp [hk.ne']

theorem empirical_mass (T : κ → Ω) (f : Ω → α) (x : Ω) :
    mass (empirical T) f x =
      ((univ.filter (fun z => f (T z) = f x)).card : ℝ) * (Fintype.card κ : ℝ)⁻¹ := by
  unfold mass empirical
  rw [sum_comm]
  simp only [sum_ite_eq, mem_fib, ← sum_filter, sum_const, nsmul_eq_mul]

theorem H_floor {p : Ω → ℝ} (hp : Law p) (f : Ω → α) {r : ℝ} (_hr : 0 < r)
    (h : ∀ x, mass p f x ≤ r⁻¹) : log r ≤ H p f := by
  unfold H
  have e : ∑ x, p x * log (mass p f x) ≤ ∑ x, p x * log r⁻¹ := by
    refine sum_le_sum fun x _ => ?_
    rcases (hp.1 x).eq_or_lt with h0|h0
    · simp [← h0]
    exact mul_le_mul_of_nonneg_left (log_le_log (hp.pos f h0) (h x)) h0.le
  rw [← sum_mul, hp.2, one_mul,log_inv] at e
  exact le_neg.mpr e

theorem endpoint_laws (ha : A.Nonempty) (hs : 0 < s) (ht : 0 < t)
    (bound : ∀ Y ⊆ A, Y.card * s ≤ (Y + D).card * t)
    (X U : Ω → G) (rangeX : ∀ x, X x ∈ A)
    (lift : ∀ a ∈ A, ∀ b ∈ D, ∃ x, X x = a ∧ U x = a + b) :
    ∃ p : Ω → ℝ, Law p ∧ H p X = log A.card ∧
      log ((A.card : ℝ) * s / t) ≤ H p U := by
  obtain ⟨m,hm,he⟩ := clone_matching bound
  choose b hb eb using he
  choose T hT hU using fun z : ↥A × Fin s => lift z.1.val z.1.property (b z) (hb z)
  have ac : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  have sc : 0 < (s : ℝ) := by exact_mod_cast hs
  have tc : 0 < (t : ℝ) := by exact_mod_cast ht
  have n : (Fintype.card (↥A × Fin s) : ℝ) = (A.card : ℝ) * s := by simp
  have law := empirical_law T (by rw [n]; exact mul_pos ac sc)
  refine ⟨_,law,le_antisymm (H_le law X A ha rangeX) (H_floor law X ac ?_),
    H_floor law U (div_pos (mul_pos ac sc) tc) ?_⟩
  · intro x
    rw [empirical_mass,n]
    have k : (univ.filter (fun z => X (T z) = X x)).card ≤ s := by
      have e : (univ.filter (fun z => X (T z) = X x)).card ≤ (univ : Finset (Fin s)).card := by
        refine card_le_card_of_injOn Prod.snd (by intro z _; exact mem_univ z.2) ?_
        intro y hy z hz eq
        have sy := (mem_filter.mp hy).2
        have sz := (mem_filter.mp hz).2
        rw [hT] at sy sz
        exact Prod.ext (Subtype.ext (sy.trans sz.symm)) eq
      simpa using e
    refine le_trans (b := (s : ℝ) * ((A.card : ℝ) * s)⁻¹) (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (mul_pos ac sc).le)) ?_
    · rw [Nat.cast_le]; convert k using 2; ext; simp
    exact le_of_eq (by field_simp)
  · intro x
    rw [empirical_mass,n]
    have k : (univ.filter (fun z => U (T z) = U x)).card ≤ t := by
      have e : (univ.filter (fun z => U (T z) = U x)).card ≤ (univ : Finset (Fin t)).card := by
        refine card_le_card_of_injOn (fun z => (m z).2) (by intro z _; exact mem_univ (m z).2) ?_
        intro y hy z hz eq
        have sy := (mem_filter.mp hy).2
        have sz := (mem_filter.mp hz).2
        rw [hU,eb] at sy sz
        exact hm (Prod.ext (sy.trans sz.symm) eq)
      simpa using e
    refine le_trans (b := (t : ℝ) * ((A.card : ℝ) * s)⁻¹) (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (mul_pos ac sc).le)) ?_
    · rw [Nat.cast_le]; convert k using 2; ext; simp
    exact le_of_eq (by field_simp)

end EntropyCover
