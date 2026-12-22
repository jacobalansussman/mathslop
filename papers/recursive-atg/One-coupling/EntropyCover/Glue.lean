import EntropyCover.Finite

/-! Conditional product laws on a finite space. A shared observation is
a deterministic function of both blocks. Full rectangles attain the entropy bound. -/
noncomputable section
open Finset Real
open scoped Classical
namespace EntropyCover
variable {Ω α β γ δ : Type*} [Fintype Ω] {p : Ω → ℝ}
  {a : Ω → α} {b : Ω → β} {c : Ω → γ} {j : Ω → δ}

def glue (p : Ω → ℝ) (a : Ω → α) (b : Ω → β) (c : Ω → γ) (x : Ω) :=
  mass p a x * mass p b x / mass p c x

theorem glue_left (p : Ω → ℝ) (ac : Det a c) (x : Ω) {s : Finset Ω}
    (hs : s ⊆ fib a x) :
    ∑ y ∈ s, glue p a b c y =
      mass p a x * (∑ y ∈ s, mass p b y) / mass p c x := by
  rw [mul_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun y hy => ?_
  have e := mem_fib.mp (hs hy)
  simp only [glue, div_eq_mul_inv, mass_eq p e, mass_eq p (ac e)]

theorem glue_budget (hp : Law p) (ac : Det a c) (bc : Det b c)
    (joint : ∀ ⦃x y⦄, a x = a y → b x = b y → j x = j y)
    (t : Finset Ω) (ht : Set.InjOn j ↑t) : ∑ x ∈ t, glue p a b c x ≤ 1 := by
  obtain ⟨u, _, hu, h⟩ := reps a t
  rw [h]
  refine le_trans (b := ∑ x ∈ u, mass p a x) ?_ ?_
  · refine sum_le_sum fun x _ => ?_
    let s := t.filter fun y => a y = a x
    have hs : s ⊆ fib a x := fun y hy => mem_fib.mpr (mem_filter.mp hy).2
    have hi : Set.InjOn b ↑s := by
      intro v hv w hw e
      obtain ⟨hv1,hv2⟩ := mem_filter.mp hv
      obtain ⟨hw1,hw2⟩ := mem_filter.mp hw
      exact ht hv1 hw1 (joint (hv2.trans hw2.symm) e)
    have bound : ∑ y ∈ s, mass p b y ≤ mass p c x := by
      rw [sum_mass_on p b hi]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hp.1 y)
      intro y hy
      obtain ⟨z,hz,he⟩ := (mem_filter.mp hy).2
      exact mem_fib.mpr ((bc he).trans (ac (mem_fib.mp (hs hz))))
    rw [glue_left p ac x hs]
    rcases (hp.nonneg c x).eq_or_lt with e|e
    · rw [← e, div_zero]; exact hp.nonneg a x
    · exact (div_le_iff₀ e).mpr (mul_le_mul_of_nonneg_left bound (hp.nonneg a x))
  · rw [sum_mass_on p a hu, ← hp.2]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hp.1 y)

theorem glue_log (p : Ω → ℝ) (a : Ω → α) (b : Ω → β) (c : Ω → γ)
    (q : Ω → ℝ) (hq : Law q)
    (ea : mass q a = mass p a) (eb : mass q b = mass p b) (ec : mass q c = mass p c) :
    -(∑ x, q x * log (glue p a b c x)) = H p a + H p b - H p c := by
  rw [← H_transfer ea, ← H_transfer eb, ← H_transfer ec]
  unfold H
  rw [← neg_add, show ∀ x y : ℝ, -x - -y = -(x - y) by intros; ring, ← sum_add_distrib, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rcases (hq.1 x).eq_or_lt with z|z
  · simp [← z]
  simp only [glue, ← ea, ← eb, ← ec]
  rw [log_div (mul_pos (hq.pos a z) (hq.pos b z)).ne' (hq.pos c z).ne',
    log_mul (hq.pos a z).ne' (hq.pos b z).ne', mul_sub, mul_add]

theorem ssa (hp : Law p) (ac : Det a c) (bc : Det b c)
    (ja : Det j a) (jb : Det j b)
    (joint : ∀ ⦃x y⦄, a x = a y → b x = b y → j x = j y) :
    H p j + H p c ≤ H p a + H p b := by
  have h := cross hp j (glue p a b c) (by
    intro x y he
    simp only [glue, mass_eq p (ja he), mass_eq p (jb he), mass_eq p (ac (ja he))])
    (fun x => div_nonneg (mul_nonneg (hp.nonneg a x) (hp.nonneg b x)) (hp.nonneg c x))
    (fun _ hx => div_pos (mul_pos (hp.pos a hx) (hp.pos b hx)) (hp.pos c hx))
    (glue_budget hp ac bc joint)
  apply le_sub_iff_add_le.mp
  rw [← glue_log p a b c p hp rfl rfl rfl]
  exact neg_le_neg h

def Rectangle (a : Ω → α) (b : Ω → β) (c : Ω → γ) : Prop :=
  (∀ ⦃x y⦄, a x = a y → b x = b y → x = y) ∧
  ∀ x y, c x = c y → ∃ z, a z = a x ∧ b z = b y

theorem glue_marginal (hp : Law p) (ac : Det a c) (bc : Det b c) (hr : Rectangle a b c) :
    mass (glue p a b c) a = mass p a := by
  funext x
  have hi : Set.InjOn b ↑(fib a x) :=
    fun _ hu _ hv e => hr.1 ((mem_fib.mp hu).trans (mem_fib.mp hv).symm) e
  have eq : univ.filter (fun y => ∃ z ∈ fib a x, b y = b z) = fib c x := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_fib]
    constructor
    · rintro ⟨z,ha,hb⟩
      exact (bc hb).trans (ac ha)
    · intro e
      obtain ⟨z,ha,hb⟩ := hr.2 x y e.symm
      exact ⟨z,ha,hb.symm⟩
  change (∑ y ∈ fib a x, glue p a b c y) = _
  rw [glue_left p ac x (Subset.rfl), sum_mass_on p b hi, eq]
  change mass p a x * mass p c x / mass p c x = _
  rcases (hp.nonneg c x).eq_or_lt with z|z
  · have le : mass p a x ≤ mass p c x :=
      sum_le_sum_of_subset_of_nonneg (fun _ hy => mem_fib.mpr (ac (mem_fib.mp hy)))
        (fun y _ _ => hp.1 y)
    rw [← z, div_zero]
    exact le_antisymm (hp.nonneg a x) (le.trans z.ge)
  · exact mul_div_cancel_right₀ _ z.ne'

theorem glue_data (hp : Law p) (ac : Det a c) (bc : Det b c) (hr : Rectangle a b c) :
    Law (glue p a b c) ∧ mass (glue p a b c) a = mass p a ∧
    mass (glue p a b c) b = mass p b ∧
    H (glue p a b c) id = H p a + H p b - H p c := by
  have ea := glue_marginal hp ac bc hr
  have eb : mass (glue p a b c) b = mass p b := by
    rw [show glue p a b c = glue p b a c by funext x; simp only [glue, mul_comm]]
    apply glue_marginal hp bc ac
    refine ⟨fun _ _ hb ha => hr.1 ha hb, ?_⟩
    intro x y e
    obtain ⟨z,ha,hb⟩ := hr.2 y x e.symm
    exact ⟨z,hb,ha⟩
  have hq : Law (glue p a b c) := by
    refine ⟨fun x => div_nonneg (mul_nonneg (hp.nonneg a x) (hp.nonneg b x))
      (hp.nonneg c x), ?_⟩
    simpa [hp.2] using transfer ea (fun _ => 1) (fun _ _ _ => rfl)
  refine ⟨hq,ea,eb,?_⟩
  simpa only [H, mass_id] using glue_log p a b c _ hq ea eb (marginal ea ac)

end EntropyCover
