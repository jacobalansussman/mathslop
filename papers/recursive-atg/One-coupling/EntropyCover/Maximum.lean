import EntropyCover.Glue

/-! Fix an arbitrary family of marginal laws. An entropy maximizer is conditionally independent
across every rectangular cut through which the endpoints factor. -/
noncomputable section
open Finset Real
open scoped Classical
namespace EntropyCover
variable {Ω α β γ δ ε ζ : Type*} [Fintype Ω] {p : Ω → ℝ}
 {κ τ : Type*} {obs : κ → Ω → τ}

def Maximal (p : Ω → ℝ) (obs : κ → Ω → τ) : Prop :=
  ∀ q, Law q → (∀ i, mass q (obs i) = mass p (obs i)) → H q id ≤ H p id

theorem maximize (hp : Law p) (obs : κ → Ω → τ) :
    ∃ q, Law q ∧ (∀ i, mass q (obs i) = mass p (obs i)) ∧ Maximal q obs := by
  have mc : ∀ i, Continuous (fun q : Ω → ℝ => mass q (obs i)) :=
    fun _ => continuous_pi fun _ => continuous_finset_sum _ fun y _ => continuous_apply y
  let s := {q : Ω → ℝ | Law q ∧ ∀ i, mass q (obs i) = mass p (obs i)}
  have cl : IsClosed s := by
    have c0 : IsClosed {q : Ω → ℝ | ∀ x, 0 ≤ q x} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    have c1 : IsClosed {q : Ω → ℝ | ∑ x, q x = 1} :=
      isClosed_eq (continuous_finset_sum _ fun x _ => continuous_apply x) continuous_const
    have c2 : IsClosed {q : Ω → ℝ | ∀ i, mass q (obs i) = mass p (obs i)} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_eq (mc i) continuous_const
    exact (c0.inter c1).inter c2
  have comp : IsCompact s := by
    refine (show IsCompact (Set.Icc (0 : Ω → ℝ) 1) from isCompact_Icc).of_isClosed_subset cl ?_
    intro q h
    refine ⟨h.1.1, fun x => ?_⟩
    exact (single_le_sum (f := q) (fun y _ => h.1.1 y) (mem_univ x)).trans_eq h.1.2
  have con : Continuous (fun q : Ω → ℝ => H q id) := by
    simp only [H, mass_id]
    exact (continuous_finset_sum _ fun x _ => continuous_mul_log.comp (continuous_apply x)).neg
  obtain ⟨q,hq,hmax⟩ := comp.exists_isMaxOn ⟨p,hp,fun _ => rfl⟩ con.continuousOn
  refine ⟨q,hq.1,hq.2,?_⟩
  intro r hr e
  exact hmax (show r ∈ s from ⟨hr,fun i => (e i).trans (hq.2 i)⟩)

omit [Fintype Ω] in
theorem det_trans {f : Ω → α} {g : Ω → β} {h : Ω → γ}
    (a : Det f g) (b : Det g h) : Det f h := fun _ _ e => b (a e)

omit [Fintype Ω] in
theorem det_pair {f : Ω → α} {g : Ω → β} {h : Ω → γ}
    (a : Det f g) (b : Det f h) : Det f (pair g h) :=
  fun _ _ e => Prod.ext (a e) (b e)

omit [Fintype Ω] in
theorem det_fst (f : Ω → α) (g : Ω → β) : Det (pair f g) f :=
  fun _ _ e => congrArg Prod.fst e

omit [Fintype Ω] in
theorem det_snd (f : Ω → α) (g : Ω → β) : Det (pair f g) g :=
  fun _ _ e => congrArg Prod.snd e

/-- Given the cut observation P, past W and future V have zero conditional
mutual information. This is the direction opposite to strong subadditivity. -/
theorem cut_bound {a : Ω → α} {b : Ω → β} {P : Ω → γ}
    {W : Ω → δ} {V : Ω → ε} {j : Ω → ζ}
    (hp : Law p) (hm : Maximal p obs)
    (ac : Det a P) (bc : Det b P) (hr : Rectangle a b P)
    (factors : ∀ i, Det a (obs i) ∨ Det b (obs i)) (aw : Det a W) (bv : Det b V)
    (jw : Det j W) (jp : Det j P) (jv : Det j V)
    (mk : ∀ ⦃x y⦄, W x = W y → P x = P y → V x = V y → j x = j y) :
    H p (pair W P) + H p (pair P V) ≤ H p P + H p j := by
  obtain ⟨hq,ea,eb,ent⟩ := glue_data hp ac bc hr
  have m := hm _ hq (fun i => (factors i).elim (marginal ea) (marginal eb))
  rw [ent] at m
  have s1 := ssa (j := id) (a := pair a V) (b := b) (c := pair P V) hp
    (det_pair (det_trans (det_fst _ _) ac) (det_snd _ _)) (det_pair bc bv)
    (fun _ _ e => congrArg _ e) (fun _ _ e => congrArg _ e)
    (fun _ _ e d => hr.1 (det_fst a V e) d)
  have s2 := ssa (j := pair a V) (a := a) (b := j) (c := pair W P) hp
    (det_pair aw ac) (det_pair jw jp) (det_fst _ _)
    (fun _ _ e => mk (aw (det_fst a V e)) (ac (det_fst a V e)) (det_snd a V e))
    (fun _ _ e d => Prod.ext e (jv d))
  linarith only [m,s1,s2]

/-- Every triple on a parallelogram specifies the fourth corner. -/
theorem diamond {G : Type*} [AddCommGroup G] {W P Q V : Ω → G}
    (hp : Law p) (sq : ∀ x, W x + V x = P x + Q x)
    (bP : ∀ (j : Ω → G × G × G), Det j W → Det j P → Det j V →
      (∀ ⦃x y⦄, W x = W y → P x = P y → V x = V y → j x = j y) →
      H p (pair W P) + H p (pair P V) ≤ H p P + H p j)
    (bQ : ∀ (j : Ω → G × G × G), Det j W → Det j Q → Det j V →
      (∀ ⦃x y⦄, W x = W y → Q x = Q y → V x = V y → j x = j y) →
      H p (pair W Q) + H p (pair Q V) ≤ H p Q + H p j) :
    H p W + H p V ≤ H p P + H p Q := by
  let j := pair W (pair P Q)
  have jw : Det j W := det_fst _ _
  have jp : Det j P := det_trans (det_snd _ _) (det_fst _ _)
  have jq : Det j Q := det_trans (det_snd _ _) (det_snd _ _)
  have jv : Det j V := by
    intro x y e
    exact add_left_cancel (show W x + V x = W x + V y by rw [sq, jw e, jp e, jq e, sq])
  have b1 := bP j jw jp jv (by
    intro x y ew ep ev
    have eq : Q x = Q y := add_left_cancel (show P x + Q x = P x + Q y by
      rw [← sq, ep, ew, ev, sq])
    exact Prod.ext ew (Prod.ext ep eq))
  have b2 := bQ j jw jq jv (by
    intro x y ew eq ev
    have ep : P x = P y := add_right_cancel (show P x + Q x = P y + Q x by
      rw [← sq, eq, ew, ev, sq])
    exact Prod.ext ew (Prod.ext ep eq))
  have sw := ssa (a := pair W P) (b := pair W Q) (j := j) hp
    (det_fst _ _) (det_fst _ _) (det_pair jw jp) (det_pair jw jq)
    (fun _ _ e d => Prod.ext (det_fst W P e) (Prod.ext (det_snd W P e) (det_snd W Q d)))
  have sv := ssa (a := pair P V) (b := pair Q V) (j := j) hp
    (det_snd _ _) (det_snd _ _) (det_pair jp jv) (det_pair jq jv) (by
      intro x y e d
      have ep := det_fst P V e
      have eq := det_fst Q V d
      have ev := det_snd P V e
      have ew : W x = W y := add_right_cancel (show W x + V x = W y + V x by
        rw [sq, ev, ep, eq, sq])
      exact Prod.ext ew (Prod.ext ep eq))
  linarith only [sw,sv,b1,b2]

end EntropyCover
