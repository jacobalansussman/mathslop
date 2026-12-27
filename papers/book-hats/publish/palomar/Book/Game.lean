import Book.Base

/-! Hall's condition and both directions of the eventual game reduction.
An output outside the palette acts as a pass. Replacing passes by zero
leaves every previously correct guess intact on a legal assignment. -/
open Finset
namespace Book
variable {k n q : ℕ}

def Wins (k n q : ℕ) : Prop :=
  ∃ (page : Fin n → Row k → ℕ) (spine : Row n → Slot k → ℕ),
    ∀ (x : Row k) (y : Row n), valid q x →
      (∀ j, y j < q ∧ ∀ i, x i ≠ y j) →
        (∃ j, page j x = y j) ∨ ∃ i, spine y (i, hide i x) = x i

def Eventual (k q : ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, Wins k n q ∧ ∀ t > q, ¬ Wins k n t

theorem cannot_cover {P : Family k} (h : bad P) (g : Slot k → ℕ)
    (hc : ∀ x ∈ P, ∃ i, g (i, hide i x) = x i) : False := by
  classical
  choose i hi using (show ∀ x : ↥P, ∃ i, g (i, hide i x.val) = x.val i from
    fun x => hc x.val x.property)
  let f (x : ↥P) : Slot k := (i x, hide (i x) x.val)
  have hf : Function.Injective f := by
    intro x y e
    have ei : i x = i y := congrArg Prod.fst e
    apply Subtype.ext
    apply eq_of_hide (i := i x)
    · have e' : hide (i x) x.val = hide (i y) y.val := congrArg Prod.snd e
      rwa [← ei] at e'
    · calc
        x.val (i x) = g (f x) := (hi x).symm
        _ = g (f y) := congrArg g e
        _ = y.val (i y) := hi y
        _ = y.val (i x) := by rw [ei]
  have sub : P.attach.image f ⊆ slots P := by
    intro s hs
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    exact mem_biUnion.mpr ⟨x.val,x.property,mem_sight.mpr rfl⟩
  have hh := card_le_card sub
  rw [card_image_of_injective _ hf, card_attach, slots_card] at hh
  exact (not_lt.mpr hh) h

theorem can_cover (P : Family k) (h : ∀ Q ⊆ P, ¬bad Q) :
    ∃ g : Slot k → ℕ, ∀ x ∈ P, ∃ i, g (i, hide i x) = x i := by
  classical
  have hall : ∀ S : Finset ↥P, S.card ≤ (S.biUnion fun x => sight x.val).card := by
    intro S
    have hh : (S.image Subtype.val).card ≤ cost (S.image Subtype.val) :=
      Nat.le_of_not_gt (h _ (by
        intro x hx
        obtain ⟨u,_,rfl⟩ := mem_image.mp hx
        exact u.property))
    rwa [← slots_card, slots, image_biUnion, card_image_of_injective _ Subtype.val_injective] at hh
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp hall
  have hg : ∀ s : Slot k, ∃ b : ℕ, ∀ x : ↥P, f x = s → b = x.val s.1 := by
    intro s
    by_cases hx : ∃ x, f x = s
    · obtain ⟨x,hx⟩ := hx
      exact ⟨x.val s.1, fun y hy => by rw [hf (hx.trans hy.symm)]⟩
    · exact ⟨0,fun x e => (hx ⟨x,e⟩).elim⟩
  choose g hg using hg
  refine ⟨g,?_⟩
  intro x hx
  let z : ↥P := ⟨x,hx⟩
  have e := mem_sight.mp (hs z)
  refine ⟨(f z).1, ?_⟩
  change g ((f z).1, hide (f z).1 z.val) = z.val (f z).1
  rw [← e]
  exact hg (f z) z rfl

theorem obstruct {P : Family k} (hb : bad P) (hp : ∀ x ∈ P, valid q x)
    (hc : P.card + (supp P).card < q) : ¬ Wins k n q := by
  classical
  rintro ⟨page,spine,hw⟩
  have avoid : ∀ j, ∃ b ∈ range q, b ∉ supp P ∪ P.image (page j) := by
    intro j
    have h1 := card_union_le (supp P) (P.image (page j))
    have h2 : (P.image (page j)).card ≤ P.card := card_image_le
    by_contra! he
    have h3 := card_le_card (show range q ⊆ supp P ∪ P.image (page j) from fun b h => he b h)
    rw [card_range] at h3
    omega
  choose y hy hmiss using avoid
  apply cannot_cover hb (spine y)
  intro x hx
  apply (hw x y (hp x hx) (fun j => ⟨mem_range.mp (hy j),fun i e =>
    hmiss j (mem_union_left _ (mem_supp.mpr ⟨x,hx,i,e⟩))⟩)).resolve_left
  rintro ⟨j,e⟩
  exact hmiss j (mem_union_right _ (mem_image.mpr ⟨x,hx,e⟩))

theorem win_eventually
    (bound : ∀ P : Family k, proper P → bad P → q ≤ P.card + (supp P).card) :
    ∃ N, ∀ n ≥ N, Wins k n q := by
  classical
  let U : Family k := (Fintype.piFinset fun _ : Fin k => range q).filter Function.Injective
  have hu {x : Row k} : x ∈ U ↔ valid q x := by
    simp [U, Fintype.mem_piFinset, valid, and_comm]
  let T := U.powerset.filter bad
  have task : ∀ P : ↥T, ∃ f : Row k → ℕ,
      ∀ b ∈ range q \ supp P.val, ∃ x ∈ P.val, f x = b := by
    intro P
    obtain ⟨hs,hb⟩ := mem_filter.mp P.property
    have hv : ∀ x ∈ P.val, valid q x := fun _ hx => hu.mp (mem_powerset.mp hs hx)
    have hsupp : supp P.val ⊆ range q := by
      intro b h
      obtain ⟨x,hx,i,rfl⟩ := mem_supp.mp h
      exact mem_range.mpr ((hv x hx).2 i)
    let D := range q \ supp P.val
    have he : Fintype.card ↥D ≤ Fintype.card ↥P.val := by
      rw [Fintype.card_coe, Fintype.card_coe]
      have hh := card_sdiff_add_card_eq_card hsupp
      rw [card_range] at hh
      have h := bound P.val (fun x hx => (hv x hx).1) hb
      unfold D
      omega
    let e := (Function.Embedding.nonempty_of_card_le he).some
    let a : ↥D → Row k := fun b => (e b).val
    have ha : Function.Injective a := fun _ _ h => e.injective (Subtype.ext h)
    refine ⟨Function.extend a Subtype.val (fun _ => 0),?_⟩
    intro b hb
    let z : ↥D := ⟨b,hb⟩
    exact ⟨a z, (e z).property, ha.extend_apply _ _ z⟩
  choose f hf using task
  refine ⟨T.card,?_⟩
  intro n hn
  have hsize : Fintype.card ↥T ≤ Fintype.card (Fin n) := by simpa
  let j := (Function.Embedding.nonempty_of_card_le hsize).some
  let page := Function.extend j f (fun _ _ => 0)
  let R (y : Row n) := U.filter fun x => ∀ t, y t < q ∧ (∀ i, x i ≠ y t) ∧ page t x ≠ y t
  have hcov : ∀ y, ∃ g : Slot k → ℕ, ∀ x ∈ R y, ∃ i, g (i,hide i x) = x i := by
    intro y
    apply can_cover
    intro Q hQ hb
    let P : ↥T := ⟨Q,mem_filter.mpr ⟨mem_powerset.mpr (hQ.trans (filter_subset _ _)),hb⟩⟩
    obtain ⟨x,hx⟩ := bad_nonempty hb
    have outside : y (j P) ∈ range q \ supp P.val := by
      refine mem_sdiff.mpr ⟨mem_range.mpr ((mem_filter.mp (hQ hx)).2 (j P)).1,?_⟩
      intro h
      obtain ⟨z,hz,i,hi⟩ := mem_supp.mp h
      exact ((mem_filter.mp (hQ hz)).2 (j P)).2.1 i hi
    obtain ⟨z,hz,he⟩ := hf P _ outside
    have miss := ((mem_filter.mp (hQ hz)).2 (j P)).2.2
    unfold page at miss
    rw [j.injective.extend_apply] at miss
    exact miss he
  choose g hg using hcov
  refine ⟨page,g,?_⟩
  intro x y hx hy
  by_cases h : ∃ j, page j x = y j
  · exact Or.inl h
  · exact Or.inr (hg y x (mem_filter.mpr ⟨hu.mpr hx,fun t =>
      ⟨(hy t).1,(hy t).2,fun e => h ⟨t,e⟩⟩⟩))

end Book
