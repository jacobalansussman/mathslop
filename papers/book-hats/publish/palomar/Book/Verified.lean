import Book.Four
import Book.Middle

/-! The final statements. No argument supplies external mathematics
or a finite Boolean check. All the proofs are kernel proofs. -/
namespace Book

theorem complete_inputs : Nonempty Inputs :=
  ⟨⟨proj, fun d hd => Iso.ordinary d (by omega), Iso.four_table, by
    intro d hd
    by_cases h : d=4
    · subst d;exact Iso.budget5
    by_cases h : d=5
    · subst d;exact Iso.budget6
    exact budget_of_frames (Iso.frame d (by omega))⟩⟩

/-- The eventual value, for all dimensions in the conjectured range. -/
theorem book_value (k : ℕ) (hk : 3 ≤ k) : Eventual k (C k) := by
  obtain ⟨H⟩ := complete_inputs
  exact eventual_of_inputs H hk

theorem book_formula (k : ℕ) (hk : 3 ≤ k) :
    Eventual k (1 + (∑ j ∈ Finset.range k, (j+1)^(j+1)) + k^2) := by
  rw [← M_sum]
  exact book_value k hk

variable {k n q d : ℕ}

/-- No obstruction improves on the constructed example. -/
theorem obstruction_lower (hk : 3 ≤ k) (P : Family k) (hp : proper P) (hb : bad P) :
    C k ≤ P.card + (supp P).card := by
  obtain ⟨H⟩ := complete_inputs
  exact lower H hk P hp hb

theorem book_sizes (hk : 3 ≤ k) {P : Family k} (hp : proper P)
    (hb : bad P) (hs : P.card + (supp P).card ≤ C k) :
    P.card = M k ∧ (supp P).card = k^2 := by
  obtain ⟨H⟩ := complete_inputs
  exact extremal H hk hp hb hs

theorem book_shape (hk : 3 ≤ d+1) (P : Family (d+1)) : Optimal P ↔ Pattern P :=
  ⟨fun h => Iso.pattern_of_size hk h (book_sizes hk h.1 h.2.1 h.2.2).1,pattern_optimal⟩

theorem book_nested (hk : 3 ≤ d+1) {P : Family (d+1)} (h : Optimal P) :
    Nested (d+1) P :=
  Iso.nested _ (by omega) P h.2.1 (book_sizes hk h.1 h.2.1 h.2.2).1

theorem book_no_box (hk : 3 ≤ d+1) {P : Family (d+1)} (h : Optimal P) :
    P ≠ Fintype.piFinset (axis P) := pattern_not_box ((book_shape hk P).mp h)

/-- A literal palette version of the game. All guesses are colors. -/
def PaletteWins (k n q : ℕ) : Prop :=
  ∃ (page : Fin n → Row k → Fin q) (spine : Row n → Slot k → Fin q),
    ∀ (x : Row k) (y : Row n), valid q x →
      (∀ j, y j < q ∧ ∀ i, x i ≠ y j) →
        (∃ j, (page j x).val = y j) ∨ ∃ i, (spine y (i, hide i x)).val = x i

theorem palette_iff (hq : 0 < q) : PaletteWins k n q ↔ Wins k n q := by
  constructor
  · rintro ⟨page,spine,h⟩
    exact ⟨fun j x => (page j x).val,fun y v => (spine y v).val,h⟩
  · rintro ⟨page,spine,h⟩
    let clamp : ℕ → Fin q := fun t => ⟨t%q,Nat.mod_lt t hq⟩
    refine ⟨fun j x => clamp (page j x),fun y v => clamp (spine y v),?_⟩
    intro x y hx hy
    rcases h x y hx hy with ⟨j,hj⟩|⟨i,hi⟩
    · exact Or.inl ⟨j,by simpa only [clamp,hj] using Nat.mod_eq_of_lt (hy j).1⟩
    · exact Or.inr ⟨i,by simpa only [clamp,hi] using Nat.mod_eq_of_lt (hx.2 i)⟩

/-- An explicit formula in the palette-valued game, including the
upper bound for every page count. -/
theorem proper_book (k : ℕ) (hk : 3 ≤ k) :
    let q := 1 + (∑ j ∈ Finset.range k, (j+1)^(j+1)) + k^2
    (∃ N, ∀ n ≥ N, PaletteWins k n q) ∧
    (∀ n t, q < t → ¬PaletteWins k n t) := by
  dsimp only
  rw [← M_sum]
  change (∃ N, ∀ n ≥ N, PaletteWins k n (C k)) ∧ (∀ n t, C k < t → ¬PaletteWins k n t)
  have hp : 0 < C k := by unfold C;have := M_gt k (by omega);omega
  obtain ⟨N,hN⟩ := book_value k hk
  refine ⟨⟨N,fun n hn => (palette_iff hp).mpr (hN n hn).1⟩,?_⟩
  intro n t ht h
  exact upper hk ht n ((palette_iff (hp.trans ht)).mp h)
end Book
