import Definitions.BookHats

/-!
# Proper Hat Guessing on Book Graphs — Mission Goal Theorems

Target theorem statements for the Prove2Me mission, importing `Definitions.BookHats`
and stubbed with `:= by sorry`.
-/

namespace Book

/-- An explicit formula in the palette-valued game, including the
upper bound for every page count. -/
theorem proper_book (k : ℕ) (hk : 3 ≤ k) :
    let q := 1 + (∑ j ∈ Finset.range k, (j+1)^(j+1)) + k^2
    (∃ N, ∀ n ≥ N, PaletteWins k n q) ∧
    (∀ n t, q < t → ¬PaletteWins k n t) := by sorry

theorem book_formula (k : ℕ) (hk : 3 ≤ k) :
    Eventual k (1 + (∑ j ∈ Finset.range k, (j+1)^(j+1)) + k^2) := by sorry

section MainStatements
variable {k n q d : ℕ}

/-- No obstruction improves on the constructed example. -/
theorem obstruction_lower (hk : 3 ≤ k) (P : Family k) (hp : proper P) (hb : bad P) :
    C k ≤ P.card + (supp P).card := by sorry

theorem book_sizes (hk : 3 ≤ k) {P : Family k} (hp : proper P)
    (hb : bad P) (hs : P.card + (supp P).card ≤ C k) :
    P.card = M k ∧ (supp P).card = k^2 := by sorry

theorem book_shape (hk : 3 ≤ d+1) (P : Family (d+1)) : Optimal P ↔ Pattern P := by sorry

theorem book_nested (hk : 3 ≤ d+1) {P : Family (d+1)} (h : Optimal P) :
    Nested (d+1) P := by sorry

theorem book_no_box (hk : 3 ≤ d+1) {P : Family (d+1)} (h : Optimal P) :
    P ≠ Fintype.piFinset (axis P) := by sorry

end MainStatements

end Book

namespace VisibleGame

theorem main_result (k : Nat) (hk : 3 ≤ k) :
    let q := 1 + (∑ j ∈ Finset.range k, (j+1)^(j+1)) + k^2
    (∃ N, ∀ n ≥ N, Wins k n q) ∧
    (∀ n t, q < t → ¬ Wins k n t) := by sorry

end VisibleGame
