import Book
import CompareGame

/-!
# Proper Hat Guessing on Book Graphs — Verified Solutions

Imports the complete Lean 4.24.0 proof development (`Book` and `CompareGame`),
which provides `sorry`-free kernel proofs for every goal theorem declared in
`Theorems/BookHats.lean` over the identical definitions.
-/

section VerifyMissionTheorems

example : ∀ (k : ℕ), 3 ≤ k →
    let q := 1 + (∑ j ∈ Finset.range k, (j+1)^(j+1)) + k^2
    (∃ N, ∀ n ≥ N, Book.PaletteWins k n q) ∧
    (∀ n t, q < t → ¬Book.PaletteWins k n t) :=
  Book.proper_book

example : ∀ (k : ℕ), 3 ≤ k →
    Book.Eventual k (1 + (∑ j ∈ Finset.range k, (j+1)^(j+1)) + k^2) :=
  Book.book_formula

example : ∀ {k : ℕ}, 3 ≤ k → ∀ (P : Book.Family k), Book.proper P → Book.bad P →
    Book.C k ≤ P.card + (Book.supp P).card :=
  fun {_} hk P hp hb => Book.obstruction_lower hk P hp hb

example : ∀ {k : ℕ}, 3 ≤ k → ∀ {P : Book.Family k}, Book.proper P →
    Book.bad P → P.card + (Book.supp P).card ≤ Book.C k →
    P.card = Book.M k ∧ (Book.supp P).card = k^2 :=
  fun {_} hk {_} hp hb hs => Book.book_sizes hk hp hb hs

example : ∀ {d : ℕ}, 3 ≤ d+1 → ∀ (P : Book.Family (d+1)),
    Book.Optimal P ↔ Book.Pattern P :=
  fun {_} hk P => Book.book_shape hk P

example : ∀ {d : ℕ}, 3 ≤ d+1 → ∀ {P : Book.Family (d+1)}, Book.Optimal P →
    Book.Nested (d+1) P :=
  fun {_} hk {_} h => Book.book_nested hk h

example : ∀ {d : ℕ}, 3 ≤ d+1 → ∀ {P : Book.Family (d+1)}, Book.Optimal P →
    P ≠ Fintype.piFinset (Book.axis P) :=
  fun {_} hk {_} h => Book.book_no_box hk h

example : ∀ (k : Nat), 3 ≤ k →
    let q := 1 + (∑ j ∈ Finset.range k, (j+1)^(j+1)) + k^2
    (∃ N, ∀ n ≥ N, VisibleGame.Wins k n q) ∧
    (∀ n t, q < t → ¬ VisibleGame.Wins k n t) :=
  VisibleGame.main_result

end VerifyMissionTheorems

#print axioms Book.proper_book
#print axioms Book.book_formula
#print axioms Book.obstruction_lower
#print axioms Book.book_sizes
#print axioms Book.book_shape
#print axioms Book.book_nested
#print axioms Book.book_no_box
#print axioms VisibleGame.main_result
