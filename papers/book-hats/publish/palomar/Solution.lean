import Book
import CompareGame

/-!
# Proper Hat Guessing on Book Graphs — Verified Solution

Imports the complete Lean 4.24.0 formalization (`Book` and `CompareGame`) and
verifies that every target theorem from `Challenge` is proved without `sorry`
and depends only on the standard Lean foundational axioms
`[propext, Classical.choice, Quot.sound]`.
-/

#print axioms Book.proper_book
#print axioms Book.book_formula
#print axioms Book.book_value
#print axioms Book.obstruction_lower
#print axioms Book.book_sizes
#print axioms Book.book_shape
#print axioms Book.book_nested
#print axioms Book.book_no_box
#print axioms Book.Iso.nested
#print axioms VisibleGame.main_result
