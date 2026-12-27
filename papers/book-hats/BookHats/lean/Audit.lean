import Book

/-! This audit prints both the statement and the dependency list. -/
#print Book.valid
#print Book.hide
#print Book.PaletteWins
#print Book.Wins
#print Book.Eventual
#print Book.M
#print Book.C
#print Book.cost
#print Book.bad
#print Book.proper
#print Book.Full
#print Book.Optimal
#print Book.Pattern
#print Book.Nested

#check Book.proper_book
#check Book.book_formula
#check Book.book_value
#check Book.construction
#check Book.upper
#check Book.obstruction_lower
#check Book.book_sizes
#check Book.book_shape
#check Book.book_nested
#check Book.book_no_box
#check Book.Iso.nested

#check Book.Iso.projection
#check Book.Iso.minimum
#check Book.Iso.ordinary
#check Book.Iso.frame
#check Book.Iso.uniform
#check Book.Iso.strict
#check Book.Iso.four_table
#check Book.Iso.budget5
#check Book.Iso.budget6

#print axioms Book.proper_book
#print axioms Book.book_formula
#print axioms Book.book_value
#print axioms Book.palette_iff
#print axioms Book.construction
#print axioms Book.upper
#print axioms Book.obstruction_lower
#print axioms Book.book_sizes
#print axioms Book.book_shape
#print axioms Book.book_nested
#print axioms Book.book_no_box
#print axioms Book.Iso.nested
#print axioms Book.Iso.projection
#print axioms Book.Iso.minimum
#print axioms Book.Iso.frame
#print axioms Book.Iso.uniform
#print axioms Book.Iso.strict
#print axioms Book.Iso.four_table
#print axioms Book.Iso.budget5
#print axioms Book.Iso.budget6

example : Book.Eventual 3 42 := Book.book_value _ (by decide)
example : Book.Eventual 4 305 := Book.book_value _ (by decide)
example : Book.Eventual 5 3439 := Book.book_value _ (by decide)
example : Book.Eventual 6 50106 := Book.book_value _ (by decide)
example : Book.Eventual 7 873662 := Book.book_value _ (by decide)
