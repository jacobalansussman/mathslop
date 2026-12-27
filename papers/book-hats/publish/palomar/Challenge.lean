import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Proper Hat Guessing on Book Graphs — Challenge Statements

Self-contained challenge specification for the Palomar formalization registry.
Defines the proper hat-guessing game on book graphs `B_{k,n} = K_k ∨ \overline{K_n}`,
the finite obstruction objective, and the exact statements of all main theorems
with `sorry` placeholders to be verified against `Solution`.
-/

open Finset

namespace Book

abbrev Row (k : ℕ) := Fin k → ℕ
abbrev Family (k : ℕ) := Finset (Row k)
abbrev Slot (k : ℕ) := Fin k × Row k

variable {k : ℕ}

def M : ℕ → ℕ
  | 0 => 1
  | d+1 => (d+1)^(d+1) + M d

def C (d : ℕ) := M d + d^2

def hide (i : Fin k) (x : Row k) : Row k := fun j => if j = i then 0 else x j
def cost (P : Family k) := ∑ i, (P.image (hide i)).card
def bad (P : Family k) : Prop := cost P < P.card
def supp (P : Family k) := P.biUnion fun x => univ.image x
def valid (q : ℕ) (x : Row k) : Prop := Function.Injective x ∧ ∀ i, x i < q
def proper (P : Family k) : Prop := ∀ x ∈ P, Function.Injective x

def Wins (k n q : ℕ) : Prop :=
  ∃ (page : Fin n → Row k → ℕ) (spine : Row n → Slot k → ℕ),
    ∀ (x : Row k) (y : Row n), valid q x →
      (∀ j, y j < q ∧ ∀ i, x i ≠ y j) →
        (∃ j, page j x = y j) ∨ ∃ i, spine y (i, hide i x) = x i

def Eventual (k q : ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, Wins k n q ∧ ∀ t > q, ¬ Wins k n t

variable {d : ℕ}

def axis (P : Family k) (i : Fin k) := P.image fun x => x i
def part (P : Family k) (i : Fin k) (b : ℕ) := P.filter fun x => x i = b
def rest (P : Family k) (i : Fin k) (b : ℕ) := P.filter fun x => x i ≠ b
def views (P : Family k) (i : Fin k) := P.image (hide i)

abbrev I (d : ℕ) := Fin (d+1)
def drop (i : I d) (x : Row (d+1)) : Row d := fun j => x (i.succAbove j)
def layer (P : Family (d+1)) (i : I d) (b : ℕ) := (part P i b).image (drop i)

def Full (P : Family k) : Prop := P = Fintype.piFinset (axis P) ∧ ∀ i, (axis P i).card = k

def Nested : (d : ℕ) → Family d → Prop
  | 0, P => P.card = 1
  | 1, P => P.card = 2
  | d+2, P => ∃ i b, b ∈ axis P i ∧ Full (rest P i b) ∧
      views P i = views (rest P i b) i ∧
      (layer P i b).card = M (d+1) ∧ bad (layer P i b) ∧ Nested (d+1) (layer P i b)

section ConverseDefs
variable {P : Family (d+1)}

def Pattern (P : Family (d+1)) : Prop :=
  ∃ i b, b ∈ axis P i ∧ Full (rest P i b) ∧ proper (rest P i b) ∧
    b ∈ supp (rest P i b) ∧ b ∉ supp (layer P i b) ∧
    views P i = views (rest P i b) i ∧ (layer P i b).card = M d ∧ bad (layer P i b)

def Optimal (P : Family (d+1)) : Prop :=
  proper P ∧ bad P ∧ P.card + (supp P).card ≤ C (d+1)

end ConverseDefs

/-- A literal palette version of the game. All guesses are colors. -/
def PaletteWins (k n q : ℕ) : Prop :=
  ∃ (page : Fin n → Row k → Fin q) (spine : Row n → Slot k → Fin q),
    ∀ (x : Row k) (y : Row n), valid q x →
      (∀ j, y j < q ∧ ∀ i, x i ≠ y j) →
        (∃ j, (page j x).val = y j) ∨ ∃ i, (spine y (i, hide i x)).val = x i

/-- The eventual value, for all dimensions in the conjectured range. -/
theorem book_value (k : ℕ) (hk : 3 ≤ k) : Eventual k (C k) := by sorry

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

/-- An explicit formula in the palette-valued game, including the
upper bound for every page count. -/
theorem proper_book (k : ℕ) (hk : 3 ≤ k) :
    let q := 1 + (∑ j ∈ Finset.range k, (j+1)^(j+1)) + k^2
    (∃ N, ∀ n ≥ N, PaletteWins k n q) ∧
    (∀ n t, q < t → ¬PaletteWins k n t) := by sorry

namespace Iso

theorem nested (k : ℕ) (hk : 2 ≤ k) (T : Family k) (hb : bad T) (hm : T.card = M k) :
    Nested k T := by sorry

end Iso

end Book

namespace VisibleGame

abbrev Colors (r q : Nat) := Fin r → Fin q
abbrev Neighbors {k : Nat} (i : Fin k) := {j : Fin k // j ≠ i}

def Wins (k n q : Nat) : Prop :=
  ∃ (page : Fin n → Colors k q → Fin q)
    (spine : (i : Fin k) → (Neighbors i → Fin q) → Colors n q → Fin q),
    ∀ (x : Colors k q) (y : Colors n q), Function.Injective x →
      (∀ j i, y j ≠ x i) →
      (∃ j, page j x = y j) ∨ ∃ i, spine i (fun j => x j.val) y = x i

theorem main_result (k : Nat) (hk : 3 ≤ k) :
    let q := 1 + (∑ j ∈ Finset.range k, (j+1)^(j+1)) + k^2
    (∃ N, ∀ n ≥ N, Wins k n q) ∧
    (∀ n t, q < t → ¬ Wins k n t) := by sorry

end VisibleGame
