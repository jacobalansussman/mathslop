import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-! Spine tuples, their visible slots and Hall deficiency. A zero in the
hidden coordinate is a placeholder. Its location is part of the slot. -/
open Finset
namespace Book
abbrev Row (k : ℕ) := Fin k → ℕ
abbrev Family (k : ℕ) := Finset (Row k)
abbrev Slot (k : ℕ) := Fin k × Row k
variable {k : ℕ}

def M : ℕ → ℕ
  | 0 => 1
  | d+1 => (d+1)^(d+1) + M d

theorem M_sum (d : ℕ) : M d = 1 + ∑ i ∈ range d, (i+1)^(i+1) := by
  induction d with
  | zero => simp [M]
  | succ d ih => rw [M, ih, sum_range_succ]; omega

def C (d : ℕ) := M d + d^2

def hide (i : Fin k) (x : Row k) : Row k := fun j => if j = i then 0 else x j
def sight (x : Row k) : Finset (Slot k) := univ.image (fun i => (i, hide i x))
def slots (P : Family k) := P.biUnion sight
def cost (P : Family k) := ∑ i, (P.image (hide i)).card
def bad (P : Family k) : Prop := cost P < P.card
def supp (P : Family k) := P.biUnion fun x => univ.image x
def valid (q : ℕ) (x : Row k) : Prop := Function.Injective x ∧ ∀ i, x i < q
def proper (P : Family k) : Prop := ∀ x ∈ P, Function.Injective x

theorem mem_supp {P : Family k} {b : ℕ} :
    b ∈ supp P ↔ ∃ x ∈ P, ∃ i, x i = b := by simp [supp]

theorem mem_sight {x : Row k} {s : Slot k} :
    s ∈ sight x ↔ s.2 = hide s.1 x := by
  rcases s with ⟨i,z⟩
  simp [sight, eq_comm]

theorem eq_of_hide {i : Fin k} {x y : Row k} (h : hide i x = hide i y)
    (hi : x i = y i) : x = y := by
  funext j
  by_cases hj : j = i
  · rwa [hj]
  · simpa [hide, hj] using congrFun h j

theorem slots_card (P : Family k) : (slots P).card = cost P := by
  let D (i : Fin k) := (P.image (hide i)).image (Prod.mk i)
  have he : slots P = univ.biUnion D := by
    ext s
    rcases s with ⟨i,z⟩
    simp [D, slots, mem_sight, eq_comm]
  have hd : Set.PairwiseDisjoint (↑(univ : Finset (Fin k))) D := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    rintro _ ha hb
    obtain ⟨u, _, rfl⟩ := mem_image.mp ha
    obtain ⟨v, _, h⟩ := mem_image.mp hb
    exact hij (congrArg Prod.fst h.symm)
  rw [he, card_biUnion hd]
  unfold cost
  apply sum_congr rfl
  intro i _
  exact card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

theorem supp_mono {P Q : Family k} (h : P ⊆ Q) : supp P ⊆ supp Q := by
  intro b hb
  obtain ⟨x,hx,i,e⟩ := mem_supp.mp hb
  exact mem_supp.mpr ⟨x,h hx,i,e⟩

theorem bad_nonempty {P : Family k} (h : bad P) : P.Nonempty :=
  card_pos.mp (Nat.zero_le _ |>.trans_lt h)

end Book
