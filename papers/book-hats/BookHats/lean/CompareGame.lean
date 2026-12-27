import Book

/- A separate problem statement. Its spine inputs are indexed only by the
other spines. Every color is a member of the palette. -/
namespace VisibleGame

abbrev Colors (r q : Nat) := Fin r → Fin q
abbrev Neighbors {k : Nat} (i : Fin k) := {j : Fin k // j ≠ i}

def Wins (k n q : Nat) : Prop :=
  ∃ (page : Fin n → Colors k q → Fin q)
    (spine : (i : Fin k) → (Neighbors i → Fin q) → Colors n q → Fin q),
    ∀ (x : Colors k q) (y : Colors n q), Function.Injective x →
      (∀ j i, y j ≠ x i) →
      (∃ j, page j x = y j) ∨ ∃ i, spine i (fun j => x j.val) y = x i

variable {k n q : Nat}

def raw {r : Nat} (x : Colors r q) : Book.Row r := fun j => (x j).val

def restore (i : Fin k) (v : Neighbors i → Fin q) : Book.Row k :=
  fun j => if h : j = i then 0 else (v ⟨j,h⟩).val

def bounded (hq : 0 < q) (a : Nat) : Fin q :=
  if h : a < q then ⟨a,h⟩ else ⟨0,hq⟩

theorem bounded_val (hq : 0 < q) {a : Nat} (h : a < q) :
    (bounded hq a).val = a := by simp [bounded,h]

theorem visible (win : Book.PaletteWins k n q) : Wins k n q := by
  obtain ⟨p,s,H⟩ := win
  refine ⟨fun j x => p j (raw x), fun i v y => s (raw y) (i, restore i v), ?_⟩
  intro x y hx hy
  have h1 : Book.valid q (raw x) :=
    ⟨fun _ _ h => hx (Fin.ext h), fun j => (x j).isLt⟩
  have h2 : ∀ j, raw y j < q ∧ ∀ i, raw x i ≠ raw y j :=
    fun j => ⟨(y j).isLt, fun i h => hy j i (Fin.ext h.symm)⟩
  rcases H (raw x) (raw y) h1 h2 with ⟨j,h⟩ | ⟨i,h⟩
  · exact Or.inl ⟨j,Fin.ext h⟩
  · have e : restore i (fun j => x j.val) = Book.hide i (raw x) := by
      funext j
      by_cases hj : j = i <;> simp [restore,Book.hide,raw,hj]
    refine Or.inr ⟨i, ?_⟩
    change s (raw y) (i, restore i (fun j => x j.val)) = x i
    rw [e]
    exact Fin.ext h

theorem masked (hq : 0 < q) (win : Wins k n q) : Book.PaletteWins k n q := by
  obtain ⟨p,s,H⟩ := win
  refine ⟨fun j x => p j (fun i => bounded hq (x i)),
    fun y slot => s slot.1 (fun j => bounded hq (slot.2 j.val))
      (fun j => bounded hq (y j)), ?_⟩
  intro x y hx hy
  let X : Colors k q := fun i => bounded hq (x i)
  let Y : Colors n q := fun j => bounded hq (y j)
  have ex : ∀ i, (X i).val = x i := fun i => bounded_val hq (hx.2 i)
  have ey : ∀ j, (Y j).val = y j := fun j => bounded_val hq (hy j).1
  have inj : Function.Injective X := by
    intro i j h
    exact hx.1 ((ex i).symm.trans ((congrArg Fin.val h).trans (ex j)))
  have sep : ∀ j i, Y j ≠ X i := by
    intro j i h
    exact (hy j).2 i ((ex i).symm.trans ((congrArg Fin.val h.symm).trans (ey j)))
  rcases H X Y inj sep with ⟨j,h⟩ | ⟨i,h⟩
  · exact Or.inl ⟨j,(congrArg Fin.val h).trans (ey j)⟩
  · have e : (fun j : Neighbors i => bounded hq (Book.hide i x j.val)) =
        (fun j => X j.val) := by
      funext j
      simp [Book.hide,j.property,X]
    refine Or.inr ⟨i, ?_⟩
    change (s i (fun j => bounded hq (Book.hide i x j.val)) Y).val = x i
    rw [e]
    exact (congrArg Fin.val h).trans (ex i)

theorem equivalence (hq : 0 < q) : Book.PaletteWins k n q ↔ Wins k n q :=
  ⟨visible, masked hq⟩

#print axioms VisibleGame.equivalence

theorem transfer {k q : Nat}
    (h : (∃ N, ∀ n ≥ N, Book.PaletteWins k n q) ∧
      (∀ n t, q < t → ¬ Book.PaletteWins k n t)) :
    (∃ N, ∀ n ≥ N, Wins k n q) ∧
      (∀ n t, q < t → ¬ Wins k n t) := by
  obtain ⟨⟨N,hN⟩,upper⟩ := h
  exact ⟨⟨N, fun n hn => visible (hN n hn)⟩,
    fun n t ht win => upper n t ht (masked (Nat.lt_of_le_of_lt (Nat.zero_le _) ht) win)⟩

#print axioms VisibleGame.transfer

-- END OF STANDALONE COMPARISON

theorem main_result (k : Nat) (hk : 3 ≤ k) :
    let q := 1 + (∑ j ∈ Finset.range k, (j+1)^(j+1)) + k^2
    (∃ N, ∀ n ≥ N, Wins k n q) ∧
    (∀ n t, q < t → ¬ Wins k n t) := by
  exact transfer (Book.proper_book k hk)

#print axioms VisibleGame.main_result
end VisibleGame
