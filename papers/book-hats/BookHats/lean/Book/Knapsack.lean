import Book.Table
open Finset
namespace Book.DP
variable {b c n t j : ℕ} {f g o : Array ℕ}

theorem row_succ (o : Array ℕ) (b c n : ℕ) :
    row o b c (n+1) = (row o b c n).push
      (if b ≤ n+1 then min (atN o (n+1)) (atN (row o b c n) (n+1-b) + c)
        else atN o (n+1)) := by
  unfold row
  rw [Nat.fold_succ]

theorem row_size (o : Array ℕ) (b c n : ℕ) : (row o b c n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [row_succ,Array.size_push,ih]

theorem row_prefix (o : Array ℕ) (b c : ℕ) (ht : t ≤ j) (hj : j ≤ n) :
    atN (row o b c n) t = atN (row o b c j) t := by
  induction n with
  | zero => rw [show j = 0 by omega]
  | succ n ih =>
    by_cases he : j = n+1
    · rw [he]
    rw [row_succ, ← ih (by omega)]
    simp only [atN,Array.getD_eq_getD_getElem?,Array.getElem?_push,row_size,
      if_neg (show t ≠ n+1 by omega)]

theorem row_zero (o : Array ℕ) (b c n : ℕ) : atN (row o b c n) 0 = 0 := by
  rw [row_prefix o b c (le_refl 0) (Nat.zero_le n)]
  rfl

theorem row_formula (o : Array ℕ) (hb : 0 < b) (c : ℕ) (ht : 0 < t) (hn : t ≤ n) :
    atN (row o b c n) t =
      if b ≤ t then min (atN o t) (atN (row o b c n) (t-b)+c) else atN o t := by
  cases t with
  | zero => omega
  | succ i =>
    rw [row_prefix o b c (le_refl _) hn, row_succ]
    unfold atN
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_push, row_size, if_pos rfl]
    simp only [Option.getD_some]
    change (if b ≤ i+1 then min (atN o (i+1)) (atN (row o b c i) (i+1-b)+c)
      else atN o (i+1)) = _
    rw [show (row o b c n).getD (i+1-b) 100000000 = (row o b c i).getD (i+1-b) 100000000
      from row_prefix o b c (by omega) (by omega)]
    rfl

theorem run_succ (f g : Array ℕ) (n l : ℕ) :
    run f g n (l+1) =
      let a := row (run f g n l).1 (l+1) (atN f (l+1)) n
      (a, (run f g n l).2 && validate g a (l+1) n) := by
  unfold run
  rw [Nat.fold_succ]

theorem run_zero (f g : Array ℕ) (n b : ℕ) : atN (run f g n b).1 0 = 0 := by
  cases b with
  | zero => rfl
  | succ l => rw [run_succ]; exact row_zero _ _ _ _

theorem run_le (f g : Array ℕ) (b : ℕ) (h : t ≤ n) :
    atN (run f g n (b+1)).1 t ≤ atN (run f g n b).1 t := by
  by_cases ht : t = 0
  · simp [ht,run_zero]
  rw [run_succ]
  change atN (row _ (b+1) _ n) t ≤ _
  rw [row_formula _ (by omega) _ (by omega) h]
  split
  · exact min_le_left _ _
  · exact le_refl _

theorem run_insert (f g : Array ℕ) (hb : 0 < b) (ht : t+b ≤ n) :
    atN (run f g n b).1 (t+b) ≤ atN (run f g n b).1 t + atN f b := by
  cases b with
  | zero => omega
  | succ b =>
    rw [run_succ]
    change atN (row _ (b+1) _ n) (t+(b+1)) ≤ atN (row _ (b+1) _ n) t + _
    rw [row_formula _ (by omega) _ (by omega) ht, if_pos (by omega), Nat.add_sub_cancel]
    exact min_le_right _ _

theorem run_bound (f g : Array ℕ) (n b : ℕ) (A : Finset ℕ) (w : ℕ → ℕ)
    (hw : ∀ i ∈ A, 0 < w i ∧ w i ≤ b) (hn : ∑ i ∈ A, w i ≤ n) :
    atN (run f g n b).1 (∑ i ∈ A, w i) ≤ ∑ i ∈ A, atN f (w i) := by
  induction b generalizing A with
  | zero =>
    have he : A = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun i hi => (not_le.mpr (hw i hi).1) (hw i hi).2)
    simp [he,run_zero]
  | succ b ih =>
    induction A using Finset.strongInductionOn with
    | _ A recH =>
      by_cases he : ∃ i ∈ A, w i = b+1
      · obtain ⟨i,hi,hi'⟩ := he
        have he1 := sum_erase_add A w hi
        have he2 := sum_erase_add A (fun z => atN f (w z)) hi
        dsimp only at he2
        rw [hi'] at he1 he2
        have hr := recH _ (erase_ssubset hi)
          (fun z hz => hw z (mem_erase.mp hz).2) (by omega)
        rw [← he1,← he2]
        exact (run_insert f g (by omega) (by omega)).trans (Nat.add_le_add_right hr _)
      · refine (run_le f g _ hn).trans (ih A ?_ hn)
        intro i hi
        exact ⟨(hw i hi).1,by
          have h := (hw i hi).2
          have : w i ≠ b+1 := fun h => he ⟨i,hi,h⟩
          omega⟩

def accepted (g a : Array ℕ) (b l : ℕ) : Bool :=
  l.fold (fun i _ ok => ok && decide (atN g (i+b) ≤ b + atN a (i+b))) true

theorem accepted_get {a : Array ℕ} (h : accepted g a b j = true) (ht : t < j) :
    atN g (t+b) ≤ b + atN a (t+b) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hs : accepted g a b (j+1) =
        (accepted g a b j && decide (atN g (j+b) ≤ b + atN a (j+b))) := by
      unfold accepted
      rw [Nat.fold_succ]
    rw [hs,Bool.and_eq_true] at h
    by_cases he : t = j
    · rw [he]; exact of_decide_eq_true h.2
    · exact ih h.1 (by omega)

theorem run_valid (h : (run f g n j).2 = true) (hb : 0 < b) (hj : b ≤ j)
    (ht : b ≤ t) (hn : t ≤ n) :
    atN g t ≤ b + atN (run f g n b).1 t := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [run_succ] at h
    simp only [Bool.and_eq_true] at h
    by_cases he : b = j+1
    · subst b
      rw [run_succ]
      have hh := accepted_get (b := j+1) (j := n+1-(j+1)) (t := t-(j+1))
        (g := g) (a := row (run f g n j).1 (j+1) (atN f (j+1)) n) h.2 (by omega)
      rw [Nat.sub_add_cancel ht] at hh
      exact hh
    · exact ih h.1 (by omega)

end Book.DP
