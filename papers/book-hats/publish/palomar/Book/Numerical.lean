import Book.Bounds
open Finset
namespace Book

/-- Largest side b for which b^d ≤ t, with t iterations available.
This is an executable definition of the cube-order recurrence. -/
def rootLoop (d t : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | n+1, b => if (b+1)^d ≤ t then rootLoop d t n (b+1) else b

def boxVolume (d b j : ℕ) := (b+1)^j * b^(d-j)

def boxLoop (d t b : ℕ) : ℕ → ℕ → ℕ
  | 0, j => j
  | n+1, j => if boxVolume d b (j+1) ≤ t then boxLoop d t b n (j+1) else j

def proj : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, t => if t = 0 then 0 else 1
  | n+2, t =>
    if t = 0 then 0 else
    let d := n+2
    let b := rootLoop d t t 1
    let j := boxLoop d t b d 0
    let a := boxVolume d b j
    j*(a/(b+1)) + (d-j)*(a/b) + proj (n+1) (t-a)

def countLarge (p l : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => (if (l-1)*p < l*x then 1 else 0) + countLarge p l xs

theorem count_mono {p q : ℕ} (hp : p ≤ q) (l : ℕ) (L : List ℕ) :
    countLarge q l L ≤ countLarge p l L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [countLarge]
    have hf := Nat.mul_le_mul_left (l-1) hp
    split <;> split <;> omega

def goal4 (m : ℕ) := if m ≤ 293 then 4 else 3

def entry (m x : ℕ) : ℕ × ℕ := (proj 3 x,proj 4 (m-x))

def rows (m : ℕ) : Array (ℕ × ℕ) := ((List.range (m+1)).map (entry m)).toArray

theorem get_entry {m x : ℕ} (hx : x ≤ m) :
    (rows m).getD x (0,0) = (proj 3 x,proj 4 (m-x)) := by
  rw [Array.getD_eq_getD_getElem?,rows,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range (show x < m+1 by omega)]
  rfl

/-- Check sorted profiles. r is the sum left, c is the strict upper
limit on p plus the remaining projection costs. L holds the parts
chosen so far. The test only runs for totals 289 through 297. -/
def scan (m : ℕ) (table : Array (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, r, _, c, _, L =>
    if r = 0 then decide (goal4 m ≤ countLarge (c-1) L.length L) else false
  | fuel+1, r, cap, c, top, L =>
    if r = 0 then decide (goal4 m ≤ countLarge (c-1) L.length L) else
    (List.range' 33 (min r cap + 1 - 33)).all fun x =>
      let z := table.getD x (0,0)
      if z.1 + z.2 < m ∧ max top x + z.1 < c then
        scan m table fuel (r-x) x (c-z.1) (max top x) (x::L)
      else true

theorem terminal {m fuel c cap top p : ℕ} {L : List ℕ}
    (h : scan m (rows m) fuel 0 cap c top L = true) (hp : p < c) :
    goal4 m ≤ countLarge p L.length L := by
  have h0 : goal4 m ≤ countLarge (c-1) L.length L := by
    cases fuel <;> simpa [scan] using h
  exact h0.trans (count_mono (by omega) _ _)

theorem scan_sound (m p l : ℕ) (t : ℕ → ℕ) (fuel : ℕ)
    (A : Finset ℕ) (r cap c top : ℕ) (L : List ℕ)
    (hs : scan m (rows m) fuel r cap c top L = true)
    (hsize : r < 33*(fuel+1)) (hA : ∑ b ∈ A, t b = r)
    (hl : L.length + A.card = l) (htop : top ≤ p)
    (hp : p+(∑ b ∈ A, proj 3 (t b)) < c)
    (ht : ∀ b ∈ A, Possible 3 (proj 3) (proj 4) m (t b) ∧ t b ≤ p ∧ t b ≤ cap) :
    goal4 m ≤ countLarge p l L + (A.filter fun b => (l-1)*p < l*t b).card := by
  induction fuel generalizing A r cap c top L with
  | zero =>
    by_cases h : A.Nonempty
    · obtain ⟨b,hb⟩ := h
      have hh := sum_erase_add A t hb
      have hu : 33 ≤ t b := (ht b hb).1.1
      omega
    · have hem := not_nonempty_iff_eq_empty.mp h
      subst A
      simp only [sum_empty,card_empty,filter_empty,Nat.add_zero] at *
      subst r; subst l
      exact terminal hs hp
  | succ n ih =>
    by_cases hn : A.Nonempty
    · obtain ⟨b,hb,hmax⟩ := A.exists_max_image t hn
      obtain ⟨⟨hx,hxm,hvalid⟩,hxp,hcap⟩ := ht b hb
      change 33 ≤ t b at hx
      have ht' := sum_erase_add A t hb
      have hf := sum_erase_add A (fun z => proj 3 (t z)) hb
      dsimp only at hf
      have hpos : r ≠ 0 := by omega
      rw [scan, if_neg hpos,List.all_eq_true] at hs
      have htest := hs (t b) (List.mem_range'_1.mpr (by omega))
      have hcond : max top (t b) + proj 3 (t b) < c := by omega
      simp only [get_entry hxm, if_pos (And.intro hvalid hcond)] at htest
      have hl' := card_erase_add_one hb
      have recH := ih (A.erase b) (r-t b) (t b) (c-proj 3 (t b)) (max top (t b)) (t b::L)
        htest (by omega) (by omega) (by simp only [List.length_cons]; omega)
        (by omega) (by omega) (fun z hz => by
          have hza := (mem_erase.mp hz).2
          exact ⟨(ht z hza).1,(ht z hza).2.1,hmax z hza⟩)
      let R (z : ℕ) := (l-1)*p < l*t z
      have eq : (A.erase b |>.filter R).card + (if R b then 1 else 0) =
          (A.filter R).card := by
        simp only [card_filter]
        exact sum_erase_add A _ hb
      unfold R at eq
      rw [countLarge] at recH
      omega
    · have hem := not_nonempty_iff_eq_empty.mp hn
      subst A
      simp only [sum_empty,card_empty,filter_empty,Nat.add_zero] at *
      subst r; subst l
      exact terminal hs hp

def fourRun := (List.range' 289 9).all fun m => scan m (rows m) 9 m m m 0 []

theorem four_of_check (h : fourRun = true) : FourTable (proj 3) (proj 4) := by
  intro m p A t hr hs ht hp
  obtain ⟨hlo,hhi⟩ := hr
  change 289 ≤ m at hlo
  change m + 8 ≤ 305 at hhi
  have hrun := List.all_eq_true.mp h m (List.mem_range'_1.mpr (by omega))
  have hq := scan_sound m p A.card t 9 A m m m 0 [] hrun (by omega) hs (by simp)
    (Nat.zero_le _) hp (fun b hb => ⟨(ht b hb).1,(ht b hb).2,(ht b hb).1.2.1⟩)
  simpa [goal4,countLarge] using hq

end Book
