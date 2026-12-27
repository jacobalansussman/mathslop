import Book.Game

/-! The recursive ordinary family, its proper coloring, and the uniform
upper bound for every number of pages. -/
namespace Book
open Finset
variable {d k : ℕ}

def cube (d : ℕ) : Family d := Fintype.piFinset (fun _ => range d)

theorem cube_mem {x : Row d} : x ∈ cube d ↔ ∀ i, x i < d := by
  simp [cube, Fintype.mem_piFinset]

theorem cube_size (d : ℕ) : (cube d).card = d^d := by
  simp [cube, Fintype.card_piFinset]

theorem cube_view (i : Fin (d+1)) :
    ((cube (d+1)).image (hide i)).card ≤ (d+1)^d := by
  let B (j : Fin (d+1)) := if j = i then ({0} : Finset ℕ) else range (d+1)
  have h : (cube (d+1)).image (hide i) ⊆ Fintype.piFinset B := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    apply Fintype.mem_piFinset.mpr
    intro j
    by_cases he : j = i
    · simp [B,hide,he]
    · simpa [B,hide,he] using (cube_mem.mp hx j)
  refine (card_le_card h).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, ← prod_erase_mul _ _ (mem_univ i)]
  have hh : ∀ j ∈ univ.erase i, (B j).card = d+1 := fun j hj => by
    simp [B, (mem_erase.mp hj).1]
  rw [prod_eq_pow_card hh]
  simp [B]

def add (b : ℕ) (x : Row d) : Row (d+1) := Fin.cases b x

@[simp] theorem add_zero (b : ℕ) (x : Row d) : add b x 0 = b := rfl
@[simp] theorem add_succ (b : ℕ) (x : Row d) (i : Fin d) :
    add b x i.succ = x i := by simp [add]

theorem add_inj (b : ℕ) : Function.Injective (add (d := d) b) := by
  intro x y he
  funext i
  simpa using congrFun he i.succ

theorem hide_add (b : ℕ) (x : Row d) (i : Fin d) :
    hide i.succ (add b x) = add b (hide i x) := by
  funext j
  cases j using Fin.cases <;> simp [hide,Ne.symm (Fin.succ_ne_zero i)]

def W : (d : ℕ) → Family d
  | 0 => {fun _ => 0}
  | n+1 => cube (n+1) ∪ (W n).image (add (n+1))

theorem W_size (d : ℕ) : (W d).card = M d := by
  induction d with
  | zero => simp [W,M]
  | succ n ih =>
    have hd : Disjoint (cube (n+1)) ((W n).image (add (n+1))) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨y,_,rfl⟩ := mem_image.mp hy
      simpa using cube_mem.mp hx 0
    rw [W, card_union_of_disjoint hd, cube_size, card_image_of_injective _ (add_inj _), ih, M]

theorem W_range {x : Row d} (hx : x ∈ W d) (i : Fin d) :
    x i ≤ d ∧ (x i = d → i.val = 0) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [W] at hx
    rcases mem_union.mp hx with hc | hl
    · have := cube_mem.mp hc i
      omega
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hl
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        have := (ih hy i).1
        rw [add_succ]
        omega


theorem W_bad (d : ℕ) : bad (W d) := by
  induction d with
  | zero => simp [bad,cost,W]
  | succ n ih =>
    have h0 : ((W (n+1)).image (hide 0)).card ≤ (n+1)^n := by
      refine le_trans (card_le_card (t := (cube (n+1)).image (hide 0)) ?_) (cube_view 0)
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      rw [W] at hx
      rcases mem_union.mp hx with hc | hl
      · exact mem_image_of_mem _ hc
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hl
      apply mem_image.mpr
      refine ⟨add 0 y, cube_mem.mpr ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simp
        | succ j => simpa using Nat.lt_succ_of_le (W_range hy j).1
      · funext i
        cases i using Fin.cases <;> simp [hide]
    have hi (i : Fin n) : ((W (n+1)).image (hide i.succ)).card ≤
        (n+1)^n + ((W n).image (hide i)).card := by
      rw [W,image_union]
      refine (card_union_le _ _).trans (Nat.add_le_add (cube_view _) ?_)
      rw [image_image]
      simp only [Function.comp_def, hide_add]
      change (((W n).image (add (n+1) ∘ hide i))).card ≤ _
      rw [← image_image]
      exact card_image_le
    unfold bad cost at *
    rw [Fin.sum_univ_succ, W_size, M]
    rw [W_size] at ih
    have ht := add_le_add h0 (sum_le_sum (s := univ) (fun i _ => hi i))
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
    rw [pow_succ]
    nlinarith

/-- Reuse the last color in block 2 for the extra first-coordinate label. -/
def paint (x : Row k) : Row k := fun i =>
  if i.val = 0 ∧ x i = k then 3*k-1 else k*i.val + x i

theorem paint_lt {x : Row k} (hk : 3 ≤ k) (hx : x ∈ W k) (i : Fin k) :
    paint x i < k^2 := by
  obtain ⟨h1,h2⟩ := W_range hx i
  unfold paint
  split
  · have h3 : 3*k ≤ k^2 := by nlinarith
    omega
  · have hm := Nat.mul_le_mul_left k (show i.val+1 ≤ k from i.isLt)
    nlinarith [show x i < k by omega]

theorem tail_bound {x : Row k} (hx : x ∈ W k) (i j : Fin k)
    (hi : i.val = 0) (he : x i = k) (hj : j.val = 2) : x j + 1 < k := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [W] at hx
    rcases mem_union.mp hx with hc | hl
    · have := cube_mem.mp hc i
      omega
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hl
    cases j using Fin.cases with
    | zero => simp at hj
    | succ j =>
      have := W_range hy j
      rw [add_succ]
      simp at hj
      omega

theorem ordered_ne {x : Row k} (hx : x ∈ W k)
    {i j : Fin k} (hij : i.val < j.val) : paint x i ≠ paint x j := by
  have wi := W_range hx i
  have wj := W_range hx j
  have hj : j.val ≠ 0 := by omega
  have hj' : x j < k := by omega
  simp only [paint,hj,false_and,if_false]
  split
  next h =>
    rcases lt_trichotomy j.val 2 with hl|he|hg
    · have hm := Nat.mul_le_mul_left k (show j.val ≤ 1 by omega)
      rw [mul_one] at hm
      omega
    · have := tail_bound hx i j h.1 h.2 he
      rw [he]
      omega
    · have := Nat.mul_le_mul_left k (show 3 ≤ j.val by omega)
      rw [mul_comm k 3] at this
      omega
  next h =>
    have hi : x i < k := by omega
    have hm := Nat.mul_le_mul_left k hij
    nlinarith

theorem paint_valid {x : Row k} (hk : 3 ≤ k) (hx : x ∈ W k) : valid (k^2) (paint x) := by
  refine ⟨?_,paint_lt hk hx⟩
  intro i j h
  rcases lt_trichotomy i.val j.val with h'|h'|h'
  · exact (ordered_ne hx h' h).elim
  · exact Fin.ext h'
  · exact (ordered_ne hx h' h.symm).elim

theorem paint_inj (hk : 3 ≤ k) : Set.InjOn (paint (k := k)) (W k : Set (Row k)) := by
  intro x hx y hy e
  funext i
  have h := congrFun e i
  have w1 := W_range hx i
  have w2 := W_range hy i
  unfold paint at h
  by_cases hi : i.val = 0
  · simp [hi] at h
    split at h <;> split at h <;> omega
  · simp [hi] at h
    exact h

def exampleFamily (k : ℕ) := (W k).image paint

theorem construction (hk : 3 ≤ k) : (exampleFamily k).card = M k ∧
    bad (exampleFamily k) ∧ (∀ x ∈ exampleFamily k, valid (k^2) x) ∧
    (supp (exampleFamily k)).card ≤ k^2 := by
  have he : (exampleFamily k).card = M k := by
    rw [exampleFamily,card_image_of_injOn (paint_inj hk),W_size]
  have hv : ∀ x ∈ exampleFamily k, valid (k^2) x := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact paint_valid hk hx
  refine ⟨he,?_,hv,?_⟩
  · have hc : cost (exampleFamily k) ≤ cost (W k) := by
      apply sum_le_sum
      intro i _
      let f : Row k → Row k := fun z => hide i (paint z)
      apply card_le_card_of_surjOn f
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      refine ⟨hide i x, mem_image_of_mem _ hx, ?_⟩
      funext j
      by_cases e : j = i <;> simp [f,hide,e,paint]
    unfold bad
    rw [he, ← W_size]
    exact hc.trans_lt (W_bad k)
  · have hs : supp (exampleFamily k) ⊆ range (k^2) := by
      intro b hb
      obtain ⟨x,hx,i,rfl⟩ := mem_supp.mp hb
      exact mem_range.mpr ((hv _ hx).2 i)
    simpa using card_le_card hs

theorem upper (hk : 3 ≤ k) (hq : C k < q) (n : ℕ) : ¬ Wins k n q := by
  have ⟨he,hb,hv,hs⟩ := construction hk
  unfold C at hq
  apply obstruct hb
  · intro x hx
    exact ⟨(hv x hx).1,fun i => lt_trans ((hv x hx).2 i) (by omega)⟩
  · omega

end Book
