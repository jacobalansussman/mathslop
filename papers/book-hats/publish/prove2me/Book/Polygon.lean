import Book.Scalars
import Book.Strict

/-! An explicit convex interpolant of the scaled deficit.
The scaling by the dimension keeps all supporting lines integral. -/
namespace Book.Iso
open Finset Set
noncomputable section
variable {d j i : ℕ} {x : ℝ}

def L (d j : ℕ) (x : ℝ) := ((d:ℝ)+1+j)*x - (d+1:ℝ)*(V d d j:ℝ)
def poly (d : ℕ) (x : ℝ) : ℝ :=
  max 0 ((range (d+1)).sup' (nonempty_range_iff.mpr (by omega)) (fun j => L d j x))

theorem poly_nonneg (d : ℕ) (x : ℝ) : 0 ≤ poly d x := le_max_left _ _

theorem le_poly (hj : j ≤ d) (x : ℝ) : L d j x ≤ poly d x :=
  (le_sup' (s:=range (d+1)) (fun j => L d j x) (mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right _ _)

theorem poly_le {y : ℝ} (hy : 0 ≤ y) (h : ∀ i ≤ d, L d i x ≤ y) : poly d x ≤ y :=
  max_le hy (sup'_le _ _ (fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi))))

theorem convex_poly (d : ℕ) (a b : ℝ) : ConvexOn ℝ (Icc a b) (poly d) := by
  refine ⟨convex_Icc a b,?_⟩
  intro u _ v _ c e hc he hce
  simp only [smul_eq_mul]
  apply poly_le (add_nonneg (mul_nonneg hc (poly_nonneg _ _)) (mul_nonneg he (poly_nonneg _ _)))
  intro i hi
  have hu := mul_le_mul_of_nonneg_left (le_poly hi u) hc
  have hv := mul_le_mul_of_nonneg_left (le_poly hi v) he
  apply le_trans _ (add_le_add hu hv)
  unfold L
  exact le_of_eq (by linear_combination ((d:ℝ)+1)*(V d d i:ℝ)*hce)

theorem adj (hj : j < d) (x : ℝ) :
    L d (j+1) x - L d j x = x - (V d d (j+1):ℝ) := by
  have h : d*V d d (j+1) = (d+1)*V d d j := by
    cases d with
    | zero => omega
    | succ d =>
      rw [Vhi,Vlo (show j ≤ d by omega)];ring
  have h' : (d:ℝ)*(V d d (j+1):ℝ) = (d+1:ℝ)*(V d d j:ℝ) := by exact_mod_cast h
  unfold L
  push_cast
  linear_combination -h'

theorem to_left (hd : 0 < d) (hi : i ≤ j) (hj : j ≤ d) (hx : (V d d j:ℝ) ≤ x) :
    L d i x ≤ L d j x := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    have h0 : (V d d j:ℝ) ≤ (V d d (j+1):ℝ) := by exact_mod_cast (Vstep hj hd).le
    apply (ih (by omega) (h0.trans hx)).trans
    linarith [adj hj x]

theorem to_right (hd : 0 < d) (hj : j ≤ i) (hi : i ≤ d) (hx : x ≤ (V d d (j+1):ℝ)) :
    L d i x ≤ L d j x := by
  induction i, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ i h ih =>
    have h0 : (V d d (j+1):ℝ) ≤ (V d d (i+1):ℝ) := by
      exact_mod_cast Vmono hd (Nat.succ_le_succ h) hi
    apply le_trans _ (ih (by omega))
    linarith [adj hi x]

theorem poly_first (hd : 0 < d) (hx : x ≤ ((d^d:ℕ):ℝ)) : poly d x ≤ 0 := by
  apply poly_le le_rfl
  intro j hj
  have h : x ≤ (V d d 1:ℝ) := hx.trans (by exact_mod_cast (Vrange hd (show 1 ≤ d by omega)).1)
  apply (to_right hd (Nat.zero_le _) hj h).trans
  unfold L
  rw [Vzero,Nat.cast_zero,_root_.add_zero]
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left hx (by positivity))

theorem poly_second (hd : 2 ≤ d) (hl : ((d^d:ℕ):ℝ) ≤ x) (hr : x ≤ (V d d 2:ℝ)) :
    poly d x ≤ ((d:ℝ)+2)*(x-((d^d:ℕ):ℝ)) := by
  have hd' : 0 < d := by omega
  apply poly_le (mul_nonneg (by positivity) (sub_nonneg.mpr hl))
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl|h
  · unfold L
    rw [Vzero,Nat.cast_zero]
    linarith
  apply (to_right hd' (show 1 ≤ i from h) hi hr).trans
  have h1 := adj (show 0 < d by omega : 0 < d) x
  have hz : (V d d 0:ℝ) ≤ (V d d 1:ℝ) := by exact_mod_cast (Vstep hd' hd').le
  unfold L at *
  simp only [Vzero,Nat.cast_zero,zero_add] at *
  linarith

theorem poly_last (hd : 1 ≤ d) (hx : (V d d (d-1):ℝ) ≤ x) (hy : x ≤ ((d+1)^d:ℕ)) :
    poly d x ≤ (d:ℝ)*((2:ℝ)*x-(((d+1)^d:ℕ):ℝ)) := by
  have hj : d-1+1 = d := by omega
  have h0 : ((d^d:ℕ):ℝ) ≤ x :=
    le_trans (by exact_mod_cast (Vrange hd (show d-1 ≤ d by omega)).1) hx
  have hn : 0 ≤ L d 0 x := by
    unfold L
    rw [Vzero,Nat.cast_zero,_root_.add_zero]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left h0 (by positivity))
  have heq : L d (d-1) x = (d:ℝ)*(2*x-(((d+1)^d:ℕ):ℝ)) := by
    have h := adj (show d-1 < d by omega) x
    rw [hj,Vlast] at h
    unfold L at h ⊢
    rw [Vlast] at h
    linear_combination -h
  rw [← heq]
  apply poly_le (hn.trans (to_left hd (by omega) (by omega) hx))
  intro i hi
  rcases le_total i (d-1) with h|h
  · exact to_left hd h (by omega) hx
  exact to_right hd h hi (by rw [hj,Vlast];exact hy)

theorem poly_chord (hd : 1 ≤ d) (hx : 0 ≤ x) (hy : x ≤ (((d+1)^d:ℕ):ℝ)) :
    poly d x ≤ (d:ℝ)*x := by
  let y : ℝ := (((d+1)^d:ℕ):ℝ)
  have hu : (V d d (d-1):ℝ) ≤ y := by
    unfold y;exact_mod_cast (Vrange hd (show d-1 ≤ d by omega)).2
  have he := poly_last hd hu le_rfl
  apply poly_le (by positivity)
  intro i hi
  have h := (le_poly hi y).trans he
  unfold L at *
  change x ≤ y at hy
  linarith only [h,mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ 1+(i:ℝ))]

end
end Book.Iso
