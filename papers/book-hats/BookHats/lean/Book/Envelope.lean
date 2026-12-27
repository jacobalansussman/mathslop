import Book.Reduction
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Zify

/-! Uniform two-slice argument. All sizes here are in numbers of tuples.
The natural scaling is w = d+1. No differentiation is used. -/
open Set
namespace Book
section
variable {A V l r x y : ℝ} {G : ℝ → ℝ}

theorem convex_pair (hG : ConvexOn ℝ (Icc A V) G)
    (hl : A ≤ l) (hr : r ≤ V) (hx : l ≤ x) (hx' : x ≤ r)
    (hy : x+y = l+r) : G x + G y ≤ G l + G r := by
  have h : x ∈ segment ℝ l r := by rw [segment_eq_Icc (hx.trans hx')]; exact ⟨hx,hx'⟩
  obtain ⟨a,b,ha,hb,hab,he⟩ := h
  have hl' : l ∈ Icc A V := ⟨hl,by linarith⟩
  have hr' : r ∈ Icc A V := ⟨by linarith,hr⟩
  have f1 := hG.2 hl' hr' ha hb hab
  have f2 := hG.2 hr' hl' ha hb hab
  rw [he] at f1
  simp only [smul_eq_mul] at he f1 f2
  have h2 : a*r+b*l = y := by nlinarith [congrArg (fun z => z*(r+l)) hab]
  rw [h2] at f2
  nlinarith [congrArg (fun z => z*(G l+G r)) hab]
end

/-- An interpolating upper bound, stated locally for a fixed m.
The manuscript gives G by linear interpolation between balanced boxes. -/
structure Frame (d : ℕ) (f g : ℕ → ℕ) (m : ℕ) where
  G : ℝ → ℝ
  A : ℝ
  V : ℝ
  a : ℝ
  δ : ℝ
  w : ℝ
  weight : 0 < w
  step : 0 < δ
  gap : δ < ((d+1)^(d+1-2) : ℕ)
  floor : 14*δ < 3*A
  base : A ≤ (M d : ℝ)
  order : A ≤ a
  near : 12*(a-A) ≤ 5*δ
  scale : (m : ℝ) = (((d+1)^(d+1) : ℕ) : ℝ) + a
  cap : (m : ℝ) ≤ ((d:ℝ)+2)*(V-δ)
  room : a+2*δ ≤ V
  convex : ConvexOn ℝ (Icc A V) G
  low : ∀ x : ℝ, 0 ≤ x → x ≤ A → G x ≤ 0
  left : ∀ x : ℝ, A ≤ x → x ≤ a+δ → 9*G x ≤ 17*δ
  right : G (V-δ) ≤ V-2*δ
  chord : ∀ x : ℝ, 0 ≤ x → x ≤ V → G x ≤ x
  face : ∀ x : ℕ, (x:ℝ) ≤ V → w*((x:ℝ) - f x) ≤ G x
  tail : ∀ (n : ℕ) (z : ℝ), 0 ≤ z → z ≤ V →
    (n:ℝ) = (((d+1)^(d+1) : ℕ) : ℝ) - V + z →
    w*((n:ℝ) - g n) ≤ G z - V

namespace Frame
variable {d m x v y : ℕ} {f g : ℕ → ℕ} (B : Frame d f g m)

theorem window (h : Light d f g m x) :
    B.A ≤ (x:ℝ) ∧ (x:ℝ) ≤ B.V-B.δ := by
  refine ⟨B.base.trans (by exact_mod_cast h.1.1),?_⟩
  have ht : ((d:ℝ)+2)*x ≤ (m:ℝ) := by exact_mod_cast h.2
  exact le_of_mul_le_mul_left (ht.trans B.cap) (by positivity : 0 < (d:ℝ)+2)

theorem thin (h : Light d f g m x) : (x:ℝ) < B.a+B.δ := by
  obtain ⟨hx,hx'⟩ := B.window h
  have hδ := B.step
  have hA := B.floor
  have ha := B.order
  by_contra! hu
  let z := B.V+B.a-x
  have hz : 0 ≤ z := by unfold z; linarith
  have hz' : z ≤ B.V := by unfold z; linarith
  have hp := convex_pair (y := z) B.convex (by linarith : B.A ≤ B.a+B.δ)
    (by linarith : B.V-B.δ ≤ B.V) hu hx' (by unfold z; ring)
  have hr : ((m-x:ℕ):ℝ) = (((d+1)^(d+1) : ℕ) : ℝ) - B.V + z := by
    rw [Nat.cast_sub h.1.2.1]; unfold z; linarith [B.scale]
  have hh := B.tail _ _ hz hz' hr
  have hh' := B.face x (by linarith)
  have ht : ((f x:ℝ) + g (m-x)) < (m:ℝ) := by exact_mod_cast h.1.2.2
  have hL := B.left (B.a+B.δ) (by linarith) le_rfl
  have hs : ((m-x:ℕ):ℝ) + x = m := by rw [Nat.cast_sub h.1.2.1]; ring
  linarith [B.right,mul_lt_mul_of_pos_left ht B.weight,
    congrArg (fun t => B.w*t) hs]

include B in
theorem pair_bound (hx : Light d f g m x) (hv : Light d f g m v)
    (hvy : v ≤ 2*y) (hyv : y ≤ v) (hxy : x+y ≤ m) :
    m ≤ f x + f y + g (m-x-y) := by
  have hδ := B.step
  have hA := B.floor
  have hnear := B.near
  have hroom := B.room
  have hx' := B.thin hx
  have hy' : (y:ℝ) < B.a+B.δ := lt_of_le_of_lt (by exact_mod_cast hyv) (B.thin hv)
  have lx := (B.window hx).1
  have ly : B.A ≤ 2*(y:ℝ) := (B.window hv).1.trans (by exact_mod_cast hvy)
  let z := B.V+B.a-x-y
  have hz : 0 ≤ z := by unfold z; linarith
  have hz' : z ≤ B.V := by unfold z; linarith
  have hL := B.left x lx hx'.le
  have hsum : B.G x + B.G y + B.G z ≤ B.V := by
    have hZ := B.chord z hz hz'
    have he : z = B.V+B.a-x-y := rfl
    rcases le_total (y:ℝ) B.A with h|h
    · linarith [B.low y (by positivity) h]
    · linarith [B.left y h hy'.le]
  have h1 := B.face x (by linarith)
  have h2 := B.face y (by linarith)
  have hs : ((m-x-y:ℕ):ℝ) + x + y = m := by
    exact_mod_cast (show m-x-y+x+y=m by omega)
  have h3 := B.tail (m-x-y) z hz hz' (by unfold z; linarith [B.scale])
  by_contra! he
  have ht : (f x:ℝ)+f y+g (m-x-y) < (m:ℝ) := by exact_mod_cast he
  linarith [mul_lt_mul_of_pos_left ht B.weight,congrArg (fun t => B.w*t) hs]

end Frame

theorem budget_of_frames {d : ℕ} {f g : ℕ → ℕ}
    (h : ∀ m, InRange (d+1) m → Nonempty (Frame d f g m)) : Budget d f g := by
  constructor
  · intro m t hm ht
    obtain ⟨B⟩ := h m hm
    have hs := B.thin ht
    have hh : (((d+1)^(d+1) : ℕ):ℝ) < ((m-t:ℕ):ℝ) + (((d+1)^(d+1-2):ℕ):ℝ) := by
      rw [Nat.cast_sub ht.1.2.1]
      linarith [B.scale,B.gap]
    exact_mod_cast hh
  · intro m t v u hm ht hv hu hu' htu
    obtain ⟨B⟩ := h m hm
    exact B.pair_bound ht hv hu hu' htu

end Book
