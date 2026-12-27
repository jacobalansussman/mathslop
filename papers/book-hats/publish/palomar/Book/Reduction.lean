import Book.Geometry
import Book.Three
open Finset
namespace Book

/-- The two results needed from the ordinary projection problem.
No facts about proper tuples occur in this interface. -/
structure Ordinary (d : ℕ) (f : ℕ → ℕ) : Prop where
  lower : ∀ P : Family d, f P.card ≤ cost P
  first : ∀ P : Family d, bad P → M d ≤ P.card

def InRange (k m : ℕ) : Prop := M k ≤ m ∧ m+2*k ≤ C k

/-- Numerical survivor of a one-slice test. -/
def Possible (d : ℕ) (f g : ℕ → ℕ) (m t : ℕ) : Prop :=
  M d ≤ t ∧ t ≤ m ∧ f t + g (m-t) < m

def Light (d : ℕ) (f g : ℕ → ℕ) (m t : ℕ) : Prop :=
  Possible d f g m t ∧ (d+2)*t ≤ m

/-- Purely numerical one- and two-deletion inequalities. f is for d,
g for d+1. In 'pair', v is the size before the first deletion. -/
structure Budget (d : ℕ) (f g : ℕ → ℕ) : Prop where
  one : ∀ m t, InRange (d+1) m → Light d f g m t →
    (d+1)^(d+1) < m-t+(d+1)^(d+1-2)
  pair : ∀ m t v u, InRange (d+1) m → Light d f g m t → Light d f g m v →
    v ≤ 2*u → u ≤ v → t+u ≤ m → m ≤ f t + f u + g (m-t-u)

/-- A finite profile test for dimension four, using actual view count p. -/
def FourTable (f g : ℕ → ℕ) : Prop :=
  ∀ (m p : ℕ) (A : Finset ℕ) (t : ℕ → ℕ),
    InRange 4 m → (∑ b ∈ A, t b) = m →
    (∀ b ∈ A, Possible 3 f g m (t b) ∧ t b ≤ p) →
    p + (∑ b ∈ A, f (t b)) < m →
    (if m ≤ 293 then 4 else 3) ≤ (A.filter fun b => (A.card-1)*p < A.card*t b).card

theorem M_gt (k : ℕ) (hk : 1 ≤ k) : k^k < M k := by
  rw [M_sum] at *
  cases k with
  | zero => omega
  | succ n => rw [sum_range_succ]; omega

variable {d : ℕ} {f g : ℕ → ℕ}
theorem pos_test (lo : Ordinary d f) (hi : Ordinary (d+1) g)
    {P : Family (d+1)} (hc : Critical P) {i : I d} {b : ℕ} (hb : b ∈ axis P i) :
    Possible d f g P.card (part P i b).card := by
  have hs := split_card P i b
  have hl := lo.first _ (layer_bad hc hb)
  have hn := (Nat.add_le_add (lo.lower _) (hi.lower _)).trans_lt ((cut P i b).trans_lt hc.1)
  rw [layer_card] at hl hn
  exact ⟨hl,by omega,by rwa [show P.card - (part P i b).card = (rest P i b).card by omega]⟩

theorem unique_light (lo : Ordinary d f) (hi : Ordinary (d+1) g)
    (budget : Budget d f g) {P : Family (d+1)} (hc : Critical P)
    (hm : InRange (d+1) P.card) {i : I d} {b : ℕ} (ht : Tiny P i b) :
    ∀ j a, Tiny P j a → j = i ∧ a = b := by
  intro j a ha
  by_contra hn
  have hv := overlap hc i j b a (fun he => hn ⟨he.1.symm,he.2.symm⟩)
  have hu : (part (rest P i b) j a).card ≤ (part P j a).card := by
    apply card_le_card
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,he⟩
  have hs := split_card P i b
  have hs' := split_card (rest P i b) j a
  have h := budget.pair _ _ _ _ hm ⟨pos_test lo hi hc ht.1,ht.2⟩
    ⟨pos_test lo hi hc ha.1,ha.2⟩ hv hu (by omega)
  rw [show P.card - (part P i b).card - (part (rest P i b) j a).card =
      (rest (rest P i b) j a).card by omega] at h
  have h1 := lo.lower (layer P i b)
  have h2 := lo.lower (layer (rest P i b) j a)
  have h3 := hi.lower (rest (rest P i b) j a)
  rw [layer_card] at h1 h2
  have h4 := cut (rest P i b) j a
  have h5 := (cut P i b).trans_lt hc.1
  omega

theorem large_colors (hd : 1 ≤ d) (lo : Ordinary d f) (hi : Ordinary (d+1) g)
    (budget : Budget d f g) {P : Family (d+1)} (hp : proper P) (hc : Critical P)
    (hm : InRange (d+1) P.card) : (d+1)^2 ≤ (supp P).card := by
  obtain ⟨i,b,ht⟩ := some_tiny ((M_gt _ (by omega)).trans_le hm.1)
  have hdense := budget.one _ _ hm ⟨pos_test lo hi hc ht.1,ht.2⟩
  have ht' := split_card P i b
  rw [show P.card - (part P i b).card = (rest P i b).card by omega] at hdense
  have sub : rest P i b ⊆ P := filter_subset _ _
  exact (dense_colors (by omega) (fun x hx => hp x (sub hx))
    (leftover_axes (unique_light lo hi budget hc hm ht)) hdense).trans
      (card_le_card (supp_mono sub))

theorem four_colors (lo : Ordinary 3 f) (hi : Ordinary 4 g) (table : FourTable f g)
    {P : Family 4} (hp : proper P) (hc : Critical P)
    (hm : InRange 4 P.card) (hs : P.card + (supp P).card ≤ C 4) :
    4^2 ≤ (supp P).card := by
  have h (i : Fin 4) : (if P.card ≤ 293 then 4 else 3) ≤ (heavy P i).card := by
    apply table _ _ _ _ hm (part_sum P i)
    · exact fun b hb => ⟨pos_test lo hi hc hb,part_le P i b⟩
    · refine lt_of_le_of_lt (Nat.add_le_add_left ?_ _) ((slice_cost P i).symm.trans_lt hc.1)
      exact sum_le_sum fun b _ => by simpa [layer_card] using lo.lower (layer P i b)
  have hh := majority hp _ h
  change P.card + (supp P).card ≤ 305 at hs
  split at hh <;> omega

/-- Explicit remaining inputs of the uniform value proof. -/
structure Inputs where
  F : ℕ → ℕ → ℕ
  ordinary : ∀ d, 3 ≤ d → Ordinary d (F d)
  four : FourTable (F 3) (F 4)
  larger : ∀ d, 4 ≤ d → Budget d (F d) (F (d+1))

theorem three_colors {P : Family 3} (hp : proper P) (hc : Critical P)
    (hs : P.card + (supp P).card ≤ C 3) : 3^2 ≤ (supp P).card := by
  have hn := colors_min hp hc.1
  change P.card + (supp P).card ≤ 42 at hs
  have h : ∀ i, 3 ≤ (heavy P i).card := by
    intro i
    have ⟨hl,hp',hv⟩ := basic_3 hc i
    exact from_cert hc i (show P.card ≤ 36 by omega)
      (smCases _ _ _ _ hl hp' (by omega) (Or.inr ⟨rfl,rfl⟩))
  exact majority hp 3 h

theorem extremal (H : Inputs) {k : ℕ} (hk : 3 ≤ k) {P : Family k}
    (hp : proper P) (hb : bad P) (hs : P.card + (supp P).card ≤ C k) :
    P.card = M k ∧ (supp P).card = k^2 := by
  obtain ⟨Q,hq,hc⟩ := critical_sub hb
  have hpq : proper Q := fun _ hx => hp _ (hq hx)
  have h1 := card_le_card hq
  have h2 := card_le_card (supp_mono hq)
  have hm := (H.ordinary _ hk).first _ hc.1
  have hsize : Q.card + (supp Q).card ≤ C k := by omega
  have hmin := colors_min hpq hc.1
  have hr : InRange k Q.card := ⟨hm, by omega⟩
  have hh : k^2 ≤ (supp Q).card := by
    by_cases he : k = 3
    · subst k; exact three_colors hpq hc hsize
    by_cases he' : k = 4
    · subst k; exact four_colors (H.ordinary _ (by decide)) (H.ordinary _ (by decide))
        H.four hpq hc hr hsize
    cases k with
    | zero => omega
    | succ d =>
      exact large_colors (d := d) (by omega) (H.ordinary d (by omega))
        (H.ordinary _ hk) (H.larger _ (by omega)) hpq hc hr
  unfold C at hs
  omega

theorem lower (H : Inputs) {k : ℕ} (hk : 3 ≤ k) (P : Family k) (hp : proper P)
    (hb : bad P) : C k ≤ P.card + (supp P).card := by
  by_contra! hl
  obtain ⟨hm,hs⟩ := extremal H hk hp hb hl.le
  unfold C at hl
  omega

theorem eventual_of_inputs (H : Inputs) {k : ℕ} (hk : 3 ≤ k) : Eventual k (C k) := by
  obtain ⟨N,h⟩ := win_eventually (lower H hk)
  exact ⟨N,fun n hn => ⟨h n hn, fun _ hq => upper hk hq n⟩⟩

end Book
