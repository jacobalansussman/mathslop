import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Finite distributions and conditional entropy, using sums on the sample space.
An observation takes values in an arbitrary type. Only the sample space is finite. -/
noncomputable section
open Finset Real
open scoped Classical
namespace EntropyCover

variable {Ω α β γ δ : Type*} [Fintype Ω]

def Law (p : Ω → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def fib (f : Ω → α) (x : Ω) := univ.filter (fun y => f y = f x)

@[simp] theorem mem_fib {f : Ω → α} {x y : Ω} : y ∈ fib f x ↔ f y = f x := by
  simp [fib]

def mass (p : Ω → ℝ) (f : Ω → α) (x : Ω) := ∑ y ∈ fib f x, p y

def H (p : Ω → ℝ) (f : Ω → α) := - ∑ x, p x * log (mass p f x)

def Det (f : Ω → α) (g : Ω → β) : Prop := ∀ ⦃x y⦄, f x = f y → g x = g y

def pair (f : Ω → α) (g : Ω → β) (x : Ω) := (f x, g x)

theorem mass_eq {f : Ω → α} {x y : Ω} (p : Ω → ℝ) (e : f x = f y) :
    mass p f x = mass p f y := by simp only [mass, fib, e]

theorem Law.nonneg {p : Ω → ℝ} (hp : Law p) (f : Ω → α) (x : Ω) :
    0 ≤ mass p f x := sum_nonneg (fun y _ => hp.1 y)

theorem Law.pos {p : Ω → ℝ} (hp : Law p) (f : Ω → α) {x : Ω} (hx : 0 < p x) :
    0 < mass p f x :=
  hx.trans_le (single_le_sum (f := p) (fun y _ => hp.1 y) (show x ∈ fib f x by simp))

@[simp] theorem mass_id (p : Ω → ℝ) (x : Ω) : mass p id x = p x := by
  simp [mass, fib, sum_filter]

omit [Fintype Ω] in
theorem reps (f : Ω → α) (s : Finset Ω) :
    ∃ t : Finset Ω, t ⊆ s ∧ Set.InjOn f ↑t ∧
      ∀ w : Ω → ℝ, ∑ x ∈ s, w x = ∑ x ∈ t, ∑ y ∈ s with f y = f x, w y := by
  have a : ∀ z : ↥(s.image f), ∃ x ∈ s, f x = z.val :=
    fun z => mem_image.mp z.property
  choose r hr he using a
  have ri : Function.Injective r := by
    intro x y e
    exact Subtype.ext ((he x).symm.trans ((congrArg f e).trans (he y)))
  refine ⟨univ.image r, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, _, rfl⟩ := mem_image.mp hx
    exact hr z
  · intro x hx y hy e
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hy
    rw [he, he] at e
    exact congrArg r (Subtype.ext e)
  · intro w
    rw [sum_image ri.injOn]
    simp only [he]
    refine Eq.trans ?_ (Finset.sum_attach (s.image f) (fun z => ∑ y ∈ s with f y = z, w y)).symm
    exact (sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx) w).symm

theorem sum_on_fib (p : Ω → ℝ) (f : Ω → α) (k : Ω → ℝ) (hk : Det f k) (x : Ω) :
    (∑ y ∈ fib f x, p y * k y) = mass p f x * k x := by
  rw [mass, sum_mul]
  exact sum_congr rfl fun y hy => by rw [hk (mem_fib.mp hy)]

theorem transfer {p q : Ω → ℝ} {f : Ω → α} (e : mass p f = mass q f)
    (k : Ω → ℝ) (hk : Det f k) :
    ∑ x, p x * k x = ∑ x, q x * k x := by
  obtain ⟨t, _, _, h⟩ := reps f univ
  rw [h (fun x => p x * k x), h (fun x => q x * k x)]
  exact sum_congr rfl fun x _ => (sum_on_fib p f k hk x).trans (by
    rw [e]; exact (sum_on_fib q f k hk x).symm)

theorem marginal {p q : Ω → ℝ} {f : Ω → α} {g : Ω → β}
    (e : mass p f = mass q f) (h : Det f g) : mass p g = mass q g := by
  funext x
  have ht := transfer e (fun y => if g y = g x then 1 else 0)
    (by intro a b hab; simp only [h hab])
  simpa [mass, fib, sum_filter] using ht

theorem H_transfer {p q : Ω → ℝ} {f : Ω → α} (e : mass p f = mass q f) :
    H p f = H q f := by
  unfold H
  rw [e, transfer e (fun x => log (mass q f x)) (by
    intro a b hab; exact congrArg log (mass_eq q hab))]

theorem sum_mass_on (p : Ω → ℝ) (f : Ω → α) {t : Finset Ω} (ht : Set.InjOn f ↑t) :
    ∑ x ∈ t, mass p f x = ∑ y ∈ univ.filter (fun y => ∃ x ∈ t, f y = f x), p y := by
  simp only [mass, fib, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  split_ifs with h
  · obtain ⟨x,hx,ex⟩ := h
    rw [sum_eq_single_of_mem x hx, if_pos ex]
    intro z hz ne
    exact if_neg (fun ez => ne (ht hz hx (ez.symm.trans ex)))
  · exact sum_eq_zero (fun z hz => if_neg (fun e => h ⟨z,hz,e⟩))

theorem cross {p : Ω → ℝ} (hp : Law p) (f : Ω → α) (w : Ω → ℝ)
    (hw : Det f w) (hw0 : ∀ x, 0 ≤ w x)
    (hwpos : ∀ x, 0 < p x → 0 < w x)
    (budget : ∀ t : Finset Ω, Set.InjOn f ↑t → ∑ x ∈ t, w x ≤ 1) :
    ∑ x, p x * log (w x) ≤ ∑ x, p x * log (mass p f x) := by
  obtain ⟨t, _, hi, h⟩ := reps f univ
  have htot : ∑ x ∈ t, mass p f x = 1 := (h p).symm.trans hp.2
  rw [h (fun x => p x * log (w x)), h (fun x => p x * log (mass p f x))]
  apply sub_nonpos.mp
  rw [← sum_sub_distrib]
  refine le_trans (b := ∑ x ∈ t, (w x - mass p f x)) ?_
    (by rw [sum_sub_distrib, htot]; exact sub_nonpos.mpr (budget t hi))
  refine sum_le_sum fun x _ => ?_
  change (∑ y ∈ fib f x, p y * log (w y)) - (∑ y ∈ fib f x, p y * log (mass p f y)) ≤ _
  rw [sum_on_fib p f (fun y => log (w y)) (fun _ _ e => congrArg log (hw e)),
      sum_on_fib p f (fun y => log (mass p f y)) (fun _ _ e => congrArg log (mass_eq p e))]
  rcases (hp.nonneg f x).eq_or_lt with hz|hz
  · simpa [← hz] using hw0 x
  have hwx : 0 < w x := by
    by_contra! hn
    have e : mass p f x = 0 := by
      refine sum_eq_zero fun y hy => (hp.1 y).eq_or_lt.resolve_right (fun hpos => ?_) |>.symm
      exact (hwpos y hpos).not_ge ((hw (mem_fib.mp hy)).le.trans hn)
    exact hz.ne' e
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hwx hz)) hz.le
  rw [Real.log_div hwx.ne' hz.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hz.ne', mul_one] at hl
  exact hl

theorem H_le {p : Ω → ℝ} (hp : Law p) (f : Ω → α) (s : Finset α) (hs : s.Nonempty)
    (hf : ∀ x, f x ∈ s) : H p f ≤ log s.card := by
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have h := cross hp f (fun _ => (s.card : ℝ)⁻¹) (fun _ _ _ => rfl)
    (fun _ => (inv_pos.mpr hn).le) (fun _ _ => inv_pos.mpr hn) (by
      intro t ht
      have hl : (t.card : ℝ) ≤ s.card := by
        exact_mod_cast card_le_card_of_injOn f (fun x _ => hf x) ht
      simpa [div_eq_mul_inv] using (div_le_one hn).mpr hl)
  rw [← sum_mul, hp.2, one_mul, log_inv] at h
  unfold H
  exact neg_le.mp h

end EntropyCover
