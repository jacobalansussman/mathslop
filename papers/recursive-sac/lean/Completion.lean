import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise completion of a mixed inequality. No geometry is assumed on X.
    A,B,C classify admissible increments. Small describes sequences of residuals.
    In the application Small measures the packet, modulo its null space. -/
noncomputable section
open Filter Topology
namespace SACPlus
variable {X : Type*} [AddCommGroup X]

def Raises (A : X → Prop) (Small : (ℕ → X) → Prop) : Prop :=
  ∀ x, ∃ u : ℕ → X, (∀ n, A (u n)) ∧ Small (fun n => x + u n)

def Lowers (A : X → Prop) (Small : (ℕ → X) → Prop) : Prop :=
  ∀ x, ∃ u : ℕ → X, (∀ n, A (u n)) ∧ Small (fun n => x - u n)

def Dies (Small : (ℕ → X) → Prop) (f : X → ℝ) : Prop :=
  ∀ u, Small u → Tendsto (fun n => f (u n)) atTop (𝓝 0)

variable {Small : (ℕ → X) → Prop} {A B C : X → Prop}

theorem lowers_of_neg (ha : Raises A Small)
    (hn : ∀ u, Small u → Small (fun n => -u n)) : Lowers A Small := by
  intro x
  obtain ⟨u, hu, hs⟩ := ha (-x)
  refine ⟨u, hu, ?_⟩
  simpa only [neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using hn _ hs

omit [AddCommGroup X] in
theorem Dies.sub {f g : X → ℝ} (hf : Dies Small f) (hg : Dies Small g) :
    Dies Small (fun x => f x - g x) := by
  intro u hu
  simpa using (hf u hu).sub (hg u hu)

theorem crush {f : X → ℝ} (hf : Dies Small f) (up : Raises A Small) (dn : Lowers A Small)
    (step : ∀ x a, A a → f (x+a) ≤ f x) (x : X) : f x = 0 := by
  obtain ⟨u, hu, su⟩ := up x
  obtain ⟨v, hv, sv⟩ := dn x
  apply le_antisymm
  · apply ge_of_tendsto (hf _ sv)
    exact Eventually.of_forall fun n => by simpa using step (x-v n) (v n) (hv n)
  · exact le_of_tendsto (hf _ su) (Eventually.of_forall fun n => step x _ (hu n))

theorem peel {f : X → ℝ} (hf : Dies Small f) (up : Raises A Small)
    (step : ∀ x a, A a → f (x+a) = f x) (x : X) : f x = 0 := by
  obtain ⟨u, hu, su⟩ := up x
  have h : Tendsto (fun _ : ℕ => f x) atTop (𝓝 0) := by
    simpa only [fun n => step x (u n) (hu n)] using hf _ su
  exact tendsto_nhds_unique tendsto_const_nhds h

def rect (F : X → X → X → ℝ) (x y a b z : X) : ℝ :=
  (F (x+a) (y+b) z - F x (y+b) z) - (F (x+a) y z - F x y z)

def box (F : X → X → X → ℝ) (x y z a b c : X) : ℝ :=
  rect F x y a b (z+c) - rect F x y a b z

structure Boundary (Small : (ℕ → X) → Prop) (F : X → X → X → ℝ) : Prop where
  first : ∀ y z, Dies Small (fun x => F x y z)
  second : ∀ x z, Dies Small (fun y => F x y z)
  last : ∀ x y, Dies Small (F x y)

theorem complete {F : X → X → X → ℝ} (h : Boundary Small F)
    (ha : Raises A Small) (hb : Raises B Small) (hc : Raises C Small) (hd : Lowers C Small)
    (sign : ∀ x y z a b c, A a → B b → C c → box F x y z a b c ≤ 0)
    (x y z : X) : F x y z = 0 := by
  apply peel (h.first y z) ha _ x
  intro i a ai
  apply sub_eq_zero.mp
  apply peel ((h.second (i+a) z).sub (h.second i z)) hb _ y
  intro j b bj
  apply sub_eq_zero.mp
  have hdies : Dies Small (rect F i j a b) :=
    ((h.last (i+a) (j+b)).sub (h.last i (j+b))).sub
      ((h.last (i+a) j).sub (h.last i j))
  exact crush hdies hc hd (fun k c ck => sub_nonpos.mp (sign i j k a b c ai bj ck)) z

end SACPlus
