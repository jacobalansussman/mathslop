import Tiles

set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD.SharedCat BSD.P2
namespace SACPlus
variable {P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S]
  [AddCommGroup P] [PartialOrder P] [Mass P ℝ] [Mass S ℝ]
  [IsOrderedAddMonoid S] [Apart S] [RREnergy S] [ParentEdges S]
  [IsOrderedAddMonoid P]
local notation "T" => Twist (Fin 3) P S
variable {b : SlotStat (Twist (Fin 3) P S)} {l : ℝ}

open Filter Topology CategoryTheory
variable {C : Type*} [Category* C] [Abelian C]

/-- Boundary witnesses contain no Euler values. They consist of allowed
    unary moves, inertia width tests and two limits for the explicit model. -/
def Envelope (T₃ : S →+ S →+ S →+ ℝ) (X : ℕ → T) : Prop :=
  ∃ (I J : Finset (Fin 3)) (U V : ℕ → T),
    I.card = 1 ∧ J.card = 2 ∧
    (∀ n, (-(U n)).BigOn I 0 ∧ (U n).BigOn J 0 ∧
          (-(V n)).BigOn J 0 ∧ (V n).BigOn I 0 ∧
          Moves (X n) (U n) ∧ Moves (X n) (V n)) ∧
    Tendsto (fun n => value T₃ (U n)) atTop (𝓝 0) ∧
    Tendsto (fun n => value T₃ (V n)) atTop (𝓝 0)

theorem envelopeLimit (h : b.Agrees Finset.univ [] l)
    {T₃ : S →+ S →+ S →+ ℝ} {X : ℕ → T} (e : Envelope T₃ X) :
    Tendsto (fun n => err b l T₃ (X n)) atTop (𝓝 0) := by
  obtain ⟨I,J,U,V,hi,hj,g,hr,hs⟩ := e
  let r := fun n => l * value T₃ (U n)
  let s := fun n => l * value T₃ (V n)
  let f := fun n => err b l T₃ (X n)
  have hh : (Finset.univ : Finset (Fin 3)).card = I.card + J.card := by
    rw [hi, hj]; decide
  have estimates : ∀ n, -s n ≤ f n ∧ f n ≤ -r n := by
    intro n
    obtain ⟨lu,ru,lv,rv,ef,eg⟩ := g n
    have a1 : f n = b.euler [] (U n) - r n := invariant h T₃ ef
    have a2 : f n = b.euler [] (V n) - s n := invariant h T₃ eg
    have hu := h.isLES.nonneg_of_at
      (h.at_euler (D := U n) (u := I) (v := J) (Finset.subset_univ _) (Finset.subset_univ _) lu ru hh)
    have hv := h.isLES.nonneg_of_at
      (h.at_euler (D := V n) (u := J) (v := I) (Finset.subset_univ _) (Finset.subset_univ _) lv rv
        (hh.trans (Nat.add_comm _ _)))
    simp only [hi,hj,pow_one,neg_mul,one_mul,neg_nonneg,neg_sq,one_pow] at hu hv
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (show Tendsto (fun n => -s n) atTop (𝓝 0)
    by simpa [s] using ((tendsto_const_nhds (x := l)).mul hs).neg) (show Tendsto (fun n => -r n) atTop (𝓝 0) by simpa [r] using ((tendsto_const_nhds (x := l)).mul hr).neg)
    (fun n => (estimates n).1) (fun n => (estimates n).2)

def BoundaryData (T₃ : S →+ S →+ S →+ ℝ) (p : Fin 3 → P) (Small : (ℕ → S) → Prop) : Prop :=
  ∀ u, Small u → ∀ i j,
    Envelope T₃ (fun n => chart p (u n) i j) ∧ Envelope T₃ (fun n => chart p i (u n) j) ∧
    Envelope T₃ (fun n => chart p i j (u n))

/-- Conditional arithmetic triangle theorem on OpenAI's actual three-axis twist type.
    The paper constructs the padding, boundary and tiling witnesses on paper only. -/
theorem triangle (h : b.Agrees Finset.univ [] l) (R : ChDiagram T C)
    (p : Fin 3 → P) (T₃ : S →+ S →+ S →+ ℝ)
    (A B K : S → Prop) (Small : (ℕ → S) → Prop)
    (neg : ∀ z, Small z → Small (fun n => -z n))
    (ha : Raises A Small) (hb : Raises B Small) (hk : Raises K Small)
    (edges : BoundaryData T₃ p Small)
    (tiles : ∀ i j k a d c, A a → B d → K c →
      ∀ δ : ℝ, 0 < δ → Tiles b R p T₃ δ i j k a d c)
    (x y z : S) :
    b.euler [] (chart p x y z) =
      l * model (mass (p 0)) (mass (p 1)) (mass (p 2)) T₃ x y z := by
  let F := fun i j k => err b l T₃ (chart p i j k)
  have bd : Boundary Small F := ⟨
    fun i j t ht => envelopeLimit h (edges t ht i j).1,
    fun i j t ht => envelopeLimit h (edges t ht i j).2.1,
    fun i j t ht => envelopeLimit h (edges t ht i j).2.2⟩
  rw [← onChart]
  apply sub_eq_zero.mp
  apply complete bd ha hb hk (lowers_of_neg hk neg) _ x y z
  intro i j k a d c ha' hd' hc'
  exact signLE h (tiles i j k a d c ha' hd' hc')

end SACPlus
