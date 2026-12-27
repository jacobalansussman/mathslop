import Reduction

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


def residue (b : SlotStat (Twist (Fin 3) P S)) (l : ℝ) (T₃ : S →+ S →+ S →+ ℝ)
    (p : Fin 3 → P) (x y z : S) := err b l T₃ (chart p x y z)

/- Cube evaluated at its upper corner, after all three positive increments. -/
set_option maxHeartbeats 1200000 in
theorem slotBox (h : b.Agrees Finset.univ [] l) (p : Fin 3 → P)
    (x y z : S) (a d c : Cut S) :
    box (fun i j k => b.euler [] (chart p i j k)) x y z a.val d.val c.val =
    b.euler [seamCut 0 2 c, seamCut 0 1 a, seamCut 1 2 d]
      (chart p (x+a.val) (y+d.val) (z+c.val)) := by
  have L (i j k : S) : chart p (i+a.val) j k - Twist.pair 0 1 a.val = chart p i j k := by
    simp only [chart, Twist.pair_add]; abel
  have M (i j k : S) : chart p i (j+d.val) k - Twist.pair 1 2 d.val = chart p i j k := by
    simp only [chart, Twist.pair_add]; abel
  have N (i j k : S) : chart p i j (k+c.val) - Twist.pair 0 2 c.val = chart p i j k := by
    simp only [chart, Twist.pair_add]; abel
  simp only [box, rect, h.isLES.euler_cons, coe_seamCut, N, L, M]
  ring

/-- Positive subdivisions of the two path increments. Each leaf may pick
    different unary poles. Its price bound is local, before summation.
    The scalar δ is common to the tree. -/
inductive Tiles (b : SlotStat (Twist (Fin 3) P S)) (R : ChDiagram T C)
    (p : Fin 3 → P) (T₃ : S →+ S →+ S →+ ℝ) (δ : ℝ) :
    S → S → S → S → S → S → Prop where
  | leaf (x y z : S) (a d c g : Cut S) (r : Cut P) (q : Fin 3 → P)
      (move : ∀ i j k : S, Moves (chart p i j k) (chart q i j k))
      (cell : Cell b R a d c g r (chart q (x+a.val) (y+d.val) (z+c.val)))
      (cost : mass r.val * mass d.val * mass a.val ≤
        price T₃ a.val d.val c.val + δ * mass a.val * mass d.val) :
      Tiles b R p T₃ δ x y z a.val d.val c.val
  | left {x y z a a' d c}
      (u : Tiles b R p T₃ δ x y z a d c)
      (v : Tiles b R p T₃ δ (x+a) y z a' d c) :
      Tiles b R p T₃ δ x y z (a+a') d c
  | right {x y z a d d' c}
      (u : Tiles b R p T₃ δ x y z a d c)
      (v : Tiles b R p T₃ δ x (y+d) z a d' c) :
      Tiles b R p T₃ δ x y z a (d+d') c

theorem tilesLE (h : b.Agrees Finset.univ [] l) {R : ChDiagram T C}
    {p : Fin 3 → P} {T₃ : S →+ S →+ S →+ ℝ} {δ : ℝ} {x y z a d c : S}
    (t : Tiles b R p T₃ δ x y z a d c) :
    box (residue b l T₃ p) x y z a d c ≤ l * (δ * mass a * mass d) := by
  induction t with
  | leaf x y z a d c g r q move cell cost =>
    have e : residue b l T₃ p = residue b l T₃ q := by
      funext i j k
      exact invariant h T₃ (move i j k)
    rw [e]
    unfold residue err
    simp only [onChart]
    rw [box_sub (fun i j k => b.euler [] (chart q i j k))
      (model (mass (q 0)) (mass (q 1)) (mass (q 2)) T₃), polarize, slotBox h]
    have key := (cellLE h cell).trans (mul_le_mul_of_nonneg_left cost h.nonneg)
    rw [mul_add] at key
    exact sub_le_iff_le_add'.mpr key
  | left u v hu hv =>
    simp only [box, rect, ← add_assoc, map_add] at hu hv ⊢
    linarith only [hu,hv]
  | right u v hu hv =>
    simp only [box, rect, ← add_assoc, map_add] at hu hv ⊢
    linarith only [hu,hv]

theorem signLE (h : b.Agrees Finset.univ [] l) {R : ChDiagram T C}
    {p : Fin 3 → P} {T₃ : S →+ S →+ S →+ ℝ} {x y z a d c : S}
    (t : ∀ δ : ℝ, 0 < δ → Tiles b R p T₃ δ x y z a d c) :
    box (residue b l T₃ p) x y z a d c ≤ 0 := by
  let e := box (residue b l T₃ p) x y z a d c
  let M := l * mass a * mass d
  have g (δ : ℝ) (hδ : 0 < δ) : e ≤ δ * M :=
    (tilesLE h (t δ hδ)).trans_eq (by unfold M; ring)
  by_contra! he
  change 0 < e at he
  have hM : 0 < M := by simpa using (he.trans_le (g 1 zero_lt_one))
  have v := g (e/2/M) (div_pos (half_pos he) hM)
  rw [div_mul_cancel₀ _ hM.ne'] at v
  exact (not_le_of_gt (half_lt_self he)) v

end SACPlus
