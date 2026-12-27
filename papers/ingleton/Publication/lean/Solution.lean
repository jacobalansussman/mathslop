module
public import Std
@[expose] public section
/-!
# A finite-depth certificate for a recursive Ingleton bound

The interface assumes the scalar transfer inequalities and the two-stage
linear certificate. Realizability of these data from entropy tables is a
separate mathematical assertion. The companion article explains the interface.
-/
open Lean.Grind Std
namespace Ingleton
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A repeated sum, for stating the Archimedean condition without a coercion. -/
def copies (d : R) : Nat → R
  | 0 => 0
  | i+1 => copies d i + d

/-- The six coordinates retained from a single auxiliary experiment. -/
structure Stage (K : Type) where
  s : K
  u : K
  a : K
  b : K
  e : K
  h : K

/-- The incoming potential. Here u denotes the article's R. -/
def incoming (z : Stage R) : R :=
    3523 * 31301158174483436707596415560 * z.s
  - 3523 * 119648507175519417999218401899120 * z.e
  - 104603092193813183442115675719105600 * z.b
  + 3523 * 59171163015563645868083697654240 * z.a

/-- The outgoing potential after applying the dependence correction. -/
def outgoing (m : R) (z : Stage R) : R :=
    3523 * 31301158174483436707596415560 * (z.u - 5*m)
  - 3523 * 119648507175519417999218401899120 * (z.e + z.h)
  - 104603092193813183442115675719105600 * z.b
  + 3523 * 59171163015563645868083697654240 * (z.a + z.h)

/-- The four scalar transfer conditions used here. -/
def Transfer (m : R) (z w : Stage R) : Prop :=
  z.u - 5*m ≤ w.s ∧ w.e ≤ z.e + z.h ∧ z.b = w.b ∧ w.a = z.a + z.h

/-- The two-stage inequality before any sequence limit, with the dependence
coefficient left unsimplified. It is checked separately by integer expansion. -/
def PairBound (Q m V : R) (z w : Stage R) : Prop :=
    31301158174483436707596415560 * (3539*w.s - 3523*z.u - 16*w.u)
  + 119648507175519417999218401899120 * (3523*(z.e - w.e + z.h) + 16*w.h)
  + 104603092193813183442115675719105600 * (z.b - w.b)
  - 59171163015563645868083697654240 * (3523*(z.a - w.a + z.h) + 16*w.h)
  + (1327211677723442975249099086301473620 + 16310588495856992288731609612833960) * m
  ≤ 1342968392225402483125289777340973380 * Q
    - 9148718599750401649411329801531713880 * V

/-- A single transfer pays for the previous outgoing potential. -/
theorem step (m : R) (z w : Stage R) (h : Transfer m z w) :
    outgoing m z ≤ incoming w := by
  unfold Transfer at h
  unfold outgoing incoming
  grind

/-- A violated target forces a linear increase at every depth. -/
theorem escape (P : Nat → R) (d : R) (hd : 0 < d)
    (h0 : 0 ≤ P 0) (hs : ∀ i, 3539 * P i + 3523 * d ≤ 16 * P (i+1))
    (j : Nat) : 0 ≤ P j ∧ copies d j ≤ P j := by
  induction j with
  | zero => exact ⟨h0, h0⟩
  | succ i ih =>
    have hi := hs i
    rw [copies]
    grind

/-- Bounded experiments over any Archimedean linearly ordered commutative
ring obey the reduced rational inequality. No summation of infinite series. -/
theorem closure (Q m V : R) (X : Nat → Stage R)
    (arch : ∀ d M : R, 0 < d → ∃ j : Nat, M < copies d j)
    (bounded : ∃ M : R, ∀ j : Nat, incoming (X (j+1)) ≤ M)
    (ht : ∀ j : Nat, Transfer m (X j) (X (j+1)))
    (hb : ∀ j : Nat, PairBound Q m V (X 0) (X (j+1))) :
    209086518172743861009326103218 * V ≤ 30692449667663623017577378043 * (Q-m) := by
  let d := 9148718599750401649411329801531713880 * V -
    1342968392225402483125289777340973380 * (Q-m)
  let P := fun i : Nat => incoming (X (i+1)) - outgoing m (X 0)
  have h0 : 0 ≤ P 0 := by
    have h := step m _ _ (ht 0)
    dsimp only [P]
    grind
  have hs : ∀ i : Nat, 3539 * P i + 3523 * d ≤ 16 * P (i+1) := by
    intro i
    have h := step m _ _ (ht (i+1))
    have b := hb i
    unfold PairBound at b
    dsimp only [P, d]
    unfold outgoing incoming at h ⊢
    grind
  by_cases hd : 0 < d
  · obtain ⟨M, hM⟩ := bounded
    obtain ⟨j, hj⟩ := arch d (M - outgoing m (X 0)) hd
    have hl := (escape P d hd h0 hs j).2
    have hu := hM j
    dsimp only [P] at hl
    grind
  · dsimp only [d] at hd
    grind

/-- Strict comparison to the previous normalized coefficient. -/
theorem comparison : (34 : Nat) * 30692449667663623017577378043 <
    5 * 209086518172743861009326103218 := by
  decide

end Ingleton
