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
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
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
def PairBound (Q m V loss : R) (z w : Stage R) : Prop :=
    31301158174483436707596415560 * (3539*w.s - 3523*z.u - 16*w.u)
  + 119648507175519417999218401899120 * (3523*(z.e - w.e + z.h) + 16*w.h)
  + 104603092193813183442115675719105600 * (z.b - w.b)
  - 59171163015563645868083697654240 * (3523*(z.a - w.a + z.h) + 16*w.h)
  + (1327211677723442975249099086301473620 + 16310588495856992288731609612833960) * m
  ≤ 1342968392225402483125289777340973380 * Q
    - 9148718599750401649411329801531713880 * V - loss

/-- Scalar entries in one column history. Indices start at one. -/
structure History (K : Type) where
  eps : K
  theta : K
  a : K
  b : K
  p : Nat → K
  l : Nat → K
  r : Nat → K
  z : Nat → K
  m : Nat → K
  h : Nat → K
  j : Nat → K
  d : Nat → K
  f : Nat → K
  u : Nat → K
  v : Nat → K

/-- The 39 inequalities used from a history of length 6.
Each conjunct is a raw scalar slack, in the order of weights.json. -/
def rows6 (s : History R) : Prop :=
  (0 ≤ s.z 1) ∧
  (0 ≤ -(s.p 1)) ∧
  (0 ≤ s.eps - s.l 1) ∧
  (0 ≤ s.z 1 - s.m 1) ∧
  (0 ≤ s.p 1 + 5 * s.eps - s.z 1 - s.p 2 - s.r 2) ∧
  (0 ≤ s.l 1 + s.eps + s.m 1 + s.r 2 + s.z 2 - s.z 1 - s.theta - s.u 2 - s.v 1 - s.l 2) ∧
  (0 ≤ s.z 2 - s.m 2) ∧
  (0 ≤ s.p 2 + 4 * s.eps - s.z 2 - s.p 3 - s.r 3) ∧
  (0 ≤ s.l 2 + s.eps + s.m 2 + s.r 3 + s.z 3 - s.z 2 - s.theta - s.u 3 - s.v 2 - s.l 3) ∧
  (0 ≤ 4 * s.eps - s.r 3) ∧
  (0 ≤ s.r 3 - s.d 3) ∧
  (0 ≤ s.h 3 - s.z 3) ∧
  (0 ≤ s.z 3 - s.m 3) ∧
  (0 ≤ s.p 3 - s.z 3 - 3 * s.h 3) ∧
  (0 ≤ s.p 3 + 3 * s.eps - s.z 3 - s.p 4 - s.r 4) ∧
  (0 ≤ s.l 3 + s.eps + s.m 3 + s.r 4 + s.z 4 - s.z 3 - s.theta - s.u 4 - s.v 3 - s.l 4) ∧
  (0 ≤ 3 * s.eps - s.r 4) ∧
  (0 ≤ s.r 4 - s.d 4) ∧
  (0 ≤ s.h 4 - s.z 4) ∧
  (0 ≤ s.z 4 - s.m 4) ∧
  (0 ≤ s.p 4 - s.z 4 - 2 * s.h 4) ∧
  (0 ≤ s.p 4 + 2 * s.eps - s.z 4 - s.p 5 - s.r 5) ∧
  (0 ≤ s.l 4 + s.eps + s.m 4 + s.r 5 + s.z 5 - s.z 4 - s.theta - s.u 5 - s.v 4 - s.l 5) ∧
  (0 ≤ s.r 5 - s.d 5) ∧
  (0 ≤ s.p 5 - s.z 5 - s.h 5) ∧
  (0 ≤ s.b + 2 * s.l 4 + s.h 4 + s.eps + s.m 4 - s.z 4 - s.v 4 - s.d 2 - s.f 2 - s.d 3 - s.f 3 - s.d 4 - s.f 4) ∧
  (0 ≤ s.b + 2 * s.l 5 + s.h 5 + s.eps + s.m 5 - s.z 5 - s.v 5 - s.d 2 - s.f 2 - s.d 3 - s.f 3 - s.d 4 - s.f 4 - s.d 5 - s.f 5) ∧
  (0 ≤ s.u 2) ∧
  (0 ≤ s.u 3) ∧
  (0 ≤ s.u 4) ∧
  (0 ≤ s.u 5) ∧
  (0 ≤ s.v 1) ∧
  (0 ≤ s.v 2) ∧
  (0 ≤ s.v 3) ∧
  (0 ≤ s.v 4) ∧
  (0 ≤ s.b + 4 * s.eps + 3 * s.z 3 + 3 * s.h 3 + s.u 2 + s.v 2 + s.u 3 + s.v 3 + s.r 3 + s.l 1 + s.m 1 + 2 * s.d 3 + s.f 3 + 2 * s.d 2 + 2 * s.f 2 - s.m 3 - s.z 1 - s.v 1 - s.a) ∧
  (0 ≤ s.b + 5 * s.eps + 3 * s.z 5 + 3 * s.h 5 + s.u 3 + s.v 3 + s.u 4 + s.v 4 + s.u 5 + s.v 5 + s.r 4 + 2 * s.l 2 + 2 * s.m 2 + 2 * s.h 4 + 2 * s.z 4 + 4 * s.d 4 + 3 * s.f 4 + 4 * s.d 3 + 4 * s.f 3 + s.r 5 + 2 * s.d 5 + s.f 5 - s.m 5 - 2 * s.z 2 - 2 * s.v 2 - 2 * s.a) ∧
  (0 ≤ s.b + 4 * s.eps + 3 * s.z 5 + 3 * s.h 5 + s.u 4 + s.v 4 + s.u 5 + s.v 5 + s.r 5 + s.l 3 + s.m 3 + 2 * s.d 5 + s.f 5 + 2 * s.d 4 + 2 * s.f 4 - s.m 5 - s.z 3 - s.v 3 - s.a) ∧
  (0 ≤ s.z 2 + s.r 2 - s.eps)

/-- The 49 inequalities used from a history of length 7.
Each conjunct is a raw scalar slack, in the order of weights.json. -/
def rows7 (s : History R) : Prop :=
  (0 ≤ s.z 1) ∧
  (0 ≤ -(s.p 1)) ∧
  (0 ≤ s.eps - s.l 1) ∧
  (0 ≤ s.z 1 - s.m 1) ∧
  (0 ≤ s.p 1 + 6 * s.eps - s.z 1 - s.p 2 - s.r 2) ∧
  (0 ≤ s.l 1 + s.eps + s.m 1 + s.r 2 + s.z 2 - s.z 1 - s.theta - s.u 2 - s.v 1 - s.l 2) ∧
  (0 ≤ s.z 2 - s.m 2) ∧
  (0 ≤ s.p 2 + 5 * s.eps - s.z 2 - s.p 3 - s.r 3) ∧
  (0 ≤ s.l 2 + s.eps + s.m 2 + s.r 3 + s.z 3 - s.z 2 - s.theta - s.u 3 - s.v 2 - s.l 3) ∧
  (0 ≤ 5 * s.eps - s.r 3) ∧
  (0 ≤ s.r 3 - s.d 3) ∧
  (0 ≤ s.h 3 - s.z 3) ∧
  (0 ≤ s.z 3 - s.m 3) ∧
  (0 ≤ s.p 3 - s.z 3 - 4 * s.h 3) ∧
  (0 ≤ s.p 3 + 4 * s.eps - s.z 3 - s.p 4 - s.r 4) ∧
  (0 ≤ s.l 3 + s.eps + s.m 3 + s.r 4 + s.z 4 - s.z 3 - s.theta - s.u 4 - s.v 3 - s.l 4) ∧
  (0 ≤ 4 * s.eps - s.r 4) ∧
  (0 ≤ s.r 4 - s.d 4) ∧
  (0 ≤ s.h 4 - s.z 4) ∧
  (0 ≤ s.z 4 - s.m 4) ∧
  (0 ≤ s.p 4 - s.z 4 - 3 * s.h 4) ∧
  (0 ≤ s.p 4 + 3 * s.eps - s.z 4 - s.p 5 - s.r 5) ∧
  (0 ≤ s.l 4 + s.eps + s.m 4 + s.r 5 + s.z 5 - s.z 4 - s.theta - s.u 5 - s.v 4 - s.l 5) ∧
  (0 ≤ 3 * s.eps - s.r 5) ∧
  (0 ≤ s.r 5 - s.d 5) ∧
  (0 ≤ s.h 5 - s.z 5) ∧
  (0 ≤ s.z 5 - s.m 5) ∧
  (0 ≤ s.p 5 - s.z 5 - 2 * s.h 5) ∧
  (0 ≤ s.p 5 + 2 * s.eps - s.z 5 - s.p 6 - s.r 6) ∧
  (0 ≤ s.l 5 + s.eps + s.m 5 + s.r 6 + s.z 6 - s.z 5 - s.theta - s.u 6 - s.v 5 - s.l 6) ∧
  (0 ≤ s.r 6 - s.d 6) ∧
  (0 ≤ s.p 6 - s.z 6 - s.h 6) ∧
  (0 ≤ s.b + 2 * s.l 5 + s.h 5 + s.eps + s.m 5 - s.z 5 - s.v 5 - s.d 2 - s.f 2 - s.d 3 - s.f 3 - s.d 4 - s.f 4 - s.d 5 - s.f 5) ∧
  (0 ≤ s.b + 2 * s.l 6 + s.h 6 + s.eps + s.m 6 - s.z 6 - s.v 6 - s.d 2 - s.f 2 - s.d 3 - s.f 3 - s.d 4 - s.f 4 - s.d 5 - s.f 5 - s.d 6 - s.f 6) ∧
  (0 ≤ s.u 2) ∧
  (0 ≤ s.u 3) ∧
  (0 ≤ s.u 4) ∧
  (0 ≤ s.u 5) ∧
  (0 ≤ s.u 6) ∧
  (0 ≤ s.v 1) ∧
  (0 ≤ s.v 2) ∧
  (0 ≤ s.v 3) ∧
  (0 ≤ s.v 4) ∧
  (0 ≤ s.v 5) ∧
  (0 ≤ s.b + 5 * s.eps + 3 * s.z 4 + 3 * s.h 4 + s.u 2 + s.v 2 + s.u 3 + s.v 3 + s.u 4 + s.v 4 + s.r 3 + 2 * s.l 1 + 2 * s.m 1 + 2 * s.h 3 + 2 * s.z 3 + 4 * s.d 3 + 3 * s.f 3 + 4 * s.d 2 + 4 * s.f 2 + s.r 4 + 2 * s.d 4 + s.f 4 - s.m 4 - 2 * s.z 1 - 2 * s.v 1 - 2 * s.a) ∧
  (0 ≤ s.b + 4 * s.eps + 3 * s.z 4 + 3 * s.h 4 + s.u 3 + s.v 3 + s.u 4 + s.v 4 + s.r 4 + s.l 2 + s.m 2 + 2 * s.d 4 + s.f 4 + 2 * s.d 3 + 2 * s.f 3 - s.m 4 - s.z 2 - s.v 2 - s.a) ∧
  (0 ≤ s.b + 5 * s.eps + 3 * s.z 6 + 3 * s.h 6 + s.u 4 + s.v 4 + s.u 5 + s.v 5 + s.u 6 + s.v 6 + s.r 5 + 2 * s.l 3 + 2 * s.m 3 + 2 * s.h 5 + 2 * s.z 5 + 4 * s.d 5 + 3 * s.f 5 + 4 * s.d 4 + 4 * s.f 4 + s.r 6 + 2 * s.d 6 + s.f 6 - s.m 6 - 2 * s.z 3 - 2 * s.v 3 - 2 * s.a) ∧
  (0 ≤ s.b + 4 * s.eps + 3 * s.z 6 + 3 * s.h 6 + s.u 5 + s.v 5 + s.u 6 + s.v 6 + s.r 6 + s.l 4 + s.m 4 + 2 * s.d 6 + s.f 6 + 2 * s.d 5 + 2 * s.f 5 - s.m 6 - s.z 4 - s.v 4 - s.a) ∧
  (0 ≤ s.z 2 + s.r 2 - s.eps)

/-- The 69 inequalities used from a history of length 9.
Each conjunct is a raw scalar slack, in the order of weights.json. -/
def rows9 (s : History R) : Prop :=
  (0 ≤ s.z 1) ∧
  (0 ≤ s.h 5) ∧
  (0 ≤ -(s.p 1)) ∧
  (0 ≤ s.eps - s.l 1) ∧
  (0 ≤ s.z 1 - s.m 1) ∧
  (0 ≤ s.p 1 + 8 * s.eps - s.z 1 - s.p 2 - s.r 2) ∧
  (0 ≤ s.l 1 + s.eps + s.m 1 + s.r 2 + s.z 2 - s.z 1 - s.theta - s.u 2 - s.v 1 - s.l 2) ∧
  (0 ≤ s.z 2 - s.m 2) ∧
  (0 ≤ s.p 2 + 7 * s.eps - s.z 2 - s.p 3 - s.r 3) ∧
  (0 ≤ s.l 2 + s.eps + s.m 2 + s.r 3 + s.z 3 - s.z 2 - s.theta - s.u 3 - s.v 2 - s.l 3) ∧
  (0 ≤ 7 * s.eps - s.r 3) ∧
  (0 ≤ s.r 3 - s.d 3) ∧
  (0 ≤ s.h 3 - s.z 3) ∧
  (0 ≤ s.z 3 - s.m 3) ∧
  (0 ≤ s.p 3 - s.z 3 - 6 * s.h 3) ∧
  (0 ≤ s.p 3 + 6 * s.eps - s.z 3 - s.p 4 - s.r 4) ∧
  (0 ≤ s.l 3 + s.eps + s.m 3 + s.r 4 + s.z 4 - s.z 3 - s.theta - s.u 4 - s.v 3 - s.l 4) ∧
  (0 ≤ 6 * s.eps - s.r 4) ∧
  (0 ≤ s.r 4 - s.d 4) ∧
  (0 ≤ s.h 4 - s.z 4) ∧
  (0 ≤ s.z 4 - s.m 4) ∧
  (0 ≤ s.p 4 - s.z 4 - 5 * s.h 4) ∧
  (0 ≤ s.p 4 + 5 * s.eps - s.z 4 - s.p 5 - s.r 5) ∧
  (0 ≤ s.l 4 + s.eps + s.m 4 + s.r 5 + s.z 5 - s.z 4 - s.theta - s.u 5 - s.v 4 - s.l 5) ∧
  (0 ≤ 5 * s.eps - s.r 5) ∧
  (0 ≤ s.r 5 - s.d 5) ∧
  (0 ≤ s.h 5 - s.z 5) ∧
  (0 ≤ s.z 5 - s.m 5) ∧
  (0 ≤ s.p 5 - s.z 5 - 4 * s.h 5) ∧
  (0 ≤ s.p 5 + 4 * s.eps - s.z 5 - s.p 6 - s.r 6) ∧
  (0 ≤ s.l 5 + s.eps + s.m 5 + s.r 6 + s.z 6 - s.z 5 - s.theta - s.u 6 - s.v 5 - s.l 6) ∧
  (0 ≤ 4 * s.eps - s.r 6) ∧
  (0 ≤ s.r 6 - s.d 6) ∧
  (0 ≤ s.h 6 - s.z 6) ∧
  (0 ≤ s.z 6 - s.m 6) ∧
  (0 ≤ s.p 6 - s.z 6 - 3 * s.h 6) ∧
  (0 ≤ s.p 6 + 3 * s.eps - s.z 6 - s.p 7 - s.r 7) ∧
  (0 ≤ s.l 6 + s.eps + s.m 6 + s.r 7 + s.z 7 - s.z 6 - s.theta - s.u 7 - s.v 6 - s.l 7) ∧
  (0 ≤ 3 * s.eps - s.r 7) ∧
  (0 ≤ s.r 7 - s.d 7) ∧
  (0 ≤ s.h 7 - s.z 7) ∧
  (0 ≤ s.z 7 - s.m 7) ∧
  (0 ≤ s.p 7 - s.z 7 - 2 * s.h 7) ∧
  (0 ≤ s.p 7 + 2 * s.eps - s.z 7 - s.p 8 - s.r 8) ∧
  (0 ≤ s.l 7 + s.eps + s.m 7 + s.r 8 + s.z 8 - s.z 7 - s.theta - s.u 8 - s.v 7 - s.l 8) ∧
  (0 ≤ s.r 8 - s.d 8) ∧
  (0 ≤ s.p 8 - s.z 8 - s.h 8) ∧
  (0 ≤ s.b + 2 * s.l 7 + s.h 7 + s.eps + s.m 7 - s.z 7 - s.v 7 - s.d 2 - s.f 2 - s.d 3 - s.f 3 - s.d 4 - s.f 4 - s.d 5 - s.f 5 - s.d 6 - s.f 6 - s.d 7 - s.f 7) ∧
  (0 ≤ s.b + 2 * s.l 8 + s.h 8 + s.eps + s.m 8 - s.z 8 - s.v 8 - s.d 2 - s.f 2 - s.d 3 - s.f 3 - s.d 4 - s.f 4 - s.d 5 - s.f 5 - s.d 6 - s.f 6 - s.d 7 - s.f 7 - s.d 8 - s.f 8) ∧
  (0 ≤ s.u 2) ∧
  (0 ≤ s.u 3) ∧
  (0 ≤ s.u 4) ∧
  (0 ≤ s.u 5) ∧
  (0 ≤ s.u 6) ∧
  (0 ≤ s.u 7) ∧
  (0 ≤ s.u 8) ∧
  (0 ≤ s.v 1) ∧
  (0 ≤ s.v 2) ∧
  (0 ≤ s.v 3) ∧
  (0 ≤ s.v 4) ∧
  (0 ≤ s.v 5) ∧
  (0 ≤ s.v 6) ∧
  (0 ≤ s.v 7) ∧
  (0 ≤ s.b + 5 * s.eps + 3 * s.z 4 + 3 * s.h 4 + s.u 2 + s.v 2 + s.u 3 + s.v 3 + s.u 4 + s.v 4 + s.r 3 + 2 * s.l 1 + 2 * s.m 1 + 2 * s.h 3 + 2 * s.z 3 + 4 * s.d 3 + 3 * s.f 3 + 4 * s.d 2 + 4 * s.f 2 + s.r 4 + 2 * s.d 4 + s.f 4 - s.m 4 - 2 * s.z 1 - 2 * s.v 1 - 2 * s.a) ∧
  (0 ≤ s.b + 5 * s.eps + 3 * s.z 5 + 3 * s.h 5 + s.u 3 + s.v 3 + s.u 4 + s.v 4 + s.u 5 + s.v 5 + s.r 4 + 2 * s.l 2 + 2 * s.m 2 + 2 * s.h 4 + 2 * s.z 4 + 4 * s.d 4 + 3 * s.f 4 + 4 * s.d 3 + 4 * s.f 3 + s.r 5 + 2 * s.d 5 + s.f 5 - s.m 5 - 2 * s.z 2 - 2 * s.v 2 - 2 * s.a) ∧
  (0 ≤ s.b + 5 * s.eps + 3 * s.z 6 + 3 * s.h 6 + s.u 4 + s.v 4 + s.u 5 + s.v 5 + s.u 6 + s.v 6 + s.r 5 + 2 * s.l 3 + 2 * s.m 3 + 2 * s.h 5 + 2 * s.z 5 + 4 * s.d 5 + 3 * s.f 5 + 4 * s.d 4 + 4 * s.f 4 + s.r 6 + 2 * s.d 6 + s.f 6 - s.m 6 - 2 * s.z 3 - 2 * s.v 3 - 2 * s.a) ∧
  (0 ≤ s.b + 5 * s.eps + 3 * s.z 7 + 3 * s.h 7 + s.u 5 + s.v 5 + s.u 6 + s.v 6 + s.u 7 + s.v 7 + s.r 6 + 2 * s.l 4 + 2 * s.m 4 + 2 * s.h 6 + 2 * s.z 6 + 4 * s.d 6 + 3 * s.f 6 + 4 * s.d 5 + 4 * s.f 5 + s.r 7 + 2 * s.d 7 + s.f 7 - s.m 7 - 2 * s.z 4 - 2 * s.v 4 - 2 * s.a) ∧
  (0 ≤ s.b + 5 * s.eps + 3 * s.z 8 + 3 * s.h 8 + s.u 6 + s.v 6 + s.u 7 + s.v 7 + s.u 8 + s.v 8 + s.r 7 + 2 * s.l 5 + 2 * s.m 5 + 2 * s.h 7 + 2 * s.z 7 + 4 * s.d 7 + 3 * s.f 7 + 4 * s.d 6 + 4 * s.f 6 + s.r 8 + 2 * s.d 8 + s.f 8 - s.m 8 - 2 * s.z 5 - 2 * s.v 5 - 2 * s.a) ∧
  (0 ≤ s.b + 4 * s.eps + 3 * s.z 8 + 3 * s.h 8 + s.u 7 + s.v 7 + s.u 8 + s.v 8 + s.r 8 + s.l 6 + s.m 6 + 2 * s.d 8 + s.f 8 + 2 * s.d 7 + 2 * s.f 7 - s.m 8 - s.z 6 - s.v 6 - s.a)

/-- A single transfer pays for the previous outgoing potential. -/
theorem step (m : R) (z w : Stage R) (h : Transfer m z w) :
    outgoing m z ≤ incoming w := by
  sorry

/-- A violated target forces a linear increase at every depth. -/
theorem escape (P : Nat → R) (d : R) (hd : 0 < d)
    (h0 : 0 ≤ P 0) (hs : ∀ i, 3539 * P i + 3523 * d ≤ 16 * P (i+1))
    (j : Nat) : 0 ≤ P j ∧ copies d j ≤ P j := by
  sorry

/-- Bounded experiments over any Archimedean linearly ordered commutative
ring obey the bound with a retained initial slack. No summation of infinite series. -/
theorem remainder (Q m V loss : R) (X : Nat → Stage R)
    (arch : ∀ d M : R, 0 < d → ∃ j : Nat, M < copies d j)
    (bounded : ∃ M : R, ∀ j : Nat, incoming (X (j+1)) ≤ M)
    (ht : ∀ j : Nat, Transfer m (X j) (X (j+1)))
    (hb : ∀ j : Nat, PairBound Q m V loss (X 0) (X (j+1))) :
    9148718599750401649411329801531713880 * V + loss ≤
      1342968392225402483125289777340973380 * (Q-m) := by
  sorry

/-- Bounded experiments over any Archimedean linearly ordered commutative
ring obey the reduced rational bound. No summation of infinite series. -/
theorem closure (Q m V loss : R) (hloss : 0 ≤ loss) (X : Nat → Stage R)
    (arch : ∀ d M : R, 0 < d → ∃ j : Nat, M < copies d j)
    (bounded : ∃ M : R, ∀ j : Nat, incoming (X (j+1)) ≤ M)
    (ht : ∀ j : Nat, Transfer m (X j) (X (j+1)))
    (hb : ∀ j : Nat, PairBound Q m V loss (X 0) (X (j+1))) :
    209086518172743861009326103218 * V ≤ 30692449667663623017577378043 * (Q-m) := by
  sorry

/-- Strict comparison to the previous normalized coefficient. -/
theorem comparison : (34 : Nat) * 30692449667663623017577378043 <
    5 * 209086518172743861009326103218 := by
  sorry

/-- Addition of two certified slacks. -/
theorem plusSlack {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  sorry

/-- Scaling an inequality by a nonnegative coefficient. -/
theorem timesSlack {a : R} (k : Nat) (ha : 0 ≤ a) : 0 ≤ (k : R) * a := by
  sorry

/-- Projection of the selected 6-column inequalities. -/
theorem history6 (s : History R) (h : rows6 s) :
    34 * s.a + 248 * s.theta ≤ 1700 * s.eps + 62 * s.b := by
  sorry

/-- Projection of the selected 7-column inequalities. -/
theorem history7 (s : History R) (h : rows7 s) :
    462 * s.a + 3990 * s.theta ≤ 28014 * s.eps + 690 * s.b := by
  sorry

/-- Projection of the selected 9-column inequalities. -/
theorem history9 (s : History R) (h : rows9 s) :
    101910 * s.a + 1010730 * s.theta ≤ 8116320 * s.eps + 120330 * s.b := by
  sorry

end Ingleton
