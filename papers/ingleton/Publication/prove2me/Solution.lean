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
ring obey the bound with a retained initial slack. No summation of infinite series. -/
theorem remainder (Q m V loss : R) (X : Nat → Stage R)
    (arch : ∀ d M : R, 0 < d → ∃ j : Nat, M < copies d j)
    (bounded : ∃ M : R, ∀ j : Nat, incoming (X (j+1)) ≤ M)
    (ht : ∀ j : Nat, Transfer m (X j) (X (j+1)))
    (hb : ∀ j : Nat, PairBound Q m V loss (X 0) (X (j+1))) :
    9148718599750401649411329801531713880 * V + loss ≤
      1342968392225402483125289777340973380 * (Q-m) := by
  let d := 9148718599750401649411329801531713880 * V + loss -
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

/-- Bounded experiments over any Archimedean linearly ordered commutative
ring obey the reduced rational bound. No summation of infinite series. -/
theorem closure (Q m V loss : R) (hloss : 0 ≤ loss) (X : Nat → Stage R)
    (arch : ∀ d M : R, 0 < d → ∃ j : Nat, M < copies d j)
    (bounded : ∃ M : R, ∀ j : Nat, incoming (X (j+1)) ≤ M)
    (ht : ∀ j : Nat, Transfer m (X j) (X (j+1)))
    (hb : ∀ j : Nat, PairBound Q m V loss (X 0) (X (j+1))) :
    209086518172743861009326103218 * V ≤ 30692449667663623017577378043 * (Q-m) := by
  have h := remainder Q m V loss X arch bounded ht hb
  grind

/-- Strict comparison to the previous normalized coefficient. -/
theorem comparison : (34 : Nat) * 30692449667663623017577378043 <
    5 * 209086518172743861009326103218 := by
  decide

/-- Addition of two certified slacks. -/
theorem plusSlack {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  grind

/-- Scaling an inequality by a nonnegative coefficient. -/
theorem timesSlack {a : R} (k : Nat) (ha : 0 ≤ a) : 0 ≤ (k : R) * a := by
  have hk : (0 : R) ≤ (k : R) := by grind
  have h := OrderedRing.mul_le_mul_of_nonneg_left ha hk
  grind

/-- Projection of the selected 6-column inequalities. -/
theorem history6 (s : History R) (h : rows6 s) :
    34 * s.a + 248 * s.theta ≤ 1700 * s.eps + 62 * s.b := by
  unfold rows6 at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38⟩
  have v0 := timesSlack 91 h0
  have v1 := timesSlack 91 h1
  have v2 := timesSlack 98 h2
  have v3 := timesSlack 98 h3
  have v4 := timesSlack 91 h4
  have v5 := timesSlack 82 h5
  have v6 := timesSlack 82 h6
  have v7 := timesSlack 91 h7
  have v8 := timesSlack 74 h8
  have v9 := timesSlack 15 h9
  have v10 := timesSlack 16 h10
  have v11 := timesSlack 15 h11
  have v12 := timesSlack 58 h12
  have v13 := timesSlack 21 h13
  have v14 := timesSlack 70 h14
  have v15 := timesSlack 64 h15
  have v16 := timesSlack 2 h16
  have v17 := timesSlack 4 h17
  have v18 := timesSlack 2 h18
  have v19 := timesSlack 46 h19
  have v20 := timesSlack 14 h20
  have v21 := timesSlack 56 h21
  have v22 := timesSlack 28 h22
  have v23 := timesSlack 14 h23
  have v24 := timesSlack 56 h24
  have v25 := timesSlack 18 h25
  have v26 := timesSlack 14 h26
  have v27 := timesSlack 66 h27
  have v28 := timesSlack 54 h28
  have v29 := timesSlack 50 h29
  have v30 := timesSlack 14 h30
  have v31 := timesSlack 98 h31
  have v32 := timesSlack 66 h32
  have v33 := timesSlack 54 h33
  have v34 := timesSlack 32 h34
  have v35 := timesSlack 16 h35
  have v36 := timesSlack 4 h36
  have v37 := timesSlack 10 h37
  have v38 := timesSlack 9 h38
  have w0 := plusSlack v0 v1
  have w1 := plusSlack v2 v3
  have w2 := plusSlack v4 v5
  have w3 := plusSlack v6 v7
  have w4 := plusSlack v8 v9
  have w5 := plusSlack v10 v11
  have w6 := plusSlack v12 v13
  have w7 := plusSlack v14 v15
  have w8 := plusSlack v16 v17
  have w9 := plusSlack v18 v19
  have w10 := plusSlack v20 v21
  have w11 := plusSlack v22 v23
  have w12 := plusSlack v24 v25
  have w13 := plusSlack v26 v27
  have w14 := plusSlack v28 v29
  have w15 := plusSlack v30 v31
  have w16 := plusSlack v32 v33
  have w17 := plusSlack v34 v35
  have w18 := plusSlack v36 v37
  have w19 := plusSlack w0 w1
  have w20 := plusSlack w2 w3
  have w21 := plusSlack w4 w5
  have w22 := plusSlack w6 w7
  have w23 := plusSlack w8 w9
  have w24 := plusSlack w10 w11
  have w25 := plusSlack w12 w13
  have w26 := plusSlack w14 w15
  have w27 := plusSlack w16 w17
  have w28 := plusSlack w18 v38
  have w29 := plusSlack w19 w20
  have w30 := plusSlack w21 w22
  have w31 := plusSlack w23 w24
  have w32 := plusSlack w25 w26
  have w33 := plusSlack w27 w28
  have w34 := plusSlack w29 w30
  have w35 := plusSlack w31 w32
  have w36 := plusSlack w34 w35
  have w37 := plusSlack w36 w33
  clear h0 v0 h1 v1 h2 v2 h3 v3 h4 v4 h5 v5 h6 v6 h7 v7 h8 v8 h9 v9 h10 v10 h11 v11 h12 v12 h13 v13 h14 v14 h15 v15 h16 v16 h17 v17 h18 v18 h19 v19 h20 v20 h21 v21 h22 v22 h23 v23 h24 v24 h25 v25 h26 v26 h27 v27 h28 v28 h29 v29 h30 v30 h31 v31 h32 v32 h33 v33 h34 v34 h35 v35 h36 v36 h37 v37 h38 v38 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36
  grind

/-- Projection of the selected 7-column inequalities. -/
theorem history7 (s : History R) (h : rows7 s) :
    462 * s.a + 3990 * s.theta ≤ 28014 * s.eps + 690 * s.b := by
  unfold rows7 at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48⟩
  have v0 := timesSlack 1098 h0
  have v1 := timesSlack 1098 h1
  have v2 := timesSlack 1230 h2
  have v3 := timesSlack 1230 h3
  have v4 := timesSlack 1098 h4
  have v5 := timesSlack 1038 h5
  have v6 := timesSlack 1038 h6
  have v7 := timesSlack 1098 h7
  have v8 := timesSlack 990 h8
  have v9 := timesSlack 84 h9
  have v10 := timesSlack 96 h10
  have v11 := timesSlack 84 h11
  have v12 := timesSlack 990 h12
  have v13 := timesSlack 69 h13
  have v14 := timesSlack 1029 h14
  have v15 := timesSlack 870 h15
  have v16 := timesSlack 129 h16
  have v17 := timesSlack 144 h17
  have v18 := timesSlack 129 h18
  have v19 := timesSlack 726 h19
  have v20 := timesSlack 187 h20
  have v21 := timesSlack 842 h21
  have v22 := timesSlack 768 h22
  have v23 := timesSlack 46 h23
  have v24 := timesSlack 60 h24
  have v25 := timesSlack 46 h25
  have v26 := timesSlack 546 h26
  have v27 := timesSlack 194 h27
  have v28 := timesSlack 648 h28
  have v29 := timesSlack 324 h29
  have v30 := timesSlack 162 h30
  have v31 := timesSlack 648 h31
  have v32 := timesSlack 222 h32
  have v33 := timesSlack 162 h33
  have v34 := timesSlack 942 h34
  have v35 := timesSlack 846 h35
  have v36 := timesSlack 666 h36
  have v37 := timesSlack 606 h37
  have v38 := timesSlack 162 h38
  have v39 := timesSlack 1230 h39
  have v40 := timesSlack 942 h40
  have v41 := timesSlack 846 h41
  have v42 := timesSlack 666 h42
  have v43 := timesSlack 384 h43
  have v44 := timesSlack 96 h44
  have v45 := timesSlack 48 h45
  have v46 := timesSlack 60 h46
  have v47 := timesSlack 102 h47
  have v48 := timesSlack 60 h48
  have w0 := plusSlack v0 v1
  have w1 := plusSlack v2 v3
  have w2 := plusSlack v4 v5
  have w3 := plusSlack v6 v7
  have w4 := plusSlack v8 v9
  have w5 := plusSlack v10 v11
  have w6 := plusSlack v12 v13
  have w7 := plusSlack v14 v15
  have w8 := plusSlack v16 v17
  have w9 := plusSlack v18 v19
  have w10 := plusSlack v20 v21
  have w11 := plusSlack v22 v23
  have w12 := plusSlack v24 v25
  have w13 := plusSlack v26 v27
  have w14 := plusSlack v28 v29
  have w15 := plusSlack v30 v31
  have w16 := plusSlack v32 v33
  have w17 := plusSlack v34 v35
  have w18 := plusSlack v36 v37
  have w19 := plusSlack v38 v39
  have w20 := plusSlack v40 v41
  have w21 := plusSlack v42 v43
  have w22 := plusSlack v44 v45
  have w23 := plusSlack v46 v47
  have w24 := plusSlack w0 w1
  have w25 := plusSlack w2 w3
  have w26 := plusSlack w4 w5
  have w27 := plusSlack w6 w7
  have w28 := plusSlack w8 w9
  have w29 := plusSlack w10 w11
  have w30 := plusSlack w12 w13
  have w31 := plusSlack w14 w15
  have w32 := plusSlack w16 w17
  have w33 := plusSlack w18 w19
  have w34 := plusSlack w20 w21
  have w35 := plusSlack w22 w23
  have w36 := plusSlack w24 w25
  have w37 := plusSlack w26 w27
  have w38 := plusSlack w28 w29
  have w39 := plusSlack w30 w31
  have w40 := plusSlack w32 w33
  have w41 := plusSlack w34 w35
  have w42 := plusSlack w36 w37
  have w43 := plusSlack w38 w39
  have w44 := plusSlack w40 w41
  have w45 := plusSlack w42 w43
  have w46 := plusSlack w44 v48
  have w47 := plusSlack w45 w46
  clear h0 v0 h1 v1 h2 v2 h3 v3 h4 v4 h5 v5 h6 v6 h7 v7 h8 v8 h9 v9 h10 v10 h11 v11 h12 v12 h13 v13 h14 v14 h15 v15 h16 v16 h17 v17 h18 v18 h19 v19 h20 v20 h21 v21 h22 v22 h23 v23 h24 v24 h25 v25 h26 v26 h27 v27 h28 v28 h29 v29 h30 v30 h31 v31 h32 v32 h33 v33 h34 v34 h35 v35 h36 v36 h37 v37 h38 v38 h39 v39 h40 v40 h41 v41 h42 v42 h43 v43 h44 v44 h45 v45 h46 v46 h47 v47 h48 v48 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46
  grind

/-- Projection of the selected 9-column inequalities. -/
theorem history9 (s : History R) (h : rows9 s) :
    101910 * s.a + 1010730 * s.theta ≤ 8116320 * s.eps + 120330 * s.b := by
  unfold rows9 at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68⟩
  have v0 := timesSlack 194070 h0
  have v1 := timesSlack 13860 h1
  have v2 := timesSlack 194070 h2
  have v3 := timesSlack 224790 h3
  have v4 := timesSlack 224790 h4
  have v5 := timesSlack 194070 h5
  have v6 := timesSlack 194070 h6
  have v7 := timesSlack 194070 h7
  have v8 := timesSlack 194070 h8
  have v9 := timesSlack 186390 h9
  have v10 := timesSlack 23040 h10
  have v11 := timesSlack 15360 h11
  have v12 := timesSlack 23040 h12
  have v13 := timesSlack 186390 h13
  have v14 := timesSlack 8960 h14
  have v15 := timesSlack 185110 h15
  have v16 := timesSlack 169110 h16
  have v17 := timesSlack 22400 h17
  have v18 := timesSlack 19200 h18
  have v19 := timesSlack 22400 h19
  have v20 := timesSlack 153750 h20
  have v21 := timesSlack 15232 h21
  have v22 := timesSlack 169878 h22
  have v23 := timesSlack 153270 h23
  have v24 := timesSlack 8352 h24
  have v25 := timesSlack 12480 h25
  have v26 := timesSlack 8352 h26
  have v27 := timesSlack 149430 h27
  have v28 := timesSlack 12753 h28
  have v29 := timesSlack 157125 h29
  have v30 := timesSlack 138750 h30
  have v31 := timesSlack 14745 h31
  have v32 := timesSlack 16560 h32
  have v33 := timesSlack 14745 h33
  have v34 := timesSlack 130110 h34
  have v35 := timesSlack 18835 h35
  have v36 := timesSlack 138290 h36
  have v37 := timesSlack 122880 h37
  have v38 := timesSlack 14950 h38
  have v39 := timesSlack 15180 h39
  have v40 := timesSlack 14950 h40
  have v41 := timesSlack 76650 h41
  have v42 := timesSlack 45770 h42
  have v43 := timesSlack 92520 h43
  have v44 := timesSlack 46260 h44
  have v45 := timesSlack 23130 h45
  have v46 := timesSlack 92520 h46
  have v47 := timesSlack 38310 h47
  have v48 := timesSlack 23130 h48
  have v49 := timesSlack 178710 h49
  have v50 := timesSlack 167190 h50
  have v51 := timesSlack 141270 h51
  have v52 := timesSlack 132870 h52
  have v53 := timesSlack 114930 h53
  have v54 := timesSlack 91830 h54
  have v55 := timesSlack 23130 h55
  have v56 := timesSlack 224790 h56
  have v57 := timesSlack 178710 h57
  have v58 := timesSlack 167190 h58
  have v59 := timesSlack 141270 h59
  have v60 := timesSlack 132870 h60
  have v61 := timesSlack 114930 h61
  have v62 := timesSlack 53520 h62
  have v63 := timesSlack 15360 h63
  have v64 := timesSlack 3840 h64
  have v65 := timesSlack 8640 h65
  have v66 := timesSlack 7920 h66
  have v67 := timesSlack 7260 h67
  have v68 := timesSlack 15870 h68
  have w0 := plusSlack v0 v1
  have w1 := plusSlack v2 v3
  have w2 := plusSlack v4 v5
  have w3 := plusSlack v6 v7
  have w4 := plusSlack v8 v9
  have w5 := plusSlack v10 v11
  have w6 := plusSlack v12 v13
  have w7 := plusSlack v14 v15
  have w8 := plusSlack v16 v17
  have w9 := plusSlack v18 v19
  have w10 := plusSlack v20 v21
  have w11 := plusSlack v22 v23
  have w12 := plusSlack v24 v25
  have w13 := plusSlack v26 v27
  have w14 := plusSlack v28 v29
  have w15 := plusSlack v30 v31
  have w16 := plusSlack v32 v33
  have w17 := plusSlack v34 v35
  have w18 := plusSlack v36 v37
  have w19 := plusSlack v38 v39
  have w20 := plusSlack v40 v41
  have w21 := plusSlack v42 v43
  have w22 := plusSlack v44 v45
  have w23 := plusSlack v46 v47
  have w24 := plusSlack v48 v49
  have w25 := plusSlack v50 v51
  have w26 := plusSlack v52 v53
  have w27 := plusSlack v54 v55
  have w28 := plusSlack v56 v57
  have w29 := plusSlack v58 v59
  have w30 := plusSlack v60 v61
  have w31 := plusSlack v62 v63
  have w32 := plusSlack v64 v65
  have w33 := plusSlack v66 v67
  have w34 := plusSlack w0 w1
  have w35 := plusSlack w2 w3
  have w36 := plusSlack w4 w5
  have w37 := plusSlack w6 w7
  have w38 := plusSlack w8 w9
  have w39 := plusSlack w10 w11
  have w40 := plusSlack w12 w13
  have w41 := plusSlack w14 w15
  have w42 := plusSlack w16 w17
  have w43 := plusSlack w18 w19
  have w44 := plusSlack w20 w21
  have w45 := plusSlack w22 w23
  have w46 := plusSlack w24 w25
  have w47 := plusSlack w26 w27
  have w48 := plusSlack w28 w29
  have w49 := plusSlack w30 w31
  have w50 := plusSlack w32 w33
  have w51 := plusSlack w34 w35
  have w52 := plusSlack w36 w37
  have w53 := plusSlack w38 w39
  have w54 := plusSlack w40 w41
  have w55 := plusSlack w42 w43
  have w56 := plusSlack w44 w45
  have w57 := plusSlack w46 w47
  have w58 := plusSlack w48 w49
  have w59 := plusSlack w50 v68
  have w60 := plusSlack w51 w52
  have w61 := plusSlack w53 w54
  have w62 := plusSlack w55 w56
  have w63 := plusSlack w57 w58
  have w64 := plusSlack w60 w61
  have w65 := plusSlack w62 w63
  have w66 := plusSlack w64 w65
  have w67 := plusSlack w66 w59
  clear h0 v0 h1 v1 h2 v2 h3 v3 h4 v4 h5 v5 h6 v6 h7 v7 h8 v8 h9 v9 h10 v10 h11 v11 h12 v12 h13 v13 h14 v14 h15 v15 h16 v16 h17 v17 h18 v18 h19 v19 h20 v20 h21 v21 h22 v22 h23 v23 h24 v24 h25 v25 h26 v26 h27 v27 h28 v28 h29 v29 h30 v30 h31 v31 h32 v32 h33 v33 h34 v34 h35 v35 h36 v36 h37 v37 h38 v38 h39 v39 h40 v40 h41 v41 h42 v42 h43 v43 h44 v44 h45 v45 h46 v46 h47 v47 h48 v48 h49 v49 h50 v50 h51 v51 h52 v52 h53 v53 h54 v54 h55 v55 h56 v56 h57 v57 h58 v58 h59 v59 h60 v60 h61 v61 h62 v62 h63 v63 h64 v64 h65 v65 h66 v66 h67 v67 h68 v68 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 w50 w51 w52 w53 w54 w55 w56 w57 w58 w59 w60 w61 w62 w63 w64 w65 w66
  grind

end Ingleton
