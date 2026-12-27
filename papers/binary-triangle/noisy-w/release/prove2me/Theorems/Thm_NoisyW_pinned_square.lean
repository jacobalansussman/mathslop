import Std

open Lean.Grind Std
variable {K I J : Type} [Lean.Grind.CommRing K]
variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

theorem NoisyW.pinned_square {V : Type} (Q : (V → K) → K)
    (pos : ∀ f : V → K, (∀ v, 0 ≤ f v) → 0 ≤ Q f)
    (left : ∀ a (f : V → K), Q (fun v => a * f v) = a * Q f)
    (right : ∀ (f : V → K) a, Q (fun v => f v * a) = Q f * a)
    (F : V → V → K) :
    0 ≤ Q (fun c => Q (fun u => Q (fun v => F c u * F c v))) := by sorry
