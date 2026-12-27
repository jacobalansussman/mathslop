import Std

open Lean.Grind Std
variable {K I J : Type} [Lean.Grind.CommRing K]

theorem NoisyW.zeros_plane (f : (I → Bool) → (J → Bool) → K)
    (a b c e : K) (hn : a + b + c + e = 1)
    (hc : ∃ r : K, r * c = 1) (he : ∃ r : K, r * (c + e) = 1)
    (h : ∀ s t, a * f (fun _ => false) (fun _ => true) +
      b * f (fun _ => true) (fun _ => false) + c * f s t +
      e * f s (fun _ => true) = 0) :
    ∀ s t, f s t = 0 := by sorry
