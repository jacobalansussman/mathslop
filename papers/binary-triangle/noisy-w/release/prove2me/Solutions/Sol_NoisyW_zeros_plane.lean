import Std

open Lean.Grind Std
variable {K I J : Type} [Lean.Grind.CommRing K]

theorem solution (f : (I → Bool) → (J → Bool) → K)
    (a b c e : K) (hn : a + b + c + e = 1)
    (hc : ∃ r : K, r * c = 1) (he : ∃ r : K, r * (c + e) = 1)
    (h : ∀ s t, a * f (fun _ => false) (fun _ => true) +
      b * f (fun _ => true) (fun _ => false) + c * f s t +
      e * f s (fun _ => true) = 0) :
    ∀ s t, f s t = 0 := by
  obtain ⟨r, hr⟩ := hc
  obtain ⟨q, hq⟩ := he
  have ht : ∀ s t, f s t = f s (fun _ => true) := by
    intro s t
    have x := h s t
    have y := h s (fun _ => true)
    have z : c * f s t = c * f s (fun _ => true) := by grind
    calc
      f s t = r * (c * f s t) := by rw [← Semiring.mul_assoc, hr]; grind
      _ = r * (c * f s (fun _ => true)) := by rw [z]
      _ = _ := by rw [← Semiring.mul_assoc, hr]; grind
  have hs : ∀ s, f s (fun _ => true) = f (fun _ => false) (fun _ => true) := by
    intro s
    have x := h s (fun _ => true)
    have y := h (fun _ => false) (fun _ => true)
    have z : (c+e) * f s (fun _ => true) =
        (c+e) * f (fun _ => false) (fun _ => true) := by grind
    calc
      f s (fun _ => true) = q * ((c+e) * f s (fun _ => true)) := by
        rw [← Semiring.mul_assoc, hq]; grind
      _ = q * ((c+e) * f (fun _ => false) (fun _ => true)) := by rw [z]
      _ = _ := by rw [← Semiring.mul_assoc, hq]; grind
  intro s t
  rw [ht s t, hs s]
  have x := h (fun _ => false) (fun _ => true)
  rw [ht (fun _ => true) (fun _ => false), hs (fun _ => true)] at x
  have y := congrArg (fun z => z * f (fun _ => false) (fun _ => true)) hn
  grind
