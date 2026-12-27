import Std

open Lean.Grind Std
variable {K I J : Type} [Lean.Grind.CommRing K]

theorem solution (f : (I → Bool) → (J → Bool) → K)
    (d : K) (hd : ∃ r : K, r * d = 1)
    (h : ∀ s t, (1 - d) * f (fun _ => false) (fun _ => false) + d * f s t = 0) :
    ∀ s t, f s t = 0 := by
  obtain ⟨r, hr⟩ := hd
  have h0 := h (fun _ => false) (fun _ => false)
  have hz : f (fun _ => false) (fun _ => false) = 0 := by grind
  intro s t
  have ht := h s t
  have hd0 : d * f s t = 0 := by grind
  calc
    f s t = (r * d) * f s t := by rw [hr]; grind
    _ = r * (d * f s t) := by grind
    _ = 0 := by rw [hd0]; grind
