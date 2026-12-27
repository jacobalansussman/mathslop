module
public import Std

/-!
# Forced zero rows in conditional square certificates

This file states the algebraic obstruction in Proposition 6.1 of the noisy W
paper. A row is a function of a pair of binary strings. A sharp certificate
forces zero conditional mean on every active environment. These theorems
identify two classes of conditional laws that already force an entire row
to vanish. They do not assert the computer-assisted visibility bound.
-/

open Lean.Grind
namespace NoisyW
public section
variable {K I J : Type} [CommRing K]

/-- In the all-one plane the column is a fixed zero pair with mass 1-d,
and is the arbitrary pair (s,t) with mass d. The mass d is a unit. -/
theorem ones_plane (f : (I → Bool) → (J → Bool) → K)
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

/-- In the all-zero plane two constant types have masses a,b. The other
types (s,t) and (s,1) have masses c,e. The two variable coefficients needed
for interpolation are units. Both constant pins yield these same equations. -/
theorem zeros_plane (f : (I → Bool) → (J → Bool) → K)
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

end
end NoisyW
