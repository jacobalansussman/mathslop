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
  sorry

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
  sorry

end
end NoisyW
