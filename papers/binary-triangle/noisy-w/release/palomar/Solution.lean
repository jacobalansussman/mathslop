module
public import Std

/-!
# Forced zero rows in conditional square certificates

This file covers the pinned square, array test and algebraic obstruction in Proposition 6.1 of the noisy W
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

open Std
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- A pin selects the test before the two fresh draws. Q is integration
against the common conditional column law at a fixed environment. -/
theorem pinned_square {V : Type} (Q : (V → K) → K)
    (pos : ∀ f : V → K, (∀ v, 0 ≤ f v) → 0 ≤ Q f)
    (left : ∀ a (f : V → K), Q (fun v => a * f v) = a * Q f)
    (right : ∀ (f : V → K) a, Q (fun v => f v * a) = Q f * a)
    (F : V → V → K) :
    0 ≤ Q (fun c => Q (fun u => Q (fun v => F c u * F c v))) := by
  apply pos
  intro c
  simp only [left, right]
  have h : 0 ≤ (Q (F c)) ^ 2 := OrderedRing.sq_nonneg
  grind

/-- Soundness of the finite-array test. W is an array, P and T respectively
the pivot and its disjoint observations, R a frame, V a column, H a hidden
environment. E integrates the array, mu the pivot, M the hidden environment
and Q the common conditional column law. The hypotheses 'disjoint' and 'iid'
are joint-law identities for all test functions. L and G may repeat terms,
so different rows and relabelings need no independence from each other.
A pointwise strict margin on the sum contradicts these joint laws. -/
theorem array_exclusion {W P T R V H : Type}
    (E : (W → K) → K) (mu : I → (P → K) → K)
    (M : J → (H → K) → K) (Q : J → H → (V → K) → K)
    (pivot : I → W → P) (ctx : I → W → T)
    (frame : J → W → R) (pin u v : J → W → V) (observe : J → H → R)
    (unitE : ∀ a, E (fun _ => a) = a)
    (plus : ∀ a b : W → K, E (fun w => a w + b w) = E a + E b)
    (mono : ∀ a b : W → K, (∀ w, a w ≤ b w) → E a ≤ E b)
    (posM : ∀ j (f : H → K), (∀ h, 0 ≤ f h) → 0 ≤ M j f)
    (posQ : ∀ j h (f : V → K), (∀ x, 0 ≤ f x) → 0 ≤ Q j h f)
    (left : ∀ j h a (f : V → K), Q j h (fun x => a * f x) = a * Q j h f)
    (right : ∀ j h (f : V → K) a, Q j h (fun x => f x * a) = Q j h f * a)
    (disjoint : ∀ i (f : T → P → K),
      E (fun w => f (ctx i w) (pivot i w)) =
      E (fun w => mu i (f (ctx i w))))
    (iid : ∀ j (f : R → V → V → V → K),
      E (fun w => f (frame j w) (pin j w) (u j w) (v j w)) =
      M j (fun h => Q j h (fun c => Q j h (fun x =>
        Q j h (fun y => f (observe j h) c x y)))))
    (L : List I) (G : List J) (A : I → T → P → K) (F : J → R → V → V → K)
    (bound : K) (negative : bound < 0)
    (certificate : ∀ w,
      (L.map (fun i => A i (ctx i w) (pivot i w))).sum +
      (G.map (fun j => F j (frame j w) (pin j w) (u j w) *
        F j (frame j w) (pin j w) (v j w))).sum ≤
      bound + (L.map (fun i => mu i (A i (ctx i w)))).sum) :
    False := by
  let a := fun (i : I) (w : W) => A i (ctx i w) (pivot i w)
  let b := fun (i : I) (w : W) => mu i (A i (ctx i w))
  let g := fun (j : J) (w : W) =>
    F j (frame j w) (pin j w) (u j w) * F j (frame j w) (pin j w) (v j w)
  have single : ∀ j, 0 ≤ E (g j) := by
    intro j
    have h := iid j (fun r c x y => F j r c x * F j r c y)
    unfold g
    rw [h]
    apply posM
    intro env
    exact pinned_square (Q j env) (posQ j env) (left j env) (right j env)
      (F j (observe j env))
  have leq : ∀ l : List I,
      E (fun w => (l.map fun i => a i w).sum) =
      E (fun w => (l.map fun i => b i w).sum) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [plus, plus, ih]
      exact congrArg (fun t => t + E (fun w => (l.map fun k => b k w).sum))
        (disjoint i (A i))
  have ge : ∀ l : List J, 0 ≤ E (fun w => (l.map fun j => g j w).sum) := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil, unitE]; exact Std.le_refl _
    | cons j l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [plus]
      have h := single j
      exact (show ∀ x y : K, 0 ≤ x → 0 ≤ y → 0 ≤ x + y by grind) _ _ h ih
  have ht := mono
    (fun w => (L.map fun i => a i w).sum + (G.map fun j => g j w).sum)
    (fun w => bound + (L.map fun i => b i w).sum) certificate
  rw [plus, plus, unitE, leq L] at ht
  have impossible : ∀ x y z : K, z < 0 → 0 ≤ y → x + y ≤ z + x → False := by grind
  exact impossible _ _ _ negative (ge G) ht

end
end NoisyW
