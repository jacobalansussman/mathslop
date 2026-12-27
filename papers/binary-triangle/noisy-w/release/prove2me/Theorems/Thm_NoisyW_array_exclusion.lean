import Std

open Lean.Grind Std
variable {K I J : Type} [Lean.Grind.CommRing K]
variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

theorem NoisyW.array_exclusion {W P T R V H : Type}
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
    False := by sorry
