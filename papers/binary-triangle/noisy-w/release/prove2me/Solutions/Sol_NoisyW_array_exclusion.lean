import Std

open Lean.Grind Std
variable {K I J : Type} [Lean.Grind.CommRing K]
variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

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

theorem solution {W P T R V H : Type}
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
