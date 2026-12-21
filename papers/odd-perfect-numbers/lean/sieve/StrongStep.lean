import StrongLoss
import BroadStep

open MeasureTheory Set


namespace NewBounds

theorem strong_trace_prefix {n : ℕ} (hn : n<311) : strong_prefixOK strong_computedTrace n = true := by
  have h := strong_checked_trace
  change (strong_finalCheck strong_computedTrace && strong_computedTrace.grid[0]! == 50656 &&
    (List.range 3).all (fun i => (strong_computedTrace.bounds[i]!)[0]! == 0 &&
      (strong_computedTrace.integrals[i]!)[0]! == 0) &&
    (List.range 311).all (strong_prefixOK strong_computedTrace)) = true at h
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 n (List.mem_range.mpr hn)

theorem strong_trace_grid {n : ℕ} (hn : n<311) :
    strong_computedTrace.grid[n]! < strong_computedTrace.grid[n+1]! ∧
    strong_computedTrace.grid[n+1]! - 4*U < 2*strong_computedTrace.grid[n]! := by
  have h := strong_trace_prefix hn
  unfold strong_prefixOK at h
  dsimp only at h
  have ⟨h,h2⟩ := Bool.and_eq_true_iff.mp h
  have ⟨_,h1⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true h1,of_decide_eq_true h2⟩

theorem strong_trace_row {i n : ℕ} (hi : i<3) (hn : n<311) :
    let int := strong_computedTrace.integrals[i]!
    let s := strong_computedTrace.bounds[i]!
    let k := int[n]!+strong_integralPart strong_computedTrace 3 i n+strong_integralPart strong_computedTrace 5 i n
    let e := strong_endpointPart strong_computedTrace 3 i n+strong_endpointPart strong_computedTrace 5 i n
    int[n+1]! = k ∧ s[n+1]! = max s[n]! (k+e+ceil (rat D*(3/1000+err))) ∧
    strong_goodPower (strong_computedTrace.grid[n]!+strong_broadH 3 i) = true ∧
    strong_goodPower (strong_computedTrace.grid[n+1]!+strong_broadH 3 i) = true ∧
    strong_goodPower (strong_computedTrace.grid[n]!+strong_broadH 5 i) = true ∧
    strong_goodPower (strong_computedTrace.grid[n+1]!+strong_broadH 5 i) = true := by
  have h := strong_trace_prefix hn
  unfold strong_prefixOK at h
  dsimp only at h
  have ⟨h,_⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h,_⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h,_⟩ := Bool.and_eq_true_iff.mp h
  have ⟨_,h⟩ := Bool.and_eq_true_iff.mp h
  have h := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have ⟨h,h6⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h,h5⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h,h4⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h,h3⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨eq_of_beq h1,eq_of_beq h2,h3,h4,h5,h6⟩

theorem strong_goodPower_bounds {x : ℕ} (hx : 0<x) (h : strong_goodPower x = true) :
    (power x:ℝ)/D ≤ ((x:ℝ)/U)^(-(199/200):ℝ) ∧
      ((x:ℝ)/U)^(-(199/200):ℝ) < ((power x:ℝ)+1)/D :=
  OPNTable.inverse_power_bracket hx (of_decide_eq_true h).1 (of_decide_eq_true h).2

/-- This interface exposes only the analytic one-step bridge. The grid
size, earlier-index causality and loss bounds are all checked separately. -/
theorem strong_bounds_by_311_steps (A : Fin 3 → ℕ → ℝ)
    (h₀ : ∀ m, A m 0 ≤ (((strong_computedTrace.bounds[m.val]!)[0]! : ℕ):ℝ)/D)
    (hstep : ∀ n < 311, (∀ m k, k ≤ n → A m k ≤
      (((strong_computedTrace.bounds[m.val]!)[k]! : ℕ):ℝ)/D) →
      ∀ m, A m (n+1) ≤ (((strong_computedTrace.bounds[m.val]!)[n+1]! : ℕ):ℝ)/D) :
    ∀ m n, n ≤ 311 → A m n ≤ (((strong_computedTrace.bounds[m.val]!)[n]! : ℕ):ℝ)/D :=
  OPN.causal_induction A _ 311 h₀ hstep

#print axioms strong_trace_row
#print axioms strong_trace_grid
#print axioms strong_goodPower_bounds
#print axioms strong_bounds_by_311_steps
end NewBounds

namespace NewBounds

/-- Once each slice has supplied its integral and endpoint estimates,
the exact checked row update bounds every cumulative estimate. -/
theorem strong_trace_induction_from_estimates
    (A I : Fin 3 → ℕ → ℝ) (E : Fin 3 → ℕ → ℝ) (B : ℝ)
    (hA0 : ∀ m, A m 0 ≤ (((strong_computedTrace.bounds[m.val]!)[0]! : ℕ):ℝ)/D)
    (hI0 : ∀ m, I m 0 ≤ (((strong_computedTrace.integrals[m.val]!)[0]! : ℕ):ℝ)/D)
    (hB : B ≤ (ceil (rat D*(3/1000+err)):ℝ)/D)
    (hstep : ∀ n < 311,
      (∀ m k, k ≤ n → A m k ≤ (((strong_computedTrace.bounds[m.val]!)[k]! : ℕ):ℝ)/D) →
      ∀ m,
        I m (n+1) - I m n ≤
          ((strong_integralPart strong_computedTrace 3 m.val n:ℝ)+strong_integralPart strong_computedTrace 5 m.val n)/D ∧
        E m (n+1) ≤
          ((strong_endpointPart strong_computedTrace 3 m.val n:ℝ)+strong_endpointPart strong_computedTrace 5 m.val n)/D ∧
        A m (n+1) ≤ I m (n+1)+E m (n+1)+B) :
    ∀ m n, n ≤ 311 →
      A m n ≤ (((strong_computedTrace.bounds[m.val]!)[n]! : ℕ):ℝ)/D ∧
      I m n ≤ (((strong_computedTrace.integrals[m.val]!)[n]! : ℕ):ℝ)/D := by
  intro m n
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    intro hn
    cases n with
    | zero => exact ⟨hA0 m,hI0 m⟩
    | succ n =>
      have hn' : n<311 := by omega
      have ⟨hI,hE,hA⟩ := hstep n hn' (fun m k hk => (ih k (by omega) m (by omega)).1) m
      have ⟨hi,ha,_⟩ := strong_trace_row m.isLt hn'
      have hIprev := (ih n (by omega) m (by omega)).2
      have hInew : I m (n+1) ≤ (((strong_computedTrace.integrals[m.val]!)[n+1]! : ℕ):ℝ)/D := by
        rw [hi,Nat.cast_add,Nat.cast_add,add_div,add_div]
        rw [add_div] at hI
        linarith only [hI,hIprev]
      refine ⟨?_,hInew⟩
      rw [ha]
      have hmax : (((strong_computedTrace.integrals[m.val]!)[n+1]! +
          (strong_endpointPart strong_computedTrace 3 m.val n+strong_endpointPart strong_computedTrace 5 m.val n) +
          ceil (rat D*(3/1000+err)) : ℕ):ℝ)/D ≤
        ((max (strong_computedTrace.bounds[m.val]!)[n]!
          ((strong_computedTrace.integrals[m.val]!)[n+1]!+
            (strong_endpointPart strong_computedTrace 3 m.val n+strong_endpointPart strong_computedTrace 5 m.val n)+
            ceil (rat D*(3/1000+err))) : ℕ):ℝ)/D := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast le_max_right _ _
      rw [← hi]
      apply le_trans _ hmax
      push_cast
      simp only [add_div] at *
      linarith only [hA,hInew,hE,hB]

#print axioms strong_trace_induction_from_estimates
end NewBounds
