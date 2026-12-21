import BroadLoss

open MeasureTheory Set
namespace OPN

noncomputable def weightedCount (s : Finset ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ s, (Ioi (p:ℝ)).indicator (fun x : ℝ => (x^2)⁻¹) t

theorem weightedCount_eq_card (s : Finset ℕ) (t : ℝ) :
    weightedCount s t = ((s.filter (fun p : ℕ => (p:ℝ)<t)).card:ℝ)*(t^2)⁻¹ := by
  classical
  unfold weightedCount
  simp only [Set.indicator,Set.mem_Ioi]
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul]

/-- A finite-window estimate converts an integrated envelope and an
endpoint bound into an upper bound on the actual sum of reciprocals. -/
theorem window_bound {Y B area edge : ℝ} (s : Finset ℕ) (hy : 0 < Y)
    (hmin : ∀ p ∈ s, Y ≤ p) (hmax : ∀ p ∈ s, (p:ℝ) ≤ B) (hYB : Y ≤ B)
    (f : ℝ → ℝ) (hf : IntegrableOn f (Ioc Y B))
    (hc : ∀ t ∈ Ioc Y B, weightedCount s t ≤ f t)
    (ha : (∫ t in Ioc Y B, f t) ≤ area)
    (he : (s.card:ℝ)*B⁻¹ ≤ edge) :
    (∑ p ∈ s, (p:ℝ)⁻¹) ≤ area+edge := by
  rw [reciprocal_window s hy hmin hmax hYB]
  have hi := (step_count_integrable s hy hmin).mono_set
    (show Ioc Y B ⊆ Ioi Y from fun _ h => h.1)
  have hb := setIntegral_mono_on hi hf measurableSet_Ioc hc
  linarith only [hb,ha,he]

theorem shifted_log_window {Y B h d : ℝ} (hY : 0 < Y)
    (hYB : Y ≤ B) (hh : 0 < Real.log Y+h) (hd : 1 < d) :
    (∫ t in Ioc Y B, t⁻¹*(Real.log t+h)^(-d)) =
      ((Real.log Y+h)^(1-d)-(Real.log B+h)^(1-d))/(d-1) := by
  let f := fun t : ℝ => t⁻¹*(Real.log t+h)^(-d)
  have hI := shifted_log_tail_integrable hY hh hd
  have hEq : Ioc Y B ∪ Ioi B = Ioi Y := by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hYB.trans_lt h
    · intro h
      by_cases hb : t ≤ B
      · exact Or.inl ⟨h,hb⟩
      · exact Or.inr (lt_of_not_ge hb)
  have hdis : Disjoint (Ioc Y B) (Ioi B) := by
    rw [Set.disjoint_left]
    exact fun _ h h' => not_lt_of_ge h.2 h'
  have hsplit := setIntegral_union hdis measurableSet_Ioi
    (hI.mono_set (fun _ h => h.1)) (hI.mono_set (Ioi_subset_Ioi hYB))
  have hB := hY.trans_le hYB
  have hBh := hh.trans_le (add_le_add_left (Real.log_le_log hY hYB) h)
  rw [hEq,shifted_log_tail hY hh hd,shifted_log_tail hB hBh hd] at hsplit
  rw [sub_div]
  linarith only [hsplit] 

/-- Rounding two power evaluations in opposite directions bounds
the area on a single grid interval. -/
theorem interval_area_bracket {a b A B d C : ℝ}
    (ha : a^(1-d) ≤ A) (hb : B ≤ b^(1-d)) (hd : 1 < d) (hC : 0 ≤ C) :
    C*((a^(1-d)-b^(1-d))/(d-1)) ≤ C*((A-B)/(d-1)) := by
  apply mul_le_mul_of_nonneg_left _ hC
  exact div_le_div_of_nonneg_right (sub_le_sub ha hb) (sub_nonneg.mpr hd.le)

#print axioms window_bound
#print axioms shifted_log_window
#print axioms interval_area_bracket
end OPN

namespace NewBounds

theorem trace_prefix {n : ℕ} (hn : n<311) : prefixOK computedTrace n = true := by
  have h := checked_trace
  change (finalCheck computedTrace && computedTrace.grid[0]! == 50500 &&
    (List.range 3).all (fun i => (computedTrace.bounds[i]!)[0]! == 0 &&
      (computedTrace.integrals[i]!)[0]! == 0) &&
    (List.range 311).all (prefixOK computedTrace)) = true at h
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 n (List.mem_range.mpr hn)

theorem trace_grid {n : ℕ} (hn : n<311) :
    computedTrace.grid[n]! < computedTrace.grid[n+1]! ∧
    computedTrace.grid[n+1]! - 4*U < 2*computedTrace.grid[n]! := by
  have h := trace_prefix hn
  unfold prefixOK at h
  dsimp only at h
  have ⟨h,h2⟩ := Bool.and_eq_true_iff.mp h
  have ⟨_,h1⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true h1,of_decide_eq_true h2⟩

theorem trace_row {i n : ℕ} (hi : i<3) (hn : n<311) :
    let int := computedTrace.integrals[i]!
    let s := computedTrace.bounds[i]!
    let k := int[n]!+integralPart computedTrace 3 i n+integralPart computedTrace 5 i n
    let e := endpointPart computedTrace 3 i n+endpointPart computedTrace 5 i n
    int[n+1]! = k ∧ s[n+1]! = max s[n]! (k+e+ceil (rat D*(eps+err))) ∧
    goodPower (computedTrace.grid[n]!+broadH 3 i) = true ∧
    goodPower (computedTrace.grid[n+1]!+broadH 3 i) = true ∧
    goodPower (computedTrace.grid[n]!+broadH 5 i) = true ∧
    goodPower (computedTrace.grid[n+1]!+broadH 5 i) = true := by
  have h := trace_prefix hn
  unfold prefixOK at h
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

theorem goodPower_bounds {x : ℕ} (hx : 0<x) (h : goodPower x = true) :
    (power x:ℝ)/D ≤ ((x:ℝ)/U)^(-(199/200):ℝ) ∧
      ((x:ℝ)/U)^(-(199/200):ℝ) < ((power x:ℝ)+1)/D :=
  OPNTable.inverse_power_bracket hx (of_decide_eq_true h).1 (of_decide_eq_true h).2

/-- This interface exposes only the analytic one-step bridge. The grid
size, earlier-index causality and loss bounds are all checked separately. -/
theorem bounds_by_311_steps (A : Fin 3 → ℕ → ℝ)
    (h₀ : ∀ m, A m 0 ≤ (((computedTrace.bounds[m.val]!)[0]! : ℕ):ℝ)/D)
    (hstep : ∀ n < 311, (∀ m k, k ≤ n → A m k ≤
      (((computedTrace.bounds[m.val]!)[k]! : ℕ):ℝ)/D) →
      ∀ m, A m (n+1) ≤ (((computedTrace.bounds[m.val]!)[n+1]! : ℕ):ℝ)/D) :
    ∀ m n, n ≤ 311 → A m n ≤ (((computedTrace.bounds[m.val]!)[n]! : ℕ):ℝ)/D :=
  OPN.causal_induction A _ 311 h₀ hstep

#print axioms trace_row
#print axioms trace_grid
#print axioms goodPower_bounds
#print axioms bounds_by_311_steps
end NewBounds

namespace NewBounds

/-- Once each slice has supplied its integral and endpoint estimates,
the exact checked row update bounds every cumulative estimate. -/
theorem trace_induction_from_estimates
    (A I : Fin 3 → ℕ → ℝ) (E : Fin 3 → ℕ → ℝ) (B : ℝ)
    (hA0 : ∀ m, A m 0 ≤ (((computedTrace.bounds[m.val]!)[0]! : ℕ):ℝ)/D)
    (hI0 : ∀ m, I m 0 ≤ (((computedTrace.integrals[m.val]!)[0]! : ℕ):ℝ)/D)
    (hB : B ≤ (ceil (rat D*(eps+err)):ℝ)/D)
    (hstep : ∀ n < 311,
      (∀ m k, k ≤ n → A m k ≤ (((computedTrace.bounds[m.val]!)[k]! : ℕ):ℝ)/D) →
      ∀ m,
        I m (n+1) - I m n ≤
          ((integralPart computedTrace 3 m.val n:ℝ)+integralPart computedTrace 5 m.val n)/D ∧
        E m (n+1) ≤
          ((endpointPart computedTrace 3 m.val n:ℝ)+endpointPart computedTrace 5 m.val n)/D ∧
        A m (n+1) ≤ I m (n+1)+E m (n+1)+B) :
    ∀ m n, n ≤ 311 →
      A m n ≤ (((computedTrace.bounds[m.val]!)[n]! : ℕ):ℝ)/D ∧
      I m n ≤ (((computedTrace.integrals[m.val]!)[n]! : ℕ):ℝ)/D := by
  intro m n
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    intro hn
    cases n with
    | zero => exact ⟨hA0 m,hI0 m⟩
    | succ n =>
      have hn' : n<311 := by omega
      have ⟨hI,hE,hA⟩ := hstep n hn' (fun m k hk => (ih k (by omega) m (by omega)).1) m
      have ⟨hi,ha,_⟩ := trace_row m.isLt hn'
      have hIprev := (ih n (by omega) m (by omega)).2
      have hInew : I m (n+1) ≤ (((computedTrace.integrals[m.val]!)[n+1]! : ℕ):ℝ)/D := by
        rw [hi,Nat.cast_add,Nat.cast_add,add_div,add_div]
        rw [add_div] at hI
        linarith only [hI,hIprev]
      refine ⟨?_,hInew⟩
      rw [ha]
      have hmax : (((computedTrace.integrals[m.val]!)[n+1]! +
          (endpointPart computedTrace 3 m.val n+endpointPart computedTrace 5 m.val n) +
          ceil (rat D*(eps+err)) : ℕ):ℝ)/D ≤
        ((max (computedTrace.bounds[m.val]!)[n]!
          ((computedTrace.integrals[m.val]!)[n+1]!+
            (endpointPart computedTrace 3 m.val n+endpointPart computedTrace 5 m.val n)+
            ceil (rat D*(eps+err))) : ℕ):ℝ)/D := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast le_max_right _ _
      rw [← hi]
      apply le_trans _ hmax
      push_cast
      simp only [add_div] at *
      linarith only [hA,hInew,hE,hB]

#print axioms trace_induction_from_estimates
end NewBounds
