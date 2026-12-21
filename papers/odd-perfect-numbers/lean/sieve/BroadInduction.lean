import RestrictedEndToEnd
import NewCertificate

namespace OPN

/-- The discrete Abel identity. A weight for a partial last bin is
included in full, then set to zero beyond the last covered bin. -/
theorem weighted_bins_abel (w S : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, w k*(S (k+1)-S k)) =
      (∑ k ∈ Finset.range n, (w k-w (k+1))*S (k+1)) +
        w n*S n-w 0*S 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
    ring

/-- Only cumulative upper bounds are needed, because the coefficient
of each cumulative mass after summation by parts is nonnegative. -/
theorem weighted_bins_from_cumulative (w A S : ℕ → ℝ) (n : ℕ)
    (hA : A 0=0) (hS : S 0=0) (hw : w n=0)
    (hmono : ∀ k < n, w (k+1) ≤ w k)
    (hbound : ∀ i ≤ n, A i ≤ S i) :
    (∑ k ∈ Finset.range n, w k*(A (k+1)-A k)) ≤
      ∑ k ∈ Finset.range n, w k*(S (k+1)-S k) := by
  rw [weighted_bins_abel,weighted_bins_abel,hA,hS,hw]
  simp only [zero_mul,mul_zero,add_zero,sub_zero]
  exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (hbound _ (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
    (sub_nonneg.mpr (hmono k (Finset.mem_range.mp hk)))

/-- The integer grid uses upward rounding. The cutoff for the new
interval is behind its left edge, so its loss needs only earlier bins. -/
theorem broad_grid_causality {a : ℕ} (ha : 50500 ≤ a) :
    a < NewBounds.up (104*a) 100 ∧ NewBounds.up (104*a) 100-4000 < 2*a := by
  unfold NewBounds.up
  omega

/-- Induction over the grid. A one-step inequality may read bounds at
every earlier index, with no look-ahead to the endpoint being proved. -/
theorem causal_induction {ι : Type*} (A S : ι → ℕ → ℝ) (n : ℕ)
    (h0 : ∀ m, A m 0 ≤ S m 0)
    (hstep : ∀ i < n, (∀ m k, k ≤ i → A m k ≤ S m k) → ∀ m, A m (i+1) ≤ S m (i+1)) :
    ∀ m i, i ≤ n → A m i ≤ S m i := by
  intro m i
  induction i using Nat.strong_induction_on generalizing m with
  | ind i ih =>
    intro hin
    cases i with
    | zero => exact h0 m
    | succ i =>
      exact hstep i (Nat.lt_of_succ_le hin)
        (fun m k hki => ih k (by omega) m (by omega)) m

theorem broad_weight_mono {V b y z : ℝ} (hden : 0 < V+b)
    (hzy : y ≤ z) (hz : 0 ≤ V-z+b+4) :
    let W := fun x : ℝ =>
      let R := (V-x+b+4)/(V+b)
      R*(1+199*R)/200
    W z ≤ W y := by
  dsimp only
  have h := div_le_div_of_nonneg_right (show V-z+b+4 ≤ V-y+b+4 by linarith) hden.le
  have h0 : 0 ≤ (V-z+b+4)/(V+b) := div_nonneg hz hden.le
  have ha := mul_le_mul h
    (show 1+199*((V-z+b+4)/(V+b)) ≤ 1+199*((V-y+b+4)/(V+b)) by linarith)
    (by linarith) (h0.trans h)
  exact div_le_div_of_nonneg_right ha (by norm_num)

#print axioms weighted_bins_from_cumulative
#print axioms broad_grid_causality
#print axioms causal_induction
#print axioms broad_weight_mono
end OPN

open MeasureTheory Set
namespace OPN

/-- Exact finite-window partial summation with an endpoint mass term. -/
theorem reciprocal_window {Y B : ℝ} (s : Finset ℕ)
    (hy : 0 < Y) (hmin : ∀ p ∈ s, Y ≤ p) (hmax : ∀ p ∈ s, (p:ℝ) ≤ B)
    (hYB : Y ≤ B) :
    (∑ p ∈ s, (p:ℝ)⁻¹) =
      (∫ t in Ioc Y B, ∑ p ∈ s, (Ioi (p:ℝ)).indicator (fun x : ℝ => (x^2)⁻¹) t)
        + (s.card:ℝ)*B⁻¹ := by
  classical
  have hI := step_count_integrable s hy hmin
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
  have hb0 := hy.trans_le hYB
  have hsplit := setIntegral_union hdis measurableSet_Ioi
    (hI.mono_set (fun _ h => h.1)) (hI.mono_set (Ioi_subset_Ioi hYB))
  rw [hEq] at hsplit
  rw [reciprocal_sum_eq_count_integral s hy hmin,hsplit]
  congr 1
  calc
    _ = ∫ t in Ioi B, (s.card:ℝ)*(t^2)⁻¹ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change (∑ p ∈ s, (Ioi (p:ℝ)).indicator (fun x : ℝ => (x^2)⁻¹) t) = (s.card:ℝ)*(t^2)⁻¹
      calc
        _ = ∑ _p ∈ s, (t^2)⁻¹ := by
          apply Finset.sum_congr rfl
          intro p hp
          exact indicator_of_mem (s := Ioi (p:ℝ)) ((hmax p hp).trans_lt ht)
            (fun x : ℝ => (x^2)⁻¹)
        _ = _ := by simp [nsmul_eq_mul]
    _ = _ := by rw [integral_const_mul,reciprocal_integral B hb0]

#print axioms reciprocal_window
end OPN

namespace OPN

/-- Cumulative sums of a finite set split into adjacent grid bins; the
first bin can start with the entire set below its right endpoint. -/
noncomputable def binMass (s : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ s.filter (fun p : ℕ => (p:ℝ) ≤ x), (p:ℝ)⁻¹

theorem binMass_diff (s : Finset ℕ) {x y : ℝ} (hxy : x≤y) :
    binMass s y - binMass s x =
      ∑ p ∈ s.filter (fun p : ℕ => x < (p:ℝ) ∧ (p:ℝ) ≤ y), (p:ℝ)⁻¹ := by
  classical
  let s₀ := s.filter (fun p : ℕ => (p:ℝ) ≤ x)
  let s₁ := s.filter (fun p : ℕ => x < (p:ℝ) ∧ (p:ℝ) ≤ y)
  have hU : s₀ ∪ s₁ = s.filter (fun p : ℕ => (p:ℝ) ≤ y) := by
    ext p
    simp only [s₀,s₁,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨hs,hx⟩|⟨hs,_,hy⟩)
      · exact ⟨hs,hx.trans hxy⟩
      · exact ⟨hs,hy⟩
    · rintro ⟨hs,hy⟩
      by_cases hx : (p:ℝ) ≤ x
      · exact Or.inl ⟨hs,hx⟩
      · exact Or.inr ⟨hs,lt_of_not_ge hx,hy⟩
  have hd : Disjoint s₀ s₁ := by
    rw [Finset.disjoint_left]
    intro p hx hy
    exact (not_lt_of_ge (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hy).2.1
  unfold binMass
  rw [← hU,Finset.sum_union hd]
  change (_+_) - (∑ p ∈ s₀, (p:ℝ)⁻¹) = _
  ring

/-- This is the critical sign condition for the rounded loss
calculation: the polynomial majorant is increasing in its argument. -/
theorem weightPol_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a*(1+199*a)/200 ≤ b*(1+199*b)/200 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul hab (by linarith) (by linarith) (ha.trans hab)

theorem weightPol_nonneg {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ a*(1+199*a)/200 := by positivity

theorem weight_arg_mono {v V b y : ℝ} (h : v ≤ V) (hv : 0 < v+b)
    (hy : 4 ≤ y) :
    (v-y+b+4)/(v+b) ≤ (V-y+b+4)/(V+b) := by
  have hV : 0 < V+b := by linarith
  apply (div_le_div_iff₀ hv hV).mpr
  have hh := mul_nonneg (show 0 ≤ V-v by linarith) (show 0 ≤ y-4 by linarith)
  nlinarith only [hh]

#print axioms binMass_diff
#print axioms weight_arg_mono
end OPN
