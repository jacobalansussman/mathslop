import AllScales

namespace OPN

/-- The correction in log(p/(p-1)) is bounded by a telescoping sum,
even if the support contains only some of the integers above Y. -/
theorem reciprocal_correction_bound (s : Finset ℕ) (Y : ℕ) (hY : 1 < Y)
    (hmin : ∀ n ∈ s, Y ≤ n) :
    (∑ n ∈ s, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤
      1 / ((Y : ℝ) - 1) := by
  let m := s.sup id
  have hsub : s ⊆ Finset.Icc Y m := fun n hn => Finset.mem_Icc.mpr
    ⟨hmin n hn, Finset.le_sup (f := id) hn⟩
  have hnonneg (n : ℕ) (hn : n ∈ Finset.Icc Y m) :
      (0 : ℝ) ≤ 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have hh : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hY.le.trans (Finset.mem_Icc.mp hn).1)
    positivity
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => hnonneg n hn).trans ?_
  have htel (M : ℕ) :
      (∑ n ∈ Finset.range M, (1 : ℝ) / (((Y+n : ℕ) : ℝ) * (((Y+n : ℕ) : ℝ) - 1))) =
      1 / ((Y : ℝ) - 1) - 1 / ((Y : ℝ) + M - 1) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have hy : (1 : ℝ) < Y := by exact_mod_cast hY
      have h1 : (Y : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (Y : ℝ) + M - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) M]
      have h3 : (Y : ℝ) + M ≠ 0 := by positivity
      have he : (Y : ℝ) + (M + 1) - 1 = Y + M := by ring
      rw [he]
      field_simp
      <;> ring
  by_cases h : Y ≤ m
  · have hm : Finset.Icc Y m = (Finset.range (m+1-Y)).map
        ⟨fun n => Y+n, by intro a b hh; exact Nat.add_left_cancel hh⟩ := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
      constructor
      · intro hh
        exact ⟨n-Y, by omega, by change Y + (n-Y) = n; omega⟩
      · rintro ⟨k, hk, rfl⟩
        change Y ≤ Y + k ∧ Y + k ≤ m
        omega
    rw [hm, Finset.sum_map]
    change (∑ n ∈ Finset.range (m+1-Y), (1 : ℝ) / (((Y+n : ℕ) : ℝ) * (((Y+n : ℕ) : ℝ) - 1))) ≤ _
    rw [htel]
    have hy : (1 : ℝ) < Y := by exact_mod_cast hY
    have hn : (0 : ℝ) ≤ 1 / ((Y : ℝ) + ((m+1-Y : ℕ) : ℝ) - 1) := by
      apply one_div_nonneg.mpr
      linarith [Nat.cast_nonneg (α := ℝ) (m+1-Y)]
    linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hy : (1 : ℝ) < Y := by exact_mod_cast hY
    exact one_div_nonneg.mpr (by linarith)

#print axioms reciprocal_correction_bound

/-- The log abundancy upper bound, using the local geometric majorants. -/
theorem log_abundancy_bound (s : Finset ℕ) (f : ℕ → ℝ)
    (hp : ∀ p ∈ s, 1 < p)
    (hf : ∀ p ∈ s, 0 < f p)
    (hgeo : ∀ p ∈ s, f p ≤ (p : ℝ) / ((p : ℝ) - 1))
    (hprod : (∏ p ∈ s, f p) = 2) :
    Real.log 2 ≤ ∑ p ∈ s, ((p : ℝ)⁻¹ + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
  rw [← hprod, Real.log_prod (fun p hp' => (hf p hp').ne')]
  apply Finset.sum_le_sum
  intro p hps
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp p hps
  have hd : 0 < (p : ℝ) - 1 := by linarith
  have h0 : 0 < (p : ℝ) := by linarith
  calc
    _ ≤ Real.log ((p : ℝ) / ((p : ℝ) - 1)) := Real.log_le_log (hf p hps) (hgeo p hps)
    _ ≤ (p : ℝ) / ((p : ℝ) - 1) - 1 := Real.log_le_sub_one_of_pos (div_pos h0 hd)
    _ = _ := by field_simp [hd.ne', h0.ne']; ring

#print axioms log_abundancy_bound
end OPN

