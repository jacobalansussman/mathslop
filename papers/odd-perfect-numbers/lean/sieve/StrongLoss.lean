import StrongTrace

namespace NewBounds

def strong_den (T : strong_Trace) (j n : ℕ) : ℕ := T.grid[n+1]! - 4*U + 2*b j
def strong_numer (T : strong_Trace) (j n k : ℕ) : ℕ := strong_den T j n - 2*T.grid[k]! + 8*U

def strong_covered (T : strong_Trace) (n k : ℕ) : Bool :=
  decide (2*T.grid[k]! ≤ T.grid[n+1]! - 4*U)

def strong_rawWeight (T : strong_Trace) (j n k : ℕ) : ℕ :=
  if strong_covered T n k then strong_numer T j n k * (strong_den T j n + 199*strong_numer T j n k) else 0

def strong_scaledRow (T : strong_Trace) (j k : ℕ) : ℕ :=
  ((T.bounds[if j=3 then 1 else 2]!))[k]!

def strong_lossOKAt (T : strong_Trace) (j n : ℕ) : Bool :=
  decide (0 < strong_den T j n ∧ strong_stepLoss T j n < D) &&
  (List.range n).all (fun k => decide
    (strong_rawWeight T j n (k+1) ≤ strong_rawWeight T j n k ∨ k+1 = n)) &&
  (List.range n).all (fun k => decide (strong_scaledRow T j k ≤ strong_scaledRow T j (k+1))) &&
  decide (1005*(j-1)*((List.range n).foldl (fun sum k =>
    sum + (strong_scaledRow T j (k+1)-strong_scaledRow T j k)*strong_rawWeight T j n k) 0)
    ≤ strong_stepLoss T j n * (1000*200*(strong_den T j n)^2))

def strong_allLossOK : Bool :=
  (List.range 311).all fun n => strong_lossOKAt strong_computedTrace 3 n && strong_lossOKAt strong_computedTrace 5 n

theorem strong_checked_all_losses : strong_allLossOK = true := by native_decide

#print axioms strong_checked_all_losses
end NewBounds

namespace NewBounds

def strong_effectiveWeight (T : strong_Trace) (j n k : ℕ) : ℕ :=
  if k<n then strong_rawWeight T j n k else 0

theorem strong_foldl_sum_range (f : ℕ → ℕ) (n a : ℕ) :
    (List.range n).foldl (fun s k => s+f k) a = a+∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.foldl_append,Finset.sum_range_succ,ih]; simp [Nat.add_assoc]

theorem strong_checked_loss_step {n j : ℕ} (hn : n<311) (hj : j=3 ∨ j=5) :
    strong_lossOKAt strong_computedTrace j n = true := by
  have h := List.all_eq_true.mp strong_checked_all_losses n (List.mem_range.mpr hn)
  have hh := Bool.and_eq_true_iff.mp h
  rcases hj with rfl | rfl
  · exact hh.1
  · exact hh.2

theorem strong_loss_row_zero {j : ℕ} (hj : j=3 ∨ j=5) : strong_scaledRow strong_computedTrace j 0 = 0 := by
  rcases hj with rfl | rfl <;> native_decide

noncomputable def strong_signedMass (j k : ℕ) : ℝ := (strong_scaledRow strong_computedTrace j k:ℝ)/D
noncomputable def strong_signedWeight (j n k : ℕ) : ℝ :=
  (strong_effectiveWeight strong_computedTrace j n k:ℝ)/(200*(strong_den strong_computedTrace j n:ℝ)^2)

theorem strong_broad_real_loss_certificate {n j : ℕ} (hn : n<311) (hj : j=3 ∨ j=5)
    (A : ℕ → ℝ) (hA : A 0=0) (hbound : ∀ i≤n, A i ≤ strong_signedMass j i) :
    (1005/1000:ℝ)*(j-1)*(∑ k ∈ Finset.range n,
        strong_signedWeight j n k*(A (k+1)-A k)) ≤ (strong_stepLoss strong_computedTrace j n:ℝ)/D := by
  let T := strong_computedTrace
  have h := strong_checked_loss_step hn hj
  change (decide (0 < strong_den T j n ∧ strong_stepLoss T j n < D) &&
    (List.range n).all (fun k => decide
      (strong_rawWeight T j n (k+1) ≤ strong_rawWeight T j n k ∨ k+1 = n)) &&
    (List.range n).all (fun k => decide (strong_scaledRow T j k ≤ strong_scaledRow T j (k+1))) &&
    decide (1005*(j-1)*((List.range n).foldl (fun sum k =>
      sum + (strong_scaledRow T j (k+1)-strong_scaledRow T j k)*strong_rawWeight T j n k) 0)
      ≤ strong_stepLoss T j n * (1000*200*(strong_den T j n)^2))) = true at h
  obtain ⟨h,hnum⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,hrow⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hpos,hmon⟩ := Bool.and_eq_true_iff.mp h
  have hd : 0 < (strong_den T j n:ℝ) := by exact_mod_cast (of_decide_eq_true hpos).1
  have hD : 0 < (D:ℝ) := by norm_num [D]
  have hw : strong_signedWeight j n n = 0 := by simp [strong_signedWeight,strong_effectiveWeight]
  have hs : strong_signedMass j 0 = 0 := by simp only [strong_signedMass,strong_loss_row_zero hj,Nat.cast_zero,zero_div]
  have hm (k : ℕ) (hk : k<n) : strong_signedWeight j n (k+1) ≤ strong_signedWeight j n k := by
    have hh := of_decide_eq_true (List.all_eq_true.mp hmon k (List.mem_range.mpr hk))
    unfold strong_signedWeight strong_effectiveWeight
    rw [if_pos hk]
    split_ifs with hkk
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hh.resolve_right (Nat.ne_of_lt hkk))
        (by positivity)
    · simpa only [Nat.cast_zero,zero_div] using (div_nonneg (Nat.cast_nonneg (strong_rawWeight T j n k)) (by positivity : 0 ≤ 200*(strong_den T j n:ℝ)^2))
  have hab := OPN.weighted_bins_from_cumulative (strong_signedWeight j n) A (strong_signedMass j) n hA hs hw hm hbound
  have hj0 : 0 ≤ (j:ℝ)-1 := by rcases hj with rfl | rfl <;> norm_num
  apply (mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ (1005/1000:ℝ)*(j-1))).trans
  have hh : 1005*(j-1)*(∑ k ∈ Finset.range n,
    (strong_scaledRow T j (k+1)-strong_scaledRow T j k)*strong_rawWeight T j n k)
      ≤ strong_stepLoss T j n * (1000*200*(strong_den T j n)^2) := by
    simpa only [strong_foldl_sum_range,zero_add] using of_decide_eq_true hnum
  have hjN : 1 ≤ j := by rcases hj with rfl | rfl <;> decide
  have hcast : (1005:ℝ)*((j:ℝ)-1)*(∑ k ∈ Finset.range n,
    ((strong_scaledRow T j (k+1):ℝ)-(strong_scaledRow T j k:ℝ))*(strong_rawWeight T j n k:ℝ))
      ≤ (strong_stepLoss T j n:ℝ)*(1000*200*(strong_den T j n:ℝ)^2) := by
    have he : ((∑ k ∈ Finset.range n,
      (strong_scaledRow T j (k+1)-strong_scaledRow T j k)*strong_rawWeight T j n k : ℕ):ℝ) =
      ∑ k ∈ Finset.range n,
        ((strong_scaledRow T j (k+1):ℝ)-(strong_scaledRow T j k:ℝ))*(strong_rawWeight T j n k:ℝ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.cast_mul,Nat.cast_sub (of_decide_eq_true (List.all_eq_true.mp hrow k (List.mem_range.mpr (Finset.mem_range.mp hk))))]
    have hhc : ((1005*(j-1)*(∑ k ∈ Finset.range n,
      (strong_scaledRow T j (k+1)-strong_scaledRow T j k)*strong_rawWeight T j n k):ℕ):ℝ) ≤
      ((strong_stepLoss T j n * (1000*200*(strong_den T j n)^2):ℕ):ℝ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub hjN,he] at hhc
    simpa only [show (1000*200:ℝ)=200000 by norm_num] using hhc
  have hsum : (∑ k ∈ Finset.range n, strong_signedWeight j n k*(strong_signedMass j (k+1)-strong_signedMass j k)) =
      (∑ k ∈ Finset.range n,
        ((strong_scaledRow T j (k+1):ℝ)-(strong_scaledRow T j k:ℝ))*(strong_rawWeight T j n k:ℝ)) /
        (200*(strong_den T j n:ℝ)^2*D) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    unfold strong_signedWeight strong_signedMass strong_effectiveWeight
    rw [if_pos (Finset.mem_range.mp hk)]
    change _ = _ / (200*(strong_den strong_computedTrace j n:ℝ)^2*D)
    ring
  rw [hsum]
  have hden : 0 < 1000*(200*(strong_den T j n:ℝ)^2*(D:ℝ)) := by positivity
  apply (le_of_mul_le_mul_right _ hden)
  field_simp [hd.ne',hD.ne']
  nlinarith only [hcast]

#print axioms strong_broad_real_loss_certificate
end NewBounds
