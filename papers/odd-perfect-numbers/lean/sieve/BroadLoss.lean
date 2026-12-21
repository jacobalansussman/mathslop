import BroadTrace

namespace NewBounds

def den (T : Trace) (j n : ℕ) : ℕ := T.grid[n+1]! - 4*U + 2*b j
def numer (T : Trace) (j n k : ℕ) : ℕ := den T j n - 2*T.grid[k]! + 8*U

def covered (T : Trace) (n k : ℕ) : Bool :=
  decide (2*T.grid[k]! ≤ T.grid[n+1]! - 4*U)

def rawWeight (T : Trace) (j n k : ℕ) : ℕ :=
  if covered T n k then numer T j n k * (den T j n + 199*numer T j n k) else 0

def scaledRow (T : Trace) (j k : ℕ) : ℕ :=
  ((T.bounds[if j=3 then 1 else 2]!))[k]!

def lossOKAt (T : Trace) (j n : ℕ) : Bool :=
  decide (0 < den T j n ∧ stepLoss T j n < D) &&
  (List.range n).all (fun k => decide
    (rawWeight T j n (k+1) ≤ rawWeight T j n k ∨ k+1 = n)) &&
  (List.range n).all (fun k => decide (scaledRow T j k ≤ scaledRow T j (k+1))) &&
  decide (1005*(j-1)*((List.range n).foldl (fun sum k =>
    sum + (scaledRow T j (k+1)-scaledRow T j k)*rawWeight T j n k) 0)
    ≤ stepLoss T j n * (1000*200*(den T j n)^2))

def allLossOK : Bool :=
  (List.range 311).all fun n => lossOKAt computedTrace 3 n && lossOKAt computedTrace 5 n

theorem checked_all_losses : allLossOK = true := by native_decide

#print axioms checked_all_losses
end NewBounds

namespace NewBounds

def effectiveWeight (T : Trace) (j n k : ℕ) : ℕ :=
  if k<n then rawWeight T j n k else 0

theorem foldl_sum_range (f : ℕ → ℕ) (n a : ℕ) :
    (List.range n).foldl (fun s k => s+f k) a = a+∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.foldl_append,Finset.sum_range_succ,ih]; simp [Nat.add_assoc]

theorem checked_loss_step {n j : ℕ} (hn : n<311) (hj : j=3 ∨ j=5) :
    lossOKAt computedTrace j n = true := by
  have h := List.all_eq_true.mp checked_all_losses n (List.mem_range.mpr hn)
  have hh := Bool.and_eq_true_iff.mp h
  rcases hj with rfl | rfl
  · exact hh.1
  · exact hh.2

theorem loss_row_zero {j : ℕ} (hj : j=3 ∨ j=5) : scaledRow computedTrace j 0 = 0 := by
  rcases hj with rfl | rfl <;> native_decide

noncomputable def signedMass (j k : ℕ) : ℝ := (scaledRow computedTrace j k:ℝ)/D
noncomputable def signedWeight (j n k : ℕ) : ℝ :=
  (effectiveWeight computedTrace j n k:ℝ)/(200*(den computedTrace j n:ℝ)^2)

theorem broad_real_loss_certificate {n j : ℕ} (hn : n<311) (hj : j=3 ∨ j=5)
    (A : ℕ → ℝ) (hA : A 0=0) (hbound : ∀ i≤n, A i ≤ signedMass j i) :
    (1005/1000:ℝ)*(j-1)*(∑ k ∈ Finset.range n,
        signedWeight j n k*(A (k+1)-A k)) ≤ (stepLoss computedTrace j n:ℝ)/D := by
  let T := computedTrace
  have h := checked_loss_step hn hj
  change (decide (0 < den T j n ∧ stepLoss T j n < D) &&
    (List.range n).all (fun k => decide
      (rawWeight T j n (k+1) ≤ rawWeight T j n k ∨ k+1 = n)) &&
    (List.range n).all (fun k => decide (scaledRow T j k ≤ scaledRow T j (k+1))) &&
    decide (1005*(j-1)*((List.range n).foldl (fun sum k =>
      sum + (scaledRow T j (k+1)-scaledRow T j k)*rawWeight T j n k) 0)
      ≤ stepLoss T j n * (1000*200*(den T j n)^2))) = true at h
  obtain ⟨h,hnum⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,hrow⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hpos,hmon⟩ := Bool.and_eq_true_iff.mp h
  have hd : 0 < (den T j n:ℝ) := by exact_mod_cast (of_decide_eq_true hpos).1
  have hD : 0 < (D:ℝ) := by norm_num [D]
  have hw : signedWeight j n n = 0 := by simp [signedWeight,effectiveWeight]
  have hs : signedMass j 0 = 0 := by simp only [signedMass,loss_row_zero hj,Nat.cast_zero,zero_div]
  have hm (k : ℕ) (hk : k<n) : signedWeight j n (k+1) ≤ signedWeight j n k := by
    have hh := of_decide_eq_true (List.all_eq_true.mp hmon k (List.mem_range.mpr hk))
    unfold signedWeight effectiveWeight
    rw [if_pos hk]
    split_ifs with hkk
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hh.resolve_right (Nat.ne_of_lt hkk))
        (by positivity)
    · simpa only [Nat.cast_zero,zero_div] using (div_nonneg (Nat.cast_nonneg (rawWeight T j n k)) (by positivity : 0 ≤ 200*(den T j n:ℝ)^2))
  have hab := OPN.weighted_bins_from_cumulative (signedWeight j n) A (signedMass j) n hA hs hw hm hbound
  have hj0 : 0 ≤ (j:ℝ)-1 := by rcases hj with rfl | rfl <;> norm_num
  apply (mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ (1005/1000:ℝ)*(j-1))).trans
  have hh : 1005*(j-1)*(∑ k ∈ Finset.range n,
    (scaledRow T j (k+1)-scaledRow T j k)*rawWeight T j n k)
      ≤ stepLoss T j n * (1000*200*(den T j n)^2) := by
    simpa only [foldl_sum_range,zero_add] using of_decide_eq_true hnum
  have hjN : 1 ≤ j := by rcases hj with rfl | rfl <;> decide
  have hcast : (1005:ℝ)*((j:ℝ)-1)*(∑ k ∈ Finset.range n,
    ((scaledRow T j (k+1):ℝ)-(scaledRow T j k:ℝ))*(rawWeight T j n k:ℝ))
      ≤ (stepLoss T j n:ℝ)*(1000*200*(den T j n:ℝ)^2) := by
    have he : ((∑ k ∈ Finset.range n,
      (scaledRow T j (k+1)-scaledRow T j k)*rawWeight T j n k : ℕ):ℝ) =
      ∑ k ∈ Finset.range n,
        ((scaledRow T j (k+1):ℝ)-(scaledRow T j k:ℝ))*(rawWeight T j n k:ℝ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.cast_mul,Nat.cast_sub (of_decide_eq_true (List.all_eq_true.mp hrow k (List.mem_range.mpr (Finset.mem_range.mp hk))))]
    have hhc : ((1005*(j-1)*(∑ k ∈ Finset.range n,
      (scaledRow T j (k+1)-scaledRow T j k)*rawWeight T j n k):ℕ):ℝ) ≤
      ((stepLoss T j n * (1000*200*(den T j n)^2):ℕ):ℝ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub hjN,he] at hhc
    simpa only [show (1000*200:ℝ)=200000 by norm_num] using hhc
  have hsum : (∑ k ∈ Finset.range n, signedWeight j n k*(signedMass j (k+1)-signedMass j k)) =
      (∑ k ∈ Finset.range n,
        ((scaledRow T j (k+1):ℝ)-(scaledRow T j k:ℝ))*(rawWeight T j n k:ℝ)) /
        (200*(den T j n:ℝ)^2*D) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    unfold signedWeight signedMass effectiveWeight
    rw [if_pos (Finset.mem_range.mp hk)]
    change _ = _ / (200*(den computedTrace j n:ℝ)^2*D)
    ring
  rw [hsum]
  have hden : 0 < 1000*(200*(den T j n:ℝ)^2*(D:ℝ)) := by positivity
  apply (le_of_mul_le_mul_right _ hden)
  field_simp [hd.ne',hD.ne']
  nlinarith only [hcast]

#print axioms broad_real_loss_certificate
end NewBounds
