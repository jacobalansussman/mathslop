import PrefixCheck
namespace OPNTable

def cutoffTerms (n : ℕ) : ℕ := if n+1 ≤ 5000 then 6 else 1

def integralFromPrefix (j : ℕ) : ℕ :=
  let G := prefixArray j
  (List.range X).foldl (fun t n =>
    if n = 0 then t
    else t + (List.range (cutoffTerms n)).foldl
      (fun acc i => acc+2*G[n]!/((2*i+1)*(2*n+1)^(2*i+1))) 0) 0

def verifiedIntegral (j : ℕ) : Bool :=
  let G := prefixArray j
  decide (integralFromPrefix j =
    ∑ n ∈ Finset.Ico 1 X, ∑ i ∈ Finset.range (cutoffTerms n),
      2*G[n]!/((2*i+1)*(2*n+1)^(2*i+1)))

theorem checked_integral_definition : verifiedIntegral 3 = true ∧ verifiedIntegral 5 = true := by
  native_decide
#print axioms checked_integral_definition

end OPNTable

namespace OPNTable
theorem integral_starts_both :
    (D:ℝ)*(64638/100 : ℝ) ≤ (integralFromPrefix 3:ℝ) ∧
    (D:ℝ)*(39637/100 : ℝ) ≤ (integralFromPrefix 5:ℝ) := by
  have hvals : integralFromPrefix 3 = 646383016588481852 ∧
      integralFromPrefix 5 = 396375012821872981 := by native_decide
  rw [hvals.1,hvals.2]
  norm_num [D]

theorem proven_start_cutoff (j : ℕ) (hj : j=3 ∨ j=5) :
    (if j=3 then 64638/100 else 39637/100 : ℝ) ≤
      OPN.weightPrimitive ((Finset.Icc 1 X).filter Squarefree)
        (fun n => Real.log (n:ℝ))
        (OPN.squarefreeWeight (fun p => (localCount j p:ℝ)/((p:ℝ)-(localCount j p:ℝ))))
        (Real.log (X:ℝ)) := by
  classical
  let a := fun p : ℕ => (localCount j p:ℝ)/((p:ℝ)-(localCount j p:ℝ))
  have hj' : verifiedIntegral j = true := by
    rcases hj with rfl | rfl
    · exact checked_integral_definition.1
    · exact checked_integral_definition.2
  have he : integralFromPrefix j =
    ∑ n ∈ Finset.Ico 1 X, ∑ i ∈ Finset.range (cutoffTerms n),
      2*(prefixArray j)[n]!/((2*i+1)*(2*n+1)^(2*i+1)) := of_decide_eq_true hj'
  have ha : ∀ p, 0 ≤ a p := by
    intro p
    unfold a
    apply div_nonneg (Nat.cast_nonneg _)
    apply sub_nonneg.mpr
    have hh : localCount j p ≤ p := by
      rcases hj with rfl | rfl <;> unfold localCount <;> split_ifs <;> omega
    exact_mod_cast hh
  refine OPN.exact_rounded_integral_lower a ha X D (by norm_num [D])
    (fun n => (prefixArray j)[n]!) cutoffTerms (fun n hn => prefix_bound hj n
      (Finset.mem_Ico.mp hn).2.le) ?_
  rw [← he]
  rcases hj with rfl | rfl
  · exact integral_starts_both.1
  · simpa only [if_neg (by decide : (5:ℕ) ≠ 3)] using integral_starts_both.2

#print axioms proven_start_cutoff
end OPNTable
