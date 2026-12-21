import WeightCheck

namespace OPNTable

def prefixArray (j : ℕ) : Array ℕ := Id.run do
  let w := weightArray j
  let mut a := Array.replicate (X+1) 0
  let mut t := 0
  for n in [1:X+1] do
    t := t + w[n]!
    a := a.set! n t
  return a

def prefixOK (j : ℕ) : Bool :=
  let w := weightArray j
  let G := prefixArray j
  G[0]! == 0 && (List.range X).all (fun n => G[n+1]! == G[n]!+w[n+1]!)

theorem prefix_sound {j : ℕ} (h : prefixOK j = true) :
    ∀ n ≤ X, (prefixArray j)[n]! = ∑ p ∈ Finset.Icc 1 n, (weightArray j)[p]! := by
  have hh := Bool.and_eq_true_iff.mp h
  intro n
  induction n with
  | zero => intro _; simpa using hh.1
  | succ n ih =>
    intro hn
    have hstep := List.all_eq_true.mp hh.2 n (List.mem_range.mpr (by omega))
    have hstep' : (prefixArray j)[n+1]! = (prefixArray j)[n]! + (weightArray j)[n+1]! :=
      beq_iff_eq.mp hstep
    rw [hstep', ih (by omega), Finset.sum_Icc_succ_top]
    omega

#print axioms prefix_sound
end OPNTable

namespace OPNTable
theorem checkedPrefixes : prefixOK 3 = true ∧ prefixOK 5 = true := by
  native_decide

theorem prefix_bound {j : ℕ} (hj : j=3 ∨ j=5) (n : ℕ) (hn : n ≤ X) :
    ((prefixArray j)[n]! : ℝ) ≤ (D:ℝ)*OPN.sieveSum
      (fun p => (localCount j p : ℝ)/((p:ℝ)-(localCount j p:ℝ))) n := by
  classical
  have hprefix : prefixOK j = true := by
    rcases hj with rfl | rfl
    · exact checkedPrefixes.1
    · exact checkedPrefixes.2
  have hw : arrayStepOK j = true := by
    rcases hj with rfl | rfl
    · exact checkedWeightSteps.1
    · exact checkedWeightSteps.2
  rw [prefix_sound hprefix n hn, Nat.cast_sum]
  unfold OPN.sieveSum
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p hp
  have ⟨h1,h2⟩ := Finset.mem_Icc.mp hp
  have hh := arrayStepSound hj hw p h1 (h2.trans hn)
  by_cases hs : Squarefree p
  · simpa [hs] using hh
  · simp [OPN.squarefreeWeight,hs] at hh ⊢
    exact hh
#print axioms prefix_bound
end OPNTable
