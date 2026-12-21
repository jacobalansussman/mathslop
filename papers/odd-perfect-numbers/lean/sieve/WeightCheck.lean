import ProgressLink
namespace OPNTable

def weightArray (j : ℕ) : Array ℕ := Id.run do
  let mut w := (Array.replicate (X+1) 0).set! 1 D
  for n in [2:X+1] do
    let p := factorAt n
    let m := n/p
    let rho := localCount j p
    w := w.set! n (if p ∣ m then 0 else rho*w[m]!/(p-rho))
  return w

def arrayStepOK (j : ℕ) : Bool :=
  let w := weightArray j
  (w[1]! ≤ D) && (List.range (X+1)).all (fun n =>
    if 1 < n then
      let p := factorAt n
      let m := n/p
      w[n]! == (if p ∣ m then 0 else localCount j p*w[m]!/(p-localCount j p))
    else true)

theorem arrayStepSound {j : ℕ} (hj : j=3 ∨ j=5)
    (h : arrayStepOK j = true) (n : ℕ) (hn : 0 < n) (hX : n ≤ X) :
    ((weightArray j)[n]! : ℝ) ≤ (D:ℝ)*OPN.squarefreeWeight
      (fun p => (localCount j p : ℝ)/((p:ℝ)-(localCount j p:ℝ))) n := by
  have hh := Bool.and_eq_true_iff.mp h
  apply rounded_weights_from_checked_factors j hj (fun i => (weightArray j)[i]!) ?_ ?_ n hn hX
  · simpa using hh.1
  · intro k h₁ h₂
    have hk := List.all_eq_true.mp hh.2 k (List.mem_range.mpr (by omega))
    simpa [h₁] using hk

theorem checkedWeightSteps : arrayStepOK 3 = true ∧ arrayStepOK 5 = true := by
  native_decide


#print axioms checkedWeightSteps
end OPNTable
