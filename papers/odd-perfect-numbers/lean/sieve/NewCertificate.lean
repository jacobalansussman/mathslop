import NewNumerics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

open NewBounds

/-- Native evaluation of the fixed-point recurrence, not the analytic estimate. -/
theorem recurrence_values :
    bounded 48200 0 = 692870222025058 ∧
    bounded 48350 eps = 693028641670716 ∧
    mixed 50500 = .ok (691762950193299, 311, 10017473684,
      449504812202098, 279320659634394) := by
  native_decide

/-- If the three analytic estimates from the note bound log 2 by the
respective certified outputs, each contradicts the Mathlib lower bound. -/
theorem conditional_closures :
    (Real.log 2 ≤ (692870222025058 : ℝ) / 10^15 → False) ∧
    (Real.log 2 ≤ (693028641670716 : ℝ) / 10^15 → False) ∧
    (Real.log 2 ≤ (691762950193299 : ℝ) / 10^15 → False) := by
  have h := Real.log_two_gt_d9
  refine ⟨?_, ?_, ?_⟩ <;> intro hb
  all_goals norm_num at hb h <;> linarith

#print axioms recurrence_values
#print axioms conditional_closures
