import BroadRound
import StrongTrace

namespace NewBounds

def strong_traceRight : ℕ := strong_computedTrace.grid.back!
def strong_traceArea : ℕ := strong_computedTrace.integrals[0]!.back!
def strong_traceTail : ℕ := ceil (17*aFactor*(k 3+k 5)*rat (power strong_traceRight+1)*200/199)
def strong_traceBudget : ℕ := ceil (rat D*(3/1000+err))
def strong_traceSaving : ℕ := correction 50656

theorem strong_trace_close_nat :
    strong_traceArea+strong_traceTail+strong_traceBudget = 692838696359389+strong_traceSaving := by native_decide

theorem strong_broad_closes_from_envelopes {M S : ℝ}
    (hperfection : Real.log 2 ≤ M-S)
    (hM : M ≤ ((strong_traceArea:ℝ)+strong_traceTail+strong_traceBudget)/D)
    (hS : (strong_traceSaving:ℝ)/D ≤ S) : False := by
  have hh : (strong_traceArea:ℝ)+strong_traceTail+strong_traceBudget =
      692838696359389+(strong_traceSaving:ℝ) := by exact_mod_cast strong_trace_close_nat
  rw [hh,add_div] at hM
  apply (not_le_of_gt (show (692838696359389:ℝ)/10^15 < Real.log 2 by linarith [Real.log_two_gt_d9]))
  exact (by
    have hD : (D:ℝ) = 10^15 := by norm_num [D]
    rw [← hD]
    linarith only [hperfection,hM,hS])

#print axioms strong_broad_closes_from_envelopes
end NewBounds
