import BroadRound

namespace NewBounds

def traceRight : ℕ := computedTrace.grid.back!
def traceArea : ℕ := computedTrace.integrals[0]!.back!
def traceTail : ℕ := ceil (17*aFactor*(k 3+k 5)*rat (power traceRight+1)*200/199)
def traceBudget : ℕ := ceil (rat D*(eps+err))
def traceSaving : ℕ := correction 50500

theorem trace_close_nat :
    traceArea+traceTail+traceBudget = 691762950193299+traceSaving := by native_decide

theorem broad_closes_from_envelopes {M S : ℝ}
    (hperfection : Real.log 2 ≤ M-S)
    (hM : M ≤ ((traceArea:ℝ)+traceTail+traceBudget)/D)
    (hS : (traceSaving:ℝ)/D ≤ S) : False := by
  have hh : (traceArea:ℝ)+traceTail+traceBudget =
      691762950193299+(traceSaving:ℝ) := by exact_mod_cast trace_close_nat
  rw [hh,add_div] at hM
  exact conditional_closures.2.2 (by
    have hD : (D:ℝ) = 10^15 := by norm_num [D]
    rw [← hD]
    linarith only [hperfection,hM,hS])

#print axioms broad_closes_from_envelopes
end NewBounds
