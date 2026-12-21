import DenCertData
import Mathlib.Data.Nat.Prime.Basic
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace DenCert

theorem prime_support_verified :
    rows.map (·.p) =
      (List.range 1001).filter (fun p => decide (p.Prime ∧ p%2=1)) := by
  native_decide

theorem natural_weight_bounds_verified :
    ∀ r ∈ rows, 2000*r.p ≤ r.w ∧ r.w ≤ 1000*r.p^3 := by
  native_decide

#print axioms prime_support_verified
#print axioms natural_weight_bounds_verified
end DenCert

