import OverlapCert100
import OverlapCertLocalAll
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace OverlapCert
theorem tableOK100 : TableOK cert100 := by unfold TableOK; native_decide
theorem finiteOK100 : FiniteOK cert100 := by unfold FiniteOK; native_decide
theorem actual_all100 {r : Row} (hr : r ∈ cert100.rows) (a : ℕ)
    (ha0 : 1 ≤ a) (ha : admissible r.p a = true) :
    actualT r cert100.h a ≤ caseMax r a :=
  actual_local_all_exponents tableOK100 finiteOK100 (by native_decide) finite100 hr a ha0 ha
#print axioms tableOK100
#print axioms finiteOK100
#print axioms actual_all100
end OverlapCert
