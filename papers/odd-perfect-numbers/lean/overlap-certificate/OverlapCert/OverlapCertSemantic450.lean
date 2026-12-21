import OverlapCert450
import OverlapCertLocalAll
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace OverlapCert
theorem tableOK450 : TableOK cert450 := by unfold TableOK; native_decide
theorem finiteOK450 : FiniteOK cert450 := by unfold FiniteOK; native_decide
theorem actual_all450 {r : Row} (hr : r ∈ cert450.rows) (a : ℕ)
    (ha0 : 1 ≤ a) (ha : admissible r.p a = true) :
    actualT r cert450.h a ≤ caseMax r a :=
  actual_local_all_exponents tableOK450 finiteOK450 (by native_decide) finite450 hr a ha0 ha
#print axioms tableOK450
#print axioms finiteOK450
#print axioms actual_all450
end OverlapCert
