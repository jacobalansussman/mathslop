import OverlapCert1000
import OverlapCertLocalAll
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace OverlapCert
theorem tableOK1000 : TableOK cert1000 := by unfold TableOK; native_decide
theorem finiteOK1000 : FiniteOK cert1000 := by unfold FiniteOK; native_decide
theorem actual_all1000 {r : Row} (hr : r ∈ cert1000.rows) (a : ℕ)
    (ha0 : 1 ≤ a) (ha : admissible r.p a = true) :
    actualT r cert1000.h a ≤ caseMax r a :=
  actual_local_all_exponents tableOK1000 finiteOK1000 (by native_decide) finite1000 hr a ha0 ha
#print axioms tableOK1000
#print axioms finiteOK1000
#print axioms actual_all1000
end OverlapCert
