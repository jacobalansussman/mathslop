import OverlapCert1600
import OverlapCertLocalAll
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace OverlapCert
theorem tableOK1600 : TableOK cert1600 := by unfold TableOK; native_decide
theorem finiteOK1600 : FiniteOK cert1600 := by unfold FiniteOK; native_decide
theorem actual_all1600 {r : Row} (hr : r ∈ cert1600.rows) (a : ℕ)
    (ha0 : 1 ≤ a) (ha : admissible r.p a = true) :
    actualT r cert1600.h a ≤ caseMax r a :=
  actual_local_all_exponents tableOK1600 finiteOK1600 (by native_decide) finite1600 hr a ha0 ha
#print axioms tableOK1600
#print axioms finiteOK1600
#print axioms actual_all1600
end OverlapCert
