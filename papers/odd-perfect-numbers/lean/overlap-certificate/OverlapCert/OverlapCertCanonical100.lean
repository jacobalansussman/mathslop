import OverlapCertSemantic100
import OverlapCertCanonical
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OverlapCert
theorem canonicalOK100 : CanonicalOK cert100 := by unfold CanonicalOK; native_decide
#print axioms canonicalOK100
end OverlapCert
