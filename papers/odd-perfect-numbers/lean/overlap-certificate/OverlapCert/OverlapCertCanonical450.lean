import OverlapCertSemantic450
import OverlapCertCanonical
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OverlapCert
theorem canonicalOK450 : CanonicalOK cert450 := by unfold CanonicalOK; native_decide
#print axioms canonicalOK450
end OverlapCert
