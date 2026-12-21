import OverlapCertSemantic1000
import OverlapCertCanonical
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OverlapCert
theorem canonicalOK1000 : CanonicalOK cert1000 := by unfold CanonicalOK; native_decide
#print axioms canonicalOK1000
end OverlapCert
