import OverlapCertSemantic1600
import OverlapCertCanonical
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OverlapCert
theorem canonicalOK1600 : CanonicalOK cert1600 := by unfold CanonicalOK; native_decide
#print axioms canonicalOK1600
end OverlapCert
