import DenCertData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace DenCert
theorem coverage_verified : coverageCheck rows = true := by native_decide
theorem finite_verified : rows.all rowCheck = true := by native_decide
theorem numerical_bound_verified :
    globalBound rows ≤ 8733132667968069 ∧
    (8733132667968069 : Rat) < 10^16 := by native_decide
theorem cutoff_max_verified : (rows.map (·.cutoff)).foldl max 0 = 4216 := by native_decide
#print axioms coverage_verified
#print axioms finite_verified
#print axioms numerical_bound_verified
#print axioms cutoff_max_verified
end DenCert

