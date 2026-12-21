import DenCertTail
import DenCertParity
import DenCertFinite
namespace DenCert

/-- The checked cutoffs apply to every larger natural exponent. This conclusion
is about the integer envelope; connecting it to sigma is a separate obligation. -/
theorem checked_cutoffs_all_exponents (r : Row) (hr : r ∈ rows) :
    ∀ a, r.cutoff ≤ a →
      tailK r * (a+1)^3 ≤ r.p*2^a := by
  have hc := List.all_eq_true.mp finite_verified r hr
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  apply cutoff_sound
  · omega
  · omega

#print axioms checked_cutoffs_all_exponents
end DenCert

