import DenCertData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace DenCert

def directRowCheck (radical : Nat) (r : Row) : Bool := Id.run do
  let mut s := 1
  for a in [1:r.cutoff] do
    s := r.p*s+1
    if admissible r.p a then
      let (z,_,_) := modelData r a
      if s % z != 0 || Nat.gcd (s/z) radical != 1 then
        return false
  return true

/-- At all admissible exponents below the cutoffs, the modeled prime-power
product is exactly the part of the geometric sum supported on the listed
primes. The logical connection to individual valuations remains separate. -/
theorem direct_recurrence_verified :
    rows.all (directRowCheck (rows.map (·.p)).prod) = true := by native_decide

theorem case_counts_verified :
    ((rows.map (fun r => (((List.range r.cutoff).drop 1).filter
      (admissible r.p)).length)).sum = 428813) := by native_decide

#print axioms direct_recurrence_verified
#print axioms case_counts_verified
end DenCert

