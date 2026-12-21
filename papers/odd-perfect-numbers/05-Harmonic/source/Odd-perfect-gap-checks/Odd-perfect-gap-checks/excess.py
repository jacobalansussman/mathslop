"""Arithmetic for the extension using the companion joint sieve."""
from fractions import Fraction as Q
from tail import logs,D
B=Q(12469736258211,19000000000000)
assert logs(2)[0]*10**6>693147*D
assert (Q('0.693147')-B)*Q('1.90')>Q('0.07')
print("Excess threshold", (Q('0.693147')-B)*Q('1.90'),"> 7/100")
