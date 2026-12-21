"""Exact exponent checks for Sections 1 and 9 and the prior-art review."""
from fractions import Fraction as F


def equal(u, v):
    if u != v:
        raise ArithmeticError((u, v))


for delta, exponent, power in [
    (F(1, 101), F(101, 100), F(51, 16)),
    (F(1, 1001), F(1001, 1000), F(16, 5)),
]:
    equal(1 / (1 - delta), exponent)
    print("abc exponent", exponent, "N exponent", 1 / power,
          "m exponent on q", 1 / (power - 1),
          "difference from 1/3", F(1, 3) - 1 / power)
equal(F(1, 3) - F(16, 51), F(1, 51))
equal(F(1, 3) - F(5, 16), F(1, 48))
equal(F(1, 2) - F(5, 11), F(1, 22))
for beta, exp in [(F(17, 26), F(1, 52)), (F(9, 14), F(1, 28)),
                  (F(73, 122), F(25, 244))]:
    equal(1 - F(3, 2) * beta, exp)
    print("radical exponent", beta, "overlap exponent", exp)
for alpha, exp in [(F(1, 2), F(5, 48)), (F(5, 11), F(173, 1320))]:
    equal(1 - F(72, 120) - (1 - F(49, 120)) * alpha, exp)
    print("Taylor (2) plus q exponent", alpha, "overlap exponent", exp)
equal(min(F(1, 8), F(173, 1320)), F(1, 8))
equal(F(3, 8)/3, F(1, 2) - F(3, 8))
print("comparison checks passed")
