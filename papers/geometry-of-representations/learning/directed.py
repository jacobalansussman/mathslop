"""Directed rational log and exp helpers adapted from Note 8."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt


def require(v, where="failed"):
    if not v:
        raise ArithmeticError(where)


# Upper bounds on 2**x. Divide each fractional bit into an independent factor.
D = 1 << 80
BITS = 48
U = 1 << BITS
roots = [2*D]
for _ in range(BITS):
    roots.append(isqrt(D * roots[-1]) + 1)


@lru_cache(None)
def power_up(x):
    whole, rem = divmod(-((-x.numerator * U)//x.denominator), U)
    y = D
    while rem:
        pos = rem.bit_length()
        y = (y * roots[1 + BITS - pos] + D - 1) // D
        rem -= 1 << (pos-1)
    return F(y, D) * F(2)**whole


@lru_cache(None)
def log_up(x):
    """Normalize to [1,2), then obtain binary digits by squaring up."""
    a, b = x.numerator, x.denominator
    require(a>0)
    shift = a.bit_length()-b.bit_length()
    if shift<0:
        a <<= -shift
    else:
        b <<= shift
    if a<b:
        shift -= 1
        a *= 2
    y = (a*D+b-1)//b
    ans = shift
    if y >= 2*D:
        return F(shift+1)
    for _ in range(BITS):
        y = (y*y+D-1)//D
        ans *= 2
        if y >= 2*D:
            ans += 1
            y = (y+1)//2
    # At this point log2(y/D) is at most one.
    require(D <= y <= 2*D)
    return F(ans+1,U)


def dec(x, upper=True, places=12):
    z = F(x) * 10**places
    k = -(-z.numerator//z.denominator) if upper else z.numerator//z.denominator
    return ('-' if k<0 else '') + str(abs(k)//10**places) + '.' + str(abs(k)%10**places).zfill(places)


