"""Checks for Theorem C. Standard library, Python 3.10+.

The ternary position thresholds are certified by integer inequalities.
The last two comparisons use floating point as diagnostics only.
"""
from math import comb, fsum, log2, pi, sqrt
import json


def threshold(n):
    # T0 = 3 * 2**n / (central * log2(4/3))
    q = 1 << 19
    r = pow(3, q).bit_length()-1
    scale = (3*q) << n
    central = comb(n-1,(n-1)//2)
    lo = scale // (central*(2*q-r))
    hi = scale // (central*(2*q-r-1))
    assert lo == hi
    return lo


def mixed(x,y,z):
    def s(a):
        return a*log2(a) if a>0 else 0
    w = (x-y-z)/2
    return s(w+y+z)+s(w)-s(w+y)-s(w+z)


def integral(x,z):
    def a(t):
        return t*t*log2(abs(t)) if t else 0
    return a(x)+a(z)-(a(x-z)+a(x+z))/2+2*x*z


def midpoint(x,z,count):
    step = (x-z)/count
    return step*fsum(mixed(x, (j+0.5)*step, z) for j in range(count))


def limit_check():
    # Independent numerical integration of the expectation via polar coordinates.
    # The radial factor E(R^2) equals 2 and the joint angle is uniform.
    from math import cos,sin
    num = 2048
    step = (pi/4)/num
    angles = [(k+0.5)*step for k in range(num)]
    avg = fsum(midpoint(cos(t),sin(t),512) for t in angles)*step/pi
    result = 2*avg/sqrt(2*pi)
    predicted = (4/pi-1)/(4*sqrt(2*pi))
    assert abs(result-predicted)<1e-6
    return (format(result,'.7f'),format(predicted,'.7f'))


if __name__ == '__main__':
    vals = {n:threshold(n) for n in (327,329,55001,65535)}
    assert vals == {327:327,329:328,55001:4249,65535:4638}
    for x,z in ((3,1),(3,2),(5,0.25),(1,0.875)):
        assert abs(midpoint(x,z,16384)-integral(x,z))<1e-7
    observed,target = limit_check()
    print(json.dumps(dict(guaranteed_ternary_count=vals,
                          quadrature_diagnostic=observed,
                          analytic_value_rounded=target),indent=2))
