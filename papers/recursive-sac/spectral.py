"""Numerical diagnostic for the uncolored path closure. Needs NumPy and mpmath.

Use 'python3 spectral.py' to compute the first 160 positive zeta ordinates
at run time. This is a quadrature check, without certified error bounds.
"""
import math
import numpy as np
import mpmath as mp


def compare(ordinates, n):
    d = 0.126
    L = math.log(2)
    assert 3*d < math.log(3/2)
    x, w = np.polynomial.legendre.leggauss(n)
    t = d*x

    def bump(u):
        support = np.abs(u) < d
        out = np.zeros_like(u)
        out[support] = np.exp(-2/(1-(u[support]/d)**2))
        return out

    norm = np.dot(w*d, bump(t))
    weights = w*d*bump(t)/norm
    mass = np.dot(weights, np.cosh(t/2))
    # The product labels have time x+y. The closing side is centered at log 2.
    h = t[:, None]+t[None, :]
    pair = np.outer(weights, weights)
    # At infinity average the two signs. Only q=2, m=1 survives at finite places.
    arch = 0.
    for u, weight in zip(t, weights):
        gap = L+u-h
        arch += weight*np.sum(pair*np.exp(-gap/2)/(-np.expm1(-2*gap)))
    finite = L*math.exp(-L/2)*np.sum(pair*bump(h)/norm)
    local = arch+finite
    mass_term = 2*mass**3*math.cosh(L/2)
    osc = 2*np.cos(ordinates*L)*(np.cos(np.outer(ordinates, t))@weights)**3
    for m in [40, 80, 160]:
        value = mass_term-osc[:m].sum()
        print(f"{n:3d} {m:3d}   {arch:.12f}   {finite:.12f}   {local:.12f}   "
              f"{value:.12f}   {value-local:+.2e}")
    assert abs(value-local)<1e-7
    assert abs(mass_term+osc.sum()-local)>.01


if __name__ == '__main__':
    mp.mp.dps = 18
    zeros = np.array([float(mp.im(mp.zetazero(i))) for i in range(1, 161)])
    print('  n   N   infinity         finite           local            spectral         difference')
    for order in [80, 128]:
        compare(zeros, order)
