"""Adversarial checks for the comparison and completion arguments.
All arithmetic is exact. Requires only Python 3.10+. Does not compute SAC groups.
"""
from itertools import product
from collections import Counter

# A vector of F_2^3 is a 3-bit word. A subspace is a set of vector indices.
V = tuple(range(8))
spaces = [frozenset(i for i in V if (mask >> i) & 1) for mask in range(1, 256, 2)]
spaces = [U for U in spaces if all(x ^ y in U for x in U for y in U)]
assert len(spaces) == 16
join = {(U, W): frozenset(x ^ y for x in U for y in W)
        for U, W in product(spaces, repeat=2)}
codim = {U: 4 - len(U).bit_length() for U in spaces}
stats = Counter()
for a, b, c, g, p in product(spaces, repeat=5):
    path = join[a, b]
    gate1, gate2 = g <= path, p <= join[g, c]
    closed, pinned = join[path, c], join[path, p]
    if gate1 and gate2:
        stats['valid'] += 1
        assert pinned <= closed
        assert codim[closed] <= codim[pinned]
        stats['strict'] += int(codim[closed] < codim[pinned])
    if codim[closed] > codim[pinned]:
        if gate1 and not gate2:
            stats['failure without guard 2'] += 1
        if gate2 and not gate1:
            stats['failure without guard 1'] += 1
assert min(stats.values()) > 0 and len(stats) == 4
print('F2^3 subspaces, ordered quintuples:', len(spaces), len(spaces)**5)
for k, v in sorted(stats.items()):
    print(k, v)

# Coordinates are signed base and positive increments, respectively.
def cube(f, x, y, z, a, b, c):
    return sum((-1)**(3-i-j-k) * f(x+i*a, y+j*b, z+k*c)
               for i, j, k in product([0, 1], repeat=3))

f = lambda x, y, z: -(x*y*z)**2
assert all(cube(f, 0, 0, 0, a, b, c) <= 0
           for a, b, c in product(range(-3, 4), repeat=3))
assert cube(f, 0, 0, -1, 1, 1, 1) == 1
print('Origin-only sign fails at translated base (0,0,-1): +1')

# Nonpositive mixed increments for positive steps do not replace cancellation.
f = lambda x, y, z: -x*y*z
for args in product(range(-2, 3), repeat=3):
    assert cube(f, *args, 1, 1, 1) == -1
assert f(1, 1, 1) != 0
print('Positive steps alone: -xyz passes the sign test but cannot cancel +1')

# Exact failure of neglecting the translation and of dropping a minus sign.
f = lambda x, y, z: x*x*y*y*z + x*y*z*z
fail = 0
for (x, y, z), (a, u, b, v, c) in product(product(range(-2, 3), repeat=3),
                                                product(range(1, 4), repeat=5)):
    total = cube(f, x, y, z, a+u, b+v, c)
    split = sum(cube(f, s, t, z, h, j, c)
                for s, h in ((x, a), (x+a, u)) for t, j in ((y, b), (y+b, v)))
    assert total == split
    fail += total != sum(cube(f, x, y, z, h, j, c) for h,j in product((a,u),(b,v)))
assert fail > 0
print('Translated subdivisions: 30375 passed. Wrong unshifted sums detected:', fail)

# Common-top quotient: H^0 alone does not bound an arbitrary negative complex.
# The cone of the zero map between concentrated degree-zero vector spaces has
# chi = dim(target) - dim(source), whereas adding H^-2 can reverse the inequality.
assert 3-2 <= 3 and 3-2+4 > 3
print('An extra four dimensions in degree -2 reverse the naive Euler bound.')

# Local majorant and convolution have different scaling. In a flat additive
# toy model, two constant height h pulses on length h have convolution <= h^3,
# and the guard needs height 2h at a common positive pair.
from fractions import Fraction
for n in range(1, 101):
    h = Fraction(1, 2**n)
    assert h**3 < 2*h
print('Convolution-as-guard rejected at all 100 dyadic scales.')
