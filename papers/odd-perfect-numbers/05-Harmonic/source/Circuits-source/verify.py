"""Run with python3 verify.py. Uses only the standard library."""
from fractions import Fraction
from math import gcd, comb, isqrt


def require(test):
    if not test:
        raise ArithmeticError("verification failed")


def S(a, x):
    return sum(x**j for j in range(a + 1))


def G(x):
    return x*x + x + 1


def images(first, prefix):
    # The input may itself be 41. Only outputs must be nonzero.
    residues = set(range(41))
    counts = []
    if prefix == "3-to-11":
        residues = {11}
    if prefix == "length-3":
        residues = {G(x) % 41 for x in residues} - {0}
    if prefix:
        counts.append(len(residues))
    length = first
    for step in range(28):
        residues = {S(length-1, x) % 41 for x in residues} - {0}
        counts.append(len(residues))
        if not residues:
            break
        length = 12 - length
    return counts


def longest_path(first, prefix):
    # Separate orbit-by-orbit check using Horner's rule.
    runs = []
    for start in range(41):
        n, x = first, start
        if prefix == "3-to-11":
            x = 11
        if prefix == "length-3":
            x = (x*x+x+1) % 41
            if not x:
                continue
        for steps in range(28):
            y = 1
            for _ in range(n-1):
                y = (x*y + 1) % 41
            if y == 0:
                runs.append(steps+int(bool(prefix)))
                break
            n, x = 12-n, y
        else:
            raise ArithmeticError("surviving orbit")
    return max(runs)


require(all(41 % d for d in range(2, 7)))
cases = [("", 5, 27), ("", 7, 26), ("length-3", 5, 24), ("length-3", 7, 25),
         ("3-to-11", 5, 22), ("3-to-11", 7, 5)]
for prefix, first, expected in cases:
    counts = images(first, prefix)
    print(prefix or "unprefixed", first, "first empty step", len(counts))
    require(len(counts) == expected and counts[-1] == 0)
    require(longest_path(first, prefix) == expected-1)
require(S(4, 3) == 11**2 and G(11) == 7*19)
require(S(6, 3) > S(4, 3) > 41)
print("Maximum run bound", max(case[2] for case in cases)-1)

# Exact divisibility in Z[X] modulo Phi_6=X^2-X+1, representing X by w.
def mul(z, z2):
    a, b = z
    c, d = z2
    return a*c - b*d, a*d + b*c + b*d


def add(z, z2):
    return z[0]+z2[0], z[1]+z2[1]


one, w, zero = (1, 0), (0, 1), (0, 0)
u, f = one, zero
for n in range(1, 601):
    f = add(f, u)
    u = mul(u, w)
    if n % 6 == 5:
        require(f == (-1, 1) and add(add(one, f), mul(f, f)) == zero)
    if n % 6 == 0:
        require(u == one and f == zero)
print("Sixth-root identities passed")

# The two-row difference of squares, tested on an interpolation grid.
for x in range(5):
    require((2*x+1)**2 == 4*G(x)-3)
    for y in range(5):
        for z in range(5):
            require(((2*x+1)*z)**2 - ((2*y+1)*y)**2 ==
                    4*(G(x)*z*z - G(y)*y*y) + 3*(y*y-z*z))

# Section 7. After substituting v=(u-1)/a, multiplying the
# coefficient discrepancy by 2a gives (a+1)(1-u^2).
for a in range(2, 502, 2):
    for u in (-1, 0, 1, 2, 3):
        v = Fraction(u-1, a)
        discrepancy = comb(a, 2)*v*v + (a-1)*v + 1 - u*u
        require(2*a*discrepancy == (a+1)*(1-u*u))
print("Coefficient and difference identities passed")

require(G(3) == 13)
examples = 0
for n in range(3, 1000, 6):
    if n % 9 == 0:
        continue
    P, rem = divmod((13**n-1)//12, 3)
    require(rem == 0 and P > 1 and gcd(P, 39) == 1)
    require(3*P == S(n-1, 13))
    examples += 1
print("Local one-exit examples checked", examples)

# Exhaust all odd bases for the small common-value range of Section 8.
ceiling = S(6, 17)
require(ceiling == 25646167)
seen = {}
for j, expected in [(1, {8}), (2, {14}), (3, {3, 7, 11, 15})]:
    c = [Fraction(comb(2*k, k), 4**k) for k in range(j+1)]
    require({16*sum(c[k]*x**(j-k) for k in range(j+1)) % 16
             for x in range(1, 17, 2)} == expected)
    for x in range(3, isqrt(ceiling)+1, 2):
        output = S(2*j, x)
        if output > ceiling:
            break
        require(output not in seen and output > 11)
        seen[output] = (2*j, x)
require(len(seen) == 2573)
print("Distinct values up to", ceiling, "for odd bases >=3:", len(seen))
