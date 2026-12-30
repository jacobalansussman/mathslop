"""Exact controls for the spacing lemma and exponent budgets. No dependencies."""
from fractions import Fraction as F
from itertools import permutations
from math import prod

def require(test):
    if not test:
        raise ArithmeticError("spacing control failed")

# Ascending coefficients. Empty list is zero. All divisors below are monic.
def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def add(a, b):
    result = a[:] + [0] * max(0, len(b) - len(a))
    for i, v in enumerate(b):
        result[i] += v
    return trim(result)

def mul(a, b):
    result = [0] * (len(a) + len(b))
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            result[i+j] += v*w
    return trim(result)

def rem(a, b):
    require(b[-1] == 1)
    r = a[:]
    while len(r) >= len(b):
        t = r[-1]
        for j, w in enumerate(b):
            r[len(r)-len(b)+j] -= t*w
        trim(r)
    return r

def power(a, n):
    result = [1]
    for _ in range(n):
        result = mul(result, a)
    return result

def lift(d, j, n):
    term = [0]*j + [F(1)]
    result = term[:]
    for s in range(1, n):
        term = mul(term, [-1] + [0]*(d-1) + [1])
        term = mul(term, [F(-j-d*(s-1), d*s)])
        result = add(result, term)
    return rem(result, power([1]*d, n))

def evaluate(a, x, mod):
    t = 0
    for v in reversed(a):
        t = (t*x + v.numerator*pow(v.denominator, -1, mod)) % mod
    return t

def controls():
    polynomials = lifts = 0
    for d, p in [(3, 7), (5, 11), (7, 29), (11, 23), (13, 53)]:
        g = [1]*d
        c = d-1
        x0 = next(t for t in range(2, p) if pow(t, d, p) == 1)
        for j in range(1, d):
            for n in range(1, 7):
                u = lift(d, j, n)
                require(len(u)-1 < c*n)
                require(rem(u, g) == rem([0]*j + [1], g))
                # G_d(U) by Horner reduction modulo G_d(z)^n.
                h = power(g, n)
                v = [1]
                for _ in range(c):
                    v = rem(add(mul(v, u), [1]), h)
                require(not v)
                derivative = [i*u[i] for i in range(1, len(u))]
                require(not rem(derivative, power(g, n-1)))
                if n >= 2:
                    require(len(u)-1 >= c*(n-1)+1 > n)
                if d == 3 and n == 2:
                    w = [F(1,3), 2, 1, F(2,3)]
                    require(u == (w if j == 1 else add([-1], mul([-1], w))))
                    require(mul([9], add(add(mul(w,w), w), [1])) ==
                            mul(mul(g,g), add(mul([4],g), [9])))
                polynomials += 1
                # Construct x with v_p(G_d(x))=a, independently digit by digit.
                x = x0
                for a in range(1, 4):
                    mod = p**(a+1)
                    choices = [x+k*p**a for k in range(p)]
                    roots = [z for z in choices if pow(z, d, mod) == 1]
                    require(len(roots) == 1)
                    base = next(z for z in choices if z != roots[0])
                    modulus = p**(a*n)
                    y = evaluate(u, base, modulus)
                    require(y % p == pow(base, j, p))
                    require(pow(y, d, modulus) == 1)
                    # Independent simple-root lift by modular Newton iteration.
                    z = pow(base, j, p)
                    for _ in range((a*n).bit_length()):
                        z = (z-(z**d-1)*pow(d*z**(d-1), -1, modulus)) % modulus
                    require(y == z)
                    lifts += 1
                    x = roots[0]
    return polynomials, lifts

def budgets():
    count = 0
    for k in range(1, 6):
        for cs in permutations((2,4,6,10,12), k):
            residual = F(1)
            masses = []
            for c in cs:
                logq = residual/(c+1)
                residual -= c*logq
                require(logq == residual)
                masses.append(c*logq)
            require(residual == F(1, prod(c+1 for c in cs)))
            require(sum(masses) == 1-residual)
            if cs == (2,):
                require(sum(masses) == F(2,3))
            if cs == (2,4):
                require(sum(masses) == F(14,15))
            count += 1
    for ratio in (F(1,2), F(1,4), F(1,10), F(1,100)):
        require(sum(ratio**j for j in range(1,50)) <= ratio/(1-ratio))
    return count

if __name__ == "__main__":
    print("Polynomial lifts, numerical root lifts", *controls())
    print("Exponent budgets", budgets())
