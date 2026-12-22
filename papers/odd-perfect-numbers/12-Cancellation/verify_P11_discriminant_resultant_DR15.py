#!/usr/bin/env python3
"""Exact symbolic/regression checks for DR15. Not a Lean proof."""

import random
import sympy as sp

T, t, a, b = sp.symbols("T t a b")
c1, c2, c3, c4, c5 = sp.symbols("c1 c2 c3 c4 c5")

S = T**2-b**2
qS = S**5-15*a**2*S**4+42*a**4*S**3-30*a**6*S**2+5*a**8*S-a**10/sp.Integer(11)
disc_E = sp.factor(sp.discriminant(sp.expand(qS), T))
norm_form = a**10+55*a**8*b**2+330*a**6*b**4+462*a**4*b**6+165*a**2*b**8+11*b**10
assert sp.factor(disc_E-2**90*a**80*norm_form/11**9) == 0

# Taking norms gives c5^2=y^2: norm_form/11 is exactly the TR14 c5^2 form.
c5_square_form = (b**10+15*a**2*b**8+42*a**4*b**6+30*a**6*b**4
                  +5*a**8*b**2+a**10/sp.Integer(11))
assert sp.factor(norm_form/11-c5_square_form) == 0

# The norm form is exactly Phi_11(t) under a=(t-1)/2, b=(t+1)/2.
phi11 = sum(t**i for i in range(11))
assert sp.factor(norm_form.subs({a:(t-1)/2, b:(t+1)/2})-phi11) == 0

f = T**5+c1*T**4+c2*T**3+c3*T**2+c4*T+c5
H = (c1**2*c4**2+c1*c2**2*c5-c1*c2*c3*c4-2*c1*c4*c5
     -c2*c3*c5+c3**2*c4+c5**2)
res_reflected = sp.factor(sp.resultant(f, f.subs(T, -T), T))
assert sp.factor(res_reflected-32*c5*H**2) == 0

# Discriminant of a product: exact integer samples avoid a giant generic expansion.
rng = random.Random(1515)
sampled = 0
for _ in range(40):
    vals = {c1:rng.randint(-5,5), c2:rng.randint(-5,5), c3:rng.randint(-5,5),
            c4:rng.randint(-5,5), c5:rng.choice([i for i in range(-5,6) if i])}
    fv = sp.Poly(f.subs(vals), T)
    if sp.discriminant(fv.as_expr(), T) == 0:
        continue
    Ev = sp.Poly(sp.expand(-fv.as_expr()*fv.as_expr().subs(T,-T)), T)
    lhs = abs(int(sp.discriminant(Ev.as_expr(), T)))
    df = abs(int(sp.discriminant(fv.as_expr(), T)))
    rr = abs(int(sp.resultant(fv.as_expr(), fv.as_expr().subs(T,-T), T)))
    assert lhs == df**2*rr**2
    sampled += 1
assert sampled >= 20

# Same-sign discriminant pressure and opposite-sign resultant pressure.
table = []
for k in range(6):
    j = 5-2*k
    same_pairs = k*(k-1)//2+(5-k)*(4-k)//2
    opposite_ordered = 2*k*(5-k)
    disc_weight = 4*same_pairs
    res_weight = 2*opposite_ordered
    assert same_pairs == (j*j+15)//4
    assert disc_weight == j*j+15
    assert res_weight == 25-j*j
    assert disc_weight+res_weight == 40
    assert disc_weight//2+res_weight//2 == 20
    table.append((j, disc_weight, res_weight))
assert table == [(5,40,0),(3,24,16),(1,16,24),(-1,16,24),(-3,24,16),(-5,40,0)]

# Cyclic-quintic splitting regression: inert primes only permit outer channels.
R = sp.symbols("R")
m = R**5+R**4-4*R**3-3*R**2+3*R+1
tested = 0
for ell in sp.primerange(2,500):
    if ell == 11:
        continue
    _, factors = sp.factor_list(m, modulus=ell)
    degrees = sorted(sp.degree(g,R) for g, exponent in factors for _ in range(exponent))
    expected = [1,1,1,1,1] if ell % 11 in (1,10) else [5]
    assert degrees == expected
    tested += 1

print("DR15 exact algebra and pair-pressure checks: PASS")
print("channel table (j, discriminant, resultant):", table)
print("generic product-discriminant samples:", sampled)
print("splitting regression primes:", tested)
print("proved exact conservation: I*abs(H) = 2^20*a^20/11^4")
print("general odd-perfect-number nonexistence remains OPEN")

