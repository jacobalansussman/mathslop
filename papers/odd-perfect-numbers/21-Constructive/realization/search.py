"""Optional discovery search for the four bases. Verification uses check.py."""
from sympy import isprime

def compatible(p,m,q,n):
    return (pow(q,m,p) == 1 and pow(p,n,q) == 1
            and pow(q,m,p*p) != 1 and pow(p,n,q*q) != 1)

pairs = []
m = 10**14 + 1
# Both m and 4m+1 are prime candidates only when m is 1 mod 6.
m += (1-m) % 6
while len(pairs) < 4:
    p = 4*m+1
    if (isprime(m) and isprime(p) and
            all(compatible(p,m,q,n) for q,n in pairs)):
        pairs.append((p,m))
    m += 6
for p,m in pairs:
    print("base", p, "length factor", m)
