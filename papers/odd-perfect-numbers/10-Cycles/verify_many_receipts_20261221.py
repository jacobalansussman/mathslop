"""Exact local tests for Many-receipts-2026-12-21.md. Python 3.9+, SymPy."""
from collections import defaultdict
from fractions import Fraction
from math import prod
from sympy import factorint, n_order, primerange

if not __debug__:
    raise RuntimeError("Assertions required")

P_LIMIT, N_LIMIT = 50000, 20000

def F(p):
    return p*p+p+1

def least_length(p, q):
    # p^2 divides 1 + q + ... + q^(n-1) iff (q-1)p^2 divides q^n-1.
    n = p*p if q % p == 1 else int(n_order(q, p*p))
    mod = (q-1)*p*p
    assert pow(q, n, mod) == 1
    for r in factorint(n):
        assert pow(q, n//r, mod) != 1
    return n

def spacing(q, rows):
    # No return or abundancy hypothesis required here. Rows sorted by base.
    assert q >= 7
    K, last, C = 0, 0, 1
    for p, k, c in rows:
        assert F(p) == q**k*c and c % q
        K += k
        C *= c
        if q**k <= 2*p+1:
            assert q**k <= c*c
        else:
            if last:
                assert last < k and q**(2*last) <= q**k*c*c
            last = k
    if last:
        assert q**(K+1) <= q**(2*last)*C*C
    else:
        assert q**K <= C*C

def main():
    targets, groups = defaultdict(list), defaultdict(list)
    inert, owners, seven = [], {}, []
    single, large, volume = [], [], 0
    for p in primerange(3, P_LIMIT):
        fs = {int(q): int(k) for q,k in factorint(F(p)).items()}
        assert F(p) == prod(q**k for q,k in fs.items())
        if p % 3 == 2:
            inert.append(p)
            assert all(q % 3 == 1 for q in fs)
            up = [q for q in fs if q > p]
            assert len(up) <= 1
            if up:
                q = up[0]
                w = F(p)//q
                assert fs[q] == 1 and 0 < w < p and (q+1) % p
                assert q not in owners
                owners[q] = p
                if 7 in fs and q != 7 and p > 5000:
                    seven.append((p, fs[7]))
        for q,k in fs.items():
            c = F(p)//q**k
            targets[q].append((p,k,c))
            n0 = least_length(p,q)
            assert 9*k < 8*(n0-1)
            single.append((Fraction(k,n0-1),p,q,k,n0))
            if q >= 7:
                assert 2*k < n0
                if 3*k >= n0:
                    assert c*c > 4*p
                    large.append((p,q,k,n0))
            for n in range(n0, N_LIMIT+1, n0):
                groups[q,n].append((p,k,c))
    for q, rows in targets.items():
        if q != 3:
            spacing(q,rows)
    assert F(137) == 7*37*73 and 137 not in owners.values()
    assert F(7) == 3*19 and F(11) == 7*19
    assert len(seven) >= 100
    sample = seven[:100]
    X = prod(p*p for p,_ in sample)
    Y = prod(F(p) for p,_ in sample)
    b7 = sum(k for _,k in sample)
    assert X < Y < 2*X and Y % 7**b7 == 0 and Y % 7**(b7+1)
    print("odd prime inputs below",P_LIMIT,"prime incidences",len(single))
    print("inert",len(inert),"assigned",len(owners),"unassigned",len(inert)-len(owners))
    print("selected inert inputs",len(sample),"range",sample[0][0],sample[-1][0],
          "v7(Y)",b7,"I(X)<2",Y < 2*X)
    print("spacing groups q>3",len(targets)-1,
          "max group size",max(len(v) for q,v in targets.items() if q>3))
    print("max singleton (ratio,p,q,k,n)",max(single))
    print("singleton hits q>3 with 3k>=n",len(large))
    multi, skipped, passed, largest, best = 0,0,0,0,None
    for (q,n),rows in sorted(groups.items()):
        P = prod(p*p for p,_,_ in rows)
        assert pow(q,n,(q-1)*P) == 1
        if prod(F(p) for p,_,_ in rows) > 2*P:
            skipped += 1
            continue
        K = sum(k for _,k,_ in rows)
        assert 9*K < 8*(n-1)
        if q > 3:
            spacing(q,rows)
        passed += 1
        largest = max(largest,len(rows))
        if len(rows)>1:
            multi += 1
            rec = (Fraction(K,n-1),q,n,[(p,k) for p,k,_ in rows])
            if best is None or rec > best:
                best = rec
    print("nonempty (q,n) groups n <=",N_LIMIT,"tested",passed,
          "skipped for I>2",skipped,"multi",multi,"largest tested",largest)
    print("max multi (ratio,q,n,[(p,k)])",best)
    assert multi > 0
    assert (7**9 > 1*6**9) and 7**8 < 6**9  # (7/6)^9 < 7
    print("PASS")

if __name__ == "__main__":
    main()
