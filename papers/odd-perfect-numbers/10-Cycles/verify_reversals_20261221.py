"""Exact checks for Immediate-reversals-2026-12-21.md. Standard Python 3.10+."""
from fractions import Fraction as F
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Run without -O")

def val(n, p):
    r = 0
    while n % p == 0:
        n //= p
        r += 1
    return r

def sig(p, a):
    return (p**(a+1)-1)//(p-1)

def cases():
    for p in range(3, 1800, 2):
        if all(p % d for d in range(3, isqrt(p)+1, 2)):
            for a in range(1, 81):
                if p**a >= 10**36:
                    break
                S = sig(p,a)
                if S % 4:
                    yield p, a, S

def test_pairs():
    rows = list(cases())
    count = overshoot = full = both = 0
    best = (F(0),)
    for i, (p,a,S) in enumerate(rows):
        for q,b,T in rows[:i]:
            if p == q or S % q or T % p or S*T % 4 == 0:
                continue
            count += 1
            t, j = min(a,val(T,p)), min(b,val(S,q))
            u, v = F(t,a), F(j,b)
            both += min(u,v) > F(1,2)
            overshoot += (p**t > q**b or q**j > p**a)
            full += max(u,v) == 1
            score = max(u,v)+4*u*v
            best = max(best,(score,p,a,q,b,u,v))
            assert score <= 3 and u*v <= F(9,16)
            assert (1+max(u,v))/(1-u*v) <= 4
            if max(u,v) == 1:
                assert min(u,v) <= F(1,2)
            if max(u,v) < 1:
                assert (p**t*q**j)**3 < p*q*(p**a*q**b)**2
            # Multiply the log inequality by ab and compare integer powers.
            L, R = a*(4*t*j-3*t*b), b*(4*t*j-3*j*a)
            if L > 0 or R > 0:
                assert p**max(L,0)*q**max(R,0) <= p**max(-L,0)*q**max(-R,0)
    print("components, reciprocal pairs, full side, overshoot, both > half:",
          len(rows),count,full,overshoot,both)
    print("max score and witness (score,p,a,q,b,u,v):",best)

def solve(M,r):
    n = len(r)
    A = [[F(i==j)-M[i][j] for j in range(n)]+[F(r[i])] for i in range(n)]
    for i in range(n):
        k = next(k for k in range(i,n) if A[k][i])
        A[i], A[k] = A[k], A[i]
        A[i] = [x/A[i][i] for x in A[i]]
        for k in range(n):
            if k != i:
                A[k] = [x-A[k][i]*y for x,y in zip(A[k], A[i])]
    return [row[-1] for row in A]

def walk(factors):
    p, a = zip(*factors)
    V = range(len(p))
    S = [sig(*f) for f in factors]
    H = prod(x**y for x,y in factors)
    assert prod(S) < 2*H and prod(S)%4
    d = list(a)
    P = [[F(0) for _ in V] for _ in V]
    c = list(S)
    for i in V:
        for j in V:
            k = min(val(c[j],p[i]),d[i])
            P[i][j] = F(k,a[i])
            d[i] -= k
            c[j] //= p[i]**k
    assert F(prod(S),H).numerator == prod(c)
    tau = solve(P,[1 for _ in V])
    E = [(i,j) for i in V for j in V if P[i][j]]
    # Independently count last steps of runs via expected vertex visits.
    r = [sum(P[i][j]*(1-P[j][i]) for j in V) for i in V]
    direct = solve(P,r)  # counts LAST steps, including before exit
    K, cost = [], []
    for i,j in E:
        u,v = P[i][j],P[j][i]
        denom = 1-u*v
        cost.append((1+v)/denom)
        K.append([(P[j][k]*(h==j and k!=i)+v*P[i][k]*(h==i and k!=j))/denom
                  for h,k in E])
        assert cost[-1] <= 4 and sum(K[-1]) <= 1
    runs = solve(K,[1]*len(E))
    steps = solve(K,cost)
    for i in V:
        def initial(vec):
            return sum(P[i][j]*x for (h,j),x in zip(E,vec) if h==i)
        assert initial(runs) == direct[i]
        assert initial(steps) == tau[i]-1 <= 4*direct[i]
    print(factors, "c =",c,"visits =",list(map(str,tau)), "runs =",list(map(str,direct)))
    return tau,direct

test_pairs()
t,r = walk([(3,2),(13,2),(61,2)])
assert t == [6,6,4]
walk([(3,4),(11,2),(7,2)])
walk([(3,2),(13,8)])
walk([(5,1),(3,2),(13,2)])
walk([(3,2),(7,2),(13,2),(19,2)])
def cycles():
    from collections import Counter
    W = [(p,a,S) for p,a,S in cases() if p < 80 and a <= 10]
    links = {x: [(y,min(x[1],val(y[2],x[0]))) for y in W
                 if x[0]!=y[0] and y[2]%x[0]==0] for x in W}
    counts = Counter()
    best = {}
    def visit(path,t):
        for y,j in links[path[-1]]:
            if y == path[0]:
                if len(path) == 2:
                    continue
                ts = t+[j]
                R = prod(p for p,a,S in path)
                L = prod(p-1 for p,a,S in path)
                C = prod(S for p,a,S in path)//prod(p**v for (p,a,S),v in zip(path,ts))
                D = prod(p**(a-v) for (p,a,S),v in zip(path,ts))
                X = max(p**a for p,a,S in path)
                Delta = R*D-L*C
                assert D>=3 and Delta>0 and Delta*X <= D*C*(R-L)
                assert X < R*D**2
                partial = all(v<a for (_,a,_),v in zip(path,ts))
                if partial or R>=2*L:
                    assert X < D**3
                    assert sum((F(a-v,a) for (_,a,_),v in zip(path,ts)),F(0)) > F(1,3)
                group = (len(path),partial,R>=2*L)
                counts[group] += 1
                score = prod(F(v,a) for (_,a,_),v in zip(path,ts))
                best[group] = max(best.get(group,(F(0),)), (score,[(p,a,v) for (p,a,_),v in zip(path,ts)]))
            elif (len(path)<5 and y[0]>path[0][0] and all(y[0]!=x[0] for x in path)):
                T = path+[y]
                V = prod(S for p,a,S in T)
                if V%4 and V < 2*prod(p**a for p,a,S in T):
                    visit(T,t+[j])
    for x in W:
        visit([x],[])
    print("cycles by (length, all partial, Z>=2), count, largest product and (p,a,t) witness:")
    for g in sorted(counts):
        print(g,counts[g],best[g])
    print("cycle count",sum(counts.values()))

cycles()
print("All assertions passed.")

