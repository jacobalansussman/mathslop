"""Rational sweep controls. Solver and network family adapted from 18-Short-Returns/flow/check.py."""
from fractions import Fraction as F
from itertools import combinations


def require(condition):
    if not condition:
        raise ArithmeticError("failed exact flow check")


def solve(a, b):
    w = [list(map(F, row)) + [F(t)] for row, t in zip(a, b)]
    for i in range(len(w)):
        j = next(j for j in range(i, len(w)) if w[j][i])
        w[j], w[i] = w[i], w[j]
        w[i] = [x / w[i][i] for x in w[i]]
        for j in range(len(w)):
            if j != i:
                w[j] = [x - w[j][i] * y for x, y in zip(w[j], w[i])]
    return [r[-1] for r in w]


def network(size, seed):
    # Row/column drift is -1 at 0 and positive everywhere else.
    m = [[F(0) for j in range(size)] for i in range(size)]
    for i in range(size-1):
        for j in range(i+1, size):
            if j == i + 1 or (seed * (i+j) + i*j) % 5 == 3:
                s = 2 + (11*i + 9*j + seed) % 4
                m[i][j] = m[j][i] = F(s)
        m[i][i+1] += 1-F(i, 2*size)
    if seed % 2:
        for i in range(size):
            j = (i+1) % size
            m[i][j] += 2
    return m


from random import Random

def data(m):
    s=range(len(m))
    h=[sum(row) for row in m]
    eq=[[int(i==j)*h[i]-m[j][i] for j in s] for i in s]
    eq[0]=h
    r=solve(eq,[1]+[0]*(len(m)-1))
    return r,h

def cycle_mix(n,seed):
    """Prescribe rational densities, cycles of varying lengths, orientation and ties."""
    rand=Random(seed)
    r=[F(rand.randint(1,3 if seed%2 else 5)) for _ in range(n)]
    r[0],r[1]=F(1),F(5)
    c=[[F(0)]*n for _ in range(n)]
    for k in range(n+3):
        seq=rand.sample(range(n),rand.randint(2,n) if k else n)
        f=F(rand.randint(1,12))
        for i,j in zip(seq,seq[1:]+seq[:1]):
            c[i][j]+=f
    return [[v/r[i] for v in row] for i,row in enumerate(c)]

def verify(m):
    r,h=data(m)
    n=len(m)
    s=range(n)
    pi=[r[i]*h[i] for i in s]
    assert sum(pi)==1 and min(pi)>0
    assert all(pi[i]==sum(m[j][i]*r[j] for j in s) for i in s)
    levels=sorted(set(r))
    prefix=[F(0)]
    volume=[F(0)]
    in_flow=[]
    costs=[]
    mix=[h[i]*levels[0] for i in s]
    for a,t in zip(levels,levels[1:]):
        low=[i for i in s if r[i]<=a]
        high=[i for i in s if r[i]>a]
        K=sum(m[i][j] for i in low for j in high)
        J=sum(m[i][j] for i in high for j in low)
        vol=sum(h[i] for i in high)
        b=K-J
        assert b>0
        flow=sum(m[i][j]*r[i] for i in low for j in high)
        assert flow==sum(m[i][j]*r[i] for i in high for j in low)
        assert flow<=a*K
        in_flow.append(flow)
        costs.append(J*K/(b*vol))
        prefix.append(prefix[-1]+(t-a)*J*K/b)
        volume.append(volume[-1]+(t-a)*vol)
        for i in high:
            mix[i]+=(t-a)*h[i]
    assert mix==pi
    L=range(len(levels))
    atoms=[sum(pi[i] for i in s if r[i]==t) for t in levels]
    assert prefix[-1]<=1-max(atoms)
    for i in L:
        assert prefix[i]<=sum(atoms[:i])
        assert prefix[-1]-prefix[i]<=sum(atoms[i+1:])
    spans=0
    for i,j in combinations(L,2):
        assert prefix[j]-prefix[i]<=sum(atoms[i+1:j])+min(in_flow[i],in_flow[j-1])
        spans+=1
    return prefix[-1],costs,spans,len(levels)<n

def sharp(n,z):
    r=[1-F(1,2)*z**i for i in range(n-1)]+[F(1)]
    m=[[F(0)]*n for _ in range(n)]
    for i in range(n):m[i][(i+1)%n]=1/(n*r[i])
    total,*_=verify(m)
    assert total==F(n-1,n)-F(n-2,n)*z
    return total

def chain(n):
    """Concentrated endpoint family in 18-Short-Returns, flow Section 6. Direct edge solve."""
    k=n**3
    s=[n+F(k,t*(t+1)) for t in range(k,0,-1)]
    u=[1-F(i,2*k) for i in range(k)]
    h=[F(0)]*(k+1)
    r=[F(1)]*(k+1)
    c=[]
    for i in range(k):
        h[i]+=s[i]+u[i]
        h[i+1]+=s[i]
        r[i+1]=r[i]*(s[i]+u[i])/s[i]
        c.append(s[i]*(s[i]+u[i])/u[i])
    normal=sum(a*b for a,b in zip(r,h))
    # For a reversible path the integral equals the forward flow summed over links.
    cost=sum(x*(b-a) for x,a,b in zip(c,r,r[1:]))/normal
    assert cost==F(1,2)
    height=sum(h)
    best=None
    suffix=F(0)
    for j in range(k-1,-1,-1):
        suffix+=h[j+1]
        ratio=c[j]/suffix
        if best is None or ratio<best[0]:best=(ratio,j)
    return [n,round(float(r[k]*h[k]/normal),6),round(float(h[k]/height),6),round(float(best[0]),6)]

def run():
    families=[network(n,i) for n in range(3,9) for i in range(6)]
    families.extend(cycle_mix(n,i) for n in range(3,12) for i in range(35))
    out=[verify(m) for m in families]
    print("Rational networks, with ties, all spans",len(out),sum(o[3] for o in out),sum(o[2] for o in out))
    print("Cycle integral at n=9, z=1/1000000",sharp(9,F(1,10**6)))
    print("Earlier path control [n, stationary endpoint, size endpoint, minimum cut score]")
    for n in (3,5,8,12):
        print(chain(n))
if __name__=="__main__":
    run()
