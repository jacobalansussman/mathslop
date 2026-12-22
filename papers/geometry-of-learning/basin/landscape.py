"""Exact rational checks for the smooth training construction. No optimizer needed."""
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from math import prod
import random,json

def degree(k):return k-k%2

def scale(k):return 64 if k==3 else 4*(4*k)**degree(k)

def residual(u,t,k):
    return (u if k%2==0 else 1)*prod(u-(k-2*j)*t for j in range(1,k))

def rowscore(rows,z,t):
    k=len(rows[0]); d=degree(k)
    return (sum((v*v-t*t)**d for v in z)+
            sum(residual(sum(z[i] for i in row),t,k)**2 for row in rows))

def a(s,d):return s**(2*d)*(1-2*s*s)

def loss(rows,z,t,s):
    k=len(rows[0]); d=degree(k)
    return (1-t**(2*d)+a(s,d))**2+scale(k)*rowscore(rows,z,t)

def mono(rows,z):return sum(all(z[i]==z[R[0]] for i in R) for R in rows)

def profile(r,d,ok):
    b=1+min(0,a(r,d))
    return max(0,b-int(ok)*r**(2*d))**2

def tests():
    rng=random.Random(241223)
    fixed=trials=signs=profiles=0
    for k in range(3,10):
        d=degree(k); c=scale(k)
        h=F(d,2*(d+1))**d/(d+1)
        assert h>0 and (k!=3 or (1+h)**2==F(784,729))
        for u in range(k+1):
            assert (residual(k-2*u,1,k)!=0)==(u in (0,k))
        for trial in range(36):
            n=5
            rows=[tuple(rng.randrange(n) for _ in range(k)) for _ in range(7)]
            if trial%3==0: rows.append((0,)*k)
            if trial%3==1: rows=[(0,1)+R[2:] for R in rows]
            assert loss(rows,[0]*n,0,0)==1 and loss(rows,[0]*n,0,1)==0
            sol=[]
            for v in product((-1,1),repeat=n):
                bad=mono(rows,v)
                assert rowscore(rows,v,1)==residual(k,1,k)**2*bad
                r=F(1,2)
                assert (loss(rows,[r*x for x in v],r,0)<1)==(bad==0)
                if bad==0: sol.append(v)
                signs+=1
            for r in [F(0),F(1,4),F(1,2),F(2,3),F(3,4),F(1)]:
                b=1+min(0,a(r,d))
                s=r if a(r,d)<0 else 0
                if sol and b>=r**(2*d):
                    assert loss(rows,[r*x for x in sol[0]],r,s)==profile(r,d,True)
                elif not sol or b==0:
                    assert loss(rows,[0]*n,0,s)==profile(r,d,bool(sol))
                else:
                    # t^(2d)=b. Check the residual in that variable directly.
                    assert 0<b<r**(2*d) and (1-b+a(s,d))**2==profile(r,d,True)
                profiles+=1
            for _ in range(25):
                z=[F(rng.randint(-10,10),10) for i in range(n)]
                t=F(rng.randint(-10,10),10); s=F(rng.randint(-10,10),10)
                M=max(map(abs,z+[t])); r=max(M,abs(s))
                score=loss(rows,z,t,s)
                if M and c*rowscore(rows,z,t)<4*M**(2*d):
                    assert 0 not in z and mono(rows,[x>0 for x in z])==0
                assert score>=profile(r,d,bool(sol))
                if r<=F(1,2) and not sol:assert score>=1+r**(2*d)
                trials+=1
            fixed+=1
    # Complete small rational grid, all multisets of two triples on three variables.
    grid=cases=0
    for rows in combinations_with_replacement(combinations_with_replacement(range(3),3),2):
        cases+=1
        sol=any(not mono(rows,z) for z in product((-1,1), repeat=3))
        for Z in product(range(-2,3),repeat=4):
            z=Z[:3];t=Z[-1];M=max(map(abs,Z))
            e=64*rowscore(rows,z,t)
            if e<4*M**4:assert t and 0 not in z and mono(rows,[x>0 for x in z])==0
            if not sol: assert e>=4*M**4
            grid+=1
    return dict(arities=list(range(3,10)),tasks=fixed,sign_checks=signs,profile_checks=profiles,
                rational_points=trials,all_two_triple_tasks=cases,integer_grid=grid,
                trapped_peak_k3="784/729",escape_loss_half_k3="225/256")

if __name__=='__main__':print(json.dumps(tests(),indent=2))
