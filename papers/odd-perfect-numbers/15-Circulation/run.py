"""Offline verification. Compare all certificates, then run every companion check."""
from fractions import Fraction as F
from itertools import product
from math import gcd, prod, isqrt
from pathlib import Path
import json, subprocess, sys
import learn

base=Path(__file__).resolve().parent
def need(ok):
    if not ok:raise ValueError("certificate failure")

def verify(t):
    ban=t['forbidden']
    T=t['transitions']
    H={s:F(v) for s,v in t['potential'].items()}
    rate=F(t['rate'])
    states={''}|{b[:i] for b in ban for i in range(len(b))}
    need(set(T)==set(H)==states and min(H.values())>=0)
    need(F(t['credit'])==H[''])
    period=t['period']
    need(all(b not in period*7 for b in ban))
    need(sum(F(1,int(a)) for a in period)==len(period)*rate)
    count=0
    for s in states:
        for a in '1234':
            z=s+a
            if any(b in z for b in ban):
                need(a not in T[s])
                continue
            while z not in states:z=z[1:]
            need(T[s][a]==z and F(1,int(a))+H[z]<=H[s]+rate)
            count+=1
    return count

def finite(t):
    seen=allowed=0
    T=t['transitions']
    for n in range(9):
        for w in product('1234',repeat=n):
            s=''
            for a in w:
                s=T[s].get(a)
                if s is None:break
            legal=not any(v in ''.join(w) for v in t['forbidden'])
            need((s is not None)==legal)
            if legal:
                need(sum(12//int(a) for a in w)<=12*(n*F(t['rate'])+F(t['credit'])))
                allowed+=1
            seen+=1
    return seen,allowed

def sigma(p,a):
    return (p**(a+1)-1)//(p-1)

def controls():
    # Genuine even perfect numbers as controls of (4), with 2 in the support.
    # The 2 at the demand side can now be split. Test after including that
    # copy in the full target 2N rather than using odd-only equation (4).
    evens=[]
    for r in (2,3,5,7,13,17,19):
        p=2**r-1
        need(all(p%i for i in range(2,isqrt(p)+1)))
        N=2**(r-1)*p
        need(sigma(2,r-1)*sigma(p,1)==2*N)
        evens.append(N)
    # Descartes' formal factorization. Component products are pairwise
    # coprime but the last component is composite, so use formal sums.
    rows=[(3,2),(7,2),(11,2),(13,2),(22021,1)]
    N=prod(p**a for p,a in rows)
    pseudo=prod(sigma(p,a) for p,a in rows)
    actual=prod(sigma(p,a) for p,a in rows[:-1])*sigma(19,2)*sigma(61,1)
    need(19**2*61==22021 and pseudo==2*N and actual!=pseudo)
    cuts=0
    for bits in product((0,1),repeat=5):
        def side(j,fn):
            return prod(fn(p,a) for (p,a),b in zip(rows,bits) if b==j)
        X,Y=[side(j,pow) for j in (0,1)]
        sx,sy=[side(j,sigma) for j in (0,1)]
        W,A=gcd(X,sx),gcd(Y,sy)
        need(Y*sy*W==N*A*2**bits[-1])
        cuts+=1
    # Check the selected lengths, integer log-form eliminations and
    # cubefree decomposition in the rate argument on local prime rows.
    primes=[n for n in range(3,251,2) if all(n%i for i in range(2,isqrt(n)+1))]
    grouped={}
    cyclo=cubes=pairs=0
    for x in primes:
        for n in range(3,34,2):
            v=sigma(x,n-1)
            for r in primes:
                if n%r==0:
                    need(v%sigma(x,r-1)==0)
                    cyclo+=1
                if v%r:continue
                w=v
                e=0
                while w%r==0:
                    w//=r
                    e+=1
                u=(x-1)*w
                need(x**n-1==u*r**e)
                need(v==w*r**(e%3)*(r**(e//3))**3)
                grouped.setdefault(r,[]).append((x,n,u,e))
                cubes+=1
    for a in grouped.values():
        for i,(x,n,u,e) in enumerate(a):
            for y,j,v,f in a[:i]:
                if x==y:continue
                need(x**(n*f)*v**e!=y**(j*e)*u**f)
                pairs+=1
    return dict(even_perfect=evens,formal_cut_checks=cuts,spoof=N,
                formal_sum=pseudo,actual_sum=actual,selected_lengths=cyclo,
                cube_reductions=cubes,nonzero_forms=pairs)

def hitting():
    # Independently solve hitting times and stationary equations on positive
    # rational flows. One unit of drift is transported out of vertex zero.
    from runpy import run_path
    solve=run_path(str(base/'escape'/'check.py'))['solve']
    import random
    rng=random.Random(118)
    cases=0
    for n in range(3,10):
        for rep in range(8):
            M=[[0]*n for _ in range(n)]
            for trial in range(rep+1):
                cycle=rng.sample(range(n),n)
                for i,j in zip(cycle,cycle[1:]+cycle[:1]):M[i][j]+=2
            M[0][1]+=1
            h=list(map(sum,M))
            H=sum(h)
            P=[[F(z,s) for z in row] for s,row in zip(h,M)]
            A=[[int(i==j)-P[i][j] for j in range(n)] for i in range(n)]
            def bound(v):
                order=sorted(range(n),key=lambda i:-v[i])
                out=F(1)
                for k in range(1,n):
                    C=sum(M[i][j] for i in order[:k] for j in order[k:])
                    need(C>0)
                    out*=1+F(1,C)
                return out
            pi=solve([[1]*n]+list(zip(*A))[1:],[1]+[0]*(n-1))
            r=[v/u for v,u in zip(pi,h)]
            need(max(r)/min(r)<=bound(r))
            for j in range(n):
                mat=A[:]
                mat[j]=[int(j==i) for i in range(n)]
                t=solve(mat,[int(i!=j) for i in range(n)])
                need(t[j]==0 and min(t)>=0 and 1+max(t)/H<=bound(t))
                cases+=1
    return cases

def run():
    if sys.argv[1:] not in ([],['--write']):raise ValueError("unexpected flag")
    for name,method in [('learning',learn.run),('adaptive',learn.refine),('arithmetic',controls)]:
        path=base/'data'/(name+'.json')
        a=json.dumps(method(),default=str,indent=2,sort_keys=True)+'\n'
        if '--write' in sys.argv:path.write_text(a,encoding='utf8')
        need(path.read_text(encoding='utf8')==a)
    models=json.loads((base/'data/learning.json').read_text())
    need(models[-1]['forbidden']==['111','112','121','211','11311','11411'])
    print("Table columns are rate, witness, state count and transitions")
    for m in models:print(m['rate'],m['period'],len(m['transitions']),verify(m))
    fit=json.loads((base/'data/adaptive.json').read_text())
    alt=fit['selected']
    need(set(alt['forbidden'])<=set(models[-1]['forbidden']))
    need(alt['rate']==models[-1]['rate'])
    print("Adaptive states, transitions, probes",len(alt['transitions']),verify(alt),fit['trace'][-1]['queries'])
    print("Words checked, words accepted",*finite(models[-1]))
    print("Local arithmetic",json.loads((base/'data/arithmetic.json').read_text()))
    print("Rational hitting times checked",hitting())
    for folder in ('arithmetic','cycles','escape','pairs'):
        out=subprocess.run([sys.executable,'-B','check.py'],cwd=base/folder,
                           text=True,capture_output=True)
        if out.returncode:raise ArithmeticError(out.stderr)
        print(folder,out.stdout.strip(),sep='\n')
    print("All replay checks passed")
if __name__=='__main__':run()
