"""A scalar task and a stronger response-mixing interface. All live probes in the half cube."""
from random import Random
from itertools import combinations,combinations_with_replacement,product
from math import comb,prod
from fractions import Fraction as F
from functools import lru_cache
from sympy import Matrix
from symmetry import phi,power,check
import json

def scale(k):return 64 if k==3 else 4*(4*k)**(k-k%2)
def cols(m,r):
    return list(combinations_with_replacement(range(m),r))
def features(y,terms):return [prod(y[i] for i in term) for term in terms]
def mix(rows,args):
    return [sum(c*phi(A,z,t) for z,t,c in args) for A in rows]
def baseline(z,t,k):
    p=power(k)
    return (1-t**p)**2+scale(k)*sum((v*v-t*t)**(p//2) for v in z)

def hidden(rows,coefs):
    k=len(rows[0]);m=len(rows);calls=[0,0]
    def outer(y):
        return sum(coeff*prod(y[i] for i in term) for term,coeff in coefs.items() if coeff)
    def scalar(z,t):
        check(max([abs(a) for a in z]+[abs(t)])<=F(1,2))
        calls[0]+=1
        return baseline(z,t,k)+scale(k)*outer(mix(rows,[(z,t,1)]))
    def richer(args):
        check(all(max([abs(a) for a in z]+[abs(t)])<=F(1,2) for z,t,c in args))
        calls[1]+=1
        return outer(mix(rows,args))
    return scalar,richer,calls

@lru_cache(None)
def interpolate(nodes):
    W=Matrix([[x**j for j in range(len(nodes))] for x in nodes]).inv()
    return [[F(int(v.p),int(v.q)) for v in W.row(i)] for i in range(len(nodes))]
def coeff(W,values,i):return sum(a*b for a,b in zip(W[i],values))
def diagnose(n,K,R,scalar):
    # Unknown k and unknown degree <= R. Identify the leading degree and parity.
    N=2*K*max(2,R); nodes=tuple(F(j,2*N) for j in range(N+1))
    W=interpolate(nodes)
    one=[scalar([a]*n,0) for a in nodes]
    p=next(i for i in range(1,N+1) if coeff(W,one,i))
    d=p//2
    pure=[scalar([0]*n,a) for a in nodes]
    k=d if d>=4 and coeff(W,pure,p)+2==scale(d)*n else d+1
    check(k<=K and power(k)==p)
    return k

def find_rows(n,k,R,scalar):
    p=power(k);C=scale(k)
    nodes=tuple(F(j,2*R) for j in range(R+1))
    W=interpolate(tuple(a**p for a in nodes))
    values={}
    for size in range(k+1):
        for S in combinations(range(n),size):
            sample=[scalar([a if i in S else 0 for i in range(n)],0)-1 if a else 0 for a in nodes]
            values[S]=coeff(W,sample,1)/C-size
    denom=sum((-1)**(k-i)*comb(k,i)*i**p for i in range(k+1))
    out={}
    for A in combinations(range(n),k):
        w=sum((-1)**(k-i)*sum(values[S] for S in combinations(A,i)) for i in range(k+1))/denom
        if w:out[A]=w
    return list(out),{(i,):v for i,v in enumerate(out.values())}

def solve(n,k,R,rows,linear,scalar,richer,c,rng):
    p=power(k);m=len(rows)
    terms=[T for r in range(2,R+1) for T in cols(m,r)]
    # Exact readout fit to synthetic response features. Generate independent design
    # before live queries, then undo the shared input scale in each hidden layer.
    D=len(terms);den=18
    for trial in range(12):
        probes=[];X=[]
        for _ in range(D):
            args=[([rng.randint(-9,9) for x in range(n)],0,rng.randint(1,3) if c>1 else 1) for j in range(c)]
            probes.append(args)
            X.append(features(mix(rows,args),terms))
        # This is an ordinary determinant test over the rationals.
        M=Matrix(X).to_DM()
        if M.det():break
    else:raise ArithmeticError('no full-rank design found')
    response=[]
    for probe in probes:
        args=[([F(x,den) for x in z],t,C) for z,t,C in probe]
        if c==1:
            z,t,_=args[0]
            raw=(scalar(z,t)-baseline(z,t,k))/scale(k)
        else:raw=richer(args)
        observed=raw-sum(w*v for w,v in zip(linear.values(),mix(rows,args)))
        rhs=F(observed)*den**(p*R)
        check(rhs.denominator==1)
        response.append(rhs.numerator)
    ans,div=M.solve_den(Matrix(response).to_DM())
    sol=dict(linear)
    for key,u in zip(terms,ans.to_Matrix()):
        sol[key]=F(int(u),int(div)*den**(p*(R-len(key))))
    check(all(v.denominator==1 for v in sol.values()))
    return sol,trial+1

def tests():
    rng=Random(1222051);out=[]
    for k,c,R in [(3,2,2),(4,1,2),(5,1,2),(3,3,3),(4,2,3),(5,2,3)]:
        m=5;n=8; record=dict(k=k,streams=c,bound=R,tasks=0,scalar=0,mixed=0,weights=0,zeros=0,negatives=0,design_attempts=0)
        for r in [1,2,R]:
            rows=sorted(rng.sample(list(combinations(range(n),k)),m))
            coefs={(i,):rng.randrange(1,5) for i in range(m)}
            for j in range(2,R+1):
                for T in cols(m,j):
                    coefs[T]=rng.choice([-3,-1,0,0,0,1,2,4]) if j<=r else 0
            scalar,mix_oracle,calls=hidden(rows,coefs)
            learned_k=diagnose(n,5,R,scalar)
            learned_A,linear=find_rows(n,learned_k,R,scalar)
            fit,attempts=solve(n,learned_k,R,learned_A,linear,scalar,mix_oracle,c,rng)
            check(learned_k==k and learned_A==rows and fit==coefs)
            record['tasks']+=1;record['scalar']+=calls[0];record['mixed']+=calls[1]
            record['weights']+=len(coefs);record['zeros']+=sum(not v for v in coefs.values())
            record['negatives']+=sum(v<0 for v in coefs.values());record['design_attempts']+=attempts
        out.append(record)
    return out
if __name__=='__main__':print(json.dumps(tests(),indent=2))
