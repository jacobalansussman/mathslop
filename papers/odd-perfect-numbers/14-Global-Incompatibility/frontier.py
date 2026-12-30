"""Synthesize a visit counter and stress-test the frontier proof on rational flows."""
from collections import deque
from itertools import product
from fractions import Fraction as Q
from random import Random
from math import prod

def need(x):
    if not x:raise ArithmeticError("check failed")

def fail(trans,emit):
    # No false charge, at most one charge, and no evidence lost if a
    # trace is stopped after any prefix. Exact over arbitrarily long words.
    todo=deque([(0,False,"")])
    seen=set()
    while todo:
        i,paid,w=todo.popleft()
        if (i,paid) in seen:continue
        seen.add((i,paid))
        for e in (0,1):
            nxt=trans[i][e]
            out=emit[i][e]
            if out and (not e or paid):return w+str(e)
            if (e or paid) and not (out or paid):return w+str(e)
            todo.append((nxt,bool(out or paid),w+str(e)))
    return None

def synthesize():
    attempts=[]
    for n in (1,2):
        survivors=[]
        for t in product(range(n),repeat=2*n):
            tr=[t[i:i+2] for i in range(0,len(t),2)]
            for o in product((0,1),repeat=2*n):
                emit=[o[i:i+2] for i in range(0,len(o),2)]
                w=fail(tr,emit)
                attempts.append((n,t,o,w))
                if w is None:survivors.append((tr,emit))
        if survivors:break
    need(len(survivors)==1)
    return dict(machine=survivors[0],trials=len(attempts),witnesses=sorted(set(
        w for *_,w in attempts if w is not None)),one_state=[(o,w) for n,t,o,w in attempts if n==1])

def comparison():
    # Find the maximum coefficient in X < c*(A-B) within each
    # exact linear budget. Each condition is of the form cost > B+X.
    # Endpoints B/A=0 and 1 suffice after affine simplification.
    # If no earlier Euler cost, A*(1-X/A) = A-X.
    # Otherwise, (A+B)*(1-X/(A-B)) = (A+B)*(1-c).
    def possible(c):
        for A,B in [(Q(1),Q(0)), (Q(1),Q(1))]:
            X=c*(A-B)
            if min(A-X,(A+B)*(1-c))<B+X:return False
        return True
    best=max(Q(i,j) for j in range(1,65) for i in range(j+1) if possible(Q(i,j)))
    need(best==Q(1,2))
    return best

def row_step(v,P):
    return [sum(x*y for x,y in zip(v,c)) for c in zip(*P)]

def matvec(P,f):
    return [sum(x*y for x,y in zip(v,f)) for v in P]

def verify(M,p,E,B,steps=10):
    # Test the relaxation. No assertion that these are divisor sums.
    m=len(M)
    A=min(x for row in M for x in row if x)
    need(A>B>0 and all(M[i][i]==0 for i in range(m)))
    h=[sum(row) for row in M]
    b=[sum(c)-h[i]+B*(i==E) for i,c in enumerate(zip(*M))]
    need(min(b)>=0 and sum(b)==B)
    P=[[Q(x,t) for x in v] for v,t in zip(M,h)]
    unit=[Q(i==p) for i in range(m)]
    f=[unit]
    alpha=[Q(0)]
    W=[[h[p]*x for x in unit]]
    for n in range(1,steps+1):
        x=matvec(P,f[-1])
        alpha.append(x[p])
        x[p]=Q(0)
        f.append(x)
        W.append(row_step(W[-1],P))
    need(all(sum(t)<=1 for t in zip(*f)))
    leaks=0
    deterministic=False
    for n in range(1,steps+1):
        X=h[p]*(1-alpha[n])
        prev={p}
        used=set()
        early=False
        stopped=False
        cost=0
        for t in range(1,n+1):
            S={j for j in range(m) if W[t][j]}
            c={j:sum(M[i][j] for i in range(m) if i not in prev) for j in S}
            cost+=sum((c[j]+B*(j==E))*f[n-t][j] for j in S)
            need(cost<=X+B)
            if not stopped:
                need(not used.intersection(prev))
                used.update(prev)
                need(min(W[t][j] for j in S)>=A-B*early)
                need(sum(W[t][j]*(1-f[n-t][j]) for j in S)==X)
                if any(c.values()):leaks+=1
                stopped=any(c.values()) or p in S or t==n
                early=early or E in S
            prev=S
        if X<(A-B)/2:
            need(alpha[n]==1 and prev=={p})
            deterministic=True
        # Independent renewal reconstruction by convolution.
        need(W[n][p]==sum(alpha[j]*W[n-j][p] for j in range(1,n+1)))
        need((3-max(alpha[:n+1]))*W[n][p]<=2*h[p])
    return int(deterministic),leaks

def run():
    # Balanced flows on cycles with one redirected unit of drift.
    rng=Random(217)
    cases=[]
    for n in range(2,8):
        for rep in range(9):
            M=[[0]*n for i in range(n)]
            for _ in range(rep+1):
                order=rng.sample(range(n),n)
                weight=rng.choice([9,11,13])
                for i,j in zip(order,order[1:]+order[:1]): M[i][j]+=weight
            # Moving extra B units along the edge E->j creates b_j=B.
            E=rng.randrange(n)
            j=next(j for j in range(n) if M[E][j])
            M[E][j]+=5
            for p in range(n):cases.append(verify(M,p,E,5))
    # A deterministic first return at a singleton with branching in other classes.
    M=[[0,14,9],[9,0,0],[9,0,0]]
    for p in range(3):cases.append(verify(M,p,0,5))
    need(verify(M,0,0,5)[0]==1 and verify(M,1,0,5)[0]==0)
    return dict(monitor=synthesize(),price=comparison(),roots=len(cases),
                deterministic=sum(a for a,b in cases),leak_checks=sum(b for a,b in cases),
                times=len(cases)*10,frontier_checks=len(cases)*55)

if __name__=="__main__":print(run())
