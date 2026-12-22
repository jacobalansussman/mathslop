"""Rational certificate for the three-direction ordered improvement, and finite greedy checks."""
import sympy as s
import numpy as np
import json
from scipy.linalg import expm
from itertools import product

def ordered():
    D=s.diag(1,4,4)
    B=s.Matrix([[0,0,1],[0,0,-2],[1,-2,0]])
    M=D+B
    z=s.Matrix([1,1,0])
    for A in [M,7*s.eye(3)-M]:
        assert all(A[:k,:k].det()>0 for k in [1,2,3])
    H=D.inv()-M.inv()
    c=lambda x:x.dot(x)
    rate=-(D.inv()*z).dot(B*z)/2
    curvature=((D.inv()*M*z).dot(B*z)+(D.inv()*z).dot(B*M*z))/2
    assert rate==0 and curvature==-s.Rational(1,8)
    # The unit y=z/sqrt(2) accounts for a factor of two in all quadratic forms.
    w=z; r=z
    for k in range(1,41):
        w=-M*w/(2*k)
        r=r+w
    # Scalar Taylor remainder on [0,7/2] by symmetric spectral calculus.
    err=s.Rational(7,2)**41/s.factorial(41)
    hnorm=max(sum(abs(x) for x in H.row(i)) for i in range(3))
    center=(z.dot(M.inv()*z)+r.dot(H*r))/4
    spread=hnorm*err*(2+err)/2
    assert s.Rational(30807144,10**8)<center-spread<center+spread<s.Rational(30807145,10**8)
    a=s.symbols('a')
    w=D.inv()*z
    assert w.dot((D+a*B)*w)==z.dot(w)
    return {'static':'5/16','first':str(rate),'second':str(curvature),
            'pulse_area_open_interval':['0.30807144','0.30807145']}

def greedy():
    # Each trial compares the greedy block with a witness decomposition.
    rng=np.random.default_rng(711)
    trials=0
    for _ in range(120):
        A=rng.normal(size=(5,4,2))
        for B in A:B/=np.linalg.norm(B,2)
        coeff=rng.normal(size=(5,2))
        v=sum(B@x for B,x in zip(A,coeff))
        v/=np.linalg.norm(v)
        y=v+.04*rng.normal(size=4)
        y/=np.linalg.norm(y)
        delta=np.linalg.norm(v-y)
        if delta>=.29:continue
        R=sum(np.linalg.norm(x) for x in coeff)/np.linalg.norm(sum(B@x for B,x in zip(A,coeff)))
        r=y.copy();L=0.;eps=.33
        for j in range(100000):
            q=np.linalg.norm(r)
            if q<=eps:break
            assert (R+L)*(q-delta)**2<=R*(1-delta)**2+1e-9
            B=max(A,key=lambda M:np.linalg.norm(M.T@r))
            u=B.T@r
            assert q*(q-delta)<=(R+L)*np.linalg.norm(u)+1e-10
            L+=np.linalg.norm(u)
            old=r.copy()
            r=r-B@u
            if np.linalg.norm(r)<=eps:
                left=0.;right=1.
                for _ in range(55):
                    t=(left+right)/2
                    if np.linalg.norm(old-t*(B@u))>eps:left=t
                    else:right=t
                cost=L-(1-right)*np.linalg.norm(u)
                assert cost**2<=(j+1)*(1-eps**2)+1e-9
                assert abs(np.linalg.norm(old-right*(B@u))-eps)<1e-9
        assert np.linalg.norm(r)<=eps and (1-eps)**2<=j*(1-eps**2)
        assert j<=1+R**2*(1-delta)**4/(3*(eps-delta)**6)
        trials+=1
    assert trials>=100
    return trials

def recursion():
    D=np.diag([1.,4.,4.])
    B=np.array([[0.,0.,1.],[0.,0.,-2.],[1.,-2.,0.]])
    y=np.array([1.,1.,0.])/np.sqrt(2.)
    costs=[]
    for M in [D-B,D,D+B]:
        E=expm(-M/8)
        costs.append((E,np.linalg.solve(M,np.eye(3)-E@E)/2))
    tail=np.linalg.inv(D)/2
    def value(x,n):
        if n==0:return x@tail@x
        return min(x@C@x+value(E@x,n-1) for E,C in costs)
    def direct(word):
        x=y; total=0.
        for i in word:
            E,C=costs[i]
            total+=x@C@x
            x=E@x
        return total+x@tail@x
    best=min(direct(w) for w in product(range(3),repeat=7))
    assert np.isclose(best,value(y,7))
    return round(float(best),9)
if __name__=='__main__':
    print(json.dumps({'ordered':ordered(),'greedy_trials':greedy(),
        'best_of_2187_words_then_D':recursion()},indent=2))
