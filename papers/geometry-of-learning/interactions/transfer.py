"""Independent transfer test. Nonlinear per-row responses are withheld from the fitter.
It sees one noisy column per h and uses an upper bound on the noise."""
from learner import F,fit,sp,require
from random import Random
from math import comb
import json
def dot(b,x):
    return sum(a*y for a,y in zip(b,x))
def train_blind(observed,eta,delta,k):
    b,_,_=fit(sp.Matrix(observed),[0]*k+[1])
    q=sum(map(abs,b))
    eps=max(abs(dot(b,row)-int(h==k)) for h,row in enumerate(observed))+eta*q
    require(eps<1)
    def certify(full):
        return (dot(b,full)+delta*q)/(1-eps)
    return b,eps,delta*q,certify
def tests():
    rng=Random(27451);eta=F(1,2**14);delta=F(1,2**12)
    results=[]
    for k in range(3,9):
        # Each sensor j is an undisclosed positive combination of local triangular
        # responses, with random centers, heights and an independent background.
        centers=list(range(k+1))*2
        rng.shuffle(centers)
        def make_feature(c):
            height=F(rng.randint(5,17),11)
            offset=F(rng.randrange(41),64)
            return [offset+height*max(F(0),1-F(3,4)*abs(h-c)) for h in range(k+1)]
        actual=list(zip(*(make_feature(c) for c in centers)))
        observed=[[x+rng.choice((-eta,eta)) for x in row] for row in actual]
        b,eps,noise,certify=train_blind(observed,eta,delta,k)
        n=9
        m=19
        rows=[rng.choices(range(n),k=k) for _ in range(m)]
        def query(A):
            hist=[0]*(k+1)
            for r in rows:hist[sum((A>>i)&1 for i in r)]+=1
            return [sum(h*x for h,x in zip(hist,sensor))+rng.choice((-delta,delta)) for sensor in zip(*actual)]
        upper=certify(query(2**n-1))
        bound=upper*eps+noise
        require(upper>=m and bound<F(1,2))
        exact=0
        for A in range(2**n):
            goal=sum(all(A>>i&1 for i in r) for r in rows)
            y=dot(b,query(A))
            require(abs(y-goal)<=bound and round(y)==goal)
            exact+=1
        results.append(dict(k=k,groups=exact,nonzero=sum(bool(y) for y in b),bound=float(bound)))
    return results
if __name__=='__main__':print(json.dumps(tests(),indent=2))
