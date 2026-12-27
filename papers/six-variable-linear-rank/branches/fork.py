"""Endpoint reduction and a two-input, two-output inequality in the four-cube."""
from model import row
from itertools import combinations,permutations
def rho(c,L,a,b):
    # Here L has two blocks and the cohomological degree is zero.
    assert not a & ~b
    x=c.build(a,L,True)[0]
    return x if a==b else row((1,x),(-1,c.build(a,L+(b^a,),True)[0]))
def branch(c,L,p,q,r,s):
    m=p|q
    a=m|r
    b=m|s
    t=a|b
    def R(i,j):
        return row((1,rho(c,L,i,j)),(-1,rho(c,L,0,j)),(-1,rho(c,L,i,t)),(1,rho(c,L,0,t)))
    return row((1,R(m,m)),(-1,R(m,a)),(-1,R(p,m)),(1,R(p,a)),(1,R(q,a)),(1,R(p,b)),(-1,R(q,b)))
def add_forks(c):
    labels=[1,2,4,8,16,32]
    for A,B in combinations(labels,2):
        for p,q,u,v in permutations([x for x in labels if x!=A and x!=B]):
            c.add(branch(c,(A,B),p,q,u,v),('fork',A,B,p,q,u,v))
    return c
