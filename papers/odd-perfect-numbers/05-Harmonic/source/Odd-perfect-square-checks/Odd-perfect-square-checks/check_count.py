"""Check the lower bound on the largest prime of a closed set.
Run from any directory using Python 3.9+ without -O.
"""
from check_paths import base,primes_up_to,F,main as check_first
from math import gcd,prod,isqrt
if not __debug__:
    raise RuntimeError('Enable assertions')

def prime_proofs():
    known=primes_up_to(10**6)
    with (base/'short-proofs.txt').open() as f:
        for line in f:
            n,a,*fac=map(int,line.split())
            assert n>10**6 and 1<a<n and n not in known
            t=n-1
            assert pow(a,t,n)==1
            for p in fac:
                assert p in known and t%p==0 and pow(a,(n-1)//p,n)!=1
                while t%p==0:t//=p
            assert t==1
            known.add(n)
    return known

def possible_starts(n):
    s=bytearray([1])*(n+1)
    for i in range(2,isqrt(n)+1):
        if s[i]:
            s[i*i::i]=bytes((n-i*i)//i+1)
    for p in range(1000003,n+1,6):
        if s[p]:
            yield p

def composite(n):
    # Each True answer proves composite. False is not used to infer primality.
    for p in [7,13,19,31,37,43,61,67,73,79,97,103]:
        if n%p==0 and n>p:return True
    d=n-1
    while d%2==0:d//=2
    for a in [2,3,5,7,11,13,17,19,23,29,31,37]:
        x=pow(a,d,n)
        if x==1:continue
        u=d
        while u<n-1 and x!=n-1:
            x=x*x%n
            u*=2
        if u==n-1:return True
    return False

def main():
    check_first()
    M=3**31
    cap=isqrt(3*M)
    assert cap==43046721
    known=prime_proofs()
    small=sorted(p for p in known if p<=10**6 and p%3==1)
    buckets=[prod(small[i:j]) for i,j in [(0,50),(50,400),(400,4000),(4000,len(small))]]
    def tiny(n):return any(gcd(n,z)>1 for z in buckets)
    moves={}
    for line in (base/'short-paths.txt').read_text().splitlines():
        p,*path=map(int,line.split())
        assert path and p not in moves
        moves[p]=path
    counts=[0,0,0,0]
    for s in possible_starts(cap):
        assert s%3==1 and s>1000000
        q=F(s)//3
        assert q<s*s
        # Under the hypothesis, q must be a single prime in the closed set.
        if q>M or composite(q):
            counts[0]+=1
            continue
        if tiny(F(q)//3):
            counts[1]+=1
            continue
        path=moves.pop(s)
        for r in path:
            assert r>1 and (F(q)//3)%r==0
            if r<s:
                counts[2]+=1
                break
            assert r in known and r%3==1
            if r>M:
                counts[3]+=1
                break
            q=r
        else:
            assert tiny(F(q)//3)
            counts[1]+=1
    assert not moves
    assert sum(counts)==1303346-39231
    print('Boundary or composite, small factor, below minimum, above maximum',counts)
    print('PASS. No closed set of size 1 through 31.')
    assert counts==[1144090,103093,3139,13793]
    assert 3**31==617673396283947 and (10**(6*31)*3**31)**2>10**401
    assert 10**6>3**12 and 10**186 > 10**17*3**353
    assert 10**(6*999)>10**128 * 3**(12*1024)
    assert 3**2 * 26**5 < 10400**2
    print('PASS. Numerical comparison in the denominator reduction.')
if __name__=='__main__':main()
