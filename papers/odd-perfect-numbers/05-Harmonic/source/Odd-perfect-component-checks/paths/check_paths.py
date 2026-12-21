"""Check all forced divisibilities and primality proofs using exact integers."""
from pathlib import Path
from math import isqrt
if not __debug__:
    raise RuntimeError('Enable assertions')
base=Path(__file__).resolve().parent

def primes_up_to(n):
    sieve=bytearray([1])*(n+1)
    sieve[0:2]=bytes(2)
    for p in range(2,isqrt(n)+1):
        if sieve[p]: sieve[p*p::p]=bytes((n-p*p)//p+1)
    return {i for i in range(n+1) if sieve[i]}

def F(p):
    return p*p+p+1

def prove_primes():
    primes = primes_up_to(10**6)
    sz=len(primes)
    for line in (base/'prime-proofs.txt').read_text().splitlines():
        n,a,*factors=map(int,line.split())
        assert n>10**6 and n not in primes and 1<a<n
        t=n-1
        assert pow(a,t,n)==1
        for p in factors:
            assert p in primes and t%p==0
            assert pow(a,(n-1)//p,n)!=1
            while t%p==0:t//=p
        assert t==1
        primes.add(n)
    print('Verified large primes by multiplicative order',len(primes)-sz)
    return primes

def main():
    primes = prove_primes()
    forcing = [(7,19),(19,127),(127,5419),(5419,31),(31,331),
               (5419,1009),(1009,37),(1009,9181)]
    bad={7}
    for p,q in forcing:
        assert p in bad and q in primes and F(p)%q==0
        bad.add(q)
    assert all(q in bad for q in (331,37,9181))
    assert F(331)%7==0 and F(37)%7==0 and F(9181)%49==0
    nxt={}
    for line in (base/'paths.txt').read_text().splitlines():
        p,q=map(int,line.split())
        assert p in primes and p%3==1 and p not in nxt
        if q==0:
            assert p in bad
        else:
            assert q in primes and q%3==1 and F(p)%q==0
        nxt[p]=q
    lengths={p:0 for p in bad}
    for start in nxt:
        p=start
        seen=set()
        path=[]
        while p not in lengths:
            assert p in nxt and p not in seen
            seen.add(p)
            path.append(p)
            p=nxt[p]
        for q in path[::-1]:
            lengths[q]=lengths[nxt[q]]+1
    target={p for p in primes if p<=10**6 and p%3==1}
    missing=target-set(lengths)
    print('Paths verified for',len(target)-len(missing),'out of',len(target),'missing',missing,'max steps to seeds',max(lengths.values()))
    assert not missing and max(lengths.values())<=15
    # A path from each of the nine seed vertices to 7 uses at most five steps.
    seed_edges=forcing+[(331,7),(37,7),(9181,7)]
    forward={7}
    back={7}
    for i in range(5):
        forward |= {v for u,v in seed_edges if u in forward}
        back |= {u for u,v in seed_edges if v in back}
    assert forward==bad==back
    print("Verified the 15 + 5 + 5 step bounds.")
    print('All chain checks passed.')
if __name__=='__main__':main()
