"""Exact finite steps and arithmetic checks for the all-k proper book formula.

Python 3.10+ with assertions, no external packages. All checks use integers or
fractions. The uniform proofs are in Lean. These computations are supplemental.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod


def M(k):
    return 1 + sum(j**j for j in range(1,k+1))


@cache
def F(d,t):
    """Minimum projection sum. Lev-Rudnev cube order, theorem 1."""
    assert d >= 1 and t >= 0
    if not t:
        return 0
    if d == 1:
        return 1
    b = 1
    while (b+1)**d <= t:
        b += 1
    sides = [b]*d
    for i in range(d):
        sides[i] = b+1
        if prod(sides) > t:
            sides[i] = b
            break
    base = prod(sides)
    assert base <= t <= base + base//b
    return sum(base//s for s in sides) + F(d-1,t-base)


def H(d,t):
    return t - F(d,t)


def candidates(k,m,cap):
    T=M(k-1)
    return [t for t in range(T,cap+1) if H(k-1,t)+H(k,m-t) >= 1]


def partitions(n,cap,allowed):
    if n == 0:
        yield ()
        return
    for t in allowed:
        if t > min(n,cap):
            break
        for tail in partitions(n-t,t,allowed):
            yield (t,)+tail


def small(k):
    counts,minimum=[],[]
    for r in range(k*k-2*k+1):
        m=M(k)+r
        allowed=candidates(k,m,m-1)
        forced=[]
        for sizes in partitions(m,m,allowed):
            p=m-1-sum(F(k-1,t) for t in sizes)
            if p<sizes[0]:
                continue
            ell=len(sizes)
            forced.append(sum(ell*t > (ell-1)*p for t in sizes))
        assert forced
        assert k*min(forced)+r >= k*k+(r!=0)
        counts.append(len(forced))
        minimum.append(min(forced))
    print('k',k,'partitions by excess',counts,'minimum majority counts',minimum)


def middle(k):
    V=k**(k-1)
    T=M(k-1)
    A=T+k*k-2*k
    B=(k*V+A)//(k+1)
    # Common relaxed upper limit B for all m, including values > floor(m/(k+1)).
    U=max(t for a in range(T,A+1) for t in candidates(k,k*V+a,B))
    J=V+A-T-(T+1)//2
    top=lambda n:max(H(k-1,i) for i in range(n+1))
    hu,hj=top(U),top(J)
    assert 2*U <= V+T and 0 <= J <= V
    assert 2*hu+hj<=V//k
    assert U-T<V//k
    print('k',k,'T A B U J maxima sum cap',T,A,B,U,J,hu,hj,2*hu+hj,V//k)


def ordinary_small():
    for k in range(2,7):
        m=M(k)
        found=candidates(k,m,m//(k+1))
        assert found==[M(k-1)]
        assert H(k-1,M(k-1))==1 and H(k,m)==1
        print('ordinary dimension',k,'cap',m//(k+1),'only possible slice',found[0])


def constants():
    assert Q(M(5),5**5)<=Q(11,10)
    assert Q(11,10)*Q(5,7)**5 + Q(1,343) < Q(5,24)
    assert Q(6,7)**6+Q(5,24*7)<Q(3,7)
    # Constants in the polygonal one- and two-deletion bounds.
    assert Q(8,11)>Q(17,24)
    assert Q(4,3)*Q(17,12)==Q(17,9)<2
    assert Q(17,9)+Q(5,12)<Q(7,3)
    assert 2*Q(17,9)+Q(5,12)<Q(14,3)
    print('polygonal constants',Q(17,9),Q(5,12))


def strict_transfer():
    """Check Lemma 6.1 exactly on the indicated finite ranges."""
    for d in range(2,6):
        for k in range(d+1,d+4):
            p=k**d
            bound=F(d,p)+F(d,M(d))
            for x in range(M(d)+1,(p+M(d))//2+1):
                y=p+M(d)-x
                assert x<=y<p and F(d,x)+F(d,y)>bound
        print('strict transfer dimension',d,'cube sides',d+1,'through',d+3,'pass')


def polygon_samples():
    # Sanity check only. The proof for the infinite range is in Section 4.
    for k in range(7,25):
        d=k-1
        V=k**d
        A=d**d
        a=M(d)+k*k-2*k
        delta=Q(V,2*k)
        B=[d**(d-j)*k**j for j in range(d+1)]
        assert Q(4,11)*V<A<=a<=Q(3,7)*V
        assert a-A<=Q(5,12)*delta and a+delta<=B[2]
        assert 3*A>14*delta and a+2*delta<=V
        assert k*V+a<=(k+1)*(V-delta)
        for j,(l,r) in enumerate(zip(B,B[1:])):
            slope=Q(k+j,k-1)
            assert k*(H(d,r)-H(d,l))==slope*(r-l)
            z=(l+r)//2
            g=k*H(d,l)+slope*(z-l)
            assert k*H(d,z)<=g<=z
            assert k*H(k,k*V-V+z)==k*H(d,z)-V
        assert k*H(d,V)==V
    print('polygonal slopes and midpoint samples for 7 to 24 pass')


def three_certificates():
    # The two families of inequalities in Appendix A.
    for B in (32,36):
        n=0
        for ell in range(2,6):
            u=ell if B==32 else 2
            for p in range(6,B-5*ell):
                r=(ell-1)*p//ell
                def J(D,q):
                    return min([11*D+36-q]+[D*c+36-min(q,c*c//4) for c in range(5,11)])
                for D in range(1,4):
                    a,v=J(D,p),J(D,r)
                    if 0<=a<=v and D*(B-1)+36*ell+(v-a)*u < D*p+B+v*ell:
                        break
                else:
                    raise AssertionError((B,ell,p))
                n+=1
        print('three-spine affine certificates',B,n)


def ordinary(blocks):
    d=len(blocks)
    if d==1:
        return {(x,) for x in blocks[0][:2]}
    return set(product(*(b[:d] for b in blocks))) | {
        (blocks[0][d],)+tail for tail in ordinary(blocks[1:])}


def example(k):
    blocks=[list(range(i*k,(i+1)*k)) for i in range(k)]
    extra=blocks[2][-1]
    P=set(product(*blocks)) | {(extra,)+z for z in ordinary(blocks[1:])}
    s=len(set().union(*P))
    views=[len({x[:i]+x[i+1:] for x in P}) for i in range(k)]
    assert all(len(set(x))==k for x in P)
    assert s==k*k and len(P)==M(k) and sum(views)==M(k)-1
    print('proper example',k,len(P),s,views)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    constants()
    strict_transfer()
    polygon_samples()
    three_certificates()
    ordinary_small()
    for k in (3,4):
        small(k)
    for k in (5,6):
        middle(k)
    for k in range(3,7):
        example(k)
    print('PASS')
