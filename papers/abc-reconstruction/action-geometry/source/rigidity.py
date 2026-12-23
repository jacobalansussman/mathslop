"""Integer bounds and finite checks for the dimension exclusion in Actions.tex."""
from itertools import product
from math import comb
from fractions import Fraction
import json


def witness():
    n=53567
    r=n//2
    assert r%2==1
    D=1<<n
    low=r-249
    cap=10000
    assert 4*cap<n
    # W_j = binom(n,j) * [p1 binom(r,a) / binom(2r,2a)]^2, j=2a+1
    pnum=2*comb(2*r,r)
    scale=10**16
    mass=0
    charge=(pnum*pnum*scale+D*D-1)//(D*D)
    single=comb(n,low)
    assert (single << 26)>cap*D
    assert 26<low-1
    level=single
    assert low%2==0
    num=comb(r,low//2)
    den=comb(2*r,low)
    for j in range(low,n-low+1):
        assert level>=single
        mass+=level
        if j%2:
            a=(j-1)//2
            # Round the spectral contribution of each level UP.
            top=level*(pnum*num)**2*scale
            bottom=(D*den)**2
            charge+=(top+bottom-1)//bottom
            num=num*(r-a)//(a+1)
            den=den*(2*r-2*a)*(2*r-2*a-1)//((2*a+1)*(2*a+2))
        level=level*(n-j)//(j+1)
    assert level==comb(n,low-1)
    assert num==comb(r,(n-low+1)//2)
    assert den==comb(2*r,n-low+1)
    assert 100*mass>96*D
    assert 10**6*charge<53*scale
    assert Fraction(96,100)-Fraction(cap,low)>Fraction(53*cap,10**6)
    return dict(n=n,cap=cap,band=[low,n-low],scale=scale,
                binomial_lower_scaled=mass*scale//D,
                fourier_upper_scaled=charge,
                regular_required_min="96/100 - 10000/26534",
                available_max="53/100")


def profiles(n):
    # Check the forced partner, jump propagation, and strict top-degree bound.
    assert n%4==3
    r=n//2
    good=0
    for b in product((-1,1),repeat=r+1):
        f=b+tuple(-x for x in b[::-1])
        if all(f[k]==f[k%2] for k in range(n+1)):continue
        g=tuple(f[k^1] for k in range(n+1))
        assert all(g[n-k]==-g[k] for k in range(n+1))
        assert all((g[k+1],g[k])==(f[k],f[k+1]) for k in range(0,n,2))
        if not all(f[k]-f[k+1]+g[k+1]-g[k]==0 for k in range(1,n-1,2)):continue
        good+=1
        assert all(f[k]==f[k+1] for k in range(0,n,2))
        score=sum((-1)**k*comb(n,k)*f[k] for k in range(n+1))
        peak=2*comb(n-1,r)
        assert abs(score)<=peak
        assert (abs(score)==peak)==(len(set(b))==1)
    return good


def spectrum(n):
    # Independent sums, with negative signs at exactly h sites of the
    # frequency support. No large tensor matrices are constructed.
    r=n//2
    for j in range(1,n+1,2):
        a=j//2
        total=sum((-1)**h*comb(j,h)*comb(n-j,k-h)*(1 if k<=r else -1)
                  for k in range(n+1) for h in range(max(0,k-n+j),min(j,k)+1))
        assert total*comb(2*r,2*a)==2*comb(2*r,r)*(-1)**a*comb(r,a)
    return n


def layer_periods(n):
    # Exhaust both parity layers of symmetric odd rules, excluding parity.
    count=0
    for b in product((-1,1),repeat=n//2+1):
        f=b+tuple(-y for y in b[::-1])
        if all(f[k]==f[k%2] for k in range(n+1)):continue
        for e in (0,1):
            # Only the even layer relative to a center isolates all pairs.
            # On the odd layer a profile can differ from parity only at
            # the two endpoints. Keep these cases visible in the output.
            words=[x for x in range(1<<n) if (x>>1).bit_count()%2==e]
            size=sum(all(f[x.bit_count()]==f[(x^y).bit_count()] for x in words)
                     for y in range(1<<n) if (y>>1).bit_count()%2==0)
            if e==0:assert size<=2
            if size>2:count+=1
    return count


if __name__=="__main__":
    print(json.dumps(dict(witness=witness(),spectrum=[spectrum(n) for n in range(3,26,2)],
                          profiles={n:profiles(n) for n in (3,7,11,15,19,23)},
                          exceptional_odd_layers={n:layer_periods(n) for n in (7,11)}),
                     indent=2))
