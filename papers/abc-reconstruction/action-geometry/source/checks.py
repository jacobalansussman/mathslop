"""Finite checks for How much symmetry must act?  Python 3.10+ standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import json


def signs(n):
    return list(product((-1, 1), repeat=n))


def transforms(n):
    # Direct parity correlation and the ambient dimension bound.
    r = (n - 1)//2
    cube = signs(n)
    top = sum((1 if sum(x)>0 else -1)*prod(x) for x in cube)
    assert top == 2*(-1)**r * comb(2*r,r)
    D = 2**n
    assert min(2**k*comb(n,k) for k in range(r+1,n)) == n*D//2
    denom = F(comb(2*r,r),D).denominator
    assert denom == D >> r.bit_count()
    return top


def prod(a):
    z=1
    for x in a:
        z *= x
    return z


def face_and_error(n):
    # Check the boundary comparison on each odd rule. A balanced square
    # is charged at most once here. The paper also gives an orbit average.
    N = 1 << n
    masks=[sum(1<<v for v in (x,x^a,x^b,x^a^b))
           for i in range(n) for j in range(i)
           for a,b in [(1<<i,1<<j)] for x in range(N) if not x&(a|b)]
    assert len(masks)==comb(n,2)*N//4
    maj={sum(1<<i for i in range(N) if 2*(i^z).bit_count()<n) for z in range(N)}
    threshold=n*comb(n-1,n//2)
    dist=Counter()
    for lo in range(1<<(N//2)):
        f=lo+sum((1<<(N-1-x)) for x in range(N//2) if not lo>>x&1)
        bad=any((f&m).bit_count()==2 for m in masks)
        e=sum((f>>x^f>>(x^i))&1 for j in range(n)
              for i in [1<<j] for x in range(N) if not x&i)
        assert (f not in maj) <= e-threshold + (threshold+1)*bad
        dist['balanced' if bad else 'majority' if f in maj else 'other']+=1
    return dict(sorted(dist.items()))


def half_cube(n):
    # A frame center is isolated using just the words where one chosen
    # letter agrees. Two neighbors are isolated by their shared centers.
    N = 1 << n
    r = n//2
    # By flips and permutations use center zero and site zero.
    half = [w for w in range(N) if not w&1 and w.bit_count()<=r]
    common=[w for w in half if (w^1).bit_count()<=r]
    common += [w^1 for w in common]
    def cut(centers):
        return [y for y in range(N) if all((y^w).bit_count()<=r for w in centers)]
    assert cut(half)==[0]
    assert cut(common)==[0,1]
    return [len(half),len(common)]


def spectra():
    # A word attaining the upper union bound is necessary for full degree.
    # Check the binary restrictions of all the ternary Fourier characters.
    out={}
    for n in (3,5,7):
        D=2**n
        # integer pairs represent x+y*zeta with zeta^2=-1-zeta
        def mult(z,w):return (z[0]*w[0]-z[1]*w[1],
                              z[1]*w[0]+z[0]*w[1]-z[1]*w[1])
        c=[(1,0),(0,1),(-1,-1)]
        counts=Counter()
        for freq in product(range(3),repeat=n):
            # Coefficient sum on {0,1}^n factors into 1-zeta^freq_i.
            total=(1,0)
            for i in freq:
                total=mult(total,(1-c[i][0],-c[i][1]))
            support=sum(i!=0 for i in freq)
            assert (total!=(0,0)) == (support==n)
            counts[support]+=1
        assert all(counts[k]==comb(n,k)*2**k for k in range(n+1))
        out[n]=list(counts[k] for k in range(n+1))
    return out


def constants():
    # Use the exact rational lower bound on the old gap when available.
    source=Path(__file__).resolve().parents[2]/"integral-symmetry/source/certificate.json"
    n=53567
    if source.exists():
        prior=json.loads(source.read_text())
        assert prior["n"]==n and F(prior["excess_lower_exact"])>F(5,100000)
        assert F(prior["index_bits"][1])<6 and F(6,100)<F(prior["delta"][0])
        assert F(prior["delta"][1])<F(7,100)
    D=1<<n
    r=n//2
    assert r.bit_count()==9
    assert F(comb(2*r,r),D).denominator==D//512
    A=1+(n+1)*D*D*3**n
    B=6*comb(n,2)*(D//4)*(1+n*(D//2))
    K=6*D**3
    J=2**25*D**3
    assert J==1<<160726
    # No construction of 2^J. After substitution, bound the three errors.
    tail=F(60*K,J)
    ambient=F(18*6,1<<24)
    smooth=F(20,1<<24)
    total=tail+ambient+smooth
    assert total < F(1,50000) < F(5,100000)
    lower_exponent_correction=(A*B*(1<<24)*D).bit_length()
    assert lower_exponent_correction<J
    return dict(n=n,popcount_r=r.bit_count(),preliminary_dimension_ratio="513/512",
                arithmetic_ratio_min_after_theorem_10="10000 + 1/512",
                log2_J=3*n+25,log2_correction_ceiling=lower_exponent_correction,
                error_upper=str(total),remaining_gap_lower="3/100000",
                coarse_exponent_power=3*n+26)


if __name__=="__main__":
    print(json.dumps(dict(top_sums={n:transforms(n) for n in range(3,16,2)},
              orbit_sizes=spectra(),cube_counts={n:face_and_error(n) for n in (3,5)},
              center_counts={n:half_cube(n) for n in range(3,12,2)},
              constants=constants()),indent=2))
