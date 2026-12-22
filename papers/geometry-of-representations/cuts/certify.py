"""Outward bounds for the two ternary examples. Only standard-library arithmetic.
All exponents, triangle vertices and proposed posteriors start as rationals.
"""
from decimal import Decimal as D, localcontext, ROUND_CEILING, ROUND_FLOOR
from functools import lru_cache
import json


def require(condition, message='consistency check failed'):
    if not condition:
        raise ArithmeticError(message)


def power_bound(x, num, den, upper):
    """A one-sided bound for x**(num/den). The arguments are exact decimals."""
    require(x > 0 and num > 0 and den > 0)
    with localcontext() as ctx:
        ctx.rounding = ROUND_CEILING if upper else ROUND_FLOOR
        # ln, exp use correctly rounded half-even regardless of the context mode.
        outward = ctx.next_plus if upper else ctx.next_minus
        return outward((outward(x.ln()) * num / den).exp())


def verify_norm(s,t,cap):
    """Check max over the ternary probability triangle after sorting."""
    w = 1-t
    rhs = power_bound(cap,1,w,False)
    count = leaves = max_depth = 0
    @lru_cache(maxsize=100000)
    def height(h,den):
        return power_bound(D(h)/den,s,1,True)
    @lru_cache(maxsize=150000)
    def raised(x):
        return power_bound(x,1,w,True)
    def middle(a,b):
        return tuple(x+y for x,y in zip(a,b))
    def visit(a,b,c,den,depth):
        nonlocal count, leaves, max_depth
        count+=1
        max_depth=max(max_depth,depth)
        require(depth<=35,'norm cap too small or depth limit exceeded')
        h=tuple(map(max,zip(a,b,c)))
        z=[height(u,den) for u in h]
        for v in (a,b,c):
            y=[z[i]*((1-s)+s*v[i]/h[i]) for i in range(3)]
            if sum(raised(y[i]+y[(i+1)%3]) for i in range(3))>rhs:
                break
        else:
            leaves+=1
            return
        ab,bc,ac=middle(a,b),middle(b,c),middle(a,c)
        for tri in ((middle(a,a),ab,ac),(middle(b,b),ab,bc),
                    (middle(c,c),ac,bc),(ab,bc,ac)):
            visit(*tri,2*den,depth+1)
    with localcontext() as ctx:
        ctx.rounding=ROUND_CEILING
        visit((6,0,0),(3,3,0),(2,2,2),6,0)
    require(3*count+1==4*leaves)
    return dict(triangles=count,accepted=leaves,max_depth=max_depth)


def log2bound(x,upper):
    # All calls here have x >= 1.
    require(x>=1)
    with localcontext() as ctx:
        ctx.rounding=ROUND_CEILING if upper else ROUND_FLOOR
        if upper:
            return x.ln().next_plus()/D(2).ln().next_minus()
        return x.ln().next_minus()/D(2).ln().next_plus()


def entropy(weights,upper):
    require(sum(weights)==10**14)
    with localcontext() as ctx:
        ctx.rounding=ROUND_CEILING if upper else ROUND_FLOOR
        return sum((D(a)/10**14)*log2bound(D(10**14)/a,upper) for a in weights)


CASES=[
    (1,'0.760860665','0.757789488','1.212941930',
     [41131385248200,48287115250590,46209166284,6943775091996,27841226707,3563674016223],
     '1.10358757','1.10358758'),
    (2,'0.709980349','0.709980349','1.288183707',
     [23284245021450,48095497266721,2410316038413,23284245021450,515380613553,2410316038413],
     '1.59932690','1.59932692')
]


def certify(case):
    n,ss,tt,zz,W,low,high=case
    s,t,cap=map(D,(ss,tt,zz))
    require(0<s<1 and 0<t<1 and cap>1)
    with localcontext() as ctx:
        ctx.prec=34
        proof=verify_norm(s,t,cap)
        a,b,c,d,e,f=W
        Jmin=entropy(W,False)
        Pmax=entropy([a+b,c+d,e+f],True)
        Qmax=entropy([c+e,a+f,b+d],True)
        require(Qmax<=1,'last packet would overflow')
        Lmin=log2bound(D(3),False)
        Lmax=log2bound(D(3),True)
        Zmax=log2bound(cap,True)
        ctx.rounding=ROUND_FLOOR
        # L+1 - s(L-c_0) - t - log Z. Expand using positive coefficients.
        lower=(1-s)*Lmin+1+s-t-Zmax if n==1 else 2*(Lmin+1-s-t-Zmax)
        ctx.rounding=ROUND_CEILING
        cmax=D(1) if n==1 else Lmax-1
        upper=n*max(Lmax+1-Jmin,cmax+1-Jmin+Pmax)
        require(D(low)<lower<=upper<D(high),(lower,upper))
        return dict(n=n,s=ss,t=tt,norm_cap=zz,**proof,
                    posterior_numerators=W,posterior_denominator=10**14,
                    last_entropy_upper=str(Qmax),lower=str(lower),upper=str(upper),
                    reported_open_interval=[low,high])


if __name__=='__main__':
    print(json.dumps([certify(c) for c in CASES],indent=2))
