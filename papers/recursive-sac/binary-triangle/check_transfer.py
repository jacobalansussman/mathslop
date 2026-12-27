"""Exact arithmetic for path comparison, noisy-W obstruction and robust edge."""
import sympy as S
from fractions import Fraction as F
v=S.Symbol('v')
P=80*v**5-525*v**4+846*v**3+2700*v**2+162*v-1215
p=(3-v)/6
u=(1-v)/(8*p)
w=1-2*u
M=(1-p-u)/w
H=((1-v)/8+v/3)/w
Q=(1-2*p+(1-v)/4)/w
def pos(g,lo=F(606,1000),hi=F(625,1000)):
    n,d=S.cancel(g).as_numer_denom()
    assert g.subs(v,lo)>0
    for f in (n,d):assert S.Poly(f,v).count_roots(lo,hi)==0
def run():
    assert S.cancel(Q-p)==0
    assert S.cancel((Q+H)**2-4*M**2*H-(v-3)*P/(432*(v+3)**3))==0
    assert S.Poly(P,v).count_roots(0,1)==1
    a,b=F(565,1000),F(590,1000)
    for expr in [w,2*u-F(236,1000),F(247,1000)-2*u,
        H-F(577,1000)**2,F(579,1000)**2-H,M-F(634,1000),F(637,1000)-M]:pos(expr)
    assert F(9,8)*(a+F(577,1000))>F(1274,1000)
    assert F(17,16)*(b+F(579,1000))<F(1268,1000)
    assert (b-F(9,8)*b**2)/(b*b+(1-b)**2)>F(38,100)
    assert (a-F(17,16)*a**2)/a**2<F(71,100)
    assert (b-a)/(2*a*a)<F(4,100)
    assert F(71,100)*(270-236)+F(4,100)*270-F(620,16)<0
    assert F(38,100)*(500-247)-F(4,100)*500-F(500,8)>0
    pt=S.Rational(61,100)
    cost=w*(2*M*S.sqrt(H)-Q-H)
    assert S.Rational(88,100000)<cost.subs(v,pt)<S.Rational(89,100000)
    lo=F(60632429357911,10**14);hi=lo+F(1,10**14)
    assert P.subs(v,lo)<0<P.subs(v,hi)
    for expr in [2*u-F(246,1000),F(247,1000)-2*u,F(635,1000)-M,
            H-F(5775,10000)**2,F(5777,10000)**2-H,
            p-H-F(2555,10000)**2,F(2557,10000)**2-p+H]:pos(expr,lo,hi)
    assert (F(635,1000)-F(5775,10000))/(1-F(5777,10000)-F(2557,10000))<F(35,100)
    assert F(246,1000)+F(753,1000)*F(65,100)>F(73,100)
    print('Noisy W identities, real-root bounds, geometry and sign margins passed.')
    # TV stability for a mixture with 90 percent on W.
    eps=F(1,500)
    for r in (F(3,10),F(1,30)):
        s=F(1,3)-r;k=F(1,3)+s
        assert min(r,s)>eps and (F(1,3)+r-eps)**2-r-eps>0
        low=(k-eps)**2-(s+eps)
        assert low>0 and low**2>(s+eps)*(k+eps)*(r+eps)
    assert F(3,1000000)+F(1,1000)<eps
    print('TV exclusion around 9/10 W + 1/10 flipped W passed.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Please enable assertions')
    run()
