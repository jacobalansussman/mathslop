"""Symbolic, independent expansion of every order map used in the proof."""
import sympy as S
from itertools import combinations,permutations
orders=[''.join(t) for t in permutations('xyz')]
def law(word,m):
    out=dict.fromkeys(orders,S.Integer(0))
    for i,j,k in combinations(range(len(word)),3):
        key=word[i]+word[j]+word[k]
        if key in out:out[key]+=m[i]*m[j]*m[k]
    return S.Matrix([S.expand(out[k]) for k in orders])
def eq(z):
    assert S.cancel(z)==0,z
def fold():
    u=S.symbols('u1:6')
    w='xyzxyzxy'
    m=[(u[i] if i<5 else 1)-(u[i-3] if i>=3 else 0) for i in range(8)]
    F=law(w,m)
    lam=S.symbols('L0:6')
    score=F.dot(S.Matrix(lam))
    def price(i):
        x,y,z=[w[(i+j)%3] for j in range(3)]
        def L(k):return lam[orders.index(k)]
        start=L(x+y+z)-L(y+x+z)
        slope=L(z+x+y)-L(z+y+x)-start
        z0=sum(m[j] for j in range(i) if w[j]==z)
        return start+z0*slope,slope
    D,Slope=zip(*(price(i) for i in range(7)))
    eq(sum(Slope[:3]))
    for i in range(5):
        eq(score.diff(u[i])-m[i+1]*D[i]+m[i+2]*D[i+2])
        for j in range(i,5):
            val=D[i]-m[i+2]*Slope[i+2] if j==i+1 else -D[i+2] if j==i+2 else 0
            eq(score.diff(u[i],u[j])-val)
    b,c,d,e,f,g,L,M=S.symbols('b c d e f g L M')
    H=[L,M,b*L/c,c*M/d,b*d*L/(c*e),c*e*M/(d*f),b*d*f*L/(c*e*g)]
    sl=[(H[i+3]-H[i])/[c,d,e][i] for i in range(3)]
    eq(sum(sl)-M*c/(d*f)+L/c)
    eq((H[6]-H[3]-f*sl[0]).subs(M,d*f*L/c**2)-L*f*(b*c*d-e*f*g)/(c**2*e*g))
    v=S.Matrix([d*e*f,b*e,c*(b+e*f),b*d*c/f,e**2*c])
    sub=dict(zip(u,[1-d-g,b,c,1-g,b+e]))
    J=F.jacobian(u).subs(sub)
    for t in J*v:eq(t.subs(g,b*c*d/(e*f)).subs(f,1-c))
    Q=sum(v[i]*v[i+1]*(H[i]-[c,d,e,f][i]*sl[(i+2)%3]) for i in range(4))-sum(v[i]*v[i+2]*H[i+2] for i in range(3))
    eq((Q-L*b*d*e*(b+e*f)).subs(f,1-c))
    eq(J[:5,:].det(method='domain-ge').subs(f,1-c)**2-(c*d*e*(1-c)*(b*c*d-e*(1-c)*g))**2)
    print('Eight positions: scores, derivatives, determinant, kernel and positive quadratic term passed.')
def endpoint():
    a,b,c,d,r=S.symbols('a b c d r')
    A,B,D,C,E,F=law('xyzxyzx',[a,b,1-c,1-a-d,1-b,c,d])
    K=B+E+F;U=K*(C+D+F)-F;V=K*(A+B+D)-B
    for z in (B-a*K,F-d*K,U-b*E,V-c*E,U*V-D*K*E):eq(z)
    eq((A-C).subs(d,a)-(c-b)*(1-2*a))
    H=1-2*b+3*b*b
    sub={d:b*b/H,a:b*b/H,c:b}
    eq((B-D).subs(sub))
    P=3*b**4-9*b**3+9*b**2-5*b+1
    eq((E-A).subs(sub)*H-P)
    R=r**4-5*r**3+12*r**2-8*r+1
    eq(S.resultant(P,S.cancel((3*A.subs(sub)-r)*H),b)-81*R)
    half=S.Rational(1,2)
    assert S.Poly(P).count_roots(0,1)==1
    assert S.Poly(R).count_roots(half,1)==1
    lo=S.Rational('0.76300774383213')
    assert R.subs(r,lo)<0<R.subs(r,lo+S.Rational(1,10**14))
    low=S.Rational('0.35787')
    assert P.subs(b,low)>0>P.subs(b,low+S.Rational(1,10**5))
    print('Seven positions: inverse formulas, quartics, exact root counts and rational brackets passed.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Please enable assertions')
    fold()
    endpoint()
