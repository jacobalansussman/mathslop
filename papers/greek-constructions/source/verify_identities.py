"""Symbolic checks of the identities in the intersection and counting proofs.
Requires SymPy. These checks do not prove the finiteness or sharp order results.
"""
import sympy as s
x,y,v,w=s.symbols("x y v w",positive=True)
l,u=s.symbols("Lx Ly")
lam=s.Symbol("scale",positive=True)
for k in (1,-1):
    G=lambda t:1+k*t*t
    Z=lambda t:1+2*k*t*t
    D=lambda t:1+3*k*t*t
    Lp=lambda t:1/(D(t)*s.sqrt(Z(t)))
    L=lambda t:(s.atan if k>0 else s.atanh)(t/s.sqrt(Z(t)))
    B=lambda t:t/(G(t)*s.sqrt(Z(t)))
    dot=lambda f:s.diff(f,x)+v*s.diff(f,y)+w*s.diff(f,v)+Lp(x)*s.diff(f,l)+v*Lp(y)*s.diff(f,u)
    # z represents tangent or hyperbolic tangent of the intrinsic half-edge.
    z=x/s.sqrt(Z(x))
    assert s.simplify(s.diff(L(x),x)-Lp(x))==0
    assert s.cancel(B(x)/Lp(x)-x*(1+k*z*z)/(1-k*z*z))==0
    A=lam*B(x)/(B(y)*v)
    a=lam*x*G(y)/(y*G(x)*v)
    h=dot(a)/a+dot(Z(y))/(2*Z(y))-dot(Z(x))/(2*Z(x))
    b=v*Z(x)/(D(y)*a*Z(y))-1/D(x)
    assert s.cancel(A-a*s.sqrt(Z(y))/s.sqrt(Z(x)))==0
    assert s.cancel(dot(A)/A-h)==0
    assert s.cancel(dot(u-A*l)/A-(b/s.sqrt(Z(x))-h*l))==0
    c=s.Function("c")(x)
    r=s.diff(c,x)-s.diff(Z(x),x)*c/(2*Z(x))-1/D(x)
    assert s.cancel(s.diff(c/s.sqrt(Z(x)),x)-Lp(x)-r/s.sqrt(Z(x)))==0
    print(f"Curvature {k:+d}. Half-edge derivative, change of variable and four counting identities pass.")
