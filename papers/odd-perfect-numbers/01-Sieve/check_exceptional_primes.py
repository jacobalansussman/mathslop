#!/usr/bin/env python3
"""Finite arithmetic for Odd-perfect-next-steps.pdf and its parent sieve audit. Python 3, standard library.
No input files, downloaded constants, Lean environment or external processes.
All certification decisions use integers or fractions. Approximate powers only
seed an exact integer root calculation. No 'assert' statements are needed.
A second, non-certifying decimal calculation is included for comparison.
External inputs: large sieve and Ramare--Rumely theta bounds as in the note,
and Dusart (2018), Theorem 5.6. The asymptotic argument is not machine checked.
"""
from array import array
from fractions import Fraction as Q
from functools import lru_cache

X = 4_000_000
D = 10**15                 # fixed point scale
U = 1000                   # scale of log grid and shifts
B = {3: 3283, 5: 3520}
K = {3: Q('12.8175'), 5: Q('21.715')}
J = {3: Q('646.38'), 5: Q('396.37')}
delta = Q(399, 200)
A = Q('1.018316')
err = Q(1,10**8)
eps = Q(1,1000)

def require(ok, label):
    if not ok:
        raise ArithmeticError(label)

def up(n,d):
    return (n+d-1)//d

def ceilscale(z):
    return up(z.numerator*D, z.denominator)

def show(n):
    return '%d.%015d' % divmod(n,D)

def mantissa(n,m):
    # D times a lower bound for ln(n/m) on [1,2]. Powers of z lose
    # at most 9/8 units each, by contraction z^2<=1/9. Each term
    # loses <4 units. The tail is <1 unit. 100 units suffice in all.
    a,b = n-m,n+m
    t = D*a//b
    aa,bb = a*a,b*b
    s = 0
    for i in range(1,31,2):
        s += (2*t)//i
        t = t*aa//bb
    return s

L2 = mantissa(2,1)

def logs(n):
    k = n.bit_length()-1
    lo = k*L2+mantissa(n,1<<k)
    return lo,lo+100*(k+1)

def preliminary():
    require(2*D*9 < 31*3**31*8, 'log tail')
    require(69314*D < 100000*L2 and 10000*(L2+100)<6932*D,'ln 2')
    for n,lo,hi in [(X,1520180,1520181),(3,109800,109900),
                    (5,160900,161000),(7,190000,200000),
                    (10**21,4835000,4836000),(10**22,5065000,5066000)]:
        l,h=logs(n)
        require(l*100000>lo*D and h*100000<hi*D,('log',n))
    # exp(-4)<.018316 via finite exp series. exp(48)>10^20.
    t=s=Q(1)
    for i in range(1,24):
        t*=Q(4,i)
        s+=t
    require((A-1)*s>1 and logs(10**20)[1]<48*D,'exp and Y')
    require(Q('0.694')*Q('4.001') < Q(logs(17)[0],D),'tail factor')
    require((Q('2.052818')+max(2*Q('1.798158'),4*Q('1.412480')))/2000
            +Q('1.610')/X < Q('.005'),'theta, low')
    require(Q('.000213')+Q('.004560')+Q('1.610')/10**10<Q('.005'),'theta, high')
    require(50*Q('16.202')/X<Q('.001'),'prime sum tail')
    require(Q(3005,2995)<Q('1.004') and Q('1.004')*Q('1.00001')<Q('1.005'),'ratio')
    R=10**20
    require(Q(R*R,(R-5)*(R-1))<Q('1.00001'),'change of weights')
    require(40*Q(1,10**10)+3*Q(1,R-1)<err,'small terms')
    require(Q('1.0051')*(1-5*(eps+Q(1,10**22)))>1,'old penalty')
    require((Q('34.7')/(Q('.99')*Q('.6882')))**100 < 53**99,'old integral')
    require(Q('1.0051')*Q('.6882')+eps+err<Q('.693'),'old comparison')

def factors():
    # Largest prime divisor. The earlier implementation used least divisors.
    f = array('I',[0])*(X+1)
    for p in range(2,X+1):
        if f[p]==0:
            for k in range(p,X+1,p):
                f[k]=p
    return f

def constants(j,f):
    b=Q(B[j],U)
    # Independent lower rounding, upper rounding only where needed.
    weights=array('Q',[0])*(X+1)
    weights[1]=D
    small=array('Q',[0])*3001
    small[1]=D
    G=upper=D
    I=L=P=oldgap=gap=excess=0
    for n in range(2,X+1):
        p=f[n]
        rho=2 if p==j else j if p%j==1 else 1
        if p==n:
            if n<=500:
                roots=sum(sum(pow(a,i,p) for i in range(j))%p==0 for a in range(p))
                require(1+roots==rho,('roots',j,p))
            lo,hi=logs(n)
            gap=max(gap,399*hi-200*L)
            oldgap=max(oldgap,398*hi-200*L)
            L+=rho*lo//p
            P+=up(rho*hi,p-rho)
            excess=max(excess,200*P-401*lo)
        m=n//p
        if m%p:
            weights[n]=rho*weights[m]//(p-rho)
        # Lower log(n/(n-1)) by 2/(2n-1) and add more terms for small n.
        r=2*n-1
        I+=2*G//r
        if n<=5000:
            t=r*r*r
            for l in (3,5,7,9,11):
                I+=2*G//(l*t)
                t*=r*r
        G+=weights[n]
        if n<=3000:
            if m%p:
                small[n]=up(rho*small[m],p-rho)
            upper+=small[n]
            # Check at each jump using c' <= c. Round ln down to a multiple of 0.001.
            h=logs(n)[0]*U//D+B[j]+4000
            require((upper*1000)**200*U**399 <=
                    (D*{3:310,5:183}[j])**200*h**399,('short ratio',n))
    lo,hi=logs(X)
    gap=max(gap,399*hi-200*L+2*D)
    oldgap=max(oldgap,398*hi-200*L+4*D)
    excess=max(excess,200*P-401*lo+11*D//5)
    require(logs(3000)[0]>8*D,'exp 8')
    require((Q({3:310,5:183}[j],1000))**200*(b+4)**399>1,'n=1')
    require(gap<=200*D*b and excess<=200*D and I>=D*J[j],('new inputs',j,gap,excess,I))
    require((b+1)*(8+b)<=4*delta*7,'Bernoulli')
    c = {3:Q('.311'),5:Q('.18357')}[j]
    require(((1+delta)*J[j]/c)**200>(Q('15.20181')+b)**599,'normalization')
    require((K[j]*c)**200>2**399,'K')
    # Recheck all numerical constants used in the old estimate.
    bo,jo,co,ko={3:('3.24',646,'.316','12.9'),5:('3.48',396,'.186','21.8')}[j]
    require(oldgap<=200*D*Q(bo) and I>=jo*D,'old input')
    require((Q('2.99')*jo/Q(co))**100>(Q('15.21')+Q(bo))**299,'old c')
    require((Q(ko)*Q(co)*Q(49,50))**100>2**199,'old K')
    print('j =',j,' old gap <=',show(up(oldgap,200)),' gap <=',show(up(gap,200)),
          ' excess <=',show(up(excess,200)),' I >=',show(I),flush=True)

@lru_cache(None)
def power(x):
    """floor(D*(x/U)^(-199/200)); all final comparisons are exact."""
    t = D**200*U**199
    a = x**199
    y = int(D*(x/U)**(-.995))
    while y**200*a > t:
        y-=1
    while (y+1)**200*a <= t:
        y+=1
    require(y**200*a<=t<(y+1)**200*a, 'power bracketing')
    return y

def penalty(j,v2,g,grid,S):
    """Upper bound on the relative loss. v2=2*U*V.
    The increments here are of a monotone cumulative majorant.
    The estimate uses summation by parts, NOT an estimate on each bin.
    """
    if v2<2*g:
        return 0
    den=v2+2*B[j]
    total=0
    for i,l in enumerate(grid[:-1]):
        if 2*l>v2:
            break
        u=den-2*l+8*U
        require(0<u<den,'ratio domain')
        mass=S[j][i+1]-S[j][i]
        require(mass>=0,'monotone envelope')
        total+=mass*u*(den+199*u)
    # z^1.995 <= z*(1+199z)/200 and lambda = 1.005*(j-1).
    return up(1005*(j-1)*total,1000*200*den*den)

def jensen(g):
    total=0
    for j in B:
        t=g+2*B[j]-3*U
        total+=Q('.99999')*K[j]*power(t)*U/t
    return total.numerator//total.denominator

def bounded(g,e):
    """Direct integral for exponents 2 or 4 outside the exceptional set."""
    tot=0
    for j in B:
        h=2*B[j]-4*U
        def integral(a):
            return K[j]*A*(power(a+h)+1)/(delta-1)
        loss=(j-1)*(Q('1.0001')*e+Q(1,10**15))
        require(loss>=(j-1)*Q('1.00001')*(e+Q(1,10**20)),'exception loss')
        tot+=integral(g)+integral(2*g+4*U)*loss/(1-loss)
    main=up(tot.numerator,tot.denominator)
    bound=main+ceilscale(e+err)-jensen(g)
    print('Bounded case: g =',Q(g,U),' exception budget =',e,
          ' main <=',show(main),' correction >=',show(jensen(g)),
          ' upper bound =',show(bound))
    require(bound<69314*D//100000,'bounded case')
    return bound

def mixed(g, budget=eps):
    """Logarithmic grid for unrestricted multiples of 3 or 5 in a+1."""
    modes=(1,3,5)
    F={m:0 for m in modes}
    S={m:[0] for m in modes}
    peaks={j:0 for j in B}
    grid=[g]
    while grid[-1]<10**7*U:
        a=grid[-1]
        z=up(104*a,100)
        v2=z-4*U
        require(v2<2*a,'causality')
        losses={j:penalty(j,v2,g,grid,S) for j in B}
        for j,L in losses.items():
            require(0<=L<D,'denominator')
            peaks[j]=max(peaks[j],L)
        for m in modes:
            endpoint=0
            for j in B:
                if m==j:
                    continue
                h=2*B[j]-4*U-{1:0,3:1099,5:1610}[m]
                C=K[j]*A*D/(max(1,m-1)*(D-losses[j]))
                # Store D times the integral and endpoint, rounding up.
                area=power(a+h)+1-power(z+h)
                F[m]+=up(C.numerator*area*200,C.denominator*199)
                endpoint+=up(C.numerator*(power(z+h)+1)*U,C.denominator*(z+h))
            S[m].append(max(S[m][-1],F[m]+endpoint+ceilscale(budget+err)))
        grid.append(z)
    correction=jensen(g)
    tail=17*A*sum(K.values())*(power(grid[-1])+1)/(delta-1)
    tail=up(tail.numerator,tail.denominator)
    bound=F[1]+tail+ceilscale(budget+err)-correction
    print('Mixed case: g =',Q(g,U), 'budget =',budget,
          ' intervals =',len(grid)-1,' endpoint =',Q(grid[-1],U))
    print('Maximum losses <=',*(show(peaks[j]) for j in B))
    print('Integrated main <=',show(F[1]),' tail <=',show(tail),
          ' correction >=',show(correction))
    print('Upper bound on ln 2 under contradiction assumptions:',show(bound))
    require(bound<693*D//1000,'final contradiction')
    return bound


def cross_check(results):
    """Numerical diagnostic only. Reproduce the final sums in Decimal
    using differences of the weights times cumulative upper bounds.
    This does not participate in the exact inequalities above.
    """
    from decimal import Decimal as Z, localcontext, ROUND_CEILING
    with localcontext() as ctx:
        ctx.prec = 45
        d = Z('1.995')
        h = {3: Z('2.566'), 5: Z('3.040')}
        k = {3: Z('12.8175'), 5: Z('21.715')}
        G = Z('50.5')
        grid = [G]
        f = {1: Z(0), 3: Z(0), 5: Z(0)}
        s = {3: [], 5: []}

        def weight(t, r, j):
            if t < r:
                return 0
            z = 1 - (r-4)/(t+2+h[j]/2)
            return z*(1+199*z)/200

        while grid[-1] < 10**7:
            x = grid[-1]
            y = (x*1040).to_integral_value(rounding=ROUND_CEILING)/1000
            t = y/2-2
            costs = {}
            for j in h:
                w = [weight(t, r, j) for r in grid]
                weighted = sum((v*(w[i]-w[i+1]) for i,v in enumerate(s[j])), Z(0))
                costs[j] = weighted*(j-1)*Z('1.005')
            for m in f:
                cap = Z('0.00100001')
                for j in h:
                    if m == j:
                        continue
                    u = h[j]-{1: 0, 3: Z('1.099'), 5: Z('1.610')}[m]
                    c = k[j]*Z('1.018316')/max(1,m-1)/(1-costs[j])
                    f[m] += c*((y+u)**(1-d)-(x+u)**(1-d))/(1-d)
                    cap += c/(y+u)**d
                if m != 1:
                    s[m].append(max(f[m]+cap, s[m][-1] if s[m] else 0))
            grid.append(y)
        cases = [(Z('48.2'),Z(0)), (Z('48.35'),Z('.001')), (G,Z('.001'))]
        for (g,e), certified in zip(cases,results):
            corr = sum(k[j]*Z('.99999')/(g+h[j]+1)**d for j in h)
            if g == G:
                main = f[1] + 17*sum(k.values())*Z('1.018316')*y**(1-d)/(d-1)
            else:
                main = 0
                for j in h:
                    L = (j-1)*(e*Z('1.0001')+Z('1e-15'))
                    area = (g+h[j])**(1-d) + L/(1-L)*(2*g+4+h[j])**(1-d)
                    main += k[j]*Z('1.018316')*area/(d-1)
            value = main-corr+e+Z('1e-8')
            diff = Z(certified)/D-value
            print("Decimal cross-check, g =",g," result =",value)
            require(0 <= diff < Z('1e-10'), 'unexpected decimal discrepancy')

def window():
    """Fixed-level sieve in (Z,T]. No induction or bounded-exponent hypothesis."""
    Y, Z, T, u = 10**22, 10**39, 3*10**50, 10**19
    require(X <= u < Y < Z < T, 'cutoffs')
    g3, g5 = 670, 400
    for j,G in [(3,g3),(5,g5)]:
        # G_j(u) >= (2 log u + 2 b_j)^delta / K_j .
        h = 2*(Q(logs(u)[0],D)+Q(B[j],U))
        require(h**399 > (G*K[j])**200, ('fixed level',j))
    require(Q(1,g3)+Q(1,g5)<Q(1,250), 'sieve total')
    # Dusart's errors at both endpoints, and log(39/22).
    require(Y>2278383 and logs(Y)[0]>50*D and logs(Z)[0]>89*D, 'Dusart inputs')
    low = Q(logs(39)[1]-logs(22)[0],D) + Q(1,5*50**3)+Q(1,5*89**3)
    require(low < Q('.57253'),'small primes')
    logratio = Q(logs(T)[1]-logs(Z)[0],D)
    require(logratio<Q('26.43') and Q(u*u,Z)==Q('.1'),'sieve integral')
    deficit=Q('.69314')-Q(1,Y-1)-Q(1,Y)-Q('.57253')-Q('26.53')/250
    require(deficit>Q('.0144') and deficit-Q(10**48,T)>Q('.011'),'window gap')
    require(Q('.011')*Z>10**37, 'size of exceptional set')
    print('Fixed-level bounds: G3 > 670, G5 > 400. Window mass + k/T > 0.0144.')

def main():
    preliminary()
    f=factors()
    for j in B:
        constants(j,f)
    print('Original finite inputs rechecked.')
    results = (bounded(48_200,Q(0)), bounded(48_350,eps), mixed(50_500))
    cross_check(results)
    window()
    require(logs(10**22)[0]*1000>50656*D,'new g')
    require(mixed(50656, Q('.003'))<692839*D//10**6, 'new mixed run')
    print('PASS. Finite numerical inequalities only; see the accompanying proof.')

if __name__=='__main__':
    main()
