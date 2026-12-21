"""Exact gap sieve for finite prime sets. Run without -O in Python 3.9+."""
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
    R=10**6
    require(Q(R*R,(R-5)*(R-1))<Q('1.00001'),'change of weights')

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
        if n>=12032 and n%64==0:
            a=logs(n+64)[1]+3283*(D//1000)
            require((G*1000)**200*D**199>=311**200*a**399,('finite G',n))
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

from bisect import bisect_right
def exp_up(t):
    # exp(t), 0 <= t <= 2. Geometric bound on the omitted series.
    require(0<=t<=2,'exp')
    p=c=D
    for i in range(1,24):
        p=up(p*t.numerator,i*t.denominator)
        c+=p
    return c+p

def model(extra):
    # Each grid endpoint x is stored as 1000*x. S[i] majorizes mass
    # up to and including e^(grid[i]/1000). Below the first endpoint it is zero.
    g=23025
    grid=[13810,g]
    F=31*D//1000
    S=[0,F]
    h=2566
    require(logs(10**6)[0]>13810*D//U and logs(10**10-1)[0]>g*D//U,'logs')
    require(logs(12032)[1]<9512*D//U,'u minimum')
    require(Q(10**6*2,10**6-3)<Q('2.001'),'local product')
    require(Q(1,7)>Q('0.136') and Q(3,7*99000)<Q(5,1000000),'small terms')
    safety=5*D//1000000
    require(logs(99000)[1]*2<g*D//U,'sqrt start')
    # Subtract at least .016 after three full log units
    # by integrating just [exp(g),exp(g+3)] using a tangent bound.
    a=Q(g+h,U)
    require( sum(Q(3)**i/__import__('math').factorial(i) for i in range(12))>20,'exp3')
    correction=160*D//10000
    require(K[3]*(Q('0.95')-2/a)/a**2>Q(correction,D),'correction')
    mult=Q(exp_up(Q(2001,1000)*extra),D)
    cap=Q(7,10)
    count=0
    while grid[-1]<10**8:
        left=grid[-1]
        right=up(101*left,100)
        V=right-4000 # represents 2 log u
        require(V<2*left,'past endpoints')
        end=bisect_right(grid,V//2)
        require(end<len(grid),'available')
        prodpen=Q(exp_up(Q(2001*S[end],1000*D)),D)
        den=V+6566
        tot=0
        for i in range(end):
            z=den-2*grid[i]+8000
            require(0<z<den and S[i+1]>=S[i],'kernel')
            tot+=(S[i+1]-S[i])*z*(den+199*z)
        loss=Q(201*tot,100*200*den*den*D)
        P=prodpen
        if loss<1 and 1/(1-loss)<P:
            P=1/(1-loss)
            count+=1
        C=K[3]*A*P*mult
        area=power(left+h)+1-power(right+h)
        F+=up(C.numerator*area*200,C.denominator*199)
        endpoint=up(C.numerator*(power(right+h)+1)*U,C.denominator*(right+h))
        if left<g+3000<=right:F-=correction
        S.append(max(S[-1],F+endpoint+safety))
        grid.append(right)
    require(Q(S[-1],D)<cap,'bootstrap')
    P=Q(exp_up(Q('2.001')*(cap+extra)),D)
    C=P*K[3]*A
    tail=up(C.numerator*(power(grid[-1]+h)+1)*200,199*C.denominator)
    total=max(S[-1],F+tail+safety)+D//1000000
    print('extra',extra,'steps',len(grid)-2,'ratio uses',count,'endpoint',grid[-1],
          'upper',show(total))
    return total
if __name__=='__main__':
    preliminary()
    constants(3,factors())
    for e in [0,10,12]:
        result=model(Q(e,1000))
        bound={0:66956,10:68768,12:69140}[e]
        require(100000*result<bound*D,'final sum')
        target={0:1954,10:1990,12:1997}[e]
        require(logs(target)[0]-logs(1000)[1]>bound*D//100000,'Euler product')
