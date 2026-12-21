#!/usr/bin/env python3
"""Additional exact calculations for the core progressions.
See the accompanying paper for the mathematical assumptions.
"""
from check_special_prime import (B, C, K, Q, U, Y, X, D, delta, power, require,
                                 logs, factors, up, show, ceilscale, array)
T=360000000000
JOBS=(3,5)
K0=Q('1.04')
MINUS=Q('0.69314')-Q(1,Y-1)-Q(1,Y)

def low(n):return logs(n)[0]*U//D
def high(n):return up(logs(n)[1]*U,D)
def h(j):return 2*B[j]-high(25*(8-j))
def lower(x):return Q(power(x),D)
def upper(x):return Q(power(x)+1,D)
def cut(j):
    m=8-j
    x=high(T)+2*B[j]-low(25*m)+U
    return K[j]*(1-Q(m,T))*lower(x)*U/x

def truncated(j,z):
    require(T<z<25*(8-j)*Y**2,'truncated domain')
    a=low(T)+h(j)
    b=high(z)+2*B[j]-low(25*(8-j))
    d=low(z)+h(j)
    return K[j]*(K0/(delta-1)*(upper(a)-lower(b))
                +Q(T,z)*upper(d)*U/d)-cut(j)

def capped():
    bound=Q(0)
    for j in JOBS:
        m=8-j
        a=low(T)+h(j)
        bound+=(K[j]*K0/(delta-1)*upper(a)-cut(j))/(1-Q(5,Y))
        bound+=Q(2,5*m*Y)
    return ceilscale(bound)

def ratio_checks(j, f):
    # G upper bounds for w<8, B+ upper bound for all t.
    b=Q(B[j],U)
    c=C[j]
    weights=array('Q',[0])*3001
    weights[1]=D
    G=D
    big=gap=0
    require((b+1)*(8+b)<=5*delta*7,'Bernoulli')
    require(logs(3000)[0]>8*D,'small w')
    require((c**200)*(b+5)**399>=1,'G(1)')
    for n in range(2,X+1):
        p=f[n]
        rho=0 if p==8-j else 2 if p==j else j if p%j==1 else 1
        if p==n:
            lo,hi=logs(n)
            big+=up(rho*hi,p-rho)
            gap=max(gap,200*big-401*lo)
        if n<=3000:
            m=n//p
            if m%p:weights[n]=up(weights[m]*rho,p-rho)
            G+=weights[n]
            arg=low(n)+B[j]+5*U
            require((G*c.denominator)**200*U**399 <=
                    (D*c.numerator)**200*arg**399,('G',j,n))
    gap=max(gap,200*big-401*logs(X)[0]+2200000000000000)
    require(gap<=200*D,'B plus')
    print('j',j,'B+ excess <=',show(up(gap,200)))

def loss(j,t,grid,env):
    # t in log units; v2 is an upper bound for 2 log u.
    v2=t-low(25*(8-j))
    if v2<2*low(Y):return 0
    require(v2<2*grid[-1],'previous intervals suffice')
    den=v2+2*B[j]
    total=0
    previous=0
    for i in range(len(env)):
        a=low(Y) if i==0 else grid[i-1]
        if 2*a>v2:break
        mass=env[i]-previous
        previous=env[i]
        z=den+10*U-2*a
        require(mass>=0 and 0<z<den,'weight')
        total+=mass*z*(den+199*z)
    return up(1005*(j-1)*total,1000*200*den*den)

def unbounded(first,extra=0):
    # extra is a numerator at scale D for a possible uncovered group.
    # Include zero residue hits. Their total reciprocal mass and
    # endpoint allowance per label are <= 3/(5 sqrt(mT)) < 1e-6.
    require(9*10**12 < 25*3*T,'zero residue hits')
    hit=D//10**6
    grid=[low(T)]
    fixed={j:first[j]+extra+ceilscale(Q(1,Y)) for j in JOBS}
    env={j:[fixed[j]] for j in JOBS}
    integral={j:0 for j in JOBS}
    worst={j:0 for j in JOBS}
    while grid[-1]<10**7*U:
        a=grid[-1]
        t=up(102*a,100)
        penalties={j:loss(j,t,grid,env[8-j]) for j in JOBS}
        for j in JOBS:
            z=penalties[j]
            require(0<=z<D,('loss',j,z))
            worst[j]=max(worst[j],z)
            k=K0*K[j]*D/(D-z)
            integral[j]+=ceilscale(k/(delta-1)*(upper(a+h(j))-lower(t+h(j))))
            endpoint=ceilscale(k*upper(t+h(j))*U/(t+h(j)))
            env[j].append(max(env[j][-1],fixed[j]+integral[j]+endpoint+hit))
        grid.append(t)
    require(Q('1.000001')*4*Q('.694')<Q(logs(17)[0],D),'tail correction')
    require(Q(Y*Y,(Y-5)*(Y-1))<Q('1.00001'),'change')
    require(Q(3005,2995)<Q('1.004') and Q('1.004')*Q('1.00001')<Q('1.005'),'multiplier')
    u=sum(integral.values())+2*hit
    for j in JOBS:
        u+=ceilscale(17*K0*K[j]/(delta-1)*upper(grid[-1]+h(j))-cut(j))
    print('grid',len(grid)-1,'upper log endpoint',grid[-1],'peak losses',*(show(worst[j]) for j in JOBS))
    return u

def totals(fileA,fileB):
    import re
    from pathlib import Path
    nums=lambda x: list(map(int,re.findall(r'\d+',x)))
    main=Path(fileA).read_text().splitlines()
    other=Path(fileB).read_text().splitlines()
    n=[nums(x) for x in other[:4]]
    require([x[0] for x in n]==[11,7,13,19],'residue order')
    c,s,d=nums(other[-1])
    require(c==sum(row[1] for row in n) and s==sum(row[2] for row in n),'totals')
    require(d==nums(main[-1])[0]==180000000000000000,'common scale')
    first={3:up(n[0][2]*D,d),5:up((s-n[0][2])*D,d)}
    mass=first[3]+first[5]+up(nums(main[3])[0]*D,d)
    print('initial classes',*(show(first[j]) for j in JOBS),'all',show(mass))
    return first,mass

def result(cost,tail,z,w):
    mass=MINUS-Q(cost+tail,D)
    ans=(mass-3*truncated(3,z)-truncated(5,z))*z
    weight=(mass-3*truncated(3,w)-truncated(5,w//2))*w
    require(w%2==0 and T**2>10**23,'weight threshold')
    print('core tail',show(tail),'remaining >',show(int(mass*D)))
    print('count >',int(ans),'weighted count >',int(weight),'log10 product >',int(23*weight))
    return int(ans),int(weight)

if __name__=='__main__':
    import sys
    from pathlib import Path
    if len(sys.argv)!=2:raise SystemExit('Usage: python3 broaden.py PATH_TO_LOG_DIRECTORY')
    d=Path(sys.argv[1])
    require('PASS: finite arithmetic only.' in (d/'specialrun.log').read_text(),'initial checks')
    require(Q(6932,10000)+Q(1,Y-1)<Q('0.694'),'total reciprocal bound')
    f=factors()
    for j in JOBS:ratio_checks(j,f)
    s,m=totals(d/'squares.log',d/'progressions.log')
    print('Case I, exponents 2 and 4')
    ans,w=result(m,capped(),2700*10**12,3900*10**12)
    require(ans>=39500*10**9 and w>=56700*10**9,'Case I')
    print('Case II, divisible by 3 or 5')
    ans,w=result(m,unbounded(s),91*10**12,130*10**12)
    require(ans>=1598*10**9 and w>=2289*10**9,'Case II')
    print('Case III, reciprocal allowance 0.001')
    ans,w=result(m+D//1000,unbounded(s,D//1000),82*10**12,120*10**12)
    require(ans>=1418*10**9 and w>=2030*10**9,'Case III')
    print('PASS: logs and finite comparisons only.')
