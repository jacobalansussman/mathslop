"""Fixed-point arithmetic for the reciprocal sum over twice-linked primes."""
from check_special_prime import factors,logs,up,show,power,D,U,X,Q,ceilscale,require
from array import array
from math import isqrt
from collections import defaultdict
T=360000000000
M=150

def ceilinglog(n):
    return up(logs(n)[1]*1000,D)
def extra(r,j):
    if r==5:return 2 if j==5 else 0
    if r<=3 or r%j!=1:return 0
    u=1
    for k in range(2,r):
        u=pow(k,(r-1)//j,r)
        if u!=1:break
    assert pow(u,j,r)==1 and u not in (0,1)
    z=u
    count=0
    for k in range(1,j):
        c=pow(4*z-3,(r-1)//2,r)
        count+=2 if c==1 else 1 if c==0 else 0
        z=z*u%r
    assert z==1
    return count

def build(f,j):
    weights=array('Q',[0])*(X+1)
    weights[1]=D
    bins=defaultdict(int);bins[0]=D
    for n in range(2,X+1):
        p=f[n]
        if n==p:
            r=0 if p==5 else 2 if p==3 else 3 if p%3==1 else 1
            h=extra(p,j)
            assert 0<=r+h<p
        if n==p:
            weights[p]=D*h//(p-r-h)
        elif weights[p] and n//p%p:
            weights[n]=weights[n//p]*weights[p]//D
        if weights[n]:
            bins[up(ceilinglog(n),10)*10]+=weights[n]
    return sorted(bins.items())

def gains(t,shift,bins):
    den=t+shift
    gain=0
    for x,m in bins:
        h=den-2*x
        if h<7210:break
        if h>=7210+2*7601:w=1000
        elif h>=7210+2*6796:w=970
        elif h>=7210+2*3913:w=910
        elif h>=7210+2*2303:w=730
        elif h>=7210+2*1610:w=550
        else:w=210
        gain+=m*h*h*w
    return gain//(1000*den*den)

def short(f):
    w=array('Q',[0])*10001;w[1]=D
    G=D
    for k in range(1,10000):
        p=f[k]
        if k>1:
            r=0 if p==5 else 2 if p==3 else 3 if p%3==1 else 1
            if k//p%p:w[k]=w[k//p]*r//(p-r)
            G+=w[k]
        m=1000 if k>=2000 else 970 if k>=894 else 910 if k>=50 else 730 if k>=10 else 550 if k>=5 else 210
        y=logs(k+1)[1]+3605*D//1000
        assert (G*1000*100000)**200*D**199>=(24850*m)**200*y**399
    for k,l in [(5,1610),(10,2303),(50,3913),(894,6796),(2000,7601)]:
        assert ceilinglog(k)<=l
    assert logs(T)[0]*1000>=26609*D
    assert logs(10)[1]<3*D
    assert logs(1106)[0]-logs(1000)[1]>D//10

def bound(j,f):
    m=5 if j==3 else 1
    bins=build(f,j)
    sh=7210-ceilinglog(25*m)
    s=0
    lower=999999999000000
    for k in range(2001):
        t=26609+100*k
        G=gains(t,sh,bins)
        if k in (0,200,500,2000):print('j',j,'log',t,'gain',show(G),flush=True)
        v=power(t+sh)+1
        lower=lower*1000//1106
        if k<2000:v-=power(t+sh+100)
        else:lower=0
        s+=up(16045*(104*D-100*lower)*v*200,1000*m*100*G*199)
    # Integral of the dropped sources bounded by 5u, u=sqrt(t/(25m))
    s+=up(2*D,isqrt(T*m))
    print('tail',j,show(s),flush=True)
    return s

if __name__=='__main__':
    f=factors()
    short(f)
    print('total tail',show(sum(bound(j,f) for j in (3,5))))
