"""Small prime and sieve denominator checks. Python 3.9+."""
from array import array
from fractions import Fraction as Q
from math import isqrt
import check_paths
if not __debug__:
    raise RuntimeError("Run without -O")
Y=10**10
X=4*10**6
D=10**12

def low_primes():
    
    Q0=sorted(check_paths.primes_up_to(10**6))
    rows=[]
    for q in Q0:
        if q<=3:continue
        inv=pow(6,-1,q)
        rows.append((q,0,inv))
        if q%3==1:
            for b in range(2,q):
                r=pow(b,(q-1)//3,q)
                if r!=1:break
            assert r*(r+1)%q==q-1 and r!=q-1-r
            rows.extend([(q,r,inv),(q,q-1-r,inv)])
    for residue,bottom in [(1,10**6),(5,1000)]:
        mult=3 if residue==1 else 1
        more=[]
        for q in Q0:
            if q>1000:break
            if q%3!=1:continue
            for a in range(q):
                t=check_paths.F(a)*pow(mult,-1,q)%q
                if check_paths.F(t)%q==0:more.append((q,a,pow(6,-1,q)))
        n=v=0
        P=bottom+1+(residue-bottom-1)%6
        assert bottom<P<=bottom+6 and P%6==residue
        while P<=Y:
            size=min(50000000,(Y-P)//6+1)
            ok=bytearray([1])*size
            for q,a,inv in rows:
                j=(a-P)*inv%q
                assert (P+6*j)%q==a
                if P+6*j==q:j+=q
                if j<size:ok[j::q]=bytes((size-1-j)//q+1)
            for q,a,inv in more:
                j=(a-P)*inv%q
                if j<size:ok[j::q]=bytes((size-1-j)//q+1)
            j=ok.find(b'\x01')
            while j>=0:
                p=P+6*j
                n+=1
                v+=1+(D-1)//(p-1)
                j=ok.find(b'\x01',j+1)
            P+=6*size
        assert Y<P<=Y+6
        print('Residue, survivors, upper bound / 10^12',residue,n,v,flush=True)
        assert v<=(9700000000 if residue==1 else 28900000000)

# Log enclosure using 2 atanh(z), z<=1/3.
def mant(a,b):
    z=Q(a-b,a+b)
    assert 0<=z<=Q(1,3)
    return int(2*D*sum(z**i/i for i in range(1,31,2)))

M=4096
tab=[mant(M+h,M) for h in range(M+1)]
assert Q(2*D,31*3**31)/(1-Q(1,9))<1

def logs(n):
    k=n.bit_length()-1
    h=(n*M>>k)-M
    return k*tab[M]+tab[h],k*(tab[M]+2)+tab[h+1]+2

def sieve_check():
    f=array('I',[0])*(X+1)
    for p in range(2,isqrt(X)+1):
        if not f[p]:
            for j in range(p*p,X+1,p):
                if not f[j]:f[j]=p
    w=array('Q',[0])*(X+1)
    w[1]=G=D
    B=I=gap=0
    for n in range(2,X+1):
        p=f[n] or n
        rho=2 if p==3 else 3 if p%3==1 else 1
        if n==p:
            lo,hi=logs(n)
            gap=max(gap,199*hi-100*B)
            B+=rho*lo//p
        if n>500 and (n%4==0 or n==X):
            # Left endpoint supplies the whole interval.
            # Use saved G(n-4).
            assert 100*saved*D>=31*(logs(n)[1]+3*D)**2,(n,saved/D)
        d=n//p
        if d%p:w[n]=rho*w[d]//(p-rho)
        r=2*n-1
        I+=2*G//r+2*G//(3*r**3)
        G+=w[n]
        if n%4==0:saved=G
    gap=max(gap,199*logs(X)[1]-100*B+2*D)
    print('B gap, lower integral',Q(gap,100*D),Q(I,D),flush=True)
    assert gap<=324*D and I>=646*D
    assert logs(X)[1]*100<1521*D
    assert (Q(299,100)*646/Q(31,100))**100>Q(1845,100)**299

if __name__=='__main__':
    check_paths.main()
    low_primes()
    sieve_check()
