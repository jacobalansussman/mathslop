"""All formal completions of odd squares with <= 2 distinct prime factors.
Run python3 verify_square_pairs.py. Needs Python 3.10+, SymPy, and g++.
All pruning uses integer inequalities. The temporary C++ loop enumerates
pairs of dyadic intervals from the small exact table generated in Python.
"""
from math import gcd,prod,isqrt
from pathlib import Path
from functools import lru_cache
from tempfile import TemporaryDirectory
from subprocess import run
from sympy import integer_nthroot,factorint

def check(v):
    if not v:raise ArithmeticError('check failed')

def sigma(p,a):return (p**(a+1)-1)//(p-1)
def completions(m,s,t):
    g=gcd(m*t,s)
    A,B=m*t//g,s//g
    c=2*A%B
    if c%2==0:c+=B
    while c*B<2*A:
        if A%c==0 and A//c>1:
            x=2*(A//c)-1
            K=(2*A-c)//B
            check(x%B==0 and (2*x*m*t)==K*(x+1)*s)
            yield (m,x,K)
        c+=2*B

def trial(p):
    return p>1 and all(p%j for j in range(2,isqrt(p)+1))

@lru_cache(None)
def prime(p):
    if p<10000:return trial(p)
    # Lucas primality proof, allowing a different witness for every q.
    for q in factors(p-1):
        for a in range(2,p):
            check(pow(a,p-1,p)==1)
            if gcd(pow(a,(p-1)//q,p)-1,p)==1:break
        else:raise ArithmeticError('missing witness')
    return True

@lru_cache(None)
def factors(n):
    f={int(q):int(e) for q,e in factorint(n).items()}
    check(n>=1 and prod(q**e for q,e in f.items())==n)
    check(all(2<=q<=n and e>0 and prime(q) for q,e in f.items()))
    return tuple(f)

def blocks():
    check(3**648>2**1024 and (80*1025**2)**31<2**1024)
    for a in range(2,648,2):
        l=3
        for i in range(a,1024):
            top=1<<(i+1)
            if l**a>=top:continue
            h=int(integer_nthroot(top-1,a)[0])
            check((1<<i)<=l**a<=h**a<top<=(h+1)**a)
            P=l.bit_length()-1
            check(P==h.bit_length()-1)
            yield i,P,a,l,h
            l=h+1+(h%2)
        check(l**a>=2**1024)

COARSE=r"""
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
struct Block{int i,P,a,id;};
int main(){
 vector<Block> V;
 int i,P,a,n=0;
 while(cin>>i>>P>>a)V.push_back({i,P,a,n++});
 for(auto [i,P,a,l]:V)for(auto [j,Q,b,r]:V){
    if(P>Q||i+j>=1024)continue;
    int z=32-__builtin_clz(unsigned((a+1)*(b+1)));
    int d=max({i-j-2,j-i-2,min(i-Q-2,j-P-2),max(i,j)/4-1});
    int cp[]={0,P+1,i+2},cq[]={0,Q+1,j+2};
    int ep[]={P,P+i,9999},eq[]={Q,Q+j,9999};
    bool keep=true;
    for(int s=0;s<3&&keep;s++)for(int t=0;t<3;t++)
        if(min({ep[s],eq[t],d-z})>=z+cp[s]+cq[t]+3){
            keep=false;
            break;
        }
    if(keep)cout<<l<<" "<<r<<"\n";
 }
}
"""
def coarse(v):
    with TemporaryDirectory() as tmp:
        file=Path(tmp)/'pair.cpp'
        exe=Path(tmp)/'pair'
        file.write_text(COARSE)
        run(['g++','-O3','-std=c++17',str(file),'-o',str(exe)],check=True)
        text=''.join(f'{i} {P} {a}\n' for i,P,a,_,_ in v)
        rows=run([str(exe)],input=text,capture_output=True,text=True,check=True)
        return [tuple(map(int,s.split())) for s in rows.stdout.splitlines()]

def pairs():
    v=list(blocks())
    rows=coarse(v)
    print('blocks',len(v),'ordered pairs after coarse pruning',len(rows))
    hits=[]
    nboxes=nfact=noth=ncheck=0
    for left,right in rows:
        i,P,a,l,h=v[left]
        j,Q,b,L,H=v[right]
        t=(a+1)*(b+1)
        for p in range(l,min(h+1,H,2*t*(t+2)),2):
            if not trial(p):continue
            low=max(L,p+2)
            if low>H:continue
            nboxes+=1
            X=p**a
            S=sigma(p,a)
            Z=2*t*X
            qs={q for q in factors(S) if low<=q<=H}
            nfact+=len(qs)
            # q does not divide S. C=Z/S, q >= C/(C-K)-1,
            # q <= C/(C-K)+t. We may also include composites.
            for K in range(1,(Z-1)//S+1,2):
                f=Z-K*S
                start=max(low,(Z+f-1)//f-1)
                stop=min(H,Z//f+t)
                if start%2==0:start+=1
                if start<=stop:qs.update(range(start,stop+1,2))
            noth+=len(qs)
            for q in qs:
                if not trial(q):continue
                ncheck+=1
                hits.extend(completions(X*q**b,S*sigma(q,b),t))
    print('prime and interval combinations',nboxes,'exceptional q occurrences',nfact,
          'candidate count including composites',noth,'prime pairs tested',ncheck)
    print('formal completions',hits)
    check(not hits)

def one():
    # p^(a-1)<=2(a+1)^2, already impossible for a>=6.
    check(3**5>2*7**2)
    count=0
    for a in [2,4]:
        for p in range(3,2*(a+1)**2+1,2):
            if p**(a-1)>2*(a+1)**2 or not trial(p):continue
            count+=1
            check(not list(completions(p**a,sigma(p,a),a+1)))
    print('one-base cases',count)

if __name__=='__main__':
    one()
    pairs()
