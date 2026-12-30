"""Rational verification of the delayed, multiplicative-loss estimate.
Use the G, A bounds printed by grid.cpp, and finite counts blocks.cpp.
"""
from fractions import Fraction as Q
from bisect import bisect_left
from functools import lru_cache
from pathlib import Path
a=Q('27.81')
T=2_000_000
S=10**14
def raised(x):return -(-x.numerator//x.denominator)
def epart(x,k):
    y=t=Q(1)
    for i in range(1,k+1):
        t*=x/i
        y+=t
    return y,t
@lru_cache(None)
def nexp(x):
    assert x>=0
    return Q(raised(Q(S)/epart(Q(x),45)[0]),S)
def uexp(y,k):
    assert 0<=y<k+2
    w,t=epart(Q(y),k)
    return w+t*y/(k+1)/(1-y/(k+2))
assert epart(a,120)[0]>10**12 and uexp(a,120)<12*10**11
assert nexp(Q('3.5'))*30<1
assert 1/a/3+Q(5,6)<Q('.85')
assert 1/(1-3*nexp(6)*(1+Q('.85')/a))<Q('1.009')
assert Q('1.009')*Q('1.000001')<Q('1.010')
assert uexp(Q('18.4'),100)<10**8
assert uexp(Q('2.80001'),24)<17
small=[Q('.00547'),Q('.01846')]
sml=Q('.05878')
weights={}
for line in (Path(__file__).parent/'blocks.txt').read_text().splitlines():
    if not line.startswith('d='):continue
    m,r,n,w=(int(s.split('=')[1]) for s in line.split())
    assert n>0 and w>=n and (m,r) not in weights
    weights[m,r]=Q(w,10**15)
assert set(weights)=={(3,r) for r in [11,17,23,29]}|{(5,r) for r in [7,13,17,19,23,29]}
assert sum(weights.values())<sml and weights[3,11]<small[0]
assert sum(weights[5,r] for r in (7,13,19))<small[1]
# t endpoints, including t=70 and t=256
mesh=[a]
for end in (70,256,T):
    while mesh[-1]<end:
        mesh.append(min(Q(end),Q((mesh[-1]*1001*1000).__floor__(),10**6)))
typed=[[0],[0]]
full=[0,0]
worst=[0,0]
counts=[(3,4,1,Q('.327'),[2133,2215,2265],[374,339,410],['1.85','2.40']),
        (5,6,3,Q('.290'),[2139,2454,2519],[353,322,372],['1.35','1.90'])]
for i,t in enumerate(mesh[:-1]):
    v=mesh[i+1]
    w=(1/t+Q('.85')/t**2)*(v-t)
    for k,(m,n,r,c,shifts,alphas,cut) in enumerate(counts):
        if t<256:x=Q(cut[t>=70])
        else:x=Q(8+((t//256).bit_length()-1))
        u=t/4-x; U=v/4-x
        assert u>=Q('4.95') and 2*U+Q('3.5')<t
        y=Q(0)
        if U>Q('18.4'):
            j=bisect_left(mesh,U+3)
            assert j<=i
            y=(m-1)*Q('1.010')*(small[1-k]+Q(1,10**8)+Q('.005')+Q(typed[1-k][j],S))
            assert y<Q('.5')
            worst[k]=max(worst[k],y)
        if t<256:
            assert U<64
            j=(u>=7)+(u>=16)
            shift=Q(shifts[j],1000)
            alpha=Q(max(alphas[j:(U>=7)+(U>=16)+1]),1000)
        else:shift=Q(2)
        D=uexp(y,4)/(c*(u+shift))
        if t<256:
            h=(Q('.0071'),Q('.001'),Q('.000001'))[j]
            assert nexp([Q('4.95'),7,16][j])<h
            B=Q(2,m)*alpha*D+Q(m-2,m)*h
        else:B=1
        E=Q(n,4)*(Q('1.7')*(2*U+Q('3.5')))*nexp(2*x)*B**2
        full[k]+=raised(w*S*(Q(n,8)*D+E))
        typed[k].append(typed[k][-1]+raised(w*S*(Q(r,8)*D+E)))
tail=sum(Q(n,8)*17/(c*Q('.225'))*(Q(1,T)+Q('.85')/(2*T*T)) for m,n,r,c,*_ in counts)
# Error tail <= 3 * int exp(-.05 t) = 60 exp(-.05 T) < 10^-10
assert 60*nexp(30)<Q(1,10**10) and T>600
tail+=Q(1,10**10)
total=Q('.005')+sml+Q(sum(full),S)+tail
print('cells',len(mesh)-1, 'typed units',typed[0][-1],typed[1][-1])
print('max exponents (up /1e6)',*[raised(x*10**6) for x in worst])
print('full units',full,'tail units',raised(tail*S),'total units',raised(total*S))
assert tail<Q('.000155465469')
assert total+Q(2,10**8)<Q('.68944')
assert uexp(Q('.69314'),24)<2 and epart(Q('.694'),15)[0]>2
assert Q(1,10**8)+1<Q('1.000001')
assert Q(10**8,10**8-5)<Q('1.000001')
assert Q('1.7')*Q('2.5')*(Q('.45')+Q('3.5')/T)*(1+Q('.85')/T)<3
print('All rational checks passed')
