"""Exact rational checks for the numerical comparisons in Census.tex."""
from fractions import Fraction as F
from pathlib import Path
from math import factorial

def log_bounds(x):
    # Rational atanh series after range reduction.
    assert x>=1
    k=int(x).bit_length()-1
    def estimate(y):
        t=(y-1)/(y+1)
        return 2*sum(t**j/j for j in range(1,63,2))
    L=k*estimate(F(2))+estimate(F(x,2**k))
    return L,L+F(k+1,10**28)
def exp_lo(r):
    assert r>=0
    return sum(F(r)**j/factorial(j) for j in range(240))
def enclose(x,left,right):
    assert F(left)<x[0]<=x[1]<F(right)

X=12*10**11
enclose(log_bounds(50000),'10.81977','10.81979')
enclose(log_bounds(X),'27.81','27.82')
enclose(log_bounds(10**8),'18.42','18.43')
enclose(log_bounds(480),'6.17378','6.17379')
enclose(log_bounds(2),'.69314','.69315')
assert 480*exp_lo(34)>28*10**16
assert 480*exp_lo(F('63.5'))>181*10**28
assert exp_lo(8)>2980 and exp_lo(12)>160000
assert exp_lo(F('31.75'))>6*10**13
assert F(10,24000000)+F(1,X)<F('.0000005') # sqrt(480 X)=24000000
assert F(6,10**8)<F('.0000001')
# The table on page 6 and the three endpoints in Theorem 2.
h=F('10.81977')
params=[('11.48','4.45',4,'2.001',22,'.020','.070'),
        ('12.94','4.62',6,'4.001',24,'.007','.022')]
least=0
for j,row in enumerate(params):
    c,b,n,k,K,early,late=map(F,row)
    def main(s=None,H=h):
        u=H+b
        # (8) decreases with H, increases with s, by the integral form
        # or bound using the endpoint below. Use upper exp enclosure.
        inv=0 if s is None else 1/(s+b)
        e=0 if s is None else 1/exp_lo(2*(s-H))
        return 4*c/30*(F(17,16)*(1/u-inv)-(1-1/u-e)/(2*u**2))
    # Each endpoint is far enough from h that monotonicity in s holds.
    assert main(F('12.789'))+17*c/240/(F('12.788')+b)**2+F('.000001')<F(['.0121','.0134'][j])
    loss=F()
    for a,d,scale in [('18.42','27.8',['.010','.007'][j]),
                      ('27.8','31.75',['.024','.016'][j])]:
        a,d,scale=map(F,(a,d,scale))
        def R(H): return 2*c/K*((d-H+6)/(d+b))**2
        eta=k*(early*R(F('18.42'))+(late*R(F('27.81')) if d>28 else 0))
        assert eta<1 and eta/(1-eta)<scale
        loss+=17*c/120*n*scale*(1/(a+b)-1/(d+b))
    assert loss<F(['.00136','.00156'][j])
    assert n*main(F('31.75'))<F(['.23406','.38966'][j])
    assert main(F(17))<F(['.02763','.03056'][j])
    assert main()<F(['.10345','.11535'][j])
    least+=n*main(None,(47-F('6.17379'))/2)
assert least<F('.689')
assert sum(map(F,['.060','.23406','.38966','.00136','.00156','.000006']))+F(1,181)<F('.69314')
base=sum(map(F,['.060','.10345','.000006']))+3*F('.11535')
assert base+F('.18')<F('.69314')
assert base+3*(F('.02763')+F('.03056'))+F(1,140)<F('.69314')
print("Endpoint estimates and cross-progression losses passed")
d={}
for line in Path('blocks.txt').read_text().splitlines():
    if line.startswith("d="):
        a,r,n,w=(int(s.split('=')[1]) for s in line.split())
        assert (a,r) not in d and w>=n>0
        d[a,r]=w
assert set(d)=={(3,i) for i in [11,17,23,29]}|{(5,i) for i in [7,13,17,19,23,29]}
assert sum(d.values())<60*10**12
assert d[3,11]<69*10**11
assert sum(d[5,i] for i in [7,13,19])<199*10**11
print("Initial interval totals passed")
