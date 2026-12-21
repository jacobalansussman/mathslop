"""Small independent arithmetic checks. The complete sieves are separate."""
from hashlib import sha256
from math import prod, gcd, isqrt
from pathlib import Path
assert __debug__
def factors(n):
    d=2
    while d*d<=n:
        while n%d==0:
            yield d
            n//=d
        d+=1
    if n>1:yield n
def prime(n): return list(factors(n))==[n]
def sig(p,a):return (p**(a+1)-1)//(p-1)
for line in open('full'):
    if not line.startswith('cube '):continue
    d,r,p=map(int,line.split()[1:])
    assert prime(p) and prime(r) and pow(p,d,r**3)==1 and pow(p,d,r**4)!=1
    assert all(pow(p,d//q,r)!=1 for q in factors(d))
print('listed cube orders and valuations passed')
for p,a,z in [(5813309,9,10445411),(7873849,8,39296953)]:
    assert prime(p) and prime(z) and z>10**7 and sig(p,a)%4
    assert sig(p,a)%z==0
    small=list(factors(sig(p,a)//z))
    assert max(small)<=10**7 and z**(a-1)<p**a<=z**a
    print('sharp example',p,a,z)
assert 4**3*2496**3*8 < 10**14
assert 10**44*2**189<=10**16*5000000**13
assert 10**88*2**360<10**197
for name,h in [('allcost','44e2b0bcedbd642b71afdc9eeaee35a54ece6dbb20a3bcac59574273bc647a26'),('shortlist','307aeec48222b40fa57df94dbe8cfd7859a0a2ebbc6ebb69c412ccf8ec044ac6'),('exceptions','c7138694c45788adf8c190e947e604968da4d1641273554a5978df28a493c3e2')]:
    assert sha256(Path(name).read_bytes()).hexdigest()==h
assert sorted(Path('recovered').read_bytes().splitlines())==sorted(Path('factors').read_bytes().splitlines())
print('hashes and regenerated smooth catalogue passed')
m=26900273673
F=list(factors(m))
assert F==[3,3,7,7,13,13,61,61,97]
s=prod(sig(p,F.count(p)) for p in set(F))
g=gcd(m,s)
assert m//g==61 and s//g==114 and m//prod(set(F))==16653 and s%4==2
print('witness',m,'H',16653,'D',61,'U',114)
