"""Check closure implications for the prime 7. Run with assertions enabled."""
import check_paths as chk
from math import prod,isqrt
chk.main()
small=sorted(chk.primes_up_to(10**6))
depth={7:0}
for line in (chk.base/'reach7.txt').read_text().splitlines():
    p,q=map(int,line.split())
    assert 3<q<=10**12 and q%3==1 and q not in depth and p in depth
    assert chk.F(p)%q==0
    top=isqrt(q)
    for r in small:
        if r>top:break
        assert q%r
    depth[q]=depth[p]+1
def v7(n):
    a=0
    while n%7==0:
        a+=1
        n//=7
    return a
hits=sum(v7(chk.F(p)) for p in depth)
print('Tree size, depth, 7-adic valuation',len(depth),max(depth.values()),hits)
assert len(depth)==4290 and hits==1559 and max(depth.values())==204
assert 100*prod(p+1 for p in depth)>218*prod(depth)
print('Squarefree abundancy exceeds 2.18')
for d in range(1,10):
    S=[p for p,k in depth.items() if k<=d]
    n=prod(S)
    s=prod(chk.F(p) for p in S)
    print('depth, size, I(square) with and without 3^2, rounded down to thousandths', d,len(S),13000*s//(9*n*n),1000*s//(n*n))
    if d==7: assert len(S)==19 and 13*s>18*n*n
# Distance to 7, using the three explicitly certified return edges.
nxt=dict(tuple(map(int,line.split())) for line in (chk.base/'paths.txt').read_text().splitlines())
nxt.update({19:127,127:5419,5419:31,31:331,331:7,1009:37,37:7,9181:7})
def distance(p):
    for i in range(16):
        if p==7:return i
        q=nxt[p]
        assert q%3==1 and chk.F(p)%q==0
        p=q
    raise ValueError("long path")
print('Maximum hops to 7 for starts up to a million',max(distance(p) for p in small if p%3==1))
path=[7,19,127,5419,313,181,139,13]
assert all(chk.F(p)%q==0 for p,q in zip(path,path[1:]))
assert chk.F(5419)%31==chk.F(181)%79==0
T=path+[31,79]
assert all(p in depth for p in T)
assert 13*prod(p+1 for p in T)>18*prod(T)
print('Short abundance obstruction passed')
