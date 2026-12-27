"""Slower second, independent check using explicit ordered frames and Python integers.
Python 3 and NumPy. No files from the numerical search are read.
"""
from itertools import permutations,combinations_with_replacement,product
from collections import defaultdict
import struct,sys
import numpy as np
def need(t):
    if not t: raise RuntimeError("failed check")
def read(path):
    with open(path,'rb') as f:
        a,b=struct.unpack('<II',f.read(8))
        need(0<a<b<=10**7)
        T=np.fromfile(f,dtype='<i8',count=32768).astype(object).reshape(-1,8)
        S=np.fromfile(f,dtype='<i8',count=131072).astype(object).reshape(-1,2)
        T=T*(24*b)-(T@np.array([3*(b-a)+8*a*(j in (1,2,4)) for j in range(8)],object))[:,None]
        S=S*(24*b)-(S@np.array([4*(3*b+a),4*(3*b-a)],object))[:,None]
        G={}
        while True:
            r,c,d=struct.unpack('<HBB',f.read(4))
            if (r,c,d)==(65535,0,0):break
            need(0<=r<512 and 0<=c<64 and 1<=d<=64 and (r,c) not in G)
            a0=np.fromfile(f,dtype='<i4',count=d*64).reshape(d,64)
            # Bound every partial dot product explicitly before using int64.
            need(int(abs(a0.astype(np.int64)).max())**2*d<2**63)
            a0=a0.astype(np.int64)
            G[r,c]=a0.T@a0
        need(not f.read())
    return T,S,G,24*b
# Normalize first plane and sort third-color columns. This covers every
# array before the optional additional symmetry reduction below.
P=list(permutations(range(3)))
R=np.arange(512)
def perm(r,p,q):
    return sum(((r>>(3*p[i]+q[j]))&1)<<(3*i+j) for i,j in product(range(3),repeat=2))
tr=sum(((R>>(3*j+i))&1)<<(3*i+j) for i,j in product(range(3),repeat=2))
maps=np.array([perm(R,p,q) for p,q in product(P,repeat=2)])
can=np.minimum(maps.min(0),maps.min(0)[tr])
def ordered():
    X,Y,Z=np.array(list(combinations_with_replacement(range(64),3))).T
    def block(U,V,W):return sum(((y>>i)&1)<<(3*i+j) for i in range(3) for j,y in enumerate([U,V,W]))
    B,C=block(X,Y,Z),block(X>>3,Y>>3,Z>>3)
    for r in R[can==R]:
        # This discards only cases that can put a smaller plane first.
        ix=(can[B]>=r)&(can[C]>=r)
        yield np.full(ix.sum(),r,dtype=int),B[ix],C[ix]
def oriented(A,B,C):
    yield A,B,C
    yield B,A,tr[C]
    yield C,tr[A],tr[B]
def check(path):
    T,S,G,den=read(path)
    # For the Gram part only frames whose first plane matches are needed.
    Gmaps=defaultdict(list)
    Gset={i for i,j in G}
    C0=np.arange(64)
    for p,q in product(P,repeat=2):
        a=perm(R,p,q)
        c=sum((((C0>>p[i])&1)<<i)+(((C0>>(q[i]+3))&1)<<(i+3)) for i in range(3))
        for rb,k in ((a,c),(tr[a],(c>>3)|((c&7)<<3))):
            for r in R:
                if rb[r] in Gset:Gmaps[r].append((rb[r],k))
    # Exact vectorized arithmetic on the restricted words.
    invariance(T,S)
    for A,B,C in ordered():
        # Any triple can be mapped to canonical three-plane packed integer.
        # This unique reduced list is for speed only.
        low=np.full(len(A),1<<27,dtype=np.int64)
        for a,b,c in oriented(A,B,C):
            for u,v,w in [(a,b,c),(tr[a],c,b)]:
                for i,j in product(range(6),repeat=2):
                    x=maps[i*6+j,u]
                    ix=np.flatnonzero(x==A)
                    if len(ix)==0:continue
                    for k in range(6):
                        y=maps[i*6+k,v[ix]]
                        z=maps[j*6+k,w[ix]]
                        low[ix]=np.minimum(low[ix],x[ix]*(1<<18)+y*512+z)
        vals=np.unique(low)
        need(vals.max()<1<<27)
        a,b,c=vals>>18,(vals>>9)&511,vals&511
        yield a,b,c,T,S,G,Gmaps,den
def small(z):
    return ((z>>4)&3)+4*((z>>7)&3)
def decode(u):
    return ((u&3)<<4)+((u>>2)<<7)
def tri(A,B,C):
    return 8*(small(A)+16*small(B)+256*small(C))+(A&1)+2*(B&1)+4*(C&1)
def one(A,B,C):
    return 2*(small(A)+16*(B>>3)+1024*(C>>3))+(A&1)
def invariance(T,S):
    # Only apply the 48-fold shortening when the input itself permits it.
    for full,L,enc in [(True,T,tri),(False,S,one)]:
        u=np.arange(L.size)
        a=decode((u>>3)&15)+(u&1) if full else decode((u>>1)&15)+(u&1)
        b=decode((u>>7)&15)+((u>>1)&1) if full else ((u>>5)&63)<<3
        c=decode((u>>11)&15)+((u>>2)&1) if full else (u>>11)<<3
        def same(q):need(np.all(L.ravel()[q]==L.ravel()))
        same(enc(a,b,c))
        same(enc(tr[a],c,b))
        same(enc(maps[6,a],maps[6,b],c))
        if full:same(enc(b,a,tr[c]))
        else:
            same(enc(a,maps[1,b],maps[1,c]))
            same(enc(a,maps[2,b],maps[2,c]))
def evaluate(path):
    best=None;total=0
    for a,b,c,T,S,G,gm,den in check(path):
        total+=len(a)
        tt=T.ravel();ss=S.ravel()
        score=np.zeros(len(a),object)
        for i,j,k in product((0,2,4),repeat=3):
            score+=tt[tri(maps[6*i+j,a],maps[6*i+k,b],maps[6*j+k,c])]
        for A,B,C in oriented(a,b,c):
            for i,j in product((0,2,4),repeat=2):
                score+=ss[one(maps[6*i+j,A],maps[6*i,B],maps[6*j,C])]
            def get(j):return sum((((B>>(3*i+j))&1)<<i)+(((C>>(3*i+j))&1)<<(i+3)) for i in range(3))
            V=[get(j) for j in range(3)]
            for r in np.unique(A):
                ix=np.flatnonzero(A==r)
                for m,g in gm[r]:
                    # include only pins explicitly given a factor
                    for j in range(3):
                        h=g[V[j][ix]];b1=g[V[(j+1)%3][ix]];b2=g[V[(j+2)%3][ix]]
                        for pin in np.unique(h):
                            if (m,pin) not in G:continue
                            at=h==pin
                            score[ix[at]]+=G[m,pin][b1[at],b2[at]].astype(object)*den
        z=max(score)*48
        if best is None or z>best:best=z
        print('Checked',total,'maximum so far',best,flush=True)
    need(total==123744 and best<0)
    print('PASS',total,best)
if __name__=='__main__':evaluate(sys.argv[1])
