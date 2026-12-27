"""Check exact lifts and separating functionals. Run with Python 3.10+ in this directory."""
import json,zlib
from fractions import Fraction
from itertools import permutations,combinations
from pathlib import Path
import model as m
import slices as a
if not __debug__: raise RuntimeError('Enable assertions')
P=json.loads(Path('proofs.json').read_text())
u=[8,14,14,16,18,18,20,20,20,19,20,20]
v=[8,16,16,15,22,22,24,26,26,28,28,28]
x=[17,34,33,32,45,46,48,49,55,54,59,59,59]
previous=[4,7,8,8,10,10,11,10,11,12,12,12,12]
G=[0,-2,0,-7,4,18,-4,-6,0,-3,0,0]
H=[0,-6,0,-3,4,18,-4,-2,0,-7,0,0]
def value(r,z):return sum(z[i]*b for i,b in r)
def full(c,z):
    assert len(z)==c.n
    return [value(t.items(),z)for t in c.h]
def dual(y):
    return [y[63^s]-y[-1]+sum(y[1<<i] for i in range(6) if s>>i&1)for s in range(64)]
def lift(c,rec,y=None):
    d,z=rec
    assert type(d)==int and d>0 and all(type(t)==int for t in z)
    assert len(z)==len(c.names) and all(value(r,z)>=0 for r in c.rows)
    if y is not None:assert z[:c.n]==[d*t for t in y]
    return z[:c.n]
def prove(c,rec,f):
    R=list(c.rows)
    assert all(0<=i<len(R) and p>0 and q>0 for i,p,q in rec)
    r=m.row(*[(Fraction(p,q),dict(R[i]))for i,p,q in rec])
    assert r=={i:b for i,b in enumerate(f) if b}
def primitive(f):
    g=m.gcd(*f)
    return tuple(q//g for q in f)
def restrict(c,f):
    counts=[0]*c.n
    for s,z in enumerate(f,1):counts[next(iter(c.h[s]))]+=z
    return counts
def test_slices():
    rows=[]
    for key in 'DS':
        data,V,A=a.verify(key)
        rows.extend(a.expand(t,list(range(-1,63)),63)for t in data['proofs'])
        for tag,c in [('zero',m.Cone(key,depth=0)),('direct',m.Cone(key)),('both',m.swap(m.Cone(key)))]:
            assert [a.name(s)for s in c.names[:c.n]]==data['coords']
            cert=P[key+tag]
            assert len(cert)==len(A)
            miss=[]
            for i,((kind,rec),f) in enumerate(zip(cert,A)):
                if kind=='proof':prove(c,rec,f)
                else:
                    assert kind=='miss' and a.dot(lift(c,rec),f)<0
                    miss.append(i)
            print(key,tag,len(A)-len(miss),'of',len(A))
            if tag=='both':
                if key=='D':assert not miss
                else:
                    assert miss==[10,22]
                    m.core(c)
                    for j in miss:assert tuple((i,z) for i,z in enumerate(A[j]) if z) in c.rows
    return rows
def test_lifts():
    d=m.enhanced('D',omit=True)
    b=m.enhanced('D')
    assert d.names==b.names and set(d.rows)<=set(b.rows)
    omitted=set(b.rows)-set(d.rows)
    assert len(omitted)==6 and dual(full(d,u))==full(d,v) and dual(full(d,v))==full(d,u)
    for name,h,f in [('69',u,G),('71',v,H)]:
        scale,z=P[name]
        lift(d,P[name],h)
        assert a.dot(h,f)==-1
        gaps=sorted(Fraction(value(t,z),scale) for t in omitted)
        assert gaps==[-1]*4+[0,0]
    c=m.swap(m.Cone('D'))
    for f in (G,H):
        j=next(i for i,r in enumerate(json.loads(Path('D.json').read_text())['proofs'])if r[0]==f)
        terms=P['Dboth'][j][1]
        R=list(c.rows)
        missing=[(i,p,q)for i,p,q in terms if R[i]in omitted]
        assert len(missing)==1 and missing[0][1:]==(1,1)
        print('Forced negative rank, unit coefficient',c.rows[R[missing[0][0]]])
    c=m.swap(m.Cone('C'))
    lift(c,P['old'],previous)
    r=m.swap(m.feedback(m.Cone('C'),low=1))
    f,terms=P['repair']
    prove(r,terms,f)
    assert a.dot(previous,f)==-1 and len(terms)==5
    print('Five-row positive-degree repair verified.')
    c=m.enhanced('C')
    lift(c,P['cyclic'],x)
    X=full(c,x)
    Y=dual(X)
    assert dual(Y)==X
    lift(c,P['cyclicDual'],[Y[s]for s in c.names[:c.n]])
    print('Two cyclic lifts verified, each with',len(c.names),'coordinates and',len(c.rows),'distinct constraints.')
    return X,Y
def tests5():
    paths=set()
    for A,B,C,D,E in permutations([1,2,4,8,16]):
        for l,r in [((A,B),(A,B)),((A,B|C),(A,B|C)),((A|B,C|D),(A|B,C|D)),
                    ((A,B),(A,C)),((A,B),(A,B|C)),((A,C|D),(B,C|D))]:
            paths.add(tuple(sorted((tuple(sorted(l)),tuple(sorted(r))))))
    assert len(paths)==175
    return sorted(paths)
def minors(y):
    for ctr in [0,32,1,2,4]:
        yield [y[s|(32 if ctr==32 or s&ctr else 0)]-(y[32] if ctr==32 else 0) for s in range(32)]
def check_ci(base,tower,rec):
    d,*z=rec
    assert all(type(l)==int for l in rec) and d>0
    b=[d*r for r in base]+z
    assert len(b)==128 and all(b[i]+b[j]>=b[k]+b[l] for i,j,k,l in a.elemental[7])
    for j,(s,t) in enumerate(tower):
        q=len(base)<<j
        assert b[s|q]==b[s] and b[t|q]==b[t] and b[q]==b[s]+b[t]-b[s|t]
def extensions(X,Y):
    ci,minor=json.loads(zlib.decompress(Path('five.json.z').read_bytes()))
    g=m.group('C',6)
    tests=sorted({min(tuple(sorted((p[s],p[t])))for p in g) for s,t in combinations(range(1,64),2)
                  if (s&t)not in (s,t)},key=lambda z:(sum(b.bit_count() for b in z),z))
    assert len(tests)==232 and len(ci)==464 and len(minor)==1750
    five=json.loads(Path('five-facets.json').read_text())
    for i,y in enumerate([X,Y]):
        for j,t in enumerate(tests):check_ci(y,[t],ci[i*232+j])
        for j,b in enumerate(minors(y)):
            for p in permutations(range(5)):
                v=[b[sum(1<<p[l] for l in range(5) if s>>l&1)] for s in range(1,32)]
                assert all(a.dot(f,v)>=0 for f,_ in five)
            for k,t in enumerate(tests5()):check_ci(b,t,minor[(i*5+j)*175+k])
    print('464 single-intersection lifts and 1750 five-label certificates verified.')
def mask(p,s):
    return sum(1<<p[i] for i in range(6) if s>>i&1)
perms=[[mask(p,s)-1 for s in range(1,64)] for p in permutations(range(6))]
def orbit(f):return {tuple(f[i]for i in p) for p in perms}
def gf2(cols):
    piv={}
    for x in cols:
        while x:
            i=x.bit_length()
            if i not in piv:
                piv[i]=x
                break
            x^=piv[i]
    return len(piv)
def stock():
    V=set()
    for data,cap,flip in json.loads(Path('stock.json').read_text()):
        assert len(data)==6 and all(type(z)==int and z>=0 for L in data for z in L)
        w={z for L in data for z in L if z&(z-1)}
        assert len(w)<=2 or w=={21,41,74}
        h=[gf2(z for i,L in enumerate(data) if s>>i&1 for z in L)for s in range(1,64)]
        if not flip and cap==h[-1]:V.update(orbit(h))
    assert a.rank(V)==63
    return V
def facet(V,f):
    assert all(a.dot(y,f)>=0 for y in V)
    assert a.rank(y for y in V if a.dot(y,f)==0)==62
def test_full(X,Y,rows):
    V=stock()
    d=m.Cone('D')
    c=m.swap(m.Cone('I'))
    for name in 'FKGH':
        f,terms=P['full'+name]
        prove(c,terms,[f[s-1]for s in c.names[:63]])
        facet(V,f)
        assert len(orbit(f))==360
        if name in 'GH':
            assert restrict(d,f)==(G if name=='G' else H)
            assert len(terms)==31
        print(name,'tight span 62, proof length',len(terms))
    terms={str(j):1 for j in [30,88,99,194,218,416,488,500,638,641,698,831,998,1044,1145,1506,1516,1620,1716,1785]}
    J=a.expand([None,[[1,6],[2,20]],terms],list(range(-1,63)),63)
    assert restrict(m.Cone('C'),J)==[0,-5,0,0,5,5,0,-2,-1,3,-3,-2,0]
    D=tuple(a.dot(J,dual([int(s==i) for s in range(64)])[1:])for i in range(1,64))
    assert a.dot(J,X[1:])==a.dot(D,Y[1:])==-1
    facet(V,J);facet(V,D)
    assert len(orbit(J)|orbit(D))==1440
    for y in [X,Y]:
        assert all(a.dot(f,z)>=0 for z in orbit(y[1:]) for f in rows)
    print('Both cyclic tables pass every permutation of the 97 full rows.')
    print('J and its dual have tight rank 62 and 1440 distinct relabelings together.')
    path_checks(V,X,J,D)
def path_checks(V,X,J,D):
    import paths
    c=paths.ordered('I')
    assert (len(c.names),len(c.rows))==(1548,134821)
    f,small,g,second=json.loads(Path('pathfull.json').read_text())
    g=tuple(map(int,g))
    test_printed(J,'J')
    test_printed(g,'M')
    assert restrict(m.Cone('C'),g)==restrict(m.Cone('C'),J)==f
    prove(paths.ordered('C'),small,f)
    first=json.loads(Path('Jproof.json').read_text())
    A=list(c.rows.items())
    co=m.rev(c)
    for y,terms in [(J,first),(g,second)]:
        assert len(terms)==13 and all(s==t==1 for j,s,t in terms)
        prove(c,terms,[y[i-1]for i in c.names[:63]])
        specific=[A[j][1]for j,s,t in terms if 'path' in str(A[j][1])]
        assert len(specific)==1
        assert specific[0]==(('path',0,(1,2,16,32),4,0,8,1) if y==J else ('path',0,(2,4,16,32),1,0,8,1))
        for j,s,t in terms:
            dual_row=m.row(*[(v,co[i])for i,v in A[j][0]])
            div=m.gcd(*dual_row.values())
            assert not div or tuple(sorted((i,v//div)for i,v in dual_row.items())) in c.rows
        print('Single composition term',specific[0])
    e=tuple(a.dot(g,dual([int(s==i)for s in range(64)])[1:]) for i in range(1,64))
    assert len(orbit(g)|orbit(e)|orbit(D)|orbit(J))==2880
    facet(V,g)
    facet(V,e)
    assert a.dot(g,X[1:])==a.dot(e,dual(X)[1:])==-1
    print('Four orbits of 720 facets separated by ordered maps.')
def test_fork():
    import fork,paths
    bad,other=json.loads(Path('fork.json').read_text())
    w=[3,6,6,6,8,8,9,8,9,9,9,9,9]
    c=paths.ordered('C')
    cols=[1,2,4,217,224,419,8,16,32,64,128,256,41,465,263,61,164,273]
    assert full(c,w)==[gf2(v for j,v in enumerate(cols) if s>>(j//3)&1) for s in range(64)]
    lift(c,bad,w)
    d,z=bad
    assert d==2
    def r(i,j):
        return Fraction(value(fork.rho(c,(1,2),i,j).items(),z),d)
    cases=[(12,12),(12,28),(4,12),(4,28),(8,28),(4,44),(8,44),(8,12),(12,44)]
    assert [r(i,j)for i,j in cases]==[2,1,1,0,0,0,1,1,1]
    assert all(r(0,j)+r(i,60)==r(0,60) for i,j in cases)
    f=fork.branch(c,(1,2),4,8,16,32)
    assert value(f.items(),z)==-d
    n=len(c.rows)
    fork.add_forks(c)
    assert len(c.rows)-n==60
    lift(c,other,w)
    print('Binary realization, impossible ordered lift and alternative lift passing 60 branching tests verified.')
def test_printed(y,name):
    import re
    src=Path('Six-Ordered-Maps.tex').read_text().split(name+'={}&')[1].split(',' if name=='J' else '.')[0]
    line=src.replace('\\\\','').replace('&','').replace(' ','').replace('\n','')
    terms=re.findall(r'([+-]?)([0-9]*)([A-F]+)',line)
    assert ''.join(''.join(t)for t in terms)==line
    f=[0]*63
    for sign,n,word in terms:
        f[sum(1<<(ord(a)-65)for a in word)-1]+=int(n or 1)*(-1 if sign=='-' else 1)
    assert tuple(f)==tuple(y)


def test_five():
    d=m.swap(m.Cone('I',n=5))
    data=json.loads(Path('five-facets.json').read_text())
    assert len(data)==28 and (len(d.names),len(d.rows))==(199,3184)
    for f,r in data:
        assert len(f)==31
        prove(d,r,[f[j-1] for j in d.names[:31]])
    print('Five labels, 24 DFZ and four Ingleton forms verified.')

if __name__=='__main__':
    test_five()
    test_fork()
    rows=test_slices()
    X,Y=test_lifts()
    extensions(X,Y)
    test_full(X,Y,rows)
    print('All exact checks passed.')
