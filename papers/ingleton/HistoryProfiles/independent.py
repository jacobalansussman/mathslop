"""A second verification in integer subset coordinates."""
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
import runpy,json
root=Path(__file__).resolve().parent
data=runpy.run_path(str(root.parent/'Feedback'/'independent.py'))
f=data['f']
H,I,Q,V,need,eq,pos,lin,m,Equal=[f[k] for k in ('H','I','Q','V','need','equal','positive','dot','m','Equal')]
meta=json.loads((root/'links.json').read_text())
projection,extra=json.loads((root/'local.json').read_text())
U=lin((1,Q),(1,I(0,'A','B')),(-9,V))
cap=lin((1,U),*[(-v,H(4,k)) for k,v in projection.items() if k!='M'])
def local():
    t=Equal(13)
    for a,b,k in [('BD','EF','ABCDEFM'),('AD','GH','ABCDGH'),('CD','IJ','ABCDFHIJM'),
                  ('EAD','KGH','EABGKLCDH'),('EKB','AGL','EABGKLCF')]:t.swap(a,b,k)
    for e in ['ABCD','AECF','BGCH','ABIJ']:
        for part in (e[:3],e[:2]+e[-1],e[2:],e[0]+e[2:],e[1:]):t.link(m(part),m(e))
    t.link(m('A'),m('AM'));t.close()
    z=Counter()
    def hh(k,v):z[t.root(m(k))]+=v
    def mi(k,l,v):hh(k,v);hh(l,v);hh(k+l,-v)
    for (a,b,c,d),w in extra:
        need(w>0 and (m(a)&m(b))==m(c) and (m(a)|m(b))==m(d),'Shannon term')
        for k,x in zip((a,b,c,d),(1,1,-1,-1)):hh(k,x*w)
    hh('M',-8);mi('M','B',18);mi('M','C',-10)
    mi('IM','K',-10);mi('IM','L',-10);mi('IM','KL',18)
    for k,v in projection.items():
        if k!='M':hh(k,v)
    z.pop(t.root(0),None)
    need(not any(z.values()),z)
    print('PASS second local expansion')
def stage(i):return json.loads((root/('stage%d.json'%i)).read_text())
def comparison(n):
    u,v,w,z={6:(1700,-34,62,-248),7:(28014,-462,690,-3990),9:(8116320,-101910,120330,-1010730)}[n]
    def ii(x,y,k=''):return I(5,x,y,k+'G')
    pieces=[pos(*term) for _,*term in f['D']['positive'] if term[1]==5]
    need(len(pieces)==17,'local terms')
    d=lin((1,eq('draw')),*[(1,a) for a in pieces])
    return lin((-2*v,d),(2*v,ii('A','C','D')),(2*v,ii('A','D')),
        (w,ii('B','F','D')),(-w,ii('A','CE','D')),(u,ii('A','E','BD')),(z,ii('A','E','B')))
def row(kind,*arg):
    return comparison(*arg) if kind=='history' else data['observation'](*arg) if kind=='channel' else pos(kind,*arg)
def layer(i,z):
    return Counter({(i,j,k):v for (j,k),v in z.items()})
def links():
    d=I(4,'EL','I');b=I(4,'L','I');h=I(4,'L','I','E')
    def combined(v,w):return lin((1,layer(0,v)),(1,layer(1,w)))
    n=meta['n'];k=meta['k'];need(0<k<n,'discount')
    t=n-k
    gap=lin((13,d),(-18,b))
    a0=H(0,'A');e=H(0,'AC')
    return [combined(lin((t,gap)),lin((n,cap),(k,gap))),
        combined(lin((t,e),(t,h)),lin((-t,e),(k,h))),
        combined(lin((-1,e)),e),
        combined(H(0,'AB'),lin((-1,H(0,'AB')))),
        combined(lin((t,a0),(t,h)),lin((-t,a0),(k,h)))]
def replay():
    f['recovery']();local()
    z=lin((meta['den'],layer(0,V)),(-meta['num'],layer(0,Q)))
    for i in (0,1):
        r=Counter();D=stage(i)
        for w,*arg in D['positive']:
            need(type(w) is int and w>0,'positive multiplier')
            r=lin((1,r),(w,row(*arg)))
        for w,*arg in D['zero']:r=lin((1,r),(w,eq(*arg)))
        for j in range(6):r.pop(next(iter(H(j,0))),None)
        z=lin((1,z),(1,layer(i,r)))
    w=meta['link'];need(min(w[:3])>=0 and len(w)==5,'link signs')
    z=lin((1,z),*zip(w,links()),(stage(1)['numerator'],lin((1,layer(0,Q)),(-1,layer(1,Q)))))
    for i in (0,1):
        for j in range(6):z.pop(next(iter(layer(i,H(j,0)))),None)
    need(not z,('second residual',z))
    c=F(meta['num'],meta['den'])
    need(c==F(204627895355917869148397924761,1393988900340586077831107293614),'bound')
    need(F(146793059332052,10**15)<c<F(146793059332053,10**15),'decimal')
    print('PASS second complete expansion',c)
if __name__=='__main__':replay()
