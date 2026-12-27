"""Verify the resampling bound in named entropy coordinates. No optimizer."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import runpy,json
root=Path(__file__).resolve().parent
tilt=root.parent/'Tilt'
prior=runpy.run_path(str(tilt/'replay.py'))
need,Sheet,asym=(prior[k] for k in ('need','Sheet','asymmetric'))
names='ABCDEFGHIJKLM'
u='EABGKL'
marks='FDHPYZ'
# Image in the original drawing of the marks and vertices at one shift.
def turn(s,i):
    need(set(s)<=set(u+marks+'C'))
    tr=str.maketrans(u+marks,u[i:]+u[:i]+marks[i:]+marks[:i])
    return s.translate(tr)
rev=str.maketrans('AEFKBGHL','BGHLAEFK')
def cells(t):
    t.cell('AB','CD');t.cell('AE','CF');t.cell('BG','CH');t.cell('AB','IJ')
def windows():
    runpy.run_path(str(root/'history.py'))['verify']()
    return F(1963,2048),F(3397,2048),F(117416096,888832)

def walk(t,weight):
    need(weight>0)
    W,T,K=windows()
    weight*=434
    t.info("A","E","BG",-33691*weight)
    times=2048*weight
    def mult(a):
        b=F(a*times);need(b.denominator==1);return int(b)
    for s,c in [('ABCDEF',1),('ABCDEFG',-2),('FG',2),('DJ',2),
                ('F',-2),('G',-1),('DEFG',2),('DFG',-2)]:
        t.H(s,mult(2*T*c))
    for x,y,k,c in [('B','F','D',W+1),
                    ('A','C','D',-2*T),('A','CE','D',-W-1),('A','D','',-2*T),
                    ('A','E','BD',K)]:
        t.info(x,y,k+'G',mult(c))

meta=json.loads((root/'links.json').read_text())
projection,extra=json.loads((root/'local.json').read_text())
def replay(d,delta=0,fork=False):
    sheets=[Sheet(n) for n in (13,13,12,12,12,14)]
    o,x,c,r,f,z=sheets
    for t in sheets[:5]:cells(t)
    # Position names A..F, common anchor G, marks H..M, fresh posterior N.
    verts='ABCDEF';marks0='HIJKLM'
    z.exchange('BCHIJ','FEMLK')
    z.exchange('ABEHK','DCFJM')
    z.exchange('G','N',verts+'GN')
    for i,v in enumerate(verts):
        left=verts[i-1]+marks0[i-1]
        right=verts[(i+1)%6]+marks0[i]
        z.cell(v+right[0],'G'+right[1])
        z.exchange(left,right,v+'G'+left+right)
    weights=Counter()
    def score(w):
        o.info('A','B','',w)
        for y in 'CD':o.info('A','B',y,-w)
        o.info('C','D','',-w)
    for w,kind,*data in d['positive']:
        need(type(w) is int and w>0)
        j,*a=data
        need(type(j) is int and 0<=j<6)
        t=sheets[j]
        if kind=='relay':
            need(j==5 and not a);walk(t,w);continue
        if kind=='sh':t.elementary(w,*a);continue
        allvars=''.join(a)
        need(len(set(allvars))==len(allvars) and set(allvars)<=set(t.all))
        if kind=='phi':
            X,Y,P,R,k=a;asym(t,(X,Y,P,R),k,w)
        elif kind=='m1':
            X,Y,P,R,Z,k=a
            t.info(X,Y,k,-w);t.info(X,Y,P+k,w);t.info(X,Y,R+k,w)
            t.info(P,R,k,w);t.info(R,X,Z+k,w);t.info(R,Z,X+k,w);t.info(X,Z,R+k,w)
        elif kind=='channel':
            e,k=a
            need(j in (2,4) and (e in u+u[0] or e[::-1] in u+u[0]) and k in ('I','J'))
            o.H('ABCD',w);o.info('A','B','',w);score(-9*w)
            t.info(e,k,'',26*w);t.info(e[0],k,'',-20*w);t.info(e[1],k,'',-8*w)
        elif kind=='rib':
            e,z=a
            need(len(e)==2 and (e in u+u[0] or e[::-1] in u+u[0]) and 2<=j<=4)
            o.H('ABCD',w);o.info('A','B','',w);score(-9*w)
            t.info(e,z,'',18*w)
            for X in e:t.info(X,z,'',-10*w)
        else:raise ValueError(kind)
    for w,kind,*a in d['zero']:
        need(type(w) is int)
        if kind=='glue':
            j,s,t=a
            need(j==2 and set(s)<=set(u+'CFDH'))
            tr=str.maketrans(u+'CFDH','ABCDEFGHIJ')
            need(set(s.translate(tr))==set(t))
            c.H(s,w);sheets[5].H(t,-w)
        elif kind=='draw':sheets[5].info('N','GHIJKLM','ABCDEF',-w)
        elif kind=='copy':
            j,i=a;need(j in (0,1) and type(i) is int and 2*j<=i<=6)
            weights[j,i]+=w
        elif kind=='base':
            s,=a;need(s in ('A','AB','AC','ABCD'))
            o.H(s,w);x.H(s,-w)
        elif kind=='join':
            c.H(u+'C',w);c.H('CEABG',-2*w);c.H('CEG',w)
        elif kind=='attach':
            j,=a;need(j in (2,3))
            sheets[j].info('IJ','CDEGKL','ABFH',-w)
        elif kind=='path':
            j,s=a;need(j in (0,1) and set(s)<=set(names[:10]))
            sheets[j].H(s,w);sheets[j+2].H(s,-w)
        elif kind=='cross':
            s,=a;need(set(s)<=set(u+'CD'))
            r.H(s,-2*w);c.H(turn(s,1),w);c.H(turn(s,-1),w)
        elif kind=='mix':
            s,=a;r.H(s,-2*w);f.H(s,w);f.H(s.translate(rev),w)
        elif kind=='forward':
            s,=a;need(set(s)<=set(u+'CDF'))
            f.H(s,w);c.H(turn(s,1),-w)
        elif kind=='mark':f.info('IJ','CDEGKL','ABFH',w)
        else:raise ValueError(kind)
    for j,t in enumerate((o,x)):
        t.exchange('A','B','ABCD');t.exchange('C','D','ABCD')
        t.exchange('AEF','BGH',names[:11])
        old='ABCD'
        for i,(a,k,y) in enumerate([('BD','AC','EF'),('AD','BC','GH'),
            ('CD','ABFH','IJ'),('C','ABEGI','K'),('C','BEHJ','L'),('L','CEG','M')]):
            t.operation(old,k,a,y,weights[j,i] if i>=2*j else None)
            old+=y
        t.info('C','D','',weights[j,6])
    for t in [c,r,f]:
        t.exchange('BD','EF','ABCDEF');t.exchange('AD','GH','ABCDGH')
        t.exchange('CD','IJ','ABCDFHIJ')
    for t in [c,r]:t.exchange('AEFK','BGHL')
    c.exchange('AB','LK',u+'C')
    f.exchange('EAD','KGH',u+'CDH')
    f.exchange('EKB','AGL',u+'CF')
    num,scale=d['numerator'],d['scale']
    need(type(num) is type(scale) is int and scale>0)
    stage=d['stage']
    need(stage in (0,1) and scale==meta['den'])
    o.H('ABCD',-num)
    x0,p,r,b0,a0=meta['link']
    need(x0>0 and scale>0 and p>0 and r==0)
    n=meta['n'];k=meta['k']
    need(type(n)==type(k)==int and 0<k<n)
    t=n-k
    if stage==0:
        score(scale+delta)
        f.info('EL','I','',13*t*x0);f.info('L','I','',-18*t*x0)
        f.info('L','I','E',t*(p+a0))
        o.H('A',t*a0);o.H('AB',b0);o.H('AC',t*p)
    else:
        o.H('A',-t*a0);o.H('AB',-b0);o.H('AC',-t*p)
        o.H('ABCD',n*x0);o.info('A','B','',n*x0);score(-9*n*x0)
        f.info('EL','I','',13*k*x0);f.info('L','I','',-18*k*x0)
        f.info('L','I','E',k*(p+a0))
        for key,c0 in projection.items():
            if key!='M':f.H(key,-n*x0*c0)
    return [t.residual() for t in sheets]
class Extended(Sheet):
 def neighbors(self,u):
    yield from super().neighbors(u)
    if 'A' in u:yield frozenset(set(u)^{'M'})
def check(j):
 d,p=projection,extra
 f=Extended(13)
 f.cell('AB','CD');f.cell('AE','CF');f.cell('BG','CH');f.cell('AB','IJ')
 f.exchange('BD','EF','ABCDEFM');f.exchange('AD','GH','ABCDGH')
 f.exchange('CD','IJ','ABCDFHIJM')
 u='EABGKL'
 need(j==4)
 f.exchange('EAD','KGH',u+'CDH')
 f.exchange('EKB','AGL',u+'CF')
 for (v,w,s,g),k in p:
    need(type(k) is int and k>0 and set(g)==set(v+w) and set(v)&set(w)==set(s) and len(v)==len(w)==len(s)+1)
    f.info(''.join(set(v)-set(s)),''.join(set(w)-set(s)),s,k)
 f.info('M','C','',-10);f.H('M',5)
 f.info('K','IM','',-10);f.info('L','IM','',-10);f.info('KL','IM','',18)
 f.info('M','B','',18);f.H('M',-13)
 for a,w in d.items():
    if a!='M':f.H(a,w)
 need(not f.residual());print('PASS local expansion',len(p),'elementary terms')

if __name__=='__main__':
    check(4)
    n=0
    for j in (0,1):
        d=json.loads((root/('stage'+str(j)+'.json')).read_text())
        need(d['stage']==j)
        n+=d['numerator']
        bad=replay(d)
        if any(bad):raise ValueError([x[:4] for x in bad])
        print('PASS stage',j,Counter(t[1] for t in d['positive']),len(d['zero']),'identities')
        if not j:need(any(replay(d,1)))
    need(n==meta['num'])
    target=F(n,meta['den']);old=F(110129091241757235941393826195924299,750233638266245954198479160361844170)
    need(0<target<old)
    print('PASS upper',target,'gain',old-target)
