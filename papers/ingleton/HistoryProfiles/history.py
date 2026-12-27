"""Exact history and sharpness checks. No LP solver is needed."""
from pathlib import Path
from fractions import Fraction as F
import json,runpy
p=Path(__file__).resolve().parent
base=runpy.run_path(str(p.parent/'Ledger'/'budget.py'))
Form,need,total=(base[k] for k in ('Form','need','total'))
def forms(n):
    var=lambda t:Form({t:1})
    ep,theta,a,b=map(var,('ep','theta','a','b'))
    P,L,R,z,m,h,J,d,f,U,V=[[var(c+str(j)) for j in range(n)] for c in 'plrzmhjdfuv']
    rows={'initP':(-1)*P[1],'initL':ep-L[1],'initR':(-1)*R[1]}
    def growth(t,e):return sum((d[j]+f[j] for j in range(t,e+1)),Form())
    for j in range(1,n):
        def put(tag,expr):rows[tag+str(j)]=expr
        for letter in 'plrzmhjdfv'+('u' if j>=2 else ''):
            put('non'+letter,var(letter+str(j)))
        k=n+1-j
        put('R',k*ep-R[j])
        put('D',R[j]-d[j])
        put('H',h[j]-z[j])
        put('M',z[j]-m[j])
        put('P',P[j]-z[j]-(k-1)*h[j])
        put('J',h[j]+m[j]-z[j]-J[j])
        if j<n-1:
            s=j+1
            put('dyn',P[j]-z[j]+(k-1)*ep-P[s]-R[s])
            put('Z',z[s]-z[j]-J[j]+m[j])
            put('L',L[j]-z[j]+ep+m[j]+R[s]-theta-U[s]-V[j]-L[s]+z[s])
        if j>=2:
            put('edge',z[j]+R[j]-ep)
            put('mixed',b+2*(L[j]-z[j])+z[j]+h[j]+ep+m[j]-V[j]-growth(2,j))
    for t in range(3,n):
        E=L[t-2]+ep+m[t-2]-z[t-2]-V[t-2]
        for e in range(t,n):
            cost=b+3*ep+z[e]+h[e]-m[e]
            cost=cost+sum((U[j]+V[j] for j in range(t-1,e+1)),Form())
            for j in range(t,e+1):
                cost=cost+R[j]+E+2*(h[j]+z[j]+growth(t-1,j-1)+d[j])+f[j]-a
            rows['joint'+str((t,e))]=cost
    return rows
def verify():
    cert=json.loads((p/'weights.json').read_text())
    wanted={6:[1700,-34,62,-248],7:[28014,-462,690,-3990],9:[8116320,-101910,120330,-1010730]}
    for n,target in wanted.items():
        c=cert[str(n)];w=c['weight']; rows=forms(n)
        need(c['target']==target and c['n']==n and all(type(t) is int and t>0 for t in w.values()),'positive terms')
        expected=dict(zip(('ep','a','b','theta'),target))
        need(total(rows,w)==expected,'column comparison')
        for k in w:
            changes=w.copy(); changes[k]+=1
            need(total(rows,changes)!=expected,'unit change')
        print('PASS',n,'columns,',len(w),'rows, all unit changes')
    return wanted
def sharpness():
    data=json.loads((p/'witnesses.json').read_text())
    need(set(data)=={'30','1547/48','129/4','90','95'},'breakpoints')
    tests=0
    for n in range(3,26):
        rows=forms(n)
        for k,records in data.items():
            r=F(k); a=min((1700+62*r)/34,(28014+690*r)/462,(270544+4011*r)/3397)
            bits=records[str(n)]
            x=dict(ep=1,a=a,b=r,theta=0)
            if isinstance(bits,dict):
                need(not (set(bits)&set(x)),'unchanged parameters')
                x.update({name:F(v) for name,v in bits.items()})
            else:
                need(len(bits)==n-2,'pivot count')
                x['l1']=1
                for i in range(2,n):
                    x['r'+str(i)]=x['d'+str(i)]=n+1-i
                    x['l'+str(i)]=1+(i-1)*(2*n+2-i)//2
                    x['f'+str(i)]=F(bits[i-2])
            for key,form in rows.items():
                val=sum(w*x.get(j,0) for j,w in form.items())
                need(val>=0,(n,k,key,val))
                tests+=1
    print('PASS all 115 rational witnesses and',tests,'scalar inequalities')
if __name__=='__main__':
    verify();sharpness()
