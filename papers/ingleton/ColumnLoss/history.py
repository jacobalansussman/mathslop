"""Verify all coefficients of the nine-column history with integer arithmetic."""
import json,runpy
from pathlib import Path
p=Path(__file__).resolve().parent
base=runpy.run_path(str(p.parent/'Ledger'/'budget.py'))
Form,need,total=(base[k] for k in ('Form','need','total'))
def forms():
    var=lambda t: Form({t:1})
    eps,theta,a,b=map(var,('ep','theta','a','b'))
    P,L,R,z,m,h,J,d,f,U,V=[[var(c+str(j)) for j in range(9)] for c in 'plrzmhjdfuv']
    rows={'initP':(-1)*P[1],'initL':eps-L[1]}
    def growth(t,e):return sum((d[j]+f[j] for j in range(t,e+1)),Form())
    for j in range(1,9):
        def put(tag,expr):rows[tag+str(j)]=expr
        for letter in 'plrzmhjdfv'+('u' if j>=2 else ''):
            put('non'+letter,var(letter+str(j)))
        k=10-j
        put('R',k*eps-R[j])
        put('D',R[j]-d[j])
        put('H',h[j]-z[j])
        put('M',z[j]-m[j])
        put('P',P[j]-z[j]-(k-1)*h[j])
        if j<8:
            s=j+1
            tax=theta+U[s]+V[j]
            put('dyn',P[j]-z[j]+(k-1)*eps-P[s]-R[s])
            put('L',L[j]-z[j]+eps+m[j]+R[s]-tax-L[s]+z[s])
        if j>=2:
            put('mixed',b+2*(L[j]-z[j])+z[j]+h[j]+eps+m[j]-V[j]-growth(2,j))
    for t in range(3,9):
        e=min(t+1,8)
        E=L[t-2]+eps+m[t-2]-z[t-2]-V[t-2]
        cost=b+3*eps+z[e]+h[e]-m[e]
        cost=cost+sum((U[j]+V[j] for j in range(t-1,e+1)),Form())
        for j in range(t,e+1):
            cost=cost+R[j]+E+2*(h[j]+z[j]+growth(t-1,j-1)+d[j])+f[j]-a
        rows['joint'+str((t,e))]=cost
    return rows
def verify():
    cert=json.loads((p/'weights.json').read_text())
    w=cert['weight']
    rows=forms()
    need(len(w)==71 and all(type(t) is int and t>0 for t in w.values()),'positive terms')
    expected={'ep':30*270544,'a':-30*3397,'b':30*4011,'theta':-30*33691}
    need(total(rows,w)==expected,'column comparison')
    need(list(expected.values())==cert['target'],'header')
    for k in w:
        trial=w.copy(); trial[k]+=1
        need(total(rows,trial)!=expected,'unit change undetected')
    print('PASS 71 history rows, all unit changes and the exact comparison')
if __name__=='__main__':verify()
