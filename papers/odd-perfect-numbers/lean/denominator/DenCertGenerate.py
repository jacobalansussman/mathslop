from DenCertReference import *
from pathlib import Path
P=[p for p in range(3,1001,2) if prime(p)]
W=dict(zip(P,NUMERATORS))
lines=['import DenCertEngine','set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace DenCert','def rows : List Row := [']
for p in P:
    A,factors=local_table(p,P)
    E=O=Fraction(1)
    orders=[]
    for q in P:
        if q==p: continue
        d,x=1,p%q
        while x!=1: d,x=d+1,x*p%q
        c=0 if d==1 else valuation(p**d-1,q)
        orders.append((q,W[q],d,c))
    for a in range(1,A):
        if a%2 and not(p%4==a%4==1): continue
        F=factors[a+1]
        if prod(F)**3<=p*2**a: continue
        t=Fraction(p**(a-1)*1000**a*prod(W[q] for q in F),W[p]**a*1000**len(F))
        if a%2: O=max(O,t)
        else:E=max(E,t)
    def rat(x): return f'({x.numerator} / {x.denominator} : Rat)'
    os='['+','.join(f'⟨{q},{w},{d},{c}⟩' for q,w,d,c in orders)+']'
    lines.append(f'⟨{p},{W[p]},{A},{rat(E)},{rat(O)},{os}⟩,')
lines[-1]=lines[-1].rstrip(',')
lines+= [']','end DenCert']
Path('DenCertData.lean').write_text('\n'.join(lines)+'\n')
print('Generated 167 rows.')

