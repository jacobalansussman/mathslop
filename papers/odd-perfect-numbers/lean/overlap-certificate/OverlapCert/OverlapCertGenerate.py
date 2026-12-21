from OverlapCertReference import *
from pathlib import Path
expected={100:(3809963119,2624697),450:(214638251297560,46),1000:(1765895128194,32067875),1600:(1037967656820381,92)}
def rat(x): return f'({x.numerator} / {x.denominator} : Rat)'
for L,B,h,nums,extras in WITNESSES:
    P=[p for p in range(3,L+1,2) if prime(p)]
    W=dict(zip(P,(Fraction(z,10**6) for z in nums)))
    NW=dict(zip(P,nums))
    Z={q:Fraction(1) for q in P}
    Zr={k:Fraction(v,10**6) for k,v in extras.items()}
    for (q,r),v in Zr.items(): Z[q]*=v
    C,threshold=expected[L]
    lines=['import OverlapCertEngine','set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace OverlapCert',f'def cert{L} : Cert := ⟨{L},{B},{h},{C},{threshold},[']
    for p in P:
        A,F=table(p,P,B)
        E=O=Fraction(1)
        orders=[]
        for q in P:
            if q==p:continue
            d,x=1,p%q
            while x!=1:d,x=d+1,x*p%q
            c=0 if d==1 else vp(p**d-1,q)
            orders.append(f'⟨{q},{NW[q]},{rat(Z[q])},{rat(Zr.get((q,p),Fraction(1)))},{d},{c}⟩')
        for a in range(1,A):
            if a%2 and not(p%4==a%4==1):continue
            fac=F[a+1];t=prod(q**v for q,v in fac)
            if p**(B-2)*t**B<=4**a:continue
            f=Fraction(p**(2*(a-1)),1)/W[p]**a
            if a%2:f*=Z[p]
            for q,v in fac:
                f*=W[q]**v
                if v%2:f*=Z[q]/Zr.get((q,p),Fraction(1))**2
            f*=Fraction(p**a*(p-1),p**(a+1)-1)**h
            if a%2:O=max(O,f)
            else:E=max(E,f)
        lines.append(f'⟨{p},{NW[p]},{rat(Z[p])},{A},{rat(E)},{rat(O)},['+','.join(orders)+']⟩,')
    lines[-1]=lines[-1].rstrip(',')
    lines+= [']⟩',f'theorem coverage{L} : coverageCheck cert{L} = true := by native_decide',f'theorem finite{L} : cert{L}.rows.all (rowCheck cert{L}.B cert{L}.h) = true := by native_decide',f'theorem bound{L} : boundCheck cert{L} = true := by native_decide',f'#print axioms coverage{L}',f'#print axioms finite{L}',f'#print axioms bound{L}','end OverlapCert']
    Path(f'OverlapCert{L}.lean').write_text('\n'.join(lines)+'\n')
    print('Generated',L,flush=True)
