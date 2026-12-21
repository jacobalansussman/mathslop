"""Find partial divisor lists. The checker accepts no number-theoretic claims on trust."""
from sympy import factorint, isprime, primerange
import json
import check_with_three as ck

def find(p,a):
    key=f'{p},{a}'
    if key in ck.parts:
        return ck.parts[key]
    n=ck.sigma(p,a)
    if a==1:n//=2
    presets={(3348577,4):{86524531:1},
             (3737657091169,4):{n:1},(3737657091169,2):{181:1,26042690887:1,987900542491:1}}
    if (p,a) in presets:d=presets[p,a]
    else:
        try:fs=factorint(n,limit=6000 if n.bit_length()<110 else 500)
        except ValueError:fs=factorint(n,limit=300)
        d={int(r):int(v) for r,v in fs.items() if r>3 and r<2**64 and isprime(r) and n%r**v==0}
    ck.parts[key]=d
    return d

def prove(p):
    if p==2 or p in cert:return
    fs=factorint(p-1)
    for r in fs:prove(int(r))
    a=2
    while pow(a,p-1,p)!=1 or any(pow(a,(p-1)//r,p)==1 for r in fs):a+=1
    cert[p]=[a,{int(k):int(v) for k,v in fs.items()}]

if __name__=='__main__':
    ck.parts={}
    ck.partial=find
    ck.run()
    cert={}
    for d in ck.parts.values():
        for p in d:prove(p)
    with open('with_three_data.json','w') as f:
        json.dump({'order':cert,'parts':{k:v for k,v in ck.parts.items() if v}},f,separators=(',',':'),sort_keys=True)
        f.write('\n')
    print('Divisor lists requested',len(ck.parts),'order certificates',len(cert))
