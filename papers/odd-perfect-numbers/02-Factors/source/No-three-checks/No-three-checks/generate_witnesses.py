"""Find partial divisor lists. The checker accepts no number-theoretic claims on trust."""
from sympy import factorint, isprime, primerange
import json
import check_no_three as ck

def find(p,a):
    key=f'{p},{a}'
    if key in ck.parts:
        return ck.parts[key]
    n=ck.sigma(p,a)
    if a==1:n//=2
    if n.bit_length()>300:
        fs={}
        for r in primerange(3,10000):
            while n%r==0:
                fs[r]=fs.get(r,0)+1
                n//=r
        d=fs
    else:
        try:fs=factorint(n,limit=8000 if n.bit_length()<125 else 1000)
        except ValueError:fs=factorint(n,limit=700)
        d={int(r):int(v) for r,v in fs.items() if r<2**64 and isprime(r) and n%r**v==0}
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
    with open('no_three_data.json','w') as f:
        json.dump({'order':cert,'parts':{k:v for k,v in ck.parts.items() if v}},f,separators=(',',':'),sort_keys=True)
        f.write('\n')
    print('Divisor lists requested',len(ck.parts),'order certificates',len(cert))
