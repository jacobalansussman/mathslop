"""Recompute the adaptation, audit its certificates without using the factorizer,
check the signed block lemma and run a concrete incomplete balance example."""
from fractions import Fraction
from itertools import product, combinations
from math import gcd, isqrt, prod
from pathlib import Path
import json
import sys
import subprocess
import learn

root = Path(__file__).resolve().parent

def demand(ok):
    if not ok:
        raise ValueError("failed exact check")

def prime(p):
    return p >= 2 and all(p%d for d in range(2,isqrt(p)+1))

def geom(p,n):
    return sum(p**i for i in range(n))

def part(s,base):
    a = 1
    while (g:=gcd(s,base)) > 1:
        s //= g
        a *= g
    return a

def verify(batch):
    # No factoring or re-use of the optimizer's mask test. Entire support is
    # grouped by gcd. Pairwise coprime products suffice even for composite masks.
    primes = {p for p in range(batch["start"],batch["stop"]+1) if prime(p)}
    masks = {int(p):prod(qs) for p,qs in batch["masks"].items()}
    demand(len(primes)==batch["count"] and set(masks)<=primes)
    demand(len(masks)==batch["rank_lower"])
    whole = prod(batch["removed"])
    demand(whole>0)
    for a in masks.values():
        demand(a>1 and gcd(a,whole)==1)
        whole *= a
    for p,a in masks.items():
        for n in batch["labels"]:
            g = geom(p,n)
            same = part(g,a)
            other = part(g,whole // (a*prod(batch["removed"])))
            demand(same**8 > g * other**8)
    return len(masks)*len(batch["labels"])

def example():
    # Choose mutually disjoint prime blocks for both label choices.
    labels = (3,5)
    used, blocks = set(), []
    for p in learn.primes(4000):
        if p<101:
            continue
        opts = learn.options(p,labels)
        group = learn.columns(opts) | {p}
        if min(group)<101 or group & used:
            continue
        used.update(group)
        n = labels[len(blocks)%2]
        blocks.append([p,n])
    exps = {}
    for p,n in blocks:
        exps[p]=n-1
        row = learn.options(p,(n,))[0]
        for q,a in row.items():
            exponent = 0
            while a>1:
                a //= q
                exponent += 1
            exps[q] = exponent + exponent%2
    e = next(q for q in range(101,20001,4) if prime(q) and q not in used)
    exps[e]=1
    a = prod(geom(p,t+1) for p,t in exps.items())
    b = prod(p**t for p,t in exps.items())
    demand(a<2*b)
    for q in learn.primes(200000):
        if q<101 or q in used or q==e:
            continue
        if a*geom(q,3)>=2*b*q*q:
            break
        exps[q]=2
        a*=geom(q,3)
        b*=q*q
    else:
        raise ValueError("increase prime range")
    return {"blocks":blocks,"euler":e,"next":q,"exponents":dict(sorted(exps.items())),
            "ratio_floor_times_1e12":(10**12*a)//b,
            "bit_size":b.bit_length()}

def audit_example(x):
    exps={int(p):t for p,t in x["exponents"].items()}
    e=x["euler"]
    demand(min(exps)>=101 and e%4==1 and exps[e]==1)
    demand(all(prime(p) and t>0 and (p==e or t%2==0) for p,t in exps.items()))
    n = prod(p**a for p,a in exps.items())
    s = prod(geom(p,a+1) for p,a in exps.items())
    q=x["next"]
    demand(prime(q) and q not in exps)
    demand(s<2*n and s*geom(q,3)>=2*n*q*q and s%4==2)
    demand((s*10**12)//n==x["ratio_floor_times_1e12"] and n.bit_length()==x["bit_size"])
    # Check disjointness for both choices and payment for the chosen one.
    seen, out = e, 1
    for p,l in x["blocks"]:
        demand(exps[p]==l-1 and l in (3,5))
        block=p*geom(p,3)*geom(p,5)
        demand(gcd(block,seen)==1)
        seen*=block
        out*=geom(p,l)
    demand(n%out==0 and gcd(n,s)%out==0)
    return len(x["blocks"]),len(exps)

def signed():
    # Test the varying discarded factors and the correction signs in Cost.
    count=0
    for p,n,u,w in product((3,5,7,13,23),(3,5,7,9,15),range(1,25),range(1,25)):
        if gcd(u,w)>1:
            continue
        g=geom(p,n)
        v=Fraction(g*w,u)
        d=v.numerator
        demand(d%w==0 and d//w==g//gcd(g,u) and pow(p,n,d//w)==1%(d//w))
        main=Fraction(p**n*w,(p-1)*u)
        demand(v/main==Fraction(p**n-1,p**n))
        count+=1
    # Every lost product with multiplicities can be split across blocks.
    blocks=(3*5*7,3**2*11,5*13,7*13*17)
    for powers in product(range(4),range(3),range(3),range(2),range(3),range(2)):
        w=prod(q**i for q,i in zip((3,5,7,11,13,17),powers))
        t=w
        keep=[]
        for d in blocks:
            f=gcd(d,t)
            t//=f
            keep.append(d//f)
        demand(t==1 and prod(keep)*w==prod(blocks))
        demand(min((d//k)**len(blocks) for d,k in zip(blocks,keep))<=w)
        count+=1
    # Auerbach check on all small two-dimensional integer bases. The convex
    # polygon of the l1 ball has vertices on the coordinate hyperplanes.
    tests=0
    for a,b in combinations(product(range(-1,2),repeat=4),2):
        vecs=[tuple(v*i-u*j for i,j in zip(a,b)) for u,v in zip(a,b)]
        vecs=[v for v in vecs if any(v)]
        if not vecs:
            continue
        scores=[max(Fraction(abs(v[j]),sum(map(abs,v))) for v in vecs) for j in range(4)]
        demand(sum(scores)<=2)
        tests+=1
    return count,tests

def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    data={"search":learn.experiment(),"partial":example()}
    raw=json.dumps(data,sort_keys=True,indent=2)+"\n"
    target=root/"results.json"
    if sys.argv[1:]==["--write"]:
        target.write_text(raw)
    demand(target.read_text()==raw)
    d=json.loads(target.read_text())
    print("Training winner",d["search"]["policy"])
    for batch in d["search"]["batches"]:
        checks=verify(batch)
        print("Inputs, raw packing, smallest first, trained, checked inequalities",
              batch["count"],batch["initial"],batch["simple"],batch["rank_lower"],checks)
    print("Partial example, fully supplied rows and total components",*audit_example(d["partial"]))
    print("Abundancy times 10^12 rounded down",d["partial"]["ratio_floor_times_1e12"])
    print("Signed and block tests, two-plane checks",*signed())
    print(subprocess.check_output([sys.executable,"-B","cycles.py"],cwd=root,text=True).strip())
    for i in ("tree","tail","ceiling","bounded"):
        print(i)
        print(subprocess.check_output([sys.executable,"-B","check.py"],cwd=root/i,text=True).strip())
    print("PASS. The finite checks do not certify the analytic proofs.")

if __name__=="__main__":
    main()

