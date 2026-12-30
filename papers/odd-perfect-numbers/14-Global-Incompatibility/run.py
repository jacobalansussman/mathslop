"""Recompute from source. Without --write compare with all tracked JSON files."""
import json,sys,subprocess
from pathlib import Path
from itertools import combinations
from math import isqrt
import language,invent,frontier,transfer,blocks

root=Path(__file__).resolve().parent

def require(x):
    if not x:raise ArithmeticError("record check failed")

def squares():
    # Direct independent checks of the root-size lemma for actual primes.
    # Every tested pair is evaluated, including pairs outside cycles.
    ps=[i for i in range(3,1500,2) if language.prime(i)]
    pairs=0
    for y in ps:
        group=[q for q in ps if (q*q+q+1)%y==0]
        for x,z in combinations(group,2):
            require(z*z>y and x*x*z>y*y)
            if x%3==z%3==y%3==1:require(x*x>y and z>y)
            pairs+=1
    # Integer grid at the first split. Independent branches need not be
    # disjoint. Find the sharp bound in the relaxed two-coordinate test.
    grid={}
    for n in range(2,16):
        D=2**(n-1)
        top=max(a+min(D,(2*D-a-1)//2) for a in range(D+1))
        require(top==3*D//2-1)
        grid[n]=[top,2*D]
    count=0
    for nodes in language.GRAPHS:
        edges=language.graph(nodes)
        M=[[a+b for a,b in zip(u,v)] for u,v in zip(edges["U"],edges["D"])]
        for i in range(len(nodes)):
            row=[int(i==j) for j in range(len(nodes))]
            for n in range(1,65):
                row=language.step(row,M)
                if n>=2:
                    require(row[i]<=3*2**(n-2)-1)
                    count+=1
    return dict(actual_pairs=pairs,grid=grid,diagonal_checks=count)

def summary(results):
    rows=results["records"]
    for row in rows:
        for name in ["cold","reuse"]:
            t=row[name]
            require(len(language.independent(t["minor"]))==len(t["minor"]))
    for name in ("cold","reuse"):
        print(name,"challenge count queries",sum(r[name]["queries"] for r in rows[5:]),
              "equivalence calls",sum(len(r[name]["trace"]) for r in rows[5:]))
    print("dimensions",[len(r["cold"]["minor"]) for r in rows])
    print("direct words",sum(r["checks"] for r in rows))

def run():
    if sys.argv[1:] not in ([],["--write"]):raise ValueError("only option is --write")
    for name,method in [("language",language.experiment),("invent",invent.run),
                        ("transfer",transfer.run),("frontier",frontier.run),("blocks",blocks.run),("squares",squares)]:
        obj=method()
        if name=="language":summary(obj)
        else:print(name,{k:v for k,v in obj.items() if k not in ("search","tests")})
        f=root/"data"/(name+".json")
        content=json.dumps(obj,sort_keys=True,default=str,indent=1)+"\n"
        if "--write" in sys.argv:f.write_text(content,encoding="utf-8")
        else:require(f.read_text(encoding="utf-8")==content)
    for folder in ["layers","residual","circuits"]:
        subprocess.run([sys.executable,"-B","check.py"],check=True,cwd=root/folder)
    print("All checks passed", "and records written" if "--write" in sys.argv else "and records match")

if __name__=="__main__":run()
