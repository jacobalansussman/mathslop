"""Independent odd-square stress tests. Ranking uses floats, the pass test uses integers."""
from math import gcd, log
from array import array
from heapq import nsmallest

def roots(limit):
    least = array("I", [0]) * (limit+1)
    for i in range(3, int(limit**0.5)+1, 2):
        if not least[i]:
            for j in range(i*i, limit+1, 2*i):
                if not least[j]:
                    least[j] = i
    for n in range(3, limit+1, 2):
        y = n*n
        x = n
        sigma = 1
        while x > 1:
            p = least[x] or x
            g = p
            while x % p == 0:
                g *= p*p
                x //= p
            sigma *= (g-1)//(p-1)
        if n < 99:
            assert sigma == sum(i for i in range(1,y+1) if y%i==0)
        yield n, sigma

def score(n,sigma):
    y = n*n
    if sigma >= 2*y:
        return
    g = gcd(y,sigma)
    A,D = sigma//g, y//g
    if gcd(A,n)>1:
        return
    # If floor(log2 D) * log D >= log Y, then J^2 >= log(2)*log Y.
    # Else use log(A/D) < (A-D)/D, log 2 > 2/3,
    # floor(log2 D)^2 * log(2) > (A-D) ceil(log2 Y)/D.
    d = D.bit_length()-1
    if d*d < y.bit_length() and D**d < y:
        if 2*d*d*D <= 3*(A-D)*y.bit_length():
            raise ValueError(("needs closer check",n,A,D))
    return log(D)*log(A)/(log(A/D)*log(y)), n,A,D

def run():
    count = 0
    best = (float("inf"),)
    for n,sigma in roots(2_000_001):
        item=score(n,sigma)
        if item:
            count+=1
            best=min(item,best)
    print("Exhaustive odd roots through 2000001, admissible, lowest observed R and (root, A, D)",
          count, round(best[0],6), best[1:])
if __name__=="__main__":
    run()

def expand():
    """Keep promising admissible factorizations and insert new primes that cancel in either direction."""
    pool = [n for n,_ in roots(601) if all(n%j for j in range(3,int(n**0.5)+1,2))]
    rows = {(p,e):(p**e,(p**(2*e+1)-1)//(p-1)) for p in pool for e in range(1,6)}
    seeds = [(n, sig,()) for n,sig in roots(10001) if score(n,sig)]
    active = [(1,1,())]
    for n,sig,unused in nsmallest(120,seeds,key=lambda row:score(*row[:2])):
        supp=tuple(p for p in pool if n%p==0)
        active.append((n,sig,supp))
    visited=set()
    for step in range(12):
        layer=[]
        for n,sig,supp in active:
            for p in pool:
                if p in supp or (n!=1 and sig%p and all(gcd(rows[p,e][1],n)==1 for e in range(1,6))):
                    continue
                for e in range(1,6):
                    x,b=rows[p,e]
                    if n*x in visited:continue
                    visited.add(n*x)
                    metric=score(n*x,sig*b)
                    if metric:
                        layer.append((metric,sig*b,supp+(p,)))
        if not layer:break
        top=nsmallest(72,layer)
        active=[(met[1],sig,supp) for met,sig,supp in top]
        met=top[0][0]
        print(step+1,len(visited),len(layer),round(met[0],6),met[1:])
