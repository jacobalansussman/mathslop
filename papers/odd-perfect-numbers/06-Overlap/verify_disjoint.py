"""Arithmetic certificate for Odd-perfect-disjoint-triples.md. Python 3.
No imported sieve code. The last calculation takes its k lower bound as input.
"""
from itertools import combinations_with_replacement as multisets
def check(b):
    if not b: raise ValueError("failed arithmetic certificate")

# Labels are shifted exponents. Entries in each tuple are indexed by valuation minus one.
weight={
 3:{1:(8,8),3:(6,6),5:(8,8),6:(4,4)},
 5:{1:(7,0,7,0),2:(3,2,5,4),3:(9,2,11,4),
    4:(3,2,5,4),5:(7,2,9,4),6:(7,0,7,0)}}
budget={3:{1:8,3:6,5:8,6:4},5:{1:7,2:5,3:11,4:5,5:9,6:7}}
# State 0 means all valuations even, state 1 means some valuation odd.
# These tables lower-bound costs of products of prime powers of the indicated target type.
pot={3:[[0,6,None,8,None,None],[8,12,6,10,8,4]],
     5:[[0,2,None,2,None,None],[5,3,9,3,7,7]]}
n=0
for j in (3,5):
    check(pot[j][0][0]==0)
    for r,row in weight[j].items():
        check(len(row)==j-1)
        costs=[]
        for k in range(j):
            for E in multisets(range(1,j),k):
                if sum(E)<=j-1 and sum(e%2 for e in E)<=1:
                    costs.append(sum(row[e-1] for e in E))
        check(max(costs)==budget[j][r])
        for odd in (0,1):
            for x,c in enumerate(pot[j][odd],1):
                if c is None:continue
                for e,w in enumerate(row,1):
                    y=x*pow(r,e,7)%7
                    dest=pot[j][odd | (e%2)][y-1]
                    check(dest is not None and dest<=c+w)
                    n+=1
    print("target type",j,"budgets",budget[j])
    for r in range(1,7):
        f=sum(r**i for i in range(j))%7
        check(bool(f)==(r in weight[j]))
        if f:
            check(pot[8-j][1][f-1]>=1+budget[j][r])
            print("source residue",r,"output",f,"minimum certified",pot[8-j][1][f-1])
print(n,"potential inequalities passed")
# Quantify the debit per deleted triple.
cost={j:1+max(budget[j].values()) for j in (3,5)}
for j in (3,5):
    l=8-j
    debit=2*(j-1)*cost[l]+(l-1-2)*cost[j]
    print("source type",j,"lost budget plus vertices",debit+3)
    check(debit+3<=75)
# Conditional on the archived truncated sieve count, no recomputation of that theorem here.
K=11619041237745479999998800
T=360_000_000_000
count=(K-12+74)//75
print("disjoint triples",count,"all three above T",count-T)
check(count-T>1549*10**20)
