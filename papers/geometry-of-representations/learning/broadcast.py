"""Check the finite example behind the two asymptotic broadcast laws."""
from fractions import Fraction
from itertools import combinations,product
import json

def require(x):
    if not x:raise ArithmeticError('check failed')
n=23
D={0,4,5,6,7,9,10,18,20}
A={0,20,18}
B={0,14,13}
G={(x,y) for x,y in product(range(n),repeat=2) if (x-y)%n in D}
left=[{v for u,v in G if u==i} for i in range(n)]
right=[{u for u,v in G if v==i} for i in range(n)]

def intersections(rows,k):
    return max(len(set.intersection(*parts)) for parts in combinations(rows,k))
def main():
    sizes=[]
    for rows in [left,right]:
        require(all(len(row)==9 for row in rows))
        sizes.append([intersections(rows,k) for k in [2,3]])
    require(sizes==[[4,3],[4,3]])
    # Up to exchange, any box has a smaller side of 1, 2, or >= 3.
    # For a smaller side of >= 3, the other side is at most 3.
    cover=[((a+i)%n,(b+i)%n) for a,b,i in product(A,B,range(n))]
    require(len(cover)==len(G)==207 and set(cover)==G)
    hits=sorted(x for x in range(n) if len(left[x]&B)==2)
    require(9 in hits)
    star=max(Fraction(len(a&b),9) for a,b in combinations(left,2))
    tied=Fraction(len(left[9]&B),3)
    require(tied==Fraction(2,3)>star==Fraction(4,9))
    require(star==tied*tied)
    # Under side-preserving relabelings the following invariant is fixed.
    def signature(y):
        return sorted(len(left[0]&row) for row in left[1:] if y in row)
    require(0 in left[0] and 14 in left[0] and signature(0)!=signature(14))
    print(json.dumps(dict(tuples=len(G),max_intersections=sizes,
        partition_boxes=n,outsiders=hits,star=str(star),mixed=str(tied),
        signatures=[signature(0),signature(14)]),indent=2))
if __name__=='__main__':main()
