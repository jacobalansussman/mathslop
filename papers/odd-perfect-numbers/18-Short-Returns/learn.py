"""Exact search over transfer bounds. A loss term (u,v) stands for z^u T^v.
With T=12 z^{-b}, its exponent is u-vb. Log factors tracked separately.
"""
from fractions import Fraction as F
from itertools import combinations

def one_level(rows):
    choices={F(0),F(1)}
    for (u,v),(w,x) in combinations(rows,2):
        if v!=x and 0<=(b:=(u-w)/(v-x))<=1: choices.add(b)
    def margin(b):
        return min(u-v*b for u,v in rows)
    power,b=max((margin(b),b) for b in choices)
    return power,b

def input_rows(r,l):
    # Ordinary linear loss, small composite length, large order,
    # the product of the count multiplier and the pair estimate.
    return [(F(1),F(0)),(F(1),F(1)),(F(0),F(-1)),(F(1,2),F(r)+F(1+l,2))]

def recover(points):
    # Look for a sparse integer relation in inverse power and features.
    from itertools import product
    fits=[]
    for a,b,c in product(range(7),repeat=3):
        if all(F(1,power)==a+b*r+c*l for r,l,power in points):
            fits.append((a,b,c))
    if len(fits)!=1: raise ArithmeticError("no unique transfer law")
    return fits[0]

def run():
    train=[]
    for r,l in [(0,1),(1,0),(1,1),(2,1)]:
        score,cut=one_level(input_rows(r,l))
        train.append((r,l,score))
    fit=recover(train)
    tests=0
    for r in range(7):
        for i in range(5):
            l=F(i,4)
            if any(r==a and l==b for a,b,_ in train): continue
            score,cut=one_level(input_rows(r,l))
            assert score==1/(fit[0]+fit[1]*r+fit[2]*l)
            assert score==cut
            tests+=1
    # Recursive use on the two actual estimates, in addition to the
    # conservative 1/8 in the paper. The last tracks logarithms separately.
    by_depth=[]
    for name,rate in [('coarse',F(1,8)),('residues',one_level(input_rows(1,0))[0]),
                      ('common order',one_level(input_rows(0,0))[0])]:
        curve=[F(1,2)]
        for depth in range(1,7):
            curve.append(curve[-1]*rate)
        by_depth.append((name,list(map(str,curve))))
    return dict(training=[(a,b,str(c)) for a,b,c in train],coefficients=fit,
                held=tests,depth=by_depth)
