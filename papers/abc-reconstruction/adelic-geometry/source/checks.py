"""Reproduce the finite tests in One height across all primes. Python 3.10+, SymPy 1.14."""
import json
from itertools import product, combinations
from fractions import Fraction as F
from math import comb, gcd, prod
from sympy import Matrix, ZZ, diag, eye, zeros, kronecker_product
from sympy.matrices.normalforms import smith_normal_decomp


def chart_tests():
    """The relation finder sees only one finite residue of the Pluecker vector."""
    count = nontrivial = 0
    pairs = list(combinations(range(4),2))
    for a,b,c,d in product(range(-2,3), repeat=4):
        P = (1,b,d,-a,-c,a*d-b*c)
        height_sq = sum(v*v for v in P)
        L = 1
        while L*L <= 2*height_sq:
            L *= 2
        N = L*L
        z = [v % N for v in P]
        i = max(j for j,v in enumerate(z) if v%2)
        nontrivial += i != 0
        for j in range(6):
            if len(set(pairs[i]) & set(pairs[j])) != 1:
                continue
            seen = {}
            for u,v in product(range(L+1),repeat=2):
                h = (u*z[i]+v*z[j])%N
                if h in seen:
                    r,s = seen[h]
                    alpha,beta = u-r,v-s
                    break
                seen[h] = (u,v)
            else:
                raise AssertionError('no collision')
            assert beta and (alpha*z[i]+beta*z[j])%N == 0
            assert height_sq*(alpha**2+beta**2) < N*N
            assert F(-alpha,beta) == F(P[j],P[i])
            count += 1
    # Distinct primitive lines coincide at the equality boundary.
    assert gcd(2,3)==1 and (2*2+3*3)%13==0
    return dict(planes=5**4,noninitial_charts=nontrivial,recovered_ratios=count,
                uniqueness_boundary_modulus=13)


def smith_bridge():
    """e_k of the local values equals the compound Smith polynomial at z=1/p."""
    trials = terms = 0
    for vals in product(range(3), repeat=4):
        for k in range(1,5):
            sums = [sum(t) for t in combinations(vals,k)]
            assert 4*sum(sums)==len(sums)*k*sum(vals)
            for p in (2,3,5):
                E = [F(1)]+[F(0)]*k
                for a in vals:
                    for j in reversed(range(1,k+1)):
                        E[j] += E[j-1]*F(1,p**a)
                assert E[k] == sum(F(1,p**s) for s in sums)
                trials += 1
        for m in range(1,4):
            defect = sum(min(m,v) for v in vals)
            assert defect == sum(sum(v>=j for v in vals) for j in range(1,m+1))
            terms += 1
    return dict(compound_evaluations=trials,truncated_defects=terms)


def sat(A):
    if not A.cols:
        return A,1
    D,S,T = smith_normal_decomp(A,domain=ZZ)
    assert D==S*A*T
    factors = [abs(int(x)) for x in D.diagonal() if x]
    return S.inv()[:,:len(factors)],prod(factors)


def run_path(U,V):
    """Compute the exact index at every step, always resaturating between steps."""
    A = diag(*U)
    index,incr = 1,[]
    for j in range(V.cols):
        new,g = sat(A.row_join(kronecker_product(V[:,j],eye(2))))
        incr.append(new.cols-A.cols)
        index *= g
        A = new
    return index,incr,A.cols==4


def max_budget(U,V,incr):
    """Max of exp(2 * row budget) over HALF-INTEGER feasible allocations only."""
    D = V.cols
    best = F(0)
    for f in product(*(range(c+1) for c in incr)):
        rows = [f,tuple(c-a for c,a in zip(incr,f))]
        if any(sum(row)+u.cols!=2 for row,u in zip(rows,U)):
            continue
        score = F(1)
        for i,row in enumerate(rows):
            for a,c in zip([1]+[abs(int(v)) for v in V[i,:]], [U[i].cols]+list(row)):
                if c:
                    score *= F(2*a,c)**c
        best = max(score,best)
    return best


def paths():
    types = [zeros(2,0),eye(2), Matrix([1,0]),Matrix([0,1]), Matrix([1,1])]
    full = nonunit = count = 0
    for U in product(types,repeat=2):
        for data in product((-1,0,1),repeat=4):
            V=Matrix(2,2,data)
            index,incr,done=run_path(U,V)
            count += 1
            if done:
                full += 1
                nonunit += index>1
                assert index<=max_budget(U,V,incr)
    bad = [Matrix([1,0]),Matrix([1,25])]
    V=Matrix([1,1])
    cost,inc,done=run_path(bad,V)
    assert done and cost==25 and max_budget(bad,V,inc)==16
    return dict(paths=count,full_paths=full,nonunit_paths=nonunit,
                counterexample_index=cost,counterexample_budget_exp_times_dimension=16)


def haar_fibres():
    out={}
    for p in (2,3,5):
        full = miss1 = miss2 = 0
        for a,b,c,d,e,f in product(range(p),repeat=6):
            if not any(t%p for t in (a*d-b*c,a*f-b*e,c*f-d*e)):
                continue
            full += 1
            miss1 += a==b==0
            miss2 += (a*d-b*c)%p==0
        assert full==(p**3-1)*(p**3-p)
        assert F(miss1,full)==F(1,p*p+p+1)
        assert F(miss2,full)==F(p+1,p*p+p+1)
        out[p]=dict(frames=full,one_row_fail=miss1,two_row_fail=miss2)
    return out


def majority():
    # Compare (log(4/3)/4) * n*C(n-1,(n-1)/2)/2^n with log(2)/2.
    # 0.41503 < log_2(4/3) < 0.41504, certified with integers.
    assert 2**41503 * 3**100000 < 4**100000 < 2**41504 * 3**100000
    for n in range(1,330,2):
        m=n*comb(n-1,(n-1)//2)
        if n<147:
            assert 41504*m < 2*100000*2**n
        else:
            assert 41503*m > 2*100000*2**n
        if n<329:
            assert 41504*m < 3*100000*2**n
        else:
            assert 41503*m > 3*100000*2**n
        assert m==sum((2*j-n)*comb(n,j) for j in range((n+1)//2,n+1))
    # A direct Gram determinant calculation for mixed words in the three lines.
    base = [Matrix([[1,0],[0,1]]), Matrix([[0,1],[1,0]]), Matrix([[1,0],[1,1]])]
    G=Matrix([[2,-1],[-1,2]])
    for A in (Matrix([[0,-1],[1,-1]]), Matrix([[0,1],[1,0]])):
        assert abs(A.det())==1 and A.T*G*A==G
    for word in product(base,repeat=3):
        W=kronecker_product(*word)[:,[0,1,2,4]]
        assert (W.T*kronecker_product(G,G,G)*W).det()==2**6*3**3
    return dict(first_odd_length_over_half_entropy=147,gram_examples=27,
                first_odd_length_over_stronger_budget=329,binomial_checks=165)


if __name__=='__main__':
    result = dict(charts=chart_tests(), smith=smith_bridge(), rows=paths(),
                  random_frames=haar_fibres(),majority=majority())
    print(json.dumps(result,indent=2,sort_keys=True))
