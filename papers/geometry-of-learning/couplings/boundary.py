"""A hard, deliberately dependent 72-feature dictionary. Two-stream access only once."""
from symmetry import *
from sympy import Matrix
from math import prod
def design(D,probes):
    vals={A:sum(c*phi(A,z,t) for z,t,c in probes) for A in set().union(*D)}
    return [prod(vals[A] for A in pair) for pair in D]
def run():
    rng=Random(22871)
    D=orbit([(0,1,2,3),(0,1,2)],2); N=len(D)
    a=[([rng.randint(-6,6) for _ in range(7)],0,1) for _ in range(N-1)]
    X=[design(D,[probe]) for probe in a]
    probe=[([1,-1,0,-3,2,-3,1],-2,2),([2,0,1,-1,0,-1,1],2,4)]
    y=design(D,probe)
    w=Matrix(list(D.values()))
    check(Matrix(X)*w==Matrix.zeros(N-1,1))
    difference=(Matrix([y])*w)[0]
    M=Matrix(X+[y]).to_DM()
    det=M.det()
    check(det!=0)
    truth=[rng.randrange(-8,9) for i in range(N)]
    rhs=[sum(b*v for b,v in zip(row,truth)) for row in X+[y]]
    rec,scale=M.solve_den(Matrix(rhs).to_DM())
    check(rec.to_Matrix()==Matrix(truth)*int(scale))
    return dict(unknowns=N,scalar=71,scalar_rank=71,added_mixtures=1,joint_rank=72,
                separation=int(difference),exact_weights=72,determinant_digits=len(str(abs(det))))
if __name__=='__main__':print(json.dumps(run(),indent=2))
