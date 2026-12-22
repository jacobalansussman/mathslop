"""Exact matrix checks for the switching family. Uses no eigensolver."""
from fractions import Fraction as F
from itertools import combinations,product
import json

def require(ok):
    if not ok:raise ArithmeticError('failed')
def mat(n,f):return [[F(f(i,j)) for j in range(n)] for i in range(n)]
def diag(v):return mat(len(v),lambda i,j:v[i] if i==j else 0)
def form(A,x):return sum(a*s*t for row,s in zip(A,x) for a,t in zip(row,x))
def psd(A,strict=False):
    while A:
        a=A[0][0]
        if a<0 or (strict and not a):return False
        if a==0:
            if any(A[0]):return False
            A=[r[1:] for r in A[1:]]
        else:
            A=[[v-r[0]*u/a for v,u in zip(r[1:],A[0][1:])] for r in A[1:]]
    return True

def verify(m):
    n=m+2
    e=F(1,100)
    c=F(1,2*m-1)
    D=diag([1,4]+[1]*m)
    def make(k):
        B=diag([F(3,4),3]+[F(1,2)]*m)
        B[0][1]=B[1][0]=F(2,5)
        for i in range(m):
            B[0][i+2]=B[i+2][0]=-e*(int(i==k)+8*c)/3
            B[1][i+2]=B[i+2][1]=e*(4*int(i==k)+8*c)/3
        return B
    matrices=[make(k) for k in range(m)]
    def loss(P,M):
        return mat(n,lambda i,j:int(i==j)-sum(P[i][h]*M[h][j]+M[i][h]*P[h][j]
                                                for h in range(n)))
    for M in matrices:require(psd(M,True))
    # One representative omitted index suffices by permutation.
    for omit,t in [(0,c),(None,F(1,2*m))]:
        P=diag([F(1,2),F(1,8)]+[0]*m)
        for i,j in product(range(m),repeat=2):
            P[i+2][j+2]=t-2*int(i==j==omit)
        require(psd(loss(P,D)))
        if omit is None:c=t
        for i in range(m):
            if i!=omit:require(psd(loss(P,make(i))))
    P0=diag([F(1,2),F(1,8)]+[F(1,2)]*m)
    M=mat(n,lambda i,j:sum(B[i][j] for B in matrices)/m)
    L=loss(P0,M)
    y=[1,1]+[0]*m
    require(form(L,y)==0)
    coeff=-sum((M[i][0]+M[i][1])*(L[i][0]+L[i][1]) for i in range(n))
    require(coeff==-e**2/F(2*m*(2*m-1)))
    return dict(m=m,quadratic_coefficient=str(coeff))

def graphs(m):
    # A forbidden k-set has adjacency top eigenvalue < theta by the proof.
    # Verify the margin by rational PSD on every k-subset instead of eigenvalues.
    E=list(combinations(range(m),2))
    tests=0
    for mask in range(1<<len(E)):
        adj={edge for i,edge in enumerate(E) if mask>>i&1}
        for k in range(2,m+1):
            theta=k-1-F(1,k)
            for S in combinations(range(m),k):
                tests+=1
                if all(e in adj for e in combinations(S,2)):
                    require((k-1-theta)/(4*m*k)==F(1,4*m*k*k))
                else:
                    require(psd(mat(k,lambda i,j:theta-F(1,3*k) if i==j
                                    else -int(tuple(sorted((S[i],S[j]))) in adj))))
    return dict(vertices=m,graphs=1<<len(E),subsets=tests)

if __name__=='__main__':
    print(json.dumps(dict(matrices=[verify(m) for m in [2,3,4,6,9]],
                          clique=[graphs(m) for m in range(2,6)]),indent=2))
