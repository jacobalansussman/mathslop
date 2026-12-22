"""No atom has a linear effect. Test every candidate pair, diagonals included."""
from recover import *
def run():
    n,k=6,4
    A=list(combinations(range(n),k))
    rng=Random(81236)
    keys=cols(len(A),2)
    truth={(i,):0 for i in range(len(A))}
    truth.update({T:0 for T in keys})
    for T in rng.sample([t for t in keys if t[0]!=t[1]],5):
        truth[T]=rng.choice([-1,1])*rng.randint(1,6)
    scalar,extra,calls=hidden(A,truth)
    coefs,attempts=solve(n,k,2,A,{(i,):0 for i in range(len(A))},scalar,extra,1,rng)
    check(coefs==truth)
    return dict(candidates=len(A),pairs=len(keys),scalar=calls[0],extra=calls[1],design_attempts=attempts,
                recovered=[[list(A[i]),list(A[j]),truth[i,j]] for i,j in keys if truth[i,j]])
if __name__=='__main__':print(json.dumps(run(),indent=2))
