"""Exact finite controls for the skipped-prime draft. Python 3.9+, no packages."""
from fractions import Fraction as F
from itertools import product
from math import isqrt

def require(test):
    if not test:
        raise ArithmeticError("failed check")

def mixed():
    ps = [p for p in range(11, 680) if all(p%d for d in range(2,isqrt(p)+1))]
    pairs = examples = 0
    for p in ps:
        if p%3 != 2:
            continue
        for q in ps:
            if p==q:
                continue
            for b in range(4,33,2):
                g=(q**(b+1)-1)//(q-1)
                residue=p*p+p+1
                forward=residue%q**(b-2)==0
                reverse=g%(p*p)==0
                if forward:
                    require(pow(p,3,q**(b-2))==1)
                    if b==4:
                        require(residue//(q*q)>=7 and p>2*q)
                if reverse:
                    require(pow(q,b+1,p*p)==1)
                    if b==4:
                        require(4*p<3*q*q)
                if forward or reverse:
                    examples+=1
                require(not (forward and reverse))
                pairs+=1
    require(examples>0)
    return pairs,examples

def triples():
    count=0
    for u,v,f,g in product(range(4),repeat=4):
        if u+f>3 or v+g>3 or not f+g:
            continue
        if u+v not in (2,4):
            continue
        count+=1
        # B is inert, hence the two exponents delivered to it are even.
        if u%2 or v%2:
            continue
        if u+v==4:
            if not f or not g:
                continue  # order dividing both three and five
            require(3-f==3-g==2)  # square case
        else:
            if u:
                u,v,f,g=v,u,g,f
            require(u==0 and v==2 and g<=1)
            if f==3:
                require(3-g>=2)  # perfect power at length three
            else:
                require(F(4,1+f)>=F(4,3))
    return count

def accounting():
    target=F(5,8)
    count=0
    for a,b in product(range(2,7),repeat=2):
        spare=3*target-1-F(1,a)-F(1,b)
        if a==b==2:
            require(spare+F(1,2)-2*F(1,12)>=0)
        else:
            require(spare>=F((a>=5)+(b>=5),12))
        count+=1
    for w in range(2,7):
        remaining=2*target-1-F(1,w)
        skip=F(1,3*w) if w<6 else F(0)
        if w in (4,5,6):
            require(remaining+skip>=F(1,12))
        if w==3:
            require(remaining==-F(1,12))
        if w<=4:
            require(skip>=F(1,12))
        require(target-F(1,w)>=F(1,12))
        require(max(skip,target-F(1,w))>=F(1,6))
        count+=1
    return count

# Independent certificate on every word allowed by the local inequalities.
# All weights below are in units of 1/360. Each constraint lower bounds the
# total gap deficit in an interval. Finalize deficits one symbol late.
def machine():
    letters="123456"
    forbidden=["112","211"]+["1"+w+"1" for w in letters]
    # (word, deficit interval size, delay from interval end to last symbol, cost)
    rules=[("212",3,0,180),("113311",4,1,60)]
    for w in ("2","3","4","5"):
        rules.extend([("113"+w,3,0,120//int(w)),(w+"311",3,1,120//int(w))])
    keep={""}
    for w in forbidden:
        keep.update(w[:j] for j in range(1,len(w)))
    for w,_,lag,_ in rules:
        keep.update(w[:j] for j in range(1,len(w)+1-lag))

    start=("",())
    states=[start]
    rows={}
    for state in states:
        text,memory=state
        rows[state]=[]
        for digit in letters:
            word=text+digit
            if any(word.endswith(w) for w in forbidden):
                continue
            deficit=0
            for w,length,lag,cost in rules:
                if (word if lag else text).endswith(w):
                    require(len(memory)>=length-1)
                    deficit=max(deficit,cost-sum(memory[-(length-1):]))
            suffix=max((w for w in keep if word.endswith(w)),key=len)
            n=max(0,len(suffix)-1)
            next_state=(suffix,(memory+(deficit,))[-n:] if n else ())
            if next_state not in states:
                states.append(next_state)
            rows[state].append((360//int(digit)-deficit,next_state))

    # Bound reward on arbitrary length by 225/360 times length plus credit.
    credit=dict.fromkeys(states,0)
    for _ in range(len(states)):
        credit={s:max([0]+[reward-225+credit[t] for reward,t in rows[s]]) for s in states}
    for s in states:
        for reward,t in rows[s]:
            require(reward+credit[t]<=225+credit[s])
    return len(states),sum(map(len,rows.values())),F(credit[start],360)

def transitions():
    # Check slack formulas for both edge orientations and any proper cut
    # avoiding the target in a small collection of exact stationary walks.
    tested=0
    for weights in product(range(1,5),repeat=4):
        # Two directed cycles on 4 vertices. Each has an edge skipping a cut.
        flow=[[0]*4 for _ in range(4)]
        for cycle,amount in zip(((0,2,1,3),(0,1,2,3),(0,3),(1,2)),weights):
            for a,b in zip(cycle,cycle[1:]+cycle[:1]):
                flow[a][b]+=amount
        r=[F(5),F(4),F(2),F(1)]
        M=[[F(flow[i][j],r[i]) for j in range(4)] for i in range(4)]
        h=list(map(sum,M))
        delta=[sum(row[j] for row in M)-h[j] for j in range(4)]
        t=[F(7),F(6),F(3),F(0)]
        for i in range(3):
            outward=[(a,b) for a in range(i+1) for b in range(i+1,4)]
            inward=[(b,a) for a,b in outward]
            c=sum(M[a][b] for a,b in outward)
            drift=sum(delta[:i+1])
            excess=sum(M[a][b]*(r[a]-r[i]) for a,b in outward)
            excess+=sum(M[a][b]*(r[i+1]-r[a]) for a,b in inward)
            require(c*(r[i]-r[i+1])+excess==r[i+1]*drift)
            slack=sum(M[a][b]*(t[b]-t[i]) for a,b in inward)
            slack+=sum(M[a][b]*(t[i+1]-t[b]) for a,b in outward)
            rhs=sum(h[a]*t[a]-sum(M[a][b]*t[b] for b in range(4))
                    +delta[a]*(t[a]-t[i]) for a in range(i+1))
            require(slack>=0 and excess>=0 and c*(t[i]-t[i+1])+slack==rhs)
            tested+=1
    return tested

if __name__=="__main__":
    print("Mixed prime pairs with exponents, one-sided hits",*mixed())
    print("Local triples, budget controls, exact cut pairs",triples(),accounting(),transitions())
    print("Certificate states, edges, initial credit",*machine())
