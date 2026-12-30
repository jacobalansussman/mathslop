"""Synthesize a finite-state bound for reciprocal cut widths, using exact rationals."""
from fractions import Fraction as F
from itertools import product

letters='1234'
def need(b):
    if not b:raise ArithmeticError('bad certificate')

def paths(n):
    return (''.join(z) for z in product(letters,repeat=n))

def triple(w):
    a,b,c=map(int,w)
    # A 4 means "4 or larger". This test uses only upper bounds.
    if 4 in (a,b,c):return True
    # A high vertex requires at least four incoming copies. Two ordinary
    # squares with no output at 3 cannot supply each other.
    return a+b>=4 or b+c>=4 or a+c>=4

def blocks(w):
    a,b,c,d,e=map(int,w)
    if max(a,b,d,e)>=4:return True
    # A vertex between two unit cuts receives one copy from each side.
    # Both endpoint squares are inert. They use up both outward slots
    # of the intervening pair, which gets at most two incoming copies.
    endpoints=(a+b==2 and d+e==2)
    if not endpoints:return True
    # Only high vertices remain possible by the pair lemma in CUTS.
    # Test all ways of assigning the two deficits. A deficit below
    # two is a strict majority inside. A zero invokes full payment.
    for left,right in product(range(3),repeat=2):
        if left+right>2:continue
        if left<2 and right<2: continue
        if left==0 or right==0: continue
        return True
    return False

def mine():
    rules=[]
    for n,ok in [(3,triple),(5,blocks)]:
        for w in paths(n):
            if not any(q in w for q in rules) and not ok(w):
                rules.append(w)
    return rules

def allowed(word,ban):
    return all(b not in word for b in ban)

def machine(ban):
    # Canonical states keep only suffixes that can still complete a violation.
    states=sorted({''}|{b[:i] for b in ban for i in range(1,len(b))})
    return {s:{a:max((v for v in states if (s+a).endswith(v)),key=len)
               for a in letters if allowed(s+a,ban)} for s in states}

def certify(ban):
    T=machine(ban)
    # Long-run lower bounds from periodic tests. A matching potential on
    # all transitions proves optimality even beyond the test horizon.
    best=F(0)
    for n in range(1,8):
        for w in paths(n):
            if not allowed(w*6,ban):continue
            score=F(sum(12//int(a) for a in w),12*n)
            if score>best:best,period=score,w
    # H(s) upper bounds future excess over the proposed linear rate.
    H=dict.fromkeys(T,F(0))
    for _ in range(len(T)):
        H={s:max([H[s]]+[F(1,int(a))-best+H[z] for a,z in row.items()])
           for s,row in T.items()}
    for s,row in T.items():
        for a,z in row.items():need(H[s]+best>=F(1,int(a))+H[z])
    need(min(H.values())>=0)
    return dict(forbidden=ban,rate=best,period=period,credit=H[''],potential=H,transitions=T)

def run():
    b=mine()
    return [certify(r) for r in ([],[b[0]],b[:4],b[:5],b)]

def refine():
    """Start memoryless. Ask only about windows seen in candidate cycles.
    Check against full local enumeration separately, after fitting.
    """
    from functools import lru_cache
    @lru_cache(None)
    def feasible(w):
        if len(w)==3:return triple(w)
        if len(w)==5:return blocks(w)
        raise ValueError('wrong probe')
    ban=[]
    trace=[]
    while True:
        rec=certify(ban[:])
        period=rec['period']
        witness=None
        for n in (3,5):
            for i in range(len(period)):
                w=(period*6)[i:i+n]
                if not feasible(w):
                    witness=w
                    break
            if witness:break
        trace.append(dict(rate=rec['rate'],period=period,reject=witness,
                          states=len(rec['transitions']),queries=feasible.cache_info().currsize))
        if witness is None:break
        need(witness not in ban)
        ban.append(witness)
    whole=certify(mine())
    need(rec['rate']==whole['rate'] and allowed(period*6,whole['forbidden']))
    return dict(trace=trace,selected=rec,full_window_count=4**3+4**5)


if __name__=='__main__':
    for record in run():
        print(record['forbidden'],record['rate'],record['period'],record['credit'])
    print("Adaptive run",refine()["trace"])
