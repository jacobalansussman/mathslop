"""Evaluate Proposition 2.5 from direction data alone on the non-Pappus matroid.
No coordinates of the restored row are used. Python 3.8 or later.
"""
from itertools import combinations
from collections import Counter

if not __debug__:
    raise RuntimeError("enable assertions")

lines = {123,456,157,247,168,348,269,359}
points = range(2, 10)
classes = [(4,), (2,3), (5,7), (6,8), (9,)]

def digits(t):
    return tuple(map(int, str(t)))

def eliminate(rows, p):
    rows = [list(row) for row in rows]
    pos = []
    for j in range(len(rows[0])):
        r = len(pos)
        i = next((i for i in range(r, len(rows)) if rows[i][j] % p), None)
        if i is None:
            continue
        rows[i], rows[r] = rows[r], rows[i]
        inv = pow(rows[r][j], -1, p)
        rows[r] = [inv*x % p for x in rows[r]]
        for h in range(len(rows)):
            if h != r:
                v = rows[h][j]
                rows[h] = [(x-v*y) % p for x,y in zip(rows[h], rows[r])]
        pos.append(j)
    return rows[:len(pos)], pos

def rank(rows, p):
    return len(eliminate(rows, p)[1])

def product(A, B, p):
    return [[sum(a*b for a,b in zip(row,col)) % p for col in zip(*B)] for row in A]

def diff(A, B, p):
    return [[(a-b) % p for a,b in zip(x,y)] for x,y in zip(A,B)]

def test(T, S, p):
    k = len(T)
    I = [[int(i==j) for j in range(k)] for i in range(k)]
    O = [[0]*k for _ in range(k)]
    assert all(rank(M,p)==k for M in [T,S,diff(T,I,p),diff(S,I,p),diff(T,S,p)])
    direction = {e:A for group,A in zip(classes, [I+O,O+I,I+I,I+T,I+S]) for e in group}
    def relations(triple):
        a = [sum((direction[e][r] for e in triple), []) for r in range(2*k)]
        b, piv = eliminate(a, p)
        assert len(piv) == 2*k
        locations = [(e-2)*k+j for e in triple for j in range(k)]
        for j in range(3*k):
            if j in piv:
                continue
            v = [0]*(8*k)
            v[locations[j]] = 1
            for row,i in zip(b,piv):
                v[locations[i]] = -row[j] % p
            yield v
    L = []
    for t in sorted(lines):
        if t > 199:
            L += list(relations(digits(t)))
    L, _ = eliminate(L, p)
    losses = {}
    for t in combinations(points, 3):
        name = int(''.join(map(str,t)))
        if name not in lines:
            losses[name] = len(L) + k - rank(L+list(relations(t)), p)
    assert len(losses)==51
    assert losses[789] == k-rank(diff(product(T,S,p),product(S,T,p),p),p)
    return len(L), losses

for p in (5, 7, 11, 13):
    trials = 0
    examples = Counter()
    for a,b in combinations(range(2,p),2):
        for t,s in [(a,b),(b,a)]:
            d, loss = test([[t]],[[s]],p)
            trials += 1
            assert max(loss.values()) == 1
            examples.update([tuple(e for e in loss if loss[e])])
    print(f"F_{p}, width 1, all {trials} ordered pairs have defect 1, "
          f"loss patterns {sorted(examples.items())}")

# Split the quaternion columns of the earlier permutation example mod 13,
# using i=diag(5,-5), j=((0,1),(-1,0)), k=ij. Project out point 1.
p = 13
T = [[0,1],[12,0]]
# 9 projects to (A,B), A=1-i+j+k, B=1+i+j+k. Normalize to (I,BA^-1).
A = [[-4,6],[4,6]]
B = [[6,6],[4,-4]]
aug, piv = eliminate([A[0]+[1,0], A[1]+[0,1]], p)
assert piv == [0,1]
S = product(B,[r[2:] for r in aug],p)
assert product(T,S,p) != product(S,T,p)
d, loss = test(T,S,p)
print(f"F_{p}, width 2, T={T}, S={S}, dim L={d}, "
      f"intersection dimensions {dict(Counter(loss.values()))}")
assert max(loss.values()) == 0

# Independent small-field sample, including partially singular commutators.
from random import Random
rng = Random(2953)
for k in [2, 3]:
    p = 5
    I = [[int(i==j) for j in range(k)] for i in range(k)]
    counts = Counter()
    for _ in range(2500):
        T, S = [[[rng.randrange(p) for _ in range(k)] for _ in range(k)] for _ in range(2)]
        if all(rank(M,p)==k for M in [T,S,diff(T,I,p),diff(S,I,p),diff(T,S,p)]):
            _, loss = test(T,S,p)
            counts[loss[789]] += 1
            if sum(counts.values()) == 80:
                break
    assert sum(counts.values())==80 and counts[1]>0
    print(f"F_{p}, width {k}, 80 pairs, loss dimensions for 789 {sorted(counts.items())}")
