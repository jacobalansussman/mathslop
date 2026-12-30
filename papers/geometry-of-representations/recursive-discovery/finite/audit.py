"""Independent cross-checks for every packaged finite task.

From the project root use python3 -m finite.audit. The reference checks
themselves can also be run via python3 -m finite.reference.hats and
python3 -m finite.reference.equality.
"""
from collections import Counter
from itertools import permutations,product
from math import isfinite
from . import generate,hat_key,need


def validate(rows):
    names = set(rows[0]['candidates'][0])
    need(len(set(r['family'] for r in rows)) == len(rows), "duplicate group")
    for row in rows:
        need(len(row['candidates'])==len(row['metadata']['actions'])==len(row['success']),"length")
        need(set(row['success'])=={False,True},"trivial task")
        for item in row['candidates']:
            need(set(item)==names and all(map(isfinite,item.values())),"features")


def mult(x,y):
    # A second implementation of the eight-element multiplication table.
    out = 0
    for i in range(3):
        for j in range(3):
            if (x >> i)&1 and (y >> j)&1:
                out ^= 1 << (i+j)
    for d in (4,3):
        if (out >> d)&1:
            out ^= 11 << (d-3)
    return out


def hats_audit(rows):
    pairs = tuple(permutations(range(8),2))
    filters = [[sum(1 << h for h,(a,b) in enumerate(pairs)
                    if c!=a and c!=b and a^mult(j+2,a^b)!=c)
                for c in range(8)] for j in range(6)]
    def bits(z):
        v = (1<<56)-1
        for i,c in enumerate(z):
            v &= filters[i][c]
        return v

    def edges(z):
        v = bits(z)
        return [e for h,e in enumerate(pairs) if (v>>h)&1]

    # All color vectors collapse under a field translation and a nonzero multiplier.
    # Check every map against every position/color mask, then every vector's normal form.
    maps = {}
    for a,b in product(range(8),range(1,8)):
        inv = next(c for c in range(1,8) if mult(b,c)==1)
        f = [mult(v^a,inv) for v in range(8)]
        maps[a,b] = f
        move = [pairs.index((f[x],f[y])) for x,y in pairs]
        for j,c in product(range(6),range(8)):
            expected = sum(1<<move[i] for i in range(56) if (filters[j][c]>>i)&1)
            need(filters[j][f[c]]==expected, "invalid affine normalization")
    histogram = Counter()
    reduced = set()
    for z in product(range(8),repeat=6):
        a = z[0]
        b = next((c^a for c in z if c!=a),1)
        f = maps[a,b]
        word = tuple(f[c] for c in z)
        need(word[0]==0 and next((x for x in word if x),1)==1,"normalized colors")
        reduced.add(word)
        histogram[bits(z).bit_count()] += 1
    need(sum(histogram.values()) == 8**6 and sum(k*n for k,n in histogram.items())==56*5**6,
         "survivor counts")
    # Row and column permutations preserve matching. Reproduce the orbit inventory.
    keys = {hat_key(e) for z in reduced if len(e:=edges(z)) >= 2}
    need(len(keys)==82, "canonical graph count")
    eligible = set()
    for key in keys:
        graph = [(i,j) for j,v in enumerate(key) for i in range(8) if v>>i&1]
        # A vertex of degree >1 always allows a collision.
        if any(max(Counter(axis).values())>1 for axis in zip(*graph)):
            eligible.add("book-hats/"+"-".join(map(str,key)))
    need(eligible=={r['id'] for r in rows}, "omitted matching task")
    for row in rows:
        meta = row['metadata']
        g = edges(meta['colors'])
        need(g == list(map(tuple,meta['edges'])), "survivor graph")
        need(len(set(meta['actions']))==2**len(g),"menu")
        for mask,label in zip(meta['actions'],row['success']):
            positions = [x if flag=='0' else y+8 for flag,(x,y) in zip(mask,g)]
            need((len(set(positions))==len(g))==label,"bad rescue assignment")
    return dict(raw_vectors=sum(histogram.values()),reduced=len(reduced),graphs=len(keys))


# Truth tables transcribed independently from the endpoint construction.
TABLE = {(0,1):('100','010','000'),
         (0,2):('01000','01111','01011'),
         (1,2):('10000','10111','10101')}


def table(i,j,u,v):
    if i>j:
        return table(j,i,v,u)
    return int(TABLE[i,j][u][v])


def noisy_audit(rows):
    # Exhaust all 546,750 ordered assignments *without* the adapter's
    # factorization or its per-column completion algorithm.
    targets = {tuple(row['metadata']['planes']):row for row in rows}
    need(len(targets)==len(rows), "distinct canonical targets")
    seen = {t:set() for t in targets}
    menus = {t:set() for t in targets}
    assignments = [list(product(range(size),repeat=3)) for size in (3,3,5)]
    def block(i,j):
        return {x:{y:sum(table(i,j,u,v)<<(3*r+c) for r,u in enumerate(x) for c,v in enumerate(y))
                   for y in assignments[j]} for x in assignments[i]}
    blocks = {(i,j):block(i,j) for i,j in permutations(range(3),2)}
    total = 0
    for i,j,k in permutations(range(3)):
        for first in assignments[i]:
            action = (i,j,k,first)
            left,right = blocks[i,j][first],blocks[i,k][first]
            poss_a,poss_b = set(left.values()),set(right.values())
            for target in targets:
                if target[0] in poss_a and target[1] in poss_b:
                    menus[target].add(action)
            for y,aa in left.items():
                for z,bb in right.items():
                    total += 1
                    target = aa,bb,blocks[j,k][y][z]
                    if target in seen:
                        seen[target].add(action)
    need(total==6*(3*3*5)**3,"ordered triple count")
    for t,row in targets.items():
        actions = [(i,j,k,tuple(p)) for i,j,k,p in row['metadata']['actions']]
        need(len(actions)==len(set(actions)) and set(actions)==menus[t],"bad local support menu")
        need(seen[t]=={a for a,b in zip(actions,row['success']) if b},"bad joint witness")
    return dict(ordered_triples=total)


def run():
    for project,audit,n,m,v in [('book-hats',hats_audit,78,9356,1189),
                                ('noisy-w',noisy_audit,305,12710,1970)]:
        rows = list(generate(project))
        validate(rows)
        counts = len(rows),sum(len(r['success']) for r in rows),sum(sum(r['success']) for r in rows)
        need(counts==(n,m,v),"benchmark count mismatch")
        print(project,dict(tasks=n,actions=m,valid=v,**audit(rows)))


if __name__=="__main__":
    run()
