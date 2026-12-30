"""Two finite witness-search environments extracted from MathSlop source checks."""
from collections import Counter
from functools import lru_cache
from itertools import product, permutations, combinations_with_replacement
from random import Random
from math import prod
from .reference import hats, equality as nw


REF = "6a828dfe2e2e74ac70c5ae5bb6412553767d1599"
PROJECTS = ("book-hats", "noisy-w")


def need(value, msg):
    if not value:
        raise ValueError(msg)


def present(project, key, actions, features, labels, data, seed):
    """No label, verifier trace, source identifier or action index enters a feature."""
    need(len(actions) == len(features) == len(labels), "mismatched candidates")
    if len(set(labels)) != 2:
        return None
    order = list(range(len(labels)))
    Random(seed).shuffle(order)
    uid = f"{project}/{key}"
    return dict(id=uid, project=project, family=uid,
                candidates=[features[i] for i in order], success=[labels[i] for i in order],
                metadata=dict(revision=REF, actions=[actions[i] for i in order], **data))


def hat_key(edges):
    """Canonical up to independent permutations of the two vertex sets and transpose."""
    def orient(pairs):
        rows, cols = zip(*pairs)
        counts = Counter(rows)
        blocks = [sorted(k for k in counts if counts[k] == d)
                  for d in sorted(set(counts.values()), reverse=True)]
        best = None
        for order in product(*(permutations(block) for block in blocks)):
            index = {x: i for i,x in enumerate(sum(order,()))}
            masks = {y:0 for y in cols}
            for x,y in pairs:
                masks[y] |= 1 << index[x]
            key = tuple(sorted(masks.values()))
            if best is None or key < best:
                best = key
        return best
    return min(orient(edges), orient([(y,x) for x,y in edges]))


def survivor_graphs():
    """Same first two normalization choices as affine coordinates over eight colors."""
    edges = tuple(permutations(range(8), 2))
    guesses = {e: tuple(e[0] ^ hats.times(t, e[0] ^ e[1]) for t in range(2,8))
               for e in edges}
    masks = [[sum(1 << i for i,e in enumerate(edges) if c not in e and guesses[e][j] != c)
              for c in range(8)] for j in range(6)]
    reps = {}
    for tail in product(range(8), repeat=5):
        # Translation and nonzero scaling preserve every survivor predicate.
        if next((c for c in tail if c), 1) != 1:
            continue
        z = (0,) + tail
        bits = (1 << 56)-1
        for j,c in enumerate(z):
            bits &= masks[j][c]
        if bits.bit_count() < 2:
            continue
        visible = [e for i,e in enumerate(edges) if (bits >> i) & 1]
        reps.setdefault(hat_key(visible), (z,visible))
    return reps


def owner_features(edges, selection, degree, adjacent):
    """Single-edge pressures in the original graph. Never count selected-vertex collisions."""
    picked = [e[b] for e,b in zip(edges,selection)]
    spare = [e[1-b] for e,b in zip(edges,selection)]
    d = [degree[x] for x in picked]
    diff = [degree[x]-degree[y] for x,y in zip(picked,spare)]
    return dict(
        mean_degree=sum(d)/len(d), high_degree=max(d), low_degree=min(d),
        square_degree=sum(t*t for t in d)/len(d),
        reciprocal_degree=sum(1/t for t in d)/len(d),
        leaf_share=d.count(1)/len(d),
        pressured_share=sum(x > 0 for x in diff)/len(d),
        tie_share=diff.count(0)/len(d),
        worst_gap=max(diff), best_gap=min(diff),
        second_degree=sum(adjacent[x]/degree[x] for x in picked)/len(d),
        row_imbalance=abs(sum(selection)*2-len(d))/len(d))


def matching_success(edges, selection):
    """A committed owner must be able to rescue its own pair independently."""
    rows,columns = {},{}
    for (x,y),side in zip(edges,selection):
        if side:
            if y in columns:
                return False
            columns[y] = x
        else:
            if x in rows:
                return False
            rows[x] = y
    return all(rows.get(x) == y or columns.get(y) == x for x,y in edges)


def book():
    graphs = survivor_graphs()
    need(len(graphs) == 82, "survivor graph count")
    for idx,(key,(z,edges)) in enumerate(sorted(graphs.items())):
        sides = [(x,8+y) for x,y in edges]
        degree = Counter(t for e in sides for t in e)
        adjacent = Counter()
        for x,y in sides:
            adjacent[x] += degree[y]
            adjacent[y] += degree[x]
        choices = list(product(range(2), repeat=len(edges)))
        f = [owner_features(sides,a,degree,adjacent) for a in choices]
        ok = [matching_success(edges,a) for a in choices]
        need(any(ok), "no successful spine rescue")
        actions = [''.join(map(str,bits)) for bits in choices]
        row = present("book-hats", "-".join(map(str,key)), actions, f, ok,
                      dict(colors=z, edges=edges, source="papers/book-hats/BookHats/checks/finite.py"),
                      19009+idx)
        if row is not None:
            yield row


@lru_cache(None)
def domains(i,j,first,plane):
    return tuple(tuple(b for b in nw.sets[j]
                       if all(nw.edge(i,j,a,b)==((plane >> (3*r+c)) & 1)
                              for r,a in enumerate(first)))
                 for c in range(3))


def plane_features(j,k,Y,Z,C):
    """Approximate compatibility from unary domains and pairwise support densities."""
    widths = [len(d) for d in Y+Z]
    pairs = []
    for r,y in enumerate(Y):
        for c,z in enumerate(Z):
            expected = (C >> (3*r+c)) & 1
            pairs.append(sum(nw.edge(j,k,u,v)==expected for u in y for v in z)/(len(y)*len(z)))
    # Aggregate only. No witness tuple, joint support count or solved indicator.
    return dict(
        width=sum(widths)/6, width_product=prod(widths),
        singleton=widths.count(1)/6,
        spread=max(widths)-min(widths),
        width_imbalance=abs(sum(map(len,Y))-sum(map(len,Z)))/3,
        reuse_y=len(set(Y)), reuse_z=len(set(Z)),
        pair_density=sum(pairs)/9, pair_squares=sum(x*x for x in pairs)/9,
        weak_pairs=sum(0 < a < 0.5 for a in pairs)/9,
        uncertain=sum(0 < a < 1 for a in pairs)/9,
        asymmetry=abs(sum(pairs[0:3])-sum(pairs[6:9]))/3)


def extension(j,k,Y,Z,C):
    """Bind the same Y throughout. Each remaining column must admit one common Z."""
    for y in product(*Y):
        z = []
        for c,poss in enumerate(Z):
            candidate = next((v for v in poss if all(nw.edge(j,k,w,v)==((C >> (3*r+c))&1)
                                                      for r,w in enumerate(y))),None)
            if candidate is None:
                break
            z.append(candidate)
        if len(z)==3:
            return y,tuple(z)
    return None


def noisy():
    forms = {nw.orbit(z) for z in product(*(combinations_with_replacement(s,3) for s in nw.sets))}
    need(len(forms) == 416, "forced equality array count")
    for packed in sorted(forms):
        A,B,C = (packed >> (9*j) & 511 for j in range(3))
        actions,features,contexts = [],[],[]
        for i,j,k in nw.perms:
            for first in product(nw.sets[i],repeat=3):
                Y = domains(i,j,first,A)
                if not all(Y):
                    continue
                Z = domains(i,k,first,B)
                if not all(Z):
                    continue
                actions.append((i,j,k,first))
                contexts.append((j,k,Y,Z,C))
                features.append(plane_features(j,k,Y,Z,C))
        ok = [extension(*v) is not None for v in contexts]
        need(any(ok), "input array lost its witness")
        row = present("noisy-w",str(packed),actions,features,ok,
                      dict(planes=(A,B,C), source="papers/binary-triangle/noisy-w/equality.py"),
                      90107+packed)
        if row is not None:
            yield row


def generate(project=None):
    """Emit mixed-outcome tasks only. Each family is a distinct canonical graph or orbit."""
    if project not in (None,*PROJECTS):
        raise ValueError(f"Unknown project {project}")
    if project in (None,"book-hats"):
        yield from book()
    if project in (None,"noisy-w"):
        yield from noisy()
