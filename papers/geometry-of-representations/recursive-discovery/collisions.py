"""Exact, retrospective information limits for the finite search menus.

No statistic here belongs in the learner. Each task may have a different
hindsight-optimal ranking, provided indistinguishable actions stay tied.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from json import dumps
from math import isclose, prod

from finite import PROJECTS, generate
from finite.audit import table


def _book(edges, actions):
    # Tag the two vertex sets separately even if numeric names coincide.
    pairs = [((0, a), (1, b)) for a, b in edges]
    near = defaultdict(list)
    for a, b in pairs:
        near[a].append(b)
        near[b].append(a)
    d = {u: len(v) for u, v in near.items()}
    second = {u: Q(sum(d[w] for w in v), len(v)) for u, v in near.items()}
    n = len(pairs)
    for bits in actions:
        side = list(map(int, bits))
        owners = [p[i] for p, i in zip(pairs, side, strict=True)]
        degrees = [d[u] for u in owners]
        gaps = [d[p[i]] - d[p[1-i]] for p, i in zip(pairs, side)]
        yield dict(
            mean_degree=Q(sum(degrees), n), high_degree=max(degrees),
            low_degree=min(degrees), square_degree=Q(sum(x*x for x in degrees), n),
            reciprocal_degree=sum(Q(1, x) for x in degrees)/n,
            leaf_share=Q(degrees.count(1), n),
            pressured_share=Q(sum(x > 0 for x in gaps), n),
            tie_share=Q(gaps.count(0), n), worst_gap=max(gaps), best_gap=min(gaps),
            second_degree=sum(second[u] for u in owners)/n,
            row_imbalance=Q(abs(2*sum(side) - n), n))


def _planes(planes, actions):
    # Use the independently transcribed truth tables from finite.audit.
    a, b, c = planes
    for i, j, k, first in actions:
        n = len(first)

        def domains(role, plane):
            return [tuple(v for v in range((3, 3, 5)[role])
                          if all(table(i, role, u, v) == ((plane >> (n*r+s)) & 1)
                                 for r, u in enumerate(first)))
                    for s in range(n)]

        y, z = domains(j, a), domains(k, b)
        widths = list(map(len, y+z))
        pairs = []
        for r, left in enumerate(y):
            for s, right in enumerate(z):
                bit = (c >> (n*r+s)) & 1
                count = sum(table(j, k, u, v) == bit for u in left for v in right)
                pairs.append(Q(count, len(left)*len(right)))
        yield dict(
            width=Q(sum(widths), 2*n), width_product=prod(widths),
            singleton=Q(widths.count(1), 2*n), spread=max(widths)-min(widths),
            width_imbalance=Q(abs(sum(widths[:n])-sum(widths[n:])), n),
            reuse_y=len(set(y)), reuse_z=len(set(z)),
            pair_density=sum(pairs)/(n*n), pair_squares=sum(v*v for v in pairs)/(n*n),
            weak_pairs=Q(sum(0 < 2*v < 1 for v in pairs), n*n),
            uncertain=Q(sum(0 < v < 1 for v in pairs), n*n),
            asymmetry=abs(sum(pairs[:n])-sum(pairs[-n:]))/n)


def exact_keys(row):
    """Return action-aligned 12-tuples, in alphabetical feature order, without labels."""
    meta = row['metadata']
    if row['project'] == 'book-hats':
        vectors = _book(meta['edges'], meta['actions'])
    elif row['project'] in ('noisy-w', 'extended'):
        vectors = _planes(meta['planes'], meta['actions'])
    else:
        raise ValueError(f"Unknown task {row['project']}")
    keys = []
    for x, expected in zip(vectors, row['candidates'], strict=True):
        if x.keys() != expected.keys() or len(x) != 12:
            raise ValueError('Feature names changed')
        for k, v in x.items():
            if not isclose(v, expected[k], rel_tol=0, abs_tol=1e-12):
                raise ValueError(f"Mismatch at {row['id']} for {k}")
        keys.append(tuple(x[k] for k in sorted(x)))
    return tuple(keys)


def audit(rows, extra=None, *, keys=None):
    """Group within tasks, optionally refining by one additional key per action.

    keys and extra map task IDs to sequences of hashables. A group with g good
    out of n gives top-choice probability g/n and max(g,n-g) right predictions.
    """
    counts = Counter()
    ceiling = Q(0)
    witness = best_id = None
    for row in rows:
        uid = row['id']
        raw = exact_keys(row) if keys is None else keys[uid]
        vectors = raw if extra is None else zip(raw, extra[uid], strict=True)
        groups = defaultdict(list)
        for i, (v, label) in enumerate(zip(vectors, row['success'], strict=True)):
            groups[v].append((i, bool(label)))
        if not groups:
            raise ValueError('Empty task')
        top = Q(-1)
        mixed = 0
        for group in groups.values():
            n = len(group)
            g = sum(ok for _, ok in group)
            counts['correct'] += max(g, n-g)
            mixed += 0 < g < n
            value = Q(g, n)
            if value > top:
                top, choice = value, group
        n = len(row['success'])
        ceiling += top
        counts.update(tasks=1, actions=n, groups=len(groups), mixed_groups=mixed,
                      mixed_tasks=int(mixed > 0), imperfect_tasks=int(top < 1))
        # Smallest menu on which no class gives certainty, then lexical task ID.
        if 0 < top < 1 and (best_id is None or (n, uid) < best_id):
            best_id = n, uid
            actions = row['metadata']['actions']
            witness = dict(id=uid, menu=n, top=str(top),
                           valid=[actions[i] for i, ok in choice if ok],
                           invalid=[actions[i] for i, ok in choice if not ok])
    if not counts['tasks']:
        raise ValueError('No tasks')
    first = ceiling/counts['tasks']
    classified = Q(counts['correct'], counts['actions'])
    return dict(counts, first_choice=float(first), first_fraction=str(first),
                classification=float(classified), class_fraction=str(classified),
                witness=witness)


def profile_solve(planes, n, action=None):
    """Exact structural comparator for the three fixed Noisy W support tables.

    Inputs are packed square A, B, C in adapter order. Optional action fixes
    (i,j,k,first). Return ((i,j,k), (first,second,third)) or None. The learner
    never sees these outputs. See COLLISIONS.md for the profile argument.
    """
    from itertools import permutations

    if n < 1 or len(planes) != 3 or any(p < 0 or p.bit_length() > n*n for p in planes):
        raise ValueError('Expected three n-by-n binary planes')
    sizes = (3, 3, 5)
    if action is not None:
        i, j, k, fixed = action
        if (sorted((i, j, k)) != [0, 1, 2] or len(fixed) != n or
                any(v not in range(sizes[i]) for v in fixed)):
            raise ValueError('Invalid source assignment')
    blocks = {}
    for (u, v), code in zip(((0, 1), (0, 2), (1, 2)), planes):
        data = code.to_bytes((n*n+7)//8, 'little')
        bits = [(data[i//8] >> (i % 8)) & 1 for i in range(n*n)]
        rows = [tuple(bits[i:i+n]) for i in range(0, n*n, n)]
        blocks[u, v] = rows
        blocks[v, u] = list(zip(*rows))

    def small_words(u):
        # Search only the three-label roles. Different observed profiles
        # require distinct labels. Equal profiles may safely share a label.
        v, w = sorted({0, 1, 2} - {u})
        profiles, ids = [], []
        for pair in zip(blocks[u, v], blocks[u, w]):
            if pair not in profiles:
                if len(profiles) == 3:
                    return []
                profiles.append(pair)
            ids.append(profiles.index(pair))
        return [tuple(values[t] for t in ids)
                for values in permutations(range(3), len(profiles))]

    orders = [action[:3]] if action is not None else permutations(range(3))
    for order in orders:
        positions = sorted(range(3), key=lambda u: order[u])
        if action is not None:
            positions.remove(0)
            positions.insert(0, 0)
        u, v, w = positions
        firsts = [tuple(fixed)] if action is not None else small_words(u)
        seconds = small_words(v)
        for x in firsts:
            for y in seconds:
                if any(table(order[u], order[v], a, b) != blocks[u, v][r][s]
                       for r, a in enumerate(x) for s, b in enumerate(y)):
                    continue
                last = []
                for r in range(n):
                    possible = next((value for value in range(sizes[order[w]])
                                     if all(table(order[w], order[t], value, a)
                                            == blocks[w, t][r][s]
                                            for t, word in ((u, x), (v, y))
                                            for s, a in enumerate(word))), None)
                    if possible is None:
                        break
                    last.append(possible)
                if len(last) == n:
                    words = {u: x, v: y, w: tuple(last)}
                    return tuple(order), tuple(words[h] for h in range(3))
    return None


if __name__ == '__main__':
    print(dumps({p: audit(generate(p)) for p in PROJECTS}, indent=2))
