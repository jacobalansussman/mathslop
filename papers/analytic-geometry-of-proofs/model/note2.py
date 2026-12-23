"""Recover shared binary tree maps from a callback returning goal bits.

No rule implementations, hidden-state queries or example-specific paths.
A position is an L/R string. A word is the frozenset of sites switched on.
"""
from collections import Counter
from functools import cache
from itertools import product

ZERO = frozenset()
SIDES = 'LR'


def require(ok, message="check failed"):
    if not ok:
        raise ArithmeticError(message)


class Unresolved(Exception):
    """This search failed to find a certificate under its budget."""


def join(bit, left, right):
    return frozenset(([''] if bit else []) +
                     ['L'+p for p in left] + ['R'+p for p in right])


def basis(vectors):
    """Return indices of original independent vectors in encounter order."""
    pivot = {}
    for i, z in enumerate(vectors):
        while z:
            k = z.bit_length()
            if k not in pivot:
                pivot[k] = z
                yield i
                break
            z ^= pivot[k]


def coordinates(vectors):
    inv = {0: 0}
    for i, v in enumerate(vectors):
        inv.update({x ^ v: b | (1 << i) for x, b in inv.items()})
    require(len(inv) == 1 << len(vectors))
    return inv


def contract(table, bit, x, y):
    result = 0
    for (b, i, j), value in table.items():
        if b == bit and ((x >> i) & (y >> j) & 1):
            result ^= value
    return result


def predict(layers, word):
    @cache
    def rec(h, w):
        b = int('' in w)
        if h == 1:
            return 1 << b
        x, y = (rec(h-1, frozenset(p[1:] for p in w if p.startswith(s)))
                for s in SIDES)
        return contract(layers[h], b, x, y)
    return rec(max(layers), word)


def discover(H, read, rank=4, radius=5, output_bits=2, window=2,
             keep_all=False, budget=None):
    """Return a decoder and audit. Soundness assumes the shared rank cap.

    keep_all is the unpruned control. A positive window is required.
    The scan stops once it has rank independent columns. Unresolved is
    deliberately different from a counterexample to the structural model.
    """
    require(H >= 3 and 1 <= window <= H-2 and rank >= 1 and output_bits >= 1)
    answers = {}
    stage = Counter()
    phase = 'scout'

    def ask(w):
        if len(w) > radius:
            raise Unresolved("radius")
        if w not in answers:
            if budget is not None and len(answers) >= budget:
                raise Unresolved("budget")
            y = read(w)
            require(isinstance(y, int) and 0 <= y < (1 << output_bits))
            answers[w] = y
            stage[phase] += 1
        return answers[w]

    live = [['']]
    baseline = ask(ZERO)
    for depth in range(1, H-1-window):
        current = []
        for prev in live[-1]:
            for s in SIDES:
                p = prev+s
                if keep_all or any(ask(frozenset([p+t])) != baseline for t in SIDES):
                    current.append(p)
        if not current:
            raise Unresolved('no surviving position')
        live.append(current)

    reps = [ZERO, frozenset([''])]
    layers = {}
    pivots = []
    for h in range(2, H+1):
        phase = 'interpolate'
        d = H-h
        labels = list(product((0,1),range(len(reps)),range(len(reps))))
        words = [join(b,reps[i],reps[j]) for b,i,j in labels]
        if max(map(len,words)) > radius:
            raise Unresolved('join radius')
        if d == 0:
            layers[h] = {key:ask(w) for key,w in zip(labels,words)}
            break

        # Every row uses basis children. Search over actual output
        # coordinates in actual contexts, never hidden-state coordinates.
        reach = min(window,d)
        origins = [''] if keep_all else live[d-reach]
        length = d if keep_all else reach
        positions = [p+''.join(t) for p in origins for t in product(SIDES, repeat=length)]
        probes = [(path,0) for path in positions]
        if d < window and 1+max(map(len,words)) <= radius:
            probes += [(path,1) for path in positions]
        columns, tests = [], []
        for path, toggle in probes:
            values = [ask(frozenset(path+p for p in w) |
                          (frozenset(['']) if toggle else ZERO)) for w in words]
            for j in range(output_bits):
                col = sum(((y>>j)&1)<<i for i,y in enumerate(values))
                if len(list(basis(columns+[col]))) > len(columns):
                    columns.append(col)
                    tests.append((path,toggle,j))
            if len(columns) >= rank:
                break
        if len(columns) < rank:
            raise Unresolved('insufficient observed rank at height '+str(h))
        require(len(columns)==rank,"observations violate the rank promise")
        rows = [sum(((v>>i)&1)<<j for j,v in enumerate(columns)) for i in range(len(words))]
        order = sorted(range(len(words)), key=lambda i:len(words[i]))
        selected = [order[i] for i in basis(rows[i] for i in order)]
        require(len(selected)==rank)
        reps = [words[i] for i in selected]
        inv = coordinates([rows[i] for i in selected])
        layers[h] = {key:inv[v] for key,v in zip(labels,rows)}
        pivots.append(dict(height=h,rows=[sorted(w) for w in reps],tests=tests))

    report = dict(queries=len(answers), scout=stage['scout'], join=stage['interpolate'],
                  max_radius=max(map(len,answers)), occupied=[len(p) for p in live],
                  weights=dict(sorted(Counter(map(len,answers)).items())), pivots=pivots)
    return layers, report, answers
