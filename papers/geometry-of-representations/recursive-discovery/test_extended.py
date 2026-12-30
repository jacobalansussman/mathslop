"""Independent orbit, menu and witness checks for the four-copy transfer test."""
from collections import defaultdict
from itertools import permutations, product
import unittest

from finite import need
from finite.audit import table, validate
import extended


def independent_planes(words):
    """Direct truth-table enumeration, independent of the learner's source domains."""
    def encode(i, j, x, y):
        bits = [table(i, j, u, v) for u in x for v in y]
        return sum(b << p for p, b in enumerate(bits))
    return {(i, j): {x: {y: encode(i, j, x, y) for y in words[j]} for x in words[i]}
            for i, j in permutations(range(3), 2)}


def independent_targets(words, planes):
    """Enumerate every distinct reordering of each word instead of sorting columns."""
    groups = [defaultdict(list) for _ in words]
    for g, words_i in zip(groups, words):
        for x in words_i:
            g[tuple(sorted(x))].append(x)
    targets = set()
    eligible = 0
    for z in product(*groups):
        # Compute incident signatures directly from the independently encoded planes.
        a, b, c = (planes[i, j][z[i]][z[j]] for i, j in ((0, 1), (0, 2), (1, 2)))
        def rows(m):
            return [(m >> (4*r)) & 15 for r in range(4)]
        def cols(m):
            return [(m >> r) & 0x1111 for r in range(4)]
        if not any(len(set(zip(L, R))) == 4 for L, R in
                   [(rows(a), rows(b)), (cols(a), rows(c)), (cols(b), cols(c))]):
            continue
        eligible += 1
        best = (65536,)*3
        for i, j, k in permutations(range(3)):
            ab, ac, bc = planes[i, j], planes[i, k], planes[j, k]
            X, Y, Z = (groups[t][z[t]] for t in (i, j, k))
            candidate = min((ab[x][y], bc[y][v], ac[x][v]) for x, y, v in product(X, Y, Z))
            best = min(best, candidate)
        a, c, b = best
        targets.add((a, b, c))
    need(eligible == 573 and len(targets) == 210, "independent target count")
    return targets


def audit(rows):
    """Check orbit eligibility, all possible actions and exact labels as sets."""
    validate(rows)
    words = [list(product(range(s), repeat=4)) for s in (3, 3, 5)]
    planes = independent_planes(words)
    targets = independent_targets(words, planes)
    need(targets == set(extended.targets()), "orbit discrepancy")
    menus = {t: set() for t in targets}
    valid = {t: set() for t in targets}
    # There are 6 * (3 * 3 * 5)^4 ordered triples. Preselecting by first two
    # planes only discards assignments that cannot realize any eligible target.
    filtered = 0
    for i, j, k in permutations(range(3)):
        for x in words[i]:
            left = defaultdict(list)
            right = defaultdict(list)
            for y, a in planes[i, j][x].items():
                left[a].append(y)
            for v, b in planes[i, k][x].items():
                right[b].append(v)
            action = (i, j, k, x)
            for target in targets:
                a, b, c = target
                if a in left and b in right:
                    menus[target].add(action)
                    completions = {planes[j, k][y][v] for y, v in product(left[a], right[b])}
                    filtered += len(left[a])*len(right[b])
                    if c in completions:
                        valid[target].add(action)
    need(all(valid.values()), "unrealized target")
    mixed = {t for t in targets if menus[t] != valid[t]}
    need(len(mixed) == len(rows) == 119, "mixed target count")
    need(mixed == {r['metadata']['planes'] for r in rows}, "mixed target discrepancy")
    for row in rows:
        meta = row['metadata']
        target, actions = meta['planes'], meta['actions']
        need(len(set(actions)) == len(actions) and set(actions) == menus[target],
             "missing or unexpected action")
        need({a for a, hit in zip(actions, row['success']) if hit} == valid[target],
             "joint witness discrepancy")
    return dict(targets=len(targets), mixed=len(mixed),
                actions=sum(len(menus[t]) for t in mixed),
                valid=sum(len(valid[t]) for t in mixed), completion_checks=filtered)


class Extended(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = list(extended.generate())

    def test_complete(self):
        counts = audit(self.rows)
        self.assertEqual((counts['actions'], counts['valid']), (7610, 288))

    def test_observations(self):
        for row in self.rows:
            self.assertEqual(row['project'], 'extended')
            self.assertEqual(row['metadata']['copies'], 4)
            for obs in row['candidates']:
                self.assertEqual(len(obs), 12)
                self.assertTrue(0 <= obs['weak_pairs'] <= obs['uncertain'] <= 1)
                self.assertTrue(0 <= obs['pair_squares'] <= obs['pair_density'] + 1e-12 <= 1 + 1e-12)
                self.assertTrue(0 <= obs['asymmetry'] <= 1)


if __name__ == '__main__':
    unittest.main()
