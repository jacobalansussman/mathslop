"""Finite representation audit checks. No training or external services."""
from unittest import TestCase, main

from collections import Counter
from itertools import permutations, product

from collisions import audit, exact_keys, profile_solve
from finite.reference.equality import edge
from finite import generate


class TestCollisions(TestCase):
    def test_finite_bounds(self):
        expected = {
            'book-hats': (78, 9356, 2743, 148, 58, 18, '7117/8190', 8901, 'book-hats/1-3-3'),
            'noisy-w': (305, 12710, 1837, 23, 23, 5, '121/122', 12648, 'noisy-w/16543751')
        }
        fields = ('tasks', 'actions', 'groups', 'mixed_groups', 'mixed_tasks',
                  'imperfect_tasks', 'first_fraction', 'correct')
        for project, values in expected.items():
            with self.subTest(project=project):
                rows = list(generate(project))
                report = audit(rows)
                self.assertEqual(tuple(report[k] for k in fields), values[:-1])
                self.assertEqual(report['witness']['id'], values[-1])
                raw = {r['id']: [tuple(x[k] for k in sorted(x)) for x in r['candidates']]
                       for r in rows}
                self.assertEqual(audit(rows, keys=raw), report)

    def _repack(self, solution):
        order, words = solution
        n = len(words[0])
        return tuple(sum(edge(order[a], order[b], u, v) << (n*r+c)
                         for r, u in enumerate(words[a]) for c, v in enumerate(words[b]))
                     for a, b in ((0, 1), (0, 2), (1, 2)))

    def test_two_copy_exhaustive(self):
        pools = [list(product(range(d), repeat=2)) for d in (3, 3, 5)]
        truth = {self._repack((order, words)) for order in permutations(range(3))
                 for words in product(*(pools[k] for k in order))}
        for planes in product(range(16), repeat=3):
            result = profile_solve(planes, 2)
            self.assertEqual(result is not None, planes in truth)
            if result is not None:
                self.assertEqual(self._repack(result), planes)

    def test_three_copy_completion(self):
        counts = Counter()
        for row in generate('noisy-w'):
            m = row['metadata']
            planes = m['planes']
            self.assertEqual(self._repack(profile_solve(planes, 3)), planes)
            for action, label in zip(m['actions'], row['success'], strict=True):
                result = profile_solve(planes, 3, action)
                self.assertEqual(result is not None, label)
                counts[label] += 1
                if label:
                    self.assertEqual(result[0], action[:3])
                    self.assertEqual(result[1][0], action[3])
                    self.assertEqual(self._repack(result), planes)
        self.assertEqual(counts, {True: 1970, False: 10740})

    def test_structural_controls(self):
        from represent import HATS, PLANES, observations, exact_atom
        for project, name, inputs, threshold, false_positives in [
            ('book-hats', 'relative_step:sum:min:min', HATS, 0, 0),
            ('noisy-w', 'available:min:max:min', PLANES, 1, 238)
        ]:
            errors = 0
            for r in generate(project):
                m = r['metadata']
                for a, y in zip(m['actions'], r['success'], strict=True):
                    tree = list(observations(project, m, a, exact=True))
                    score = exact_atom(name, tree, inputs)
                    if y:
                        self.assertGreaterEqual(score, threshold)
                    elif score >= threshold:
                        errors += 1
            self.assertEqual(errors, false_positives)

    def test_refinement(self):
        # Two valid and two invalid options share a common feature vector.
        task = dict(id='A', success=[True, False, True, False],
                    metadata={'actions': ['a', 'b', 'c', 'd']})
        raw = {'A': [0, 0, 0, 0]}
        original = audit([task], keys=raw)
        self.assertEqual(original['first_fraction'], '1/2')
        self.assertEqual(original['class_fraction'], '1/2')
        refined = audit([task], {'A': [1, 0, 0, 0]}, keys=raw)
        self.assertEqual(refined['first_fraction'], '1')
        self.assertEqual(refined['class_fraction'], '3/4')
        self.assertEqual(refined['mixed_tasks'], 1)
        self.assertEqual(refined['imperfect_tasks'], 0)
        with self.assertRaises(ValueError):
            audit([task], {'A': [0, 0]}, keys=raw)

    def test_independent_formula_check(self):
        row = next(generate('book-hats'))
        key = exact_keys(row)
        row.pop('success')
        self.assertEqual(key, exact_keys(row))
        row['candidates'][0]['mean_degree'] += 0.125
        with self.assertRaises(ValueError):
            exact_keys(row)


if __name__ == '__main__':
    main()
