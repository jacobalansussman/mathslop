"""Offline checks. Run with python3 -m unittest discover -s tactics."""
from collections import Counter
from itertools import combinations
import json
import unittest
try:
    from . import fallback as f, memory
except ImportError:
    import fallback as f
    import memory


class RetryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = f.load()
        cls.book = [r for r in cls.rows if r['file'].startswith('Book/')]
        cls.opn = f.fresh(cls.book, [r for r in cls.rows if r['file'].startswith('OPN/')])
        cls.model = f.fit(cls.book)

    def test_receipts(self):
        self.assertEqual(Counter(r['file'].split('/')[0] for r in self.rows),
                         dict(Book=502, OPN=222, Triangle=18))
        self.assertEqual(len({r['file'] for r in self.rows}), 42)
        outcomes = Counter(c for line in f.DATA.read_text().splitlines() for c in json.loads(line)[-1])
        self.assertEqual(outcomes, {'+': 752, '-': 7807, '?': 1780, '!': 49})
        self.assertEqual(sum(bool(r['ok']) for r in self.rows), 263)

    def test_freeze(self):
        self.assertEqual(len(self.opn), 213)
        self.assertFalse({r['target'] for r in self.book} & {r['target'] for r in self.opn})
        # Identifiers, site kinds and module names are unnecessary for fitting.
        stripped = [dict(target=r['target'], ok=r['ok']) for r in reversed(self.book)]
        self.assertEqual(f.fit(stripped), self.model)
        self.assertEqual(self.model['tree']['n'], 426)
        self.assertEqual(f.predict(self.model, 'x = y')['action'], 'rfl')
        self.assertEqual(f.predict(self.model, '2 ≤ ↑d_max')['action'], 'simp_all')
        self.assertEqual(f.predict(self.model, 'x < 5')['action'], 'nlinarith')

    def test_renaming(self):
        self.assertEqual(f.motifs('x * x ≤ 12', 5), f.motifs('abc * abc ≤ 2', 5))
        self.assertNotEqual(f.motifs('x * y', 5), f.motifs('x * x', 5))

    def test_reference(self):
        report = json.loads((f.HERE / 'results.json').read_text(encoding='utf-8'))
        self.assertEqual(json.loads(json.dumps(f.experiment(self.rows))), report)
        # Exhaustively bound every fixed pair, even if chosen using test answers.
        best = max(sum(bool(r['ok'].intersection(pair)) for r in self.opn)
                   for pair in combinations(f.ACTIONS, 2))
        self.assertEqual(best, 105)
        self.assertEqual(sum(('grind' in r['ok']) or ('nlinarith' in r['ok'])
                             for r in self.opn), best)

    def test_memory(self):
        priority = memory.order(self.book)
        logs = [('a = b', 'rfl', False)]
        self.assertEqual(memory.suggest(self.model, priority, logs, 'x = y')['action'],
                         'constructor_simp')
        self.assertEqual(memory.suggest(self.model, priority, logs, 'x = y', 'guarded')['action'],
                         'rfl')
        logs.append(('x = y', 'decide', True))
        self.assertEqual(memory.suggest(self.model, priority, logs, 'a = b')['action'], 'decide')
        self.assertEqual(memory.suggest(self.model, priority, logs, 'a = b', 'exact')['action'],
                         'constructor_simp')

    def test_causal_replay(self):
        # An unavailable action raises instead of returning a label.
        class Paid:
            def __init__(self, action):
                self.permissions = iter(('grind', action))
            def __contains__(self, name):
                if name != next(self.permissions):
                    raise AssertionError('unchosen tactic label accessed')
                return name == 'decide'
        sequence = [dict(target='a = b', kind='local', ok=Paid(a))
                    for a in ('rfl', 'constructor_simp', 'decide')]
        # Report-only frozen outcome uses the unmodified source rows separately.
        result = memory.replay(self.model, memory.order(self.book), sequence, audit=False)
        self.assertEqual((result['solved'], result['backup_calls']), (1, 3))

    def test_online_report(self):
        saved = json.loads((f.HERE / 'online.json').read_text(encoding='utf-8'))
        self.assertEqual(memory.experiment(), saved)
        self.assertEqual(saved['shapes']['distribution']['solved'], {'108': 60, '111': 60})


if __name__ == '__main__':
    unittest.main()
