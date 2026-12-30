"""A retry notebook that stores one paid outcome per observed grind failure.

Private notebooks are opt-in plain JSON lines. This tool suggests tactics, never runs Lean.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import permutations
import json
from pathlib import Path
try:
    from . import fallback as f
except ImportError:
    import fallback as f


@lru_cache(maxsize=2048)
def signature(target):
    return frozenset(m for m in f.motifs(target, 3) if len(m) == 3)


def order(training):
    """Rank alternatives only by BookHats grind failures."""
    counts = Counter(a for r in training if 'grind' not in r['ok'] for a in r['ok'])
    return sorted(f.BACKUPS, key=lambda a: (-counts[a], len(f.SNIPPETS.get(a, a)), a))


@lru_cache(maxsize=32768)
def overlap(t, p):
    left, right = signature(t), signature(p)
    return len(left & right), len(left | right)


def suggest(model, ranking, history, target, mode='shapes'):
    """Prefer local successes, skip locally unsuccessful tactics until exhausted."""
    first = f.predict(model, target)['action']
    candidates = [first] + [a for a in ranking if a != first]
    if set(candidates) != set(f.BACKUPS):
        raise ValueError('invalid ranking')
    seen, checked = set(), Counter()
    if mode not in ('exact', 'shapes', 'guarded'):
        raise ValueError('unknown memory policy')
    for past, a, ok in history:
        if a not in candidates or type(ok) is not bool or not isinstance(past, str):
            raise ValueError('invalid notebook entry')
        if mode == 'exact':
            if ' '.join(past.split()) != ' '.join(target.split()):
                continue
        else:
            common, total = overlap(target, past)
            # The extra evidence threshold is post-hoc. Report unguarded scores too.
            if 2 * common < total or (mode == 'guarded' and common < 9):
                continue
        seen.add(a)
        checked[a] += ok
    successes = [a for a in candidates if checked[a]]
    if successes:
        action = max(successes, key=checked.get)
    else:
        action = next((a for a in candidates if a not in seen), first)
    return dict(action=action, lean=f.SNIPPETS.get(action, action), frozen=first,
                similar_actions=[a for a in candidates if a in seen],
                similar_checks=checked[action])


def replay(model, ranking, sequence, mode='shapes', audit=True):
    """Reveal one backup label only after selection, never the alternative results."""
    history, records = [], []
    for r in sequence:
        first = 'grind' in r['ok']
        if first:
            records.append((r['kind'], True, True))
            continue
        proposal = suggest(model, ranking, history, r['target'], mode)
        action = proposal['action']
        checked = action in r['ok']
        history.append((r['target'], action, checked))
        records.append((r['kind'], checked, proposal['frozen']))
    result = dict(solved=sum(c for _, c, _ in records),
                  theorem=sum(c and kind == 'theorem' for kind, c, _ in records),
                  backup_calls=len(history))
    if audit:
        # Only after the entire sequence, compare against the frozen counterfactual.
        wins = losses = 0
        for r, (_, checked, frozen) in zip(sequence, records):
            baseline = frozen is True or frozen in r['ok']
            wins += checked and not baseline
            losses += baseline and not checked
        result.update(wins=wins, losses=losses)
    return result


def experiment():
    rows = f.load()
    train = [r for r in rows if r['file'].startswith('Book/')]
    targets = f.fresh(train, [r for r in rows if r['file'].startswith('OPN/')])
    model, ranking = f.fit(train), order(train)
    by_file = {file: sorted([r for r in targets if r['file'] == file], key=lambda r: r['line'])
               for file in sorted({r['file'] for r in targets})}
    results = dict(ranking=ranking, file_order=list(by_file))
    for name in ('exact', 'shapes', 'guarded'):
        scores = [replay(model, ranking, sum(blocks, []), name)
                  for blocks in permutations(by_file.values())]
        results[name] = dict(alphabetical=scores[0],
                             distribution={k: dict(sorted(Counter(str(s[k]) for s in scores).items()))
                                           for k in scores[0]})
    return results


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest='cmd', required=True)
    sub.add_parser('report')
    for name in ('suggest', 'record'):
        cmd = sub.add_parser(name)
        cmd.add_argument('notebook', type=Path)
        cmd.add_argument('target')
        if name == 'record':
            cmd.add_argument('action', choices=f.BACKUPS)
            cmd.add_argument('result', choices=('checked', 'miss'))
        else:
            cmd.add_argument('--mode', choices=('exact', 'shapes', 'guarded'), default='shapes')
    args = cli.parse_args()
    if args.cmd == 'report':
        result = experiment()
    elif args.cmd == 'record':
        if not args.target.strip():
            raise ValueError('missing target')
        entry = [args.target, args.action, args.result == 'checked']
        with args.notebook.open('a', encoding='utf-8') as out:
            print(json.dumps(entry, ensure_ascii=False), file=out)
        return
    else:
        model = json.loads((f.HERE/'results.json').read_text(encoding='utf-8'))['training']
        ranking = json.loads((f.HERE/'online.json').read_text(encoding='utf-8'))['ranking']
        history = []
        if args.notebook.exists():
            history = [json.loads(line) for line in args.notebook.read_text(encoding='utf-8').splitlines()]
        result = suggest(model, ranking, history, args.target, args.mode)
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
