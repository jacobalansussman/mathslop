"""Learn short decisions for a single backup tactic on a fresh copy of a failed Lean goal."""
import argparse
from functools import lru_cache
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
DATA = HERE / 'attempts.jsonl'
SNIPPETS = {
    'constructor_simp': 'constructor <;> simp_all',
    'intro_omega': 'intros; omega',
}
ACTIONS = tuple(sorted('''assumption rfl decide simp simp_all positivity omega linarith
                     nlinarith norm_num ring grind intro_omega constructor_simp'''.split()))
BACKUPS = tuple(a for a in ACTIONS if a != 'grind')
CODES = {'checked': '+', 'miss': '-', 'open': '?', 'budget': '!'}
MAX_SPAN = 5


def load(path=DATA):
    """One line per goal. Columns are intentionally kept out of the scoring interface."""
    rows, seen = [], set()
    for line in Path(path).read_text(encoding='utf-8').splitlines():
        file, number, kind, target, codes = json.loads(line)
        if len(codes) != len(ACTIONS) or set(codes) - set(CODES.values()):
            raise ValueError('malformed tactic vector')
        if kind not in ('local', 'theorem') or not target.strip() or (file, number) in seen:
            raise ValueError('malformed or repeated proof site')
        seen.add((file, number))
        rows.append(dict(file=file, line=number, kind=kind, target=target,
                         ok=frozenset(a for a, c in zip(ACTIONS, codes) if c == '+')))
    if not rows:
        raise ValueError('empty dataset')
    return rows


def pack(directory):
    """Rebuild the compact records from the original measurement directory."""
    for path in sorted(Path(directory).glob('*.jsonl')):
        for line in path.read_text(encoding='utf-8').splitlines():
            r = json.loads(line)
            if sorted(r['trials']) != list(ACTIONS):
                raise ValueError('incomplete or incompatible action menu')
            codes = ''.join(CODES[r['trials'][a]] for a in ACTIONS)
            print(json.dumps([r['file'], r['line'], r['kind'], r['target'], codes],
                             ensure_ascii=False, separators=(',', ':')))


@lru_cache(maxsize=2048)
def motifs(target, span):
    """Recurring shapes, invariant under consistent renaming of ordinary identifiers.

    A token's variable binding is local to a window. X0 = X0 and X0 = X1 are distinct.
    This is a lexical approximation over Lean's pretty-printer, not a Lean parser.
    """
    words = ['START'] + re.findall(r"[\w']+|[^\s]", target) + ['END']
    shapes = set()
    for i in range(len(words)):
        ids, window = {}, []
        for w in words[i:i+span]:
            if w.isdecimal():
                w = 'N'
            elif w not in ('true', 'false', 'START', 'END') and re.match(r"[\w']", w):
                w = ids.setdefault(w, f'X{len(ids)}')
            window.append(w)
            shapes.add(tuple(window))
    return frozenset(shapes)


def fit(rows, span=MAX_SPAN):
    """Greedily split on learned target motifs, rewarding only additional checked goals."""
    residual = [r for r in rows if 'grind' not in r['ok']]
    if not residual:
        raise ValueError('no failed grind attempts for fitting')
    # Masks index training failures only. Files, line numbers and kinds are never features.
    solved = {a: 0 for a in BACKUPS}
    present = {}
    for i, r in enumerate(residual):
        for a in r['ok']:
            solved[a] |= 1 << i
        for motif in motifs(r['target'], span):
            present[motif] = present.get(motif, 0) | (1 << i)
    support = sorted(((m, v) for m, v in present.items() if v.bit_count() >= 4),
                     key=lambda item: (len(item[0]), item[0]))

    def best(mask):
        return min((-(success & mask).bit_count(), len(SNIPPETS.get(a, a)), a)
                   for a, success in solved.items())

    def tree(mask, depth):
        neg, _, action = best(mask)
        node = dict(n=mask.bit_count(), fallback=action, hits=-neg)
        if depth == 3:
            return node
        winner, gain = None, 1
        for motif, v in support:
            positive, negative = mask & v, mask & ~v
            if min(positive.bit_count(), negative.bit_count()) < 4:
                continue
            improvement = neg - best(positive)[0] - best(negative)[0]
            if improvement > gain:
                winner, gain = (motif, positive, negative), improvement
        if winner:
            motif, yes, no = winner
            node.update(motif=list(motif), gain=gain, yes=tree(yes, depth+1), no=tree(no, depth+1))
        return node

    return dict(span=span, retained_motifs=len(support), tree=tree((1 << len(residual)) - 1, 0))


def predict(model, target):
    """Input is just a pretty-printed proposition, e.g. '3 * x ≤ x ^ 2'."""
    node, trace = model['tree'], []
    features = motifs(target, model['span'])
    while 'motif' in node:
        matched = tuple(node['motif']) in features
        trace.append(dict(motif=node['motif'], matched=matched))
        node = node['yes' if matched else 'no']
    a = node['fallback']
    if a not in BACKUPS:
        raise ValueError('unknown tactic')
    return dict(action=a, lean=SNIPPETS.get(a, a), trace=trace,
                training_hits=node['hits'], training_sites=node['n'])


def fresh(train, test):
    """Keep only targets absent from the fitting corpus, modulo whitespace."""
    known = {' '.join(r['target'].split()) for r in train}
    return [r for r in test if ' '.join(r['target'].split()) not in known]


def evaluate(train, test):
    """Train before consulting any evaluation outcomes. Blank hypotheses are intentional."""
    full, single = fit(train), fit(train, 1)
    fixed = full['tree']['fallback']
    compare = {
        'fixed': lambda t: fixed,
        'unigram': lambda t: predict(single, t)['action'],
        'hand': lambda t: 'rfl' if '=' in t else 'nlinarith',
        'learned': lambda t: predict(full, t)['action'],
    }
    targets = fresh(train, test)
    records = []
    for r in targets:
        feature = r['target']
        actions = {key: policy(feature) for key, policy in compare.items()}
        first = 'grind' in r['ok']
        records.append(dict(file=r['file'], line=r['line'], kind=r['kind'],
                            grind=first, ceiling=bool(r['ok']),
                            **{k: first or a in r['ok'] for k, a in actions.items()}))
    return records


def summarize(records):
    def subset(part):
        totals = {a: sum(r[a] for r in part) for a in
                  ['grind', 'fixed', 'unigram', 'hand', 'learned', 'ceiling']}
        return dict(sites=len(part), **totals,
                    wins=sum(r['learned'] and not r['fixed'] for r in part),
                    losses=sum(r['fixed'] and not r['learned'] for r in part))
    return {k: subset([r for r in records if k == 'all' or r['kind'] == k])
            for k in ('all', 'theorem', 'local')}


def by_module(rows):
    out = []
    for file in sorted({r['file'] for r in rows}):
        train = [r for r in rows if r['file'] != file]
        test = [r for r in rows if r['file'] == file]
        out.extend(evaluate(train, test))
    return out


def experiment(rows):
    book, opn, tri = [[r for r in rows if r['file'].startswith(f'{group}/')]
                      for group in ('Book', 'OPN', 'Triangle')]
    if len(book) + len(opn) + len(tri) != len(rows):
        raise ValueError('unexpected source family')
    opn_results = evaluate(book, opn)
    return dict(training=fit(book), single_token=fit(book, 1),
                book_to_opn=summarize(opn_results),
                book_to_triangle=summarize(evaluate(book, tri)),
                book_held_module=summarize(by_module(book)),
                opn_held_module=summarize(by_module(opn)),
                opn_transfer_by_file={f: summarize([r for r in opn_results if r['file'] == f])['all']
                                      for f in sorted({r['file'] for r in opn})},
                opn_extra_checks=[(r['file'], r['line']) for r in opn_results
                                  if r['learned'] and not r['grind']])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest='cmd', required=True)
    sub.add_parser('report')
    sub.add_parser('pack').add_argument('directory', type=Path)
    sub.add_parser('fit').add_argument('records', type=Path, help='training records only')
    suggest = sub.add_parser('suggest')
    suggest.add_argument('target')
    suggest.add_argument('--model', type=Path)
    args = cli.parse_args()
    if args.cmd == 'pack':
        return pack(args.directory)
    if args.cmd == 'fit':
        result = fit(load(args.records))
    elif args.cmd == 'report':
        result = experiment(load())
    else:
        if args.model:
            model = json.loads(args.model.read_text(encoding='utf-8'))
        else:
            model = json.loads((HERE/'results.json').read_text(encoding='utf-8'))['training']
        result = predict(model, args.target)
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
