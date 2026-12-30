"""Probe the initial goal at theorem and local 'have' proof sites in pinned Lean files."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import re, json, os, subprocess, sys

DECL = re.compile(r"^(?:@\[.*?\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:lemma|theorem)\s+([^\s:(]+)")
RHS = re.compile(r":=\s*by\b")
OUT = Path('measured')
WORK = Path('.lake/measured')


REVISION = '6a828dfe2e2e74ac70c5ae5bb6412553767d1599'
PROJECT_DIGEST = '5b85b6eae70f4c48b8bafaba19b39faaf37f3d2fe235926d10addb70d1f41cd1'
BOOK = 'papers/book-hats/BookHats/lean/'
OPN = 'papers/odd-perfect-numbers/13-Gemini-Synthesis/lean/'
IMPORTS = """import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
"""


def project(root):
    """Prepare the exact source adaptation used by the offline measurements."""
    filenames = ['Book.lean', 'lakefile.toml', 'lean-toolchain', 'lake-manifest.json']
    filenames += ['Book/' + p.name for p in (root / BOOK / 'Book').glob('*.lean')]
    files = {name: (root / BOOK / name).read_bytes() for name in filenames}
    for name in ['BalancedD12AndR2Surplus', 'CycleRank73c', 'SplitRowAndMod420',
                 'Wall3AnchorAndLadder', 'Wall3R2AndSubpolyBridge']:
        src = (root / OPN / (name + '.lean')).read_text(encoding='utf-8')
        imports = IMPORTS
        if name == 'CycleRank73c':
            imports = 'import Mathlib.Data.ZMod.Basic\nimport Mathlib.Data.Nat.Prime.Basic\n' + imports
        files['OPN/' + name + '.lean'] = (imports + src.split('\n', 1)[1] + '\n').encode()
    files['Triangle/Completion.lean'] = (root/'papers/recursive-sac/lean/Completion.lean').read_bytes()
    noisy = (root/'papers/binary-triangle/noisy-w/release/palomar/Solution.lean').read_text(encoding='utf-8')
    noisy = noisy.replace('module\npublic import Std', 'import Std').replace('public section', 'section')
    for symbol in ['CommRing K', 'Semiring.mul_assoc', 'OrderedRing K', 'OrderedRing.sq_nonneg']:
        noisy = noisy.replace(symbol, 'Lean.Grind.' + symbol)
    for symbol in ['LawfulOrderLT K', 'IsLinearOrder K']:
        noisy = noisy.replace(symbol, 'Std.' + symbol)
    files['Triangle/NoisyW.lean'] = noisy.encode()
    return files


def prepare(root, dest):
    from hashlib import sha256
    files = project(root)
    digest = sha256()
    for name, body in sorted(files.items()):
        digest.update(name.encode() + b'\0' + body + b'\0')
    if digest.hexdigest() != PROJECT_DIGEST:
        raise ValueError('source mismatch, expected unmodified revision ' + REVISION)
    dest.mkdir()
    for name, body in files.items():
        path = dest/name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(body)
    for name in ('Probe.lean', 'collect.py'):
        (dest/name).write_bytes(Path(__file__).with_name(name).read_bytes())


def inject(path):
    lines = path.read_text().splitlines()
    last_import = max([i for i,s in enumerate(lines) if s.startswith('import ')]+[-1])
    out = ['import Probe']
    sites = {}
    parent, awaiting = None,False
    for i,s in enumerate(lines):
        if i == last_import+1:
            out += ['set_option maxHeartbeats 90000000','set_option linter.unusedTactic false']
        s = re.sub(r'set_option maxHeartbeats [0-9]+', 'set_option maxHeartbeats 90000000',s)
        m = DECL.match(s)
        if m:
            parent,awaiting = m[1],True
        code = s.split('--',1)[0].rstrip()
        kind = None
        rhs = RHS.search(code)
        if awaiting and ':=' in code:
            if rhs and code.index(':=')==rhs.start(): kind='theorem'
            awaiting = False
        elif parent and re.match(r'^\s*(?:·\s*)?have\s+',code) and rhs and code.index(':=')==rhs.start():
            kind='local'
        if kind:
            n = i+1
            if code[rhs.end():].strip():
                s = s[:rhs.end()] + f' hhprobe {n};' + s[rhs.end():]
            else:
                nxt = next(v for v in lines[i+1:] if v.strip() and not v.strip().startswith('--'))
                indent = len(nxt)-len(nxt.lstrip())
                s += '\n'+' '*indent+f'hhprobe {n}'
            sites[n]=dict(kind=kind,parent=parent,file=str(path))
        out.append(s)
    return '\n'.join(out)+'\n',sites


def probe(path):
    name = path.parent.name+'-'+path.stem
    capture = OUT/(name+'.jsonl')
    code, sites = inject(path)
    if not sites: return
    task = WORK/(name+'.lean')
    task.write_text(code)
    proc = subprocess.run(['lean','-j2','-DElab.async=false','--json',str(task)],capture_output=True,text=True,timeout=540)
    result = {}
    errors = []
    for line in proc.stdout.splitlines():
        try: msg = json.loads(line)
        except ValueError: continue
        data = msg.get('data','')
        if msg['severity']=='error' or 'declaration uses ' + "'sorry'" in data: errors.append(msg)
        if data.startswith('HHRECORD '):
            row = json.loads(data.removeprefix('HHRECORD '))
            num = row['line']
            if num in result and row['target']!=result[num]['target']: raise ValueError((name,num))
            if len(row['trials'])!=14: raise ValueError('incomplete matrix')
            result[num] = {**row, **sites[num]}
    if proc.returncode or errors:
        task.with_suffix('.log').write_text(proc.stdout+'\n'+proc.stderr)
        print('FAILED',name,proc.returncode,[(e['pos'],e['data'][:170]) for e in errors[:3]],proc.stderr[:160],flush=True)
        return False
    capture.write_text(''.join(json.dumps(result[k],ensure_ascii=False,sort_keys=True)+'\n' for k in sorted(result)))
    print(name, len(sites),len(result),sum('checked' in r['trials'].values() for r in result.values()),flush=True)
    return True


if __name__=='__main__':
    if len(sys.argv) == 4 and sys.argv[1] == 'prepare':
        prepare(Path(sys.argv[2]), Path(sys.argv[3]))
        sys.exit(0)
    if len(sys.argv) > 1 and sys.argv[1] == 'prepare':
        sys.exit('Usage: python3 collect.py prepare <source tree> <new directory>')
    OUT.mkdir(exist_ok=True)
    WORK.mkdir(exist_ok=True,parents=True)
    paths = [Path(p) for p in sys.argv[1:]] if sys.argv[1:] else sorted([*Path('Book').glob('*.lean'),*Path('OPN').glob('*.lean'),*Path('Triangle').glob('*.lean')])
    with ThreadPoolExecutor(int(os.environ.get('HH_JOBS',3))) as pool:
        ok = list(pool.map(probe,paths))
    if False in ok: raise SystemExit(1)
