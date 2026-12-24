"""Independent finite checks for MathSlop 4e945c99fe. Python 3.10+, stdlib only.

Run with python3 OPN-82-checks.py /path/to/MathSlop
The certificate replay implements the decisions independently from the Lean code.
This is neither Lean kernel replay nor a proof of general arithmetic lemmas.
"""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from math import isqrt, prod
import ast, re, sys, hashlib


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def sigma(p, a):
    return (p**(a+1)-1)//(p-1)


def path(p):
    return F(p, p-1)*F(p*p+p,p*p+p-1)


def check_certificate(src):
    lines = src.splitlines()
    rows, qs = {}, {}
    for s in lines:
        m = re.fullmatch(r'  \| (\d+), (\d+) => some ⟨(true|false), (\[.*\]), (\d+)⟩',s)
        if m:
            p,a,t,f,d = m.groups()
            p,a,d = map(int,(p,a,d))
            f = ast.literal_eval(f)
            value = sigma(p,a)
            assert prime(p) and a in (2,4) and (p,a) not in rows
            assert len(dict(f)) == len(f)
            assert all(prime(q) and j >= 1 and value % q**j == 0 for q,j in f)
            if t == 'true':
                assert prime(value) and f == [(value,1)]
            else:
                assert 1 < d < value and value % d == 0
            rows[p,a] = (t == 'true', f)
        m = re.fullmatch(r'  \| (\d+) => some (\[.*\])',s)
        if m:
            p = int(m[1])
            f = ast.literal_eval(m[2])
            assert p not in qs and len(dict(f)) == len(f)
            assert all(prime(q) and q >= 3 and j >= 1 and (p+1)%q**j == 0 for q,j in f)
            qs[p] = f
    def values(name):
        s = next(l for l in lines if l.startswith('def '+name+' '))
        return ast.literal_eval(s.split(':=')[1].strip())
    free = set(values('predFreeList24'))
    primes = values('oddPrimesList421')
    assert primes == [p for p in range(3,422) if prime(p)]
    assert max(free) <= 421
    assert not free.intersection(sigma(p,a) for p in primes for a in [2,4])
    assert [(p,a) for p in range(3,32) for a in (2,4) if sigma(p,a)==31] == [(5,2)]
    tree = src.split('def bsplit24Cert : Cert24 :=',1)[1].split('set_option',1)[0]
    lex = re.compile(r'\.[a-zA-Z]+|\d+|some|none|[()]')
    assert not lex.sub('',tree).strip()
    tok = iter(lex.findall(tree))
    def read():
        tag = next(tok)
        if tag == '(':
            node = read()
            assert next(tok) == ')'
            return node
        if tag == 'none': return None
        if tag == 'some': return read()
        if tag in ['.leafLB','.leafUB','.leafComp']: return (tag,)
        p = int(next(tok))
        return (tag,p) + tuple(read() for _ in range({'.brInOut':2,'.brRole':5,'.leafCol':0}[tag]))
    root = read()
    assert next(tok,None) is None
    counts = Counter()
    def walk(node, inside, outside, paid, pure_to, splits, euler):
        assert node is not None
        tag = node[0]
        counts[tag] += 1
        if tag == '.brInOut':
            _,p,i,o = node
            assert p not in inside and p not in outside and prime(p)
            walk(i,inside|{p:0},outside,paid,pure_to,splits,euler)
            walk(o,inside,outside|{p},paid,pure_to,splits,euler)
        elif tag == '.brRole':
            _,p,*children = node
            assert inside[p] == 0
            for role,child in zip((2,4,1,5,9),children):
                Q = role not in (2,4)
                if Q:
                    if euler or p%4 != 1 or ((p>13) != (role==9)): continue
                    if role==1 and paid[p]>1: continue
                    factors = qs[p]
                    pure = False
                else:
                    if paid[p]>role: continue
                    pure, factors = rows[p,role]
                    if not pure and splits >= 3: continue
                ff = dict(factors)
                if outside.intersection(ff): continue
                now = dict.fromkeys(ff,0)|inside|{p:role}
                walk(child,now,outside,paid+Counter(ff),pure_to.union(ff) if pure else pure_to,
                     splits+int(not Q and not pure),euler or Q)
        elif tag == '.leafCol':
            p = node[1]
            assert inside[p] in (1,2,4) and paid[p]>inside[p]
        elif tag == '.leafLB':
            def lower(p,a):
                if a==0: a=1 if not euler and p%4==1 else 2
                if a==9: a=1
                return F(sigma(p,a),p**a)
            assert prod(lower(p,a) for p,a in inside.items()) > 2
        elif tag in ('.leafUB','.leafComp'):
            heads = len((inside.keys()-pure_to) & (free|({31} if 5 in outside or inside.get(5) in (4,1,5,9) else set())))
            if tag=='.leafComp':
                assert max(heads,splits+euler)>4
                return
            avail = [p for p in primes if p not in inside and p not in outside][:max(0,4-heads)]
            assert len(avail)==max(0,4-heads)
            def upper(p,a):
                if a==0: return path(p)
                if a in (5,9): return F(p,p-1)
                return F(sigma(p,a),p**a)
            assert prod(upper(p,a) for p,a in inside.items())*prod(map(path,avail)) < 2
        else:
            raise ValueError(tag)
    walk(root,{},set(),Counter(),set(),0,False)
    assert sum(counts.values()) == 607 == tree.count('.')
    print('Checkable rows, Euler entries, prime-valued rows:',len(rows),len(qs),sum(t for t,f in rows.values()))
    print('Certificate replay passed:',dict(sorted(counts.items())), 'total',sum(counts.values()))


def source_checks(base, v79):
    d = base/'lean/OddPerfect/Paper'
    src = {p.name:p for p in [*(base/'lean').glob('*.lean'),*d.glob('*.lean'),v79]}
    lines = {k:p.read_text().splitlines() for k,p in src.items()}
    assert len(lines) == 25 and sum(map(len,lines.values())) == 12404
    assert sum(len(ll) for k,ll in lines.items() if k.startswith('BSplit24'))==2606
    names = []
    for k,ll in lines.items():
        for s in ll:
            if s.startswith('import OddPerfect.Paper.'): assert s.split('.')[-1]+'.lean' in src
            if s.startswith('#print axioms '): names.append(s.split()[2])
    assert len(names)==345 and len(set(n.split('.')[-1] for n in names))==342
    receipt = (base/'lean/COLAB-AUDIT-RECEIPT.log').read_text()
    found = re.findall(r"PaperAudit\.lean:(\d+):0: '([^']+)' depends on axioms: \[([^\]]*)\]",receipt)
    assert len(found)==88 and len(set(n for i,n,a in found))==88
    for i,n,a in found:
        assert lines['PaperAudit.lean'][int(i)-1]=='#print axioms '+n
        assert set(a.split(', ')) <= {'propext','Classical.choice','Quot.sound'}
    print('25 resolved Lean modules, 12404 lines, 342 unique audit names, 88 receipt entries matched.')
    c=(d/'BSplit24Cert.lean').read_bytes()
    assert hashlib.sha256(c).hexdigest()=='859612b2e928af9809ac44f8fff68af437a8c4cbec19ae04a1e4f3fa5c0ce80a'
    check_certificate(c.decode())


def numerical():
    h = (3,4)
    e = ((0,2),(0,0))
    d = (4,2)
    qo,qi = (4,8),(12,0)
    assert all(sum(e[i][j]*h[j] for j in range(2))+qo[i]==d[i]*h[i] for i in range(2))
    assert all(sum(e[i][j]*h[j] for i in range(2))+qi[j]==d[j]*h[j] for j in range(2))
    def step(E,mask):
        return tuple(-h[j]+sum(max(0,e[i][j]*h[j]+E[i]) for i in range(2) if not mask or e[i][j]) for j in range(2))
    E1 = step((-3,-4),False)
    assert E1 == (-3,1) == step((-3,-4),True)
    assert step(E1,False)==(-2,2) and step(E1,True)==E1
    print('At cap 1/4, all-pairs second step',step(E1,False),'and edge-only step',step(E1,True))
    assert all((4*x**3+3*x**2+2*x+1)%3 for x in range(3))
    count=0
    for x in range(5,100,2):
        for y in range(3,x,2):
            for a in range(4,40,2):
                D = (a-1)*(x-1)*y-(a+1)
                assert 0 < D < x**(a-1)
                for w in (7,17,31):
                    n=5
                    assert (pow(1+w,(a+1)*n,w*w)-pow(1+(x-1)*w*y,(a-1)*n,w*w)+n*D*w)%(w*w)==0
                count+=1
    for c in range(1,1001):
        assert 4*c+14*(3*c-2)==46*c-28
        assert 4*c+12*(3*c-2)==40*c-24
    print('LR size tests',count,'and three first-order expansions per test. Counting identity tests 1000.')


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run with assertions enabled')
    base = Path(sys.argv[1])/'papers/odd-perfect-numbers'
    source_checks(base/'13-Gemini-Synthesis',base/'lean/transfer/src/MultiplierTransferOddPerfectV79.lean')
    numerical()
