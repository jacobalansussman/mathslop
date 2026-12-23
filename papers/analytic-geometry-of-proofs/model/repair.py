"""Unknown Note 2 law with at most one bad input and shared ceiling five."""
from itertools import product
from functools import cache
from structure import check,blocks,rank
from note2 import predict,discover
from examples import reference,uniform


@cache
def paths(H):
    return ('',)+tuple(a+b for a in 'LR' for b in paths(H-1)) if H else ()


def bits(H,w):
    return ''.join('1' if p in w else '0' for p in paths(H))


def positions(H,word):
    return frozenset(p for p,x in zip(paths(H),word) if x=='1')


def repair(H,read):
    check(H>=5)
    asked={}
    def ask(word):
        if word not in asked:
            asked[word]=read(word)
        return asked[word]

    def protected(w):
        word=bits(H,w)
        if len(blocks(word)[2])==1:
            p=next(p for p in paths(H) if len(p)==H-2 and not ({p,p+'L',p+'R'}&w))
            word=bits(H,w|{p})
        check(len(blocks(word)[2])>1)
        return ask(word)
    clean,audit,_=discover(H,protected)
    clean_queries=len(asked)
    # The learned 4-bit linear messages need not use the teacher's coordinates.
    # Quotient tests below use only their ranks.
    a=[''.join(u) for u in product('01',repeat=3)]
    values={w:predict({2:clean[2]},positions(2,w)) for w in a}
    check(rank(values.values())==4)
    edits={}
    suspects=0
    for x,y in product(a,a):
        if len({x,y})+rank(v for w,v in values.items() if w not in (x,y))-4>1:
            continue
        for b in '01':
            for top in product('01',repeat=H-3):
                w=b+x+y
                for t in top:
                    w=t+w+w
                suspects+=1
                y0=predict(clean,positions(H,w))
                z=ask(w)
                if z!=y0:
                    check(z^y0==1)
                    edits[w]=z
    check(suspects==7*(1<<H) and len(edits)<=1)
    def evaluate(word):
        if word in edits:
            return edits[word]
        return predict(clean,positions(H,word))
    return evaluate,dict(suspects=suspects,protected_queries=clean_queries,
                    original_queries=audit['queries'],total=len(asked),width=4+len(edits),
                    changed_word=next(iter(edits),None))


def trials():
    import json
    from pathlib import Path
    results=[]
    for H in (5,8):
        P=reference(H)
        for bad in (None,'1'*((1<<H)-1),'0'*((1<<H)-1)):
            def read(w):
                return P.run(w)^int(w==bad)
            predict_goal,info=repair(H,read)
            check(info['changed_word']==bad)
            for w in ['1'*((1<<H)-1),'0'*((1<<H)-1),uniform(H,'0000111')]:
                check(predict_goal(w)==read(w))
            results.append(dict(H=H,**info))
    Path('repair.json').write_text(json.dumps(results,indent=2)+'\n')
    print([(s['H'],s['width'],s['total']) for s in results])


if __name__=='__main__':
    trials()
