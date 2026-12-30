"""Bounded synthesis of ranking rules and representations of search history.

Controllers and mathematical rules use the same three reduction slots.
A proposal is never scored on unobserved rewards. A cached evaluation is
charged exactly as a fresh one. No dynamic execution of generated source.
"""
from random import Random
from statistics import fmean
from functools import lru_cache
import numpy as np
from represent import REDUCE, PAIR, scalar

HISTORY=("success","gain","failure","unseen","recent")
RANDOM="random"
PARENT="parent"
BUDGET=14
OUTER=7
GUIDES=3
GATES=4
MENU=10


def fresh(rng,channels):
    return ":".join([rng.choice(channels)]+[rng.choice(REDUCE) for _ in range(3)])


def fill(rng,stem,channels):
    """Induce a one-hole template, then fill the slot with a different token."""
    seq=stem.split(":")
    if len(seq)!=4: raise ValueError(stem)
    h=rng.randrange(4)
    template=seq.copy()
    template[h]="?"
    seq[h]=rng.choice([x for x in (REDUCE if h else channels) if x!=seq[h]])
    return ":".join(seq),":".join(template)


def make_rule(rng,lib,history,raw,macros):
    def atom():
        if raw or rng.random()<.2: return rng.choice(lib.names)
        return rng.choice(lib.nested)
    if history and macros and rng.random()<.5:
        # The type and fixed tokens come from a paid parent. The generated
        # rewrite can keep a whole left branch and replace its right-hand input.
        origin=rng.choice(history)
        op,a,b=origin
        if b and rng.random()<.5:
            return (op,a,atom()),origin,(op,a,"?")
        if ":" in a and rng.random()<.67:
            child,t=fill(rng,a,lib.inputs)
            return (op,child,b),origin,(op,t,b)
        return (rng.choice(PAIR),a,atom()),origin,("?",a,"?")
    if rng.random()<.52:
        return ("single",atom(),""),None,None
    return (rng.choice(PAIR),atom(),atom()),None,None


def make_policy(rng,history):
    if history and rng.random()<.5:
        parent=rng.choice(history)
        if parent!=RANDOM:
            x,t=fill(rng,parent,HISTORY)
            return x,parent,t
    return fresh(rng,HISTORY),None,None


@lru_cache(maxsize=65536)
def blocks(rule):
    # Compare constituent tokens at the same address. An absent branch
    # contributes no token. Controllers separate their channel and reductions.
    if isinstance(rule,str):
        p=rule.split(":")
        return ((p[0],),tuple(p[1:])) if len(p)>1 else ((p[0],),)
    return tuple(tuple(p.split(":")) for p in rule if p)


def rank(policy,options,history,scores):
    if policy==RANDOM or not history: return [0.]*len(options)
    if policy==PARENT: return [scores.get(parent,0.) for _,parent,_ in options]
    channel,i,m,o=policy.split(":")
    rewards=[scores[h] for h in history]
    n=len(history)
    if channel=="gain":
        v=[r-max(rewards[:k],default=0.) for k,r in enumerate(rewards)]
    elif channel=="failure": v=[r-1 for r in rewards]
    elif channel=="recent": v=[(k+1)/n for k in range(n)]
    elif channel=="unseen": v=[1.]*n
    elif channel=="success": v=rewards
    else: raise ValueError(channel)
    # Tensor coordinates: block, token position, earlier experiment.
    # Reduce the experiment axis once per token, then position, then block.
    index={}
    for k,h in enumerate(history):
        for b,block in enumerate(blocks(h)):
            for j,t in enumerate(block):
                key=(b,j,t)
                if key not in index: index[key]=[0.]*n
                index[key][k]=v[k]
    if channel=="unseen":
        token={k:scalar(i,[1-a for a in arr]) for k,arr in index.items()}
        default=scalar(i,[1.]*n)
    else:
        token={k:scalar(i,arr) for k,arr in index.items()}
        default=0.
    def fold(rule):
        return scalar(o,[scalar(m,[token.get((b,j,t),default) for j,t in enumerate(block)])
                         for b,block in enumerate(blocks(rule))])
    return [fold(r) for r,_,_ in options]


def search(policy,generate,evaluate,budget,seed,first=None):
    rng=Random(seed)
    scores,trace,history={ },[],[]
    for step in range(budget):
        if step==0 and first is not None:
            chosen,parent,t=first,None,None
        else:
            menu={}
            for _ in range(100):
                option=generate(rng,history)
                rule=option[0]
                if rule not in scores: menu[rule]=option
                if len(menu)==MENU: break
            if not menu: raise RuntimeError("empty edit set")
            opts=list(menu.values())
            ranks=rank(policy,opts,history,scores)
            top=max(ranks)
            chosen,parent,t=rng.choice([v for v,q in zip(opts,ranks) if q>=top-1e-12])
        reward=float(evaluate(chosen))
        if not 0<=reward<=1: raise ValueError("invalid reward")
        scores[chosen]=reward
        history.append(chosen)
        trace.append(dict(program=chosen,parent=parent,template=t,score=reward))
    return max(history,key=lambda h:round(scores[h],12)),trace


def rotate(rows,fold):
    keys=sorted(r["family"] for r in rows)
    if len(set(keys))!=len(rows): raise ValueError("noncanonical input")
    Random(72351).shuffle(keys)
    d={k:(i-fold)%5 for i,k in enumerate(keys)}
    return [[i for i,r in enumerate(rows) if d[r["family"]]==j] for j in range(5)]


def credit(values,y,counts,start):
    top=values>=np.maximum.reduceat(values,start).repeat(counts)-1e-10
    return np.add.reduceat(top*y,start)/np.add.reduceat(top.astype(int),start),top


class Panel:
    """A single split. Only the fitting panel is passed to the proposal loop."""
    def __init__(self,lib,rows,index):
        self.lib=lib
        self.ix=np.concatenate([np.arange(lib.start[i],lib.start[i]+lib.counts[i]) for i in index])
        self.counts=lib.counts[index]
        self.start=np.cumsum(np.r_[0,self.counts[:-1]])
        self.y=np.array([float(v) for i in index for v in rows[i]["success"]])
        self.cache={}
        self.atoms=[("single",name,"") for name in lib.names]
        self.raw={ (a,s):self.score(a,s) for a in self.atoms for s in (-1,1)}
        self.choices={v[1] for v in self.raw.values()}
        self.best=max(self.raw,key=lambda t:self.raw[t][0])
        self.bar=self.raw[self.best][0]

    def score(self,rule,sign):
        key=rule,sign
        if key not in self.cache:
            x=self.lib.score(rule)[self.ix]
            hits,t=credit(sign*x,self.y,self.counts,self.start)
            self.cache[key]=float(hits.mean()),np.packbits(t).tobytes()
        return self.cache[key]

    def fit(self,rule):
        return max((self.score(rule,s)[0],s) for s in (1,-1))


def invent(fit,policy,seed,raw=False,macros=True,budget=BUDGET):
    def draw(rng,h): return make_rule(rng,fit.lib,h,raw,macros)
    winner,log=search(policy,draw,lambda h:fit.fit(h)[0],budget,seed)
    for trial in log:
        rule=trial["program"]
        sign=fit.fit(rule)[1]
        trial.update(sign=sign,novel=fit.score(rule,sign)[1] not in fit.choices)
    return winner,fit.fit(winner)[1],log


def inspect(run,assess):
    winner,s,log=run
    hits=[]
    for k,t in enumerate(log):
        if t["novel"] and assess.score(t["program"],t["sign"])[0]>assess.bar+1e-10:
            hits.append(k+1)
    return dict(winner=winner,sign=s,accuracy=assess.score(winner,s)[0],
                found=bool(hits),hits=hits,selected=any(log[k-1]["program"]==winner for k in hits))


def train(fit,guide,gate,seed,recursive,rounds=3,initial=RANDOM,start=0):
    current=initial
    history=[]
    for g in range(start,start+rounds):
        base=seed+g*1000
        def quality(policy,judge,offset,count):
            results=[inspect(invent(fit,policy,base+offset+k),judge) for k in range(count)]
            return fmean((r["found"]+r["accuracy"])/2 for r in results)
        def merit(policy): return quality(policy,guide,10,GUIDES)
        successor,trace=search(current if recursive else RANDOM,make_policy,merit,
                               OUTER,base,first=current)
        old=quality(current,gate,30,GATES)
        new=quality(successor,gate,30,GATES)
        parent=current
        if new>old+1e-10: current=successor
        history.append(dict(round=g+1,from_policy=parent,candidate=successor,
                            old=old,new=new,chosen=current,proposals=trace))
    return current,history
