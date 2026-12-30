import json
import unittest
from pathlib import Path
from random import Random
from collections import Counter
import numpy as np
import finite
import search
import refine
import lift
import memory
import diversity
import run
import evaluate
import extrapolate
from represent import Library, observations, exact_atom, paths, HATS, PLANES

ROOT=Path(__file__).parent/"results"


def load(name):
    return json.loads((ROOT/(name+".json")).read_text())


class Lab(unittest.TestCase):
    def test_integrity(self):
        evaluate.verify(ROOT)
        for project in finite.PROJECTS:
            rec=load(project)
            self.assertEqual(run.summarize(rec["folds"])["recursive"],rec["summary"]["recursive"])
            for fold in rec["folds"]:
                self.assertEqual(len(fold["runs"]),16)
                for entry in fold["runs"]:
                    e=entry["episodes"]["recursive"]
                    self.assertEqual(len({str(t["program"]) for t in e["trace"]}),14)
                    for h in entry.get("training",{}).values():
                        for t in h:
                            self.assertEqual(len(t["proposals"]),7)
                            self.assertEqual(t["chosen"],t["candidate"] if t["new"]>t["old"]+1e-10
                                             else t["from_policy"])

    def test_independent_reductions(self):
        for project,channels in zip(finite.PROJECTS,(HATS,PLANES)):
            rows=list(finite.generate(project))[:2]
            for r in rows: r.pop("success")
            lib=Library(project,rows)
            names=Random(39).sample(lib.nested,10)
            for i,row in enumerate(rows):
                m=row["metadata"]
                trees=[list(observations(project,m,a,True)) for a in m["actions"]]
                for name in names:
                    v=[exact_atom(name,t,channels) for t in trees]
                    a,b=min(v),max(v)
                    expected=[float((x-a)/(b-a)) if b>a else 0. for x in v]
                    z=lib.start[i]
                    np.testing.assert_allclose(expected,lib.features[name][z:z+len(v)],atol=1e-10)

    def test_novelty_without_labels(self):
        rows=list(finite.generate("book-hats"))[:10]
        lib=Library("book-hats",rows)
        panel=search.Panel(lib,rows,range(len(rows)))
        sig=diversity.signatures(lib,panel.ix,panel.counts,panel.start)
        used=panel.choices.copy()
        proposals=diversity.diverse(lib.nested,used,sig,[],99)
        for k,signs in proposals:
            for s in signs:
                self.assertNotIn(panel.score(memory.atom(k),s)[1],used)
            used.update(sig[k])

    def test_resume(self):
        rows=list(finite.generate("book-hats"))[:30]
        lib=Library("book-hats",rows)
        a,b,g,_,_=memory.split((rows,lib),0)
        def new(): return memory.start("book-hats",0,9,True)
        state=memory.advance(new(),a,b,1)
        resumed=memory.advance(json.loads(json.dumps(state)),a,b,2)
        self.assertEqual(resumed,memory.advance(new(),a,b,3))
        self.assertEqual(len({x["name"] for x in resumed["history"]}),48)
        first,h=search.train(a,b,g,157,True,1)
        nxt,k=search.train(a,b,g,157,True,1,first,1)
        self.assertEqual((nxt,h+k),search.train(a,b,g,157,True,2))

    def test_known_path_formula(self):
        rec=load("book-hats")["summary"]["consensus"]
        self.assertEqual(rec["rule"],["single","relative_step:mean:mean:min",""])
        for row in finite.generate("book-hats"):
            meta=row["metadata"]
            orient,_=paths(tuple(meta["edges"]))
            for a,label in zip(meta["actions"],row["success"]):
                def total(traversal):
                    return sum((2*t+1-len(traversal))*(1 if int(a[i])==b else -1)
                               for t,(i,b) in enumerate(traversal))
                self.assertEqual(all(total(p)>=0 for p,_ in orient),label)

    def test_live_filter(self):
        model=load("lift")
        self.assertEqual(model["base"],[["any","all"]]*3)
        self.assertEqual(model["lift"],dict(depth=2,quantifiers=["any","all"]))
        rows=list(finite.generate("noisy-w"))
        answer=lift.apply(rows,model)
        np.testing.assert_array_equal(answer,[b for r in rows for b in r["success"]])
        blind=[{k:v for k,v in r.items() if k!="success"} for r in rows[:5]]
        np.testing.assert_array_equal(lift.apply(blind,model),answer[:sum(len(r["success"]) for r in rows[:5])])
        with self.assertRaises(ValueError):
            refine.fit([dict(project="extended")])

    def test_holdout(self):
        outcomes=load("unseen-scores")
        self.assertEqual(len(outcomes["graphs"]),24)
        self.assertEqual(len({finite.hat_key(g) for g in outcomes["graphs"]}),24)
        self.assertTrue(all(len(g)==10 for g in outcomes["graphs"]))
        self.assertEqual(outcomes["valid"],48)
        for row in load("unseen-rules"):
            for arm in ["fixed","uniform","recursive"]:
                self.assertEqual(len(row[arm]["attempts"]),14)
                self.assertEqual(row[arm]["winner"],max(range(14),key=lambda i:
                                 round(row[arm]["attempts"][i]["fit"],12)))
        self.assertEqual(load("stress")["counts"]["actions"],853504)
        self.assertEqual(load("evaluation")["extended"]["filters"]["lifted"]["perfect"],119)


if __name__=="__main__": unittest.main()
