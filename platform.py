"""Prepare Prove2Me source and payloads from the platform's Lean-extracted facts.
Run inside the environment produced by stage-prove2me.sh. No network submission.
"""
import base64
import json
from pathlib import Path as P
import subprocess as sp
import zipfile

meta = json.loads(P("nodes.json").read_text())
rev = "0df444a360eaa60ab8c11dca51a86af692955474"
tags = ["schmidt-routes", "linear-algebra", "quantum-information"]
url = "https://github.com/jacobalansussman/mathslop/blob/2de26d392f0b0dd14a295be923ba51b450c9ee5b/Solution.lean"
src = P("SchmidtRoutes.lean").read_bytes()
G = [json.loads(x) for x in P("decl_graph.jsonl").read_text().splitlines()]
S = [json.loads(x) for x in P("sketch_info.jsonl").read_text().splitlines() if x.lstrip().startswith("{")]
byname = {g["name"]: g for g in G}
decls = [s for s in S if s["kind"] == "decl"]
refs = [s for s in S if s["kind"] == "ref"]
pub = sorted((g for g in G if not g["isPrivate"]), key=lambda g:g["startLine"])
assert set(meta) == {g["userName"].split(".")[-1] for g in pub if g["kind"]=="theorem"}
assert [g["name"] for g in pub if g["kind"]=="def"] == ["SchmidtRoutes.copies"]
def locate(g):
    d, = [s for s in decls if s["declStart"]["line"]<=g["startLine"]<=s["declEnd"]["line"]]
    return d
def piece(a,b):
    return src[a["offset"]:b["offset"]].decode()
def origin(g):
    return url + "#L%d-L%d"%(g["startLine"], g["endLine"])
def dump(name,obj):
    P(name).write_text(json.dumps(obj,ensure_ascii=False,indent=2)+"\n")
def save(module,body):
    p=P(module.replace(".","/")+".lean")
    p.parent.mkdir(exist_ok=True)
    p.write_text(body)
    return p
def dependency_closure(g):
    seen=set()
    def walk(name):
        if name in seen: return
        seen.add(name)
        h=byname[name]
        if h["isPrivate"]:
            assert h["startLine"]==0
            for n in h["typeDeps"]+h["valueDeps"]: walk(n)
    for n in g["typeDeps"]+g["valueDeps"]: walk(n)
    return sorted(n for n in seen if not byname[n]["isPrivate"])

# Project-specific scaffold before the first declaration. Fail on layout drift.
first = min(d["declStart"]["offset"] for d in decls)
head = src[:first].decode()
imports, rest = head.split("\npublic section\n")
assert imports.startswith("module\n\npublic import ")
imports = imports.removeprefix("module\n\n").replace("public import ","import ").rstrip()+"\n"
_, scope = rest.split("namespace SchmidtRoutes\n")
assert scope.lstrip().startswith("open Module")
defname="SchmidtRoutesCopies"
defmodule="Definitions.Def_"+defname
dg=byname["SchmidtRoutes.copies"]
df=locate(dg)
defbody=piece(df["declStart"],df["declEnd"])
assert "@[expose] def copies" in defbody
defbody=defbody.replace("@[expose] def copies","def copies",1)
defsrc=imports+"\nnamespace SchmidtRoutes\n"+scope+defbody+"\n\nend SchmidtRoutes\n"
save(defmodule,defsrc)
dump("definition.json",dict(env=rev,definition_name=defname,definition_title="Independent copies of a linear map",
    definition=defsrc,natural_language_statement=r"For a linear map $Z:V\to W$ over a field and an index set $I$, define $Z^{[I]}:V^I\to W^I$ by $(Z^{[I]}x)_i=Z(x_i)$ for each $i\in I$. This records a spectator factor in a tensor contraction.",
    source=origin(dg),tags=tags))

targets=[]
problems=[]
for g in pub:
    if g["kind"]!="theorem": continue
    n=g["name"]
    k=n.split(".")[-1]
    d=locate(g)
    assert d["valKind"]=="simple"
    a=d["docstring"]["end"]
    b=d["valStart"]
    r,=[r for r in refs if r["const"]==n and a["offset"]<=r["start"]["offset"]<b["offset"]]
    assert piece(a,r["start"]).strip()=="theorem" and piece(r["start"],r["end"])==k
    tail=piece(r["end"],b)
    body=piece(b,d["declEnd"])
    assert body.startswith(":= by")
    slug=n.replace(".","_")
    th="Theorems.Thm_"+slug
    sol="Solutions.Sol_"+slug
    deps=dependency_closure(g)
    assert all(x=="SchmidtRoutes.copies" or x in [t[0] for t in targets] for x in deps)
    hasdef="SchmidtRoutes.copies" in deps
    lib=imports+("import "+defmodule+"\n" if hasdef else "")
    context=("\nopen SchmidtRoutes\n" if hasdef else "\n")+scope
    preamble=(lib+context).rstrip()
    statement="theorem "+n+tail+":= by sorry"
    save(th,preamble+"\n"+statement+"\n")
    use="".join("import Theorems.Thm_"+x.replace(".","_")+"\n" for x in deps if x!="SchmidtRoutes.copies")
    solution=lib+use+context+"theorem solution"+tail+body+"\n"
    assert th+"\n" not in solution and "sorry" not in solution
    save(sol,solution)
    title, desc=meta[k]
    problems.append(dict(theorem_name=n,theorem_title=title,natural_language_statement=desc,
        formal_statement=statement,preamble=preamble,source=origin(g),tags=tags))
    targets.append((n,th,sol,deps))
dump("problems.json",dict(env=rev,problems=problems))
dump("order.json",[dict(theorem=n,solution=m.replace(".","/")+".lean",imports=deps) for n,_,m,deps in targets])
with open("lakefile.toml","a") as f:
    for name in ["Definitions","Theorems","Solutions"]:
        f.write('\n[[lean_lib]]\nname = "' + name + '"\nglobs = ["'+name+'.+"]\n')
modules=[defmodule]+[m for _,t,s,_ in targets for m in (t,s)]
sp.run(["lake","build",*modules],check=True)

# Compare instantiated elaborated types in separate processes. The three environments
# contain respectively the original, the staged declaration and the top-level proof.
def types(modules,names):
    s="import Lean\n"+"".join("import "+m+"\n" for m in modules)
    s+="open Lean Meta\nset_option pp.fullNames true\nset_option pp.universes true\n"
    for name in names:
        s+=("run_meta do\n  let ci ← getConstInfo "+chr(96)+name+"\n"
            "  let us := ci.levelParams.zipIdx.map fun (_,i) => Level.param (Name.mkSimple (\"u\" ++ toString i))\n"
            "  let ty := ci.type.instantiateLevelParams ci.levelParams us\n"
            "  let fmt ← ppExpr ty\n  IO.println (\"TYPE=\" ++ (Json.str fmt.pretty).compress)\n")
    P(".lake/TypeReport.lean").write_text(s)
    res=sp.run(["lake","env","lean",".lake/TypeReport.lean"],stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    if res.returncode: print(res.stdout); res.check_returncode()
    out=[json.loads(x[5:]) for x in res.stdout.splitlines() if x.startswith("TYPE=")]
    assert len(out)==len(names),res.stdout
    return out
names=[a[0] for a in targets]
orig=types(["SchmidtRoutes"],names)
advertised=types([t[1] for t in targets],names)
assert orig==advertised,[(a,b) for a,b in zip(orig,advertised) if a!=b]
for (name,_,mod,_),o in zip(targets,orig):
    solved,=types([mod],["solution"])
    assert o==solved,(name,o,solved)
    print("TYPE MATCH",name,flush=True)
dump("types.json",dict(zip(names,orig)))
keep=["lakefile.toml","lake-manifest.json","lean-toolchain","SchmidtRoutes.lean",
      "decl_graph.jsonl","sketch_info.jsonl","definition.json","problems.json","order.json","types.json","README.md"]
with zipfile.ZipFile("Schmidt-Prove2Me.zip","w",compression=zipfile.ZIP_DEFLATED) as z:
    for x in keep+[m.replace(".","/")+".lean" for m in modules]:
        z.write(x)
data=base64.b64encode(P("Schmidt-Prove2Me.zip").read_bytes()).decode()
for i in range(0,len(data),2400): print("PUBLICZIP",data[i:i+2400])
