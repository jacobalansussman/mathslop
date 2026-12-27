"""Rebuild, export the eight claims and run the checkers supplied with Lean 4.37.1.
Use only on a trusted local checkout. A separate registry run uses a Linux sandbox.
"""
from pathlib import Path
import subprocess, json, hashlib, tempfile, os, sys

root = Path(__file__).resolve().parent
os.chdir(root)
def run(*cmd, output=None):
    print("+", *[str(t).replace(str(tmp),"<temporary>") for t in cmd], flush=True)
    subprocess.run(cmd, check=True, stdout=output, stderr=None)
    print("exit 0", flush=True)

with tempfile.TemporaryDirectory() as folder:
    tmp = Path(folder)
    cfg = json.loads(Path("comparator.json").read_text())
    names = cfg["theorem_names"]
    if len(names) != 8 or len(set(names)) != 8:
        raise ValueError("expected eight distinct targets")
    for p in ("lean-toolchain","Challenge.lean","Solution.lean","Audit.lean","comparator.json","lakefile.toml"):
        print(hashlib.sha256(Path(p).read_bytes()).hexdigest(),p)
    run("lean","--version")
    run("sh","check.sh")
    run("lake","env","leanchecker","--fresh","Solution")
    for name in ["Challenge","Solution"]:
        path = tmp/(name+".ndjson")
        with path.open("wb") as out:
            run("lake","env","leanexport",name,"--",*names,output=out)
        print(hashlib.sha256(path.read_bytes()).hexdigest(),path.name)
    C, S = tmp/"Challenge.ndjson", tmp/"Solution.ndjson"
    run("con-ron","--verified","--jobs=3","--compare",C,S)
    conf = tmp/"nanoda.json"
    conf.write_text(json.dumps(dict(use_stdin=False,export_file_path=str(S),
        permitted_axioms=cfg["permitted_axioms"],unpermitted_axiom_hard_error=True,
        num_threads=3,nat_extension=True,string_extension=True)))
    run("nanoda_bin",conf)
    run("lean4lean","--import",S)
    run("leanchecker-paranoid","--from-export",S)
    print("PASS all local checks. Registry sandbox check is separate.")
