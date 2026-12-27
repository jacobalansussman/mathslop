"""Validate the public packages. Structural checks do not confer reuse rights."""
from pathlib import Path
import json
import sys
import zipfile
import hashlib
import jsonschema

root = Path(sys.argv[1])
meta = json.loads(Path("formalization.yaml").read_text())
schema = json.loads((root/"schema.json").read_text())
jsonschema.Draft7Validator(schema).validate(meta)
print("Metadata passes the formalization v0.4 schema.")
if meta["project"]["license"] == "NOASSERTION":
    assert not Path("LICENSE").exists()
    print("::warning::Registration is on hold pending a project license. Schema validity does not satisfy Palomar licensing.")
else:
    assert Path("LICENSE").is_file()
for name,digest in [
    ("main.tex","f8896492a7b58aeea199cbf7385113066e9573a3eca9b69b45738fa7ef7c20e3"),
    ("Schmidt-ranks.pdf","a3812ac9803733717c5cc84f9ed7c640dd86cd7f9dc4f2c9f199da2afe6a6f32")]:
    assert hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,name
    print(name,"matches the pdfLaTeX run")
with zipfile.ZipFile(root/"Schmidt-Hexagon.zip") as z:
    assert z.testzip() is None
    assert z.namelist()==["main.tex"]
    assert z.read("main.tex")== (root/"main.tex").read_bytes()
print("TeX-only ZIP passes")
with zipfile.ZipFile(root/"Schmidt-Prove2Me.zip") as z:
    assert z.testzip() is None
    assert z.read("SchmidtRoutes.lean")==Path("Solution.lean").read_bytes()
    names=json.loads(Path("comparator.json").read_text())["theorem_names"]
    probs=json.loads(z.read("problems.json"))
    assert probs["env"]=="0df444a360eaa60ab8c11dca51a86af692955474"
    assert [p["theorem_name"] for p in probs["problems"]]==names
    assert {a["lean"] for a in meta["alignment"]["statements"]}==set(names)
    assert set(json.loads(z.read("types.json")))==set(names)
    assert json.loads(z.read("definition.json"))["definition"].encode()==z.read("Definitions/Def_SchmidtRoutesCopies.lean")
    for p in probs["problems"]:
        mod=p["theorem_name"].replace(".","_")
        assert (p["preamble"]+"\n"+p["formal_statement"]+"\n").encode()==z.read("Theorems/Thm_"+mod+".lean")
        assert b"sorry" not in z.read("Solutions/Sol_"+mod+".lean")
print("Prove2Me ZIP passes for all",len(names),"targets and solutions")
