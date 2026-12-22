"""Make a Lake path override from a local mathlib4 checkout with dependencies.
This reads the checkout's manifest. Validate the checkout revision separately.
"""
import sys
import json
from pathlib import Path
root = Path(sys.argv[1]).resolve(strict=True)
manifest = json.loads(Path("lake-manifest.json").read_text())
expected = {p["name"]: p["rev"] for p in manifest["packages"] if p["name"] != "mathlib"}
actual = {p["name"]: p["rev"] for p in json.loads((root / "lake-manifest.json").read_text())["packages"]}
if actual != expected or (root / "lean-toolchain").read_text().strip() != Path("lean-toolchain").read_text().strip():
    sys.exit("Wrong dependency revisions or toolchain")
for p in manifest["packages"]:
    directory = root if p["name"] == "mathlib" else root / ".lake" / "packages" / p["name"]
    if not (directory / p["configFile"]).exists():
        sys.exit(f"Missing package {directory}")
    p["type"] = "path"
    p["dir"] = str(directory)
    for key in ["url","rev","inputRev","subDir"]:
        p.pop(key,None)
print(json.dumps(manifest,indent=2))
