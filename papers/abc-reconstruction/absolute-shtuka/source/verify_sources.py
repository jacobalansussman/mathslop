"""Verify pinned links against a local checkout, without running upstream code."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

data = json.loads(Path(__file__).with_name("anchors.json").read_text())
root = Path(sys.argv[1])
cache = {}
for a in data["anchors"]:
    path = a["path"]
    if path not in cache:
        buf = subprocess.check_output(["git", "-C", str(root), "show",
                                       data["revision"] + ":" + path])
        cache[path] = buf
    buf = cache[path]
    blob = hashlib.sha1(b"blob " + str(len(buf)).encode() + b"\0" + buf).hexdigest()
    lines = buf.decode("utf8").splitlines()
    if (blob != a["sha"] or not 1 <= a["first"] <= a["last"] <= len(lines)
            or lines[a["first"]-1] != a["line"]):
        raise ValueError(f"Mismatch at anchor {a['id']}")
print(f"Verified {len(data['anchors'])} ranges in {len(cache)} files.")
