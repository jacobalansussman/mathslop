"""A conservative source preflight. Kernel checking and axiom reports follow."""
import re, sys
from pathlib import Path
names = {"Finite", "Glue", "Maximum", "Cover", "Paths", "Matching", "Theorem"}
files = {Path("EntropyCover") / (n + ".lean") for n in names}
files.update(Path(n + ".lean") for n in ("EntropyCover", "Statement", "Compare", "Audit"))
if files != set(Path(".").glob("*.lean")) | set(Path("EntropyCover").glob("*.lean")):
    sys.exit("Check the list of project source files.")
blocked = re.compile(r"\b(sorry|admit|axiom|unsafe|partial|implemented_by|extern|native_decide|"
                     r"run_tac|run_cmd|elab|macro|initialize|set_option|opaque)\b|#eval")
for f in sorted(files):
    text = f.read_text(encoding="utf8")
    # Ignore documentation comments for this convenience scan.
    stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
    if blocked.search(stripped):
        sys.exit(f"Review source {f}: {blocked.search(stripped).group()}")
    for dep in re.findall(r"^import (\S+)", stripped, re.M):
        if not dep.startswith(("Mathlib.", "EntropyCover.")) and dep not in {"EntropyCover", "Statement"}:
            sys.exit(f"Unexpected import {dep} in {f}")
print("Source preflight passed for",len(files),"Lean files.")
