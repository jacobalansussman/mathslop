"""Require exactly the three expected axioms for every audited theorem."""
import re
from pathlib import Path
import sys
expected = {"EntropyCover." + x for x in
            ("simultaneous_law", "partial_entropy", "entropy_cover", "plunnecke", "conjecture38")}
expected.add("checkedReference38")
found = set()
for file in sys.argv[1:]:
    for name, raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",
                                Path(file).read_text(encoding="utf8")):
        if name in found or set(raw.replace(" ", "").split(",")) != {
                "propext", "Classical.choice", "Quot.sound"}:
            sys.exit("Unexpected axiom report for " + name)
        found.add(name)
if found != expected:
    sys.exit("Missing or unexpected axiom reports " + repr(found ^ expected))
print("Six dependency reports matched the expected axiom set.")
