"""Check every source anchor against local Git repositories, with no network."""
import json
from pathlib import Path
import subprocess
import sys

if len(sys.argv)!=4:
    sys.exit("Usage: python3 verify_sources.py /path/to/alpoge-anon-claude /path/to/abc-lean /path/to/math")
roots=dict(zip(["AndrewVSutherland/alpoge-anon-claude","lsernau/abc-lean","openai/math"],sys.argv[1:]))
items=json.loads(Path(__file__).with_name('locations.json').read_text())
for i,x in enumerate(items,1):
    def git(*args):
        return subprocess.check_output(["git","-C",roots[x['repo']],*args])
    obj=x['rev']+":"+x['path']
    if git('rev-parse',obj).decode().strip()!=x['blob']: sys.exit(f"Blob mismatch at {i}")
    line=git('show',obj).decode().splitlines()[x['line']-1]
    if x['needle'] not in line: sys.exit(f"Line mismatch at {i}")
print(f"{len(items)} pinned line and blob checks passed.")
