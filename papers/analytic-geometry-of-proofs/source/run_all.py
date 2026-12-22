"""Run the standard-library checks and compare their JSON records."""
from pathlib import Path
import subprocess,sys,json
from draw_loop import diagram
root=Path(__file__).resolve().parent
records={}
for name in ("proof_derivatives","exhaustive","continuation","radii","circuit","typed"):
    data=subprocess.check_output([sys.executable,"-O",str(root/(name+".py"))],cwd=root)
    records[name]=json.loads(data)
    if records[name]!=json.loads((root/(name+".json")).read_text()):
        raise ArithmeticError("record mismatch for "+name)
    print("OK",name)
a=next(z for z in records["continuation"] if z["height"]==8)
if a["goals"]!=records["circuit"]["goals"] or a["goals"]!=records["proof_derivatives"]["goal_counts"]:
    raise ArithmeticError("goal counts differ")
print("Goal counts agree across the three runs.")
if diagram()!=(root/"loop.tex").read_text():raise ArithmeticError("plot differs")
print("OK cycle plot")
