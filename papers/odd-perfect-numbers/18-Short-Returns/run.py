"""Run all exact controls and check the published data with Python 3.10+."""
import json,sys,subprocess
from pathlib import Path
import paths, checks, learn

here=Path(__file__).resolve().parent

def main():
    if not __debug__:raise RuntimeError("Run without optimization")
    report=dict(search=learn.run(),walk=paths.induced(),levels=paths.levels(),
                progression=paths.infinite_start(),pairs=checks.rows(),lifts=checks.lifts(),
                pade=checks.pade(),charges=checks.charges())
    data=json.dumps(report,sort_keys=True,indent=2)+"\n"
    output=here/"results.json"
    if sys.argv[1:]==["--write"]:
        output.write_text(data)
    assert data==output.read_text()
    print("Rule coefficients, held constraints",report["search"]["coefficients"],report["search"]["held"])
    print("Path controls, multiple first-return times, largest probability",*[report["walk"][j] for j in ("tests","multiple","max")])
    print("Planted mixed networks, kept sets, rare branches",*report["levels"])
    print("Initial progression examples and least tested supplier",*report["progression"])
    print("Prime rows, hits, proper odd lengths, tight prime lengths, congruences",*report["pairs"])
    print("Polynomial lifts, degree intervals, Pade determinants, charges",*report["lifts"],report["pade"],report["charges"])
    for item in ("dispersion","cycles","flow"):
        print(item)
        print(subprocess.check_output([sys.executable,"-B","check.py"],cwd=here/item,text=True).strip())
    print("PASS. Exact finite controls only. No proof of nonexistence or formal verification.")
if __name__=="__main__":main()
