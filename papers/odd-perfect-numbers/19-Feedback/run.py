"""Run the feedback suite with Python 3.11 or later and no additional packages."""
import sys
from pathlib import Path
import subprocess
import verify
import search

def main():
    if not __debug__:raise RuntimeError("Run without optimization")
    here=Path(__file__).resolve().parent
    verify.run()
    search.run()
    print("Beam search: round, distinct visited cumulatively, admitted this round, smallest observed R, (root, A, D)")
    search.expand()
    for folder in ("entropy","powers","infinite"):
        print(folder)
        print(subprocess.check_output([sys.executable,"-B","check.py"],cwd=here/folder,text=True).strip())
    print("PASS. Finite checks only. No formal verification or proof of nonexistence.")
if __name__=="__main__":
    main()
