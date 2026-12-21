# Prime networks and the cost of shared residues

This is a proof draft for review. The arithmetic assertion is that if N is an odd perfect number and s_p is the odd part of the divisor sum of its full prime-power component at p, then N divided by lcm(s_p) exceeds 19,683. The geometric assertion concerns a particular conversion between two different tensors. The last page gives a construction that bypasses that conversion using the original input. No nonexistence proof, formal verification or originality claim is made.

## Reproduce the checks

Use standard Python 3.10 or later with assertions enabled. No extra packages are needed for these commands.

    python3 verify_network.py
    python3 crosscheck.py

The finite enumerations in verify_network.py check the small cases in the proof on pages 2–4. The file also contains arithmetic tests for the Descartes example, a check of the triangle estimate for small h, and finite tests of the binomial construction. The latter examples illustrate general arguments. The checks do not prove the cited input theorems or validate the logic of their use. The second script independently reconstructs the profile list, then compares it to the first. Its bounded search through odd lengths 151 is a supplementary check only. The argument on page 3 is what covers the unbounded lengths.

## Rebuild the paper

The two vector figures are included. Compile network.tex twice with a standard TeX Live installation using pdfLaTeX. To redraw the figures, run draw.py with ReportLab installed before compiling.

    pdflatex -halt-on-error network.tex
    pdflatex -halt-on-error network.tex

Source links appear in the paper. Verification output from the supplied run is in verification.txt.
