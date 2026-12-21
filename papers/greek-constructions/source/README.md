# Three Greek constructions across geometries and topoi

This bundle accompanies Greek-constructions.pdf. It includes the editable proof
draft, exact arithmetic certificates, a separate symbolic calculation and the
optional PDF finishing script. No external data are needed for the checks.

## Run the checks

Use Python 3.10 or later without the -O option so assertions are enabled.
The first command uses only the Python standard library.

```sh
python checks.py --exact
python -m pip install numpy mpmath sympy
python checks.py
python verify_identities.py
```

The default run first certifies the signs by rational arithmetic. It then uses
high-precision one-dimensional integration and independent three-dimensional
quadrature. The symbolic script checks the formulas used in the curved-cube
argument. The included text outputs record the runs. Small changes in printed
floating-point digits are possible across versions.

## Build the note

Use a TeX installation with the AMS packages, Palatino and Helvetica support,
geometry, booktabs, xcolor, tabularx, microtype and hyperref. Compile twice
for PDF navigation. The final Python step adds running labels and folios.

```sh
pdflatex -halt-on-error notes.tex
pdflatex -halt-on-error notes.tex
python -m pip install reportlab pypdf
python finish.py notes.pdf Greek-constructions.pdf
```

The finishing script expects the original 16-page layout. If changing the
pagination, adjust the page references and section labels accordingly.

## Review priorities

- Pages 2–4 specify the allowed data and distinguish a given input from a
  simultaneously constructible pair.
- Pages 5–7 and 14–15 give the volume and degree arguments. The lower bound
  concerns implicit polynomial relations with arbitrary real coefficients.
- Pages 8–11 distinguish the Dedekind, computable and smooth real models.
- Pages 12–13 give the polygonal conventions, rational certificates and the
  unresolved question about simultaneous construction of a curved cube pair.

The checks do not constitute formal verification of the general theorems.
