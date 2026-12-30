# Returning divisors of square and fourth powers

Jacob Sussman · 29 December 2026 · AI-assisted draft for review

These arguments use elementary algebra, the Eisenstein integers and finite graphs. They require no conjectural height bound. They do not settle odd perfect numbers, their finiteness or the restricted Ore conjecture.

## Results

Write Φ₃(p) = p² + p + 1 and Φ₅(q) = q⁴ + q³ + q² + q + 1.

- Pages 1–2 show that, for large prime q, at most two prime factors p of Φ₅(q) counted with multiplicity can lie between q^(17/18) and q^(19/18) and simultaneously satisfy q | Φ₃(p).
- Pages 3–5 give the distance measure and show that two distinct nearby suppliers of p must multiply to the entire value Φ₃(p).
- Pages 6–9 exclude even one internal return in a saturated square graph of sufficiently small weighted diameter relative to log p. The additional primes in the edge cofactors must lie outside the graph and occur at most four times each.
- Pages 10–14 give an aggregate lower bound on the cofactors when degree defects and short cycles are rare. The estimate on page 14 handles varying prime sizes.
- Pages 15–16 cover external targets and the precise connection with the divisor equations of an odd perfect number. Transfers between different components and general exponents remain open.

## Reproducing the finite checks

Use Python 3.10 or newer with assertions enabled, and pdfLaTeX. No third-party Python packages are needed.

~~~sh
python3 checks.py > reproduced.txt
diff -u checks.txt reproduced.txt
pdflatex -halt-on-error Angles.tex
pdflatex -halt-on-error Angles.tex
~~~

The tests exercise the modular lifts, quadratic form changes, conic calculation, signed Eisenstein quotients and cut selection on all labelled simple 4-regular graphs of orders five through eight. The lifts use modularly constructed fourth factors, and the conic tests include the permissible opposite-axis case. These are tests of the algebra and finite graph steps. They cannot establish the universal estimates. No formal verification, peer review or priority claim is implied.
