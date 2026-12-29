# Prime pairs and the restricted Ore conjecture

Jacob Sussman · 29 December 2026 · AI-assisted research draft for review

The restricted Ore conjecture and the odd perfect number problem remain open. The finite pairing argument is elementary. The later asymptotic argument assumes three height estimates from the earlier companion draft. Neither application has been independently audited or formally verified.

## What to read

- **Pages 1–4.** For primes $p$ congruent to 1 modulo 3, put $K(p)=(p^2+p+1)/3$. No nonempty finite set of such primes can be closed under prime factors of $K$, have at most two prime factors per output counted with multiplicity, and use each prime at most twice in the whole product. The proof keeps both endpoints through a five-way subdivision. It treats loops separately.
- **Pages 5–6.** The count extends to several levels at the same prime. For odd harmonic numbers with divisor count twice a power of 3, it forces a row with at least three factors under the hypotheses of Corollary C. The note records exceptions at exponents 1 and 5 and explicit examples where a three-factor row breaks incidence independence.
- **Pages 7–9.** Under (H1)–(H3), a fixed bound on the number of distinct primes in each selected divisor sum allows an unbounded number of growing-exponent components in the earlier two-fifths estimate. The error term measures the loss from small prime factors.

The graph on pages 2–4 joins **the two factors of the same reduced output**. The directed arrows on page 5 go from a source prime to its factors. A forest assertion about the first graph does not imply acyclicity of the second.

## Reproduction

With Python 3.10 or later and no additional packages, run the following from the extracted folder.

```sh
python3 checks.py > reproduced.txt
diff -u checks.txt reproduced.txt
```

For a standard TeX Live installation, build the PDF twice for the outline.

```sh
pdflatex -halt-on-error Prime-pairs.tex
pdflatex -halt-on-error Prime-pairs.tex
```

The only finite enumeration used as a proof step is the residue table on page 3. The depth-eight and million-label searches are regression tests. They do not certify a general proof.

[Earlier draft with the proposed height estimates](https://github.com/jacobalansussman/mathslop/blob/2521259dc0516f396c4b3d24a663f57114fa0957/papers/odd-perfect-numbers/05-Harmonic/Ore-and-odd-perfect.pdf)
