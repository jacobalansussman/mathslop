# Noisy W in the classical binary triangle

**Publication version** · [Revised paper](release/Noisy-W.pdf) · [TeX, Palomar and Prove2Me packages](release/) · [Prior work](release/NOVELTY.md) · [Formal verification scope](release/palomar/)

The files below preserve the initial draft and integer certificate. The revision includes four Lean theorems and a separate compiled Lean replay. No full kernel proof of the numerical bound is claimed.

[Noisy-W.pdf](Noisy-W.pdf) · [AMS LaTeX](Noisy-W.tex) · [Method paper](../../recursive-sac/binary-triangle/Conditional-squares.pdf) · [Exact run log](checks.txt) · [Experimental search](W-search.zip)

**Computer-assisted result for review, 27 December 2026.** For uniform noise mixed with the uniform one-excitation W law, the classical visibility satisfies

$$
0.60632429357911\ldots = \rho \le v_{\rm cl} < 0.6164934.
$$

The upper bound permits arbitrary independent source spaces and asymmetric stochastic response rules with independent private randomness. The exact endpoint remains open. In particular, the result does not classify 0.61. This is a different question from mixing W with flipped W.

[Don et al.](https://arxiv.org/abs/2605.00981) exclude 0.622070 in Appendix A and prove descent in Appendix B. [Eve and Nowicki](https://doi.org/10.5281/zenodo.24595394) give the quintic lower construction. Section 4 checks the lower construction and gives a self-contained descent proof.

## What to verify

Each array has three copies of each source, not a bound of three values per source. Test a disjoint triangle and a single disjoint bit against their known marginals. With two source families held fixed, the three remaining columns are conditionally independent draws from the same random law. One draw selects a matrix. Applying it to the other two produces a nonnegative expected inner product. Summing this score and the centered tables over all 1,296 relabelings must give nonnegative expectation for any realization. The supplied integers make the sum strictly negative on every one of the 123,744 orbits.

## Reproduction

From this directory, using xz and GCC or Clang with signed 128-bit integers, run

```sh
xz -dk W.bin.xz
c++ -O3 -std=c++17 verify.cpp -o verify
./verify W.bin
python3 retest.py W.bin 0.6164934 limit.bin
./verify limit.bin
```

[W.bin.xz](W.bin.xz) contains the full certificate. Only the first eight bytes of the decompressed file change between the two tests. The SHA-256 digests appear in [checks.txt](checks.txt). Use a fresh output name if repeating the recentering step. The first visibility gives a stronger error tolerance. The second gives the tighter exclusion.

| Visibility | Maximum of the full score | Attaining packed word |
| --- | ---: | ---: |
| 0.6165 | −212262800457744 | 805270 |
| 0.6164934 | −4683547964560752 | 511 |

For the separate enumeration with Python and NumPy, and the standard-library endpoint tests, run

```sh
python3 audit.py W.bin
python3 audit.py limit.bin
python3 equality.py
```

The reference checker covers all 134,217,728 arrays with a bitset. The second implementation starts from the 26 reduced first planes and sorted column triples. Both use integer arithmetic. They were written in the same research effort. External review and a proof-assistant verification remain outstanding. Removing every Gram block makes this certificate fail, as expected. The failure of that control does not establish optimality of a linear relaxation.

## At the candidate endpoint

Section 6 proves that three entire families of factors must vanish in any sharp certificate of the stated form. This holds at arbitrary fixed side lengths. [equality.py](equality.py) enumerates 416 orbits on which equality is forced in the three-copy model and computes modular rank lower bounds for 3,704 active plane and pin pairs. The rank calculation is separate from the strict upper bound.

[W-search.zip](W-search.zip) contains the floating-point search routines and a small driver. The proof uses no optimizer. The driver illustrates the cutting procedure and need not replicate the adaptive sequence of numerical trials. Use the exact verifiers on any new candidate.

Build each manuscript with two or three runs of pdflatex on its .tex source. See also the [earlier path comparison](../../recursive-sac/binary-triangle/Path-comparison.pdf) and [binary triangle collection](../).
