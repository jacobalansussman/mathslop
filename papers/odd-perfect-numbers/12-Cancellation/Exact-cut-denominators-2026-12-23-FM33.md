# Exact cut denominators retain the crossing valuation vector

[Cancellation index](README.md) · [Odd perfect numbers](../README.md)

23 December 2026 · FM33 · Research draft for independent review

**Status.** Sections 1--4 are elementary consequences of a hypothetical odd perfect number and the previously defined canonical Fermat cut. The Python file checks the integer algebra, stated examples, and finite synthetic valuation ledgers; it is not a proof of existence or nonexistence. Section 5 explains the relation to the square-numerator program. Section 6 records the remaining gap. No claim of priority, formal verification, or a solution of the odd-perfect-number problem is made.

## 1. Exact denominator identity for an arbitrary odd cut

Let \(N=AC\) be a hypothetical odd perfect number with \((A,C)=1\), and suppose that \(\sigma(A)\) is odd. Put

\[
g=(A,\sigma(A)),\qquad D(n)=\frac{n}{(n,\sigma(n))}.
\]

Then

\[
\boxed{D(C)=\frac{\sigma(A)}g,\qquad D(A)=\frac Ag.} \tag{1}
\]

Consequently

\[
\boxed{\frac{\sigma(A)}A=\frac{D(C)}{D(A)}} \tag{2}
\]

is already in lowest terms, and

\[
\boxed{\frac{\sigma(C)}C=\frac{2D(A)}{D(C)}} \tag{3}
\]

is also in lowest terms. Thus the reduced numerator of the abundancy of \(C\) is exactly \(2D(A)\), while its reduced denominator is exactly \(D(C)\).

**Proof.** The perfectness equation is

\[
\sigma(A)\sigma(C)=2AC.
\]

For every odd prime \(p\mid C\), taking \(p\)-adic valuations gives

\[
v_p(C)-v_p(\sigma(C))=v_p(\sigma(A)).
\]

In particular \(v_p(\sigma(C))\le v_p(C)\), and the exponent of \(p\) in \(D(C)\) is exactly \(v_p(\sigma(A))\). For \(p\mid A\), the same equation gives

\[
v_p(\sigma(A))+v_p(\sigma(C))=v_p(A),
\]

so the \(A\)-supported part of \(\sigma(A)\) is exactly \((A,\sigma(A))=g\). The hypothesis that \(\sigma(A)\) is odd ensures that all of \(\sigma(A)\) is accounted for on the odd prime support \(A\cup C\). This proves (1). Dividing numerator and denominator of \(\sigma(A)/A\) by their gcd proves (2). Finally \(\sigma(C)/C=2A/\sigma(A)=2D(A)/D(C)\); \(D(C)\) is odd and is coprime to \(D(A)\), proving (3).

The valuation form is worth isolating:

\[
\boxed{v_p(D(C))=v_p(\sigma(A))\quad(p\mid C).} \tag{4}
\]

The denominator does not merely retain a scalar estimate. It retains the complete crossing valuation vector.

## 2. Canonical Fermat cut

Use the canonical family from FM29--FM32. Its rows have the form

\[
\sigma(x_f^{\,f-1})=f z_f^{e_f},
\]

where the labels \(f\) are distinct Fermat primes. Put

\[
A=N_A=\prod_{f\in F}x_f^{\,f-1},\qquad C=N_C=N/A,\qquad
L=\prod_{f\in F}f.
\]

Every exponent \(f-1\) is even, hence \(\sigma(A)\) is odd and Section 1 applies. FM32 established that a label \(f\) is neither a canonical source nor a canonical target. In particular every label lies in \(C\). Merge repeated targets by

\[
E_z=\sum_{\substack{f\in F\\z_f=z}}e_f.
\]

Equation (1) now gives the exact factorization

\[
\boxed{D(C)=L\prod_{\substack{z\\z\mid C}}z^{E_z}.} \tag{5}
\]

Targets lying in \(A\) are exactly the factors swallowed by \(g=(A,\sigma(A))\). Targets lying in \(C\) cross the cut and survive with their *summed* exponent. Thus two or more rows spending the same target's capacity are merged before any compression:

\[
v_z(D(C))=\sum_{f:z_f=z}e_f\qquad(z\mid C). \tag{6}
\]

Most importantly,

\[
\boxed{L\mid D(C).} \tag{7}
\]

If \(k=|F|\), the product of any \(k\) distinct Fermat primes is at least the product of the first \(k\), so

\[
\boxed{D(N_C)\ge L\ge 2^{2^k}-1.} \tag{8}
\]

This is unconditional under the hypothetical odd perfect number and canonical-row hypotheses. It is much stronger than applying the deficient-number estimate to FM32's square divisor \(L^2\mid C\): no factor \(10^{16}\), radical, or cube root is needed.

Combining (8) with FM29's \(k\ge |F_0|-\Delta\), where \(F_0\) is the eligible label set and \(\Delta\) is the merger defect, gives, for \(h=\max(|F_0|-\Delta,0)\),

\[
D(N_C)\ge 2^{2^h}-1. \tag{9}
\]

## 3. The small coprime residual

FM31 proved for this canonical cut that

\[
1<I(A)<\frac43.
\]

Using (2), this is

\[
D(A)<D(C)<\frac43D(A).
\]

Define

\[
R=D(C)-D(A)=\frac{\sigma(A)-A}{g}.
\]

Then

\[
\boxed{0<R<\frac{D(C)}4,\qquad (R,D(C))=1.} \tag{10}
\]

Since \(L\mid D(C)\), it follows in particular that

\[
\boxed{(R,L)=1.} \tag{11}
\]

This replaces a many-prime cancellation description by one exact pair
\((D(C),R)\): the first coordinate contains every label and every merged crossing target; the second is a positive primitive residue occupying less than one quarter of the first.

## 4. Concrete transfer of the representation ideas

The useful transfer from recursive representation geometry is not a rank conclusion. It is a choice of what must survive a cut.

Separate row summaries lose the fact that two blocks can spend the same prime's remaining exponent capacity. The boundary map

\[
\bigl(v_p(\sigma(x_f^{f-1}))\bigr)_{p,f}
\longmapsto
\left(\sum_f v_p(\sigma(x_f^{f-1}))\right)_{p\mid C}
\]

retains exactly the joint data needed. By (4), its image is not a relaxation: it is the prime-exponent vector of \(D(C)\). Recursing on a partition of the sources is safe provided vectors are added before coordinates are discarded or rounded. The scalar product \(L\) and residual \(R\) are later projections of this exact object.

This answers the open cofactor question in one direction: the joint constraint to retain is the integer boundary valuation vector, with equal target primes identified before summation. It does **not** prove that this vector has uniformly bounded dimension, rank, or description length.

## 5. Exact interface with the square-numerator conjecture

The square-numerator drafts write the reduced abundancy of an odd deficient integer \(m=Q^\alpha s\) as

\[
\frac{\sigma(m)}m=\frac{2B}{E},\qquad (2B,E)=1,
\]

and study the case in which \(B\) is a square. For the canonical cofactor \(C=N_C\), equation (3) identifies these quantities exactly:

\[
\boxed{B=D(A),\qquad E=D(C).} \tag{12}
\]

Because \(A\) is a square, \(D(A)=A/g\) is a square exactly when every exponent of \(g\) is even. In the canonical factorization, this says:

\[
\boxed{\text{\(D(A)\) is square}
\iff
E_x\ \text{is even for every internal target }x\mid A.} \tag{13}
\]

Thus the square-numerator condition is not an unrelated extra hypothesis. It is precisely an even-parity condition on the internal part of the same merged valuation tensor. If it holds, the square-numerator conjecture can be applied directly to \(C\), with numerator-half \(D(A)\) and denominator \(D(C)\). What remains open is to force (13), or to control the odd internal coordinates strongly enough when it fails.

## 6. Checks, limitations, and next proof obligations

The accompanying checker:

1. verifies (1)--(4) on exact synthetic valuation ledgers satisfying the perfectness balance at every odd prime;
2. checks the canonical rows
   \(\sigma(313^2)=3\cdot181^2\) and
   \(\sigma(11^4)=5\cdot3221\);
3. checks the merged-label factorization, the Fermat product floor, and the residual inequalities in these examples;
4. checks the parity equivalence (13) over exhaustive small synthetic internal-capacity data.

These are exact-integer consistency checks, not a search for an odd perfect number.

The remaining mathematical gap is now sharper:

> **Primitive-gap problem.** Rule out canonical row systems for which
> \[
> D(C)=L\prod_{z\mid C}z^{E_z},\qquad
> 0<R=D(C)-D(A)<D(C)/4,\qquad
> (R,D(C))=1,
> \]
> while the internal coordinates satisfy the exact capacity equations in
> \(g=(A,\sigma(A))\).

A successful next step could take either of two forms.

* **Parity route:** prove that the internal merged exponents are all even, then apply the square-numerator conjecture at the exact interface (12).
* **Primitive-residue route:** prove a uniform lower bound for the least positive primitive residue compatible with the row equations, strong enough to contradict \(R<D(C)/4\).

Simple size counting is insufficient: for an arbitrary multiple of \(L\), there are many primitive residues below one quarter. The missing force must come from the simultaneous equations
\(\sigma(x_f^{f-1})=f z_f^{e_f}\), not from divisibility by \(L\) alone.

### Reproduction

~~~sh
python3 -B verify_FM33_20261223.py
~~~

The saved log records the expected output.
