# A universal abundancy separation for the canonical Fermat core

**FM31 · 22 December 2026 · Jacob A. Sussman’s odd-perfect-number project**  
AI-assisted proof draft for independent review · [Checker](verify_FM31_20261222.py) · [Expected output](Canonical-core-abundancy-2026-12-22-FM31.log) · [Cancellation series](https://github.com/jacobalansussman/mathslop/tree/main/papers/odd-perfect-numbers/12-Cancellation/)

## Result

Assume hypothetically that
\[
N=\prod_{p\in S}p^{a_p},\qquad \sigma(N)=2N
\]
is odd perfect. FM29 provides a set \(A\) of distinct regular source primes, indexed by all but at most the cancellation slack \(\Delta\) shared Fermat labels, such that each \(x_f\in A\) has exact exponent \(f-1\):
\[
x_f^{f-1}\parallel N,\qquad x_f\equiv1\pmod{2f}.         \tag{1}
\]
Let
\[
N_A=\prod_{f\in F_{\rm can}}x_f^{f-1},\qquad
N_C=N/N_A.                                                   \tag{2}
\]
The factors are coprime. Call \(N_C\) the **noncanonical core**; it contains the Euler prime power, every noncanonical regular source, and every other base not selected by the canonical cut.

**Theorem 1 (global canonical ceiling).** Uniformly in the number and sizes of the Fermat labels,
\[
\boxed{I(N_A)=\frac{\sigma(N_A)}{N_A}<\frac43.}             \tag{3}
\]

**Theorem 2 (core pressure).** The complementary core must satisfy
\[
\boxed{I(N_C)>\frac32}                                      \tag{4}
\]
and
\[
\boxed{\sum_{p\mid N_C}\frac1{p-1}>\log\frac32.}          \tag{5}
\]
Consequently, for every real \(Y>1\), either \(N_C\) has a prime divisor at most \(Y\), or
\[
\boxed{\omega(N_C)>(Y-1)\log\frac32.}                      \tag{6}
\]

This is a global separation independent of the number of canonical labels, their sizes, their merger pattern, and \(\Delta\). It does **not** bound \(\Delta\), bound \(N\), or prove that odd perfect numbers do not exist. No formal verification or priority is claimed.

## 1. Fermat-prime growth

List the canonical labels in increasing order,
\[
f_1<f_2<\cdots.
\]
Each \(f_i\) is a prime Fermat number. Since the indices of distinct Fermat numbers are distinct,
\[
f_1\ge3,qquad f_2\ge5,qquad
f_i>2^{2^{i-1}}\quad(i\ge3).                               \tag{7}
\]
The last inequality remains valid if some early Fermat primes are absent: deleting labels only moves every remaining label to a weakly larger Fermat index.

From (1), \(x_f\ge2f+1\). Hence
\[
I(x_f^{f-1})<\frac{x_f}{x_f-1}
\le 1+\frac1{2f}.                                          \tag{8}
\]
It remains to control the infinite product without assuming that only the five currently known Fermat primes exist.

For the first two possible labels,
\[
\left(1+\frac1{2f_1}\right)
\left(1+\frac1{2f_2}\right)
\le\frac76\cdot\frac{11}{10}=\frac{77}{60}.              \tag{9}
\]
For the tail, (7) gives
\[
\begin{aligned}
\sum_{i\ge3}\frac1{2f_i}
&<\frac1{32}+\frac12\sum_{i\ge4}4^{-i}\\
&=\frac1{32}+\frac1{384}=\frac{13}{384}.                  \tag{10}
\end{aligned}
\]
Here \(2^{i-1}\ge2i\) for \(i\ge4\). Therefore
\[
\prod_{i\ge3}\left(1+\frac1{2f_i}\right)
<e^{13/384}<\frac1{1-13/384}=\frac{384}{371}.              \tag{11}
\]
The last elementary exponential estimate follows from
\(-\log(1-t)>t\) for \(0<t<1\). Finally,
\[
\frac{77}{60}\frac{384}{371}<\frac43,                     \tag{12}
\]
because \(384\cdot77<80\cdot371\). Equations (8)--(12) prove (3).

## 2. The complementary core must carry more than three halves

Abundancy is multiplicative on coprime factors, so perfection and (3) give
\[
2=I(N)=I(N_A)I(N_C)<\frac43 I(N_C),
\]
which proves (4).

For every prime power,
\[
I(p^a)<\frac p{p-1}=1+\frac1{p-1}.
\]
Taking logarithms and using \(\log(1+t)<t\),
\[
\log I(N_C)
<\sum_{p\mid N_C}\frac1{p-1}.                             \tag{13}
\]
Together with (4), this proves (5).

If every prime divisor of \(N_C\) exceeds \(Y\), then every term in (5) is smaller than \(1/(Y-1)\). Thus
\[
\log\frac32
<\sum_{p\mid N_C}\frac1{p-1}
<\frac{\omega(N_C)}{Y-1},
\]
proving (6).

## 3. Concrete support consequences

The core contains at least two distinct prime bases: one odd prime power has abundancy strictly below \(3/2\). More sharply:

- if \(3\nmid N_C\), then \(N_C\) has at least three distinct prime bases, because
  \[
  \frac54\frac76=\frac{35}{24}<\frac32;
  \]
- if \(3\nmid N_C\) and \(5\nmid N_C\), then \(N_C\) has at least five distinct prime bases, because
  \[
  \frac76\frac{11}{10}\frac{13}{12}\frac{17}{16}
  =\frac{17017}{11520}<\frac32.
  \]

These are modest corollaries. The important statement is not a small fixed support count but the scalable dichotomy (6): excluding small primes forces the noncanonical core to grow linearly with the exclusion threshold.

## 4. Relation to the merger invariant

FM30 gives a stronger reciprocal ceiling below \(1/4\) inside each individual merger block by retaining the triangular prefix products. FM31 deliberately forgets the merger partition and keeps only the canonical label identity. The resulting \(4/3\) ceiling is weaker locally but survives globally across arbitrarily many blocks.

In ATG language, this is a safe compression: forgetting the merger tree loses the staircase coordinates but preserves enough label growth to keep a strict gap below perfection. The lost information is now confined to \(N_C\), which must pay the fixed abundance price (4) and reciprocal price (5).

The next required theorem is correspondingly precise. One must control the reciprocal mass of \(N_C\) by the regular defect/slack, or show that recursively canonicalizing targets removes a fixed portion of that mass. A bound of the form
\[
\sum_{p\mid N_C}\frac1{p-1}
\le \Psi(\Delta)
\]
with \(\Psi(\Delta)\le\log(3/2)\) in a sufficiently broad regime would contradict (5). FM31 does not prove such a bound.

## 5. Reproduction and verification boundary

Run `python3 -B verify_FM31_20261222.py` with Python 3.10 or later and assertions enabled. The checker uses only the standard library. It verifies the rational constant chain in (9)--(12), all subsets of the first five Fermat primes, the support corollaries, and finite versions of (5)--(6) on enumerated odd-prime supports. These computations check bookkeeping and examples; they do not prove the theorem or formally verify it.

Recent Gemini results remain optional independent input. Milestones 660 and 665
report exact graph decompositions and donor bounds in modules 656--665, but label
modules 30--665 as statically audited Tier B rather than compiled Lean. FM31 does
not assume those reported statements; they suggest that the next independent
comparison should relate the core reciprocal mass to the regular-defect
decomposition.
