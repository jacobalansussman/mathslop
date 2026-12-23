# Triangular rigidity at a shared Fermat merger

**FM30 · 22 December 2026 · Jacob A. Sussman’s odd-perfect-number project**  
AI-assisted proof draft for independent review · [Checker](verify_FM30_20261222.py) · [Expected output](Triangular-Fermat-mergers-2026-12-22-FM30.log) · [Cancellation series](https://github.com/jacobalansussman/mathslop/tree/main/papers/odd-perfect-numbers/12-Cancellation/)

## Result

Assume hypothetically that
\[
N=\prod_{p\in S}p^{a_p},\qquad \sigma(N)=2N
\]
is odd perfect. FM29 shows that, outside at most the cancellation slack \(\Delta\), every shared Fermat prime \(f\) has a distinct **canonical** regular supplier \(x_f\) with
\[
G_f(x_f):=1+x_f+\cdots+x_f^{f-1}=f r_f^{e_f},
\quad e_f\ge1,
\quad x_f\equiv r_f\equiv1\pmod{2f}.                    \tag{1}
\]

This note treats the first genuinely joint obstruction after canonicalization: several different labels terminating at the same active target.

Let \(J=\{f_1<\cdots<f_k\}\) be a set of distinct Fermat primes whose canonical rows all have the same target \(r\):
\[
G_{f_i}(x_i)=f_i r^{e_i}\qquad(1\le i\le k).             \tag{2}
\]
Put \(P_i=\prod_{j\le i}f_j\).

**Theorem 1 (triangular merger law).** For every \(j<i\),
\[
\boxed{f_j\mid x_i-1},                                    \tag{3}
\]
and, more precisely,
\[
\boxed{v_{f_j}(x_i-1)=v_{f_j}(r-1)+v_{f_j}(e_i).}          \tag{4}
\]
Consequently
\[
\boxed{2P_i\mid x_i-1,\qquad x_i\ge2P_i+1},              \tag{5}
\]
and
\[
\boxed{prod_{i=1}^k(x_i-1)
       \ge 2^k\prod_{j=1}^k f_j^{,k-j+1}.}                \tag{6}
\]

Thus a merger does not erase its incoming labels. Ordered from small to large, every later source must retain the entire earlier label prefix in \(x_i-1\), including the exact extra valuations contributed by its outgoing exponent.

**Theorem 2 (uniform reciprocal mass of one merger).** Independently of \(k\) and of the sizes of all participating primes,
\[
\boxed{\sum_{i=1}^k\frac1{x_i-1}
       \le\sum_{i=1}^k\frac1{2P_i}<\frac14.}              \tag{7}
\]
In particular the combined abundancy contribution of the canonical sources in one merger block satisfies
\[
\boxed{\prod_{i=1}^k\frac{\sigma(x_i^{f_i-1})}{x_i^{f_i-1}}
       <e^{1/4}.}                                          \tag{8}
\]

These statements do **not** prove that odd perfect numbers do not exist. They give a merger-sensitive height and valuation invariant uniform in the number and sizes of the labels. The still-uncontrolled quantity is the number and downstream interaction of merger blocks. No formal verification or priority is claimed.

## 1. A one-way congruence between Fermat labels

Let \(g<f\) be Fermat primes. Write
\[
g=2^{2^m}+1,\qquad f=2^{2^n}+1,\qquad m<n.
\]
Then
\[
g-1\mid f-1,qquad f\equiv2\pmod g.                       \tag{9}
\]

Suppose \(r\equiv1\pmod g\) and
\[
G_f(x)=f r^e.                                               \tag{10}
\]
Modulo \(g\), if \(x\not\equiv1\), Fermat's theorem and \(f\equiv1\pmod{g-1}\) give
\[
G_f(x)=\frac{x^f-1}{x-1}\equiv1\pmod g.
\]
But the right side of (10) is congruent to \(f\equiv2\pmod g\), a contradiction. Hence
\[
x\equiv1\pmod g.                                          \tag{11}
\]

This direction is triangular: a larger Fermat row detects every smaller label at the target. The reverse implication need not hold; for example the congruence \(G_3(X)\equiv3\pmod5\) has the two roots \(1,3\).

## 2. Exact lifting preserves the label

Factor
\[
G_f(X)-f=(X-1)T_f(X),
\qquad T_f(1)=G_f'(1)=\frac{f(f-1)}2.                      \tag{12}
\]
Since \(g\) is odd and \(f-1\) is a power of two,
\(g\nmid T_f(1)\). Equation (11) therefore implies
\[
v_g(G_f(x)-f)=v_g(x-1).                                    \tag{13}
\]
Subtracting \(f\) in (10), using \(g\nmid f\), and applying LTE gives
\[
v_g(G_f(x)-f)=v_g(r^e-1)
             =v_g(r-1)+v_g(e),                             \tag{14}
\]
which proves (4). Equation (3) is its first-order consequence.

For the merger (2), \(f_j\mid r-1\) because \(\operatorname{ord}_r(x_j)=f_j\). Applying (3) to every \(j<i\), and using the canonical divisibility \(f_i\mid x_i-1\), gives \(P_i\mid x_i-1\). Both \(P_i\) and \(x_i\) are odd, so the quotient is even. This proves (5), and multiplying (5) proves (6).

## 3. Uniformity in the number of labels

Distinct Fermat primes occur among the Fermat numbers in increasing index order. The identity
\[
F_n=2+\prod_{m<n}F_m
\]
implies, for the selected subsequence,
\[
f_{i+1}>P_i,qquad P_{i+1}>P_i^2.                          \tag{15}
\]
Since \(P_1\ge3\), induction gives
\[
P_i\ge3^{2^{i-1}}.                                         \tag{16}
\]
By (5),
\[
\sum_i\frac1{x_i-1}
\le\frac12\sum_i\frac1{P_i}
\le\frac16+\frac12\sum_{i\ge2}3^{-2^{i-1}}.
\]
For \(i\ge2\), \(2^{i-1}\ge i\), so the tail is at most
\[
\frac12\sum_{i\ge2}3^{-i}=\frac1{12}.
\]
The first inequality in (15) is strict, making the final bound strict:
\[
\sum_i\frac1{x_i-1}<\frac16+\frac1{12}=\frac14.
\]

Finally,
\[
\log\frac{\sigma(x^a)}{x^a}
<\log\frac{x}{x-1}
=\log\left(1+\frac1{x-1}\right)
<\frac1{x-1}.
\]
Summing and exponentiating proves (8).

## 4. ATG transfer and the remaining separation

The representation lesson is concrete. Recording only the target \(r\) compresses all incoming rows into one vertex and loses the labels \(f_i\). Testing the \(f_i\)-row against the smaller label fields \(\mathbf F_{f_j}\) is a compatible family of future probes. The tests triangularize automatically: larger rows see smaller labels, and (4) preserves their exact valuation multiplicity. This is the arithmetic counterpart of retaining independent coordinates across a recombination.

The result gives two things unavailable to a simple incidence count:

1. a staircase product forced into the source primes at every merger;
2. an absolute reciprocal/abundancy bound for the whole block, even when it contains arbitrarily many and arbitrarily large labels.

The remaining breakthrough is global rather than local. One needs to combine the block bound with either:

- a uniform bound on the number of merger blocks;
- a proof that merger targets themselves must enter later canonical blocks, producing a descending potential; or
- a global abundancy deficit showing that the noncanonical \(\Delta\)-exceptional rows cannot supply the missing factor.

The present proof does not establish any of these conclusions.

## 5. Reproduction and verification boundary

Run `python3 -B verify_FM30_20261222.py` with Python 3.10 or later and assertions enabled. The standard-library checker:

- exhaustively verifies the asymmetric root law for every ordered pair among \(3,5,17,257,65537\);
- checks the exact valuation identity over bounded families of \(x,r,e\);
- checks the staircase and reciprocal inequalities for every nonempty subset of those five primes; and
- verifies the exact local example
  \[
  G_5(151)=5\cdot104670301,
  \quad 3\mid104670300,
  \quad v_3(150)=v_3(104670300)=1.
  \]

The example is not an OPN fragment. The computation is a finite consistency check, not a proof or formal verification.

The newest Gemini handoffs used only as optional comparison input remain explicitly below compiled-verification status for their recent modules. FM30 is independently derived from FM29, elementary finite-field arithmetic and LTE; it does not assume the reported staged Lean results.
