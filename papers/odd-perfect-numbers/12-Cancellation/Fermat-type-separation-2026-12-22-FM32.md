# Fermat-type separation forces a double-exponential cofactor denominator

**FM32 · 22 December 2026 · Jacob A. Sussman's odd-perfect-number project**  
AI-assisted proof draft for independent review · [Checker](verify_FM32_20261222.py) · [Expected output](Fermat-type-separation-2026-12-22-FM32.log) · [Cancellation series](https://github.com/jacobalansussman/mathslop/tree/main/papers/odd-perfect-numbers/12-Cancellation/)

## Result

Assume hypothetically that
\[
N=\prod_{p\in S}p^{a_p},\qquad \sigma(N)=2N
\]
is odd perfect. Retain the notation of FM29--FM31. Thus
\(F_{\rm can}\) is the set of canonical shared Fermat labels and, for every
\(f\in F_{\rm can}\), there is a distinct regular source \(x_f\) and an
active target \(z_f\) such that
\[
x_f^{f-1}\parallel N,\qquad
\sigma(x_f^{f-1})=f z_f^{e_f},\qquad
x_f\equiv z_f\equiv1\pmod{2f}.                         \tag{1}
\]
Put
\[
N_A=\prod_{f\in F_{\rm can}}x_f^{f-1},\qquad
N_C=N/N_A,\qquad k=|F_{\rm can}|.                       \tag{2}
\]

**Theorem 1 (type separation).** No canonical source or canonical target is
a Fermat prime:
\[
\boxed{\{x_f:f\in F_{\rm can}\}\cap\{\text{Fermat primes}\}=\varnothing,}
\]
\[
\boxed{\{z_f:f\in F_{\rm can}\}\cap\{\text{Fermat primes}\}=\varnothing.} \tag{3}
\]
In particular, every canonical label remains wholly in \(N_C\).

**Theorem 2 (mandatory square and height floor).** If
\[
L=\prod_{f\in F_{\rm can}}f,
\]
then
\[
\boxed{L^2\mid N_C,\qquad L\mid\frac{N_C}{\operatorname{rad}(N_C)}}       \tag{4}
\]
and
\[
\boxed{\operatorname{rad}(N_C)\ge L\ge2^{2^k}-1,\qquad
       N_C\ge(2^{2^k}-1)^2.}                              \tag{5}
\]
If the Euler prime \(q\) itself belongs to \(F_{\rm can}\), then the stronger
divisibility \(q^3L^2\mid N_C\) holds.

**Theorem 3 (denominator pressure).** Suppose \(k>0\), and invoke the
previously stated denominator theorem
\[
m\le10^{16}\operatorname{rad}(m)D(m)^3,\qquad
D(m)=\frac m{\gcd(m,\sigma(m))}
\]
for odd deficient \(m\) with \(4\nmid\sigma(m)\). Then it applies to \(m=N_C\)
and gives
\[
\boxed{2^{2^k}-1\le10^{16}D(N_C)^3.}                     \tag{6}
\]
Equivalently,
\[
\boxed{D(N_C)\ge
\left(\frac{2^{2^k}-1}{10^{16}}\right)^{1/3},\qquad
k\le\log_2\log_2\!\left(10^{16}D(N_C)^3+1\right).}       \tag{7}
\]
The integer form uses the corresponding ceilings.

Since FM29 gives \(k\ge |F|-\Delta\), putting
\(h=\max(|F|-\Delta,0)\) yields the combined cancellation inequality
\[
\boxed{2^{2^h}-1\le10^{16}D(N_C)^3.}                     \tag{8}
\]

Equations (6)--(8) are uniform in the number and sizes of participating
primes: every canonical Fermat label that cancellation tries to compress
forces a new factor into \(N_C/\operatorname{rad}(N_C)\), and the reduced
denominator must pay for their double-exponential product.

The result does **not** prove that odd perfect numbers do not exist, bound
\(\Delta\), or upper-bound \(D(N_C)\). The elementary statements (3)--(5)
are unconditional consequences of FM29 under the hypothetical OPN
assumption. Statements (6)--(8) additionally depend on the cited denominator
theorem. No formal verification or priority is claimed.

## 1. Fermat labels cannot self-host

Write the Fermat numbers as
\[
F_n=2^{2^n}+1.
\]
For \(m>n\),
\[
F_m\equiv2\pmod{F_n},                                    \tag{9}
\]
because \(F_n-1=2^{2^n}\) divides \(2^{2^m}\).

Fix a canonical row with label \(f\), and let \(g\) be any Fermat prime.
If \(g\le f\), then
\[
g\le f<2f+1\le x_f,z_f,
\]
so \(g\) is neither \(x_f\) nor \(z_f\). If \(g>f\), (9) gives
\(g\equiv2\pmod f\), whereas (1) gives
\(x_f\equiv z_f\equiv1\pmod f\). Again equality is impossible. This proves
(3).

This is a genuine type separator in the cancellation graph: a canonical
Fermat-labelled row always exits the Fermat-prime class. Sources and targets
may still overlap each other; the theorem does not assert otherwise.

## 2. Sharedness leaves a square in the cofactor

Every \(f\in F_{\rm can}\) is shared, so at least two distinct divisor-sum
rows supply a positive \(f\)-valuation. Exact valuation balance therefore
gives
\[
a_f=\sum_{p\in S}v_f(\sigma(p^{a_p}))\ge2.               \tag{10}
\]
By (3), \(f\) is not one of the deleted sources \(x_g\). Hence the exact
prime power \(f^{a_f}\) remains in \(N_C\), and \(f^2\mid N_C\). Multiplying
over the distinct labels proves (4).

If \(f=q\) is the Euler prime, Euler's form gives \(a_q\equiv1\pmod4\).
Together with \(a_q\ge2\), this forces \(a_q\ge5\), explaining the extra
factor \(q^3\).

List the canonical labels increasingly as \(f_1<\cdots<f_k\). They form a
subsequence of the Fermat numbers, so \(f_i\ge F_{i-1}\). The classical
identity
\[
\prod_{j=0}^{k-1}F_j=F_k-2=2^{2^k}-1                  \tag{11}
\]
therefore gives
\[
L=\prod_{i=1}^k f_i\ge2^{2^k}-1.
\]
Equations (4) and (11) prove (5). They also give the support separation
\(\omega(N)\ge2k\), because the \(k\) labels and their \(k\) distinct sources
are disjoint.

## 3. Why the denominator theorem applies to the cofactor

Assume \(k>0\). Then \(N_A>1\), so \(N_C\) is a proper divisor of \(N\).
Prime-power abundancy is strictly increasing with each exponent and with
the addition of a new prime; consequently
\[
I(N_C)<I(N)=2.
\]
Thus \(N_C\) is odd and deficient.

Every exponent \(f-1\) in \(N_A\) is even. For odd \(x_f\),
\(\sigma(x_f^{f-1})\) is therefore a sum of an odd number of odd terms and
is odd. Hence \(\sigma(N_A)\) is odd. Multiplicativity and
\(\sigma(N)=2N\) now give
\[
v_2(\sigma(N_C))=v_2(\sigma(N))-v_2(\sigma(N_A))=1.      \tag{12}
\]
In particular \(4\nmid\sigma(N_C)\), exactly the missing hypothesis needed
to apply the denominator theorem.

Dividing that theorem by \(\operatorname{rad}(N_C)\), and then using (4)
and (11), gives
\[
2^{2^k}-1
\le L
\le\frac{N_C}{\operatorname{rad}(N_C)}
\le10^{16}D(N_C)^3,
\]
which is (6). Monotonicity gives (7), and \(k\ge h\) gives (8).

## 4. ATG interpretation and corrected next target

FM31 compressed away the merger partition while preserving enough label
growth to bound canonical abundancy. FM32 asks what information must survive
that compression. The congruence bit “Fermat prime versus non-Fermat prime”
cannot be erased: (9) separates it perfectly from the \(1\bmod f\) source
and target channel. Recursing on the cofactor then converts the retained
type information into a square divisor, and the denominator theorem converts
that square divisor into denominator pressure.

This also refines the next proof obligation. A bound on the entire reciprocal
mass of \(N_C\) purely by \(\Delta\) risks counting the mandatory Fermat-label
block as unexplained leakage. The more natural target is now one of:

1. an upper bound on \(D(N_C)\) growing strictly slower than
   \(2^{2^k/3}\);
2. a proof that each further non-Fermat cancellation layer forces a new
   factor in \(N_C/\operatorname{rad}(N_C)\) without a matching increase in
   \(D(N_C)^3\); or
3. a label-subtracted reciprocal estimate that treats the forced square
   \(L^2\) explicitly.

Any of these would couple the global abundancy pressure of FM31 to the
height/denominator pressure of FM32. None is proved here.

## 5. Reproduction and independent-input boundary

Run python3 -B verify_FM32_20261222.py with Python 3.10 or later and
assertions enabled. The standard-library checker verifies Fermat product and
congruence identities through twelve levels, all subsets of the five known
Fermat primes, exact sample canonical rows, and integer denominator thresholds.
These are finite consistency checks, not a proof or formal verification.

Gemini Milestones 675--710 were reviewed as optional independent input.
Milestone 680 reports a stronger canonical abundancy ceiling and Milestone 671
reports a free-leaf decomposition, but modules 30--710 remain explicitly
classified there as Tier B static audits rather than compiled Lean. FM32 uses
neither claim. The type-separation and cofactor-denominator argument above were
checked independently.
