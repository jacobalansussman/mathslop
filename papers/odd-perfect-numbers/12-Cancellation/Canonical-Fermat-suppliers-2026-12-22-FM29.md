# Canonical Fermat suppliers outside a slack-sized exceptional set

**FM29 · 23 December 2026 · Jacob A. Sussman’s odd-perfect-number project**  
AI-assisted proof draft for independent review · [Checker](verify_FM29_20261222.py) · [Expected output](Canonical-Fermat-suppliers-2026-12-22-FM29.log) · [Cancellation series](https://github.com/jacobalansussman/mathslop/tree/main/papers/odd-perfect-numbers/12-Cancellation/)

## Result

Suppose
\[
 N=\prod_{x\in S}x^{a_x},\qquad \sigma(N)=2N
\]
is odd perfect, and let \(q\) be its Euler prime. A target prime is **shared** when at least two different rows \(\sigma(x^{a_x})\) supply it. Let \(F\) be the shared Fermat primes and \(M\) the other shared primes. As in FR26 and FM28, put
\[
 \Delta=1+\sum_{r\in M}(a_r-1)-|F|.
\]
For a regular source \(x\ne q\), write
\[
 n_x=a_x+1,\qquad
 F_x=\{f\in F:f\mid \sigma(x^{a_x})\},\qquad s_x=|F_x|,
\]
and let \(d_x\) be the number of distinct active target primes in the row. Recall the exact nonnegative decomposition
\[
 \Delta=D+Q+B+C,
 \qquad D=\sum_{x\ne q}(d_x-1),                         \tag{1}
\]
so in particular \(D\le\Delta\).

Call an incidence \(f\in F_x\) **canonical** when
\[
 \boxed{F_x=\{f\},\qquad n_x=f,qquad d_x=1.}           \tag{2}
\]

**Theorem (slack-sized canonicalization cut).** All but at most \(\Delta\) primes \(f\in F\) have a canonical regular supplier. These suppliers are automatically distinct. For every such pair \(f\to x\), there are an odd prime \(z\ne f\) and an integer \(e\ge1\) such that
\[
 \boxed{a_x=f-1,\quad x\equiv1\pmod{2f},\quad
        \sigma(x^{f-1})=f z^e,quad \operatorname{ord}_z(x)=f.}       \tag{3}
\]
Consequently \(x\ge2f+1\) and \(z\ge2f+1\).

Equivalently, if \(F_{\rm can}\) is the set of shared Fermat primes possessing a canonical supplier, then
\[
 \boxed{|F\setminus F_{\rm can}|\le D\le\Delta.}         \tag{4}
\]

This does **not** prove that odd perfect numbers do not exist and it does not bound \(\Delta\). It converts the previous singleton-packet escape into an exact normal form outside a uniformly bounded exceptional set. No formal verification or priority is claimed.

## 1. Odd divisors force distinct active orders

Put \(G_n(X)=1+X+\cdots+X^{n-1}\). The following row lemma is useful independently of Fermat packets.

**Odd-divisor lemma.** If \(x\ge3\) is odd and \(n>1\) is odd, then every divisor \(d>1\) of \(n\) has a prime \(z_d\mid G_n(x)\) with
\[
 \operatorname{ord}_{z_d}(x)=d.                           \tag{5}
\]
The primes belonging to different \(d\)'s are distinct. Hence the number of active targets in the row satisfies
\[
 d_x\ge \tau(n)-1.                                        \tag{6}
\]

Here is the elementary cyclotomic justification. A prime divisor of \(\Phi_d(x)\) whose order is smaller than \(d\) can only be the standard exceptional prime: lifting gives \(d=b\ell^j\), where \(b=\operatorname{ord}_\ell(x)<d\); it occurs in \(\Phi_d(x)\) only to the first power and is the largest prime divisor \(P\) of \(d\). On the other hand,
\[
 \Phi_d(x)=\prod_{\substack{1\le j\le d\\(j,d)=1}}(x-\zeta_d^j)
           >2^{\varphi(d)}\ge 2^{P-1}>P.                  \tag{7}
\]
Thus the exceptional prime cannot account for all of \(\Phi_d(x)\), and an exact-order prime exists. Since \(\Phi_d(x)\mid G_n(x)\), (5) follows. Exact multiplicative order separates the targets for distinct divisors.

The only part needed below is the consequence that if \(f\mid n\) and \(n\ne f\), where \(f\) is prime, then the two divisors \(f\) and \(n\) force two distinct active targets.

## 2. Every noncanonical Fermat incidence pays one defect unit

FM28 proves that for every regular row
\[
 d_x\ge2^{s_x}-1.                                         \tag{8}
\]
We now retain not just the packet size but whether a singleton has reached the exact prime-length, one-output normal form.

If a row is noncanonical and \(s_x>0\), then
\[
 \boxed{s_x\le d_x-1.}                                    \tag{9}
\]
There are three cases.

1. If \(s_x\ge2\), then (8) gives
   \(d_x-1\ge2^{s_x}-2\ge s_x\).
2. If \(F_x=\{f\}\) but \(n_x\ne f\), then FM28 gives \(f\mid n_x\). The odd-divisor lemma applied to \(f\) and \(n_x\) gives \(d_x\ge2\), so \(d_x-1\ge1=s_x\).
3. If \(F_x=\{f\}\) and \(n_x=f\), failure of (2) means \(d_x\ge2\), again giving \(d_x-1\ge1=s_x\).

Therefore all Fermat incidences carried by noncanonical rows satisfy
\[
 \sum_{\substack{x\ne q\\x\text{ noncanonical}}}s_x
 \le \sum_{x\ne q}(d_x-1)=D.                              \tag{10}
\]

## 3. The global cut

Every shared Fermat prime has a regular supplier: it has at least two distinct suppliers in total, while at most one source is the Euler row. If \(f\) has no canonical supplier, choose one regular supplier \(x_f\). The incidence \((f,x_f)\) is counted on the left of (10). Choosing one such incidence for each bad \(f\) is injective as a choice of incidence, even if several choices use the same row. Thus
\[
 |F\setminus F_{\rm can}|
 \le \sum_{x\text{ noncanonical}}s_x
 \le D\le\Delta,
\]
which proves (4). A canonical row contains exactly one member of \(F\), so suppliers selected for different \(f\)'s are distinct.

This is a joint test, not a collection of separate linear summaries. The row is charged by the number of Fermat labels it would erase when replaced by a noncanonical summary. The exact global identity (1) supplies the common defect budget.

## 4. Exact factorization of a canonical row

Let \(f\to x\) be canonical. FM28 gives \(f\mid x-1\); parity sharpens this to \(2f\mid x-1\). Since \(n_x=f\), LTE gives
\[
 v_f(G_f(x))=v_f(f)=1.                                    \tag{11}
\]
If a prime \(\ell\mid G_f(x)\) has order one, then \(\ell\mid x-1\), and LTE forces \(\ell\mid f\); hence \(\ell=f\). Every other prime divisor has order exactly \(f\). Because \(d_x=1\), all of those active factors are powers of one prime \(z\), proving
\[
 G_f(x)=f z^e,qquad \operatorname{ord}_z(x)=f.
\]
The order implies \(f\mid z-1\); since \(z\) is odd, \(2f\mid z-1\). This proves (3).

## 5. What remains

FM28 showed that packet collisions are exponentially expensive and produced a large matching of distinct regular suppliers. FM29 shows that, except for at most \(\Delta\) shared Fermat labels, the supplier row is far more rigid than an arbitrary matched row:
\[
 f\longrightarrow x^{f-1}longrightarrow z,qquad
 G_f(x)=f z^e,qquad x\equiv z\equiv1\pmod{2f}.            \tag{12}
\]

The remaining global escape is now explicit. Many canonical labels \(f\) may point to active targets \(z). Distinct labels can merge only when their targets coincide, and a repeated target is necessarily a shared non-Fermat prime in \(M\). The next required separation is therefore a **label-preserving merger inequality**: a uniform bound on how many different exact orders \(f\) can spend the valuation capacity of one shared target, or a proof that their congruence conditions force new defect downstream.

The argument does not yet provide such a bound. The uncontrolled quantity remains \(\sum_{r\in M}(a_r-1)\), equivalently the part of \(\Delta\) that can grow with merger capacity. An inequality that counts only distinct targets, while forgetting the incoming exact-order labels, will not close this gap.

## 6. Independent-input and verification boundary

The newest Gemini handoffs available during this run were Milestones 565 and 570. They report, among other things, a full odd Bang--Zsigmondy lemma and a multiplicative divisor-count conservation law in staged Lean modules. Their own status labels modules 30--570 as static-audit Tier B, **not compiled Lean verification**. FM29 uses neither those modules nor their claimed conclusions: the odd-divisor argument and the charging inequality are reproduced above. The reported work is optional comparison input and still requires independent checking.

The checker uses only Python's standard library. It exhausts all covered packet graphs through four Fermat labels and four regular rows, all choices of which singleton rows are canonical, and verifies (4) in the resulting abstract defect model. It also checks two exact canonical-row examples,
\[
 G_3(313)=3\cdot181^2,qquad G_5(11)=5\cdot3221,
\]
including primality, valuations, and exact orders. These examples are not fragments of an odd perfect number. Finite computation does not prove the theorem; it is a reproducible check against bookkeeping mistakes.

Run `python3 -B verify_FM29_20261222.py` with Python 3.10 or later and assertions enabled, and compare stdout with the archived log.
