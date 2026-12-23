# Exponential packet cost and near-injective Fermat suppliers

**FM28 · 22 December 2026 · Jacob A. Sussman’s odd-perfect-number project**  
AI-assisted proof draft for independent review · [Checker](verify_FM28_20261222.py) · [Expected output](Fermat-packet-matching-2026-12-22-FM28.log) · [Cancellation series](https://github.com/jacobalansussman/mathslop/tree/main/papers/odd-perfect-numbers/12-Cancellation/)

## Result

Suppose that
\[
 N=\prod_{x\in S}x^{a_x},\qquad \sigma(N)=2N
\]
is odd perfect. Let \(q\) be its Euler prime. Every other base is **regular** and has positive even exponent. An odd prime target is **shared** if at least two different rows \(\sigma(x^{a_x})\) supply it. Let \(F\) be the shared Fermat primes and \(M\) the other shared primes. Put
\[
 \Delta=1+\sum_{r\in M}(a_r-1)-|F|.
\]
For a regular source \(x\), define its Fermat packet
\[
 F_x=\{f\in F:f\mid\sigma(x^{a_x})\},\qquad s_x=|F_x|.
\]

**Theorem 1 (exponential packet cost).**
\[
 \boxed{\prod_{f\in F_x}f\mid\gcd(x-1,a_x+1)}, \tag{1}
\]
and
\[
 \boxed{\sum_{x\ne q}\max(0,2^{s_x}-2)\le\Delta.} \tag{2}
\]
Consequently
\[
 \sum_{x\ne q}(s_x-1)_+\le\lfloor\Delta/2\rfloor,\qquad
 \sum_{x\ne q}\binom{s_x}{2}\le\Delta. \tag{3}
\]

**Theorem 2 (near-injective suppliers).** There is a matching from \(F\) to regular sources that covers at least
\[
 \boxed{|F|-\lfloor\Delta/2\rfloor} \tag{4}
\]
members of \(F\). Thus all but at most \(\lfloor\Delta/2\rfloor\) shared Fermat primes can be assigned distinct regular suppliers. If \(f\) is assigned to \(x\), then
\[
 f\mid a_x+1,\quad f\mid x-1,\quad a_x\ge f-1,\quad x\ge2f+1. \tag{5}
\]
The same conclusion holds after restricting to any chosen subset of \(F\).

This is a simultaneous-cancellation bound uniform in the number and sizes of the Fermat primes and in the number of source rows. Its only remaining parameter is the global slack \(\Delta\). It supplies neither an upper bound for \(\Delta\) nor a proof of nonexistence. No formal verification or priority is claimed.

## 1. Inactive Fermat inputs

Put \(G_n(X)=1+X+\cdots+X^{n-1}\). For a regular source \(x\), \(n_x=a_x+1\) is odd. If \(f\in F_x\), the order of \(x\) modulo \(f\) divides \(n_x\). It cannot have order two because \(n_x\) is odd. It cannot have order greater than two because \(f-1\) is a power of two. Therefore its order is one:
\[
 x\equiv1\pmod f,\qquad f\mid n_x.
\]
Distinct Fermat primes are coprime, proving (1). When the packet is nonempty,
\[
 a_x+1\ge\prod_{f\in F_x}f,\qquad
 x\ge1+2\prod_{f\in F_x}f. \tag{6}
\]
The factor two in the second inequality follows because both \(x\) and the product are odd.

This is the first joint constraint. Separate summaries would remember \(f\mid a_x+1\) for each \(f\), but could lose that all the divisibilities occur in the same integer.

## 2. Every subset demands a separate active target

Fix a nonempty subset \(A\subseteq F_x\) and put \(d_A=\prod_{f\in A}f\). By (1), \(d_A>2\) divides \(n_x\). The cyclotomic factor \(\Phi_{d_A}(x)\) has a prime divisor \(z_A\) with
\[
 \operatorname{ord}_{z_A}(x)=d_A. \tag{7}
\]

Here is the elementary argument. If an odd prime \(\ell\mid\Phi_d(x)\) has smaller order \(b<d\), lifting in
\[
 v_\ell(x^{bt}-1)=v_\ell(x^b-1)+v_\ell(t)
\]
shows that \(d=b\ell^j\) and that this exceptional occurrence has valuation one. Such an \(\ell\) is the largest prime factor of \(d\). But the complex-root product for \(\Phi_d(x)\) is larger than \(2^{\varphi(d)}\), which is larger than that largest prime. Hence the whole factor cannot consist only of the exceptional prime, and an order-\(d\) prime occurs.

Different subsets give different orders, so their active targets are distinct. There are \(2^{s_x}-1\) nonempty subsets. Therefore the number \(d_x\) of active targets of row \(x\) satisfies
\[
 d_x\ge2^{s_x}-1. \tag{8}
\]
The argument uses exact orders. Merely counting prime divisors of \(a_x+1\) would miss the exponential family of subset products.

## 3. Charging the global defect

Let \(i_z\) count active suppliers of target \(z\), let \(U\) be the unshared targets, and put
\[
\begin{aligned}
 D&=\sum_{x\ne q}(d_x-1),& Q&=d_q,\\
 B&=\sum_{z\in U}(1-i_z),& C&=\sum_{r\in M}(a_r-i_r).
\end{aligned}
\]
Every term is nonnegative. Double counting active incidences gives the exact identity from FR26,
\[
 \Delta=D+Q+B+C. \tag{9}
\]
Every regular row has at least one active target. Equations (8) and (9) give
\[
 \Delta\ge D\ge\sum_{x\ne q}\max(0,2^{s_x}-2),
\]
which is (2). For every integer \(s\ge1\),
\[
 2^s-2\ge2(s-1),\qquad 2^s-2\ge\binom{s}{2}.
\]
Summing proves (3). A row can carry one shared Fermat target for free in this accounting, two cost at least two slack units, three cost at least six, and four cost at least fourteen.

## 4. Hall deficiency is at most half the slack

Make a bipartite graph. Its left vertices are \(F\), its right vertices are the regular sources, and \(f\) is joined to \(x\) when \(f\in F_x\). Every left vertex has a neighbor. Indeed, \(f\) is shared, so it has at least two distinct suppliers. At most one is the Euler row.

Take \(T\subseteq F\), let \(\Gamma(T)\) be its regular neighborhood and let \(t_x=|T\cap F_x|\) for \(x\in\Gamma(T)\). Every \(f\in T\) has at least one regular supplier, hence
\[
 \sum_{x\in\Gamma(T)}t_x\ge|T|.
\]
Using (2),
\[
 \Delta\ge\sum_{x\in\Gamma(T)}2(t_x-1)
 \ge2\bigl(|T|-|\Gamma(T)|\bigr). \tag{10}
\]
Thus every Hall deficiency is at most \(e=\lfloor\Delta/2\rfloor\).

Add \(e\) dummy sources, each adjacent to all of \(F\). Equation (10) gives \(|\Gamma(T)|+e\ge|T|\) for every \(T\). Hall's augmenting-path proof gives a matching covering all of \(F\) in the enlarged graph. Removing the dummy sources leaves at most \(e\) unmatched Fermat primes. This proves (4). Applying the same argument to a subset proves the final assertion. Equation (5) follows from (1) and parity.

## 5. What this changes

FR26 and FS27 used individual source paths and retained enough parent information to stop separate summaries from spending the same capacity twice. The present inequality applies that principle one level earlier. A row carrying a packet of \(s\) Fermat targets is tested against **all subset continuations**. Those continuations have distinct multiplicative orders, and their number is exponential in \(s\).

The result sharply separates two mechanisms.

1. **Packet collisions are globally scarce.** The total excess packet membership is at most \(\Delta/2\), independent of every prime size.
2. **Singleton packets remain the escape.** Almost all shared Fermat primes may still have their own distinct supplier, paying no unit in (2). Those sources have exponents at least \(f-1\) and bases at least \(2f+1\), but this alone does not contradict perfection.

This identifies a narrower remaining breakthrough. One must show that a sufficiently large family of distinct singleton packets cannot all close their outgoing active-order paths while satisfying the exact valuation capacities at the shared non-Fermat targets. An argument that only counts each Fermat target or each source separately cannot do this.

The matching theorem gives a falsification test. Any proposed obstruction to many singleton packets must allow up to \(\lfloor\Delta/2\rfloor\) exceptional Fermat targets and must retain the identity of each matched source through later mergers.

## 6. Reproduction and status

Run \`python3 -B verify_FM28_20261222.py\` with Python 3.10 or later and assertions enabled. Compare stdout with [the archived log](Fermat-packet-matching-2026-12-22-FM28.log). The checker uses only the standard library. It exhausts all bipartite graphs with up to four Fermat vertices and four regular sources, checks the Hall-deficiency and matching bounds, verifies the elementary exponential inequalities, and checks the concrete row \(G_{15}(31)\). That row supplies 3 and 5 inactively and contains active targets of orders 3, 5 and 15, illustrating the three forced subset orders. It is not a fragment of an odd perfect number.

I reviewed the current Analytic Geometry of Proofs note as method input. Its continuation principle says that a summary has to preserve the independent effects visible under all compatible future tests. In this application, the compatible tests are the subset products \(d_A\), while order distinguishes their effects exactly. The transfer produces (2); no proof-complexity assumption or learned predictor enters the arithmetic proof.

The previous fixed-slack result FS27 remains an AI-assisted draft requiring independent review and published Diophantine inputs. FM28 uses only the active-order identity and the elementary cyclotomic argument reproduced above. General finiteness and nonexistence remain open.

