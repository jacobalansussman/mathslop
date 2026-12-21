# An eighth-power denominator test for odd perfect numbers

Research draft · 20 December 2026 · Computer-assisted argument for review

## Result

Let $I(m)=\sigma(m)/m=U(m)/D(m)$ be in lowest terms, with $D(m)=m/\gcd(m,\sigma(m))$. Write $H(m)=m/\operatorname{rad}(m)$. Here $H$ counts the repeated prime factors multiplicatively.

**Proposition.** Suppose $N$ is odd and perfect. Let $x$ be the smallest of its full prime powers, ordered by numerical value. For $m=N/x$ the proposed necessary inequality is
$$
\boxed{H(m)>10^{20}D(m)^8.}
$$
This strengthens the seventh-power result in Odd-perfect-minimum-deletion.md. The proof below is self-contained apart from standard elementary facts and two published numerical inputs. The finite certificates have been checked by computer. This is not a formal verification, peer review or priority claim.

**Conditional consequence.** A uniform upper bound $H(m)\le10^{20}D(m)^8$ on odd deficient integers with $4\nmid\sigma(m)$ would rule out odd perfect numbers. The same holds if one only treats such integers having at least nine distinct prime divisors, every full component exceeding $2D(m)/3$, and $U(m)$ a prime power or twice a prime power with the odd prime absent from $m$. This upper bound is weaker than the original $10^{16}D^3$ proposal. Neither upper bound has been proved here. A hypothetical deletion is not an actual counterexample.

The changes from the previous draft are interval bounds for the first several prime bases, additional use of the primes dividing the exponent plus one of a supplier of the special prime, and a calculation of how much of the first six prime powers can be supplied internally in the eleven-prime case.

## 1. Basic inequalities

Use [Nielsen, Theorem 3.8](https://mathdept.byu.edu/~pace/BestBound_web.pdf) and [Ochem and Rao, Theorem 1](https://www.lirmm.fr/~ochem/opn/opn.pdf), giving $k=\omega(N)\ge10$ and $N>10^{1500}$. 

Write $N=\prod X_i$ with $X_i=p_i^{a_i}$, $p_1<\cdots<p_k$, and $x=\min X_i$. Exactly one exponent is odd because $v_2(\sigma(N))=1$. Its component is $\pi^e$ with $\pi\equiv e\equiv1\pmod4$, by summing the powers modulo 4. Since $\gcd(x,\sigma(x))=1$,
$$
I(m)=2x/\sigma(x)<2,\qquad D(m)=\sigma(x)/\gcd(2,\sigma(x))<3x/2.
$$
Also $\sigma(m)\mid2N$. These observations give the auxiliary properties in the conditional consequence.

Throughout, logs are base ten. Put $r=\log x$, $L=N/x^k$, $A_t=\prod_{i\le t}p_i$, $B_t=2\prod_{i\le t}(p_i-1)$. Define
$$
b=(k+t-3)/2,\qquad u=b-8.
$$
For $0\le t\le k$ one has
$$
H(m)\ge \frac{x^b}{A_t}\max\{1,(L/2)^\beta\}. \tag{1}
$$
We may always use $\beta=1/4$. If $e=1$ and some component $Y=p^a$ supplies $\pi$ (that is, $\pi\mid\sigma(Y)$), we may use $\beta=(a-1)/(2a)$ or any smaller positive value.

To see this, allow $x/p_i$ for retained bases in the first $t$ and $\sqrt{x}$ for retained bases outside them. If $e=1$ and $\pi$ is retained outside the prefix, replace its allowance by 1. The total before this replacement is at least $x^{b+1/2}/A_t$ by considering deletion inside and outside the prefix. Every retained component other than that exception covers its allowance with a multiplier at least $(X_i/x)^{1/2}$. The component $Y$, when retained, covers a multiplier $(Y/x)^{(a-1)/a}$, also valid inside the prefix. When deleted its ratio is 1. If there is no exception the multipliers cover $L^{1/2}$. Otherwise $\pi<3Y/2$, so
$$
L\le2(Y/x)^2\prod_{X_i\ne Y,\pi} (X_i/x).
$$
This proves (1). Such a supplier always exists for $e=1$ since $\pi\nmid\sigma(\pi)$.

Suppose for contradiction that $H(m)\le10^{20}D(m)^8<10^{22}x^8$. Equation (1) implies
$$
u r+\beta\max(0,1499-kr)<22+\log A_t. \tag{2}
$$
At $t=0$ it also gives $H(m)\ge(N/2)^{1/4}x^{(k-6)/4}>10^{374}x$, so $r>50$ and $k\ge20$ is impossible by (1). Moreover $N<2\cdot10^{88}x^{38-k}$.

## 2. The prefix calculation

The following upper bounds $A_t\le10^M$ apply for $t\le k\le K$ with the indicated prime absent and $r>M+1$. A dash imposes no absence condition.

| $K$ | Absent | $t$ | $M$ | Direct enumeration depth |
|---:|---:|---:|---:|---:|
| 19 | — | 6 | 24 | 4 |
| 19 | — | 7 | 43 | 4 |
| 10 | 3 | 10 | 45 | 5 |
| 11 | 3 | 9 | 32 | 5 |
| 13 | 3 | 8 | 40 | 5 |
| 13 | 5 | 8 | 40 | 5 |
| 11 | 17 | 8 | 60 | 5 |
| 10 | 17 | 9 | 109 | 5 |

**Why finite enumeration works.** Whenever $A_j\le10^M$ in the applicable range, $A_j<B_j$. Equality is impossible by parity. If $A_j>B_j$, the abundancy of the prefix is at least
$$
\frac{2A_j}{B_j}\left(1-\frac{j}{3x}\right)>2
$$
because $A_j-B_j\ge1$ and $jA_j<3x$. This is impossible even for the full number. For a proper prefix, comparing the remaining infinite geometric sums with the needed abundancy and using Bernoulli's inequality gives
$$
p_{j+1}< (K-j)C,\qquad C=\frac{B_j}{B_j-A_j}.
$$
Indeed $(1-1/p_{j+1})^{k-j}<A_j/B_j$. Primes $p\le C$ would make the next prefix ratio at least 2 in the infinite geometric approximation. Before excluding them the program checks $A_j\lfloor C\rfloor\le10^M$.

**Bounding intervals at once.** Put $A=A_j$, $B=B_j$ and $g=\gcd(A,B)$. For a candidate $p\in[l,h]$ with $l>C$, the next product is at most $Ah$. The new value of $C$ is
$$
\frac{B(p-1)}{B(p-1)-Ap},
$$
decreasing in $p$. Evaluate at $l$ to bound the next prime via the preceding formula. For all subsequent prefixes, $g$ divides both updated products, hence the positive gap is at least $g$. Starting from a current product bound $V$ at length $i$ we can therefore use $V(K-i)(1+\lfloor V/g\rfloor)$ for length $i+1$. The bounds are nondecreasing. An interval is accepted only if its final bound is at most $10^M$, which justifies every intermediate sign check by induction. Otherwise every eligible prime in the interval is visited. Endpoints of the strict upper bound are included harmlessly. This is implemented in envelope in verify_eighth.py.

**Immediate consequences.** For $10\le k\le19$, the first table row applied to (2) gives $r>82$. In fact the left side is at least $374+((k+3)/2-8-k/4)r$, which at $r\le82$ is at least 46. For $14\le k\le19$ take $t=7$. The minimum of the left side of (2) with $\beta=1/4$ is $u\cdot1499/k>65$, a contradiction.

If $3\nmid N$ and $k=10$, the bound on $A_{10}$ implies $A_{10}<B_{10}$ although the infinite geometric product must exceed 2. If $k=11$ and $3\nmid N$, take $t=9$ and $M=32$. The minimum in (2) exceeds 54. If $k=12,13$ and either 3 or 5 is absent, use $t=8$, $M=40$. The minimum exceeds 62. It remains to treat $10\le k\le13$ with 3 present, and with 5 present if $k\ge12$.

## 3. The special prime and its supplier

The upper bound on $N$ gives $\log N<30r$ since $r>82$. As $3^{69}>10^{30}$, we have $\sum_i(a_i+1)<70r$. Thus $\tau(N)<(10r)^{13}<x^{1/2}$ by AM–GM and $13\log(10r)<r/2$ for $r\ge82$. For the latter inequality check $r=82$ and differentiate. We will use a slightly sharper bound with the base 3 omitted.

For a Fermat prime $q\in\{3,5,17\}$ dividing $N$, the order of a nonzero residue modulo $q$ is a power of two. Nonzero contributions to $v_q(\sigma(p^a))$ for $p\ne q$ arise from order one, or order two at $p=\pi$, since $v_2(e+1)=1$. Lifting the exponent gives $v_q(a+1)$ in the former case and $v_q(\pi+1)+v_q(e+1)$ in the latter. For $q=3$, its full power therefore divides $(\pi+1)\prod_{p_i\ne3}(a_i+1)$. By AM–GM this last product is at most $(10r)^{12}$ and in fact at most $(10r)^{k-1}$. Since $12\log(820)<0.44\cdot82$ and the inequality persists with $r$, we have $\pi+1>x^{0.56}$, giving $\pi>x^{0.55}$ for $r>82$ (use $10^{0.82}>2$). In particular $3\mid\pi+1$ and $\pi$ is outside the first seven primes by $A_7\le10^{43}$.

If $e\ge5$, the special prime power is retained, and its factor $\pi^{e-1}>x^{2.2}$ can be used in place of the discarded allowance of 1 in (1) at $t=7$, ignoring all extra multipliers. This gives $H(m)>x^{7+2.2}/10^{43}>10^{22}x^8$. Thus $e=1$.

Any supplier $Y=p^a$ of $\pi$ has $a\ge4$. Indeed $\pi\equiv-1\pmod3$ and the order of $p$ modulo $\pi$ must divide $a+1$. If the order is one, $\pi\mid a+1$ instead. Both rule out $a=2$. We may now take $\beta=3/8$.

If $5\mid N$, let $f=2$ or, when $17\mid N$, optionally $f=3$. Use $F=\{3,5\}$ or $\{3,5,17\}$ accordingly. Each $q\in F$ divides $\pi+1$ because its full power is at least $x>\tau(N)$. No member of $F$ contributes to the divisor sum valuation of another since the bases are pairwise noncongruent to 1 modulo each other and their exponents are even. Also $e+1=2$ is coprime to all of them. Multiplying the valuation bounds over these different targets gives
$$
x^f\le\prod_{q\in F} q^{v_q(N)}\le(\pi+1)\prod_{p_i\notin F\cup\{\pi\}}(a_i+1)
\le(\pi+1)(10r)^{k-3}.
$$
There are $k-f-1$ factors in the last product. For $f=3,k=10$ there are just six, so use $(70r/6)^6<(10r)^7$ instead of the per-factor average $10r$. For the others there are at least seven.

Now $\pi\equiv-1\pmod5$ also rules out $a=4$ by the order argument, so $\beta=5/12$ is available. Moreover $Y>2\pi/3>x^f/(3(10r)^{k-3})=:Y_0>x$. It is retained. Whether inside or outside the prefix it provides an additional factor at least $Y_0/x$ over the baseline in (1), since $Y^{5/6}/\sqrt{x}\ge Y_0/x$ for $Y_0\le x^3$. This use of the baseline does not simultaneously count the power of $L$. We obtain the separate necessary inequality
$$
(u+f-1)r-1-(k-3)\log(10r)<22+\log A_t. \tag{3}
$$

## 4. The remaining cases with 5

Suppose $k=10$ and $17\nmid N$. Taking $t=8$, $M=60$, $\beta=5/12$ in (2) yields $r>110$. The final enumeration row now gives $A_9\le10^{109}$. Thus $p_{10}<1+A_9<x$ using $C=1+A_9/(B_9-A_9)$ as an upper bound. This contradicts $\pi\ge x$.

All other cases with 5 use the following rows. In the final two rows choose $f=2$ whether or not 17 is present.

| $k$ | $f$ | $t$ | $M$ | $r_0$ |
|---:|---:|---:|---:|---:|
| 10 | 3 | 7 | 43 | 105 |
| 11 | 3 | 7 | 43 | 82 |
| 11 | 2 (17 absent) | 8 | 60 | 116 |
| 12 | 2 | 7 | 43 | 105 |
| 13 | 2 | 7 | 43 | 82 |

Equation (2) with $\beta=5/12$ implies $r>r_0$ wherever this was not already established. The left side of (3) is increasing thereafter. At $r_0$ even replacing $\log(10r_0)$ by 4 gives a value greater than $22+M$. This contradicts (3).

## 5. Six small primes and the case without 5

Only $k=10,11$ with $3\mid N$ and $5\nmid N$ remain. Here the first six primes can be treated directly, including their mutual divisibilities.

For a prefix $P$ of six bases, abbreviate $A=A_6$, $B=B_6$, $g=\gcd(A,B)$, and set
$$
a_7^*=A\left\lfloor\frac{5B}{B-A}\right\rfloor,\quad
a_8^*=4a_7^*(1+a_7^*/g),\quad
a_9^*=3a_8^*(1+a_8^*/g).
$$
These bound $A_7,A_8,A_9$ using $K=11$. Write $d=\operatorname{ord}_q(p)$ for distinct $p,q\in P$. Define
$$
W=\prod_{\substack{p,q\in P,\ p\ne q\\ d>1,\ d\ \mathrm{odd}}}q^{v_q(p^d-1)}.
$$
For computing $W$, remove powers of two from $q-1$ to get $v$. If $p^v$ is 1 modulo $q$ and $p$ is not 1 modulo $q$, the order is odd and greater than one. Then $v_q(p^v-1)=v_q(p^d-1)$ by lifting since $q$ does not divide $v/d$. The exact checks give
$$
A_6<10^{12},\quad A_8<10^{37},\quad A_9<10^{71},\quad W<10^{39},\qquad (a_9^*)^8 W^3<10^{642}. \tag{4}
$$
All products in the recurrence are below $10^{71}$, so $r>82$ suffices for every sign test. The checker bounds even the tentative next product through length seven by $10^{21}$ before pruning. The 202,466 prefixes counted are those left after requiring the seventh prime's integer upper bound to allow at least the next odd integer. The maximal joint expression occurs at $(3,7,11,47,61,5387)$. Preserving the joint estimate matters because the separate maxima need not occur together.

For $k=10$ we immediately have $p_{10}<1+A_9<x$, contradicting $\pi\ge x$ again. For $k=11$, let $Z$ be the product of the first six full components. All their exponents are even. At a target $q\in P$, order one contributes exactly $v_q(a_p+1)$ by lifting, where $a_p$ denotes the exponent at the source prime. Odd order $d>1$ can contribute at most $v_q(p^d-1)+v_q(a_p+1)$, and even order contributes nothing. Thus
$$
\gcd(Z,\sigma(Z))\le W\prod_{p\in P}(a_p+1)\le W(12r)^6.
$$
The product of the portions of each $a_p+1$ at different target primes is at most $a_p+1$. This avoids counting that whole factor separately for each target.

Because $\sigma(Z)\mid2N$, the part of $\sigma(Z)$ outside these six primes divides $2N/Z$. As $\sigma(Z)>Z$,
$$
N>\frac{Z^2}{2W(12r)^6}\ge\frac{x^{12}}{2W(12r)^6},\qquad
L>\frac{x}{2W(12r)^6}. \tag{5}
$$
This is the supply constraint. If there is little cancellation inside the first six components, the other five must be large enough to absorb the rest.

Take $t=9$ and $\beta=3/8$ in (1), with $a=\log A_9$ and $w=\log W$. Failure of the proposition implies
$$
4r+3\max(0,\log L-1)-8a<176.
$$
In particular $r<186$, giving $(12r)^6<10^{21}$. If $r\le127$, the left side is at least $4r+3(1499-11r)-8\cdot71\ge246$. If $r>127$, use (5) and $8a+3w<642$ from (4). The left side exceeds $7r-3(21+2)-642>178$. Both cases contradict the displayed inequality. This finishes the argument.

## 6. What this says about large common factors

Let $T$ be the product of the components of $m$ with bases greater than 450, and $G=\gcd(T,\sigma(m))$. Using the earlier certificate in Odd-perfect-prime-overlap.pdf, pages 4–5, gives
$$
H(m)\le214638251297560\,D(m)^3\frac{G^3}{\operatorname{rad}(T)}.
$$
For clarity, the certificate bounds $H(s)^2\le M I(s)^{27}D(s)^4$ for $s=m/T$ with $\sqrt{2^{27}M}\le214638251297560$. Use $D(s)\le I(T)G D(m)$ by reducing $I(m)/I(T)$, $T\le GD(m)$ and $I(s)I(T)<2$. For the denominator step, proceed directly. Write $I(m)=U/D$. Then $D(s)$ divides $D\sigma(T)/\gcd(T,D\sigma(T))$. Since $T/\gcd(T,D)=G$, this is at most $D I(T)G$.

Consequently a smallest-component deletion must satisfy
$$
\boxed{G^3>460000\operatorname{rad}(T)D(m)^5.}
$$
The previous seventh-power argument gave $D(m)^4$ here. This corollary alone uses the overlap certificate. It is a necessary lower bound on common factors and does not rule them out.

## Reproduction and open work

With Python 3.9+ and assertions enabled, run the following commands in the companion archive.

    python3 -B verify_eighth.py
    python3 -B crosscheck_six.py
    python3 -B verify_overlap.py

The first program checks the product bounds, the joint six-prime inequality and numerical comparisons. The second uses a sieve, different prefix traversal and a different way of measuring order contributions. The first cross-check run included an impossible even value as the next odd-prime candidate when comparing counts. Requiring the next odd base to be at least the previous one plus two reconciled the counts without changing the main verifier. It reproduces the exact integer maximum. Both use the same underlying mathematical reduction. The optional direct mode of the earlier overlap checker was not needed. The third reproduces the earlier overlap certificate and is needed only for section 6. Corresponding output files are eighth.log, six.log and eighth-overlap.log.

For formalization, the main remaining obligations are proving (1) with the possible missing allowance, certifying the interval recursion including overshooting prefixes, formalizing the joint cancellation bound and checking how the cases cover all exponents. The published lower bounds can remain explicit hypotheses. The argument does not depend on the earlier harmonic-number sieves.

A useful next problem is whether the six-prime supply estimate can be made uniform over a growing prefix without enumerating it. The difficult term is $W$, especially when a small source has high order at a much larger target. The present proof imposes no general upper bound on that multiplicity. It does not establish either the original denominator conjecture or a reverse implication from nonexistence of odd perfect numbers to Ore's conjecture.
