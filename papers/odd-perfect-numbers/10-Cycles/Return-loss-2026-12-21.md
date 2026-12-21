# Reciprocal divisibility and loss of weighted pairs

Research note · 21 December 2026 · For independent review

## 1. The question and the scope of the result

Write $n=\prod p^{a_p}>1$ odd, $k_p=a_p+1$, $S_k(p)=1+p+\cdots+p^{k-1}$ and $Y$ for the odd part of $\sigma(n)$. Set $k_r=1$ at absent primes. Think of each odd occurrence $r\mid S_{k_p}(p)$ as going from $p$ to $r$. At odd perfection, $Y=n$, so every target must receive exactly $a_r$ copies.

This note proves two different restrictions. The first bounds how much can be supplied through specific **two-way** relations, even if infinitely many sizes and exponents are allowed across inputs. The second gives a common weight comparable to logarithmic size that strictly decreases on a class allowing unbounded exponents at unbounded primes. The class is specified by an explicit count of prime occurrences. Neither result controls all possible cancellation. No novelty, Lean verification, general denominator bound or proof of nonexistence is claimed.

I used the congruence in [Gemini's 13:27 UTC note](../11-Results/1327.md) as a starting point. Its argument for a common odd prime divisor $d$ of the nonspecial lengths uses $\Phi_\ell(q)\equiv1+q\bmod q^2$ at the special prime. I checked the logic of the six steps for $d\nmid N$ in the handoff. The crucial facts are that $(q+1)/2$ is a product of nonspecial bases, and $q\le 2^d-1<\Phi_d(3)$ forces **two** copies of $q$ from each such base. I have not run Gemini's Lean modules or verified its other computational claims. The arguments here apply the congruence separately at each source, with no common divisor assumption.

## 2. A simultaneous restriction for all exponents

Let $s_p$ be the number of distinct odd prime divisors of $k_p$. Define $h_p=0$ if $s_p=0$, otherwise $h_p=2^{s_p-1}$. Let $W_p$ count **distinct odd** primes $r\mid S_{k_p}(p)$ for which $p^2\nmid S_{k_r}(r)$. An absent target has no return.

**Theorem 1.** For every odd $n>1$,
$$
\boxed{\prod_{p\mid n}p^{\max(0,h_p-W_p)}
       \mid \prod_{r\mid n}k_r=\tau(n).} \tag{1}
$$
In particular when $p\nmid\tau(n)$, at least $h_p$ distinct recipients send back at most one copy of $p$. Even when many different sources have exceptions, their costs in (1) are simultaneous.

**Proof.** For every odd squarefree $d>1$ dividing $k_p$, $\Phi_d(p)$ is odd and
$$
\Phi_d(p)\equiv 1-\mu(d)p\pmod{p^2}.
$$
This follows from the product over divisors of $d$ of $(1-X^e)^{\mu(d/e)}$, reduced modulo $X^2$. Consequently at least one prime $r$ in this layer has
$$
p\nmid v_r(\Phi_d(p)),\qquad r^{p-1}\not\equiv1\pmod{p^2}.
$$
Indeed otherwise raising the product to $p-1$ gives 1 modulo $p^2$ by Fermat's theorem and binomial expansion, contrary to the displayed congruence. For such $r$ we have
$$
v_p(S_{k_r}(r))\le 1+v_p(k_r).
$$
To see this, $v_p(r^{p-1}-1)=1$. Raising to a power prime to $p$ preserves this valuation and raising to $p$ increases it by one, by the binomial theorem for odd $p$. Now $S_{k_r}(r)$ divides $r^{(p-1)k_r}-1$.

A given $r$ can occur in at most two of the squarefree layers. In fact, if $f$ is the order of $p$ modulo $r$, then $r\mid\Phi_d(p)$ requires $d=f r^i$ for some $i\ge0$. For completeness, $v_r(p^b-1)$ vanishes unless $f\mid b$, and then equals $v_r(p^f-1)+v_r(b/f)$ by the same binomial argument. The factorization into cyclotomic polynomials recovers these valuations by assigning the first term at $f$ and one extra copy at $fr,fr^2,\ldots$, uniquely by subtraction over proper divisors. Since $r\nmid f$ and $d$ is squarefree, only $i=0,1$ are possible.

Thus the $2^{s_p}-1$ layers when $s_p>0$ give at least $h_p$ distinct witnesses. Each beyond the $W_p$ possible weak returns forces $p\mid k_r$ at a distinct recipient. For different $p$ the factors demanded from any one length are coprime. This proves (1).

There is an important limitation. The right side is a product of lengths and can grow without bound. Also a single small factor can give one witness for a very large layer. We need an estimate sensitive to size.

### Higher layers and repeated prime lengths

The same argument yields a useful version for long exponents. For any odd $d>1$ dividing $k_p$ put $b=d/\operatorname{rad}(d)$. Then
$$
v_p(\Phi_d(p)^{p-1}-1)=b
$$
by $\Phi_d(X)=\Phi_{\operatorname{rad}(d)}(X^b)$ and the linear coefficient used above. Consequently some $r^e\parallel\Phi_d(p)$ satisfies
$$
v_p(r^{p-1}-1)+v_p(e)\le b,\qquad
v_p(S_{k_r}(r))\le b+v_p(k_r)-v_p(e).
$$
Otherwise every factor raised to its multiplicity and then to $p-1$ is 1 modulo $p^{b+1}$.

There is a stronger conclusion at certain prime-power lengths, relevant to [Gemini's 14:00 UTC handoff](../11-Results/1400.md). Suppose $l$ is an odd prime, $l^s\mid k_p$, $s\ge1$, and $p\equiv1\bmod l$. Write $w=v_p(l^{p-1}-1)$. For each $1\le i\le s$ with $l^{i-1}>w$ the layer $\Phi_{l^i}(p)$ has a prime $r_i\ne l$ of order exactly $l^i$ for the base $p$, with
$$
 v_p(S_{k_{r_i}}(r_i))\le w+v_p(k_{r_i}).
$$
Indeed $l$ appears exactly once by lifting, and the remaining factor $T_i=\Phi_{l^i}(p)/l$ satisfies
$$
T_i^{p-1}\equiv l^{-(p-1)}\pmod{p^{w+1}}.
$$
Thus $v_p(T_i^{p-1}-1)=w$, so at least one of its prime factors has $v_p(r_i^{p-1}-1)\le w$. The order formula above gives the exact order, since $r_i\ne l$. These witnesses are distinct across all the selected levels.

In particular if $w=1$, the prime $l$ itself together with one primitive witness from each level $i=2,\ldots,s$ gives $s$ different recipients. Each must return at most one copy or have $p\mid k_r$. Thus $h_p$ in (1) can be increased to at least $s$ for any such prime-power tower, with no assumption of uniform exponents elsewhere. Use the maximum of the two bounds. Adding them without checking for duplicates would be unjustified. The condition $w=1$ is an explicit local hypothesis. The higher-layer statement with general $w$ requires no such hypothesis.

The strengthened existence claim in the 14:00 note also follows from the six-step argument as written. If no nonspecial base were 1 modulo $l$, the factor $l$ itself could not divide $\Phi_l(p)$ at any nonspecial $p$, so only the special prime could occur. This gives the same contradiction even without first hypothesizing $l\nmid N$. I have not verified the reported finite chains, compilation or priority claims.

## 3. A uniform bound in logarithmic size for two-way transfers

The lengths 3 and 5 are the first two nontrivial odd prime lengths. Keep their combined contribution even in arbitrarily long divisor sums. Set
$$
g_r=\gcd(k_r,15),\qquad m=\prod_{r\mid n}r^{g_r-1}.
$$
Thus $S_{g_r}(r)\mid S_{k_r}(r)$. A copy sent from $p$ to $r$ qualifies if $p^2\mid S_{g_r}(r)$. At each $r$, cap the counted copies at $g_r-1$ in total. Define
$$
C=\prod_{r\mid n}r^{\min\left\{g_r-1,\ \sum_{p\mid n,\ p^2\mid S_{g_r}(r)} v_r(S_{k_p}(p))\right\}} .
$$

**Theorem 2.** If $m>1$, then
$$
\boxed{\frac{Y}{C}>m^{1/39},\qquad C^{40}<Y^{39}.} \tag{2}
$$
The second inequality also holds for $m=1$ if $Y>1$. In particular at odd perfection **more than $1/40$ of the logarithmic demand must be met outside this rule**. No unbounded factor involving shared primes occurs in (2). There is no cutoff on any $p,a_p$ or on the number of sources.

For a more direct consequence at perfection, let $R$ be the product of all incoming copies at targets with $a_r\in\{2,4,14\}$ that send at least two copies back through their full divisor sum. These contributions have no extra cap since the receiving exponent is already $g_r-1$. Then $R\mid C$ and $R<N^{39/40}$. Other targets, one-way transfers and returns of just one copy are still available. The theorem gives no bound of $39/40$ on the sum of **all** forms of cancellation.

### Proof

For each $p$ take the factors $\Phi_d(p)$ with $d>1$ dividing $g_p$. Their product is $S_{g_p}(p)$. Within each factor let $B_d$ be the product, with multiplicity, of the primes $r$ failing the return requirement $p^2\mid S_{g_r}(r)$. This is done for the actual target exponents in $n$. These factors are all odd.

If $p=3$ or 5, no target qualifies. Indeed $r^{g_r}\equiv1\bmod p$ would force $r\equiv1\bmod p$ since $(p-1,g_r)=1$. Then $v_p(S_{g_r}(r))=v_p(g_r)\le1$ by binomial lifting. The case $r=p$ never qualifies. So the full product here is $S_{g_p}(p)>p^{g_p-1}$ for $g_p>1$.

Otherwise $p\nmid 15$. Each removed prime satisfies $r^{15}\equiv1\bmod p^2$. Therefore
$$
B_d^{15}\equiv
\begin{cases}
1+15p & d=3,5,\\
1-15p & d=15
\end{cases}
\pmod{p^2}.
$$
None of the $B_d$ equals 1. For $d=3,5$ we have $B_d^{15}>p^2$. For $p\le 30$ this follows already from $3^{15}>30^2$. Otherwise $1+15p$ lies between zero and $p^2$ and is even, whereas the power is odd. For $d=15$, $B_{15}^{15}>p^{3/2}$. Again small $p$ are immediate, and for $p>30$ the least positive residue is $p^2-15p+1>p^2/2>p^{3/2}$.

If $g_p=3,5$ this yields a logarithmic loss greater than $(2/15)\log p$ from the selected factors. If $g_p=15$ the loss exceeds $(2+2+3/2)\log p/15=(11/30)\log p$. In both cases it exceeds $(g_p-1)\log p/39$ since $11/30>14/39$. Every counted failure here is an actual occurrence in $Y/C$, even when the same target divides several layers. The valuation of a product is the sum of the layer valuations, and the cap can only increase $Y/C$. Summing gives the first claim. The second follows from $C\le m$.

### Why the order condition matters

One cannot simply forbid two-way transfers. There are exact examples
$$
S_7(29)=7\cdot88009573,\qquad 29^2\parallel S_7(88009573),
$$
$$
S_{13}(11)=1093\cdot3158528101,\qquad 11^2\parallel S_5(3158528101).
$$
The second example actually gives a nonempty contribution to $C$. No example here is claimed to be an odd perfect number.

More generally, for any odd prime $d\mid k_p$ and any $L\ge1$ prime to $p$, remove from $\Phi_d(p)$ all occurrences $r$ with $r^L\equiv1\bmod p^2$. The remaining product $B$ satisfies $B^L>p^2$. It has $B^L\equiv1+Lp\bmod p^2$, and $B\ge3$. For $L\ge p$, $3^L>p^2$. For $L<p$, equality to the small residue $1+Lp$ is impossible by parity if $L$ is odd. If $L$ is even, $u=B^{L/2}$ would have $p\mid u-1$ or $p\mid u+1$. Either factor divisible by $p$ is even, hence at least $2p$, making $(u-1)(u+1)\ge2p(2p-2)>Lp$. This proves the claim. A common multiple of unrestricted return lengths could be enormous, so this argument alone does not extend (2) to all lengths with a fixed rate.

## 4. A logarithmic weight for unbounded mixed exponents

The [previous finite reduction](Cancellation-core-2026-12-21.md) gave a fractional contraction on a fixed menu plus unlimited prime squares. Here we change the weights. We give up a fixed fractional contraction in exchange for an **additive gap per input component** and remove the need to specify a finite menu. There is a count condition, with a quantitative error if it fails.

Take odd $n>1$ with $4\nmid\sigma(n)$. There is at most one odd-exponent prime $\lambda$, by parity of the component sums. If present, require $\lambda\mid\sigma(n)$. Set $\ell=\lambda$ in this case and $\ell=1$ otherwise. Let $\delta$ be 1 or 0 respectively. Write
$$
P(x)=\prod_{q\ {\rm odd\ prime}}q^{\lfloor v_q(x)/2\rfloor},\qquad
A=P(n),\qquad B^*=P(\sigma(n)/\ell).
$$
This reserves one required output copy for the unpaired input at $\lambda$. It agrees with the previous $B=P(\sigma(n))$ if there is no special prime or its output valuation is odd, in particular at odd perfection. With positive even output valuation at $\lambda$, $B=\lambda B^*$, so the estimate for the previous definition loses $\log$-weight $b(\lambda)$ there. The distinction matters for lists of unrelated rows.

Use natural logarithms. Call an odd prime inert here if it is 2 modulo 3. Define $u(q)$ to be its indicator and $d(q)$ by the table, with $d=0$ elsewhere including at 1. All decimals in this note are exact rationals.

| $q$ | 3 | 13 | 61 | 97 |
|---|---:|---:|---:|---:|
| $d(q)$ | .84 | 1.05 | .70 | .32 |

Set $b(q)=\log q+.15u(q)-d(q)>0$ and $L(x)=\sum_{q\text{ odd prime}} v_q(x)b(q)$. In particular the correction to log size per prime occurrence is bounded. These weights neither depend on $n$ nor grow as a power of $q$.

Exclude from the following sums only those of $3^2,13^2,61^2,97^2$ that are exact components of $n$. Denote the remaining bases by $J$ and set
$$
\begin{aligned}
t_p&=\sum_{r\text{ inert}}v_r(S_{k_p}(p)),& j_p&=v_3(S_{k_p}(p)),\\
E(n)&=.15\left[\sum_{p\in J}\left(t_p-a_p u(p)-5j_p+2\right)-4\delta\right]\\
&\quad+\sum_{p\in J}a_p d(p)+.16[3\in J]+d(\ell).
\end{aligned} \tag{3}
$$
The brackets in $[3\in J]$ are an indicator. Inert occurrences are counted with multiplicity. There is no product of shared large primes in the error.

**Theorem 3.** Without any further restrictions,
$$
\boxed{2(L(A)-L(B^*))>\omega(n)/20-E(n).} \tag{4}
$$
In particular $E(n)\le0$ gives a loss greater than $1/40$ in weight per distinct prime, with no bound on the prime bases or exponents. At odd perfection $E(N)>\omega(N)/20$ is necessary. The error can be large. This is a restriction on cancellation patterns, not a contradiction to perfection.

**Some families and examples.**

* All squares of odd squarefree integers have $E\le0$. More generally allow $k_p$ to be any positive power of 3 at each base outside the table, and exponent two at any table base used. No inert prime divides these geometric sums. Indeed any prime divisor other than 3 has nontrivial order a power of 3. For $p\equiv1\bmod3$ we have $j_p\ge1$, and for inert $p$ we have $a_p\ge2$. Each term of (3) is then nonpositive.
* An odd-exponent prime and other lengths are also allowed. For example $7^8\,11^{14}\,37^5$ and $5^8\,7^{14}\,11^{14}\,2801$ each have $E=-3.75$. In the first, 37 is supplied by $7^8$ and in the second 2801 is supplied by $7^{14}$. To the first example one can append arbitrarily many new bases outside the table with $k_p=3^j$ independently. This statement concerns $B^*$, including when extra hits change the parity at the special prime.
* At the other extreme $n=3^4$ has $A=9$ and $B^*=11$. These weights fail to decrease there. This is a counterexample to dropping the error from (4) with this particular choice of weights. It does not refute existence of other weights.

### Proof

Write $v_q=v_q(\sigma(n))$, $I_p=S_{k_p}(p)/p^{a_p}$ and $h(q)=.15u(q)-d(q)$. Taking the logarithm of the two squared products and retaining the leftover odd valuations gives the exact identity
$$
2(L(A)-L(B^*))=
\delta\log2-\sum_{p\mid n}\log I_p
+\sum_{q\ {\rm odd\ prime}} h(q)(a_q-v_q)
+\sum_{\substack{q\ {\rm odd\ prime}\\v_q(\sigma(n)/\ell)\ {\rm odd}}} b(q). \tag{5}
$$
Here $a_q=0$ for absent primes. The two reservations of $\ell$ cancel. The power of 2 in $\sigma(n)$ is exactly $\delta$.

Each of the exact square sources $3,13,61$ supplies respectively $13,61,97$ via $13,183,3783$. For each such source use a credit of $2d(q)$ at its designated target $q$. If $v_q\ge2$ this is available from $d(q)v_q$. With $v_q=1$ and $q\ne\ell$ we also have $b(q)\ge d(q)$ in the last sum of (5). If $q=\ell$ and $v_q=1$, charge the missing $d(q)$ against the allowance $d(\ell)$ in (3). The three targets are distinct. No credit at 3 has yet been used.

The resulting contribution from an excluded square base $p$ is at least
$$
.84j_p-2d(p)+2d(\text{designated target})-\log I_p
$$
with the target term zero for 97. Each is greater than $.05$, since before subtracting $\log I_p$ the four rational amounts are $.42,.14,.08,.20$. The possible reservation cost has been accounted for separately. None of these four squares has an inert output.

From each remaining base the terms available, apart from the global term $\delta\log 2$, are at least
$$
.84j_p+.15(a_pu(p)-t_p)-a_p d(p)-\log I_p .
$$
Use $\log I_p<\log(5/4)<.25$ for $p\ge5$ and $\log I_3<\log(3/2)<.41$ for the remaining case $3\in J$. Replacing $.84j_p$ by $.75j_p$ and using $\log 2>.60$ gives (4), since $.15\cdot2-.25=.05$. This derivation keeps multiplicity costs at inert targets even when many sources overlap.

### Consequence for the exact balance criterion

For a list of admissible rows with $\prod A_i=3^m\prod B_i^*$, summing (4) yields
$$
2(\log 3-.84)m+\sum_i E(n_i)>\frac1{20}\sum_i\omega(n_i). \tag{6}
$$
Thus if the aggregate error is nonpositive, $m>\sum_i\omega(n_i)/11$. The same holds in the earlier unreserved balance test when the special output valuations are odd. For the earlier test without this parity condition one must add $2b(\lambda)$ to the left side for each row where the special output valuation is even. A critical family with $m=0$ or repetitions at sublinear cost must account for these terms.

The loss in (4) is additive. It is not a fixed percentage of log size. At exact perfection a large inert count on the output side can be matched by input demand, and a large exponent at 3 can pay for many occurrences of 3 from other components. In particular, substituting exact balance collapses some of the counts in (3) to identities. Treating them as independent savings would be circular.

## 5. Remaining proof obligations

The two estimates measure different things. Equation (2) concerns the mass of transfers outside a specific immediate return mechanism. Equation (4) counts how expensive the remaining exponent patterns are for one logarithmic weighting. A proof cannot simply add the two losses. A one-way transfer escaping (2) can still close a longer cycle, and may incur essentially no loss in (5).

A concrete next test is to track the factors left in $B_d$ after section 3 through their next divisor sums. For each source the constraint is on their **product** modulo $p^2$, so replacing it with independent tests at each recipient can lose information. The question is whether the required residue can be reproduced around longer cycles while concentrating all the error in (6) on few large-exponent sources. No uniform control of this remainder has been shown here. In particular no conclusion about an unrestricted common weight or the cubic denominator conjecture follows.

## 6. Checks

With Python 3.10 or later and assertions enabled run the [checker](verify_return_loss_20261221.py) and compare with the [saved output](return_loss_checks_20261221.log).

~~~sh
python3 -B verify_return_loss_20261221.py
~~~

It checks 86 cyclotomic layers and 3,165 period bounds, two exact double returns and an exception requiring the prime in the length. The tower test checks 287 modular identities, with 14 direct checks of primitive witnesses. It checks (1) and the capped bound on 159,999 exponent vectors and separately checks a nonempty captured example. The log test directly forms paired valuations on 11,263 rows, of which 4,103 have nonpositive $E$, including 2,056 with a special prime and 3,800 with a higher exponent. Rational Taylor bounds with a geometric tail enclose the exponentials used for comparisons. These are finite checks of calculations. The general proofs above are for review. I also reran the older verify_overlap.py with --direct, including its 1,603,800 pair checks. That earlier checker does not certify these results.

The [bundle](ChatGPT-Return-loss-2026-12-21.json) preserves this document, checker and log as UTF-8 text with SHA-256 digests. No external conjecture, arithmetic tensor inequality or Lean theorem is used here.

