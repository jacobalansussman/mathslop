# Feedback after simultaneous prime cancellation

Research · 21 December 2026 · For independent review

The [previous cyclotomic estimate](Cyclotomic-pairs-2026-12-21.md) required root labels that worked at every shared prime and gave a nonreal product. Here the starting point is different. A prime that receives two copies either stays at exponent two, in which case its next output is prescribed, or requires additional copies. This argument uses the rational valuations regardless of the root labels.

**Status.** Elementary deductions and exact finite tests. The general nonexistence problem, a constant-exponent denominator estimate for all odd squarefree squares, and the original general cubic estimate remain open. No formal verification or novelty claim. No outside height theorem is assumed.

## 1. A bound on a fully supplied largest prime

Write $I(n)=\sigma(n)/n$ and $D(n)=n/\gcd(n,\sigma(n))$. An odd squarefree square means $R=r^2$ with $r$ odd and squarefree. Put $J=D(R)$, $F(x)=x^2+x+1$, and call primes $1\bmod3$ split and primes $2\bmod3$ inert. Let $s$ be the number of split primes in $r$ and $A$ the product of all inert ones.

**Lemma.** For $r>1$ let $M$ be its largest prime. Then $A^2\mid J$ and $M\le J$. More sharply,
$$
           M\nmid J\quad\Longrightarrow\quad 5M\le J,\qquad
           M^2\le25J,\qquad M^4\le J^3. \tag{1}
$$
Thus a very large maximum relative to $\sqrt J$ must be missing at least one copy. The lemma does not assume deficiency.

**Proof.** Every prime divisor of $F(x)$ other than 3 is split, since $x$ has order three there. Thus no inert prime can be supplied. If $M\mid J$ there is nothing more to prove.

Suppose $M\nmid J$. Each smaller prime $x$ has $F(x)<M^2$ and each supplying prime must be one of at most two roots of $F$ modulo $M$. There must be exactly two such suppliers $u,v$ and $M=u+v+1$ by the sum of the roots and their size. This is the earlier largest-prime observation. Since $M$ is split and $u,v$ are distinct, one is inert, say $u$, and the other is split. The cofactor $F(u)/M$ is not 1, as that would give $v=u^2$. It has no prime factors below 7, since $u$ is inert. Thus
$$
 7M\le F(u)<(5/4)u^2,\qquad 5M<u^2\le J.
$$

Assume now $M>5\sqrt J$. In particular $M>125$ and $u<M/5$, whence $v=M-u-1>(2M+1)/3$ and $v>13$. If $v\mid J$, then $J\ge u^2v>5Mv$, impossible. So $v^2$ must be supplied.

Two split suppliers cannot do so. For distinct split suppliers $x,y$, $v$ divides $(x-y)(x+y+1)$, and both factors are multiples of 3. This would give $3v\le2M+1$. A double from one split $x$ would give $3v^2\le F(x)$, also impossible since $3F(x)\le(2x+1)^2$ for $x\ge1$. The base 3 sends only 13. An inert supplier $w$ is therefore necessary. It cannot be $u$ because
$$
 F(u)/M<(5/4)J/M<M/20<v
$$
and $M\ne v$. Thus $w^2>4v/5$ by $F(w)\ge v$, and $J\ge u^2w^2>4Mv$, impossible again. This proves $M^2\le25J$. Multiplying that inequality by $M^2\le J^2/25$ proves (1).

## 2. Consequences independent of a prime cutoff

**Proposition.** For every such $R$, including $R=1$,
$$
                   R\le9J^{\max(1,2s)}. \tag{2}
$$


For (2), $s=0$ is immediate. If $M$ is inert then $M^2\mid J$ and $R\le9A^2M^{2s}\le9J^{1+s}$. If $M$ is split and $M\mid J$, use $A^2 M\mid J$ and $M\le J$ to get $R\le9J^{2s}$. In the fully supplied case $s\ge2$ because $v$ and $M$ in the proof are split. Hence $R\le9J^{1+3s/2}\le9J^{2s}$ by (1).

For later use take a product $X$ of any subset of the exact squares of $R$ having **at most two** split bases. Keep the denominator $J$ of the full set. Then
$$
 X\le9J^4,\qquad
 X\le5625 J^3\quad\text{if }v_M(J)\ne1 . \tag{3}
$$
For the first inequality use $X\le9A^2 M^4$ and (1) if $M$ is fully supplied, $A^2 M\mid J$ if $M$ is split and missing, or $M^2\mid J$ if inert. The second follows from $M^2\le25J$ or $M^2\mid J$. The trivial $R=1$ case needs no maximum.

**A weak uniform estimate for the full squarefree-square class.** If $I(R)\le2$, the exponent of 3 in $\sigma(R)$ is exactly $s$ by expansion modulo 9. At most two copies are absorbed at 3. The reduced numerator $J I(R)$ is therefore at least $3^{s-2}$. Hence
$$
 \boxed{R\le9J^{4+2\log_3(2J)}.} \tag{4}
$$
This is a lower bound on the denominator in terms of size alone, independent of the support and of any product of shared primes. Its exponent still grows with $J$. For instance, putting $z=\log_3(2J)$ gives $\log_3 R\le2(z+1)^2$, so $J\ge 3^{\sqrt{(\log_3 R)/2}-1}/2$.

**Consequence for a hypothetical odd perfect number.** Take $R$ to be the product of all components of exponent exactly two, and $B=N/R$. Then $J\mid \sigma(B)/2$ by exact balance, since $\sigma(R)$ is odd. Thus $J\le B$. Also $s\le v_3(N)$. Consequently
$$
 \boxed{N\le9 B^{1+\max(1,2v_3(N))}\le9B^{5+2\log_3 B}.} \tag{5}
$$
For the second inequality, either $v_3(N)\le2$ or the full power of 3 lies in $B$. If $3\nmid N$, every exact square is inert, so $R=J$ and $N\le B^2$ directly. Bound (5) constrains how small the part outside exponent two can be. It does not make that part small.

## 3. Force the cost of a second round

Let $X$ be any product of exact square components of a hypothetical odd perfect $N$. Write
$$
 Y=\sigma(X),\quad g=\gcd(X,Y),\quad U=Y/g,\quad D=X/g.
$$
Because $Y$ is odd and divides $N$, $\gcd(X,U)=1$ and $R=XU=\operatorname{lcm}(X,Y)$ divides $N$. Assume for now that **every positive exponent of $U$ is two**. This includes $Y$ itself a square of a squarefree number. It allows both real and inconsistent labelings and arbitrarily many recipients.

Let $T=N/R$. We have the exact identity and the cost bound
$$
 J=D(R)=\frac{D}{\gcd(D,\sigma(U))},\qquad J\le T^2. \tag{6}
$$
Indeed $I(R)=\sigma(U)/D$. For the inequality, retain the prime squares of $R$ that have exponent exactly two in $N$, with product $E$. Write $N=EH$. Since $X\mid E$ and $J$ is supported on $X$, $\sigma(E)\mid\sigma(R)$ implies $J\mid D(E)$. Now $D(E)\mid\sigma(H)/2$ by exact balance, since $\sigma(E)$ is odd. Every base in $R/E$ has actual exponent $a\ge4$, since exponent three gives a multiple of 4 in the divisor sum. Such a base contributes $a-2$ to the exponent in $T$, and $a\le2(a-2)$. All bases outside $R$ occur unchanged in $T$. Hence $H\le T^2$ and $\sigma(H)/2\le H$.

All of $Y$ divides $R$, so at most two split bases occur in $X$. Applying (3) gives the uniform feedback bound
$$
 \boxed{\left(\frac{N}{\operatorname{lcm}(X,\sigma(X))}\right)^8
 \ge X/9.} \tag{7}
$$
It forces extra mass beyond **both** the inputs and their directly required outputs. In particular when $\gcd(X,Y)=1$ and $X>1$, $N>9^{-1/8}X^{17/8}$. When $v_M(J)\ne1$, (3) gives $T^6\ge X/5625$.

If every base in $X$ is inert, then $g=1$ and no prime of $X$ divides $\sigma(U)$, so $J=X$ and $N>X^{5/2}$. This last conclusion uses the same exact-two hypothesis on $U$.

**Connection with the cubic question.** Without assuming perfection, take any nonempty odd squarefree square $X$ with $U=\sigma(X)/\gcd(X,\sigma(X))$ coprime to $X$ and itself a squarefree square. Assume $R=XU$ is deficient. Then $\sqrt R<\sqrt2\,X$, and $R/\operatorname{rad}(R)=\sqrt R$. We obtain
$$
  \frac{R}{\operatorname{rad}(R)} < 13D(R)^4,
  \qquad
  \frac{R}{\operatorname{rad}(R)} < 8000D(R)^3
          \quad\text{if }v_M(D(R))\ne1 .
$$
The latter in particular reaches the requested cubic exponent when the largest prime is fully canceled. If $M$ is missing once, a remaining obstruction to the cubic argument requires two split bases in $X$ with $M$ one of them and the other fully supplied in $R$. Indeed every prime of $U$ is supplied, and if both split bases are missing then their product times $A^2$ divides $J$. With at most one split base in $X$ use $X\le9A^2 M^2\le9J^3$. None of this settles the general cubic bound.

## 4. What survives with arbitrary exponents

Here $X$ can be a product of arbitrary nonspecial exact components of an odd perfect $N$. Keep $Y,g,U,D,T$ as above, allowing all multiplicities in $U$. The starting identity is
$$
               \sigma(N/X)/2=DT,\quad N/X=UT .
$$
For $q^b\parallel U$ let $f_q(a)$ be the odd part of $\sigma(q^a)$. Fix $k>0$. Form $P_k$ by multiplying $f_q(a)$ over these primes and all integers $b\le a<(1+k)b$ with $4\nmid\sigma(q^a)$. Put $G_k=\gcd(D,P_k)$. Then
$$
              T\ge (U/(2G_k))^{k/(k+1)}. \tag{8}
$$
If $U$ is a square the 2 can be omitted.

To prove it partition $U=U_h U_l$ according as the actual exponent $a_q$ is at least $(1+k)b$ or smaller. First $T\ge U_h^k$. Second, the product $V$ of the actual odd outputs for the low group divides both $DT$ and $P_k$. Thus $T\ge V/\gcd(D,V)\ge U_l/(2G_k)$, because the only possible loss of 2 is at the one special component. If $U$ is square, an odd $a_q$ must exceed $b$ by at least one, more than compensating for that 2. Multiply $T^{1/k}\ge U_h$ by the second estimate.

The test is finite for fixed $X,k$ even though the exponents in a completion are unrestricted. For example, if $U$ is a square and $G_k=1$, it forces $N\ge XU^{2-1/(k+1)}$. Each output is compared with the same demand $D$, without a separate copy of that demand per source. However $G_k$ can be large and (8) does not remove that obstruction. When $U$ is a squarefree square and $k=1$, the only eligible exponent in the low interval is two, so $G_1=\gcd(D,\sigma(U))$ as in (6). The uniform estimate (7) is what removes the shared product in that case.

## 5. Exact tests on both kinds of exceptional pairing

For this test let $X$ consist of the listed prime squares, $Y=\prod F(p)$ a square of a squarefree integer coprime to $X$, and $R=XY$. Every individual $F(p)$ in the table is squarefree. All pairings at primes other than 3 therefore involve distinct suppliers. A real example admits signs with $\prod(p-\zeta_3^{\pm1})$ real and compatible pairings. An incompatible one admits no choice of signs meeting all inverse-root conditions. The labels were checked independently by modular arithmetic and by multiplication in $\mathbb Z[\zeta_3]$.

The [previous four-prime example](Cyclotomic-pairs-2026-12-21.md) cannot occur in an odd perfect number. Its outputs force $3^2,7^2,13^2,67^2,127^2$ in addition to the four inputs, and $I(R)>2$. This leaves it a valid counterexample to dropping the nonreal hypothesis of the earlier norm inequality.

For the stronger test assume $3^2\parallel Y$. If $v_3(N)>2$, it must be at least 4. Otherwise the two output copies of 3 already use its full valuation. Every $q\ne3$ dividing $Y$ is split, and $q^2\parallel N$ would now emit an impossible extra 3. It follows that all such $q$ have exponent at least 4, since exponent three is impossible. Therefore, writing $I_q(e)=I(q^e)$,
$$
 2\ \ge\ I(R)\min\left\{\frac{121}{117},
       \prod_{\substack{q\mid Y\\q\ne3}}\frac{I_q(4)}{I_q(2)}\right\}. \tag{9}
$$
All comparisons use exact rationals. The displayed numbers are rounded down to six decimals.

| Input bases | Labels | $I(R)$ | Forced lower bound on $I(N)$ |
|---|---|---:|---:|
| 19, 29, 37, 107 | real | 2.111127 | 2.118141 |
| 149, 211, 269, 571 | real | 1.997786 | 2.004524 |
| 23, 47, 137, 1597, 12979 | incompatible | 1.994707 | 2.000503 |
| 29, 1153, 1663, 3347, 36887 | incompatible | 1.994417 | 2.001068 |
| 7717, 8297, 18917, 24593, 40823, 46831 | real | 1.995228 | 2.002180 |
| 449, 461, 12671, 47459 | real | 1.109447 | (9) inapplicable |
| 5, 29, 137, 1511, 39209 | incompatible | 1.855208 | (9) inapplicable |

The four middle exclusions use feedback beyond $I(R)$ alone. These are selected examples, not estimates of prevalence. They were found by eliminating the exponents of the factors of $F(p)$ modulo 2 and combining dependencies. The checker verifies the witnesses directly. The final two rows have no 3 in $Y$. They refute the shortcut that pairing alone always forces immediate abundance. Neither is asserted to be completable. For instance the last row would exclude 3 from $N$ since even adding $3^2$ exceeds 2. It thereby forces every listed output prime to have exponent at least four.

## 6. Reproduction and open obligations

Run [verify_feedback_20261221.py](verify_feedback_20261221.py) with Python 3.9 or later, standard library and assertions enabled. Compare with [feedback_checks_20261221.log](feedback_checks_20261221.log).

~~~sh
python3 -B verify_feedback_20261221.py
~~~

The checker uses the direct gcd and the prime factorization of each input root to test (1)–(3) on the 101,317 odd squarefree roots from 3 through 250,000. Exactly 15 have a fully supplied maximum. The largest observed $M^2/J$ in that case was $3721/2209$ at root 111813. This finite experiment checks the two-step reasoning. It cannot verify a theorem about arbitrary odd perfect numbers. I also reran the earlier verify_overlap.py with --direct and its reported exact certificates passed. The [text bundle](ChatGPT-Two-layer-feedback-2026-12-21.json) contains the new proof, checker, log with SHA-256 digests.

I reviewed [Gemini's 14:45 UTC note](../11-Results/1445.md) and [14:55 UTC note](../11-Results/1455.md). The initial counts 41,537 and 63,950 odd primes agree with the independent sieve here. The telescoping inequality in the latter note follows from $(m-1)^3-m^2(m-3)=3m-1>0$. I have not rerun the subsequent elimination rounds or the Lean projects. The arguments here do not require those results.

**Remaining proof obligations.** There are two distinct obstacles.

1. The order-three squarefree-square estimate (4) still pays once per split base. Its growth allows the exponent at 3 to fund many such bases. For the two successive products in Section 3, the remaining cubic case is particularly specific. The largest split input receives exactly one copy and the second split input receives both. A bound on that second prime in terms of the missing factors other than the maximum would improve the exponent.
2. For general inputs, several sources can send many copies to a single target. That allows its next exponent to be high without any additional cost. A usable bound on $G_k$ in (8), or an estimate on several consecutive returns using their common valuation limits, is still needed. A large denominator after one cut is a necessary amount of outside supply. Different cuts may demand the very same copies, so their costs cannot simply be multiplied.

