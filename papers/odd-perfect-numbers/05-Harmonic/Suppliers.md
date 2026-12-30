# How large must a second supplier of a prime be?

**Jacob Sussman** · AI-assisted proof draft for review

We assume the logarithmic frame inequality [(F)](Jets.md#2-the-exact-height-input) and use [the affine divisor-chain argument](Branches.md). The polynomial calculation in Section 5 is unconditional. [Finite checks](source/Suppliers-source/verify.py) test that calculation.

## 1. A bound on a second input

Write $S_a(X)=1+X+\cdots+X^a$ and let $\Phi_d$ be the $d$th cyclotomic polynomial. Work at scale $H\to\infty$ with the field of rational sequences of log height $O(H)$ modulo a nonprincipal ultrafilter and the subfield $F$ of height $o(H)$, as in [Branches, Section 2](Branches.md). All limits are along this filter. The statements hold on each filter satisfying their hypotheses.

Build an affine locus as in [Branches, Section 3](Branches.md) by adjoining integers of negligible log radical with their inverses, and by factoring nonzero regular functions into pairs of positive integers. Use the actual relations over $F$ at each stage. Denote the current locus by $B$, its field by $E=F(B)$. Suppose an odd prime $p$ of log size comparable to $H$ is the next chosen divisor of a previous nonzero regular function, and $p$ is transcendental over $E$. In particular one may take a divisor of $Y-1$ from [Subproducts, Theorem 1](Subproducts.md), where $Y$ is a large prime power of growing least prime factor of the exponent and the complementary factor has positive limiting log size divided by $H$. More generally $p$ may be a later prime on a path, under the stated transcendence condition.

Let $q$ be a prime, $\log q\asymp H$, dividing $\Phi_d(p)$ for fixed odd $d>1$. Suppose a different odd prime $v\ne p$, of log size $O(H)$, satisfies
$$
                        m=v_q(S_a(v))\ge1
$$
for a fixed even $a\ge2$. Fix the value of $m$ on the filter, possible by size. No construction hypothesis is imposed on $v$.

**Theorem 1.** Under (F), if $\gcd(d,a+1)=1$, then
$$
                      \log v\ge m\log q-o(H).
 \tag{1}
$$
If $d=\ell^s$ is a power of an odd prime, then
$$
 \log v\ge
 \begin{cases}
           m\log q-o(H), & m=1,2,\\
           (m-1/(\ell-1))\log q-o(H),& m\ge3 .
 \end{cases}
 \tag{2}
$$
In this prime-power case every violation of (1) by a positive multiple of $H$ requires $m\ge3$, $\ell\mid a+1$, and
$$
 \frac{\log v}{\log p}\longrightarrow
           m\varphi(d)-\ell^{s-1},\qquad
 \lim\frac{\log q}{\log\Phi_d(p)}>1-\frac1{m(\ell-1)} .
 \tag{3}
$$

Thus in an odd perfect number, if the first supplier $p$ has a fixed exponent, meets our hypothesis, and $q$ occurs to exponent two, the remaining copy, if supplied by an ordinary prime, must come from one of log size at least $(1-o(1))\log q$ when $d$ is a prime power. Indeed the proof below also gives $v_q(\Phi_d(p))=1$, and a prime $q$ this large cannot divide two distinct fixed cyclotomic factors of the same row. For a growing length at $p$, the conclusion concerning another supplier applies whenever there is one. These are asymptotic restrictions on sequences, with no finite search threshold implied.

## 2. Several cyclotomic factors at once

Fix a finite nonempty set $\mathcal D$ of odd $d>1$ and an integer $M\ge1$. For any odd prime $v\ne p$ of log size $O(H)$ and any fixed even $a\ge2$ set
$$
      U=\sum_{d\in\mathcal D}
              \log\gcd(\Phi_d(p)^M,S_a(v)).
$$
This can count an unbounded number of target primes. No individual target of log size comparable to $H$ is required.

**Theorem 2.** Assume (F). If $U\ge\log v+\delta H$ for a fixed $\delta>0$, then there are fixed integers $0\le m_d\le M$, some positive, and a fixed polynomial $R\in\mathbb Q[X]$ such that, writing $L(X)=\prod_d\Phi_d(X)^{m_d}$,
$$
 U=\log L(p)+o(H),\quad
 v=R(p),\quad \deg R<\deg L,\quad L(X)\mid S_a(R(X)).
 \tag{4}
$$
For each $m_d>0$ the value $R(\zeta_d)$ is a nontrivial root of unity of order dividing $\gcd(d,a+1)$ for a primitive $d$th root $\zeta_d$. Moreover, the $m_d$ may be chosen to give the displayed estimate for $U$ term by term.

### Why the second input has to be algebraic

Adjoin $p$ and its cofactor to $B$. Denote by $\eta_0$ the log top form of the earlier locus and use $\eta_0\wedge d\log p$ on the new one, as in [Branches, Section 3](Branches.md). With $f=\prod_{d\in\mathcal D}\Phi_d$, at each prime dividing $f(p)$ use a selected base frame followed by $f(p)$ instead of $p$. The log determinant gains come from $pf'(p)/f(p)$ relative to the base determinant. At the finitely many primes of the fixed nonzero resultant of $f$ and $Xf'$ keep this replacement only if the quotient has absolute value greater than 1. Use the selected charts on the new locus elsewhere. The sum of gains is at least $\log f(p)-O(1)$ up to the negligible chart errors, by the integer Bézout identity. The additional charges are at most $\log\operatorname{rad} f(p)$. Hence
$$
                  \log(f(p)/\operatorname{rad} f(p))=o(H).
 \tag{5}
$$
In particular every prime of log size comparable to $H$ occurs at most once in $f(p)$.

Suppose $v$ is transcendental over $E(p)$. Append $v$ to the frames in this argument, with the additional derivative $v\partial/\partial v$. This costs at most $\log v$. At primes dividing $f(p)$ use $S_a(v)$ instead when the log determinant increases. The additional determinant factor is $vS'_a(v)/S_a(v)$ and we incur at most the single charge already budgeted there. By the same resultant argument the additional gain is at least
$$
                 \sum_{r\mid f(p)} v_r(S_a(v))\log r-O(1),
$$
where $r$ runs through prime divisors. This bounds $U$ from below up to $o(H)$ since the common prime powers of distinct $\Phi_d(p)$ have bounded gcd by fixed resultants. More explicitly the extra capped contributions at a repeated prime $r$ are bounded by $M$ times the sum over pairs of the log gcd contributions there. Thus (F) implies $U\le\log v+o(H)$. This proves algebraicity over $E(p)$ under the hypothesis of Theorem 2.

## 3. Which roots can contribute?

Append $v$ as a single integral coordinate to the locus of $B,p$ and the cofactor of $p$. This is an algebraic extension of function fields. The last-step argument of [Branches, Lemmas 2–4](Branches.md) applies unchanged. Indeed the extended affine locus is integral at good primes, the log form pulls back nontrivially, and $p$ remains a unit on the generic curve over $B$. Nothing in that argument requires a cofactor for a further algebraic coordinate. Thus in the geometric function field, rescaling the parameter by a constant in $\overline E$ without changing any projected term, we can write
$$
                   p=t^b,\qquad v=V(t)
$$
with $V$ a Laurent polynomial over $\overline E$, for a fixed $b\ge1$. For each coefficient $c_j$ of $V$ the individual term $c_j t^j$ is in the original sequence field with log denominator $o(H)$. This follows by applying the interpolation operators in [Branches, Lemma 4](Branches.md).

Two observations connect this algebraic variable to the integer values.

* Let $C(X)=\sum C_j X^j$ have algebraic-number coefficients and suppose the coefficients of $C(tT)$ are in the sequence field. Then $C(X)\in\mathbb Q[X^b]$ for a polynomial $C$. Indeed for $C_j\ne0$ the element $C_j^b=(C_j t^j)^b/p^j$ is algebraic over $\mathbb Q$ in the rational sequence field, hence rational. A rational sequence algebraic over $\mathbb Q$ must be a fixed rational by the finite list of rational roots. At the growing prime $p$ this identity forces $b\mid j$. Division by $p^{j/b}$ now shows $C_j\in\mathbb Q$.
* If $z=t^r c$ is a nonzero element of the sequence field with $r$ integral and $c$ algebraic over $E$, then, except for primes contributing $o(H)$ to $\log f(p)$, the primes of $f(p)$ are units on $z$. Indeed $z^b/p^r$ is algebraic over $E$. Write an equation for this quantity with regular coefficients on $B$ and nonzero leading and constant coefficients. Outside negligible coefficient primes the coefficients are integral. Where the two indicated coefficients are units a root must be a unit. The primes of positive valuation of their product have negligible total valuation in $f(p)$ by [Branches, Lemma 3, (4)](Branches.md), projecting $f(p)$ to its constant term 1 by a polynomial in $p\partial/\partial p$. Primes of negligible log radical are handled by the same projection. Also $p$ never divides $f(p)$.

Fix $d$, put $P_d(X)=\Phi_d(X^b)$, and clear any negative powers in $S_a(V(X))$ by a power of $X$, obtaining a nonzero polynomial $G(X)$ over $\overline E$. It cannot be identically zero since its evaluation is nonzero. For each positive integer $j$, take the product of the linear factors of $P_d$ whose roots occur in $G$ with multiplicity at least $j$, normalized to constant term 1. Call it $C(X)$. Its coefficients are algebraic numbers. After the change $X=tT$, the normalized product can be computed by gcds of $P_d(tT)$, $G(tT)$ and the derivatives of $G(tT)$ of orders through $j-1$. A nonzero scalar factor in $G(tT)$ can be discarded here. Thus the calculation is over the sequence field, since $V(tT)$ has coefficients there. The first observation gives $C\in\mathbb Q[X^b]$. By irreducibility of $\Phi_d$ it must be either 1 or $P_d$. Consequently every root of $P_d$ has the same multiplicity $s_d\ge0$ in $G$.

Divide $S_a(V(X))$ as a Laurent polynomial by $P_d(X)^{s_d}$ and call the result $W(X)$. The scaled Laurent polynomial $W(tT)$ has coefficients in the sequence field by exact division. After shifting the powers of $T$ to obtain an ordinary polynomial, take the resultant of this polynomial and $P_d(tT)$. It is nonzero. Its form is $t^r c$ as in the second observation by the change of variable formula for resultants. The nonzero coefficients of $W(tT)$ also have that form. Outside the indicated exceptional primes the resultant is a unit and all coefficients are integral. Thus $W(t)$ is a unit at primes dividing $\Phi_d(p)$ there, by evaluating at $T=1$. We conclude
$$
       \log\gcd(\Phi_d(p)^M,S_a(v))
           =\min(M,s_d)\log\Phi_d(p)+o(H).
 \tag{6}
$$
The cap $M$ is important since it controls the contribution on the exceptional primes. Set $m_d=\min(M,s_d)$.

## 4. From congruences to equality

The polynomial $L$ in (4) has positive degree by the assumed excess. Reduce $V(X)$ modulo $L(X^b)$, which has constant term one, to its unique ordinary remainder of degree less than $b\deg L$. At every root of $P_d$ with $m_d>0$, $V$ has value a nontrivial $(a+1)$-st root of unity. Its derivatives of orders 1 through $m_d-1$ vanish there, by simplicity of the roots of $S_a$. Thus the remainder has algebraic-number coefficients by interpolation with these derivatives. After scaling by $X=tT$ the coefficients belong to the sequence field, since reduction can be done there. The first observation of Section 3 identifies the remainder as $R(X^b)$ with $R\in\mathbb Q[X]$, $\deg R<\deg L$. This gives $L\mid S_a(R)$. All odd-order roots of unity in $\mathbb Q(\zeta_d)$ have order dividing $d$, also seen by comparing the degrees of the cyclotomic fields for $d$ and its least common multiple with the order in question. This proves the order assertion.

Evaluate this division at $t$. In the scaled variable $T$, the Laurent quotient of $V(tT)-R(pT^b)$ by $L(pT^b)$ has a common denominator dividing a power of $p$ times an integer of log size $o(H)$. Indeed first multiply by a fixed power of $T$ to clear negative powers and divide by the polynomial of leading coefficient $p^{\deg L}$, using the termwise denominator bounds on $V(tT)$. As $p$ is coprime to $L(p)$, it follows that $L(p)$ divides $v-R(p)$ after multiplication by a nonzero integer of log size $o(H)$. The fixed denominator of $R$ is absorbed here. But $\log v\le\log L(p)-\delta H+o(H)$, and the degree bound gives a positive proportional saving for $R(p)$ as well. Hence $v=R(p)$. This proves Theorem 2. $\square$

## 5. The degree calculation for a prime power

Let $d=\ell^s$, $e=\ell^{s-1}$, $m\ge1$ and suppose a rational polynomial $R$ of degree less than $m\varphi(d)$ satisfies $\Phi_d^m\mid S_a(R)$. Assume it takes positive odd prime values distinct from $p$ at arbitrarily large odd prime inputs $p$. We prove
$$
                      m\ge3,\qquad \deg R=m\varphi(d)-e .
 \tag{7}
$$

At a primitive $d$th root $\zeta$ we have $R(\zeta)=\zeta^k$ with $1\le k<d$. This holds with the same $k$ for every primitive root by conjugacy. At each such root the polynomial agrees with its value through derivatives of orders $1,\ldots,m-1$, which vanish. The unique degree-reduced representative is consequently
$$
 R(X)\equiv X^k\sum_{j=0}^{m-1}
       \binom{-k/d}{j}(X^d-1)^j\pmod{\Phi_d(X)^m}.
 \tag{8}
$$
Indeed the truncated series cancels the local change of $X^k$ from its value at each primitive root. Since $\Phi_d(X)=\Phi_\ell(X^e)$, reduction preserves the factor $X^{k\bmod e}$ and the remaining polynomial in $X^e$. A zero constant term of $R$ would make the input prime divide the output after clearing a fixed denominator, impossible. Thus $k=ue$, $1\le u<\ell$, and $R(X)=P(X^e)$ with $P(0)\ne0$. Put $h=\ell-u$ and $n=m(\ell-1)$.

If $h>m$ the representative before reduction in (8), now using $Z=X^e$, has degree $u+(m-1)\ell<n$ and zero constant term. Thus $h\le m$. We compute
$$
 [Z^{n-1}]P=
 \sum_{\substack{0\le j\le m\\ j+1\equiv h\bmod\ell}}
     (-1)^{m-j}\binom mj
     \binom{(j+1)/\ell-1}{m-1}.
 \tag{9}
$$
To see this, sum the finite residues of $P(Z)\,dZ/\Phi_\ell(Z)^m$. At each nontrivial $\ell$th root $\xi$ replace $P$ by $\xi^u$ by (8), then write the reciprocal of the denominator as $(Z-1)^m/(Z^\ell-1)^m$. Include $\xi=1$, where the resulting residue is zero. Expand the numerator and set $w=Z^\ell-1$ near $\xi$. The term $Z^j\,dZ$ becomes $\xi^{j+1}(1+w)^{(j+1)/\ell-1}\,dw/\ell$. Summation over $\xi$ gives exactly (9).

For $j+1=h+r\ell$ the generalized binomial has sign $(-1)^{m-1-r}$, since its upper argument is $r+h/\ell-1$ and $0\le r\le m-1$. Every summand therefore has sign $(-1)^h$. The term $j=h-1$ is present. Hence the degree is $n-1$ in $Z$, and positivity at large positive inputs implies $h$ is even. This excludes $m=1$. For $m=2$ we must have $h=2$, and direct reduction gives
$$
 P(Z)=Z^{\ell-2}\left(1-\frac{\ell-2}{\ell}(Z^\ell-1)\right)
               +\frac{\ell-2}{\ell}\Phi_\ell(Z)^2 .
$$
Its denominator is odd and $P(1)=1+\ell(\ell-2)$ is even. This excludes odd prime values at odd inputs. Equation (7) follows.

**Proof of Theorem 1.** If (1) fails by a positive multiple of $H$, take $\mathcal D=\{d\}$ and $M=m$ in Theorem 2. By (5) the prime $q$ occurs just once in $\Phi_d(p)$, so $U\ge m\log q$. In (6) the residual factor is a unit at $q$, since the exceptional primes have negligible log mass in $\Phi_d(p)$. Thus $m_d=m$. The order assertion excludes $\gcd(d,a+1)=1$. For prime powers (7) gives (3) by comparing log sizes and using $\log \Phi_d(p)=\varphi(d)\log p+o(H)$. This gives (2) as well. $\square$

For a single odd prime-power order we also obtain the aggregate bound
$$
               \log\gcd(\Phi_d(p)^2,S_a(v))\le\log v+o(H)
$$
by (7) and Theorem 2, with no lower bound on the individual prime factors of the gcd.

## 6. A check at multiplicity three

Take $d=3$, $a=2$, $m=3$, $k=1$. The representative is
$$
         R(X)=(2X^5+5X^4+10X^3+10X^2+10X+2)/3 .
$$
It satisfies
$$
     9S_2(R(X))=\Phi_3(X)^3(4X^4+8X^3+17X^2+13X+19).
$$
At $p=97$, $q=3169$, $v=R(p)=5875516237$, all three numbers are prime and
$$
       S_2(p)=3q,\qquad S_2(v)=3q^3\cdot3361\cdot107581,\qquad v<q^3.
$$
This verifies a local configuration, without asserting an infinite family or an odd perfect number. The [script](source/Suppliers-source/verify.py) checks the factorization and primality and tests 736 representatives using rational polynomial arithmetic, including the residue formula (9).

The restriction on $p$ in Section 1 matters. A general prime divisor of an odd perfect number has not been shown to be transcendental over an earlier locus of the required type. This conditional proof draft has not been peer reviewed or formally verified.
