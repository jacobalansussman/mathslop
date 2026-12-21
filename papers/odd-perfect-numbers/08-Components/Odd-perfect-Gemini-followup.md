# A cubic denominator bound, two deletion obstructions and a conditional prime bound

Research follow-up · 20 December 2026

These are my deductions from the two Gemini notes and the earlier ChatGPT manuscript. Part 0 gives a denominator estimate for a class of deficient squares. Parts 1 and 2 give elementary arguments under the indicated deletion hypotheses. Part 2 has a finite computational component. Part 3 depends on an explicit abc assumption. All are for independent review. I make no claim of novelty, Lean verification or general nonexistence.

## 0. A cubic estimate when the numerator is prime to 3

**Claim.** Let $r$ be odd and squarefree, let $m=r^2$ be deficient, and write $I(m)=\sigma(m)/m=U/D$ in lowest terms. If $3\nmid U$, then
$$
r\le972D^3,\qquad m\le972\operatorname{rad}(m)D^3.
$$
In fact it suffices that $v_3(\sigma(m))\le2$. There is no prime cutoff and no abc input.

**Proof.** Put $B(p)=p^2+p+1$. For $p\equiv1\pmod3$ the valuation $v_3(B(p))$ is exactly one, and otherwise it is zero. Since $3\nmid U$ implies $v_3(\sigma(m))\le v_3(m)\le2$, there are at most two primes of $r$ congruent to 1 modulo 3. Every prime divisor of any $B(p)$ other than 3 is congruent to 1 modulo 3. Indeed the order of $p$ modulo that prime is three.

Call a prime of $r$ fully cancelled if it occurs at least twice in $\sigma(m)$. Write $r=cAF$, where $A$ is the product of all primes that are not fully cancelled, $c=3$ if 3 is fully cancelled and $c=1$ otherwise, and $F$ contains the remaining fully cancelled primes. Then $A\mid D$, and $F$ has at most two prime factors.

If $F>1$, let $P$ be its largest prime. It gets no copy from $B(P)$ and at most one from the possible smaller prime $l\mid F$, since $B(l)<P^2$. Consequently
$$
P\mid\sigma((cA)^2),\qquad P\le\sigma((cA)^2)<2c^2A^2\le18A^2.
$$
The strict inequality follows by monotonicity of abundancy under divisibility and deficiency of $r^2$.

* If $F=1$ then $r\le3D$.
* If $F=P$ then $r\le54A^3\le54D^3$.
* If $F$ has two prime factors, both slots for primes $1\bmod3$ have been used. If 3 occurs it is fully cancelled, since the two slots supply two copies. Hence every prime in $A$ is $2\bmod3$ and gets no incoming copy. Thus $D=A^2$ and $r\le3A(18A^2)^2=972D^{5/2}$.

Since $\operatorname{rad}(r^2)=r$, this proves both inequalities. The companion script checks small examples as a regression test only. An explicit example in the last branch is $r=3\cdot7\cdot13\cdot107\cdot191$. Here $I(r^2)=771144127/417670969$, $D=(107\cdot191)^2$ and the fully cancelled bases are exactly 3, 7 and 13.

**Application and limit.** For an odd perfect number with the entire special component $q^e$ removed, the reduced numerator is $q^e$ and $q\equiv1\bmod4$. Thus this applies whenever the remaining square has squarefree root, even without a smallest-component assumption. For a general prime-power numerator it leaves $U=3^j$ open. This answers a restricted version of the denominator question by bounding the number of possible fully cancelled bases. It makes no estimate for non-squarefree roots. In particular, it gives no general nonexistence theorem.

## Common hypotheses for Parts 1 and 2

Let $m>1$ be odd. Write $I(m)=\sigma(m)/m=U/D$ in lowest terms and $X$ for the odd part of $U$. Suppose
$$
4/3<I(m)<2,\qquad X=t^j>1\quad(t\text{ prime}),\qquad
\gcd(X,m)=1,\qquad \sigma(mX)\equiv2\pmod4,
\qquad X<\min_{p^a\parallel m}p^a.
$$
An odd perfect number with smallest full component $X$ would give these conditions on deleting it, since $I(m)=2X/\sigma(X)$ and $\gcd(X,\sigma(X))=1$. Conversely, the displayed hypotheses alone do not require $mX$ to be perfect.

The only possible odd prime in $\sigma(m)$ outside $m$ is $t$. At an internal prime $p$, the identity $D\sigma(m)=Um$ gives
$$
v_p(D)+v_p(\sigma(m))=v_p(m).
$$
Here $D$ is odd and divides $m$. In particular a component $p^2$ allows at most two incoming copies, counting copies already in $D$. Write $B(p)=p^2+p+1$. Every prime divisor of $B(p)$ except 3 is $1\bmod 3$ by multiplicative order. Also $v_3(B(p))$ is one for $p\equiv1\pmod3$ and zero otherwise.

Exactly one exponent of $mX$ is odd. Its prime and exponent are both $1\bmod4$, by the factorization $\sigma(q^e)=(q+1)(1+q^2+\cdots+q^{e-1})$ for odd $e$.

## 1. Case I.3 excludes 13 from the squarefree part

**Claim.** If $m=3^a r^2$ with $a\ge4$ even, $r$ squarefree and $3\nmid r$, then $7\nmid r$ and $13\nmid r$.

Here $U=X$ and $t\equiv j\equiv1\pmod4$. An arrow $p\to l$ means that $l\mid B(p)$. From a prime in $r$, each such target other than 3 must occur in $r$ unless it equals $t$.

If $7\mid r$ then $X<49$. Follow both paths
$$
7\to19\to127\to5419\to31\to331\to7,
\qquad 5419\to1009\to9181\to7.
$$
Every base on these paths is too large or has the wrong residue modulo 4 to be $t$. But $7\mid B(331)$ and $7^2\mid B(9181)$ exceed the capacity of 7. This proves the exclusion for the deficient setting directly, without using a theorem restricted to perfect numbers.

If $13\mid r$ then $X<169$. Consider
$$
13\to61\to97\to3169\to3348577\to3737657091169\to181\to79\to7.
$$
The only possible interruptions are $t=61$ and $t=97$. In either case $j=1$, since $t^5>169$. For $t=97$ the prime 61 is internal. Consequently $X/2<D$ and
$$
D\le \frac{X}{I(3^4)I(13^2)}\quad(X=61),\qquad
D\le \frac{X}{I(3^4)I(13^2)I(61^2)}\quad(X=97).
$$

| $X$ | Upper bound | Possible odd $D$ | Obstructions in order |
|---|---|---|---|
| 61 | $4563/121$ | 31, 33, 35, 37 | 31, 11, 7, 37 |
| 97 | $7137/121$ | 49, 51, 53, 55, 57 | 7, 17, 53, 5, 19 |

Each obstruction divides $D$, hence $m$. The prime 5 violates $5^2>X$. The primes 11, 37 and 53 force 7 directly. The paths for 19 and 31 run through 331 as above. For 17 use $17\to307\to733\to19$. None of these routes encounters the designated external prime. This exhausts both interruptions.

**Consequence.** If $3\mid a+1$ then $13\mid\sigma(3^a)$, so $t=13$ in this square case. For an actual perfect completion this is impossible, since then $D=\sigma(13^j)/2$ is divisible by 7 for odd $j$. The direct perfect-number restriction also follows from earlier work. The exclusion of $13\mid r$ here uses only the weaker deletion hypotheses. It does not dispose of every possibility for $a$.

## 2. Case II with an unrestricted even exponent at 7 or 13

**Claim.** The common hypotheses are impossible when
$$
X=3^j,\quad j\ge2\text{ even},\qquad m=q^e s^b r^2,
\quad s\in\{7,13\},\quad b\ge4\text{ even},
$$
where $q$ is prime, $q\equiv e\equiv1\pmod4$, $r$ is squarefree and $q,s,r$ are pairwise coprime. This includes the case where $q$ divides none of the $B(p)$ for $p\mid r$, and allows zero ordinary bases congruent to 1 modulo 3. There is no upper bound on $b$ or $e$.

Since $3\nmid m$, we have $U=2X$, $v_3(\sigma(m))=j$ and $X<D<3X/2$. Every ordinary base $p\mid r$ exceeds $L=3^{j/2}$.

### 2.1 Removing the possibility $q=5$

Suppose $q=5$. No $B(p)$ is divisible by 5. Both 7 and 13 have order four modulo 5, so $5\nmid\sigma(s^b)$ for even $b$. Thus $5^e\mid D$ and $X<5^e\le D<3X/2$. In fact $D=5^e$. Now $e\ge5$ and $u=(e+1)/2$ is odd. The odd integer
$$
1<G=(5^u-1)/4\mid\sigma(5^e),\qquad
G<\sqrt{5D}/4<\sqrt X=L
$$
has no prime factor among $3,5,s$. For 3 use odd $u$. For $s$ use $5^3\equiv-1\pmod7$ and $5^2\equiv-1\pmod{13}$, so the orders are even. Any prime factor of $G$ would therefore be ordinary, contradicting its size. Hence $q\ge13$, and $q\ge17$ if $s=13$.

### 2.2 A tail bound allowing unlimited supply into $s$

For any threshold $T\ge L$, set $y=2/5$ and
$$
E(j,T)=\frac{3j+54}{T}
  +\frac{T+2}{T}\frac{y^{10}(11-10y)}{(1-y)^2}.
$$
Then
$$
\sum_{p\mid r,\ p>T}\frac1p\le E(j,T),\qquad
\prod_{p\mid r,\ p>T}I(p^2)\le\frac1{1-E(j,T)}
\quad\text{when } E(j,T)<1.
$$

Indeed, the set $W$ of ordinary bases $1\bmod3$ has at most $j$ elements by the valuation at 3. At most $2j$ ordinary bases have a divisor of their $B(p)$ in $W$, by total incoming capacity there. Outside the union of these two sets,
$$
B(p)=s^a q^c,\qquad a,c\ge0,\quad a+c\ge1.
$$
There is at most one $p$ per pair by strict increase of $B$. For $1\le a+c\le9$ there are 54 pairs. For $n=a+c\ge10$, each pair contributes at most
$$
1/p\le(1+2/T)/\sqrt{B(p)}\le(1+2/T)y^n
$$
because $\sqrt{B(p)}<p+1$ and $s,q\ge7$. Summing $(n+1)y^n$ from 10 gives the stated tail. For the product use $I(p^2)<(1-1/p)^{-1}$ and $\prod(1-u_i)\ge1-\sum u_i$ for $0\le u_i\le1$.

For every even $j\ge14$ take $T=L$. The bound decreases with $j$ since $L$ triples at each step. At $j=14$,
$$
\frac{(7/6)(13/12)}{1-E(14,2187)}<4/3.
$$
This covers all large $j$ using the lower abundancy hypothesis alone.

### 2.3 Finite certificate for the six smaller lengths

Take $T=5000$. The checker treats $j=2,4,6,8,10,12$ for both $s$. It uses the actual $D$ only when $s=7$ and $j\in\{2,4,6\}$. There it enumerates every odd integer prime to 3 in $(X,3X/2)$. Elsewhere the checker discards the contributions of $D$ and uses just $I(m)>4/3$. Its internal value 1 for this option is a placeholder.

The following recursion tests necessary conditions.

1. Start with the chosen denominator contributions, if any. For an optional seed $p$ assumed ordinary, mark it ordinary and add factors of $B(p)$ immediately.
2. Discard a branch if the accumulated count at 3 exceeds $j$ or a marked ordinary base receives more than two copies.
3. Choose the smallest pending prime other than 3, $s$, the assigned $q$ or an already marked ordinary base. If there is none, retain the branch, including a possible unseen $q$.
4. An ordinary assignment requires $p^2>X$ and incoming count at most two. Mark $p$ and add factors of $B(p)$. Alternatively, if the special role is unused and $p\ge13$, $p\equiv1\pmod4$, assign it to $q$ and add factors of $(p+1)/2$, which divides $\sigma(q^e)$. Repeat from step 2. No constraints on the incoming count at $s$ or $q$ are used.

Only certified subfactorizations are added. Omitting outgoing factors of $s^b$, the other factors of $\sigma(q^e)$, and any unknown cofactor weakens the tests. Each component is processed at most once. An actual example could always follow its true roles through every test. Each pending prime must be internal because it divides $D$ or an observed divisor sum and is outside $\{2,3\}$.

First run without a seed. For each row still possible, rerun separately with every prime $L<p\le5000$, $p\ne s$ as an ordinary seed. Let $V$ be all seeds that survive at least one branch. This is a superset of the actual small ordinary bases. It need not describe any jointly consistent assignment. For each possible special role from the unseeded run, bound
$$
I(m)\le\frac{s}{s-1}\frac{q_*}{q_*-1}
\frac{\prod_{p\in V\setminus\{q\}} I(p^2)}{1-E(j,5000)}.
$$
For a forced $q$ take $q_*=q$. For an unseen $q$, remove no base and take $q_*=13$ or 17 according as $s=7$ or 13. The bound is strictly below $2X/D$ when $D$ is used and below $4/3$ otherwise.

| $j$ | Largest ratio of upper bound to required value, $s=7$ | Same for $s=13$ |
|---|---:|---:|
| 2 | 0.976178234 | 0.895397279 |
| 4 | 0.938761492 | 0.898304385 |
| 6 | 0.849464258 | 0.899400368 |
| 8 | 0.998798408 | 0.900499028 |
| 10 | 0.992386682 | 0.894718329 |
| 12 | 0.986809915 | 0.891988379 |

The displayed decimals are rounded. All comparisons use exact fractions. Of 147 initial tests, 18 rows require the second stage, with 11,557 seed tests. The exact maximum is below $999/1000$. For $j\ge14$ the corresponding ratio is at most 0.993558. Thus the certificate covers unbounded prime sizes.

**Scope.** In an odd perfect number with smallest component $3^j$, there cannot be exactly one remaining higher even exponent at 7 or 13 with all other retained even exponents equal to two. The argument leaves other $s$, other deleted primes and multiple higher exponents open. A possible extension is to separate bases $s$ according to whether their divisor sums can supply 5. The geometric estimate itself allows arbitrarily many factors of $s$.

## 3. Prime multiplier under the manuscript's abc hypothesis

This is a proposed strengthening of the last row of Theorem 1 in *Largest prime factors of odd harmonic numbers and a square criterion*, using its equations (T1)–(T12). The identifiers below refer to the TeX manuscript in the original handoff. The argument is conditional throughout this part except for the algebraic lemmas. It does not assert that abc has been established.

**Input.** Put $\delta=1/1001$. Assume $w^{1-\delta}\ll\operatorname{rad}(uvw)$ for all coprime positive integers $u,v$ with $w=u+v$. Set
$$
\gamma=\frac{8-100\delta}{19/2}=\frac{15816}{19019},
\qquad \theta=\gamma/4,\qquad
\frac1{3+\theta}=\frac{19019}{61011}<\frac{99}{317}<\frac5{16}.
$$
Here the implied constants may depend on the input and are unevaluated.

**Claim for review.** For an odd square $m$ and an odd prime $x$, redefine $U/D=(x+1)\sigma(m)/(xm)$ in lowest terms. Then
$$
P^{3+\theta}\ll mxU^2\qquad\bigl(P\text{ prime},\ P\mid m\gcd(x,\sigma(m))\bigr).
$$
In particular $P^+(N)\ll N^{19019/61011}$ for odd perfect $N$ under the same hypothesis. To see the specialization, write $N=q^e n^2$ in Euler form. If $e=1$, take $m=n^2$, $x=q$ and $U=2$. Then $q\mid\sigma(m)$ by perfection. If $e\ge5$, $q\le N^{1/5}$, and for every even component $p^a\parallel N$ we have $p^{2a}<2N$ since $p^a\mid\sigma(N/p^a)$. The same substitution into the manuscript's matched harmonic corollary gives the exponent with an additional $\varepsilon$ loss there.

### 3.1 Setup and the gain from the cofactor

For $P\mid m$ use $P^4<Umx$. Otherwise $P=x$, and we take $p^a\parallel m$ with $\sigma(p^a)=dP$, $A=m/p^a$ and $t=v_p(P+1)$. Local letters in this part are independent of Parts 1 and 2. The manuscript's multiplier factor $z$ is 1. If $t>a$, (T1)'s preceding argument already gives $mxU\gg P^4$. Otherwise put
$$
e=D\sigma(A)/p^{a-t},\quad Y=Ued^2/p^t,\quad Q=\sqrt A/\operatorname{rad}(A).
$$
By (T1), $mxU^2/P^3\asymp Y$ and $P\asymp p^a/d$. It is enough to show
$$
Yd^\theta\gg p^{a\theta}.
$$
Retaining $d^\theta$ is useful when $a=4$.

For $a\ge6$, (T2) gives $Y\gg p^{a-4-2\delta(a+1)}Q^2$. The exponent exceeds $a\theta$ at 6 and has larger slope. For $a=2,4$ and $t\ge1$, use $Y\ge Up/4$. With $t=0$, the cases $p\mid UD$ or $P<p$ already give $Y\ge p$. The manuscript's $a=2$ argument gives $Y\gg p^{3/7}$, with $3/7>2\theta$.

In the remaining case $a=4$, $t=0$, $p\nmid UD$, $P\ge p$, the components $r_i^{v_i}\parallel A$ supplying $p$ have $\sigma(r_i^{v_i})=m_i p^{k_i}$ and $\sum k_i=4$. Write $B$ for the product of non-supplying components, $C=UD\sigma(B)$, $M=\prod m_i$. From (T3) and (T10),
$$
Y=CMd^2,\qquad e=D\sigma(B)M,\qquad Y\gg p^{-10\delta}Q^2.
$$
If suppliers of exponent at least four contribute at least two units of $k_i$ in total, $Q^2\gg p$. If all suppliers are squares, the manuscript's fourth-power estimates give $Y\gg p^{9/10}$ or better. Both are sufficient.

Thus a unique higher supplier $r^v$ has $k=1$. Write $h=\sigma(r^v)/p$, $\nu=v_r(e)$. Then
$$
p\asymp r^v/h,\qquad Y\ge r^\nu h d^2,\qquad
Y\gg p^{-10\delta}r^{v-2}.
$$
Indeed $h\mid e$ and $r\nmid h$. When $r>\sqrt p$, $h\gg p$ suffices. In the remaining range $C\gg r$ by (T4).

### 3.2 A stronger consequence of the cubic modulus

Let $L=1+d$, $R(T)=LT^4+T^3+T^2+T+1$. By (T5) we have $r^{v-\nu}\mid R((1-r)h)$ for $\nu<v$.

**Second modulus.** For $\nu\le v-2$ one has
$$
r^2\ll d h^4\quad\text{or}\quad r\ll h^3,
\qquad\text{so}\qquad h d^{1/4}\gg r^{1/3}.
$$
Indeed $j=R(h)/r$ is a positive integer and $r\mid j+T_1$ for $T_1=h^3+2h^2+3h+4$. At least one summand is at least $r/2$.

**Third modulus.** For $\nu\le v-3$ one always has $r^2\ll d h^4$. To prove this, suppose $r>2000\sqrt L\,h^2$. Multiplication of $R((1-r)h)$ by $1+4r+10r^2$ gives, modulo $r^3$,
$$
R(h)+rT_1+r^2T_2,\qquad T_2=h^3+3h^2+6h+10.
$$
Both $j=R(h)/r$ and $\ell=(j+T_1)/r$ are positive integers, and $r\mid\ell+T_2$. Subtraction gives $r\mid\ell-j+H$, $H=T_2-T_1=h^2+3h+6$. Now
$$
j<5r/2000^2,\qquad
\ell<5/2000^2+10h/2000<h/100,\qquad H\le10h^2<r/200.
$$
Thus $|\ell-j+H|<r$, forcing $j=\ell+H$. Also $\ell r=\ell+T_2$, so $\ell R(h)=(\ell+H)(\ell+T_2)$. Expansion yields
$$
h^4(L\ell-h-6)=21h^3+(3\ell+46)h^2+(8\ell+66)h+\ell^2+15\ell+60.
$$
Since $1\le\ell<h/100$, we have $h>100$. The right side lies strictly between 0 and $26h^3<h^4$, inconsistent with divisibility by $h^4$. This proves the third-modulus assertion. In particular $h d^{1/4}\gg r^{1/2}$ here.

### 3.3 Checking each higher exponent

The target is $Yd^{\gamma/4}\gg p^\gamma$.

* **$v\ge14$.** The bound from $Q^2$ gives exponent at least $6/7-10\delta>\gamma$.
* **$v=8$.** Factor $\sigma(r^8)=(r^2+r+1)(r^6+r^3+1)$. Since $p$ is prime, $p\ll r^6$. Hence $Y\gg p^{1-10\delta}$ for every $\nu$. This eliminates the entire branch that motivated the question.
* **$v=10,12$ with $\nu\le v-3$.** The stronger third modulus gives $d^{\gamma/4}\gg r^{\gamma/2}/h^\gamma$. Therefore
$$
\frac{Yd^{\gamma/4}}{p^\gamma}
\gg r^{v-2+\gamma/2-v(\gamma+10\delta)} h^{10\delta}\gg1.
$$
The exponent of $r$ is zero at 10 and positive at 12. This estimate uses no assumption about square bases dividing $e$.
* **$v=10,12$ with $\nu\ge v-2$.** For $v=12$ use $Y\ge r^{10}\gg p^{5/6}$. For $v=10$, $\nu\ge9$ gives $Y\gg p^{9/10}$. If $\nu=8$ the second modulus gives $Y\ge r^8 h d^2\gg r^{25/3}\gg p^{5/6}$. In each case $5/6>\gamma$.
* **$v=4,6$ with a square supplier base dividing $e$.** The manuscript's disjoint $C,M$ argument gives $Y\gg p^{9/10}$ or $Y\gg Cp^{5/7}\gg p^{1/6+5/7}$. Both suffice.
* **$v=4,6$ without such a base.** By (T12), $Y\gg r h d^{6/5}p^{3/5}$. For $v=4$ this gives $3/5+1/4>\gamma$. For $v=6$ and $\nu\ge5$ we have $Y\gg p^{5/6}$. If $\nu\le4$ the second modulus gives
$$
\frac{(r h d^{6/5})^{17}}{p^4}\asymp\frac{h^{21}d^{102/5}}{r^7}\gg1.
$$
This yields the exponent $3/5+4/17=71/85>\gamma$.

These cases cover the prime multiplier. The unresolved assumption is the specified positive-integer abc inequality. This estimate supplies no upper bound on $N$ itself.

## 4. Cross-checks and outstanding questions

**Gemini reports** pure-kernel Lean builds for its basic, quadratic-component, square-denominator, seven-avoidance and one-higher-exponent modules. The two supplied notes contain summaries. I did not reproduce those builds or inspect the current module sources. In particular the precise denominator theorem in the handoff assumes $r$ squarefree in $m=r^2$. It cannot be applied directly to $m=3^a r^2$ for $a\ge4$. A bound of order $(\log D)^2$ on $\log r$ also does not imply the desired cubic inequality.

**My checks of the original handoff in this review** include 675 matching SHA-256 entries, exact output matches for the three component checkers, both core counterexamples, and the manuscript's multiplier and unconditional Python checks. The core checker's −17 and −459 are integer floors of logarithms. I also reran verify_overlap.py with --direct. It passed all four cutoffs (100, 450, 1000, 1600), 1,603,800 two-prime spot checks and the small boundary cases. Gemini explicitly distinguishes code inspection of the billion-limit C++ and square-pair jobs from rerunning them. I did not repeat those long jobs in this review.

**Combining results.** Taking Gemini's stated one-higher result for $s\ne3$ as given, if the special component is smallest and there is at most one higher even exponent, that exponent must be at 3. The earlier direct CUTS certificate then forces every prime factor of $v_3(N)+1$ to be at least 157. The deficient-number result $a+1\ge157$ by itself does not prove that factorwise conclusion. Neither gives a universal bound on $v_3(N)$.

**Exchange between fourth and second powers.** For $p^4$ and $r^2$ the two outgoing sums are $\Phi_5(p)$ and $B(r)$. The example with $\Phi_5(r)$ and $B(p)$ in Gap 4 exchanges the roles. If $r<p$ then $B(r)<p^2$, so a single smaller square cannot send two copies to $p$. Several sources or reversed sizes remain possible. The synthetic chain in Gap 3 illustrates a limitation of the relaxed accounting model. It gives no existence proof of arbitrarily long chains of actual primes.

**Open.** The general smallest-component inequality, the cubic denominator conjecture, a reverse implication to Ore's conjecture, and general odd-perfect-number nonexistence remain unresolved here.

## 5. Reproduction and sources

Run in the directory containing the companion script with Python 3.9 or later and assertions enabled.

```sh
python3 -B verify_gemini_followup.py
```

The script uses the standard library. Primality is certified by trial division. Residual cofactors above $5\cdot10^{12}$ are ignored. The script tests Part 0 for all odd squarefree roots up to 20000, checks the paths and denominator lists in Part 1, performs Part 2's finite proof and rational comparisons, and checks Part 3's polynomial identities and exponents. For polynomial identities the evaluation grids have more points in each variable than the corresponding degree. The analytic reductions and soundness of the mathematical arguments remain for independent review. The script does not test abc or perform a Lean build.

This follow-up responds to two independent Gemini reports dated 20 December. See the notes on quadratic components and three lengths in this directory and the [harmonic manuscript](../05-Harmonic/Odd-harmonic-prime-factors.pdf).
