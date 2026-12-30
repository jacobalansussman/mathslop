# The weight outside the largest prime powers in divisor sums

**Jacob Sussman** · AI-assisted proof draft for review

For an odd integer $N>1$ put
$$
 a_p=v_p(N),\quad W_p=a_p\log p,\quad L=\log N,\quad
 \frac{\sigma(N)}N=\frac UD\quad\text{in lowest terms}.
$$
Write $S_a(x)=1+x+\cdots+x^a$ and $S_p=S_{a_p}(p)$. Let $Q_p$ be the largest prime **power** dividing $S_p$ and $q_p$ the largest prime dividing $S_p$. Thus $\log(S_p/Q_p)$ is the log weight remaining after deleting one prime and every copy of it. The two largest choices can have different bases.

Let $T$ contain all prime divisors with odd exponent, and allow any other prime divisors in $T$, with $|T|\le b$. All sums below are over primes dividing $N$ outside $T$ unless otherwise indicated.

## 1. Results

**Theorem 1 (unconditional).** For fixed $A,R,b$,
$$
       L\ll_{A,R,b} 1+\log D+
       \sum_{\substack{p\notin T\\a_p>A\ \mathrm{or}\ S_p/Q_p>R}} W_p .
 \tag{1}
$$
The powers in $T$ can be arbitrarily large. This includes an arbitrary exponent at the Euler prime of a hypothetical odd perfect number.

**Theorem 2 (integer abc).** Assume the ordinary integer $abc$ inequality. Then
$$
       L\ll_{R,b}1+\log D+
         \sum_{\substack{p\notin T\\ S_p\ne Q_p,\ S_p/q_p>R}} W_p .
 \tag{2}
$$
With variable cofactors one has, under the same assumption,
$$
 L\ll_b 1+\log D+\sum_{p\notin T}\log(S_p/q_p)
        +\min\left(\sum_{\substack{p\notin T\\a_p=2}} W_p,
                    \sum_{\substack{p\notin T\\a_p=4}} W_p\right).
 \tag{3}
$$
In fact in (3) one can charge just the collisions specified in Section 4 instead of the minimum.

**Theorem 3 (moving binary forms).** Under hypothesis (M) below,
$$
             \boxed{\displaystyle L\ll_b 1+\log D+
                          \sum_{p\notin T}\log(S_p/Q_p).}
 \tag{4}
$$
There is no bound on any exponent, on any cofactor, or on the number of prime divisors. This strengthens the branching-weight conclusion of [the earlier denominator argument](Denominator.pdf) while using a height hypothesis only on the rational projective line.

**Consequences.** In an odd perfect number $D=1$. For an odd harmonic number, $\sigma(N)\mid N\tau(N)$ gives $D\le U$ and $U\mid\tau(N)$, where $\tau$ counts divisors. Thus $\log D=o(L)$. Both odd perfect numbers and odd harmonic numbers with $\tau(N)\equiv2\bmod4$ have exactly one odd exponent, by parity of the individual divisor sums or the divisor count.

In either family, after setting aside that prime and any fixed number of other primes, the sum on the right of (1) is at least a positive constant times $L$ for large $N$. In particular only finitely many such numbers have all remaining exponents at most $A$ and all remaining outputs of the form $c q^e$ with $c\le R$. Under (2) the analogous finiteness holds for outputs that are prime powers or at most $R$ times a prime, with arbitrary exponents.

Under (4) the factors **left over** after retaining just the largest prime power at each remaining output carry a positive fraction of $L$. This remains true if one counts only leftover factors dividing $N$. Indeed factors outside $N$ contribute at most $\log U=o(L)$ altogether. The bound is uniform in which primes are set aside, for fixed $b$.

## 2. A reduction to lists

Call an output selected if we have chosen an equality
$$
                      S_p=c_p q^{e_p}
$$
with $q$ prime, $c_p$ a positive integer and $e_p=1$ or $2$. Only rows outside $T$ will be selected. We use the following sufficient conditions along a putative sequence with $L\to\infty$ and $\log D=o(L)$.

1. The total $W_p$ of unselected rows outside $T$ is $o(L)$ and $\sum_{\rm selected}\log c_p=o(L)$.
2. Selected targets are distinct. Whenever $e_p=2$, no selected row has target $p$.
3. At each step of multiplicity one, $q>p$.

These conditions are impossible. In fact $\log U=o(L)$ since $\sigma(N)/N\le\tau(N)$ and $\log\tau(N)=o(L)$. Discard selections to primes outside $N$. Their source weights total at most $\log U+\sum_{\rm selected}\log c_p=o(L)$ by prime factorization of $\sigma(N)$. Now each selected arrow $p\to q$ stays in the support. Each vertex has at most one predecessor and one successor. There are no cycles by conditions 2 and 3. The lists end at $T$ or at unselected vertices outside $T$, and a double arrow can occur only at the first step.

Remove the entire lists ending outside $T$, forming the product $w$ of the exact prime powers removed. The prefix estimate in Section 1 of [the chain bound](Variable.md) gives $\log w=o(L)$ after summing the endpoint weights and cofactor logs. Put $m=N/w$. Then
$$
          D(m)\mid D(N)\sigma(w),\qquad \sigma(w)\le w^2,
$$
by comparing prime valuations at primes of $m$. Hence $\log D(m)=o(L)$. The remaining lists number at most $b$ and still have total log cofactor $o(L)$. By [Theorem 1 there](Variable.md), $\log m=o(L)$ as well, a contradiction.

## 3. Fixed cofactors

Consider $S_a(x)=c q^e$ at an odd prime $x$, with $a\ge2$ even, $q$ prime and $c\le R$. Then $q,c$ are odd. First suppose $a\le A$.

There are only finitely many solutions with $e\ge2$ unless $a=e=2$. Indeed [Schinzel–Tijdeman, in the form of Theorem 30 here](https://people.math.sc.edu/filaseta/gradcourses/Math785/Math785Notes11.pdf), bounds $e$ at fixed $a,c$ since $S_a$ has simple roots. For fixed $e$ the curve $cY^e=S_a(X)$ is geometrically irreducible by Eisenstein at a simple root. Its smooth projective model has genus
$$
               ((e-1)(a-1)-\gcd(e,a)+1)/2
$$
by Riemann–Hurwitz. This is positive except in the indicated case. Apply Siegel's theorem on integral points.

For $e=1$ two distinct rows can have the same target only finitely often by [Ends, Lemma 4](Ends.md). We detail the other configurations below. The same polynomial facts will also be useful in Section 5. In each calculation $b'$ is a fixed positive even exponent and $d$ is an odd positive cofactor.

* If $S_2(p)=c q^2$ and $S_2(x)=d q^2$, then $q^2\mid(p-x)(p+x+1)$. For $q>3$ the two factors cannot both be divisible by $q$, as $S_2$ has only simple roots modulo $q$. Since $p,x=O_R(q)$, this forces $p=x$ for large $q$.
* If $S_2(p)=c q^2$ and $S_{b'}(x)=d q$, then
$$
                  d^2(2p+1)^2=4c S_{b'}(x)^2-3d^2.
 \tag{5}
$$
The polynomial on the right is squarefree. At a critical point $v$ of $S_j$ its value $S_j(v)$ is $(j+1)/(j+1-jv)$, by differentiating the geometric sum. By Gauss–Lucas all such $v$ have modulus at most one, so every critical value has positive real part. If a critical value were $\pm d\sqrt{3/(4c)}$, the negative choice is excluded, and the positive choice must be rational since otherwise its negative conjugate would also occur. Thus $v$ would be real and rational. For even $j$, write $v=-u$ with $u>0$. The critical equation is $j u^{j+1}+(j+1)u^j=1$, so $u=1/m$ for an integer $m\ge2$. This requires $m^{j+1}=j+(j+1)m$, impossible for $j\ge4$ by comparison at $m=2$ and monotonicity of the difference thereafter. For $j=2$ the critical value is $3/4$, requiring $3c=4d^2$, impossible by parity.
* If $S_2(p)=c q^2$ and $S_{b'}(x)=d p$, then
$$
                    c d^2 q^2=S_{b'}(x)^2+d S_{b'}(x)+d^2 .
 \tag{6}
$$
The right side is squarefree because the two values of $S_{b'}$ at its roots have negative real part.
* If $S_2(p)=c q^2$ and $S_2(x)=d p^2$, then
$$
                 c(q(2x+1))^2=S_2(p)(4d p^2-3).
 \tag{7}
$$
The right side has four distinct roots, two real and two nonreal.

In (5)–(7) the degree is at least four. The smooth projective double covers have positive genus, so Siegel gives finiteness at fixed coefficients. In (7) each fixed $p$ determines at most one positive $q$ and one positive $x$.

If (1) fails, the rows counted there have total weight $o(L)$. Select the remaining rows outside $T$, taking $q^e=Q_p$. Discard the finitely many exceptional configurations just proved and the bounded inputs for which a single arrow fails to increase. They cost $O_{A,R}(1)$ in total. The cofactor sum is at most $\omega(N)\log R=o(L)$ since the prime labels are distinct. Section 2 now gives (1).

For (2) select $S_p=q_p^e$ for prime power outputs and $S_p=c q_p$ for the other allowed outputs. With integer $abc$ the unrestricted-exponent part of [Ends, Lemma 4](Ends.md) gives only finitely many exceptions with $e\ge2$ or with two single arrows to one target. All remaining single arrows with $q\le p$ involve bounded $p$ and bounded exponents since $S_p\le R p$. The same argument proves (2).

## 4. Moving cofactors under integer abc

Assume $\log w\le(1+\epsilon)\log\operatorname{rad}(uvw)+O_\epsilon(1)$ for each fixed $\epsilon>0$ and coprime positive integers satisfying $u+v=w$, with $\operatorname{rad}$ the product of the distinct prime factors. For a nonprimitive relation we can add the log gcd to this upper bound and still use the original radical. We use the inequality with terms rearranged according to their signs.

**Lemma 4.** There exist $0<\kappa<1/2$ and $K>3$ such that among relations
$$
 S_a(x)=c q^e,\qquad q>K,\quad 1\le c<q^\kappa
 \tag{8}
$$
with $x,q$ odd primes, $e\ge1$, $a\ge2$ even and $c$ integral, the following hold.

* Either $e=1$ or $a=e=2$.
* If two distinct inputs give the same $q$, both with $e=1$, the two exponents must be 2 and 4 in some order.

To prove either assertion, a failure for every choice gives a sequence with $H=\log q\to\infty$ and $\log c=o(H)$, likewise for both cofactors in a pair. From $x^{a+1}=1+(x-1)S_a(x)$,
$$
 \log\operatorname{rad}(S_a(x))
       \ge \left(\frac{a+1}{1+\epsilon}-2\right)\log x-O_\epsilon(1).
 \tag{9}
$$
The left side is at most $H+\log c$, and $a\log x=eH+o(H)$. Taking $\epsilon=1/20$ proves the first assertion by excluding $e\ge2$ for $a\ge4$ and $e\ge3$ for $a=2$.

Write $S_a(x)=c q$, $S_j(y)=d q$, $x\ne y$, $a\ge j$, $X=\log x$, $Y=\log y$. Thus $aX=H+o(H)$ and $jY=H+o(H)$. When $a\ge6$ and $j\ge4$ use
$$
       d(y-1)x^{a+1}-c(x-1)y^{j+1}=d(y-1)-c(x-1).
$$
The right side is nonzero since otherwise two powers of distinct primes agree. It bounds the gcd. The larger term on the left has logarithm $H+X+Y+o(H)$, while the radical costs at most $2X+2Y+\max(X,Y)+o(H)$. Applying $abc$ and letting $\epsilon$ tend to zero after taking limits would give
$$
        1\le\limsup (X+Y+2\max(X,Y))/H\le1/6+3/4<1 .
$$
When $a\ge6$ and $j=2$ use
$$
                 4d x^{a+1}=c(x-1)(2y+1)^2+4d+3c(x-1).
$$
Here the gcd has log size $o(H)$. Indeed if $x\mid 4d-3c$ then $X=o(H)$ by parity and the last summand $4d+3c(x-1)$ has negligible log size. Otherwise the gcd divides $4d$. The radical costs at most $3X+Y+o(H)$ and the left side has log size $H+X+o(H)$. This implies $1\le 2/6+1/2$, again impossible.

For $a=j=2$ the paired roots give $q\mid(x-y)(x+y+1)$ with $x,y=q^{1/2+o(1)}$, impossible. For $a=j=4$ both inputs have order 5 modulo $q$ for $q>5$. Thus $y\equiv x^i\bmod q$ for $1\le i\le4$. The first three choices are impossible by distinctness and $x,y=q^{1/4+o(1)}$. The last would give $q\mid xy-1$ with $1<xy<q$. This proves Lemma 4.

To prove (3), select $S_p=c_p q_p$ on every row outside $T$ satisfying (8) with $e=1$. The unselected rows cost
$$
                  W_p\le \log S_p\ll_\kappa 1+\log c_p,
           \qquad c_p=S_p/q_p,
$$
since $q_p\le K$ or $\kappa\log q_p\le\log c_p$. In each collision delete the lighter row. These costs sum to at most the minimum in (3), by the second assertion of the lemma and the fact that each input chose just one target. Each selected arrow increases since $p^2<S_p<q^{1+\kappa}$. Failure of (3) would therefore give all three conditions of Section 2. This proves (3), also with the sum of the lighter collision weights in place of the minimum.

## 5. Moving binary forms

For a squarefree integral homogeneous binary form $F$ of fixed degree $r\ge3$ and coprime integers $u,v$ with $F(u,v)\ne0$, assume
$$
    (r-2-\eta)\log\max(|u|,|v|)
       \le\log\operatorname{rad}|F(u,v)|+
                    O_{r,\eta}(1+h(F)).
 \tag{M}
$$
Here $\eta>0$ is arbitrary and $h(F)$ is the log maximum absolute coefficient after removal of content. This follows from the rational case of [OpenAI, *The abc conjecture*, Theorem B, page 2](https://4unitmaths.com/abc-openai.pdf#page=2), taken as a hypothesis. Using an integral form without removing content on the right only enlarges the radical. The specialization $XY(X+Y)$ gives integer $abc$.

Under (M), shrinking $\kappa$ and increasing $K$ in Lemma 4 if needed, distinct inputs can never have a common target in (8), and a row of multiplicity two has no predecessor satisfying (8).

To see this, again pass to hypothetical sequences with $\log c,\log d=o(H)$ at a common target or along two consecutive arrows with a double output $S_2(p)=c q^2$. In the latter case $\log p=H+o(H)$ so the same scale works for its predecessor.

For the remaining single collision $S_2(p)=c q$, $S_4(x)=d q$, we have
$$
                 d(2p+1)^2=4c S_4(x)-3d .
$$
The quartic on the right is squarefree by the rational critical value argument of Section 3. Homogenize and multiply by the coordinate vanishing at infinity. Applying (M) at $(x,1)$ gives $(3-\eta)\log x\le 2\log x+o(H)$, impossible for small $\eta$ since $\log x\sim H/4$.

Two double arrows to the same target are excluded by the congruence modulo $q^2$ of Section 3 with $p,x=q^{1+o(1)}$. For (5) and (6) with $b'$ fixed, the right sides are squarefree of degree $2b'$ for every allowed specialization. Homogenize and add infinity as above. Since $\log x\sim H/b'$ and $\log p\sim H$, (M) gives
$$
                (2b'-1-\eta)\log x\le b'\log x+o(H),
$$
a contradiction. Likewise (7) gives $(3-\eta)\log p\le2\log p+o(H)$ since $\log x\sim\log p\sim H$ there.

Finally suppose $b'\to\infty$ in (5) or (6). Write $z=x^{b'+1}$ and $t=d(x-1)$. Then $\log x,\log t=o(H)$ and $\log z\sim H$. In (5) put $q=(z-1)/t$ and in (6) put $p=(z-1)/t$. The corresponding relations are
$$
 \begin{aligned}
  4c(z-1)^2-3t^2 &= t^2(2p+1)^2,\\
  (z-1)^2+t(z-1)+t^2 &= c t^2 q^2 .
 \end{aligned}
$$
In each case take the quadratic on the left, homogenize it and multiply by $XY$ to mark zero and infinity. Its two roots are simple and nonzero except possibly when $4c=3t^2$ in the first case. For a squarefree form, (M) at $(z,1)$ gives $(2-\eta)\log z\le H+o(H)$ since $\operatorname{rad}(z)=x$, a contradiction. In the exception $(2p+1)^2=3z(z-2)$. The odd integers $z,z-2$ are coprime, so $z-2$ is a square times a divisor of 3. Then $2+(z-2)=z$ contradicts integer $abc$, since the log radical is at most $\tfrac12\log z+o(H)$. This proves the asserted strengthening of Lemma 4.

For (4) select all rows outside $T$ with $Q_p=q^e$ satisfying (8) for $c=S_p/Q_p$. By (9),
$$
                 W_p\ll 1+\log c+\log q.
$$
Thus the unselected rows have $W_p\ll_{\kappa,K}1+\log c$. If (4) failed, Section 2 would apply using the strengthened lemma, again a contradiction. This completes the proof.

## 6. Limitations

The constants are ineffective. In (4) a large collection of outputs can each split into two or more substantial parts. The argument gives no upper bound for the sum of those parts. It therefore leaves unrestricted finiteness, nonexistence of odd perfect numbers and the restricted Ore conjecture open.

For the classical fixed-polynomial inputs see also the references and proofs in [Ends](Ends.md). Neither (M) nor the cited preprint proof of integer $abc$ has been independently verified here. This is a research draft without formal verification, peer review or a priority claim.
