# A gap below the quarter bound and an obstruction to four-step returns

**Jacob Sussman** · AI-assisted proof draft for review

Let $N$ be odd and perfect, $H=\log N$, $f^a\parallel N$, $W=a\log f$. Use the function
$$
 \Psi(y)=c\,y^{2/3}
 \exp\!\left[-C_0(\log(3+y))^{2/3}(\log\log(10+y))^{1/3}\right]
$$
from [Star](Star.md). The positive constants $c,C_0$ may be adjusted at each occurrence. In particular $\Psi(y)\gg_\epsilon y^{2/3-\epsilon}$ as $y\to\infty$.

**Theorem 1.** For a fixed odd prime $f$ with $f-1$ a power of two, and sufficiently large $N$,
$$
                         \boxed{f^{4a}\le N\exp[-\Psi(H)].}          \tag{1}
$$
The constants and threshold here may depend on $f$. In particular this applies to 3 and 5. The [earlier quarter bound](../17-Stationarity/Fermat.md) has $64f^2\tau(N)^4$ in place of $\exp[-\Psi(H)]$, where $\tau$ counts divisors. The improvement still allows $W/H$ to tend to $1/4$ from below.

**Theorem 2.** Allow any odd prime $f$. In the [supplier walk](../17-Stationarity/README.md), a step from a prime chooses one copy of it uniformly, then goes to the prime whose divisor sum supplied that copy. Suppose the unique prime $E$ of odd exponent has exponent one, its sole supplier is $p$, and $f,E,p$ are distinct. Let $r$ be the probability of the four-step path
$$
                         f\to E\to p\to x\to f
$$
summed over every prime $x\notin\{f,E,p\}$. Then with absolute constants
$$
                   \boxed{1+\log f+W(1-r)\ \ge\ \Psi(W).}           \tag{2}
$$
This restricts a specified collection of paths. Other paths may return at step four. The lower bound on the missed probability for fixed $f$ tends to zero.

Both proofs use the simultaneous logarithm estimate in [Star, Section 4](Star.md) and the elementary lemmas in [CubeGap](CubeGap.md). Neither assumes a conjectural height inequality. These are necessary conditions and leave the existence question open.

**A local example.** Write $I(n)=\sigma(n)/n$. Consider the four assignments $3^4, 2801^1, 7^4, 11^2$. Their divisor sums give
$$
 \sigma(2801)=2\cdot3\cdot467,\quad
 \sigma(7^4)=2801,\quad
 \sigma(11^2)=7\cdot19,\quad
 \sigma(3^4)=11^2 .
$$
If these were full components in a perfect number, the route $3\to2801\to7\to11\to3$ would have probability $(1/4)\cdot1\cdot(1/4)\cdot1=1/16$. This exhibits the local divisibilities only. The four components leave unfilled demands as well as factors 19 and 467 outside the loop. In fact including just one forced copy of 19 gives
$$
     I(3^4\cdot2801\cdot7^4\cdot11^2\cdot19)=18680/9261>2,
$$
so this particular assignment is impossible.

## 1. Isolating the four-step path

Use the hypotheses of Theorem 2. Write $G_n(z)=1+z+\cdots+z^{n-1}$. Set
$$
\begin{gathered}
 A=f^a,\quad P=p^b\parallel N,\quad Y=N/(AEP),\quad
 L=\log p,\quad S=bL,\\
 G_{b+1}(p)=mE,\qquad E+1=Cf^k,\qquad k=v_f(E+1)\le a,\\
 T=f^{a-k},\qquad B=fT,\qquad M=(C-B)m .
\end{gathered}
$$
The exponents $a,b$ and all exponents in $Y$ are even since $v_2(\sigma(N))=1$. We have $m$ odd, $C$ even and $f\nmid C$. Also $g=f^{v_f(m)}\mid T$ by exact balance at $f$. In particular $v_f(M/B)=-1-v_f(T/g)<0$. We have
$$
 B G_{b+1}(p)-M=mC(f^{a+1}-1),\qquad
 Bp^{b+1}-Z_0=(p-1)mC(f^{a+1}-1),\qquad
 Z_0=B+(p-1)M.                                                   \tag{3}
$$

For each $x^d\parallel Y$ write
$$
 G_{d+1}(x)=wp^e,\quad p\nmid w,\quad
 h_x=d\log x,\quad u_x=eL,\quad
 y_x=v_x(G_{a+1}(f))\log x .
$$
Thus $0\le y_x\le h_x$, $\sum u_x\le S$, and $\sum y_x\le W+\log(3/2)$, with sums over $x\mid Y$ prime. For any subset $\mathcal X$ of these primes put
$$
 V_x=\exp(h_x-y_x),\quad V=\max_{x\in\mathcal X} V_x,\quad
 U=\prod_{x\in\mathcal X} w,\quad
 D=\log(2fTCmVU)+S-\sum_{x\in\mathcal X}u_x ,
$$
where the empty maximum is 1. Each $V_x$ is an integer and $x^d\mid V_x(f^{a+1}-1)$.

**Claim.** Uniformly in the subset,
$$
                              D\ge\Psi(S).                        \tag{4}
$$

## 2. A local estimate and a shorter congruence

For $x\in\mathcal X$ and $e>0$, we have
$$
              u_x\ll D+L+\frac{b+1}{e}\log(2w).                  \tag{5}
$$
In fact $\lambda=w(1-x)$ satisfies $\lambda p^e\equiv1\bmod x^d$. Take $h=1$ or 2 and $j\ge1$ with $s=je-h(b+1)$ and $|s|\le e/3$, as in [CubeGap, Section 3](CubeGap.md). This uses $e\le b$. By (3),
$$
   x^d\mid V_x\left[B^h p^{\max(-s,0)}
         -Z_0^h p^{\max(s,0)} w^j(1-x)^j\right].                 \tag{6}
$$
Indeed multiply the difference of $h$-th powers in the second congruence of (3) by $V_x\lambda^j p^{\max(s,0)}$. The bracket is odd since $B$ is odd. The two coefficients of $1$ and $(1-x)^j$, including $V_x$, have log absolute values at most $u_x/3+O(D+L+j\log(2w))$.

When $j\le d/2$, use the size of (6) directly. Otherwise the two Padé pairs in CubeGap replace $1,(1-x)^j$ by polynomials of degrees at most $d/2$ with coefficients $\exp(O(j))$, retaining divisibility for both pairs and nonvanishing for at least one by the determinant. Thus
$$
           d\log x\le (d/2)\log x+u_x/3+O(D+L+j\log(2w)).
$$
Now $d\log x=u_x+\log w-\log I(x^d)\ge u_x-O(1)$, proving (5).

A second relation is important when $L$ is large. Write $b=ie+r_0$, $0\le r_0<e$, so $i\ge1$. Multiply the second difference in (3) by $V_x p^{e-1}\lambda^{i+1}$ to get
$$
 x^d\mid V_x\left[Bp^{r_0}-M\lambda^i
                              -(B-M)p^{e-1}\lambda^{i+1}\right].
$$
Again the bracket is odd. Hence
$$
 d\log x\le(e-1)L+(i+1)(\log x+\log w)+O(D).                     \tag{7}
$$

## 3. The intermediate prime and the simultaneous estimate

We show $L\ll D$. Otherwise take a sequence with $L/D\to\infty$. Since $S-\sum_{x\in\mathcal X}u_x$ is a nonnegative multiple of $L$, eventually $\sum_{\mathcal X} e=b$. Take all rows of positive $e$ with $w>1$ and just one of largest $e$ at each length with $w=1$. By the length test and counting lemma in [CubeGap, Section 2](CubeGap.md), these representatives have
$$
          \sum u_x\gg S,\qquad
          \sum\log(2w)\ll D_*:=D+L/\log(2+L)=o(L).
$$
Keep those with $u_x\ge c_1 S\log(2w)/D_*$ for small absolute $c_1>0$. We still have $\sum u_x\gg S$. On each retained row $(b/e)\log(2w)\ll D_*$, so (5) gives $e=O(1)$. Also $b\log(2w)\ll D_*$. Subtract $(e-1)L$ in (7) and use $d\log x\ge eL-O(1)$. It follows that
$$
             \log x\gg L/b,\quad \log w=o(\log x),\quad d\ll b .
$$
The last bound uses $d\log x=eL+\log w+O(1)$. Thus $d+1$ is a prime dividing $p-1$, and every such length contributes $O(L)$ by the same counting lemma. Since at most $O(b/\log(2+b))$ prime lengths occur, the retained sum forces $b=O(1)$.

Now **every** row in $\mathcal X$ with $e>0$ has $\log x\gg L$ by (7), since $b$ is bounded and $\log w\le D=o(L)$. Consider the integer
$$
       R_x=\operatorname{Res}_z(wz^e-1,\ B G_{b+1}(z)-M).
$$
We have $x\mid V_x R_x$ by evaluation at $p$ and the integral Bézout identity for the resultant, using $wp^e\equiv1\bmod x$ and (3). As the degrees are bounded, $|V_x R_x|\le\exp(O(D))$. Consequently $R_x=0$ for every such row.

Let $z$ be a common root in an algebraic closure of $\mathbb Q_f$, with valuation normalized by $v_f(f)=1$. Since $G_{b+1}(z)=M/B$ has negative valuation, so does $z$. The leading term of the geometric sum has strictly smallest valuation. Using $wz^e=1$, we deduce
$$
                 b\,v_f(w)=e\big(1+v_f(T/g)\big).
$$
Summation and $\sum e=b$ would give $\sum v_f(w)=1+v_f(T/g)$. But the entire $f$-part of $\sigma(Y)$ is $T/g$ by exact balance, a contradiction. This proves $L\ll D$.

To finish (4) we may assume $D\le S/2$. Repeat the selection with $D$ in place of $D_*$, since $\sum_{\mathcal X}u_x\ge S/2$. It gives a collection with
$$
         \sum u_x\gg S,\quad u_x\ll D,\quad
         \log w\ll u_x D/S,\quad u_x\gg S/D.
$$
In particular $S\ll D^2$ since the number of representatives is $O(D)$. These are the hypotheses of [Star, Section 4](Star.md) with that section's $(H,B,Q)=(S,D,S/D)$. Its simultaneous logarithm bound (7) gives (4), using $D\le S/2$ to invert the estimate for large $S$. Bounded $S$ is absorbed by the constants. $\square$

## 4. Localizing to the paths that actually return

The path probability is
$$
                  r=\frac{k}{a}\,\frac1S
                         \sum_{x\mid Y}u_x\frac{y_x}{h_x}.
$$
Put $R=\sum u_x y_x/h_x$, so $R\le S$ and $rS\le R$. Set $J_* =1+\log f+W(1-r)$. We may assume $r\ge1/2$ and $W$ large. Then $\log T\le W(1-r)$ since $r\le k/a$. As $(u_x-h_x)_+\le\log I(x^d)$, we have
$$
            rS\le R\le W+O(1),\qquad
            S=W-\log T+\log(Cm)+O(1)
$$
by $P I(P)=mE$ and $E+1=Cf^k$. Hence $S\asymp W$, $\log(Cm)\ll J_*$, $S-R\ll J_*$ and $W-R\ll J_*$.

Choose $\mathcal X$ by $y_x>h_x/2$. The supply from the omitted rows is at most $2(S-R)$, giving $S-\sum_{\mathcal X}u_x\ll J_*$. For $u'_x=\min(u_x,h_x)$,
$$
\begin{aligned}
 \sum_{\mathcal X}(h_x-y_x)
    &= \sum_{\mathcal X}(h_x-u'_x)\\
    &\quad+\sum_{\mathcal X}(u'_x-y_x)\\
    &\le 2\sum_{x\mid Y} y_x(1-u'_x/h_x)
                  +\sum_{x\mid Y} u_x(1-y_x/h_x)\\
    &\le 2(W+O(1)-R)+(S-R)\ll J_* .
\end{aligned}
$$
For the first inequality use $h_x<2y_x$ on the chosen rows and $u'_x-y_x\le u_x(1-y_x/h_x)$, and for the last use $\sum(u_x-u'_x)\le\log2$. Thus $\log V\ll J_*$. Also
$$
           \log U=\sum_{\mathcal X}(h_x-u_x+\log I(x^d))
                   \le 2\sum_{x\mid Y}y_x(1-u'_x/h_x)+\log2
                   \ll J_* .
$$
We conclude $D\ll J_*$. Now (4) and $S\asymp W$ give (2). $\square$

## 5. Recovering the cost of supplies to a fixed prime

Now fix $f$ with $f-1$ a power of two. We may assume $W\ge H/5$ and $H$ large. Any ordinary source $x\ne f$ supplying $f$ must be $1\bmod f$, since its order divides both $f-1$ and an odd length $n$. Thus it contributes $v_f(n)$ by lifting the exponent. The Euler source of exponent $\alpha$ has $v_2(\alpha+1)=1$, so the only additional possible order is two. Consequently $T=f^{a-v_f(E+1)}\mid\tau(N)$, also when $E=f$. The elementary estimate $\log\tau(N)=o(H)$ follows by bounding $d+1\le x^{\epsilon d}$ for all sufficiently large primes $x$ and allowing a constant per remaining prime.

Hence $k\log f=W-o(H)$, $E\ne f$, and $\alpha=1$ since otherwise $N\ge A E^5$ and $\log E\ge W-o(H)$. If $p=f$, then $G_{a+1}(f)=mE$ implies $m\equiv-(f^k-1)/(f-1)\bmod f^k$ and $m>f^k/2$. This contradicts $mE\le(3/2)A$ for large $H$. Thus the preceding setup applies.

Write $F=f^k$, $J=p^{v_p(G_{a+1}(f))}$ and $Q=p^{v_p(E+1)}$. We have $Q\mid C$, $JQ\mid P$, and
$$
        \sigma(Y)=\frac{P}{JQ}\frac{T}{g}W_0,\qquad
        2Y=\frac{G_{a+1}(f)}{J}\frac{C}{Q}\frac{m}{g} W_0           \tag{8}
$$
for an integer $W_0$ prime to $p,f$. These follow by balance at $p,f$ and then $\sigma(N)=2N$.

The key estimate, valid for every fixed $\epsilon>0$, is
$$
                \log T\le\epsilon\log W_0+O_{f,\epsilon}(\log H).  \tag{9}
$$
Indeed $g\le b+1$ by the order argument. In every row $x^d\parallel Y$ put $n=d+1$, $t_x=v_f(G_n(x))$ and $w=f^{t_x}w'_x$. Thus $\prod w'_x=W_0$. In the following estimates take only rows with $t_x>0$, so $t_x=v_f(n)$ and $t_x\log f\le\log n$.

* If $e=0$ then $\log w\ge d\log x$. If $e>0$ and $n$ is composite, the proof of the length test in CubeGap gives $\log w\gg\sqrt n\log x$. In either case $t_x\log f\le\epsilon\log w'_x$ outside finitely many pairs $(n,x)$, since $\log n/(\sqrt n\log x)$ tends to zero as $n+x$ grows.
* Otherwise $n$ is prime and must equal $f$, so $t_x=1$. We can again charge $\log f$ to $\epsilon\log w'_x$ unless $w$ is bounded in terms of $f,\epsilon$. For these bounded $w$, the rows with $\log w>u_x/8$ have bounded $x$. The rest number $O(\log(2+b))$ by the counting lemma at length $f$ over the geometric intervals in $1\le e\le b$. Here $f\mid p-1$ by the order of $x$ modulo $p$, since $p\ne f$.

This proves (9) since $b\ll H$.

## 6. Closing the quarter estimate

We recall the short-return estimate in [Fermat, Section 3](../17-Stationarity/Fermat.md),
$$
                    Jg\le 4B(C+B)m\le4B^2Cm.                     \tag{10}
$$
Indeed $J\mid Z_0$ by (3) and $J\mid P$, while $g\mid Z_0$ and $Z_0$ is odd. For $p\le3B$ its size gives the result. For $p>3B$ and $J=p^\ell>1$, reduction of the first identity in (3) modulo $J$ gives $J\mid M-B G_\ell(p)$. The difference is nonzero by the unequal $f$-valuations, and $B G_\ell(p)<J/2$. Hence $J\le2|M|$, sufficient since $g\le T$. The case $J=1$ is immediate.

Let $\Delta=H-4W$. From (8), $2Y\ge\sigma(Y)$, $E/Q\ge F/2$, $P\ge mCF/2$ and (10), we obtain
$$
 N\ge\frac{A^2 P^2 W_0}{4Jg}
        \ge\frac{A^4 C m W_0}{64 f^2 T^4}.
$$
Thus $\Delta\ge\log(CmW_0)-4\log T-O_f(1)$. Using (9) with $\epsilon=1/8$ gives
$$
       \log(2fTCmW_0)\ll_f \Delta+C_f\log H                       \tag{11}
$$
for sufficiently large $C_f$.

Choose all primes of $Y$ in (4). From (8), $U=(T/g)W_0$, and $\prod_{x\mid Y}V_x=(C/Q)(m/g)W_0/2$ because $G_{a+1}(f)$ has no factors outside $p$ and $Y$. Indeed it is odd, coprime to $f$ and cannot supply $E$. Also $S-\sum u_x=\log(JQ)$, controlled by (10). Therefore $D\ll_f\Delta+C_f\log H$ by (11). Since $S\ge W-\log T-O(1)\gg H$ and $S\le H$, (4) gives
$$
                   \Delta+C_f\log H\gg_f\Psi(H).
$$
Absorb the logarithm and adjust constants to obtain (1). $\square$

### Uniform version

If $f$ is allowed to vary over odd primes with $f-1$ a power of two, the same argument gives
$$
                 (4a-3)\log f\le H-\Psi(H)
$$
with absolute constants for sufficiently large $H$. Here are the changes. The reduction to $W\ge H/5$, $\alpha=1$ and $p\ne f$ was uniform. In (9) the composite and zero-$e$ cases use an absolute finite list of pairs for fixed $\epsilon$, with $t_x\log f\le\log n$ on that list. When $n=f$ and $\log w>u_x/8$, we have $9\log w>(f-1)\log x$, giving the same absorption outside an absolute finite list. When $n=f$ and $\log w\le u_x/8$, there are $O(\log H)$ such rows and each costs $\log f=O(\log H)$ since $n\le1+H/\log3$. Thus the error in (9) can be replaced by $O_\epsilon(\log^2 H)$ uniformly.

Retain the factor $f^2$ explicitly in the bound for $N$. We get
$$
 \log(Cm)+\tfrac12\log W_0
     \le \Delta+2\log f+O(\log^2 H).
$$
Consequently $\log(2fTCmW_0)\ll\Delta+3\log f+C_2\log^2 H$ for a large absolute $C_2$, by the uniform version of (9). The estimates for $D$ using (8) and (10) are absolute multiples of $\log(2fTCmW_0)$. Apply (4) and absorb the logarithmic error as before.

## 7. Stationary probability at the fixed prime

Let $\pi_f$ be the stationary probability of $f$ and $\tau_f^+$ its first positive return time in the supplier walk. Under the hypotheses of Theorem 1 and for sufficiently large $a$, there is $c_f>0$ with
$$
           \pi_f\le\tfrac14-c_f\Psi(H)/H,\qquad
           \mathbb E_f\tau_f^+\ge4+c_f\Psi(H)/H.
$$
For $W<H/5$ the stationary flow estimate of [Fermat, Section 4](../17-Stationarity/Fermat.md) gives $\pi_f\le W/H+o(1)$ as $a\to\infty$, which suffices. Otherwise Section 5 here gives exponent one at $E$ and $k\log f\gg H$. Apply equation (6) of that earlier argument to the single supplier $E$ and recipient $f$. Since the stationary density at $E$ is at most $1/H$, it yields
$$
           \pi_f\, k/a\le(k\log f+\log2)/H .
$$
Thus $\pi_f\le W/H+O(1/H)$, and (1) proves the asserted gap. The second bound follows from the mean return identity $1/\pi_f=\mathbb E_f\tau_f^+$ for this irreducible finite walk, also proved there. $\square$

[Exact checks](source/QuarterGap-source/verify.py) exercise the divisibilities and selection inequalities independently of any perfect-number example. These are finite regression tests. The asymptotic argument is in the text.
