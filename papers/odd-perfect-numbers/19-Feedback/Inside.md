# What must happen inside the extracted square?

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. The local scale

Use the notation of [the extraction proof](Feedback.md). Let $Y=\prod p^{a_p}$ be any of its odd squares, write $h=\log Y$, $D=Y/\gcd(Y,\sigma(Y))$, $A=\sigma(Y)D/Y$ and put
$$
 R_*=\sum_{p\mid Y}\log p,\quad L=\log h,\quad l=\log L.
$$
Suppose $h\to\infty$ and $\log D=O(\sqrt h)$. Then $\log A=O(\sqrt h)$ as well. We obtain
$$
 \boxed{\displaystyle R_*\ge
        \left(\frac{1}{32\log 2}-o(1)\right)\frac{L^3}{l}.}          \tag{1}
$$
This is the square-root version of the [radical argument](https://github.com/jacobalansussman/mathslop/blob/3fac5357bf32237306fd70db40b06c903fc4cd67/papers/odd-perfect-numbers/05-Harmonic/RadicalGrowth.md). That note's first theorem uses a cube-root threshold. We give the details at the larger threshold needed here.

In particular suppose $p$ has stationary weight $m\ge\epsilon>0$, $s=a_p\log p\to\infty$ and $s=o(\log N)$. Use the final estimate in Section 4 of the extraction proof with $t=m/s$ and $a=t/2$. **Just among the primes with stationary density at least $m/(2s)$**, the sum of their logs is at least
$$
        \left(\frac{1}{32\log 2}-o(1)\right)
                         \frac{(\log s)^3}{\log\log s}.
$$
Their total prime-power height is at most $2s/m$. The global radical of $N$ alone would give no such local statement.

## 2. Proof of (1)

Suppose $R_*\le L^3$, since otherwise we are done. Write $k=\omega(Y)=O(L^3)$, $n_p=a_p+1$, $z_p=n_p\log p$, $s_p=\sigma(p^{a_p})$. Start with $\prod_{p\mid Y}p/(p-1)$ and multiply by $1-e^{-z_p}$ in nondecreasing order of $z_p$, ending with $A/D$. Immediately before a step of size $z_i$ the current rational exceeds $A/D$ and has denominator at most $\exp(R_*+\sum_{j<i}z_j)$. The excess is at most $k(k+1)e^{-z_i}$ since the initial product is at most $k+1$, by ordering the primes. Rational separation gives
$$
 z_i\le T+\sum_{j<i}z_j,\qquad T=\log D+R_*+\log(k(k+1))=O(\sqrt h).
$$
The right side at most doubles after each step. Since $\sum z_i\ge h$, we have $2^kT\ge h$ and $k z_{k-j}\ge2^{-j}h-T$ for $0\le j<k$. Take the last $d=\lfloor L/(2\log 2)-\sqrt L\rfloor$ rows. These exist for large $h$, and $\log z_{k-j}\ge L-j\log 2-O(l)$ for $0\le j<d$.

In each selected row retain targets $q\mid Y$ with $w_{pq}=v_q(s_p)\log q\ge\sqrt h$. Denote their set by $Q_p$. For
$$
          T_p=(p^{n_p}-1)\Big/\prod_{q\in Q_p} q^{v_q(s_p)}
$$
we have $\log T_p\le\log p+\log A+k\sqrt h\ll\sqrt h L^3$. Here all external factors in $s_p$ divide $A$, since $\gcd(A,Y)=1$.


Use [Bugeaud, Theorem 1.1, (1.2)](https://arxiv.org/pdf/2209.00275#page=2) on the nonzero form
$$
 \log(1-p^{-n_p})=-n_p\log p+\log T_p+\sum_{q\in Q_p}v_q(s_p)\log q .
$$
Its absolute value is at most $2e^{-z_p}$. The arguments are rational integers, coefficients are $O(h)$, and the theorem bounds the negative log absolute value by an absolute constant to the power of the number of arguments times $O(L)$ times the product of their log heights enlarged to at least one. Thus with an absolute $C\ge3$,
$$
      \sum_{q\in Q_p}\log(C\log q)\ge \log z_p-L/2-O(l).
$$
Summing the progression gives at least $(1/(8\log2)-o(1))L^2$ on the left across the selected rows.

Let $j_q$ count how many of them retain $q$. By lifting the exponent at the order of $p$ modulo $q$,
$$
 v_q(p^{q-1}-1)\log q\ge w_{pq}-\log n_p\ge\tfrac12\sqrt h.
$$
Each such base is a root of $X^{q-1}=1$ modulo $q^{\lceil\sqrt h/(2\log q)\rceil}$. There are at most $q-1$ roots since each nonzero class modulo $q$ lifts uniquely by the nonzero derivative. Products of these bases to independent powers from zero to $\lfloor\sqrt h/(4L^3)\rfloor$ remain roots. They are distinct by prime factorization and have logs at most $\sqrt h/4$, so are distinct even modulo the stated modulus. Hence $\log q\ge b j_q$ with $b=L/2-3l-\log4$.

For $j_q>0$, monotonicity of $\log(Cx)/x$ for $x\ge b$ and $b j_q=O(L^2)$ give
$$
    j_q\log(C\log q)\le\frac{\log(C b j_q)}{b}\log q
               \le (4+o(1))\frac lL\log q .
$$
Summing and comparing proves (1). $\square$

## 3. Which fixed primes can absorb visits?

Let $F$ be any fixed finite family of odd primes. Define $\lambda(q)$ as the least odd prime divisor of $q-1$, with value infinity if none exists. Use $w_q=\min(M,\lambda(q))$ for a fixed integer $M\ge3$. Then for the squares above,
$$
             \sum_{q\in F} w_q v_q(Y)\log q\le h+o(h).              \tag{2}
$$
In the supplier walk on $N$ let $F'$ denote any subset of $F$ present with $\min_{q\in F'} h_q\to\infty$. With $\theta=H r_E$ we obtain
$$
 \boxed{\displaystyle\sum_{q\in F'} w_q(\pi_q-\theta\nu_q)
                         \le1-\theta+o(1).}                       \tag{3}
$$
For example if $\nu(F')\to0$, then $\pi(F')\le(1-\theta)/3+o(1)$, improving to $(1-\theta)/5+o(1)$ if no member is one modulo three. If every $q-1$ is a power of two, $\pi(F')=\theta\nu(F')+o(1)$ by letting $M$ grow after taking limits. The growing-height condition matters because a bounded-height stationary obstruction would require a separate argument.

These estimates adapt the size accounting in [moving targets](https://github.com/jacobalansussman/mathslop/blob/3fac5357bf32237306fd70db40b06c903fc4cd67/papers/odd-perfect-numbers/05-Harmonic/MovingPlaces.md) to the stationary excess. Here the targets are fixed and the extracted squares have no Euler component.


**Proof.** We may assume $F$ is nonempty. Write $[x]_F$ for the part supported on $F$ and $d=\operatorname{lcm}_{q\in F}(q-1)$. For every prime base $p$ and length $n_p$, lifting at the order gives
$$
       [s_p]_F\mid [p^d-1]_F n_p .
$$
For $q=p$ the left valuation is zero. For any other contributing $q$, the order divides $d$ and $n_p$. The excess over the valuation at the order is at most $v_q(n_p)$. By [Bugeaud, Evertse and Győry, Theorem 2.1(i)](https://arxiv.org/pdf/1708.08290#page=3) applied to the separable polynomial $X^d-1$ with $d\ge2$, for any fixed $\eta>0$,
$$
         \log[s_p]_F\le(1+\eta)\log p+\log n_p+O_{F,\eta}(1).
$$
This step is ineffective. Summed errors besides $\eta\log p$ are $o(h)$, because $\omega(Y)=o(h)$ and $\log\tau(Y)=o(h)$. For the latter absorb $a+1\le2^a$ into $p^{\epsilon a}$ at all large primes and use a bounded factor at each of the finitely many others.

Deliveries to $q$ at order one cost at most $\log n_p$ per row in total by lifting. Otherwise the order is odd and exceeds one, so $w_q-1\le a_p$ and always $w_q-1<M$. For bases $p\in F$ the total log contribution into $F$ is $o(h)$ by the fixed-base bound. For other bases, multiply the row bound by $\min(M,a_p)$ and sum. Missing copies cost at most $M\log D$. Thus
$$
 \sum_{q\in F}(w_q-1)v_q(Y)\log q
     \le (1+\eta)\sum_{p\notin F} a_p\log p+M\log D+o(h).
$$
Taking $\eta$ arbitrarily small proves (2), even if $\log D=o(h)$ replaces the square-root bound. The $o(h)$ in the displayed estimate is for fixed $\eta,M,F$.

Finally, only levels with $h\ge s=\min_{q\in F'}h_q$ contribute on the left of (3) after (1) of the extraction proof. Among these, levels with $J>h^{3/4}$ have integrated weight $\int h\,du\le B/\sqrt{s}$ by $\int J^2\,du\le B$. All other contributing levels admit (2) uniformly as $s\to\infty$, with absent primes assigned zero. Integrate using (1) of the extraction proof to get (3). $\square$

