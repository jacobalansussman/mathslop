# Which exceptional frequencies can actually carry the mass?

[Model](README.md) · [Previous theorem](../two-obstructions/Sieve.md) · [Progressions](Progressions.md)

All constants below are independent of $P$. They may depend on the fixed positive lower bound for $F_1/P^{10}$. We use the model and the two mass assumptions in the [overview](README.md). Write $u\to v$ if $v\mid S_u$, and $S_Q=\sigma(Q^\alpha)$. For a prime $s\mid v-1$ and prime $v$ write

$$
H_s(v)=\{h\in\mathbb F_v^\times:h^s=1\},\quad
T_{v,s}(a)=\sum_{h\in H_s(v)}e^{2\pi i ah/v},\quad
B(v,s)=\max_{a\ne0\bmod v}|T_{v,s}(a)|.
$$

Fractions at frequencies mean division in $\mathbb F_v$. For $g\in H_s(v)$ we have $T_{v,s}(ga)=T_{v,s}(a)$. The distinction between frequencies and their multiplicative cosets matters below.

## 1. Selecting the actual payments

**Lemma 1.** There are $\gg P^8/L$ first-tier targets $q\asymp P^8$. At each selected $q$ we can select one middle length $m\mid q-1$ and $\gg P^2$ distinct middle suppliers $p$ of that length with

$$
p\asymp P^{10}L/m,\qquad p\bmod q\in H_m(q). \tag{1}
$$

Each selected $p$ receives $\gg m$ distinct regular suppliers $x$ of a single length $r=r(p)$ dividing $p-1$. We can arrange one of the following alternatives throughout the selection.

* **A.** $r$ is a third-tier length.
* **B.** $r$ is a first- or second-tier length.

We may partition the targets first into any fixed finite number of classes and retain a class of positive proportion. The constants may change. Along an infinite sequence one may pass to a subsequence to keep the same alternative.

**Proof.** At every target $v$, the sum of the valuations $v_v(S_u)$ is the exponent of $v$ in $N$. Count a regular supplier once, reserving multiplicities beyond the first and all special-row payments. Their total logarithmic cost is bounded by $R+\log S_Q=o(P^{10})$. To recall why this includes an arbitrary $Q$, the first copies into $Q\le P^{20}$ cost $O(P^9L^3)$ from the bound on the number of bases. If $Q>P^{20}$, some regular row contains it, so $\log Q=O(P^2L)$. All feeding lengths divide $Q-1$ and there are $O(P^2)$ of them. At most $P^2$ bases can supply each length by the root count modulo $Q$, since the bases are smaller than $Q$. This costs $O(P^6L)$ apart from repeats. Finally $\log S_Q\le\alpha\log Q+\log2$.

The targets below $cP^8$ have mass $O(cP^{10})$ for fixed small $c>0$ by the prime counting upper bound. The targets above this cutoff for which $q-1$ has a prime divisor in either outer band have mass $O(P^{10}/L)$. Indeed Brun–Titchmarsh gives $O(P^8/(bL))$ primes per divisor $b$, and each outer band's reciprocal sum is $O(1/L)$. Remove these targets. No first- or third-tier supplier can feed a remaining $q$, since a prime length $s<q$ feeding it gives order exactly $s$.

Discard middle targets for which fewer than half the required copies come from distinct regular suppliers. Their mass is $o(P^{10})$, and their total outgoing cost is at most their mass plus $\log 2$ by multiplicativity of abundancy. Discard their outputs as well. Thus $\gg P^8/L$ surviving first-tier targets still receive $\gg P^2$ distinct usable middle suppliers. For example, a fixed positive fraction of lost copies at a target costs that same fraction of its mass. The same reasoning applies separately on a target class carrying a fixed positive fraction of the mass.

Each target has at most a bounded number of eligible incoming lengths because their product divides $q-1$ and each is at least $P/2$. Fix a length $m$ supplying $\gg P^2$ primes at that target. The lifts below $\delta P^{10}L/m$ contribute $O_c(\delta P^2)$ for fixed $\delta>0$. Apply Brun–Titchmarsh on each of at most $m$ nonzero classes modulo $q$. The ratio of the cutoff to $q$ is at least $\delta P^{1/10}L$, so the logarithm in its denominator is $\gg L$. Fix sufficiently small $\delta$. This proves (1).

Every remaining $p$ is larger than all the lengths and has at least half its demand from distinct regular primes. Their lengths divide $p-1$, again with a bounded number of possibilities. Choose the most frequent one, breaking ties once per $p$ for all its targets. There are $\gg m$ suppliers of that length. Split by alternatives A and B and keep a majority at each target, then retain a positive proportion of targets of the same type. $\square$

## 2. Averages in place of individual maxima

Let $W$ be a sufficiently large **fixed** squarefree product of small primes, chosen below. Write $\mathcal B=[P/2,P]\cap\mathbb P$. All constants in what follows may also depend on $W$.

**Theorem 2.** In alternative A every selected $(q,m)$ satisfies, with $J=\lfloor Wm/(P L)\rfloor$,

$$
\frac{1}{|\mathcal B|J}\sum_{b\in\mathcal B}\sum_{j=1}^J
|T_{q,m}(j/(Wb))|\gg P L. \tag{2}
$$

In alternative B every selected middle supplier $p$ satisfies, for $r=r(p)$ and $J'=\lfloor Wr/m\rfloor\ge 1$,

$$
\frac{1}{J'}\sum_{j=1}^{J'}|T_{p,r}(j/W)|\gg m. \tag{3}
$$

In particular (2) places $q$ in the previous $E_1$, and (3) places $p$ in $E_2$. In case B the selected middle suppliers, counted once across all targets, have total mass $\gg P^{10}$ by (1), the column counts and the outgoing cost bound. In case A the selected targets themselves have this mass. These are restrictions on the part of each old exceptional set that actually transmits large payments.

**Proof.** Here is a useful interval estimate. Count $n\le Y$ in one progression of step $D$ coprime to $v$, with $n\bmod v\in H_s(v)$. Let $J_0\ge1$ satisfy $J_0\asymp Dv/Y$ with fixed comparison constants. If the progression has $\gg v$ terms, complete blocks and at most one partial block give $O(sY/(Dv))$. Otherwise the count is at most

$$
C\frac{sY}{Dv}+\frac{C}{J_0}\sum_{j=1}^{J_0}|T_{v,s}(j/D)|. \tag{4}
$$

Here we use $Y/D\gg1$. Indeed an affine change maps the problem to an interval of length at most $Y/D+1$ in the index variable. Center the Fejér kernel $F_H(t)=H^{-1}|\sum_{a=0}^{H-1}e^{2\pi iat}|^2$ there with $H\asymp J_0$, $1\le H\le J_0$, and $H$ small enough that the interval is within $1/(2H)$ on the unit circle. There $F_H\ge 4H/\pi^2$. Its nonconstant coefficients have modulus at most 1. Summation over the affinely transformed subgroup gives (4). If $J_0$ is bounded the first term alone suffices with a constant depending only on the comparison constants.

For A, every selected $p$ satisfies $p\equiv1\bmod b$ for some $b\in\mathcal B$. It is a unit modulo $W$. Count over all $\varphi(W)$ unit classes and all $b$, with $Y=P^{10}L/m$, $D=Wb$, $v=q$, $s=m$. The comparison constants for (4) depend only on the fixed scale bounds in Lemma 1, not on $W$. The main terms contribute at most

$$
C\frac{\varphi(W)}W\frac{Ym}{q}\sum_{b\in\mathcal B}1/b
\ll \frac{\varphi(W)}W P^2.
$$

Take $W$ large enough to make this less than half the lower bound in (1). The remaining terms must supply $\gg P^2$. Since $|\mathcal B|\ll P/L$ this gives (2).

For B, count the predecessors $x$ of $p$ of length $r$, all at most $Y=P^{10}L/r$. Ignore the $O_W(1)$ primes dividing $W$. Take $D=W,v=p,s=r$. The main term summed over unit classes is $O((\varphi(W)/W)m)$ by (1). If $Wr/m<1$, the complete-block estimate gives this same bound since $Y/(Wp)\ge1$. Enlarge $W$ if necessary to leave at least half the demand unmet in the main terms in both cases. Thus $Wr/m\ge1$ in B and (4) proves (3). The constants are fixed before sending $P$ to infinity. $\square$

Two consequences clarify why (2) and (3) are stronger tests.

* Since $m\ge P^{1.1}$ and $r\le P^2$, case B requires a power jump in the incoming length. By the Bourgain–Glibichuk–Konyagin bound $B(p,r)\ll r p^{-\nu}$ for a fixed $\nu>0$ when $r\ge p^{1/10}$, (3) forces $r\gg m P^{8\nu}$. In particular $J'$ grows by a power.
* The thresholds in (2) and (3) exceed the respective square-root scales by factors at least $P^{0.05}L$ and $P^{0.1}$. Cauchy–Schwarz gives corresponding lower bounds $\gg P^2L^2$ and $\gg m^2$ on the *mean squares*. An upper bound of $o(P^2L^2)$ and $o(m^2)$ respectively, outside sets of negligible participating mass, would exclude the model. No such upper bound is claimed.

## 3. Distinct symmetry classes

**Lemma 3.** One may discard negligible mass so the frequencies in each individual average (2) or (3) represent pairwise distinct cosets of its root subgroup. Even identifying opposite signs causes no collisions among the displayed positive frequencies.

**Proof.** If two nonzero rational frequencies $f,g$ are in the same coset up to sign, writing $f/g=u/v$ gives a divisor of $u^{2s}-v^{2s}$ at the modulus, where $s$ is the subgroup order. For unequal positive rationals of the sizes here this is a nonzero integer of log size $O(sL)$. It has $O(s)$ prime divisors above $P^7$.

In (2), $J<b$ for every $b$ for large $P$, so the fractions $j/b$ are distinct reduced rationals. For a fixed $m$ there are $O_W(m)$ of them. At most $O_W(m^3)$ primes $q$ collide for that $m$. Summing even over all integers $m\le P^{1.9}$ gives $O_W(P^{7.6})$ targets, costing $O_W(P^{9.6}L)=o(P^{10})$.

In (3), take the union of the lists for a given $r$ over all possible $m$. After removing the common $1/W$ this is contained in $[1,WP^{0.9}]$. Summing the same bound over $r\le P^2$ costs $O_W(P^{5.8})$ primes $p$, of mass $O_W(P^{7.7}L)$. Their total output costs at most that plus $\log 2$. Deleting these middle suppliers and then the $q$ losing more than a fixed fraction of their selected inputs preserves the conclusions with adjusted constants. $\square$

For example, in (2) let $\mathcal F$ denote the listed frequencies. The multiplication map $\mathcal F\times H_m(q)\to\mathbb F_q^\times$ is now injective. Its image supports exactly $m$ copies of each coefficient in (2). The full Parseval identity sums $|T_{q,m}|^2$ to $qm$ over all frequencies including zero. Thus Parseval alone bounds the mean square by $q/|\mathcal F|$, which is much larger than $P^2L^2$. Distinctness is useful but insufficient.

## References

* For the elementary prime-progression upper bounds, see [the previous sieve, §2](../two-obstructions/Sieve.md) or [Brun–Titchmarsh via the Selberg sieve](https://personal.science.psu.edu/rcv4/571s25/Class571-04.pdf). For counts in single classes of length $\gg P^{0.1}$, one can also run the elementary square-weight calculation of the previous note on the progression index.
* J. Bourgain, A. A. Glibichuk and S. V. Konyagin, [Estimates for the number of sums and products and for exponential sums in fields of prime order](https://www.cambridge.org/core/journals/journal-of-the-london-mathematical-society/article/abs/estimates-for-the-number-of-sums-and-products-and-for-exponential-sums-in-fields-of-prime-order/8241A5A73C7EBEB2B43CE669C54F75F9), JLMS (2006). We use the [subgroup form in Kowalski's exposition](https://people.math.ethz.ch/~kowalski/small-subgroups.pdf), with no particular numerical saving assumed.
