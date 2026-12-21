# Bounding one full prime power with abc and a pair of height coordinates

Proof draft · 20 December 2026

## Results for independent review

Let $N$ be odd and perfect. For any full prime power $M=p^a\parallel N$, I obtain the following two estimates.

* **Using the rational abc inequality at exponent $1+1/1000$**, $M\ll N^{11/24}$. The constant is absolute and has not been evaluated. For $a=1,2$ the argument is elementary.
* **Using the two-coordinate truncated height inequality** for each rational $0<\eta<1$, choose $w=r^b$ largest among the full components whose divisor sum is divisible by $p$. Then $M\ll_\eta N^{(2+8\eta)/5}$ unless $(p^{a+1},r^{b+1})$ belongs to a fixed proper algebraic subset $Z_\eta$. For $a=1$ no exception is needed. For example $\eta=1/160$ gives $41/100$.

Taken together with both inputs, the first estimate still applies on the second estimate's exceptional set. The second estimate requires no hypothesis that $N$ have boundedly many prime factors. Neither statement excludes all possible $N$. A configuration with many moderate-sized components can obey both estimates.

The external statements are treated as inputs here. The exact [rational abc inequality in the MIT report](https://math.mit.edu/~drew/abc/index.html) is OAI.NumberTheory.ABC.abc.variants.lt_constant_mul. The [product-of-lines specialization, §2.1, (V)](https://hexagonmath.org/pdf/2612.01710v1) cites OpenAI's Vojta preprint. These inputs are related. Only the second estimate uses the exceptional-set version in dimension two. No Lean verification of this deduction, independent review or priority claim is implied.

## 1. The cofactor and the suppliers

Write $A=N/M$. Coprimality of $M$ with $\sigma(M)$ gives a positive integer $E$ such that
$$
\sigma(A)=ME,\qquad 2A=E\sigma(M),\qquad
\tfrac12 ME<A<\tfrac34 ME. \tag{1}
$$
In fact $p\nmid E$. In order to prove the first estimate, it is enough to show $E\gg M^{2/11}$, since $N>M^2 E/2$.

For each supplier $w=r^b\parallel A$ with $p\mid\sigma(w)$, write $\sigma(w)=m_w p^{k_w}$, $p\nmid m_w$, $k_w\ge1$. Write $B$ for the product of all nonsupplying full components of $A$. Then
$$
\sum_w k_w=a,\qquad \sigma(B)\prod_w m_w=E. \tag{2}
$$
There are at most $a$ suppliers. A proper divisor of $N$ has abundancy $I=\sigma(n)/n<2$ by strict increase on divisibility. Since $2-I(B)\ge1/B$, and $1-1/I(q^j)<1/q$,
$$
1/B\le2-I(B)\le2\left(1/p+\sum_w1/r\right).
$$
Here we used $1-\prod c_i\le\sum(1-c_i)$ for $0\le c_i\le1$. Let $r$ be the smallest supplier base. Thus either $p\le2(a+1)B$ or $r\le2(a+1)B$. **We only use this alternative for $a\le6$**, so none of our constants grows with the exponent. In the second case $r m_w\le 2(a+1)E$. If a different supplier has cofactor $u$, then $B\le E/u$ and $r m_w\le2(a+1)E/u$.

## 2. Low exponents, without a height conjecture

Take $a=1$ or 2. The option $p\ll B\le E$ suffices. Otherwise use the smallest supplier base from §1 and abbreviate $k=k_w$, $m=m_w$. We have $rm\ll E$. Put
$$
z=(1-r)m,\qquad G=\gcd(r^b,\sigma(p^a)).
$$
Equation (1) implies $r^b\mid E G$. Also $zp^k=1-r^{b+1}$, so $zp^k\equiv1\pmod G$.

If $a=1$ then $k=1$, so $z\equiv-1\pmod G$. Thus $pm<3r^b/2\le3E|z+1|/2\ll E^2$, giving $M\ll N^{2/5}$.

If $a=2$, $p^2+p+1\equiv0\pmod G$ and $p^3\equiv1\pmod G$. For $k=1,2$ respectively $z$ is congruent to $p^2,p$ modulo $G$. Therefore $G\mid z^2+z+1$. Since $z\le-2$,
$$
p^k m<3r^b/2\le3E G/2\le3E (rm)^2/2,
\qquad p^k\ll E^2 r. \tag{3}
$$
For $k=2$ use $r\ll E$. For $k=1$ and $b\le2$ use $p\ll r^b\ll E^2$. Otherwise $b\ge4$, as exponent 3 would make the divisor sum a multiple of 4. Then
$$
r^5\le r^{b+1}<rmp\ll Ep,\qquad
p^5\ll E^{10} r^5\ll E^{11}p.
$$
Thus $p^4\ll E^{11}$, exactly $E\gg M^{2/11}$. This is the limiting exponent in the combined bound. The congruence above is the small-degree version of the elimination used for a different purpose in Odd-perfect-abc.pdf.

## 3. The abc estimate and the special prime

For $a\ge4$, put $\delta=1/1001$. Apply abc to $1+(p^{a+1}-1)=p^{a+1}$. The radical is at most $p^2\operatorname{rad}(\sigma(M))$, and $\sigma(M)\mid2A$. Therefore
$$
p^{a-1-\delta(a+1)}\ll \operatorname{rad}(A). \tag{4}
$$
All exponents of $N$ are even except one, because each odd exponent contributes a factor 2 to $\sigma(N)$. Let $\lambda$ be the base of an exponent-one component of $A$ if there is one, and 1 otherwise. All remaining components have exponent at least 2. Thus
$$
\operatorname{rad}(A)^2\le A\lambda.
$$
If $\lambda\le E$, equations (1) and (4) give $E\gg p^{a/2-1-\delta(a+1)}$. Dividing this exponent by $a$ gives at least $249/1001>2/11$.

Suppose henceforth $\lambda>E$. Then $a=2h$ is even. By (1), $\lambda\mid\sigma(M)$. Also $\lambda$ is a supplier, as otherwise $\lambda+1\mid E$. Put
$$
\lambda+1=u p^t,\qquad 1\le t\le a,\qquad u\mid E.
$$
For $d=\sigma(M)/\lambda$, reduction modulo $p^t$ gives
$$
d\equiv-(1+p+\cdots+p^{t-1})\pmod{p^t},
\qquad d>p^t(p-2)/(p-1).
$$
Since $\lambda$ is odd, $u$ is even and $\lambda\ge2p^t-1$. For $p\ge5$ and $t\ge h$, this would give $d\lambda>(2-1/5)(3/4)p^{2h}>(5/4)p^{2h}\ge\sigma(M)$, impossible. For $p=3$, $t\ge h+1$ is impossible by the same comparison using $(2-1/3)(1/2)\cdot9>3/2$. Consequently in both cases
$$
\lambda\le3u p^{a/2-1},\qquad t<a.
$$
Combining this with (4) and $\operatorname{rad}(A)^2\le A\lambda$ gives
$$
p^{a/2-1-2\delta(a+1)}\ll E u. \tag{5}
$$
For $a\ge8$ use $u\le E$. The resulting lower bound on $E$ has exponent relative to $M$ at least $2985/16016>2/11$.

## 4. Recovering the loss for fourth and sixth powers

There is another supplier by $t<a$. Apply §1 with $a=4$ or 6. If $p\ll B\le E/u$, multiply (5) by $p\ll E/u$ to obtain $p^{a/2-2\delta(a+1)}\ll E^2$, which suffices.

Otherwise choose the smallest supplier base $r$. It differs from $\lambda$ since $\lambda\ge2p-1>p$, so a minimum strictly below $p$ cannot be $\lambda$. In detail, if $p>2(a+1)B$, then $r\le2(a+1)B<p$. We get $r\ll E/u$. The component $w=r^b$ is at least $2p/3$ and has exponent at least 2. Counting its contribution to the radical exactly gives
$$
\operatorname{rad}(A)^2\le A\lambda\frac{r^2}{w}
\ll A\lambda\frac{E^2}{u^2 p}.
$$
Repeating (5) with this saving gives
$$
p^{a/2-2\delta(a+1)}\ll E^3/u.
$$
Multiply by (5) to remove $u$. The result is
$$
E^4\gg p^{a-1-4\delta(a+1)}.
$$
Relative to $M$, the lower exponent for $E$ is $2983/16016$ at 4 and $237/1144$ at 6. Both exceed $2/11$. All possible exponents have now been covered. Equations (1) and (3)–(5) therefore give $M\ll N^{11/24}$.

## 5. What a height estimate on two coordinates adds

Here take the supplier with the **largest full power** $w=r^b$, independent of the choices made in §4. Assume $a\ge2$. Put $T=p^{a+1}$ and $S=r^{b+1}$. For each fixed rational $0<\eta<1$, take as input
$$
(TS)^{1-\eta}\ll_\eta \operatorname{rad}(T(T-1)S(S-1))
$$
outside a proper algebraic subset $Z_\eta$ of the plane. This is the integer case of (V).

The key gain comes from counting the radical only once. All prime factors in the two divisor sums divide $2N$. The two extra factors $p-1,r-1$ have product less than $pr$. Thus the radical is at most $2pr\operatorname{rad}(N)$. Cancel $pr$ using $TS=Mwpr$, and bound $TS\le N^2$. This gives
$$
Mw\ll_\eta p\sqrt{A\lambda}\,N^{2\eta}. \tag{6}
$$
For $\lambda\le E$, use $w>2p/3$ and $A<ME$. Squaring (6) gives $M\ll_\eta E^2N^{4\eta}$.

If $\lambda>E$, it is a supplier by (2), so $w\ge\lambda$. Using also $w>2p/3$ gives $w^2\ge(2/3)p\lambda$. Squaring (6) yields $M\ll_\eta p E N^{4\eta}$. Since $p\le\sqrt M$, this implies $M\ll_\eta E^2 N^{8\eta}$.

Finally $E<2N/M^2$. Hence $M^5\ll_\eta N^{2+8\eta}$ outside $Z_\eta$. With $\eta=1/160$, any component exceeding a fixed constant times $N^{0.41}$ has to give an exceptional pair, while the abc estimate still applies. There is no specific value here for the constant or for the degree of the exceptional set.

## 6. Scope and next step

One advantage of (6) over an estimate with one coordinate per prime is that the dimension stays two. An exceptional curve could still contain infinitely many of the relevant pairs. On a fixed-exponent branch $a,k$, substitute
$$
(T,S)=(p^{a+1},1+(r-1)m_w p^k)
$$
in a polynomial for the exceptional locus. A proper polynomial remains nonzero in the variables $p,(r-1)m_w$ by comparing leading coefficients in the second variable. Showing that the resulting relation has no admissible large prime solutions is a separate problem. Even if it were solved, a bound on one component does not control the cumulative cancellation from many smaller ones.

For the denominator approach the relevant case is a deletion from $N$ with $U$ twice an even prime power. The estimate above limits concentration in one component. It gives no lower bound on $D$ that grows fast enough with the product of all the repeated factors of the deletion. The spectral estimate in Odd-perfect-spectral-overlap.md gives a lower bound on shared factors for large exponents. It cannot by itself supply the missing upper bound on total cancellation.

Run `python verify_component_bridge.py` for rational comparisons, 12,146 modular transfer checks, 2,821 actual supplier examples and 7,800 excluded valuation patterns. These are local tests only. The external statements and the universal deductions above require separate review.
