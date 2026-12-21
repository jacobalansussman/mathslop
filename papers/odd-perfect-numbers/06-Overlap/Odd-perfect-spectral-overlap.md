# From spectral height estimates to shared divisor-sum factors

Research draft · 20 December 2026

## Result and scope

Let $m$ be odd with $4\nmid\sigma(m)$. Write $\sigma(m)/m=U/D$ in lowest terms. A component is a full prime power $p^a\parallel m$. Select the components with even $a$ and
$$
p^{a-22}\ge 10^{192}.
$$
Write $M$ for their product after discarding the largest selected component. The empty product is one. For a prime $q\mid m$, pair distinct components whose divisor sums both have odd $q$-valuation. Require at least one member of each pair to be selected and to have valuation exactly one. Use each source at most once **at each fixed target** $q$. Cap the number of pairs at $\lfloor v_q(m)/2\rfloor$. Let $P_s$ be the product of $q$ raised to the maximum possible number of such pairs. Selection for pairing is before discarding any component. Thus $P_s^2\mid\gcd(m,\sigma(m))$ and $P_s\mid P_4(m)$ from Odd-perfect-weighted-overlap.md.

**Conditional on the quantitative spectral input below**, for $M>1$,
$$
P_s^2 U D>M^{1/20}.
$$
For deficient $m$ this implies $P_s D>M^{1/40}/\sqrt 2$. For a hypothetical odd perfect $N$,
$$
\boxed{P_s(N)> M^{1/40}.}
$$
Here the factor 2 in the numerator of the perfect ratio can be omitted because the selected divisor sums are odd. The proof works even when $3\mid N$. There is no lower cutoff on the size of the whole integer. The restriction is local to the selected components. For instance, $p\ge10^8$ with even $a\ge46$ suffices, as does any odd prime with even $a\ge426$. There is no assertion that two such components must exist. When $M=1$ the non-strict statements are trivial. The calculation gives a lower bound on cancellation or on the denominator. It does not give the missing upper bound or exclude odd perfect numbers.

## 1. A local inequality

Write $s(t)=\prod_{q\parallel t}q$ for the product of the primes occurring exactly once. This differs from the product of primes of odd valuation. Put $x=p^{a+1}$.

The external input is the depth-refined estimate in Theorem B(a) of [Santiago Pineda Montoya, revision of 18 December 2026](https://hexagonmath.org/pdf/2612.03045v2), with bases $p,1$, difference sign and $a+1\ge12$. It assumes the Gaussian comparison of Hypothesis 2.1(ii), based on OpenAI's [absolute spectral height inequalities](https://github.com/openai/math/tree/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026). It gives
$$
2.5068\log(x-1)-2\log(x+1)<101+5.5068\log s(x-1).
$$
The paper's separate Lean result for existence of a simple prime in a difference of powers does not supply this quantitative inequality. I use the displayed estimate as an explicit hypothesis.

Since $1/x\le2^{-12}$, the correction from $\log(1\pm 1/x)$ on the left is greater than $-0.002$. Consequently
$$
\log s(x-1)>0.092(a+1)\log p-18.35.
$$
A prime occurring once in $x-1=(p-1)\sigma(p^a)$ occurs exactly once in exactly one factor. Thus $s(x-1)\le s(p-1)s(\sigma(p^a))$, and $s(p-1)<p$. Therefore
$$
\log s(\sigma(p^a))>(0.092a-0.908)\log p-18.35.
$$
Subtracting $a\log p/20$ leaves at least $0.042(a-22)\log p-18.35>0$ on the selected components. In particular $s(\sigma(p^a))>(p^a)^{1/20}$. This argument uses an estimate for the **size** of the simple part. A single prime supplied by the factor $p-1$ could otherwise account for all of an existence theorem.

## 2. The pairing argument is elementary

For each odd prime $q$ put $b=v_q(m)$, $v=v_q(\sigma(m))$, $h$ equal to the number of odd hits among all components, and $z$ equal to the number of selected simple hits. Then $z\le h\le v$ and $h\equiv v\pmod 2$. The number of allowed pairs is
$$
r=\min\{z,\lfloor h/2\rfloor,\lfloor b/2\rfloor\}.
$$
To attain $r$, set aside $r$ selected simple hits and match each to a different remaining odd hit. This also works with $r=0$ for primes outside the support.

We have
$$
z\le2r+|v-b|+(b\bmod2).
$$
When $r=z$ this is immediate. When $r=\lfloor b/2\rfloor$ use $z\le v$. When $r=\lfloor h/2\rfloor$ the only possible loss is one, and if $h$ is odd then either $b$ is odd or $v\ne b$.

There is at most one prime of odd exponent in $m$, since each such component gives an even divisor sum. If that target has any selected simple hit, omit one selected component supplying it from the product of simple parts. This removes the possible parity loss at that target, and cannot increase the exponent at any other. Otherwise omit none. The surviving product divides
$$
P_s^2\prod_{q\text{ odd}}q^{|v_q(\sigma(m))-v_q(m)|}=P_s^2 U_{\rm odd}D.
$$
The product of the surviving components is at least $M$. Apply Section 1 and use $U<2D$ for deficiency or $U_{\rm odd}=D=1$ for perfection. No disjointness across different targets is needed.

## 3. A separate effective threshold for the previous draft

The classical abc statement only asserts existence of a multiplier. [OpenAI's Theorem A](https://github.com/openai/math/tree/main/preprints/The-abc-conjecture-December-11-2026) gives an explicit one. Under that input, taking $\epsilon=10^{-5}$, put $K=\operatorname{tow}_6(100001\cdot 10^{15})$, with $\operatorname{tow}_0(t)=t$ and $\operatorname{tow}_{i+1}(t)=2^{\operatorname{tow}_i(t)}$.

Using the notation and estimates (1) and (2) of Odd-perfect-weighted-overlap.md, put $k=\omega(N)$, $L=\log N$. The two errors satisfy $E\le 2\epsilon L+k\log K$ and $\Delta\le\epsilon L+2\log K$. In either case the contribution besides the overlap and square terms is bounded by
$$
(2b+30)\epsilon L+[b(k+1)+260]\log K
$$
where $b=296$ if $3\nmid N$, and $392$ in general. Thus $L\ge10^6(k+1)\log K$ suffices to conclude $P(N)\ge N^{1/300}$ in the former case and $P(N)^8 J(N)\ge N^{1/50}$ in general. The same follows from the single cutoff
$$
N\ge K^{10^6(2K^{4000000}+1)}.
$$
For $k<2K^{4000000}$ use the cutoff directly. Otherwise $\log(k!)\ge(k/2)\log(k/2)\ge10^6(k+1)\log K$. This is an explicit but impractical threshold and depends on the earlier proof draft. Section 1 has a much smaller threshold in exchange for a restriction on exponents.

## 4. What to check next

* Verify Hypothesis 2.1(ii) and the depth refinement independently. See the [OpenAI release history](https://github.com/openai/math/blob/main/history.md) for the distinction between the arithmetic tensor geometry manuscripts and their applications.
* [Minh Khoa Pham, Theorem 1.3](https://hexagonmath.org/pdf/2612.03209v1) conditionally gives at least one simple prime of the repunit itself when $a+1\ge12$. Investigate a weighted version of the argument in Section 5 by activating its local tests only at repeated primes. Check stability and the costs at 2 and 3 before claiming a sharper inequality.
* The decisive missing estimate remains an upper bound on how many of these simple hits can pair, or on their product, when $D$ is small. Exponents 2 and 4 need separate treatment.

Run verify_spectral_overlap.py with Python 3 for the rational comparisons, 44,954 local valuation patterns and 56 elementary examples of division by $p-1$. The checks do not certify the external inputs. This is private draft mathematics without formal verification or priority claim.
