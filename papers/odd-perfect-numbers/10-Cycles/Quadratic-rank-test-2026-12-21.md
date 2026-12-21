# A test of the elliptic curve approach to shared primes

Research · 21 December 2026 · For independent review

## What this tests

Write $F(x)=x^2+x+1$. If $p^2$ and $r^2$ are exact components of an odd perfect number, their outputs are $F(p)$ and $F(r)$. A prime occurring to order one in each can supply a complete pair even though neither source supplies a square on its own. This is a possible way to bypass a restriction on double returns in the [last note](Return-loss-2026-12-21.md).

For $r=p+c$, $c>0$, a common divisor $g$ satisfies
$$
g\mid c(c^2+3).
$$
Indeed $g\mid c(2p+c+1)$ and $(2p+c+1)(2p+1-c)=4F(p)-3-c^2$. Thus fixing the difference already restricts the shared primes, but there is no fixed difference across a hypothetical perfect number.

Consider the proposed elliptic curve test obtained by fixing both $c$ and a residual factor $d>0$ and asking about
$$
F(x)F(x+c)=d z^2. \tag{1}
$$
For an actual pair one can take $z=g$ and $d=F(p)F(r)/g^2$, or remove the largest square. For a global strategy based on rank zero one must constrain $c,d$ independently and explain why the relevant curves have rank zero. Here is an obstruction to doing that indiscriminately.

## Unconditional calculation

**Proposition.** Suppose $c,d$ are positive integers and $(x,z)$ is a positive integral solution of (1). Put $t=2x+c+1$. If
$$
t\nmid(c^2+3)^2,
$$
the elliptic curve below has positive rational rank. So does the smooth projective curve of (1) with the indicated point as origin. In particular this happens whenever $t>(c^2+3)^2$. This is a sufficient test. Failure of divisibility is independent of how much square was extracted.

Expanding (1) gives
$$
16dz^2=t^4+2(3-c^2)t^2+(c^2+3)^2 .
$$
Set $U=dt^2$, $V=4d^2tz$, $a=2d(3-c^2)$ and $b=d^2(c^2+3)^2$. Then $P=(U,V)$ belongs to
$$
 E_{c,d}:\quad V^2=U^3+aU^2+bU .
$$
The cubic has distinct roots since $b\ne0$ and $a^2-4b=-48c^2d^2\ne0$. The tangent formula gives
$$
U(2P)=\frac{(U^2-b)^2}{4V^2}=
\left(\frac{t^4-(c^2+3)^2}{8tz}\right)^2 .
$$
If the displayed divisibility fails, the rational number in parentheses cannot be integral. Its square cannot be integral either. By the [Nagell–Lutz theorem for a monic integral cubic](https://math.mit.edu/research/highschool/primes/materials/2021/December/He-Wang-Xu.pdf), a rational torsion point would have integral coordinates. Hence $2P$ and $P$ have infinite order.

For the claim about (1), the two quadratics have distinct roots and no common root for $c>0$. The smooth projective double cover has four branch points and genus one. The map to $E_{c,d}$ above extends to a morphism of smooth projective curves. Take $(x,z)$ as origin and translate the image by $-P$. The translated morphism preserves the origin and is a [group homomorphism](https://math.mit.edu/classes/18.783/2025/LectureNotes4.pdf) by the fact recalled after Definition 4.18. It sends $(x,-z)$ to $-2P$, which has infinite order.

## Two checks where a shared prime really occurs

* $F(7)=3\cdot19$ and $F(11)=7\cdot19$. For $c=4$, $d=21$, $z=19$, the sufficient divisibility test is inconclusive. Direct addition gives $P=(7581,636804)$, $2P=(2025,79920)$ and $U(3P)=211426509/214369$. Thus this curve also has positive rank.
* $F(349)$ and $F(353)$ have gcd 19. Here $t=703>361$ and the proposition applies. With $z=19$, $d=42283533$, the checker gives $U(2P)=7152341149395225/1369$.

**Finite experiment.** Among 13,861 unordered pairs of distinct odd primes below 1,000, the checker finds 2,003 pairs sharing an output prime larger than 3. Of those 1,937 satisfy the proposition's sufficient test. Counts are by base pair, not by isomorphism class of elliptic curves. No rank conclusion follows from failing the test. These are local examples, with no assertion that they can occur together in any perfect number.

**Scope.** This does not use BSD. Positive rank gives infinitely many rational points but does not guarantee any further integral points with prime inputs. The obstruction rules out a blanket rank-zero strategy for this particular encoding. An elliptic curve chosen from several simultaneous restrictions, or a bound on integral points, might still help.

## Relevance of the December results

* [Family 386, rank and finiteness](https://github.com/openai/math/blob/main/lean/docs/386.md) reports the BSD rank equality over the rationals. It does not supply uniform control of these integral solutions as $c,d$ vary.
* [Beal and primes of order three, section 8](https://github.com/openai/math/tree/main/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026) addresses the exact geometric sums in this problem. Its Theorem 8.1 would force a valuation 1 or 2 in each length at least 12. Corollary 8.2 would leave only $3^4\mapsto11^2$ as an odd-prime base of even positive exponent with a perfect-power divisor sum. These are preprint inputs, absent from the [listed family 385 comparator targets](https://github.com/openai/math/blob/main/lean/docs/385.md). Neither prohibits the 19 example.
* [Simultaneous adelic comparison, Theorem 1.3](https://github.com/openai/math/tree/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026) provides a common comparison across primes for integral tensors. A plausible test would encode the distinct suppliers at each target together with their residue constraints. The open obligation is to prove that exact cancellation forces total local loss greater than the available height, with the same margin convention as the number of sources grows. Ordinary log products at perfection agree exactly after removing the factor 2. Encoding those products alone cannot give the strict inequality. No tensor satisfying the proposed requirements has been constructed.

## Reproduction

Run the [checker](verify_rank_test_20261221.py) with standard Python 3.9 or later and assertions enabled. Compare with the [log](rank_test_checks_20261221.log).

~~~sh
python3 -B verify_rank_test_20261221.py
~~~

The [bundle](ChatGPT-Quadratic-rank-test-2026-12-21.json) preserves the proof, checker and log as UTF-8 text and SHA-256 digests. There is no novelty or formal verification claim. The general question is open.

