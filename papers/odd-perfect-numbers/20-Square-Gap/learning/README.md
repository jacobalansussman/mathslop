# Inverse enumeration of the denominator and learning which prime to resolve next

Jacob Sussman · AI-assisted research experiment for review · 30 December 2026

## 1. A finite result for arbitrary even exponents

Let $Y>1$ be an odd square with $1<\sigma(Y)/Y=A/D<2$ in lowest terms and $\gcd(A,Y)=1$. Write $b=\log(A/D)$, $h=\log Y$, $J=\log D$ and
$$
          R(Y)=\frac{J(J+b)}{bh}.
$$
The previous [direct search](https://github.com/jacobalansussman/mathslop/blob/f25d7ba510e1c28393ebfa89872e44666f4b6ae9/papers/odd-perfect-numbers/19-Feedback/search.py) covered a million odd square roots. Searching by missing factors gives a much larger finite range.

**Computer-assisted proposition.** Every such $Y\le2^{132}$ satisfies $R(Y)>1$. On the smaller range $Y\le2^{50}$ the unique minimum occurs at $Y=2379^2$ and is between $2.607554867$ and $2.607554868$.

Indeed $0<b<\log2$ gives
$$
                   R(Y)>\frac{(\log_2 D)(1+\log_2 D)}{\log_2 Y}.
$$
For $D\ge2048$ the last quantity is at least $132/\log_2 Y$, which already gives both claims since $132/50=2.64$. Otherwise $D$ is an odd integer from 3 through 2047, because $D\mid Y$ and the abundancy is strictly between one and two.

The [inverse enumeration](inverse.py) covers all 1,023 remaining denominators at height $Y\le2^{132}$ and finds exactly [38 triples](leaves.csv). The one with $Y=2379^2$ has $(A,D)=(97,61)$. Every other triple has $R>3.6$. All 38 have square root at most 11,895. These are statements about the finite range only. In particular the list does not classify all odd squares with $D<2048$ at arbitrary height.

## 2. Why the search is exhaustive

Set $L=2^{132}$. Fix $D$ and consider
$$
                       D\sigma(Y)=A Y.
$$
Suppose $X$ is a product of full prime powers already chosen for $Y$. Then $D\sigma(X)\mid AY$. Any prime appearing in this partial product must belong either to $Y$ or to $A$, exclusively. Every prime dividing $D$ must belong to $Y$.

**Why no hidden factors are missed.** If $Z=Y/X>1$, it must share a prime with $D\sigma(X)$. Otherwise $Z\mid D\sigma(X)\sigma(Z)$ would imply $Z\mid\sigma(Z)$, impossible since $1<\sigma(Z)/Z<2$. Equivalently every prime in $Y$ is reachable by following divisor sums from primes of $D$. This argument uses complete prime powers so that $X$ and $Z$ are coprime.

The state records $X$, $S=\sigma(X)$, and a partition of the prime copies of $DS$.

* At a chosen internal prime $p$, the remaining capacity is $v_p(X)-v_p(DS)$. A negative capacity is impossible.
* At primes assigned to the numerator, $E$ is the product of their current copies in $DS$. Necessarily $E\mid A$, so $E<2D$.
* Every other prime $q$ of $DS$ is pending with its full multiplicity $v=v_q(DS)$.

Initially $X=S=E=1$ and the pending list is the factorization of $D$. If $q\mid D$ or $E q^v\ge2D$, $q$ is forced inside. Its minimum power is $q^{v+(v\bmod 2)}$. Reject a state if the product of the minimum forced powers times $X$ exceeds $L$. At any internal prime power $y=q^a$ we also have
$$
        y<\sigma(y)\mid A(Y/y),\qquad y^2<(2D-1)L
$$
where the divisibility uses $\gcd(y,\sigma(y))=1$ and the strict bound uses $A\le2D-1$.

Choose any forced prime, or any pending prime if none is forced. In the latter case also try assigning it to $A$. The internal branches run over every even $a\ge v$ within the two size bounds, reserving the minima at the other forced primes. Multiply $X$ by $q^a$, multiply $S$ by $\sigma(q^a)$ and update all copies. Reject any overflow or $S\ge2X$. This last ratio increases with $a$ for the same base. Every branch decides a new prime and the increasing products $X E$ are bounded, so the recursion is finite.

When no prime is pending the preceding argument forces $Y=X$. Accept exactly when all capacities vanish. Then $DS=E X$, $D<E<2D$ and $\gcd(E,DX)=1$. The denominator is exact. The ordering policy can change the size of the tree without changing any of its answers.

## 3. Two details of the certificate

**Trial division has an exact stopping rule.** The denominators are small. For a row $y=q^a$, the code factors $\sigma(y)$ by trial division. If all primes through $Q\ge4096$ have been removed, every prime of the residual $c$ exceeds $A$. Hence $c\mid Y$, and $\gcd(c,y)=1$. We can reject $yc>L$. For nonsquare $c$ a square multiple must pay at least one more prime above $Q$, so $ycQ>L$ also suffices for rejection.

If $Q^2<c<Q^3$, the residual has at most two prime factors with multiplicity. A square in that interval is the square of a prime. A nonsquare is squarefree, so $yc^2\mid Y$. This gives another rejection if $yc^2>L$. A residual at most $Q^2$ is one or prime.

These rules suffice at the final cutoff $Q=5{,}000{,}000$. In fact $y>2c/3$ by $\sigma(y)/y<3/2$. Thus $c\ge Q^3$ would give $yc>2Q^6/3>L$, and for a nonsquare $c>Q^2$ below $Q^3$ one gets $yc^2>2Q^6/3>L$. There is no unproved primality test. The program raises an error if a row remains unresolved.

**Log comparisons.** For $1\le x\le2$ put $z=(x-1)/(x+1)$. The positive series for $\log x$ gives
$$
  0\le\log x-2\sum_{j=0}^{15}\frac{z^{2j+1}}{2j+1}
                 \le \frac{2z^{33}}{33(1-z^2)} .
$$
Strip off powers of two and use the same formula for $\log2$. [The checker](check.py) uses rational intervals for the 38 triples and independently obtains the same list by a direct calculation through odd square root 11,999. This direct calculation checks the small examples. The completeness argument up to square root $2^{66}$ relies on the inverse recursion.

## 4. Learning the recursive branch order

Which pending prime should be resolved first? The [optimizer](train.py) learns this choice from how many recursive calls it takes to finish an entire denominator. The branching proof and candidate features were supplied. The optimizer can improve its ordering, but cannot change the mathematical exclusions.

On a seeded split, 80 denominators supply the feedback and the other 943 are excluded from fitting. The starting rule takes the largest eligible prime. A linear policy maximizes an integer dot product of eight features, with ties going to the largest prime. The features are bit length, pending multiplicity, count of available internal exponent choices, and five quantities for the first available internal row. Availability here uses the size and row-factor tests before comparing this row with the rest of the state.

For each factor $p^m$ of that row put $w_p=\lfloor\log_2p\rfloor+1$. At assigned internal primes the first two quantities count excess and matched copies relative to the exact remaining capacities, weighted by $w_p$. The third counts $\sum_p(m-1)w_p$, a discrete approximation to the log loss when the divisor sum is replaced by its radical. The last two count weighted copies at primes outside the internal and pending sets, and at pending primes. All five are zero if no row is available. The radical feature is inspired by height estimates. It does not assume an $abc$ inequality.

The first stage mutates each coefficient by one in either direction and keeps the vector minimizing training visits, then total absolute coefficient size, then lexicographic order. It repeats from the winner until stable or five updates. The second stage uses the resulting policies themselves as candidate subroutines. It learns whether to switch to one of the top three alternatives according to a state predicate. The four available predicates are presence of a forced prime, presence of a chosen prime, presence of free internal capacity and having more than two eligible choices. The switch is retained only if it improves total training visits.

The first stage tried 32 vectors and reduced training visits from 5,692 to 5,644. The second tried 12 combinations and reached 5,632. Its learned rule maximizes bit length plus the overflow feature when a prime is forced. When none is forced, it subtracts the radical loss feature as well. The rule therefore adapts to the recursive state and distinguishes repeated copies from distinct factors.

## 5. Did the learning help?

Each held-out denominator received the same cap of 64 recursive calls per policy. On a separate uncapped pass, the checker compares all returned triples for every policy against the reference traversal. The visit count includes terminal and immediately rejected states. Different policies incur different amounts of work within a visit.

| Rule | Finished out of 943 at cap | Visits with cap | Visits to finish all |
|---|---:|---:|---:|
| Smallest eligible prime | 227 | 49,631 | 248,394 |
| Largest eligible prime | 541 | 37,939 | 69,213 |
| Fewest available internal powers | 542 | 37,934 | 69,395 |
| Learned linear rule | 541 | 37,902 | 68,842 |
| Learned conditional rule | 542 | 37,919 | 68,817 |

The conditional rule saved 396 uncapped visits relative to largest-first, about 0.57%. It tied the best fixed rule on completed cases at the cap. Fitting alone took 224,959 plus 67,757 visits. Training cost greatly exceeded the saving on this run. This is an exploratory comparison on one related family of denominators, with the split reused during development. There is no evidence here of a net speedup or of self-improvement across unrelated theorem searches.

Run the checker with Python 3.11 or later and assertions enabled. Only the standard library is needed. The reference sweep uses 74,905 recursive calls without learned exclusions. No conditional height input enters the finite proposition. These computations have not been formally verified.

## 6. A sparsity consequence without a size cutoff

The inverse construction also bounds the number of potential counterexamples without running any search. For fixed $C>0$, let $M_C(H)$ count the qualifying odd squares with $\log Y\le H$ and $R(Y)\le C$. Then
$$
 \boxed{\displaystyle M_C(H)\le
 \exp\left(\left(\frac{\log 2}{2}+o(1)\right)\frac{H}{\log H}\right).}
$$
This consequence is unconditional. It leaves open infinitely many exceptions.

**Proof.** Put $B=\log2$. Since $J^2\le C B H$ and $A<2D$, encoding the pair $A,D$ requires at most $2\exp(2\sqrt{C B H})$ possibilities. Once both are known, every pending prime belongs to $A$ if and only if it is external. Thus there is no external choice left. In the construction of Section 2, always take the largest pending prime. Its label is determined by earlier steps and $D$.

Take $T=H/(\log H)^3$. For primes at most $T$ record the exponent, using zero for absence. This costs at most $(1+H)^T$ possibilities since the base is at least 3. For larger internal primes, write down their half-exponents in the order in which the inverse construction meets them. The sum of these positive integers is at most $m=\lfloor H/(2\log T)\rfloor$. There are $2^m$ such lists, including the empty one, by summing the numbers of ordered compositions of the integers through $m$. The decoder knows when to read the next entry because it knows the prime label and $A$. It recovers every factor by Section 2. Hence
$$
 M_C(H)\le 2\exp(2\sqrt{C B H})(1+H)^T 2^m .
$$
Take logs and use $\log T\sim\log H$. $\square$

For any prescribed deterministic rule assigning one even exponent to each prime, there is at most one qualifying square per pair $A,D$ obeying that rule. Indeed the decoder then needs no exponent list at all. In particular, over all squares with a common positive even exponent allowed to vary from square to square, the count is at most $2(1+H)\exp(2\sqrt{C B H})$ for large $H$. This is a counting argument. It does not bound the work of producing or checking the individual factorizations.
