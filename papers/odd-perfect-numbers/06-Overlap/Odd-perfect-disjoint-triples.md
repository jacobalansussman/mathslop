# Disjoint triples of primes in divisor sums

Research draft · 20 December 2026

## Result

A triple $(p,r;q)$ consists of three distinct primes of $n$ with $q$ occurring to **odd multiplicity** in each of $\sigma(p^{a_p})$ and $\sigma(r^{a_r})$, where $a_p=v_p(n)$. Disjoint means that a prime is used only once in the entire collection, in any role.

Suppose $N$ is an odd perfect number with every nonspecial exponent 2 or 4. Write $k$ for the number of nonspecial primes and $e$ for the special exponent. Then there is a collection of $s$ disjoint triples **using nonspecial primes only** satisfying
$$
k\le 75s+12e.
$$
In fact any inclusion-maximal collection on these primes works. The result below for general integers is independent of the earlier prime counts and uses only elementary arguments and a small table. For the stated application, the [Main Theorem of Fletcher, Nielsen and Ochem](https://www.lirmm.fr/~ochem/opn/OPNS_Adam_Pace.pdf) implies that all primes of $N$ exceed $10^8$. Only the exclusion of 3, 5 and 7 is needed.

**Numerical corollary using the previous draft.** If $N$ is sixth-power-free, then $e=1$. The only other possibility by Euler's form is 5, and $3\mid\sigma(\pi^5)$ for either nonzero residue of $\pi$ modulo 3. Using the saved lower bound for $k$ gives more than
$$
1.549\times10^{23}
$$
disjoint triples with **all three primes above 360 billion**. Each target has its square dividing $\gcd(N,\sigma(N))$. Removing any full prime power destroys at most one triple. The surviving targets still have their squares in $\gcd(m,\sigma(m))$ for the resulting $m$.

This strengthens the structural conclusion of Odd-perfect-shared-targets.md in this restricted family. That argument allowed the special prime to supply an odd hit to every target, and allowed a source to be reused arbitrarily often. The present argument also has a different limitation. A very large special exponent weakens the estimate, and the large numerical corollary uses the earlier computer-assisted lower bound on the number of primes.

## General denominator inequality

For any odd $n$, write $\sigma(n)/n=U/D$ in lowest terms. Let $U_o$ be the odd part of $U$, and let $\Omega$ count prime factors with multiplicity. Define $F_j(x)=1+x+\cdots+x^{j-1}$.

Choose any subset $V$ of prime divisors $p>7$ with $j=a_p+1\in\{3,5\}$, $p\not\equiv1\pmod j$, and $7\nmid F_j(p)$. Call $j$ the type. Set $R=\sum_{q\mid n,\ q\notin V}a_q$. For an inclusion-maximal family of $s$ disjoint triples entirely in $V$, the claim is
$$
\boxed{|V|\le 75s+12\big(R+\Omega(U_o)\big).} \tag{1}
$$
Thus for deficient $n$,
$$
D>\tfrac12\,3^{\max(0,\lceil(|V|-75s)/12\rceil-R)}. \tag{2}
$$
Indeed $2D>U\ge U_o\ge 3^{\Omega(U_o)}$. For perfect $N$ in the result, $U_o=1$ and $V$ contains all nonspecial primes since $F_j(p)\mid2N$ excludes the forbidden small factors. Hence $R=e$.

## Proof of (1)

A prime $q$ in $V$ dividing $F_j(p)$ has $\operatorname{ord}_q(p)=j$ since $q>7$. Consequently $q\equiv1\pmod j$, so $q$ has the other type. In particular both sources of each triple have the same type.

Remove the three vertices of each selected triple. In the remaining set $W$, no two distinct sources can hit the same remaining target to odd multiplicity. Such a triple could be added, since $p\nmid F_j(p)$.

Call a factor occurrence a single copy of a prime in a component divisor sum. For each odd $q$, at most $a_q+v_q(U_o)$ occurrences are available over all sources, setting $a_q=0$ outside $n$. At each deleted target reserve two occurrences for the chosen triple that used it. These fit into its exponent. The rest can be allocated arbitrarily between remaining exponent slots and excess slots from $U_o$.

Mark a source in $W$ if any one of its occurrences goes outside $W$ or uses an excess slot. Ignore all outgoing factors of marked sources, keeping them in $W$ as possible targets. The unmarked sources now send all their factors to $W$ with at most $a_q$ incoming occurrences per target. They retain the original valuations, which is essential for the odd-hit restriction.

### The residue calculation

Assign each target a budget $b$ and charge each incoming source a weight $w_d$ if that source supplies the target with multiplicity $d$. The row depends on the target type and residue modulo 7.

| Type | Residue | Budget | $w_1$ | $w_2$ | $w_3$ | $w_4$ |
|---|---|---:|---:|---:|---:|---:|
| 3 | 1, 5 | 8 | 8 | 8 | | |
| 3 | 3 | 6 | 6 | 6 | | |
| 3 | 6 | 4 | 4 | 4 | | |
| 5 | 1, 6 | 7 | 7 | 0 | 7 | 0 |
| 5 | 2, 4 | 5 | 3 | 2 | 5 | 4 |
| 5 | 3 | 11 | 9 | 2 | 11 | 4 |
| 5 | 5 | 9 | 7 | 2 | 9 | 4 |

Residues 2 and 4 for type 3 are excluded by $7\nmid F_3(p)$. At each target, the multiplicities sum to at most 2 or 4 and at most one multiplicity is odd. The total incoming charge is at most the row budget, by direct enumeration. In the type 5 rows the only possible lists of length two are $(1,2)$ and $(2,2)$ up to order.

The key inequality goes in the opposite direction at every **unmarked source**. Its outgoing charge is at least **one more than its own budget**. The following table supplies the finite certificate. For a product of target powers store its residue modulo 7 and a flag indicating whether at least one exponent is odd. Entries give lower bounds on total charge. A dash denotes an impossible state.

| Target type | Flag | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---:|---:|---:|---:|---:|---:|
| 3 | no | 0 | 6 | — | 8 | — | — |
| 3 | yes | 8 | 12 | 6 | 10 | 8 | 4 |
| 5 | no | 0 | 2 | — | 2 | — | — |
| 5 | yes | 5 | 3 | 9 | 3 | 7 | 7 |

Start with the empty product at residue 1 with flag no. Multiplication by a target of residue $r$ raised to $d$ sends residue $x$ to $xr^d\bmod 7$ and sets the flag to yes if $d$ is odd, retaining it otherwise. In each transition the new entry is at most the old entry plus $w_d$. The new state is always defined. This proves the lower bound by induction for arbitrarily many distinct prime factors. The attached checker exhausts all 288 transitions from defined states.

Both $F_j(p)$ are nonsquares. For $F_3$ use $p^2$ and $(p+1)^2$. For $F_5$, put $u=p^2+(p+1)/2$ and use $0<u^2-F_5(p)=(p-3)(p+1)/4<2u-1$. Thus the final flag must be yes. For type 3 sources of residues $(1,3,5,6)$ the output residues are $(3,6,3,1)$, giving charges at least $(9,7,9,5)$ in the type 5 table. For type 5 sources of residues $(1,2,3,4,5,6)$ the output residues are $(5,3,2,5,4,1)$, giving charges at least $(8,6,12,6,10,8)$ in the type 3 table. These are exactly one above the respective budgets.

### Accounting for removed primes

Sum outgoing charges over unmarked sources and incoming charges over $W$. These count the same terms, so
$$
|W|\le\sum_{p\text{ marked}}(1+b_p)\le 9\alpha+12\beta,
$$
where $\alpha,\beta$ count marked sources of type 3 and 5. Charge each marked source to just one offending occurrence. The slots outside $V$ and the excess slots cost at most $12(R+\Omega(U_o))$ combined.

A deleted type 3 vertex can receive factors from type 5 sources at cost at most 12 per slot, and a deleted type 5 vertex from type 3 sources at cost at most 9. The two reserved occurrences reduce the available target slots.

| Deleted triple | Cost for slots at its two sources | Cost at its target | Total including three vertices |
|---|---:|---:|---:|
| Two type 3 sources, type 5 target | $4\cdot12$ | $2\cdot9$ | 69 |
| Two type 5 sources, type 3 target | $8\cdot9$ | 0 | 75 |

Adding $3s$ to $|W|$ now proves (1). This includes possible overflows at deleted targets, because every excess slot was already charged separately.

## Numerical inputs, checks and remaining questions

The archived Special-prime-extended.zip file, expected/total_count.log, gives $k\ge11619041237745479999998800$ from the first case in the count calculation on pages 8–9 of Odd-perfect-prime-squares.pdf. Substitution gives at least 154920549836606399999984 triples. At most 360000000000 can contain any prime at or below that cutoff by disjointness. No estimate on the distribution of these small primes is needed.

I reran broaden.py and total_count.py against the archived finite sieve logs and obtained the saved outputs. I also reran verify_shared_targets.py. I did not repeat the long prime enumeration or independently certify the analytic sieve proof. The count-free inequality (1) requires neither. The weights were found by a linear programming experiment and then checked using only exact integers in verify_disjoint.py. This is a research argument for review, without formal verification or a priority claim.

For the original target $n/\operatorname{rad}(n)\le10^{16}D^3$, (2) controls the number of usable components, whereas the desired bound depends on the sum of their logarithms. A useful next step is to look for weights incorporating the size of the target prime. Replacing each weight by its product with $\log q$ does not follow from the residue certificate, since a small target can carry most of the charge. A second question is how to account for higher exponents without paying their full weight in $R$.

For an odd harmonic number $U\mid\tau(n)$, (1) applies with $\Omega(U_o)$ replaced by $\Omega(\tau(n)_{\rm odd})$. This substitution can be large. No reverse implication to Ore's conjecture or proof of nonexistence follows.
