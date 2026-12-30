# Square and sixth-power components of an odd perfect number

**Jacob Sussman** · 29 December 2026 · AI-assisted proof draft for review

**Theorem 1.** Suppose $N$ is odd and $\sigma(N)=2N$. Suppose every prime with even positive exponent in $N$ has exponent 2 or 6. Then **the least prime divisor exceeds 1,000**. The prime of odd exponent satisfies $P\equiv1\pmod{12}$ and its exponent satisfies $\alpha\equiv1\pmod{12}$. No bound on $\alpha$ is needed.

The least-prime assertion uses an exhaustive branching computation. The [complete verifier](source/Lengths37-source/verify.mjs) contains its own prime sieve and checks the extra factors and order witnesses. It uses exact integer arithmetic and no external packages. The proof uses neither a height conjecture nor a hypothesis about zeros. We also give count restrictions and a quantitative obstruction to the graph used in [Simultaneous approximation of the odd perfect number equations](Near.md).

## 1. Rules for the computation

Write $S_a(p)=1+p+\cdots+p^a$. Since $\sigma(N)$ has exactly one factor of 2, there is precisely one prime $P$ of odd exponent. Factoring the geometric sum at an odd exponent shows $P+1\mid S_\alpha(P)$, so $P\equiv1\bmod4$. There are $(\alpha+1)/2$ terms after factoring out $P+1$, each odd, so $\alpha\equiv1\bmod4$. Every odd prime power dividing the product of any selected complete divisor sums divides $N$.

The search requires a set of primes to be present. For each such prime $p$ it records a lower bound $k_p$ on incoming copies. This starts at zero on the required primes. There are three possible types.

* At an ordinary square or sixth power use $S_2(p)$ or $S_6(p)$ respectively. Reject the type if $k_p$ exceeds its exponent.
* At the unique Euler prime use only $(p+1)/2$ for the odd factors and $(p+1)/p$ as an abundancy lower bound. This choice is available only once and only at $p\equiv1\bmod4$. The value 1 in the code is a marker for this entire family of exponents.

For each assigned type add certified prime factors of that odd output with multiplicity to the lower bounds, requiring the corresponding primes. Unresolved cofactors can be dropped because this only weakens a lower bound. A forbidden prime, or demand above an assigned ordinary exponent, terminates the branch.

Both 3 and 7 are ineligible as Euler primes. Their capacities are zero when forbidden, at most six before assignment and the selected exponent afterwards. At a full capacity reject any prospective type whose indicated divisor sum is zero modulo that prime. For the Euler test use $p+1$, equivalent modulo an odd prime to $(p+1)/2$.

The product of the assigned ordinary abundancies and $(p+1)/p$ at all other required primes is a lower bound on $\sigma(N)/N$. Reject only when the bound exceeds 2. The program also uses a weaker version involving only assigned types. The ordering score chooses one prime to branch on, without discarding any of its remaining types. Encountering a state with no unassigned prime and no contradiction is an error that stops the verifier.

## 2. Direct verification of the larger primes

Trial division uses all primes through 999,983. A remaining integer greater than one and smaller than $999983^2$ is prime, since any composite in this range has a smaller prime factor. The few supplementary divisors are verified separately by trial division and exact divisibility. The code never treats an unresolved large cofactor as prime.

There are thirteen additional checks of $n=S_6(p)$, all in the phase where 3 and 7 have already been excluded. The program certifies $n$ prime with $n\equiv1\bmod21$. An ordinary square at $n$ would send a copy to 3, and a sixth power would send a copy to 7. Therefore $n$ must be the Euler prime. Its residue modulo 4, a previously used Euler slot or a smaller odd prime factor of $n+1$ can now terminate the branch. At $p=863$ the verifier proves $(n+1)/2$ is another prime congruent to 1 modulo 21, requiring a second Euler prime.

The primality check factors $n-1$ completely by trial division and finds a given $g$ with $g^{n-1}=1\bmod n$ and $g^{(n-1)/r}\ne1\bmod n$ for each prime $r\mid n-1$. Its order is $n-1$, so the unit group has at least $n-1$ elements. This proves primality. The same check is used for the extra half at 863.

## 3. Reproduction and coverage

Run `node verify.mjs` in the source directory with a modern JavaScript runtime. The table lists recursive calls, including calls rejected at entry. Depth counts assigned primes. The product tests use BigInt cross multiplication. The ordinary integer variables for enumerated small primes, loop arithmetic and ordering scores remain below the exact integer limit $2^{53}$. Larger primality checks and divisor sums use BigInt.

| Required | Forbidden | Calls | Maximum depth |
|---|---|---:|---:|
| 3 and 7 | none | 13,350 | 34 |
| 3 | 7 | 106 | 20 |
| 7 | 3 | 91 | 22 |
| 5 | 3 and 7 | 5 | 3 |
| Each of 164 possible least primes from 11 to 997 | All smaller primes | 458 | 6 |

Every case closed. The first three rows cover all possibilities containing 3 or 7. Having excluded both, the fourth covers 5. The last row branches separately for each remaining possible least prime through 1,000. In that phase any smaller required prime contradicts the chosen minimum.

For completeness, the search is exhaustive in the direction needed here. Given an actual solution under one of the starting conditions, at each branch its true type would be among the choices. The factor and abundance inequalities follow from actual divisibilities, even at the odd exponent. Induction would give a surviving path. The computation has finite depth and reports no such path, proving the least-prime assertion.

## 4. Congruences and counts

Call a square base A and a sixth-power base B. Let $a,b$ count these types. We have $p\equiv-1\bmod3$ at A and $q\not\equiv1\bmod7$ at B, since 3 and 7 are absent. Also $P\equiv1\bmod3$ since otherwise $3\mid P+1$. At either ordinary type the abundancy is 1 modulo 3. For A this uses $S_2(-1)=1$ and for B the residues $S_6(1)=7$ and $S_6(-1)=1$. Thus $\alpha+1\equiv2\bmod3$ by perfection. Together with the conditions modulo 4 this proves the congruences of Theorem 1.

An odd prime dividing an A output has order three for that base, so is 1 modulo 3. An odd prime dividing a B output is similarly 1 modulo 7. Thus each ordinary output goes only to the other ordinary type or to $P$. An ordinary A base outside $1\bmod7$ or a B base outside $1\bmod3$ must receive **every** copy from the Euler row.

**Proposition 2.** We have $3a\le8b+\alpha+2$. The number of B rows with no Euler output and with a prime child exceeding $q^{3/2}$ is at least

$$
 \max\left(0,\left\lceil\frac{6b-2a-6\alpha}{4}\right\rceil\right).
$$

Here a child of $q$ is a prime divisor of its actual row $S_6(q)$.

**Proof.** Every A row with at most two prime factors counted with multiplicity must send a copy to a larger prime, since $S_2(p)>p^2$. A target $t$ can take at most one smaller A supplier. Otherwise the two distinct residues of the quadratic give $p+p'+1=t$, contradicting $p,p'\equiv-1\bmod3$ and $t\equiv1\bmod3$. Thus there are at most $b+1$ such short rows. Summing over A gives $3a-2(b+1)\le6b+\alpha$.

At most $\alpha$ B rows hit the Euler prime. Every other B output consists of A primes, all $-1\bmod3$, so their number with multiplicity is positive and even. If $s$ of these rows have at most four copies then $2a\ge2s+6(b-\alpha-s)$. This proves the bound since $S_6(q)>q^6$ requires at least one child greater than $q^{3/2}$ in every such row. $\square$

## 5. The row accuracy required by the approximation graph

Consider the graph in [the approximation construction](Near.md), keeping its types and label restrictions. In particular each A has three distinct B children, each B has four A children except for one with two A children and E, and E of exponent 1 has two A children. Write $q$ for the least B label. The B labels are odd primes equal to 1 modulo 3. As there, put $R_v=2^{[v=E]}\prod_{v\to w}p_w$.

**Proposition 3.** For $q\ge100$ there is a vertex $v$ with

$$
               |\log(S_{a_v}(p_v)/R_v)|>1/q .
$$

This lower bound applies even when the global abundance error is smaller than every fixed inverse power of the largest prime.

**Proof.** Suppose all errors are at most $1/q$. At each A label $p$, the gap between distinct B primes is at least six. Thus

$$
 (p+1)^2>S_2(p)\ge q^2(q+6)e^{-1/q}
                    \ge q^3(1+4/q).
$$

Since $(1+3/(2q))^2\le1+4/q$, this implies $p>U=q^{3/2}(1+1/q)$. The label at E is at least $2U^2e^{-1/q}-1>U^2$. Therefore the row at the least B label has $R_v>U^4$ in either case. But

$$
 \log\frac{R_v}{S_6(q)}
 >4\log(1+1/q)+\log(1-1/q)
 \ge \frac4q-\frac2{q^2}-\frac1{q-1}>\frac1q .
$$

This contradicts the assumed row bound. $\square$

If all the assigned divisibilities held in an odd perfect number with these same exponents and graph, each row would be a multiple of its assigned product, including the factor 2 at E. Their products are equal by the indegrees and perfection. All row errors would be zero, which is impossible here. The fixed row tolerance of the approximation construction allows the lower bound $1/q$ to tend to zero.

## Scope

This rules out the specified graph and the indicated least primes. It permits other graphs and larger least primes for the same exponents. Neither the mixed case nor odd perfect numbers in general are excluded. The verifier is an exact computational check of the finite search. The arguments and program have not received external peer review or proof-assistant verification.
