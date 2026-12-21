# Three-step returns inside the exponent-two part

Research draft · 21 December 2026 · For independent review

## 1. Result and status

Let (N) be a hypothetical odd perfect number and let (S_2) be the set of primes occurring in (N) to exponent exactly two. Put

\[
 F(x)=x^2+x+1.
\]

For (p,q\in S_2), orient the supply walk from a demanded prime to its supplier and set

\[
 Q_{pq}=\frac{v_p(F(q))}{2}.
\]

Because the total odd supply at (p) equals its exponent two, every entry is (0,1/2), or (1), and each row sum of (Q) is at most one. The following is unconditional from the odd-perfect hypothesis.

**Theorem.** For every (p\in S_2),

\[
 \boxed{(Q^3)_{pp}\le \frac78.} \tag{1}
\]

Thus a walk started at an exponent-two prime has probability at least (1/8) of either leaving the exponent-two part or failing to return at the third step. Consequently

\[
 \sum_{p\in S_2}2\log p\,(Q^3)_{pp}
 \le \frac78\log\prod_{p\in S_2}p^2. \tag{2}
\]

This is a restriction on paths that remain in (S_2). It does not bound all three-step returns, because a path may pass through a component of exponent at least four. It does not prove odd-perfect nonexistence. No novelty or formal-verification claim is made.

The argument builds on the strict-majority acyclicity reported in [Gemini's 19:55 UTC handoff](../11-Results/1955.md), but the proof below includes the only consequences needed. I have not compiled the reported Lean modules.

## 2. What equality would force

Assume for contradiction that ((Q^3)_{pp}=1). Since (Q) is substochastic and all summands are nonnegative, every possible path of three internal transitions from (p) must end at (p). In particular

1. the row at (p) has total mass one;
2. every first supplier (q) of (p) has internal row mass one;
3. every second supplier (r) reached from such a (q) satisfies (Q_{rp}=1).

Let (A) be the set of first suppliers and (B) the set of second suppliers. A row in the exponent-two part is either one edge of weight one or two edges of weight one half. Hence

\[
 |A|\le2,\qquad |B|\le4. \tag{3}
\]

For every (r\in B), the last condition gives (r^2\mid F(p)). The elements of (B) are distinct primes, so with (R=\prod_{r\in B}r),

\[
 R^2\mid F(p)<(p+1)^2,qquad R\le p,qquad r<p. \tag{4}
\]

Every first supplier (q) is also smaller than (p). If its row consists of a full edge to (r), then (q^2\mid F(r)), so (q<r<p). If its row splits between (r,s\in B) and (q\ge p), then (r,s<q) are the two distinct roots of (X^2+X+1) modulo (q). Thus (q\mid r+s+1). But

\[
 0<r+s+1\le rs\le R\le p\le q.
\]

Equality with (q) is impossible because (rs>r+s+1) for distinct odd primes. This proves (q<p).

## 3. The one-branch case

If (A=\{q\}), its edge has weight one. Hence (p^2\mid F(q)). But (q<p), so

\[
 p^2\le F(q)< (q+1)^2<p^2,
\]

a contradiction.

## 4. The two-branch case

Now let (A=\{q_1,q_2\}). Both edges have weight one half, so (p\mid F(q_1)) and (p\mid F(q_2)). The two distinct residues are the roots of (X^2+X+1) modulo (p). Since (q_1,q_2<p),

\[
 q_1+q_2+1=p. \tag{5}

\]

The cases (p=7,11) are immediate, and for (p\ge13),

\[
 q_1q_2\ge3(p-4)>2p. \tag{6}

\]

On the other hand, the two copies demanded at each (q_i) are supplied entirely by the primes in (B). Therefore

\[
 q_1^2q_2^2\mid\prod_{r\in B}F(r)
 <\prod_{r\in B}(r+1)^2.
\]

Taking square roots and using (3)–(4),

\[
 q_1q_2
 <R\prod_{r\in B}\left(1+\frac1r\right)
 \le R\left(\frac43\right)\left(\frac65\right)
       \left(\frac87\right)\left(\frac{12}{11}\right)
 <2R\le2p. \tag{7}

\]

This contradicts (6). Hence ((Q^3)_{pp}<1). Since its value is an integer multiple of (1/8), (1) follows.

## 5. The remaining sharp configuration

The proof separates a natural unresolved triangle. Distinct odd primes (p,q,r) would form a **two-full cyclotomic triangle** if

\[
 p\mid F(q),\qquad q^2\mid F(r),\qquad r^2\mid F(p). \tag{8}

\]

This is exactly one half edge followed by two full edges in the exponent-two supply walk. The preceding argument needs two first branches to exclude certainty and does not exclude one triangle of type (8).

**Two-full cyclotomic triangle conjecture.** No distinct odd primes satisfy (8).

This conjecture is independently meaningful. If it holds, then every two-step return probability following either branch from a split row is at most (3/4); a full first row has return probability at most (1/2). The same discrete argument would improve (1) to

\[
 (Q^3)_{pp}\le\frac34. \tag{9}

\]

The conjecture is stronger than what is proved here and weaker than excluding all strict-majority cycles in arbitrary exponents. A finite search in the checker finds no example with all three primes at most (200{,}000). This is evidence only.

## 6. Why graph theory alone cannot prove the theorem

There is an abstract four-state stochastic matrix with rows

\[
 0\to1,qquad 1\to\tfrac12(2+3),qquad2\to0,qquad3\to0.

\]

Its weight-one edges form an acyclic graph, yet the three-step return probability from 0 is one. The arithmetic proof rules out precisely this branching pattern by using the factor product in (7). Thus strict-majority acyclicity by itself is insufficient.

## 7. Reproduction and open gap

Run [verify_square_part_three_step_20261221.py](verify_square_part_three_step_20261221.py) with standard Python 3.10+ and assertions enabled. The checker verifies the rational inequalities, the abstract warning, all relevant local patterns over primes up to (200{,}000), and the absence of a two-full triangle in that range. These finite checks are not used to prove (1).

The remaining global problem is to charge paths that leave (S_2) through higher-exponent components and later return. The new theorem supplies a fixed loss before such a return can remain entirely in the square part. Turning that loss into absorption after deleting a component still requires a uniform bound on excursions through the higher-exponent part.
