# Odd-collision acyclicity and a strengthened joint fan-in modulus

**FM35 · 23 December 2026 · Jacob A. Sussman’s odd-perfect-number project**  
AI-assisted proof draft for independent review · accompanying exact checker: `verify_FM35_20261223.py`

## Status and purpose

Assume hypothetically that

\[
N=\prod_{p\in S}p^{a_p},\qquad \sigma(N)=2N,
\]

and use the canonical Fermat family from FM29--FM34.  For every canonical
label (f), its regular source (x_f) and active target (z_f) satisfy

\[
\boxed{\sigma(x_f^{f-1})=\Phi_f(x_f)=f z_f^{e_f}},\qquad
x_f\equiv z_f\equiv1\pmod{2f},                         \tag{1}
\]

where (f) is a Fermat prime, (e_f\ge1), and

\[
\operatorname{ord}_{z_f}(x_f)=f.                       \tag{2}
\]

FM34 showed that the reduced numerator-half (D(N_A)) is a square exactly
when every internal target has even crossing collision.  This note studies
the directed edges responsible for an odd collision.  It proves two
unconditional consequences of the hypothetical OPN and canonical-row
hypotheses:

1. the directed graph of **odd-exponent internal canonical edges is acyclic**;
2. an odd-collision target obeys a joint congruence that retains all incoming
   Fermat labels and the full (2)-power belonging to the largest odd
   contributor.

These results do not prove that (D(N_A)) is square and do not prove that odd
perfect numbers do not exist.  They identify the exact remaining escape:
odd collision must travel along a finite directed forest and terminate at a
cross-cut row or at an even-exponent row.  No claim of priority or formal
verification is made.

## 1. A (2)-adic row lemma

Let (x) be odd, let (d\ge1), and put (f=2^d+1).  Then

\[
\boxed{1+x+\cdots+x^{f-1}\equiv1\pmod{2^d}.}            \tag{3}
\]

Indeed, with (T=1+x+\cdots+x^{2^d-1}), the (2)-adic LTE identity gives

\[
v_2(T)=v_2(x+1)+d-1\ge d.
\]

Since the left side of (3) is (1+xT), (3) follows.

Now suppose that (f) is a Fermat prime and (1) holds.  Because
(f\equiv1\pmod{f-1}), (3) gives

\[
z_f^{e_f}\equiv1\pmod{f-1}.                            \tag{4}
\]

If (e_f) is odd, odd-exponent LTE gives

\[
v_2(z_f^{e_f}-1)=v_2(z_f-1).
\]

Consequently

\[
\boxed{e_f\text{ odd}\quad\Longrightarrow\quad
       f(f-1)\mid z_f-1.}                               \tag{5}
\]

Here the factor (f) comes from (2), parity gives (2f\mid z_f-1), and

\[
\operatorname{lcm}(2f,f-1)=f(f-1).
\]

Thus an odd active valuation improves the usual height (z_f\ge2f+1) to

\[
\boxed{z_f\ge f(f-1)+1.}                                \tag{6}
\]

The exact rows

\[
\sigma(13^2)=3\cdot61,qquad \sigma(11^4)=5\cdot3221
\]

illustrate (5): (3\cdot2\mid60) and (5\cdot4\mid3220).

## 2. Joint fan-in modulus at an odd collision

Let an internal canonical target be (z=x_g), where (g) is its own
canonical Fermat label.  Define its complete canonical fan-in and its odd
part by

\[
I_g=\{f:z_f=x_g\},\qquad O_g=\{f\in I_g:e_f\text{ is odd}\}. \tag{7}
\]

The total canonical contribution is

\[
E_A(x_g)=\sum_{f\in I_g}e_f.
\]

If (E_A(x_g)) is odd, then (O_g) is nonempty and has odd cardinality.
Let (f_* = \max O_g).  Every (f\in I_g) divides (x_g-1) by (2), while
(5) gives (f_*-1\mid x_g-1).  Also (2g\mid x_g-1) because (x_g) is a
canonical source of label (g).  No incoming label equals (g), since a
prime never divides the divisor sum of its own power.  The odd primes in
(I_g\cup\{g\}) are therefore distinct, and (f_*-1) is a power of two.
Taking the least common multiple yields the strengthened joint modulus

\[
\boxed{
g(f_*-1)\prod_{f\in I_g}f\ \mid\ x_g-1.}                \tag{8}
\]

In particular,

\[
\boxed{x_g\ge g(f_*-1)\prod_{f\in I_g}f+1
       \ge g f_*(f_*-1)+1.}                             \tag{9}
\]

This is a genuinely joint constraint.  It is uniform in the number and
sizes of suppliers: adding a canonical supplier multiplies the retained
modulus by its label, and an odd contributor additionally restores the
whole (2)-power (f_*-1).  Separate linear summaries would retain neither
the product nor which incoming exponent is odd.

## 3. Odd internal edges form a DAG

Make a directed graph on canonical labels by drawing

\[
f\longrightarrow g
\]

when (z_f=x_g) and (e_f) is odd.  The target (x_g) occurs in (N) to
the exact exponent (g-1).  Valuation balance therefore gives

\[
e_f\le g-1.
\]

Since (e_f) is odd whereas (g-1) is even,

\[
\boxed{e_f\le g-2.}                                     \tag{10}
\]

On the other hand, (1) and positivity of the lower terms of the divisor sum
give

\[
f x_g^{e_f}=\Phi_f(x_f)>x_f^{f-1}.                      \tag{11}
\]

Suppose there were a directed cycle

\[
f_1\to f_2\to\cdots\to f_k\to f_1.
\]

Using (10) in (11) on every edge gives, with cyclic indices,

\[
f_i x_{f_{i+1}}^{f_{i+1}-2}>x_{f_i}^{f_i-1}.            \tag{12}
\]

Multiplying (12) over the cycle and reindexing the target product yields

\[
\left(\prod_i f_i\right)
\left(\prod_i x_{f_i}^{f_i-2}\right)
>
\prod_i x_{f_i}^{f_i-1}.
\]

After cancellation,

\[
\prod_i f_i>\prod_i x_{f_i}.                            \tag{13}
\]

But canonicality gives (x_{f_i}\equiv1\pmod{2f_i}), hence
(x_{f_i}\ge2f_i+1>f_i) for every (i).  This contradicts (13).
Therefore:

\[
\boxed{\text{The odd-exponent internal canonical graph is acyclic.}} \tag{14}
\]

Notice that this proof does not assume a `goodReg` condition, a slack bound,
or a numerical bound on any participating prime.  It also rules out a
self-loop directly.

## 4. Exact consequence for square-numerator failure

For an internal target (x_g), FM34 gives

\[
D(N_A)\text{ nonsquare at }x_g
\iff E_A(x_g)\text{ odd}
\iff |O_g|\text{ odd}.                                  \tag{15}
\]

Thus every nonsquare coordinate is a vertex of odd indegree in the DAG
(14), and it satisfies (8).  Starting at such a vertex and following odd
outgoing edges must terminate.  The terminal canonical row has either

1. an active target outside (N_A), so the odd path crosses the canonical
   cut; or
2. an even active exponent, so the order-two parity signal stops there.

This proves a finite **odd-collision escape theorem**: square-numerator
failure cannot be supported by a closed cancellation cycle.  It must expose
a terminal boundary or parity-loss event.

The statement is not yet a contradiction.  Arbitrarily many odd trees may
terminate at boundary targets, and an even terminal exponent is locally
possible.  The next global theorem must charge those terminals to exact
cofactor capacity without allowing different trees to reuse the same
remaining exponent.

## 5. Relation to recursive ATG and independent input

The order-two collision coordinate of FM34 detects the obstruction; (8)
restores the label product and its missing (2)-adic coordinate; (14)
proves that recursive recombination is nilpotent on odd internal edges.
This is the arithmetic analogue of an exchange operator whose nonzero
iterations must eventually hit a boundary.

The independent Gemini handoffs through Milestone 825 were read as optional
input.  Their Milestones 803 and 807 report, respectively, a `goodReg`
monotonicity/DAG statement and the divisor
(2g\prod_{f\in I_g}f\mid x_g-1).  Those modules are explicitly Tier B
static audits, not remotely compiled Lean after module 29.  The argument
above is independent: it removes the `goodReg` hypothesis for cycle
elimination and strengthens the fan-in modulus, under odd collision, from
(2g\prod f) to (g(f_*-1)\prod f).  The new factor is nontrivial whenever
(f_*>3).  None of the later claimed size walls is used here.

## 6. Verification boundary and next proof obligation

The accompanying Python checker verifies:

- (3) exhaustively for odd (x<500) and (1\le d\le12);
- the odd-exponent lifting implication in (5) over a finite exact range;
- the two exact canonical rows above;
- the least-common-multiple identity underlying (8) for every subset of the
  first five known Fermat primes and every allowed target label;
- 50,000 finite cycle assignments, confirming that the edge inequalities
  cannot all hold under (10) and (x_f>f).

These are exact finite checks of the algebra and examples, not formal
verification, a realizability search, or evidence that an OPN exists.

The central remaining obligation is now:

> Prove that the terminal boundary/even events forced by (14) have total
> capacity strictly smaller than the odd-collision forest feeding them, using
> (8) before the fan-in labels are forgotten.

That is the precise next recursive crossing problem.

## Reproduction

Run

```bash
python3 -B verify_FM35_20261223.py
```

with Python 3.10 or later and assertions enabled.
