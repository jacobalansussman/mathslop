# Recursive collision signatures for simultaneous prime capacity

[Cancellation index](README.md) · [Odd perfect numbers](../README.md)

23 December 2026 · FM34 · Research draft for independent review

**Status.** Sections 1--5 are elementary finite algebra. Section 6 applies them to a hypothetical odd perfect number and the canonical Fermat cut. Section 7 records the remaining arithmetic gap. The accompanying Python file performs exact finite checks; it is not formal verification or a search for an odd perfect number. No claim of priority or a solution of the odd-perfect-number problem is made.

## 1. Correction to FM33

FM33 proves that, for a coprime odd-perfect cut \(N=AC\) with
\(\sigma(A)\) odd,

\[
v_q(D(C))=v_q(\sigma(A))\qquad(q\mid C).
\]

Thus the denominator records the total exponent sent across the cut to each
target prime. It does **not** record how that total is split among source
blocks. The profiles

\[
(3,0,0)\qquad\hbox{and}\qquad(1,2,0)
\]

both give total exponent \(3\), hence the same \(q\)-coordinate in \(D(C)\),
but only the second profile has simultaneous use by two suppliers.

The statement in FM33 that the boundary valuation vector cannot miss two
blocks spending the same target capacity was therefore too strong. It cannot
miss total overspending, but it can miss supplier multiplicity. The purpose of
this note is to give the smallest natural recursive repair.

## 2. The collision polynomial

Fix a target prime \(q\), and let the source blocks be indexed by a finite set
\(I\). Put

\[
e_i=v_q(\sigma(B_i))\in\mathbb Z_{\ge0}.
\]

For \(U\subseteq I\), define

\[
\mathcal C_U(t)=\prod_{i\in U}(1+e_i t)
=\sum_{j\ge0}c_j(U)t^j. \tag{1}
\]

The coefficients are the elementary symmetric sums

\[
c_j(U)=\sum_{\substack{J\subseteq U\\|J|=j}}\prod_{i\in J}e_i.
\]

For disjoint \(U,V\),

\[
\boxed{\mathcal C_{U\cup V}(t)=\mathcal C_U(t)\mathcal C_V(t).} \tag{2}
\]

Consequently the order-\(h\) signature

\[
\mathcal C_U(t)\pmod {t^{h+1}}
\]

has an associative and commutative merge law: multiply and discard degrees
above \(h\). It is independent of the chosen binary merge tree.

At order two, write

\[
E_U=c_1(U)=\sum_{i\in U}e_i,\qquad
P_U=c_2(U)=\sum_{i<j}e_i e_j.
\]

The exact merge rule is

\[
\boxed{(E_U,P_U)\star(E_V,P_V)
=(E_U+E_V,\;P_U+P_V+E_UE_V).} \tag{3}
\]

The cross term \(E_UE_V\) is precisely the joint information omitted by
separate linear totals.

## 3. What the second coordinate detects

For nonnegative integer supplies,

\[
\boxed{P_U>0\iff\text{at least two blocks in \(U\) supply \(q\)}.} \tag{4}
\]

If \(E=E_U\) and \(P=P_U>0\), then

\[
\boxed{E-1\le P\le {E\choose2}.} \tag{5}
\]

The lower bound is sharp at the profile \((E-1,1)\). The upper bound follows
from the exact token identity

\[
{E\choose2}
=\sum_i {e_i\choose2}+\sum_{i<j}e_i e_j. \tag{6}
\]

Thus \(P\) counts unordered pairs of exponent tokens coming from different
suppliers. When \(E\ge2\),

\[
\rho=\frac{P}{\binom E2}\in[0,1]
\]

is the probability that two uniformly chosen distinct supplied copies came
from different blocks.

Suppose a target has capacity \(a=v_q(N)\), and two meta-blocks \(U,V\)
supply totals \(E_U,E_V\). On merging them, the new collision contributed
across that cut is

\[
\boxed{J_q(U,V)=E_UE_V.} \tag{7}
\]

It is positive exactly when both sides spend the target's capacity. If
\(E_U+E_V=a\) and both are positive, then

\[
a-1\le J_q(U,V)\le\left\lfloor\frac{a^2}{4}\right\rfloor. \tag{8}
\]

This detects simultaneous spending without a factor depending on the number
of suppliers.

## 4. Uniform representation cost

If the total supply is at most the capacity \(a\), every coefficient has the
token bound

\[
0\le c_j(U)\le {a\choose j}. \tag{9}
\]

For fixed order \(h\), the exact signature can therefore be stored using at
most

\[
\boxed{\sum_{j=1}^{h}
\left\lceil\log_2\left({a\choose j}+1\right)\right\rceil} \tag{10}
\]

bits per target. The number of stored coordinates is \(h\), independent of
the number and sizes of participating source primes. The bit length still
depends logarithmically on the target exponent capacity; no uniform bound on
that capacity is proved here.

For \(h=2\), this is the first fixed-dimensional recursive summary that both
retains the total \(E\) and detects whether multiple blocks contributed.

## 5. Higher-order blindness is exact

The coefficient \(c_h(U)\) is positive exactly when at least \(h\) suppliers
have positive exponent. Higher coefficients are genuinely new information.
For example, the two profiles

\[
(3,1,1,1)\qquad\hbox{and}\qquad(2,2,2)
\]

have the same

\[
c_1=6,\qquad c_2=12,
\]

but their third coefficients are \(10\) and \(8\), respectively. Thus an
order-two summary can detect sharedness but cannot reconstruct triple
interaction. The full polynomial (1) determines the multiset of positive
supplies by unique factorization over \(\mathbb Q[t]\); truncation is an
explicit, auditable loss of information.

This is the direct arithmetic analogue of moment blindness in the
representation-compression notes: a summary sufficient for the next binary
compatibility test need not suffice for a later ternary test.

## 6. Application to an odd-perfect cut

Partition the exact prime-power components of a hypothetical odd perfect
number into blocks. For a regular target \(q^a\), exact balance gives

\[
\sum_i v_q(\sigma(B_i))=a.
\]

For the canonical FM33 cut \(N=N_A N_C\), let

\[
E_A(q)=v_q(\sigma(N_A)),\qquad
E_C(q)=v_q(\sigma(N_C)).
\]

If \(q\mid N_A\), then

\[
E_A(q)+E_C(q)=a,\qquad
v_q(D(N_A))=E_C(q). \tag{11}
\]

Since every exponent \(a\) in \(N_A\) is even,

\[
\boxed{D(N_A)\text{ is a square}
\iff E_C(q)\text{ is even for every }q\mid N_A.} \tag{12}
\]

The second-order crossing collision is

\[
J_q=E_A(q)E_C(q).
\]

Because \(a\) is even,

\[
\boxed{J_q\text{ is odd}
\iff E_A(q)\text{ and }E_C(q)\text{ are odd}.} \tag{13}
\]

Combining (12) and (13) gives the exact reformulation

\[
\boxed{D(N_A)\text{ is a square}
\iff J_q\text{ is even for every internal target }q.} \tag{14}
\]

Therefore failure of the square-numerator condition is not merely an odd
first moment. It is an odd second-order collision between the two sides of
the canonical cut.

There is also an elementary restriction on an internal canonical edge. If a
canonical row with Fermat label \(f\) and source \(x_f\) targets another
canonical source \(x_g\), then \(f\ne g\) and

\[
\boxed{2fg\mid x_g-1,\qquad
x_f\text{ is a quadratic residue modulo }x_g.} \tag{15}
\]

Indeed \(x_g\mid\Phi_f(x_f)\) and FM32 excludes \(x_g=f\), so
\(\operatorname{ord}_{x_g}(x_f)=f\). Hence \(f\mid x_g-1\). The source
condition for \(x_g\) gives \(2g\mid x_g-1\), and the distinct Fermat primes
\(f,g\) are coprime. Since \(2f\mid x_g-1\), the order-\(f\) element \(x_f\)
is a square modulo \(x_g\). The concrete row

\[
\sigma(13^2)=3\cdot61,\qquad 30=2\cdot3\cdot5\mid60
\]

illustrates an internal edge from label \(3\) to a possible label-\(5\)
source.

## 7. What this advances and what remains open

The open cofactor question now has a precise representation answer.

* To preserve only total capacity use, retain \(E_q\); this is the exponent
  already present in the FM33 denominator.
* To detect whether two merged blocks both used the target, retain
  \((E_q,P_q)\) and use (3).
* To detect \(h\)-fold participation, retain the first \(h\) coefficients and
  merge by truncated polynomial multiplication.

This is uniform in the number of participating blocks and does not introduce
an uncontrolled product of their prime sizes. It does **not** yet give a
global incompatibility theorem, because the collision coordinates are
combinatorial integers rather than known divisors of a second arithmetic
quantity.

The next proof obligation is arithmetic:

> **Collision-parity problem.** Use the cyclotomic row equations and the
> order restriction (15) to prove that every internal crossing collision
> \(J_q\) is even, or show that an odd \(J_q\) forces a new prime/exponent
> cost that cannot be paid globally.

The first outcome would force the exact square-numerator condition (14).
The second could yield a direct contradiction without the square-numerator
conjecture. Merely knowing \(E_q\), \(P_q\), or the congruence
\(2fg\mid q-1\) separately is insufficient; the missing theorem must couple
collision parity to the arithmetic of the row.

### Reproduction

~~~sh
python3 -B verify_FM34_20261223.py
~~~

The archived log records the expected output.
