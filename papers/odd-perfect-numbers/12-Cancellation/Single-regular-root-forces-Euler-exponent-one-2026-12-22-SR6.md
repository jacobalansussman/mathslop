# A singleton regular root forces Euler exponent one

22 December 2026 · SR6 · Research draft for independent review

## Result and status

Let

$$
N=q^\alpha\prod_{w\in T}m_w
$$

be a hypothetical odd perfect number in Euler form, with
$q\equiv\alpha\equiv1\pmod4$, and let the exact single-supplier forest and
residual cofactors be those used in SF5, TB4, and ER5.  If the root set is a
singleton regular prime $r$, then

$$
\boxed{\alpha=1.}
$$

Moreover, the Euler component is a direct child of the root, and there are
integers $X,Y>0$ and $b\ge0$ such that

$$
\boxed{\sigma(r^a)=qX^2,\qquad {q+1\over2}=r^bY^2.}\tag{1}
$$

Consequently $q\equiv1\pmod8$.  More sharply, $b=0$ implies
$q\equiv1\pmod{16}$; if $b>0$, then $r\equiv1\pmod4$.

This is an exponent-unbounded elimination of every singleton-regular-root
case with Euler exponent at least five.  It is not a proof that odd perfect
numbers do not exist.  The proof uses two published Diophantine results:

1. the square case of the Nagell--Ljunggren theorem as quoted in Bugeaud and
   Mihăilescu, *Math. Scand.* 101 (2007), Theorem NL;
2. Zhu--Le--Togbé, *Bull. Aust. Math. Soc.* 86 (2012), Lemma 2.7: the only
   solution of $U^k+1=2V^2$ with $U,V>1$ and $k>2$ is
   $(U,V,k)=(23,78,3)$.

No claim of novelty or Lean verification is made.

## 1. Exact singleton-root identities

Write the regular root component as $m_r=r^a$, where $a$ is positive and
even.  For each vertex $w$, let

$$
c_w={\sigma(m_w)\over\prod_{u\in\operatorname{Ch}(w)}m_u}
$$

be its residual cofactor.  The exact forest identities give

$$
\prod_w c_w=2r^a,
$$

and every odd prime occurring in a residual cofactor is the root prime $r$.

Since $r\nmid\sigma(r^a)$, the root residual is both an odd power of $r$
and coprime to $r$.  Hence

$$
\boxed{c_r=1.}\tag{2}
$$

The Euler residual is even and supported on $2,r$, so for some $b\ge0$,

$$
\boxed{c_q=2r^b.}\tag{3}
$$

Every other regular residual is a power of $r$.

## 2. The Euler component must be a direct child of the root

Suppose that $q^\alpha$ is not a child of $r^a$.  All children of the
regular root are then regular components and hence squares.  From (2),

$$
\sigma(r^a)=\prod_{u\in\operatorname{Ch}(r)}m_u
$$

is a square.  The square case of Theorem NL leaves only

$$
r=3,\qquad a=4,\qquad \sigma(3^4)=11^2,
$$

because $a+1$ is odd.  Thus the only child is $11^2$.

But

$$
\sigma(11^2)=133=7\cdot19.
$$

At most one of $7,19$ can be the Euler prime, and then it can be a full child
only when $\alpha=1$.  The other prime occurs to valuation one and cannot
supply a full regular component, whose exponent is even.  It therefore remains
in $c_{11}$, contradicting the fact that every odd residual prime is the
root $3$.  Hence

$$
\boxed{q^\alpha\in\operatorname{Ch}(r).}\tag{4}
$$

Equations (2)--(4) now give, for some integer $X>0$,

$$
\boxed{\sigma(r^a)=q^\alpha X^2.}\tag{5}
$$

Equation (3) gives, for some integer $Y>0$,

$$
\boxed{\frac{\sigma(q^\alpha)}{2r^b}=Y^2.}\tag{6}
$$

## 3. Euler exponent at least five is impossible

Assume $\alpha\ge5$, and put

$$
m={\alpha+1\over2}.
$$

Then $m>2$ is odd.  As in ER5,

$$
\frac{\sigma(q^\alpha)}2
=A B,
\qquad
A={q^m+1\over2},
\qquad
B={q^m-1\over q-1},
\tag{7}
$$

and $\gcd(A,B)=1$.  Equation (6) says

$$
AB=r^bY^2.\tag{8}
$$

Because $A,B$ are coprime, at most one contains $r$; the other must be a
square.  The factor $B$ cannot be a square.  Theorem NL lists only
$(q,m)=(3,5)$ and $(7,4)$; the first base is not an Euler prime and the
second length is not odd.  Therefore the entire odd squarefree part of $B$
must be $r$, while

$$
A=Z^2
$$

for some $Z>1$.  Equivalently,

$$
q^m+1=2Z^2.\tag{9}
$$

Zhu--Le--Togbé, Lemma 2.7, says that the only solution of (9) with base and
square root greater than one and exponent greater than two is

$$
(q,Z,m)=(23,78,3).
$$

But $23\equiv3\pmod4$, whereas an Euler prime is $1\pmod4$.  This is a
contradiction.  Thus $\alpha\ge5$ is impossible, and Euler's congruence
$\alpha\equiv1\pmod4$ forces

$$
\boxed{\alpha=1.}\tag{10}
$$

## 4. The surviving terminal system

Substituting (10) in (5)--(6) gives exactly (1):

$$
\sigma(r^a)=qX^2,
\qquad
{q+1\over2}=r^bY^2.
$$

All quantities on the right of the second equation are odd.  If $b=0$, then
$q+1=2Y^2$ and every odd square is $1\pmod8$, giving the sharper
$q\equiv1\pmod{16}$.  If $b>0$, then $q\equiv-1\pmod r$.
Reducing the first equation modulo $r$ gives

$$
1\equiv qX^2\equiv-X^2\pmod r.
$$

Thus $-1$ is a quadratic residue modulo $r$, so $r\equiv1\pmod4$.
Returning to $q+1=2r^bY^2$ now gives $q\equiv1\pmod8$ in this case too.

The singleton-regular-root branch is therefore reduced to the simultaneous
Diophantine system (1), with

$$
a\equiv0\pmod2,\quad q\equiv1\pmod8,\quad
b=0\ \text{or}\ r\equiv1\pmod4.
$$

The project strict one-third valuation theorem additionally gives $3b<a$
when $b>0$, because here $b=v_r(q+1)$.  That inequality is not needed for
the exponent-one theorem above.

## 5. What remains

The root alternatives are now:

1. no roots (the Hamiltonian pure-transfer branch);
2. one regular root, necessarily governed by (1) with Euler exponent one;
3. at least two roots, governed by the exact cut and parity-hub constraints.

The new terminal target in branch 2 is not merely the square-numerator
condition $\sigma(r^a)=qX^2$.  The same forest forces the linked companion
equation $(q+1)/2=r^bY^2$.  A proof that this simultaneous system is
incompatible with the remaining descendant/residual-capacity equations would
eliminate every singleton-root forest.

The ATG/common-span interpretation is now especially small: after parity
compression, the unique root branch has only two surviving exceptional labels,
$q$ in the root numerator and $r$ in the Euler half-sigma.  The published
Diophantine theorem removes every higher Euler layer, leaving only the first
Euler layer $\alpha=1$.  No rank or proof-compression claim is used to infer
the arithmetic contradiction.

## 6. Reproduction and verification boundary

Run

```sh
python3 -B verify_single_regular_root_20261222_SR6.py
```

with Python 3.9+ and SymPy.  The checker verifies the two published exceptional
solutions as exact identities, the coprime split in (7) over a finite range,
the congruence consequences of (1), and an exact finite search for the terminal
system for $3\le r<200$ and even $2\le a\le12$.  It finds no terminal
solution in that range.

The checker does **not** prove either published Diophantine classification, the
single-supplier forest identities, or the general nonexistence of odd perfect
numbers. No Lean verification is claimed here.

## Sources

- Y. Bugeaud and P. Mihăilescu, “On the Nagell--Ljunggren equation,”
  *Math. Scand.* 101 (2007), 177--183, Theorem NL.
- H. Zhu, M. Le, and A. Togbé, “On the exponential Diophantine equation
  $x^2+p^{2m}=2y^n$,” *Bull. Aust. Math. Soc.* 86 (2012), 303--314,
  Lemma 2.7, DOI 10.1017/S000497271200010X.
