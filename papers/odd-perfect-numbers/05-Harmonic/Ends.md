# Odd perfect numbers with a bounded number of branching primes

**Jacob Sussman** · AI-assisted proof draft for review

For $p^a\parallel N$ call the row at $p$ **branching** if $\sigma(p^a)$ has at least two distinct prime factors. We count factors of the output itself. Write $S_a(x)=1+x+\cdots+x^a$ and $I_a(x)=S_a(x)/x^a$.

**Theorem 1.** Fix positive integers $A,b$. There are only finitely many odd perfect numbers in which at most $b$ ordinary primes either branch or have exponent exceeding $A$. The Euler prime and the exceptional ordinary primes may have arbitrary exponents.

**Theorem 2.** Assuming the ordinary integer $abc$ inequality, there are only finitely many odd perfect numbers in which at most $b$ ordinary primes branch. Here there is no exponent bound anywhere.

Theorem 1 uses no conjectural height inequality. Theorem 2 uses a weaker height input than the truncated Vojta hypothesis in [the denominator argument](Denominator.pdf). The conclusion concerns finiteness for fixed $b$. The estimates on denominators and on the weight remaining after arbitrary deletions in that earlier draft are separate.

We prove both assertions with two extensions.

* In either statement one may exempt from being counted as branching any row with $S_a(p)=c q$ for some prime $q$ and positive integer $c\le R$, where $R$ is fixed. In Theorem 1 such a row still counts if $a>A$.
* Replace odd perfection by the condition that $N$ is odd and the reduced denominator $D$ of $\sigma(N)/N$ is bounded. Apply the same assumptions to all primes of even exponent. Both the number and the exponents of the odd-exponent primes may initially be arbitrary. In an odd perfect number there is just one such prime, called the Euler prime, since $v_2(\sigma(N))=1$. The other prime divisors are called ordinary.

The proof first treats disjoint paths without any exponent bound. To apply that result we need to know when a row with bounded cofactor can meet a second such row at a large prime.

## 1. Finitely many paths

**Proposition 3.** Fix $k,R,D_0$. There are only finitely many odd $N$ with $D\le D_0$ such that the prime divisors of $N$ can be partitioned into at most $k$ finite lists with
$$
                 S_{a_p}(p)=c_p q,\qquad 1\le c_p\le R,
 \tag{1}
$$
whenever $q$ immediately follows $p$ in a list. Here $a_p=v_p(N)\ge2$ at every nonfinal position, and $c_p$ is integral. The last prime of a list has no restriction on its exponent or its output. Lists of one prime are allowed.

**Proof.** By splitting off the boundedly many primes at most $\max(3,R^2)$ into singleton lists and splitting at the resulting gaps, we may suppose every step has $q\ge p^{3/2}$. This increases the number of lists by a bounded amount. Since $1<I_a(p)\le p/(p-1)$, the sum of logarithms of the abundancies at primes greater than $X$ is $O_{k,R}(1/X)$ uniformly in $N$, by summing along the increasing lists. In particular $\sigma(N)/N$ is bounded. The denominator bound makes it one of finitely many rationals.

Assume a sequence of distinct such $N$ tends to infinity. Keep the ratio fixed at $\rho$ and the number of lists fixed. Order the lists and pass to a diagonal subsequence. At each fixed position a label is eventually absent, eventually constant or tends to infinity. At each constant label the exponent is eventually fixed or tends to infinity. Each list has an initial segment of constant labels, possibly infinite. All subsequent labels, when present, tend to infinity. An exponent tending to infinity at a constant label precludes a constant next label by (1).

The uniform tail bound shows that $\rho$ equals the product over all constant labels of their limiting abundancies. At a fixed prime $p$ this is $I_a(p)$ for fixed exponent or $p/(p-1)$ for divergent exponent. Each infinite initial segment contributes exactly an infinite product as in [Theorem 1 of the transcendence argument](Chains.md). The step exponents are fixed at each position and the $c_p$ follow from the equality of the two fixed labels in (1). If there is even one infinite segment, their combined contribution is transcendental, whereas every finite segment contributes a rational. This contradicts $\rho\in\mathbb Q$.

If there are only finitely many constant labels, suppose some exponent there diverges. Every fixed-exponent factor has nonnegative 2-adic valuation, and the sum of those valuations is at most $v_2(\rho)$ since all the actual denominators are odd. Each divergent exponent contributes the limiting rational $p/(p-1)$ of strictly negative 2-adic valuation. The resulting finite product cannot equal $\rho$. This uses the 2-adic valuation only on an equality of rational numbers, with no assertion of 2-adic convergence.

Finally, if all constant labels have fixed exponent, their abundancies already multiply to $\rho$. No extra prime can occur since it would increase that ratio strictly. This contradicts distinctness and proves Proposition 3.

## 2. The two facts about single outputs

Let $p,x,y$ be odd primes, $a,d\ge2$ even integers and $q$ a prime. Fix $R$ and let $c,e\in[1,R]$ be odd integers.

**Lemma 4.** The following configurations have only finitely many solutions if $a,d$ are bounded, and also for unrestricted $a,d$ if one assumes integer $abc$.

1. $S_a(p)=q^u$ with $u\ge2$.
2. $S_a(x)=c q$ and $S_d(y)=e q$, with $x\ne y$.

**Bounded exponents, part 1.** For fixed $a$ the polynomial $S_a$ has $a$ simple roots. The Schinzel–Tijdeman theorem bounds $u$. For fixed $u\ge2$ the smooth projective model of $Y^u=S_a(X)$ has genus
$$
             \frac{(u-1)(a-1)-\gcd(u,a)+1}{2}
$$
by Riemann–Hurwitz, using the $a$ simple zeros and the ramification at infinity. The curve is geometrically integral by Eisenstein at a simple zero. The genus is positive except at $a=u=2$, so Siegel's theorem gives finiteness. The exception is impossible since $p^2<S_2(p)<(p+1)^2$.

**Bounded exponents, part 2.** If $a=d=2$ then $x,y<q-1$ with $x+y+1<q$ for sufficiently large $q$, since both are $O_R(\sqrt q)$. But $q\mid(x-y)(x+y+1)$, impossible for distinct labels.

Suppose $a\ge4$ and $d=2$, allowing an interchange of the rows. Then
$$
                      (2y+1)^2=(4e/c)S_a(x)-3.
$$
The derivative of $S_a$ has only simple roots, with distinct critical values. Indeed its numerator over $(T-1)^2$ is $aT^{a+1}-(a+1)T^a+1$, whose only repeated root is 1 of multiplicity two. At a critical point $v$ the value of $S_a$ is $(a+1)/(a+1-av)$. Thus the right side has at least $a-2$ simple roots. When $a=4$ there is no critical point with rational critical value since such a point would be rational and $4T^3+3T^2+2T+1$ has no rational root. In all cases there are at least four simple roots. Siegel's theorem on the resulting positive-genus double cover gives finiteness.

Finally suppose both degrees are at least four. The simple critical points with distinct values imply that each $S_a$ is indecomposable. Indeed a nontrivial composition at a critical point of the outer map would give several critical points over one value or ramification index greater than two. Apply [Bilu–Tichy, Theorem 1.1](https://matwbn.icm.edu.pl/ksiazki/aa/aa95/aa9534.pdf) to $eS_a(x)=cS_d(y)$. A nonlinear common outer polynomial would make the degrees equal and the two polynomials equivalent by a linear change of input. Their finite sets of critical values would then coincide. The common unscaled set is nonempty and has no zero, forcing $e=c$ by positivity of the scales. Strict increase at positive arguments gives $x=y$.

If the common outer polynomial is linear, none of the five standard pairs is possible. Type I would give a monomial up to linear changes in degree at least four, type II requires a quadratic, and the Dickson polynomials of types III and IV have at most two finite critical values, by their parametrization at $T=u+v/u$ with the Dickson parameter $v$. Type V has a point of ramification index at least three. This proves the bounded case.

## 3. Removing the exponent bound under integer abc

Assume for every $\epsilon>0$ that coprime positive $u+v=w$ satisfy
$$
         w\ll_\epsilon \operatorname{rad}(uvw)^{1+\epsilon}.
$$
Here $\operatorname{rad}$ is the product of the distinct prime divisors. For a nonprimitive relation one can multiply the right side by the common gcd, using the radical of the original product as an upper bound.

For part 1 it remains to exclude a sequence with $a\to\infty$. Set $H=\log S_a(p)$ so $\log p=o(H)$. The relation $1+(p-1)q^u=p^{a+1}$ has log radical at most $2\log p+\log q\le H/2+o(H)$, but $\log(p^{a+1})\ge H$. This contradicts the stated hypothesis.

For part 2 pass to a sequence with $a\to\infty$, interchanging the inputs if necessary. Write $H=\log q\to\infty$, $X=\log x$, $Y=\log y$. We have
$$
               aX=H+O_R(1),\qquad dY=H+O_R(1),\qquad X=o(H).
$$
First let $d\ge4$. Use the nonzero difference
$$
     e(y-1)x^{a+1}-c(x-1)y^{d+1}=e(y-1)-c(x-1).
 \tag{2}
$$
A zero difference would imply $x^{a+1}=y^{d+1}$, impossible. The logarithm of the larger term on the left is $H+X+Y+O_R(1)$. The log gcd is at most $\max(X,Y)+O_R(1)$ by the right side. The log radical of the three terms in this relation, taking the right side as one term, is at most $2X+2Y+\max(X,Y)+O_R(1)$. Apply $abc$ with the appropriate sign. Since $Y\le H/4+O_R(1)$, this yields
$$
                    H\le 3Y+O(\epsilon H)+o(H),
$$
impossible for sufficiently small fixed $\epsilon$.

If $d=2$ use instead
$$
       4e x^{a+1}=c(x-1)(2y+1)^2+4e+3c(x-1).
 \tag{3}
$$
The gcd is bounded in terms of $R$ since $4e-3c$ is nonzero by oddness of $c$, and $\gcd(x^{a+1},4e+3c(x-1))$ is bounded uniformly. For the latter statement, if $x$ divides $4e-3c$ then $x$ itself is bounded and so is $4e+3c(x-1)$. The log radical of the three terms in (3) is at most $3X+Y+O_R(1)=H/2+o(H)$. The log of the left side is at least $H-O_R(1)$. This is again impossible and proves Lemma 4.

## 4. From rows to paths

Write $\sigma(N)/N=U/D$ in lowest terms, with $D\le D_0$ fixed as a bound. In proving Theorem 1 declare the at most $b$ exceptional rows of even exponent to be ends, and likewise in Theorem 2. Declare all odd-exponent rows to be ends. There are at most $\log_2 U$ of the latter since $N$ is odd and each such row contributes at least one factor 2 to $\sigma(N)$.

All remaining rows either have just one distinct prime factor in their output or already have the form $S_a(p)=c q$, $c\le R$. By Lemma 4(1) the rows with only one prime factor and output a proper power involve only boundedly many possible bases, independently of $N$. Declare them ends as well. For every other row choose one representation with $c\le R$. The cofactor $c$ is odd. Lemma 4(2) permits declaring a further bounded number of ends so that no two of the remaining rows use the same $q$. Declare the boundedly many small labels $p\le\max(3,R^2)$ ends as well.

Whenever such a $q$ is outside the prime support of $N$, it divides $U$. These targets are distinct, so declaring their input rows ends costs at most $\log_2 U$ more. Now draw the arrow $p\to q$ for each remaining row. The label increases at least as $p^{3/2}$, and indegree and outdegree are at most one. Thus the vertices partition into disjoint lists of the form (1) ending at the declared ends. Their number $k$ is $O(1+\log U)$.

To see that $k$ is actually bounded, each list beginning at $p$ contributes $O(1/p)$ to $\log(\sigma(N)/N)$ by geometric growth of the logarithms. The starting labels are distinct integers, so their reciprocal sum is $O(1+\log(1+k))$. It follows that
$$
             \log U\le \log D_0+O(1+\log(1+\log U)).
$$
Hence $U$ and $k$ are bounded. Proposition 3 now proves both theorems with their stated extensions.

## 5. Scope and references

The bound on the number of exceptional rows remains a genuine restriction. A graph with an unbounded number of rows splitting into substantial factors need not admit a cover by a bounded number of paths. Also, for odd harmonic numbers one only knows in general from harmonicity that $U\mid\tau(N)$ and $D\le U$. This need not give a fixed bound on $D$. Neither theorem establishes existence or nonexistence of an odd perfect number or the restricted Ore conjecture.

The proof uses [Transcendence of products along chains of geometric sums](Chains.md). For the classical fixed-polynomial inputs see [Schinzel–Tijdeman as stated in Theorem 30 of Filaseta's notes](https://people.math.sc.edu/filaseta/gradcourses/Math785/Math785Notes11.pdf), [Bilu and Tichy, *The Diophantine equation f(x) = g(y)*, Section 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa95/aa9534.pdf), and [the discussion of Siegel's theorem in Section 1.2 here](https://link.springer.com/article/10.1007/s00209-022-03030-7). The unscaled fixed-degree argument also appears in [Directed cycles among the ordinary primes](Cycles.pdf), pages 3–4. Integer $abc$ is used only in Section 3 and all consequences using that section are conditional on it. This is a research draft without formal verification, peer review or a priority claim.
