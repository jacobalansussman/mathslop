# Pell-chain rigidity of reciprocal label-three cancellation

**Date:** 2026-12-23  
**Run:** FM42  
**Status:** established arithmetic classification applied to the exact OPN valuation graph; finite checks are supplementary. General odd-perfect-number nonexistence remains open.

## 1. Result

Write

\[
\Phi_3(t)=t^2+t+1.
\]

Two distinct odd primes are called reciprocal when

\[
q\mid\Phi_3(p),\qquad p\mid\Phi_3(q).
\]

FM41 proved that both cross-valuations are exactly one. The present note adds a global height coordinate and completely classifies the possible reciprocal geometry.

Define

\[
A_0=1,\qquad A_1=3,\qquad
A_{n+1}=5A_n-A_{n-1}-1.
\]

The sequence begins

\[
1,3,13,61,291,1393,6673,31971,\ldots.
\]

### Theorem 1 (Mills' reciprocal-divisibility classification)

Positive integers \(x<y\) satisfy

\[
x\mid\Phi_3(y),\qquad y\mid\Phi_3(x)
\]

if and only if \((x,y)=(A_n,A_{n+1})\) for some \(n\ge0\).

This classification is not new. It is Theorem 3 of W. H. Mills, *A System of Quadratic Diophantine Equations*, Pacific Journal of Mathematics 3 (1953), 209--220: <https://msp.org/pjm/1953/3-1/pjm-v3-n1-p15-p.pdf>. The sequence is also OEIS A101368: <https://oeis.org/A101368>.

### Corollary 2 (uniform component bound)

The graph on odd primes that joins reciprocal pairs is a subgraph of the single increasing Pell-type chain \((A_n)\). Moreover

\[
A_n\equiv
\begin{cases}
0\pmod3,&n\equiv1\pmod3,\\
1\pmod3,&n\not\equiv1\pmod3.
\end{cases}
\]

Thus \(A_n\) is composite whenever \(n\equiv1\pmod3\) and \(n\ge4\). Every reciprocal-prime component therefore has at most two vertices, except for the unique initial three-vertex component

\[
\boxed{3\;--\;13\;--\;61.}
\]

In particular, reciprocal cycles and arbitrarily long reciprocal paths are impossible, uniformly in all prime sizes and independently of how many primes divide a hypothetical OPN.

## 2. Self-contained Vieta descent

Assume \(1\le x<y\) and the two reciprocal divisibilities. Put

\[
z=\frac{\Phi_3(x)}{y}.
\]

Then \(z\) is a positive integer. Since \(yz\equiv1\pmod x\) and \(\Phi_3(y)\equiv0\pmod x\), multiplying the latter congruence by \(z^2\) gives

\[
\Phi_3(z)\equiv0\pmod x.
\]

Thus \((z,x)\) is another reciprocal-divisibility pair. If \(x>1\), the size bound

\[
z=\frac{x^2+x+1}{y}<x+2
\]

together with the impossibility of \(z=x\) or \(x+1\) yields \(z<x\). Repeating descends to \((1,3)\). Reversing the descent gives

\[
A_{n-1}A_{n+1}=A_n^2+A_n+1.
\]

The Vieta invariant for the positive chain is

\[
A_{n-1}^2+A_n^2+A_{n-1}+A_n+1=5A_{n-1}A_n,
\]

so the two roots adjacent to \(A_n\) have sum \(5A_n-1\). Hence

\[
A_{n+1}=5A_n-A_{n-1}-1.
\]

This also proves strict increase after \(1,3\).

Modulo three the recurrence has the repeating state

\[
1,0,1,1,0,1,\ldots,
\]

which proves Corollary 2. The extra three-state index is precisely the information that a valuation-only summary forgets.

## 3. Exact OPN capacity consequence

Let \(N\) be a hypothetical odd perfect number. On primes satisfying \(p^2\parallel N\), exact perfection gives

\[
2=v_p(N)=\sum_{r^a\parallel N}v_p(\sigma(r^a)),
\qquad p\nmid\sigma(p^2).
\]

FM41 gives one incoming valuation unit along each reciprocal edge. Let \(C\) be a connected component of the reciprocal graph induced by exact-square primes.

* If \(|C|=1\), its vertex needs exactly two incoming nonreciprocal units, both from outside \(C\).
* If \(|C|=2\), each endpoint needs exactly one further unit. Self-supply is impossible and the reciprocal cross-valuations are already exactly one, so both units come from outside \(C\).
* If \(|C|=3\), then necessarily \(C=\{3,13,61\}\). Direct factorization gives

  \[
  \Phi_3(3)=13,
  \qquad
  \Phi_3(13)=3\cdot61,
  \qquad
  \Phi_3(61)=3\cdot13\cdot97.
  \]

  The nonreciprocal chord \(61\to3\) supplies the second unit at \(3\). The component still requires exactly one incoming unit from outside, at \(61\), and it forces the outside prime \(97\mid N\).

Therefore every exact-square reciprocal component has a uniformly bounded representation:

\[
\boxed{|C|\le3,\qquad \text{outside incoming demand}\ge1.}
\]

All nonexceptional components have exactly two outside incoming valuation units. There is no uncontrolled internal product of shared large primes in this reciprocal subsystem.

## 4. ATG / representation transfer

The valuation tensor alone records local capacity two and permits an apparent degree-two cycle. The missing observable is the Mills-chain coordinate \(n\bmod3\). Retaining that three-state height summary makes the exchange operator nilpotent after at most two prime-to-prime steps: every third chain position is visibly composite.

This gives a lossless recursive contraction:

* a singleton contracts to a two-port demand object;
* a reciprocal pair contracts to two one-unit incoming ports;
* the sole triple contracts to one incoming \(61\)-port and the forced outgoing factor \(97\).

The contraction has constant state and constant boundary size, independent of the component's prime magnitudes. This is a concrete instance of common-lift/compatible-representation methodology: the valuation summary and the order summary are separately incomplete, while their joint lift eliminates the false cycle geometry.

## 5. Interaction with newer inputs

Gemini's 2026-12-23 universal quadratic-residue supplier handoff was reviewed independently. Its Euler-prime supplier restrictions and the FM41/FM42 reciprocal classification act on different interfaces: the former restricts which regular primes may supply the Euler prime, while the latter bounds mutual supply among exponent-two regular components. They can now be joined through the at-most-two external ports of each nonexceptional reciprocal component. No contradiction from that coupling is claimed here.

The newer representation and common-lift notes were also checked. Their useful transfer is exactly the decision to retain the chain index modulo three alongside the valuation vector. No complexity-class assumption, field relaxation, or proof-compression inference is used.

## 6. Remaining global gap

This closes the reciprocal-cycle obstruction and replaces an arbitrarily large reciprocal block by a component of size at most three. It does **not** control the directed graph of one-way divisibilities or higher exponents. A general OPN could still connect the one or two exposed ports of each component using one-way suppliers, higher-exponent components, or the Euler component.

The next target is now finite-interface rather than unbounded-block cancellation:

> prove that the contracted one-way port graph cannot balance every component, or show that every directed cycle of contracted components incurs a strict height increase or a forced new prime.

## 7. Finite checks

`verify_FM42_20261223.py` checks 1,001 exact recurrence identities, the modulo-three separator, the Mills/Vieta classification for smaller entry at most 5,000, and primality of the first 60 chain terms. It finds the consecutive prime pairs

\[
(3,13),\quad(13,61),\quad
(22419767768701,107419560853453)
\]

among those terms. The large pair confirms that reciprocal prime edges do not stop after \(61\); the theorem is the uniform component-size bound, not finiteness of reciprocal pairs.

### Reproduction

```bash
python3 -m pip install 'sympy==1.14.0'
python3 verify_FM42_20261223.py
```

The checker is a finite experiment, not formal verification. No novelty claim is made.
