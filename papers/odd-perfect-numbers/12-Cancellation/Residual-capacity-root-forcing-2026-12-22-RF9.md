# Residual-capacity root forcing closes the composite (3)-power branch (RF9)

Date: 2026-12-22  

Status: elementary deductions checked locally; depends on the previously established SR6, CK7, and EQ8 inputs

## 1. Purpose

EQ8 reduced the (P=3) composite-exponent branch of the singleton-regular-root system to the single case

$$
a+1=9,
$$

but did not eliminate that last case.  This note retains one more joint constraint: the exact exponent capacity of the child prime (3), followed by the divisor sum of the forced component (3^2).  That closes the case.

The same argument yields an infinite-family obstruction for (P\equiv5\pmod8).

## 2. Residual-capacity lemma

Let (N) be a hypothetical odd perfect number in the singleton-regular-root forest of SR6, with unique regular root (r).  Recall:

1. (c_r=1), so
   $$
   \sigma(r^a)=\prod_{u\in\operatorname{Ch}(r)}u^{a_u};
   $$
2. every odd prime occurring in any residual cofactor (c_w) is (r);
3. every non-Euler component has even exponent.

Suppose a regular child (P) of (r) has exact exponent (a_P=2e).  Factor

$$
\sigma(P^{2e})=\prod_\ell \ell^{d_\ell}.
$$

If (d_\ell) is odd and (ell\ne q), then (ell) is regular, hence its full component exponent (a_\ell) is even.  In the decomposition

$$
\sigma(P^{2e})=c_P\prod_{u\in\operatorname{Ch}(P)}u^{a_u},
$$

subtracting either zero or the even integer (a_\ell) from the odd integer (d_\ell) leaves a positive odd residual exponent.  Therefore (ell\mid c_P).  By singleton-root support, (ell=r).

### Lemma RF9.1 (odd-valuation child-root forcing)

For every prime (ell\ne q) occurring to odd valuation in $\sigma(P^{2e})$,

$$
\boxed{\ell=r.}
$$

This is the exact joint-capacity statement that separate square-class summaries miss: once the (P^{2e}) component has been forced, any odd valuation in its divisor sum cannot be absorbed by an even-exponent regular component and must be charged to the unique residual root.

## 3. Elimination of the last (P=3) case

Assume (a+1=9).  CK7 gives the coprime normalized layers

$$
F_1=\frac{r^2+r+1}{3},
\qquad
F_2=\frac{r^6+r^3+1}{3},
\qquad
F_1F_2=qZ^2.
$$

EQ8 proves (F_2) is not a square for (r>1).  Since (F_1,F_2) are coprime and only one may carry the squarefree kernel (q),

$$
F_1=A^2,
\qquad
F_2=qB^2.
\tag{3.1}
$$

The first equation forces (r\equiv1\pmod8): for odd residues (r\equiv1,3,5,7\pmod8), the values of $(r^2+r+1)/3$ are respectively (1,7,5,3\pmod8), and only (1) is a square.  CK7 already gives (3\mid r-1).  Hence

$$
r\equiv1\pmod{24}.
\tag{3.2}
$$

Because (c_r=1), the valuation

$$
v_3(\sigma(r^8))=v_3(9)=2
$$

forces the exact child component (3^2\parallel N).  Now

$$
\sigma(3^2)=13.
$$

Equation (3.1) and (r\equiv1\pmod8) give (F_2\equiv1\pmod8).  Since (B) is odd,

$$
q\equiv1\pmod8,
$$

so (q\ne13).  Thus 13 is regular and occurs to odd valuation one in $\sigma(3^2)$.  Lemma RF9.1 forces

$$
r=13,
$$

contradicting (3.2).

### Theorem RF9.2

The singleton-regular-root composite-exponent branch has no solution with

$$
a+1=3^{2e}
$$

for any (e\ge1).

Proof: EQ8 excludes (e\ge2); the argument above excludes (e=1).

## 4. Infinite-family extension: (P\equiv5\pmod8), (e) odd

Return to CK7's general composite branch

$$
a+1=P^{2e},\qquad P\mid r-1,
$$

with pairwise-coprime layers

$$
F_j=\frac{\Phi_{P^j}(r)}P,qquad
\prod_{j=1}^{2e}F_j=qZ^2.
\tag{4.1}
$$

Assume (P\equiv5\pmod8).  Since (P^{j-1}) is odd,

$$
r^{P^{j-1}}\equiv r\pmod8.
$$

A direct residue calculation gives, for every (j),

$$
F_j\equiv
\begin{cases}
1\pmod8,&r\equiv1,5\pmod8,\\
5\pmod8,&r\equiv3,7\pmod8.
\end{cases}
\tag{4.2}
$$

All but one layer in (4.1) are squares.  Since (2e\ge2), at least one layer is a square.  Equation (4.2) therefore rules out (r\equiv3,7\pmod8), giving

$$
r\equiv1\pmod4.
\tag{4.3}
$$

The equality (c_r=1) and LTE force the exact child component

$$
P^{2e}\parallel N.
$$

If (e) is odd, then (P\equiv1\pmod4) gives

$$
\sigma(P^{2e})\equiv2e+1\equiv3\pmod4.
$$

Consequently some prime (ell\equiv3\pmod4) occurs to odd valuation in $\sigma(P^{2e})$.  It cannot be the Euler prime (q\equiv1\pmod4).  Lemma RF9.1 forces (ell=r), contradicting (4.3).

### Theorem RF9.3

In the singleton-regular-root composite branch,

$$
\boxed{P\equiv5\pmod8\ \text{and}\ e\ \text{odd}}
$$

is impossible for (a+1=P^{2e}).

This removes infinitely many exponent families, including (a+1=P^2) for every prime (P\equiv5\pmod8) (for example (P=5,13,29,37,53,61,\ldots)).

## 5. Verification status

The argument uses the residual identities of SR6, the decomposition of CK7 and the nonsquare result in EQ8.

### Checked locally

- the complete mod-8 table (4.2) for primes (P\equiv5\pmod8) and all odd residue classes of (r);
- the (P=3) residues (F_1,F_2\pmod8);
- the mod-4 factor-parity implication for $\sigma(P^{2e})$;
- exact examples and symbolic identities through `verify_residual_root_forcing_20261222_RF9.py`.

### Imported mathematical inputs

- SR6: singleton-root residual support, (c_r=1), and Euler exponent one;
- CK7: (a+1=P^{2e}), normalized pairwise-coprime layers, and the one-exceptional-layer product;
- EQ8: $(t^6+t^3+1)/3$ is nonsquare for $t>1$.

EQ8 uses externally reported elliptic curve data. These inputs have no formal verification here.

## 6. Remaining cases

RF9 does not eliminate:

1. the prime-((a+1)) branch;
2. (P\equiv1,3,7\pmod8);
3. (P\equiv5\pmod8) with (e) even;
4. the zero-root and multi-root global branches.

The next natural target is to replace the mod-4 parity step by a stronger square-class or norm obstruction for $\sigma(P^{2e})$ when (e) is even.  That is exactly where joint residue classes, rather than a single parity summary, are needed.

No general nonexistence theorem for odd perfect numbers is claimed.
