# Elliptic curve discrete logarithms & congruent numbers

Living hub for our elliptic-curve discrete logarithm (ECDLP), structural barrier, and congruent-number formalizations, plus reproducible experiments testing connections to [recursive arithmetic tensor geometry](../recursive-atg/).

**Status** — Published preprints and machine-verified Lean 4 formalizations (December 2026), together with ongoing working experiments (`experiments/`).

## Published papers & verified formalizations

| # | Work | Preprint | Formalization / Registries | Source |
| --- | --- | --- | --- | --- |
| 1 | Tightening the $o(1)$ Overhead in $L[1/2, 2]$ Elliptic Curve Discrete Logarithms: Five Machine-Verified Improvements and a 256-Bit Structural Barrier | [hexagon:2612.03397v1](https://hexagonmath.org/abs/2612.03397) | Lean 4 (`ec-dlog-lhalf2-lean`) | — |
| 2 | Multidimensional Theta Identities, Blind Complex Hyperplane Recovery, and Structural Barriers for $L[1/2, 2]$ Elliptic Curve Discrete Logarithms | [hexagon:2612.05203v1](https://hexagonmath.org/abs/2612.05203) | [Prove2.me Mission (Proved)](https://prove2.me/missions/Multidimensional_Theta_Identities%2C_Blind_Complex_Hyperplane_Recovery%2C_and_the_Integer_Hyperbola_Polytope_Lower_Bound) · Palomar `pi51d2r5t107` *(awaiting alternate review)* | [ec-dlog-palomar](https://github.com/jacobalansussman/ec-dlog-palomar) |
| 3 | Congruent numbers in three residue classes under weak BSD in Lean 4 | [hexagon:2612.05207v1](https://hexagonmath.org/abs/2612.05207) | [Palomar `PALOMAR-2026-12-22-000001` v1 (0 warnings)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000001&version=1) · [Prove2.me DAG (12/12 Proved)](https://prove2.me/theorems/d8f70cfe-9298-5bfe-a57f-49f6c5c74e99) | [congruent-numbers-lean](https://github.com/jacobalansussman/congruent-numbers-lean) · [congruent-numbers-palomar](https://github.com/jacobalansussman/congruent-numbers-palomar) |

## Working notes & reproducible experiments

All scripts under [`experiments/`](experiments/) use Python 3.9+ standard library only. Reproduce everything from this directory with:

```bash
python3 experiments/run_all.py
```

### 1. Recursive / symmetric ATG offensive assaults on ECC (22 Dec 2026)

We tested whether the recursive/symmetric tensor-projection and weakening techniques developed in [`papers/recursive-atg/`](../recursive-atg/) (drafts 13, 16–17, 23, 26–27) can produce offensive speedups on ECC:

| Experiment | Target | Outcome | Script |
| --- | --- | --- | --- |
| Assault 1 | Koblitz & binary-curve Semaev $f_3, f_4$ over $\mathbb{F}_{2^n}$ ($n=5\dots 10$, normal & polynomial bases, minimal-expansion windows) | **Hard wall:** projected $m$-decomposability predicate $P(x_Q)$ saturates cut rank $\approx 2^{n/2}$ and Semaev $f_4$ $y$-cut rank saturates at 96–100% of active pairs; normal-basis Frobenius symmetry gives no rank collapse. | [`assault1_semaev_koblitz.py`](experiments/assault1_semaev_koblitz.py) |
| Assault 2 | Zhang's 4D blind-hyperplane recovery tensor (`ec-dlog-palomar` / Paper 2) | **Genuine provable improvement (Stage 2/3):** while the Boolean zero-union indicator $B_r$ has full quadratic cut rank $(r-1)^2$, exploiting the 1D line-intersection geometry and quartic power-sum moment $p_2(Z)$ cuts blind hyperplane discovery from $O(r^3)$ to **$O(r)$** probes per prime (19,821× measured speedup at $r=251$), halves the CRT bit-length from $O(\ell^4)$ to **$O(\ell^2)$** (35 vs 660 monomials), and replaces the $O(\ell)$ scan with an **$O(1)$ linear solve**. | [`assault2_zhang_4d.py`](experiments/assault2_zhang_4d.py) |
| Assault 3 | Weakening operators on low-Hamming-weight ECDLP, CM curves ($\mu_4, \mu_6$), & biased-nonce ECDSA / HNP | **Hard wall:** non-homomorphic weakening predicates ($\mathrm{lsb}(x), x<p/2, \mathrm{Leg}(x), \mathrm{lsb}(x^3), \mathrm{lsb}(x^2), y<p/2$) saturate at 75–100% of maximum cut rank (except the known 2-isogeny Legendre homomorphism on $y^2=x^3-x$), and single-sample HNP saturates at 53–88% of $2^{\text{bits}/2}$. | [`assault3_weakening_ecc.py`](experiments/assault3_weakening_ecc.py) |

### Theorem note (Assault 2): Optimal degree-4 blind recovery & $O(r)$ hyperplane discovery

Let $\ell \ge 5$ be an odd prime, let $M \in \mathbb{Z}^{4 \times 4}$ satisfy $M M^\top = \ell I_4$ with rows $m_0, \dots, m_3$ annihilating the secret 2D isotropic plane $K_x = \mathrm{span}\{u(x), v(x)\} \pmod \ell$ where $u(X_0) = e_1 + X_0 d_2$, and let the blind oracle report whether $z \in \bigcup_{i=0}^3 m_i^\perp \subset \mathbb{F}_r^4$ for primes $r \nmid 2\ell$.

1. **$O(r)$ 5-point pigeonhole hyperplane finder:** Scanning 3 generic affine lines in $\mathbb{F}_r^4$ ($3r$ probes) yields 4 zero-hits $(A_i, B_j, C_k)$ per line. Any line not contained in one of the 4 hyperplanes intersects their union in at most 4 points, so testing 3 interior affine combinations $\lambda \in \{2, 3, 4\}$ on each $(A_i, B_j)$ and $(A_i, C_k)$ pair ($2 \cdot 16 \cdot 3 = 96$ probes) gives 5 collinear hits iff both endpoints lie in the same hyperplane. The 1D nullspace of $\{A_i, B_{\pi(i)}, C_{\sigma(i)}\}$ recovers each normal $w_i \in \mathbb{P}^3(\mathbb{F}_r)$ in **$3r + O(1)$** probes instead of $r^3 + r^2 + r + 1$.
2. **Degree-4 quartic power-sum $p_2(Z)$ and $O(1)$ linear $D^3$ recovery:** Define the scaling- and permutation-invariant degree-4 polynomial (35 monomials)
   $$p_2(Z) := \sum_{i=0}^3 (m_i \cdot Z)^4 \equiv \sum_{i=0}^3 \left(\frac{\ell}{w_i \cdot w_i}\right)^2 (w_i \cdot Z)^4 \pmod r.$$
   Its integer coefficients satisfy $|c_\alpha| = O(\ell^2)$ (empirically $\le 4.96\,\ell^2$, versus $(1+4\ell)^4 \approx 256\,\ell^4$ for Paper 2's degree-8 `invPolyFMv`), halving the CRT modulus bit-length. Note that degree 4 is minimal among sign- and permutation-invariant moments of $M$, since degree 2 collapses identically to $\sum (m_i \cdot Z)^2 = \ell \|Z\|^2$.
3. **Unconditional uniqueness of $O(1)$ linear extraction (proof sketch):** Set $T_{a,b,c}(Z) := \frac{1}{24} \frac{\partial^3 p_2}{\partial Z_a \partial Z_b \partial Z_c}(Z) = \sum_{i=0}^3 (m_i \cdot Z)\, m_{i,a} m_{i,b} m_{i,c}$. Since $M u(x) \equiv 0 \pmod \ell$, we have $T_{a,b,c}(e_1) + x\, T_{a,b,c}(d_2) \equiv 0 \pmod \ell$. We claim $T_{a,b,c}(d_2) \not\equiv 0 \pmod \ell$ for some $(a,b,c)$, so $x \equiv -T_{a,b,c}(e_1)/T_{a,b,c}(d_2) \pmod \ell$ in $O(1)$ operations:
   - Because $M^\top M = \ell I_4 \equiv 0 \pmod \ell$, the rows $m_i \bmod \ell$ span the 2D isotropic subspace $K_x$ and satisfy $\sum_{i=0}^3 m_i^{\otimes 2} \equiv 0$ in $\mathrm{Sym}^2(K_x)$ (dim 3).
   - Any 3 distinct projective directions in $\mathbb{P}(K_x)$ have linearly independent squares, leaving only two configurations:
     - **(A) 4 distinct directions:** the $4 \times 4$ homogeneous Vandermonde matrix in $\mathrm{Sym}^3(K_x)$ is invertible, so $\sum_i (m_i \cdot d_2)\, m_i^{\otimes 3} = 0$ forces $M d_2 \equiv 0 \pmod \ell$, contradicting $d_2 \notin K_x$.
     - **(B) Two pairs of proportional rows** ($m_1 = c_1 m_0$, $m_3 = c_2 m_2$, $m_0 \not\parallel m_2$): $\sum m_i^{\otimes 2} = 0$ forces $1 + c_1^2 \equiv 1 + c_2^2 \equiv 0 \pmod \ell$, hence $1 + c_1^4 = 1 + c_2^4 = 2 \not\equiv 0 \pmod \ell$ (for odd $\ell$), so the $2 \times 2$ Vandermonde again forces $M d_2 \equiv 0 \pmod \ell$, contradiction.
   - Exhaustively checked with **0 failures across all 276 `(ell, x)` instances** for $5 \le \ell \le 43$.

*(Note: This improves Zhang's Stage 2/3 CRT & blind-probing overhead from $\tilde{O}(\log^4 \ell)$ to $\tilde{O}(\log^2 \ell)$ probes without altering the Stage 1 $L_\ell[1/2, 2]$ theta-summation wall.)*

## Future roadmap

1. **Lean 4 formalization of the Stage 2/3 upgrade:** Formalize the 5-point pigeonhole $O(r)$ hyperplane finder, the degree-4 $p_2(Z)$ CRT bound $O(\ell^2)$, the minimality of degree 4, and the $O(1)$ linear $D^3$ recovery theorem cleanly (as a standalone module or `v2` upgrade to Paper 2 / `ec-dlog-palomar`).
2. **CM 2D Blind Recovery (`E^2` collapse):** Combine Paper 2's unified CM $E^2$ collapse (`Secp256k1CMCollapse`, all 9 Heegner discriminants) with the quartic $p_2$ moment to bring the 2D blind-recovery polynomial down to **5 monomials** (2 lines in $\mathbb{F}_r^2$).
3. **Analytic 1D root-finding on `complexBlindProbe`:** Test whether using the actual complex values (rather than only zero/nonzero bits) of `complexBlindProbe` along a 1D slice finds the 4 zeros per CRT prime in $O(\log r)$ evaluations via Newton/Prony interpolation instead of $O(r)$ grid scans.
4. **Congruent-number formalization extensions (Paper 3):**
   - Complete the converse of `Algebraic.lean` and the torsion classification $E_n(\mathbb{Q})_{\mathrm{tors}} \cong \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ to obtain an exact equivalence `IsCongruentNumber n ↔ 0 < finrank ℤ E_n(ℚ)`.
   - Link `CongruentNumbers` directly to an unconditional external BSD proof module (e.g., `openai/math`) once available, and explore Tunnell's criterion for the remaining residue classes $n \equiv 1, 2, 3 \pmod 8$.
5. **Genus-2 RM executable prototype:** Wire an end-to-end numerical prototype and blind recovery for the genus-2 real-multiplication $L_\ell[1/2, 2]$ pipeline from Paper 2.
