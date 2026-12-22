# Survey of Post-Zhang Offensive & Mathematical Targets (Leveraging Our `mathslop` Toolkit)

**Context (22 Dec 2026):** Inside Zhang's $L_\ell[1/2, 2]$ theta-summation framework for ECDLP, we have now essentially closed the loop from both sides:
- **Positive (Stage 2/3):** Tight $\Theta(r)$ zero-bit blind recovery (matched by our $\Omega(r)$ adversary lower bound), $O(1)$-probe algebraic Prony separation (32/132 complex probes independent of $r$), quartic $p_2(Z)$ CRT halving ($|c_\alpha| \le 64\ell^2$), unconditional $O(1)$ linear $D^3$ & unified CM 2D recovery, and Genus-2 RM spurious-zero-tolerant blind recovery.
- **Negative (Stage 1):** Rank-$r$ $c=2$ rigidity ($2\sqrt{(2/r)(r/2)}=2$), exact `secp256k1` $1/3$ vs. $1/2$ covering bounds, and closure of the $c=\sqrt{2}$ 2D Eisenstein escape hatch via both hexagonal peeling ($1+6L^2$) and our exact 6-vertex Brion rational identity on the non-separable Eisenstein hexagon ($\mathcal{L}_{\mathrm{hex}}(r) \ge \frac{1}{16\pi^2}(\ln K)^2$).

To hunt for genuine new algorithmic breakthroughs—or high-leverage open theorems—we should step outside Zhang's theta framework and aim directly at problems where **our specific mathematical weapons in `mathslop`** have unfair leverage.

---

## 1. Inventory of Our Strongest Tools in `mathslop`

| Tool Family | Source in `mathslop` | What It Actually Gives Us |
| --- | --- | --- |
| **A. Recursive ATG & Cut-Rank / Vtree Width** | `papers/recursive-atg/` (#1–#27) | Exact cut-rank lower bounds, balanced contractions, Witt-vector witness-orbit compilers, weakening operators, vtree rotation barriers (`Factor Rank`). |
| **B. Fractional Covers & Entropy / Coupling** | `One-coupling` (#28–#29, Hexagon `2612.05979`, Prove2.me & Palomar) | One-coupling / submodular entropy inequalities, fractional Plünnecke inequalities, weighted Smith factors. |
| **C. Multipartite Schmidt-Rank Cone & Cubic Fourier Obstructions** | `Pair-cuts`, `Three-by-three`, `Overlap`, `Cubic` (#30–#33) | 6-party Schmidt-rank cone geometry, overlapping Euclidean price bounds, cubic Fourier obstructions on tensor placements. |
| **D. Multidimensional Theta, Prony, Fourier $L^1$ & Lattice Geometry** | `papers/ecc/` + `BlindRecoveryV2` (14 Lean files, 3,099 lines) | Exact Brion/geometric exponential-sum identities, Hankel/Vandermonde Prony recovery, arbitrary-weight lattice covering lower bounds, genus-2 Riemann theta sums. |
| **E. Industrial Lean 4 + Colab Fleet** | 8-core / 50 GB RAM Colab + `v4.37.1` + `leanchecker --fresh` | Rapid zero-cheat formalization & kernel replay of 1,000–3,000 line algebraic/analytic proofs. |

---

## 2. Ranked Post-Zhang Targets

### Tier 1 — Highest Leverage (Direct Match to Tools A + B + C + D)

#### Target 1: Higher-Dimensional Isogeny Crypto (SQIsign / Deuring / 2D & 4D Abelian-Surface Isogenies)
- **Why this is the #1 crypto target right now:**
  Since the 2022 Castryck–Decru / Maino–Martindale / Robert breakthrough broke SIDH using **higher-dimensional $(2,2)$-isogenies on products of elliptic curves $E \times E'$** (and Kani's lemma / Riemann theta models of genus-2 Jacobians!), the entire frontier of elliptic-curve cryptography has moved from 1D ECDLP to **isogeny-based post-quantum cryptography** (SQIsign, FESTA, QFESTA, PEGASIS, Poké, and CSIDH/SCALLOP).
- **Exact leverage of our tools:**
  - We ALREADY have verified genus-2 Riemann theta evaluation, 4-fold theta identities (`Genus2HCDLP`), and blind hyperplane/Prony machinery (`AnalyticProny`, `Genus2RMRecovery`).
  - **Offensive angle (side-channel / masked / partial-information isogeny attacks):** Many isogeny schemes (FESTA, Poké, masked SQIsign signing) expose *blind* or *permuted* theta-null points or partial $(2,2)$-isogeny images; our **blind Prony + permutation/scaling-invariant quartic moment ($p_2$) + $O(1)$ linear $D^3$ recovery** applies almost verbatim to recovering hidden isogeny kernels from blind theta coordinates!
  - **Mathematical / barrier angle:** Prove sharp **quaternion/Deuring lattice covering bounds** (generalizing our `CMStage1Barriers.lean` from rank-2 $\mathcal{O}_K$ to rank-4 maximal orders $\mathcal{O} \subset B_{p,\infty}$ for KLPT / SQIsign signing norms!) or exact **cut-rank / ATG circuit-width bounds** for $(2,2)$-isogeny chains.
- **Verdict:** **Best overall crypto pivot** — directly reuses our genus-2 theta + blind recovery + lattice geometry tools on an active NIST post-quantum frontier.

#### Target 2: Algebraic / Tensor-Rank Cryptanalysis of Structured LWE, NTRU, and MQ / MinRank
- **Why it fits:**
  Post-quantum lattice and multivariate schemes (NTRU, Kyber/ML-KEM with structured ring $\Z[X]/(X^n+1)$, MinRank, UOV/MAYO, HFE) reduce either to **low-rank tensor / bilinear-system solving** (MinRank, UOV) or **structured short-vector / Fourier-multiplier attacks** (NTRU / Ring-LWE).
- **Exact leverage of our tools:**
  - **Tools A + C (`recursive-atg` #30–#33: Schmidt-rank cone, pair-cuts, cubic Fourier obstructions, balanced contractions):** MinRank and UOV/MAYO algebraic attacks are literally questions about **tensor rank, slice rank, and Gröbner/Wiedemann contraction width**! Our ATG cut-rank / balanced-contraction compiler can either:
    1. Discover lower-width contraction orders for small-parameter MinRank / MAYO / Kipnis–Shamir systems (offensive!), OR
    2. Prove sharp **vtree / contraction-tree lower bounds** showing when algebraic tensor-contraction attacks on Ring-LWE / UOV hit exponential width (just as our Assault 1–3 did for Semaev $f_4$ and HNP).
  - **Tool D (`HexagonFourierLB` / `CMStage1Barriers`):** On cyclotomic Ring-LWE ($\Z[\zeta_{2^k}]$), dual attacks use discrete Fourier $L^1$ / short dual vectors; our exact Brion / Fourier-$L^1$ lower-bound technique generalizes to cyclotomic polytopes!
- **Verdict:** **Highest chance of a real algorithmic speedup on algebraic/MinRank systems**, and directly bridges `recursive-atg` into post-quantum cryptanalysis.

#### Target 3: Semaev Summation Polynomials $f_m$ Beyond Cut-Rank (True $L[1/3]$ ECDLP Frontier)
- **Honest assessment:**
  Breaking $L[1/2, 2]$ on ECDLP (or beating Pollard's rho at 256 bits) requires leaving theta sums entirely and achieving subexponential **index calculus via Semaev's summation polynomials** $f_m(x_1,\dots,x_m) = 0$ (or Weil descent / Diem's attacks on extension fields $\F_{q^n}$).
- **What our Assault 1 already proved:** Pure bit-level cut-rank / Boolean ATG on Semaev $f_3, f_4$ over $\F_{2^n}$ saturates at 96–100% of maximum rank (normal-basis Frobenius symmetry gives no collapse).
- **Where our *newer* tools might still bite:**
  - **Tool A (Witt-vector witness orbits, ATG #23/#26/#27):** Semaev $f_m$ is *completely symmetric* under $S_m$ (permuting the $m$ points $P_1,\dots,P_m$) AND under Galois/Frobenius $\mathrm{Gal}(\F_{q^n}/\F_q)$! Assault 1 tested unordered *bit* cuts, NOT **symmetrized $S_m$-orbit / elementary-symmetric-polynomial ($\sigma_1,\dots,\sigma_m$) contractions** via Witt-vector witness orbits!
  - Testing whether `recursive-atg`'s **transitive witness-group / balanced contraction** machinery lowers the algebraic degree or contraction width of symmetrized Semaev systems over $\F_{2^n}$ ($n = 11\dots 16$, $m = 3, 4$) is a clean 1-afternoon experiment with huge upside if anything drops—and a clean negative barrier theorem if it saturates.
- **Verdict:** High risk / very high reward; worth one focused experiment using `recursive-atg` witness-orbit symmetry before closing the door on Semaev.

---

### Tier 2 — Pure Math & Complexity Breakthroughs (Where Tools B + C Already Win)

#### Target 4: Resolving the 6-Party Schmidt-Rank Cone & Tensor-Rank Conjectures (ATG #30–#33 + Lean 4)
- **Why this is the highest probability of a genuine pure-math breakthrough:**
  `recursive-atg` Notes #30–#33 (`Pair-cuts`, `Three-by-three`, `Overlap`, `Cubic`) already pushed right up against an **unresolved 7-term rank inequality** in the 6-party Schmidt-rank cone (with Euclidean price coefficient `3.442269` and exact cubic Fourier obstruction).
- **Exact leverage of our tools:**
  Just like we turned `One-coupling` (Note #29) into a **clean, Hexagon + Palomar + Prove2.me verified proof of Madiman–Marcus–Tetali Conjecture 3.8**, pushing Note #31–#33 across the finish line (and formalizing the resulting inequality or barrier in Lean 4) plays 100% to our strongest edge: **submodular/entropy couplings + Fourier obstructions + Lean 4 kernel verification**.

#### Target 5: Additive Combinatorics / Entropy / Plünnecke–Ruzsa Extensions (Post-`One-coupling`)
- **Exact leverage of Tool B (`One-coupling`):**
  The `One-coupling` technique (single joint coupling + submodularity) cleanly proved MMT Conjecture 3.8 (`hexagon:2612.05979`). Natural immediate follow-ups with high publishability and clean Lean 4 formalizations:
  - **Entropy/Plünnecke inequalities for non-abelian or weighted fractional covers** (Madiman–Marcus–Tetali open questions on non-commutative / high-order fractional covers),
  - **Connecting fractional Plünnecke directly to Fourier $L^1$ / Littlewood-type lower bounds** (bridging `One-coupling` and `HexagonFourierLB`!).

#### Target 6: Factoring / Lattice-Based Index Calculus ($L[1/3]$) & Matrix Multiplication / Strassen Laser Method
- **Exact leverage of Tools A + B + C:**
  - **Strassen's laser method / tensor-rank exponents ($\omega$):** Directly governed by multipartite tensor-rank / Schmidt-rank cones and fractional covers! Even small verified improvements to slice-rank / subrank bounds for structured small tensors (or formalizing new barrier bounds for laser-method families in Lean 4) are immediately publishable.
  - **Factoring (NFS / Schnorr's lattice factoring):** Schnorr's 2021 lattice-factoring claim already has strong negative barriers; our arbitrary-weight covering-radius framework (`CMStage1Barriers`) can formalize sharp **SVP/CVP smooth-relation density barriers** cleanly, though it is defensive rather than offensive.

---

## 3. Recommended Next Move (Decision Matrix)

| Option | Type | Probability of Positive Result | Reuses `mathslop` Tools | Estimated Effort |
| --- | --- | --- | --- | --- |
| **1. Isogeny / Genus-2 Theta Blind Attacks & Quaternion Barriers** | Crypto (PQC) | **High** (blind theta/isogeny side-channels & quaternion bounds) | Genus-2 theta + Prony + `CMStage1Barriers` | 2–4 days |
| **2. MinRank / UOV / MAYO Tensor-Contraction Width (ATG)** | Crypto (PQC) | **Medium-High** (concrete contraction speedups or sharp barriers) | `recursive-atg` (#1–#33) | 2–3 days |
| **3. Symmetrized Semaev $f_m$ via Witt Witness Orbits** | ECDLP ($L[1/3]$) | **Low** (hard 20-yr open problem; quick 1-day test) | `recursive-atg` (#23–#27) + Assault 1 | 1 day probe |
| **4. 6-Party Schmidt-Rank Cone / Post-`One-coupling` Conjectures** | Pure Math / QIT | **Very High** (already at the 1-yard line in Notes #30–#33) | `One-coupling` + `Overlap`/`Cubic` + Lean 4 | 1–3 days |

**Sharpest two-track recommendation:**
- **If you want to stay in cryptography:** Pivot from Zhang's ECDLP to **Target 1 (Higher-Dimensional Isogeny Crypto / Blind Theta-Null Recovery & Quaternion Lattice Bounds)** or **Target 2 (MinRank/MAYO via ATG Balanced Contractions)**—after running a quick 1-day probe on **Target 3 (Symmetrized $S_m$ Semaev)** just to be 100% sure nothing breaks there.
- **If you want the highest-probability frontier math theorem:** Push **Target 4 (6-Party Schmidt-Rank Cone / `One-coupling` follow-ups)** with full Lean 4 verification.
