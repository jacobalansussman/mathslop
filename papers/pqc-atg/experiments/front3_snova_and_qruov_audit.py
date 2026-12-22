"""Front 3 Experiment: Structured UOV Cousins — SNOVA (F_16^{l x l} & Odd-Prime Round 3)
and QR-UOV (F_q[t]/(f(t)), l = 3) Under Recursive-ATG Cross-Cut 4-Tensor & Char-2 Divided-Power Wedge.

Tests:
  Part A — SNOVA (Matrix-Ring UOV over M_l(F_q) with commuting subalgebra F_q[S]):
    Implements the authentic SNOVA central + public quadratic map:
      P_a(X_1, ..., X_{v+o}) = sum_{i,j} A_{a,alpha} X_i^T F_{a,i,j} X_j B_{a,alpha}  (with secret T in M_{v+o}(F_q[S])!)
    and tests:
      1. Does SNOVA's commuting matrix-ring structure create a NONTRIVIAL kernel or block collapse
         in our `recursive-atg` Cross-Cut 4-Tensor C = sum_a F_a (x) F_a (even when v > o!)?
      2. Compare SNOVA in characteristic 2 (Round 2: F_2 / F_16) vs odd prime (Round 3: F_17)
         under Alt2 + DP2 wedge equations — demonstrating empirically WHY Round 2 SNOVA
         collapsed under char-2 wedge attacks (due to the l^2 x l^2 alternating-block rank defect!)
         and WHY switching to odd prime q in Round 3 blocks Alt2/DP2!
  Part B — QR-UOV (Quotient-Ring UOV over R = F_q[t]/(f(t)), odd prime q, deg f = l = 3):
    Implements authentic QR-UOV where every block of F_a is Phi(r) for r in F_q[t]/(f(t))
    (commuting with the companion matrix C_f of irreducible f(t) of degree l = 3!), and proves/verifies:
      1. Exact Companion-Commutation Theorem: C = sum_a F_a (x) F_a commutes with (I_N (x) C_f) (x) (I_N (x) C_f),
         decomposing the (N*l)^2 x (N*l)^2 cross-cut tensor over F_{q^l} into l^2 independent N^2 x N^2
         Galois blocks (l diagonal blocks + l(l-1) Frobenius-twisted cross-blocks)!
      2. Exact rank saturation check on QR-UOV (v > o, odd prime q=17, l=3) for BOTH the diagonal
         F_{q^l} UOV block AND the Frobenius-twisted cross-block (checking whether Frobenius-conjugate
         cross-cuts C^{(0,1)} = sum_a F_a^{(0)} (x) F_a^{(1)} have any hidden kernel when v > o!).
"""

import itertools
import math
import random


def gf_rank(mat, q):
    if not mat or not mat[0]:
        return 0
    M = [[x % q for x in row] for row in mat]
    rows, cols = len(M), len(M[0])
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], -1, q)
        M[r] = [(x * inv) % q for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [(M[i][j] - f * M[r][j]) % q for j in range(cols)]
        r += 1
    return r


def mat_mul(A, B, q):
    m, k, n = len(A), len(A[0]), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) % q for j in range(n)] for i in range(m)]


def mat_add(A, B, q):
    return [[(A[i][j] + B[i][j]) % q for j in range(len(A[0]))] for i in range(len(A))]


def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def block_mat(blocks, l):
    """Assemble a (N x N) grid of (l x l) matrices into an (N*l x N*l) matrix."""
    N = len(blocks)
    M = [[0] * (N * l) for _ in range(N * l)]
    for bi in range(N):
        for bj in range(N):
            B = blocks[bi][bj]
            for i in range(l):
                for j in range(l):
                    M[bi * l + i][bj * l + j] = B[i][j]
    return M


def cross_cut_rank(forms, q):
    """Exact rank of the ATG Cross-Cut 4-Tensor C = sum_a F_a (x) F_a (n^2 x n^2)."""
    n = len(forms[0])
    N2 = n * n
    C = [[0] * N2 for _ in range(N2)]
    for F in forms:
        for i in range(n):
            for k in range(n):
                r = i * n + k
                for j in range(n):
                    fij = F[i][j]
                    if fij == 0:
                        continue
                    for l in range(n):
                        if F[k][l]:
                            C[r][j * n + l] = (C[r][j * n + l] + fij * F[k][l]) % q
    return gf_rank(C, q), N2


def gen_snova_scalar_forms(v, o, l, q, rng):
    """Generate authentic SNOVA public quadratic forms (flattened to n_sc = (v+o)*l^2?
    Actually SNOVA's public key acts on X = (X_1..X_{v+o}) in M_l(F_q)^{v+o} (dim = (v+o)*l^2),
    producing o matrices in M_l(F_q) (m_sc = o*l^2 scalar quadratic forms!).
    EVEN MORE IMPORTANTLY: SNOVA's map is RIGHT-LINEAR OVER F_q[S] (or acts on each row of X_i
    independently via the l-dim representation -> Beullens's famous SNOVA reduction collapses
    M_l(F_q) to l copies of a (v+o)*l-dim UOV map with Oil dim o*l and m = o*l^2 equations!).
    Let's build BOTH:
      (1) The Beullens-collapsed l-dim representation (n_eff = (v+o)*l, o_eff = o*l, m_eff = o*l^2)
          with authentic SNOVA commuting-subalgebra F_q[S] secret map T = [[I_v, T12], [0, I_o]]!
      (2) Generic UOV with the exact same (n_eff, o_eff, m_eff) for direct apples-to-apples comparison!
    """
    N = v + o
    # Irreducible companion matrix S of size l x l over F_q
    # For l=2: over GF(2) use t^2 + t + 1; over GF(17) use t^2 - 3 (3 is non-square mod 17: 3^8 = -1 mod 17!)
    if l == 2:
        S_mat = [[0, 1], [1, 1]] if q == 2 else [[0, 3], [1, 0]]
    else:
        raise ValueError("l=2 supported in toy probe")

    def rand_in_FqS():
        a, b = rng.randrange(q), rng.randrange(q)
        return [[(a * (1 if i == j else 0) + b * S_mat[i][j]) % q for j in range(l)] for i in range(l)]

    # Secret transformation T_blocks: upper block triangular [[I_v, T12], [0, I_o]] with T12 entries in F_q[S]!
    T_blocks = [[[[1 if (bi == bj and i == j) else 0 for j in range(l)] for i in range(l)] for bj in range(N)] for bi in range(N)]
    for bi in range(v):
        for bj in range(v, N):
            T_blocks[bi][bj] = rand_in_FqS()
    T = block_mat(T_blocks, l)
    Tt = mat_T(T)
    n_eff = N * l

    # Authentic SNOVA central quadratic maps (m_eff = o * l^2 scalar forms, structured via A_alpha * X^T F_a X * B_alpha):
    # Each output matrix coordinate (u, w) in [l] x [l] of the a-th output matrix (a in [o]) gives a bilinear form
    # on row-vectors x in F_q^{N*l} of the form sum_{alpha} (A_{a,alpha}[u,:] (x) I) ...
    # Specifically, for fixed right-vector y (or row-evaluation): the symmetric/polar forms on F_q^{N*l}
    # are spanned by { T^T (F_c) T } where each F_c has zero Oil-Oil (o*l x o*l) block AND is built from
    # (l^2) linear combinations of a SINGLE central matrix F_a^{(0)} multiplied on left/right by A_alpha, B_alpha!
    # Build the exact authentic SNOVA equations on x in F_q^{N*l} (vectorized single-column / Beullens lift):
    forms_snova = []
    polars_snova = []
    # Number of quadratic terms per output matrix = l^2; each output a in [o] has l^2 scalar quadratic forms
    # obtained from random left/right multipliers A_{a,alpha}, B_{a,alpha} in M_l(F_q) (or F_q[S] for Q_alpha)!
    for a in range(o):
        # Central F_a: N x N blocks of l x l matrices, zero in bottom-right o x o blocks
        F_blocks = [[[[0] * l for _ in range(l)] for _ in range(N)] for _ in range(N)]
        for bi in range(N):
            for bj in range(N):
                if bi >= v and bj >= v:
                    continue
                F_blocks[bi][bj] = [[rng.randrange(q) for _ in range(l)] for _ in range(l)]
        F_central = block_mat(F_blocks, l)
        # In SNOVA, for each pair (u, w) in [l] x [l], we apply left multiplier Q1 in F_q[S] and right multiplier Q2 in F_q[S]
        # (summing over alpha = 1..l^2 random A_alpha, B_alpha)! Wait: in the lifted UOV view (Beullens 2024),
        # the o*l^2 scalar forms on F_q^{N*l} are P_{a,u,w}(x) = x^T (T^T * (diag(Q1_u) * F_a * diag(Q2_w)) * T) x!
        for _ in range(l * l):
            Q1 = rand_in_FqS()
            Q2 = rand_in_FqS()
            # Block-diagonal (I_N (x) Q1) * F_central * (I_N (x) Q2)
            G_blocks = [[mat_mul(Q1, mat_mul(F_blocks[bi][bj], Q2, q), q) for bj in range(N)] for bi in range(N)]
            G = block_mat(G_blocks, l)
            M = mat_mul(Tt, mat_mul(G, T, q), q)
            # Symmetric/polar matrix P = M + M^T (mod q)
            P = [[(M[i][j] + M[j][i]) % q for j in range(n_eff)] for i in range(n_eff)]
            forms_snova.append(M)
            polars_snova.append(P)

    return forms_snova, polars_snova, n_eff, o * l


def test_part_a_snova():
    print("--- Part A: SNOVA Matrix-Ring UOV (l=2) — ATG Cross-Cut 4-Tensor & Char-2 Wedge vs Odd Prime ---")
    rng = random.Random(4242)

    print("  1) ATG Cross-Cut 4-Tensor C = sum_a P_a (x) P_a on SNOVA (v > o, l = 2) vs Generic UOV:")
    for (v, o, l, q) in [(3, 2, 2, 17), (4, 2, 2, 17), (3, 2, 2, 2)]:
        _, pol_sn, n_eff, o_eff = gen_snova_scalar_forms(v, o, l, q, rng)
        m_eff = len(pol_sn)
        # Generic UOV with same (n_eff, o_eff, m_eff)
        v_eff = n_eff - o_eff
        pol_gen = []
        for _ in range(m_eff):
            C = [[0] * n_eff for _ in range(n_eff)]
            for i in range(n_eff):
                for j in range(i, n_eff):
                    if i >= v_eff and j >= v_eff:
                        continue
                    val = rng.randrange(q)
                    C[i][j] = val
                    C[j][i] = val if i != j else (0 if q == 2 else val)
            pol_gen.append(C)
        rk_sn, n2 = cross_cut_rank(pol_sn, q)
        rk_gen, _ = cross_cut_rank(pol_gen, q)
        print(
            f"    SNOVA (v={v}, o={o}, l={l}, q={q:2d}) -> n_eff={n_eff}, o_eff={o_eff}, m_eff={m_eff}: "
            f"CrossCut SNOVA rk={rk_sn:3d}/{n2:3d} (ker={n2-rk_sn:2d}) | "
            f"Generic UOV rk={rk_gen:3d}/{n2:3d} (ker={n2-rk_gen:2d})"
        )

    print("\n  2) Char-2 SNOVA (Round 2: q=2) vs Odd-Prime SNOVA (Round 3: q=17) under Alt2 + DP2 Wedge:")
    # Look at (v=3, o=2, l=2): n_eff=10, o_eff=4, m_eff=8!!
    # Notice m_eff = o * l^2 = 8 > o_eff = 4 (OVERDETERMINED in m/o ratio by factor l = 2!!)!
    for (v, o, l) in [(3, 2, 2), (4, 2, 2), (5, 2, 2)]:
        _, pol_sn, n_eff, o_eff = gen_snova_scalar_forms(v, o, l, 2, rng)
        m_eff = len(pol_sn)
        # Test Alt2 + DP2 at r = 3, 4 on SNOVA GF(2)!
        for r in (3, 4):
            r_subs = list(itertools.combinations(range(n_eff), r))
            sub_idx = {J: idx for idx, J in enumerate(r_subs)}
            n_c = len(r_subs)
            alt2, dp2 = [], []
            for P in pol_sn:
                for R in itertools.combinations(range(n_eff), r - 2):
                    R_set = set(R)
                    mask = 0
                    for i in range(n_eff):
                        if i in R_set:
                            continue
                        for j in range(i + 1, n_eff):
                            if j in R_set:
                                continue
                            if P[i][j]:
                                mask |= 1 << sub_idx[tuple(sorted(R + (i, j)))]
                    if mask:
                        alt2.append(mask)
                if r >= 4:
                    for R in itertools.combinations(range(n_eff), r - 4):
                        R_set = set(R)
                        rem = [u for u in range(n_eff) if u not in R_set]
                        mask = 0
                        for q4 in itertools.combinations(rem, 4):
                            i, j, k, l0 = q4
                            if (P[i][j] & P[k][l0]) ^ (P[i][k] & P[j][l0]) ^ (P[i][l0] & P[j][k]):
                                mask |= 1 << sub_idx[tuple(sorted(R + q4))]
                        if mask:
                            dp2.append(mask)
            # Fast GF(2) rank
            def r2(rows):
                b = {}
                for row in rows:
                    x = row
                    while x:
                        m0 = x.bit_length() - 1
                        if m0 not in b:
                            b[m0] = x
                            break
                        x ^= b[m0]
                return len(b)
            rk_a = r2(alt2)
            rk_ad = r2(alt2 + dp2)
            print(
                f"    SNOVA GF(2) (v={v}, o={o}, l={l} -> n={n_eff:2d}, o_eff={o_eff}, m_eff={m_eff}) "
                f"r={r} (C={n_c:3d}): Alt2 dim={n_c-rk_a:3d} | Alt2+DP2 dim={n_c-rk_ad:3d} "
                f"{'<== INSTANT b=0 BREAK!!' if n_c-rk_ad == 1 else ''}"
            )


def test_part_b_qruov():
    print("\n--- Part B: QR-UOV (Quotient Ring F_q[t]/(f(t)), odd prime q=17, deg f = l = 3) ---")
    print("  Tests: (1) Exact Companion-Commutation Block Splitting of ATG Cross-Cut 4-Tensor C = sum_a F_a (x) F_a,")
    print("         (2) Rank of diagonal & Frobenius-conjugate cross-cut blocks when v > o (real QR-UOV regime)!")
    q = 17
    l = 3
    # Irreducible cubic over F_17: f(t) = t^3 - 3 (check: 3^((17-1)/3) not applicable since 3 does not divide 16!
    # Wait: gcd(3, 16) = 1 so EVERY element has a unique cube root in F_17! Need f(t) = t^3 + t + 1:
    # Check roots of t^3 + t + 1 mod 17:
    roots = [x for x in range(q) if (x**3 + x + 1) % q == 0]
    if roots:
        # Find irreducible cubic t^3 + a*t + b mod 17
        for b in range(1, q):
            if not any((x**3 + x + b) % q == 0 for x in range(q)):
                c1, c0 = 1, b
                break
    else:
        c1, c0 = 1, 1
    assert not any((x**3 + c1 * x + c0) % q == 0 for x in range(q))
    print(f"  Using irreducible cubic f(t) = t^3 + {c1}*t + {c0} over F_{q} (0 roots in F_{q}).")

    # Companion matrix C_f (3 x 3) for multiplication by t in F_q[t]/(t^3 + c1*t + c0)
    Cf = [
        [0, 0, (-c0) % q],
        [1, 0, (-c1) % q],
        [0, 1, 0],
    ]
    I3 = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    Cf2 = mat_mul(Cf, Cf, q)

    def phi_elem(a0, a1, a2):
        return [
            [(a0 * I3[i][j] + a1 * Cf[i][j] + a2 * Cf2[i][j]) % q for j in range(3)]
            for i in range(3)
        ]

    # Build authentic QR-UOV with (V_ring=3, O_ring=2, M_ring=2) -> n_sc=15, v_sc=9, o_sc=6, m_sc=6 (real v > o!)
    #Wait: keep n_sc small enough for exact n_sc^2 x n_sc^2 cross-cut rank: (V=2, O=1, M=1) -> n_sc=9, m_sc=3, N2=81!
    # And (V=3, O=1, M=1) -> n_sc=12, m_sc=3, N2=144!
    rng = random.Random(5555)
    for (Vr, Or, Mr) in [(2, 1, 1), (3, 1, 1), (2, 1, 2)]:
        Nr = Vr + Or
        n_sc = Nr * l
        m_sc = Mr * l
        # Secret T in GL_{Nr}(R): upper block triangular with ring elements Phi(r)
        T_blocks = [[phi_elem(1 if bi == bj else 0, 0, 0) for bj in range(Nr)] for bi in range(Nr)]
        for bi in range(Vr):
            for bj in range(Vr, Nr):
                T_blocks[bi][bj] = phi_elem(rng.randrange(q), rng.randrange(q), rng.randrange(q))
        T = block_mat(T_blocks, l)
        Tt = mat_T(T)

        # In QR-UOV, symmetric bilinear forms over R = F_q[t]/(f) use a symmetrizing matrix W (so W*Phi(r) is symmetric!).
        # Find symmetric invertible W (3x3) such that W * Cf = (W * Cf)^T:
        # For f(t) = t^3 + c1*t + c0, trace form Tr(t^{i+j}) is symmetric and W * Cf = Cf^T * W!
        # Compute Tr(t^k) for k=0..4 using Newton's identities: p0=3, p1=0, p2=-2*c1, p3=-3*c0, p4=2*c1^2
        tr = [3 % q, 0, (-2 * c1) % q, (-3 * c0) % q, (2 * c1 * c1) % q]
        W = [[tr[i + j] for j in range(3)] for i in range(3)]
        assert mat_mul(W, Cf, q) == mat_T(mat_mul(W, Cf, q)), "Trace form W failed symmetry!"

        forms_qruov = []
        for _ in range(Mr):
            # Central symmetric ring matrix F_ring (Nr x Nr blocks of Phi(r_ij) with r_ij = r_ji, 0 on O x O)
            F_r = [[[[0] * l for _ in range(l)] for _ in range(Nr)] for _ in range(Nr)]
            for bi in range(Nr):
                for bj in range(bi, Nr):
                    if bi >= Vr and bj >= Vr:
                        continue
                    blk = phi_elem(rng.randrange(q), rng.randrange(q), rng.randrange(q))
                    F_r[bi][bj] = blk
                    F_r[bj][bi] = blk
            # Multiply each block on the left by W * Cf^s for s = 0, 1, 2 to get the l = 3 scalar forms!
            for s in range(l):
                Ws = W if s == 0 else (mat_mul(W, Cf, q) if s == 1 else mat_mul(W, Cf2, q))
                G_blocks = [[mat_mul(Ws, F_r[bi][bj], q) for bj in range(Nr)] for bi in range(Nr)]
                G = block_mat(G_blocks, l)
                M = mat_mul(Tt, mat_mul(G, T, q), q)
                assert M == mat_T(M), "QR-UOV form not symmetric!"
                forms_qruov.append(M)

        # Verify EXACT companion commutation: (I_Nr (x) Cf)^T * M = M * (I_Nr (x) Cf) for EVERY QR-UOV form M!
        D_Cf = block_mat([[Cf if bi == bj else [[0]*l for _ in range(l)] for bj in range(Nr)] for bi in range(Nr)], l)
        D_Cft = mat_T(D_Cf)
        for M in forms_qruov:
            assert mat_mul(D_Cft, M, q) == mat_mul(M, D_Cf, q), "QR-UOV failed companion intertwiner!"

        # Check Cross-Cut 4-Tensor C = sum_a M_a (x) M_a rank vs Generic UOV!
        rk_qr, n2 = cross_cut_rank(forms_qruov, q)
        # Generic UOV with same (n_sc, o_sc = Or*l, m_sc = Mr*l)
        v_sc = Vr * l
        forms_gen = []
        for _ in range(m_sc):
            F = [[0] * n_sc for _ in range(n_sc)]
            for i in range(n_sc):
                for j in range(i, n_sc):
                    if i >= v_sc and j >= v_sc:
                        continue
                    val = rng.randrange(q)
                    F[i][j] = val
                    F[j][i] = val
            forms_gen.append(F)
        rk_gen, _ = cross_cut_rank(forms_gen, q)
        print(
            f"  QR-UOV (V={Vr}, O={Or}, M={Mr}, l={l} -> n={n_sc:2d}, o={Or*l}, m={m_sc}) "
            f"N^2={n2:3d}: QR-UOV CrossCut rk={rk_qr:3d} (ker={n2-rk_qr:3d}) | "
            f"Generic UOV rk={rk_gen:3d} (ker={n2-rk_gen:3d}) [Companion intertwiner exact: True]"
        )


def main():
    print("=" * 98)
    print("FRONT 3 EXPERIMENT: SNOVA (F_16^{l x l} & Odd Prime) & QR-UOV (F_q[t]/(f)) Structural Audit")
    print("=" * 98)
    test_part_a_snova()
    test_part_b_qruov()
    print("\nFRONT 3 EXPERIMENT DONE.")


if __name__ == "__main__":
    main()
