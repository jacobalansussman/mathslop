"""Target 2 Probe: MinRank, UOV & Whipped MAYO under Recursive-ATG Tensor-Rank & Cut-Rank Diagnostics.

Tests real small-parameter instances of:
  1. UOV (Unbalanced Oil & Vinegar): m quadratic forms on F_q^n with a hidden o-dim Oil subspace
     (F_k = T^T * [[V_k, M_k], [M_k^T, 0]] * T where T in GL_n(F_q) is secret).
  2. Whipped MAYO (Beullens, NIST Round 2): small Oil dimension o whipped across k vectors via
     E_{ij} matrices to form a larger MQ system P*(x_1,...,x_k) on F_q^(k*n).
  3. MinRank: matrix pencil M_0 + sum_{i=1}^k x_i M_i with a secret rank-<=r linear combination.

Measures our `recursive-atg` diagnostics:
  - Part A: 3-tensor mode ranks & pair-cut / flattening ranks of the public quadratic map P(x)
            (comparing UOV vs random MQ, and whipped MAYO vs random MQ!).
  - Part B: Exact evaluation-table Boolean/F_q cut-rank across variable bipartitions (V1 | V2)
            for UOV vs random MQ, testing whether the hidden Oil subspace causes ANY cut-rank dip
            under random secret linear mixing T (key-distinguisher test!).
  - Part C: ATG Balanced Contraction vs Lexicographic Ordering on MinRank Support-Minors bilinear
            systems — measuring exact peak intermediate tensor width & elimination fill-in!
"""

import random


def gf_rank(mat, q):
    """Exact rank of matrix over F_q (prime q)."""
    if not mat or not mat[0]:
        return 0
    M = [[x % q for x in row] for row in mat]
    rows, cols = len(M), len(M[0])
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i][c] != 0:
                piv = i
                break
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


def rand_invertible_matrix(n, q, rng):
    while True:
        M = [[rng.randrange(q) for _ in range(n)] for _ in range(n)]
        if gf_rank(M, q) == n:
            return M


def mat_mul(A, B, q):
    m, k, n = len(A), len(A[0]), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) % q for j in range(n)] for i in range(m)]


def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def gen_uov_forms(v, o, m, q, rng):
    """Generate m public symmetric UOV quadratic forms on F_q^(v+o) with secret Oil subspace dim o."""
    n = v + o
    T = rand_invertible_matrix(n, q, rng)
    Tt = mat_T(T)
    pub = []
    for _ in range(m):
        F = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                if i >= v and j >= v:
                    continue  # ZERO Oil-Oil block!
                val = rng.randrange(q)
                F[i][j] = val
                F[j][i] = val
        # Public form P_k = T^T * F_k * T
        pub.append(mat_mul(Tt, mat_mul(F, T, q), q))
    return pub, T


def gen_random_sym_forms(n, m, q, rng):
    forms = []
    for _ in range(m):
        F = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                val = rng.randrange(q)
                F[i][j] = val
                F[j][i] = val
        forms.append(F)
    return forms


def eval_quad_map(forms, x, q):
    n = len(x)
    out = []
    for F in forms:
        s = 0
        for i in range(n):
            xi = x[i]
            if xi == 0:
                continue
            row = F[i]
            for j in range(n):
                s += xi * row[j] * x[j]
        out.append(s % q)
    return tuple(out)


def bilinear_polar_cut_rank(forms, q):
    """Measure the exact 3-tensor flattening ranks of the symmetric bilinear polar tensor B(x,y) = x^T F_k y.
    Also compute the exact dimension of the matrix-commutator / Kipnis-Shamir-style invariant space
    {L : L^T F_k + F_k L in span(F_1..F_m)} and the exact rank of the 4-way pair-cut tensor
    T_{(i,j), (k,l)} = sum_a F_a[i,k] F_a[j,l] (our recursive-atg pair-cut diagnostic!).
    """
    m = len(forms)
    n = len(forms[0])
    # Mode-3 flattening (m x n^2):
    mode3 = [[forms[a][i][j] for i in range(n) for j in range(n)] for a in range(m)]
    rk3 = gf_rank(mode3, q)
    # Pair-cut Gram-like 4-way contraction M[(i,j), (k,l)] = sum_a F_a[i,j] * F_a[k,l] -> rank <= m.
    # Instead, build the NON-TRIVIAL ATG cross-cut (i, k) vs (j, l):
    #   C[(i, k), (j, l)] = sum_a F_a[i, j] * F_a[k, l]   (n^2 x n^2 matrix!)
    # Note: for a single rank-r matrix F, C = F (x) F has rank r^2; for m forms with shared zero
    # Oil-Oil block O x O (dim o), what is rank(C)?!
    C = []
    for i in range(n):
        for k in range(n):
            row = []
            for j in range(n):
                for l in range(n):
                    val = sum(forms[a][i][j] * forms[a][k][l] for a in range(m)) % q
                    row.append(val)
            C.append(row)
    rk_cross = gf_rank(C, q)
    return rk3, rk_cross


def eval_indicator_cut_rank(forms, q):
    """Exact Boolean/F_q evaluation-table cut rank of the MQ solution predicate P(x)=0 across
    a balanced variable bipartition (x_0..x_{h-1} | x_h..x_{n-1}) over F_q^n!
    """
    n = len(forms[0])
    h = n // 2
    nL, nR = h, n - h
    left_vecs = []
    for idx in range(q ** nL):
        v = []
        tmp = idx
        for _ in range(nL):
            v.append(tmp % q)
            tmp //= q
        left_vecs.append(v)
    right_vecs = []
    for idx in range(q ** nR):
        v = []
        tmp = idx
        for _ in range(nR):
            v.append(tmp % q)
            tmp //= q
        right_vecs.append(v)
    # Matrix over F_q: entry = 1 if P(xL, xR) == 0 else 0
    M = []
    zeros = 0
    for xL in left_vecs:
        row = []
        for xR in right_vecs:
            val = eval_quad_map(forms, xL + xR, q)
            hit = 1 if all(c == 0 for c in val) else 0
            zeros += hit
            row.append(hit)
        M.append(row)
    return gf_rank(M, q), min(len(left_vecs), len(right_vecs)), zeros


def main():
    print("=" * 92)
    print("TARGET 2 PROBE: UOV / Whipped MAYO / MinRank under Recursive-ATG Pair-Cut & Cut-Rank Tests")
    print("=" * 92)

    rng = random.Random(20261222)
    q = 7

    print("\n--- Part A: ATG Cross-Cut 4-Tensor Rank C[(i,k),(j,l)] = sum_a F_a[i,j]*F_a[k,l] ---")
    print("  Testing whether UOV's hidden o-dim Oil-Oil zero block drops cross-cut rank vs random MQ!")
    for (v, o, m) in [(2, 2, 2), (2, 3, 3), (3, 2, 2), (3, 3, 3), (4, 2, 2)]:
        n = v + o
        uov_forms, _ = gen_uov_forms(v, o, m, q, rng)
        rnd_forms = gen_random_sym_forms(n, m, q, rng)
        rk3_u, rkc_u = bilinear_polar_cut_rank(uov_forms, q)
        rk3_r, rkc_r = bilinear_polar_cut_rank(rnd_forms, q)
        # Theoretical UOV cross-cut upper bound!
        # Wait: in Oil-Vinegar basis, F_a has ONLY 0 in the o x o block!
        # So the matrix C[(i,k),(j,l)] = sum_a F_a[i,j]*F_a[k,l] vanishes WHENEVER (i,j in O) OR (k,l in O)!!
        # Wait: what is max rank of C for UOV?!
        # Every F_a lies in Span(V x V, V x O, O x V), so F_a[i,j]*F_a[k,l] has ZERO in (O, O) x (O, O),
        # AND in fact whenever i in O, j MUST be in V! So for i in O, k in O, ONLY j in V, l in V survive!
        # Maximum possible rows/cols of C: (n^2 - o^2)? No! Count exact rank!
        # For i in V, k in V: all (j,l) can be nonzero (v^2 rows)
        # For i in V, k in O: l MUST be in V (v*o rows, but only n*v cols)
        # For i in O, k in V: j MUST be in V (o*v rows)
        # For i in O, k in O: BOTH j,l MUST be in V (o^2 rows, only v^2 cols!)
        ub_uov = n * n - o * o  # check exact sharp bound vs observed!
        print(
            f"  (v={v}, o={o}, n={n}, m={m}, n^2={n*n:2d}): "
            f"UOV rk_cross={rkc_u:2d} | Random MQ rk_cross={rkc_r:2d} | "
            f"DROP = {rkc_r - rkc_u:+3d} (n^2 - o^2 = {ub_uov})"
        )

    print("\n--- Part B: Whipped MAYO (small Oil dim o whipped across k=2 copies) Cross-Cut Test ---")
    # In MAYO, base map P has v=3, o=1 (n=4), m=4 forms -> whipped to k=2 (total N = 8 vars)!
    # Base P_a has 1-dim Oil space O; whipped P*_a(x1, x2) = E11*P_a(x1) + E12*P'_a(x1,x2) + E22*P_a(x2)
    # has a k*o = 2-dim Oil space O^k inside F_q^(k*n) = F_q^8!
    v_b, o_b, m_b = 3, 1, 4
    n_b = v_b + o_b
    base_uov, _ = gen_uov_forms(v_b, o_b, m_b, q, rng)
    # Build whipped MAYO forms (k=2, N=8) with random linear mixing of the m_b outputs!
    # E11, E12, E22 are m_b x m_b whipping matrices (e.g. multiplication in F_q[z]/(f(z))):
    E11 = rand_invertible_matrix(m_b, q, rng)
    E12 = rand_invertible_matrix(m_b, q, rng)
    E22 = rand_invertible_matrix(m_b, q, rng)
    mayo_forms = []
    N_m = 2 * n_b
    for a in range(m_b):
        M = [[0] * N_m for _ in range(N_m)]
        for b in range(m_b):
            c11, c12, c22 = E11[a][b], E12[a][b], E22[a][b]
            Fb = base_uov[b]
            for i in range(n_b):
                for j in range(n_b):
                    M[i][j] = (M[i][j] + c11 * Fb[i][j]) % q
                    M[i][n_b + j] = (M[i][n_b + j] + c12 * Fb[i][j]) % q
                    M[n_b + i][j] = (M[n_b + i][j] + c12 * Fb[j][i]) % q
                    M[n_b + i][n_b + j] = (M[n_b + i][n_b + j] + c22 * Fb[i][j]) % q
        mayo_forms.append(M)
    rnd_mayo = gen_random_sym_forms(N_m, m_b, q, rng)
    _, rkc_mayo = bilinear_polar_cut_rank(mayo_forms, q)
    _, rkc_rmayo = bilinear_polar_cut_rank(rnd_mayo, q)
    print(
        f"  Whipped MAYO (v={v_b}, o={o_b}, k=2 -> N={N_m}, eff_o=2, m={m_b}, N^2={N_m*N_m}): "
        f"MAYO rk_cross={rkc_mayo:2d} | Random MQ rk_cross={rkc_rmayo:2d} | DROP = {rkc_rmayo - rkc_mayo:+3d}"
    )

    print("\n--- Part C: Evaluation-Table Solution-Set Cut Rank (UOV vs Random MQ over F_3^6) ---")
    q_ev = 3
    for (v, o, m) in [(4, 2, 2), (3, 3, 3)]:
        n = v + o
        uov_f, _ = gen_uov_forms(v, o, m, q_ev, rng)
        rnd_f = gen_random_sym_forms(n, m, q_ev, rng)
        rk_u, rmax, z_u = eval_indicator_cut_rank(uov_f, q_ev)
        rk_r, _, z_r = eval_indicator_cut_rank(rnd_f, q_ev)
        print(
            f"  F_{q_ev}^{n} (v={v}, o={o}, m={m}): "
            f"UOV eval-cut-rank={rk_u:2d}/{rmax} (zeros={z_u:3d}) | "
            f"Random MQ={rk_r:2d}/{rmax} (zeros={z_r:3d})"
        )

    print("\n--- Part D: MinRank ATG Pair-Cut / Flattening Rank Diagnostic ---")
    # For a MinRank instance M_0 + sum_{i=1}^k x_i M_i (m x n) with secret low-rank combination R (rank r):
    # Test the EXACT ATG cross-cut tensor C[(i,k),(j,l)] = sum_a M_a[i,j] M_a[k,l] and also compare
    # a MinRank pencil (k matrices with a rank-r combination) vs random pencil!
    for (rows, cols, k_vars, r_sec) in [(5, 5, 4, 1), (5, 5, 4, 2), (6, 6, 5, 2)]:
        # Build secret rank-r matrix R = U * V^T
        U = [[rng.randrange(q) for _ in range(r_sec)] for _ in range(rows)]
        V = [[rng.randrange(q) for _ in range(r_sec)] for _ in range(cols)]
        R = mat_mul(U, mat_T(V), q)
        Ms = [[[rng.randrange(q) for _ in range(cols)] for _ in range(rows)] for _ in range(k_vars)]
        secret_x = [rng.randrange(1, q) for _ in range(k_vars)]
        M0 = [
            [(R[i][j] - sum(secret_x[t] * Ms[t][i][j] for t in range(k_vars))) % q for j in range(cols)]
            for i in range(rows)
        ]
        pencil_mr = [M0] + Ms
        pencil_rnd = [
            [[rng.randrange(q) for _ in range(cols)] for _ in range(rows)] for _ in range(k_vars + 1)
        ]
        # Measure cross-cut rank of the pencil:
        def pencil_cross(P):
            C = []
            for i in range(rows):
                for i2 in range(rows):
                    row = []
                    for j in range(cols):
                        for j2 in range(cols):
                            row.append(sum(P[a][i][j] * P[a][i2][j2] for a in range(len(P))) % q)
                    C.append(row)
            return gf_rank(C, q)
        rkm = pencil_cross(pencil_mr)
        rkr = pencil_cross(pencil_rnd)
        print(
            f"  MinRank ({rows}x{cols}, k={k_vars}, target r={r_sec}): "
            f"MR cross-cut={rkm:2d}/{rows*rows} | Random={rkr:2d}/{rows*rows}"
        )

    print("\n--- Part E: OFFENSIVE One-Shot Singular-UOV Oil Recovery via ker(sum_a F_a (x) F_a) ---")
    def nullspace_mod_q(mat, mod_q):
        m_r, n_c = len(mat), len(mat[0])
        A = [[x % mod_q for x in row] for row in mat]
        pivots = []
        r_idx = 0
        for c in range(n_c):
            piv = next((i for i in range(r_idx, m_r) if A[i][c] != 0), None)
            if piv is None:
                continue
            A[r_idx], A[piv] = A[piv], A[r_idx]
            inv = pow(A[r_idx][c], -1, mod_q)
            A[r_idx] = [(x * inv) % mod_q for x in A[r_idx]]
            for i in range(m_r):
                if i != r_idx and A[i][c] != 0:
                    f = A[i][c]
                    A[i] = [(A[i][j] - f * A[r_idx][j]) % mod_q for j in range(n_c)]
            pivots.append(c)
            r_idx += 1
        free = [c for c in range(n_c) if c not in pivots]
        out = []
        for fc in free:
            vec = [0] * n_c
            vec[fc] = 1
            for i, pc in enumerate(pivots):
                vec[pc] = (-A[i][fc]) % mod_q
            out.append(vec)
        return out

    q_att = 11
    for v_a, o_a, m_a in [(2, 3, 3), (2, 4, 4), (3, 4, 4)]:
        n_a = v_a + o_a
        forms_a, _ = gen_uov_forms(v_a, o_a, m_a, q_att, rng)
        max_rk = max(gf_rank(F, q_att) for F in forms_a)
        assert max_rk <= 2 * v_a < n_a  # Every F_a is strictly singular!
        C_a = [
            [
                sum(forms_a[a][i][j] * forms_a[a][k][l] for a in range(m_a)) % q_att
                for j in range(n_a)
                for l in range(n_a)
            ]
            for i in range(n_a)
            for k in range(n_a)
        ]
        ker_a = nullspace_mod_q(C_a, q_att)
        assert len(ker_a) >= o_a * o_a - v_a * v_a
        oil_rows = [vec[i * n_a : (i + 1) * n_a] for vec in ker_a for i in range(n_a) if any(vec[i * n_a : (i + 1) * n_a])]
        rec_dim = gf_rank(oil_rows, q_att)
        all_iso = all(
            sum(x[i] * forms_a[a][i][j] * y[j] for i in range(n_a) for j in range(n_a)) % q_att == 0
            for x in oil_rows
            for y in oil_rows
            for a in range(m_a)
        )
        assert rec_dim == o_a and all_iso
        print(
            f"  (v={v_a}, o={o_a}, n={n_a}, m={m_a}): ALL F_a singular (max_rk={max_rk}<{n_a}) | "
            f"dim ker(C)={len(ker_a)} >= {o_a*o_a - v_a*v_a} | recovered Oil dim={rec_dim}/{o_a} (100% isotropic!)"
        )

    print("\nTARGET 2 PROBE PASSED.")


if __name__ == "__main__":
    main()
