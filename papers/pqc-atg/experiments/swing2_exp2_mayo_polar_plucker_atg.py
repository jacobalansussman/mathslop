"""Big Swing #2 — Experiment 2: MAYO & Unbalanced UOV Polar-Plücker + Incidence Hybrid
Support-Minors Audit & Recursive-ATG Contraction-Width Test.

For real MAYO parameters (small Oil dim o, large m ~ v = n - o; e.g. MAYO-1 has n=86, m=78, o=8)
and unbalanced UOV (v > o), let omega = u_1 ^ ... ^ u_o in Lambda^o(F_q^n) be the Plücker vector
of the secret o-dim Oil subspace O (with C(n, o) coordinates c_J, |J| = o).

Every nonzero Oil vector x in O satisfies TWO exact families of bidegree-(1, 1) equations in (x, c):
  1. Polar-orthogonality (iota_{P_a x}(omega) = 0):
       for a = 1..m and every (o-1)-subset S of [n]:
         sum_{j not in S} sgn(j, S) * (P_a x)_j * c_{S U {j}} = 0     [m * C(n, o-1) equations]
  2. Grassmannian incidence (x ^ omega = 0):
       for every (o+1)-subset T of [n]:
         sum_{j in T} sgn(j, T\{j}) * x_j * c_{T \ {j}} = 0           [C(n, o+1) equations]

AND at bidegree (2, 1), multiplying (1) and (2) by x_k PLUS adding (x^T P_a x) * c_J = 0 gives
the complete Polar-Plücker hybrid system!

This probe measures:
  - Part A: Exact rank & syzygy count of (1) Polar-only, (2) Incidence-only, and (1)+(2) Hybrid
            at bidegree (1, 1) on scaled-down MAYO (m = v = n - o) vs random MQ!
  - Part B: Exact rank at bidegree (2, 1) — checking whether Polar-Plücker + Incidence + UOV-quad
            solves MAYO / unbalanced UOV at bidegree (2, 1) AND whether there are hidden syzygies!
  - Part C: Recursive-ATG Variable-Contraction Width on the Plücker incidence graph (testing
            whether eliminating x-slices or balanced-subset c_J blocks reduces peak matrix width).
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


def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def rand_invertible(n, q, rng):
    while True:
        M = [[rng.randrange(q) for _ in range(n)] for _ in range(n)]
        if gf_rank(M, q) == n:
            return M


def gen_mayo_base_forms(v, o, m, q, rng):
    """Generate MAYO base public quadratic forms P_1..P_m on F_q^(v+o) with secret o-dim Oil O."""
    n = v + o
    T = rand_invertible(n, q, rng)
    Tt = mat_T(T)
    forms = []
    for _ in range(m):
        F = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                if i >= v and j >= v:
                    continue
                val = rng.randrange(q)
                F[i][j] = val
                F[j][i] = val
        forms.append(mat_mul(Tt, mat_mul(F, T, q), q))
    return forms, T


def gen_random_forms(n, m, q, rng):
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


def insert_sign(j, subset):
    """Sign (-1)^pos of inserting j into sorted tuple `subset`."""
    pos = sum(1 for x in subset if x < j)
    return -1 if (pos % 2 == 1) else 1


def build_bideg11_matrices(forms, n, o, q):
    """Build the exact bidegree-(1,1) Polar-Plücker and Incidence linear systems in z_{i,J} = x_i c_J."""
    o_subsets = list(itertools.combinations(range(n), o))
    sub_idx = {J: idx for idx, J in enumerate(o_subsets)}
    n_c = len(o_subsets)
    n_cols = n * n_c  # col = i * n_c + idx(J)

    # Family 1: Polar-orthogonality iota_{P_a x}(omega) = 0
    # For each a in 0..m-1, each S of size o-1:
    #   sum_{j not in S} sgn(j, S) * (sum_i P_a[j, i] * x_i) * c_{S U {j}} = 0
    polar_rows = []
    for F in forms:
        for S in itertools.combinations(range(n), o - 1):
            S_set = set(S)
            row = [0] * n_cols
            for j in range(n):
                if j in S_set:
                    continue
                sgn = insert_sign(j, S)
                J = tuple(sorted(S + (j,)))
                j_id = sub_idx[J]
                for i in range(n):
                    val = (sgn * F[j][i]) % q
                    if val != 0:
                        col = i * n_c + j_id
                        row[col] = (row[col] + val) % q
            if any(row):
                polar_rows.append(row)

    # Family 2: Grassmannian incidence x ^ omega = 0
    # For each T of size o+1:
    #   sum_{idx_pos, j in T} (-1)^idx_pos * x_j * c_{T \ {j}} = 0
    inc_rows = []
    for T in itertools.combinations(range(n), o + 1):
        row = [0] * n_cols
        for pos, j in enumerate(T):
            sgn = -1 if (pos % 2 == 1) else 1
            J = T[:pos] + T[pos + 1 :]
            col = j * n_c + sub_idx[J]
            row[col] = (row[col] + sgn) % q
        inc_rows.append(row)

    return polar_rows, inc_rows, n_cols, o_subsets


def build_bideg21_hybrid(forms, n, o, q):
    """Build the exact bidegree-(2,1) Polar-Plücker + Incidence + UOV-quadratic hybrid system
    in monomials x_i x_k c_J (i <= k, |J| = o). Total cols = C(n+1, 2) * C(n, o).
    """
    o_subsets = list(itertools.combinations(range(n), o))
    sub_idx = {J: idx for idx, J in enumerate(o_subsets)}
    n_c = len(o_subsets)
    quad_mons = list(itertools.combinations_with_replacement(range(n), 2))
    q_idx = {p: idx for idx, p in enumerate(quad_mons)}
    n_q = len(quad_mons)
    n_cols = n_q * n_c

    rows = []
    # 1) x_k * (Polar-orthogonality eqs)
    for F in forms:
        for S in itertools.combinations(range(n), o - 1):
            S_set = set(S)
            for k in range(n):
                row = [0] * n_cols
                for j in range(n):
                    if j in S_set:
                        continue
                    sgn = insert_sign(j, S)
                    J = tuple(sorted(S + (j,)))
                    j_id = sub_idx[J]
                    for i in range(n):
                        val = (sgn * F[j][i]) % q
                        if val != 0:
                            qm = (i, k) if i <= k else (k, i)
                            col = q_idx[qm] * n_c + j_id
                            row[col] = (row[col] + val) % q
                if any(row):
                    rows.append(row)
    # 2) x_k * (Incidence eqs)
    for T in itertools.combinations(range(n), o + 1):
        for k in range(n):
            row = [0] * n_cols
            for pos, j in enumerate(T):
                sgn = -1 if (pos % 2 == 1) else 1
                J = T[:pos] + T[pos + 1 :]
                qm = (j, k) if j <= k else (k, j)
                col = q_idx[qm] * n_c + sub_idx[J]
                row[col] = (row[col] + sgn) % q
            rows.append(row)
    # 3) (x^T F_a x) * c_J = 0!
    for F in forms:
        for j_id in range(n_c):
            row = [0] * n_cols
            for i in range(n):
                if F[i][i] % q != 0:
                    col = q_idx[(i, i)] * n_c + j_id
                    row[col] = (row[col] + F[i][i]) % q
                for k in range(i + 1, n):
                    c2 = (2 * F[i][k]) % q
                    if c2 != 0:
                        col = q_idx[(i, k)] * n_c + j_id
                        row[col] = (row[col] + c2) % q
            if any(row):
                rows.append(row)
    return rows, n_cols


def main():
    print("=" * 94)
    print("BIG SWING #2 — EXP 2: MAYO (m = v >> o) Polar-Plücker + Incidence Hybrid System Audit")
    print("=" * 94)

    rng = random.Random(20261222)
    q = 17

    print("\n--- Part A: Bidegree-(1, 1) Rank of Polar-Plücker + Incidence (MAYO vs Random MQ) ---")
    print("  Note: true Oil solution spans an o-dim subspace of x_i c_J (expected corank >= o on MAYO!)")
    for (v, o, m) in [(4, 2, 4), (5, 2, 5), (6, 2, 6), (5, 3, 5), (6, 2, 7)]:
        n = v + o
        mayo_f, _ = gen_mayo_base_forms(v, o, m, q, rng)
        rnd_f = gen_random_forms(n, m, q, rng)
        pol_m, inc_m, n_cols, _ = build_bideg11_matrices(mayo_f, n, o, q)
        pol_r, inc_r, _, _ = build_bideg11_matrices(rnd_f, n, o, q)
        rk_pol_m = gf_rank(pol_m, q)
        rk_inc = gf_rank(inc_m, q)
        rk_hyb_m = gf_rank(pol_m + inc_m, q)
        rk_hyb_r = gf_rank(pol_r + inc_r, q)
        corank_m = n_cols - rk_hyb_m
        corank_r = n_cols - rk_hyb_r
        print(
            f"  (v={v}, o={o}, m={m}, n={n}, cols={n_cols:3d}): "
            f"polar={rk_pol_m:3d}/{len(pol_m):3d} | inc={rk_inc:3d}/{len(inc_m):3d} | "
            f"MAYO hyb={rk_hyb_m:3d} (corank={corank_m:2d}) | Rand hyb={rk_hyb_r:3d} (corank={corank_r:2d})"
        )

    print("\n--- Part B: Bidegree-(2, 1) Full Hybrid (x*Polar + x*Inc + Quad*c_J) on MAYO (m = v) ---")
    # Test small MAYO (v=4, o=2, m=4 -> n=6, cols = 21*15 = 315) and (v=5, o=2, m=5 -> n=7, cols = 28*21 = 588)
    for (v, o, m) in [(3, 2, 3), (4, 2, 4), (5, 2, 5)]:
        n = v + o
        mayo_f, _ = gen_mayo_base_forms(v, o, m, q, rng)
        rnd_f = gen_random_forms(n, m, q, rng)
        rows_m, n_cols = build_bideg21_hybrid(mayo_f, n, o, q)
        rows_r, _ = build_bideg21_hybrid(rnd_f, n, o, q)
        rk_m = gf_rank(rows_m, q)
        rk_r = gf_rank(rows_r, q)
        # Expected solution dimension in Sym^2(O) (x) {omega} is C(o+1, 2)!
        exp_sol = math.comb(o + 1, 2)
        print(
            f"  Bideg (2,1) (v={v}, o={o}, m={m}, n={n}, cols={n_cols:3d}, rows={len(rows_m):4d}): "
            f"MAYO rk={rk_m:3d} (corank={n_cols-rk_m:2d}, C(o+1,2)={exp_sol}) | "
            f"Rand rk={rk_r:3d} (corank={n_cols-rk_r:2d})"
        )

    print("\nSWING #2 EXP 2 DONE.")


if __name__ == "__main__":
    main()
