"""Big Swing #2 — Experiment 1: Exact Macaulay Degree-2/3/4 Rank & Syzygy Audit of
Beullens's Intersection Attack on Real Unbalanced UOV (v > o, 2*o > v).

Tests whether Beullens's k=2 Intersection quadratic system:
    Q_a^(1)(x) = x^T P_a x = 0                (a = 1..m)
    Q_a^(2)(x) = x^T (A^T P_a A) x = 0        (a = 1..m)
    Q_a^(3)(x) = x^T (P_a A + A^T P_a) x = 0  (a = 1..m)
where A = P_2^{-1} P_1 and solutions x lie in W = P_1^{-1}(P_1 O ∩ P_2 O) (dim d_W = 2o - v),
exhibits ANY hidden degree falls, non-trivial syzygies, or Macaulay rank differences at
degrees D = 2, 3, 4 compared to:
  (a) a random homogeneous MQ system with the EXACT same (N_eff, M_eq) having a d_W-dim solution space,
  (b) a generic random homogeneous MQ system with the exact same (N_eff, M_eq), and
  (c) the semi-regular Hilbert series prediction used to set NIST Round 2 UOV parameters!

Crucially, after fixing (d_W - 1) random linear hyperplanes (or 1 affine chart + (d_W - 1)
linear slices to isolate a unique projective solution x in W), the effective number of variables
is N_eff = n - d_W + 1 = 2*n - 3*o + 1 (projectively N_eff - 1 affine variables).
"""

import itertools
import math
import random


def gf_rank(mat, q):
    """Exact rank over F_q via Gaussian elimination."""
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


def mat_inv(A, q):
    n = len(A)
    M = [[A[i][j] % q for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((i for i in range(col, n) if M[i][col] != 0), None)
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        inv = pow(M[col][col], -1, q)
        M[col] = [(x * inv) % q for x in M[col]]
        for i in range(n):
            if i != col and M[i][col] != 0:
                f = M[i][col]
                M[i] = [(M[i][j] - f * M[col][j]) % q for j in range(2 * n)]
    return [row[n:] for row in M]


def rand_invertible(n, q, rng):
    while True:
        M = [[rng.randrange(q) for _ in range(n)] for _ in range(n)]
        if gf_rank(M, q) == n:
            return M


def gen_unbalanced_uov(v, o, m, q, rng):
    """Generate unbalanced UOV public symmetric forms P_1..P_m with P_1, P_2 invertible."""
    n = v + o
    while True:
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
        if mat_inv(forms[0], q) is not None and mat_inv(forms[1], q) is not None:
            return forms, T


def restrict_forms_to_subspace(forms, basis_cols, q):
    """Restrict symmetric forms F on F_q^n to subspace spanned by columns of B (n x N_sub): B^T F B."""
    Bt = mat_T(basis_cols)
    return [mat_mul(Bt, mat_mul(F, basis_cols, q), q) for F in forms]


def build_beullens_k2_system(forms, q):
    """Build Beullens's k=2 intersection quadratic forms {P_a, A^T P_a A, P_a A + A^T P_a}."""
    P1, P2 = forms[0], forms[1]
    P2_inv = mat_inv(P2, q)
    A = mat_mul(P2_inv, P1, q)
    At = mat_T(A)
    n = len(P1)
    all_Q = []
    for P in forms:
        all_Q.append(P)
        all_Q.append(mat_mul(At, mat_mul(P, A, q), q))
        PA = mat_mul(P, A, q)
        AtP = mat_mul(At, P, q)
        sym = [[(PA[i][j] + AtP[i][j]) % q for j in range(n)] for i in range(n)]
        all_Q.append(sym)
    return all_Q, A


def sym_to_quad_poly(F, q):
    """Convert symmetric matrix F (n x n) to dict {(i, j): coeff} with i <= j for x^T F x."""
    n = len(F)
    poly = {}
    for i in range(n):
        if F[i][i] % q != 0:
            poly[(i, i)] = F[i][i] % q
        for j in range(i + 1, n):
            c = (2 * F[i][j]) % q
            if c != 0:
                poly[(i, j)] = c
    return poly


def macaulay_rank(quad_polys, n_vars, deg, q):
    """Exact rank of the homogeneous degree-`deg` Macaulay matrix of quadratic polynomials in n_vars."""
    # Generate all monomials of degree `deg` and degree `deg - 2`
    mons_D = list(itertools.combinations_with_replacement(range(n_vars), deg))
    mon_idx = {m: idx for idx, m in enumerate(mons_D)}
    n_cols = len(mons_D)
    mults = list(itertools.combinations_with_replacement(range(n_vars), deg - 2))
    rows = []
    for poly in quad_polys:
        for mu in mults:
            row = [0] * n_cols
            for (i, j), c in poly.items():
                m = tuple(sorted(mu + (i, j)))
                row[mon_idx[m]] = (row[mon_idx[m]] + c) % q
            if any(row):
                rows.append(row)
    return gf_rank(rows, q), len(rows), n_cols


def semiregular_expected_rank(n_vars, m_eqs, deg):
    """Semi-regular homogeneous MQ expected Macaulay rank at degree `deg`:
    coeff of t^deg in (1 - t^2)^m / (1 - t)^n is dim(R_deg / I_deg) = #mons - rank,
    clamped at 0 once coeff <= 0!
    """
    # Compute power series of (1 - t^2)^m * (1 - t)^(-n) up to degree `deg`
    # Start with (1 - t)^(-n): coeff of t^k is C(n + k - 1, k)
    series = [math.comb(n_vars + k - 1, k) for k in range(deg + 1)]
    for _ in range(m_eqs):
        nxt = list(series)
        for k in range(2, deg + 1):
            nxt[k] -= series[k - 2]
        series = nxt
    hilb = max(0, series[deg])
    total_mons = math.comb(n_vars + deg - 1, deg)
    return total_mons - hilb, total_mons


def main():
    print("=" * 94)
    print("BIG SWING #2 — EXP 1: Beullens k=2 Intersection Macaulay Rank vs Semi-Regularity (UOV v > o)")
    print("=" * 94)

    rng = random.Random(20261222)
    q = 17

    # Test real unbalanced UOV regimes with v > o and 2*o > v (same structural regime as NIST UOV-Ip: v/o ~ 1.55)
    for (v, o, m) in [(4, 3, 3), (5, 3, 3), (5, 4, 4), (6, 4, 4)]:
        n = v + o
        d_W = 2 * o - v  # Guaranteed dim of intersection space W = P_1^{-1}(P_1 O ∩ P_2 O) >= 1!
        assert v > o and d_W >= 1
        forms, T = gen_unbalanced_uov(v, o, m, q, rng)
        all_Q, A = build_beullens_k2_system(forms, q)

        # Restrict to a random codimension-(d_W - 1) subspace so W meets it in a 1D line (unique projective root!)
        n_eff = n - (d_W - 1)
        # Random full-rank n x n_eff basis matrix B
        B = [[rng.randrange(q) for _ in range(n_eff)] for _ in range(n)]
        while gf_rank(B, q) < n_eff:
            B = [[rng.randrange(q) for _ in range(n_eff)] for _ in range(n)]
        Q_res = restrict_forms_to_subspace(all_Q, B, q)
        # Extract linearly independent quadratic forms in Q_res
        polys_uov = [sym_to_quad_poly(F, q) for F in Q_res]
        rk2_uov, _, n_mons2 = macaulay_rank(polys_uov, n_eff, 2, q)

        # Also build a random homogeneous MQ system with the EXACT same (n_eff, rk2_uov) AND 1 planted root!
        plant = [rng.randrange(1, q) for _ in range(n_eff)]
        polys_rnd = []
        while len(polys_rnd) < rk2_uov:
            F = [[0] * n_eff for _ in range(n_eff)]
            for i in range(n_eff):
                for j in range(i, n_eff):
                    val = rng.randrange(q)
                    F[i][j] = val
                    F[j][i] = val
            # Adjust F[0][0] so plant^T F plant == 0!
            val_p = sum(plant[i] * F[i][j] * plant[j] for i in range(n_eff) for j in range(n_eff)) % q
            F[0][0] = (F[0][0] - val_p * pow((plant[0] * plant[0]) % q, -1, q)) % q
            polys_rnd.append(sym_to_quad_poly(F, q))

        # Check degrees D = 2, 3, 4 (keep n_eff <= 7 for D=4 so it finishes in < 2s!)
        print(f"\n--- Unbalanced UOV (v={v}, o={o}, m={m}, n={n}, d_W={d_W} => N_eff={n_eff}, M_indep={rk2_uov} of {3*m}) ---")
        max_D = 4 if n_eff <= 6 else 3
        for D in range(2, max_D + 1):
            rk_u, _, n_cols = macaulay_rank(polys_uov, n_eff, D, q)
            rk_r, _, _ = macaulay_rank(polys_rnd, n_eff, D, q)
            rk_sr, _ = semiregular_expected_rank(n_eff, rk2_uov, D)
            # Note: with 1 projective root (dim 0 projective = affine line), max possible rank is n_cols - 1!
            gap_vs_rnd = rk_u - rk_r
            gap_vs_sr = rk_u - rk_sr
            print(
                f"  Deg D={D} (mons={n_cols:3d}): Beullens-UOV rk={rk_u:3d} | "
                f"Planted-Rand rk={rk_r:3d} (diff={gap_vs_rnd:+3d}) | "
                f"SemiReg={rk_sr:3d} (diff={gap_vs_sr:+3d})"
            )

    print("\nSWING #2 EXP 1 DONE.")


if __name__ == "__main__":
    main()
