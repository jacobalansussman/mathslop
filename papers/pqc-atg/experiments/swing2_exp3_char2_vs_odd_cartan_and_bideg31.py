"""Big Swing #2 — Experiment 3: Characteristic 2 (Real NIST MAYO/UOV) vs Odd Characteristic
Cartan Bifurcation, Alternating 2-Form Contractions, Schur-Quotient Reduction, and Bidegree (3,1).

Key algebraic discovery to test:
  Cartan's magic formula on exterior algebra Lambda^o(K^n):
      iota_{P_a' x}(x ^ omega) + x ^ iota_{P_a' x}(omega) = (x^T P_a' x) * omega.

  1. In ODD characteristic (char K != 2):
       P_a' = P_a + P_a^T is symmetric and x^T P_a' x = 2 Q_a(x) != 0,
       so Cartan's formula GENERATES all m * C(n, o) UOV equations Q_a(x)*omega = 0
       from (x * Polar) + (x * Inc).
  2. In CHARACTERISTIC 2 (char K = 2 — REAL NIST MAYO over F_16 & UOV over F_16/F_256!):
       P_a' = P_a + P_a^T is ALTERNATING, so x^T P_a' x === 0 identically!
       Therefore:
       (a) Cartan's identity becomes an EXACT SYZYGY of (x * Polar) + (x * Inc)!
       (b) Adding Q_a(x) * omega = 0 is NO LONGER redundant!
       (c) EVEN BETTER: because P_a' is an alternating 2-form Omega_a in Lambda^2(V*),
           every Oil o-vector omega in Lambda^o(O) satisfies PURE LINEAR equations
           in c_J ALONE (bidegree (0, 1)!):
               iota_{Omega_a}(omega) = 0 in Lambda^{o-2}(V)   [m * C(n, o-2) linear eqs in c_J!]
           Wait: for o = 2, that's m linear equations <Omega_a, omega> = 0 directly on c_J!
           And multiplying iota_{Omega_a}(omega) = 0 by Sym^b(x) gives a huge family of
           extra bidegree-(b, 1) equations!
       (d) Does iota_{P_a' x} + x ^ (.) + Q_a(x) + iota_{Omega_a} beat Polar+Quad+Inc,
           AND what is the exact solving bidegree b* and Schur-quotient dimension?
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


def gen_uov_mayo_upper_forms(v, o, m, q, rng, systematic=True):
    """Generate m upper-triangular quadratic forms Q_a (with secret Oil O of dim o)
    and their polar matrices P_a' = Q_a + Q_a^T (mod q).
    Works identically in char 2 (q=2) and odd char (q=17)!
    If systematic=True, O = span of last o basis vectors transformed by [[I_v, 0], [S, I_o]]^T,
    so fixing the last (o-1) coords of x to 0 leaves a unique projective Oil line in nx = v+1 vars!
    """
    n = v + o
    if systematic:
        # T maps x -> T x such that O = { x : first v coords of T x are 0 }?
        # Simpler: choose random S (v x o), Oil basis columns are [S; I_o] (so last o coords are free!).
        # Put T_inv = [[I_v, S], [0, I_o]], then T = [[I_v, -S], [0, I_o]].
        # If x is in O = colspace([S; I_o]), then T x = [0; u], whose first v coords are 0!
        # And setting x_{v+1} = ... = x_{n-1} = 0 (fixing o-1 of the last o coords) selects
        # the unique 1D line spanned by the first Oil basis vector [S[:,0]; 1, 0, ..., 0]!
        S = [[rng.randrange(q) for _ in range(o)] for _ in range(v)]
        T = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for i in range(v):
            for j in range(o):
                T[i][v + j] = (-S[i][j]) % q
    else:
        T = rand_invertible(n, q, rng)
    Tt = mat_T(T)

    Q_forms = []
    P_polars = []
    for _ in range(m):
        # Secret central quadratic form: nonzero only if NOT (i >= v and j >= v)
        C = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                if i >= v and j >= v:
                    continue
                C[i][j] = rng.randrange(q)
        # Transformed matrix M = T^T C T; quadratic form is x^T M x = sum_{i<=j} Q[i][j] x_i x_j
        M = mat_mul(Tt, mat_mul(C, T, q), q)
        Q = [[0] * n for _ in range(n)]
        for i in range(n):
            Q[i][i] = M[i][i] % q
            for j in range(i + 1, n):
                Q[i][j] = (M[i][j] + M[j][i]) % q
        # Polar matrix P' = Q + Q^T (mod q) -> in char 2, diagonal is 0 and P'[i][j] = Q[i][j] (i<j)
        P = [[(Q[i][j] + Q[j][i]) % q for j in range(n)] for i in range(n)]
        Q_forms.append(Q)
        P_polars.append(P)
    return Q_forms, P_polars


def insert_sign(j, subset):
    pos = sum(1 for x in subset if x < j)
    return -1 if (pos % 2 == 1) else 1


def build_bideg_b1_systems(Q_forms, P_polars, n, o, nx, b, q):
    """Build all equation families at bidegree (b, 1) in (x_0..x_{nx-1}, c_J | |J|=o):
      - Polar:   Sym^{b-1}(x) * iota_{P_a' x}(omega) = 0
      - Inc:     Sym^{b-1}(x) * (x ^ omega) = 0
      - Quad:    Sym^{b-2}(x) * Q_a(x) * omega = 0          (for b >= 2)
      - Alt2:    Sym^b(x)     * iota_{Omega_a}(omega) = 0   (char 2 ONLY: Omega_a alternating 2-form!)
    Note: nx <= n restricts x to the first nx coordinates (x_{nx} = ... = x_{n-1} = 0).
    """
    o_subsets = list(itertools.combinations(range(n), o))
    sub_idx = {J: idx for idx, J in enumerate(o_subsets)}
    n_c = len(o_subsets)

    mons_b = list(itertools.combinations_with_replacement(range(nx), b))
    m_idx = {mon: idx for idx, mon in enumerate(mons_b)}
    n_cols = len(mons_b) * n_c

    mons_bm1 = list(itertools.combinations_with_replacement(range(nx), b - 1)) if b >= 1 else []
    mons_bm2 = list(itertools.combinations_with_replacement(range(nx), b - 2)) if b >= 2 else []

    # 1. Polar: Sym^{b-1}(x) * iota_{P_a' x}(omega)
    polar_rows = []
    for P in P_polars:
        for S in itertools.combinations(range(n), o - 1):
            S_set = set(S)
            for m0 in mons_bm1:
                row = [0] * n_cols
                for j in range(n):
                    if j in S_set:
                        continue
                    sgn = insert_sign(j, S)
                    J = tuple(sorted(S + (j,)))
                    j_id = sub_idx[J]
                    for i in range(nx):
                        val = (sgn * P[j][i]) % q
                        if val != 0:
                            mon = tuple(sorted(m0 + (i,)))
                            col = m_idx[mon] * n_c + j_id
                            row[col] = (row[col] + val) % q
                if any(row):
                    polar_rows.append(row)

    # 2. Incidence: Sym^{b-1}(x) * (x ^ omega)
    inc_rows = []
    for T in itertools.combinations(range(n), o + 1):
        for m0 in mons_bm1:
            row = [0] * n_cols
            for pos, j in enumerate(T):
                if j >= nx:
                    continue
                sgn = -1 if (pos % 2 == 1) else 1
                J = T[:pos] + T[pos + 1 :]
                mon = tuple(sorted(m0 + (j,)))
                col = m_idx[mon] * n_c + sub_idx[J]
                row[col] = (row[col] + sgn) % q
            if any(row):
                inc_rows.append(row)

    # 3. Quad: Sym^{b-2}(x) * Q_a(x) * c_J
    quad_rows = []
    if b >= 2:
        for Q in Q_forms:
            # Extract nonzero terms of Q(x) restricted to first nx vars
            q_terms = []
            for i in range(nx):
                for j in range(i, nx):
                    if Q[i][j] % q != 0:
                        q_terms.append((i, j, Q[i][j] % q))
            for m0 in mons_bm2:
                for j_id in range(n_c):
                    row = [0] * n_cols
                    for i, j, val in q_terms:
                        mon = tuple(sorted(m0 + (i, j)))
                        col = m_idx[mon] * n_c + j_id
                        row[col] = (row[col] + val) % q
                    if any(row):
                        quad_rows.append(row)

    # 4. Alt2 (char 2 only!): Sym^b(x) * iota_{Omega_a}(omega) = 0
    # For each (o-2)-subset R of [n], sum_{i < j, i,j not in R} P_a'[i][j] * c_{R U {i, j}} = 0 (mod 2)
    alt2_rows = []
    if q == 2 and o >= 2:
        for P in P_polars:
            for R in itertools.combinations(range(n), o - 2):
                R_set = set(R)
                c_terms = []
                for i in range(n):
                    if i in R_set:
                        continue
                    for j in range(i + 1, n):
                        if j in R_set:
                            continue
                        if P[i][j] % 2 != 0:
                            J = tuple(sorted(R + (i, j)))
                            c_terms.append(sub_idx[J])
                if not c_terms:
                    continue
                for mb in mons_b:
                    row = [0] * n_cols
                    base = m_idx[mb] * n_c
                    for j_id in c_terms:
                        row[base + j_id] = (row[base + j_id] + 1) % 2
                    alt2_rows.append(row)

    return polar_rows, inc_rows, quad_rows, alt2_rows, n_cols


def run_comparison(v, o, m, b, q, seed=42):
    n = v + o
    nx = v + 1  # systematic form: unique projective Oil line x in O!
    rng = random.Random(seed)
    Q_forms, P_polars = gen_uov_mayo_upper_forms(v, o, m, q, rng, systematic=True)
    pol, inc, quad, alt2, n_cols = build_bideg_b1_systems(Q_forms, P_polars, n, o, nx, b, q)

    rk_pol = gf_rank(pol, q)
    rk_inc = gf_rank(inc, q)
    rk_pi = gf_rank(pol + inc, q)
    rk_pq = gf_rank(pol + quad, q)
    rk_piq = gf_rank(pol + inc + quad, q)
    rk_all = gf_rank(pol + inc + quad + alt2, q) if alt2 else rk_piq

    tag = "CHAR=2 (GF2)" if q == 2 else f"ODD (GF{q})"
    print(f"  [{tag}] MAYO (v={v}, o={o}, m={m}, n={n}, nx={nx}) bideg=({b},1) cols={n_cols}:")
    print(
        f"    Inc={rk_inc:3d} (Schur dim={n_cols-rk_inc:3d}) | "
        f"Polar={rk_pol:3d} (cr={n_cols-rk_pol:3d}) | "
        f"Polar+Quad={rk_pq:3d} (cr={n_cols-rk_pq:3d})"
    )
    print(
        f"    Polar+Inc={rk_pi:3d} (cr={n_cols-rk_pi:3d}) | "
        f"Polar+Inc+Quad={rk_piq:3d} (cr={n_cols-rk_piq:3d})"
        + (f" | +Alt2={rk_all:3d} (cr={n_cols-rk_all:3d})" if alt2 else "")
    )
    if b == 2:
        cartan_diff = rk_piq - rk_pi
        print(f"    --> Quad lift over Polar+Inc = +{cartan_diff} (0 in odd char by Cartan; >0 in char 2!)")


def main():
    print("=" * 96)
    print("BIG SWING #2 — EXP 3: Char 2 vs Odd Char Cartan Bifurcation, Alt2, & Bideg (2,1)-(3,1)")
    print("=" * 96)

    print("\n--- Part A: Bidegree (2, 1) Char 2 vs Odd Char (Systematic MAYO, nx = v + 1) ---")
    for (v, o, m) in [(3, 2, 3), (4, 2, 4), (5, 2, 5), (4, 3, 4)]:
        run_comparison(v, o, m, b=2, q=17, seed=101 + v * 10 + o)
        run_comparison(v, o, m, b=2, q=2, seed=101 + v * 10 + o)

    print("\n--- Part B: Bidegree (3, 1) — Solving Bidegree Test on (v=3, o=2, m=3) & (v=4, o=2, m=4) ---")
    for (v, o, m) in [(3, 2, 3), (4, 2, 4)]:
        run_comparison(v, o, m, b=3, q=17, seed=202 + v * 10 + o)
        run_comparison(v, o, m, b=3, q=2, seed=202 + v * 10 + o)

    print("\nSWING #2 EXP 3 DONE.")


if __name__ == "__main__":
    main()
