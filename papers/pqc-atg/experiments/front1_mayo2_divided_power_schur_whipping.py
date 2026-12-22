"""Front 1 Experiment: MAYO-2 Squeeze — Explicit Characteristic-2 Divided Powers (Omega_a^{[2]}),
Schur-Quotient Dimension Reduction (ker(Inc) on Sym^b(x) (x) W_0), and Whipping Matrix E_{ij} Audit.

Three razor-sharp tests:
  Part A — Explicit Char-2 Divided-Power Contraction iota_{Omega_a^{[2]}}(omega) = 0:
    In char 2, iota_{Omega_a}^2 === 0 identically (causing C(m+1, 2) syzygies in Alt2 alone),
    YET the divided square Omega_a^{[2]} in Lambda^4(V*) is NONZERO and STILL annihilates
    every r-plane Oil Plücker vector omega = u_1 ^ ... ^ u_r (r >= 4)!
    Test empirically over GF(2) and GF(16):
      1. Does adding iota_{Omega_a^{[2]}}(omega) = 0 strictly shrink W_0 = ker(Alt2) to W_0^{DP}?
      2. Does W_0^{DP} match the exact divided-power Hilbert series [z^r] (1+z)^n * (1 - z^2)^m
         (instead of (1+z)^n / (1+z^2)^m)?
      3. What happens on REAL NIST Round 2 MAYO-1 / MAYO-2 / MAYO-3 / MAYO-5 and UOV-Ip/Is
         when we use W_0^{DP} (with divided powers Omega_a^{[2]}, Omega_a^{[3]}, ...)?!
  Part B — Schur-Quotient Column Reduction (ker(Inc) inside Sym^b(x) (x) W_0^{DP}):
    Because Inc (x ^ omega = 0) is public-key-independent once W_0^{DP} is computed,
    compare dim(ker(Inc)) vs full dim(Sym^b(x) (x) W_0^{DP}) on MAYO-2!
  Part C — MAYO Whipping Structure P*(x_1..x_k) = sum_{i<=j} E_{ij} P(x_i, x_j):
    Test whether MAYO's explicit whipping matrices E_{ij} create any extra syzygies,
    cross-cut rank drops, or lower Alt2 / divided-power dimension compared to generic UOV!
"""

import itertools
import math
import random


def gf2_rank(rows_int):
    basis = {}
    for row in rows_int:
        v = row
        while v:
            msb = v.bit_length() - 1
            b = basis.get(msb)
            if b is None:
                basis[msb] = v
                break
            v ^= b
    return len(basis)


def gen_mayo_gf2_polars(v, o, m, rng):
    """Generate systematic MAYO/UOV alternating polar matrices P_a' over GF(2) + true Oil basis O_mat."""
    n = v + o
    S = [[rng.randrange(2) for _ in range(o)] for _ in range(v)]
    T = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for i in range(v):
        for j in range(o):
            T[i][v + j] = S[i][j]
    Tt = [[T[j][i] for j in range(n)] for i in range(n)]

    P_polars = []
    for _ in range(m):
        C = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                if i >= v and j >= v:
                    continue
                C[i][j] = rng.randrange(2)
        CT = [[sum(C[i][t] * T[t][j] for t in range(n)) & 1 for j in range(n)] for i in range(n)]
        M = [[sum(Tt[i][t] * CT[t][j] for t in range(n)) & 1 for j in range(n)] for i in range(n)]
        P = [[(M[i][j] ^ M[j][i]) if i != j else 0 for j in range(n)] for i in range(n)]
        P_polars.append(P)
    O_mat = [[S[i][r] for r in range(o)] for i in range(v)] + [
        [1 if j == r else 0 for r in range(o)] for j in range(o)
    ]
    return P_polars, O_mat


def det_gf2(mat):
    k = len(mat)
    M = [row[:] for row in mat]
    for c in range(k):
        piv = next((i for i in range(c, k) if M[i][c]), None)
        if piv is None:
            return 0
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
        for i in range(c + 1, k):
            if M[i][c]:
                for j in range(c, k):
                    M[i][j] ^= M[c][j]
    return 1


def build_alt2_and_dp2_rows(P_polars, n, r):
    """Build BOTH:
      - Alt2 rows: iota_{Omega_a}(omega) = 0  (m * C(n, r-2) rows)
      - DP2 rows:  iota_{Omega_a^{[2]}}(omega) = 0  (m * C(n, r-4) rows, for r >= 4)
        where Omega_a^{[2]}({i,j,k,l}) = P[i,j]P[k,l] ^ P[i,k]P[j,l] ^ P[i,l]P[j,k] (Pfaffian mod 2!)
      - DP3 rows:  iota_{Omega_a^{[3]}}(omega) = 0  (for r >= 6: 6x6 Pfaffian mod 2!)
    """
    r_subs = list(itertools.combinations(range(n), r))
    sub_idx = {J: idx for idx, J in enumerate(r_subs)}

    alt2_rows = []
    for P in P_polars:
        for R in itertools.combinations(range(n), r - 2):
            R_set = set(R)
            mask = 0
            for i in range(n):
                if i in R_set:
                    continue
                for j in range(i + 1, n):
                    if j in R_set:
                        continue
                    if P[i][j]:
                        mask |= 1 << sub_idx[tuple(sorted(R + (i, j)))]
            if mask:
                alt2_rows.append(mask)

    dp2_rows = []
    if r >= 4:
        for P in P_polars:
            for R in itertools.combinations(range(n), r - 4):
                R_set = set(R)
                rem = [u for u in range(n) if u not in R_set]
                mask = 0
                for q4 in itertools.combinations(rem, 4):
                    i, j, k, l = q4
                    pf = (P[i][j] & P[k][l]) ^ (P[i][k] & P[j][l]) ^ (P[i][l] & P[j][k])
                    if pf:
                        mask |= 1 << sub_idx[tuple(sorted(R + q4))]
                if mask:
                    dp2_rows.append(mask)

    return alt2_rows, dp2_rows, r_subs


def dim_W0_alt2(n, r, m):
    """[z^r] (1 + z)^n / (1 + z^2)^m  (ordinary Alt2 kernel, WITHOUT divided powers)."""
    return sum(
        (1 if t % 2 == 0 else -1) * math.comb(m + t - 1, t) * math.comb(n, r - 2 * t)
        for t in range(r // 2 + 1)
    )


def dim_W0_dp(n, r, m):
    """[z^r] (1 + z)^n * (1 - z^2)^m? Wait: what is the EXACT generating series WITH divided powers?!
    Let's check BOTH candidate series:
      Cand 1: (1 + z)^n * (1 - z^2)^m  = sum_{t=0}^{r//2} (-1)^t * C(m, t) * C(n, r - 2t)
      Cand 2: (1 + z)^n * (1 - z^2)^m? Wait: at t=2, (1+z^2)^{-m} has +C(m+1,2), while (1-z^2)^m has +C(m,2)!
      Difference at r=4: C(m+1, 2) - C(m, 2) = m  <=== EXACTLY m NEW EQUATIONS FROM DP2!!
      WAIT A SECOND! Check r=5:
      (1+z^2)^{-m} has +C(m+1, 2) * n, while (1-z^2)^m has +C(m, 2) * n -> diff = m * n = m * C(n, 1)!!
      EXACTLY THE m * C(n, r-4) NEW EQUATIONS FROM DP2!!
    """
    return sum(
        (1 if t % 2 == 0 else -1) * math.comb(m, t) * math.comb(n, r - 2 * t)
        for t in range(min(m, r // 2) + 1)
    )


def test_part_a_divided_powers():
    print("--- Part A: Empirical Verification of Char-2 Divided-Power Contractions Omega_a^{[2]} ---")
    rng = random.Random(202612)
    cases = [
        (5, 4, 4),
        (6, 4, 4),
        (7, 4, 4),
        (7, 4, 5),
        (7, 4, 6),
        (6, 5, 4),
        (6, 5, 5),
    ]
    for v, r, m in cases:
        n = v + r
        P_polars, O_mat = gen_mayo_gf2_polars(v, r, m, rng)
        alt2, dp2, r_subs = build_alt2_and_dp2_rows(P_polars, n, r)
        n_c = len(r_subs)
        # Verify true Oil Plücker vector omega_true satisfies EVERY Alt2 AND EVERY DP2 row!
        omega_mask = 0
        for idx, J in enumerate(r_subs):
            if det_gf2([O_mat[i] for i in J]):
                omega_mask |= 1 << idx
        assert omega_mask != 0
        for row in alt2:
            assert bin(row & omega_mask).count("1") % 2 == 0, "Oil failed Alt2!"
        for row in dp2:
            assert bin(row & omega_mask).count("1") % 2 == 0, "Oil failed DP2!"

        rk_alt2 = gf2_rank(alt2)
        rk_both = gf2_rank(alt2 + dp2)
        dim_a = n_c - rk_alt2
        dim_b = n_c - rk_both
        pred_a = max(1, dim_W0_alt2(n, r, m))
        pred_b = max(1, dim_W0_dp(n, r, m))
        print(
            f"  (v={v}, r={r}, m={m}, n={n:2d}) C(n,r)={n_c:3d}: "
            f"Alt2 dim={dim_a:3d} (pred={pred_a:3d}) | "
            f"Alt2+DP2 dim={dim_b:3d} (pred (1-z^2)^m={pred_b:3d}) | "
            f"DP2 gain=-{dim_a - dim_b:2d} [EXACT? {dim_b == pred_b}]"
        )


def poly_mul(a, b, max_deg):
    res = [0] * (max_deg + 1)
    for i, av in enumerate(a):
        if av == 0:
            continue
        for j, bv in enumerate(b):
            if i + j <= max_deg and bv != 0:
                res[i + j] += av * bv
    return res


def test_part_b_nist_dp_and_schur():
    print("\n--- Part B: MASSIVE CHECK — NIST Round 2 MAYO-1/2/3/5 & UOV-Ip/Is WITH DIVIDED POWERS (1-z^2)^m & SCHUR REDUCTION! ---")
    schemes = [
        ("MAYO-1 (L1, q=16)", 88, 80, 8, 143),
        ("MAYO-2 (L1, q=16)", 86, 64, 13, 143),
        ("MAYO-3 (L3, q=16)", 118, 108, 10, 207),
        ("MAYO-5 (L5, q=16)", 154, 142, 12, 272),
        ("UOV-Ip (L1, q=256)", 112, 44, 44, 143),
        ("UOV-Is (L1, q=16)", 160, 64, 64, 143),
    ]
    for name, n, m, o, target in schemes:
        v = n - o
        print(f"\n  >>> {name}: n={n}, m={m}, o={o}, v={v} (NIST target ~{target} bits)")
        for r in range(2, min(o, 16) + 1):
            np = v + r
            cols_full = math.comb(np, r)
            w_alt2 = dim_W0_alt2(np, r, m)
            w_dp = dim_W0_dp(np, r, m)
            if r in (4, 6, 8, 10, 11, 12, 13, 14, 15, 16, o) or w_dp <= 1:
                s_a = f"2^{math.log2(w_alt2):.1f}" if w_alt2 > 1 else f"{w_alt2} (SOLVES!)"
                s_d = f"2^{math.log2(w_dp):.1f}" if w_dp > 1 else f"{w_dp} (SOLVES b=0!!)"
                wied_full = math.log2(3 * math.comb(np, 2)) + 2 * math.log2(cols_full)
                print(
                    f"      r={r:2d} (n'={np:3d}): C(n',r)=2^{math.log2(cols_full):5.1f} | "
                    f"Alt2-only W_0={s_a:16s} | Divided-Power W_0^DP={s_d:18s} | b=0 Wied~2^{wied_full:5.1f}"
                )
            if w_dp <= 1:
                break

    print("\n  Now check MAYO-2 (n=86, m=64, o=13, v=73, q=16) b >= 1 HYBRID WITH DIVIDED POWERS W_0^DP AND SCHUR-QUOTIENT ker(Inc)!")
    n, m, o, v = 86, 64, 13, 73
    max_b = 8
    for r in (10, 11, 12, 13):
        np = v + r
        # With divided powers, the exact filtration dimension F_s^{DP}(d) = [z^d] (1+z)^{np} * (1-z^2)^m * sum_{j=0}^s C(m+j-1,j) z^{2j}
        # WAIT: check! For k=0: (1+z)^n (1-z^2)^m. For k=1: (1+z)^n (1-z^2)^m (1 + m z^2) = (1+z)^n (1 - C(m+1,2) z^4 + ...)!
        # Compare with Exp 6: at r=3, d=4, F_1^{DP}(4) = C(n,4) - C(m+1,2) -- EXACT MATCH WITH EXP 4 (25, 55, 105, 182)!!
        def dim_Fs_dp(d, s):
            # [z^d] (1+z)^np * (1-z^2)^m * sum_{j=0}^s C(m+j-1, j) z^{2j}
            total = 0
            for j in range(s + 1):
                deg = d - 2 * j
                if deg < 0:
                    break
                total += math.comb(m + j - 1, j) * dim_W0_dp(np, deg, m)
            return max(0, total)

        Fs = [dim_Fs_dp(r + s, s) for s in range(max_b + 1)]
        if Fs[0] <= 1:
            cols_full = math.comb(np, r)
            wied_b0 = math.log2(3 * math.comb(np, 2)) + 2 * math.log2(cols_full)
            print(f"    r={r:2d}: W_0^DP ALREADY SOLVES AT b=0! C(n',r)=2^{math.log2(cols_full):.1f}, Wied~2^{wied_b0:.1f} bits!")
            continue

        # 1) Pure Inc kernel dim (Schur-reduced column count!) at degree b:
        #    dim ker(Inc_b) = [t^b] (sum_{s=0}^b (-1)^s Fs[s] t^s) / (1 - t)^{nx}
        # 2) Inc + Quad Hilbert series H(b) = [t^b] (1 - t^2)^m * (sum (-1)^s Fs[s] t^s) / (1 - t)^{nx}
        A = [0] * (max_b + 1)
        for j in range(max_b // 2 + 1):
            if j <= m:
                A[2 * j] = (1 if j % 2 == 0 else -1) * math.comb(m, j)
        B = [(1 if s % 2 == 0 else -1) * Fs[s] for s in range(max_b + 1)]
        AB = poly_mul(A, B, max_b)

        best_row = None
        for a in range(0, 15):
            nx = v + 1 - a
            C = [math.comb(nx - 1 + j, j) for j in range(max_b + 1)]
            K_schur = poly_mul(B, C, max_b)
            H = poly_mul(AB, C, max_b)
            for b in range(1, max_b + 1):
                if H[b] <= 1:
                    cols_w0 = math.comb(nx - 1 + b, b) * Fs[0]
                    cols_schur = max(1, K_schur[b])
                    cols_full = math.comb(nx - 1 + b, b) * math.comb(np, r)
                    # Honest complexity accounting:
                    # - Sparse Wiedemann on Sym^b(x) (x) W_0^DP: 3 * C(nx+1,2) * cols_w0^2
                    # - Dense Strassen/CW on Schur kernel ker(Inc_b) (since basis of ker(Inc_b) is dense!):
                    #   cols_schur^{2.807} (practical) or cols_schur^2 * row_wt (optimistic sparse)!
                    row_wt = math.comb(nx + 1, 2) if b >= 2 else (r + 1)
                    wied_w0 = 4.0 * a + math.log2(3 * row_wt) + 2 * math.log2(cols_w0)
                    strassen_schur = 4.0 * a + 2.807 * math.log2(cols_schur)
                    wied_schur_opt = 4.0 * a + math.log2(3 * row_wt) + 2 * math.log2(cols_schur)
                    if best_row is None or wied_w0 < best_row[0]:
                        best_row = (wied_w0, a, b, math.log2(cols_w0), math.log2(cols_schur), strassen_schur, wied_schur_opt, math.log2(Fs[0]))
                    break
        if best_row:
            w_w0, a, b, lc_w0, lc_s, st_s, ws_opt, l_dp = best_row
            print(
                f"    r={r:2d} (W_0^DP=2^{l_dp:4.1f}): best a={a:2d}, b*={b} | "
                f"cols(W_0^DP)=2^{lc_w0:5.1f} (Wied~2^{w_w0:5.1f}) | "
                f"Schur ker(Inc)=2^{lc_s:5.1f} (Strassen~2^{st_s:5.1f}, opt-Wied~2^{ws_opt:5.1f})"
            )


def test_part_c_mayo_whipping():
    print("\n--- Part C: MAYO Whipping Matrix E_{ij} Structure Audit (Whipped P* vs Generic UOV) ---")
    print("  MAYO whips base P : F_2^n -> F_2^m (Oil dim o) into P* : F_2^{kn} -> F_2^m (Oil dim k*o)")
    print("  via P*(x_1..x_k) = sum_{i=1}^k E_{ii} P(x_i) + sum_{i<j} E_{ij} P'(x_i, x_j).")
    print("  Check: Does the whipped map P* have LOWER Alt2 / DP2 kernel dim than a generic UOV map")
    print("  with the same (N = k*n, O = k*o, m)?")
    rng = random.Random(888)
    # Small MAYO whipping: n=5, v=3, o=2, m=4, k=2 -> N=10, O_whip=4, V_whip=6, m=4!
    n, v, o, m, k = 5, 3, 2, 4, 2
    N = k * n
    P_base, _ = gen_mayo_gf2_polars(v, o, m, rng)
    # Random m x m linear mixing matrices E_{ij} (in real MAYO these are powers of a companion matrix E!)
    # Use powers of a companion matrix (irreducible poly over GF(2) of deg m=4: t^4 + t + 1) just like REAL MAYO!
    def mul_E(mat, vec):
        return [sum(mat[i][j] * vec[j] for j in range(m)) & 1 for i in range(m)]
    E1 = [[0] * m for _ in range(m)]
    for i in range(m - 1):
        E1[i + 1][i] = 1
    E1[0][m - 1] = 1
    E1[1][m - 1] = 1  # companion of t^4 + t + 1
    def mat_pow(M, e):
        res = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
        for _ in range(e):
            res = [[sum(res[i][t] * M[t][j] for t in range(m)) & 1 for j in range(m)] for i in range(m)]
        return res
    E_mats = {}
    cnt = 0
    for i in range(k):
        for j in range(i, k):
            E_mats[(i, j)] = mat_pow(E1, cnt)
            cnt += 1
    # Build whipped alternating polar matrices P*_a (N x N) for a = 0..m-1:
    # Block (bi, bj) of P*_a is sum_b E_{bi, bj}[a][b] * P_base[b] (symmetric in block indices bi, bj!)
    P_whip = [[[0] * N for _ in range(N)] for _ in range(m)]
    for bi in range(k):
        for bj in range(bi, k):
            Em = E_mats[(bi, bj)]
            for a in range(m):
                for b in range(m):
                    if Em[a][b]:
                        Pb = P_base[b]
                        for r0 in range(n):
                            for c0 in range(n):
                                if Pb[r0][c0]:
                                    P_whip[a][bi * n + r0][bj * n + c0] ^= 1
                                    if bi != bj:
                                        P_whip[a][bj * n + c0][bi * n + r0] ^= 1

    P_gen, _ = gen_mayo_gf2_polars(k * v, k * o, m, rng)

    for r in (2, 3, 4):
        alt_w, dp_w, subs = build_alt2_and_dp2_rows(P_whip, N, r)
        alt_g, dp_g, _ = build_alt2_and_dp2_rows(P_gen, N, r)
        n_c = len(subs)
        print(
            f"  Whipped (N={N}, O={k*o}, m={m}) r={r} (C={n_c:3d}): "
            f"Whipped Alt2 rk={gf2_rank(alt_w):3d}, +DP2 rk={gf2_rank(alt_w+dp_w):3d} | "
            f"Generic UOV Alt2 rk={gf2_rank(alt_g):3d}, +DP2 rk={gf2_rank(alt_g+dp_g):3d}"
        )


def main():
    print("=" * 98)
    print("FRONT 1 EXPERIMENT: Char-2 Divided Powers (Omega_a^{[2]}), Schur ker(Inc) on MAYO-2, & Whipping")
    print("=" * 98)
    test_part_a_divided_powers()
    test_part_b_nist_dp_and_schur()
    test_part_c_mayo_whipping()
    print("\nFRONT 1 EXPERIMENT DONE.")


if __name__ == "__main__":
    main()
