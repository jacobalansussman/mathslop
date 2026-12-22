"""Front 1B Deep-Verify: Exact Char-2 Divided-Power Algebra (Euler Product Check at r=6),
Honest Non-Clamped MAYO-2 Schur-Quotient Audit, and Exact UOV-Ip / UOV-Is Divided-Power Audit.

Fixes & verifies THREE critical questions from Front 1:
  1. At r = 6 (where Omega_a^{[2]} has syzygies with Omega_a AND Omega_a^{[3]} appears!),
     verify empirically over GF(2) whether:
       - Alt2 alone matches            (1 + z)^n / (1 + z^2)^m,
       - Alt2 + DP2 matches            (1 + z)^n / ((1 + z^2)^m * (1 + z^4)^m),
       - Alt2 + DP2 + DP3? Wait: Omega_a^{[3]} = Omega_a ^ Omega_a^{[2]} is ALREADY in the
         ideal <Omega_a, Omega_a^{[2]}>! So does Alt2 + DP2 ALONE already match
         (1 + z)^n / ((1 + z^2)^m * (1 + z^4)^m) at r = 6?!
         Check [z^6]:
           1/((1+z^2)^m (1+z^4)^m) = (1 - m z^2 + C(m+1,2) z^4 - C(m+2,3) z^6) * (1 - m z^4)
                                   = 1 - m z^2 + C(m,2) z^4 + (m^2 - C(m+2,3)) z^6
           Compare (1 - z^2)^m     = 1 - m z^2 + C(m,2) z^4 - C(m,3) z^6!
           Wait: m^2 - C(m+2, 3) vs -C(m, 3):
             C(m+2,3) - C(m,3) = (m+2)(m+1)m/6 - m(m-1)(m-2)/6 = m(6m)/6 = m^2!!
           SO m^2 - C(m+2, 3) === -C(m, 3) IDENTICALLY!!
           THAT MEANS (1 - z^2)^m AGREES WITH 1/((1+z^2)^m (1+z^4)^m) ALL THE WAY THROUGH DEGREE 7,
           AND ONLY DIFFERS AT DEGREE 8 (WHERE Omega_a^{[4]} ENTERS)!!
  2. Fix the MAYO-2 r=13 negative-dim_W0_dp(86, 14) bug by clamping dim_W0_dp >= 0 inside F_s,
     AND verify the EXACT honest bit complexity of MAYO-2 (r=10..13) with Schur ker(Inc)!
  3. Audit UOV-Ip (n=112, m=44, o=44, v=68, q=256) and UOV-Is (n=160, m=64, o=64, v=96, q=16)
     at r = 14..22 using BOTH:
       - Alt2 + DP2 ONLY:  (1+z)^n / ((1+z^2)^m (1+z^4)^m)  [ONLY deg-2 and deg-4 contractions!],
       - Full 2-power DP:  (1+z)^n * (1 - z^2)^m            [adds deg-8 DP4, deg-16 DP8!],
     with HONEST Darboux-basis vs explicit-row-weight Wiedemann cost!
"""

import itertools
import math
import random


def poly_mul(a, b, max_deg):
    res = [0] * (max_deg + 1)
    for i, av in enumerate(a):
        if av == 0:
            continue
        for j, bv in enumerate(b):
            if i + j <= max_deg and bv != 0:
                res[i + j] += av * bv
    return res


def poly_pow_1_plus_z(n, max_deg):
    return [math.comb(n, d) if d <= n else 0 for d in range(max_deg + 1)]


def poly_inv_1_plus_zpow_m(step, m, max_deg):
    """Expansion of 1 / (1 + z^step)^m = sum_{t >= 0} (-1)^t C(m+t-1, t) z^{step*t}."""
    res = [0] * (max_deg + 1)
    t = 0
    while step * t <= max_deg:
        val = math.comb(m + t - 1, t)
        res[step * t] = val if (t % 2 == 0) else -val
        t += 1
    return res


def series_alt2(n, m, max_deg):
    return poly_mul(poly_pow_1_plus_z(n, max_deg), poly_inv_1_plus_zpow_m(2, m, max_deg), max_deg)


def series_alt2_dp2(n, m, max_deg):
    p = poly_mul(poly_pow_1_plus_z(n, max_deg), poly_inv_1_plus_zpow_m(2, m, max_deg), max_deg)
    return poly_mul(p, poly_inv_1_plus_zpow_m(4, m, max_deg), max_deg)


def series_full_dp(n, m, max_deg):
    """Exact Euler product (1+z)^n * (1 - z^2)^m = (1+z)^n / prod_{k>=0} (1 + z^{2^{k+1}})^m."""
    p = poly_pow_1_plus_z(n, max_deg)
    q = [0] * (max_deg + 1)
    for t in range(min(m, max_deg // 2) + 1):
        val = math.comb(m, t)
        q[2 * t] = val if (t % 2 == 0) else -val
    return poly_mul(p, q, max_deg)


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


def test_r6_euler_identity():
    print("--- Part A: Empirical GF(2) Verification at r = 6 (Euler Product 1/((1+z^2)^m(1+z^4)^m) == (1-z^2)^m!) ---")
    rng = random.Random(31415)
    for (v, r, m) in [(6, 6, 3), (7, 6, 3)]:
        n = v + r
        # Random generic alternating polar forms (with planted r-dim Oil subspace)
        S = [[rng.randrange(2) for _ in range(r)] for _ in range(v)]
        T = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for i in range(v):
            for j in range(r):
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

        r_subs = list(itertools.combinations(range(n), r))
        sub_idx = {J: idx for idx, J in enumerate(r_subs)}
        n_c = len(r_subs)

        alt2_rows = []
        dp2_rows = []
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
            for R in itertools.combinations(range(n), r - 4):
                R_set = set(R)
                rem = [u for u in range(n) if u not in R_set]
                mask = 0
                for q4 in itertools.combinations(rem, 4):
                    i, j, k, l = q4
                    if (P[i][j] & P[k][l]) ^ (P[i][k] & P[j][l]) ^ (P[i][l] & P[j][k]):
                        mask |= 1 << sub_idx[tuple(sorted(R + q4))]
                if mask:
                    dp2_rows.append(mask)

        rk_a = gf2_rank(alt2_rows)
        rk_ad = gf2_rank(alt2_rows + dp2_rows)
        dim_a = n_c - rk_a
        dim_ad = n_c - rk_ad
        pred_a = max(1, series_alt2(n, m, r)[r])
        pred_ad = max(1, series_alt2_dp2(n, m, r)[r])
        pred_full = max(1, series_full_dp(n, m, r)[r])
        print(
            f"  (v={v}, r={r}, m={m}, n={n:2d}) C={n_c:4d}: "
            f"Alt2 dim={dim_a:3d} (pred={pred_a:3d}) | "
            f"Alt2+DP2 dim={dim_ad:3d} (pred={pred_ad:3d}, (1-z^2)^m={pred_full:3d}) [EXACT? {dim_ad == pred_ad == pred_full}]"
        )


def test_fixed_mayo2_and_uov_ip():
    print("\n--- Part B: HONEST Clamped MAYO-2 Audit (Fixing the Negative F_0(14) Clamp Bug!) ---")
    n, m, o, v = 86, 64, 13, 73
    max_b = 8
    for r in (10, 11, 12, 13):
        np = v + r
        s_alt2 = series_alt2(np, m, r + max_b)
        s_dp2 = series_alt2_dp2(np, m, r + max_b)
        s_full = series_full_dp(np, m, r + max_b)
        print(
            f"\n  MAYO-2 r={r} (n'={np}): "
            f"W_0(Alt2)={s_alt2[r]:.2e} | W_0(Alt2+DP2)={s_dp2[r]:.2e} | W_0(Full-DP)={s_full[r]:.2e} | "
            f"raw W_0(r+1)={s_full[r+1]:.2e}"
        )
        # Properly clamped F_s: if raw W_0(deg) <= 0, then actual dim W_0(deg) = 0 (no Oil plane of dim > r)!
        def dim_Fs_clamped(series, d, s):
            total = 0
            for j in range(s + 1):
                deg = d - 2 * j
                if deg < 0:
                    break
                w_deg = max(0, series[deg])
                total += math.comb(m + j - 1, j) * w_deg
            return total

        for label, ser in [("Alt2+DP2", s_dp2), ("Full-DP", s_full)]:
            Fs = [dim_Fs_clamped(ser, r + s, s) for s in range(max_b + 1)]
            if Fs[0] <= 1:
                continue
            A = [0] * (max_b + 1)
            for j in range(max_b // 2 + 1):
                if j <= m:
                    A[2 * j] = (1 if j % 2 == 0 else -1) * math.comb(m, j)
            B = [(1 if s % 2 == 0 else -1) * Fs[s] for s in range(max_b + 1)]
            AB = poly_mul(A, B, max_b)
            nx = v + 1
            C = [math.comb(nx - 1 + j, j) for j in range(max_b + 1)]
            K_schur = poly_mul(B, C, max_b)
            H = poly_mul(AB, C, max_b)
            for b in range(1, max_b + 1):
                if H[b] <= 1:
                    cols_w0 = math.comb(nx - 1 + b, b) * Fs[0]
                    cols_schur = max(1, K_schur[b])
                    row_wt = math.comb(nx + 1, 2) if b >= 2 else (r + 1)
                    wied_w0 = math.log2(3 * row_wt) + 2 * math.log2(cols_w0)
                    strassen_schur = 2.807 * math.log2(cols_schur)
                    wied_schur_opt = math.log2(3 * row_wt) + 2 * math.log2(cols_schur)
                    print(
                        f"    [{label:8s}] b*={b}: F0=2^{math.log2(Fs[0]):4.1f}, F1=2^{math.log2(max(1,Fs[1])):4.1f} | "
                        f"cols(W_0)=2^{math.log2(cols_w0):5.1f} (Wied~2^{wied_w0:5.1f}) | "
                        f"Schur ker(Inc)=2^{math.log2(cols_schur):5.1f} (Strassen~2^{strassen_schur:5.1f}, opt-Wied~2^{wied_schur_opt:5.1f})"
                    )
                    break

    print("\n--- Part C: HONEST UOV-Ip (n=112, m=44, o=44, q=256) & UOV-Is (n=160, m=64, o=64, q=16) Divided-Power Audit ---")
    print("  Compares: (1) Alt2-only, (2) Alt2+DP2, (3) Full 2-power DP (Alt2+DP2+DP4+DP8)")
    print("  With BOTH honest explicit-row Wiedemann cost AND Darboux-factorized operator cost!")
    for name, n, m, o, target in [
        ("UOV-Ip (L1, q=256)", 112, 44, 44, 143),
        ("UOV-Is (L1, q=16)", 160, 64, 64, 143),
        ("UOV-III (L3, q=256)", 184, 72, 72, 207),
        ("UOV-V (L5, q=256)", 244, 96, 96, 272),
    ]:
        v = n - o
        print(f"\n  >>> {name}: n={n}, m={m}, o={o}, v={v} (NIST target ~{target} bits)")
        for label, fn in [("Alt2-only", series_alt2), ("Alt2+DP2", series_alt2_dp2), ("Full-DP", series_full_dp)]:
            solved_r = None
            for r in range(2, min(o, 26) + 1):
                np = v + r
                val = fn(np, m, r)[r]
                if val <= 1:
                    solved_r = r
                    break
            if solved_r is not None:
                np = v + solved_r
                cols = math.comb(np, solved_r)
                # Explicit row weight: Alt2 has C(v+2, 2), DP2 has C(v+4, 4), Full-DP Darboux operator ~ m * (np/2) * cols
                wt_alt2 = math.comb(v + 2, 2)
                wt_dp2 = math.comb(v + 4, 4)
                wt_darboux = m * (np // 2)  # applying Darboux rank-2 contractions sequentially
                # Note: block Wiedemann needs ~ 3 * (row_wt) * cols^2 field ops (for q=256, ~8x bit/gate factor vs q=16)
                wied_alt2 = math.log2(3 * wt_alt2) + 2 * math.log2(cols)
                wied_dp2_explicit = math.log2(3 * wt_dp2) + 2 * math.log2(cols)
                wied_darboux = math.log2(3 * wt_darboux) + 2 * math.log2(cols)
                print(
                    f"      [{label:9s}] SOLVES b=0 at r={solved_r:2d} (n'={np:3d}): "
                    f"C(n',r)=2^{math.log2(cols):5.1f} | "
                    f"Wied(Alt2-wt)~2^{wied_alt2:5.1f} | "
                    f"Wied(DP2-explicit-wt)~2^{wied_dp2_explicit:5.1f} | "
                    f"Wied(Darboux-op)~2^{wied_darboux:5.1f}"
                )
            else:
                print(f"      [{label:9s}] Does NOT solve at b=0 for r <= {min(o, 26)}")


def main():
    print("=" * 98)
    print("FRONT 1B DEEP-VERIFY: Euler Char-2 Divided Powers, Clamped MAYO-2 Schur, & UOV-Ip/Is/III/V")
    print("=" * 98)
    test_r6_euler_identity()
    test_fixed_mayo2_and_uov_ip()
    print("\nFRONT 1B DEEP-VERIFY DONE.")


if __name__ == "__main__":
    main()
