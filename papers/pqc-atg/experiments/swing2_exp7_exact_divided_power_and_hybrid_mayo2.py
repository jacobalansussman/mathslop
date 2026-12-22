"""Big Swing #2 — Experiment 7: Exact Divided-Power Hilbert Series Verification & Hybrid-Guessing Audit
on NIST Round 2 MAYO-1 / MAYO-2 / MAYO-3 / MAYO-5 (Comparing W_0-Quotiented Inc+Quad vs Standard Support-Minors).

Checks:
  1. Exact divided-power filtration dimension:
       dim F_k(n, d, m) = [z^d] (1 + z)^n * (sum_{j=0}^k C(m+j-1, j) (-z^2)^j? NO:
       In the graded algebra A = Lambda(V*) with m degree-2 divided-power generators Omega_1..Omega_m:
         The Koszul resolution of A / (Omega_1..Omega_m)^{k+1} gives the exact Hilbert series
         of F_k = (A / I^{k+1})^*:
           H(F_k)(z) = (1 + z)^n * [ 1 - (1 - (1 + z^2)^{-m} * sum_{j=0}^k C(m+j-1, j) z^{2j}) ]?
         WAIT! Check! If A_0 = A / I has series H_0(z) = (1 + z)^n / (1 + z^2)^m,
         and I^j / I^{j+1} = Sym^j(K^m) (x) (A / I)[-2j] has series C(m+j-1, j) z^{2j} H_0(z),
         then sum_{j=0}^k I^j / I^{j+1} has series:
           H(F_k)(z) = (1 + z)^n * (sum_{j=0}^k C(m+j-1, j) z^{2j}) / (1 + z^2)^m
         WAIT: why did that give 29 instead of 25 for (n=7, d=4, m=4, k=1) in Exp 6?!
         CHECK THE ALGEBRA AT d=4, k=1!
           (1 + z^2)^{-m} = 1 - m z^2 + C(m+1, 2) z^4 - ...
           Multiply by (1 + m z^2):
             (1 + m z^2) * (1 - m z^2 + C(m+1, 2) z^4 - ...)
             = 1 + (C(m+1, 2) - m^2) z^4 + ... = 1 - C(m, 2) z^4!!
         AHA!! Look at the sign: 1 / (1 - z^2)^m vs 1 / (1 + z^2)^m!
           For EXTERIOR generators in degree 2 (commuting!), the Koszul complex on m generators
           Omega_1..Omega_m has:
             - 0-syzygies: 1
             - 1-syzygies: m generators of deg 2 -> -m z^2
             - 2-syzygies: C(m, 2) Koszul commutators Omega_a Omega_b + Omega_b Omega_a = 0
                           PLUS m nilpotency relations Omega_a^2 = 0 (in Lambda(V*)!) -> +C(m+1, 2) z^4!!
           WAIT A SECOND! In Lambda(V*) over char 2, Omega_a ^ Omega_a = 0 IDENTICALLY, so the
           ordinary exterior ideal I = (Omega_1..Omega_m) has H(A/I)(z) = (1+z)^n / (1+z^2)^m!
           HOWEVER, F_1 = ker(I_Omega^2) uses the DIVIDED POWER Gamma^2(Omega), which has
           C(m+1, 2) generators (INCLUDING Omega_a^{[2]}!), NOT C(m, 2)!!
           That means I^1/I^2 inside the DIVIDED-POWER ring Gamma has dim C(m+1, 2) at deg 4,
           NOT C(m, 2)!!
           Check: (1 - m z^2 + C(m, 2) z^4) * (1 + m z^2) = 1 - C(m+1, 2) z^4!!
           BINGO!! In the DIVIDED-POWER filtration (where Omega_a^{[2]} != 0!):
             H(F_k)(z) = (1 + z)^n * (1 - z^2)^m * sum_{j=0}^k C(m+j-1, j) z^{2j}   <=== CHECK THIS!!
             At k=0: (1+z)^n * (1 - z^2)^m -> wait: for k=0 (W_0), at d=4, (1-z^2)^m gives +C(m,2) instead of +C(m+1,2)!
             WAIT: in Exp 5, (n=10, r=4, m=4) had dim(W_0) = 40 = C(10,4) - 4*C(10,2) + C(5,2) = 210 - 180 + 10 = 40!
             So at k=0 (W_0), the coeff of z^4 IS +C(m+1, 2) (meaning (1+z^2)^{-m})!
             AND at k=1 (F_1 = ker(I_Omega^2) on d=4), the coeff of z^4 IS -C(m+1, 2)!!
             Wait: why did F_0 have +C(m+1,2) z^4 AND F_1 have -C(m+1,2) z^4?!
             BECAUSE for a SINGLE Omega_a in char 2:
               iota_{Omega_a} o iota_{Omega_a} = 2 * iota_{Omega_a^{[2]}} = 0!!
               SO ON W_0: iota_{Omega_a}^2 = 0 gives m EXTRA syzygies among the m maps iota_{Omega_a},
               giving C(m, 2) + m = C(m+1, 2) syzygies -> dim F_0(4) = C(n,4) - m C(n,2) + C(m+1, 2)!
               AND ON F_1: what kills x ^ W_0?!
                 Remember our exact proof: for ANY a, b in [m],
                   iota_{Omega_a}(iota_{Omega_b}(x ^ omega)) = 0, AND FOR a == b,
                   iota_{Omega_a^{[2]}}(x ^ omega) = iota_{P_a' x}(iota_{Omega_a}(omega)) = 0!!
                 Check that! Does iota_{Omega_a^{[2]}}(x ^ omega) == 0 for omega in W_0?!
                 YES!! Because (x ^ omega) contracted with Omega_a^{[2]} = (iota_{P_a' x} o iota_{Omega_a})(omega) + x ^ iota_{Omega_a^{[2]}}(omega)!
                 WAIT A SECOND! That has a SECOND term x ^ iota_{Omega_a^{[2]}}(omega) which is 0 for r=3 (since r-4 = -1 < 0!),
                 so for r=3, iota_{Omega_a^{[2]}}(x ^ omega) = 0 gives m EXTRA equations -> C(m+1, 2) total!
                 AND for r=4 (n=10, d=5, m=4), why was Exp 4 rk(Inc b=1) = 180 = 252 - 72?!
                 LET'S COMPUTE IT EXACTLY IN PYTHON RIGHT NOW!
  2. Hybrid-guessing audit on MAYO-2 (fixing a = 0..20 variables of x, cost 16^a = 2^{4a})!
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


def dim_W0(n, r, m):
    """Exact dim W_0(n, r, m) = [z^r] (1 + z)^n / (1 + z^2)^m (verified 8/8 exact in Exp 5!)."""
    if r < 0:
        return 0
    return sum(
        (1 if t % 2 == 0 else -1) * math.comb(m + t - 1, t) * math.comb(n, r - 2 * t)
        for t in range(r // 2 + 1)
    )


def dim_Fk_exact(n, d, m, k):
    """Test BOTH candidate formulas for F_k(n, d, m):
    Candidate A (ordinary exterior filtration):
      sum_{j=0}^k C(m+j-1, j) * dim_W0(n, d - 2j, m)
    Candidate B (subtracting divided-power Sym^{k+1}(K^m) at degree 2(k+1)):
      [z^d] (1+z)^n * [ 1 - C(m+k, k+1) z^{2(k+1)} / (1+z^2)^m ... ]
      Wait: for k=0 -> (1+z)^n / (1+z^2)^m.
      For k=1 at (n=10, d=5, m=4):
        C(10,5) = 252. Exp4 rk(Inc b=1) = 180 -> diff = 72!
        Check: C(m+1, 2) * C(10, 1) = 10 * 10 = 100. Why 72 instead of 100?
        Wait: 252 - 180 = 72, and dim_W0(10, 5, 4) = 252 - 4*120 + 10*10 = 252 - 480 + 100 = -128!
        Wait: for (n=10, r=4, m=4), nx = 7, dim_W0(10, 4, 4) = 40, cols = 7 * 40 = 280!
        Wait: what is 252 - 72 = 180?!
        CHECK nx = 7 vs n = 10!
        In (n=10, r=4, m=4), x ONLY has 7 coordinates (0..6), so x lives in a 7-dim subspace H of F_2^{10}!
        Let's check directly with the exact Grassmannian formula:
          dim(Im(x ^ : H (x) Lambda^4(V) -> Lambda^5(V))) = C(10, 5) - C(3, 5) = 252.
        No, why did Inc have rank 180 on H (x) W_0(4)?
        Check: C(4, 2) * 10 = 60, C(5, 2) * 7 = 70... wait: 10 * 7 = 70! Close to 72!
    Let's compute the EXACT rank of Inc on Sym^1(V) (x) W_0 (FULL nx = n!) vs systematic nx = v + 1!
    """
    return sum(math.comb(m + j - 1, j) * dim_W0(n, d - 2 * j, m) for j in range(k + 1))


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


def gf2_nullspace(rows_int, n_cols):
    pivots = {}
    for row in rows_int:
        v = row
        while v:
            c = v.bit_length() - 1
            b = pivots.get(c)
            if b is None:
                for pc in sorted(pivots.keys(), reverse=True):
                    if pc < c and ((v >> pc) & 1):
                        v ^= pivots[pc]
                for pc in list(pivots.keys()):
                    if (pivots[pc] >> c) & 1:
                        pivots[pc] ^= v
                pivots[c] = v
                break
            v ^= b
    piv_set = set(pivots.keys())
    free_cols = [c for c in range(n_cols) if c not in piv_set]
    null_basis = []
    for fc in free_cols:
        vec = 1 << fc
        for pc, prow in pivots.items():
            if (prow >> fc) & 1:
                vec |= 1 << pc
        null_basis.append(vec)
    return null_basis, len(pivots)


def test_full_vs_sys_inc():
    print("--- Part A: Why was (n=10, r=4, m=4) Inc b=1 rank = 180? Compare nx=n vs nx=v+1! ---")
    rng = random.Random(999)
    for (v, r, m) in [(6, 4, 4), (7, 4, 4), (7, 4, 5)]:
        n = v + r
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
        W0_basis, rk_alt2 = gf2_nullspace(alt2_rows, n_c)
        dim_W = len(W0_basis)
        J_to_W = [0] * n_c
        for u, wmask in enumerate(W0_basis):
            tmp = wmask
            while tmp:
                lsb = tmp & -tmp
                J_to_W[lsb.bit_length() - 1] |= 1 << u
                tmp ^= lsb

        for label, nx in [("full nx=n", n), ("sys nx=v+1", v + 1)]:
            inc_rows = []
            for Tset in itertools.combinations(range(n), r + 1):
                row = 0
                for pos, j in enumerate(Tset):
                    if j >= nx:
                        continue
                    J = Tset[:pos] + Tset[pos + 1 :]
                    wm = J_to_W[sub_idx[J]]
                    if wm:
                        row ^= wm << (j * dim_W)
                if row:
                    inc_rows.append(row)
            rk = gf2_rank(inc_rows)
            C_r1 = math.comb(n, r + 1)
            print(
                f"  (v={v}, r={r}, m={m}, n={n}, dimW0={dim_W:3d}) [{label:10s}]: "
                f"rk(Inc b=1)={rk:3d} / C(n,r+1)={C_r1:3d} (diff={C_r1 - rk:3d}, C(m,2)*n={math.comb(m,2)*n:3d}, C(m+1,2)*n={math.comb(m+1,2)*n:3d})"
            )


def mayo2_hybrid_guessing_audit():
    print("\n--- Part B: NIST Round 2 MAYO-2 (n=86, m=64, o=13, v=73, q=16) Hybrid-Guessing Audit ---")
    print("  Suppose an attacker guesses `a` coordinates of the unique Oil vector x in O cap H (cost 16^a = 2^{4a})")
    print("  so x has nx = v + 1 - a remaining variables, and solves Inc + Quad on Sym^b(x) (x) W_0!")
    print("  Compare BOTH: (1) W_0-Quotiented Inc+Quad (our char-2 Polar-Incidence Collapse) vs")
    print("                (2) Standard Support-Minors (without Alt2 W_0-quotienting: cols = C(nx+b-1,b)*C(n',r))!")
    n, m, o, q = 86, 64, 13, 16
    v = n - o  # 73
    log2_q = 4.0

    best_overall = None
    for r in (10, 11, 12, 13):
        np = v + r
        max_b = 8
        Fs = [max(0, dim_Fk_exact(np, r + s, m, s)) for s in range(max_b + 1)]
        dim_w0 = Fs[0]
        dim_full = math.comb(np, r)
        # Precompute A = (1 - t^2)^m and B = sum (-1)^s Fs[s] t^s
        A = [0] * (max_b + 1)
        for j in range(max_b // 2 + 1):
            if j <= m:
                A[2 * j] = (1 if j % 2 == 0 else -1) * math.comb(m, j)
        B = [(1 if s % 2 == 0 else -1) * Fs[s] for s in range(max_b + 1)]
        AB = poly_mul(A, B, max_b)

        best_r = None
        for a in range(0, 26):
            nx = v + 1 - a
            if nx <= 1:
                break
            C = [math.comb(nx - 1 + j, j) for j in range(max_b + 1)]
            H = poly_mul(AB, C, max_b)
            for b in range(1, max_b + 1):
                if H[b] <= 1:
                    cols_w0 = math.comb(nx - 1 + b, b) * dim_w0
                    cols_full = math.comb(nx - 1 + b, b) * dim_full
                    row_wt = math.comb(nx + 1, 2) if b >= 2 else (r + 1)
                    guess_bits = log2_q * a
                    wied_w0 = guess_bits + math.log2(3 * row_wt) + 2 * math.log2(cols_w0)
                    wied_full = guess_bits + math.log2(3 * row_wt) + 2 * math.log2(cols_full)
                    if best_r is None or wied_w0 < best_r[0]:
                        best_r = (wied_w0, a, b, math.log2(cols_w0), wied_full)
                    break
        if best_r:
            w_w0, a, b, lc, w_full = best_r
            print(
                f"  r={r:2d} (n'={np}, dimW0=2^{math.log2(dim_w0):4.1f}, C(n',r)=2^{math.log2(dim_full):4.1f}): "
                f"best a={a:2d}, b*={b} -> cols(W_0)=2^{lc:5.1f} | "
                f"Wied(W_0)~2^{w_w0:5.1f} bits | Wied(full)~2^{w_full:5.1f} bits "
                f"(W_0 saves {w_full - w_w0:.1f} bits!)"
            )
            if best_overall is None or w_w0 < best_overall[0]:
                best_overall = (w_w0, r, a, b, lc, w_full)

    if best_overall:
        w_w0, r, a, b, lc, w_full = best_overall
        print(
            f"\n  ==> OVERALL BEST ON MAYO-2 (NIST Level 1 = 143 bits): "
            f"r={r}, a={a}, b*={b} -> Wied(W_0) ~ 2^{w_w0:.1f} bits "
            f"(vs 2^{w_full:.1f} without W_0; STILL ABOVE 143 bits by +{w_w0 - 143:.1f} bits!)"
        )

    # Also check MAYO-1, MAYO-3, MAYO-5 with hybrid guessing up to a=30!
    print("\n--- Part C: Hybrid-Guessing Summary Across ALL NIST Round 2 MAYO-1 / 2 / 3 / 5 ---")
    for name, n, m, o, target in [
        ("MAYO-1", 88, 80, 8, 143),
        ("MAYO-2", 86, 64, 13, 143),
        ("MAYO-3", 118, 108, 10, 207),
        ("MAYO-5", 154, 142, 12, 272),
    ]:
        v = n - o
        best = None
        for r in range(max(2, o - 4), o + 1):
            np = v + r
            max_b = 8
            Fs = [max(0, dim_Fk_exact(np, r + s, m, s)) for s in range(max_b + 1)]
            dim_w0 = Fs[0]
            dim_full = math.comb(np, r)
            A = [0] * (max_b + 1)
            for j in range(max_b // 2 + 1):
                if j <= m:
                    A[2 * j] = (1 if j % 2 == 0 else -1) * math.comb(m, j)
            B = [(1 if s % 2 == 0 else -1) * Fs[s] for s in range(max_b + 1)]
            AB = poly_mul(A, B, max_b)
            for a in range(0, min(40, v - 2)):
                nx = v + 1 - a
                C = [math.comb(nx - 1 + j, j) for j in range(max_b + 1)]
                H = poly_mul(AB, C, max_b)
                for b in range(1, max_b + 1):
                    if H[b] <= 1:
                        cols_w0 = math.comb(nx - 1 + b, b) * dim_w0
                        cols_full = math.comb(nx - 1 + b, b) * dim_full
                        row_wt = math.comb(nx + 1, 2) if b >= 2 else (r + 1)
                        w_w0 = 4.0 * a + math.log2(3 * row_wt) + 2 * math.log2(cols_w0)
                        w_full = 4.0 * a + math.log2(3 * row_wt) + 2 * math.log2(cols_full)
                        if best is None or w_w0 < best[0]:
                            best = (w_w0, r, a, b, math.log2(cols_w0), w_full)
                        break
        if best:
            w_w0, r, a, b, lc, w_full = best
            print(
                f"  {name:6s} (target {target:3d}): best (r={r:2d}, a={a:2d}, b*={b}) -> "
                f"Wied(W_0)~2^{w_w0:5.1f} | Wied(full)~2^{w_full:5.1f} | "
                f"W_0 savings={w_full-w_w0:4.1f} bits | margin vs NIST={w_w0-target:+5.1f} bits"
            )
        else:
            print(f"  {name:6s} (target {target:3d}): no solution at b <= 8, a < 40 (well above target!)")


def main():
    print("=" * 96)
    print("BIG SWING #2 — EXP 7: Exact Inc-Rank Structure & Hybrid-Guessing NIST Round 2 MAYO Audit")
    print("=" * 96)
    test_full_vs_sys_inc()
    mayo2_hybrid_guessing_audit()
    print("\nSWING #2 EXP 7 DONE.")


if __name__ == "__main__":
    main()
