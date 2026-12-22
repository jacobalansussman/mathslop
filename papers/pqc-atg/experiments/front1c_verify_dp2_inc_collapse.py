"""Front 1C Critical Check: Empirical Verification of `K_schur` (Inc-only on W_0^{DP}) at b = 1, 2, 3
when dim W_0^{DP}(r) > 1 and dim W_0^{DP}(r+1) = 0 — Testing Whether MAYO-2 r=13 b*=4 Truly Holds!

CRITICAL SCIENTIFIC CHECK:
In Front 1B, our clamped F_s formula predicted that for MAYO-2 (n=86, m=64, o=13) at r=13:
  - dim W_0^{DP}(86, 13) = 2^{44.7}, while raw W_0^{DP}(86, 14) < 0 (so actual dim W_0^{DP}(86, 14) = 0!),
  - and `K_schur[b]` (pure Inc on Sym^b(x) (x) W_0^{DP}, ZERO Quad equations!) dropped <= 1 at b = 4!
BEFORE claiming anything about MAYO-2 at b = 4, we MUST test the EXACT `K_schur[b]` formula against
ACTUAL empirical GF(2) ranks at b = 1, 2, 3 on small planted instances in the EXACT same regime
(dim W_0^{DP}(r) > 1, dim W_0^{DP}(r+1) = 0)!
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


def gen_uov_gf2(v, o, m, rng):
    n = v + o
    S = [[rng.randrange(2) for _ in range(o)] for _ in range(v)]
    T = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for i in range(v):
        for j in range(o):
            T[i][v + j] = S[i][j]
    Tt = [[T[j][i] for j in range(n)] for i in range(n)]
    Q_forms, P_polars = [], []
    for _ in range(m):
        C = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                if i >= v and j >= v:
                    continue
                C[i][j] = rng.randrange(2)
        CT = [[sum(C[i][t] * T[t][j] for t in range(n)) & 1 for j in range(n)] for i in range(n)]
        M = [[sum(Tt[i][t] * CT[t][j] for t in range(n)) & 1 for j in range(n)] for i in range(n)]
        Q = [[0] * n for _ in range(n)]
        for i in range(n):
            Q[i][i] = M[i][i]
            for j in range(i + 1, n):
                Q[i][j] = M[i][j] ^ M[j][i]
        P = [[Q[i][j] ^ Q[j][i] for j in range(n)] for i in range(n)]
        Q_forms.append(Q)
        P_polars.append(P)
    return Q_forms, P_polars


def build_W0_dp(P_polars, n, r):
    r_subs = list(itertools.combinations(range(n), r))
    sub_idx = {J: idx for idx, J in enumerate(r_subs)}
    rows = []
    for P in P_polars:
        for R in itertools.combinations(range(n), r - 2):
            Rs = set(R)
            mask = 0
            for i in range(n):
                if i in Rs:
                    continue
                for j in range(i + 1, n):
                    if j in Rs:
                        continue
                    if P[i][j]:
                        mask |= 1 << sub_idx[tuple(sorted(R + (i, j)))]
            if mask:
                rows.append(mask)
        if r >= 4:
            for R in itertools.combinations(range(n), r - 4):
                Rs = set(R)
                rem = [u for u in range(n) if u not in Rs]
                mask = 0
                for q4 in itertools.combinations(rem, 4):
                    i, j, k, l = q4
                    if (P[i][j] & P[k][l]) ^ (P[i][k] & P[j][l]) ^ (P[i][l] & P[j][k]):
                        mask |= 1 << sub_idx[tuple(sorted(R + q4))]
                if mask:
                    rows.append(mask)
    W0, rk = gf2_nullspace(rows, len(r_subs))
    return W0, r_subs, sub_idx


def test_inc_and_quad_on_W0dp(v, r, m, seed=101):
    n = v + r
    nx = v + 1
    rng = random.Random(seed)
    Q_forms, P_polars = gen_uov_gf2(v, r, m, rng)
    W0, r_subs, sub_idx = build_W0_dp(P_polars, n, r)
    W0_next, _, _ = build_W0_dp(P_polars, n, r + 1)
    dim_W = len(W0)
    print(
        f"\n(v={v}, r={r}, m={m}, n={n}, nx={nx}): "
        f"dim W_0^DP(r)={dim_W}, dim W_0^DP(r+1)={len(W0_next)}"
    )
    if dim_W <= 1:
        return

    n_c = len(r_subs)
    J_to_W = [0] * n_c
    for u, wm in enumerate(W0):
        tmp = wm
        while tmp:
            lsb = tmp & -tmp
            J_to_W[lsb.bit_length() - 1] |= 1 << u
            tmp ^= lsb

    for b in (1, 2, 3):
        mons_b = list(itertools.combinations_with_replacement(range(nx), b))
        m_idx = {mon: idx for idx, mon in enumerate(mons_b)}
        cols = len(mons_b) * dim_W
        if cols > 3500:
            break
        mons_bm1 = list(itertools.combinations_with_replacement(range(nx), b - 1))
        mons_bm2 = list(itertools.combinations_with_replacement(range(nx), b - 2)) if b >= 2 else []

        inc_rows = []
        for T in itertools.combinations(range(n), r + 1):
            nz = []
            for pos, j in enumerate(T):
                if j >= nx:
                    continue
                wm = J_to_W[sub_idx[T[:pos] + T[pos + 1 :]]]
                if wm:
                    nz.append((j, wm))
            if not nz:
                continue
            for m0 in mons_bm1:
                row = 0
                for j, wm in nz:
                    row ^= wm << (m_idx[tuple(sorted(m0 + (j,)))] * dim_W)
                if row:
                    inc_rows.append(row)

        quad_rows = []
        if b >= 2:
            for Q in Q_forms:
                q_terms = [(i, j) for i in range(nx) for j in range(i, nx) if Q[i][j]]
                for m0 in mons_bm2:
                    mset = set()
                    for i, j in q_terms:
                        mi = m_idx[tuple(sorted(m0 + (i, j)))]
                        if mi in mset:
                            mset.remove(mi)
                        else:
                            mset.add(mi)
                    for u in range(dim_W):
                        row = 0
                        for mi in mset:
                            row |= 1 << (mi * dim_W + u)
                        if row:
                            quad_rows.append(row)

        rk_inc = gf2_rank(inc_rows)
        rk_iq = gf2_rank(inc_rows + quad_rows) if b >= 2 else rk_inc
        print(
            f"  b={b} cols={cols:4d}: Inc rk={rk_inc:4d} (Inc-only corank={cols-rk_inc:4d}) | "
            f"Inc+Quad rk={rk_iq:4d} (corank={cols-rk_iq:4d})"
            + (" <== INC-ONLY SOLVED!!" if cols - rk_inc == 1 else (" <== INC+QUAD SOLVED!!" if cols - rk_iq == 1 else ""))
        )
        if cols - rk_inc == 1:
            break


def main():
    print("=" * 94)
    print("FRONT 1C CRITICAL CHECK: Does Inc-only on W_0^DP solve when dim W_0^DP(r+1) == 0?")
    print("=" * 94)
    # Test regimes where dim W_0^DP(r) > 1 AND dim W_0^DP(r+1) == 0 (just like MAYO-2 r=13!)
    for idx, (v, r, m) in enumerate([
        (6, 4, 4),  # W0^DP(4)=36, W0^DP(5)=0!
        (7, 4, 5),  # W0^DP(4)=65, W0^DP(5)=0!
        (7, 4, 6),  # W0^DP(4)=15, W0^DP(5)=0!
        (6, 3, 6),  # W0^DP(3)=30, W0^DP(4)=0!
    ]):
        test_inc_and_quad_on_W0dp(v, r, m, seed=600 + idx)
    print("\nFRONT 1C CHECK DONE.")


if __name__ == "__main__":
    main()
