"""Assault 1: Koblitz & binary-curve Semaev f3 / f4 F2 tensor cut-rank experiments.

Tests whether normal-basis Frobenius cyclic transitivity (Z/nZ) or low-expansion
polynomial subspaces V = span{1, alpha, ..., alpha^(d-1)} cause sub-birthday F2
cut-rank collapse for Semaev's f3(x1, x2, xQ) = 0 and f4(x1, x2, x3, xQ) = 0
over GF(2^n). Standard library only (Python 3.9+).
"""

import random
import time

IRRED = {
    5:  0b100101,         # x^5 + x^2 + 1
    6:  0b1000011,        # x^6 + x + 1
    7:  0b10000011,       # x^7 + x + 1
    8:  0b100011011,      # x^8 + x^4 + x^3 + x + 1
    9:  0b1000010001,     # x^9 + x^4 + 1
    10: 0b10000001001,    # x^10 + x^3 + 1
}


def gf2_rank_ints(rows):
    basis = {}
    for r in rows:
        x = r
        while x:
            b = x.bit_length() - 1
            if b in basis:
                x ^= basis[b]
            else:
                basis[b] = x
                break
    return len(basis)


class GF2n:
    def __init__(self, n):
        self.n = n
        self.mod = IRRED[n]
        self.size = 1 << n
        sz = self.size
        tbl = [[0] * sz for _ in range(sz)]
        for a in range(sz):
            for b in range(a, sz):
                p = self._mul(a, b)
                tbl[a][b] = p
                tbl[b][a] = p
        self.mul_tbl = tbl
        self.sq_tbl = [tbl[a][a] for a in range(sz)]

    def _mul(self, a, b):
        res = 0
        m = self.mod
        hi = 1 << self.n
        while b:
            if b & 1:
                res ^= a
            a <<= 1
            if a & hi:
                a ^= m
            b >>= 1
        return res

    def mul(self, a, b):
        return self.mul_tbl[a][b]

    def sq(self, a):
        return self.sq_tbl[a]

    def find_normal_basis(self):
        for beta in range(1, self.size):
            vecs = []
            cur = beta
            for _ in range(self.n):
                vecs.append(cur)
                cur = self.sq(cur)
            if gf2_rank_ints(vecs) == self.n:
                return vecs
        raise RuntimeError("No normal basis found")

    def basis_to_std_matrix(self, basis):
        out = [0] * self.size
        for mask in range(1, self.size):
            lsb = mask & -mask
            idx = lsb.bit_length() - 1
            out[mask] = out[mask ^ lsb] ^ basis[idx]
        return out


def semaev_f3(F, x1, x2, x3, b=1):
    s1, s2, s3 = F.sq(x1), F.sq(x2), F.sq(x3)
    return F.mul(s1, s2) ^ F.mul(s1, s3) ^ F.mul(s2, s3) ^ F.mul(F.mul(x1, x2), x3) ^ b


def build_subspaces(F, d, nb_vecs):
    poly_basis = [1 << i for i in range(d)]
    nb_basis = nb_vecs[:d]
    rng = random.Random(42 + F.n * 100 + d)
    rand_basis = []
    while len(rand_basis) < d:
        v = rng.randrange(1, F.size)
        if gf2_rank_ints(rand_basis + [v]) > len(rand_basis):
            rand_basis.append(v)

    def span_of(bs):
        elems = [0]
        for v in bs:
            elems += [e ^ v for e in elems]
        return elems

    return {
        "poly_window": (poly_basis, span_of(poly_basis)),
        "normal_window": (nb_basis, span_of(nb_basis)),
        "random_V": (rand_basis, span_of(rand_basis)),
    }


def prod_subspace_dim(F, V):
    return gf2_rank_ints([F.mul(u, v) for i, u in enumerate(V) for v in V[i:]])


def run_f3_cut_ranks():
    print("=" * 80)
    print("PART A: Semaev f3(x1, x2, xQ) = 0 on Koblitz curves (b = 1) over GF(2^n)")
    print("=" * 80)
    for n in [6, 7, 8, 9, 10]:
        F = GF2n(n)
        nb = F.find_normal_basis()
        nb_to_std = F.basis_to_std_matrix(nb)
        d = (n + 1) // 2
        subspaces = build_subspaces(F, d, nb)
        print(f"\n--- n={n} (2^n={F.size}), d={d} (|V|={1<<d}, pairs={(1<<d)*((1<<d)+1)//2}) ---")
        for name, (_, V) in subspaces.items():
            vv_dim = prod_subspace_dim(F, V)
            rows_x12_vs_xQ = []
            xQ_orbits = [0] * F.size
            for i1, x1 in enumerate(V):
                for i2 in range(i1, len(V)):
                    x2 = V[i2]
                    mask = 0
                    for xQ in range(F.size):
                        if semaev_f3(F, x1, x2, xQ, 1) == 0:
                            mask |= (1 << xQ)
                            xQ_orbits[xQ] += 1
                    if mask:
                        rows_x12_vs_xQ.append(mask)
            r_12_Q = gf2_rank_ints(rows_x12_vs_xQ)
            half = n // 2
            hi_bits = n - half
            rows_split_std, rows_split_nb = [], []
            for x1 in V:
                for q_lo in range(1 << half):
                    m_std = m_nb = 0
                    for i2, x2 in enumerate(V):
                        for q_hi in range(1 << hi_bits):
                            col = (i2 << hi_bits) | q_hi
                            if semaev_f3(F, x1, x2, q_lo | (q_hi << half), 1) == 0:
                                m_std |= (1 << col)
                            if semaev_f3(F, x1, x2, nb_to_std[q_lo | (q_hi << half)], 1) == 0:
                                m_nb |= (1 << col)
                    if m_std:
                        rows_split_std.append(m_std)
                    if m_nb:
                        rows_split_nb.append(m_nb)
            r_std = gf2_rank_ints(rows_split_std)
            r_nb = gf2_rank_ints(rows_split_nb)
            max_split = min((1 << d) * (1 << half), (1 << d) * (1 << hi_bits))
            decomp = sum(1 for c in xQ_orbits if c > 0)
            k1 = sum(1 for c in xQ_orbits if c == 1)
            print(f"  {name:14s}: dim(V*V)={vv_dim:2d}/{n} | rk(x1,x2|xQ)={r_12_Q:4d}/{F.size} | "
                  f"rk_split_std={r_std:4d}/{max_split} | rk_split_nb={r_nb:4d}/{max_split} | "
                  f"decomp={decomp}/{F.size} (k=1:{k1}, max_k:{max(xQ_orbits)})")


def run_f4_y_cut_ranks():
    print("\n" + "=" * 80)
    print("PART B: Semaev f4 tree (x1,x2) --y--> (x3,xQ): actual cut rank vs active pairs")
    print("=" * 80)
    for n in [6, 7, 8, 9]:
        F = GF2n(n)
        nb = F.find_normal_basis()
        d = max(2, (n + 2) // 3)
        subspaces = build_subspaces(F, d, nb)
        print(f"\n--- n={n} (2^n={F.size}), m=3, d={d} (|V|={1<<d}) ---")
        for name, (_, V) in subspaces.items():
            vv_dim = prod_subspace_dim(F, V)
            y_reachable = set()
            pair_to_ys = []
            for i1, x1 in enumerate(V):
                for i2 in range(i1, len(V)):
                    ys = [y for y in range(F.size) if semaev_f3(F, x1, V[i2], y, 1) == 0]
                    if ys:
                        pair_to_ys.append(ys)
                        y_reachable.update(ys)
            y_col_mask = {}
            for y in y_reachable:
                m = 0
                for i3, x3 in enumerate(V):
                    base_col = i3 * F.size
                    for xQ in range(F.size):
                        if semaev_f3(F, y, x3, xQ, 1) == 0:
                            m |= (1 << (base_col + xQ))
                y_col_mask[y] = m
            rows_or, rows_xor = [], []
            for ys in pair_to_ys:
                mor = mxor = 0
                for y in ys:
                    mor |= y_col_mask[y]
                    mxor ^= y_col_mask[y]
                if mor:
                    rows_or.append(mor)
                if mxor:
                    rows_xor.append(mxor)
            rk_or = gf2_rank_ints(rows_or)
            rk_xor = gf2_rank_ints(rows_xor)
            assert rk_or >= int(0.9 * len(pair_to_ys))
            print(f"  {name:14s}: dim(V*V)={vv_dim:2d}/{n} | active_pairs={len(pair_to_ys):3d} | "
                  f"|reachable_y|={len(y_reachable):3d}/{F.size} | rk_OR={rk_or:3d} | rk_XOR={rk_xor:3d}")


def run_projected_ranks():
    print("\n" + "=" * 80)
    print("PART C: Projected 2-decomposability predicate P(xQ) cut rank")
    print("=" * 80)
    for n, d in [(5, 2), (6, 2), (6, 3)]:
        F = GF2n(n)
        nb = F.find_normal_basis()
        nb_to_std = F.basis_to_std_matrix(nb)
        V = [0]
        for v in nb[:d]:
            V += [e ^ v for e in V]
        P = [0] * F.size
        orbits = [0] * F.size
        for i1, x1 in enumerate(V):
            for i2, x2 in enumerate(V):
                for xQ in range(F.size):
                    if semaev_f3(F, x1, x2, xQ, 1) == 0:
                        P[xQ] = 1
                        if i1 <= i2:
                            orbits[xQ] += 1
        half = n // 2
        rows_s, rows_n = [], []
        for lo in range(1 << half):
            ms = mn = 0
            for hi in range(1 << (n - half)):
                if P[lo | (hi << half)]:
                    ms |= (1 << hi)
                if P[nb_to_std[lo | (hi << half)]]:
                    mn |= (1 << hi)
            if ms:
                rows_s.append(ms)
            if mn:
                rows_n.append(mn)
        max_r = min(1 << half, 1 << (n - half))
        print(f"  n={n}, d={d}: |P|=1 on {sum(P)}/{F.size} (max_orbits={max(orbits)}) | "
              f"P(xQ) cut rank: std={gf2_rank_ints(rows_s)}/{max_r}, normal={gf2_rank_ints(rows_n)}/{max_r}")


def main():
    t0 = time.time()
    run_f3_cut_ranks()
    run_f4_y_cut_ranks()
    run_projected_ranks()
    print(f"\nAssault 1 PASSED in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
