"""Assault 3: Weakening operators on low-Hamming-weight ECDLP, CM curves,
and biased-nonce ECDSA / Hidden Number Problem (HNP).

Tests whether non-homomorphic coordinate/Legendre/CM-orbit weakening predicates
produce low F2 cut rank across balanced scalar-bit splits, and measures the
single-sample F2 cut rank of HNP inequalities. Standard library only (Python 3.9+).
"""

import random
import time


class EC:
    def __init__(self, p, a, b):
        self.p = p
        self.a = a % p
        self.b = b % p

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        p = self.p
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1 + self.a) * pow(2 * y1, -1, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k, P):
        R, A = None, P
        while k > 0:
            if k & 1:
                R = self.add(R, A)
            A = self.add(A, A)
            k >>= 1
        return R

    def all_points(self):
        p = self.p
        pts = [None]
        sq = {}
        for y in range(p):
            sq.setdefault((y * y) % p, []).append(y)
        for x in range(p):
            rhs = (x * x * x + self.a * x + self.b) % p
            for y in sq.get(rhs, []):
                pts.append((x, y))
        return pts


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


def part_3a_low_weight_ecdlp_weakening():
    print("=" * 80)
    print("PART 3A: Weakening Operators on Low-Hamming-Weight ECDLP (Generic vs CM)")
    print("=" * 80)
    curves = [
        ("Generic p=127", 127, 1, 3),
        ("CM j=0 (secp-family) p=127", 127, 0, 7),
        ("CM j=1728 p=101", 101, -1, 0),
        ("Generic p=251", 251, 1, 5),
        ("CM j=0 (secp-family) p=223", 223, 0, 7),
    ]
    for label, p, a, b in curves:
        E = EC(p, a, b)
        pts = E.all_points()
        P, ordP = None, 0
        for cand in pts[1:20]:
            o, cur = 1, cand
            while cur is not None:
                cur = E.add(cur, cand)
                o += 1
            if o > ordP:
                ordP, P = o, cand
        m = min(10, ordP.bit_length())
        half = m // 2
        basis_pts = [E.mul(1 << i, P) for i in range(m)]
        L_sums = [None] * (1 << half)
        for mask in range(1, 1 << half):
            lsb = mask & -mask
            L_sums[mask] = E.add(L_sums[mask ^ lsb], basis_pts[lsb.bit_length() - 1])
        R_sums = [None] * (1 << (m - half))
        for mask in range(1, 1 << (m - half)):
            lsb = mask & -mask
            R_sums[mask] = E.add(R_sums[mask ^ lsb], basis_pts[half + lsb.bit_length() - 1])

        def rank_of_pred(pred_fn):
            rows = []
            for xl in range(1 << half):
                rm = 0
                Lp = L_sums[xl]
                for xr in range(1 << (m - half)):
                    if pred_fn(E.add(Lp, R_sums[xr])):
                        rm |= (1 << xr)
                if rm:
                    rows.append(rm)
            return gf2_rank_ints(rows)

        rk_lsb_x = rank_of_pred(lambda S: 0 if S is None else (S[0] & 1))
        rk_top_x = rank_of_pred(lambda S: 0 if S is None else (1 if S[0] < p // 2 else 0))
        rk_leg_x = rank_of_pred(lambda S: 0 if (S is None or S[0] == 0) else (1 if pow(S[0], (p - 1) // 2, p) == 1 else 0))
        rk_cm6   = rank_of_pred(lambda S: 0 if S is None else (pow(S[0], 3, p) & 1))
        rk_cm4   = rank_of_pred(lambda S: 0 if S is None else (pow(S[0], 2, p) & 1))
        rk_neg   = rank_of_pred(lambda S: 0 if S is None else (1 if S[1] < p // 2 else 0))
        max_rk = min(1 << half, 1 << (m - half))
        L_wt2 = [L_sums[x] for x in range(1 << half) if bin(x).count("1") <= 2]
        print(f"  {label:28s} (|E|={len(pts):3d}, ordP={ordP:3d}, m={m}, max_rk={max_rk:2d}):")
        print(f"    L-states={len(set(L_sums))}/{1<<half} (wt<=2: {len(set(L_wt2))}/{len(L_wt2)}) | "
              f"lsb(x)={rk_lsb_x:2d}, x<p/2={rk_top_x:2d}, Leg(x)={rk_leg_x:2d}, "
              f"lsb(x^3)={rk_cm6:2d}, lsb(x^2)={rk_cm4:2d}, y<p/2={rk_neg:2d}")


def part_3b_biased_nonce_hnp():
    print("\n" + "=" * 80)
    print("PART 3B: Biased-Nonce ECDSA / Hidden Number Problem (HNP) F2 Cut Rank")
    print("=" * 80)
    rng = random.Random(1337)
    for bits in [8, 10, 12]:
        ell = next(
            p for p in range((1 << bits) - 1, 1 << (bits - 1), -2)
            if all(p % d for d in range(2, int(p ** 0.5) + 1))
        )
        half = bits // 2
        t = rng.randrange(1, ell)
        alpha_secret = rng.randrange(1, ell)
        for leak_bits in [1, 2, 3, 4]:
            B = max(1, ell >> leak_bits)
            k_true = rng.randrange(B)
            u = (alpha_secret * t - k_true) % ell
            rows = []
            for aL in range(1 << half):
                rm = 0
                for aR in range(1 << (bits - half)):
                    a = aL | (aR << half)
                    if a < ell and ((a * t - u) % ell) < B:
                        rm |= (1 << aR)
                if rm:
                    rows.append(rm)
            rk = gf2_rank_ints(rows)
            max_rk = min(1 << half, 1 << (bits - half))
            print(f"  ell={ell:4d} ({bits:2d}b), leak={leak_bits}b (B={B:4d}): "
                  f"single-sample HNP F2-rank = {rk:3d}/{max_rk:3d} ({100*rk/max_rk:5.1f}%)")


def main():
    t0 = time.time()
    part_3a_low_weight_ecdlp_weakening()
    part_3b_biased_nonce_hnp()
    print(f"\nAssault 3 PASSED in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
