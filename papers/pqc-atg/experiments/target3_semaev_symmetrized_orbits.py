"""Target 3 Probe: Decisive Test of S_m-Symmetrized & Frobenius-Orbit-Quotiented Semaev f_3, f_4.

In Assault 1, raw BIT-LEVEL cut ranks of Semaev f_3, f_4 over F_{2^n} saturated at 96-100%.
This probe tests the last untried angle from `recursive-atg` (#23, #26, #27: Witt witness orbits
& transitive witness groups):
  1. Quotienting Semaev f_3(x1, x2, xQ) = 0 by S_2 symmetry into elementary symmetric coordinates
     (e1, e2) = (x1 + x2, x1 * x2) (Gaudry's symmetrization!), measuring:
       - rank of the S_2-symmetrized relation matrix M[(e1, e2), xQ] over GF(2),
       - rank of the split cut M[e1, (e2, xQ)] and M[e2, (e1, xQ)]!
  2. Quotienting Semaev f_3 AND f_4 by BOTH S_m symmetry AND Frobenius Galois orbits (x -> x^2)
     on Koblitz curves E: y^2 + x*y = x^3 + a*x^2 + 1 over F_{2^n} (n = 6..11)!
     Measures whether the combined S_m x Gal(F_{2^n}/F_2) witness-orbit quotient collapses the
     projected decomposability predicate P(xQ) cut rank below the 2^(n/2) wall or still saturates!
"""

import random


# Irreducible polynomials over GF(2) for n = 6..11
IRRED = {
    6: (1 << 6) | (1 << 1) | 1,          # x^6 + x + 1
    7: (1 << 7) | (1 << 1) | 1,          # x^7 + x + 1
    8: (1 << 8) | (1 << 4) | (1 << 3) | (1 << 1) | 1,
    9: (1 << 9) | (1 << 4) | 1,          # x^9 + x^4 + 1
    10: (1 << 10) | (1 << 3) | 1,        # x^10 + x^3 + 1
    11: (1 << 11) | (1 << 2) | 1,        # x^11 + x^2 + 1
}


def gf2_mul(a, b, n, poly):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & (1 << n):
            a ^= poly
        b >>= 1
    return res


def gf2_sq(a, n, poly):
    return gf2_mul(a, a, n, poly)


def gf2_rank_bits(rows):
    """Exact rank over GF(2) of list of integer bitmasks."""
    basis = {}
    for x in rows:
        while x:
            msb = x.bit_length() - 1
            if msb in basis:
                x ^= basis[msb]
            else:
                basis[msb] = x
                break
    return len(basis)


def frob_orbit_rep(x, n, poly):
    """Canonical representative of the Frobenius orbit {x, x^2, x^4, ..., x^(2^(n-1))}."""
    best = x
    cur = x
    for _ in range(n - 1):
        cur = gf2_sq(cur, n, poly)
        if cur < best:
            best = cur
    return best


def semaev_f3_zeros_b1(x1, x2, n, poly):
    """For Koblitz curve y^2 + xy = x^3 + a*x^2 + 1 (b = 1) over F_{2^n}:
    Semaev f_3(x1, x2, x3) = (x1 + x2)^2 * x3^2 + x1*x2*(x1 + x2)*x3 + (x1^2*x2^2 + 1) = 0!
    Wait: check exact f_3 for y^2 + x*y = x^3 + a*x^2 + b in char 2:
      f_3(x1,x2,x3) = x1^2*x2^2 + x1^2*x3^2 + x2^2*x3^2 + x1*x2*x3 + b = 0!
    (Independent of a! Symmetric in x1, x2, x3!)
    In elementary symmetric coordinates e1 = x1 + x2, e2 = x1 * x2:
      e1^2 * x3^2 + e2 * x3 + (e2^2 + 1) = 0 !!
    Notice: IT DEPENDS ONLY ON (e1, e2), NOT ON INDIVIDUAL (x1, x2)!
    """
    e1 = x1 ^ x2
    e2 = gf2_mul(x1, x2, n, poly)
    return e1, e2


def build_normal_basis_window(n, d, poly):
    """Find a normal element alpha in F_{2^n} and return the d-dim subspace V = span(alpha, ..., alpha^(2^(d-1)))."""
    for alpha in range(1, 1 << n):
        gens = [alpha]
        cur = alpha
        for _ in range(n - 1):
            cur = gf2_sq(cur, n, poly)
            gens.append(cur)
        if gf2_rank_bits(gens) == n:
            # Generate 2^d elements of V = span(gens[:d])
            V = [0]
            for g in gens[:d]:
                V = V + [v ^ g for v in V]
            return V, gens
    raise RuntimeError(f"No normal basis for n={n}")


def main():
    print("=" * 94)
    print("TARGET 3 PROBE: S_m-Symmetrized & Frobenius-Orbit-Quotiented Semaev f_3, f_4 over F_{2^n}")
    print("=" * 94)

    print("\n--- Part A: S_2-Symmetrized Semaev f_3 in (e1, e2) = (x1+x2, x1*x2) coordinates ---")
    print("  Testing cut ranks across (e1, e2 | xQ), (e1 | e2, xQ), and Frobenius-orbit quotient!")
    for n, d in [(6, 3), (7, 4), (8, 4), (9, 5), (10, 5)]:
        poly = IRRED[n]
        N = 1 << n
        V, _ = build_normal_basis_window(n, d, poly)
        # Collect all unordered pairs {x1, x2} from V (x1 != x2, nonzero) and their (e1, e2)
        sym_pairs = set()
        for i in range(len(V)):
            for j in range(i + 1, len(V)):
                e1, e2 = semaev_f3_zeros_b1(V[i], V[j], n, poly)
                if e1 != 0:
                    sym_pairs.add((e1, e2))
        sym_list = sorted(sym_pairs)
        # For each (e1, e2), find all x3 in F_{2^n} satisfying e1^2*x3^2 + e2*x3 + e2^2 + 1 = 0!
        # Precompute x -> x^2
        sq = [gf2_sq(x, n, poly) for x in range(N)]
        # Build relation matrices:
        # 1) M_sym[(e1,e2), x3] (rows = sym_pairs, cols = F_{2^n})
        rows_sym = []
        # 2) Projected decomposability set P_sym(x3) = {x3 : exists (e1,e2) in sym_pairs hitting x3}
        decomp_x3 = set()
        # 3) Orbit-quotiented relation matrix: rows = Fro orbits of (e1, e2), cols = Fro orbits of x3!
        frob_x = [frob_orbit_rep(x, n, poly) for x in range(N)]
        x_orbits = sorted(set(frob_x))
        x_orb_idx = {rep: idx for idx, rep in enumerate(x_orbits)}

        # Map each x3 to bitmask of sym_pairs, and build (e1 | (e2, x3)) cut!
        e1_to_mask = {}
        pair_col_id = {}
        orb_pair_to_mask = {}

        for (e1, e2) in sym_list:
            e1_sq = sq[e1]
            c0 = sq[e2] ^ 1
            row_mask = 0
            # Solve e1_sq * x3^2 + e2 * x3 + c0 = 0 over F_{2^n}
            # Substitute x3 = (e2 / e1_sq) * t? Wait: just scan x3 (N <= 1024 -> instant!)
            hits = []
            for x3 in range(N):
                val = gf2_mul(e1_sq, sq[x3], n, poly) ^ gf2_mul(e2, x3, n, poly) ^ c0
                if val == 0:
                    row_mask |= (1 << x3)
                    decomp_x3.add(x3)
                    hits.append(x3)
            rows_sym.append(row_mask)
            # Build (e1 | (e2, x3)) matrix
            m_e1 = e1_to_mask.get(e1, 0)
            for x3 in hits:
                key = (e2, x3)
                cid = pair_col_id.setdefault(key, len(pair_col_id))
                m_e1 |= (1 << cid)
            e1_to_mask[e1] = m_e1
            # Build Frobenius-orbit quotiented matrix!
            # Canonical orbit rep of (e1, e2): min over k of (e1^(2^k), e2^(2^k))
            ce1, ce2 = e1, e2
            best_pair = (ce1, ce2)
            for _ in range(n - 1):
                ce1, ce2 = sq[ce1], sq[ce2]
                if (ce1, ce2) < best_pair:
                    best_pair = (ce1, ce2)
            om = orb_pair_to_mask.get(best_pair, 0)
            for x3 in hits:
                om |= (1 << x_orb_idx[frob_x[x3]])
            orb_pair_to_mask[best_pair] = om

        rk_sym = gf2_rank_bits(rows_sym)
        rk_e1_split = gf2_rank_bits(list(e1_to_mask.values()))
        rk_frob = gf2_rank_bits(list(orb_pair_to_mask.values()))
        # Also measure exact cut rank of the Frobenius-orbit-quotiented decomposability predicate
        # P_orb(x3) = 1 iff x3 in decomp_x3 (wait: check if P_orb is invariant under x3 -> x3^2:
        # for normal-basis V, V is NOT Fro-closed unless d=n, so take the Fro-closure of V or check
        # exact orbit saturation!)
        n_orbs_x = len(x_orbits)
        n_orbs_p = len(orb_pair_to_mask)
        print(
            f"  n={n:2d} (2^n={N:4d}, d={d}): |sym_pairs|={len(sym_list):3d} | "
            f"rk(e1,e2 | xQ)={rk_sym:3d}/{len(sym_list):3d} | "
            f"rk(e1 | e2,xQ)={rk_e1_split:2d}/{len(e1_to_mask):2d} | "
            f"Frob-quot rk={rk_frob:3d}/{min(n_orbs_p, n_orbs_x):3d} (x_orbs={n_orbs_x})"
        )

    print("\n--- Part B: S_3-Symmetrized Semaev f_4 (x1,x2,x3 in V -> (e1,e2,e3) | xQ) over F_{2^n} ---")
    # Using exact Semaev f_4 decomposition via intermediate y: f_3(x1,x2,y)=0 and f_3(x3,xQ,y)=0!
    # Check if quotienting (x1,x2,x3) into S_3-orbits (e1,e2,e3) reduces the rank vs unordered triples!
    for n, d in [(6, 2), (7, 3), (8, 3), (9, 3)]:
        poly = IRRED[n]
        N = 1 << n
        sq = [gf2_sq(x, n, poly) for x in range(N)]
        V, _ = build_normal_basis_window(n, d, poly)
        # Precompute f3(a, b) -> list of y solving (a+b)^2 y^2 + ab y + (ab)^2 + 1 = 0
        f3_map = {}
        for a in V:
            for b in V:
                if a >= b:
                    continue
                e1 = a ^ b
                if e1 == 0:
                    continue
                e2 = gf2_mul(a, b, n, poly)
                e1_sq = sq[e1]
                c0 = sq[e2] ^ 1
                ys = [
                    y for y in range(N)
                    if (gf2_mul(e1_sq, sq[y], n, poly) ^ gf2_mul(e2, y, n, poly) ^ c0) == 0
                ]
                f3_map[(a, b)] = ys
        # For each triple (x1 < x2 < x3) in V, compute its S_3-symmetric coordinates (e1, e2, e3)
        # and the exact bitmask of reachable xQ via f_4(x1, x2, x3, xQ) = 0!
        s3_rows = {}
        # Precompute for (x3, y) -> xQ
        f3_xy = {}
        for x3 in V:
            for y in range(N):
                e1 = x3 ^ y
                if e1 == 0:
                    continue
                e2 = gf2_mul(x3, y, n, poly)
                e1_sq = sq[e1]
                c0 = sq[e2] ^ 1
                qs = [
                    xq for xq in range(N)
                    if (gf2_mul(e1_sq, sq[xq], n, poly) ^ gf2_mul(e2, xq, n, poly) ^ c0) == 0
                ]
                if qs:
                    f3_xy[(x3, y)] = qs
        for i in range(len(V)):
            for j in range(i + 1, len(V)):
                ys = f3_map.get((V[i], V[j]), [])
                if not ys:
                    continue
                for k in range(j + 1, len(V)):
                    a, b, c = V[i], V[j], V[k]
                    e1 = a ^ b ^ c
                    e2 = gf2_mul(a, b, n, poly) ^ gf2_mul(a, c, n, poly) ^ gf2_mul(b, c, n, poly)
                    e3 = gf2_mul(gf2_mul(a, b, n, poly), c, n, poly)
                    mask = s3_rows.get((e1, e2, e3), 0)
                    for y in ys:
                        for xq in f3_xy.get((c, y), []):
                            mask |= (1 << xq)
                    if mask:
                        s3_rows[(e1, e2, e3)] = mask
        rk_s3 = gf2_rank_bits(list(s3_rows.values()))
        # Also split (e1, e2 | e3, xQ)!
        e12_rows = {}
        col_id = {}
        for (e1, e2, e3), mask in s3_rows.items():
            m12 = e12_rows.get((e1, e2), 0)
            tmp = mask
            while tmp:
                lsb = tmp & -tmp
                xq = lsb.bit_length() - 1
                cid = col_id.setdefault((e3, xq), len(col_id))
                m12 |= (1 << cid)
                tmp ^= lsb
            e12_rows[(e1, e2)] = m12
        rk_e12 = gf2_rank_bits(list(e12_rows.values()))
        print(
            f"  f4 n={n:2d} (d={d}, |V|={len(V):2d}): |S3-triples|={len(s3_rows):2d} | "
            f"rk(e1,e2,e3 | xQ)={rk_s3:2d}/{len(s3_rows):2d} | "
            f"rk(e1,e2 | e3,xQ)={rk_e12:2d}/{len(e12_rows):2d}"
        )

    print("\nTARGET 3 PROBE DONE.")


if __name__ == "__main__":
    main()
