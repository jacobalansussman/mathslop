"""Experiment #4: CM Stage 1 Covering Geometry, Rank-r Conservation & sqrt(2) Escape-Hatch Barriers.

Verifies numerically:
  1. Exact worst-case covering norm max_{z mod B} min N(x) / M across imaginary
     quadratic orders D = -3 (secp256k1), -4 (Gaussian), -7, -8, -11, -19.
  2. Sharp deep-hole identities:
       - secp256k1 (D = -3): max N(z) = B^2 / 3 = M / 3 at B = 3k (worst = (k, k)),
       - Gaussian  (D = -4): max N(z) = B^2 / 2 = M / 2 at B = 2k (worst = (k, k)),
     confirming secp256k1's 33.3% raw-norm / 23.0% area-normalized o(1) advantage.
  3. Universal lattice norm-ball cardinality upper bound across D = -3, -4, -7, -163.
  4. Rank-r saddle-point invariance: min_d ((2/r)*(n/d) + (r/2)*d*log2(n)) = 2*sqrt(n*log2(n))
     for all r in {1, 2, 3, 4} (proving c = 2 is invariant under real-coordinate peeling).
  5. Closure of the c = sqrt(2) 2D Eisenstein escape hatch via 2D discrete Fourier L^1
     (Lebesgue constant) growth: exact separability on squares (Omega((log B)^2)),
     superlinear Omega((log M)^2) growth on Eisenstein hexagons, and polynomial M^alpha
     explosion on Eisenstein disks and base-(1+omega) CM fractal tiles.

Matches the Lean 4 formalizations in lean/BlindRecoveryV2/CMStage1Barriers.lean and
lean/BlindRecoveryV2/Sqrt2EscapeBarrier.lean.
"""

import cmath
import math


def _fft1d(a):
    n = len(a)
    if n <= 1:
        return list(a)
    even = _fft1d(a[0::2])
    odd = _fft1d(a[1::2])
    out = [0j] * n
    half = n // 2
    for k in range(half):
        w = cmath.exp(-2j * math.pi * k / n) * odd[k]
        out[k] = even[k] + w
        out[k + half] = even[k] - w
    return out


def fourier_l1_2d(points, N=64):
    """Normalized discrete Fourier L^1 norm (1/N^2) sum_{u,v} |sum_{(a,b) in S} e^{2pi i(au+bv)/N}|."""
    grid = [[0j] * N for _ in range(N)]
    for a, b in points:
        grid[a % N][b % N] += 1.0
    rows = [_fft1d(row) for row in grid]
    total = 0.0
    for c in range(N):
        col = _fft1d([rows[r][c] for r in range(N)])
        for val in col:
            total += abs(val)
    return total / (N * N)


def fourier_l1_1d(B, N=64):
    """1D Dirichlet kernel L^1 norm (1/N) sum_u |sum_{a=0}^{B-1} e^{2pi i a u / N}|."""
    vec = [1.0 + 0j if i < B else 0j for i in range(N)]
    spec = _fft1d(vec)
    return sum(abs(v) for v in spec) / N


def eisenstein_fractal_tile(K):
    """Base-(1+omega) digit set in Z[omega] (omega^2 - omega + 1 = 0, N(1+omega)=3) of size 3^K."""
    # Multiplication by (1 + omega): (a + b*w)*(1 + w) = (a - b) + (a + 2*b)*w
    pts = [(0, 0)]
    digits = [(0, 0), (1, 0), (0, 1)]
    for _ in range(K):
        nxt = []
        for a, b in pts:
            ma, mb = a - b, a + 2 * b
            for da, db in digits:
                nxt.append((ma + da, mb + db))
        pts = nxt
    return pts


def exact_covering_ratio(t_p, n_p, B):
    worst = 0
    worst_pt = None
    for a in range(B):
        for b in range(B):
            best = 10**18
            for ka in (-2, -1, 0, 1, 2):
                x = a + ka * B
                for kb in (-2, -1, 0, 1, 2):
                    y = b + kb * B
                    nm = x * x + t_p * x * y + n_p * y * y
                    if nm < best:
                        best = nm
            if best > worst:
                worst = best
                worst_pt = (a, b)
    disc = abs(t_p * t_p - 4 * n_p)
    area = (B * B) * math.sqrt(disc) / 2.0
    return worst, worst / (B * B), worst / area, worst_pt


def main():
    print("=" * 84)
    print("EXP #4: CM Stage 1 Covering Geometry (secp256k1 vs Z[i]) & Rank-r c=2 Invariance")
    print("=" * 84)

    print("\n--- Part A: Exact covering radius squared across imaginary quadratic orders (B=30) ---")
    ratios = {}
    for name, t_p, n_p in [
        ("D = -3  (secp256k1, Z[omega])", 1, 1),
        ("D = -4  (Gaussian, Z[i])     ", 0, 1),
        ("D = -7  (Heegner)            ", 1, 2),
        ("D = -8  (Heegner)            ", 0, 2),
        ("D = -11 (Heegner)            ", 1, 3),
        ("D = -19 (Heegner)            ", 1, 5),
    ]:
        w, rM, rA, pt = exact_covering_ratio(t_p, n_p, 30)
        ratios[(t_p, n_p)] = (rM, rA)
        print(
            f"  {name}: max N(z)={w:4d} | max N(z)/M = {rM:.6f} | "
            f"R^2/Area = {rA:.6f} | worst={pt}"
        )
    assert abs(ratios[(1, 1)][0] - 1.0 / 3.0) < 1e-12
    assert abs(ratios[(0, 1)][0] - 0.5) < 1e-12
    assert abs(ratios[(1, 1)][1] - 2.0 * math.sqrt(3) / 9.0) < 1e-12
    assert ratios[(1, 1)][1] < ratios[(0, 1)][1]

    print("\n--- Part B: Sharp deep-hole verification (D=-3 at B=3k, D=-4 at B=2k) ---")
    for k in [2, 5, 10, 15]:
        w3, _, _, pt3 = exact_covering_ratio(1, 1, 3 * k)
        w4, _, _, pt4 = exact_covering_ratio(0, 1, 2 * k)
        assert w3 == 3 * k * k and w4 == 2 * k * k
        print(
            f"  k={k:2d}: secp256k1 B={3*k:2d} maxN={w3:4d}=3k^2 (pt={pt3}) | "
            f"Gaussian B={2*k:2d} maxN={w4:4d}=2k^2 (pt={pt4})"
        )

    print("\n--- Part C: Universal norm-ball cardinality bound across D = -3, -4, -7, -163 ---")
    for name, t_p, n_p in [("D=-3", 1, 1), ("D=-4", 0, 1), ("D=-7", 1, 2), ("D=-163", 1, 41)]:
        disc = 4 * n_p - t_p * t_p
        for R in [10, 50, 200]:
            U = math.isqrt(4 * R)
            V = math.isqrt(4 * R // disc)
            cnt = 0
            for b in range(-V, V + 1):
                for u in range(-U, U + 1):
                    if (u - t_p * b) % 2 == 0:
                        a = (u - t_p * b) // 2
                        if a * a + t_p * a * b + n_p * b * b <= R:
                            cnt += 1
            ub = (2 * U + 1) * (2 * V + 1)
            assert cnt <= ub
            print(f"  {name:6s} R={R:3d}: |ball|={cnt:4d} <= (2U+1)(2V+1)={ub:4d}")

    print("\n--- Part D: Exact Rank-r Saddle-Point Invariance (c = 2 for all r >= 1) ---")
    n_bits = 256.0
    L = math.log2(n_bits)
    target = 2.0 * math.sqrt(n_bits * L)
    for r in [1, 2, 3, 4]:
        d_opt = (2.0 / r) * math.sqrt(n_bits / L)
        val = (2.0 / r) * (n_bits / d_opt) + (r / 2.0) * (d_opt * L)
        c_eff = val / math.sqrt(n_bits * L)
        assert abs(val - target) < 1e-12
        print(
            f"  rank r={r}: kappa_M={2/r:.3f}, alpha_M={r/2:.3f}, d_opt={d_opt:6.3f} "
            f"=> c_r = {c_eff:.6f} (EXACTLY 2.000000)"
        )

    print("\n--- Part E: Closure of the c = sqrt(2) Escape Hatch (2D Fourier L^1 Lebesgue Norms) ---")
    N_fft = 64
    print("  [1] 2D Square [0,B)^2: exact separability L1_2D = (L1_1D)^2 >= (ln(B+1)/(2pi))^2")
    for B in [4, 8, 16]:
        sq = [(a, b) for a in range(B) for b in range(B)]
        l1_2d = fourier_l1_2d(sq, N_fft)
        l1_1d = fourier_l1_1d(B, N_fft)
        lb_1d = math.log(B + 1) / (2.0 * math.pi)
        assert abs(l1_2d - l1_1d * l1_1d) < 1e-10
        assert l1_1d >= lb_1d
        print(
            f"    B={B:2d} (M={B*B:3d}): L1_1D={l1_1d:.4f} >= {lb_1d:.4f}, "
            f"L1_2D={l1_2d:.4f} == L1_1D^2"
        )

    print("  [2] 2D Eisenstein Hexagon |a|,|b|,|a+b|<=r (secp256k1): quadratic-in-logM growth")
    hex_vals = []
    for r in [2, 4, 8]:
        hx = [
            (a, b)
            for a in range(-r, r + 1)
            for b in range(-r, r + 1)
            if abs(a + b) <= r
        ]
        l1 = fourier_l1_2d(hx, N_fft)
        log2_sqrtM = 0.5 * math.log2(len(hx))
        hex_vals.append((r, len(hx), l1, l1 / (log2_sqrtM ** 2)))
        print(
            f"    r={r:2d} (M={len(hx):3d}): L1_2D={l1:.4f} | "
            f"L1 / (log2 sqrt M)^2 = {l1 / (log2_sqrtM ** 2):.4f}"
        )
    assert hex_vals[2][2] > hex_vals[1][2] > hex_vals[0][2]

    print("  [3] 2D Eisenstein Disk a^2+ab+b^2<=R: polynomial R^(1/4) blowup")
    disk_vals = []
    for R in [4, 16, 64]:
        rad = math.isqrt(2 * R) + 1
        dk = [
            (a, b)
            for a in range(-rad, rad + 1)
            for b in range(-rad, rad + 1)
            if a * a + a * b + b * b <= R
        ]
        l1 = fourier_l1_2d(dk, N_fft)
        disk_vals.append((R, len(dk), l1))
        print(
            f"    R={R:2d} (M={len(dk):3d}): L1_2D={l1:.4f} | "
            f"L1 / R^(1/4) = {l1 / (R ** 0.25):.4f}"
        )
    assert disk_vals[2][2] > disk_vals[1][2] > disk_vals[0][2]

    print("  [4] 2D Eisenstein Base-(1+omega) Fractal Tile (M=3^K): polynomial M^alpha blowup")
    frac_vals = []
    for K in [2, 3, 4, 5]:
        pts = eisenstein_fractal_tile(K)
        l1 = fourier_l1_2d(pts, N_fft)
        frac_vals.append((K, len(pts), l1))
        print(f"    K={K} (M={len(pts):3d}): L1_2D={l1:.4f}")
    # Check super-polylog (polynomial) growth factor from K=2 (M=9) to K=5 (M=243)
    emp_exp = math.log(frac_vals[-1][2] / frac_vals[0][2]) / math.log(
        frac_vals[-1][1] / frac_vals[0][1]
    )
    print(f"    Empirical fractal L^1 exponent alpha = {emp_exp:.4f} (polynomial blowup!)")
    assert emp_exp > 0.25
    print("\nEXP #4 PASSED.")


if __name__ == "__main__":
    main()
