"""Experiment #3: Unified CM 2D Blind Recovery (All Imaginary Quadratic Orders).

Pairs Paper 2's 2x2 Hermitian CMCollapse matrix
    H = [[u, v], [-conj(v), conj(u)]]   over O_K = Z[omega] / (omega^2 - t*omega + n),
    H^* H = ell * I_2,   H * (1, x)^T = 0 mod (omega - lam),
with:
  1. 1-line scan in F_r^2 (r + 1 probes per split prime r, zero matching step),
  2. Sign-free, scaling- and swap-invariant 3-scalar extractor
       (invA^2, invA * b0, invA * b1) mod r
     from the unordered, arbitrarily rescaled blind normals {w0, w1},
  3. CRT reconstruction over Z and O(1) closed-form secret extraction
       x = -(invA^2) * (2 * eval(invA * conj(invB), lam))^{-1} mod ell
     (zero square roots, zero linear search).

Matches the machine-verified Lean 4 formalization in:
  lean/BlindRecoveryV2/CM2DRecovery.lean
    - blindCM2D_invariants_exact
    - cm2D_blind_O1_recovery
"""

import math
import random


def is_prime(n):
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def mul_ok(a, b, t_p, n_p):
    return (
        a[0] * b[0] - n_p * a[1] * b[1],
        a[0] * b[1] + a[1] * b[0] + t_p * a[1] * b[1],
    )


def conj_ok(a, t_p):
    return (a[0] + t_p * a[1], -a[1])


def norm_ok(a, t_p, n_p):
    return a[0] * a[0] + t_p * a[0] * a[1] + n_p * a[1] * a[1]


def eval_ok(a, lam, mod):
    return (a[0] + a[1] * lam) % mod


def center_lift(val, M):
    val %= M
    return val - M if 2 * val > M else val


def run_discriminant(disc_name, t_p, n_p, target_cases=4):
    print(f"\n--- {disc_name} (omega^2 - {t_p}*omega + {n_p} = 0) ---")
    tested = 0
    for ell in range(11, 300):
        if not is_prime(ell):
            continue
        lams = [
            l
            for l in range(ell)
            if (l * l - t_p * l + n_p) % ell == 0 and (2 * l - t_p) % ell != 0
        ]
        if not lams:
            continue
        lam = lams[0]

        # Find genuine (u, v) in O_K with N(u) + N(v) = ell and non-degenerate secret x
        found_uv = None
        B = math.isqrt(ell) + 2
        by_norm = {}
        for a0 in range(-B, B + 1):
            for a1 in range(-B, B + 1):
                nm = norm_ok((a0, a1), t_p, n_p)
                if 0 < nm < ell:
                    by_norm.setdefault(nm, []).append((a0, a1))
        for nu, us in by_norm.items():
            if (ell - nu) not in by_norm:
                continue
            for u in us:
                for v in by_norm[ell - nu]:
                    ev_u = eval_ok(u, lam, ell)
                    ev_v = eval_ok(v, lam, ell)
                    if ev_u != 0 and ev_v != 0:
                        x = (-ev_u * pow(ev_v, -1, ell)) % ell
                        if (
                            -x * eval_ok(conj_ok(u, t_p), lam, ell)
                            + eval_ok(conj_ok(v, t_p), lam, ell)
                        ) % ell == 0:
                            invA_cand = norm_ok(u, t_p, n_p) - norm_ok(v, t_p, n_p)
                            if invA_cand % ell != 0:
                                found_uv = (u, v, x)
                                break
                if found_uv:
                    break
            if found_uv:
                break
        if not found_uv:
            continue

        u, v, x_true = found_uv
        invA = norm_ok(u, t_p, n_p) - norm_ok(v, t_p, n_p)
        invB = mul_ok(u, conj_ok(v, t_p), t_p, n_p)

        # 100% blind 2D recovery over split primes r
        rng = random.Random(ell * 999 + t_p * 17 + n_p)
        crt_M = 1
        crt_A2 = 0
        crt_Ab0 = 0
        crt_Ab1 = 0
        r_primes = []
        r_cand = 5
        total_probes = 0
        bound = (
            2
            * ell
            * ell
            * max(1, abs(t_p) + math.isqrt(abs(4 * n_p - t_p * t_p)) + 1)
        )
        while crt_M <= bound:
            if r_cand != ell and is_prime(r_cand):
                mus = [
                    m
                    for m in range(r_cand)
                    if (m * m - t_p * m + n_p) % r_cand == 0
                    and (2 * m - t_p) % r_cand != 0
                ]
                if len(mus) == 2:
                    mu1, mu2 = mus[0], mus[1]
                    row0 = (eval_ok(u, mu1, r_cand), eval_ok(v, mu1, r_cand))
                    row1 = (
                        (-eval_ok(conj_ok(v, t_p), mu1, r_cand)) % r_cand,
                        eval_ok(conj_ok(u, t_p), mu1, r_cand),
                    )
                    # 1-line scan in F_r^2: (1, t) for t=0..r-1 plus (0, 1) => r+1 probes
                    found_normals = []
                    for z0, z1 in [(1, t) for t in range(r_cand)] + [(0, 1)]:
                        total_probes += 1
                        if (row0[0] * z0 + row0[1] * z1) % r_cand == 0 or (
                            row1[0] * z0 + row1[1] * z1
                        ) % r_cand == 0:
                            found_normals.append(((-z1) % r_cand, z0 % r_cand))
                    if len(found_normals) == 2:
                        # Adversarially permute & rescale the 2 blind normals
                        rng.shuffle(found_normals)
                        c0 = rng.randrange(1, r_cand)
                        c1 = rng.randrange(1, r_cand)
                        w0 = (
                            (c0 * found_normals[0][0]) % r_cand,
                            (c0 * found_normals[0][1]) % r_cand,
                        )
                        w1 = (
                            (c1 * found_normals[1][0]) % r_cand,
                            (c1 * found_normals[1][1]) % r_cand,
                        )
                        detW = (w0[0] * w1[1] - w0[1] * w1[0]) % r_cand
                        if detW != 0:
                            scale = (ell * pow(detW, -1, r_cand)) % r_cand
                            c00 = (scale * w0[0] * w1[0]) % r_cand
                            c01 = (scale * (w0[0] * w1[1] + w0[1] * w1[0])) % r_cand
                            c11 = (scale * w0[1] * w1[1]) % r_cand
                            # Sign-free & permutation-invariant 3 scalars mod r:
                            A2_r = (c01 * c01) % r_cand
                            Ab_mu1 = (-c01 * c00) % r_cand
                            Ab_mu2 = (c01 * c11) % r_cand
                            inv_dm = pow((mu1 - mu2) % r_cand, -1, r_cand)
                            Ab1_r = ((Ab_mu1 - Ab_mu2) * inv_dm) % r_cand
                            Ab0_r = (Ab_mu1 - Ab1_r * mu1) % r_cand
                            # CRT update
                            inv_M = pow(crt_M % r_cand, -1, r_cand)
                            crt_A2 += crt_M * (((A2_r - crt_A2) * inv_M) % r_cand)
                            crt_Ab0 += crt_M * (((Ab0_r - crt_Ab0) * inv_M) % r_cand)
                            crt_Ab1 += crt_M * (((Ab1_r - crt_Ab1) * inv_M) % r_cand)
                            crt_M *= r_cand
                            r_primes.append(r_cand)
            r_cand += 2

        rec_A2 = center_lift(crt_A2, crt_M)
        rec_Ab0 = center_lift(crt_Ab0, crt_M)
        rec_Ab1 = center_lift(crt_Ab1, crt_M)
        assert rec_A2 == invA * invA
        assert rec_Ab0 == invA * invB[0]
        assert rec_Ab1 == invA * invB[1]

        Ab_conj = (rec_Ab0 + t_p * rec_Ab1, -rec_Ab1)
        denom = (2 * eval_ok(Ab_conj, lam, ell)) % ell
        assert denom != 0
        x_rec = (-rec_A2 * pow(denom, -1, ell)) % ell
        assert x_rec == x_true, f"Mismatch {x_rec} != {x_true}"

        tested += 1
        print(
            f"  ell={ell:3d}, secret x={x_true:3d}: EXACT RECOVERY | "
            f"primes={r_primes} ({total_probes:3d} total 1-line probes) | "
            f"invA={invA}, invB={invB}"
        )
        if tested >= target_cases:
            break
    assert tested == target_cases


def main():
    print("=" * 84)
    print("EXP #3: Unified CM 2D Blind Recovery (1-Line r+1 Probes + 3-Scalar O(1) Formula)")
    print("=" * 84)
    for name, t_p, n_p in [
        ("D = -4 (Z[i], congruent-number family)", 0, 1),
        ("D = -3 (Z[omega], secp256k1 family)", 1, 1),
        ("D = -7 (Heegner)", 1, 2),
        ("D = -163 (Heegner)", 1, 41),
    ]:
        run_discriminant(name, t_p, n_p, target_cases=3)
    print("\nEXP #3 PASSED.")


if __name__ == "__main__":
    main()
