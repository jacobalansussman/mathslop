"""Experiment #2: O(1)-Probe Analytic Prony Recovery on complexBlindProbe.

Tests whether evaluating Paper 2's actual complex-valued blind probe
    P(z) = ell^2 * prod_{i=0}^3 oddTheta1(ell * tau, (m_i . z) / r)
along stepped 1D integer lines beats the O(r) zero-bit scan.

Key mathematical mechanism:
  - At Im(ell * tau) >> 1, oddTheta1(ell * tau, u) is exponentially dominated
    by its leading sinusoid 2 q^{1/4} sin(pi * u) (relative error O(|q|^2)).
  - Therefore, along any zero-wrap integer line z(t) = p0 + t*v in [0, r)^4,
    P(z(t)) is an exponential sum of at most 2^4 = 16 frequencies
    Omega_eps = (pi / r) * sum_i eps_i * (m_i . v), eps_i in {+1, -1}.
  - Hankel / Prony linear prediction recovers all 16 frequencies from ONLY
    2*16 + 1 = 33 complex probes (completely independent of r).
  - Running 4 stepped coordinate slices (v = step * e_k, step = (r - 10)//33)
    recovers all 4 columns' exact signed integer frequency spectra in
    4 * 33 = 132 complex probes, tested up to r = 10,000,019.

Important cryptographic caveats:
  1. Requires the complex-valued probe with consistent global normalization
     (a 0/1 zero-indicator bit oracle still requires Omega(r) probes on a line).
  2. Requires zero wrap-around (0 <= p0[j] + 32*v[j] < r) because oddTheta1 is
     antiperiodic (theta_1(z + 1) = -theta_1(z)); wrapping mod r flips signs.
  3. Does NOT lower the Stage 1 per-probe theta-summation cost L_ell[1/2, 2].
"""

import cmath
import math
import random


def odd_theta1(tau, z, terms=6):
    # Reduce z mod 2 for numerical stability (theta_1(z + 2) = theta_1(z))
    z = ((z + 1.0) % 2.0) - 1.0
    q = cmath.exp(1j * math.pi * tau)
    tot = 0j
    for n in range(terms):
        sign = -1.0 if (n % 2 == 1) else 1.0
        tot += sign * (q ** ((n + 0.5) ** 2)) * cmath.sin((2 * n + 1) * math.pi * z)
    return 2.0 * tot


def complex_probe_exact(tau, ell, M, r, z):
    ltau = ell * tau
    prod = complex(ell * ell, 0.0)
    for i in range(4):
        dot = sum(M[i][j] * z[j] for j in range(4)) % (2 * r)
        prod *= odd_theta1(ltau, dot / r)
    return prod


def solve_linear_complex(A, b):
    n = len(b)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        if abs(M[col][col]) < 1e-12:
            return None
        d = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= d
        for r in range(n):
            if r != col:
                f = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= f * M[col][j]
    return [M[i][n] for i in range(n)]


def durand_kerner_roots(coeffs, max_iter=1000, tol=1e-13):
    d = len(coeffs) - 1
    roots = [
        cmath.exp(1j * (2 * math.pi * k / d + 0.1379)) * (1.0 + 0.005 * (k % 3))
        for k in range(d)
    ]

    def eval_p(z):
        v = 1.0 + 0j
        for c in reversed(coeffs[:-1]):
            v = v * z + c
        return v

    for _ in range(max_iter):
        max_step = 0.0
        for i in range(d):
            denom = 1.0 + 0j
            for j in range(d):
                if j != i:
                    denom *= roots[i] - roots[j]
            step = eval_p(roots[i]) / denom
            roots[i] -= step
            max_step = max(max_step, abs(step))
        if max_step < tol:
            break
    return roots


def prony_recover(samples, order=16):
    mx = max(abs(x) for x in samples)
    if mx == 0:
        return 0, [], [], 1.0
    s = [x / mx for x in samples]
    for d in range(order, 0, -1):
        A = [[s[i + j] for j in range(d)] for i in range(d)]
        b = [-s[i + d] for i in range(d)]
        sol = solve_linear_complex(A, b)
        if sol is not None:
            errs = []
            for t in range(2 * d, len(s)):
                pred = -sum(sol[j] * s[t - d + j] for j in range(d))
                errs.append(abs(pred - s[t]))
            err = max(errs) if errs else 0.0
            if err < 1e-6:
                roots = durand_kerner_roots(sol + [1.0 + 0j])
                if max(abs(abs(z) - 1.0) for z in roots) < 1e-2:
                    V = [[roots[k] ** t for k in range(d)] for t in range(d)]
                    amps = solve_linear_complex(V, s[:d])
                    return d, roots, amps, err
    return 0, [], [], 1.0


def main():
    print("=" * 84)
    print("EXP #2: O(1)-Probe Analytic Prony Recovery on complexBlindProbe (132 probes total)")
    print("=" * 84)
    tau = 1.0j
    ell = 23
    # Orthogonal matrix M with M * M^T = 23 * I_4
    M = [[3, -3, -2, -1], [3, 3, -1, 2], [2, 1, 3, -3], [1, -2, 3, 3]]
    for i in range(4):
        for j in range(4):
            assert sum(M[i][k] * M[j][k] for k in range(4)) == (ell if i == j else 0)

    print("\n--- Part A: 4 stepped coordinate slices (4 x 33 = 132 probes, zero wrap) ---")
    for r in [1009, 100003, 10000019]:
        step = max(1, (r - 10) // 33)
        p0 = [1, 2, 3, 4]
        assert all(p0[k] + 32 * step < r for k in range(4))
        max_err = 0.0
        orders = []
        for k in range(4):
            v = [step if j == k else 0 for j in range(4)]
            samples = [
                complex_probe_exact(
                    tau, ell, M, r, [p0[j] + t * v[j] for j in range(4)]
                )
                for t in range(33)
            ]
            d_eff, roots, _amps, err = prony_recover(samples, order=16)
            rec_freqs = sorted(
                set(round(((r / math.pi) * cmath.phase(z)) / step) for z in roots)
            )
            true_col = [abs(M[i][k]) for i in range(4)]
            true_unique = sorted(
                set(
                    sum((1 if (mask >> i) & 1 else -1) * true_col[i] for i in range(4))
                    for mask in range(16)
                )
            )
            assert err < 1e-6 and rec_freqs == true_unique, (
                f"Column {k} mismatch at r={r}: {rec_freqs} != {true_unique}"
            )
            max_err = max(max_err, err)
            orders.append(d_eff)
        print(
            f"  r={r:8d} (step={step:6d}): ALL 4 columns exact spectra in 132 probes "
            f"(vs O(r)={r:8d}, brute={r**3:22d}) | orders={orders} | max_err={max_err:.2e}"
        )

    print("\n--- Part B: Pairwise unit-step slices (v = step*(e_j + e_k), 33 probes each) ---")
    for v0 in ([1, 1, 0, 0], [0, 0, 1, 1]):
        slopes0 = [sum(M[i][j] * v0[j] for j in range(4)) for i in range(4)]
        true_u = sorted(
            set(
                sum((1 if (mask >> i) & 1 else -1) * slopes0[i] for i in range(4))
                for mask in range(16)
            )
        )
        for r in [1009, 100003, 10000019]:
            step = max(1, (r - 10) // 33)
            p0 = [1, 2, 3, 4]
            v = [step * x for x in v0]
            assert all(p0[j] + 32 * v[j] < r for j in range(4))
            samples = [
                complex_probe_exact(tau, ell, M, r, [p0[j] + t * v[j] for j in range(4)])
                for t in range(33)
            ]
            d_eff, roots, _amps, err = prony_recover(samples, order=16)
            rec_u = sorted(
                set(round(((r / math.pi) * cmath.phase(z)) / step) for z in roots)
            )
            assert err < 1e-6 and rec_u == true_u, (
                f"Pairwise {v0} mismatch at r={r}: rec={rec_u} vs true={true_u}"
            )
            print(
                f"  v0={v0} r={r:8d} (step={step:6d}): EXACT spectrum in 33 probes "
                f"| order={d_eff:2d} | pred_err={err:.2e}"
            )

    print("\n--- Part C: Mandatory caveats (wrap-around sign flip & float64 Hankel limit) ---")
    r = 1009
    p0_wrap = [r - 5, 2, 3, 4]
    v_wrap = [3, 0, 0, 0]
    samples_wrap = [
        complex_probe_exact(
            tau, ell, M, r, [(p0_wrap[j] + t * v_wrap[j]) % r for j in range(4)]
        )
        for t in range(33)
    ]
    d_wrap, _roots, _amps, err_wrap = prony_recover(samples_wrap, order=16)
    assert d_wrap == 0 or err_wrap > 1e-6, "Expected wrap-around sign flip to break Prony"
    print(
        f"  1) Wrap-around (r={r}): Prony fails as expected (order={d_wrap}, err={err_wrap:.2e}); "
        "0 <= p0[j] + 32*v[j] < r is mandatory."
    )
    print(
        "  2) Precision / conditioning: float64 (53-bit) cleanly resolves <= 10 spaced poles "
        "(all 4 coordinate slices + sparse pairwise slices); resolving dense 13-16 pole generic "
        "slices requires higher working precision (O(d * log(1/Delta_omega)) bits)."
    )
    print(
        "  3) Oracle model: requires complex probe values with constant global scale (not 0/1 "
        "zero-indicator bits) and does not lower the Stage 1 L_ell[1/2, 2] per-probe cost."
    )
    print("\nEXP #2 PASSED.")


if __name__ == "__main__":
    main()
