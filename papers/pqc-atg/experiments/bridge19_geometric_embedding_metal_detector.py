"""Bridge 19 Experiment: Multi-Scale Geometric Embedding "Metal Detector"
Across 10 Arithmetic-Geometric Representations of Prime-Order secp256k1-Type Curves
(+ Anomalous p-adic Positive Control).

Tests whether ANY of 10 distinct fast-to-compute geometric embeddings
Psi : E(F_p) -> R / C produces a scaling, above-noise constructive signal for ECDLP
across THREE growing prime-order secp256k1-type curves y^2 = x^3 + 7 (p = 1 mod 3,
|E(F_p)| = n prime, scaling 16x from n ~ 900 to n ~ 15,000), calibrated against a
POSITIVE CONTROL (anomalous curve |E(F_p)| = p where the Smart p-adic lift MUST
fire the metal detector at ~100% signal!).

Candidate geometric embeddings Psi(P) tested:
  [CTRL] Smart p-adic lift on ANOMALOUS curve |E(F_p)| = p (MUST FIRE!)
  1.  Psi_1:  Affine x(P)
  2.  Psi_2:  Projective slope y(P) / x(P) mod p
  3.  Psi_3:  Doubling ratio x(2P) / x(P) mod p
  4.  Psi_4:  Chord jet slope lambda(P, G) = (y(P)-y(G))/(x(P)-x(G)) mod p
  5.  Psi_5:  GLV C_3-quotient invariant x(P)^3 mod p (= y^2 - 7)
  6.  Psi_6:  Legendre/Weil character symbol ((x(P)/p), ((x(P)-x(G))/p))
  7.  Psi_7:  3rd Division-polynomial ratio psi_3(P) / (4*y(P)^2) mod p
  8.  Psi_8:  Hensel p-adic lift digit floor((-x/y_tilde mod p^2) / p) on NON-anomalous curve
  9.  Psi_9:  3-point trajectory curvature x(P+2G) - 2*x(P+G) + x(P) mod p
  10. Psi_10: Velu 3-isogeny abscissa x(P) + 28 / x(P)^2 mod p

For every embedding at every scale, we measure:
  - Peak DFT / Welch ratio (using fast exact FFT/DFT on power-of-2 padded or exact prefix),
  - Normalized spectral entropy (0.00 = pure signal, ~0.93+ = white noise),
  - Linear correlation |r| with k mod n (in units of sigma = 1/sqrt(M)),
  - Held-out 2-layer MLP accuracy predicting (k < n/2) from Psi(kG) (chance = 50.0%).
"""

import cmath
import math
import random


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = ((3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        m = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ec_add_mod_p2(P, Q, a, p2):
    """Exact Weierstrass addition on E(Z/p^2 Z) when x1 != x2 mod p (and doubling)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p2 == 0:
        return None
    if x1 == x2:
        m = ((3 * x1 * x1 + a) * pow((2 * y1) % p2, -1, p2)) % p2
    else:
        m = ((y2 - y1) * pow((x2 - x1) % p2, -1, p2)) % p2
    x3 = (m * m - x1 - x2) % p2
    y3 = (m * (x1 - x3) - y1) % p2
    return (x3, y3)


def ec_mul_mod_p2(k, P, a, p2):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_mod_p2(R, Q, a, p2)
        Q = ec_add_mod_p2(Q, Q, a, p2)
        k >>= 1
    return R


def hensel_lift_y(x, y, a, b, p):
    """Lift (x, y) on y^2 = x^3 + ax + b mod p to (x, y_tilde) mod p^2."""
    p2 = p * p
    res = (y * y - (x * x * x + a * x + b)) % p2
    assert res % p == 0
    # (y + t*p)^2 = y^2 + 2*y*t*p = x^3+ax+b mod p^2 => t = -(res/p) * (2y)^-1 mod p
    t = ((-(res // p)) * pow((2 * y) % p, p - 2, p)) % p
    yt = (y + t * p) % p2
    assert (yt * yt - (x * x * x + a * x + b)) % p2 == 0
    return (x, yt)


def ec_count_and_point(a, b, p):
    """Count |E(F_p)| via Legendre symbols and return (N, first_point)."""
    cnt = 1  # point at infinity
    first_pt = None
    exp_leg = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
            if first_pt is None:
                first_pt = (x, 0)
        else:
            leg = pow(rhs, exp_leg, p)
            if leg == 1:
                cnt += 2
                if first_pt is None:
                    # p = 3 mod 4 fast sqrt
                    y = pow(rhs, (p + 1) // 4, p)
                    assert (y * y) % p == rhs
                    first_pt = (x, y)
    return cnt, first_pt


def find_secp_prime_curve(start_p):
    """Find prime p >= start_p with p == 7 mod 12 (so p=3 mod 4 and p=1 mod 3!)
    where y^2 = x^3 + 7 has PRIME order n != p."""
    p = start_p
    while p % 12 != 7:
        p += 1
    while True:
        if is_prime(p):
            n, pt = ec_count_and_point(0, 7, p)
            if is_prime(n) and n != p and pt[1] != 0:
                return p, n, pt
        p += 12


def find_anomalous_curve(start_p=500):
    """Find a small anomalous curve E: y^2 = x^3 + a*x + b over F_p (p == 3 mod 4)
    with EXACTLY |E(F_p)| = p (Smart's attack positive control!)."""
    p = start_p
    while p % 4 != 3:
        p += 1
    while True:
        if is_prime(p):
            for b_val in range(1, 30):
                for a_val in range(1, 30):
                    if (4 * a_val ** 3 + 27 * b_val ** 2) % p == 0:
                        continue
                    n, pt = ec_count_and_point(a_val, b_val, p)
                    if n == p and pt[1] != 0:
                        return p, a_val, b_val, pt
        p += 4


def fft_radix2(x):
    """Pure-Python Cooley-Tukey radix-2 FFT (O(N log N) for power-of-2 N)."""
    n = len(x)
    if n <= 1:
        return x
    # Bit-reversal permutation
    res = list(x)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            res[i], res[j] = res[j], res[i]
    length = 2
    while length <= n:
        ang = -2.0 * math.pi / length
        wlen = complex(math.cos(ang), math.sin(ang))
        half = length // 2
        for i in range(0, n, length):
            w = 1.0 + 0.0j
            for k in range(half):
                u = res[i + k]
                v = res[i + k + half] * w
                res[i + k] = u + v
                res[i + k + half] = u - v
                w *= wlen
        length <<= 1
    return res


def spectral_probe(vals_complex):
    """Run power-of-2 FFT spectral metal detector on a complex phase sequence
    (using largest power-of-2 prefix M <= len(vals_complex)).
    Returns (welch_ratio, norm_entropy)."""
    m = 1
    while (m << 1) <= len(vals_complex):
        m <<= 1
    seq = vals_complex[:m]
    # Remove DC mean so constant bias doesn't fake a frequency spike
    mean_v = sum(seq) / m
    seq = [z - mean_v for z in seq]
    spec = fft_radix2(seq)
    mags = [abs(z) / m for z in spec[1:]]  # exclude DC bin 0
    powers = [v * v for v in mags]
    tot = sum(powers)
    if tot < 1e-15:
        return 0.0, 1.0
    max_amp = max(mags)
    # Normalize by RMS energy per bin (Parseval: sum |z/m|^2 = variance of seq)
    var = tot
    welch = math.sqrt(var * math.log(m) / m)
    ratio = max_amp / welch if welch > 0 else 0.0
    probs = [pw / tot for pw in powers]
    ent = -sum(pr * math.log2(pr) for pr in probs if pr > 1e-15) / math.log2(len(powers))
    return ratio, ent


def pearson_sigma(xs, ys):
    n = len(xs)
    mx, my = sum(xs) / n, sum(ys) / n
    num = sum((a - mx) * (b - my) for a, b in zip(xs, ys))
    dx = math.sqrt(sum((a - mx) ** 2 for a in xs))
    dy = math.sqrt(sum((b - my) ** 2 for b in ys))
    if dx < 1e-15 or dy < 1e-15:
        return 0.0
    r = num / (dx * dy)
    return abs(r) * math.sqrt(n)


def mlp_heldout_acc(scalar_feats, labels, seed=77):
    """Fast 1D -> 12 tanh -> 1 sigmoid MLP checking if embedding generalizes > 50% on held-out k!
    Samples uniformly across the ENTIRE orbit so class balance is strictly ~50/50!"""
    rng = random.Random(seed)
    total = len(scalar_feats)
    idx = rng.sample(range(total), min(total, 1200))
    split = int(0.67 * len(idx))
    tr, te = idx[:split], idx[split:]
    H = 12
    w1 = [rng.gauss(0.0, 2.0) for _ in range(H)]
    b1 = [rng.uniform(-1.5, 1.5) for _ in range(H)]
    w2 = [rng.gauss(0.0, 0.4) for _ in range(H)]
    b2 = 0.0
    lr = 0.04
    for _ in range(25):
        rng.shuffle(tr)
        for i in tr:
            x, y = scalar_feats[i], labels[i]
            hid = [math.tanh(w1[h] * x + b1[h]) for h in range(H)]
            z = b2 + sum(w2[h] * hid[h] for h in range(H))
            ph = 1.0 / (1.0 + math.exp(-max(-20.0, min(20.0, z))))
            dz = ph - y
            b2 -= lr * dz
            for h in range(H):
                dh = dz * w2[h] * (1.0 - hid[h] * hid[h])
                w2[h] -= lr * dz * hid[h]
                b1[h] -= lr * dh
                w1[h] -= lr * dh * x
    ok = 0
    for i in te:
        x = scalar_feats[i]
        hid = [math.tanh(w1[h] * x + b1[h]) for h in range(H)]
        z = b2 + sum(w2[h] * hid[h] for h in range(H))
        if (1 if z > 0.0 else 0) == labels[i]:
            ok += 1
    return ok / len(te)


def run_positive_control_anomalous():
    p, a, b, G = find_anomalous_curve(500)
    p2 = p * p
    # Generate all p-1 points k*G
    orbit = [G]
    cur = G
    for _ in range(p - 2):
        cur = ec_add(cur, G, a, p)
        orbit.append(cur)
    assert len(orbit) == p - 1

    # Smart's p-adic lift embedding Psi_Smart(P):
    # Lift P to E(Z/p^2 Z), compute p*P_tilde = (X_p, Y_p) in the kernel of reduction,
    # Wait: in projective/affine formal group, p*P_tilde has formal-group parameter t = -X/Y mod p^2
    # divisible by p! Compute using exact (p-1)*P_tilde + P_tilde via projective coordinates or
    # compute directly: let P_tilde = hensel_lift(P), Q_tilde = (p-1)*P_tilde (mod p^2).
    # Then Q_tilde = (xQ, yQ) has xQ == xP (mod p) and yQ == -yP (mod p)!
    # The exact Smart formal-group log is:
    #   phi(P) = ((xQ - xP)/p) / (2*yP)   Wait: let's compute the exact slope of the line
    #   through P_tilde and Q_tilde = (p-1)*P_tilde:
    #   In the formal group, P_tilde + Q_tilde = p*P_tilde has -X/Y = (xQ - xP) / (yQ + yP) mod p^2!
    #   Since xQ - xP = 0 mod p and yQ + yP = 0 mod p, wait: use the exact Smart formula:
    #   Q_tilde = (p-1)*P_tilde => in Z/p^2 Z, t(p*P_tilde) = (xQ - xP) * (yP - yQ)^-1? No:
    #   Wait: Q = (p-1)P => -Q = P (mod p), so the formal log of p*P = P + (p-1)P:
    #   If P_tilde = (x1, y1) and Q_tilde = (x2, y2) with (x1, y1) != (x2, -y2) mod p^2:
    #   the chord slope m = (y2 - y1)/(x2 - x1) has x2 - x1 = u*p (divisible by p!), while
    #   y2 - y1 = -2*y1 != 0 mod p! So 1/m = (x2 - x1)/(y2 - y1) is divisible by p,
    #   and Smart's EXACT homomorphism is phi(P) = ((x2 - x1) // p) * (y2 - y1)^-1 mod p!!
    def smart_phi(P):
        Pt = hensel_lift_y(P[0], P[1], a, b, p)
        Qt = ec_mul_mod_p2(p - 1, Pt, a, p2)
        dx = (Qt[0] - Pt[0]) % p2
        dy = (Qt[1] - Pt[1]) % p
        assert dx % p == 0 and dy != 0
        return ((dx // p) * pow(dy, p - 2, p)) % p

    phi_G = smart_phi(G)
    assert phi_G != 0
    inv_phi_G = pow(phi_G, p - 2, p)
    # Normalize embedding Psi_Smart(P) = (phi(P) / phi(G)) mod p -> MUST equal k identically!
    vals = [(smart_phi(P) * inv_phi_G) % p for P in orbit]
    assert vals == list(range(1, p)), "Smart p-adic lift check failed!"

    phase = [cmath.exp(2j * math.pi * v / p) for v in vals]
    w_ratio, ent = spectral_probe(phase)
    z_sig = pearson_sigma(vals, list(range(1, p)))
    acc = mlp_heldout_acc([(v / p) * 2 - 1 for v in vals], [1 if k < p // 2 else 0 for k in range(1, p)])
    print(f"\n[POSITIVE CONTROL] Anomalous Curve y^2=x^3+{a}x+{b} mod {p} (|E|={p}) | Psi = Smart p-adic lift:")
    print(f"  Welch ratio = {w_ratio:6.2f}x | Entropy = {ent:.4f} | Linear |r| = {z_sig:5.1f} sigma | "
          f"Held-out MLP = {acc*100:5.1f}%  ==> METAL DETECTOR FIRES AT 100%!")
    assert w_ratio > 5.0 and ent < 0.35 and z_sig > 20.0 and acc > 0.98


def eval_10_embeddings_on_curve(p, n, G):
    a, b = 0, 7
    orbit = [G]
    cur = G
    for _ in range(n - 2):
        cur = ec_add(cur, G, a, p)
        orbit.append(cur)
    assert len(orbit) == n - 1

    # Build half-orbit k = 1..(n-1)//2 (modding out trivial +-1) AND full-orbit!
    # Use full orbit k = 1..n-1 so even y-dependent embeddings get full visibility!
    M = n - 1
    ks = list(range(1, n))
    labels_half = [1 if k < n // 2 else 0 for k in ks]

    Gx, Gy = G
    p2 = p * p

    embs = {name: [] for name in [
        "1. Affine x(P)",
        "2. Slope y(P)/x(P)",
        "3. Doubling x(2P)/x(P)",
        "4. Chord jet lambda(P,G)",
        "5. GLV C3-inv x(P)^3",
        "6. Legendre pair (x/p, (x-Gx)/p)",
        "7. Div-poly psi3(P)/(4y^2)",
        "8. Hensel p-adic digit (non-anom)",
        "9. 3-pt curvature d2x(P)",
        "10. Velu 3-isogeny x+28/x^2",
    ]}

    for idx, P in enumerate(orbit):
        x, y = P
        inv_x = pow(x, p - 2, p) if x != 0 else 0
        # 1. Affine x
        embs["1. Affine x(P)"].append(x / p)
        # 2. Slope y/x
        embs["2. Slope y(P)/x(P)"].append(((y * inv_x) % p) / p)
        # 3. Doubling ratio x(2P)/x(P)
        P2 = orbit[(2 * (idx + 1) - 1) % M] if (2 * (idx + 1)) % n != 0 else (0, 0)
        embs["3. Doubling x(2P)/x(P)"].append(((P2[0] * inv_x) % p) / p)
        # 4. Chord jet lambda(P, G)
        if x != Gx:
            lam_g = ((y - Gy) * pow((x - Gx) % p, p - 2, p)) % p
        else:
            lam_g = 0
        embs["4. Chord jet lambda(P,G)"].append(lam_g / p)
        # 5. GLV C_3-invariant x^3 mod p
        embs["5. GLV C3-inv x(P)^3"].append((pow(x, 3, p)) / p)
        # 6. Legendre pair mapped to {0, 0.25, 0.5, 0.75}
        l1 = 1 if (x != 0 and pow(x, (p - 1) // 2, p) == 1) else 0
        dx = (x - Gx) % p
        l2 = 1 if (dx != 0 and pow(dx, (p - 1) // 2, p) == 1) else 0
        embs["6. Legendre pair (x/p, (x-Gx)/p)"].append((2 * l1 + l2) / 4.0)
        # 7. 3rd division polynomial psi_3(x) / (4*y^2) mod p
        psi3 = (3 * pow(x, 4, p) + 12 * b * x) % p
        den4y2 = (4 * y * y) % p
        val7 = (psi3 * pow(den4y2, p - 2, p)) % p if den4y2 != 0 else 0
        embs["7. Div-poly psi3(P)/(4y^2)"].append(val7 / p)
        # 8. Hensel p-adic lift formal coordinate digit mod p^2
        if y != 0:
            xt, yt = hensel_lift_y(x, y, a, b, p)
            z_p2 = ((-xt) * pow(yt, -1, p2)) % p2
            embs["8. Hensel p-adic digit (non-anom)"].append((z_p2 // p) / p)
        else:
            embs["8. Hensel p-adic digit (non-anom)"].append(0.0)
        # 9. 3-point local trajectory curvature x(P+2G) - 2*x(P+G) + x(P) mod p
        P_p1 = orbit[(idx + 1) % M]
        P_p2 = orbit[(idx + 2) % M]
        curv = (P_p2[0] - 2 * P_p1[0] + x) % p
        embs["9. 3-pt curvature d2x(P)"].append(curv / p)
        # 10. Velu 3-isogeny abscissa x + 28 / x^2 mod p
        val10 = (x + 28 * inv_x * inv_x) % p if x != 0 else 0
        embs["10. Velu 3-isogeny x+28/x^2"].append(val10 / p)

    results = {}
    for name, vals in embs.items():
        phase = [cmath.exp(2j * math.pi * v) for v in vals]
        w_ratio, ent = spectral_probe(phase)
        z_sig = pearson_sigma(vals, ks)
        acc = mlp_heldout_acc([2.0 * v - 1.0 for v in vals], labels_half)
        results[name] = (w_ratio, ent, z_sig, acc)
    return results


def main():
    print("=" * 84)
    print("BRIDGE 19: MULTI-SCALE GEOMETRIC EMBEDDING METAL DETECTOR (10 GEOMETRIES x 3 SCALES)")
    print("=" * 84)

    # Positive control first: prove our detector fires at 100% when a real geometry exists!
    run_positive_control_anomalous()

    # Three growing prime-order secp256k1-type curves: p ~ 1000, ~4000, ~16000!
    curves = [
        find_secp_prime_curve(950),
        find_secp_prime_curve(4000),
        find_secp_prime_curve(16000),
    ]
    all_res = []
    for p, n, G in curves:
        print(f"\n--- Scale: E: y^2 = x^3 + 7 mod {p} (|E| = {n} PRIME, p mod 12 = {p%12}) ---")
        res = eval_10_embeddings_on_curve(p, n, G)
        all_res.append((p, n, res))
        for name, (wr, ent, zs, acc) in res.items():
            print(f"  {name:34s} | Welch={wr:4.2f}x | Ent={ent:.3f} | |r|={zs:4.2f}s | MLP={acc*100:4.1f}%")

    # Scaling verdict: check if ANY embedding persistently beats white noise across ALL 3 scales!
    print("\n=== MULTI-SCALE SCALING VERDICT (Persistent Signal = Welch > 2.0x OR MLP > 56% at ALL 3 scales) ===")
    any_persistent = False
    for name in all_res[0][2].keys():
        wrs = [r[name][0] for (_, _, r) in all_res]
        accs = [r[name][3] for (_, _, r) in all_res]
        pers = all(w > 2.0 for w in wrs) or all(a > 0.56 for a in accs)
        if pers:
            any_persistent = True
        status = "PERSISTENT SIGNAL!" if pers else "WHITE-NOISE FLOOR"
        print(f"  {name:34s} | Welch=[{wrs[0]:.2f}x, {wrs[1]:.2f}x, {wrs[2]:.2f}x] | "
              f"MLP=[{accs[0]*100:.1f}%, {accs[1]*100:.1f}%, {accs[2]*100:.1f}%] -> {status}")

    assert not any_persistent, "Unexpected persistent signal found — investigate immediately!"
    print("\nALL BRIDGE 19 MULTI-SCALE METAL-DETECTOR CHECKS PASSED!")


if __name__ == "__main__":
    main()
