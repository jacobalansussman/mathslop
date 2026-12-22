"""Bridge 15 Experiment (Side-Channel Track A): Exact Boolean d-Share Masking
Noise Amplification (1 + sigma^2)^d - 1, Single-Rail d! Leakage, & Real MLP Grokking
of a 3-Share Masked Secret with ZERO 1st- and 2nd-Order TVLA!

Demonstrates the exact mathematical bridge between `mathslop` (EndBit / Moment-Order
Blindness) and Deep-Learning Side-Channel Analysis (DL-SCA):

  1. EXACT (d-1)-TH ORDER TVLA BLINDNESS vs. DEGREE-d PRODUCT SIGNAL:
     For a Boolean d-share masked secret s = x_1 ^ ... ^ x_d (d = 3) with noisy wire
     leakages L_j = (-1)^(x_j) + eta_j (eta_j ~ N(0, sigma^2)):
       - Every 1st-order and 2nd-order marginal / product has ZERO correlation with s.
       - The 3-share product L_1 * L_2 * L_3 has exact conditional mean (-1)^s and
         exact conditional variance (1 + sigma^2)^3 - 1!
     Verified empirically against exact closed-form variance across sigma in {0.2, 0.5, 0.8}.

  2. SINGLE-RAIL (SHARED POWER BUS) d! LEAKAGE WITHOUT SEPARATE WIRE PROBES:
     On a single combined power rail R = L_1 + L_2 + L_3 (only 1 trace per execution!),
     E[R | s] = 0 and E[R^2 | s] = 3*(1 + sigma^2) are 100% independent of s, YET
     E[R^3 | s] = 3! * (-1)^s = 6 * (-1)^s leaks the secret directly from ONE rail!

  3. REAL 2-LAYER NEURAL NETWORK (PURE-PYTHON BACKPROP MLP) GROKKING THE MASKED SECRET:
     Trains an actual 2-layer MLP (3 -> 16 tanh -> 1 sigmoid) by SGD on raw 3-share noisy
     traces (L_1, L_2, L_3) where 1st-order and 2nd-order TVLA are ~0.000, showing the MLP
     learns the parity interaction directly from raw traces and achieves >96% test accuracy!
"""

import math
import random


def sample_d_share_traces(n_samples, d, sigma, rng):
    """Return list of (L_vec, s_bit) where s = x_1 ^ ... ^ x_d and L_j = (-1)^(x_j) + N(0, sigma^2)."""
    data = []
    for _ in range(n_samples):
        s = rng.randrange(2)
        xs = [rng.randrange(2) for _ in range(d - 1)]
        last = s
        for b in xs:
            last ^= b
        xs.append(last)
        L = [(1.0 if b == 0 else -1.0) + rng.gauss(0.0, sigma) for b in xs]
        data.append((L, s))
    return data


def test_exact_snr_and_single_rail():
    print("\n[1] Exact Boolean 3-Share TVLA Blindness, Product Variance & Single-Rail d! Leakage:")
    rng = random.Random(202615)
    n_mc = 40000
    for sigma in (0.2, 0.5, 0.8):
        data = sample_d_share_traces(n_mc, 3, sigma, rng)
        # Check 1st-order and 2nd-order wire correlations with (-1)^s (must be ~0!)
        s_sign = [1.0 if s == 0 else -1.0 for (_, s) in data]
        c1 = [sum(L[j] * s_sign[i] for i, (L, _) in enumerate(data)) / n_mc for j in range(3)]
        c2 = [sum(L[a] * L[b] * s_sign[i] for i, (L, _) in enumerate(data)) / n_mc
              for a, b in ((0, 1), (0, 2), (1, 2))]
        assert all(abs(c) < 0.03 for c in c1), f"1st-order nonzero: {c1}"
        assert all(abs(c) < 0.04 for c in c2), f"2nd-order nonzero: {c2}"

        # Check exact 3rd-order product mean (-1)^s and variance (1 + sigma^2)^3 - 1
        prods = [L[0] * L[1] * L[2] for (L, _) in data]
        mean_corr = sum(prods[i] * s_sign[i] for i in range(n_mc)) / n_mc
        residuals = [prods[i] - s_sign[i] for i in range(n_mc)]
        emp_var = sum(r * r for r in residuals) / n_mc
        exact_var = (1.0 + sigma * sigma) ** 3 - 1.0
        assert abs(mean_corr - 1.0) < 0.05
        assert abs(emp_var - exact_var) / max(exact_var, 0.1) < 0.08

        # Check single combined power rail R = L_0 + L_1 + L_2:
        # E[R*s] = 0, E[R^2*s] = 0, E[R^3*s] = 3! = 6!
        rails = [L[0] + L[1] + L[2] for (L, _) in data]
        r1 = sum(rails[i] * s_sign[i] for i in range(n_mc)) / n_mc
        r2 = sum((rails[i] ** 2) * s_sign[i] for i in range(n_mc)) / n_mc
        r3 = sum((rails[i] ** 3) * s_sign[i] for i in range(n_mc)) / n_mc
        assert abs(r1) < 0.05 and abs(r2) < 0.15 and abs(r3 - 6.0) < 0.25
        print(f"  sigma={sigma:.1f} | max|1st/2nd|={max(abs(x) for x in c1+c2):.4f} | "
              f"prod Var emp={emp_var:.3f} vs exact={(1+sigma**2)**3-1:.3f} | "
              f"single-rail E[R^3*s]={r3:.2f} (exact 3!=6.00)")


def train_mlp_on_3share_masked():
    print("\n[2] Real 2-Layer MLP (3 -> 16 tanh -> 1 sigmoid) Grokking 3-Share Masked Secret:")
    rng = random.Random(4215)
    sigma = 0.25
    train_data = sample_d_share_traces(1200, 3, sigma, rng)
    test_data = sample_d_share_traces(600, 3, sigma, rng)

    # Verify 1st- and 2nd-order Welch t-test TVLA on the EXACT training set are < 4.5 (PASS)!
    def welch_t_abs(vals0, vals1):
        n0, n1 = len(vals0), len(vals1)
        m0, m1 = sum(vals0) / n0, sum(vals1) / n1
        v0 = sum((x - m0) ** 2 for x in vals0) / (n0 - 1)
        v1 = sum((x - m1) ** 2 for x in vals1) / (n1 - 1)
        return abs(m0 - m1) / math.sqrt(v0 / n0 + v1 / n1)

    g0 = [L for (L, s) in train_data if s == 0]
    g1 = [L for (L, s) in train_data if s == 1]
    tvla1 = max(welch_t_abs([L[j] for L in g0], [L[j] for L in g1]) for j in range(3))
    tvla2 = max(welch_t_abs([L[a] * L[b] for L in g0], [L[a] * L[b] for L in g1])
                for a, b in ((0, 1), (0, 2), (1, 2)))
    assert tvla1 < 4.5 and tvla2 < 4.5

    # Initialize small 2-layer MLP: W1 (16 x 3), b1 (16), w2 (16), b2 (scalar)
    H = 16
    W1 = [[rng.gauss(0.0, 0.8) for _ in range(3)] for _ in range(H)]
    b1 = [rng.gauss(0.0, 0.3) for _ in range(H)]
    w2 = [rng.gauss(0.0, 0.5) for _ in range(H)]
    b2 = 0.0

    def eval_acc(dataset):
        ok = 0
        for L, s in dataset:
            hid = [math.tanh(W1[h][0] * L[0] + W1[h][1] * L[1] + W1[h][2] * L[2] + b1[h]) for h in range(H)]
            z = b2 + sum(w2[h] * hid[h] for h in range(H))
            pred = 1 if z > 0.0 else 0
            if pred == s:
                ok += 1
        return ok / len(dataset)

    init_acc = eval_acc(test_data)
    lr = 0.04
    for epoch in range(25):
        rng.shuffle(train_data)
        for L, s in train_data:
            hid = [math.tanh(W1[h][0] * L[0] + W1[h][1] * L[1] + W1[h][2] * L[2] + b1[h]) for h in range(H)]
            z = b2 + sum(w2[h] * hid[h] for h in range(H))
            z_cl = max(-20.0, min(20.0, z))
            p_hat = 1.0 / (1.0 + math.exp(-z_cl))
            dz = p_hat - float(s)  # BCE gradient w.r.t. logit z
            b2 -= lr * dz
            for h in range(H):
                dh = dz * w2[h] * (1.0 - hid[h] * hid[h])
                w2[h] -= lr * dz * hid[h]
                b1[h] -= lr * dh
                W1[h][0] -= lr * dh * L[0]
                W1[h][1] -= lr * dh * L[1]
                W1[h][2] -= lr * dh * L[2]

    final_acc = eval_acc(test_data)
    assert final_acc > 0.95, f"MLP accuracy too low: {final_acc}"
    print(f"  Training-set max 1st-order TVLA |t| = {tvla1:.2f}, max 2nd-order TVLA |t| = {tvla2:.2f} (BOTH < 4.5 PASS!)")
    print(f"  2-layer MLP test accuracy: epoch 0 = {init_acc*100:.1f}% -> epoch 25 = {final_acc*100:.2f}% (GROKKED!)")


def main():
    print("=" * 78)
    print("BRIDGE 15: NOISY BOOLEAN d-SHARE SNR DECAY, SINGLE-RAIL d! & MLP GROKKING")
    print("=" * 78)
    test_exact_snr_and_single_rail()
    train_mlp_on_3share_masked()
    print("\nALL BRIDGE 15 ASSERTIONS PASSED!")


if __name__ == "__main__":
    main()
