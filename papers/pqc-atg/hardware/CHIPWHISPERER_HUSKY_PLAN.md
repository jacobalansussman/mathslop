# ChipWhisperer Husky Hardware Validation Plan (`papers/pqc-atg/hardware/`)

Plug-and-play bare-metal hardware experiment suite translating our machine-verified side-channel and embedded PQC theorems in [`papers/pqc-atg/`](../README.md) (**65 Lean 4 files, 315 audited theorems**) onto a real **ChipWhisperer Husky** (200 MS/s, 12-bit ADC, hardware SAD trigger) with a Cortex-M4 target (**CW312T-SAM4S**, **CW308T-STM32F3**, or **CW308 UFO**).

> **Scope & Verification Note:** All algebraic bounds referenced below are kernel-verified in [`lean/PQCATG/`](../lean/PQCATG/) with zero `sorry` and zero custom axioms (`leanchecker --verbose --fresh PQCATG` exit 0). This folder adds real-silicon validation firmware and Husky capture scripts strictly inside `papers/pqc-atg/`.

---

## Hardware Setup Checklist (CW-Husky + Cortex-M4)

| Setting | Recommended Starting Value | Notes |
| --- | --- | --- |
| **Capture board** | ChipWhisperer Husky | 200 MS/s 12-bit ADC, hardware glitch/SAD trigger |
| **Target board** | CW312T-SAM4S or CW308T-STM32F3 | Standard ARM Cortex-M4 (`PLATFORM=CW312_SAM4S` or `CWLITEARM`) |
| **Clocking** | `scope.clock.clkgen_freq = 7.37e6` (or `24e6`), `adc_mul = 4` | Synchronous clock-locked sampling eliminates jitter |
| **ADC gain** | `scope.gain.db = 22` to `28` | Keep peaks within `[-0.4, +0.4]` (zero clipping!) |
| **Trigger** | `GPIO4` (`trigger_high()` / `trigger_low()`) for Projects 1, 3, 4; **Husky SAD trigger** for Project 2 | Lock directly onto the target cryptographic window |
| **Protocol** | SimpleSerial v2.1 (`SS_VER=SS_VER_2_1`) | Fast packet framing for 10k–50k trace campaigns |

---

## Project 1 (Weekend Demo): Bypassing 5th-Order TVLA on Real Silicon & Catching It Instantly with CF-TVLA

**Backing Theorems & Sims:**
- Bridge 15: [`NoisyDLSCACollapse.lean`](../lean/PQCATG/NoisyDLSCACollapse.lean) · [`bridge15_dl_sca_noisy_molien_and_mlp.py`](../experiments/bridge15_dl_sca_noisy_molien_and_mlp.py)
- Bridge 16: [`MomentAttackBypass.lean`](../lean/PQCATG/MomentAttackBypass.lean) · [`bridge16_dl_sca_tvla_bypass_and_neural_distinguisher.py`](../experiments/bridge16_dl_sca_tvla_bypass_and_neural_distinguisher.py)
- Bridge 26: [`PostTVLAAndHNPSieve.lean`](../lean/PQCATG/PostTVLAAndHNPSieve.lean) · [`bridge26_post_tvla_and_hnp_sieve.py`](../experiments/bridge26_post_tvla_and_hnp_sieve.py)
- Bridge 28: [`CFTVLACertification.lean`](../lean/PQCATG/CFTVLACertification.lean) · [`bridge28_cf_tvla_certification_audit.py`](../experiments/bridge28_cf_tvla_certification_audit.py)

**Ready-to-Use Code in This Folder:**
- Target C firmware: [`cw_husky_cftvla_target.c`](cw_husky_cftvla_target.c)
- Husky capture & analyzer (with `--simulate` dry run): [`cw_husky_cftvla_capture.py`](cw_husky_cftvla_capture.py)

### What It Demonstrates on Real Silicon
1. **Mode 0 (3-Share Boolean Masking Single-Rail $d!$ Leak — Bridge 15):**
   - Stores three uniform random Boolean shares $(s_0, s_1, s_2)$ with $s_0 \oplus s_1 \oplus s_2 = k$ in separate registers and toggles them simultaneously on a shared Cortex-M4 bus/power rail inside `trigger_high()..trigger_low()`.
   - **Expected Husky result:** 1st- and 2nd-order Welch's $t$-test pass (`|t| < 4.5`), while 3rd-order moment $R^3$ and a 2-layer MLP break the secret cleanly (matching `boolean_3share_single_rail_factorial_leakage`).
2. **Mode 1 (5th-Order TVLA-Blind Odd/Even Hamming-Weight Comb — Bridge 16):**
   - Draws a secret-conditioned Hamming weight from our exact 5-moment-matched distributions $D_0 = \{1, 3, 5, 7\}$ (probabilities `(16, 48, 48, 16)/128`, centered at `4`: `{-3,-1,+1,+3}`) vs. $D_1 = \{0, 2, 4, 6, 8\}$ (probabilities `(3, 36, 50, 36, 3)/128`, centered at `4`: `{-4,-2,0,+2,+4}`), and executes a constant-cycle bus toggle of that exact Hamming weight on `r0` (or `uint32_t` parallel byte-replicated toggle `0x01010101 * popword` for high SNR!).
   - **Expected Husky result:** Because `additive_noise_preserves_matched_moments` holds for *any* independent board thermal noise $\sigma$, **1st- through 5th-order TVLA all pass (`|t| < 4.5`)** across 20,000+ real Husky traces! Meanwhile, **CF-TVLA** ($\hat{\phi}_b(\omega) = \mathbb{E}[e^{i\omega X}]$) lights up way past `|z| = 4.5` at the comb fundamental frequency $\omega^* = \pi / \Delta_{\text{HW}}$, and our tiny ReLU distinguisher recovers the secret bit near **100% in $\le 10$ traces**!
3. **Mode 2 (2D Dual-Rail XOR Checkerboard — Bridge 26):**
   - Toggles two time-separated instructions (window $t_1$, window $t_2$) with uniform bit $u \in \{0, 1\}$ and $v = u \oplus k$.
   - **Expected Husky result:** Every 1D univariate TVLA order (`1..5`) is identically blind at both $t_1$ and $t_2$, while bivariate CF-TVLA $\mathbb{E}[e^{i(\omega_1 X_{t_1} + \omega_2 X_{t_2})}]$ catches it immediately.
4. **Mode 3 (Zero-Leakage Control):**
   - Independent random Hamming weight ignoring `k`, confirming both TVLA and CF-TVLA stay below `|z| = 4.5` and certifying the Lean-proved Bayes/TV all-NN accuracy ceiling `Acc <= 1/2 + TV/2`.

### Quick Run Commands
```bash
# 1. Host dry-run of the C firmware logic (verifies exact moment tables & modes):
cc -O2 -std=c99 -DHOST_SIM papers/pqc-atg/hardware/cw_husky_cftvla_target.c -o /tmp/cw_sim && /tmp/cw_sim && rm -f /tmp/cw_sim

# 2. Dry-run the full Husky analysis pipeline (12-bit quantized synthetic Husky traces):
python3 papers/pqc-atg/hardware/cw_husky_cftvla_capture.py --simulate --traces 12000

# 3. Live ChipWhisperer Husky capture (after flashing cw_husky_cftvla_target.c via CW build system):
python3 papers/pqc-atg/hardware/cw_husky_cftvla_capture.py --live --platform CW312_SAM4S --traces 20000 --mode 1
```

---

## Project 2 (Real Silicon ECDSA Break): SAD-Triggered Attention-Filtered DL-SCA + Whitened HNP Lattice Key Extraction

**Backing Theorems & Sims:**
- Bridge 17: [`ECDSALatticeNeuralSCA.lean`](../lean/PQCATG/ECDSALatticeNeuralSCA.lean) · [`bridge17_ecdsa_neural_hnp_and_attention_attack.py`](../experiments/bridge17_ecdsa_neural_hnp_and_attention_attack.py)
- Bridge 26: [`PostTVLAAndHNPSieve.lean`](../lean/PQCATG/PostTVLAAndHNPSieve.lean) · [`bridge26_post_tvla_and_hnp_sieve.py`](../experiments/bridge26_post_tvla_and_hnp_sieve.py)

### Experimental Protocol on CW-Husky
1. **Target firmware:** Flash `micro-ecc` (or a clean textbook `secp256k1` / NIST P-256 scalar multiplication ECDSA signer) on the SAM4S/STM32F3 target. Configure either (a) natural non-constant-time / MSB-zero leading-bit leakage, or (b) a realistic noisy 3- to 5-bit nonce MSB side channel.
2. **Husky SAD triggering:** Record 1 reference signing trace, select a 64-sample template right before the scalar-multiplication loop entry, and enable Husky's hardware SAD trigger (`scope.SAD.reference`, `scope.SAD.threshold`) to align **100–200 signing traces** with sub-cycle precision without needing a software trigger pin inside the crypto loop.
3. **3-stage recovery pipeline (direct port of `bridge17` + `bridge26`):**
   - **Stage 1 (3-Head Calibrated ReLU Nonce Decoder):** Predicts the leaked nonce MSBs + per-trace confidence margin $c_i$ on each signing trace.
   - **Stage 2 (Softmax Attention Trace Filter):** Ranks all 150 captured traces by calibrated confidence and selects the top $m \approx 30$–$60$ cleanest signatures (recall `attention_filtering_clean_batch_bound`: unfiltered LLL fails if even 1/30 signatures has a flipped MSB bit, while attention filtering lifts batch purity to `96–100%`!).
   - **Stage 3 (Whitened Kannan-HNP Lattice Reduction / Sieve):** Runs `fpylll` (BKZ-20 / LLL) or our whitened Set-Attention Siever (`hnp_target_short_vector_in_lattice`, `hnp_whitened_target_norm_bound`) to extract the **exact 256-bit ECDSA private key $d$** off real silicon.
4. **Deliverable figure:** Success rate vs. number of traces comparing (a) Unfiltered LLL (`~0%` at `10%` bit-error rate) vs. (b) Attention-Filtered LLL + Whitened Sieve (`~100%` recovery from real Husky traces).

---

## Project 3 (CHES / NIST PQC Round 2–3 Paper): Real Cortex-M4 `SQIsign2D` / `SQIsignHD` Kummer Theta Masking Break & Zero-Mult $\mathrm{Sp}_4/\mathrm{Sp}_8$ Shield

**Backing Theorems, Sims & Reference Code Audit:**
- Bridge 7: [`UnionKummerAttack.lean`](../lean/PQCATG/UnionKummerAttack.lean) · [`bridge7_union_kummer_sp4_break.py`](../experiments/bridge7_union_kummer_sp4_break.py)
- Bridge 10: [`SQIsignSp4Masking.lean`](../lean/PQCATG/SQIsignSp4Masking.lean) · [`bridge10_sqisign_sp4_molien_and_bench.py`](../experiments/bridge10_sqisign_sp4_molien_and_bench.py) · [`sqisign_sp4_bench.c`](../experiments/sqisign_sp4_bench.c)
- Bridge 14 & 29: [`HigherDimThetaMasking.lean`](../lean/PQCATG/HigherDimThetaMasking.lean) · [`SQIsignHD4DMasking.lean`](../lean/PQCATG/SQIsignHD4DMasking.lean) · [`bridge29_sqisignhd_4d_sp8_masking.py`](../experiments/bridge29_sqisignhd_4d_sp8_masking.py)

### Why This Is Publishable Hardware-Security Research
Our code audit of `SQIsign/the-sqisign` (`src/hd/ref/lvlx/theta_isogenies.c:150–168`, `theta_DBL_iter`) showed that the unmasked reference code caches a single `theta_structure_t` across `128+` consecutive doublings of secret-ideal-derived points in one signing call. On bare-metal Cortex-M4:
1. **Port [`sqisign_sp4_bench.c`](../experiments/sqisign_sp4_bench.c) directly to the CW-Husky Cortex-M4 target** (replacing `clock_gettime` with Cortex-M4 `DWT->CYCCNT` exact cycle counting and `trigger_high()`/`trigger_low()` around each doubling step).
2. **Benchmark & capture 4 masking modes on real Cortex-M4 silicon:**
   - **Mode A (Unmasked / Projective $V_4$-blinded):** Single cached Kummer frame (`1` frame) — vulnerable to horizontal CPA / blind Kummer recovery (`BlindKummerIsogeny.lean`).
   - **Mode B (Broken 2-frame `{I_4, H_4}` & 8-frame Diagonal $\langle D_1, D_2, D_3 \rangle$):** Our Molien + universal $\mathbb{P}^3$ syzygy $S_4 = 0$ collapses the degree-8 union space `495 → 85 → 69`, recovering the secret Kummer constants in just **68 unlabeled points** (and in 4D `SQIsignHD`, all 1,024 diagonal frames collapse `64×` to 16!).
   - **Mode C (Our Multiplication-Free Non-Abelian $K = 6$ & $K = 15$ $\mathrm{Sp}_4(\mathbb{F}_2)$ Shields):** Uses only `fp2` adds/subs/negations (`0` extra `fp2_mul`!), saturating union space to `195 > 128` (`1,036` sign-blind) and `3,876`.
   - **Mode D (Our 4D `SQIsignHD` Per-Call Single-Axis $H_k$ Shield):** Breaks 100% of diagonal-invariant 4D quartics (`100/100 → 0/100`) at `+4.2%` 1-axis / `+8.3%` 2-axis overhead (`0` extra `fp2_mul`).
3. **Deliverables:** Exact Cortex-M4 `DWT->CYCCNT` cycle table + real Husky power-trace TVLA / CF-TVLA / horizontal-correlation comparison across Modes A–D.

---

## Project 4 (Tight-RAM Embedded PQC): Cortex-M4 Peak-SRAM & Power Audit of Optimal MPCitH / VOLE Streaming Transcript DP

**Backing Theorems & Sims:**
- Bridge 31: [`MPCitHTranscriptSchedules.lean`](../lean/PQCATG/MPCitHTranscriptSchedules.lean) · [`bridge31_mpcit_streaming_transcript_dp.py`](../experiments/bridge31_mpcit_streaming_transcript_dp.py)

### Experimental Protocol on CW-Husky
1. Port the 8-round streaming MPCitH / VOLE transcript encoder (applicable to NIST Round 2 `FAEST`, `MQOM`, `SDitH`) onto Cortex-M4 (where SRAM is tightly constrained to 64–128 KB).
2. Measure exact stack/heap high-water mark via linker SRAM-fill watermarking (`0xA5A5A5A5` paint check): verify the exact **`52.5%` peak-SRAM reduction** (`40 → 19` transcript elements, matching our tight disjoint-interval dual `19 == 19`) and GGM seed-tree compression (`31.9×` at depth 8, `341.2×` at depth 12).
3. Capture Husky power traces across the streaming vs. store-all schedules to verify that optimal backward-adapted basis compression introduces zero additional side-channel leakage under CF-TVLA.

---

## Suggested Execution Order
1. **Start with Project 1** (`cw_husky_cftvla_target.c` + `cw_husky_cftvla_capture.py`) — validates your Husky rig, clock sync, gain, and CF-TVLA pipeline in one sitting with an immediate visual result.
2. **Next run Project 3** (`SQIsign2D` / `SQIsignHD` Cortex-M4 port of `sqisign_sp4_bench.c`) if you want the highest-impact PQC hardware paper, **or Project 2** (SAD-triggered ECDSA HNP) if you want a live real-silicon private-key extraction demo.
