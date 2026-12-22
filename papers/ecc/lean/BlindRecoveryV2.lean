module

public import BlindRecoveryV2.PigeonholeHyperplanes
public import BlindRecoveryV2.QuarticMoment4D
public import BlindRecoveryV2.SymTensor4
public import BlindRecoveryV2.LinearD3Recovery
public import BlindRecoveryV2.CM2DRecovery

@[expose] public section

/-!
# BlindRecoveryV2: Stage 2/3 Upgrades for 4D & CM 2D Blind ECDLP Recovery

Top-level export of all zero-cheat, zero-axiom improvements over Paper 2 (`hexagon:2612.05203`):
1. `PigeonholeHyperplanes`: `O(r)` 5-point pigeonhole blind hyperplane finder in `ℙ³(𝔽_r)` and
   `r + 1` 1-line blind finder in `ℙ¹(𝔽_r)`.
2. `QuarticMoment4D`, `SymTensor4`, & `LinearD3Recovery`: Minimality of degree 4
   (`p₁(Z) = ℓ ‖Z‖²`), 100% blind mod-`r` computation of `p₂(Z) = ∑ (m_i · Z)^4`, `O(ℓ²)` CRT
   coefficient bound (`≤ 64 ℓ²`), and unconditional `O(1)` linear `D³(p₂)` recovery of `x ∈ ZMod ℓ`
   for all odd primes `ℓ`.
3. `CM2DRecovery`: Unified 3-scalar `(invA², invA * b₀, invA * b₁)` blind recovery across all
   imaginary quadratic orders `QuadOrder t n` (including `secp256k1` `D = -3` and all 9 Heegner
   discriminants) with `O(1)` closed-form secret extraction.
-/

end
