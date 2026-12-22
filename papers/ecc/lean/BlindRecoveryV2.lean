module

public import BlindRecoveryV2.PigeonholeHyperplanes
public import BlindRecoveryV2.QuarticMoment4D
public import BlindRecoveryV2.SymTensor4
public import BlindRecoveryV2.LinearD3Recovery
public import BlindRecoveryV2.CM2DRecovery
public import BlindRecoveryV2.CMStage1Barriers
public import BlindRecoveryV2.ZeroBitQueryLB
public import BlindRecoveryV2.AnalyticProny
public import BlindRecoveryV2.Sqrt2EscapeBarrier
public import BlindRecoveryV2.HexagonRing
public import BlindRecoveryV2.HexagonKernelIdentity
public import BlindRecoveryV2.HexagonFourierLB
public import BlindRecoveryV2.Genus2RMRecovery

@[expose] public section

/-!
# `BlindRecoveryV2` — Stage 1/2/3 Formalization Suite for ECC Blind Recovery & CM Barriers

Top-level export of all zero-cheat, standard-axioms-only results extending Paper 2 (`hexagon:2612.05203`):
1. `BlindRecoveryV2.PigeonholeHyperplanes` — `O(r)` 5-point pigeonhole 4D finder & 1-line `(r+1)` 2D CM finder.
2. `BlindRecoveryV2.QuarticMoment4D` — Minimality of degree 4, blind mod-`r` quartic `p₂`, `O(ℓ²)` CRT bound.
3. `BlindRecoveryV2.SymTensor4` — Generic & degenerate `Sym² → Sym³` linear-independence engine.
4. `BlindRecoveryV2.LinearD3Recovery` — Unconditional `O(1)` linear `D³(p₂)` recovery of `x : ZMod ℓ`.
5. `BlindRecoveryV2.CM2DRecovery` — Unified 2D CM 3-scalar blind invariant & `O(1)` closed-form recovery (`secp256k1` etc.).
6. `BlindRecoveryV2.CMStage1Barriers` — Exact `secp256k1` (`1/3 M`) vs `ℤ[i]` (`1/2 M`) covering bounds, universal quadratic-order norm-ball bound, and rank-`r` `c = 2` invariance.
7. `BlindRecoveryV2.ZeroBitQueryLB` — Tight `Ω(r)` adversary query lower bounds in 2D and 4D for 0/1 zero-bit oracles.
8. `BlindRecoveryV2.AnalyticProny` — Exact `O(1)`-probe (`2d ≤ 32`) Prony annihilator uniqueness via Hankel-Vandermonde factorization & 4-fold sine 16-term exponential expansion.
-/

end
