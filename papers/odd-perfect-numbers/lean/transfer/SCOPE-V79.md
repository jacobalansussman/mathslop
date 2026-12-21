# Scope and verification audit — completed prime transfer and odd-perfect 5/16 theorem

## Outcome
The final source proves the manuscript's prime-multiplier transfer at ABC exponent 1001/1000 and its odd-perfect 5/16 consequence. These are conditional theorems. No ABC theorem, existence/nonexistence of odd perfect numbers, unrestricted Ore conjecture, or cubic denominator conjecture is asserted.

Final entry point: src/MultiplierTransferOddPerfectV79.lean.
The final raw compiler output is logs/odd-perfect-v79.log.
The process exit code was observed as 0. The release inventory records source hashes.

## Exact ABC hypothesis
MultiplierTransfer.ABC1001 means:
there exists a positive natural C such that for all positive natural a,b,c,
a+b=c and Nat.Coprime a b imply
  c^1000 <= C * (product of the distinct prime divisors of a*b*c)^1001.
This is the usual positive-rational abc inequality at exponent 1001/1000.
The local definition MultiplierTransferRadical.ABC1001At C is the same statement with c substituted by a+b.
ABC is an ordinary explicit theorem hypothesis, not a new axiom declaration.

## User entry point discharged
MultiplierTransferGlobal.abc1001_prime_multiplier_transfer :
  MultiplierTransfer.ABC1001 -> MultiplierTransfer.PrimeMultiplierTransferTarget.

The target definition was preserved from the earlier checked V8 source. It states the existence of a positive uniform natural K such that for all positive odd squares m, odd prime x, positive coprime U,D satisfying
  U*(x*m)=D*((x+1)*sigma(m)),
and every prime P dividing m*x with U<P,
  P^16 <= K*((m*x)*U^2)^5.
The underlying newly proved global_prime_multiplier_transfer is slightly stronger: it does not need the oddness of x or coprimality of U,D as separate hypotheses.

## Odd-perfect consequence
MultiplierTransferGlobal.conditional_odd_perfect_five_sixteenths :
  ABC1001 ->
  exists K : Nat, 0<K and for every positive odd N with Nat.Perfect N,
  every prime P dividing N satisfies P^16 <= K*N^5.

This uniform integer-power statement implies P^+(N) << N^(5/16), with no epsilon loss. It applies to every prime divisor, not merely a separately supplied largest prime.
Nat.Perfect is used directly. The preserved, rechecked perfect_sigma_iff identifies it with sigma(N)=2*N for positive N.
The prior checked Euler-exponent theorem is reused and recompiled. It proves exactly one odd prime exponent (the special prime and its exponent are 1 mod 4). For a prime divisor of exponent one, its complement is proved to be a square. For exponent at least two, an unconditional component argument gives the required stronger bound.

## Arithmetic obligations completed after V65
1. All cases where square supplier bases divide canonical e are now connected to the original multiplier equation:
   - a square of a supplier base divides e;
   - its supplier p-valuation is at least two;
   - two distinct square supplier bases divide e;
   - otherwise exactly one such base has valuation one in e and supplier valuation one.
2. The remaining square suppliers are proved to carry between two and three units of p-valuation.
3. The unique dividing-base split is exact:
   - if it divides the supplier cofactor product M, coprimality proves the product contains the base and its own cofactor;
   - otherwise it divides the residual weight C. The residual-product estimate uses only the other square suppliers.
   No factor is counted in both C and M.
4. The full a=4,t=0 supplier bound has no no-square-divisor restriction left.
5. For every even supplying exponent a>=6, the ABC inequality with A eliminated yields the needed bound.
6. The positive-t cases a=2,4 use the proved lower bound p^t<=2*d.
7. The a=2,t=0 branch is unconditional: both quadratic resultant certificates, their positivity/size bounds, cofactor cancellation, supplier gap and exponent arithmetic are connected.
8. The exceptions p|U*D and P<p are proved directly. The inequality U>D is derived from the original balance.
9. All branches are assembled, supplier existence is derived from the original equation, and the final conversion to P^16 is proved.
10. Primes internal to the square m are handled by an unconditional component argument.

The final theorems assume no unproved resultant, carry, supplier, valuation, gap, size, radical-saving or branch-classification premise.

## Explicit constants
primeSupplierConstant, primeTransferConstant and oddPerfectTransferConstant are defined in source. They are uniform and intentionally very loose. They depend only on the explicit ABC constant. The proof avoids evaluating enormous constants unnecessarily; no numerical approximation is used.

## Provenance and preservation
Lean version: 4.37.1, commit 6be762c4573d467cf3159beda61a8e74cc269a36.
Mathlib commit: 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.
The pinned revisions are recorded in VERSIONS.txt.
V8 and prior checked files were not overwritten. V79 combines their source with the new source, collecting imports at the beginning; the original V8 source is included separately.

## Reproduce

From a pinned Mathlib v4.37.1 checkout run `lake env lean /path/to/src/MultiplierTransferOddPerfectV79.lean`. See `VERSIONS.txt` for the exact revision.

## Trust and logs
AXIOMS-V79.txt contains the full printed axiom dependency entries, including multiline entries, extracted from the successful final log.
All reported dependencies are standard Lean foundations: propext, Classical.choice and Quot.sound (or subsets). The successful log contains no sorryAx or errors. The final source has no sorry/admit or axiom declarations.
Failed intermediate builds are omitted from this release. Their temporary errors, sorryAx or kernel failure artifacts are not proof evidence. A constant-comparison proof that exceeded kernel recursion limits was replaced with symbolic sum bounds; the final build is successful.
Warnings about deprecated names, unused hypotheses, or large exponent evaluation thresholds are not proof holes.

## Scope not claimed by this deliverable
The separate arbitrary-composite-multiplier exponent 19/6, the prime-multiplier 51/16 estimate at ABC exponent 1.01, the 3/8 hypothetical-cubic-counterexample restriction, and the manuscript's repeated-overlap asymptotic corollaries are not newly certified here. Earlier checked Ore equivalences remain included as provenance, but no reverse implication to unrestricted Ore is asserted.
No substantive mathematical assertion needed for the proved 5/16 transfer was found false.
