# OverlapElementary — completed elementary theorem and conditional conclusions

## Outcome
The pages 2–3 elementary theorem and block corollaries are now verified end to end in Lean 4.37.1/mathlib v4.37.1. This supersedes the scope limitations of the earlier partial checkpoint, which remains intact.

Main theorem:
    at_most_two_primes {n : ℕ} (hn : 1 < n) (ho : Odd n)
      (hc : n.primeFactors.card ≤ 2) : n < R n * (D n)^3

Here S n is mathlib's sigma 1 n, R n is the product of the distinct prime factors, D n = n/gcd(n,S n), and F n = n/(R n * D n^3) as a rational number. F_lt_one gives the literal strict F(n)<1 statement; F_le_one includes n=1. There are no extra deficiency, exponent, prime-size, or divisor-sum hypotheses.

## Completed proof chain
* OverlapReduction: exact cross-gcd cancellation, D(p^a q^b)=AB, prime-power quotients, geometric identities, determinant divisibilities, and the discrete power-gap argument.
* OverlapPairData: determinant positivity/parity, the strict ratio bounds, and the assembled Delta>=3 and Delta=pA branches.
* OverlapDeltaOne: coefficient bounds, weighted reciprocal inequality, B>1 and B=1 branches, the power-exponent classification, and all small exceptional divisibility contradictions. all_branches has only the exact prime-power data hypotheses.
* OverlapFromPrimePowers: constructs that data from arbitrary distinct odd primes and positive exponents and proves its value equals the actual F expression.
* OverlapTwoPrime: handles one prime power and decomposes every n>1 with at most two distinct prime factors. This is the end-to-end wrapper, not a conditional estimate on independently supplied cancellation parameters.
* OverlapBlockCorollary: proves radical multiplicativity over coprime blocks, denominator-product divisibility, and that E is a natural number. pairs_block_bound proves the 10^16 bound for arbitrary finite positive odd pairwise-coprime blocks with at most two prime factors each, under E<=215443. pairs_no_shared_prime_bound proves F(product blocks)<=1 under the PDF's literal condition that no prime from one block divides another block's divisor sum. It also proves D(product)=product D under this no-cross condition.

The large-range numerical argument is certified by a direct polynomial inequality rather than relying on an informal monotonicity assertion. Every exceptional prime candidate is checked symbolically or by Lean's kernel-checked finite casework.

## Page 6
### Ten deletions: checked conditional implication
OverlapElementary.lean proves ten_deletions_log and ten_deletions_impossible using actual OPN/divisor-sum/radical/denominator definitions from the unchanged prior OddPerfectConditional.lean.

Only a supplied set J of ten distinct prime factors must satisfy the proposed 10^16 bound for their full-component deletions. No success is assumed for the other deletions. The radical estimate and the lower bound 10^1500<N are explicit theorem arguments; they are not proved here. Nielsen is unnecessary once J with cardinality ten is supplied.

OverlapTenDeletionBounds gives
    N^3 < 2^234 * (10^16)^260,
the same exact constant as 2^234*10^4160. The logarithmic calculation yields the N<10^1411 contradiction. The formalization does not prove that ten successful deletions exist.

### Original one-weight obstruction: checked universal form
original_weights_impossible proves that there is no function w on the natural numbers satisfying 1<=w(p)<=p^3 for every odd prime and the original one-weight local test at exponent 160 for every odd prime. The actual geometric divisor sum and its full prime factorization occur in the theorem.

The proof checks oddness of the divisor sum, its prime-factor product identity, the exact inequality 3^39>10^16, and the logarithmic bootstrap. It uses five weak bootstrap iterations to reach the same contradiction, rather than the PDF's four strict iterations.

The separate finite four-level closure claim on page 6 is NOT formalized in this bundle. This is the sole optional original-weight variant left outside the exported statements. The universal obstruction is complete. Neither obstruction proves the unrestricted conjecture or supplies a counterexample to it.

## Source inspection and scope
Inputs:

Both were read. Pages 2, 3, and 6 were rendered and visually inspected, resolving the symbols lost in text extraction. The special-branch fractions and the alpha/beta expressions agree with the checked reconstruction. No mathematical gap was found in the assigned elementary theorem or block corollaries.

This subtask did not run or formalize the four finite certificates on pages 4–5 or rerun Python's pair spot checks. Such spot checks are not used by the two-prime theorem.

## Verification and trust
Lean: 4.37.1, commit 6be762c4573d467cf3159beda61a8e74cc269a36.
Mathlib: v4.37.1, commit 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.
The included native logs record the successful final compiler outputs. The aggregate audit imports the completed modules, prints their exact signatures, and audits their axioms. A clean reproduction run rebuilt all 13 modules from the included sources into a fresh object directory and exited 0. Final exported results use only propext, Classical.choice and Quot.sound; no sorryAx, custom axiom, admit or native_decide is used.

The unchanged prior dependency OddPerfectConditional.lean is included. Its SHA-256 is
2902639fc38d2883ee00214b9c7d1d3c69f04d6c59cc379724b3c88ee73ac5bb.
The recorded rebuild succeeded.


