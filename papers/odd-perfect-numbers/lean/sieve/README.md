# Odd perfect number sieve audit, Lean verification
Lean 4.37.1 and Mathlib v4.37.1, checked. The top-level audit is OPNFinal.lean. The compiler's final axiom report is opn-final.log.
- OPNTable.restricted_least_prime_482: the least prime divisor is below exp(48.2) if all nonspecial exponents are 2 or 4.
- OPNTable.exceptional_mass_4835: if the least prime divisor is at least exp(48.35), nonspecial exponents other than 2 or 4 contribute reciprocal mass greater than 0.001.
- NewBounds.least_prime_505_or_exceptional_mass: if the least prime divisor is at least exp(50.5), nonspecial exponents whose exponent plus one is divisible by neither 3 nor 5 contribute reciprocal mass greater than 0.001. NewBounds.least_prime_505 gives the least-prime bound if the exceptional set is empty.
- NewBounds.broad_actual_grid_induction is the actual-prime 311-step induction, rather than a test of arithmetic alone.
- OPNTable.exceptional_count_10quintillion: when every prime factor is at least 10^22, there are strictly more than 10^19 exceptional nonspecial primes of the latter kind.
The theorems use two explicit external hypotheses: RRBounds, stating the Ramaré–Rumely estimates (Theorems 1 and 2, Tables 1 and 2, https://ramare-olivier.github.io/Maths/rumely.pdf), and OPN.LargeSieveInput, stating the large sieve for finite intervals with the inclusive sieve level (Fletcher–Nielsen–Ochem, Proposition 1, or Yamada, Lemma 1). These results are not proved in the project. There are no sorryAx dependencies. These runs use native_decide for finite arithmetic, which trusts Lean's native compiler.
Reproduce with lake exe cache get and lake build Verification. Explicit source modules and lockfiles are included; native computations may take several minutes.
The results neither settle unrestricted existence nor verify the later growing-cutoff, exceptional-count refinements, or other research drafts.
