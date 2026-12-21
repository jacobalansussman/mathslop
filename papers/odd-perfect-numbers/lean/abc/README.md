# Odd perfect numbers: the conditional largest-prime bound

Lean verified `OddPerfectABC.largest_prime_bound` end to end, based on the
19 December 2026 draft “Using abc to bound the largest prime”
([Odd-perfect-abc.pdf](../../03-Structure/Odd-perfect-abc.pdf), three pages).

If the rational abc inequality at exponent 101/100 holds with a fixed
positive constant K, there is a fixed positive C such that every odd
perfect integer N with largest prime factor P satisfies
P <= C * N^(20/61). This does not assert abc or nonexistence of odd
perfect numbers. Once K is supplied one permitted C is

    exp((20/61) * ((200/101)*log(max(1,K)) + 6*log(2)
                   + log(256*5760^4)/5)).

The abc hypothesis is a theorem argument, not a Lean axiom. The Lean
kernel audit reports only [propext, Classical.choice, Quot.sound].
No sorry, native_decide, or external certificate checker is used.

Proof map:
- The prime-power and divisor-sum factorisation, supplier selection and
  parity argument reduce the exponent-one case. The square remainder
  is obtained directly from parity rather than assumed via Euler's form.
- The high-exponent branch applies abc to the resulting coprime sum and
  bounds the radical. The largest-prime exponent >= 2 branch needs no abc.
- For exponents 2 and 4, Lean checks the proper-divisor deficit, the
  small-supplier selection and all six integral polynomial certificates.
  These are concrete resultant identities checked by ring, with their
  positivity and upper bounds checked by elementary inequalities; no
  general resultant or root bound is assumed.
- The final theorem combines all branches and proves the exponent 20/61.

The draft's source for abc is not imported or independently checked here;
only its stated inequality is used. The earlier sieve and least-prime
bounds are not dependencies.

Reproduce with Lean/Mathlib v4.37.1: from this directory, run `lake exe cache get`, then
`lake env lean OddPerfectABC.lean`. The included log records the standalone
check. The symbolic generator is optional; the emitted
certificates are included in the standalone Lean file.
