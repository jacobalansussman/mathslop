# Checked manuscript corollaries — V93

## Result and exact scope
All final entry-point declarations compiled successfully with Lean 4.37.1 and pinned Mathlib. The final entry point is src/MultiplierTransferCorollariesV93.lean. No supplied manuscript/check script was executed. V79's 5/16 result remains preserved.

### Repeated factors, ABC exponent 1001/1000
Let sigma=ArithmeticFunction.sigma 1, tau=sigma 0, g=gcd(m,sigma(m)), r=g/radical(g).
Assume m>0 is odd and square, q is an odd prime, x=q^(v_q(m)+1), and K>0 is a natural integer equal to 2*x*H(m)/(x+1).
The final theorem conditional_repeated_factor_epsilon_family assumes only MultiplierTransfer.ABC1001, and gives a uniform B>0 such that for EVERY j>0:
  m^(j-1) <= B^j * ((44*j)^(44*j))^(2^(44*j)) * r^(22*j).
The rational harmonic-mean input is connected by the checked formal_rational_balance_iff to the integer equation 2*tau(m)*m*x=K*(x+1)*sigma(m).

This exact integer-power family encodes r >>_epsilon m^(1/22-epsilon): choose an integer j>=1 with 1/(22*j)<=epsilon; taking positive 22*j-th roots yields exponent (j-1)/(22*j). The Lean statements use natural-number powers rather than Real.rpow or asymptotic notation. The conversion sentence is mathematical interpretation of the checked family, not a separate Lean Real.rpow declaration.
The divisor-count estimate is proved, not assumed: tau(n)^k <= (k^k)^(2^k)*n for n>0,k>0.
No extra arithmetic bridging hypothesis remains.
The perfect matched case uses actual Nat.Perfect(m*x) and gives m<=B*r^22, with no epsilon loss.
The internal multiplier case is independently proved without ABC: m<=64*tau(m)^20*r^14 in the formal case; m<=2^20*r^14 in the perfect case.
Square m=1 is not silently excluded; the positive-integral formal/perfect assumptions control that case. q may divide m or be external; both are covered.

Exact ABC1001 input:
  exists C:Nat, C>0 and for all positive coprime a,b with a+b=c,
  c^1000 <= C*radical(a*b*c)^1001.
ABC itself is a theorem parameter, not a proved assertion or new Lean axiom.

### Cubic-counterexample restriction, ABC exponent 101/100
conditional_cubic_counterexample_restriction assumes ONLY MultiplierTransferCubic.ABC101:
  exists C:Nat, C>0 and for all positive coprime a,b with a+b=c,
  c^100 <= C*radical(a*b*c)^101.
For n>0 odd, sigma(n)<2*n, not 4|sigma(n), and
  10^16*radical(n)*(n/gcd(n,sigma(n)))^3 < n,
it proves, uniformly for EVERY prime P dividing n:
  P^8 <= cubicConstant(C)*n^3.
Consequently the largest prime satisfies P^+(n) << n^(3/8).
No 1001/1000 ABC assumption occurs in this theorem's type or proof. Importing the earlier stronger-input results does not assume them.
The proved stronger intermediate statement only needs radical(n)*D(n)^3<=n. All constants are uniform in n; they depend on the unknown ABC constant C. The numeric 10^8 factor in the manuscript is not certified as a free explicit saving.

Explicit conservative constants:
  cubicABCConstant(C)=C^2*24^101
  smallCubicConstant=(8^6+2^19)^3
  cubicConstant(C)=8^3+smallCubicConstant+(2^69*cubicABCConstant(C)^3)^3.
We use relaxed elementary constants (e.g. d*P^3<=8*n*p^ell), sufficient for the target exponent. The bundle does not separately claim verification of every sharper displayed numerical constant in the prose.

All branches are connected to the original hypotheses:
- P<=U, using U<2D;
- exponent of P at least 2, using the proved prime-power divisor-sum cancellation;
- P appears simply and P>U: the mod-4 divisor-sum argument proves the complementary factor is square;
- supplier existence, positive even exponent, canonical denominator valuation ell<=a, and D0|e;
- a=2,4,6 via two unconditional supplier power bounds;
- a>=8 via the separate 1.01 ABC radical estimate and exact denominator cancellation.
No supplier-product, valuation, gap, or radical estimate remains an assumed bridge.
The theorem restricts possible counterexamples; it neither constructs one nor proves the cubic conjecture.

## Evidence
Successful raw logs include prime-overlap-v81, internal-overlap-v82, matched-overlap-v83, divisor-growth-v84, repeated-complete-v85, cubic-abc-v86, cubic-powers-v87, cubic-small-v88, cubic-connections-v89, cubic-supplier-v90, cubic-canonical-v91, cubic-complete-v92, and corollaries-v93.
The source chain used by the final entry point is V85 followed by V86 through V93. V85 contains the prior checked arithmetic and V79 proof in full. V79 and intermediate sources are also retained separately for audit.
Every reported successful build exited 0. AXIOMS-V93.txt preserves complete multiline #print axioms reports; all dependencies are among propext, Classical.choice, Quot.sound. No sorryAx or declared extra axiom occurs in successful final evidence.
Compiler warnings are deprecated notation, unused tactics/variables, and the non-evaluation warning for large literal powers; they are not errors.
Failed iterations are omitted from this release.
The final log also prints both exact ABC definitions and final theorem statements/proof terms.

## Reproduction and boundaries
See CHECK.sh for the source dependency order and isolated Lean invocation against the pinned Mathlib checkout.
Lean: 4.37.1, commit 6be762c4573d467cf3159beda61a8e74cc269a36.
Mathlib: 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.
The pinned revisions are provided in VERSIONS.txt.
No substantive mathematical gap remains for these two requested corollaries under their explicitly stated ABC hypotheses. ABC is unproved, and no unrestricted conjecture is claimed.
