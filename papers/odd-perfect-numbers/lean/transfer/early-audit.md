# Multiplier transfer: source audit and deferred Lean checkpoint

Status: source review and isolated preparation only. **No new Lean theorem was compiled or kernel-verified in this task.** The candidate source is explicitly unchecked. No compiler or axiom log is represented as successful.

See the later [V79](SCOPE-V79.md) and [V93](SCOPE-V93.md) checkpoints for subsequent compilations.

## Exact conditional input
For each requested delta, the necessary input is:
there exists a real constant C_delta > 0 such that for every positive natural a,b,c with a+b=c and gcd(a,b)=1,
(c:real)^(1-delta) <= C_delta * rad(a*b*c).
Here rad is the product of distinct prime divisors. Delta=1/101 corresponds to the usual exponent 101/100; delta=1/1001 corresponds to 1001/1000. These are separate fixed hypotheses, with unevaluated constants. No theorem asserting either input was verified or imported as a proved result.

The proposed 5/16 estimate additionally requires the ENTIRE prime-multiplier transfer theorem to be proved from the second input. Merely taking that transfer theorem as a hypothesis proves only a conditional consequence, not the requested ABC theorem.

## Square criterion and weakened Ore scope
For coprime positive A,B and coprime x,d, dB divides xA iff d divides A and B divides x. With H(m)=A/B for an odd square m and d=(x+1)/2, this is exactly the formal integrality criterion. Oddness of A forces d odd, hence x=1 mod 4 and K odd.

The bijection with odd harmonic n having tau(n)=2 mod 4 needs x=q^(v_q(m)+1) for an odd prime q. The forward identities sigma(mx)=(1+x)sigma(m) and tau(mx)=2tau(m) rely on this matching. The converse uses the unique odd exponent e=1 mod 4, replaced by (e-1)/2. The two recorded composite examples are formal solutions only. Thus the criterion is equivalent to the restricted assertion P (no odd harmonic n with tau(n)=2 mod 4), not to full Ore and not to nonexistence of odd perfect numbers.

The implication Ore => P => no odd perfect numbers is valid at paper-proof level: an odd perfect number has exactly one odd exponent, its prime and exponent both 1 mod 4, tau=2 mod 4, and H=tau/2 integral. Neither converse follows. The prepared Lean logical lemma takes this coverage result explicitly as a hypothesis; it does not formalize the number-theoretic coverage proof.

## Audit of the new transfer argument
No decisive contradiction was found in this source pass. This is not a complete verification of the lengthy argument.

- Equation (1) follows by substitution from UzA=ed(zP+1)/p^t and dP=sigma(p^a). The case t>a excludes a zero multiple because (p-1)d is even and z odd.
- In the primitive ABC triple, p does not divide w because t is the exact valuation of zP+1 and p does not divide (p-1)d. Thus gcd(u,w) divides z. For negative v the positive triple must be reordered before applying ABC. The g0 factors must remain in the radical estimate until cancellation.
- The resultant step requires h divides e and gcd(r,h)=1 to pass from r^v dividing eR to r^v dividing (e/h)R. These facts follow from supplier factorization, but must be explicit in Lean.
- The polynomial coefficient table and both carry arguments remain general polynomial/divisibility obligations. Recorded symbolic and finite tests are not certificates for all admissible inputs. The third carry uses positivity to rule out a nonzero multiple of r strictly between zero and r.
- The s|M / s not dividing M split is essential: in the former branch M pays for s; in the latter branch Ue=CM and s not dividing M force s into C. The argument must not charge the same factor to both.
- Uniform constants over unbounded supplier exponents require attention. The geometric-sum comparison has uniform constants for odd primes; the resultants only use a=2 or 4 and k<=4. The finite v=8,10,12 endpoints are distinct proof branches.
- The supplied exponent comparisons agree with the claimed rational margins on inspection. Prepared norm_num obligations independently state the tight 40/47, 48/59, 24/31 and cubic endpoints, but have NOT been run.

## 5/16 and repeated cancellation
For a prime multiplier, the proposed estimate P^(16/5) <= O(mx U^2) gives P^(11/5) <= O(m U^2) when P=x. For an odd perfect number U=2 gives the fixed 5/16 exponent with no epsilon loss. Other largest-prime components use P^4<2N. This deduction still depends on the unverified transfer theorem.

For matched formal solutions, U<=2tau(m) and D(m)<=tau(m)x. The external-prime estimate yields D(m)<=O_epsilon(m^(5/11+epsilon)); the internal case yields exponent 3/7+epsilon without ABC. Since g=m/D(m) and rad(g)<=rad(m)<=sqrt(m), the repeated part has exponent 1-5/11-1/2=1/22 (internal 1/14), with epsilon loss. In the perfect subcase D(m)=(x+1)/2 and U=2 remove that loss. This bounds the repeated part as a product; it does not force a particular prime to be large or contradict the cubic conjecture.

## The 3/8 restriction
The parity hypothesis 4 not dividing sigma(n), together with P occurring exactly once, forces the remaining factor to be a square. Uniqueness of the supplier in this section is justified by v_P(sigma(n))=1: P>U>D gives P not dividing UD. It is not an assumption available in the general composite-multiplier theorem.
The small-a split uses integer ell: ell<=a/2-1 or ell>=a/2. The large-a exponent is minimized at a=8 and equals 3-5/16-27/1616 > 8/3. The 10^8 displayed in the draft is not an effective saving without an explicit ABC constant. This is a conditional restriction on hypothetical counterexamples, not a counterexample or a proof of the cubic bound.

