# SAC+ and the arithmetic triangle

SAC+ is our project shorthand for the recursive path and completion arguments in [the paper](Triangle.pdf). The construction in use is [OpenAI's synthetic arithmetic cohomology](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026). The [Lean theorem](lean/Arithmetic.lean) now gives the formula for every normalized three-axis system. The [verification guide](lean/README.md) describes exactly which statements apply to an arbitrary divisor.

## Preserve the two ends of an open path

At frequency $\xi$, the edge from $i$ to $j$ carries a matrix $A_{ij}$, with $A_{ji}=A_{ij}^*$. For $1\to2\to3$ the path carries $A_{23}A_{12}$, in this order because the Fourier convention uses the inverse representation. A change of basis at the middle vertex cancels. Basis changes at the outer vertices cancel only when the path is contracted with $A_{13}^*$. The real trace is invariant under reversal. In particular, squared norms on the three edges lose the phase that controls the answer at fixed energies.

There are two different calculations along the same path.

| Task | Quantity to retain | Use when closing |
| --- | --- | --- |
| Establish a map of quotients | A pointwise majorant of the thicknesses in common units | The increase of a pin factors through the sum of the edge images. |
| Compute the limiting price | The convolution, equivalently an ordered product at each frequency | Polarize the pair formula against the closing increment, then integrate. |

Confusing the two loses the required pointwise thickness bound even for narrow pulses. A small guard's mass never substitutes for the product of masses in the price estimate.

## A reusable completion theorem

Let $F(x,y,z)$ take real values on three signed inputs. Choose three classes of admissible increments. Require a nonpositive mixed third difference at every signed base. Assume $F$ tends to zero as any one input becomes small with the others fixed. For each base, allowed increments must bring the first two inputs close to zero by addition. The third input needs both addition and subtraction.

For fixed $x,y,a,b$ put $H(z)=\Delta_a\Delta_b F(x,y,z)$. Then

$$
H(z+u_n)\le H(z)\le H(z-v_n).
$$

Choose the two outer arguments small. Each outer expression is a sum of four terms at fixed first and second inputs, so $H(z)=0$. Now $\Delta_a F$ is unchanged when an admissible step is added to $y$. Cancel $y$ to get $\Delta_a F=0$, then cancel $x$ to get $F=0$. This is [SACPlus.complete](lean/Completion.lean). The same proof works for any finite number of inputs by dropping one difference at a time. Lean covers the three-input statement.

In the arithmetic application, smallness is measured by a balanced representative of the packet. Positive interpolation permits cancellation of either signed packet while preserving effectivity. Path increments use times at least one, and the closing increment uses times at most minus one. These choices stay separated throughout. The argument never sends every edge to a limit at once.

## What to carry to other projects

1. Identify exactly what survives an intermediate symmetry and what is lost by replacing the intermediate object with a scalar.
2. Prove the comparison at all translated bases visited by the recursion. A test at a fixed origin is insufficient.
3. Keep local errors proportional to a quantity additive under splitting. Here that quantity is the product of path masses.
4. Exhibit the cancellation sequences before invoking completion. Positivity of the allowed increments by itself gives no such result.
5. Keep the analytic realization separate from the algebraic deduction. A proof that assumes the prices and guards for all small pieces has to document how a particular problem produces them.

These are tests for transferring the method. Other recursive SAC projects require their own witnesses. The [formal inventory](lean/README.md) and [adversarial checks](Audit.md) spell out the obligations in this case.

## What changed during formalization

- The guard can be chosen explicitly on the one-sided increments. For two time windows of radius $t/2$ with first-end heights at most $t$, use a plateau of height $2t$ on the product color. Its central interval has radius $t$. The positive time of the first increment supplies the factor needed to compare units.
- One upper bound for all these plateaus fixes the places before choosing the mesh. The plateau gives the geometric comparison. The convolution carries the mass in the limiting integral. Support inclusion is enough to connect them.
- The analytic continuity needed by completion follows from $E(a*b)\le 2E(a)E(b)$ and the polarization estimate. Reversing the oriented seam supplies the opposite time direction. No joint limiting argument is needed.
- A separate frame rule already implies the lower degree bound of the path slot. Combined with a single sufficiently wide unary move, this proves both concentration statements and yields the presentations used by the two-guard argument.

The general graph construction would need corresponding statements with additional marks and longer paths. The three-axis proof does not verify that extension.
