# Reusing a multiplier across a cyclic calculation

[LaTeX draft and finite test](../../matroid-towers/research/eighteen/) · [Kernel and rank estimates](Ore-steps.md)

The previous construction uses two extra directions. A direct translation of a long polynomial computation uses one of the directions at every multiplication. The new reduction limits that use to 18 repeated incidences. This does not solve the unrestricted problem.

## How to store the order of multiplication

Choose a label $Z=x^2$ whose polynomial projectors select positions $i$. Use $y=T+D$ where $T$ takes position $i+1$ to $i$ and $D$ acts within each position. The equation $TZ=f(Z)T$ describes the permutation and $DZ=ZD$ keeps each data operation in place. On an arbitrary height $H$ compute

$$
TH=(f(Z)-Z)^{-1}(y(ZH)-Z(yH)),\qquad DH=yH-TH.
$$

The relation $T^2D=DT^2$ ensures that even positions use one operator and odd positions use the other, after transporting them to the initial position. One register carries the identity, one carries the current word and one the sum. Test a polynomial by clearing the sum, adding its signed words and checking for zero. Wait instructions handle parity. The number of clock positions grows with the calculation.

The direction of the shift matters. With $T$ moving backwards, the next register is constrained by $e_i T H=e_i D H$ at a multiplication. Both sides use the same two inputs. In the quotient by vanishing relative rank, a right inverse for $T$ is also a left inverse. The starting corner cannot disappear. Its conjugates are orthogonal with sum one, so a solution there gives a solution on the full object.

## Reusing the same auxiliary height

Three inputs $1,Z,Z^2$ impose the shift rule. Use two further inputs $R,ZR$ to recover $TR,DR$. For each of the other thirteen inputs replace $H_j$ by $H_j+Z^jR$. Subtract the known correction

$$
yZ^jR=f(Z)^jTR+Z^jDR.
$$

This saves separate auxiliary heights for the thirteen inputs. The even powers of $x$ separate them from the unused products by $x$, which have odd powers. The count is $3+2+13=18$.

The resulting program gives 17 comparison operators after normalizing the first additional incidence. The remaining issue is simultaneous approximation of those operators or a proof that some instance has positive rank gap. This is an AI-generated research note awaiting independent review.
