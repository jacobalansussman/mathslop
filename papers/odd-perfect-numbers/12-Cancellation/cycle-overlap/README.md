# Overlapping cycles in the prime graph of an odd perfect number

**MathSlop · 23 December 2026 · AI-assisted proof draft for independent review**

[12-page paper](Overlap.pdf) · [TeX](Overlap.tex) · [Review bundle](Overlap-checks.zip) · [Python](verify.py) · [Python output](checks.log) · [C++](lengths.cpp) · [C++ output](lengths.log) · [Cancellation series](../README.md)

Suppose $\sigma(N)=2N$ with $N$ odd. For each exact prime power $p^{a_p}$ write $n_p=a_p+1$ and $S_p=\sigma(p^{a_p})$. Draw $p\to q$ when an odd prime $q$ divides $S_p$. A reciprocal pair gives one undirected edge. Let $s$ count one-way arrows and $c$ count independent cycles after forgetting direction.

## What the overlap count gives

Keep a copy of each prime as a supplier and another as a recipient. Group the reciprocal arrows by prime divisors of their multiplicative orders, with a separate rule for order one. Let $\beta$ be the sum of the cycle ranks of these bipartite graphs. For example, when two suppliers have three recipients in common, there are three visible squares but only two independent cycles.

Pages 2–4 give an exact identity and an upper bound for $c$ with explicit corrections for composite lengths and one-way arrows. The argument tests each cyclotomic factor of a divisor sum separately. The same prime must account for both its residue and its contribution to the exponent at the other end of the link.

**Suppose $s=1$ and every $n_p$ is prime**, including length two at the Euler prime. Pages 5–7 give

$$
c\le\beta+2,\qquad \beta\ge1.
$$

The second inequality is a separate obstruction. If all the layers were forests, the endpoint equations would force two different values for the same residue modulo a prime square. In particular the undirected reciprocal graph must contain a cycle.

## What happens to the eight inputs from FM50

These results use both extra hypotheses above. We take the eight Euler primes $Q$ in [FM50](../One-arrow-sieve-2026-12-23-FM50.md) as inputs and check their arithmetic directly. We do not rerun its original search.

| Euler prime $Q$ | Consequence in this restricted case |
| --- | --- |
| 679033 | Excluded. The base 9431 would have to have length 9431, contrary to the size bound on page 6. |
| 6361, 271177, 287257, 318841, 747673, 949513, 978217 | Each forces at least four independent cycles in one specified bipartite graph and a prime length $H>50000$ at the corresponding base $M$. |

In the seven cases, put $y=(Q+1)/2$, $M=\operatorname{ord}_Q(y)$, $H=n_M$ and $G_h(x)=1+x+\cdots+x^{h-1}$. The same prime $r$ must participate in $y\leftrightarrow r\leftrightarrow M$ alongside $y\to M$. Thus

$$
\gcd\big(G_M(y)/(QM),\,G_H(M)\big)>1.
$$

All **35,924** gcds for the seven inputs and odd primes $H\le50000$ equal one. For larger $H$, spacing gives $\omega(G_H(M))\le(H-3)/2$. These reciprocal suppliers have to provide $H-2$ copies of $M$ in total. Even two apiece are too few. At least one returning prime $p$ must satisfy $M^3\mid S_p$ with $n_p$ a prime divisor of $M-1$. Pages 8–10 give the proof.

The seven cases remain open. So does the problem of forcing the general upper bound below the [earlier lower bound](../prime-graph/) $c\ge\omega(N)/141$. The construction on page 11 shows how large the cycle count can get once one column is allowed to fall short and outside factors are allowed. There is no proof of unrestricted nonexistence or finiteness, no claim of priority and no Lean verification.

## Reproduce

Use Python 3.11 or later with assertions enabled and SymPy 1.14. The exhaustive length check uses a C++17 compiler with GMP and its C++ headers. It starts one worker for each of the seven rows and can take several minutes. Tectonic is needed only to rebuild the PDF.

~~~sh
python3 -B verify.py > /tmp/overlap-python.log
diff -u checks.log /tmp/overlap-python.log
g++ -O3 -std=c++17 -pthread lengths.cpp -lgmpxx -lgmp -o /tmp/overlap-lengths
/tmp/overlap-lengths > /tmp/overlap-lengths.log
diff -u lengths.log /tmp/overlap-lengths.log
tectonic Overlap.tex
~~~

Python independently checks the gcds through 1,000, plus the order table, the spacing constants, the combinatorial identity, the forest and lifting steps on finite examples, and a symbolic example of the deficient family. The two checkers do not certify the general proofs. The [bundle](Overlap-checks.zip) contains the paper, TeX, both programs and their logs.
