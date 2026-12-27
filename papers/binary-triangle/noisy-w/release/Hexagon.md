# Hexagon submission sheet

**Title**  
An unrestricted upper bound for the noisy W law in the classical binary triangle

**Proposed contributor**  
Jacob Sussman, matching the name on the [earlier Hexagon deposit](https://hexagonmath.org/2612.05979v1). The submitting human should use the same verified ORCID account.

**Suggested subjects**  
quant-ph and math.PR. Use mathematical physics or probability if the form lacks a quantum-information category.

**Abstract**

How much uniform noise allows three independent pairwise sources to simulate a single excitation shared by three observers? We prove a strict upper bound of 0.6164934 on the classical visibility by an integer certificate on the three-copy inflation. Given two source families, the remaining three columns share a conditional sampling law. We pin one column to select a quadratic form on the other two. The tests allow arbitrary source spaces and asymmetric stochastic mechanisms. Three programs check the inequality on 123,744 orbits. At the known lower construction, three families of quadratic tests must vanish in a sharp certificate. Together with known quantum realizations, the exclusion gives quantum–classical separation throughout [0.6164934, 0.6245]. The exact classical threshold remains open.

**Provenance statement for review**

Jacob Sussman initiated and directed the investigation. OpenAI ChatGPT generated the mathematical arguments, numerical search, manuscript, verification programs and Lean formalization. A sandboxed Lean 4.37.1 Comparator run accepted four general statements covering the conditional-square test, an array exclusion criterion and two interpolation results. The numerical maximum was recomputed by C++, Python and a compiled Lean executable. The complete visibility bound has not been checked in the Lean kernel. No independent expert review is claimed.

**Submission details**

- Source file [main.tex](hexagon/main.tex) or [TeX-only archive](Noisy-W-Hexagon.zip). Leave code, binaries, manuscripts in PDF and the Lean project outside the source upload.
- Use the accurate primarily AI-generated disclosure. The author must give their own assessment of understanding and certify their own good-faith belief in correctness. No such assessment has been inferred from other papers.
- [Research artifacts and certificate](https://github.com/jacobalansussman/mathslop/tree/14692e8743291072d57735ba9972f2edbadf6679/papers/binary-triangle/noisy-w) and [Lean proof source](https://github.com/jacobalansussman/mathslop/tree/f239a53f0d2821a1afdbe2547d19c1be0ea7de86/papers/binary-triangle/noisy-w/release/palomar) are linked inside the article. Add registry identifiers only if issued. Describe any formalization link as partial.
- CC BY 4.0 was used on the earlier Hexagon deposit. No choice has been made for this work.
- [Prior art review](NOVELTY.md) and [submission policy](https://hexagonmath.org/about).

**Change summary**

This manuscript supplies an explicit upper exclusion below the 0.622070 benchmark of Don et al., checks the earlier lower construction, identifies necessary zeros for a sharp certificate and records the formal proof boundary. No claim of exact threshold or first use of flag algebras is made.
