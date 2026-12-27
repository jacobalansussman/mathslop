# Deposit notes

## Hexagon

**Title**  Intermediate spaces and sharp local bounds for six-party Schmidt ranks

**Proposed contributor**  Jacob A. Sussman

**Subject**  Quantum information and multilinear algebra. Suggested arXiv classification quant-ph, secondary math.RA. MSC 2020 codes 15A69, 15A03 and 81P45.

**Abstract**

We study a proposed inequality for seven flattening ranks of a
six-party tensor. In a balanced invertible format, one minimal
transversal rank suffices for the inequality. We describe the structure
forced by two, three and four minima. We also construct invertible tensors
of local dimension $n=q^4$ for which the ratio in the proposed
inequality tends to one, while all four local comparison ratios
grow as $(1+o(1))n$. This constant is optimal for the minimum of
the four ratios among tensors of the same format satisfying the
inequality with the distinguished pair of full rank.
Four low-rank perturbations suffice to impose eight maximal pair
ranks on an invertible counterexample, should one exist. The
unrestricted exponent-four inequality remains open.

**AI disclosure**

ChatGPT assisted with proof development, computational experiments, literature screening, writing, revision and the Lean implementation under Jacob A. Sussman's direction. The companion formalization checks selected statements about finite-dimensional maps and a numerical estimate. The main tensor construction and classification are written proofs. No independent peer review or solution of the general conjecture is claimed.

**Files and decisions**

Use only main.tex from the source ZIP. The PDF, Python code, Lean code, review and replay logs are outside the upload. Confirm the byline, ORCID, rights and distribution license when submitting. The paper cites a fixed source revision. Additional registry permalinks can be supplied once they exist.

## Palomar

The proposed registry title is *Rank transfer in two orders of contraction*. Use the repository `jacobalansussman/mathslop` and the final commit of the isolated `schmidt-rank-formalization` branch after the project license is authorized and checks pass. The default root paths are suitable. The proof snapshot [3ba3a30a86fcc4a9f7807b34877238e309ef5057](https://github.com/jacobalansussman/mathslop/tree/3ba3a30a86fcc4a9f7807b34877238e309ef5057) is a verification reference only. A new license-bearing commit will have a different SHA.

This is a source-based formalization. It proves the operator estimate behind Section 3, the full-intermediate-rank consequence, and the final numerical step of Theorem 9. It is not a formal proof of the entire paper. The license choice must apply to the standalone project only. Keep the paper and the rest of MathSlop separate.

## Prove2Me

**Candidate mission**  Rank transfer between two tensor contraction orders

**Summary**  A shared linear map acts on two different families of coordinates. Bound the dimensions lost in one order from the rank defect in the other. Then show that full rank in the first order fixes the alternate rank exactly after a reshaping.

**Milestones**

1. Compute the loss for composition and the kernel dimension of repeated maps.
2. Prove the rank-transfer inequality and its full-rank case.
3. Compute rank after reshaping, then conclude routeBound and oneMinimum.

The numerical sharpBound is independent and optional. It is elementary and should not be advertised as a separate contribution. The ZIP contains payloads for the definition and the target batch, the exact generated solutions, a leaves-first order, and source links. Check the authenticated environment and current name availability before creating any records. Post the definition first, wait for acceptance, register targets, and pair each solution with its returned theorem ID. A queued job is not a verification result.

[Platform upload guide](https://prove2.me/references/upload_full_project.md) · [Published environment pin](https://github.com/prove2me/prove2me_workspace/blob/af64a40be3f3c4a7437e512028e4b1b14be7b5eb/references/lean-setup.md)
