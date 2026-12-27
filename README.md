# Rank transfer in two orders of contraction

This branch is a standalone Lean project for a portion of [the six-party Schmidt-rank manuscript](https://github.com/jacobalansussman/mathslop/blob/6076d6da12be3b13ee9f5b1376de99f7317c0af4/main.tex). Keep this snapshot separate from the research archive on main. Do not merge it into main.

**Status.** The [proof replay](https://github.com/jacobalansussman/mathslop/actions/runs/52143371855/job/161237273383) at [3ba3a30](https://github.com/jacobalansussman/mathslop/tree/3ba3a30a86fcc4a9f7807b34877238e309ef5057) built the eight theorems, ran leanchecker, and passed sandboxed Comparator with the default Lean kernel, con-ron and NanoDa. [Prove2Me staging](https://github.com/jacobalansussman/mathslop/actions/runs/52143371855/job/161237273095) compared all eight elaborated types in the original development, target files and solution files on the older pin. These are development checks. No registry has reviewed or accepted the project.

**Release hold.** No software license has been selected. NOASSERTION in the metadata records this pending decision and is not a Palomar-accepted license. A maintainer must authorize a license, include its text at the root of this isolated snapshot and set the matching SPDX identifier in formalization.yaml before submission. Use the new commit after rerunning checks. The manuscript is separate.

## Statement

Take linear maps over a field with finite-dimensional intermediate space $V$. The map $Z$ out of $V$ acts independently on each coordinate of a finite family. For $A$ into $V^I$ and $B$ into $V^J$, write $r$ for rank and $Z^{[I]}$ for the coordinatewise map. Then

$$
|I|\big(r(B)-r(Z^{[J]}B)\big)
\le |J|\big(|I|\dim V-r(Z^{[I]}A)\big).
$$

The same kernel limits both compositions. The loss on the left before multiplying by $|I|$ is at most $|J|\dim\ker Z$. The defect on the right before multiplying by $|J|$ is at least $|I|\dim\ker Z$. The first input need not be onto. No invertibility, Hilbert space structure, genericity or common choice of basis is assumed.

For the paper take $V=L\otimes F$ and $|I|=b$, $|J|=e$. The second map into the intermediate space consists of $f$ copies of the reshaped first tensor factor, followed by a coordinate permutation. Thus $b(fu-p)\le e(b\ell f-R)$. At full intermediate rank the alternate rank is exactly $fu$ when $b>0$.

## What is compared

All names are in `SchmidtRoutes`. The definition `copies` is identical on both sides. All eight theorem statements are in `Challenge.lean`, with the required statement-only placeholders. All proofs are in `Solution.lean`. Only the latter is the proof development.

| Name | Meaning |
|---|---|
| `loss` | Rank lost in a composition |
| `kernelCopies` | Nullity of a family of copies |
| `twoOrders` | Rank loss in two orders of composition |
| `saturation` | Full intermediate rank prevents loss in a second composition |
| `reshapedRank` | Rank of independently repeated maps after reshaping |
| `routeBound` | Quantitative rank transfer after reshaping |
| `oneMinimum` | Exact alternate rank at full intermediate rank |
| `sharpBound` | Disjoint products at the full-pair threshold |

The numerical lemma assumes $n^6\le abcd$. It cannot establish that hypothesis for an arbitrary tensor. Neither the identification of the abstract operators with all the tensor flattenings nor the construction and normal forms are formalized. No unconditional exponent-four result is claimed. These are elementary consequences of rank–nullity and order, and we claim no priority for their underlying linear algebra.

## Reproduction

With Elan, Python 3 and a Linux host supporting bubblewrap namespaces, run `bash verify.sh`. The root project pins Lean 4.37.1 and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The local comparison passes explicit paths to the independent checkers bundled with the toolchain. The committed comparator.json is the file for Palomar.

Run `bash stage-prove2me.sh /tmp/new-schmidt-worktree` with a fresh destination to regenerate the independent 4.33.1 staging tree. It retrieves the two pinned [Prove2Me extraction scripts](https://github.com/prove2me/prove2me_workspace/tree/af64a40be3f3c4a7437e512028e4b1b14be7b5eb/scripts), builds all modules and compares elaborated types before writing the ZIP. It performs no publication requests. The JSON lines emitted in this job record public declaration facts and the generated public bundle. See [Prove2Me.md](Prove2Me.md).

## Authorship and review

Jacob A. Sussman directed the research. ChatGPT wrote the implementation and drafted the exposition. The comparisons check the stated Lean propositions. The authorship, metadata, mathematical interpretation and unformalized arguments have not received independent human review. The [Palomar starter project](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6) supplied the project layout and dependency pins.
