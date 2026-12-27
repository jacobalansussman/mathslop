# Prove2Me proposal

**Suggested mission title**  
Conditional square certificates for the classical binary triangle

**Paper**  
[An unrestricted upper bound for the noisy W law in the classical binary triangle](https://github.com/jacobalansussman/mathslop/tree/main/papers/binary-triangle/noisy-w/release)

**Public description**  
In triangle inflation a first column can select a test on two independent redraws. Prove a general incompatibility theorem using these products and disjoint observations. Establish two interpolation results showing why conditional laws at a candidate optimum force whole families of test rows to vanish. The pointwise score bound is an input to the separation theorem. The mission covers four proof obligations from the paper. The visibility constant itself remains a computer-assisted claim outside this mission.

## Items

| Role | Declaration | Proof |
|---|---|---|
| Goal | NoisyW.array_exclusion | [solution](Solutions/Sol_NoisyW_array_exclusion.lean) |
| Milestone | NoisyW.pinned_square | [solution](Solutions/Sol_NoisyW_pinned_square.lean) |
| Milestone | NoisyW.ones_plane | [solution](Solutions/Sol_NoisyW_ones_plane.lean) |
| Milestone | NoisyW.zeros_plane | [solution](Solutions/Sol_NoisyW_zeros_plane.lean) |

[items.json](items.json) lists each natural-language statement, preamble, formal statement, fully qualified name, standalone proof source and pinned source link. It is a staging manifest, not an API request. The four pairs were emitted from the same declaration templates as the Comparator project. The main proof contains its short pinned-square lemma inline, so there is no dependency on a server-issued theorem ID. No custom definitions or Mathlib imports are needed.

Use the documented default environment Lean v4.33.1. All eight files compile there. The target files have deliberate statement stubs. Each standalone proof defines a top-level `solution`. Check locally with the matching toolchain from this directory

```sh
for f in Theorems/*.lean Solutions/*.lean; do lean "$f" || exit 1; done
```

Online acceptance, account attribution, license choices and mission review are separate. No item has been uploaded to the platform. See the [proposal form](https://prove2.me/my-missions/propose), [current environment FAQ](https://prove2.me/faq) and [platform format guide](https://prove2.me/references/upload_full_project.md).
