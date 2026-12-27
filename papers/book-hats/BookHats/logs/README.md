# Verification record

## Preserved Lean 4.24.0 evidence

The December 22 project supplied the files in [lean/recorded](../lean/recorded). The release configuration pins Mathlib v4.24.0. The recorded build used a locally staged copy with a temporary path manifest on x86-64 Linux. This accounts for the git/path warning at the start of the logs. The official Git tag should resolve to `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The recorded Lean revision was `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`.

- [Build](../lean/recorded/build.txt) reports the compiled project.
- [Audit](../lean/recorded/audit.txt) prints definitions and 20 dependency reports. The reported axioms are drawn from `propext`, `Classical.choice` and `Quot.sound`.
- [Replay](../lean/recorded/replay.txt) lists 38 project modules, 1,634 safe total declarations, eight excluded unsafe or partial implementation entries and nine named theorem checks. It ends with a successful kernel replay. The replay uses the same Lean kernel, with external dependencies loaded in a fresh environment.

The original three logs and the proof sources retain their bytes. The [original checksum subset](../lean/ORIGINAL.sha256) preserves the original digests for 47 distributed files, with the log directory renamed to `recorded`. The check covers the 38 modules, audit, replay driver, guide, driver script, toolchain, Lake configuration and logs. A checksum detects changes relative to the supplied record. It provides no proof of mathematical correctness.

## Checks made for the December 26 draft

- [Offline run](offline.txt) compared the actual program output with [Python projections](../checks/expected.txt), [C++ projections](../checks/independent.txt), [finite counts and matchings](../checks/finite.txt) and [C++ connected components](../checks/components.txt). The two eight-color implementations enumerate all 262,144 page vectors. They agree on the full histogram, all 2,612,736 proper colorings, and the 875,000 cases that need a spine guess. One uses polynomial multiplication and augmenting paths. The other uses powers in the field and counts edges and vertices by component.
- [Isolated Lean run](views-4.37.1.txt) checked `VisibleGame.equivalence` and `VisibleGame.transfer` with Lean 4.37.1 and Std. [The extraction script](../checks/extract_views.py) copies the definitions of rows, slots, masking, legality and palette wins from the project, spelling the natural-number type as `Nat`. It includes the comparison up to the marker preceding `VisibleGame.main_result`.
- Three pdfLaTeX passes produced the 12-page manuscript with no unresolved references.

**Still to rerun** — The pinned Lean 4.24.0 toolchain could not be downloaded on the preparation machine. The full build, dependency audit, project replay and integration of `VisibleGame.main_result` must be checked in a fresh environment. The archived replay predates the optional comparison. The finite two-spine result is a separate mathematical argument and has no Lean theorem in this project.

## Source archive identifiers

| Original archive | SHA-256 |
| --- | --- |
| Book-Hats-Lean.zip | `479811a0af87c1d2e0e080b1ba035851ba252b799b7a9b176381e01103f897c8` |
| Book-hats-checks.zip | `9e41561c3eee0ee3c12d3d2d0aa5d3fe83b7d1feddbd5f09e420f65031fc1568` |

The first project supplies the unchanged formal library and most projection checks. The second supplies `finite.py` and its expected output. The combined paper, independent component check, comparison file, distribution scripts and review material accompany this revision.
