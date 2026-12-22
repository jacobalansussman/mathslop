# Verification record

22 December 2026 • Linux x86-64 • Lean 4.28.0 • Mathlib v4.28.0

## What ran

Two clean builds of the project were carried out using the pinned dependencies already present locally. The second used the release staging directory with no project build products. Both compiled the statement independently first, treated warnings as errors, checked the reference proof and all six axiom reports, and ran the standard kernel replay over the eight proof modules plus Statement and Compare. Both gave exit code 0 and identical text logs. The output is in verification.log.

The setup corresponding to the second run was as follows, with an existing Mathlib checkout and the toolchain on PATH.

~~~sh
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=2
python3 use_checkout.py "$MATHLIB_DIR" > /tmp/entropy-cover-packages.json
LOCAL_PACKAGES=/tmp/entropy-cover-packages.json bash verify.sh --cached
~~~

The check compiles to a new temporary directory. The .olean files for this project are generated from the supplied text. No precompiled project modules are accepted as substitutes. Audit.lean is a diagnostic file and is elaborated directly. The verification script checks the three named axioms on each audited declaration and requires explicit replay records for all ten modules. No separate proof assistant kernel or external review is claimed.

## Dependency provenance

The Lean binary came from [the official Linux release](https://github.com/leanprover/lean4/releases/download/v4.28.0/lean-4.28.0-linux.tar.zst). The local archive SHA256 was ceb3a3f844f7aebf63245e2b51c28d5b0ed38942c19f93cf3febd520302160bd. The compiler reported commit 7e01a1bf5c70fc6167d49c345d3bf80596e9a79b.

Git's HTTPS certificate validation failed in the build environment. The build used GitHub source archives downloaded with curl. The commit in the PAX header of the Mathlib release archive and each of its eight dependency archives matched the corresponding manifest revision. The observed revisions and SHA256 values are in dependencies.txt. The official Mathlib binary cache supplied the imported Mathlib modules. A local copy of the cache downloader skipped fetching the optional ProofWidgets web assets. No change to a mathematical source or to the Lean checker was needed. The cache downloader is outside the proof import graph and is not part of this distribution.

The default network bootstrap in verify.sh is provided for standard Lake environments. The recorded runs exercised the local package override route instead. The downloadable archive omits toolchain binaries and third-party dependency archives. A new setup needs either network access or a prepared dependency checkout.
