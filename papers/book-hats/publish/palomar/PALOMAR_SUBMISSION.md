# Palomar Registry Submission Guide

> **Staging notice:** Nothing has been published or pushed to GitHub or `palomar-registry.org`. This directory is a local staging repository ready for manual review and submission.

## Included Files

- `lean-toolchain` — pinned to `leanprover/lean4:v4.24.0`
- `lakefile.toml`, `lake-manifest.json` — pinned to `mathlib` `v4.24.0` (`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`), defining libraries `Book`, `CompareGame`, `Challenge`, and `Solution`
- `Book.lean`, `Book/*.lean`, `CompareGame.lean` — verbatim copy of the verified Lean 4.24.0 formalization from `BookHats/lean/`
- `Challenge.lean` — self-contained challenge declarations (`sorry`-stubbed) for the 10 target theorems
- `Solution.lean` — imports `Book` and `CompareGame` and verifies axiom dependencies (`[propext, Classical.choice, Quot.sound]`)
- `comparator.json` — Comparator configuration matching `Challenge` and `Solution`
- `formalization.yaml` — Palomar `v0.4` metadata manifest
- `LICENSE` — Apache-2.0 license text
- `.gitignore` — ignores `.lake/`, `build/`, and `.DS_Store`

## Submission Steps

1. **Confirm license and provenance:**
   - Verify `LICENSE` (currently Apache-2.0) and `formalization.yaml` (`authors`, `responsible_maintainers`, `sources`, `status`).
   - Optionally add your preprint URL/DOI under `sources.formalizes` in `formalization.yaml` once Hexagon or arXiv assigns an identifier.

2. **Create a public GitHub repository:**
   - Create a new public repository on GitHub (e.g., `book-hats-lean`).
   - Initialize git inside `publish/palomar/` (ensure `.lake/` is NOT present or is ignored by `.gitignore`), commit, and push to `main`:
     ```sh
     cd /Users/jacobsussman/teamwork_projects/book_hats/publish/palomar
     git init
     git add .
     git commit -m "Initial Palomar submission: Proper hat guessing on book graphs"
     git branch -M main
     git remote add origin https://github.com/<your-username>/book-hats-lean.git
     git push -u origin main
     ```

3. **Capture the exact 40-character commit SHA:**
   ```sh
   git rev-parse HEAD
   ```

4. **Register at `palomar-registry.org`:**
   - Go to https://palomar-registry.org and submit the public GitHub repository URL together with the exact 40-character commit SHA.
   - Palomar will validate `formalization.yaml` (`v0.4`), build the project under Lean `v4.24.0`, and run Comparator against `comparator.json`.
