# Four Standalone Papers — Final Review Package (Before External Submission)

All four papers below were drafted as self-contained AMS-LaTeX (`amsart`) manuscripts, compiled cleanly with real TeX Live `pdflatex` (two passes, zero errors, zero undefined references, zero overfull hboxes $> 1.6\,\text{pt}$), and visually audited page-by-page. None of the four papers or their standalone Lean 4 repositories mention `mathslop`.

| Paper | Directory | Pages | Target Public GitHub Repo | Lean 4 Scope (`v4.37.1`, Mathlib `58f6e1ab`) |
| --- | --- | ---: | --- | --- |
| **Paper A** (ECC Sequel to `2612.03397v1` & `2612.05203v1`) | `paperA-lhalf2-concrete-p521/` | 13 | `jacobalansussman/lhalf2-concrete-p521` | 16 modules, 80 theorems, 10 zero-custom-def Challenge theorems |
| **Paper B** (CF-TVLA & Shamir Quadratic Leakage) | `paperB-cf-tvla-shamir/` | 11 | `jacobalansussman/cf-tvla-shamir` | 4 modules, 20 theorems, 8 zero-custom-def Challenge theorems |
| **Paper C** (SQIsign2D / SQIsignHD Symplectic Masking) | `paperC-sqisign-symplectic-masking/` | 13 | `jacobalansussman/sqisign-symplectic-masking` | 4 modules, 19 theorems, 7 zero-custom-def Challenge theorems |
| **Paper D** (FAEST′ / Potluck Streaming SRAM & Faults) | `paperD-faest-potluck-sram/` | 11 | `jacobalansussman/faest-potluck-sram` | 2 modules, 10 theorems, 6 zero-custom-def Challenge theorems |

## What Is Staged & Ready Upon Your Green Light
1. **Four clean public GitHub repositories** (each containing its standalone Lean 4 `v4.37.1` package, zero-custom-definition `Challenge.lean` + `comparator.json`, `formalization.yaml` v0.4, and its own reproducible `experiments/` scripts, zero references outside the repo).
2. **Four Prove2.me Lean `v4.33.1` DAGs** (20 total theorems, 0 custom definitions, pointing to the four standalone public GitHub repos).
3. **Four Palomar submissions** (sequentially verified & registered via `submit.palomar-registry.org`).
4. **Four Hexagon deposits** (with both verified Prove2.me and registered Palomar URLs linked directly on deposit).
