# Three Greek constructions across geometries and topoi

[Read the PDF](Greek-constructions.pdf) · [Download the source ZIP](Greek-constructions-source.zip) · [Browse the source and checks](source/)

What happens to squaring a circle, doubling a cube and trisecting an angle when you change the geometry or let the input vary continuously? This note asks which individual inputs admit a construction and how many inputs a single finite recipe can handle.

**Status** — AI-assisted proof draft, 21 December 2026. The arguments have not been peer-reviewed or formally verified. No claim of priority is made.

## Reading guide

| Pages | Topic |
| --- | --- |
| 2–4 | Construction rules, classical obstructions and curved disks |
| 5–7 | A volume formula and a proposed finite-intersection theorem for curved cubes |
| 8–11 | Sheaf models, computability and infinitesimal inputs |
| 12–13 | Polygonal geometries, numerical examples and exact rational certificates |
| 14–15 | Bounds in terms of polynomial degree and arithmetic operations |
| 16 | References |

One question left unresolved in this draft is whether two regular spherical or hyperbolic cubes can both be constructed from rational reference data with the second having exactly twice the volume of the first. A construction that starts with a specially chosen input cube has access to additional information.

## Reproduce the checks

Run the following from the repository root with Python 3.10 or newer. The exact arithmetic checks use only the standard library.

```sh
python3 papers/greek-constructions/source/checks.py --exact
```

See [the source README](source/README.md) for the optional numerical and symbolic checks and the LaTeX build instructions. These tests cover specific examples and identities. The arguments about all possible inputs require separate mathematical review.
