# Lean proofs of 131 lower bounds for w(3,k)

Van der Waerden Leapfrog, version 13. Release of 31 December 2026.

## What is proved

For each of the 131 rows k = 51, 57, 58, 65, 67, 71, 72, 73, 76 to 81, 83, 84 and 86 to 200 there is one theorem
`Green14.W_3_<k>_gt_<n> : W 3 k > n` in `Solution.lean`, stated with `sorry` in `Challenge.lean`.
Each says that w(3,k) = w(2;3,k) >= n + 1. Each is proved in `VdWLeap/K<k>.lean` by `decide +kernel`
against an explicit coloring of {1, ..., n} with no red 3-term arithmetic progression and no blue
k-term arithmetic progression. A coloring valid for one row is also valid for every larger row; the coloring of row k may therefore be the coloring of a smaller row.

These are lower bounds only. The exact values are open.

At each of the 131 rows, n + 1 is the lower bound of the accompanying paper, which exceeds the best
bound published by others that we know of, as of 31 December 2026. The paper's table also lists rows of other authors;
those rows are not part of this repository and no Lean claim is made for them here.

## Files

- `VdWLeap/Base.lean`: the definition of W and the reduction from a coloring to a bound.
- `VdWLeap/K<k>.lean`: one file per row; the red set is stored as a hexadecimal number.
- `colorings/w3_<k>_n<n>.txt`: the colorings, one character per point, '0' red, '1' blue.
  The sha256 of each file is written in the header of its K file and in `colorings/SHA256SUMS`.
- `Challenge.lean`: the 131 statements with `sorry`. `Solution.lean`: the same statements, proved.
  `comparator.json`: the 131 theorem names.
- `AxCheck2.lean`: `#print axioms` for each theorem in `Solution.lean`.
- `scripts/gen.py`: generator of the K files. `scripts/check_colorings.py`: an independent numpy
  check of the colorings (no red 3-AP, longest blue AP).
- `NOTICE`: the work this builds on. `formalization.yaml`: metadata.

## Build

Toolchain `leanprover/lean4:v4.37.0-rc2` (file `lean-toolchain`). Mathlib is pinned in
`lakefile.toml` and `lake-manifest.json` to rev `0c200c9b54fe785fbaeea52be8f47c60245788bc`.

    lake exe cache get
    lake build
    lake env lean AxCheck2.lean

Expected axioms for each theorem: `propext`, `Classical.choice`, `Quot.sound` only.

## Checks

Checks of 31 December 2026:

- The Lean files and colorings of this release passed an independent check: a clean
  `lake build` from empty against the pinned Mathlib (2,367 jobs), a comparator run accepted by
  three kernels (the Lean kernel, con-ron and nanoda), and an axiom audit: each of the 131
  theorems depends only on `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry` outside `Challenge.lean`; no `native_decide`, `axiom` or `opaque` declaration.
- The sha256 in each K file header equals its coloring file, and each coloring is byte for byte
  the witness of the accompanying paper for that k (sum of n 2,220,313).

The colorings were also checked by independent programs; the reduction from a coloring to a bound is checked by the Lean kernel.
