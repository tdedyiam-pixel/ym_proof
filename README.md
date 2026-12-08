# ym_proof

**DOI:** [10.5281/zenodo.24972791](https://doi.org/10.5281/zenodo.24972791) (preprint and code on Zenodo)

Lean 4 formalization of statements about SU(N) lattice Yang–Mills theory with the Wilson action
(Mathlib v4.36.0). The paper is in [`paper/ym_lattice_gap.pdf`](paper/ym_lattice_gap.pdf).

## Main statements (N ≥ 3, four dimensions, weight exp((β/N) Re tr U_p))

| Statement | Range | Lean name |
|---|---|---|
| Mass gap of the transfer operator, uniform in the lattice size | 0 ≤ 48β < N² | `mass_gap_SUN_N2` |
| Area law for time–space rectangles | 0 ≤ 24β < N² | `area_law_all_loops_SUN` |
| Area law, conditional on a thick-slab estimate | any β | `area_law_of_thick_slab` |

The exact hypotheses are in the paper and in the Lean files under `YmProof/N2/`.

## What this is not

- The lattice spacing is fixed. There is no continuum limit, and this is **not** a solution of the
  Clay Millennium problem.
- The coupling ranges are not new (compare Shen–Zhu–Zhu and Cao–Nissim–Sheffield).
- The thick-slab condition is not proved outside the range above.
- Lean checks the proofs, not whether the definitions express the intended physics. The definitions
  have not been reviewed by an expert.

## Build

```
lake exe cache get
lake build
```

The default target includes `YmProof/Check.lean`, which prints the axioms used by the statements cited
in the paper. Only `propext`, `Classical.choice` and `Quot.sound` should appear. Other folders hold
earlier versions and are not part of the default target.

## Third-party code

- `Confinement/`: by Bharath G. Srivats, Apache-2.0. See `Confinement/NOTICE.md`.
- `YmProof/External/OpenAIYM/`: Apache-2.0. See its `LICENSE` and `NOTICE`.

## Use of AI

The proofs, the code and the paper draft were produced with substantial assistance from Claude
(Anthropic).
