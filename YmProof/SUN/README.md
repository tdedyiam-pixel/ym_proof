# SU(N), every N >= 3 (4D Wilson lattice gauge theory, strong coupling)

Main file: `YM_SUN_Main.lean`

| theorem | statement | range |
|---|---|---|
| `mass_gap_all_SUN` | transfer-operator gap >= log(10/9), L >= 2 | 0 <= beta <= 2/15 |
| `mass_gap_and_area_law_all_SUN` | same gap and Wilson area law, L >= 3 | 0 < beta < 1/12 |

Normalisation: action beta * sum_p (1 - Re tr U_p / N). Constants do not depend on N or L.
Not uniform in the 't Hooft sense (beta does not grow with N). Not a continuum result.
Area law: Bharath G. Srivats (`Confinement/`, Apache-2.0).

Built with Lean 4.36.0 / Mathlib in a cloud copy; axioms: propext, Classical.choice, Quot.sound.
Check on the Mac: `lake build YmProof.SUN.YM_SUN_Main`
