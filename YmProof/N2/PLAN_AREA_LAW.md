# Area law for SU(N) in the N² window: status, 2026-12-08 (evening)

Method: Durhuus–Fröhlich; Cao, Nissim, Sheffield, arXiv:2509.04688 (their β_p = β/N²).

## Proved in Lean (built in the cloud; axioms: propext, Classical.choice, Quot.sound)
For N ≥ 3 and 0 ≤ 24 β < N²:
- `slab_mass_gap_SUN` (YM_Slab): two-point decay in the 3D slab model.
- `area_law_SUN_N2` (YM_Area): |<W(R×T)>| ≤ N³ exp(-σ R T) for R0 ≤ R ≤ L/2, T ≤ time size.
- `area_law_all_loops_SUN` (YM_AreaFull): on the L⁴ torus, all R, T ≤ L/2:
  |<W(R×T)>| ≤ K exp(-σ R T), with σ > 0 and K independent of L.

## Limits
- Rectangular loops in a (time, space) plane, periodic lattice, strong coupling only.
- σ and K are not stated explicitly in the theorem.
- The result is known on paper (CNS); this is a formalization. Not a continuum or Clay result.
