# SU(3) copy of the strong-coupling chain (2026-12-08)

  YM3.UG.gap_uniform (L : ℕ) [NeZero L] (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1/36) :
    HasGap (Tphys L β) (Real.log (3/2))

4D Wilson lattice gauge theory, gauge group SU(3), action β Σ_p (1 - Re tr U_p / 3).
Every spatial size L >= 1. Gap in lattice units.

Obtained from the SU(2) files of this project (which are unchanged): namespace YM -> YM3,
group and normalised trace replaced, and the proofs that depend on the matrix size adjusted.

Built in the cloud with Lean 4.36.0; axioms: propext, Classical.choice, Quot.sound.
Not yet built on this Mac:  lake build YmProof.SU3.YM_UniformGap

Strong coupling only; known mathematics (Osterwalder-Seiler regime).
NOT the Yang-Mills mass gap problem.

## YM_Confinement.lean (added later the same day)

  YM3.gap_and_area_law : for 0 < β <= 1/36 and spatial size >= 3, on the same SU(3) model,
    mass gap >= log(3/2)  AND  an area law for rectangular Wilson loops
    |<Re tr W / 3>| <= exp(log(12β) R T - log(1 - 12β) T),   R <= L/2, T <= time extent.

The area law is Bharath G. Srivats' theorem (../../Confinement, Apache 2.0).
The mass gap is this project's. This file identifies the two lattice measures.
Build:  lake build YmProof.SU3.YM_Confinement
