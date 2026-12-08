# STATUS 2026-12-07 20:43

COMPLETE and built (axioms: propext, Classical.choice, Quot.sound):

  YM.UG.gap_uniform (L : ℕ) [NeZero L] (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1/36) :
    HasGap (Tphys L β) (Real.log (3/2))          -- YM_UniformGap.lean

Chain: YM_Trace, YM_Dobrushin, YM_Wilson_Decay, YM_Moment (C5), YM_Corr_Formula (C1),
YM_Perron (C2), YM_UniformGap (C3, C4, C6). Also YM_Bridge, YM_Bridge_SU2.

Meaning: 4D SU(2) Wilson lattice gauge theory, strong coupling: transfer-operator gap
>= log(3/2) (lattice units), uniform in spatial size L.
Known mathematics (strong-coupling regime), machine-checked here.
NOT the Yang-Mills mass gap problem (that needs β -> ∞ and the continuum limit).
