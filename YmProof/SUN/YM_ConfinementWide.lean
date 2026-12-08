import YmProof.SUN.YM_Confinement
import YmProof.SUN.YM_WideGap

/-!
# SU(3): mass gap and area law on the whole range `0 < β < 1/12`

The gap is `YMN.UG.gap_uniform_wide` (valid up to `2/15`). The area law is
Bharath G. Srivats' theorem (folder `Confinement/`), carried to this lattice model by
`YMN.Bridge.area_law`. The upper limit `1/12` is where that area-law bound stops.
-/

namespace YMN
variable [Rank]
theorem gap_and_area_law_wide (l m : ℕ) (hL : 3 ≤ l + 1) (β : ℝ) (h0 : 0 < β) (h1 : β < 1 / 12) :
    HasGap (Tphys (l + 1) β) (Real.log (10 / 9)) ∧
    ∀ (R T : ℕ), R ≤ (l + 1) / 2 → T ≤ m + 1 →
      ∀ (x : Fin 3 → Fin (l + 1)) (t₀ : Fin (m + 1)) (μ : Fin 3),
        |Wil.muW (L := l + 1) (N := m + 1) β (Bridge.wloop x t₀ μ R T)|
          ≤ Real.exp (Real.log (12 * β) * ((R : ℝ) * T) - Real.log (1 - 12 * β) * T) :=
  ⟨UG.gap_uniform_wide (l + 1) β h0.le (by linarith) (by omega), fun _ _ hR hT x t₀ μ =>
    Bridge.area_law β h0 h1 hL hR hT x t₀ μ⟩

end YMN

#print axioms YMN.gap_and_area_law_wide
