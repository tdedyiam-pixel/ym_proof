import YmProof.SUN.YM_ConfinementWide

/-!
# Every `SU(Nc)`, `Nc ≥ 3`: mass gap and area law at strong coupling

Wilson lattice gauge theory in 4D, action `β Σ_p (1 - Re tr U_p / Nc)`.
The two constants (`2/15` and `1/12`) and the rate `log (10/9)` do not depend on `Nc`
or on the lattice size.

* `mass_gap_all_SUN` : transfer-operator gap for `0 ≤ β ≤ 2/15`, `L ≥ 2`.
* `mass_gap_and_area_law_all_SUN` : gap and Wilson area law for `0 < β < 1/12`, `L ≥ 3`.
  The area law is Bharath G. Srivats' theorem (folder `Confinement/`).
-/

open YMN

theorem mass_gap_all_SUN (Nc : ℕ) (hNc : 3 ≤ Nc) (L : ℕ) [NeZero L] (β : ℝ)
    (h0 : 0 ≤ β) (h1 : β ≤ 2 / 15) (hL : 2 ≤ L) :
    letI : Rank := ⟨Nc, hNc⟩
    HasGap (Tphys L β) (Real.log (10 / 9)) := by
  letI : Rank := ⟨Nc, hNc⟩
  exact UG.gap_uniform_wide L β h0 h1 hL

theorem mass_gap_and_area_law_all_SUN (Nc : ℕ) (hNc : 3 ≤ Nc) (l m : ℕ) (hL : 3 ≤ l + 1)
    (β : ℝ) (h0 : 0 < β) (h1 : β < 1 / 12) :
    letI : Rank := ⟨Nc, hNc⟩
    HasGap (Tphys (l + 1) β) (Real.log (10 / 9)) ∧
    ∀ (R T : ℕ), R ≤ (l + 1) / 2 → T ≤ m + 1 →
      ∀ (x : Fin 3 → Fin (l + 1)) (t₀ : Fin (m + 1)) (μ : Fin 3),
        |Wil.muW (L := l + 1) (N := m + 1) β (Bridge.wloop x t₀ μ R T)|
          ≤ Real.exp (Real.log (12 * β) * ((R : ℝ) * T) - Real.log (1 - 12 * β) * T) := by
  letI : Rank := ⟨Nc, hNc⟩
  exact gap_and_area_law_wide l m hL β h0 h1

#print axioms mass_gap_all_SUN
#print axioms mass_gap_and_area_law_all_SUN
