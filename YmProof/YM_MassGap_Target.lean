import YmProof.External.OpenAIYM.ChallengeSpec

/-!
# The open mass-gap statement, on top of the imported Wightman definitions

This file STATES the problem. It does not prove it.
The formulation is this project's own, not an official one.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills

open MeasureTheory Set

/-- energy-momenta other than `0` whose mass squared is below `Δ ^ 2` -/
def gapRegion (Δ : ℝ) : Set Spacetime := {p | p ≠ 0 ∧ minkowskiSquare p < Δ ^ 2}

/-- No spectrum below mass `Δ` except the point `p = 0`. -/
def HasMassGap {H : HilbertSpace} {Labels : FieldLabels}
    (T : WightmanTheory H Labels) (Δ : ℝ) : Prop :=
  0 < Δ ∧ T.energyMomentum.projection (gapRegion Δ) = 0

theorem measurableSet_gapRegion (Δ : ℝ) : MeasurableSet (gapRegion Δ) := by
  have ht : Continuous (time : Spacetime → ℝ) := by
    unfold time
    fun_prop
  have hs : Continuous (spatial : Spacetime → Space) := by
    unfold spatial
    fun_prop
  have hm : Continuous (minkowskiSquare : Spacetime → ℝ) := by
    unfold minkowskiSquare
    exact (ht.pow 2).sub (hs.norm.pow 2)
  have e : gapRegion Δ = ({0}ᶜ : Set Spacetime) ∩ {p | minkowskiSquare p < Δ ^ 2} := by
    ext p
    simp [gapRegion]
  rw [e]
  exact (measurableSet_singleton _).compl.inter (isOpen_lt hm continuous_const).measurableSet

/-- sanity check: a gap `Δ` is also a gap `Δ'` for every smaller positive `Δ'` -/
theorem HasMassGap.mono {H : HilbertSpace} {Labels : FieldLabels}
    {T : WightmanTheory H Labels} {Δ Δ' : ℝ} (h : HasMassGap T Δ)
    (h0 : 0 < Δ') (hle : Δ' ≤ Δ) : HasMassGap T Δ' := by
  refine ⟨h0, ?_⟩
  have hsub : gapRegion Δ' ⊆ gapRegion Δ := fun p hp =>
    ⟨hp.1, lt_of_lt_of_le hp.2 (pow_le_pow_left₀ h0.le hle 2)⟩
  have hi := T.energyMomentum.intersection
    (measurableSet_gapRegion Δ') (measurableSet_gapRegion Δ)
  rw [h.2, ContinuousLinearMap.comp_zero, Set.inter_eq_left.2 hsub] at hi
  exact hi.symm

/-- The open problem: the existence statement, plus a mass gap for the theory. -/
def MassGapChallenge : Prop := ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g,
  WilsonRegularity C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
    ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ ∃ Δ : ℝ, HasMassGap T.theory Δ

/-- sanity check: the challenge is at least as strong as existence -/
theorem MassGapChallenge.jointExistence (h : MassGapChallenge) : JointExistence := by
  intro g hg
  obtain ⟨C, hC, hp⟩ := h g hg
  refine ⟨C, hC, fun p hp' => ?_⟩
  obtain ⟨q, hq, T, hT, _⟩ := hp p hp'
  exact ⟨q, hq, T, hT⟩

end YangMills

#print axioms YangMills.HasMassGap.mono
#print axioms YangMills.MassGapChallenge.jointExistence
