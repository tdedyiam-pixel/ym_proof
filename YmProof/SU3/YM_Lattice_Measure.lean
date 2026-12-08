import Mathlib

open MeasureTheory

namespace YM3

abbrev Site (L : ℕ) := Fin 4 → Fin L
abbrev Link (L : ℕ) := Site L × Fin 4

section Generic

variable {L : ℕ} [NeZero L]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def shift (x : Site L) (μ : Fin 4) : Site L := Function.update x μ (x μ + 1)

def plaq (U : Link L → G) (x : Site L) (μ ν : Fin 4) : G :=
  U (x, μ) * U (shift x μ, ν) * (U (shift x ν, μ))⁻¹ * (U (x, ν))⁻¹

def wilsonAction (phi : G → ℝ) (β : ℝ) (U : Link L → G) : ℝ :=
  β * ∑ x : Site L, ∑ μ : Fin 4, ∑ ν : Fin 4,
    if μ < ν then (1 - phi (plaq U x μ ν)) else 0

noncomputable def boltz (phi : G → ℝ) (β : ℝ) (U : Link L → G) : ℝ :=
  Real.exp (-(wilsonAction phi β U))

theorem continuous_plaq (x : Site L) (μ ν : Fin 4) :
    Continuous (fun U : Link L → G => plaq U x μ ν) := by
  unfold plaq
  have h : ∀ l : Link L, Continuous (fun U : Link L → G => U l) :=
    fun l => continuous_apply l
  exact (((h _).mul (h _)).mul (h _).inv).mul (h _).inv

theorem continuous_wilsonAction {phi : G → ℝ} (hphi : Continuous phi) (β : ℝ) :
    Continuous (fun U : Link L → G => wilsonAction phi β U) := by
  unfold wilsonAction
  have hp : ∀ x μ ν, Continuous (fun U : Link L → G => if μ < ν then (1 - phi (plaq U x μ ν)) else 0) := by
    intro x μ ν
    by_cases h : μ < ν
    · simp only [h, if_true]
      exact continuous_const.sub (hphi.comp (continuous_plaq x μ ν))
    · simp only [h, if_false]
      exact continuous_const
  fun_prop

theorem continuous_boltz {phi : G → ℝ} (hphi : Continuous phi) (β : ℝ) :
    Continuous (fun U : Link L → G => boltz phi β U) :=
  Real.continuous_exp.comp (continuous_wilsonAction hphi β).neg

theorem boltz_pos (phi : G → ℝ) (β : ℝ) (U : Link L → G) : 0 < boltz phi β U :=
  Real.exp_pos _

variable [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]

noncomputable def haarProd (μG : Measure G) : Measure (Link L → G) :=
  Measure.pi (fun _ : Link L => μG)

instance haarProd_prob (μG : Measure G) [IsProbabilityMeasure μG] :
    IsProbabilityMeasure (haarProd (L := L) μG) := by
  unfold haarProd
  infer_instance

noncomputable def Z (μG : Measure G) (phi : G → ℝ) (β : ℝ) : ℝ :=
  ∫ U : Link L → G, boltz phi β U ∂(haarProd (L := L) μG)

theorem boltz_integrable (μG : Measure G) [IsProbabilityMeasure μG]
    {phi : G → ℝ} (hphi : Continuous phi) (β : ℝ) :
    Integrable (fun U : Link L → G => boltz phi β U) (haarProd (L := L) μG) :=
  (continuous_boltz hphi β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Z_pos (μG : Measure G) [IsProbabilityMeasure μG]
    {phi : G → ℝ} (hphi : Continuous phi) (β : ℝ) :
    0 < Z (L := L) μG phi β := by
  have hc := continuous_wilsonAction (L := L) hphi β
  obtain ⟨M, hM⟩ := (isCompact_range hc).bddAbove
  have hlow : ∀ U : Link L → G, Real.exp (-M) ≤ boltz phi β U := fun U =>
    Real.exp_le_exp.mpr (neg_le_neg (hM (Set.mem_range_self U)))
  have hint := boltz_integrable (L := L) μG hphi β
  calc (0 : ℝ) < Real.exp (-M) := Real.exp_pos _
    _ = ∫ _U : Link L → G, Real.exp (-M) ∂(haarProd (L := L) μG) := by simp [integral_const]
    _ ≤ Z (L := L) μG phi β :=
        integral_mono (integrable_const _) hint (fun U => hlow U)

noncomputable def gibbs (μG : Measure G) (phi : G → ℝ) (β : ℝ) : Measure (Link L → G) :=
  (ENNReal.ofReal (Z (L := L) μG phi β))⁻¹ •
    (haarProd (L := L) μG).withDensity (fun U => ENNReal.ofReal (boltz phi β U))

theorem gibbs_isProbability (μG : Measure G) [IsProbabilityMeasure μG]
    {phi : G → ℝ} (hphi : Continuous phi) (β : ℝ) :
    IsProbabilityMeasure (gibbs (L := L) μG phi β) := by
  refine ⟨?_⟩
  have hZ := Z_pos (L := L) μG hphi β
  have hint := boltz_integrable (L := L) μG hphi β
  have hl : ∫⁻ U, ENNReal.ofReal (boltz phi β U) ∂(haarProd (L := L) μG)
      = ENNReal.ofReal (Z (L := L) μG phi β) := by
    unfold Z
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun U => (boltz_pos phi β U).le)).symm
  simp only [gibbs, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul]
  rw [hl]
  exact ENNReal.inv_mul_cancel (by simpa using hZ) ENNReal.ofReal_ne_top

end Generic

section SU3

abbrev SU3 := Matrix.specialUnitaryGroup (Fin 3) ℂ

noncomputable def nReTr (g : SU3) : ℝ :=
  (((g : Matrix (Fin 3) (Fin 3) ℂ) 0 0 + (g : Matrix (Fin 3) (Fin 3) ℂ) 1 1 + (g : Matrix (Fin 3) (Fin 3) ℂ) 2 2).re) / 3

theorem continuous_nReTr : Continuous nReTr := by
  unfold nReTr
  have h0 : Continuous fun g : SU3 => (g : Matrix (Fin 3) (Fin 3) ℂ) 0 0 :=
    continuous_subtype_val.matrix_elem 0 0
  have h1 : Continuous fun g : SU3 => (g : Matrix (Fin 3) (Fin 3) ℂ) 1 1 :=
    continuous_subtype_val.matrix_elem 1 1
  have h2 : Continuous fun g : SU3 => (g : Matrix (Fin 3) (Fin 3) ℂ) 2 2 :=
    continuous_subtype_val.matrix_elem 2 2
  exact (Complex.continuous_re.comp ((h0.add h1).add h2)).div_const 3

theorem Z_pos_SU3 {L : ℕ} [NeZero L]
    [IsTopologicalGroup SU3] [CompactSpace SU3] [SecondCountableTopology SU3]
    [MeasurableSpace SU3] [BorelSpace SU3]
    (μG : Measure SU3) [IsProbabilityMeasure μG] (β : ℝ) :
    0 < Z (L := L) μG nReTr β :=
  Z_pos (L := L) μG continuous_nReTr β

end SU3

end YM3