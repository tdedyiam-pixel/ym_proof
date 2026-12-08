import Mathlib
import YmProof.SU3.YM_Lattice_Measure

open Topology

namespace YM3

instance instContinuousMulSU3 : ContinuousMul SU3 := ⟨by
  refine continuous_induced_rng.2 ?_
  exact ((continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd))⟩

instance instContinuousInvSU3 : ContinuousInv SU3 := ⟨by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ (fun U : SU3 => U⁻¹))
      = fun U : SU3 => star (U : Matrix (Fin 3) (Fin 3) ℂ) := by
    funext U
    rfl
  rw [h]
  exact continuous_subtype_val.star⟩

instance instIsTopologicalGroupSU3 : IsTopologicalGroup SU3 := ⟨⟩

theorem su3_entry_norm_le_one (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) (i j : Fin 3) : ‖A i j‖ ≤ 1 := by
  have h : A * star A = 1 := by
    have := (Matrix.mem_specialUnitaryGroup_iff.1 hA).1
    exact Matrix.mem_unitaryGroup_iff.1 this
  have hii := congrFun (congrFun h i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three, Matrix.one_apply_eq] at hii
  have hre := congrArg Complex.re hii
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.one_re] at hre
  have hsq : ‖A i j‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    fin_cases j <;> simp <;> nlinarith [sq_nonneg (A i 0).re, sq_nonneg (A i 0).im,
      sq_nonneg (A i 1).re, sq_nonneg (A i 1).im,
      sq_nonneg (A i 2).re, sq_nonneg (A i 2).im]
  nlinarith [norm_nonneg (A i j)]

theorem su3_isClosed :
    IsClosed ((Matrix.specialUnitaryGroup (Fin 3) ℂ : Set (Matrix (Fin 3) (Fin 3) ℂ))) := by
  have : ((Matrix.specialUnitaryGroup (Fin 3) ℂ : Set (Matrix (Fin 3) (Fin 3) ℂ)))
      = {A | A * star A = 1} ∩ {A | A.det = 1} := by
    ext A
    simp [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  rw [this]
  refine IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_eq ?_ continuous_const)
  · exact continuous_id.matrix_mul continuous_id.star
  · exact continuous_id.matrix_det

theorem su3_isCompact :
    IsCompact ((Matrix.specialUnitaryGroup (Fin 3) ℂ : Set (Matrix (Fin 3) (Fin 3) ℂ))) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin 3 =>
      Set.pi Set.univ fun _ : Fin 3 => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hK.of_isClosed_subset su3_isClosed ?_
  intro A hA i _ j _
  simpa using su3_entry_norm_le_one A hA i j

instance instCompactSpaceSU3 : CompactSpace SU3 :=
  isCompact_iff_compactSpace.1 su3_isCompact

instance instT2SU3 : T2Space SU3 := inferInstance

instance instSecondCountableSU3 : SecondCountableTopology SU3 := by
  let f : SU3 → (Fin 3 → Fin 3 → ℂ) := fun U i j => (U : Matrix (Fin 3) (Fin 3) ℂ) i j
  have hf : IsInducing f := ⟨rfl⟩
  exact hf.secondCountableTopology

noncomputable instance instMeasurableSpaceSU3 : MeasurableSpace SU3 := borel SU3

instance instBorelSU3 : BorelSpace SU3 := ⟨rfl⟩

end YM3