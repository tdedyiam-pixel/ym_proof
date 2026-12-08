import Mathlib
import YmProof.SUN.YM_Lattice_Measure

open Topology

namespace YMN
variable [Rank]
instance instContinuousMulSU3 : ContinuousMul SUc := ⟨by
  refine continuous_induced_rng.2 ?_
  exact ((continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd))⟩

instance instContinuousInvSU3 : ContinuousInv SUc := ⟨by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ (fun U : SUc => U⁻¹))
      = fun U : SUc => star (U : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) := by
    funext U
    rfl
  rw [h]
  exact continuous_subtype_val.star⟩

instance instIsTopologicalGroupSU3 : IsTopologicalGroup SUc := ⟨⟩

theorem su3_entry_norm_le_one (A : Matrix (Fin Rank.n) (Fin Rank.n) ℂ)
    (hA : A ∈ Matrix.specialUnitaryGroup (Fin Rank.n) ℂ) (i j : Fin Rank.n) : ‖A i j‖ ≤ 1 :=
  entry_norm_bound_of_unitary (Matrix.mem_specialUnitaryGroup_iff.1 hA).1 i j

theorem abs_nReTr_le_one (U : SUc) : |nReTr U| ≤ 1 := by
  have h : |(Matrix.trace (U : Matrix (Fin Rank.n) (Fin Rank.n) ℂ)).re| ≤ (Rank.n : ℝ) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold Matrix.trace
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => su3_entry_norm_le_one U.1 U.2 i i).trans ?_
    simp
  unfold nReTr
  rw [abs_div, abs_of_pos rank_pos, div_le_one rank_pos]
  exact h

theorem su3_isClosed :
    IsClosed ((Matrix.specialUnitaryGroup (Fin Rank.n) ℂ : Set (Matrix (Fin Rank.n) (Fin Rank.n) ℂ))) := by
  have : ((Matrix.specialUnitaryGroup (Fin Rank.n) ℂ : Set (Matrix (Fin Rank.n) (Fin Rank.n) ℂ)))
      = {A | A * star A = 1} ∩ {A | A.det = 1} := by
    ext A
    simp [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  rw [this]
  refine IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_eq ?_ continuous_const)
  · exact continuous_id.matrix_mul continuous_id.star
  · exact continuous_id.matrix_det

theorem su3_isCompact :
    IsCompact ((Matrix.specialUnitaryGroup (Fin Rank.n) ℂ : Set (Matrix (Fin Rank.n) (Fin Rank.n) ℂ))) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin Rank.n =>
      Set.pi Set.univ fun _ : Fin Rank.n => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hK.of_isClosed_subset su3_isClosed ?_
  intro A hA i _ j _
  simpa using su3_entry_norm_le_one A hA i j

instance instCompactSpaceSU3 : CompactSpace SUc :=
  isCompact_iff_compactSpace.1 su3_isCompact

instance instT2SU3 : T2Space SUc := inferInstance

instance instSecondCountableSU3 : SecondCountableTopology SUc := by
  let f : SUc → (Fin Rank.n → Fin Rank.n → ℂ) := fun U i j => (U : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) i j
  have hf : IsInducing f := ⟨rfl⟩
  exact hf.secondCountableTopology

noncomputable instance instMeasurableSpaceSU3 : MeasurableSpace SUc := borel SUc

instance instBorelSU3 : BorelSpace SUc := ⟨rfl⟩

end YMN