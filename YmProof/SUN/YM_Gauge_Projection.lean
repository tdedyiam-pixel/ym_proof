import Mathlib
import YmProof.SUN.YM_Stage7_Complete

open MeasureTheory InnerProductSpace

namespace YMN
variable [Rank]
variable {L : ℕ} [NeZero L]
variable [MeasureTheory.Measure.IsMulRightInvariant (haarSU3 : Measure SUc)]

theorem measurePreserving_gact (g : SliceGauge L) :
    MeasurePreserving (gact g) (μSlice L) (μSlice L) := by
  unfold μSlice
  have h : ∀ e : SliceIdx L, MeasurePreserving
      (fun x : SUc => (g e.1 * x) * (g (shift3 e.1 e.2))⁻¹) haarSU3 haarSU3 := fun e =>
    (measurePreserving_mul_right haarSU3 (g (shift3 e.1 e.2))⁻¹).comp
      (measurePreserving_mul_left haarSU3 (g e.1))
  exact measurePreserving_pi (fun _ : SliceIdx L => haarSU3) (fun _ : SliceIdx L => haarSU3) h

/-- Koopman operator `U_g f = f ∘ (g • ·)`, an isometry of `L²`. -/
noncomputable def Uop (g : SliceGauge L) :
    Lp ℝ 2 (μSlice L) →L[ℝ] Lp ℝ 2 (μSlice L) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (gact g) (measurePreserving_gact g)).toContinuousLinearMap

/-- Gauge-invariant functions. -/
noncomputable def invSub (L : ℕ) [NeZero L] :
    Submodule ℝ (Lp ℝ 2 (μSlice L)) :=
  ⨅ g : SliceGauge L,
    LinearMap.ker (Uop g - ContinuousLinearMap.id ℝ (Lp ℝ 2 (μSlice L))).toLinearMap

theorem mem_invSub {f : Lp ℝ 2 (μSlice L)} : f ∈ invSub L ↔ ∀ g, Uop g f = f := by
  simp [invSub, Submodule.mem_iInf, sub_eq_zero]

theorem isClosed_invSub : IsClosed (invSub L : Set (Lp ℝ 2 (μSlice L))) := by
  have : (invSub L : Set (Lp ℝ 2 (μSlice L))) = ⋂ g : SliceGauge L, {f | Uop g f = f} := by
    ext f
    simp [mem_invSub]
  rw [this]
  exact isClosed_iInter fun g => isClosed_eq (Uop g).continuous continuous_id

instance : (invSub L).HasOrthogonalProjection := by
  have : CompleteSpace (invSub L) := isClosed_invSub.completeSpace_coe
  infer_instance

/-- The gauge-projection operator (orthogonal projection onto gauge-invariant functions). -/
noncomputable def Pgauge (L : ℕ) [NeZero L] :
    Lp ℝ 2 (μSlice L) →L[ℝ] Lp ℝ 2 (μSlice L) :=
  (invSub L).starProjection

theorem Pgauge_symm (x y : Lp ℝ 2 (μSlice L)) :
    ⟪Pgauge L x, y⟫_ℝ = ⟪x, Pgauge L y⟫_ℝ :=
  Submodule.inner_starProjection_left_eq_right _ x y

theorem Pgauge_mem (x : Lp ℝ 2 (μSlice L)) : Pgauge L x ∈ invSub L :=
  Submodule.starProjection_apply_mem _ x

theorem Pgauge_of_mem {x : Lp ℝ 2 (μSlice L)} (hx : x ∈ invSub L) : Pgauge L x = x :=
  (Submodule.starProjection_eq_self_iff).2 hx

theorem Pgauge_idem : (Pgauge L).comp (Pgauge L) = Pgauge L :=
  ContinuousLinearMap.ext fun x => Pgauge_of_mem (Pgauge_mem x)

/-- The (compressed) physical slice operator. -/
noncomputable def Tphys (L : ℕ) [NeZero L] (β : ℝ) :
    Lp ℝ 2 (μSlice L) →L[ℝ] Lp ℝ 2 (μSlice L) :=
  (Pgauge L).comp ((T0 L β).comp (Pgauge L))

theorem Tphys_posSymm (β : ℝ) (hβ : 0 ≤ β) : PosSymm (Tphys L β) :=
  stage7_posSymm β hβ (Pgauge L) Pgauge_symm

/-- Reflection-positivity block bound with the concrete gauge projection (no abstract `P`). -/
theorem stage7_rp_gauge (β : ℝ) (hβ : 0 ≤ β)
    (Pb Qb : Lp ℝ 2 (μSlice L) →L[ℝ] Lp ℝ 2 (μSlice L))
    (hPQ : Pb + Qb = 1)
    (hPbs : ∀ x y, ⟪Pb x, y⟫_ℝ = ⟪x, Pb y⟫_ℝ)
    (hQbs : ∀ x y, ⟪Qb x, y⟫_ℝ = ⟪x, Qb y⟫_ℝ)
    (hPQ0 : ∀ x, Pb (Qb x) = 0) :
    ‖Qb.comp ((Tphys L β).comp Pb)‖ ^ 2 ≤
      ‖Qb.comp ((Tphys L β).comp Qb)‖ * ‖Pb.comp ((Tphys L β).comp Pb)‖ :=
  stage7_rp β hβ (Pgauge L) Pb Qb Pgauge_symm hPQ hPbs hQbs hPQ0

end YMN