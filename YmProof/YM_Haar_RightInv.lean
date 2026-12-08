import Mathlib
import YmProof.YM_Gauge_Projection
 
open MeasureTheory
 
namespace YM
 
instance instRightInvHaarSU2 : (haarSU2 : Measure SU2).IsMulRightInvariant where
  map_mul_right_eq_self b := by
    have hc : Continuous (fun x : SU2 => x * b) := continuous_id.mul continuous_const
    haveI : IsProbabilityMeasure (Measure.map (fun x : SU2 => x * b) haarSU2) :=
      ⟨by rw [Measure.map_apply hc.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    haveI : (Measure.map (fun x : SU2 => x * b) haarSU2).IsOpenPosMeasure :=
      hc.isOpenPosMeasure_map (Equiv.mulRight b).surjective
    haveI : (Measure.map (fun x : SU2 => x * b) haarSU2).IsHaarMeasure := { }
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
 
instance instInvInvHaarSU2 : (haarSU2 : Measure SU2).IsInvInvariant where
  inv_eq_self := by
    haveI : IsProbabilityMeasure (haarSU2 : Measure SU2).inv := ⟨by
      show Measure.map (Inv.inv : SU2 → SU2) haarSU2 Set.univ = 1
      rw [Measure.map_apply continuous_inv.measurable MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    haveI : (haarSU2 : Measure SU2).inv.IsOpenPosMeasure :=
      continuous_inv.isOpenPosMeasure_map inv_surjective
    haveI : (haarSU2 : Measure SU2).inv.IsHaarMeasure := { }
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
 
theorem integral_haarSU2_mul_right (f : SU2 → ℝ) (b : SU2) :
    ∫ x, f (x * b) ∂(haarSU2 : Measure SU2) = ∫ x, f x ∂(haarSU2 : Measure SU2) :=
  integral_mul_right_eq_self f b
 
theorem integral_haarSU2_mul_left (f : SU2 → ℝ) (a : SU2) :
    ∫ x, f (a * x) ∂(haarSU2 : Measure SU2) = ∫ x, f x ∂(haarSU2 : Measure SU2) :=
  integral_mul_left_eq_self f a
 
theorem integral_haarSU2_inv (f : SU2 → ℝ) :
    ∫ x, f x⁻¹ ∂(haarSU2 : Measure SU2) = ∫ x, f x ∂(haarSU2 : Measure SU2) :=
  integral_inv_eq_self f (haarSU2 : Measure SU2)
 
section Slice
variable {L : ℕ}
 
theorem measurePreserving_twoSided (a b : SliceIdx L → SU2) :
    MeasurePreserving (fun (u : SliceConfig L) (l : SliceIdx L) => a l * u l * b l)
      (μSlice L) (μSlice L) := by
  unfold μSlice
  have h : ∀ l : SliceIdx L, MeasurePreserving (fun x : SU2 => (a l * x) * b l)
      haarSU2 haarSU2 := fun l =>
    (measurePreserving_mul_right haarSU2 (b l)).comp (measurePreserving_mul_left haarSU2 (a l))
  exact measurePreserving_pi (fun _ : SliceIdx L => haarSU2) (fun _ : SliceIdx L => haarSU2) h
 
theorem measurePreserving_gact' [NeZero L] (g : SliceGauge L) :
    MeasurePreserving (gact g) (μSlice L) (μSlice L) :=
  measurePreserving_twoSided (fun e => g e.1) (fun e => (g (shift3 e.1 e.2))⁻¹)
 
theorem measurePreserving_linkInv :
    MeasurePreserving (fun (u : SliceConfig L) (l : SliceIdx L) => (u l)⁻¹)
      (μSlice L) (μSlice L) := by
  unfold μSlice
  have h : ∀ l : SliceIdx L, MeasurePreserving (fun x : SU2 => x⁻¹) haarSU2 haarSU2 :=
    fun l => Measure.measurePreserving_inv haarSU2
  exact measurePreserving_pi (fun _ : SliceIdx L => haarSU2) (fun _ : SliceIdx L => haarSU2) h
 
end Slice
 
section Uncond
open InnerProductSpace
variable (L : ℕ) [NeZero L]
 
theorem Pgauge_symm_uncond (x y : Lp ℝ 2 (μSlice L)) :
    ⟪Pgauge L x, y⟫_ℝ = ⟪x, Pgauge L y⟫_ℝ := Pgauge_symm x y
 
theorem Pgauge_idem_uncond : (Pgauge L).comp (Pgauge L) = Pgauge L := Pgauge_idem
 
theorem Tphys_posSymm_uncond (β : ℝ) (hβ : 0 ≤ β) : PosSymm (Tphys L β) :=
  Tphys_posSymm β hβ
 
theorem stage7_rp_gauge_uncond (β : ℝ) (hβ : 0 ≤ β)
    (Pb Qb : Lp ℝ 2 (μSlice L) →L[ℝ] Lp ℝ 2 (μSlice L))
    (hPQ : Pb + Qb = 1)
    (hPbs : ∀ x y, ⟪Pb x, y⟫_ℝ = ⟪x, Pb y⟫_ℝ)
    (hQbs : ∀ x y, ⟪Qb x, y⟫_ℝ = ⟪x, Qb y⟫_ℝ)
    (hPQ0 : ∀ x, Pb (Qb x) = 0) :
    ‖Qb.comp ((Tphys L β).comp Pb)‖ ^ 2 ≤
      ‖Qb.comp ((Tphys L β).comp Qb)‖ * ‖Pb.comp ((Tphys L β).comp Pb)‖ :=
  stage7_rp_gauge β hβ Pb Qb hPQ hPbs hQbs hPQ0
 
end Uncond
end YM
 

