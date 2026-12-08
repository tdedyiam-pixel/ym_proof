import Mathlib
import YmProof.YM_Lattice_Measure
import YmProof.YM_SU2_Instances

open MeasureTheory MeasureTheory.Measure TopologicalSpace

namespace YM

noncomputable def haarSU2 : Measure SU2 :=
  Measure.haarMeasure (⊤ : PositiveCompacts SU2)

instance : IsHaarMeasure (haarSU2 : Measure SU2) := by
  unfold haarSU2; infer_instance

instance : IsProbabilityMeasure (haarSU2 : Measure SU2) :=
  ⟨by
    unfold haarSU2
    have h := Measure.haarMeasure_self (G := SU2) (K₀ := (⊤ : PositiveCompacts SU2))
    simpa using h⟩

noncomputable def Z_SU2_canonical {L : ℕ} [NeZero L] (β : ℝ) : ℝ :=
  Z (L := L) haarSU2 halfReTr β

theorem Z_SU2_canonical_pos {L : ℕ} [NeZero L] (β : ℝ) : 0 < Z_SU2_canonical (L := L) β :=
  Z_pos_SU2 (L := L) haarSU2 β

noncomputable def gibbs_SU2_canonical {L : ℕ} [NeZero L] (β : ℝ) : Measure (Link L → SU2) :=
  gibbs (L := L) haarSU2 halfReTr β

instance gibbs_SU2_canonical_prob {L : ℕ} [NeZero L] (β : ℝ) :
    IsProbabilityMeasure (gibbs_SU2_canonical (L := L) β) :=
  gibbs_isProbability (L := L) haarSU2 continuous_halfReTr β

end YM

example {L : ℕ} [NeZero L] : 0 < YM.Z_SU2_canonical (L := L) 2.2 := YM.Z_SU2_canonical_pos _