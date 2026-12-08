import Mathlib
import YmProof.SU3.YM_Lattice_Measure
import YmProof.SU3.YM_SU3_Instances

open MeasureTheory MeasureTheory.Measure TopologicalSpace

namespace YM3

noncomputable def haarSU3 : Measure SU3 :=
  Measure.haarMeasure (⊤ : PositiveCompacts SU3)

instance : IsHaarMeasure (haarSU3 : Measure SU3) := by
  unfold haarSU3; infer_instance

instance : IsProbabilityMeasure (haarSU3 : Measure SU3) :=
  ⟨by
    unfold haarSU3
    have h := Measure.haarMeasure_self (G := SU3) (K₀ := (⊤ : PositiveCompacts SU3))
    simpa using h⟩

noncomputable def Z_SU3_canonical {L : ℕ} [NeZero L] (β : ℝ) : ℝ :=
  Z (L := L) haarSU3 nReTr β

theorem Z_SU3_canonical_pos {L : ℕ} [NeZero L] (β : ℝ) : 0 < Z_SU3_canonical (L := L) β :=
  Z_pos_SU3 (L := L) haarSU3 β

noncomputable def gibbs_SU3_canonical {L : ℕ} [NeZero L] (β : ℝ) : Measure (Link L → SU3) :=
  gibbs (L := L) haarSU3 nReTr β

instance gibbs_SU3_canonical_prob {L : ℕ} [NeZero L] (β : ℝ) :
    IsProbabilityMeasure (gibbs_SU3_canonical (L := L) β) :=
  gibbs_isProbability (L := L) haarSU3 continuous_nReTr β

end YM3

example {L : ℕ} [NeZero L] : 0 < YM3.Z_SU3_canonical (L := L) 2.2 := YM3.Z_SU3_canonical_pos _