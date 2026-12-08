import Mathlib
import YmProof.SUN.YM_Concrete_Transfer

open MeasureTheory InnerProductSpace

namespace YMN
variable [Rank]
variable {L : ℕ} [NeZero L]

theorem stage7_posSymm (β : ℝ) (hβ : 0 ≤ β)
    (P : Lp ℝ 2 (μSlice L) →L[ℝ] Lp ℝ 2 (μSlice L))
    (hPs : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) :
    PosSymm (P.comp ((T0 L β).comp P)) :=
  posSymm_compress (T0_posSymm β hβ) hPs

theorem stage7_rp (β : ℝ) (hβ : 0 ≤ β)
    (P Pb Qb : Lp ℝ 2 (μSlice L) →L[ℝ] Lp ℝ 2 (μSlice L))
    (hPs : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hPQ : Pb + Qb = 1)
    (hPbs : ∀ x y, ⟪Pb x, y⟫_ℝ = ⟪x, Pb y⟫_ℝ)
    (hQbs : ∀ x y, ⟪Qb x, y⟫_ℝ = ⟪x, Qb y⟫_ℝ)
    (hPQ0 : ∀ x, Pb (Qb x) = 0) :
    ‖Qb.comp ((P.comp ((T0 L β).comp P)).comp Pb)‖ ^ 2 ≤
      ‖Qb.comp ((P.comp ((T0 L β).comp P)).comp Qb)‖ *
        ‖Pb.comp ((P.comp ((T0 L β).comp P)).comp Pb)‖ :=
  rp_physical_bound P (T0 L β) Pb Qb (T0_posSymm β hβ) hPs hPQ hPbs hQbs hPQ0

end YMN
