import Mathlib
import YmProof.YM_Schur_D6

theorem hb_of_gap_propagate
    (K : Set ℝ) (β0 CG D : ℝ) (mn b : ℝ → ℝ)
    (hCG : 0 ≤ CG)
    (hKD : ∀ β ∈ K, |β - β0| ≤ D)
    (hmn0 : 0 < mn β0)
    (hmnpos : ∀ β ∈ K, 0 < mn β)
    (hG : ∀ β ∈ K, |Real.log (mn β) - Real.log (mn β0)| ≤ CG * |β - β0|)
    (hb : ∀ β ∈ K, b β = Real.exp (-(mn β))) :
    ∃ η : ℝ, 0 < η ∧ ∀ β ∈ K, b β ≤ 1 - η := by
  have hs : 0 < mn β0 * Real.exp (-(CG * D)) := mul_pos hmn0 (Real.exp_pos _)
  refine ⟨1 - Real.exp (-(mn β0 * Real.exp (-(CG * D)))), ?_, ?_⟩
  · have : Real.exp (-(mn β0 * Real.exp (-(CG * D)))) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
    linarith
  · intro β hβ
    have h1 := gap_propagate mn CG β0 β hmn0 (hmnpos β hβ) (hG β hβ)
    have h2 : CG * |β - β0| ≤ CG * D := mul_le_mul_of_nonneg_left (hKD β hβ) hCG
    have h3 : Real.exp (-(CG * D)) ≤ Real.exp (-(CG * |β - β0|)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h4 : mn β0 * Real.exp (-(CG * D)) ≤ mn β :=
      le_trans (mul_le_mul_of_nonneg_left h3 hmn0.le) h1
    have h5 : Real.exp (-(mn β)) ≤ Real.exp (-(mn β0 * Real.exp (-(CG * D)))) :=
      Real.exp_le_exp.mpr (neg_le_neg h4)
    rw [hb β hβ]
    linarith
