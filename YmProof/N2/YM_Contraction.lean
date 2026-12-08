import Mathlib
import YmProof.N2.YM_Main

/-!
Global form: one random step multiplies the Lipschitz constant by
`1 - (σ²/2) (N/2 - h) + C σ³`.
-/

open Matrix NormedSpace MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace YM.Step

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem step_contract [Nonempty n] (h : ℝ) (h0 : 0 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
      ∀ H : Matrix n n ℂ, OpLe h H → ∀ L : ℝ, 0 ≤ L → ∀ g : Matrix n n ℂ → ℝ,
      Measurable g → Lip L g →
      Lip (L * (1 - σ ^ 2 * (Fintype.card n / 2 - h) / 2 + C * σ ^ 3)) (P σ H g) := by
  obtain ⟨C, t0, C0, t0p, main⟩ := short_step (n := n) h h0
  refine ⟨C, C0, fun σ σp σ1 H hH L hL g gm hg U hU X hX => ?_⟩
  obtain ⟨C2, C20, st⟩ := main σ σp σ1
  set q := 1 - σ ^ 2 * (Fintype.card n / 2 - h) / 2 + C * σ ^ 3 with hq
  rcases eq_or_ne X 0 with rfl | hX0
  · simp [NormedSpace.exp_zero]
  set s := ‖X‖ with hs
  have sp : 0 < s := norm_pos_iff.2 hX0
  set X1 : Matrix n n ℂ := s⁻¹ • X with hX1
  have X1su : IsSu X1 := isSu_smul hX _
  have X1n : ‖X1‖ = 1 := by
    rw [hX1, norm_smul, norm_inv, Real.norm_of_nonneg sp.le, ← hs, inv_mul_cancel₀ sp.ne']
  have back : ∀ b : ℝ, (b * s) • X1 = b • X := fun b => by
    rw [hX1, smul_smul, mul_assoc, mul_inv_cancel₀ sp.ne', mul_one]
  have main := subdivide (fun τ => P σ H g (exp (τ • X) * U)) (L * q * s) (C2 * L * s ^ 2)
    (t0 / s) (div_pos t0p sp) (by
      intro a b _ b0 bt _
      have Vsu : IsSU (exp (a • X) * U) := isSU_mul (isSU_exp (isSu_smul hX a)) hU
      have bs : b * s < t0 := (lt_div_iff₀ sp).1 bt
      have h := st H hH L hL g gm hg _ Vsu X1 X1su X1n (b * s) (mul_nonneg b0 sp.le) bs
      have e : exp ((a + b) • X) * U = exp ((b * s) • X1) * (exp (a • X) * U) := by
        rw [back, ← Matrix.mul_assoc, ← Matrix.exp_add_of_commute, ← add_smul, add_comm b a]
        exact ((Commute.refl X).smul_left b).smul_right a
      rw [e]
      refine h.trans (le_of_eq ?_)
      ring)
  simpa [NormedSpace.exp_zero] using main

theorem measurable_P (σ : ℝ) (H : Matrix n n ℂ) (g : Matrix n n ℂ → ℝ) [MeasurableSpace (Matrix n n ℂ)]
    [BorelSpace (Matrix n n ℂ)] (gm : Measurable g) : Measurable (P σ H g) := by
  have e : Continuous (fun p : Matrix n n ℂ × E n => pt σ p.1 p.2) := by
    have h : Continuous (exp : Matrix n n ℂ → Matrix n n ℂ) := exp_continuous
    exact (h.comp ((cont_eta.comp continuous_snd).const_smul σ)).mul continuous_fst
  haveI : SecondCountableTopology (Matrix n n ℂ) :=
    inferInstanceAs (SecondCountableTopology (n → n → ℂ))
  have ψc : Continuous (fun p : Matrix n n ℂ × E n => psi σ H p.1 p.2) :=
    (cont_pot H).comp (e.sub continuous_fst)
  have wc : Continuous (fun p : Matrix n n ℂ × E n => YM.Tilt.w p.2) :=
    YM.Tilt.cont_w.comp continuous_snd
  have m1 : Measurable (fun p : Matrix n n ℂ × E n =>
      g (pt σ p.1 p.2) * Real.exp (psi σ H p.1 p.2) * YM.Tilt.w p.2) :=
    ((gm.comp e.measurable).mul ψc.measurable.exp).mul wc.measurable
  have m2 : Measurable (fun p : Matrix n n ℂ × E n =>
      Real.exp (psi σ H p.1 p.2) * YM.Tilt.w p.2) := ψc.measurable.exp.mul wc.measurable
  unfold P YM.Tilt.T
  exact (m1.stronglyMeasurable.integral_prod_right'.measurable).div
    (m2.stronglyMeasurable.integral_prod_right'.measurable)

end YM.Step

#print axioms YM.Step.step_contract
#print axioms YM.Step.measurable_P
