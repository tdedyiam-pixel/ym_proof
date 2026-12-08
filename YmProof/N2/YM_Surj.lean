import Mathlib
import YmProof.N2.YM_Group

/-!
Every element of `SU(N)` is the exponential of a bounded element of `su(N)`.
-/

open Matrix NormedSpace Unitary

namespace YM.Step
open YM.Curv

variable {n : Type*} [Fintype n] [DecidableEq n]

section Op
open scoped Matrix.Norms.L2Operator

theorem unitary_log (R : Matrix n n ℂ) (hR : Rᴴ * R = 1) :
    ∃ H : Matrix n n ℂ, Hᴴ = H ∧ ‖H‖ ≤ Real.pi ∧ exp (Complex.I • H) = R := by
  have hmem : R ∈ unitary (Matrix n n ℂ) := Unitary.mem_iff.2 ⟨hR, mul_eq_one_comm.1 hR⟩
  let U : unitary (Matrix n n ℂ) := ⟨R, hmem⟩
  have fin : (spectrum ℂ R).Finite := Matrix.finite_spectrum R
  have normal : IsStarNormal R := isStarNormal_of_mem_unitary hmem
  set H : Matrix n n ℂ := (Unitary.argSelfAdjoint U : Matrix n n ℂ) with hH
  have Hc : H = cfc (fun z : ℂ => (z.arg : ℂ)) R := by rw [hH, Unitary.argSelfAdjoint_coe]
  have cont : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ R) := fun f => fin.continuousOn f
  have step : Complex.I • H = cfc (fun z : ℂ => Complex.I * (z.arg : ℂ)) R := by
    rw [Hc, cfc_const_mul Complex.I (fun z : ℂ => (z.arg : ℂ)) R (cont _)]
  refine ⟨H, (Unitary.argSelfAdjoint U).2, ?_, ?_⟩
  · rw [Hc]
    refine norm_cfc_le Real.pi_pos.le fun z _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_arg_le_pi z
  · rw [step, ← CFC.complex_exp_eq_normedSpace_exp,
      ← cfc_comp' Complex.exp (fun z : ℂ => Complex.I * (z.arg : ℂ)) R
        (Complex.continuous_exp.continuousOn) (cont _)]
    conv_rhs => rw [← cfc_id ℂ R]
    refine cfc_congr fun z hz => ?_
    have n1 : ‖z‖ = 1 := by
      have := spectrum.subset_circle_of_unitary (𝕜 := ℂ) hmem hz
      simpa using this
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [n1, Complex.ofReal_one, one_mul, mul_comm] at this
    exact this

theorem hermitian_diag_le (H w : Matrix n n ℂ) (θ : n → ℝ) (hw : wᴴ * w = 1)
    (hd : H = w * diagonal (fun i => (θ i : ℂ)) * wᴴ) (i : n) : |θ i| ≤ ‖H‖ := by
  have hw2 : w * wᴴ = 1 := mul_eq_one_comm.1 hw
  have hdd : diagonal (fun i => (θ i : ℂ)) = wᴴ * H * w := by
    rw [hd]
    simp only [Matrix.mul_assoc]
    rw [hw, Matrix.mul_one, ← Matrix.mul_assoc, hw, Matrix.one_mul]
  have hwU : w ∈ unitary (Matrix n n ℂ) := Unitary.mem_iff.2 ⟨hw, hw2⟩
  have hn : ‖diagonal (fun i => (θ i : ℂ))‖ = ‖H‖ := by
    have hsw : wᴴ ∈ unitary (Matrix n n ℂ) := Unitary.star_mem hwU
    rw [hdd, CStarRing.norm_mul_mem_unitary _ hwU, CStarRing.norm_mem_unitary_mul _ hsw]
  have a := norm_le_pi_norm (fun i => (θ i : ℂ)) i
  rw [← l2_opNorm_diagonal, hn, Complex.norm_real, Real.norm_eq_abs] at a
  exact a

theorem unitary_angles (R : Matrix n n ℂ) (hR : Rᴴ * R = 1) :
    ∃ (w : Matrix n n ℂ) (θ : n → ℝ), wᴴ * w = 1 ∧ (∀ i, |θ i| ≤ Real.pi) ∧
      R = w * diagonal (fun i => Complex.exp (Complex.I * θ i)) * wᴴ := by
  obtain ⟨H, hH, hn, he⟩ := unitary_log R hR
  have sk : (Complex.I • H)ᴴ = -(Complex.I • H) := by
    rw [conjTranspose_smul, hH, Complex.star_def, Complex.conj_I, neg_smul]
  obtain ⟨w, θ, hw, hX, hexp⟩ := skew_spectral (Complex.I • H) sk
  have hd : H = w * diagonal (fun i => (θ i : ℂ)) * wᴴ := by
    have e : diagonal (fun i => Complex.I * (θ i : ℂ))
        = Complex.I • diagonal (fun i => (θ i : ℂ)) := by
      rw [← diagonal_smul]; rfl
    rw [e, Matrix.mul_smul, Matrix.smul_mul] at hX
    exact smul_right_injective _ Complex.I_ne_zero hX
  refine ⟨w, θ, hw, fun i => (hermitian_diag_le H w θ hw hd i).trans hn, ?_⟩
  rw [← he, hexp]

end Op

section Frob
open scoped Matrix.Norms.Frobenius

theorem exp_surj [Nonempty n] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : Matrix n n ℂ, IsSU R → ∃ X, IsSu X ∧ exp X = R ∧ ‖X‖ ≤ D := by
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  have π0 := Real.pi_pos
  set b : ℝ := Real.pi + Real.pi * N with hb
  have b0 : 0 ≤ b := by positivity
  refine ⟨Real.sqrt (N * b ^ 2), Real.sqrt_nonneg _, fun R hR => ?_⟩
  obtain ⟨w, θ, hw, hπ, hRd⟩ := unitary_angles R hR.1
  have hw2 : w * wᴴ = 1 := mul_eq_one_comm.1 hw
  have du : w.det * wᴴ.det = 1 := by rw [← det_mul, hw2, det_one]
  have hdet : Complex.exp (Complex.I * ((∑ i, θ i : ℝ) : ℂ)) = 1 := by
    have h := hR.2
    rw [hRd, det_mul, det_mul, det_diagonal, mul_right_comm, du, one_mul,
      ← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum] at h
    exact h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hdet
  have hsum : (∑ i, θ i) = (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa using this
  have kb : |(k : ℝ)| * (2 * Real.pi) ≤ N * Real.pi := by
    have a : |∑ i, θ i| ≤ N * Real.pi := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => hπ i).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rwa [hsum, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at a
  obtain ⟨i0⟩ := ‹Nonempty n›
  set θ' : n → ℝ := fun i => θ i - if i = i0 then (k : ℝ) * (2 * Real.pi) else 0 with hθ'
  set X : Matrix n n ℂ := w * diagonal (fun i => Complex.I * θ' i) * wᴴ with hX
  have sum0 : ∑ i, θ' i = 0 := by
    simp only [hθ', Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hsum, sub_self]
  have Xsk : Xᴴ = -X := by
    have d : (diagonal (fun i => Complex.I * (θ' i : ℂ)))ᴴ
        = -diagonal (fun i => Complex.I * (θ' i : ℂ)) := by
      rw [diagonal_conjTranspose, diagonal_neg]
      congr 1; funext i
      simp [Complex.conj_ofReal]
    rw [hX, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, d,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have Xtr : X.trace = 0 := by
    rw [hX, trace_mul_cycle, hw, Matrix.one_mul, trace_diagonal, ← Finset.mul_sum,
      ← Complex.ofReal_sum, sum0, Complex.ofReal_zero, mul_zero]
  have Xexp : exp X = R := by
    let u : (Matrix n n ℂ)ˣ := ⟨w, wᴴ, hw2, hw⟩
    have h := Matrix.exp_units_conj u (diagonal (fun i => Complex.I * (θ' i : ℂ)))
    change exp X = w * exp (diagonal (fun i => Complex.I * (θ' i : ℂ))) * wᴴ at h
    rw [h, exp_diagonal, hRd]
    congr 2
    congr 1
    funext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    have e : Complex.I * (θ' i : ℂ) = Complex.I * (θ i : ℂ)
        - ((if i = i0 then k else 0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [hθ']
      split_ifs <;> push_cast <;> ring
    rw [e, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  refine ⟨X, ⟨Xsk, Xtr⟩, Xexp, ?_⟩
  have sq : ‖X‖ ^ 2 ≤ N * b ^ 2 := by
    rw [norm_skew_sq X w θ' hw hX]
    have each : ∀ i ∈ Finset.univ, θ' i ^ 2 ≤ b ^ 2 := by
      intro i _
      have : |θ' i| ≤ b := by
        have h1 : |θ' i| ≤ |θ i| + |(k : ℝ)| * (2 * Real.pi) := by
          simp only [hθ']
          refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
          split_ifs
          · rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
          · rw [abs_zero]; positivity
        rw [hb]
        have := hπ i
        nlinarith
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := Real.sqrt_le_sqrt sq
  rwa [Real.sqrt_sq (norm_nonneg _)] at this

end Frob

end YM.Step

#print axioms YM.Step.exp_surj
