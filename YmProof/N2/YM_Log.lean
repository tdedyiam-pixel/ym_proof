import Mathlib
import YmProof.N2.YM_Geometry

/-!
A logarithm on unitary matrices near the identity, with a Lipschitz bound and
tracelessness for determinant one.
-/

open Matrix NormedSpace Unitary

namespace YM.Curv

variable {n : Type*} [Fintype n] [DecidableEq n]

section Op
open scoped Matrix.Norms.L2Operator

theorem opNorm_sq_le_fsq (A : Matrix n n ℂ) : ‖A‖ ^ 2 ≤ fsq A := by
  have key : ‖A‖ ≤ Real.sqrt (fsq A) := by
    rw [← l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have h : ‖toEuclideanCLM (𝕜 := ℂ) A x‖ ^ 2 ≤ fsq A * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      unfold fsq
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [ofLp_toEuclideanCLM]
      have a : ‖(A *ᵥ x.ofLp) i‖ ≤ ∑ j, ‖A i j‖ * ‖x.ofLp j‖ := by
        unfold mulVec dotProduct
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun j _ => norm_mul _ _
      have b := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖)
        (fun j => ‖x.ofLp j‖)
      refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans (b.trans (le_of_eq ?_))
      congr 1
      exact Finset.sum_congr rfl fun j _ => (Complex.normSq_eq_norm_sq _).symm
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (fsq_nonneg A),
      Real.sqrt_sq (norm_nonneg _)] at this
  have := pow_le_pow_left₀ (norm_nonneg _) key 2
  rwa [Real.sq_sqrt (fsq_nonneg A)] at this

theorem exists_skew_log (R : Matrix n n ℂ) (hR : Rᴴ * R = 1) (h : fsq (R - 1) < 4) :
    ∃ X : Matrix n n ℂ, Xᴴ = -X ∧ exp X = R ∧
      ∀ (w : Matrix n n ℂ) (θ : n → ℝ), wᴴ * w = 1 →
        X = w * diagonal (fun i => Complex.I * θ i) * wᴴ → ∀ i, |θ i| ≤ Real.pi := by
  have hmem : R ∈ unitary (Matrix n n ℂ) := Unitary.mem_iff.2 ⟨hR, mul_eq_one_comm.1 hR⟩
  let U : unitary (Matrix n n ℂ) := ⟨R, hmem⟩
  have hlt : ‖(U : Matrix n n ℂ) - 1‖ < 2 := by
    have a := opNorm_sq_le_fsq (R - 1)
    change ‖R - 1‖ < 2
    nlinarith [norm_nonneg (R - 1)]
  set H : Matrix n n ℂ := (Unitary.argSelfAdjoint U : Matrix n n ℂ) with hH
  have hHsa : Hᴴ = H := (Unitary.argSelfAdjoint U).2
  have hHn : ‖H‖ ≤ Real.pi := by
    rw [hH, Unitary.argSelfAdjoint_coe]
    refine norm_cfc_le Real.pi_pos.le fun z _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_arg_le_pi z
  have hexp : exp (Complex.I • H) = R := by
    have e := congrArg Subtype.val (expUnitary_argSelfAdjoint hlt)
    rwa [selfAdjoint.expUnitary_coe] at e
  refine ⟨Complex.I • H, ?_, hexp, ?_⟩
  · rw [conjTranspose_smul, hHsa, Complex.star_def, Complex.conj_I, neg_smul]
  · intro w θ hw hX i
    have hw2 : w * wᴴ = 1 := mul_eq_one_comm.1 hw
    have hd : H = w * diagonal (fun i => (θ i : ℂ)) * wᴴ := by
      have e : diagonal (fun i => Complex.I * (θ i : ℂ))
          = Complex.I • diagonal (fun i => (θ i : ℂ)) := by
        rw [← diagonal_smul]; rfl
      rw [e, Matrix.mul_smul, Matrix.smul_mul] at hX
      exact smul_right_injective _ Complex.I_ne_zero hX
    have hdd : diagonal (fun i => (θ i : ℂ)) = wᴴ * H * w := by
      rw [hd]
      simp only [Matrix.mul_assoc]
      rw [hw, Matrix.mul_one, ← Matrix.mul_assoc, hw, Matrix.one_mul]
    have hwU : w ∈ unitary (Matrix n n ℂ) := Unitary.mem_iff.2 ⟨hw, hw2⟩
    have hn : ‖diagonal (fun i => (θ i : ℂ))‖ = ‖H‖ := by
      have hsw : wᴴ ∈ unitary (Matrix n n ℂ) := Unitary.star_mem hwU
      rw [hdd, CStarRing.norm_mul_mem_unitary _ hwU, CStarRing.norm_mem_unitary_mul _ hsw]
    have a := norm_le_pi_norm (fun i => (θ i : ℂ)) i
    rw [← l2_opNorm_diagonal, hn] at a
    rw [Complex.norm_real, Real.norm_eq_abs] at a
    exact a.trans hHn

end Op

section Frob
open scoped Matrix.Norms.Frobenius

theorem exists_log (R : Matrix n n ℂ) (hR : Rᴴ * R = 1)
    (h : (Fintype.card n + 1 : ℝ) * ‖R - 1‖ ^ 2 < 4) :
    ∃ X : Matrix n n ℂ, Xᴴ = -X ∧ exp X = R ∧ ‖X‖ ≤ Real.pi / 2 * ‖R - 1‖ ∧
      (R.det = 1 → X.trace = 0) := by
  have hN : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have h4 : fsq (R - 1) < 4 := by
    rw [← norm_sq_eq_fsq]; nlinarith [sq_nonneg ‖R - 1‖]
  obtain ⟨X, hX, hexp, hθ⟩ := exists_skew_log R hR h4
  obtain ⟨w, θ, hw, hXd, he⟩ := skew_spectral X hX
  have hπ := hθ w θ hw hXd
  have hw2 : w * wᴴ = 1 := mul_eq_one_comm.1 hw
  have e : R - 1 = w * diagonal (fun i => Complex.exp (Complex.I * θ i) - 1) * wᴴ := by
    have : diagonal (fun i => Complex.exp (Complex.I * θ i) - 1)
        = diagonal (fun i => Complex.exp (Complex.I * θ i)) - 1 := by
      rw [← diagonal_one, diagonal_sub]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hw2, ← he, hexp]
  have jordan : ∀ i, |θ i| ≤ Real.pi / 2 * ‖Complex.exp (Complex.I * θ i) - 1‖ := by
    intro i
    have a := Real.mul_abs_le_abs_sin (x := θ i / 2)
      (by rw [abs_div, abs_two]; linarith [hπ i])
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
    rw [abs_div, abs_two] at a
    have hp := Real.pi_pos
    have b := mul_le_mul_of_nonneg_left a hp.le
    have c : Real.pi * (2 / Real.pi * (|θ i| / 2)) = |θ i| := by field_simp
    rw [c] at b
    linarith
  have hsq : ‖X‖ ^ 2 ≤ (Real.pi / 2 * ‖R - 1‖) ^ 2 := by
    rw [mul_pow, norm_skew_sq X w θ hw hXd, e, norm_conj _ _ hw, norm_diag, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := pow_le_pow_left₀ (abs_nonneg _) (jordan i) 2
    rwa [sq_abs, mul_pow] at this
  have hbound : ‖X‖ ≤ Real.pi / 2 * ‖R - 1‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  refine ⟨X, hX, hexp, hbound, fun hdet => ?_⟩
  have tr : X.trace = Complex.I * ((∑ i, θ i : ℝ) : ℂ) := by
    conv_lhs => rw [hXd]
    rw [trace_mul_cycle, hw, Matrix.one_mul, trace_diagonal, Complex.ofReal_sum, Finset.mul_sum]
  have h1 : Complex.exp X.trace = 1 := by rw [← det_exp_skew X hX, hexp, hdet]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
  have hsum : (∑ i, θ i) = (k : ℝ) * (2 * Real.pi) := by
    rw [tr] at hk
    have := congrArg Complex.im hk
    simpa using this
  have hsmall : |∑ i, θ i| < 2 * Real.pi := by
    have cs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := θ)
    rw [← norm_skew_sq X w θ hw hXd, Finset.card_univ] at cs
    have h2 := pow_le_pow_left₀ (norm_nonneg X) hbound 2
    have h3 : (Fintype.card n : ℝ) * ‖R - 1‖ ^ 2 < 4 := by nlinarith [sq_nonneg ‖R - 1‖]
    have h4' : (∑ i, θ i) ^ 2 < (2 * Real.pi) ^ 2 := by
      have a := mul_le_mul_of_nonneg_left h2 hN
      have b := mul_lt_mul_of_pos_left h3 (pow_pos (div_pos Real.pi_pos two_pos) 2)
      nlinarith [Real.pi_pos]
    exact abs_lt_of_sq_lt_sq h4' (by positivity)
  have k0 : k = 0 := by
    rw [hsum, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at hsmall
    have : |(k : ℝ)| < 1 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_lt.1 hc) (by positivity : (0:ℝ) ≤ 2 * Real.pi)
      linarith
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hk, k0]; simp

end Frob

end YM.Curv

#print axioms YM.Curv.exists_log
