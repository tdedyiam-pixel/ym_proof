import Mathlib
import YmProof.N2.YM_Curvature

/-!
Geometry of `SU(N)` needed for the coupled random step:
spectral form of `exp X` for skew-Hermitian `X`, `det (exp X) = exp (tr X)`,
remainder bounds, and a logarithm near the identity.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

namespace YM.Curv

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem fsq_nonneg (A : Matrix n n ℂ) : 0 ≤ fsq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem norm_sq_eq_fsq (A : Matrix n n ℂ) : ‖A‖ ^ 2 = fsq A := by
  have h : ‖A‖ = Real.sqrt (fsq A) := by
    rw [frobenius_norm_def, Real.sqrt_eq_rpow]
    congr 1
    unfold fsq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.normSq_eq_norm_sq]
    norm_num
  rw [h, Real.sq_sqrt (fsq_nonneg A)]

theorem norm_conj (g A : Matrix n n ℂ) (hg : gᴴ * g = 1) : ‖g * A * gᴴ‖ = ‖A‖ := by
  have h : ‖g * A * gᴴ‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [norm_sq_eq_fsq, norm_sq_eq_fsq, fsq_conj g A hg]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem norm_left (g A : Matrix n n ℂ) (hg : gᴴ * g = 1) : ‖g * A‖ = ‖A‖ := by
  have h : ‖g * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [norm_sq_eq_fsq, norm_sq_eq_fsq]
    have : (fsq (g * A) : ℂ) = (fsq A : ℂ) := by
      rw [fsq_trace, fsq_trace, conjTranspose_mul]
      have e : g * A * (Aᴴ * gᴴ) = g * (A * Aᴴ) * gᴴ := by simp only [Matrix.mul_assoc]
      rw [e, trace_mul_cycle, hg, Matrix.one_mul]
    exact_mod_cast this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem norm_right (g A : Matrix n n ℂ) (hg : gᴴ * g = 1) : ‖A * g‖ = ‖A‖ := by
  have hg' : g * gᴴ = 1 := mul_eq_one_comm.1 hg
  have h : ‖A * g‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [norm_sq_eq_fsq, norm_sq_eq_fsq]
    have : (fsq (A * g) : ℂ) = (fsq A : ℂ) := by
      rw [fsq_trace, fsq_trace, conjTranspose_mul]
      have e : A * g * (gᴴ * Aᴴ) = A * (g * gᴴ) * Aᴴ := by simp only [Matrix.mul_assoc]
      rw [e, hg', Matrix.mul_one]
    exact_mod_cast this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem norm_diag (d : n → ℂ) : ‖diagonal d‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 := by
  rw [norm_sq_eq_fsq]
  unfold fsq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [diagonal_apply_eq, Complex.normSq_eq_norm_sq]
  · intro j _ hj
    rw [diagonal_apply_ne _ hj.symm, map_zero]
  · simp

/-- Spectral form of a skew-Hermitian matrix and its exponential. -/
theorem skew_spectral (X : Matrix n n ℂ) (hX : Xᴴ = -X) :
    ∃ (u : Matrix n n ℂ) (θ : n → ℝ), uᴴ * u = 1 ∧
      X = u * diagonal (fun i => Complex.I * θ i) * uᴴ ∧
      exp X = u * diagonal (fun i => Complex.exp (Complex.I * θ i)) * uᴴ := by
  have hH : ((-Complex.I) • X).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_smul, hX, star_neg, Complex.star_def, Complex.conj_I, neg_neg, smul_neg,
      neg_smul]
  set u : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hu
  set θ : n → ℝ := hH.eigenvalues with hθ
  have u1 : uᴴ * u = 1 := mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
  have u2 : u * uᴴ = 1 := mem_unitaryGroup_iff.1 hH.eigenvectorUnitary.2
  have spec : (-Complex.I) • X = u * diagonal (fun i => (θ i : ℂ)) * uᴴ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hXd : X = u * diagonal (fun i => Complex.I * θ i) * uᴴ := by
    have e : diagonal (fun i => Complex.I * (θ i : ℂ))
        = Complex.I • diagonal (fun i => (θ i : ℂ)) := by
      rw [← diagonal_smul]; rfl
    rw [e, Matrix.mul_smul, Matrix.smul_mul, ← spec, smul_smul]
    simp
  refine ⟨u, θ, u1, hXd, ?_⟩
  let w : (Matrix n n ℂ)ˣ := ⟨u, uᴴ, u2, u1⟩
  have h := Matrix.exp_units_conj w (diagonal (fun i => Complex.I * (θ i : ℂ)))
  change exp (u * diagonal (fun i => Complex.I * (θ i : ℂ)) * uᴴ)
    = u * exp (diagonal (fun i => Complex.I * (θ i : ℂ))) * uᴴ at h
  rw [← hXd, exp_diagonal] at h
  rw [h]
  congr 2
  congr 1
  funext i
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

theorem exp_skew_unitary (X : Matrix n n ℂ) (hX : Xᴴ = -X) : (exp X)ᴴ * exp X = 1 := by
  have h : (exp X)ᴴ = exp (-X) := by rw [← exp_conjTranspose, hX]
  rw [h, ← exp_add_of_commute _ _ (Commute.neg_left (Commute.refl X)), neg_add_cancel, exp_zero]

theorem det_exp_skew (X : Matrix n n ℂ) (hX : Xᴴ = -X) : (exp X).det = Complex.exp X.trace := by
  obtain ⟨u, θ, u1, hXd, he⟩ := skew_spectral X hX
  have du : u.det * uᴴ.det = 1 := by
    rw [← det_mul, mul_eq_one_comm.1 u1, det_one]
  have tr : X.trace = ∑ i, Complex.I * θ i := by
    conv_lhs => rw [hXd]
    rw [trace_mul_cycle, u1, Matrix.one_mul, trace_diagonal]
  rw [he, det_mul, det_mul, det_diagonal, mul_right_comm, du, one_mul, tr, Complex.exp_sum]

theorem norm_skew_sq (X u : Matrix n n ℂ) (θ : n → ℝ) (u1 : uᴴ * u = 1)
    (hXd : X = u * diagonal (fun i => Complex.I * θ i) * uᴴ) : ‖X‖ ^ 2 = ∑ i, θ i ^ 2 := by
  conv_lhs => rw [hXd]
  rw [norm_conj _ _ u1, norm_diag]
  exact Finset.sum_congr rfl fun i _ => by simp

theorem exp_sub_one_le (X : Matrix n n ℂ) (hX : Xᴴ = -X) : ‖exp X - 1‖ ≤ ‖X‖ := by
  obtain ⟨u, θ, u1, hXd, he⟩ := skew_spectral X hX
  have u2 : u * uᴴ = 1 := mul_eq_one_comm.1 u1
  have e : exp X - 1 = u * diagonal (fun i => Complex.exp (Complex.I * θ i) - 1) * uᴴ := by
    have : diagonal (fun i => Complex.exp (Complex.I * θ i) - 1)
        = diagonal (fun i => Complex.exp (Complex.I * θ i)) - 1 := by
      rw [← diagonal_one, diagonal_sub]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, u2, ← he]
  have h : ‖exp X - 1‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [norm_skew_sq X u θ u1 hXd, e, norm_conj _ _ u1, norm_diag]
    refine Finset.sum_le_sum fun i _ => ?_
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ i)
    have := pow_le_pow_left₀ (norm_nonneg _) this 2
    simpa [Real.norm_eq_abs, sq_abs] using this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem exp_sub_one_sub_le (X : Matrix n n ℂ) (hX : Xᴴ = -X) :
    ‖exp X - 1 - X‖ ≤ 2 * ‖X‖ ^ 2 := by
  obtain ⟨u, θ, u1, hXd, he⟩ := skew_spectral X hX
  have u2 : u * uᴴ = 1 := mul_eq_one_comm.1 u1
  have e : exp X - 1 - X
      = u * diagonal (fun i => Complex.exp (Complex.I * θ i) - 1 - Complex.I * θ i) * uᴴ := by
    have : diagonal (fun i => Complex.exp (Complex.I * θ i) - 1 - Complex.I * θ i)
        = diagonal (fun i => Complex.exp (Complex.I * θ i)) - 1
          - diagonal (fun i => Complex.I * θ i) := by
      rw [← diagonal_one, diagonal_sub, diagonal_sub]
    rw [this, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, u2,
      ← he, ← hXd]
  have one : ∀ t : ℝ, ‖Complex.exp (Complex.I * t) - 1 - Complex.I * t‖ ≤ 2 * t ^ 2 := by
    intro t
    have nt : ‖Complex.I * (t : ℂ)‖ = |t| := by simp
    by_cases h : |t| ≤ 1
    · have := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * t) (by rwa [nt])
      rw [nt, sq_abs] at this
      nlinarith [sq_nonneg t]
    · have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
      rw [Real.norm_eq_abs] at h1
      have h2 := norm_sub_le (Complex.exp (Complex.I * t) - 1) (Complex.I * t)
      rw [nt] at h2
      have : |t| ≤ t ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg t]
      linarith
  have h : ‖exp X - 1 - X‖ ^ 2 ≤ (2 * ‖X‖ ^ 2) ^ 2 := by
    rw [norm_skew_sq X u θ u1 hXd, e, norm_conj _ _ u1, norm_diag]
    have a : ∑ i, ‖Complex.exp (Complex.I * θ i) - 1 - Complex.I * θ i‖ ^ 2
        ≤ ∑ i, (2 * θ i ^ 2) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (one _) 2
    refine a.trans ?_
    have b := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => θ i ^ 2)
      (fun i _ => sq_nonneg _)
    have c : ∑ i, (2 * θ i ^ 2) ^ 2 = 4 * ∑ i, (θ i ^ 2) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [c]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

end YM.Curv

#print axioms YM.Curv.det_exp_skew
#print axioms YM.Curv.exp_sub_one_sub_le
