import Mathlib
import YmProof.N2.YM_Geometry
import YmProof.N2.YM_Curvature

/-!
Second moment of the Gaussian noise on `su(N)`:
`E ‖[η, A]‖² = 2 N ‖A‖²` for traceless `A`.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius NNReal

namespace YM.Noise

/-! ### One dimensional moments of `exp (-t²/2)` -/

noncomputable def g (t : ℝ) : ℝ := Real.exp (-(t ^ 2) / 2)

theorem gaussianPDF_std (t : ℝ) :
    gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * g t := by
  simp [gaussianPDFReal, g]

theorem integral_std (f : ℝ → ℝ) :
    ∫ t, f t ∂(gaussianReal 0 1) = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t, g t * f t := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  congr 1
  funext t
  rw [gaussianPDF_std, smul_eq_mul, mul_assoc]

theorem sqrt2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)

theorem m0 : ∫ t, g t = Real.sqrt (2 * Real.pi) := by
  have h := integral_std (fun _ => 1)
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  have := sqrt2pi_pos.ne'
  field_simp at h
  exact h.symm

theorem m1 : ∫ t, g t * t = 0 := by
  have h := integral_std (fun t => t)
  rw [integral_id_gaussianReal] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (inv_ne_zero sqrt2pi_pos.ne')

theorem m2 : ∫ t, g t * t ^ 2 = Real.sqrt (2 * Real.pi) := by
  have h := integral_std (fun t => t ^ 2)
  have v : ∫ t, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have a := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at a
    simpa using a
  rw [v] at h
  have := sqrt2pi_pos.ne'
  field_simp at h
  exact h.symm

/-! ### Moments on Euclidean space -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def w (x : EuclideanSpace ℝ ι) : ℝ := Real.exp (-(‖x‖ ^ 2) / 2)

noncomputable def Z (ι : Type*) [Fintype ι] : ℝ := ∫ x : EuclideanSpace ℝ ι, Real.exp (-(‖x‖ ^ 2) / 2)

theorem w_prod (x : EuclideanSpace ℝ ι) : w x = ∏ i, g (x i) := by
  unfold w g
  rw [← Real.exp_sum, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_div, Finset.sum_neg_distrib]

theorem integral_prod_coord (f : ι → ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ ι, ∏ i, f i (x i) = ∏ i, ∫ t, f i t := by
  rw [← integral_fintype_prod_volume_eq_prod]
  exact (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding
    (fun x : EuclideanSpace ℝ ι => ∏ i, f i (x i)) |>.symm

theorem Z_eq : Z ι = Real.sqrt (2 * Real.pi) ^ Fintype.card ι := by
  have : Z ι = ∫ x : EuclideanSpace ℝ ι, ∏ i, g (x i) := by
    unfold Z; congr 1; funext x; exact w_prod x
  rw [this, integral_prod_coord (fun _ => g), m0, Finset.prod_const, Finset.card_univ]

theorem Z_pos : 0 < Z ι := by rw [Z_eq]; exact pow_pos sqrt2pi_pos _

theorem second_moment (a b : ι) :
    ∫ x : EuclideanSpace ℝ ι, x a * x b * w x = if a = b then Z ι else 0 := by
  let f : ι → ℝ → ℝ := fun i t =>
    g t * ((if i = a then t else 1) * (if i = b then t else 1))
  have e : (fun x : EuclideanSpace ℝ ι => x a * x b * w x) = fun x => ∏ i, f i (x i) := by
    funext x
    rw [w_prod]
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    ring
  rw [e, integral_prod_coord]
  split_ifs with h
  · subst h
    rw [Z_eq, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = a
    · simp only [f, hi, if_true, ← sq]; exact m2
    · simp only [f, hi, if_false, mul_one]; exact m0
  · refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp only [f, if_true, if_neg h, mul_one]
    exact m1

theorem integrable_poly_w (a b : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι => x a * x b * w x) := by
  have base : Integrable (fun x : EuclideanSpace ℝ ι => Real.exp (-(1/4 : ℝ) * ‖x‖ ^ 2)) := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ ι) (b := (1/4 : ℂ)) (by norm_num) 0 0
    refine h.norm.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [zero_mul, add_zero, Complex.norm_exp]
    congr 1
    simp [← Complex.ofReal_pow]
  refine Integrable.mono' (base.const_mul 4) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · unfold w; fun_prop
  · have ha : |x a| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x a
    have hb : |x b| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x b
    have h1 : |x a * x b| ≤ ‖x‖ ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
    have h2 : ‖x‖ ^ 2 ≤ 4 * Real.exp (‖x‖ ^ 2 / 4) := by
      have := Real.add_one_le_exp (‖x‖ ^ 2 / 4)
      linarith
    have e : Real.exp (‖x‖ ^ 2 / 4) * w x = Real.exp (-(1/4 : ℝ) * ‖x‖ ^ 2) := by
      unfold w; rw [← Real.exp_add]; congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < w x from Real.exp_pos _), ← e,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le

/-- `E ‖L x‖² = Σ_a ‖L e_a‖²` for a linear map `L` and standard Gaussian `x`. -/
theorem quad_moment {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] F) :
    ∫ x, ‖L x‖ ^ 2 * w x = Z ι * ∑ a, ‖L (EuclideanSpace.single a 1)‖ ^ 2 := by
  set v : ι → F := fun a => L (EuclideanSpace.single a 1) with hv
  have dec : ∀ x : EuclideanSpace ℝ ι, L x = ∑ a, x a • v a := by
    intro x
    conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr x]
    simp [map_sum, map_smul, hv]
  have e : (fun x => ‖L x‖ ^ 2 * w x)
      = fun x => ∑ a, ∑ b, inner ℝ (v a) (v b) * (x a * x b * w x) := by
    funext x
    rw [← real_inner_self_eq_norm_sq, dec, sum_inner, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [e, integral_finsetSum _ (fun a _ => integrable_finsetSum _
    (fun b _ => (integrable_poly_w a b).const_mul _)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => (integrable_poly_w a b).const_mul _)]
  simp only [integral_const_mul, second_moment, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [real_inner_self_eq_norm_sq, mul_comm]

end YM.Noise

#print axioms YM.Noise.quad_moment

namespace YM.Noise
open YM.Curv

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Coordinates of the noise: real and imaginary parts of each entry. -/
noncomputable def M (x : EuclideanSpace ℝ (n × n × Bool)) : Matrix n n ℂ :=
  of fun i j => (x (i, j, false) : ℂ) + Complex.I * (x (i, j, true) : ℂ)

/-- Projection onto traceless skew-Hermitian matrices. -/
noncomputable def proj (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (2⁻¹ : ℂ) • (A - Aᴴ) - (trace ((2⁻¹ : ℂ) • (A - Aᴴ)) / Fintype.card n) • 1

noncomputable def eta (x : EuclideanSpace ℝ (n × n × Bool)) : Matrix n n ℂ := proj (M x)

theorem M_add (x y : EuclideanSpace ℝ (n × n × Bool)) : M (x + y) = M x + M y := by
  ext i j; simp [M]; ring

theorem M_smul (c : ℝ) (x : EuclideanSpace ℝ (n × n × Bool)) : M (c • x) = (c : ℂ) • M x := by
  ext i j; simp [M]; ring

theorem proj_add (A B : Matrix n n ℂ) : proj (A + B) = proj A + proj B := by
  have e : (2⁻¹ : ℂ) • (A + B - (A + B)ᴴ) = (2⁻¹ : ℂ) • (A - Aᴴ) + (2⁻¹ : ℂ) • (B - Bᴴ) := by
    rw [conjTranspose_add]; module
  unfold proj
  rw [e, trace_add, add_div, add_smul]
  abel

theorem proj_smul (c : ℝ) (A : Matrix n n ℂ) : proj ((c : ℂ) • A) = (c : ℂ) • proj A := by
  have e : (2⁻¹ : ℂ) • ((c:ℂ) • A - ((c:ℂ) • A)ᴴ) = (c:ℂ) • ((2⁻¹ : ℂ) • (A - Aᴴ)) := by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]; module
  unfold proj
  rw [e, trace_smul, smul_eq_mul, mul_div_assoc, mul_smul, ← smul_sub]

/-- `x ↦ [η x, A]` as a real linear map. -/
noncomputable def adL (A : Matrix n n ℂ) :
    EuclideanSpace ℝ (n × n × Bool) →ₗ[ℝ] EuclideanSpace ℂ (n × n) where
  toFun x := WithLp.toLp 2 fun p => (eta x * A - A * eta x) p.1 p.2
  map_add' x y := by
    ext p
    simp only [eta, M_add, proj_add, Matrix.add_mul, Matrix.mul_add]
    simp [add_sub_add_comm]
  map_smul' c x := by
    ext p
    simp only [eta, M_smul, proj_smul, Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply]
    simp [mul_sub]

theorem adL_sq (A : Matrix n n ℂ) (x : EuclideanSpace ℝ (n × n × Bool)) :
    ‖adL A x‖ ^ 2 = fsq (eta x * A - A * eta x) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  unfold fsq
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (Complex.normSq_eq_norm_sq _).symm

theorem M_single_false (p q : n) :
    M (EuclideanSpace.single (p, q, false) 1) = Matrix.single p q (1 : ℂ) := by
  ext i j
  by_cases h : i = p ∧ j = q
  · obtain ⟨rfl, rfl⟩ := h; simp [M]
  · have h' : ¬(p = i ∧ q = j) := fun a => h ⟨a.1.symm, a.2.symm⟩
    simp [M, h, h']

theorem M_single_true (p q : n) :
    M (EuclideanSpace.single (p, q, true) 1) = Complex.I • Matrix.single p q (1 : ℂ) := by
  ext i j
  by_cases h : i = p ∧ j = q
  · obtain ⟨rfl, rfl⟩ := h; simp [M]
  · have h' : ¬(p = i ∧ q = j) := fun a => h ⟨a.1.symm, a.2.symm⟩
    simp [M, h, h']

theorem single_conj (p q : n) :
    (Matrix.single p q (1 : ℂ))ᴴ = Matrix.single q p 1 := by
  rw [conjTranspose_single, star_one]

theorem comm_proj (B A : Matrix n n ℂ) :
    proj B * A - A * proj B
      = (2⁻¹ : ℂ) • ((B * A - A * B) - (Bᴴ * A - A * Bᴴ)) := by
  unfold proj
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  module

theorem fsq_smul (c : ℂ) (A : Matrix n n ℂ) : fsq (c • A) = Complex.normSq c * fsq A := by
  unfold fsq
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]

theorem fsq_par (A B : Matrix n n ℂ) :
    fsq (A - B) + fsq (A + B) = 2 * fsq A + 2 * fsq B := by
  unfold fsq
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.sub_apply, Matrix.add_apply, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im]
  ring

/-- Second moment of the commutator with the Gaussian noise on `su(N)`. -/
theorem noise_commutator (A : Matrix n n ℂ) (hA : trace A = 0) :
    ∫ x : EuclideanSpace ℝ (n × n × Bool), fsq (eta x * A - A * eta x) * w x
      = Z (n × n × Bool) * (2 * Fintype.card n * fsq A) := by
  have h := quad_moment (adL A)
  simp only [adL_sq] at h
  rw [h]
  congr 1
  set D : n → n → Matrix n n ℂ := fun p q => Matrix.single p q 1 * A - A * Matrix.single p q 1
    with hD
  have each : ∀ p q : n,
      fsq (eta (EuclideanSpace.single (p, q, false) 1) * A
          - A * eta (EuclideanSpace.single (p, q, false) 1))
        + fsq (eta (EuclideanSpace.single (p, q, true) 1) * A
          - A * eta (EuclideanSpace.single (p, q, true) 1))
      = (fsq (D p q) + fsq (D q p)) / 2 := by
    intro p q
    have f : eta (EuclideanSpace.single (p, q, false) 1) * A
        - A * eta (EuclideanSpace.single (p, q, false) 1)
        = (2⁻¹ : ℂ) • (D p q - D q p) := by
      simp only [eta, M_single_false, comm_proj, single_conj, hD]
    have t : eta (EuclideanSpace.single (p, q, true) 1) * A
        - A * eta (EuclideanSpace.single (p, q, true) 1)
        = (2⁻¹ * Complex.I : ℂ) • (D p q + D q p) := by
      simp only [eta, M_single_true, comm_proj, conjTranspose_smul, single_conj, hD,
        Complex.star_def, Complex.conj_I, Matrix.smul_mul, Matrix.mul_smul]
      module
    rw [f, t, fsq_smul, fsq_smul]
    have c1 : Complex.normSq (2⁻¹ : ℂ) = 1 / 4 := by norm_num [Complex.normSq_apply]
    have c2 : Complex.normSq (2⁻¹ * Complex.I : ℂ) = 1 / 4 := by
      rw [map_mul, c1, Complex.normSq_I, mul_one]
    rw [c1, c2]
    have := fsq_par (D p q) (D q p)
    linarith
  have cas : ∑ p, ∑ q, fsq (D p q) = 2 * (Fintype.card n : ℝ) * fsq A := by
    rw [casimir A, hA, map_zero, mul_zero, sub_zero]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have : ∀ p q : n,
      ‖adL A (EuclideanSpace.single (p, q, true) 1)‖ ^ 2
        + ‖adL A (EuclideanSpace.single (p, q, false) 1)‖ ^ 2
      = (fsq (D p q) + fsq (D q p)) / 2 := by
    intro p q
    rw [adL_sq, adL_sq, add_comm]
    exact each p q
  have swap : ∑ p, ∑ q, fsq (D q p) = ∑ p, ∑ q, fsq (D p q) := Finset.sum_comm
  have total : ∑ p, ∑ q, (fsq (D p q) + fsq (D q p)) / 2 = ∑ p, ∑ q, fsq (D p q) := by
    simp only [← Finset.sum_div, Finset.sum_add_distrib]
    rw [swap]; ring
  rw [← cas, ← total]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [add_comm]; exact each p q

end YM.Noise

#print axioms YM.Noise.noise_commutator
