import Mathlib
import YmProof.N2.YM_Group
import YmProof.N2.YM_Tilt

/-!
The random step on `SU(N)` with tilt `exp (Re tr (H U) / 2)` contracts Lipschitz
seminorms at rate `(N/2 - h) σ²/2`.
-/

open Matrix NormedSpace MeasureTheory
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

namespace YM.Step
open YM.Curv YM.Noise

variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev E (n : Type*) [Fintype n] := EuclideanSpace ℝ (n × n × Bool)

/-! ### The noise -/

theorem fsq_M (y : E n) : fsq (M y) = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  unfold fsq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [M, of_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im]
  ring

theorem norm_M (y : E n) : ‖M y‖ = ‖y‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by rw [norm_sq_eq_fsq, fsq_M])

theorem skew_half (A : Matrix n n ℂ) :
    ((2⁻¹ : ℂ) • (A - Aᴴ))ᴴ = -((2⁻¹ : ℂ) • (A - Aᴴ)) := by
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  have : star (2⁻¹ : ℂ) = 2⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofNat]
  rw [this, ← smul_neg, neg_sub]

theorem proj_isSu [Nonempty n] (A : Matrix n n ℂ) : IsSu (proj A) := by
  set S := (2⁻¹ : ℂ) • (A - Aᴴ) with hS
  have hsk : Sᴴ = -S := skew_half A
  have tr : star (trace S) = -trace S := by rw [← trace_conjTranspose, hsk, trace_neg]
  have hN : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  constructor
  · change (S - (trace S / (Fintype.card n : ℂ)) • (1 : Matrix n n ℂ))ᴴ
      = -(S - (trace S / (Fintype.card n : ℂ)) • (1 : Matrix n n ℂ))
    have e2 : ((trace S / (Fintype.card n : ℂ)) • (1 : Matrix n n ℂ))ᴴ
        = -((trace S / (Fintype.card n : ℂ)) • (1 : Matrix n n ℂ)) := by
      rw [conjTranspose_smul, conjTranspose_one, star_div₀, star_natCast, tr, neg_div, neg_smul]
    rw [conjTranspose_sub, hsk, e2]
    abel
  · change trace (S - (trace S / (Fintype.card n : ℂ)) • (1 : Matrix n n ℂ)) = 0
    have e1 : trace ((trace S / (Fintype.card n : ℂ)) • (1 : Matrix n n ℂ)) = trace S := by
      rw [trace_smul, trace_one, smul_eq_mul, div_mul_cancel₀ _ hN]
    rw [trace_sub, e1, sub_self]

theorem norm_proj_le [Nonempty n] (A : Matrix n n ℂ) : ‖proj A‖ ≤ ‖A‖ := by
  set S := (2⁻¹ : ℂ) • (A - Aᴴ) with hS
  have h1 : ‖S‖ ≤ ‖A‖ := by
    rw [hS, norm_smul]
    have := norm_sub_le A Aᴴ
    rw [frobenius_norm_conjTranspose] at this
    have e : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by norm_num
    rw [e]; linarith
  refine le_trans ?_ h1
  set c := trace S / (Fintype.card n : ℂ) with hc
  have hN : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have P : proj A = S - c • 1 := rfl
  have tr0 : trace (proj A) = 0 := (proj_isSu A).2
  have orth : fsq S = fsq (proj A) + fsq (c • (1 : Matrix n n ℂ)) := by
    have : (fsq S : ℂ) = (fsq (proj A) : ℂ) + (fsq (c • (1 : Matrix n n ℂ)) : ℂ) := by
      have eS : S = proj A + c • 1 := by rw [P]; abel
      rw [fsq_trace, fsq_trace, fsq_trace]
      conv_lhs => rw [eS]
      have cr1 : trace (proj A * (c • (1 : Matrix n n ℂ))ᴴ) = 0 := by
        rw [conjTranspose_smul, conjTranspose_one, Matrix.mul_smul, Matrix.mul_one, trace_smul,
          tr0, smul_zero]
      have cr2 : trace ((c • (1 : Matrix n n ℂ)) * (proj A)ᴴ) = 0 := by
        rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_conjTranspose, tr0, star_zero,
          smul_zero]
      rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [trace_add, cr1, cr2, add_zero, zero_add]
    exact_mod_cast this
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_eq_fsq, norm_sq_eq_fsq, orth]
  linarith [fsq_nonneg (c • (1 : Matrix n n ℂ))]

theorem eta_isSu [Nonempty n] (y : E n) : IsSu (eta y) := proj_isSu _

theorem norm_eta_le [Nonempty n] (y : E n) : ‖eta y‖ ≤ ‖y‖ :=
  (norm_proj_le _).trans (norm_M y).le

theorem eta_add (x y : E n) : eta (x + y) = eta x + eta y := by
  unfold eta; rw [M_add, proj_add]

theorem eta_smul (c : ℝ) (y : E n) : eta (c • y) = c • eta y := by
  unfold eta
  rw [M_smul, proj_smul, Complex.coe_smul]

theorem eta_zero : eta (0 : E n) = 0 := by
  have := eta_smul (n := n) 0 0
  simpa using this

noncomputable def etaL : E n →ₗ[ℝ] Matrix n n ℂ where
  toFun := eta
  map_add' := eta_add
  map_smul' := eta_smul

theorem cont_eta : Continuous (eta : E n → Matrix n n ℂ) :=
  (etaL (n := n)).continuous_of_finiteDimensional

/-- Coordinates of a matrix. -/
noncomputable def coords (B : Matrix n n ℂ) : E n :=
  WithLp.toLp 2 fun p => cond p.2.2 (B p.1 p.2.1).im (B p.1 p.2.1).re

theorem M_coords (B : Matrix n n ℂ) : M (coords B) = B := by
  ext i j
  simp only [M, coords, of_apply, cond_true, cond_false]
  rw [mul_comm]
  exact Complex.re_add_im _

theorem coords_M (y : E n) : coords (M y) = y := by
  ext ⟨i, j, b⟩
  cases b <;> simp [M, coords]

/-- Conjugation by a unitary, in noise coordinates. -/
noncomputable def rot (g : Matrix n n ℂ) (hg : gᴴ * g = 1) : E n ≃ₗᵢ[ℝ] E n where
  toFun y := coords (g * M y * gᴴ)
  invFun y := coords (gᴴ * M y * g)
  left_inv y := by
    have hg' : g * gᴴ = 1 := mul_eq_one_comm.1 hg
    have : gᴴ * (g * M y * gᴴ) * g = M y := by
      simp only [Matrix.mul_assoc]
      rw [hg, Matrix.mul_one, ← Matrix.mul_assoc, hg, Matrix.one_mul]
    change coords (gᴴ * M (coords (g * M y * gᴴ)) * g) = y
    rw [M_coords, this, coords_M]
  right_inv y := by
    have hg' : g * gᴴ = 1 := mul_eq_one_comm.1 hg
    have : g * (gᴴ * M y * g) * gᴴ = M y := by
      simp only [Matrix.mul_assoc]
      rw [hg', Matrix.mul_one, ← Matrix.mul_assoc, hg', Matrix.one_mul]
    change coords (g * M (coords (gᴴ * M y * g)) * gᴴ) = y
    rw [M_coords, this, coords_M]
  map_add' x y := by
    have e : ∀ z : E n, M (coords (g * M z * gᴴ)) = g * M z * gᴴ := fun z => M_coords _
    change coords (g * M (x + y) * gᴴ) = coords (g * M x * gᴴ) + coords (g * M y * gᴴ)
    rw [← coords_M (coords (g * M x * gᴴ) + coords (g * M y * gᴴ)),
      M_add (coords (g * M x * gᴴ)), e, e, M_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c y := by
    change coords (g * M (c • y) * gᴴ) = c • coords (g * M y * gᴴ)
    rw [← coords_M (c • coords (g * M y * gᴴ)), M_smul, M_smul, M_coords, Matrix.mul_smul,
      Matrix.smul_mul]
  norm_map' y := by
    change ‖coords (g * M y * gᴴ)‖ = ‖y‖
    rw [← norm_M (coords _), M_coords, norm_conj g _ hg, norm_M]

theorem eta_rot (g : Matrix n n ℂ) (hg : gᴴ * g = 1) (y : E n) :
    eta (rot g hg y) = g * eta y * gᴴ := by
  have hg' : g * gᴴ = 1 := mul_eq_one_comm.1 hg
  have hM : M (rot g hg y) = g * M y * gᴴ := M_coords _
  have S : (2⁻¹ : ℂ) • (g * M y * gᴴ - (g * M y * gᴴ)ᴴ)
      = g * ((2⁻¹ : ℂ) • (M y - (M y)ᴴ)) * gᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  unfold eta proj
  rw [hM, S]
  have tr : ∀ B : Matrix n n ℂ, trace (g * B * gᴴ) = trace B := fun B => by
    rw [trace_mul_cycle, hg, Matrix.one_mul]
  have one : ∀ c : ℂ, g * (c • (1 : Matrix n n ℂ)) * gᴴ = c • 1 := fun c => by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hg']
  rw [tr, Matrix.mul_sub, Matrix.sub_mul, one]

/-! ### The tilted step -/

/-- `Re tr (H D) / 2`. -/
noncomputable def pot (H D : Matrix n n ℂ) : ℝ := (trace (H * D)).re / 2

theorem abs_re_trace_le (A B : Matrix n n ℂ) : |(trace (A * B)).re| ≤ ‖A‖ * ‖B‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  have e : trace (A * B) = ∑ p : n × n, A p.1 p.2 * B p.2 p.1 := by
    rw [Fintype.sum_prod_type]
    simp only [trace, diag, Matrix.mul_apply]
  rw [e]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : n × n => ‖A p.1 p.2‖) (fun p : n × n => ‖B p.2 p.1‖)
  have a : ∑ p : n × n, ‖A p.1 p.2‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [norm_sq_eq_fsq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (Complex.normSq_eq_norm_sq _).symm
  have b : ∑ p : n × n, ‖B p.2 p.1‖ ^ 2 = ‖B‖ ^ 2 := by
    rw [norm_sq_eq_fsq, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (Complex.normSq_eq_norm_sq _).symm
  rw [a, b, ← mul_pow] at cs
  have s := (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun p _ => by positivity)
    (mul_nonneg (norm_nonneg A) (norm_nonneg B)) two_ne_zero).1 cs
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) s)
  exact Finset.sum_congr rfl fun p _ => norm_mul _ _

noncomputable def pt (σ : ℝ) (U : Matrix n n ℂ) (y : E n) : Matrix n n ℂ := exp (σ • eta y) * U

noncomputable def psi (σ : ℝ) (H U : Matrix n n ℂ) (y : E n) : ℝ := pot H (pt σ U y - U)

/-- The random step. -/
noncomputable def P (σ : ℝ) (H : Matrix n n ℂ) (g : Matrix n n ℂ → ℝ) (U : Matrix n n ℂ) : ℝ :=
  YM.Tilt.T (psi σ H U) (fun y => g (pt σ U y))

theorem cont_pt (σ : ℝ) (U : Matrix n n ℂ) : Continuous (pt σ U : E n → Matrix n n ℂ) := by
  have h : Continuous (exp : Matrix n n ℂ → Matrix n n ℂ) := exp_continuous
  exact (h.comp (cont_eta.const_smul σ)).mul continuous_const

theorem cont_pot (H : Matrix n n ℂ) : Continuous (pot H) := by
  unfold pot
  exact (Complex.continuous_re.comp ((continuous_const.matrix_mul continuous_id).matrix_trace)).div_const _

theorem pot_add (H A B : Matrix n n ℂ) : pot H (A + B) = pot H A + pot H B := by
  unfold pot; rw [Matrix.mul_add, trace_add, Complex.add_re, add_div]

theorem abs_pot_le (H D : Matrix n n ℂ) : |pot H D| ≤ ‖H‖ * ‖D‖ / 2 := by
  unfold pot
  rw [abs_div, abs_two]
  exact div_le_div_of_nonneg_right (abs_re_trace_le _ _) two_pos.le

theorem norm_pt_sub [Nonempty n] (σ : ℝ) (hσ : 0 ≤ σ) (U : Matrix n n ℂ) (hU : IsSU U) (y : E n) :
    ‖pt σ U y - U‖ ≤ σ * ‖y‖ := by
  have e : pt σ U y - U = (exp (σ • eta y) - 1) * U := by
    rw [Matrix.sub_mul, Matrix.one_mul]; rfl
  rw [e, norm_unitary_right hU]
  refine (exp_sub_one_le _ (isSu_smul (eta_isSu y) σ).1).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hσ]
  exact mul_le_mul_of_nonneg_left (norm_eta_le y) hσ

theorem isSU_pt [Nonempty n] (σ : ℝ) (U : Matrix n n ℂ) (hU : IsSU U) (y : E n) :
    IsSU (pt σ U y) := isSU_mul (isSU_exp (isSu_smul (eta_isSu y) σ)) hU

/-- Change of variables by an isometry leaves tilted averages invariant. -/
theorem T_rot (R : E n ≃ₗᵢ[ℝ] E n) (ψ F : E n → ℝ) :
    YM.Tilt.T ψ F = YM.Tilt.T (fun y => ψ (R y)) (fun y => F (R y)) := by
  have key : ∀ G : E n → ℝ, ∫ y, G (R y) = ∫ y, G y := fun G =>
    R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding G
  have w : ∀ y, YM.Tilt.w (R y) = YM.Tilt.w y := fun y => by
    unfold YM.Tilt.w; rw [R.norm_map]
  unfold YM.Tilt.T
  rw [← key (fun y => F y * Real.exp (ψ y) * YM.Tilt.w y),
    ← key (fun y => Real.exp (ψ y) * YM.Tilt.w y)]
  simp only [w]

theorem T_const (ψ F : E n → ℝ) (c : ℝ) : YM.Tilt.T (fun y => ψ y + c) F = YM.Tilt.T ψ F := by
  unfold YM.Tilt.T
  have a : (fun y => F y * Real.exp (ψ y + c) * YM.Tilt.w y)
      = fun y => Real.exp c * (F y * Real.exp (ψ y) * YM.Tilt.w y) := by
    funext y; rw [Real.exp_add]; ring
  have b : (fun y : E n => Real.exp (ψ y + c) * YM.Tilt.w y)
      = fun y => Real.exp c * (Real.exp (ψ y) * YM.Tilt.w y) := by
    funext y; rw [Real.exp_add]; ring
  rw [a, b, integral_const_mul, integral_const_mul,
    mul_div_mul_left _ _ (Real.exp_pos c).ne']

/-- Adding a small bounded term to the tilt changes the average by its covariance. -/
theorem T_perturb (ψ q G : E n → ℝ) (c σ δ M : ℝ) (hc : 0 ≤ c) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hψm : Measurable ψ) (hψ : ∀ y, |ψ y| ≤ c * σ * ‖y‖) (hqm : Measurable q)
    (hq : ∀ y, |q y| ≤ δ) (hδ : δ ≤ 1 / 8) (hM : 0 ≤ M) (hGm : Measurable G)
    (hG : ∀ y, |G y| ≤ M * Real.exp (1 * ‖y‖)) :
    |YM.Tilt.T (fun y => ψ y + q y) G - YM.Tilt.T ψ G|
      ≤ |YM.Tilt.T ψ (fun y => q y * G y) - YM.Tilt.T ψ q * YM.Tilt.T ψ G| * (1 + 2 * δ)
        + 4 * δ ^ 2 * M * (YM.Tilt.J (E n) (1 + c) / YM.Tilt.J (E n) (-c)) := by
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans (hq 0)
  set K := YM.Tilt.J (E n) (1 + c) / YM.Tilt.J (E n) (-c) with hK
  have K0 : 0 ≤ K := (div_pos (YM.Tilt.J_pos _) (YM.Tilt.J_pos _)).le
  have ti := YM.Tilt.tilt_int (E := E n) hc hσ0 hσ1 hψm hψ
  have hD := YM.Tilt.D_pos (E := E n) hc hσ0 hσ1 hψm hψ
  set r : E n → ℝ := fun y => Real.exp (q y) - 1 - q y with hr
  have rm : Measurable r := (hqm.exp.sub_const 1).sub hqm
  have rb : ∀ y, |r y| ≤ δ ^ 2 := fun y => by
    have h1 : |q y| ≤ 1 := (hq y).trans (by linarith)
    have := Real.abs_exp_sub_one_sub_id_le h1
    refine this.trans ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hq y) 2
  have c1 : ∀ y : E n, |(1:ℝ)| ≤ 1 * Real.exp (0 * ‖y‖) := fun y => by simp
  have cq : ∀ y, |q y| ≤ δ * Real.exp (0 * ‖y‖) := fun y => by simpa using hq y
  have cr : ∀ y, |r y| ≤ δ ^ 2 * Real.exp (0 * ‖y‖) := fun y => by simpa using rb y
  have cqG : ∀ y, |q y * G y| ≤ (δ * M) * Real.exp (1 * ‖y‖) := fun y => by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (hq y) (hG y) (abs_nonneg _) δ0
  have crG : ∀ y, |r y * G y| ≤ (δ ^ 2 * M) * Real.exp (1 * ‖y‖) := fun y => by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (rb y) (hG y) (abs_nonneg _) (sq_nonneg _)
  have iD : Integrable (fun y => Real.exp (ψ y) * YM.Tilt.w y) := by
    simpa using (ti (fun _ => 1) 1 0 zero_le_one measurable_const c1).1
  have iq := (ti q δ 0 δ0 hqm cq).1
  have ir := (ti r _ 0 (sq_nonneg _) rm cr).1
  have iG := (ti G M 1 hM hGm hG).1
  have iqG := (ti _ _ 1 (mul_nonneg δ0 hM) (hqm.mul hGm) cqG).1
  have irG := (ti _ _ 1 (mul_nonneg (sq_nonneg _) hM) (rm.mul hGm) crG).1
  have lin : ∀ (a b d : E n → ℝ), Integrable a → Integrable b → Integrable d →
      ∫ y, (a y + b y + d y) = (∫ y, a y) + (∫ y, b y) + ∫ y, d y := by
    intro a b d ha hb hd
    have h : Integrable (fun y => a y + b y) := ha.add hb
    rw [integral_add h hd, integral_add ha hb]
  have ex : ∀ y, Real.exp (ψ y + q y) = Real.exp (ψ y) * (1 + q y + r y) := fun y => by
    rw [Real.exp_add, hr]; ring
  set D := ∫ y, Real.exp (ψ y) * YM.Tilt.w y with hDd
  have nG : ∫ y, G y * Real.exp (ψ y + q y) * YM.Tilt.w y
      = (∫ y, G y * Real.exp (ψ y) * YM.Tilt.w y)
        + (∫ y, (q y * G y) * Real.exp (ψ y) * YM.Tilt.w y)
        + ∫ y, (r y * G y) * Real.exp (ψ y) * YM.Tilt.w y := by
    rw [← lin (fun y => G y * Real.exp (ψ y) * YM.Tilt.w y)
      (fun y => (q y * G y) * Real.exp (ψ y) * YM.Tilt.w y)
      (fun y => (r y * G y) * Real.exp (ψ y) * YM.Tilt.w y) iG iqG irG]
    congr 1; funext y; rw [ex y]; ring
  have n1 : ∫ y, Real.exp (ψ y + q y) * YM.Tilt.w y
      = D + (∫ y, q y * Real.exp (ψ y) * YM.Tilt.w y)
        + ∫ y, r y * Real.exp (ψ y) * YM.Tilt.w y := by
    rw [hDd, ← lin (fun y => Real.exp (ψ y) * YM.Tilt.w y)
      (fun y => q y * Real.exp (ψ y) * YM.Tilt.w y)
      (fun y => r y * Real.exp (ψ y) * YM.Tilt.w y) iD iq ir]
    congr 1; funext y; rw [ex y]; ring
  have tl := YM.Tilt.T_le (E := E n) hc hσ0 hσ1 hψm hψ
  have tl0 : ∀ (F : E n → ℝ) (m : ℝ), 0 ≤ m → Measurable F → (∀ y, |F y| ≤ m) →
      |YM.Tilt.T ψ F| ≤ m := by
    intro F m hm hF h
    have hb : ∀ y : E n, |F y| ≤ m * Real.exp (0 * ‖y‖) := fun y => by simpa using h y
    have i := (ti F m 0 hm hF hb).1
    unfold YM.Tilt.T
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, ← hDd.symm, ← integral_const_mul]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (iD.const_mul m) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp,
      abs_of_pos (show 0 < YM.Tilt.w y from Real.exp_pos _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h y) (Real.exp_pos _).le)
      (Real.exp_pos _).le
  set a := YM.Tilt.T ψ G with ha
  set b := YM.Tilt.T ψ (fun y => q y * G y) with hb
  set d := YM.Tilt.T ψ (fun y => r y * G y) with hd
  set e := YM.Tilt.T ψ q with he
  set f := YM.Tilt.T ψ r with hf
  have Ga : |a| ≤ M * K := tl G M 1 hM hGm hG
  have dd : |d| ≤ δ ^ 2 * M * K :=
    tl _ _ 1 (mul_nonneg (sq_nonneg _) hM) (rm.mul hGm) crG
  have ee : |e| ≤ δ := tl0 q δ δ0 hqm hq
  have ff : |f| ≤ δ ^ 2 := tl0 r _ (sq_nonneg _) rm rb
  have den : 1 - δ - δ ^ 2 ≤ 1 + e + f := by
    have x := neg_le_of_abs_le ee
    have y := neg_le_of_abs_le ff
    linarith
  have dsq : δ ^ 2 ≤ δ / 8 := by nlinarith
  have den0 : 0 < 1 + e + f := lt_of_lt_of_le (by nlinarith) den
  have val : YM.Tilt.T (fun y => ψ y + q y) G = (a + b + d) / (1 + e + f) := by
    unfold YM.Tilt.T at ha hb hd he hf ⊢
    rw [nG, n1, ha, hb, hd, he, hf, ← hDd]
    field_simp
  have diff : YM.Tilt.T (fun y => ψ y + q y) G - a
      = ((b - e * a) + (d - f * a)) / (1 + e + f) := by
    rw [val]; field_simp; ring
  rw [diff, abs_div, abs_of_pos den0, div_le_iff₀ den0]
  have num : |(b - e * a) + (d - f * a)| ≤ |b - e * a| + 2 * δ ^ 2 * M * K := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h1 := mul_le_mul ff Ga (abs_nonneg _) (sq_nonneg δ)
    have e1 : δ ^ 2 * (M * K) = δ ^ 2 * M * K := by ring
    have e2 : 2 * δ ^ 2 * M * K = δ ^ 2 * M * K + δ ^ 2 * M * K := by ring
    rw [e2]
    exact add_le_add dd (h1.trans e1.le)
  have one : 1 ≤ (1 + 2 * δ) * (1 + e + f) := by
    have : 1 - δ - δ / 8 ≤ 1 + e + f := by linarith
    have := mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ 1 + 2 * δ)
    nlinarith
  have two : 1 ≤ 2 * (1 + e + f) := by linarith
  refine num.trans ?_
  have x := mul_le_mul_of_nonneg_left one (abs_nonneg (b - e * a))
  have y := mul_le_mul_of_nonneg_left two (show 0 ≤ 2 * δ ^ 2 * M * K by positivity)
  nlinarith

end YM.Step

#print axioms YM.Step.T_perturb
