import Mathlib
import YmProof.N2.YM_Contract

/-!
Main contraction theorem for the random step on `SU(N)`.
-/

open Matrix NormedSpace MeasureTheory
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

namespace YM.Step
open YM.Curv YM.Noise

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `H` has operator norm at most `h` on both sides. -/
def OpLe (h : ℝ) (H : Matrix n n ℂ) : Prop := ∀ B : Matrix n n ℂ, ‖H * B‖ ≤ h * ‖B‖ ∧ ‖B * H‖ ≤ h * ‖B‖

theorem frob_le_of_opLe (h : ℝ) (H : Matrix n n ℂ) (hH : OpLe h H) :
    ‖H‖ ≤ h * ‖(1 : Matrix n n ℂ)‖ := by
  have := (hH 1).1
  rwa [Matrix.mul_one] at this

/-- The linear functional behind the force term. -/
noncomputable def forceL (H X U : Matrix n n ℂ) : E n →ₗ[ℝ] ℝ where
  toFun y := (trace (H * ((X * eta y + eta y * X) * U))).re / 4
  map_add' x y := by
    rw [eta_add]
    simp only [Matrix.mul_add, Matrix.add_mul, trace_add, Complex.add_re]
    ring
  map_smul' c y := by
    rw [eta_smul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, trace_smul, Complex.smul_re,
      RingHom.id_apply, smul_eq_mul]
    ring

theorem force_bound (h : ℝ) (h0 : 0 ≤ h) (H X U B : Matrix n n ℂ) (hH : OpLe h H)
    (hX : ‖X‖ ≤ 1) (hU : IsSU U) :
    |(trace (H * ((X * B + B * X) * U))).re / 4| ≤ h / 2 * ‖B‖ := by
  have e : trace (H * ((X * B + B * X) * U))
      = trace ((U * H * X) * B) + trace ((X * U * H) * B) := by
    rw [Matrix.add_mul, Matrix.mul_add, trace_add]
    congr 1
    · rw [← Matrix.mul_assoc H, trace_mul_comm (H * (X * B)) U]
      simp only [Matrix.mul_assoc]
    · have : H * (B * X * U) = (H * B) * (X * U) := by simp only [Matrix.mul_assoc]
      rw [this, trace_mul_comm]
      have : X * U * (H * B) = X * U * H * B := by simp only [Matrix.mul_assoc]
      rw [this]
  have n1 : ‖U * H * X‖ ≤ h := by
    rw [Matrix.mul_assoc, norm_unitary_left hU]
    exact ((hH X).1).trans (by simpa using mul_le_mul_of_nonneg_left hX h0)
  have n2 : ‖X * U * H‖ ≤ h := by
    refine ((hH (X * U)).2).trans ?_
    rw [norm_unitary_right hU]
    simpa using mul_le_mul_of_nonneg_left hX h0
  have a := abs_re_trace_le (U * H * X) B
  have b := abs_re_trace_le (X * U * H) B
  have a' := a.trans (mul_le_mul_of_nonneg_right n1 (norm_nonneg B))
  have b' := b.trans (mul_le_mul_of_nonneg_right n2 (norm_nonneg B))
  rw [e, Complex.add_re, abs_div]
  have four : |(4:ℝ)| = 4 := by norm_num
  rw [four, div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- Riesz representative of the force. -/
theorem force_vec [Nonempty n] (h : ℝ) (h0 : 0 ≤ h) (H X U : Matrix n n ℂ) (hH : OpLe h H)
    (hX : ‖X‖ ≤ 1) (hU : IsSU U) :
    ∃ v : E n, ‖v‖ ≤ h / 2 ∧ ∀ y, ⟪v, y⟫ = forceL H X U y := by
  set l : E n →L[ℝ] ℝ := (forceL H X U).toContinuousLinearMap with hl
  set v := (InnerProductSpace.toDual ℝ (E n)).symm l with hv
  have hi : ∀ y, ⟪v, y⟫ = forceL H X U y := fun y => by
    rw [hv, InnerProductSpace.toDual_symm_apply]; rfl
  refine ⟨v, ?_, hi⟩
  have b := force_bound h h0 H X U (eta v) hH hX hU
  have : ‖v‖ ^ 2 ≤ h / 2 * ‖v‖ := by
    rw [← real_inner_self_eq_norm_sq, hi]
    exact (le_abs_self _).trans (b.trans
      (mul_le_mul_of_nonneg_left (norm_eta_le v) (by linarith)))
  rcases eq_or_lt_of_le (norm_nonneg v) with h1 | h1
  · rw [← h1]; linarith
  · rw [sq] at this
    exact le_of_mul_le_mul_right this h1

theorem integrable_w_fsq (A : Matrix n n ℂ) :
    Integrable (fun y : E n => fsq (eta y * A - A * eta y) * YM.Tilt.w y) := by
  have e : ∀ y : E n, fsq (eta y * A - A * eta y) = ‖adL A y‖ ^ 2 := fun y => (adL_sq A y).symm
  simp only [e]
  have c : Continuous (adL A) := (adL A).continuous_of_finiteDimensional
  have cl : ∀ y : E n, ‖adL A y‖ ≤ ‖(adL A).toContinuousLinearMap‖ * ‖y‖ := fun y =>
    (adL A).toContinuousLinearMap.le_opNorm y
  set K := ‖(adL A).toContinuousLinearMap‖
  refine (YM.Tilt.bound_int (fun y => ‖adL A y‖ ^ 2) (K ^ 2) 2 (c.norm.pow 2).measurable
    fun y => ?_).1
  rw [abs_of_nonneg (sq_nonneg _)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (cl y) 2
  have h2 : ‖y‖ ≤ Real.exp ‖y‖ := by have := Real.add_one_le_exp ‖y‖; linarith
  have h3 := pow_le_pow_left₀ (norm_nonneg y) h2 2
  have e2 : Real.exp (2 * ‖y‖) = Real.exp ‖y‖ ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [e2]
  refine h1.trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

theorem gam_commutator (A : Matrix n n ℂ) (hA : trace A = 0) :
    YM.Tilt.gam (E := E n) (fun y => fsq (eta y * A - A * eta y))
      = 2 * Fintype.card n * fsq A := by
  have h := noise_commutator A hA
  have w : ∀ y : E n, YM.Noise.w y = YM.Tilt.w y := fun _ => rfl
  have z : YM.Noise.Z (n × n × Bool) = YM.Tilt.J (E n) 0 := by
    simp [YM.Noise.Z, YM.Tilt.J, YM.Tilt.w]
  simp only [w] at h
  rw [YM.Tilt.gam, h, z, mul_comm, mul_div_assoc, div_self (YM.Tilt.J_pos _).ne', mul_one]

set_option maxHeartbeats 4000000 in
/-- The estimate for a short step `A = t X`. -/
theorem short_step [Nonempty n] (h : ℝ) (h0 : 0 ≤ h) :
    ∃ C t0 : ℝ, 0 ≤ C ∧ 0 < t0 ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∃ C2 : ℝ, 0 ≤ C2 ∧
      ∀ H : Matrix n n ℂ, OpLe h H → ∀ L : ℝ, 0 ≤ L → ∀ g : Matrix n n ℂ → ℝ,
      Measurable g → Lip L g → ∀ U, IsSU U → ∀ X, IsSu X → ‖X‖ = 1 → ∀ t, 0 ≤ t → t < t0 →
      |P σ H g (exp (t • X) * U) - P σ H g U|
        ≤ L * (1 - σ ^ 2 * (Fintype.card n / 2 - h) / 2 + C * σ ^ 3) * t + C2 * L * t ^ 2 := by
  set c : ℝ := h * ‖(1 : Matrix n n ℂ)‖ with hcd
  have c0 : 0 ≤ c := mul_nonneg h0 (norm_nonneg _)
  obtain ⟨Cc, Cc0, cov⟩ := YM.Tilt.cov_bound (E := E n) c 2 (h / 2 * 2) (h / 2) c0
    (by positivity) (by positivity)
  set J := YM.Tilt.J (E n) with hJ
  set Kb : ℝ → ℝ := fun b => J (b + c) / J (-c) with hKb
  have Kpos : ∀ b, 0 ≤ Kb b := fun b => (div_pos (YM.Tilt.J_pos _) (YM.Tilt.J_pos _)).le
  set Qb : ℝ → ℝ := fun b =>
    c * J (b + c + 1) / J (-c) + J b * (c * J (c + 1)) / (J (-c) * J 0) with hQb
  have Qpos : ∀ b, 0 ≤ Qb b := fun b =>
    add_nonneg (div_nonneg (mul_nonneg c0 (YM.Tilt.J_pos _).le) (YM.Tilt.J_pos _).le)
      (div_nonneg (mul_nonneg (YM.Tilt.J_pos _).le (mul_nonneg c0 (YM.Tilt.J_pos _).le))
        (mul_pos (YM.Tilt.J_pos _) (YM.Tilt.J_pos _)).le)
  -- the constant of order σ³
  set C : ℝ := Qb 2 + 8 * Kb 3 + Cc with hC
  set t0 : ℝ := min (min 1 (1 / (8 * (c + 1) * 8))) (1 / (4 * (Fintype.card n + 1))) with ht0
  have t0p : 0 < t0 := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have C0 : 0 ≤ C := by have := Qpos 2; have := Kpos 3; positivity
  refine ⟨C * 4, t0, by positivity, t0p, fun σ σp σ1 => ?_⟩
  have σ0 := σp.le
  -- the constant of order t² (may depend on nothing but N and h)
  set C2 : ℝ := 8 + (6 * c * Kb 1 * (1 + Kb 0) + 8 * c * (h / 2 + Cc) + 64 * c ^ 2 * Kb 1)
    with hC2
  have C20 : 0 ≤ C2 := by have := Kpos 1; have := Kpos 0; positivity
  refine ⟨C2, C20, ?_⟩
  intro H hH L hL g gm hg U hU X hX hX1 t t0' tt
  have t1 : t ≤ 1 := tt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have tc : t * (8 * (c + 1) * 8) ≤ 1 := by
    have : t ≤ 1 / (8 * (c + 1) * 8) :=
      tt.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  have tN : t * (4 * (Fintype.card n + 1)) ≤ 1 := by
    have : t ≤ 1 / (4 * (Fintype.card n + 1)) := tt.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hHF : ‖H‖ ≤ c := frob_le_of_opLe h H hH
  set A := t • X with hA
  have Asu : IsSu A := isSu_smul hX t
  have An : ‖A‖ = t := by rw [hA, norm_smul, Real.norm_of_nonneg t0', hX1, mul_one]
  set q2 := exp ((2⁻¹ : ℝ) • A) with hq2
  have q2su : IsSu ((2⁻¹ : ℝ) • A) := isSu_smul Asu _
  have q2SU : IsSU q2 := isSU_exp q2su
  have q2q2 : q2 * q2 = exp A := by
    rw [hq2, ← exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  set U' := exp A * U with hU'
  have U'SU : IsSU U' := isSU_mul (isSU_exp Asu) hU
  set R := rot q2 q2SU.1 with hR
  set Y : E n → Matrix n n ℂ := fun y => pt σ U y with hY
  set Y' : E n → Matrix n n ℂ := fun y => q2 * exp (σ • eta y) * q2 * U with hY'
  have YSU : ∀ y, IsSU (Y y) := fun y => isSU_pt σ U hU y
  have key : ∀ y, pt σ U' (R y) = Y' y := by
    intro y
    have e : σ • eta (R y) = q2 * (σ • eta y) * q2ᴴ := by
      rw [hR, eta_rot, Matrix.mul_smul, Matrix.smul_mul]
    unfold pt
    rw [e, hU', ← q2q2, ← Matrix.mul_assoc, coupled_step q2 (σ • eta y) q2SU.1]
  set ψ : E n → ℝ := psi σ H U with hψ
  set ψ' : E n → ℝ := fun y => pot H (Y' y - U') with hψ'
  -- change variables
  have P' : P σ H g U' = YM.Tilt.T ψ' (fun y => g (Y' y)) := by
    unfold P
    rw [T_rot R]
    have a : (fun y => psi σ H U' (R y)) = ψ' := by
      funext y; unfold psi; rw [key]
    have b : (fun y => g (pt σ U' (R y))) = fun y => g (Y' y) := by funext y; rw [key]
    rw [a, b]
  -- measurability and size
  have cY : Continuous Y := cont_pt σ U
  have cY' : Continuous Y' := by
    have e : Continuous (fun y : E n => exp (σ • eta y)) := by
      have h : Continuous (exp : Matrix n n ℂ → Matrix n n ℂ) := exp_continuous
      exact h.comp (cont_eta.const_smul σ)
    exact ((continuous_const.mul e).mul continuous_const).mul continuous_const
  have ψm : Measurable ψ := ((cont_pot H).comp (cY.sub continuous_const)).measurable
  have ψ'm : Measurable ψ' := ((cont_pot H).comp (cY'.sub continuous_const)).measurable
  have Y'U : ∀ y, ‖Y' y - U'‖ ≤ σ * ‖y‖ := by
    intro y
    have e : Y' y - U' = q2 * (exp (σ • eta y) - 1) * (q2 * U) := by
      rw [hY', hU', ← q2q2, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    rw [e, norm_unitary_right (isSU_mul q2SU hU), norm_unitary_left q2SU]
    refine (exp_sub_one_le _ (isSu_smul (eta_isSu y) σ).1).trans ?_
    rw [norm_smul, Real.norm_of_nonneg σ0]
    exact mul_le_mul_of_nonneg_left (norm_eta_le y) σ0
  have small_psi : ∀ (D : Matrix n n ℂ) (y : E n), ‖D‖ ≤ σ * ‖y‖ → |pot H D| ≤ c * σ * ‖y‖ := by
    intro D y hD
    refine (abs_pot_le H D).trans ?_
    have := mul_le_mul hHF hD (norm_nonneg _) c0
    have z : 0 ≤ ‖H‖ * ‖D‖ := by positivity
    rw [mul_assoc]; linarith
  have ψb : ∀ y, |ψ y| ≤ c * σ * ‖y‖ := fun y => small_psi _ y (norm_pt_sub σ σ0 U hU y)
  have ψ'b : ∀ y, |ψ' y| ≤ c * σ * ‖y‖ := fun y => small_psi _ y (Y'U y)
  set G : E n → ℝ := fun y => g (Y y) - g U with hG
  set G' : E n → ℝ := fun y => g (Y' y) - g U with hG'
  have Gm : Measurable G := (gm.comp cY.measurable).sub_const _
  have G'm : Measurable G' := (gm.comp cY'.measurable).sub_const _
  have Gb : ∀ y, |G y| ≤ L * σ * ‖y‖ := by
    intro y
    have := hg U hU (σ • eta y) (isSu_smul (eta_isSu y) σ)
    refine this.trans ?_
    rw [norm_smul, Real.norm_of_nonneg σ0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_eta_le y) σ0) hL
  have ny : ∀ y : E n, ‖y‖ ≤ Real.exp (1 * ‖y‖) := fun y => by
    have := Real.add_one_le_exp ‖y‖; rw [one_mul]; linarith
  have Gb1 : ∀ y, |G y| ≤ (L * σ) * Real.exp (1 * ‖y‖) := fun y =>
    (Gb y).trans (mul_le_mul_of_nonneg_left (ny y) (mul_nonneg hL σ0))
  -- the two points and their midpoint
  set B : E n → Matrix n n ℂ := fun y => exp (σ • eta y) * A * (exp (σ • eta y))ᴴ with hB
  set Z : E n → Matrix n n ℂ := fun y => (2⁻¹ : ℝ) • (A + B y) with hZ
  have esu : ∀ y : E n, IsSU (exp (σ • eta y)) := fun y => isSU_exp (isSu_smul (eta_isSu y) σ)
  have Bsu : ∀ y, IsSu (B y) := by
    intro y
    refine ⟨?_, ?_⟩
    · simp only [hB]
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Asu.1,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    · simp only [hB]
      rw [trace_mul_cycle, (esu y).1, Matrix.one_mul]; exact Asu.2
  have Bn : ∀ y, ‖B y‖ = t := fun y => by rw [hB]; simp only; rw [norm_conj _ _ (esu y).1, An]
  have Zsu : ∀ y, IsSu (Z y) := fun y => isSu_smul (isSu_add Asu (Bsu y)) _
  have Zn : ∀ y, ‖Z y‖ ≤ t := by
    intro y
    rw [hZ]; simp only
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
    have := norm_add_le A (B y)
    rw [An, Bn] at this
    linarith
  set Rm : E n → Matrix n n ℂ := fun y => q2 * exp ((2⁻¹ : ℝ) • B y) with hRm
  have halfB : ∀ y, IsSu ((2⁻¹ : ℝ) • B y) := fun y => isSu_smul (Bsu y) _
  have RmSU : ∀ y, IsSU (Rm y) := fun y => isSU_mul q2SU (isSU_exp (halfB y))
  have RmY : ∀ y, Rm y * Y y = Y' y := by
    intro y
    have conj : exp ((2⁻¹ : ℝ) • B y) = exp (σ • eta y) * q2 * (exp (σ • eta y))ᴴ := by
      let u : (Matrix n n ℂ)ˣ := ⟨exp (σ • eta y), (exp (σ • eta y))ᴴ,
        mul_eq_one_comm.1 (esu y).1, (esu y).1⟩
      have h := Matrix.exp_units_conj u ((2⁻¹ : ℝ) • A)
      change exp (exp (σ • eta y) * ((2⁻¹ : ℝ) • A) * (exp (σ • eta y))ᴴ)
        = exp (σ • eta y) * q2 * (exp (σ • eta y))ᴴ at h
      rw [← h]
      congr 1
      simp only [hB, Matrix.mul_smul, Matrix.smul_mul]
    simp only [hRm, hY, hY', pt]
    rw [conj]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (exp (σ • eta y))ᴴ, (esu y).1, Matrix.one_mul]
  have RZ : ∀ y, ‖Rm y - exp (Z y)‖ ≤ 4 * t ^ 2 := by
    intro y
    have half : ‖(2⁻¹ : ℝ) • A‖ ≤ t / 2 ∧ ‖(2⁻¹ : ℝ) • B y‖ ≤ t / 2 := by
      constructor <;> rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
      · rw [An]; linarith
      · rw [Bn]; linarith
    have := exp_mul_exp _ _ q2su (halfB y) t half.1 half.2
    rwa [← smul_add] at this
  -- first term: the midpoint is shorter
  have gstep : ∀ y, |g (Y' y) - g (Y y)| ≤ L * (‖Z y‖ + 8 * t ^ 2) := by
    intro y
    set r := Rm y * (exp (Z y))ᴴ with hr
    have eZ : IsSU (exp (Z y)) := isSU_exp (Zsu y)
    have rSU : IsSU r := isSU_mul (RmSU y) (isSU_conjT eZ)
    have r1 : ‖r - 1‖ ≤ 4 * t ^ 2 := by
      have e : r - 1 = (Rm y - exp (Z y)) * (exp (Z y))ᴴ := by
        rw [Matrix.sub_mul, mul_eq_one_comm.1 eZ.1, hr]
      rw [e, norm_unitary_right (isSU_conjT eZ)]
      exact RZ y
    have small : (Fintype.card n + 1 : ℝ) * ‖r - 1‖ ^ 2 < 4 := by
      have a1 : ‖r - 1‖ ≤ 4 * t := r1.trans (by nlinarith)
      have a2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
      have N0 : (0:ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
      have a3 : (Fintype.card n + 1 : ℝ) * (4 * t) ^ 2 ≤ 4 * t := by
        have := mul_le_mul_of_nonneg_right tN (by positivity : (0:ℝ) ≤ 4 * t)
        nlinarith
      have a4 : 4 * t < 4 := by
        have : t < 1 := by nlinarith
        linarith
      exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left a2 (by positivity)).trans a3) a4
    obtain ⟨Xr, hXr, he, hn, _⟩ := small_log r rSU small
    have s1 := hg (exp (Z y) * Y y) (isSU_mul eZ (YSU y)) Xr hXr
    have s2 := hg (Y y) (YSU y) (Z y) (Zsu y)
    have e : exp Xr * (exp (Z y) * Y y) = Y' y := by
      rw [he, hr, ← Matrix.mul_assoc, Matrix.mul_assoc (Rm y), eZ.1, Matrix.mul_one, RmY]
    rw [e] at s1
    have n8 : ‖Xr‖ ≤ 8 * t ^ 2 := hn.trans (by linarith)
    have := abs_sub_le (g (Y' y)) (g (exp (Z y) * Y y)) (g (Y y))
    have m := mul_le_mul_of_nonneg_left n8 hL
    rw [mul_add]
    linarith
  -- lower bound for the displacement of the conjugation
  set Com : E n → ℝ := fun y => fsq (eta y * A - A * eta y) with hCom
  have lower : ∀ y, σ ^ 2 * Com y - 52 * σ ^ 3 * t ^ 2 * Real.exp (3 * ‖y‖) ≤ ‖B y - A‖ ^ 2 := by
    intro y
    set a := σ • eta y with ha
    have asu : IsSu a := isSu_smul (eta_isSu y) σ
    have an : ‖a‖ ≤ σ * ‖y‖ := by
      rw [ha, norm_smul, Real.norm_of_nonneg σ0]
      exact mul_le_mul_of_nonneg_left (norm_eta_le y) σ0
    set m := a * A - A * a with hm
    have rem := ad_remainder a A asu
    have mn : ‖m‖ ≤ 2 * ‖a‖ * t := by
      refine (norm_sub_le _ _).trans ?_
      have x := norm_mul_le a A
      have z := norm_mul_le A a
      rw [An] at x z
      linarith
    have msq : ‖m‖ ^ 2 = σ ^ 2 * Com y := by
      have e : m = σ • (eta y * A - A * eta y) := by
        rw [hm, ha, smul_sub, Matrix.smul_mul, Matrix.mul_smul A]
      rw [e, norm_smul, Real.norm_of_nonneg σ0, mul_pow, norm_sq_eq_fsq]
    set D := B y - A with hD
    have close : ‖D - m‖ ≤ 13 * ‖a‖ ^ 2 * t := by rwa [An] at rem
    have tri : ‖m‖ - ‖D - m‖ ≤ ‖D‖ := by
      have := norm_sub_norm_le m D
      rw [norm_sub_rev m D] at this
      linarith
    have q : ‖m‖ ^ 2 - 2 * ‖m‖ * ‖D - m‖ ≤ ‖D‖ ^ 2 := by
      rcases le_total ‖D - m‖ ‖m‖ with hle | hle
      · have := pow_le_pow_left₀ (sub_nonneg.2 hle) tri 2
        nlinarith [sq_nonneg ‖D - m‖]
      · have : ‖m‖ ^ 2 - 2 * ‖m‖ * ‖D - m‖ ≤ 0 := by
          have := mul_le_mul_of_nonneg_left hle (norm_nonneg m)
          nlinarith [norm_nonneg m]
        exact this.trans (sq_nonneg _)
    have prod : ‖m‖ * ‖D - m‖ ≤ (2 * ‖a‖ * t) * (13 * ‖a‖ ^ 2 * t) :=
      mul_le_mul mn close (norm_nonneg _) (by positivity)
    have a3 : ‖a‖ ^ 3 ≤ σ ^ 3 * Real.exp (3 * ‖y‖) := by
      have h1 : ‖a‖ ≤ σ * Real.exp ‖y‖ := by
        have := ny y; rw [one_mul] at this
        exact an.trans (mul_le_mul_of_nonneg_left this σ0)
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 3).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num
    have a4 := mul_le_mul_of_nonneg_left a3 (by positivity : (0:ℝ) ≤ 52 * t ^ 2)
    rw [msq] at q
    nlinarith
  have Zshort : ∀ y, 0 < t → ‖Z y‖ ≤ t - ‖B y - A‖ ^ 2 / (8 * t) := by
    intro y tp
    have mid : ‖Z y‖ ^ 2 = t ^ 2 - ‖B y - A‖ ^ 2 / 4 := by
      have h := midpoint_norm (exp (σ • eta y)) A (esu y).1
      have e : Z y = (2⁻¹ : ℂ) • (A + exp (σ • eta y) * A * (exp (σ • eta y))ᴴ) := by
        have c2 : ∀ M : Matrix n n ℂ, (2⁻¹ : ℝ) • M = (2⁻¹ : ℂ) • M := fun M => by
          rw [← Complex.coe_smul]; norm_num
        exact c2 _
      rw [e, norm_sq_eq_fsq, h, ← An, norm_sq_eq_fsq, norm_sq_eq_fsq]
    have r0 : 0 ≤ t - ‖B y - A‖ ^ 2 / (8 * t) := by
      have : ‖B y - A‖ ≤ 2 * t := by
        have := norm_sub_le (B y) A
        rw [Bn, An] at this; linarith
      have s := pow_le_pow_left₀ (norm_nonneg _) this 2
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) r0 two_ne_zero).1 ?_
    rw [mid]
    have e : (t - ‖B y - A‖ ^ 2 / (8 * t)) ^ 2
        = t ^ 2 - ‖B y - A‖ ^ 2 / 4 + (‖B y - A‖ ^ 2 / (8 * t)) ^ 2 := by
      field_simp; ring
    rw [e]
    linarith [sq_nonneg (‖B y - A‖ ^ 2 / (8 * t))]
  have t18 : t ≤ 1 / 8 := by
    have h1 : t * 8 ≤ t * (8 * (c + 1) * 8) :=
      mul_le_mul_of_nonneg_left (by linarith only [c0]) t0'
    linarith only [h1, tc]
  have G'b : ∀ y, |G' y| ≤ (L * (σ + 2)) * Real.exp (1 * ‖y‖) := by
    intro y
    have a1 := gstep y
    have a2 := Gb1 y
    have a3 : |G' y| ≤ |g (Y' y) - g (Y y)| + |G y| := by
      have : G' y = (g (Y' y) - g (Y y)) + G y := by simp only [hG, hG']; ring
      rw [this]; exact abs_add_le _ _
    have a4 : ‖Z y‖ + 8 * t ^ 2 ≤ 2 := by
      have := Zn y
      have h1 : t ^ 2 ≤ t * (1 / 8) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left t18 t0'
      linarith only [this, h1, t18]
    have a5 : (1:ℝ) ≤ Real.exp (1 * ‖y‖) := Real.one_le_exp (by positivity)
    have a6 : |g (Y' y) - g (Y y)| ≤ (L * 2) * Real.exp (1 * ‖y‖) := by
      refine (a1.trans (mul_le_mul_of_nonneg_left a4 hL)).trans ?_
      exact le_mul_of_one_le_right (by positivity) a5
    refine a3.trans ((add_le_add a6 a2).trans (le_of_eq (by ring)))
  have term1 : |YM.Tilt.T ψ' G' - YM.Tilt.T ψ' G|
      ≤ L * (t * (1 - σ ^ 2 * Fintype.card n / 4 + (Qb 2 + 8 * Kb 3) * 4 * σ ^ 3)
          + 8 * t ^ 2) := by
    have K3 := Kpos 3
    have Q2 := Qpos 2
    rcases eq_or_lt_of_le t0' with ht | tp
    · have : ∀ y, G' y = G y := by
        intro y
        have h := gstep y
        have z : ‖Z y‖ = 0 := le_antisymm (ht ▸ Zn y) (norm_nonneg _)
        rw [z, ← ht] at h
        have : g (Y' y) - g (Y y) = 0 := abs_nonpos_iff.1 (by simpa using h)
        simp only [hG, hG']; linarith
      have e : G' = G := funext this
      rw [e, sub_self, abs_zero, ← ht]; simp
    have ti := YM.Tilt.tilt_int (E := E n) c0 σ0 σ1 ψ'm ψ'b
    have tg := YM.Tilt.T_gam (E := E n) c0 σ0 σ1 ψ'm ψ'b
    have tl := YM.Tilt.T_le (E := E n) c0 σ0 σ1 ψ'm ψ'b
    have hD := YM.Tilt.D_pos (E := E n) c0 σ0 σ1 ψ'm ψ'b
    have iG := (ti G _ 1 (mul_nonneg hL σ0) Gm Gb1).1
    have iG' := (ti G' _ 1 (by positivity) G'm G'b).1
    have iD : Integrable (fun y => Real.exp (ψ' y) * YM.Tilt.w y) := by
      simpa using (ti (fun _ => 1) 1 0 zero_le_one measurable_const (fun y => by simp)).1
    have ComC : Continuous Com := by
      have e : Com = fun y => ‖adL A y‖ ^ 2 := funext fun y => (adL_sq A y).symm
      rw [e]; exact (adL A).continuous_of_finiteDimensional.norm.pow 2
    have Com0 : ∀ y, 0 ≤ Com y := fun y => fsq_nonneg _
    have Comb : ∀ y, |Com y| ≤ (4 * t ^ 2) * Real.exp (2 * ‖y‖) := by
      intro y
      rw [abs_of_nonneg (Com0 y)]
      have a1 : ‖eta y * A - A * eta y‖ ≤ 2 * t * Real.exp ‖y‖ := by
        refine (norm_sub_le _ _).trans ?_
        have x := norm_mul_le (eta y) A
        have z := norm_mul_le A (eta y)
        rw [An] at x z
        have e1 : ‖eta y‖ ≤ Real.exp ‖y‖ := by
          have := ny y; rw [one_mul] at this
          exact (norm_eta_le y).trans this
        have := mul_le_mul_of_nonneg_right e1 t0'
        nlinarith
      have a2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
      rw [norm_sq_eq_fsq] at a2
      have e2 : Real.exp (2 * ‖y‖) = Real.exp ‖y‖ ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [e2]; exact a2.trans (le_of_eq (by ring))
    have iCom := (ti Com _ 2 (by positivity) ComC.measurable Comb).1
    have e3b : ∀ y : E n, |Real.exp (3 * ‖y‖)| ≤ 1 * Real.exp (3 * ‖y‖) := fun y => by
      rw [Real.abs_exp, one_mul]
    have e3m : Measurable (fun y : E n => Real.exp (3 * ‖y‖)) :=
      (by fun_prop : Continuous (fun y : E n => Real.exp (3 * ‖y‖))).measurable
    have ie := (ti _ 1 3 zero_le_one e3m e3b).1
    -- average of the squared commutator
    have TCom : 2 * Fintype.card n * t ^ 2 - σ * (4 * t ^ 2) * Qb 2 ≤ YM.Tilt.T ψ' Com := by
      have h1 := tg Com _ 2 (by positivity) ComC.measurable Comb
      have h2 : YM.Tilt.gam (E := E n) Com = 2 * Fintype.card n * t ^ 2 := by
        rw [hCom, gam_commutator A Asu.2, ← norm_sq_eq_fsq, An]
      rw [h2] at h1
      have := neg_le_of_abs_le h1
      change -(σ * (4 * t ^ 2) * Qb 2) ≤ _ at this
      linarith
    have Te : YM.Tilt.T ψ' (fun y => Real.exp (3 * ‖y‖)) ≤ Kb 3 := by
      have := tl _ 1 3 zero_le_one e3m e3b
      rw [one_mul] at this
      exact (le_abs_self _).trans this
    set a0 : ℝ := t + 8 * t ^ 2 with ha0
    set a1 : ℝ := σ ^ 2 / (8 * t) with ha1
    set a2 : ℝ := 52 * σ ^ 3 * t / 8 with ha2
    have a10 : 0 ≤ a1 := by positivity
    have a20 : 0 ≤ a2 := by positivity
    have point : ∀ y, |G' y - G y|
        ≤ L * a0 - L * a1 * Com y + L * a2 * Real.exp (3 * ‖y‖) := by
      intro y
      have h1 := gstep y
      have e : G' y - G y = g (Y' y) - g (Y y) := by simp only [hG, hG']; ring
      rw [e]
      refine h1.trans ?_
      have h2 := Zshort y tp
      have h3 := lower y
      have h4 : (σ ^ 2 * Com y - 52 * σ ^ 3 * t ^ 2 * Real.exp (3 * ‖y‖)) / (8 * t)
          ≤ ‖B y - A‖ ^ 2 / (8 * t) := div_le_div_of_nonneg_right h3 (by positivity)
      have h5 : (σ ^ 2 * Com y - 52 * σ ^ 3 * t ^ 2 * Real.exp (3 * ‖y‖)) / (8 * t)
          = a1 * Com y - a2 * Real.exp (3 * ‖y‖) := by
        rw [ha1, ha2]; field_simp
      have h6 : ‖Z y‖ + 8 * t ^ 2 ≤ a0 - a1 * Com y + a2 * Real.exp (3 * ‖y‖) := by
        rw [ha0]; linarith
      exact (mul_le_mul_of_nonneg_left h6 hL).trans (le_of_eq (by ring))
    have avg : |YM.Tilt.T ψ' G' - YM.Tilt.T ψ' G|
        ≤ L * a0 - L * a1 * YM.Tilt.T ψ' Com
          + L * a2 * YM.Tilt.T ψ' (fun y => Real.exp (3 * ‖y‖)) := by
      unfold YM.Tilt.T
      set D := ∫ y, Real.exp (ψ' y) * YM.Tilt.w y with hDd
      have i1 : Integrable (fun y => (L * a0) * (Real.exp (ψ' y) * YM.Tilt.w y)) :=
        iD.const_mul _
      have i2 : Integrable (fun y => (L * a1) * (Com y * Real.exp (ψ' y) * YM.Tilt.w y)) :=
        iCom.const_mul _
      have i3 : Integrable (fun y => (L * a2)
          * (Real.exp (3 * ‖y‖) * Real.exp (ψ' y) * YM.Tilt.w y)) := ie.const_mul _
      have i12 : Integrable (fun y => (L * a0) * (Real.exp (ψ' y) * YM.Tilt.w y)
          - (L * a1) * (Com y * Real.exp (ψ' y) * YM.Tilt.w y)) := i1.sub i2
      have bnd : |(∫ y, G' y * Real.exp (ψ' y) * YM.Tilt.w y)
            - ∫ y, G y * Real.exp (ψ' y) * YM.Tilt.w y|
          ≤ (L * a0) * D - (L * a1) * (∫ y, Com y * Real.exp (ψ' y) * YM.Tilt.w y)
            + (L * a2) * ∫ y, Real.exp (3 * ‖y‖) * Real.exp (ψ' y) * YM.Tilt.w y := by
        rw [← integral_sub iG' iG, hDd, ← integral_const_mul, ← integral_const_mul,
          ← integral_const_mul, ← integral_sub i1 i2, ← integral_add i12 i3, ← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (i12.add i3) (Filter.Eventually.of_forall fun y => ?_)
        have w0 : 0 ≤ Real.exp (ψ' y) * YM.Tilt.w y :=
          mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        have e : G' y * Real.exp (ψ' y) * YM.Tilt.w y - G y * Real.exp (ψ' y) * YM.Tilt.w y
            = (G' y - G y) * (Real.exp (ψ' y) * YM.Tilt.w y) := by ring
        rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg w0]
        exact (mul_le_mul_of_nonneg_right (point y) w0).trans (le_of_eq (by ring))
      rw [div_sub_div_same, abs_div, abs_of_pos hD, div_le_iff₀ hD]
      refine bnd.trans (le_of_eq ?_)
      field_simp
    have m1 := mul_le_mul_of_nonneg_left TCom (mul_nonneg hL a10)
    have m2 := mul_le_mul_of_nonneg_left Te (mul_nonneg hL a20)
    refine avg.trans ?_
    have fin : L * a0 - L * a1 * (2 * Fintype.card n * t ^ 2 - σ * (4 * t ^ 2) * Qb 2)
          + L * a2 * Kb 3
        = L * (t * (1 - σ ^ 2 * Fintype.card n / 4 + (Qb 2 / 2 + 13 / 2 * Kb 3) * σ ^ 3)
            + 8 * t ^ 2) := by
      rw [ha0, ha1, ha2]; field_simp; ring
    have mono : L * (t * (1 - σ ^ 2 * Fintype.card n / 4 + (Qb 2 / 2 + 13 / 2 * Kb 3) * σ ^ 3)
            + 8 * t ^ 2)
        ≤ L * (t * (1 - σ ^ 2 * Fintype.card n / 4 + (Qb 2 + 8 * Kb 3) * 4 * σ ^ 3)
            + 8 * t ^ 2) := by
      have : (Qb 2 / 2 + 13 / 2 * Kb 3) * σ ^ 3 ≤ (Qb 2 + 8 * Kb 3) * 4 * σ ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ t0') le_rfl) hL
      linarith
    linarith
  have term2 : |YM.Tilt.T ψ' G - YM.Tilt.T ψ G|
      ≤ L * (t * (σ ^ 2 * h / 2 + Cc * σ ^ 3) + (C2 - 8) * t ^ 2) := by
    have K1 := Kpos 1
    have K0 := Kpos 0
    set q : E n → ℝ := fun y => pot H (Y' y - Y y) with hq
    set φ : E n → ℝ := fun y =>
      (trace (H * ((X * exp (σ • eta y) + exp (σ • eta y) * X) * U))).re / 4 with hφ
    set er : E n → ℝ := fun y => q y - t * φ y with her
    have qm : Measurable q := ((cont_pot H).comp (cY'.sub cY)).measurable
    have φm : Measurable φ := by
      have e : Continuous (fun y : E n => exp (σ • eta y)) := by
        have h : Continuous (exp : Matrix n n ℂ → Matrix n n ℂ) := exp_continuous
        exact h.comp (cont_eta.const_smul σ)
      have m : Continuous (fun y : E n =>
          H * ((X * exp (σ • eta y) + exp (σ • eta y) * X) * U)) :=
        continuous_const.mul (((continuous_const.mul e).add (e.mul continuous_const)).mul
          continuous_const)
      exact ((Complex.continuous_re.comp m.matrix_trace).div_const _).measurable
    have erm : Measurable er := qm.sub (φm.const_mul t)
    have shift : YM.Tilt.T ψ' G = YM.Tilt.T (fun y => ψ y + q y) G := by
      have e : ψ' = fun y => (ψ y + q y) + pot H (U - U') := by
        funext y
        simp only [hψ', hψ, hq, psi]
        rw [← pot_add, ← pot_add]
        congr 1
        simp only [hY]
        abel
      rw [e, T_const]
    have RmZ : ∀ y, ‖Rm y - 1 - Z y‖ ≤ 6 * t ^ 2 := by
      intro y
      have a1 := RZ y
      have a2 := exp_sub_one_sub_le (Z y) (Zsu y).1
      have a3 := pow_le_pow_left₀ (norm_nonneg _) (Zn y) 2
      have e : Rm y - 1 - Z y = (Rm y - exp (Z y)) + (exp (Z y) - 1 - Z y) := by abel
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
    have qform : ∀ y, q y = pot H ((Rm y - 1) * Y y) := by
      intro y
      simp only [hq]
      rw [Matrix.sub_mul, Matrix.one_mul, RmY]
    have ZY : ∀ y, pot H (Z y * Y y) = t * φ y := by
      intro y
      have e : Z y * Y y = (t / 2) • ((X * exp (σ • eta y) + exp (σ • eta y) * X) * U) := by
        have BE : B y * exp (σ • eta y) = exp (σ • eta y) * A := by
          simp only [hB]
          rw [Matrix.mul_assoc, (esu y).1, Matrix.mul_one]
        have : Z y * Y y = (2⁻¹ : ℝ) • ((A * exp (σ • eta y) + exp (σ • eta y) * A) * U) := by
          simp only [hZ, hY, pt]
          rw [Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.add_mul A, BE]
        rw [this, hA, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, Matrix.smul_mul, smul_smul]
        congr 1; ring
      unfold pot
      rw [e, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
      simp only [hφ]
      ring
    have erb : ∀ y, |er y| ≤ 3 * c * t ^ 2 := by
      intro y
      have e : er y = pot H ((Rm y - 1 - Z y) * Y y) := by
        have s1 : (Rm y - 1) * Y y = (Rm y - 1 - Z y) * Y y + Z y * Y y := by
          rw [← Matrix.add_mul, sub_add_cancel]
        simp only [her]
        rw [qform, s1, pot_add, ZY]
        ring
      rw [e]
      refine (abs_pot_le _ _).trans ?_
      rw [norm_unitary_right (YSU y)]
      have := mul_le_mul hHF (RmZ y) (norm_nonneg _) c0
      linarith
    have qb : ∀ y, |q y| ≤ 4 * c * t := by
      intro y
      rw [qform]
      refine (abs_pot_le _ _).trans ?_
      rw [norm_unitary_right (YSU y)]
      have a1 : ‖Rm y - 1‖ ≤ 7 * t := by
        have e : Rm y - 1 = (Rm y - 1 - Z y) + Z y := by abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        have := RmZ y
        have := Zn y
        have h1 : t ^ 2 ≤ t * (1 / 8) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left t18 t0'
        linarith only [this, h1, t18, ‹‖Rm y - 1 - Z y‖ ≤ 6 * t ^ 2›, t0']
      have := mul_le_mul hHF a1 (norm_nonneg _) c0
      have : 0 ≤ c * t := mul_nonneg c0 t0'
      linarith
    have δ8 : 4 * c * t ≤ 1 / 8 := by nlinarith
    have per := T_perturb ψ q G c σ (4 * c * t) (L * σ) c0 σ0 σ1 ψm ψb qm qb δ8
      (mul_nonneg hL σ0) Gm Gb1
    -- the force covariance
    obtain ⟨v, vn, vi⟩ := force_vec h h0 H X U hH hX1.le hU
    have fL : ∀ y, ⟪v, y⟫ = (trace (H * ((X * eta y + eta y * X) * U))).re / 4 := fun y => vi y
    have Glip : ∀ y s, |s| ≤ 1 → |G (y + s • v) - G y| ≤ |s| * (L * σ * ‖v‖) := by
      intro y s _
      have h1 := lip_line L hL g hg (σ • eta y) (σ • (s • eta v)) U
        (isSu_smul (eta_isSu y) σ) (isSu_smul (isSu_smul (eta_isSu v) s) σ) hU
      have e : σ • eta y + σ • (s • eta v) = σ • eta (y + s • v) := by
        rw [eta_add, eta_smul, smul_add]
      rw [e] at h1
      have e2 : G (y + s • v) - G y
          = g (exp (σ • eta (y + s • v)) * U) - g (exp (σ • eta y) * U) := by
        simp only [hG, hY, pt]; ring
      rw [e2]
      refine h1.trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg σ0, Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_left (norm_eta_le v)
        (mul_nonneg hL (mul_nonneg σ0 (abs_nonneg s)))
      linarith
    set f0 : ℝ := (trace (H * ((X * 1 + 1 * X) * U))).re / 4 with hf0
    have frem : ∀ y, |φ y - f0 - σ * ⟪v, y⟫|
        ≤ h / 2 * 2 * σ ^ 2 * Real.exp (2 * ‖y‖) := by
      intro y
      set a := σ • eta y with ha
      set r := exp a - 1 - a with hr
      have asu : IsSu a := isSu_smul (eta_isSu y) σ
      have e : φ y - f0 - σ * ⟪v, y⟫ = (trace (H * ((X * r + r * X) * U))).re / 4 := by
        have lin : σ * ⟪v, y⟫ = (trace (H * ((X * a + a * X) * U))).re / 4 := by
          rw [fL, ha, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.smul_mul,
            Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
          ring
        have E1 : exp a = 1 + a + r := by rw [hr]; abel
        rw [lin]
        simp only [hφ, hf0]
        rw [← ha, E1]
        simp only [Matrix.mul_add, Matrix.add_mul, trace_add, Complex.add_re]
        ring
      rw [e]
      refine (force_bound h h0 H X U r hH hX1.le hU).trans ?_
      have r1 : ‖r‖ ≤ 2 * ‖a‖ ^ 2 := exp_sub_one_sub_le a asu.1
      have a1 : ‖a‖ ≤ σ * Real.exp ‖y‖ := by
        rw [ha, norm_smul, Real.norm_of_nonneg σ0]
        have := ny y; rw [one_mul] at this
        exact mul_le_mul_of_nonneg_left ((norm_eta_le y).trans this) σ0
      have a2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
      have e2 : Real.exp (2 * ‖y‖) = Real.exp ‖y‖ ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have r2 : ‖r‖ ≤ 2 * (σ ^ 2 * Real.exp (2 * ‖y‖)) := by
        rw [e2, ← mul_pow]; linarith
      exact (mul_le_mul_of_nonneg_left r2 (by linarith : (0:ℝ) ≤ h / 2)).trans (le_of_eq (by ring))
    have covφ := cov σ L f0 ψ φ G v σp σ1 hL vn ψm ψb Gm Gb Glip φm frem
    have covφ' : |YM.Tilt.T ψ (fun y => φ y * G y) - YM.Tilt.T ψ φ * YM.Tilt.T ψ G|
        ≤ L * (σ ^ 2 * h / 2 + Cc * σ ^ 3) := by
      refine covφ.trans ?_
      have := mul_le_mul_of_nonneg_left vn (mul_nonneg (sq_nonneg σ) hL)
      nlinarith
    -- split the covariance of `q`
    have tl := YM.Tilt.T_le (E := E n) c0 σ0 σ1 ψm ψb
    have ti := YM.Tilt.tilt_int (E := E n) c0 σ0 σ1 ψm ψb
    have φb : ∀ y, |φ y| ≤ (h / 2 * ‖(1 : Matrix n n ℂ)‖) * Real.exp (0 * ‖y‖) := by
      intro y
      have := force_bound h h0 H X U (exp (σ • eta y)) hH hX1.le hU
      have e : ‖exp (σ • eta y)‖ = ‖(1 : Matrix n n ℂ)‖ := by
        have := norm_unitary_left (esu y) (1 : Matrix n n ℂ)
        rwa [Matrix.mul_one] at this
      rw [e] at this
      simpa using this
    have erb0 : ∀ y, |er y| ≤ (3 * c * t ^ 2) * Real.exp (0 * ‖y‖) := fun y => by
      simpa using erb y
    have erG : ∀ y, |er y * G y| ≤ (3 * c * t ^ 2 * (L * σ)) * Real.exp (1 * ‖y‖) := fun y => by
      rw [abs_mul, mul_assoc (3 * c * t ^ 2)]
      exact mul_le_mul (erb y) (Gb1 y) (abs_nonneg _) (by positivity)
    have φG : ∀ y, |φ y * G y|
        ≤ (h / 2 * ‖(1 : Matrix n n ℂ)‖ * (L * σ)) * Real.exp (1 * ‖y‖) := fun y => by
      have := φb y
      rw [zero_mul, Real.exp_zero, mul_one] at this
      rw [abs_mul, mul_assoc (h / 2 * ‖(1 : Matrix n n ℂ)‖)]
      exact mul_le_mul this (Gb1 y) (abs_nonneg _) (by positivity)
    have iφ := (ti φ _ 0 (by positivity) φm φb).1
    have ier := (ti er _ 0 (by positivity) erm erb0).1
    have iφG := (ti _ _ 1 (by positivity) (φm.mul Gm) φG).1
    have ierG := (ti _ _ 1 (by positivity) (erm.mul Gm) erG).1
    have qe : ∀ y, q y = t * φ y + er y := fun y => by simp only [her]; ring
    have lin : ∀ (a b : E n → ℝ), Integrable a → Integrable b →
        ∫ y, (t * a y + b y) = t * (∫ y, a y) + ∫ y, b y := by
      intro a b ha hb
      have h1 : Integrable (fun y => t * a y) := ha.const_mul t
      rw [integral_add h1 hb, integral_const_mul]
    have Tq : YM.Tilt.T ψ q = t * YM.Tilt.T ψ φ + YM.Tilt.T ψ er := by
      unfold YM.Tilt.T
      have : ∫ y, q y * Real.exp (ψ y) * YM.Tilt.w y
          = t * (∫ y, φ y * Real.exp (ψ y) * YM.Tilt.w y)
            + ∫ y, er y * Real.exp (ψ y) * YM.Tilt.w y := by
        rw [← lin _ _ iφ ier]; congr 1; funext y; rw [qe y]; ring
      rw [this]; ring
    have TqG : YM.Tilt.T ψ (fun y => q y * G y)
        = t * YM.Tilt.T ψ (fun y => φ y * G y) + YM.Tilt.T ψ (fun y => er y * G y) := by
      unfold YM.Tilt.T
      have : ∫ y, (q y * G y) * Real.exp (ψ y) * YM.Tilt.w y
          = t * (∫ y, (φ y * G y) * Real.exp (ψ y) * YM.Tilt.w y)
            + ∫ y, (er y * G y) * Real.exp (ψ y) * YM.Tilt.w y := by
        rw [← lin (fun y => (φ y * G y) * Real.exp (ψ y) * YM.Tilt.w y)
          (fun y => (er y * G y) * Real.exp (ψ y) * YM.Tilt.w y) iφG ierG]
        congr 1; funext y; rw [qe y]; ring
      rw [this]; ring
    have TG : |YM.Tilt.T ψ G| ≤ (L * σ) * Kb 1 := tl G _ 1 (mul_nonneg hL σ0) Gm Gb1
    have Ter : |YM.Tilt.T ψ er| ≤ (3 * c * t ^ 2) * Kb 0 := tl er _ 0 (by positivity) erm erb0
    have TerG : |YM.Tilt.T ψ (fun y => er y * G y)| ≤ (3 * c * t ^ 2 * (L * σ)) * Kb 1 :=
      tl _ _ 1 (by positivity) (erm.mul Gm) erG
    set e1 : ℝ := 3 * c * t ^ 2 * L * Kb 1 * (1 + Kb 0) with he1
    have e10 : 0 ≤ e1 := by positivity
    have coverr : |YM.Tilt.T ψ (fun y => er y * G y) - YM.Tilt.T ψ er * YM.Tilt.T ψ G| ≤ e1 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have a1 := mul_le_mul Ter TG (abs_nonneg _) (by positivity)
      have a2 : (3 * c * t ^ 2 * (L * σ)) * Kb 1 + (3 * c * t ^ 2 * Kb 0) * ((L * σ) * Kb 1)
          = σ * e1 := by rw [he1]; ring
      have a3 : σ * e1 ≤ e1 := mul_le_of_le_one_left e10 σ1
      linarith
    set Aφ : ℝ := L * (σ ^ 2 * h / 2 + Cc * σ ^ 3) with hAφ
    have Aφ0 : 0 ≤ Aφ := by positivity
    have covq : |YM.Tilt.T ψ (fun y => q y * G y) - YM.Tilt.T ψ q * YM.Tilt.T ψ G|
        ≤ t * Aφ + e1 := by
      have e : YM.Tilt.T ψ (fun y => q y * G y) - YM.Tilt.T ψ q * YM.Tilt.T ψ G
          = t * (YM.Tilt.T ψ (fun y => φ y * G y) - YM.Tilt.T ψ φ * YM.Tilt.T ψ G)
            + (YM.Tilt.T ψ (fun y => er y * G y) - YM.Tilt.T ψ er * YM.Tilt.T ψ G) := by
        rw [TqG, Tq]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ coverr)
      rw [abs_mul, abs_of_nonneg t0']
      exact mul_le_mul_of_nonneg_left covφ' t0'
    rw [shift]
    refine per.trans ?_
    have step1 := mul_le_mul_of_nonneg_right covq
      (show (0:ℝ) ≤ 1 + 2 * (4 * c * t) by
        have := mul_nonneg c0 t0'; linarith)
    have Aφle : Aφ ≤ L * (h / 2 + Cc) := by
      have s2 : σ ^ 2 ≤ 1 := pow_le_one₀ σ0 σ1
      have s3 : σ ^ 3 ≤ 1 := pow_le_one₀ σ0 σ1
      refine mul_le_mul_of_nonneg_left ?_ hL
      have x := mul_le_mul_of_nonneg_right s2 h0
      have y := mul_le_mul_of_nonneg_left s3 Cc0
      linarith
    have p1 : 2 * (4 * c * t) * (t * Aφ) ≤ 8 * c * t ^ 2 * (L * (h / 2 + Cc)) := by
      have := mul_le_mul_of_nonneg_left Aφle
        (show 0 ≤ 8 * c * t ^ 2 from mul_nonneg (mul_nonneg (by norm_num) c0) (sq_nonneg t))
      nlinarith
    have p2 : 2 * (4 * c * t) * e1 ≤ e1 := by
      have : 2 * (4 * c * t) ≤ 1 := by linarith
      exact mul_le_of_le_one_left e10 this
    have p3 : 4 * (4 * c * t) ^ 2 * (L * σ) * Kb 1 ≤ 64 * c ^ 2 * t ^ 2 * L * Kb 1 := by
      have x : L * σ ≤ L := mul_le_of_le_one_right hL σ1
      have := mul_le_mul_of_nonneg_left x
        (show 0 ≤ 64 * c ^ 2 * t ^ 2 * Kb 1 by positivity)
      nlinarith
    have KK : YM.Tilt.J (E n) (1 + c) / YM.Tilt.J (E n) (-c) = Kb 1 := rfl
    rw [KK]
    have goal : L * (t * (σ ^ 2 * h / 2 + Cc * σ ^ 3) + (C2 - 8) * t ^ 2)
        = t * Aφ + e1 + e1 + 8 * c * t ^ 2 * (L * (h / 2 + Cc))
          + 64 * c ^ 2 * t ^ 2 * L * Kb 1 := by
      rw [hAφ, he1, hC2]; ring
    rw [goal]
    have expand : (t * Aφ + e1) * (1 + 2 * (4 * c * t))
        = t * Aφ + e1 + 2 * (4 * c * t) * (t * Aφ) + 2 * (4 * c * t) * e1 := by ring
    linarith
  have val : P σ H g U' - P σ H g U = YM.Tilt.T ψ' G' - YM.Tilt.T ψ G := by
    have addc : ∀ (p F : E n → ℝ) (k M : ℝ), Measurable p → (∀ y, |p y| ≤ c * σ * ‖y‖) →
        0 ≤ M → Measurable F → (∀ y, |F y| ≤ M * Real.exp (1 * ‖y‖)) →
        YM.Tilt.T p (fun y => F y + k) = YM.Tilt.T p F + k := by
      intro p F k M pm pb M0 Fm Fb
      have ti := YM.Tilt.tilt_int (E := E n) c0 σ0 σ1 pm pb
      have hD := (YM.Tilt.D_pos (E := E n) c0 σ0 σ1 pm pb).ne'
      have iF := (ti F M 1 M0 Fm Fb).1
      have iD : Integrable (fun y => Real.exp (p y) * YM.Tilt.w y) := by
        simpa using (ti (fun _ => 1) 1 0 zero_le_one measurable_const (fun y => by simp)).1
      have ik : Integrable (fun y => k * (Real.exp (p y) * YM.Tilt.w y)) := iD.const_mul k
      unfold YM.Tilt.T
      have : ∫ y, (F y + k) * Real.exp (p y) * YM.Tilt.w y
          = (∫ y, F y * Real.exp (p y) * YM.Tilt.w y)
            + k * ∫ y, Real.exp (p y) * YM.Tilt.w y := by
        rw [← integral_const_mul, ← integral_add iF ik]
        congr 1; funext y; ring
      rw [this, add_div, mul_div_assoc, div_self hD, mul_one]
    have e1 : (fun y => g (Y' y)) = fun y => G' y + g U := by
      funext y; simp only [hG']; ring
    have e2 : (fun y => g (pt σ U y)) = fun y => G y + g U := by
      funext y; simp only [hG, hY]; ring
    have h1 := addc ψ' G' (g U) _ ψ'm ψ'b (by positivity) G'm G'b
    have h2 := addc ψ G (g U) _ ψm ψb (mul_nonneg hL σ0) Gm Gb1
    rw [P', e1, h1]
    unfold P
    rw [e2, ← hψ, h2]
    ring
  rw [val]
  have tri := abs_sub_le (YM.Tilt.T ψ' G') (YM.Tilt.T ψ' G) (YM.Tilt.T ψ G)
  refine tri.trans ((add_le_add term1 term2).trans ?_)
  have fin : (Qb 2 + 8 * Kb 3) * 4 * σ ^ 3 + Cc * σ ^ 3 ≤ C * 4 * σ ^ 3 := by
    have : 0 ≤ Cc * σ ^ 3 := mul_nonneg Cc0 (pow_nonneg σ0 3)
    rw [hC]; nlinarith
  have m := mul_le_mul_of_nonneg_left fin (mul_nonneg hL t0')
  nlinarith

end YM.Step

#print axioms YM.Step.short_step
