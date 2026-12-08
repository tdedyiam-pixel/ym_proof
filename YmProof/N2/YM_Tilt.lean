import Mathlib
import YmProof.N2.YM_Engine

/-!
Tilted Gaussian averages and the covariance bound used for both the force term and
the perturbation term of the random step.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace YM.Tilt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def w (y : E) : ℝ := Real.exp (-(‖y‖ ^ 2) / 2)

noncomputable def J (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (a : ℝ) : ℝ :=
  ∫ y : E, Real.exp (a * ‖y‖) * w y

theorem w_pos (y : E) : 0 < w y := Real.exp_pos _

theorem cont_w : Continuous (w : E → ℝ) := by unfold w; fun_prop

theorem integrable_J (a : ℝ) : Integrable (fun y : E => Real.exp (a * ‖y‖) * w y) := by
  have base := YM.Engine.integrable_gauss (E := E) (c := 1/4) (by norm_num)
  refine Integrable.mono' (base.const_mul (Real.exp (a ^ 2))) ?_
    (Filter.Eventually.of_forall fun y => ?_)
  · exact ((by fun_prop : Continuous fun y : E => Real.exp (a * ‖y‖)).mul cont_w).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (w_pos y))]
    unfold w
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [sq_nonneg (a - ‖y‖ / 2)]

theorem J_pos (a : ℝ) : 0 < J E a := by
  refine integral_pos_of_integrable_nonneg_nonzero (x := (0 : E)) ?_ (integrable_J a)
    (fun y => (mul_pos (Real.exp_pos _) (w_pos y)).le) (mul_pos (Real.exp_pos _) (w_pos _)).ne'
  exact (by fun_prop : Continuous fun y : E => Real.exp (a * ‖y‖)).mul cont_w

theorem bound_int (F : E → ℝ) (M a : ℝ) (hF : Measurable F)
    (h : ∀ y, |F y| ≤ M * Real.exp (a * ‖y‖)) :
    Integrable (fun y => F y * w y) ∧ |∫ y, F y * w y| ≤ M * J E a := by
  have dom := (integrable_J (E := E) a).const_mul M
  have hb : ∀ y : E, ‖F y * w y‖ ≤ M * (Real.exp (a * ‖y‖) * w y) := by
    intro y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (w_pos y), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h y) (w_pos y).le
  have hi : Integrable (fun y => F y * w y) :=
    Integrable.mono' dom (hF.mul cont_w.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  refine ⟨hi, ?_⟩
  have := norm_integral_le_of_norm_le dom (Filter.Eventually.of_forall hb)
  rwa [Real.norm_eq_abs, integral_const_mul] at this

/-- Average of `F` under the density proportional to `exp ψ · w`. -/
noncomputable def T (ψ F : E → ℝ) : ℝ :=
  (∫ y, F y * Real.exp (ψ y) * w y) / ∫ y, Real.exp (ψ y) * w y

noncomputable def gam (F : E → ℝ) : ℝ := (∫ y, F y * w y) / J E 0

section
variable {ψ : E → ℝ} {c σ : ℝ} (hc : 0 ≤ c) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
  (hψm : Measurable ψ) (hψ : ∀ y, |ψ y| ≤ c * σ * ‖y‖)
include hc hσ0 hσ1 hψm hψ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] hψm in
theorem psi_le (y : E) : |ψ y| ≤ c * ‖y‖ :=
  (hψ y).trans (by
    have : c * σ ≤ c := by nlinarith
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _))

theorem tilt_int (F : E → ℝ) (M a : ℝ) (hM : 0 ≤ M) (hF : Measurable F)
    (h : ∀ y, |F y| ≤ M * Real.exp (a * ‖y‖)) :
    Integrable (fun y => F y * Real.exp (ψ y) * w y) ∧
      |∫ y, F y * Real.exp (ψ y) * w y| ≤ M * J E (a + c) := by
  refine bound_int (fun y => F y * Real.exp (ψ y)) M (a + c) (hF.mul hψm.exp) fun y => ?_
  rw [abs_mul, Real.abs_exp, add_mul, Real.exp_add, ← mul_assoc]
  refine mul_le_mul (h y) ?_ (Real.exp_pos _).le (mul_nonneg hM (Real.exp_pos _).le)
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (psi_le hc hσ0 hσ1 hψ y))

theorem D_ge : J E (-c) ≤ ∫ y, Real.exp (ψ y) * w y := by
  have h1 := (tilt_int hc hσ0 hσ1 hψm hψ (fun _ => 1) 1 0 zero_le_one measurable_const
    (fun y => by simp)).1
  simp only [one_mul] at h1
  refine integral_mono (integrable_J _) h1 fun y => ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (w_pos y).le
  have := neg_le_of_abs_le (psi_le hc hσ0 hσ1 hψ y)
  linarith

theorem D_pos : 0 < ∫ y, Real.exp (ψ y) * w y :=
  (J_pos _).trans_le (D_ge hc hσ0 hσ1 hψm hψ)

theorem T_le (F : E → ℝ) (M a : ℝ) (hM : 0 ≤ M) (hF : Measurable F)
    (h : ∀ y, |F y| ≤ M * Real.exp (a * ‖y‖)) :
    |T ψ F| ≤ M * (J E (a + c) / J E (-c)) := by
  have hD := D_pos hc hσ0 hσ1 hψm hψ
  rw [T, abs_div, abs_of_pos hD, ← mul_div_assoc]
  exact div_le_div₀ (mul_nonneg hM (J_pos _).le) (tilt_int hc hσ0 hσ1 hψm hψ F M a hM hF h).2
    (J_pos _) (D_ge hc hσ0 hσ1 hψm hψ)

theorem T_gam (F : E → ℝ) (M a : ℝ) (hM : 0 ≤ M) (hF : Measurable F)
    (h : ∀ y, |F y| ≤ M * Real.exp (a * ‖y‖)) :
    |T ψ F - gam F| ≤ σ * M *
      (c * J E (a + c + 1) / J E (-c) + J E a * (c * J E (c + 1)) / (J E (-c) * J E 0)) := by
  have hD := D_pos hc hσ0 hσ1 hψm hψ
  have hDl := D_ge hc hσ0 hσ1 hψm hψ
  set N := ∫ y, F y * Real.exp (ψ y) * w y with hN
  set D := ∫ y, Real.exp (ψ y) * w y with hDd
  set N0 := ∫ y, F y * w y with hN0
  set Z := J E 0 with hZ
  have hZ0 : 0 < Z := J_pos _
  have key : ∀ y : E, |Real.exp (ψ y) - 1| ≤ c * σ * Real.exp ((c + 1) * ‖y‖) := by
    intro y
    have e1 : |Real.exp (ψ y) - 1| ≤ |ψ y| * Real.exp |ψ y| := by
      have a1 := Real.add_one_le_exp (-(ψ y))
      have a2 := Real.add_one_le_exp (ψ y)
      have a3 : Real.exp (ψ y) * Real.exp (-(ψ y)) = 1 := by rw [← Real.exp_add]; simp
      have a4 := Real.exp_pos (ψ y)
      have a5 : Real.exp (ψ y) - 1 ≤ ψ y * Real.exp (ψ y) := by nlinarith
      rcases le_total 0 (ψ y) with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]; exact a5
      · have a6 : Real.exp (ψ y) ≤ 1 := Real.exp_le_one_iff.2 h0
        have a7 : (1:ℝ) ≤ Real.exp |ψ y| := Real.one_le_exp (abs_nonneg _)
        rw [abs_of_nonpos (by linarith : Real.exp (ψ y) - 1 ≤ 0)]
        have := mul_le_mul_of_nonneg_left a7 (abs_nonneg (ψ y))
        rw [abs_of_nonpos h0] at this ⊢
        linarith
    have e2 : Real.exp |ψ y| ≤ Real.exp (c * ‖y‖) :=
      Real.exp_le_exp.2 (psi_le hc hσ0 hσ1 hψ y)
    have e3 : ‖y‖ ≤ Real.exp ‖y‖ := by
      have := Real.add_one_le_exp ‖y‖; linarith
    have e4 : Real.exp ((c + 1) * ‖y‖) = Real.exp ‖y‖ * Real.exp (c * ‖y‖) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e4]
    refine e1.trans ((mul_le_mul (hψ y) e2 (Real.exp_pos _).le (by positivity)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e3 (Real.exp_pos _).le)
      (mul_nonneg hc hσ0)
  have hNi := (tilt_int hc hσ0 hσ1 hψm hψ F M a hM hF h).1
  have hN0i := (bound_int F M a hF h).1
  have d1 : |N - N0| ≤ M * (c * σ) * J E (a + c + 1) := by
    have : N - N0 = ∫ y, (F y * (Real.exp (ψ y) - 1)) * w y := by
      rw [hN, hN0, ← integral_sub hNi hN0i]; congr 1; funext y; ring
    rw [this]
    refine (bound_int _ (M * (c * σ)) (a + c + 1) (hF.mul (hψm.exp.sub_const 1)) fun y => ?_).2
    have e : Real.exp ((a + c + 1) * ‖y‖)
        = Real.exp (a * ‖y‖) * Real.exp ((c + 1) * ‖y‖) := by
      rw [← Real.exp_add]; congr 1; ring
    change |F y * (Real.exp (ψ y) - 1)| ≤ _
    rw [abs_mul, e]
    refine (mul_le_mul (h y) (key y) (abs_nonneg _) (mul_nonneg hM (Real.exp_pos _).le)).trans
      (le_of_eq (by ring))
  have d2 : |Z - D| ≤ c * σ * J E (c + 1) := by
    have i1 := (tilt_int hc hσ0 hσ1 hψm hψ (fun _ => 1) 1 0 zero_le_one measurable_const
      (fun y => by simp)).1
    simp only [one_mul] at i1
    have i0 : Integrable (fun y : E => w y) := by
      simpa using integrable_J (E := E) 0
    have : D - Z = ∫ y, (Real.exp (ψ y) - 1) * w y := by
      have z : Z = ∫ y : E, w y := by simp [hZ, J]
      rw [hDd, z, ← integral_sub i1 i0]; congr 1; funext y; ring
    rw [abs_sub_comm, this]
    exact (bound_int _ (c * σ) (c + 1) (hψm.exp.sub_const 1) key).2
  have d3 : |N0| ≤ M * J E a := (bound_int F M a hF h).2
  have split : T ψ F - gam F = (N - N0) / D + N0 * (Z - D) / (D * Z) := by
    unfold T gam
    rw [← hN, ← hDd, ← hN0, ← hZ]
    field_simp
    ring
  have t1 : |(N - N0) / D| ≤ M * (c * σ) * J E (a + c + 1) / J E (-c) := by
    rw [abs_div, abs_of_pos hD]
    exact div_le_div₀ (mul_nonneg (mul_nonneg hM (mul_nonneg hc hσ0)) (J_pos _).le) d1
      (J_pos _) hDl
  have t2 : |N0 * (Z - D) / (D * Z)|
      ≤ (M * J E a) * (c * σ * J E (c + 1)) / (J E (-c) * Z) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hD hZ0)]
    exact div_le_div₀ (mul_nonneg (mul_nonneg hM (J_pos _).le)
        (mul_nonneg (mul_nonneg hc hσ0) (J_pos _).le))
      (mul_le_mul d3 d2 (abs_nonneg _) (mul_nonneg hM (J_pos _).le))
      (mul_pos (J_pos _) hZ0) (mul_le_mul_of_nonneg_right hDl hZ0.le)
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
  ring
end

/-- Covariance of an almost-linear observable with a directionally Lipschitz one. -/
theorem cov_bound (c a B V : ℝ) (hc : 0 ≤ c) (hB : 0 ≤ B) (hV : 0 ≤ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ L f0 : ℝ) (ψ f G : E → ℝ) (v : E),
      0 < σ → σ ≤ 1 → 0 ≤ L → ‖v‖ ≤ V →
      Measurable ψ → (∀ y, |ψ y| ≤ c * σ * ‖y‖) →
      Measurable G → (∀ y, |G y| ≤ L * σ * ‖y‖) →
      (∀ y t, |t| ≤ 1 → |G (y + t • v) - G y| ≤ |t| * (L * σ * ‖v‖)) →
      Measurable f → (∀ y, |f y - f0 - σ * ⟪v, y⟫| ≤ B * σ ^ 2 * Real.exp (a * ‖y‖)) →
      |T ψ (fun y => f y * G y) - T ψ f * T ψ G| ≤ σ ^ 2 * L * ‖v‖ + C * σ ^ 3 * L := by
  set K : ℝ → ℝ := fun b => J E (b + c) / J E (-c) with hK
  set Q : ℝ → ℝ := fun b =>
    c * J E (b + c + 1) / J E (-c) + J E b * (c * J E (c + 1)) / (J E (-c) * J E 0) with hQ
  have Kpos : ∀ b, 0 ≤ K b := fun b => (div_pos (J_pos _) (J_pos _)).le
  have Qpos : ∀ b, 0 ≤ Q b := fun b =>
    add_nonneg (div_nonneg (mul_nonneg hc (J_pos _).le) (J_pos _).le)
      (div_nonneg (mul_nonneg (J_pos _).le (mul_nonneg hc (J_pos _).le))
        (mul_pos (J_pos _) (J_pos _)).le)
  refine ⟨V * Q 2 + V * Q 1 * K 1 + B * K (a + 1) + B * K a * K 1, ?_, ?_⟩
  · have := Kpos 1; have := Kpos a; have := Kpos (a+1); have := Qpos 1; have := Qpos 2
    positivity
  intro σ L f0 ψ f G v hσ hσ1 hL hv hψm hψ hGm hG hGlip hfm hf
  have hσ0 := hσ.le
  set l : E → ℝ := fun y => ⟪v, y⟫ with hl
  set r : E → ℝ := fun y => f y - f0 - σ * l y with hr
  have lm : Measurable l := (continuous_const.inner continuous_id).measurable
  have rm : Measurable r := (hfm.sub_const f0).sub (lm.const_mul σ)
  have ny : ∀ y : E, ‖y‖ ≤ Real.exp (1 * ‖y‖) := fun y => by
    have := Real.add_one_le_exp ‖y‖; rw [one_mul]; linarith
  have lb : ∀ y, |l y| ≤ V * Real.exp (1 * ‖y‖) := fun y =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hv (ny y) (norm_nonneg _) hV)
  have Gb : ∀ y, |G y| ≤ (L * σ) * Real.exp (1 * ‖y‖) := fun y =>
    (hG y).trans (mul_le_mul_of_nonneg_left (ny y) (mul_nonneg hL hσ0))
  have rb : ∀ y, |r y| ≤ (B * σ ^ 2) * Real.exp (a * ‖y‖) := hf
  have lGb : ∀ y, |l y * G y| ≤ (V * (L * σ)) * Real.exp (2 * ‖y‖) := fun y => by
    have e : Real.exp (2 * ‖y‖) = Real.exp (1 * ‖y‖) * Real.exp (1 * ‖y‖) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [abs_mul, e]
    exact (mul_le_mul (lb y) (Gb y) (abs_nonneg _)
      (mul_nonneg hV (Real.exp_pos _).le)).trans (le_of_eq (by ring))
  have rGb : ∀ y, |r y * G y| ≤ (B * σ ^ 2 * (L * σ)) * Real.exp ((a + 1) * ‖y‖) := fun y => by
    have e : Real.exp ((a + 1) * ‖y‖) = Real.exp (a * ‖y‖) * Real.exp (1 * ‖y‖) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [abs_mul, e]
    exact (mul_le_mul (rb y) (Gb y) (abs_nonneg _)
      (mul_nonneg (by positivity) (Real.exp_pos _).le)).trans (le_of_eq (by ring))
  have tl := T_le hc hσ0 hσ1 hψm hψ
  have tg := T_gam hc hσ0 hσ1 hψm hψ
  have ti := tilt_int hc hσ0 hσ1 hψm hψ
  have hD := (D_pos hc hσ0 hσ1 hψm hψ).ne'
  have TG : |T ψ G| ≤ (L * σ) * K 1 := tl G _ _ (mul_nonneg hL hσ0) hGm Gb
  have Tr : |T ψ r| ≤ (B * σ ^ 2) * K a := tl r _ _ (by positivity) rm rb
  have TrG : |T ψ (fun y => r y * G y)| ≤ (B * σ ^ 2 * (L * σ)) * K (a + 1) :=
    tl _ _ _ (by positivity) (rm.mul hGm) rGb
  have gl : gam l = 0 := by
    have : ∫ y, l y * w y = 0 := by
      have h := integral_neg_eq_self (fun y : E => l y * w y) volume
      have e : (fun y : E => l (-y) * w (-y)) = fun y => -(l y * w y) := by
        funext y; simp [hl, w, inner_neg_right]
      rw [e, integral_neg] at h
      linarith
    rw [gam, this, zero_div]
  have Tl : |T ψ l| ≤ σ * V * Q 1 := by
    have := tg l V 1 hV lm lb
    rwa [gl, sub_zero] at this
  have glG : |gam (fun y => l y * G y)| ≤ L * σ * ‖v‖ := by
    have ibp := YM.Engine.gaussian_ibp_bound (E := E) 1 one_pos v G (fun _ => L * σ * ‖v‖)
    have hw : ∀ y : E, YM.Engine.rho 1 y = w y := fun y => by simp [YM.Engine.rho, w]
    have iw : Integrable (fun y : E => w y) := by simpa using integrable_J (E := E) 0
    have z : ∫ y : E, w y = J E 0 := by simp [J]
    simp only [hw, one_pow, one_mul] at ibp
    -- truncate `G` to a bounded function
    have main : |∫ y, l y * G y * w y| ≤ L * σ * ‖v‖ * J E 0 := by
      set cl : ℝ → E → ℝ := fun m y => max (-m) (min m (G y)) with hcl
      have clm : ∀ m, Measurable (cl m) := fun m =>
        measurable_const.max (measurable_const.min hGm)
      have each : ∀ m : ℕ, |∫ y, l y * cl m y * w y| ≤ L * σ * ‖v‖ * J E 0 := by
        intro m
        have b : ∀ x, |cl m x| ≤ (m : ℝ) := fun x => by
          rw [abs_le]
          exact ⟨le_max_left _ _, max_le (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
            (min_le_left _ _)⟩
        have lip : ∀ x t, |t| ≤ 1 → |cl m (x + t • v) - cl m x| ≤ |t| * (L * σ * ‖v‖) := by
          intro x t ht
          refine le_trans ?_ (hGlip x t ht)
          simp only [hcl]
          refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
          exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
        have h := YM.Engine.gaussian_ibp_bound (E := E) 1 one_pos v (cl m)
          (fun _ => L * σ * ‖v‖) (m : ℝ) (clm m) b
          (by simp only [hw]; exact iw.const_mul _) lip
        simp only [hw, one_pow, one_mul] at h
        rw [integral_const_mul, z] at h
        exact h
      have lim : Filter.Tendsto (fun m : ℕ => ∫ y, l y * cl m y * w y) Filter.atTop
          (nhds (∫ y, l y * G y * w y)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun y => |l y * G y * w y|)
          (fun m => ((lm.mul (clm _)).mul cont_w.measurable).aestronglyMeasurable)
          (bound_int _ _ _ (lm.mul hGm) lGb).1.abs (fun m => ?_) ?_
        · refine Filter.Eventually.of_forall fun y => ?_
          have : |cl m y| ≤ |G y| := by
            have hm := Nat.cast_nonneg (α := ℝ) m
            simp only [hcl]
            rw [abs_le]
            constructor
            · exact le_max_of_le_right (le_min (by linarith [abs_nonneg (G y)])
                (neg_abs_le _))
            · exact max_le (by linarith [abs_nonneg (G y)])
                ((min_le_right _ _).trans (le_abs_self _))
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul (l y * G y), abs_mul (l y)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (abs_nonneg _))
            (abs_nonneg _)
        · refine Filter.Eventually.of_forall fun y => tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop ⌈|G y|⌉₊] with m hm
          have h1 : |G y| ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
          have h2 := abs_le.1 h1
          simp only [hcl]
          rw [min_eq_right h2.2, max_eq_right h2.1]
      exact le_of_tendsto lim.abs (Filter.Eventually.of_forall each)
    rw [gam, abs_div, abs_of_pos (J_pos _), div_le_iff₀ (J_pos _)]
    exact main
  have TlG : |T ψ (fun y => l y * G y)| ≤ L * σ * ‖v‖ + σ * (V * (L * σ)) * Q 2 := by
    have h1 := tg (fun y => l y * G y) (V * (L * σ)) 2 (by positivity) (lm.mul hGm) lGb
    have h2 := abs_sub_abs_le_abs_sub (T ψ (fun y => l y * G y)) (gam (fun y => l y * G y))
    change |T ψ (fun y => l y * G y) - gam (fun y => l y * G y)| ≤ σ * (V * (L * σ)) * Q 2 at h1
    linarith
  -- decomposition of the covariance
  have split : T ψ (fun y => f y * G y) - T ψ f * T ψ G
      = σ * (T ψ (fun y => l y * G y) - T ψ l * T ψ G)
        + (T ψ (fun y => r y * G y) - T ψ r * T ψ G) := by
    have iG := (ti G _ _ (mul_nonneg hL hσ0) hGm Gb).1
    have il := (ti l _ _ hV lm lb).1
    have ir := (ti r _ _ (by positivity) rm rb).1
    have ilG := (ti _ _ _ (by positivity) (lm.mul hGm) lGb).1
    have irG := (ti _ _ _ (by positivity) (rm.mul hGm) rGb).1
    have iD : Integrable (fun y => Real.exp (ψ y) * w y) := by
      have := (ti (fun _ => 1) 1 0 zero_le_one measurable_const (fun y => by simp)).1
      simpa using this
    have fe : ∀ y, f y = f0 + σ * l y + r y := fun y => by simp [hr]
    have lin : ∀ (p q s : E → ℝ), Integrable p → Integrable q → Integrable s →
        ∫ y, (f0 * p y + σ * q y + s y) = f0 * (∫ y, p y) + σ * (∫ y, q y) + ∫ y, s y := by
      intro p q s hp hq hs
      have h1 : Integrable (fun y => f0 * p y) := hp.const_mul f0
      have h2 : Integrable (fun y => σ * q y) := hq.const_mul σ
      have h3 : Integrable (fun y => f0 * p y + σ * q y) := h1.add h2
      rw [integral_add h3 hs, integral_add h1 h2, integral_const_mul, integral_const_mul]
    have n1 : ∫ y, f y * Real.exp (ψ y) * w y
        = f0 * (∫ y, Real.exp (ψ y) * w y) + σ * (∫ y, l y * Real.exp (ψ y) * w y)
          + ∫ y, r y * Real.exp (ψ y) * w y := by
      rw [← lin _ _ _ iD il ir]
      congr 1; funext y; rw [fe y]; ring
    have n2 : ∫ y, (f y * G y) * Real.exp (ψ y) * w y
        = f0 * (∫ y, G y * Real.exp (ψ y) * w y)
          + σ * (∫ y, (l y * G y) * Real.exp (ψ y) * w y)
          + ∫ y, (r y * G y) * Real.exp (ψ y) * w y := by
      rw [← lin (fun y => G y * Real.exp (ψ y) * w y)
        (fun y => (l y * G y) * Real.exp (ψ y) * w y)
        (fun y => (r y * G y) * Real.exp (ψ y) * w y) iG ilG irG]
      congr 1; funext y; rw [fe y]; ring
    unfold T
    rw [n1, n2]
    field_simp
    ring
  rw [split]
  have a1 : |T ψ (fun y => l y * G y) - T ψ l * T ψ G|
      ≤ (L * σ * ‖v‖ + σ * (V * (L * σ)) * Q 2) + (σ * V * Q 1) * ((L * σ) * K 1) := by
    refine (abs_sub _ _).trans (add_le_add TlG ?_)
    rw [abs_mul]
    exact mul_le_mul Tl TG (abs_nonneg _) (by have := Qpos 1; positivity)
  have a2 : |T ψ (fun y => r y * G y) - T ψ r * T ψ G|
      ≤ (B * σ ^ 2 * (L * σ)) * K (a + 1) + ((B * σ ^ 2) * K a) * ((L * σ) * K 1) := by
    refine (abs_sub _ _).trans (add_le_add TrG ?_)
    rw [abs_mul]
    exact mul_le_mul Tr TG (abs_nonneg _) (by have := Kpos a; positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hσ0]
  refine (add_le_add (mul_le_mul_of_nonneg_left a1 hσ0) a2).trans (le_of_eq ?_)
  ring

end YM.Tilt

#print axioms YM.Tilt.cov_bound
