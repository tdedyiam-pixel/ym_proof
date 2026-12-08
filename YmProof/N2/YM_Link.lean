import Mathlib
import YmProof.N2.YM_Contraction
import YmProof.N2.YM_Surj
import YmProof.N2.YM_Engine
import YmProof.SUN.YM_Haar_SUN

/-!
Single link: the Gibbs measure `exp (Re tr (H U)) dU` on `SU(N)` and its dependence on `H`.

`|μ_{H+K} f - μ_H f| ≤ ‖K‖ · L / (N/2 - h)` when `‖H‖_op ≤ h < N/2` and `f` is `L`-Lipschitz.
-/

open Matrix NormedSpace MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace YM.Step
open YMN YM.Noise Topology

variable [Rank]

abbrev I := Fin Rank.n
abbrev Mt := Matrix (Fin Rank.n) (Fin Rank.n) ℂ

instance : Nonempty (Fin Rank.n) := ⟨⟨0, by have := Rank.two_lt; omega⟩⟩

instance instBMt : BorelSpace Mt := inferInstanceAs (BorelSpace (Fin Rank.n → Fin Rank.n → ℂ))

theorem isSU_val (U : SUc) : IsSU (U : Mt) := by
  have h := mem_specialUnitaryGroup_iff.1 U.2
  exact ⟨mem_unitaryGroup_iff'.1 h.1, h.2⟩

noncomputable def mk (M : Mt) (h : IsSU M) : SUc :=
  ⟨M, mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 h.1, h.2⟩⟩

theorem measurableEmbedding_val : MeasurableEmbedding (Subtype.val : SUc → Mt) := by
  have c : IsClosedEmbedding (Subtype.val : SUc → Mt) :=
    (continuous_subtype_val.isClosedEmbedding Subtype.val_injective)
  exact c.measurableEmbedding

/-- Extension of a function on `SU(N)` to all matrices. -/
noncomputable def ext (g : SUc → ℝ) : Mt → ℝ := Function.extend Subtype.val g 0

theorem ext_val (g : SUc → ℝ) (U : SUc) : ext g (U : Mt) = g U :=
  Subtype.val_injective.extend_apply _ _ _

theorem measurable_ext {g : SUc → ℝ} (hg : Measurable g) : Measurable (ext g) :=
  measurableEmbedding_val.measurable_extend hg measurable_const

/-- Lipschitz class on `SU(N)`. -/
def LipS (L : ℝ) (g : SUc → ℝ) : Prop := Lip L (ext g)

theorem lip_restrict {L : ℝ} {F : Mt → ℝ} (h : Lip L F) :
    LipS L (fun U : SUc => F (U : Mt)) := by
  intro U hU X hX
  have h1 : IsSU (exp X * U) := isSU_mul (isSU_exp hX) hU
  have a := ext_val (fun V : SUc => F (V : Mt)) (mk _ h1)
  have b := ext_val (fun V : SUc => F (V : Mt)) (mk _ hU)
  change ext (fun V : SUc => F (V : Mt)) (exp X * U) = F (exp X * U) at a
  change ext (fun V : SUc => F (V : Mt)) U = F U at b
  rw [a, b]
  exact h U hU X hX

/-- The weight of the single-link measure. -/
noncomputable def wt (H : Mt) (U : SUc) : ℝ := Real.exp ((trace (H * (U : Mt))).re)

/-- The single-link Gibbs average. -/
noncomputable def mu (H : Mt) (f : SUc → ℝ) : ℝ :=
  (∫ U, f U * wt H U ∂haarSU3) / ∫ U, wt H U ∂haarSU3

theorem cont_pot_val (H : Mt) : Continuous (fun U : SUc => pot H (U : Mt)) :=
  (cont_pot H).comp continuous_subtype_val

theorem wt_eq (H : Mt) (U : SUc) : wt H U = Real.exp (pot H U) * Real.exp (pot H U) := by
  rw [← Real.exp_add]; unfold wt pot; rw [add_halves]

/-- Normalisation of the step kernel. -/
noncomputable def Dk (σ : ℝ) (H : Mt) (U : SUc) : ℝ :=
  ∫ y, Real.exp (psi σ H (U : Mt) y) * YM.Tilt.w y

/-- Density of the invariant measure of the step. -/
noncomputable def rho (σ : ℝ) (H : Mt) (U : SUc) : ℝ := wt H U * Dk σ H U

section
variable (σ : ℝ) (H : Mt)

theorem psi_bound (hσ0 : 0 ≤ σ) (U : SUc) (y : E (Fin Rank.n)) :
    |psi σ H (U : Mt) y| ≤ ‖H‖ * σ * ‖y‖ := by
  refine (abs_pot_le _ _).trans ?_
  have h := norm_pt_sub σ hσ0 (U : Mt) (isSU_val U) y
  have := mul_le_mul_of_nonneg_left h (norm_nonneg H)
  have z : 0 ≤ ‖H‖ * ‖pt σ (U : Mt) y - U‖ := by positivity
  rw [mul_assoc]; linarith

theorem cont_pt2 : Continuous (fun p : SUc × E (Fin Rank.n) => pt σ (p.1 : Mt) p.2) := by
  have h : Continuous (exp : Mt → Mt) := exp_continuous
  exact (h.comp ((cont_eta.comp continuous_snd).const_smul σ)).mul
    (continuous_subtype_val.comp continuous_fst)

theorem cont_psi2 : Continuous (fun p : SUc × E (Fin Rank.n) => psi σ H (p.1 : Mt) p.2) :=
  (cont_pot H).comp ((cont_pt2 σ).sub (continuous_subtype_val.comp continuous_fst))

theorem meas_psi (U : SUc) : Measurable (psi σ H (U : Mt)) :=
  ((cont_pot H).comp ((cont_pt σ (U : Mt)).sub continuous_const)).measurable

theorem Dk_bounds (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (U : SUc) :
    YM.Tilt.J (E (Fin Rank.n)) (-‖H‖) ≤ Dk σ H U ∧
      Dk σ H U ≤ YM.Tilt.J (E (Fin Rank.n)) ‖H‖ := by
  have pb := psi_bound σ H hσ0 U
  refine ⟨YM.Tilt.D_ge (norm_nonneg H) hσ0 hσ1 (meas_psi σ H U) pb, ?_⟩
  have h := (YM.Tilt.tilt_int (norm_nonneg H) hσ0 hσ1 (meas_psi σ H U) pb (fun _ => 1) 1 0
    zero_le_one measurable_const (fun y => by simp)).2
  simp only [one_mul, zero_add] at h
  exact (le_abs_self _).trans h

theorem Dk_close (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (U : SUc) :
    |Dk σ H U - YM.Tilt.J (E (Fin Rank.n)) 0|
      ≤ σ * (‖H‖ * YM.Tilt.J (E (Fin Rank.n)) (‖H‖ + 1)
        + YM.Tilt.J (E (Fin Rank.n)) 0 * 0) := by
  have pb := psi_bound σ H hσ0 U
  have i1 := (YM.Tilt.tilt_int (norm_nonneg H) hσ0 hσ1 (meas_psi σ H U) pb (fun _ => 1) 1 0
    zero_le_one measurable_const (fun y => by simp)).1
  simp only [one_mul] at i1
  have i0 : Integrable (fun y : E (Fin Rank.n) => YM.Tilt.w y) := by
    simpa using YM.Tilt.integrable_J (E := E (Fin Rank.n)) 0
  have z : YM.Tilt.J (E (Fin Rank.n)) 0 = ∫ y : E (Fin Rank.n), YM.Tilt.w y := by
    simp [YM.Tilt.J]
  have key : ∀ y : E (Fin Rank.n), |Real.exp (psi σ H (U : Mt) y) - 1|
      ≤ (‖H‖ * σ) * Real.exp ((‖H‖ + 1) * ‖y‖) := by
    intro y
    set p := psi σ H (U : Mt) y with hp
    have e1 : |Real.exp p - 1| ≤ |p| * Real.exp |p| := by
      have a2 := Real.add_one_le_exp p
      have a3 : Real.exp p * Real.exp (-p) = 1 := by rw [← Real.exp_add]; simp
      have a1 := Real.add_one_le_exp (-p)
      have a4 := Real.exp_pos p
      have a5 : Real.exp p - 1 ≤ p * Real.exp p := by nlinarith
      rcases le_total 0 p with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]; exact a5
      · have a6 : Real.exp p ≤ 1 := Real.exp_le_one_iff.2 h0
        have a7 : (1:ℝ) ≤ Real.exp |p| := Real.one_le_exp (abs_nonneg _)
        rw [abs_of_nonpos (by linarith : Real.exp p - 1 ≤ 0)]
        have := mul_le_mul_of_nonneg_left a7 (abs_nonneg p)
        rw [abs_of_nonpos h0] at this ⊢
        linarith
    have pb' : |p| ≤ ‖H‖ * ‖y‖ := by
      refine (pb y).trans ?_
      have := mul_le_mul_of_nonneg_left hσ1 (norm_nonneg H)
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)
    have e3 : ‖y‖ ≤ Real.exp ‖y‖ := by have := Real.add_one_le_exp ‖y‖; linarith
    have e4 : Real.exp ((‖H‖ + 1) * ‖y‖) = Real.exp ‖y‖ * Real.exp (‖H‖ * ‖y‖) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e4]
    refine e1.trans ((mul_le_mul (pb y) (Real.exp_le_exp.2 pb') (Real.exp_pos _).le
      (by positivity)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e3 (Real.exp_pos _).le)
      (mul_nonneg (norm_nonneg H) hσ0)
  have e : Dk σ H U - YM.Tilt.J (E (Fin Rank.n)) 0
      = ∫ y, (Real.exp (psi σ H (U : Mt) y) - 1) * YM.Tilt.w y := by
    rw [z, Dk, ← integral_sub i1 i0]; congr 1; funext y; ring
  rw [e, mul_zero, add_zero]
  refine ((YM.Tilt.bound_int _ (‖H‖ * σ) (‖H‖ + 1)
    ((meas_psi σ H U).exp.sub_const 1) key).2).trans (le_of_eq (by ring))

theorem meas_Dk : Measurable (Dk σ H) := by
  have c : Continuous (fun p : SUc × E (Fin Rank.n) =>
      Real.exp (psi σ H (p.1 : Mt) p.2) * YM.Tilt.w p.2) :=
    (Real.continuous_exp.comp (cont_psi2 σ H)).mul (YM.Tilt.cont_w.comp continuous_snd)
  exact (c.measurable.stronglyMeasurable.integral_prod_right').measurable

end

/-- Bounded measurable functions integrate against the Haar probability. -/
theorem int_bdd (f : SUc → ℝ) (hf : Measurable f) (C : ℝ) (h : ∀ U, |f U| ≤ C) :
    Integrable f haarSU3 :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall h)

theorem bdd_pot (H : Mt) : ∃ B : ℝ, ∀ U : SUc, |pot H (U : Mt)| ≤ B := by
  refine ⟨‖H‖ * ‖(1 : Mt)‖ / 2, fun U => (abs_pot_le _ _).trans ?_⟩
  have e : ‖(U : Mt)‖ = ‖(1 : Mt)‖ := by
    have := norm_unitary_left (isSU_val U) (1 : Mt)
    rwa [Matrix.mul_one] at this
  rw [e]

theorem bdd_wt (H : Mt) : ∃ B : ℝ, 0 ≤ B ∧ ∀ U : SUc, wt H U ≤ B := by
  obtain ⟨B, hB⟩ := bdd_pot H
  refine ⟨Real.exp B * Real.exp B, by positivity, fun U => ?_⟩
  rw [wt_eq]
  have := Real.exp_le_exp.2 ((le_abs_self _).trans (hB U))
  exact mul_le_mul this this (Real.exp_pos _).le (Real.exp_pos _).le

theorem meas_wt (H : Mt) : Measurable (wt H) := by
  have e : wt H = fun U : SUc => Real.exp (pot H (U : Mt)) * Real.exp (pot H (U : Mt)) :=
    funext (wt_eq H)
  rw [e]
  exact (cont_pot_val H).measurable.exp.mul (cont_pot_val H).measurable.exp

theorem int_wt (H : Mt) (f : SUc → ℝ) (hf : Measurable f) (C : ℝ) (h : ∀ U, |f U| ≤ C) :
    Integrable (fun U => f U * wt H U) haarSU3 := by
  obtain ⟨B, B0, hB⟩ := bdd_wt H
  refine int_bdd _ (hf.mul (meas_wt H)) (C * B) fun U => ?_
  rw [abs_mul, abs_of_pos (show 0 < wt H U from Real.exp_pos _)]
  exact mul_le_mul (h U) (hB U) (Real.exp_pos _).le ((abs_nonneg _).trans (h U))

theorem int_rho (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (H : Mt) (f : SUc → ℝ) (hf : Measurable f)
    (C : ℝ) (h : ∀ U, |f U| ≤ C) : Integrable (fun U => f U * rho σ H U) haarSU3 := by
  have := int_wt H (fun U => f U * Dk σ H U) (hf.mul (meas_Dk σ H))
    (C * YM.Tilt.J (E (Fin Rank.n)) ‖H‖) fun U => by
      have b := Dk_bounds σ H hσ0 hσ1 U
      have p : 0 ≤ Dk σ H U := (YM.Tilt.J_pos _).le.trans b.1
      rw [abs_mul, abs_of_nonneg p]
      exact mul_le_mul (h U) b.2 p ((abs_nonneg _).trans (h U))
  refine this.congr (Filter.Eventually.of_forall fun U => ?_)
  unfold rho; ring

theorem pos_int (g : SUc → ℝ) (hi : Integrable g haarSU3) (hp : ∀ U, 0 < g U) :
    0 < ∫ U, g U ∂haarSU3 := by
  rw [integral_pos_iff_support_of_nonneg (fun U => (hp U).le) hi]
  have : Function.support g = Set.univ := Set.eq_univ_of_forall fun U => (hp U).ne'
  rw [this, measure_univ]
  exact one_pos

theorem rho_pos (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (H : Mt) (U : SUc) : 0 < rho σ H U :=
  mul_pos (Real.exp_pos _) ((YM.Tilt.J_pos _).trans_le (Dk_bounds σ H hσ0 hσ1 U).1)

theorem Zrho_pos (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (H : Mt) :
    0 < ∫ U, rho σ H U ∂haarSU3 := by
  refine pos_int _ ?_ (rho_pos σ hσ0 hσ1 H)
  simpa using int_rho σ hσ0 hσ1 H (fun _ => 1) measurable_const 1 (by simp)

/-- The invariant probability measure of the step. -/
noncomputable def nu (σ : ℝ) (H : Mt) : Measure SUc :=
  (ENNReal.ofReal (∫ U, rho σ H U ∂haarSU3))⁻¹ •
    haarSU3.withDensity (fun U => ENNReal.ofReal (rho σ H U))

theorem meas_rho (σ : ℝ) (H : Mt) : Measurable (rho σ H) := (meas_wt H).mul (meas_Dk σ H)

theorem integral_nu (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (H : Mt) (f : SUc → ℝ) :
    ∫ U, f U ∂(nu σ H) = (∫ U, f U * rho σ H U ∂haarSU3) / ∫ U, rho σ H U ∂haarSU3 := by
  have Z := Zrho_pos σ hσ0 hσ1 H
  unfold nu
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal Z.le,
    integral_withDensity_eq_integral_toReal_smul (meas_rho σ H).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [ENNReal.toReal_ofReal (rho_pos σ hσ0 hσ1 H U).le, smul_eq_mul, mul_comm]

theorem prob_nu (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (H : Mt) : IsProbabilityMeasure (nu σ H) := by
  have Z := Zrho_pos σ hσ0 hσ1 H
  have i : Integrable (rho σ H) haarSU3 := by
    simpa using int_rho σ hσ0 hσ1 H (fun _ => 1) measurable_const 1 (by simp)
  refine ⟨?_⟩
  unfold nu
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal i
      (Filter.Eventually.of_forall fun U => (rho_pos σ hσ0 hσ1 H U).le), smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using Z) ENNReal.ofReal_ne_top

/-- The step as an operator on functions on `SU(N)`. -/
noncomputable def PS (σ : ℝ) (H : Mt) (g : SUc → ℝ) (U : SUc) : ℝ := P σ H (ext g) (U : Mt)

theorem meas_PS (σ : ℝ) (H : Mt) {g : SUc → ℝ} (hg : Measurable g) : Measurable (PS σ H g) :=
  (measurable_P σ H (ext g) (measurable_ext hg)).comp continuous_subtype_val.measurable

noncomputable def act (σ : ℝ) (y : E (Fin Rank.n)) : SUc :=
  mk (exp (σ • eta y)) (isSU_exp (isSu_smul (eta_isSu y) σ))

theorem act_val (σ : ℝ) (y : E (Fin Rank.n)) (U : SUc) :
    ((act σ y * U : SUc) : Mt) = pt σ (U : Mt) y := rfl

theorem act_neg (σ : ℝ) (y : E (Fin Rank.n)) : act σ (-y) * act σ y = 1 := by
  apply Subtype.ext
  change exp (σ • eta (-y)) * exp (σ • eta y) = 1
  have e : eta (-y) = -eta y := by
    have := eta_smul (n := Fin Rank.n) (-1) y
    simpa using this
  rw [e, smul_neg, ← Matrix.exp_add_of_commute (-(σ • eta y)) (σ • eta y)
    ((Commute.refl (σ • eta y)).neg_left), neg_add_cancel, NormedSpace.exp_zero]

theorem act_neg' (σ : ℝ) (y : E (Fin Rank.n)) : act σ y * act σ (-y) = 1 := by
  have := act_neg σ (-y)
  rwa [neg_neg] at this

theorem PS_eq (σ : ℝ) (H : Mt) (g : SUc → ℝ) (U : SUc) :
    PS σ H g U * rho σ H U
      = ∫ y, g (act σ y * U) * (Real.exp (pot H ((act σ y * U : SUc) : Mt))
          * Real.exp (pot H (U : Mt))) * YM.Tilt.w y := by
  have split : ∀ y, Real.exp (psi σ H (U : Mt) y)
      = Real.exp (pot H (pt σ (U : Mt) y)) * (Real.exp (pot H (U : Mt)))⁻¹ := by
    intro y
    have e : psi σ H (U : Mt) y = pot H (pt σ (U : Mt) y) - pot H (U : Mt) := by
      have := pot_add H (pt σ (U : Mt) y - U) U
      rw [sub_add_cancel] at this
      unfold psi; linarith
    rw [e, Real.exp_sub, div_eq_mul_inv]
  have D0 : 0 < ∫ y, Real.exp (psi σ H (U : Mt) y) * YM.Tilt.w y := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := 0) ?_ ?_ (fun y => ?_) ?_
    · exact (Real.continuous_exp.comp ((cont_pot H).comp ((cont_pt σ (U : Mt)).sub
        continuous_const))).mul YM.Tilt.cont_w
    · have h : Integrable (fun y => (1:ℝ) * Real.exp (psi σ H (U : Mt) y) * YM.Tilt.w y) := by
        refine (YM.Tilt.bound_int (fun y => 1 * Real.exp (psi σ H (U : Mt) y)) 1 (‖H‖ * |σ|)
          ((meas_psi σ H U).exp.const_mul 1) fun y => ?_).1
        rw [one_mul, one_mul, Real.abs_exp, Real.exp_le_exp]
        refine (le_abs_self _).trans ((abs_pot_le _ _).trans ?_)
        have e : pt σ (U : Mt) y - U = (exp (σ • eta y) - 1) * (U : Mt) := by
          rw [Matrix.sub_mul, Matrix.one_mul]; rfl
        have b : ‖pt σ (U : Mt) y - U‖ ≤ |σ| * ‖y‖ := by
          rw [e, norm_unitary_right (isSU_val U)]
          refine (YM.Curv.exp_sub_one_le _ (isSu_smul (eta_isSu y) σ).1).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_eta_le y) (abs_nonneg _)
        have := mul_le_mul_of_nonneg_left b (norm_nonneg H)
        have z : 0 ≤ ‖H‖ * ‖pt σ (U : Mt) y - U‖ := by positivity
        rw [mul_assoc]; linarith
      simpa using h
    · exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    · exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have num : ∀ y, ext g (pt σ (U : Mt) y) = g (act σ y * U) := fun y => by
    rw [← act_val, ext_val]
  unfold PS P YM.Tilt.T rho Dk
  have alg : ∀ N D F : ℝ, D ≠ 0 → N / D * (F * D) = N * F := fun N D F h => by
    field_simp
  rw [wt_eq, alg _ _ _ D0.ne']
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [num, split, act_val]
  have := (Real.exp_pos (pot H (U : Mt))).ne'
  field_simp

/-- Reversibility: `nu` is invariant under the step. -/
theorem invariant (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (H : Mt) (g : SUc → ℝ) (gm : Measurable g)
    (C : ℝ) (gb : ∀ U, |g U| ≤ C) : ∫ U, PS σ H g U ∂(nu σ H) = ∫ U, g U ∂(nu σ H) := by
  rw [integral_nu σ hσ0 hσ1, integral_nu σ hσ0 hσ1]
  congr 1
  set V : SUc → ℝ := fun U => Real.exp (pot H (U : Mt)) with hV
  have Vc : Continuous V := Real.continuous_exp.comp (cont_pot_val H)
  obtain ⟨B, hB⟩ := bdd_pot H
  have Vb : ∀ U, V U ≤ Real.exp B := fun U => Real.exp_le_exp.2 ((le_abs_self _).trans (hB U))
  have C0 : 0 ≤ C := (abs_nonneg _).trans (gb 1)
  have iw : Integrable (fun y : E (Fin Rank.n) => YM.Tilt.w y) := by
    simpa using YM.Tilt.integrable_J (E := E (Fin Rank.n)) 0
  have actc : Continuous (fun p : SUc × E (Fin Rank.n) => act σ p.2 * p.1) :=
    Continuous.subtype_mk (cont_pt2 σ) _
  -- integrability on the product
  have prod : ∀ F : SUc × E (Fin Rank.n) → ℝ, Measurable F →
      (∀ p, |F p| ≤ C * Real.exp B * Real.exp B * YM.Tilt.w p.2) →
      Integrable F (haarSU3.prod volume) := by
    intro F Fm Fb
    have dom : Integrable (fun p : SUc × E (Fin Rank.n) =>
        (C * Real.exp B * Real.exp B) * YM.Tilt.w p.2) (haarSU3.prod volume) :=
      (iw.comp_snd haarSU3).const_mul _
    exact Integrable.mono' dom Fm.aestronglyMeasurable (Filter.Eventually.of_forall Fb)
  have bound : ∀ (a b c : ℝ) (y : E (Fin Rank.n)), |a| ≤ C → 0 ≤ b → b ≤ Real.exp B → 0 ≤ c →
      c ≤ Real.exp B → |a * (b * c) * YM.Tilt.w y| ≤ C * Real.exp B * Real.exp B * YM.Tilt.w y := by
    intro a b c y ha b0 b1 c0 c1
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg b0 c0),
      abs_of_pos (show 0 < YM.Tilt.w y from Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [mul_assoc C]
    exact mul_le_mul ha (mul_le_mul b1 c1 c0 (Real.exp_pos _).le) (mul_nonneg b0 c0) C0
  set F1 : SUc × E (Fin Rank.n) → ℝ := fun p =>
    g (act σ p.2 * p.1) * (V (act σ p.2 * p.1) * V p.1) * YM.Tilt.w p.2 with hF1
  set F2 : SUc × E (Fin Rank.n) → ℝ := fun p =>
    g p.1 * (V p.1 * V (act σ p.2 * p.1)) * YM.Tilt.w p.2 with hF2
  have wm : Measurable (fun p : SUc × E (Fin Rank.n) => YM.Tilt.w p.2) :=
    (YM.Tilt.cont_w.comp continuous_snd).measurable
  have i1 : Integrable F1 (haarSU3.prod volume) := by
    refine prod F1 (((gm.comp actc.measurable).mul
      ((Vc.comp actc).measurable.mul (Vc.comp continuous_fst).measurable)).mul wm) fun p => ?_
    exact bound _ _ _ _ (gb _) (Real.exp_pos _).le (Vb _) (Real.exp_pos _).le (Vb _)
  have i2 : Integrable F2 (haarSU3.prod volume) := by
    refine prod F2 (((gm.comp measurable_fst).mul
      ((Vc.comp continuous_fst).measurable.mul (Vc.comp actc).measurable)).mul wm) fun p => ?_
    exact bound _ _ _ _ (gb _) (Real.exp_pos _).le (Vb _) (Real.exp_pos _).le (Vb _)
  have lhs : ∫ U, PS σ H g U * rho σ H U ∂haarSU3 = ∫ p, F1 p ∂(haarSU3.prod volume) := by
    rw [integral_prod _ i1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    exact PS_eq σ H g U
  have rhs : ∫ U, g U * rho σ H U ∂haarSU3 = ∫ p, F2 p ∂(haarSU3.prod volume) := by
    rw [integral_prod _ i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    have h := PS_eq σ H (fun _ => (1:ℝ)) U
    have one : PS σ H (fun _ => (1:ℝ)) U * rho σ H U = rho σ H U := by
      have r : rho σ H U = wt H U * Dk σ H U := rfl
      have p1 : PS σ H (fun _ => (1:ℝ)) U = 1 := by
        have D0 : 0 < Dk σ H U :=
          (YM.Tilt.J_pos _).trans_le (Dk_bounds σ H hσ0 hσ1 U).1
        unfold PS P YM.Tilt.T
        have e : ∀ y, ext (fun _ => (1:ℝ)) (pt σ (U : Mt) y) = 1 := fun y => by
          rw [← act_val, ext_val]
        simp only [e, one_mul]
        exact div_self D0.ne'
      rw [p1, one_mul]
    rw [one] at h
    rw [h, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hF2, hV]; ring
  rw [lhs, rhs, integral_prod_symm _ i1, integral_prod_symm _ i2]
  rw [← integral_neg_eq_self (fun y => ∫ U, F2 (U, y) ∂haarSU3) volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have shift := integral_mul_left_eq_self (μ := haarSU3)
    (fun U => F2 (U, -y)) (act σ y)
  rw [← shift]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have w : YM.Tilt.w (-y) = YM.Tilt.w y := by unfold YM.Tilt.w; rw [norm_neg]
  simp only [hF1, hF2, ← mul_assoc (act σ (-y)), act_neg, one_mul, w]

end YM.Step

#print axioms YM.Step.invariant
