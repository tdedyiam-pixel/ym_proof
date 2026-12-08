import Mathlib

open MeasureTheory Real Set

namespace YM.SUNLink

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure Bdd (f : Ω → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ C, ∀ x, |f x| ≤ C

lemma Bdd.integrable {f : Ω → ℝ} (hf : Bdd f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.bound
  exact Integrable.of_bound hf.meas.aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hC x)

lemma Bdd.const (c : ℝ) : Bdd (fun _ : Ω => c) :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma Bdd.add {f g : Ω → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x + g x) := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  exact ⟨hf.meas.add hg.meas, C + D,
    fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

lemma Bdd.sub {f g : Ω → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x - g x) := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  exact ⟨hf.meas.sub hg.meas, C + D,
    fun x => (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩

lemma Bdd.mul {f g : Ω → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  refine ⟨hf.meas.mul hg.meas, C * D, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

lemma Bdd.exp {f : Ω → ℝ} (hf : Bdd f) : Bdd (fun x => Real.exp (f x)) := by
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨hf.meas.exp, Real.exp C, fun x => ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (hC x))

lemma hasDerivAt_tilt {a u w : Ω → ℝ} (ha : Bdd a) (hu : Bdd u) (hw : Bdd w) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, a x * Real.exp (u x + s * w x) ∂μ)
      (∫ x, a x * (Real.exp (u x + s₀ * w x) * w x) ∂μ) s₀ := by
  obtain ⟨A, hA⟩ := ha.bound
  obtain ⟨U, hU⟩ := hu.bound
  obtain ⟨W, hW⟩ := hw.bound
  have he : ∀ s : ℝ, Bdd (fun x => Real.exp (u x + s * w x)) :=
    fun s => (hu.add ((Bdd.const s).mul hw)).exp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := s₀) (s := Metric.ball s₀ 1)
    (F := fun s x => a x * Real.exp (u x + s * w x))
    (F' := fun s x => a x * (Real.exp (u x + s * w x) * w x))
    (bound := fun _ => A * (Real.exp (U + (|s₀| + 1) * W) * W))
    (Metric.ball_mem_nhds _ one_pos)
    (Filter.Eventually.of_forall fun s => (ha.mul (he s)).meas.aestronglyMeasurable)
    (ha.mul (he s₀)).integrable
    (ha.mul ((he s₀).mul hw)).meas.aestronglyMeasurable
    (ae_of_all _ fun x s hs => ?_)
    (integrable_const _)
    (ae_of_all _ fun x s _ => ?_)).2
  · have hs' : |s| ≤ |s₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have := abs_sub_abs_le_abs_sub s s₀
      linarith
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA x)
    have hexp : Real.exp (u x + s * w x) ≤ Real.exp (U + (|s₀| + 1) * W) := by
      apply Real.exp_le_exp.2
      have h1 : s * w x ≤ (|s₀| + 1) * W := by
        calc s * w x ≤ |s * w x| := le_abs_self _
          _ = |s| * |w x| := abs_mul _ _
          _ ≤ (|s₀| + 1) * W :=
            mul_le_mul hs' (hW x) (abs_nonneg _) (by positivity)
      exact add_le_add ((le_abs_self _).trans (hU x)) h1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hA x) (mul_le_mul hexp (hW x) (abs_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hA0
  · have h : HasDerivAt (fun t : ℝ => u x + t * w x) (w x) s := by
      simpa using ((hasDerivAt_id s).mul_const (w x)).const_add (u x)
    exact h.exp.const_mul (a x)

/-- Mean of `f` under the measure proportional to `exp g · μ`. -/
noncomputable def tmean (μ : Measure Ω) (f g : Ω → ℝ) : ℝ :=
  (∫ x, f x * Real.exp (g x) ∂μ) / ∫ x, Real.exp (g x) ∂μ

lemma cov_bound {f w g : Ω → ℝ} (hf : Bdd f) (hw : Bdd w) (hg : Bdd g)
    (c M τ : ℝ) (hM : ∀ x, |f x - c| ≤ M) (hτ : 0 < τ)
    (h2 : ∫ x, w x ^ 2 * Real.exp (g x) ∂μ ≤ τ ^ 2 * ∫ x, Real.exp (g x) ∂μ) :
    |(∫ x, f x * (Real.exp (g x) * w x) ∂μ) * (∫ x, Real.exp (g x) ∂μ)
        - (∫ x, f x * Real.exp (g x) ∂μ) * (∫ x, Real.exp (g x) * w x ∂μ)|
      ≤ M * τ * (∫ x, Real.exp (g x) ∂μ) ^ 2 := by
  set Z := ∫ x, Real.exp (g x) ∂μ with hZdef
  set Nf := ∫ x, f x * Real.exp (g x) ∂μ with hNf
  set Nw := ∫ x, Real.exp (g x) * w x ∂μ with hNw
  set Nfw := ∫ x, f x * (Real.exp (g x) * w x) ∂μ with hNfw
  have he : Bdd (fun x => Real.exp (g x)) := hg.exp
  have hZ : 0 < Z := integral_exp_pos he.integrable
  set m := Nw / Z with hm
  have hmZ : m * Z = Nw := div_mul_cancel₀ _ hZ.ne'
  have M0 : 0 ≤ M := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hM x)
  have i1 : Integrable (fun x => f x * (Real.exp (g x) * w x)) μ :=
    (hf.mul (he.mul hw)).integrable
  have i2 : Integrable (fun x => f x * Real.exp (g x)) μ := (hf.mul he).integrable
  have i3 : Integrable (fun x => Real.exp (g x) * w x) μ := (he.mul hw).integrable
  have i4 : Integrable (fun x => Real.exp (g x)) μ := he.integrable
  have i5 : Integrable (fun x => w x ^ 2 * Real.exp (g x)) μ := by
    simpa [pow_two] using ((hw.mul hw).mul he).integrable (μ := μ)
  -- centred covariance
  have hcov : ∫ x, (f x - c) * (w x - m) * Real.exp (g x) ∂μ = Nfw - m * Nf := by
    have e : (fun x => (f x - c) * (w x - m) * Real.exp (g x)) =
        fun x => (f x * (Real.exp (g x) * w x) - m * (f x * Real.exp (g x)))
          - (c * (Real.exp (g x) * w x) - c * m * Real.exp (g x)) := by
      funext x; ring
    have j1 : Integrable
        (fun x => f x * (Real.exp (g x) * w x) - m * (f x * Real.exp (g x))) μ :=
      i1.sub (i2.const_mul m)
    have j2 : Integrable
        (fun x => c * (Real.exp (g x) * w x) - c * m * Real.exp (g x)) μ :=
      (i3.const_mul c).sub (i4.const_mul (c * m))
    rw [e, integral_sub j1 j2, integral_sub i1 (i2.const_mul m),
      integral_sub (i3.const_mul c) (i4.const_mul (c * m)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      ← hNfw, ← hNf, ← hNw, ← hZdef]
    linear_combination c * hmZ
  have hsq : ∫ x, (w x - m) ^ 2 * Real.exp (g x) ∂μ ≤ τ ^ 2 * Z := by
    have e : (fun x => (w x - m) ^ 2 * Real.exp (g x)) =
        fun x => (w x ^ 2 * Real.exp (g x) - 2 * m * (Real.exp (g x) * w x))
          + m ^ 2 * Real.exp (g x) := by
      funext x; ring
    have j1 : Integrable
        (fun x => w x ^ 2 * Real.exp (g x) - 2 * m * (Real.exp (g x) * w x)) μ :=
      i5.sub (i3.const_mul (2 * m))
    rw [e, integral_add j1 (i4.const_mul (m ^ 2)), integral_sub i5 (i3.const_mul (2 * m)),
      integral_const_mul, integral_const_mul, ← hNw, ← hZdef, ← hmZ]
    nlinarith [mul_nonneg (sq_nonneg m) hZ.le]
  have hsqB : Bdd (fun x => (w x - m) * (w x - m)) :=
    (hw.sub (Bdd.const m)).mul (hw.sub (Bdd.const m))
  have i6 : Integrable (fun x => (w x - m) ^ 2 * Real.exp (g x)) μ := by
    simpa [pow_two] using (hsqB.mul he).integrable (μ := μ)
  have i7 : Integrable (fun x => (f x - c) * (w x - m) * Real.exp (g x)) μ :=
    (((hf.sub (Bdd.const c)).mul (hw.sub (Bdd.const m))).mul he).integrable
  have j3 : Integrable (fun x => M * τ / 2 * Real.exp (g x)) μ := i4.const_mul _
  have j4 : Integrable (fun x => M / (2 * τ) * ((w x - m) ^ 2 * Real.exp (g x))) μ :=
    i6.const_mul _
  have hpt : ∀ x, |(f x - c) * (w x - m) * Real.exp (g x)| ≤
      M * τ / 2 * Real.exp (g x) + M / (2 * τ) * ((w x - m) ^ 2 * Real.exp (g x)) := by
    intro x
    have hy : |w x - m| ≤ τ / 2 + (w x - m) ^ 2 / (2 * τ) := by
      have e : τ / 2 + (w x - m) ^ 2 / (2 * τ) = (τ ^ 2 + (w x - m) ^ 2) / (2 * τ) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (|w x - m| - τ), sq_abs (w x - m)]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h3 : |f x - c| * |w x - m| ≤ M * (τ / 2 + (w x - m) ^ 2 / (2 * τ)) :=
      mul_le_mul (hM x) hy (abs_nonneg _) M0
    calc |f x - c| * |w x - m| * Real.exp (g x)
        ≤ M * (τ / 2 + (w x - m) ^ 2 / (2 * τ)) * Real.exp (g x) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = _ := by ring
  have hmain : |Nfw - m * Nf| ≤ M * τ * Z := by
    rw [← hcov]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono i7.abs (j3.add j4) hpt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add j3 j4, integral_const_mul, integral_const_mul, ← hZdef]
    have h4 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ M / (2 * τ) by positivity)
    have e : M / (2 * τ) * (τ ^ 2 * Z) = M * τ / 2 * Z := by
      field_simp
    linarith
  have e : Nfw * Z - Nf * Nw = (Nfw - m * Nf) * Z := by
    rw [← hmZ]; ring
  rw [e, abs_mul, abs_of_pos hZ]
  calc |Nfw - m * Nf| * Z ≤ M * τ * Z * Z := mul_le_mul_of_nonneg_right hmain hZ.le
    _ = M * τ * Z ^ 2 := by ring

/-- Single-link bound with no symmetry: it is enough that both fields have mean zero. -/
theorem tilt_bound_mean {f u w : Ω → ℝ} (hf : Bdd f) (hu : Bdd u) (hw : Bdd w)
    (hu0 : ∫ x, u x ∂μ = 0) (hw0 : ∫ x, w x ∂μ = 0)
    (c M R V : ℝ) (hM : ∀ x, |f x - c| ≤ M)
    (hR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, |u x + s * w x| ≤ R)
    (hV : ∫ x, w x ^ 2 ∂μ ≤ V) (hVpos : 0 < V) :
    |tmean μ f (fun x => u x + w x) - tmean μ f u| ≤ M * Real.sqrt (Real.exp R * V) := by
  set τ := Real.sqrt (Real.exp R * V) with hτdef
  have hpos : 0 < Real.exp R * V := mul_pos (Real.exp_pos R) hVpos
  have hτ : 0 < τ := Real.sqrt_pos.2 hpos
  have hτ2 : τ ^ 2 = Real.exp R * V := Real.sq_sqrt hpos.le
  have hg : ∀ s : ℝ, Bdd (fun x => u x + s * w x) :=
    fun s => hu.add ((Bdd.const s).mul hw)
  have hZ : ∀ s : ℝ, 0 < ∫ x, Real.exp (u x + s * w x) ∂μ :=
    fun s => integral_exp_pos (hg s).exp.integrable
  have hZ1 : ∀ s : ℝ, 1 ≤ ∫ x, Real.exp (u x + s * w x) ∂μ := by
    intro s
    have a : Integrable (fun x => u x + s * w x) μ := (hg s).integrable
    have b : Integrable (fun x => u x + s * w x + 1) μ := a.add (integrable_const 1)
    have h0 : ∫ x, (u x + s * w x + 1) ∂μ = 1 := by
      have i1 : Integrable (fun x => s * w x) μ := hw.integrable.const_mul s
      rw [integral_add a (integrable_const 1), integral_add hu.integrable i1,
        integral_const_mul, hu0, hw0]
      simp
    calc (1 : ℝ) = ∫ x, (u x + s * w x + 1) ∂μ := h0.symm
      _ ≤ ∫ x, Real.exp (u x + s * w x) ∂μ :=
        integral_mono b (hg s).exp.integrable fun x => Real.add_one_le_exp _
  have hww : Bdd (fun x => w x ^ 2) := by simpa only [pow_two] using hw.mul hw
  set N : ℝ → ℝ := fun s => ∫ x, f x * Real.exp (u x + s * w x) ∂μ with hN
  set Z : ℝ → ℝ := fun s => ∫ x, Real.exp (u x + s * w x) ∂μ with hZf
  have dN : ∀ s, HasDerivAt N (∫ x, f x * (Real.exp (u x + s * w x) * w x) ∂μ) s :=
    fun s => hasDerivAt_tilt hf hu hw s
  have dZ : ∀ s, HasDerivAt Z (∫ x, Real.exp (u x + s * w x) * w x ∂μ) s := by
    intro s
    have h := hasDerivAt_tilt (μ := μ) (Bdd.const (1 : ℝ)) hu hw s
    simpa only [one_mul] using h
  have key : ‖N 1 / Z 1 - N 0 / Z 0‖ ≤ M * τ := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun s => N s / Z s)
      (f' := fun s => ((∫ x, f x * (Real.exp (u x + s * w x) * w x) ∂μ) * Z s
        - N s * (∫ x, Real.exp (u x + s * w x) * w x ∂μ)) / Z s ^ 2)
      (fun s _ => ((dN s).div (dZ s) (hZ s).ne').hasDerivWithinAt) (fun s hs => ?_)
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have h2 : ∫ x, w x ^ 2 * Real.exp (u x + s * w x) ∂μ
        ≤ τ ^ 2 * ∫ x, Real.exp (u x + s * w x) ∂μ := by
      rw [hτ2]
      have step : ∫ x, w x ^ 2 * Real.exp (u x + s * w x) ∂μ
          ≤ Real.exp R * ∫ x, w x ^ 2 ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono (hww.mul (hg s).exp).integrable
          (hww.integrable.const_mul _) fun x => ?_
        calc w x ^ 2 * Real.exp (u x + s * w x) ≤ w x ^ 2 * Real.exp R :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.2 ((le_abs_self _).trans (hR s hs' x))) (sq_nonneg _)
          _ = Real.exp R * w x ^ 2 := mul_comm _ _
      calc ∫ x, w x ^ 2 * Real.exp (u x + s * w x) ∂μ
          ≤ Real.exp R * ∫ x, w x ^ 2 ∂μ := step
        _ ≤ Real.exp R * V := mul_le_mul_of_nonneg_left hV (Real.exp_pos R).le
        _ ≤ Real.exp R * V * ∫ x, Real.exp (u x + s * w x) ∂μ :=
          le_mul_of_one_le_right hpos.le (hZ1 s)
    have hc := cov_bound hf hw (hg s) c M τ hM hτ h2
    have hZ2 : 0 < Z s ^ 2 := pow_pos (hZ s) 2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hZ2, div_le_iff₀ hZ2]
    exact hc
  have e1 : tmean μ f (fun x => u x + w x) = N 1 / Z 1 := by
    simp only [tmean, hN, hZf, one_mul]
  have e0 : tmean μ f u = N 0 / Z 0 := by
    simp only [tmean, hN, hZf, zero_mul, add_zero]
  rw [e1, e0, ← Real.norm_eq_abs]
  exact key

end YM.SUNLink

/-! ### SU(N) for every N ≥ 2, so SU(3) is included -/

namespace YM.SUNLink

abbrev SUN (N : ℕ) := Matrix.specialUnitaryGroup (Fin N) ℂ

variable {N : ℕ}

noncomputable def trField (A : Matrix (Fin N) (Fin N) ℂ) (U : SUN N) : ℝ :=
  (Matrix.trace (A * U.1)).re / N

lemma meas_trace (A : Matrix (Fin N) (Fin N) ℂ) :
    Measurable (fun U : SUN N => Matrix.trace (A * U.1)) := by
  have m : ∀ i j : Fin N, Measurable (fun U : SUN N => U.1 i j) := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtype_coe)
  have e : (fun U : SUN N => Matrix.trace (A * U.1))
      = fun U => ∑ i, ∑ j, A i j * U.1 j i := by
    funext U
    simp [Matrix.trace, Matrix.mul_apply]
  rw [e]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (m j i).const_mul _

lemma norm_trace_le (A : Matrix (Fin N) (Fin N) ℂ) (U : SUN N) :
    ‖Matrix.trace (A * U.1)‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  have hU := (Matrix.mem_specialUnitaryGroup_iff.1 U.2).1
  have e : Matrix.trace (A * U.1) = ∑ i, ∑ j, A i j * U.1 j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (entry_norm_bound_of_unitary hU j i)

lemma bdd_trField (A : Matrix (Fin N) (Fin N) ℂ) : Bdd (trField A) := by
  refine ⟨(Complex.measurable_re.comp (meas_trace A)).div_const _,
    (∑ i, ∑ j, ‖A i j‖) / N, fun U => ?_⟩
  unfold trField
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    ((Complex.abs_re_le_norm _).trans (norm_trace_le A U)) (Nat.cast_nonneg _)

lemma trField_add (A H : Matrix (Fin N) (Fin N) ℂ) (U : SUN N) :
    trField (A + H) U = trField A U + trField H U := by
  unfold trField
  rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, add_div]

/-- The mean of a linear field vanishes: use a central element of SU(N). -/
lemma mean_trField (hN : 1 < N) (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (A : Matrix (Fin N) (Fin N) ℂ) :
    ∫ U, trField A U ∂μ = 0 := by
  have hN0 : N ≠ 0 := by omega
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I / N) with hz
  have hp : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N hN0
  have hz1 : z ≠ 1 := hp.ne_one hN
  have hnorm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hp.pow_eq_one hN0
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hnorm]
    simp
  have hmem : z • (1 : Matrix (Fin N) (Fin N) ℂ) ∈ SUN N := by
    refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩
    · rw [star_smul, star_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, hzz, one_smul]
    · rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hp.pow_eq_one]
  let g : SUN N := ⟨z • 1, hmem⟩
  set F : SUN N → ℂ := fun U => Matrix.trace (A * U.1) with hF
  have hint : Integrable F μ :=
    Integrable.of_bound (meas_trace A).aestronglyMeasurable (∑ i, ∑ j, ‖A i j‖)
      (ae_of_all _ fun U => norm_trace_le A U)
  have hrot : ∀ U : SUN N, F (g * U) = z * F U := by
    intro U
    have e : (g * U).1 = z • U.1 := by
      show (z • (1 : Matrix (Fin N) (Fin N) ℂ)) * U.1 = _
      rw [Matrix.smul_mul, Matrix.one_mul]
    simp only [hF]
    rw [e, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hshift : ∫ U, F (g * U) ∂μ = ∫ U, F U ∂μ := by
    have hm := measurePreserving_mul_left μ g
    have h := integral_map (μ := μ) (φ := fun U => g * U) hm.measurable.aemeasurable
      (f := F) (meas_trace A).aestronglyMeasurable
    rw [hm.map_eq] at h
    exact h.symm
  have h0 : ∫ U, F U ∂μ = 0 := by
    simp only [hrot, integral_const_mul] at hshift
    have : (z - 1) * ∫ U, F U ∂μ = 0 := by rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hz1)
  have hre := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hre
  rw [h0, Complex.zero_re] at hre
  have e : (fun U => trField A U) = fun U => (F U).re / N := rfl
  rw [e, integral_div, hre, zero_div]

/-- The SU(N) single-link influence bound, N ≥ 2. -/
theorem suN_link_bound (hN : 1 < N) (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (A H : Matrix (Fin N) (Fin N) ℂ) (f : SUN N → ℝ) (hf : Bdd f)
    (c M R V : ℝ) (hM : ∀ U, |f U - c| ≤ M)
    (hR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ U, |trField A U + s * trField H U| ≤ R)
    (hV : ∫ U, trField H U ^ 2 ∂μ ≤ V) (hVpos : 0 < V) :
    |tmean μ f (trField (A + H)) - tmean μ f (trField A)|
      ≤ M * Real.sqrt (Real.exp R * V) := by
  have e : trField (A + H) = fun U => trField A U + trField H U :=
    funext fun U => trField_add A H U
  rw [e]
  exact tilt_bound_mean hf (bdd_trField A) (bdd_trField H) (mean_trField hN μ A)
    (mean_trField hN μ H) c M R V hM hR hV hVpos

end YM.SUNLink


/-! ### The second moment on SU(N), N ≥ 3 -/

namespace YM.SUNLink

variable {N : ℕ}

lemma meas_ent (i j : Fin N) : Measurable (fun U : SUN N => U.1 i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtype_coe)

lemma norm_ent (U : SUN N) (i j : Fin N) : ‖U.1 i j‖ ≤ 1 :=
  entry_norm_bound_of_unitary (Matrix.mem_specialUnitaryGroup_iff.1 U.2).1 i j

lemma int_pair (μ : Measure (SUN N)) [IsProbabilityMeasure μ] (i j k l : Fin N) :
    Integrable (fun U : SUN N => U.1 i j * star (U.1 k l)) μ := by
  refine Integrable.of_bound
    ((meas_ent i j).mul (continuous_star.measurable.comp (meas_ent k l))).aestronglyMeasurable
    1 (ae_of_all _ fun U => ?_)
  rw [norm_mul, norm_star]
  exact mul_le_one₀ (norm_ent U i j) (norm_nonneg _) (norm_ent U k l)

lemma cshift (μ : Measure (SUN N)) [μ.IsMulLeftInvariant] (g : SUN N)
    (F : SUN N → ℂ) (hF : AEStronglyMeasurable F μ) :
    ∫ U, F (g * U) ∂μ = ∫ U, F U ∂μ := by
  have hm := measurePreserving_mul_left μ g
  have h := integral_map (μ := μ) (φ := fun U => g * U) hm.measurable.aemeasurable
    (f := F) (by rw [hm.map_eq]; exact hF)
  rw [hm.map_eq] at h
  exact h.symm

/-- A signed permutation matrix with determinant one. -/
def mono (σ : Equiv.Perm (Fin N)) (d : Fin N → ℂ) (hd : ∀ a, d a * star (d a) = 1)
    (hdet : ((Matrix.diagonal d).submatrix σ id).det = 1) : SUN N :=
  ⟨(Matrix.diagonal d).submatrix σ id, by
    refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 ?_, hdet⟩
    have hD : Matrix.diagonal d * star (Matrix.diagonal d) = 1 := by
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      have e : (fun a => d a * (star d) a) = fun _ => (1 : ℂ) := funext hd
      rw [e, Matrix.diagonal_one]
    ext a b
    have e : ((Matrix.diagonal d).submatrix σ id
        * star ((Matrix.diagonal d).submatrix σ id)) a b
        = (Matrix.diagonal d * star (Matrix.diagonal d)) (σ a) (σ b) := rfl
    rw [e, hD]
    simp [Matrix.one_apply, σ.injective.eq_iff]⟩

lemma mono_mul (σ : Equiv.Perm (Fin N)) (d : Fin N → ℂ) (hd hdet) (U : SUN N)
    (a j : Fin N) : (mono σ d hd hdet * U).1 a j = d (σ a) * U.1 (σ a) j := by
  show (Matrix.diagonal d * U.1) (σ a) j = _
  exact Matrix.diagonal_mul _ _ _ _

lemma prod_two (i m : Fin N) (h : i ≠ m) :
    ∏ a, (if a = i ∨ a = m then (-1 : ℂ) else 1) = 1 := by
  have e : ∀ a : Fin N, (if a = i ∨ a = m then (-1 : ℂ) else 1)
      = (if a = i then -1 else 1) * (if a = m then -1 else 1) := by
    intro a
    by_cases h1 : a = i
    · have h2 : a ≠ m := h1 ▸ h
      simp [h1, h]
    · by_cases h2 : a = m
      · simp [h2, h.symm]
      · simp [h1, h2]
  simp only [e, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  norm_num

lemma schur_rows (hN : 2 < N) (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (i j k l : Fin N) (hik : i ≠ k) :
    ∫ U, U.1 i j * star (U.1 k l) ∂μ = 0 := by
  have hm : ∃ m : Fin N, m ≠ i ∧ m ≠ k := by
    by_contra h
    have sub : (Finset.univ : Finset (Fin N)) ⊆ {i, k} := fun a _ => by
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases ha : a = i
      · exact Or.inl ha
      · exact Or.inr (by_contra fun hk => h ⟨a, ha, hk⟩)
    have c := (Finset.card_le_card sub).trans Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at c
    omega
  obtain ⟨m, hmi, hmk⟩ := hm
  set d : Fin N → ℂ := fun a => if a = i ∨ a = m then -1 else 1 with hd_def
  have hd : ∀ a, d a * star (d a) = 1 := by
    intro a
    simp only [hd_def]
    split_ifs <;> simp
  have hdet : ((Matrix.diagonal d).submatrix (1 : Equiv.Perm (Fin N)) id).det = 1 := by
    rw [Matrix.det_permute, Matrix.det_diagonal]
    simp only [hd_def, prod_two i m hmi.symm]
    simp
  set g := mono 1 d hd hdet with hg
  have s := cshift μ g (fun U => U.1 i j * star (U.1 k l))
    (int_pair μ i j k l).aestronglyMeasurable
  have di : d i = -1 := by simp [hd_def]
  have dk : d k = 1 := by simp [hd_def, hik.symm, hmk.symm]
  have e : ∀ U : SUN N, (g * U).1 i j * star ((g * U).1 k l)
      = -(U.1 i j * star (U.1 k l)) := by
    intro U
    rw [hg, mono_mul, mono_mul]
    simp only [Equiv.Perm.one_apply, di, dk]
    ring
  simp only [e, integral_neg] at s
  linear_combination (-1 / 2 : ℂ) * s

lemma schur_same (μ : Measure (SUN N)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (i k j l : Fin N) :
    ∫ U, U.1 i j * star (U.1 i l) ∂μ = ∫ U, U.1 k j * star (U.1 k l) ∂μ := by
  by_cases h : i = k
  · rw [h]
  set d : Fin N → ℂ := fun a => if a = i then -1 else 1 with hd_def
  have hd : ∀ a, d a * star (d a) = 1 := by
    intro a
    simp only [hd_def]
    split_ifs <;> simp
  have hdet : ((Matrix.diagonal d).submatrix (Equiv.swap i k) id).det = 1 := by
    rw [Matrix.det_permute, Matrix.det_diagonal, Equiv.Perm.sign_swap h]
    simp only [hd_def, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    simp
  set g := mono (Equiv.swap i k) d hd hdet with hg
  have s := cshift μ g (fun U => U.1 i j * star (U.1 i l))
    (int_pair μ i j i l).aestronglyMeasurable
  have dk : d k = 1 := by simp [hd_def, Ne.symm h]
  have e : ∀ U : SUN N, (g * U).1 i j * star ((g * U).1 i l)
      = U.1 k j * star (U.1 k l) := by
    intro U
    rw [hg, mono_mul, mono_mul]
    simp only [Equiv.swap_apply_left, dk, one_mul]
  simp only [e] at s
  exact s.symm

lemma schur (hN : 2 < N) (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (i j k l : Fin N) :
    ∫ U, U.1 i j * star (U.1 k l) ∂μ = if i = k ∧ j = l then (N : ℂ)⁻¹ else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  by_cases hik : i = k
  swap
  · rw [schur_rows hN μ i j k l hik, if_neg fun h => hik h.1]
  subst hik
  have col : ∀ U : SUN N, ∑ a, U.1 a j * star (U.1 a l) = if l = j then (1 : ℂ) else 0 := by
    intro U
    have h : star U.1 * U.1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 U.2).1
    have h2 := congrFun (congrFun h l) j
    rw [Matrix.mul_apply] at h2
    simp only [Matrix.star_apply, Matrix.one_apply] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have total : ∑ a, ∫ U, U.1 a j * star (U.1 a l) ∂μ = if l = j then (1 : ℂ) else 0 := by
    rw [← integral_finsetSum _ fun a _ => int_pair μ a j a l]
    simp only [col]
    simp
  have all : ∀ a, ∫ U, U.1 a j * star (U.1 a l) ∂μ
      = ∫ U, U.1 i j * star (U.1 i l) ∂μ := fun a => schur_same μ a i j l
  simp only [all, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at total
  by_cases hjl : j = l
  · rw [if_pos ⟨rfl, hjl⟩]
    rw [if_pos hjl.symm] at total
    exact (eq_inv_of_mul_eq_one_right total)
  · rw [if_neg fun h => hjl h.2]
    rw [if_neg (Ne.symm hjl)] at total
    exact (mul_eq_zero.1 total).resolve_left hN0

lemma abs_sq_moment (hN : 2 < N) (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (A : Matrix (Fin N) (Fin N) ℂ) :
    ∫ U, Matrix.trace (A * U.1) * star (Matrix.trace (A * U.1)) ∂μ
      = (((∑ i, ∑ j, Complex.normSq (A i j)) / N : ℝ) : ℂ) := by
  have hw : ∀ U : SUN N, Matrix.trace (A * U.1)
      = ∑ p : Fin N × Fin N, A p.1 p.2 * U.1 p.2 p.1 := by
    intro U
    rw [Fintype.sum_prod_type]
    simp [Matrix.trace, Matrix.mul_apply]
  have hpt : ∀ U : SUN N, Matrix.trace (A * U.1) * star (Matrix.trace (A * U.1))
      = ∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N,
          (A p.1 p.2 * star (A q.1 q.2)) * (U.1 p.2 p.1 * star (U.1 q.2 q.1)) := by
    intro U
    rw [hw, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [star_mul']
    ring
  have int : ∀ p q : Fin N × Fin N, Integrable (fun U : SUN N =>
      (A p.1 p.2 * star (A q.1 q.2)) * (U.1 p.2 p.1 * star (U.1 q.2 q.1))) μ :=
    fun p q => (int_pair μ _ _ _ _).const_mul _
  have inner : ∀ p : Fin N × Fin N,
      ∫ U, ∑ q : Fin N × Fin N,
        (A p.1 p.2 * star (A q.1 q.2)) * (U.1 p.2 p.1 * star (U.1 q.2 q.1)) ∂μ
      = A p.1 p.2 * star (A p.1 p.2) * (N : ℂ)⁻¹ := by
    intro p
    rw [integral_finsetSum _ fun q _ => int p q]
    have term : ∀ q : Fin N × Fin N,
        ∫ U, (A p.1 p.2 * star (A q.1 q.2)) * (U.1 p.2 p.1 * star (U.1 q.2 q.1)) ∂μ
        = if p = q then A p.1 p.2 * star (A q.1 q.2) * (N : ℂ)⁻¹ else 0 := by
      intro q
      rw [integral_const_mul, schur hN, mul_ite, mul_zero]
      exact if_congr ⟨fun h => Prod.ext h.2 h.1, fun h => h ▸ ⟨rfl, rfl⟩⟩ rfl rfl
    simp only [term, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [hpt]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => int p q]
  simp only [inner]
  rw [Fintype.sum_prod_type]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj]
  ring

lemma sq_moment_zero (hN : 2 < N) (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (A : Matrix (Fin N) (Fin N) ℂ) :
    ∫ U, Matrix.trace (A * U.1) ^ 2 ∂μ = 0 := by
  have hN0 : N ≠ 0 := by omega
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I / N) with hz
  have hp : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N hN0
  have hz2 : z ^ 2 ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by omega) hN
  have hnorm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hp.pow_eq_one hN0
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hnorm]
    simp
  have hmem : z • (1 : Matrix (Fin N) (Fin N) ℂ) ∈ SUN N := by
    refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩
    · rw [star_smul, star_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, hzz, one_smul]
    · rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hp.pow_eq_one]
  let g : SUN N := ⟨z • 1, hmem⟩
  have hrot : ∀ U : SUN N, Matrix.trace (A * (g * U).1) ^ 2
      = z ^ 2 * Matrix.trace (A * U.1) ^ 2 := by
    intro U
    have e : (g * U).1 = z • U.1 := by
      show (z • (1 : Matrix (Fin N) (Fin N) ℂ)) * U.1 = _
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [e, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_pow]
  have s := cshift μ g (fun U => Matrix.trace (A * U.1) ^ 2)
    ((meas_trace A).pow_const 2).aestronglyMeasurable
  simp only [hrot, integral_const_mul] at s
  have : (z ^ 2 - 1) * ∫ U, Matrix.trace (A * U.1) ^ 2 ∂μ = 0 := by
    rw [sub_mul, one_mul, s, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hz2)

/-- Exact second moment of a linear field on SU(N), N ≥ 3. -/
theorem suN_moment (hN : 2 < N) (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (A : Matrix (Fin N) (Fin N) ℂ) :
    ∫ U, trField A U ^ 2 ∂μ
      = (∑ i, ∑ j, Complex.normSq (A i j)) / (2 * (N : ℝ) ^ 3) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set w : SUN N → ℂ := fun U => Matrix.trace (A * U.1) with hw
  have bound : ∀ U, ‖w U‖ ≤ ∑ i, ∑ j, ‖A i j‖ := fun U => norm_trace_le A U
  have C0 : (0 : ℝ) ≤ ∑ i, ∑ j, ‖A i j‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have i1 : Integrable (fun U => w U * star (w U)) μ := by
    refine Integrable.of_bound ((meas_trace A).mul
      (continuous_star.measurable.comp (meas_trace A))).aestronglyMeasurable
      ((∑ i, ∑ j, ‖A i j‖) * ∑ i, ∑ j, ‖A i j‖) (ae_of_all _ fun U => ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul (bound U) (bound U) (norm_nonneg _) C0
  have i2 : Integrable (fun U => w U ^ 2) μ := by
    refine Integrable.of_bound ((meas_trace A).pow_const 2).aestronglyMeasurable
      ((∑ i, ∑ j, ‖A i j‖) ^ 2) (ae_of_all _ fun U => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (bound U) 2
  have pt : ∀ U, trField A U ^ 2
      = ((w U * star (w U)).re + (w U ^ 2).re) / (2 * (N : ℝ) ^ 2) := by
    intro U
    have h : (w U).re ^ 2 = ((w U * star (w U)).re + (w U ^ 2).re) / 2 := by
      rw [Complex.star_def, sq (w U)]
      simp [Complex.mul_re]
      ring
    show ((w U).re / N) ^ 2 = _
    rw [div_pow, h]
    ring
  have r1 : ∫ U, (w U * star (w U)).re ∂μ = (∑ i, ∑ j, Complex.normSq (A i j)) / N := by
    have h := Complex.reCLM.integral_comp_comm i1
    simp only [Complex.reCLM_apply] at h
    rw [h]
    simp only [hw]
    rw [abs_sq_moment hN μ A, Complex.ofReal_re]
  have r2 : ∫ U, (w U ^ 2).re ∂μ = 0 := by
    have h := Complex.reCLM.integral_comp_comm i2
    simp only [Complex.reCLM_apply] at h
    rw [h]
    simp only [hw]
    rw [sq_moment_zero hN μ A, Complex.zero_re]
  have a : Integrable (fun U => (w U * star (w U)).re) μ := Complex.reCLM.integrable_comp i1
  have b : Integrable (fun U => (w U ^ 2).re) μ := Complex.reCLM.integrable_comp i2
  simp only [pt]
  rw [integral_div, integral_add a b, r1, r2]
  field_simp
  ring

/-- The SU(N) single-link bound with every constant explicit, N ≥ 3. -/
theorem suN_link_bound_explicit (hN : 2 < N) (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (A H : Matrix (Fin N) (Fin N) ℂ) (f : SUN N → ℝ) (hf : Bdd f)
    (c M R V : ℝ) (hM : ∀ U, |f U - c| ≤ M)
    (hR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ U, |trField A U + s * trField H U| ≤ R)
    (hV : (∑ i, ∑ j, Complex.normSq (H i j)) / (2 * (N : ℝ) ^ 3) ≤ V) (hVpos : 0 < V) :
    |tmean μ f (trField (A + H)) - tmean μ f (trField A)|
      ≤ M * Real.sqrt (Real.exp R * V) :=
  suN_link_bound (by omega) μ A H f hf c M R V hM hR
    ((suN_moment hN μ H).le.trans hV) hVpos

end YM.SUNLink

#print axioms YM.SUNLink.suN_link_bound_explicit
