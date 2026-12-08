import Mathlib
import YmProof.YM_Haar_SU2

open MeasureTheory Real Set

namespace YM.SL1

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

/-- Second moment under an odd tilt. -/
lemma odd_tilt {σ : Ω → Ω} (hσ : MeasurePreserving σ μ μ) {g w : Ω → ℝ}
    (hg : Bdd g) (hw : Bdd w) (hgo : ∀ x, g (σ x) = -g x) (hwo : ∀ x, w (σ x) = -w x)
    (R : ℝ) (hR : ∀ x, |g x| ≤ R) :
    (∫ x, w x ^ 2 * Real.exp (g x) ∂μ ≤ Real.cosh R * ∫ x, w x ^ 2 ∂μ) ∧
      1 ≤ ∫ x, Real.exp (g x) ∂μ := by
  have flip : ∀ F : Ω → ℝ, Measurable F → ∫ x, F (σ x) ∂μ = ∫ x, F x ∂μ := by
    intro F hF
    have h := integral_map (μ := μ) (f := F) hσ.measurable.aemeasurable
      hF.aestronglyMeasurable
    rw [hσ.map_eq] at h
    exact h.symm
  have hneg : Bdd (fun x => -g x) := by
    obtain ⟨C, hC⟩ := hg.bound
    exact ⟨hg.meas.neg, C, fun x => by rw [abs_neg]; exact hC x⟩
  have hww : Bdd (fun x => w x ^ 2) := by
    simpa [pow_two] using hw.mul hw
  have a1 : Integrable (fun x => w x ^ 2 * Real.exp (g x)) μ := (hww.mul hg.exp).integrable
  have a2 : Integrable (fun x => w x ^ 2 * Real.exp (-g x)) μ := (hww.mul hneg.exp).integrable
  have b1 : Integrable (fun x => Real.exp (g x)) μ := hg.exp.integrable
  have b2 : Integrable (fun x => Real.exp (-g x)) μ := hneg.exp.integrable
  have s1 : ∫ x, w x ^ 2 * Real.exp (-g x) ∂μ = ∫ x, w x ^ 2 * Real.exp (g x) ∂μ := by
    have h := flip (fun x => w x ^ 2 * Real.exp (g x)) (hww.mul hg.exp).meas
    simpa [hgo, hwo] using h
  have s2 : ∫ x, Real.exp (-g x) ∂μ = ∫ x, Real.exp (g x) ∂μ := by
    have h := flip (fun x => Real.exp (g x)) hg.exp.meas
    simpa [hgo] using h
  have hR0 : 0 ≤ R := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hR x)
  have hc : ∀ x, Real.cosh (g x) ≤ Real.cosh R := fun x =>
    Real.cosh_le_cosh.2 (by rw [abs_of_nonneg hR0]; exact hR x)
  constructor
  · have e : (fun x => w x ^ 2 * Real.cosh (g x)) =
        fun x => (w x ^ 2 * Real.exp (g x) + w x ^ 2 * Real.exp (-g x)) / 2 := by
      funext x; rw [Real.cosh_eq]; ring
    have key : ∫ x, w x ^ 2 * Real.cosh (g x) ∂μ = ∫ x, w x ^ 2 * Real.exp (g x) ∂μ := by
      rw [e, integral_div, integral_add a1 a2, s1]; ring
    have i : Integrable (fun x => w x ^ 2 * Real.cosh (g x)) μ := by
      rw [e]; exact (a1.add a2).div_const 2
    rw [← key, ← integral_const_mul]
    refine integral_mono i (hww.integrable.const_mul _) fun x => ?_
    calc w x ^ 2 * Real.cosh (g x) ≤ w x ^ 2 * Real.cosh R :=
          mul_le_mul_of_nonneg_left (hc x) (sq_nonneg _)
      _ = Real.cosh R * w x ^ 2 := mul_comm _ _
  · have e : (fun x => Real.cosh (g x)) =
        fun x => (Real.exp (g x) + Real.exp (-g x)) / 2 := by
      funext x; rw [Real.cosh_eq]
    have key : ∫ x, Real.cosh (g x) ∂μ = ∫ x, Real.exp (g x) ∂μ := by
      rw [e, integral_div, integral_add b1 b2, s2]; ring
    have i : Integrable (fun x => Real.cosh (g x)) μ := by
      rw [e]; exact (b1.add b2).div_const 2
    rw [← key]
    have h := integral_mono (integrable_const (1 : ℝ)) i fun x => Real.one_le_cosh (g x)
    simpa using h

/-- Single-link bound: changing the field from `u` to `u + w` moves the mean of `f`
by at most `M * sqrt (cosh R * V)`. -/
theorem tilt_bound {σ : Ω → Ω} (hσ : MeasurePreserving σ μ μ) {f u w : Ω → ℝ}
    (hf : Bdd f) (hu : Bdd u) (hw : Bdd w)
    (huo : ∀ x, u (σ x) = -u x) (hwo : ∀ x, w (σ x) = -w x)
    (c M R V : ℝ) (hM : ∀ x, |f x - c| ≤ M)
    (hR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, |u x + s * w x| ≤ R)
    (hV : ∫ x, w x ^ 2 ∂μ ≤ V) (hVpos : 0 < V) :
    |tmean μ f (fun x => u x + w x) - tmean μ f u| ≤ M * Real.sqrt (Real.cosh R * V) := by
  set τ := Real.sqrt (Real.cosh R * V) with hτdef
  have hpos : 0 < Real.cosh R * V := mul_pos (Real.cosh_pos R) hVpos
  have hτ : 0 < τ := Real.sqrt_pos.2 hpos
  have hτ2 : τ ^ 2 = Real.cosh R * V := Real.sq_sqrt hpos.le
  have hg : ∀ s : ℝ, Bdd (fun x => u x + s * w x) :=
    fun s => hu.add ((Bdd.const s).mul hw)
  have hZ : ∀ s : ℝ, 0 < ∫ x, Real.exp (u x + s * w x) ∂μ :=
    fun s => integral_exp_pos (hg s).exp.integrable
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
    have hodd := odd_tilt hσ (hg s) hw (fun x => by rw [huo, hwo]; ring) hwo R (hR s hs')
    have h2 : ∫ x, w x ^ 2 * Real.exp (u x + s * w x) ∂μ
        ≤ τ ^ 2 * ∫ x, Real.exp (u x + s * w x) ∂μ := by
      rw [hτ2]
      calc ∫ x, w x ^ 2 * Real.exp (u x + s * w x) ∂μ
          ≤ Real.cosh R * ∫ x, w x ^ 2 ∂μ := hodd.1
        _ ≤ Real.cosh R * V := mul_le_mul_of_nonneg_left hV (Real.cosh_pos R).le
        _ ≤ Real.cosh R * V * ∫ x, Real.exp (u x + s * w x) ∂μ :=
          le_mul_of_one_le_right hpos.le hodd.2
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

end YM.SL1


/-! ### The SU(2) single link -/

namespace YM.SL1

def negOne : SU2 :=
  ⟨-1, Matrix.mem_specialUnitaryGroup_iff.2
    ⟨Matrix.mem_unitaryGroup_iff.2 (by simp), by simp [Matrix.det_neg]⟩⟩

def qI : SU2 :=
  ⟨!![Complex.I, 0; 0, -Complex.I], Matrix.mem_specialUnitaryGroup_iff.2
    ⟨Matrix.mem_unitaryGroup_iff.2 (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]),
     by simp [Matrix.det_fin_two]⟩⟩

def qJ : SU2 :=
  ⟨!![0, 1; -1, 0], Matrix.mem_specialUnitaryGroup_iff.2
    ⟨Matrix.mem_unitaryGroup_iff.2 (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]),
     by simp [Matrix.det_fin_two]⟩⟩

def qK : SU2 :=
  ⟨!![0, Complex.I; Complex.I, 0], Matrix.mem_specialUnitaryGroup_iff.2
    ⟨Matrix.mem_unitaryGroup_iff.2 (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]),
     by simp [Matrix.det_fin_two]⟩⟩

lemma star_eq_adj (U : SU2) : star U.1 = Matrix.adjugate U.1 := by
  have h := Matrix.mem_specialUnitaryGroup_iff.1 U.2
  have h1 : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.1 h.1
  calc star U.1 = (Matrix.adjugate U.1 * U.1) * star U.1 := by
        rw [Matrix.adjugate_mul, h.2, one_smul, Matrix.one_mul]
    _ = Matrix.adjugate U.1 := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

lemma entry11 (U : SU2) : U.1 1 1 = star (U.1 0 0) := by
  have h := congrFun (congrFun (star_eq_adj U) 0) 0
  rw [Matrix.adjugate_fin_two] at h
  simpa [Matrix.star_apply] using h.symm

lemma entry10 (U : SU2) : U.1 1 0 = -star (U.1 0 1) := by
  have h := congrFun (congrFun (star_eq_adj U) 1) 0
  rw [Matrix.adjugate_fin_two] at h
  have h' : star (U.1 0 1) = -U.1 1 0 := by
    simpa [Matrix.star_apply] using h
  rw [h', neg_neg]

/-- The four real coordinates of a point of SU(2) = S³. -/
def co : Fin 4 → SU2 → ℝ :=
  ![fun U => (U.1 0 0).re, fun U => (U.1 0 0).im,
    fun U => (U.1 0 1).re, fun U => (U.1 0 1).im]

lemma co0 (U : SU2) : co 0 U = (U.1 0 0).re := rfl
lemma co1 (U : SU2) : co 1 U = (U.1 0 0).im := rfl
lemma co2 (U : SU2) : co 2 U = (U.1 0 1).re := rfl
lemma co3 (U : SU2) : co 3 U = (U.1 0 1).im := rfl

lemma sphere (U : SU2) :
    co 0 U * co 0 U + co 1 U * co 1 U + co 2 U * co 2 U + co 3 U * co 3 U = 1 := by
  have h := (Matrix.mem_specialUnitaryGroup_iff.1 U.2).2
  rw [Matrix.det_fin_two, entry11, entry10] at h
  have h' := congrArg Complex.re h
  simp [Complex.mul_re] at h'
  simp only [co0, co1, co2, co3]
  linarith

lemma meas_entry (i j : Fin 2) : Measurable (fun U : SU2 => U.1 i j) :=
  (continuous_subtype_val.matrix_elem i j).measurable

lemma bco (k : Fin 4) : Bdd (fun U => co k U) := by
  have hb : ∀ (k : Fin 4) (U : SU2), |co k U| ≤ 1 := by
    intro k U
    have h := sphere U
    have hk : co k U * co k U ≤ 1 := by
      have p0 := mul_self_nonneg (co 0 U)
      have p1 := mul_self_nonneg (co 1 U)
      have p2 := mul_self_nonneg (co 2 U)
      have p3 := mul_self_nonneg (co 3 U)
      fin_cases k <;> (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linarith
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hm : Measurable (fun U => co k U) := by
    fin_cases k
    exacts [Complex.measurable_re.comp (meas_entry 0 0),
      Complex.measurable_im.comp (meas_entry 0 0),
      Complex.measurable_re.comp (meas_entry 0 1),
      Complex.measurable_im.comp (meas_entry 0 1)]
  exact ⟨hm, 1, hb k⟩

lemma actI (U : SU2) : co 0 (qI * U) = -co 1 U ∧ co 1 (qI * U) = co 0 U ∧
    co 2 (qI * U) = -co 3 U ∧ co 3 (qI * U) = co 2 U := by
  have e00 : (qI * U).1 0 0 = Complex.I * U.1 0 0 := by
    show (qI.1 * U.1) 0 0 = _
    simp [qI, Matrix.mul_apply, Fin.sum_univ_two]
  have e01 : (qI * U).1 0 1 = Complex.I * U.1 0 1 := by
    show (qI.1 * U.1) 0 1 = _
    simp [qI, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [co0, co1, co2, co3, e00, e01, Complex.mul_re, Complex.mul_im]

lemma actJ (U : SU2) : co 0 (qJ * U) = -co 2 U ∧ co 1 (qJ * U) = co 3 U ∧
    co 2 (qJ * U) = co 0 U ∧ co 3 (qJ * U) = -co 1 U := by
  have e00 : (qJ * U).1 0 0 = -star (U.1 0 1) := by
    rw [← entry10]
    show (qJ.1 * U.1) 0 0 = _
    simp [qJ, Matrix.mul_apply, Fin.sum_univ_two]
  have e01 : (qJ * U).1 0 1 = star (U.1 0 0) := by
    rw [← entry11]
    show (qJ.1 * U.1) 0 1 = _
    simp [qJ, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [co0, co1, co2, co3, e00, e01]

lemma actK (U : SU2) : co 0 (qK * U) = -co 3 U ∧ co 1 (qK * U) = -co 2 U ∧
    co 2 (qK * U) = co 1 U ∧ co 3 (qK * U) = co 0 U := by
  have e00 : (qK * U).1 0 0 = Complex.I * -star (U.1 0 1) := by
    rw [← entry10]
    show (qK.1 * U.1) 0 0 = _
    simp [qK, Matrix.mul_apply, Fin.sum_univ_two]
  have e01 : (qK * U).1 0 1 = Complex.I * star (U.1 0 0) := by
    rw [← entry11]
    show (qK.1 * U.1) 0 1 = _
    simp [qK, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [co0, co1, co2, co3, e00, e01, Complex.mul_re, Complex.mul_im]

section Haar

variable (μ : Measure SU2) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

lemma shift (g : SU2) (F : SU2 → ℝ) (hF : Measurable F) :
    ∫ U, F (g * U) ∂μ = ∫ U, F U ∂μ := by
  have hp := measurePreserving_mul_left μ g
  have h := integral_map (μ := μ) (φ := fun U => g * U) hp.measurable.aemeasurable
    (f := F) hF.aestronglyMeasurable
  rw [hp.map_eq] at h
  exact h.symm

lemma cross_zero (g : SU2) (i j : Fin 4)
    (h : ∀ U, co i (g * U) * co j (g * U) = -(co i U * co j U)) :
    ∫ U, co i U * co j U ∂μ = 0 := by
  have s : ∫ U, co i (g * U) * co j (g * U) ∂μ = ∫ U, co i U * co j U ∂μ :=
    shift μ g _ ((bco i).mul (bco j)).meas
  simp only [h, integral_neg] at s
  linarith

lemma sq_same (g : SU2) (i j : Fin 4)
    (h : ∀ U, co i (g * U) * co i (g * U) = co j U * co j U) :
    ∫ U, co i U * co i U ∂μ = ∫ U, co j U * co j U ∂μ := by
  have s : ∫ U, co i (g * U) * co i (g * U) ∂μ = ∫ U, co i U * co i U ∂μ :=
    shift μ g _ ((bco i).mul (bco i)).meas
  simp only [h] at s
  exact s.symm

/-- Second moment of a linear function on SU(2) = S³. -/
theorem moment (h : Fin 4 → ℝ) :
    ∫ U, (∑ k, h k * co k U) ^ 2 ∂μ = (∑ k, h k ^ 2) / 4 := by
  have c01 : ∫ U, co 0 U * co 1 U ∂μ = 0 :=
    cross_zero μ qI 0 1 fun U => by rw [(actI U).1, (actI U).2.1]; ring
  have c23 : ∫ U, co 2 U * co 3 U ∂μ = 0 :=
    cross_zero μ qI 2 3 fun U => by rw [(actI U).2.2.1, (actI U).2.2.2]; ring
  have c02 : ∫ U, co 0 U * co 2 U ∂μ = 0 :=
    cross_zero μ qJ 0 2 fun U => by rw [(actJ U).1, (actJ U).2.2.1]; ring
  have c13 : ∫ U, co 1 U * co 3 U ∂μ = 0 :=
    cross_zero μ qJ 1 3 fun U => by rw [(actJ U).2.1, (actJ U).2.2.2]; ring
  have c03 : ∫ U, co 0 U * co 3 U ∂μ = 0 :=
    cross_zero μ qK 0 3 fun U => by rw [(actK U).1, (actK U).2.2.2]; ring
  have c12 : ∫ U, co 1 U * co 2 U ∂μ = 0 :=
    cross_zero μ qK 1 2 fun U => by rw [(actK U).2.1, (actK U).2.2.1]; ring
  have c10 : ∫ U, co 1 U * co 0 U ∂μ = 0 := by simp only [mul_comm (co 1 _)]; exact c01
  have c32 : ∫ U, co 3 U * co 2 U ∂μ = 0 := by simp only [mul_comm (co 3 _)]; exact c23
  have c20 : ∫ U, co 2 U * co 0 U ∂μ = 0 := by simp only [mul_comm (co 2 _)]; exact c02
  have c31 : ∫ U, co 3 U * co 1 U ∂μ = 0 := by simp only [mul_comm (co 3 _)]; exact c13
  have c30 : ∫ U, co 3 U * co 0 U ∂μ = 0 := by simp only [mul_comm (co 3 _)]; exact c03
  have c21 : ∫ U, co 2 U * co 1 U ∂μ = 0 := by simp only [mul_comm (co 2 _)]; exact c12
  have s1 : ∫ U, co 1 U * co 1 U ∂μ = ∫ U, co 0 U * co 0 U ∂μ :=
    sq_same μ qI 1 0 fun U => by rw [(actI U).2.1]
  have s2 : ∫ U, co 2 U * co 2 U ∂μ = ∫ U, co 0 U * co 0 U ∂μ :=
    sq_same μ qJ 2 0 fun U => by rw [(actJ U).2.2.1]
  have s3 : ∫ U, co 3 U * co 3 U ∂μ = ∫ U, co 0 U * co 0 U ∂μ :=
    sq_same μ qK 3 0 fun U => by rw [(actK U).2.2.2]
  have i : ∀ k : Fin 4, Integrable (fun U => co k U * co k U) μ :=
    fun k => ((bco k).mul (bco k)).integrable
  have total : ∫ U, (co 0 U * co 0 U + co 1 U * co 1 U + co 2 U * co 2 U
      + co 3 U * co 3 U) ∂μ = 1 := by
    simp only [sphere]; simp
  have split : ∫ U, (co 0 U * co 0 U + co 1 U * co 1 U + co 2 U * co 2 U
        + co 3 U * co 3 U) ∂μ
      = ∫ U, co 0 U * co 0 U ∂μ + ∫ U, co 1 U * co 1 U ∂μ
        + ∫ U, co 2 U * co 2 U ∂μ + ∫ U, co 3 U * co 3 U ∂μ := by
    have a : Integrable (fun U => co 0 U * co 0 U + co 1 U * co 1 U) μ := (i 0).add (i 1)
    have b : Integrable (fun U => co 0 U * co 0 U + co 1 U * co 1 U + co 2 U * co 2 U) μ :=
      a.add (i 2)
    rw [integral_add b (i 3), integral_add a (i 2), integral_add (i 0) (i 1)]
  have s0 : ∫ U, co 0 U * co 0 U ∂μ = 1 / 4 := by
    rw [split, s1, s2, s3] at total; linarith
  rw [s0] at s1 s2 s3
  have int : ∀ a b : Fin 4, Integrable (fun U => h a * h b * (co a U * co b U)) μ :=
    fun a b => (((bco a).mul (bco b)).integrable).const_mul _
  have e : (fun U => (∑ k, h k * co k U) ^ 2)
      = fun U => ∑ a, ∑ b, h a * h b * (co a U * co b U) := by
    funext U
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have inner : ∀ a : Fin 4, ∫ U, ∑ b, h a * h b * (co a U * co b U) ∂μ
      = ∑ b, h a * h b * ∫ U, co a U * co b U ∂μ := by
    intro a
    rw [integral_finsetSum _ fun b _ => int a b]
    simp only [integral_const_mul]
  rw [e, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => int a b]
  simp only [inner]
  simp only [Fin.sum_univ_four, s0, s1, s2, s3, c01, c02, c03, c10, c12, c13,
    c20, c21, c23, c30, c31, c32]
  ring

end Haar

noncomputable def linkField (A : Matrix (Fin 2) (Fin 2) ℂ) (U : SU2) : ℝ :=
  ((A * U.1) 0 0 + (A * U.1) 1 1).re / 2

/-- The vector in ℝ⁴ that represents the field `A` on one link. -/
noncomputable def hv (A : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![((A 0 0).re + (A 1 1).re) / 2, ((A 1 1).im - (A 0 0).im) / 2,
    ((A 1 0).re - (A 0 1).re) / 2, -((A 1 0).im + (A 0 1).im) / 2]

lemma linkField_eq (A : Matrix (Fin 2) (Fin 2) ℂ) (U : SU2) :
    linkField A U = ∑ k, hv A k * co k U := by
  have h0 : hv A 0 = ((A 0 0).re + (A 1 1).re) / 2 := rfl
  have h1 : hv A 1 = ((A 1 1).im - (A 0 0).im) / 2 := rfl
  have h2 : hv A 2 = ((A 1 0).re - (A 0 1).re) / 2 := rfl
  have h3 : hv A 3 = -((A 1 0).im + (A 0 1).im) / 2 := rfl
  rw [Fin.sum_univ_four, h0, h1, h2, h3, co0, co1, co2, co3]
  unfold linkField
  simp only [Matrix.mul_apply, Fin.sum_univ_two, entry11, entry10]
  simp [Complex.mul_re]
  ring

lemma linkField_odd (A : Matrix (Fin 2) (Fin 2) ℂ) (U : SU2) :
    linkField A (negOne * U) = -linkField A U := by
  have h : (negOne * U).1 = -U.1 := by
    show (-1 : Matrix (Fin 2) (Fin 2) ℂ) * U.1 = _
    rw [neg_one_mul]
  unfold linkField
  rw [h, Matrix.mul_neg]
  simp only [Matrix.neg_apply, Complex.add_re, Complex.neg_re]
  ring

lemma linkField_add (A H : Matrix (Fin 2) (Fin 2) ℂ) (U : SU2) :
    linkField (A + H) U = linkField A U + linkField H U := by
  unfold linkField
  rw [Matrix.add_mul]
  simp only [Matrix.add_apply, Complex.add_re]
  ring

lemma bdd_linkField (A : Matrix (Fin 2) (Fin 2) ℂ) : Bdd (linkField A) := by
  have e : linkField A = fun U => hv A 0 * co 0 U + hv A 1 * co 1 U
      + hv A 2 * co 2 U + hv A 3 * co 3 U := by
    funext U
    rw [linkField_eq, Fin.sum_univ_four]
  rw [e]
  exact ((((Bdd.const _).mul (bco 0)).add ((Bdd.const _).mul (bco 1))).add
    ((Bdd.const _).mul (bco 2))).add ((Bdd.const _).mul (bco 3))

/-- The SU(2) single-link influence bound. -/
theorem link_bound (μ : Measure SU2) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (A H : Matrix (Fin 2) (Fin 2) ℂ) (f : SU2 → ℝ) (hf : Bdd f)
    (c M R V : ℝ) (hM : ∀ U, |f U - c| ≤ M)
    (hR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ U, |linkField A U + s * linkField H U| ≤ R)
    (hV : (∑ k, hv H k ^ 2) / 4 ≤ V) (hVpos : 0 < V) :
    |tmean μ f (linkField (A + H)) - tmean μ f (linkField A)|
      ≤ M * Real.sqrt (Real.cosh R * V) := by
  have e : linkField (A + H) = fun U => linkField A U + linkField H U :=
    funext fun U => linkField_add A H U
  have hmom : ∫ U, linkField H U ^ 2 ∂μ ≤ V := by
    simp only [linkField_eq]
    rw [moment μ (hv H)]
    exact hV
  rw [e]
  exact tilt_bound (measurePreserving_mul_left μ negOne) hf (bdd_linkField A)
    (bdd_linkField H) (linkField_odd A) (linkField_odd H) c M R V hM hR hmom hVpos

end YM.SL1

#print axioms YM.SL1.link_bound
