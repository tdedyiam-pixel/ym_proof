import Mathlib

/-!
Two bricks of the `β < N²/48` route.

* `stationary_compare` : if a step operator `P` contracts a Lipschitz seminorm by `q < 1`
  and a second one `P'` differs from it by at most `b · L`, then their stationary
  averages differ by at most `b L / (1 - q)`.  (No semigroup is needed.)
* `gaussian_ibp_bound` : `|∫ ⟪v,x⟫ f(x) ρ(x)| ≤ σ² ∫ K ρ` for `f` that is only Lipschitz
  in the direction `v`. This controls the force term.
-/

open MeasureTheory Filter Topology InnerProductSpace

namespace YM.Engine

section Compare

variable {X : Type*} [MeasurableSpace X]

theorem stationary_compare (ν ν' : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (Good : ℝ → (X → ℝ) → Prop) (P P' : (X → ℝ) → (X → ℝ)) (q b D L : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hint : ∀ M g, Good M g → Integrable g ν ∧ Integrable g ν' ∧ Integrable (P' g) ν')
    (hosc : ∀ M g, Good M g → ∀ x y, |g x - g y| ≤ M * D)
    (hP : ∀ M g, 0 ≤ M → Good M g → Good (q * M) (P g))
    (hinv : ∀ M g, Good M g → ∫ x, P g x ∂ν = ∫ x, g x ∂ν)
    (hinv' : ∀ M g, Good M g → ∫ x, P' g x ∂ν' = ∫ x, g x ∂ν')
    (hdiff : ∀ M g, 0 ≤ M → Good M g → ∀ x, |P' g x - P g x| ≤ b * M)
    (f : X → ℝ) (hf : Good L f) :
    |∫ x, f x ∂ν' - ∫ x, f x ∂ν| ≤ b * L / (1 - q) := by
  have g_good : ∀ n : ℕ, Good (q ^ n * L) (P^[n] f) := by
    intro n
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := hP _ _ (mul_nonneg (pow_nonneg hq0 n) hL) ih
      rwa [← mul_assoc, ← pow_succ'] at this
  have M0 : ∀ n : ℕ, 0 ≤ q ^ n * L := fun n => mul_nonneg (pow_nonneg hq0 n) hL
  have stat : ∀ n : ℕ, ∫ x, P^[n] f x ∂ν = ∫ x, f x ∂ν := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', hinv _ _ (g_good n), ih]
  have step : ∀ n : ℕ, |∫ x, P^[n+1] f x ∂ν' - ∫ x, P^[n] f x ∂ν'| ≤ b * (q ^ n * L) := by
    intro n
    have h1 := hint _ _ (g_good n)
    have h2 := hint _ _ (g_good (n+1))
    rw [← hinv' _ _ (g_good n), ← integral_sub h2.2.1 h1.2.2]
    have hpt : ∀ x, ‖P^[n+1] f x - P' (P^[n] f) x‖ ≤ b * (q ^ n * L) := by
      intro x
      rw [Real.norm_eq_abs, Function.iterate_succ_apply', abs_sub_comm]
      exact hdiff _ _ (M0 n) (g_good n) x
    have := norm_integral_le_of_norm_le_const (μ := ν') (ae_of_all _ hpt)
    simpa using this
  have partialSum : ∀ n : ℕ, |∫ x, P^[n] f x ∂ν' - ∫ x, f x ∂ν'| ≤ b * L / (1 - q) := by
    intro n
    have tel : ∫ x, P^[n] f x ∂ν' - ∫ x, f x ∂ν'
        = ∑ k ∈ Finset.range n, (∫ x, P^[k+1] f x ∂ν' - ∫ x, P^[k] f x ∂ν') :=
      (Finset.sum_range_sub (fun k => ∫ x, P^[k] f x ∂ν') n).symm
    rw [tel]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => step k).trans ?_
    have e : ∑ k ∈ Finset.range n, b * (q ^ k * L) = b * L * ∑ k ∈ Finset.range n, q ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hb hL)
    have hs := summable_geometric_of_lt_one hq0 hq1
    rw [← tsum_geometric_of_lt_one hq0 hq1]
    exact hs.sum_le_tsum _ (fun k _ => pow_nonneg hq0 k)
  have lim : Tendsto (fun n => ∫ x, P^[n] f x ∂ν') atTop (𝓝 (∫ x, f x ∂ν)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have bound : ∀ n : ℕ, ‖∫ x, P^[n] f x ∂ν' - ∫ x, f x ∂ν‖ ≤ q ^ n * L * D := by
      intro n
      have h1 := hint _ _ (g_good n)
      have pt : ∀ x, ‖P^[n] f x - ∫ y, f y ∂ν‖ ≤ q ^ n * L * D := by
        intro x
        have e : P^[n] f x - ∫ y, f y ∂ν = ∫ y, (P^[n] f x - P^[n] f y) ∂ν := by
          rw [integral_sub (integrable_const _) h1.1, stat n]
          simp
        rw [e]
        have := norm_integral_le_of_norm_le_const (μ := ν) (C := q ^ n * L * D)
          (f := fun y => P^[n] f x - P^[n] f y)
          (ae_of_all _ fun y => by
            rw [Real.norm_eq_abs]; exact hosc _ _ (g_good n) x y)
        simpa using this
      have e : ∫ x, P^[n] f x ∂ν' - ∫ x, f x ∂ν
          = ∫ x, (P^[n] f x - ∫ y, f y ∂ν) ∂ν' := by
        rw [integral_sub h1.2.1 (integrable_const _)]
        simp
      rw [e]
      have := norm_integral_le_of_norm_le_const (μ := ν') (ae_of_all _ pt)
      simpa using this
    have z : Tendsto (fun n : ℕ => q ^ n * L * D) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const L).mul_const D
    exact squeeze_zero (fun _ => norm_nonneg _) bound z
  have := le_of_tendsto' ((lim.sub_const (∫ x, f x ∂ν')).abs) partialSum
  rwa [abs_sub_comm] at this

end Compare

section IBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- unnormalised centred Gaussian of variance `s²` per direction -/
noncomputable def rho (s : ℝ) (x : E) : ℝ := Real.exp (-(‖x‖ ^ 2) / (2 * s ^ 2))

theorem integrable_gauss {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : E => Real.exp (-c * ‖x‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (c : ℂ))
    (by simpa using hc) 0 0).norm
  refine h.congr (ae_of_all _ fun x => ?_)
  simp [Complex.norm_exp, ← Complex.ofReal_pow]

theorem gaussian_ibp_bound (s : ℝ) (hs : 0 < s) (v : E) (f K : E → ℝ) (C : ℝ)
    (hf : Measurable f) (hfb : ∀ x, |f x| ≤ C)
    (hK : Integrable (fun x => K x * rho s x))
    (hlip : ∀ x, ∀ t : ℝ, |t| ≤ 1 → |f (x + t • v) - f x| ≤ |t| * K x) :
    |∫ x, ⟪v, x⟫_ℝ * f x * rho s x| ≤ s ^ 2 * ∫ x, K x * rho s x := by
  have s2 : 0 < s ^ 2 := pow_pos hs 2
  have rho_cont : Continuous (rho (E := E) s) := by unfold rho; fun_prop
  have C0 : 0 ≤ C := le_trans (abs_nonneg _) (hfb 0)
  -- Gaussian domination of a shifted density
  have dom : ∀ x : E, ∀ t : ℝ, |t| ≤ 1 →
      rho s (x - t • v) ≤ Real.exp (‖v‖ ^ 2 / (2 * s ^ 2)) * Real.exp (-(1 / (4 * s ^ 2)) * ‖x‖ ^ 2) := by
    intro x t ht
    rw [← Real.exp_add]
    unfold rho
    apply Real.exp_le_exp.2
    have h1 : ‖t • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ht
    have h2 : ‖x‖ ≤ ‖x - t • v‖ + ‖v‖ := by
      have := norm_le_norm_sub_add x (t • v)
      linarith
    have h3 : ‖x‖ ^ 2 ≤ 2 * ‖x - t • v‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      nlinarith [norm_nonneg x, sq_nonneg (‖x - t • v‖ - ‖v‖)]
    have e : ‖v‖ ^ 2 / (2 * s ^ 2) + -(1 / (4 * s ^ 2)) * ‖x‖ ^ 2
        - -(‖x - t • v‖ ^ 2) / (2 * s ^ 2)
        = (2 * ‖x - t • v‖ ^ 2 + 2 * ‖v‖ ^ 2 - ‖x‖ ^ 2) / (4 * s ^ 2) := by
      field_simp
      ring
    have : 0 ≤ (2 * ‖x - t • v‖ ^ 2 + 2 * ‖v‖ ^ 2 - ‖x‖ ^ 2) / (4 * s ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have int_shift : ∀ t : ℝ, |t| ≤ 1 → Integrable (fun x => f x * rho s (x - t • v)) := by
    intro t ht
    have g := (integrable_gauss (E := E) (c := 1 / (4 * s ^ 2)) (by positivity)).const_mul
      (C * Real.exp (‖v‖ ^ 2 / (2 * s ^ 2)))
    refine Integrable.mono' g ?_ (ae_of_all _ fun x => ?_)
    · exact (hf.mul (rho_cont.measurable.comp (measurable_id.sub_const _))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < rho s (x - t • v) from Real.exp_pos _),
        mul_assoc]
      exact mul_le_mul (hfb x) (dom x t ht) (Real.exp_pos _).le C0
  have int0 : Integrable (fun x => f x * rho s x) := by
    simpa using int_shift 0 (by simp)
  -- derivative of the shifted average
  have deriv : HasDerivAt (fun t : ℝ => ∫ x, f x * rho s (x - t • v))
      (∫ x, f x * (⟪v, x⟫_ℝ / s ^ 2 * rho s x)) 0 := by
    have pointwise : ∀ x : E, ∀ t : ℝ, HasDerivAt (fun t => f x * rho s (x - t • v))
        (f x * (⟪v, x - t • v⟫_ℝ / s ^ 2 * rho s (x - t • v))) t := by
      intro x t
      have h1 : HasDerivAt (fun t : ℝ => x - t • v) (-v) t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_sub x
      have h2 := h1.norm_sq
      have h3 := (h2.neg.div_const (2 * s ^ 2)).exp
      refine (h3.const_mul (f x)).congr_deriv ?_
      unfold rho
      rw [inner_neg_right, real_inner_comm v]
      simp only [Pi.neg_apply]
      field_simp
    set c : ℝ := 1 / (4 * s ^ 2) with hc
    have cpos : 0 < c := by rw [hc]; positivity
    set A : ℝ := C * (‖v‖ / s ^ 2) * Real.exp (‖v‖ ^ 2 / (2 * s ^ 2)) with hA
    have A0 : 0 ≤ A := by rw [hA]; positivity
    have bound_int : Integrable (fun x : E =>
        A * ((1 + ‖v‖) * Real.exp (-c * ‖x‖ ^ 2) + 2 / c * Real.exp (-(c / 2) * ‖x‖ ^ 2))) :=
      (((integrable_gauss cpos).const_mul _).add
        ((integrable_gauss (half_pos cpos)).const_mul _)).const_mul _
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun t x => f x * rho s (x - t • v))
      (F' := fun t x => f x * (⟪v, x - t • v⟫_ℝ / s ^ 2 * rho s (x - t • v)))
      (x₀ := (0 : ℝ)) (s := Metric.ball 0 1)
      (bound := fun x =>
        A * ((1 + ‖v‖) * Real.exp (-c * ‖x‖ ^ 2) + 2 / c * Real.exp (-(c / 2) * ‖x‖ ^ 2)))
      (Metric.ball_mem_nhds 0 one_pos)
      (Eventually.of_forall fun t =>
        (hf.mul (rho_cont.measurable.comp (measurable_id.sub_const _))).aestronglyMeasurable)
      (by simpa using int0)
      (by
        refine (hf.mul ?_).aestronglyMeasurable
        refine Measurable.mul ?_ (rho_cont.measurable.comp (measurable_id.sub_const _))
        exact ((continuous_const.inner (continuous_id.sub continuous_const)).div_const _).measurable)
      (ae_of_all _ fun x t ht => by
        have ht' : |t| ≤ 1 := by
          have := mem_ball_zero_iff.1 ht
          exact this.le
        have h1 : ‖t • v‖ ≤ ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) ht'
        have hin : |⟪v, x - t • v⟫_ℝ| ≤ ‖v‖ * (‖x‖ + ‖v‖) :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _))
        have hx : (‖x‖ + ‖v‖) * Real.exp (-c * ‖x‖ ^ 2)
            ≤ (1 + ‖v‖) * Real.exp (-c * ‖x‖ ^ 2) + 2 / c * Real.exp (-(c / 2) * ‖x‖ ^ 2) := by
          have a : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
          have b : ‖x‖ ^ 2 ≤ 2 / c * Real.exp (c / 2 * ‖x‖ ^ 2) := by
            have := Real.add_one_le_exp (c / 2 * ‖x‖ ^ 2)
            have h' : c / 2 * ‖x‖ ^ 2 ≤ Real.exp (c / 2 * ‖x‖ ^ 2) := by linarith
            have := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2 / c by positivity)
            refine le_trans (le_of_eq ?_) this
            field_simp
          have e : Real.exp (c / 2 * ‖x‖ ^ 2) * Real.exp (-c * ‖x‖ ^ 2)
              = Real.exp (-(c / 2) * ‖x‖ ^ 2) := by
            rw [← Real.exp_add]; ring_nf
          have bb := mul_le_mul_of_nonneg_right b (Real.exp_pos (-c * ‖x‖ ^ 2)).le
          rw [mul_assoc, e] at bb
          nlinarith [mul_le_mul_of_nonneg_right a (Real.exp_pos (-c * ‖x‖ ^ 2)).le]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos s2,
          abs_of_pos (show 0 < rho s (x - t • v) from Real.exp_pos _)]
        have hr := dom x t ht'
        calc |f x| * (|⟪v, x - t • v⟫_ℝ| / s ^ 2 * rho s (x - t • v))
            ≤ C * (‖v‖ * (‖x‖ + ‖v‖) / s ^ 2
                * (Real.exp (‖v‖ ^ 2 / (2 * s ^ 2)) * Real.exp (-c * ‖x‖ ^ 2))) := by
              refine mul_le_mul (hfb x) (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
                (mul_nonneg (by positivity) (Real.exp_pos _).le) C0
              · exact div_le_div_of_nonneg_right hin s2.le
              · exact hr
          _ = A * ((‖x‖ + ‖v‖) * Real.exp (-c * ‖x‖ ^ 2)) := by rw [hA]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hx A0)
      bound_int
      (ae_of_all _ fun x t _ => pointwise x t)
    simpa using key.2
  -- the same average, seen as a shift of `f`
  have shift : ∀ t : ℝ, ∫ x, f x * rho s (x - t • v) = ∫ x, f (x + t • v) * rho s x := by
    intro t
    rw [← integral_add_right_eq_self (fun x => f x * rho s (x - t • v)) (t • v)]
    simp
  have lipI : ∀ t : ℝ, |t| ≤ 1 →
      ‖(∫ x, f x * rho s (x - t • v)) - ∫ x, f x * rho s (x - (0:ℝ) • v)‖
        ≤ (∫ x, K x * rho s x) * ‖t - 0‖ := by
    intro t ht
    have i2 : Integrable (fun x => f (x + t • v) * rho s x) := by
      have := (int_shift t ht).comp_add_right (t • v)
      simpa using this
    rw [shift t]
    simp only [zero_smul, sub_zero]
    rw [← integral_sub i2 int0, Real.norm_eq_abs t, mul_comm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hK.const_mul _) (ae_of_all _ fun x => ?_)
    rw [← sub_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (show 0 < rho s x from Real.exp_pos _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlip x t ht) (Real.exp_pos _).le
  have KI : 0 ≤ ∫ x, K x * rho s x := by
    refine integral_nonneg fun x => mul_nonneg ?_ (Real.exp_pos _).le
    have := hlip x 1 (by simp)
    simpa using (abs_nonneg _).trans this
  have bd := deriv.le_of_lip' KI (by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with t ht
    exact lipI t (mem_ball_zero_iff.1 ht).le)
  have e : (∫ x, f x * (⟪v, x⟫_ℝ / s ^ 2 * rho s x))
      = (∫ x, ⟪v, x⟫_ℝ * f x * rho s x) / s ^ 2 := by
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [e, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos s2, div_le_iff₀ s2,
    mul_comm (∫ x, K x * rho s x)] at bd
  exact bd

end IBP

end YM.Engine

#print axioms YM.Engine.stationary_compare
#print axioms YM.Engine.gaussian_ibp_bound
