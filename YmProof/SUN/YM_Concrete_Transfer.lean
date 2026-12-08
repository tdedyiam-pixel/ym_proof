import Mathlib
import YmProof.SUN.YM_Slice_Weight

open MeasureTheory InnerProductSpace

namespace YMN
variable [Rank]
section Kernel
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable {k : X → X → ℝ}

theorem l1_le_norm (f : Lp ℝ 2 μ) : ∫ x, ‖f x‖ ∂μ ≤ ‖f‖ := by
  have h1 : ∫ x, ‖f x‖ ∂μ = (eLpNorm f 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm, integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
    exact Lp.aestronglyMeasurable f
  have h2 : eLpNorm f 1 μ ≤ eLpNorm f 2 μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  rw [h1, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) h2

theorem ae_fst' {h h' : X → ℝ} (e : h =ᵐ[μ] h') :
    (fun z : X × X => h z.1) =ᵐ[μ.prod μ] (fun z => h' z.1) :=
  Measure.quasiMeasurePreserving_fst.ae_eq_comp e

noncomputable def Bform (k : X → X → ℝ) (f g : Lp ℝ 2 μ) : ℝ :=
  ∫ z, (f z.1) * k z.1 z.2 * (g z.2) ∂(μ.prod μ)

theorem kern_integrable (hk : Measurable (Function.uncurry k)) {C : ℝ}
    (hC : ∀ u v, |k u v| ≤ C) (f g : Lp ℝ 2 μ) :
    Integrable (fun z : X × X => (f z.1) * k z.1 z.2 * (g z.2)) (μ.prod μ) := by
  have hf := lp_integrable μ f
  have hg := lp_integrable μ g
  refine Integrable.mono' ((hf.norm.mul_prod hg.norm).const_mul C) ?_ (ae_of_all _ fun z => ?_)
  · exact ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul hk.aestronglyMeasurable).mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  · calc ‖f z.1 * k z.1 z.2 * g z.2‖ = ‖f z.1‖ * |k z.1 z.2| * ‖g z.2‖ := by
          rw [norm_mul, norm_mul, Real.norm_eq_abs (k z.1 z.2)]
      _ ≤ ‖f z.1‖ * C * ‖g z.2‖ := by gcongr; exact hC _ _
      _ = C * (‖f z.1‖ * ‖g z.2‖) := by ring

theorem Bform_bound (hk : Measurable (Function.uncurry k)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u v, |k u v| ≤ C) (f g : Lp ℝ 2 μ) :
    |Bform μ k f g| ≤ C * ‖f‖ * ‖g‖ := by
  have hf := lp_integrable μ f
  have hg := lp_integrable μ g
  unfold Bform
  calc |∫ z, (f z.1) * k z.1 z.2 * (g z.2) ∂(μ.prod μ)|
      = ‖∫ z, (f z.1) * k z.1 z.2 * (g z.2) ∂(μ.prod μ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, ‖(f z.1) * k z.1 z.2 * (g z.2)‖ ∂(μ.prod μ) := norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * (‖f z.1‖ * ‖g z.2‖) ∂(μ.prod μ) := by
        refine integral_mono (kern_integrable μ hk hC f g).norm
          ((hf.norm.mul_prod hg.norm).const_mul C) (fun z => ?_)
        calc ‖f z.1 * k z.1 z.2 * g z.2‖ = ‖f z.1‖ * |k z.1 z.2| * ‖g z.2‖ := by
              rw [norm_mul, norm_mul, Real.norm_eq_abs (k z.1 z.2)]
          _ ≤ ‖f z.1‖ * C * ‖g z.2‖ := by gcongr; exact hC _ _
          _ = C * (‖f z.1‖ * ‖g z.2‖) := by ring
    _ = C * ((∫ x, ‖f x‖ ∂μ) * ∫ x, ‖g x‖ ∂μ) := by
        rw [integral_const_mul, integral_prod_mul (fun x => ‖f x‖) (fun x => ‖g x‖)]
    _ ≤ C * (‖f‖ * ‖g‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (l1_le_norm μ f) (l1_le_norm μ g)
            (integral_nonneg fun x => norm_nonneg _) (norm_nonneg _)) hC0
    _ = C * ‖f‖ * ‖g‖ := by ring

theorem Bform_add_left (hk : Measurable (Function.uncurry k)) {C : ℝ}
    (hC : ∀ u v, |k u v| ≤ C) (f f' g : Lp ℝ 2 μ) :
    Bform μ k (f + f') g = Bform μ k f g + Bform μ k f' g := by
  have e : (fun z : X × X => ((f + f' : Lp ℝ 2 μ) z.1) * k z.1 z.2 * (g z.2))
      =ᵐ[μ.prod μ] fun z => (f z.1) * k z.1 z.2 * (g z.2) + (f' z.1) * k z.1 z.2 * (g z.2) := by
    filter_upwards [ae_fst' μ (Lp.coeFn_add f f')] with z hz
    have hz' : ((f + f' : Lp ℝ 2 μ) z.1) = f z.1 + f' z.1 := hz
    rw [hz']; ring
  unfold Bform
  rw [integral_congr_ae e, integral_add (kern_integrable μ hk hC f g) (kern_integrable μ hk hC f' g)]

theorem Bform_smul_left (hk : Measurable (Function.uncurry k)) {C : ℝ}
    (hC : ∀ u v, |k u v| ≤ C) (c : ℝ) (f g : Lp ℝ 2 μ) :
    Bform μ k (c • f) g = c * Bform μ k f g := by
  have e : (fun z : X × X => ((c • f : Lp ℝ 2 μ) z.1) * k z.1 z.2 * (g z.2))
      =ᵐ[μ.prod μ] fun z => c * ((f z.1) * k z.1 z.2 * (g z.2)) := by
    filter_upwards [ae_fst' μ (Lp.coeFn_smul c f)] with z hz
    have hz' : ((c • f : Lp ℝ 2 μ) z.1) = c * f z.1 := hz
    rw [hz']; ring
  unfold Bform
  rw [integral_congr_ae e, integral_const_mul]

theorem Bform_symm (hsym : ∀ u v, k u v = k v u) (f g : Lp ℝ 2 μ) :
    Bform μ k f g = Bform μ k g f := by
  unfold Bform
  rw [← integral_prod_swap (fun z : X × X => (f z.1) * k z.1 z.2 * (g z.2))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [hsym z.2 z.1]; ring

theorem Bform_add_right (hk : Measurable (Function.uncurry k)) {C : ℝ}
    (hC : ∀ u v, |k u v| ≤ C) (hsym : ∀ u v, k u v = k v u) (f g g' : Lp ℝ 2 μ) :
    Bform μ k f (g + g') = Bform μ k f g + Bform μ k f g' := by
  rw [Bform_symm μ hsym, Bform_add_left μ hk hC, Bform_symm μ hsym g f, Bform_symm μ hsym g' f]

theorem Bform_smul_right (hk : Measurable (Function.uncurry k)) {C : ℝ}
    (hC : ∀ u v, |k u v| ≤ C) (hsym : ∀ u v, k u v = k v u) (c : ℝ) (f g : Lp ℝ 2 μ) :
    Bform μ k f (c • g) = c * Bform μ k f g := by
  rw [Bform_symm μ hsym, Bform_smul_left μ hk hC, Bform_symm μ hsym g f]

/-- For fixed `f`, `g ↦ B f g` as a continuous functional. -/
noncomputable def Bdual (hk : Measurable (Function.uncurry k)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u v, |k u v| ≤ C) (hsym : ∀ u v, k u v = k v u) (f : Lp ℝ 2 μ) :
    Lp ℝ 2 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => Bform μ k f g
      map_add' := fun g g' => Bform_add_right μ hk hC hsym f g g'
      map_smul' := fun c g => by simpa using Bform_smul_right μ hk hC hsym c f g }
    (C * ‖f‖)
    (fun g => by
      change ‖Bform μ k f g‖ ≤ C * ‖f‖ * ‖g‖
      rw [Real.norm_eq_abs]
      exact Bform_bound μ hk hC0 hC f g)

/-- The integral operator with kernel `k`. -/
noncomputable def kernelOp (hk : Measurable (Function.uncurry k)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u v, |k u v| ≤ C) (hsym : ∀ u v, k u v = k v u) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (Bdual μ hk hC0 hC hsym f)
      map_add' := fun f f' => by
        have : Bdual μ hk hC0 hC hsym (f + f') = Bdual μ hk hC0 hC hsym f + Bdual μ hk hC0 hC hsym f' :=
          ContinuousLinearMap.ext fun g => Bform_add_left μ hk hC f f' g
        rw [this, map_add]
      map_smul' := fun c f => by
        have : Bdual μ hk hC0 hC hsym (c • f) = c • Bdual μ hk hC0 hC hsym f :=
          ContinuousLinearMap.ext fun g => Bform_smul_left μ hk hC c f g
        rw [this, map_smulₛₗ]
        simp }
    C
    (fun f => by
      change ‖(InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (Bdual μ hk hC0 hC hsym f)‖ ≤ C * ‖f‖
      rw [LinearIsometryEquiv.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (norm_nonneg _)) fun g => ?_
      change ‖Bform μ k f g‖ ≤ C * ‖f‖ * ‖g‖
      rw [Real.norm_eq_abs]
      exact Bform_bound μ hk hC0 hC f g)

theorem kernelOp_isKernelOp (hk : Measurable (Function.uncurry k)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u v, |k u v| ≤ C) (hsym : ∀ u v, k u v = k v u) :
    IsKernelOp μ k (kernelOp μ hk hC0 hC hsym) := by
  intro f g
  change ⟪(InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (Bdual μ hk hC0 hC hsym f), g⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

end Kernel

section Slice
variable {L : ℕ} [NeZero L]

theorem kSlice_bdd (β : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : SliceConfig L, |kSlice L β u v| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_kSlice (L := L) β).continuousOn
  have h0 : 0 ≤ C := le_trans (norm_nonneg _) (hC ((fun _ => 1), (fun _ => 1)) (Set.mem_univ _))
  exact ⟨C, h0, fun u v => by simpa [Real.norm_eq_abs] using hC (u, v) (Set.mem_univ _)⟩

theorem measurable_kSlice (β : ℝ) :
    Measurable (Function.uncurry (kSlice L β)) :=
  (continuous_kSlice (L := L) β).measurable

/-- The physical-slice bare operator `T₀` on `L²(μSlice L)`. -/
noncomputable def T0 (L : ℕ) [NeZero L] (β : ℝ) : Lp ℝ 2 (μSlice L) →L[ℝ] Lp ℝ 2 (μSlice L) :=
  kernelOp (μSlice L) (measurable_kSlice β) (kSlice_bdd (L := L) β).choose_spec.1
    (kSlice_bdd (L := L) β).choose_spec.2 (kSlice_symm β)

theorem T0_isKernelOp (β : ℝ) : IsKernelOp (μSlice L) (kSlice L β) (T0 L β) :=
  kernelOp_isKernelOp _ _ _ _ _

/-- `T₀` is symmetric and positive-semidefinite for every β ≥ 0. -/
theorem T0_posSymm (β : ℝ) (hβ : 0 ≤ β) : PosSymm (T0 L β) :=
  posSymm_of_kernelOp (μSlice L) (T0_isKernelOp β) (kSlice_symm β)
    (fun f hf => kSlice_hpsd β hβ f hf)

end Slice

section Gauge
variable {L : ℕ} [NeZero L]

abbrev SliceGauge (L : ℕ) := (Fin 3 → Fin L) → SUc

/-- `(g • u)(x,ν) = g x * u(x,ν) * g(x+ν)⁻¹`. -/
def gact (g : SliceGauge L) (u : SliceConfig L) : SliceConfig L :=
  fun e => g e.1 * u e * (g (shift3 e.1 e.2))⁻¹

theorem gact_inv (g : SliceGauge L) (u : SliceConfig L) :
    gact (fun x => (g x)⁻¹) (gact g u) = u := by
  funext e
  simp [gact, mul_assoc]

theorem shift3_comm (x : Fin 3 → Fin L) (μ ν : Fin 3) :
    shift3 (shift3 x μ) ν = shift3 (shift3 x ν) μ := by
  funext i
  by_cases hμν : μ = ν
  · subst hμν; rfl
  · by_cases h1 : i = μ <;> by_cases h2 : i = ν <;>
      simp [shift3, Function.update_apply, h1, h2, hμν, Ne.symm hμν]

theorem plaq3_gact (g : SliceGauge L) (u : SliceConfig L) (x : Fin 3 → Fin L) (μ ν : Fin 3) :
    plaq3 (gact g u) x μ ν = g x * plaq3 u x μ ν * (g x)⁻¹ := by
  unfold plaq3 gact
  simp only
  rw [shift3_comm x ν μ]
  group

theorem nReTr_conj (a h : SUc) : nReTr (a * h * a⁻¹) = nReTr h := by
  have hc : (((a * h * a⁻¹ : SUc)) : Matrix (Fin Rank.n) (Fin Rank.n) ℂ)
      = (a : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) * (h : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) *
        star (a : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) := rfl
  have hu : star (a : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) * (a : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 a.2).1
  unfold nReTr
  rw [hc]
  have ht : Matrix.trace ((a : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) * (h : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) *
        star (a : Matrix (Fin Rank.n) (Fin Rank.n) ℂ)) = Matrix.trace (h : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, hu, one_mul]
  have hx := congrArg (fun z => z.re / (Rank.n : ℝ)) ht
  show (Matrix.trace (((a * h * a⁻¹ : SUc)) : Matrix (Fin Rank.n) (Fin Rank.n) ℂ)).re / (Rank.n : ℝ) = _
  rw [hc]
  exact hx

theorem sliceSpatialAction_gact (β : ℝ) (g : SliceGauge L) (u : SliceConfig L) :
    sliceSpatialAction L β (gact g u) = sliceSpatialAction L β u := by
  unfold sliceSpatialAction
  refine congrArg (β * ·) ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  by_cases h : μ < ν
  · simp only [h, ite_true, plaq3_gact, nReTr_conj]
  · simp only [h, ite_false]

theorem sliceWeight_gact (β : ℝ) (g : SliceGauge L) (u : SliceConfig L) :
    sliceWeight L β (gact g u) = sliceWeight L β u := by
  unfold sliceWeight; rw [sliceSpatialAction_gact]

theorem link_gact (g : SliceGauge L) (u v : SliceConfig L) (e : SliceIdx L) :
    ((gact g u e)⁻¹ * gact g v e) =
      g (shift3 e.1 e.2) * ((u e)⁻¹ * v e) * (g (shift3 e.1 e.2))⁻¹ := by
  simp only [gact]
  group

theorem kSlice_gact (β : ℝ) (g : SliceGauge L) (u v : SliceConfig L) :
    kSlice L β (gact g u) (gact g v) = kSlice L β u v := by
  unfold kSlice
  rw [sliceWeight_gact, sliceWeight_gact]
  refine congrArg (sliceWeight L β u * sliceWeight L β v * ·) ?_
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [show (gact g u e)⁻¹ * gact g v e = _ from link_gact g u v e, nReTr_conj]

end Gauge

end YMN