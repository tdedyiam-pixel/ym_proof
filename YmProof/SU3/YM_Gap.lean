import Mathlib
import YmProof.SU3.YM_Haar_RightInv

open MeasureTheory InnerProductSpace

namespace YM3

/-! ## Stage A : the definition of a spectral gap -/

def HasGap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (m : ℝ) : Prop :=
  0 < m ∧ T ≠ 0 ∧ ∃ φ : H, ∀ f : H, ⟪φ, f⟫_ℝ = 0 →
    ⟪T f, f⟫_ℝ ≤ Real.exp (-m) * ‖T‖ * ‖f‖ ^ 2

/-! ## Generic splitting of the bilinear form: `B(k) = (∫g)² + B(k-1)` -/

section Split
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable {k : X → X → ℝ}

theorem Bform_split (hk1 : Measurable (Function.uncurry (fun u v => k u v - 1)))
    {C : ℝ} (hC : ∀ u v, |k u v - 1| ≤ C) (g : Lp ℝ 2 μ) :
    Bform μ k g g = (∫ x, g x ∂μ) ^ 2 + Bform μ (fun u v => k u v - 1) g g := by
  have hone_m : Measurable (Function.uncurry (fun _u _v : X => (1 : ℝ))) := by
    first
      | exact measurable_const
      | (show Measurable (fun _ : X × X => (1 : ℝ)); exact measurable_const)
  have hone : ∀ u v : X, |(fun _u _v : X => (1 : ℝ)) u v| ≤ 1 := fun u v => by simp
  have i1 := kern_integrable μ hone_m hone g g
  have i2 := kern_integrable μ hk1 hC g g
  have h2 : ∫ z, g z.1 * (1 : ℝ) * g z.2 ∂(μ.prod μ) = (∫ x, g x ∂μ) ^ 2 := by
    simp only [mul_one]
    rw [integral_prod_mul]
    ring
  calc Bform μ k g g
      = ∫ z, (g z.1 * (1 : ℝ) * g z.2 + g z.1 * (k z.1 z.2 - 1) * g z.2) ∂(μ.prod μ) := by
        unfold Bform
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        ring
    _ = (∫ z, g z.1 * (1 : ℝ) * g z.2 ∂(μ.prod μ))
          + ∫ z, g z.1 * (k z.1 z.2 - 1) * g z.2 ∂(μ.prod μ) := integral_add i1 i2
    _ = (∫ x, g x ∂μ) ^ 2 + Bform μ (fun u v => k u v - 1) g g := by
        rw [h2] <;> rfl

end Split

/-! ## The constant function `1` in `L²(μSlice)` -/

noncomputable def oneL (L : ℕ) : Lp ℝ 2 (μSlice L) := Lp.const 2 (μSlice L) (1 : ℝ)

theorem oneL_ae (L : ℕ) : (oneL L : SliceConfig L → ℝ) =ᵐ[μSlice L] fun _ => (1 : ℝ) := by
  first
    | exact Lp.coeFn_const 2 (μSlice L) 1
    | exact Lp.coeFn_const (p := 2) (μ := μSlice L) (c := (1 : ℝ))

theorem inner_oneL (L : ℕ) (f : Lp ℝ 2 (μSlice L)) :
    ⟪oneL L, f⟫_ℝ = ∫ x, f x ∂(μSlice L) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [oneL_ae L] with x hx
  first
    | simp [hx]
    | (rw [hx]; simp)
    | simp [hx, inner]

theorem inner_oneL_oneL (L : ℕ) : ⟪oneL L, oneL L⟫_ℝ = 1 := by
  rw [inner_oneL]
  have h : ∫ x, (oneL L : SliceConfig L → ℝ) x ∂(μSlice L) = ∫ _x, (1 : ℝ) ∂(μSlice L) :=
    integral_congr_ae (oneL_ae L)
  rw [h]
  first
    | simp
    | (rw [integral_const]; simp)

theorem norm_oneL_sq (L : ℕ) : ‖oneL L‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq]
  exact inner_oneL_oneL L

section Gauge
variable {L : ℕ} [NeZero L]

theorem Uop_coe (g : SliceGauge L) (f : Lp ℝ 2 (μSlice L)) :
    (Uop g f : SliceConfig L → ℝ) =ᵐ[μSlice L] (f : SliceConfig L → ℝ) ∘ gact g := by
  have h := Lp.coeFn_compMeasurePreserving f (measurePreserving_gact g)
  first
    | exact h
    | simpa [Uop] using h

theorem oneL_mem (L : ℕ) [NeZero L] : oneL L ∈ invSub L := by
  rw [mem_invSub]
  intro g
  apply Lp.ext
  have h1 := Uop_coe g (oneL L)
  have h2 := oneL_ae L
  have h3 : ∀ᵐ x ∂(μSlice L), (oneL L : SliceConfig L → ℝ) (gact g x) = 1 := by
    first
      | exact (measurePreserving_gact g).quasiMeasurePreserving.ae h2
      | exact (measurePreserving_gact g).quasiMeasurePreserving.ae_eq_comp h2
  filter_upwards [h1, h3, h2] with x a b c
  exact a.trans (b.trans c.symm)

theorem Pgauge_oneL (L : ℕ) [NeZero L] : Pgauge L (oneL L) = oneL L :=
  Pgauge_of_mem (oneL_mem L)

theorem inner_oneL_Pgauge (f : Lp ℝ 2 (μSlice L)) : ⟪oneL L, Pgauge L f⟫_ℝ = ⟪oneL L, f⟫_ℝ := by
  have h := Pgauge_symm (oneL L) f
  rw [Pgauge_oneL] at h
  exact h.symm

theorem integral_Pgauge (f : Lp ℝ 2 (μSlice L)) (hf : ⟪oneL L, f⟫_ℝ = 0) :
    ∫ x, (Pgauge L f) x ∂(μSlice L) = 0 := by
  have h := inner_oneL L (Pgauge L f)
  rw [inner_oneL_Pgauge, hf] at h
  exact h.symm

theorem norm_Pgauge_le (f : Lp ℝ 2 (μSlice L)) : ‖Pgauge L f‖ ≤ ‖f‖ := by
  first
    | exact Submodule.norm_starProjection_apply_le _ f
    | exact Submodule.norm_starProjection_apply_le f
    | exact (invSub L).norm_starProjection_apply_le f

theorem Tphys_inner (β : ℝ) (f : Lp ℝ 2 (μSlice L)) :
    ⟪Tphys L β f, f⟫_ℝ = Bform (μSlice L) (kSlice L β) (Pgauge L f) (Pgauge L f) := by
  have h1 : Tphys L β f = Pgauge L (T0 L β (Pgauge L f)) := by
    first
      | rfl
      | simp [Tphys]
  rw [h1, Pgauge_symm]
  exact T0_isKernelOp β (Pgauge L f) (Pgauge L f)

end Gauge

theorem measurable_kSlice_sub1 (L : ℕ) [NeZero L] (β : ℝ) :
    Measurable (Function.uncurry (fun u v : SliceConfig L => kSlice L β u v - 1)) := by
  have h : Continuous fun p : SliceConfig L × SliceConfig L => kSlice L β p.1 p.2 - 1 :=
    (continuous_kSlice (L := L) β).sub continuous_const
  exact h.measurable

/-! ## Core estimate: if `|k - 1| ≤ C` then the gap quantities are controlled by `C` -/

theorem core_upper (L : ℕ) [NeZero L] (β : ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u v : SliceConfig L, |kSlice L β u v - 1| ≤ C)
    (f : Lp ℝ 2 (μSlice L)) (hf : ⟪oneL L, f⟫_ℝ = 0) :
    ⟪Tphys L β f, f⟫_ℝ ≤ C * ‖f‖ ^ 2 := by
  rw [Tphys_inner, Bform_split (μSlice L) (measurable_kSlice_sub1 L β) hC]
  have h0 := integral_Pgauge f hf
  rw [h0]
  have hb := Bform_bound (μSlice L) (measurable_kSlice_sub1 L β) hC0 hC (Pgauge L f) (Pgauge L f)
  have hn := norm_Pgauge_le f
  have hn0 := norm_nonneg (Pgauge L f)
  have h3 : ‖Pgauge L f‖ * ‖Pgauge L f‖ ≤ ‖f‖ * ‖f‖ := mul_le_mul hn hn hn0 (norm_nonneg f)
  have h4 : C * (‖Pgauge L f‖ * ‖Pgauge L f‖) ≤ C * (‖f‖ * ‖f‖) :=
    mul_le_mul_of_nonneg_left h3 hC0
  have h5 := (abs_le.mp hb).2
  have h6 : (0 : ℝ) ^ 2 = 0 := by norm_num
  nlinarith [h4, h5, h6]

theorem core_lower (L : ℕ) [NeZero L] (β : ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u v : SliceConfig L, |kSlice L β u v - 1| ≤ C) :
    1 - C ≤ ⟪Tphys L β (oneL L), oneL L⟫_ℝ := by
  rw [Tphys_inner, Pgauge_oneL L, Bform_split (μSlice L) (measurable_kSlice_sub1 L β) hC]
  have h1 : ∫ x, (oneL L : SliceConfig L → ℝ) x ∂(μSlice L) = 1 := by
    have h := inner_oneL L (oneL L)
    rw [inner_oneL_oneL L] at h
    exact h.symm
  rw [h1]
  have hb := Bform_bound (μSlice L) (measurable_kSlice_sub1 L β) hC0 hC (oneL L) (oneL L)
  have e : C * ‖oneL L‖ * ‖oneL L‖ = C := by
    calc C * ‖oneL L‖ * ‖oneL L‖ = C * ‖oneL L‖ ^ 2 := by ring
      _ = C := by rw [norm_oneL_sq L, mul_one]
  rw [e] at hb
  have h5 := (abs_le.mp hb).1
  have h6 : (1 : ℝ) ^ 2 = 1 := by norm_num
  nlinarith [h5, h6]

theorem norm_Tphys_ge (L : ℕ) [NeZero L] (β : ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u v : SliceConfig L, |kSlice L β u v - 1| ≤ C) : 1 - C ≤ ‖Tphys L β‖ := by
  have h := core_lower L β hC0 hC
  have h1 : ⟪Tphys L β (oneL L), oneL L⟫_ℝ ≤ ‖Tphys L β (oneL L)‖ * ‖oneL L‖ :=
    real_inner_le_norm _ _
  have h2 : ‖Tphys L β (oneL L)‖ ≤ ‖Tphys L β‖ * ‖oneL L‖ := (Tphys L β).le_opNorm _
  have h3 := norm_oneL_sq L
  have hn := norm_nonneg (oneL L)
  have h5 := mul_le_mul_of_nonneg_right h2 hn
  have h4 : ‖Tphys L β‖ * ‖oneL L‖ * ‖oneL L‖ = ‖Tphys L β‖ := by
    calc ‖Tphys L β‖ * ‖oneL L‖ * ‖oneL L‖ = ‖Tphys L β‖ * ‖oneL L‖ ^ 2 := by ring
      _ = ‖Tphys L β‖ := by rw [h3, mul_one]
  linarith

/-! ## Stage B : β = 0 -/

theorem kSlice_zero (L : ℕ) [NeZero L] (u v : SliceConfig L) : kSlice L 0 u v = 1 := by
  simp [kSlice, sliceWeight, sliceSpatialAction]

theorem gap_beta_zero (L : ℕ) [NeZero L] (m : ℝ) (hm : 0 < m) : HasGap (Tphys L 0) m := by
  have hC : ∀ u v : SliceConfig L, |kSlice L 0 u v - 1| ≤ (0 : ℝ) := fun u v => by
    rw [kSlice_zero]; simp
  unfold HasGap
  refine ⟨hm, ?_, oneL L, fun f hf => ?_⟩
  · intro h
    have h1 := core_lower L 0 (le_refl (0 : ℝ)) hC
    rw [h] at h1
    simp at h1
    linarith
  · have h1 := core_upper L 0 (le_refl (0 : ℝ)) hC f hf
    have h2 : 0 ≤ Real.exp (-m) * ‖Tphys L 0‖ * ‖f‖ ^ 2 := by positivity
    linarith [h1, h2]

/-! ## Stage C : small β (the constants depend on L) -/

theorem exp_two_sided {s : ℝ} (h : |s| ≤ 1 / 10) : 9 / 10 ≤ Real.exp s ∧ Real.exp s ≤ 4 / 3 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have e1 := Real.add_one_le_exp s
  have e2 := Real.add_one_le_exp (-s)
  have e3 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  have e4 := Real.exp_pos s
  refine ⟨by linarith, ?_⟩
  have h34 : (3 / 4 : ℝ) ≤ Real.exp (-s) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h34 e4.le
  linarith

theorem neg_one_le_nReTr (U : SU3) : -1 ≤ nReTr U := by
  have h00 := le_trans (Complex.abs_re_le_norm ((U : Matrix (Fin 3) (Fin 3) ℂ) 0 0))
    (su3_entry_norm_le_one (U : Matrix (Fin 3) (Fin 3) ℂ) U.2 0 0)
  have h11 := le_trans (Complex.abs_re_le_norm ((U : Matrix (Fin 3) (Fin 3) ℂ) 1 1))
    (su3_entry_norm_le_one (U : Matrix (Fin 3) (Fin 3) ℂ) U.2 1 1)
  have h22 := le_trans (Complex.abs_re_le_norm ((U : Matrix (Fin 3) (Fin 3) ℂ) 2 2))
    (su3_entry_norm_le_one (U : Matrix (Fin 3) (Fin 3) ℂ) U.2 2 2)
  have h00' := (abs_le.mp h00).1
  have h11' := (abs_le.mp h11).1
  have h22' := (abs_le.mp h22).1
  unfold nReTr
  rw [Complex.add_re, Complex.add_re]
  linarith

theorem sum_const_fin3 (c : ℝ) : ∑ _ν : Fin 3, c = 3 * c := by
  first
    | (rw [Fin.sum_univ_three]; ring)
    | simp

theorem sliceSpatialAction_le (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) (U : SliceConfig L) :
    sliceSpatialAction L β U ≤ β * (18 * (Fintype.card (Fin 3 → Fin L) : ℝ)) := by
  unfold sliceSpatialAction
  refine mul_le_mul_of_nonneg_left ?_ hβ
  have hterm : ∀ (x : Fin 3 → Fin L) (μ ν : Fin 3),
      (if μ < ν then 1 - nReTr (plaq3 U x μ ν) else 0) ≤ (2 : ℝ) := by
    intro x μ ν
    by_cases h : μ < ν
    · rw [if_pos h]; linarith [neg_one_le_nReTr (plaq3 U x μ ν)]
    · rw [if_neg h]; norm_num
  have h3 : ∀ (x : Fin 3 → Fin L) (μ : Fin 3),
      ∑ ν : Fin 3, (if μ < ν then 1 - nReTr (plaq3 U x μ ν) else 0) ≤ (3 * 2 : ℝ) := by
    intro x μ
    calc ∑ ν : Fin 3, (if μ < ν then 1 - nReTr (plaq3 U x μ ν) else 0)
        ≤ ∑ _ν : Fin 3, (2 : ℝ) := Finset.sum_le_sum fun ν _ => hterm x μ ν
      _ = 3 * 2 := sum_const_fin3 2
  have h4 : ∀ x : Fin 3 → Fin L,
      ∑ μ : Fin 3, ∑ ν : Fin 3, (if μ < ν then 1 - nReTr (plaq3 U x μ ν) else 0)
        ≤ (3 * (3 * 2) : ℝ) := by
    intro x
    calc ∑ μ : Fin 3, ∑ ν : Fin 3, (if μ < ν then 1 - nReTr (plaq3 U x μ ν) else 0)
        ≤ ∑ _μ : Fin 3, (3 * 2 : ℝ) := Finset.sum_le_sum fun μ _ => h3 x μ
      _ = 3 * (3 * 2) := sum_const_fin3 _
  calc _ ≤ ∑ _x : Fin 3 → Fin L, (3 * (3 * 2) : ℝ) := Finset.sum_le_sum fun x _ => h4 x
    _ = 18 * (Fintype.card (Fin 3 → Fin L) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem card_link (L : ℕ) : Fintype.card (SliceIdx L) = Fintype.card (Fin 3 → Fin L) * 3 := by
  first
    | rw [Fintype.card_prod, Fintype.card_fin]
    | simp [Fintype.card_prod]

theorem kSlice_close (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    (ha : β * (Fintype.card (Fin 3 → Fin L) : ℝ) ≤ 1 / 100) (u v : SliceConfig L) :
    |kSlice L β u v - 1| ≤ 1 / 3 := by
  have hw : ∀ U : SliceConfig L, 9 / 10 ≤ sliceWeight L β U ∧ sliceWeight L β U ≤ 1 := by
    intro U
    have hS := sliceSpatialAction_le L β hβ U
    have hS0 := sliceSpatialAction_nonneg (L := L) hβ U
    have hexp := Real.add_one_le_exp (-(sliceSpatialAction L β U) / 2)
    unfold sliceWeight
    constructor
    · linarith
    · exact Real.exp_le_one_iff.mpr (by linarith)
  have hP : 9 / 10 ≤ ∏ l : SliceIdx L, Real.exp (β * nReTr ((u l)⁻¹ * v l)) ∧
      ∏ l : SliceIdx L, Real.exp (β * nReTr ((u l)⁻¹ * v l)) ≤ 4 / 3 := by
    rw [← Real.exp_sum]
    have hcard : ((Fintype.card (SliceIdx L) : ℕ) : ℝ)
        = 3 * (Fintype.card (Fin 3 → Fin L) : ℝ) := by
      rw [card_link]; push_cast; ring
    have hs_hi : ∑ l : SliceIdx L, β * nReTr ((u l)⁻¹ * v l)
        ≤ (Fintype.card (SliceIdx L) : ℝ) * β := by
      calc ∑ l : SliceIdx L, β * nReTr ((u l)⁻¹ * v l) ≤ ∑ _l : SliceIdx L, β :=
            Finset.sum_le_sum fun l _ => mul_le_of_le_one_right hβ (nReTr_le_one _)
        _ = (Fintype.card (SliceIdx L) : ℝ) * β := by
            first
              | rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              | simp
    have hs_lo : -((Fintype.card (SliceIdx L) : ℝ) * β)
        ≤ ∑ l : SliceIdx L, β * nReTr ((u l)⁻¹ * v l) := by
      calc -((Fintype.card (SliceIdx L) : ℝ) * β) = ∑ _l : SliceIdx L, (-β) := by
            first
              | rw [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              | simp
        _ ≤ ∑ l : SliceIdx L, β * nReTr ((u l)⁻¹ * v l) :=
            Finset.sum_le_sum fun l _ => by
              have hh := mul_nonneg hβ (show (0 : ℝ) ≤ nReTr ((u l)⁻¹ * v l) + 1 by
                linarith [neg_one_le_nReTr ((u l)⁻¹ * v l)])
              linarith
    rw [hcard] at hs_hi hs_lo
    refine exp_two_sided ?_
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨hu1, hu2⟩ := hw u
  obtain ⟨hv1, hv2⟩ := hw v
  obtain ⟨hp1, hp2⟩ := hP
  have h0u : 0 ≤ sliceWeight L β u := by linarith
  have h0v : 0 ≤ sliceWeight L β v := by linarith
  have hP0 : 0 ≤ ∏ l : SliceIdx L, Real.exp (β * nReTr ((u l)⁻¹ * v l)) := by linarith
  have hlo := mul_le_mul (mul_le_mul hu1 hv1 (by norm_num) h0u) hp1 (by norm_num)
    (mul_nonneg h0u h0v)
  have hhi := mul_le_mul (mul_le_mul hu2 hv2 h0v zero_le_one) hp2 hP0 (by norm_num)
  unfold kSlice
  rw [abs_le]
  constructor <;> nlinarith [hlo, hhi]

theorem gap_small_beta (L : ℕ) [NeZero L] :
    ∃ β₀ > 0, ∀ β, 0 ≤ β → β ≤ β₀ → HasGap (Tphys L β) (Real.log 2) := by
  have hn : (0 : ℝ) < (Fintype.card (Fin 3 → Fin L) : ℝ) := by
    have h : 0 < Fintype.card (Fin 3 → Fin L) := by
      first
        | exact Fintype.card_pos
        | exact Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, Nat.pos_of_neZero L⟩⟩
    exact_mod_cast h
  refine ⟨(1 / 100) / (Fintype.card (Fin 3 → Fin L) : ℝ), div_pos (by norm_num) hn,
    fun β hβ hβ0 => ?_⟩
  have ha : β * (Fintype.card (Fin 3 → Fin L) : ℝ) ≤ 1 / 100 := (le_div_iff₀ hn).mp hβ0
  have hC : ∀ u v : SliceConfig L, |kSlice L β u v - 1| ≤ 1 / 3 := kSlice_close L hβ ha
  have hlow := norm_Tphys_ge L β (by norm_num : (0 : ℝ) ≤ 1 / 3) hC
  unfold HasGap
  refine ⟨Real.log_pos (by norm_num), ?_, oneL L, fun f hf => ?_⟩
  · intro h
    rw [h, norm_zero] at hlow
    norm_num at hlow
  · have h1 := core_upper L β (by norm_num : (0 : ℝ) ≤ 1 / 3) hC f hf
    have h2 : Real.exp (-Real.log 2) = 2⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
    rw [h2]
    have h3 := mul_nonneg (sub_nonneg.mpr (show (2 / 3 : ℝ) ≤ ‖Tphys L β‖ by linarith))
      (sq_nonneg ‖f‖)
    nlinarith [h1, h3]

#print axioms gap_beta_zero
#print axioms gap_small_beta

end YM3
