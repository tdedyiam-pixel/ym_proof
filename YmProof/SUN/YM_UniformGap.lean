import Mathlib
import YmProof.SUN.YM_Perron
import YmProof.SUN.YM_Corr_Formula
import YmProof.SUN.YM_Moment

open MeasureTheory InnerProductSpace Filter Topology

set_option maxHeartbeats 1000000

/-!
# Task C, final step : the volume-uniform gap `gap_uniform`

For all `L ≥ 1` and `0 ≤ β ≤ 1/36`, the physical transfer operator `Tphys L β` has
`HasGap (Tphys L β) (Real.log (3/2))`.

* C3 : kernel asymptotics `Kk (j+1) x y / lam^(j+2) → ψ x ψ y` (uniformly, geometric rate),
* C4 : pass `N → ∞` in `wilson_decay` using the correlation formula of `YM_Corr_Formula`,
* C5 : `YMN.Moment.moment_gap`,
* C6 : bounded functions are dense in `L²`, then the gap holds on all of `ψ^⊥`.
-/

namespace YMN
variable [Rank]
namespace UG

/-! ## 1. generic Hilbert-space lemmas -/

section Generic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem smul_pow_apply (T : H →L[ℝ] H) (c : ℝ) (n : ℕ) (x : H) :
    ((c • T) ^ n) x = c ^ n • (T ^ n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have e1 : (c • T) ^ (n + 1) = (c • T) * (c • T) ^ n := pow_succ' _ _
    have e2 : T ^ (n + 1) = T * T ^ n := pow_succ' _ _
    rw [e1, e2, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ih,
      ContinuousLinearMap.smul_apply, map_smul, smul_smul, pow_succ']

theorem pow_succ_apply (T : H →L[ℝ] H) (j : ℕ) (x : H) : (T ^ (j + 1)) x = T ((T ^ j) x) := by
  rw [pow_succ', ContinuousLinearMap.mul_apply]

theorem pow_eig (T : H →L[ℝ] H) (ψ : H) (lam : ℝ) (hT : T ψ = lam • ψ) (j : ℕ) :
    (T ^ j) ψ = lam ^ j • ψ := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ_apply, ih, map_smul, hT, smul_smul, pow_succ]

theorem perp_step (T : H →L[ℝ] H) (hP : PosSymm T) (ψ : H) (lam lam1 : ℝ)
    (hT : T ψ = lam • ψ) (hl1 : 0 ≤ lam1)
    (hgap : ∀ f : H, ⟪ψ, f⟫_ℝ = 0 → ⟪T f, f⟫_ℝ ≤ lam1 * ‖f‖ ^ 2)
    (v : H) (hv : ⟪ψ, v⟫_ℝ = 0) : ⟪ψ, T v⟫_ℝ = 0 ∧ ‖T v‖ ≤ lam1 * ‖v‖ := by
  have hu : ⟪ψ, T v⟫_ℝ = 0 := by
    rw [← hP.symm ψ v, hT, real_inner_smul_left, hv, mul_zero]
  refine ⟨hu, ?_⟩
  have cs := cs_of_posSymm hP v (T v)
  have a1 := hgap v hv
  have a2 := hgap (T v) hu
  have a3 := hP.nonneg v
  have a4 := hP.nonneg (T v)
  have e : ⟪T v, T v⟫_ℝ = ‖T v‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [e] at cs
  have key : (‖T v‖ ^ 2) ^ 2 ≤ (lam1 * ‖v‖ ^ 2) * (lam1 * ‖T v‖ ^ 2) :=
    cs.trans (mul_le_mul a1 a2 a4 (mul_nonneg hl1 (sq_nonneg _)))
  rcases eq_or_lt_of_le (norm_nonneg (T v)) with h0 | hpos
  · rw [← h0]; exact mul_nonneg hl1 (norm_nonneg _)
  · have hs2 : 0 < ‖T v‖ ^ 2 := pow_pos hpos 2
    have h3 : ‖T v‖ ^ 2 * ‖T v‖ ^ 2 ≤ (lam1 ^ 2 * ‖v‖ ^ 2) * ‖T v‖ ^ 2 := by nlinarith [key]
    have h4 : ‖T v‖ ^ 2 ≤ lam1 ^ 2 * ‖v‖ ^ 2 := le_of_mul_le_mul_right h3 hs2
    by_contra hlt
    push_neg at hlt
    have h5 := mul_self_lt_mul_self (mul_nonneg hl1 (norm_nonneg v)) hlt
    nlinarith [h4, h5]

theorem perp_pow (T : H →L[ℝ] H) (hP : PosSymm T) (ψ : H) (lam lam1 : ℝ)
    (hT : T ψ = lam • ψ) (hl1 : 0 ≤ lam1)
    (hgap : ∀ f : H, ⟪ψ, f⟫_ℝ = 0 → ⟪T f, f⟫_ℝ ≤ lam1 * ‖f‖ ^ 2) :
    ∀ (j : ℕ) (g : H), ⟪ψ, g⟫_ℝ = 0 →
      ⟪ψ, (T ^ j) g⟫_ℝ = 0 ∧ ‖(T ^ j) g‖ ≤ lam1 ^ j * ‖g‖ := by
  intro j
  induction j with
  | zero => intro g hg; simp [hg]
  | succ j ih =>
    intro g hg
    obtain ⟨h1, h2⟩ := ih g hg
    obtain ⟨h3, h4⟩ := perp_step T hP ψ lam lam1 hT hl1 hgap ((T ^ j) g) h1
    rw [pow_succ_apply]
    refine ⟨h3, h4.trans ?_⟩
    calc lam1 * ‖(T ^ j) g‖ ≤ lam1 * (lam1 ^ j * ‖g‖) := mul_le_mul_of_nonneg_left h2 hl1
      _ = lam1 ^ (j + 1) * ‖g‖ := by ring

end Generic

/-! ## 2. real-number lemmas -/

theorem alg_norm (K P B l l1 : ℝ) (j : ℕ) (hl : 0 < l)
    (h : |K - l ^ (j + 2) * P| ≤ B * l1 ^ j) :
    |K / l ^ (j + 2) - P| ≤ (B / l ^ 2) * (l1 / l) ^ j := by
  have hl0 : l ≠ 0 := hl.ne'
  have hc : 0 < l ^ (j + 2) := pow_pos hl _
  have e : K / l ^ (j + 2) - P = (K - l ^ (j + 2) * P) / l ^ (j + 2) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  have e2 : (B / l ^ 2) * (l1 / l) ^ j * l ^ (j + 2) = B * l1 ^ j := by
    rw [div_pow, pow_add]
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e2]
  exact h

theorem alg_ratio (Num Den n l : ℝ) (a b e : ℕ) (hl : l ≠ 0) (he : e = a + b) :
    Num / Den - (n / Den) * (n / Den) =
      (Num / l ^ a) / ((Den / l ^ e) * l ^ b)
        - ((n / l ^ e) / (Den / l ^ e)) * ((n / l ^ e) / (Den / l ^ e)) := by
  subst he
  by_cases hD : Den = 0
  · simp [hD]
  · have h1 : l ^ a ≠ 0 := pow_ne_zero _ hl
    have h2 : l ^ b ≠ 0 := pow_ne_zero _ hl
    rw [pow_add]
    first
      | (field_simp; done)
      | (field_simp; ring)

theorem tendsto_of_bound {a b : ℕ → ℝ} {l : ℝ} (h : ∀ j, |a j - l| ≤ b j)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto a atTop (𝓝 l) := by
  refine tendsto_sub_nhds_zero_iff.1 ?_
  refine squeeze_zero_norm (fun j => ?_) hb
  rw [Real.norm_eq_abs]
  exact h j

theorem geom_tendsto {D ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (M : ℝ) :
    Tendsto (fun j : ℕ => M * (D * ρ ^ j)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul D
  have h2 := h.const_mul M
  simpa using h2

/-! ## 3. the Perron data, as a structure -/

section Kernel
variable {L : ℕ} [NeZero L]

structure PD (L : ℕ) [NeZero L] (β : ℝ) (ψ : SliceConfig L → ℝ) (cmin cmax lam1 : ℝ) : Prop where
  cont : Continuous ψ
  cmin_pos : 0 < cmin
  bnd : ∀ x, cmin ≤ ψ x ∧ ψ x ≤ cmax
  norm1 : ∫ x, ψ x ^ 2 ∂(μSlice L) = 1
  lam_pos : 0 < ‖Tphys L β‖
  lam1_nn : 0 ≤ lam1
  lam1_lt : lam1 < ‖Tphys L β‖
  eig : ∀ x, ∫ y, kP L β x y * ψ y ∂(μSlice L) = ‖Tphys L β‖ * ψ x
  gap : ∀ f : Lp ℝ 2 (μSlice L), ∫ x, ψ x * f x ∂(μSlice L) = 0 →
    ⟪Tphys L β f, f⟫_ℝ ≤ lam1 * ‖f‖ ^ 2

variable {β : ℝ} {ψ : SliceConfig L → ℝ} {cmin cmax lam1 : ℝ}

theorem PD_exists (hβ : 0 ≤ β) :
    ∃ (ψ : SliceConfig L → ℝ) (cmin cmax lam1 : ℝ), PD L β ψ cmin cmax lam1 := by
  obtain ⟨ψ, cmin, cmax, lam1, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := Perron.perron_exists L β hβ
  exact ⟨ψ, cmin, cmax, lam1, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

theorem psi_abs (hD : PD L β ψ cmin cmax lam1) (x : SliceConfig L) : |ψ x| ≤ cmax := by
  have h := hD.bnd x
  have h2 := hD.cmin_pos
  rw [abs_of_pos (by linarith [h.1])]
  exact h.2

theorem cmax_nonneg (hD : PD L β ψ cmin cmax lam1) : 0 ≤ cmax := by
  have h := hD.bnd (fun _ => 1)
  linarith [hD.cmin_pos, h.1]

theorem exists_lp {f : SliceConfig L → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    ∃ e : Lp ℝ 2 (μSlice L), (e : SliceConfig L → ℝ) =ᵐ[μSlice L] f := by
  have hm : MemLp f 2 (μSlice L) :=
    MemLp.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)
  exact ⟨hm.toLp f, hm.coeFn_toLp⟩

theorem norm_le_of_ae_bdd (f : Lp ℝ 2 (μSlice L)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂(μSlice L), |f x| ≤ C) : ‖f‖ ≤ C := by
  have h1 : ‖f‖ ^ 2 ≤ C ^ 2 := by
    rw [norm_sq_Lp]
    have h2 : ∫ x, (f x) ^ 2 ∂(μSlice L) ≤ ∫ _x, C ^ 2 ∂(μSlice L) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (integrable_const _) ?_
      filter_upwards [h] with x hx
      have h3 := pow_le_pow_left₀ (abs_nonneg (f x)) hx 2
      rwa [sq_abs] at h3
    simpa using h2
  by_contra hlt
  push_neg at hlt
  have h5 := mul_self_lt_mul_self hC hlt
  nlinarith [h1, h5]

theorem psiL_props (hD : PD L β ψ cmin cmax lam1) {psiL : Lp ℝ 2 (μSlice L)}
    (hpsi : (psiL : SliceConfig L → ℝ) =ᵐ[μSlice L] ψ) :
    Tphys L β psiL = ‖Tphys L β‖ • psiL ∧ ‖psiL‖ = 1 := by
  refine ⟨?_, ?_⟩
  · apply Lp.ext
    filter_upwards [Perron.Tphys_apply_ae β psiL, Lp.coeFn_smul ‖Tphys L β‖ psiL, hpsi]
      with x h1 h2 h3
    have e1 : ∫ y, kP L β x y * psiL y ∂(μSlice L) = ∫ y, kP L β x y * ψ y ∂(μSlice L) :=
      integral_congr_ae (by filter_upwards [hpsi] with y hy; rw [hy])
    rw [h1, h2, e1, hD.eig x, Pi.smul_apply, smul_eq_mul, h3]
  · have h1 : ‖psiL‖ ^ 2 = 1 := by
      rw [norm_sq_Lp, ← hD.norm1]
      exact integral_congr_ae (by filter_upwards [hpsi] with x hx; rw [hx])
    have h0 := norm_nonneg psiL
    nlinarith

theorem gap_lp (hD : PD L β ψ cmin cmax lam1) {psiL : Lp ℝ 2 (μSlice L)}
    (hpsi : (psiL : SliceConfig L → ℝ) =ᵐ[μSlice L] ψ) :
    ∀ f : Lp ℝ 2 (μSlice L), ⟪psiL, f⟫_ℝ = 0 → ⟪Tphys L β f, f⟫_ℝ ≤ lam1 * ‖f‖ ^ 2 := by
  intro f hf
  apply hD.gap f
  rw [inner_Lp_eq] at hf
  have e : ∫ x, ψ x * f x ∂(μSlice L) = ∫ x, psiL x * f x ∂(μSlice L) :=
    integral_congr_ae (by filter_upwards [hpsi] with x hx; rw [hx])
  rw [e]
  exact hf

/-! ## 4. kernel asymptotics (C3) -/

theorem exists_col (β : ℝ) (y : SliceConfig L) :
    ∃ w : Lp ℝ 2 (μSlice L), (w : SliceConfig L → ℝ) =ᵐ[μSlice L] fun z => kP L β z y := by
  obtain ⟨C, hC0, hC⟩ := kP_bdd (L := L) β
  have hm : Measurable fun z : SliceConfig L => kP L β z y :=
    Measurable.comp (g := Function.uncurry (kP L β)) (f := fun z : SliceConfig L => (z, y))
      (kP_meas β) (measurable_id.prodMk measurable_const)
  exact exists_lp hm (fun z => hC z y)

theorem Tpow_col (β : ℝ) (y : SliceConfig L) {w : Lp ℝ 2 (μSlice L)}
    (hw : (w : SliceConfig L → ℝ) =ᵐ[μSlice L] fun z => kP L β z y) (j : ℕ) :
    (((Tphys L β) ^ j) w : SliceConfig L → ℝ) =ᵐ[μSlice L] fun z => Kk β j z y := by
  induction j with
  | zero => simpa only [pow_zero, ContinuousLinearMap.one_apply, Kk_zero] using hw
  | succ j ih =>
    obtain ⟨hmeasP, CP, hCP0, hCP⟩ := goodK_kP (L := L) β
    have e : ((Tphys L β) ^ (j + 1)) w = Tphys L β (((Tphys L β) ^ j) w) := by
      rw [pow_succ', ContinuousLinearMap.mul_apply]
    rw [e]
    have h1 := kernelOp_ae hmeasP hCP0 hCP (kP_symm β) (Tphys_isKernelOp β)
      (((Tphys L β) ^ j) w)
    filter_upwards [h1] with z hz
    rw [hz]
    have h3 : ∫ u, kP L β z u * (((Tphys L β) ^ j) w) u ∂(μSlice L)
        = ∫ u, kP L β z u * Kk β j u y ∂(μSlice L) := by
      refine integral_congr_ae ?_
      filter_upwards [ih] with u hu
      rw [hu]
    rw [h3, Kk_succ]
    rfl

theorem Kk_inner (β : ℝ) (j : ℕ) (x y : SliceConfig L) {wx wy : Lp ℝ 2 (μSlice L)}
    (hx : (wx : SliceConfig L → ℝ) =ᵐ[μSlice L] fun z => kP L β z x)
    (hy : (wy : SliceConfig L → ℝ) =ᵐ[μSlice L] fun z => kP L β z y) :
    Kk β (j + 1) x y = ⟪wx, ((Tphys L β) ^ j) wy⟫_ℝ := by
  rw [inner_Lp_eq]
  have h1 := Tpow_col β y hy j
  rw [Kk_succ]
  show ∫ z, kP L β x z * Kk β j z y ∂(μSlice L) = _
  refine integral_congr_ae ?_
  filter_upwards [hx, h1] with z hz1 hz2
  rw [hz1, hz2, kP_symm β z x]

theorem inner_psi_col (hD : PD L β ψ cmin cmax lam1) {psiL w : Lp ℝ 2 (μSlice L)}
    (hpsi : (psiL : SliceConfig L → ℝ) =ᵐ[μSlice L] ψ) (y : SliceConfig L)
    (hw : (w : SliceConfig L → ℝ) =ᵐ[μSlice L] fun z => kP L β z y) :
    ⟪psiL, w⟫_ℝ = ‖Tphys L β‖ * ψ y := by
  rw [inner_Lp_eq, ← hD.eig y]
  refine integral_congr_ae ?_
  filter_upwards [hpsi, hw] with z h1 h2
  rw [h1, h2, kP_symm β z y, mul_comm]

theorem Kk_asymp (hD : PD L β ψ cmin cmax lam1) (hβ : 0 ≤ β) {Cb : ℝ} (hC0 : 0 ≤ Cb)
    (hC : ∀ x y, |kP L β x y| ≤ Cb) (j : ℕ) (x y : SliceConfig L) :
    |Kk β (j + 1) x y - ‖Tphys L β‖ ^ (j + 2) * (ψ x * ψ y)|
      ≤ Cb * (Cb + ‖Tphys L β‖ * cmax) * lam1 ^ j := by
  obtain ⟨psiL, hpsi⟩ := exists_lp (L := L) hD.cont.measurable (psi_abs hD)
  obtain ⟨wx, hwx⟩ := exists_col (L := L) β x
  obtain ⟨wy, hwy⟩ := exists_col (L := L) β y
  obtain ⟨hT, hn⟩ := psiL_props hD hpsi
  have hP := Tphys_posSymm (L := L) β hβ
  have hlam := hD.lam_pos
  have hgap := gap_lp hD hpsi
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ‖Tphys L β‖ * ψ y := ⟨_, rfl⟩
  obtain ⟨rL, hrL⟩ : ∃ rL : Lp ℝ 2 (μSlice L), rL = wy - a • psiL := ⟨_, rfl⟩
  have hperp : ⟪psiL, rL⟫_ℝ = 0 := by
    rw [hrL, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn,
      inner_psi_col hD hpsi y hwy, ha]
    ring
  have hwy' : wy = rL + a • psiL := by rw [hrL]; abel
  have hpow : ((Tphys L β) ^ j) wy
      = ((Tphys L β) ^ j) rL + (a * ‖Tphys L β‖ ^ j) • psiL := by
    rw [hwy', map_add, map_smul, pow_eig (Tphys L β) psiL ‖Tphys L β‖ hT j, smul_smul]
  have hK : Kk β (j + 1) x y
      = ⟪wx, ((Tphys L β) ^ j) rL⟫_ℝ + ‖Tphys L β‖ ^ (j + 2) * (ψ x * ψ y) := by
    rw [Kk_inner β j x y hwx hwy, hpow, inner_add_right, real_inner_smul_right,
      real_inner_comm psiL wx, inner_psi_col hD hpsi x hwx, ha]
    ring
  have hbx : ‖wx‖ ≤ Cb := norm_le_of_ae_bdd wx hC0 (by
    filter_upwards [hwx] with z hz
    rw [hz]
    exact hC z x)
  have hby : ‖wy‖ ≤ Cb := norm_le_of_ae_bdd wy hC0 (by
    filter_upwards [hwy] with z hz
    rw [hz]
    exact hC z y)
  have hlam0 : 0 ≤ ‖Tphys L β‖ := norm_nonneg _
  have hapsi : |a| ≤ ‖Tphys L β‖ * cmax := by
    rw [ha, abs_mul, abs_of_nonneg hlam0]
    exact mul_le_mul_of_nonneg_left (psi_abs hD y) hlam0
  have hr : ‖rL‖ ≤ Cb + ‖Tphys L β‖ * cmax := by
    rw [hrL]
    calc ‖wy - a • psiL‖ ≤ ‖wy‖ + ‖a • psiL‖ := norm_sub_le _ _
      _ = ‖wy‖ + |a| := by rw [norm_smul, hn, Real.norm_eq_abs, mul_one]
      _ ≤ Cb + ‖Tphys L β‖ * cmax := add_le_add hby hapsi
  obtain ⟨_, hpb⟩ := perp_pow (Tphys L β) hP psiL ‖Tphys L β‖ lam1 hT hD.lam1_nn hgap j rL hperp
  rw [hK, add_sub_cancel_right]
  calc |⟪wx, ((Tphys L β) ^ j) rL⟫_ℝ| ≤ ‖wx‖ * ‖((Tphys L β) ^ j) rL‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ Cb * (lam1 ^ j * (Cb + ‖Tphys L β‖ * cmax)) :=
        mul_le_mul hbx (hpb.trans (mul_le_mul_of_nonneg_left hr (pow_nonneg hD.lam1_nn j)))
          (norm_nonneg _) hC0
    _ = Cb * (Cb + ‖Tphys L β‖ * cmax) * lam1 ^ j := by ring

theorem asymp_norm (hD : PD L β ψ cmin cmax lam1) (hβ : 0 ≤ β) :
    ∃ D ρ : ℝ, 0 ≤ D ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (j : ℕ) (x y : SliceConfig L),
      |Kk β (j + 1) x y / ‖Tphys L β‖ ^ (j + 2) - ψ x * ψ y| ≤ D * ρ ^ j := by
  obtain ⟨Cb, hC0, hC⟩ := kP_bdd (L := L) β
  have hlam := hD.lam_pos
  have hcmax := cmax_nonneg hD
  refine ⟨Cb * (Cb + ‖Tphys L β‖ * cmax) / ‖Tphys L β‖ ^ 2, lam1 / ‖Tphys L β‖, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg hC0 (add_nonneg hC0 (mul_nonneg hlam.le hcmax))) (sq_nonneg _)
  · exact div_nonneg hD.lam1_nn hlam.le
  · exact (div_lt_one hlam).2 hD.lam1_lt
  · intro j x y
    exact alg_norm _ _ _ _ _ j hlam (Kk_asymp hD hβ hC0 hC j x y)

end Kernel

end UG
end YMN

namespace YMN
variable [Rank]
namespace UG

/-! ## 5. kernels : closure properties and iterated integrals -/

section GoodKs
variable {L : ℕ} [NeZero L]

theorem goodK_mul {k1 k2 : SliceConfig L → SliceConfig L → ℝ} (h1 : GoodK k1) (h2 : GoodK k2) :
    GoodK (fun x y => k1 x y * k2 x y) := by
  obtain ⟨m1, C1, hC1, b1⟩ := h1
  obtain ⟨m2, C2, hC2, b2⟩ := h2
  refine ⟨?_, C1 * C2, mul_nonneg hC1 hC2, fun x y => ?_⟩
  · have m1' : Measurable fun q : SliceConfig L × SliceConfig L => k1 q.1 q.2 := m1
    have m2' : Measurable fun q : SliceConfig L × SliceConfig L => k2 q.1 q.2 := m2
    exact m1'.mul m2'
  · rw [abs_mul]
    exact mul_le_mul (b1 x y) (b2 x y) (abs_nonneg _) hC1

theorem goodK_swap {k : SliceConfig L → SliceConfig L → ℝ} (h : GoodK k) :
    GoodK (fun x y => k y x) := by
  obtain ⟨m, C, hC, b⟩ := h
  refine ⟨?_, C, hC, fun x y => b y x⟩
  have m' : Measurable fun q : SliceConfig L × SliceConfig L => k q.1 q.2 := m
  have m2 : Measurable fun q : SliceConfig L × SliceConfig L => k q.2 q.1 :=
    Measurable.comp (g := fun q : SliceConfig L × SliceConfig L => k q.1 q.2)
      (f := Prod.swap) m' measurable_swap
  exact m2

theorem goodK_left {F : SliceConfig L → ℝ} (hF : Measurable F) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ x, |F x| ≤ a) : GoodK (fun x _ => F x) := by
  refine ⟨?_, a, ha0, fun x _ => ha x⟩
  have h : Measurable fun q : SliceConfig L × SliceConfig L => F q.1 := hF.comp measurable_fst
  exact h

theorem goodK_right {G : SliceConfig L → ℝ} (hG : Measurable G) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ y, |G y| ≤ b) : GoodK (fun _ y => G y) := by
  refine ⟨?_, b, hb0, fun _ y => hb y⟩
  have h : Measurable fun q : SliceConfig L × SliceConfig L => G q.2 := hG.comp measurable_snd
  exact h

theorem goodK_swap_div {k : SliceConfig L → SliceConfig L → ℝ} (h : GoodK k) (c : ℝ) :
    GoodK (fun x y => k y x / c) := by
  obtain ⟨m, C, hC, b⟩ := goodK_swap h
  refine ⟨?_, C / |c|, div_nonneg hC (abs_nonneg _), fun x y => ?_⟩
  · have m' : Measurable fun q : SliceConfig L × SliceConfig L => k q.2 q.1 := m
    have m2 : Measurable fun q : SliceConfig L × SliceConfig L => k q.2 q.1 / c := m'.div_const c
    exact m2
  · rw [abs_div]
    exact div_le_div_of_nonneg_right (b x y) (abs_nonneg c)

theorem abs_integral_le_of_bdd {f : SliceConfig L → ℝ} {ε : ℝ} (h : ∀ y, |f y| ≤ ε) :
    |∫ y, f y ∂(μSlice L)| ≤ ε := by
  have h1 := norm_integral_le_of_norm_le_const (μ := μSlice L) (f := f) (C := ε)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact h y)
  have h2 : (μSlice L).real Set.univ = 1 := by simp
  rw [h2, mul_one, Real.norm_eq_abs] at h1
  exact h1

theorem iter_sub_le {u v : SliceConfig L → SliceConfig L → ℝ} (hu : GoodK u) (hv : GoodK v)
    {ε : ℝ} (hε : ∀ x y, |u x y - v x y| ≤ ε) :
    |∫ x, ∫ y, u x y ∂(μSlice L) ∂(μSlice L) - ∫ x, ∫ y, v x y ∂(μSlice L) ∂(μSlice L)| ≤ ε := by
  obtain ⟨mu, Cu, hCu0, bu⟩ := hu
  obtain ⟨mv, Cv, hCv0, bv⟩ := hv
  have mu' : Measurable fun q : SliceConfig L × SliceConfig L => u q.1 q.2 := mu
  have mv' : Measurable fun q : SliceConfig L × SliceConfig L => v q.1 q.2 := mv
  have secu : ∀ x, Measurable fun y => u x y := fun x =>
    Measurable.comp (g := fun q : SliceConfig L × SliceConfig L => u q.1 q.2)
      (f := fun y => (x, y)) mu' (measurable_const.prodMk measurable_id)
  have secv : ∀ x, Measurable fun y => v x y := fun x =>
    Measurable.comp (g := fun q : SliceConfig L × SliceConfig L => v q.1 q.2)
      (f := fun y => (x, y)) mv' (measurable_const.prodMk measurable_id)
  have iu : ∀ x, Integrable (fun y => u x y) (μSlice L) :=
    fun x => integrable_of_bdd (secu x) (fun y => bu x y)
  have iv : ∀ x, Integrable (fun y => v x y) (μSlice L) :=
    fun x => integrable_of_bdd (secv x) (fun y => bv x y)
  have mIu : Measurable fun x => ∫ y, u x y ∂(μSlice L) :=
    (mu'.stronglyMeasurable.integral_prod_right' (ν := μSlice L)).measurable
  have mIv : Measurable fun x => ∫ y, v x y ∂(μSlice L) :=
    (mv'.stronglyMeasurable.integral_prod_right' (ν := μSlice L)).measurable
  have bIu : ∀ x, |∫ y, u x y ∂(μSlice L)| ≤ Cu :=
    fun x => abs_integral_le_of_bdd (fun y => bu x y)
  have bIv : ∀ x, |∫ y, v x y ∂(μSlice L)| ≤ Cv :=
    fun x => abs_integral_le_of_bdd (fun y => bv x y)
  have IIu : Integrable (fun x => ∫ y, u x y ∂(μSlice L)) (μSlice L) := integrable_of_bdd mIu bIu
  have IIv : Integrable (fun x => ∫ y, v x y ∂(μSlice L)) (μSlice L) := integrable_of_bdd mIv bIv
  have e1 : ∀ x, ∫ y, u x y ∂(μSlice L) - ∫ y, v x y ∂(μSlice L)
      = ∫ y, (u x y - v x y) ∂(μSlice L) := fun x => (integral_sub (iu x) (iv x)).symm
  rw [← integral_sub IIu IIv]
  refine abs_integral_le_of_bdd (fun x => ?_)
  show |∫ y, u x y ∂(μSlice L) - ∫ y, v x y ∂(μSlice L)| ≤ ε
  rw [e1 x]
  exact abs_integral_le_of_bdd (fun y => hε x y)

end GoodKs

/-! ## 6. convergence of the normalised integrals -/

section Conv
variable {L : ℕ} [NeZero L] {β : ℝ} {ψ : SliceConfig L → ℝ} {cmin cmax lam1 : ℝ}

theorem num_tendsto (hD : PD L β ψ cmin cmax lam1) (hβ : 0 ≤ β)
    {F G : SliceConfig L → ℝ} (hF : Measurable F) (hG : Measurable G) {a b : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hFa : ∀ u, |F u| ≤ a) (hGb : ∀ u, |G u| ≤ b) (s : ℕ) :
    Tendsto (fun j : ℕ =>
        (∫ x, ∫ y, F x * Kk β s x y * G y * Kk β (j + 1) y x ∂(μSlice L) ∂(μSlice L))
          / ‖Tphys L β‖ ^ (j + 2)) atTop
      (𝓝 (∫ x, ∫ y, F x * Kk β s x y * G y * (ψ y * ψ x) ∂(μSlice L) ∂(μSlice L))) := by
  obtain ⟨D, ρ, hD0, hρ0, hρ1, hasy⟩ := asymp_norm hD hβ
  have hPg : GoodK (fun x y => F x * Kk β s x y * G y) :=
    goodK_mul (goodK_mul (goodK_left hF ha0 hFa) (goodK_Kk β s)) (goodK_right hG hb0 hGb)
  have hpsi_m : Measurable ψ := hD.cont.measurable
  have hcm := cmax_nonneg hD
  have hψψ : GoodK (fun x y : SliceConfig L => ψ y * ψ x) :=
    goodK_mul (goodK_right hpsi_m hcm (psi_abs hD)) (goodK_left hpsi_m hcm (psi_abs hD))
  have hv : GoodK (fun x y => F x * Kk β s x y * G y * (ψ y * ψ x)) := goodK_mul hPg hψψ
  have hPg' := hPg
  obtain ⟨_, MP, hMP0, hMP⟩ := hPg'
  have hj : ∀ j : ℕ,
      |(∫ x, ∫ y, F x * Kk β s x y * G y * Kk β (j + 1) y x ∂(μSlice L) ∂(μSlice L))
          / ‖Tphys L β‖ ^ (j + 2)
        - ∫ x, ∫ y, F x * Kk β s x y * G y * (ψ y * ψ x) ∂(μSlice L) ∂(μSlice L)|
      ≤ MP * (D * ρ ^ j) := by
    intro j
    have hu : GoodK (fun x y => F x * Kk β s x y * G y
        * (Kk β (j + 1) y x / ‖Tphys L β‖ ^ (j + 2))) :=
      goodK_mul hPg (goodK_swap_div (goodK_Kk β (j + 1)) _)
    have e : ∫ x, ∫ y, F x * Kk β s x y * G y * (Kk β (j + 1) y x / ‖Tphys L β‖ ^ (j + 2))
            ∂(μSlice L) ∂(μSlice L)
        = (∫ x, ∫ y, F x * Kk β s x y * G y * Kk β (j + 1) y x ∂(μSlice L) ∂(μSlice L))
            / ‖Tphys L β‖ ^ (j + 2) := by
      rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      ring
    have h := iter_sub_le hu hv (ε := MP * (D * ρ ^ j)) (fun x y => by
      have h1 : F x * Kk β s x y * G y * (Kk β (j + 1) y x / ‖Tphys L β‖ ^ (j + 2))
            - F x * Kk β s x y * G y * (ψ y * ψ x)
          = (F x * Kk β s x y * G y)
              * (Kk β (j + 1) y x / ‖Tphys L β‖ ^ (j + 2) - ψ y * ψ x) := by ring
      rw [h1, abs_mul]
      exact mul_le_mul (hMP x y) (hasy j y x) (abs_nonneg _) hMP0)
    rw [e] at h
    exact h
  exact tendsto_of_bound hj (geom_tendsto (D := D) hρ0 hρ1 MP)

theorem diag_tendsto (hD : PD L β ψ cmin cmax lam1) (hβ : 0 ≤ β)
    {F : SliceConfig L → ℝ} (hF : Measurable F) {a : ℝ} (ha0 : 0 ≤ a)
    (hFa : ∀ u, |F u| ≤ a) :
    Tendsto (fun i : ℕ => (∫ x, F x * Kk β (i + 1) x x ∂(μSlice L)) / ‖Tphys L β‖ ^ (i + 2))
      atTop (𝓝 (∫ x, F x * (ψ x * ψ x) ∂(μSlice L))) := by
  obtain ⟨D, ρ, hD0, hρ0, hρ1, hasy⟩ := asymp_norm hD hβ
  have hpsi_m : Measurable ψ := hD.cont.measurable
  have hcm := cmax_nonneg hD
  have hj : ∀ i : ℕ,
      |(∫ x, F x * Kk β (i + 1) x x ∂(μSlice L)) / ‖Tphys L β‖ ^ (i + 2)
        - ∫ x, F x * (ψ x * ψ x) ∂(μSlice L)| ≤ a * (D * ρ ^ i) := by
    intro i
    obtain ⟨hKm, CK, hCK0, hCK⟩ := goodK_Kk (L := L) β (i + 1)
    have hdiag : Measurable fun x : SliceConfig L => Kk β (i + 1) x x :=
      Measurable.comp (g := Function.uncurry (Kk β (i + 1))) (f := fun x : SliceConfig L => (x, x))
        hKm (measurable_id.prodMk measurable_id)
    have hu_m : Measurable fun x => F x * (Kk β (i + 1) x x / ‖Tphys L β‖ ^ (i + 2)) :=
      hF.mul (hdiag.div_const _)
    have hu_i : Integrable (fun x => F x * (Kk β (i + 1) x x / ‖Tphys L β‖ ^ (i + 2)))
        (μSlice L) :=
      integrable_of_bdd hu_m (C := a * (CK / |‖Tphys L β‖ ^ (i + 2)|)) (fun x => by
        rw [abs_mul, abs_div]
        exact mul_le_mul (hFa x) (div_le_div_of_nonneg_right (hCK x x) (abs_nonneg _))
          (by positivity) ha0)
    have hv_m : Measurable fun x => F x * (ψ x * ψ x) := hF.mul (hpsi_m.mul hpsi_m)
    have hv_i : Integrable (fun x => F x * (ψ x * ψ x)) (μSlice L) :=
      integrable_of_bdd hv_m (C := a * (cmax * cmax)) (fun x => by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hFa x)
          (mul_le_mul (psi_abs hD x) (psi_abs hD x) (abs_nonneg _) hcm) (by positivity) ha0)
    have e : ∫ x, F x * (Kk β (i + 1) x x / ‖Tphys L β‖ ^ (i + 2)) ∂(μSlice L)
        = (∫ x, F x * Kk β (i + 1) x x ∂(μSlice L)) / ‖Tphys L β‖ ^ (i + 2) := by
      rw [← integral_div]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [← e, ← integral_sub hu_i hv_i]
    refine abs_integral_le_of_bdd (fun x => ?_)
    have h1 : F x * (Kk β (i + 1) x x / ‖Tphys L β‖ ^ (i + 2)) - F x * (ψ x * ψ x)
        = F x * (Kk β (i + 1) x x / ‖Tphys L β‖ ^ (i + 2) - ψ x * ψ x) := by ring
    show |F x * (Kk β (i + 1) x x / ‖Tphys L β‖ ^ (i + 2)) - F x * (ψ x * ψ x)|
      ≤ a * (D * ρ ^ i)
    rw [h1, abs_mul]
    exact mul_le_mul (hFa x) (hasy i x x) (abs_nonneg _) ha0
  exact tendsto_of_bound hj (geom_tendsto (D := D) hρ0 hρ1 a)

end Conv

/-! ## 7. cyclic distance on `Fin N` -/

theorem cyc_min_ge {N : ℕ} [NeZero N] (t : ℕ) (htN : t < N) (ht : 0 < t) (h2 : 2 * t ≤ N) :
    t ≤ min ((⟨t, htN⟩ : Fin N) - 0).val ((0 : Fin N) - ⟨t, htN⟩).val := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have e1 : ((⟨t, htN⟩ : Fin N) - 0).val = t := by simp
  have e3 : (⟨t, htN⟩ : Fin N) + ((0 : Fin N) - ⟨t, htN⟩) = 0 := by abel
  have h3 := congrArg Fin.val e3
  rw [Fin.val_add, Fin.val_zero] at h3
  have hl := ((0 : Fin N) - ⟨t, htN⟩).isLt
  have h4 : t + ((0 : Fin N) - ⟨t, htN⟩).val < 2 * N := by omega
  rcases Wil.sum_mod_zero_cases (t + ((0 : Fin N) - ⟨t, htN⟩).val) N hN h4 h3 with h | h
  · omega
  · rw [e1]
    omega

/-! ## 8. C4 : the limit `N → ∞` in `wilson_decay` -/

section C4
variable {L : ℕ} [NeZero L] {β : ℝ} {ψ : SliceConfig L → ℝ} {cmin cmax lam1 : ℝ}

theorem nlim_bound (hD : PD L β ψ cmin cmax lam1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 36)
    {F : SliceConfig L → ℝ} (hF : Measurable F) {a : ℝ} (ha0 : 0 ≤ a)
    (hFa : ∀ u, |F u| ≤ a) (s : ℕ) :
    (∫ x, ∫ y, F x * Kk β s x y * F y * (ψ y * ψ x) ∂(μSlice L) ∂(μSlice L))
        / ‖Tphys L β‖ ^ (s + 1)
      - (∫ x, F x * (ψ x * ψ x) ∂(μSlice L)) * (∫ x, F x * (ψ x * ψ x) ∂(μSlice L))
      ≤ 32 * (2 * a) * ((Fintype.card (SliceIdx L) : ℝ) * (2 * a)) * (2 / 3) ^ (s + 1) := by
  have hlam := hD.lam_pos
  have hlam0 : ‖Tphys L β‖ ≠ 0 := hlam.ne'
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ x, F x * (ψ x * ψ x) ∂(μSlice L) := ⟨_, rfl⟩
  obtain ⟨Nl, hNl⟩ : ∃ Nl : ℝ,
      Nl = ∫ x, ∫ y, F x * Kk β s x y * F y * (ψ y * ψ x) ∂(μSlice L) ∂(μSlice L) := ⟨_, rfl⟩
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ,
      Kb = 32 * (2 * a) * ((Fintype.card (SliceIdx L) : ℝ) * (2 * a)) * (2 / 3) ^ (s + 1) :=
    ⟨_, rfl⟩
  rw [← hc, ← hNl, ← hKb]
  obtain ⟨Nm, hNm⟩ : ∃ Nm : ℕ → ℝ, ∀ j, Nm j
      = ∫ x, ∫ y, F x * Kk β s x y * F y * Kk β (j + 1) y x ∂(μSlice L) ∂(μSlice L) :=
    ⟨fun j => ∫ x, ∫ y, F x * Kk β s x y * F y * Kk β (j + 1) y x ∂(μSlice L) ∂(μSlice L),
      fun j => rfl⟩
  obtain ⟨Dj, hDj⟩ : ∃ Dj : ℕ → ℝ, ∀ j, Dj j
      = ∫ x, Kk β (j + (s + 1) + 1) x x ∂(μSlice L) :=
    ⟨fun j => ∫ x, Kk β (j + (s + 1) + 1) x x ∂(μSlice L), fun j => rfl⟩
  obtain ⟨nj, hnj⟩ : ∃ nj : ℕ → ℝ, ∀ j, nj j
      = ∫ x, F x * Kk β (j + (s + 1) + 1) x x ∂(μSlice L) :=
    ⟨fun j => ∫ x, F x * Kk β (j + (s + 1) + 1) x x ∂(μSlice L), fun j => rfl⟩
  have hA : Tendsto (fun j : ℕ => Nm j / ‖Tphys L β‖ ^ (j + 2)) atTop (𝓝 Nl) := by
    have h := num_tendsto hD hβ hF hF ha0 ha0 hFa hFa s
    rw [← hNl] at h
    refine h.congr (fun j => ?_)
    simp only [hNm]
  have hB : Tendsto (fun j : ℕ => nj j / ‖Tphys L β‖ ^ (j + (s + 1) + 2)) atTop (𝓝 c) := by
    have h := (diag_tendsto hD hβ hF ha0 hFa).comp (tendsto_add_atTop_nat (s + 1))
    rw [← hc] at h
    refine h.congr (fun j => ?_)
    simp only [hnj, Function.comp_apply]
  have hCt : Tendsto (fun j : ℕ => Dj j / ‖Tphys L β‖ ^ (j + (s + 1) + 2)) atTop (𝓝 1) := by
    have h := (diag_tendsto hD hβ (F := fun _ => (1 : ℝ)) measurable_const zero_le_one
      (fun _ => by simp)).comp (tendsto_add_atTop_nat (s + 1))
    have e2 : ∫ x, (fun _ : SliceConfig L => (1 : ℝ)) x * (ψ x * ψ x) ∂(μSlice L) = 1 := by
      calc ∫ x, (fun _ : SliceConfig L => (1 : ℝ)) x * (ψ x * ψ x) ∂(μSlice L)
          = ∫ x, ψ x ^ 2 ∂(μSlice L) := integral_congr_ae (ae_of_all _ fun x => by ring)
        _ = 1 := hD.norm1
    rw [e2] at h
    refine h.congr (fun j => ?_)
    simp only [hDj, Function.comp_apply, one_mul]
  have hne1 : (1 : ℝ) * ‖Tphys L β‖ ^ (s + 1) ≠ 0 :=
    mul_ne_zero one_ne_zero (pow_ne_zero _ hlam0)
  have hlim := (hA.div (hCt.mul_const (‖Tphys L β‖ ^ (s + 1))) hne1).sub
    ((hB.div hCt one_ne_zero).mul (hB.div hCt one_ne_zero))
  have ha2 : 0 ≤ 2 * a := by linarith
  have hK0 : 0 ≤ 32 * (2 * a) * ((Fintype.card (SliceIdx L) : ℝ) * (2 * a)) :=
    mul_nonneg (mul_nonneg (by norm_num) ha2) (mul_nonneg (Nat.cast_nonneg _) ha2)
  have key : ∀ j : ℕ, s ≤ j →
      |Nm j / Dj j - (nj j / Dj j) * (nj j / Dj j)| ≤ Kb := by
    intro j hj
    have htN : s + 1 < s + 1 + (j + 1) + 1 := by omega
    have h2 := Corr.muW_two (N := s + 1 + (j + 1) + 1) β hF hF hFa hFa s (j + 1) rfl htN
    have h1F := Corr.muW_one_F (N := s + 1 + (j + 1) + 1) β hF hFa (j + (s + 1) + 1) (by omega)
    have h1G := Corr.muW_one_G (N := s + 1 + (j + 1) + 1) β hF hFa (s + 1)
      (j + (s + 1) + 1) (by omega) htN
    have hdec := Wil.wilson_decay (N := s + 1 + (j + 1) + 1) β hβ hβ1 ⟨hF, a, hFa⟩ ⟨hF, a, hFa⟩
      hFa hFa (0 : Fin (s + 1 + (j + 1) + 1)) ⟨s + 1, htN⟩
    have eD : (∫ x, Kk β (s + 1 + (j + 1)) x x ∂(μSlice L))
        = ∫ x, Kk β (j + (s + 1) + 1) x x ∂(μSlice L) := by
      rw [show s + 1 + (j + 1) = j + (s + 1) + 1 by omega]
    rw [h2, eD, h1F, h1G] at hdec
    rw [hNm j, hDj j, hnj j]
    refine hdec.trans ?_
    rw [hKb]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (cyc_min_ge (s + 1) htN (by omega) (by omega))) hK0
  have hle : Nl / (1 * ‖Tphys L β‖ ^ (s + 1)) - c / 1 * (c / 1) ≤ Kb :=
    le_of_tendsto hlim (eventually_atTop.2 ⟨s, fun j hj => by
      have h1 := alg_ratio (Nm j) (Dj j) (nj j) ‖Tphys L β‖ (j + 2) (s + 1) (j + (s + 1) + 2)
        hlam0 (by omega)
      have h2 := key j hj
      calc _ = Nm j / Dj j - (nj j / Dj j) * (nj j / Dj j) := h1.symm
        _ ≤ |Nm j / Dj j - (nj j / Dj j) * (nj j / Dj j)| := le_abs_self _
        _ ≤ Kb := h2⟩)
  rw [one_mul, div_one] at hle
  exact hle

theorem nlim_eq_inner (hD : PD L β ψ cmin cmax lam1)
    {F : SliceConfig L → ℝ} {fL : Lp ℝ 2 (μSlice L)}
    (hfL : (fL : SliceConfig L → ℝ) =ᵐ[μSlice L] fun x => F x * ψ x) (s : ℕ) :
    ∫ x, ∫ y, F x * Kk β s x y * F y * (ψ y * ψ x) ∂(μSlice L) ∂(μSlice L)
      = ⟪fL, ((Tphys L β) ^ (s + 1)) fL⟫_ℝ := by
  rw [inner_Lp_eq]
  have hp := pow_ae β s fL
  refine integral_congr_ae ?_
  filter_upwards [hfL, hp] with x h1 h2
  rw [h2, h1]
  have h3 : ∫ y, Kk β s x y * fL y ∂(μSlice L) = ∫ y, Kk β s x y * (F y * ψ y) ∂(μSlice L) :=
    integral_congr_ae (by filter_upwards [hfL] with y hy; rw [hy])
  rw [h3, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  ring

theorem corr_op (hD : PD L β ψ cmin cmax lam1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 36)
    {psiL : Lp ℝ 2 (μSlice L)} (hpsi : (psiL : SliceConfig L → ℝ) =ᵐ[μSlice L] ψ)
    {F : SliceConfig L → ℝ} (hF : Measurable F) {a : ℝ} (ha0 : 0 ≤ a)
    (hFa : ∀ u, |F u| ≤ a) {fL : Lp ℝ 2 (μSlice L)}
    (hfL : (fL : SliceConfig L → ℝ) =ᵐ[μSlice L] fun x => F x * ψ x) (s : ℕ) :
    ⟪fL - ⟪psiL, fL⟫_ℝ • psiL, ((Tphys L β) ^ (s + 1)) (fL - ⟪psiL, fL⟫_ℝ • psiL)⟫_ℝ
      ≤ ‖Tphys L β‖ ^ (s + 1)
        * (32 * (2 * a) * ((Fintype.card (SliceIdx L) : ℝ) * (2 * a)) * (2 / 3) ^ (s + 1)) := by
  obtain ⟨hT, hn⟩ := psiL_props hD hpsi
  have hlam := hD.lam_pos
  have hP := Tphys_posSymm (L := L) β hβ
  have hgap := gap_lp hD hpsi
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ⟪psiL, fL⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨gL, hg⟩ : ∃ gL : Lp ℝ 2 (μSlice L), gL = fL - c • psiL := ⟨_, rfl⟩
  rw [← hc, ← hg]
  have hc' : c = ∫ x, F x * (ψ x * ψ x) ∂(μSlice L) := by
    rw [hc, inner_Lp_eq]
    refine integral_congr_ae ?_
    filter_upwards [hpsi, hfL] with x h1 h2
    rw [h1, h2]
    ring
  have hperp : ⟪psiL, gL⟫_ℝ = 0 := by
    rw [hg, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, ← hc]
    ring
  have hfdec : fL = gL + c • psiL := by rw [hg]; abel
  have hT1 : ((Tphys L β) ^ (s + 1)) fL
      = ((Tphys L β) ^ (s + 1)) gL + (c * ‖Tphys L β‖ ^ (s + 1)) • psiL := by
    rw [hfdec, map_add, map_smul, pow_eig (Tphys L β) psiL ‖Tphys L β‖ hT (s + 1), smul_smul]
  have hgp : ⟪gL, psiL⟫_ℝ = 0 := (real_inner_comm psiL gL).trans hperp
  have hpg : ⟪psiL, ((Tphys L β) ^ (s + 1)) gL⟫_ℝ = 0 :=
    (perp_pow (Tphys L β) hP psiL ‖Tphys L β‖ lam1 hT hD.lam1_nn hgap (s + 1) gL hperp).1
  have hpp : ⟪psiL, psiL⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  have hin : ⟪fL, ((Tphys L β) ^ (s + 1)) fL⟫_ℝ
      = ⟪gL, ((Tphys L β) ^ (s + 1)) gL⟫_ℝ + c ^ 2 * ‖Tphys L β‖ ^ (s + 1) := by
    rw [hT1, hfdec]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hgp, hpg, hpp]
    ring
  have hnl := nlim_bound hD hβ hβ1 hF ha0 hFa s
  rw [nlim_eq_inner hD hfL s, ← hc'] at hnl
  have h2 : ⟪fL, ((Tphys L β) ^ (s + 1)) fL⟫_ℝ / ‖Tphys L β‖ ^ (s + 1)
      ≤ 32 * (2 * a) * ((Fintype.card (SliceIdx L) : ℝ) * (2 * a)) * (2 / 3) ^ (s + 1) + c * c := by
    linarith [hnl]
  have h3 := (div_le_iff₀ (pow_pos hlam (s + 1))).1 h2
  nlinarith [h3, hin]

end C4

end UG
end YMN

namespace YMN
variable [Rank]
namespace UG

/-! ## 9. C5 + C6 : the gap on bounded functions, then on all of `L²` -/

section C6
variable {L : ℕ} [NeZero L] {β : ℝ} {ψ : SliceConfig L → ℝ} {cmin cmax lam1 : ℝ}

theorem gap_bdd (hD : PD L β ψ cmin cmax lam1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 36)
    {psiL : Lp ℝ 2 (μSlice L)} (hpsi : (psiL : SliceConfig L → ℝ) =ᵐ[μSlice L] ψ)
    {h : SliceConfig L → ℝ} (hh : Measurable h) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |h x| ≤ C)
    {e : Lp ℝ 2 (μSlice L)} (he : (e : SliceConfig L → ℝ) =ᵐ[μSlice L] h)
    (hperp : ⟪psiL, e⟫_ℝ = 0) :
    ⟪Tphys L β e, e⟫_ℝ ≤ 2 / 3 * ‖Tphys L β‖ * ‖e‖ ^ 2 := by
  have hlam := hD.lam_pos
  have hP := Tphys_posSymm (L := L) β hβ
  have hcmin := hD.cmin_pos
  obtain ⟨F, hF⟩ : ∃ F : SliceConfig L → ℝ, F = fun x => h x / ψ x := ⟨_, rfl⟩
  have hFm : Measurable F := by rw [hF]; exact hh.div hD.cont.measurable
  have hψpos : ∀ x, 0 < ψ x := fun x => lt_of_lt_of_le hcmin (hD.bnd x).1
  have ha0 : 0 ≤ C / cmin := div_nonneg hC0 hcmin.le
  have hFa : ∀ x, |F x| ≤ C / cmin := by
    intro x
    rw [hF]
    show |h x / ψ x| ≤ C / cmin
    rw [abs_div, abs_of_pos (hψpos x), div_le_iff₀ (hψpos x)]
    calc |h x| ≤ C := hC x
      _ = C / cmin * cmin := (div_mul_cancel₀ _ hcmin.ne').symm
      _ ≤ C / cmin * ψ x := mul_le_mul_of_nonneg_left (hD.bnd x).1 ha0
  have hfL : (e : SliceConfig L → ℝ) =ᵐ[μSlice L] fun x => F x * ψ x := by
    filter_upwards [he] with x hx
    rw [hx, hF]
    show h x = h x / ψ x * ψ x
    rw [div_mul_cancel₀ _ (hψpos x).ne']
  have hcorr := fun s : ℕ => corr_op hD hβ hβ1 hpsi hFm ha0 hFa hfL s
  have hKK : ∀ s : ℕ, ⟪e, ((Tphys L β) ^ (s + 1)) e⟫_ℝ
      ≤ ‖Tphys L β‖ ^ (s + 1) * (32 * (2 * (C / cmin))
        * ((Fintype.card (SliceIdx L) : ℝ) * (2 * (C / cmin))) * (2 / 3) ^ (s + 1)) := by
    intro s
    have hc := hcorr s
    rw [hperp, zero_smul, sub_zero] at hc
    exact hc
  have hsa : ∀ x y : Lp ℝ 2 (μSlice L),
      ⟪((‖Tphys L β‖⁻¹ : ℝ) • Tphys L β) x, y⟫_ℝ = ⟪x, ((‖Tphys L β‖⁻¹ : ℝ) • Tphys L β) y⟫_ℝ := by
    intro x y
    simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    rw [hP.symm x y]
  have hpos : ∀ x : Lp ℝ 2 (μSlice L),
      0 ≤ ⟪((‖Tphys L β‖⁻¹ : ℝ) • Tphys L β) x, x⟫_ℝ := by
    intro x
    rw [ContinuousLinearMap.smul_apply, real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.2 hlam.le) (hP.nonneg x)
  have hK : ∀ t : ℕ, 1 ≤ t → ⟪e, (((‖Tphys L β‖⁻¹ : ℝ) • Tphys L β) ^ t) e⟫_ℝ
      ≤ (32 * (2 * (C / cmin)) * ((Fintype.card (SliceIdx L) : ℝ) * (2 * (C / cmin))))
        * (2 / 3) ^ t := by
    intro t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [smul_pow_apply, real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hKK s) (pow_nonneg (inv_nonneg.2 hlam.le) (s + 1))
    refine h1.trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam.ne', one_pow, one_mul]
  have hmg := YMN.Moment.moment_gap ((‖Tphys L β‖⁻¹ : ℝ) • Tphys L β) hsa hpos e hK
  rw [ContinuousLinearMap.smul_apply, real_inner_smul_right, real_inner_comm] at hmg
  have h2 := mul_le_mul_of_nonneg_left hmg hlam.le
  rw [mul_inv_cancel_left₀ hlam.ne'] at h2
  calc ⟪Tphys L β e, e⟫_ℝ ≤ ‖Tphys L β‖ * (2 / 3 * ‖e‖ ^ 2) := h2
    _ = 2 / 3 * ‖Tphys L β‖ * ‖e‖ ^ 2 := by ring

theorem gap_all (hD : PD L β ψ cmin cmax lam1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 36)
    {psiL : Lp ℝ 2 (μSlice L)} (hpsi : (psiL : SliceConfig L → ℝ) =ᵐ[μSlice L] ψ)
    (f : Lp ℝ 2 (μSlice L)) (hf : ⟪psiL, f⟫_ℝ = 0) :
    ⟪Tphys L β f, f⟫_ℝ ≤ 2 / 3 * ‖Tphys L β‖ * ‖f‖ ^ 2 := by
  obtain ⟨hT, hn⟩ := psiL_props hD hpsi
  have hcm := cmax_nonneg hD
  have hpp : ⟪psiL, psiL⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hmem : f ∈ closure (Set.range
      ((↑) : Lp.simpleFunc ℝ 2 (μSlice L) → Lp ℝ 2 (μSlice L))) :=
    Lp.simpleFunc.denseRange ENNReal.ofNat_ne_top f
  obtain ⟨u, hu_mem, hu⟩ := mem_closure_iff_seq_limit.1 hmem
  choose s hs using hu_mem
  obtain ⟨v, hv⟩ : ∃ v : ℕ → Lp ℝ 2 (μSlice L),
      ∀ n, v n = u n - ⟪psiL, u n⟫_ℝ • psiL := ⟨_, fun _ => rfl⟩
  have hQn : ∀ n, ⟪Tphys L β (v n), v n⟫_ℝ - 2 / 3 * ‖Tphys L β‖ * ‖v n‖ ^ 2 ≤ 0 := by
    intro n
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ⟪psiL, u n⟫_ℝ := ⟨_, rfl⟩
    obtain ⟨Cs, hCs⟩ := MeasureTheory.SimpleFunc.exists_forall_norm_le
      (Lp.simpleFunc.toSimpleFunc (s n))
    have hCs0 : 0 ≤ Cs := le_trans (norm_nonneg _) (hCs (fun _ => 1))
    have hperp : ⟪psiL, v n⟫_ℝ = 0 := by
      rw [hv, inner_sub_right, real_inner_smul_right, hpp, ← ha]; ring
    have hts := Lp.simpleFunc.toSimpleFunc_eq_toFun (s n)
    rw [hs n] at hts
    have hae : (v n : SliceConfig L → ℝ) =ᵐ[μSlice L]
        fun x => (Lp.simpleFunc.toSimpleFunc (s n)) x - a * ψ x := by
      rw [hv, ← ha]
      filter_upwards [Lp.coeFn_sub (u n) (a • psiL), Lp.coeFn_smul a psiL, hpsi, hts]
        with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, ← h4]
    have hmeas : Measurable fun x => (Lp.simpleFunc.toSimpleFunc (s n)) x - a * ψ x :=
      (MeasureTheory.SimpleFunc.measurable _).sub (measurable_const.mul hD.cont.measurable)
    have hbd : ∀ x, |(Lp.simpleFunc.toSimpleFunc (s n)) x - a * ψ x| ≤ Cs + |a| * cmax := by
      intro x
      calc |(Lp.simpleFunc.toSimpleFunc (s n)) x - a * ψ x|
          ≤ |(Lp.simpleFunc.toSimpleFunc (s n)) x| + |a * ψ x| := abs_sub _ _
        _ ≤ Cs + |a| * cmax := by
          rw [abs_mul]
          have h1 : |(Lp.simpleFunc.toSimpleFunc (s n)) x| ≤ Cs := by
            have := hCs x
            rwa [Real.norm_eq_abs] at this
          exact add_le_add h1 (mul_le_mul_of_nonneg_left (psi_abs hD x) (abs_nonneg _))
    have := gap_bdd hD hβ hβ1 hpsi hmeas (add_nonneg hCs0 (mul_nonneg (abs_nonneg _) hcm)) hbd
      hae hperp
    linarith
  have h1 : Tendsto (fun n => ⟪psiL, u n⟫_ℝ) atTop (𝓝 0) := by
    have := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := psiL)) hu
    rwa [hf] at this
  have h2 := h1.smul_const psiL
  have h3 := hu.sub h2
  simp only [zero_smul, sub_zero] at h3
  have hvt : Tendsto v atTop (𝓝 f) := Tendsto.congr (fun n => (hv n).symm) h3
  have hQc : Continuous fun e : Lp ℝ 2 (μSlice L) =>
      ⟪Tphys L β e, e⟫_ℝ - 2 / 3 * ‖Tphys L β‖ * ‖e‖ ^ 2 :=
    ((Tphys L β).continuous.inner continuous_id).sub
      (continuous_const.mul (continuous_norm.pow 2))
  have hlim := le_of_tendsto' ((hQc.tendsto f).comp hvt) hQn
  try simp only [Function.comp_apply] at hlim
  linarith

end C6

/-! ## 10. the theorem -/

theorem gap_uniform (L : ℕ) [NeZero L] (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 36) :
    HasGap (Tphys L β) (Real.log (3 / 2)) := by
  obtain ⟨ψ, cmin, cmax, lam1, hD⟩ := PD_exists (L := L) h0
  obtain ⟨psiL, hpsi⟩ := exists_lp (L := L) hD.cont.measurable (psi_abs hD)
  refine ⟨Real.log_pos (by norm_num), ?_, psiL, fun f hf => ?_⟩
  · intro h
    have := hD.lam_pos
    rw [h, norm_zero] at this
    exact lt_irrefl _ this
  · have h2 : Real.exp (-Real.log (3 / 2)) = 2 / 3 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [h2]
    exact gap_all hD h0 h1 hpsi f hf

end UG
end YMN

#print axioms YMN.UG.gap_uniform
