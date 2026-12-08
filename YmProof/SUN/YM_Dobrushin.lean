import Mathlib
import YmProof.SUN.YM_Trace

open MeasureTheory

namespace YMN
variable [Rank]
namespace Dob

/-! # Task B, Part 1 : a generic finite spin system and Dobrushin's comparison argument -/

def Bdd {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ a, |f a| ≤ C

namespace Bdd
variable {α : Type*} [MeasurableSpace α] {f g : α → ℝ}

theorem integrable {μ : Measure α} [IsFiniteMeasure μ] (hf : Bdd f) : Integrable f μ := by
  obtain ⟨hm, C, hC⟩ := hf
  exact integrable_of_bdd hm hC

theorem mul (hf : Bdd f) (hg : Bdd g) : Bdd (fun a => f a * g a) := by
  obtain ⟨hmf, Cf, hCf⟩ := hf
  obtain ⟨hmg, Cg, hCg⟩ := hg
  refine ⟨hmf.mul hmg, Cf * Cg, fun a => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hCf a) (hCg a) (abs_nonneg _) (le_trans (abs_nonneg _) (hCf a))

theorem sub (hf : Bdd f) (hg : Bdd g) : Bdd (fun a => f a - g a) := by
  obtain ⟨hmf, Cf, hCf⟩ := hf
  obtain ⟨hmg, Cg, hCg⟩ := hg
  refine ⟨hmf.sub hmg, Cf + Cg, fun a => ?_⟩
  have h1 := abs_le.1 (hCf a)
  have h2 := abs_le.1 (hCg a)
  exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

theorem add (hf : Bdd f) (hg : Bdd g) : Bdd (fun a => f a + g a) := by
  obtain ⟨hmf, Cf, hCf⟩ := hf
  obtain ⟨hmg, Cg, hCg⟩ := hg
  refine ⟨hmf.add hmg, Cf + Cg, fun a => ?_⟩
  have h1 := abs_le.1 (hCf a)
  have h2 := abs_le.1 (hCg a)
  exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

theorem const (c : ℝ) : Bdd (fun _ : α => c) := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem exp (hf : Bdd f) : Bdd (fun a => Real.exp (f a)) := by
  obtain ⟨hm, C, hC⟩ := hf
  refine ⟨Measurable.comp (g := Real.exp) (f := f) Real.measurable_exp hm, Real.exp C, fun a => ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 (le_trans (le_abs_self _) (hC a))

theorem exp_ge (hf : Bdd f) : ∃ c : ℝ, 0 < c ∧ ∀ a, c ≤ Real.exp (f a) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact ⟨Real.exp (-C), Real.exp_pos _, fun a => Real.exp_le_exp.2 (neg_le_of_abs_le (hC a))⟩

end Bdd

theorem pos_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {G : α → ℝ} (hG : Bdd G) {c : ℝ} (hc : 0 < c) (h : ∀ a, c ≤ G a) :
    0 < ∫ a, G a ∂μ := by
  have h1 : ∫ _a, c ∂μ ≤ ∫ a, G a ∂μ := integral_mono (integrable_const c) hG.integrable h
  have h2 : ∫ _a, c ∂μ = c := by simp
  linarith

/-- a ratio of integrals against a positive bounded weight is bounded by the sup of the numerator -/
theorem ratio_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {w h : α → ℝ} (hw : Bdd w) (hwpos : ∀ a, 0 < w a) (hZ : 0 < ∫ a, w a ∂μ)
    (hh : Bdd h) {K : ℝ} (hK : ∀ a, |h a| ≤ K) :
    |(∫ a, h a * w a ∂μ) / ∫ a, w a ∂μ| ≤ K := by
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  calc |∫ a, h a * w a ∂μ| ≤ ∫ a, |h a * w a| ∂μ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun a => h a * w a)
    _ ≤ ∫ a, K * w a ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun a => abs_nonneg _)
          (hw.integrable.const_mul K) (ae_of_all _ fun a => ?_)
        show |h a * w a| ≤ K * w a
        rw [abs_mul, abs_of_pos (hwpos a)]
        exact mul_le_mul_of_nonneg_right (hK a) (hwpos a).le
    _ = K * ∫ a, w a ∂μ := integral_const_mul _ _

theorem ratio_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {w h1 h2 : α → ℝ} (hw : Bdd w) (h1b : Bdd h1) (h2b : Bdd h2) :
    (∫ a, (h1 a - h2 a) * w a ∂μ) / ∫ a, w a ∂μ
      = (∫ a, h1 a * w a ∂μ) / (∫ a, w a ∂μ) - (∫ a, h2 a * w a ∂μ) / ∫ a, w a ∂μ := by
  rw [← sub_div, ← integral_sub (h1b.mul hw).integrable (h2b.mul hw).integrable]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun a => sub_mul _ _ _)

theorem ratio_const {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {w : α → ℝ} (hZ : 0 < ∫ a, w a ∂μ) (c : ℝ) :
    (∫ a, c * w a ∂μ) / ∫ a, w a ∂μ = c := by
  rw [integral_const_mul]
  exact mul_div_cancel_right₀ c hZ.ne'

theorem Bdd.comp_update {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    {f : (ι → X) → ℝ} (hf : Bdd f) (U : ι → X) (i : ι) :
    Bdd (fun u : X => f (Function.update U i u)) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact ⟨Measurable.comp (g := f) (f := Function.update U i) hm (measurable_update U (a := i)),
    C, fun u => hC _⟩

noncomputable abbrev Pm (ι : Type*) [Fintype ι] {X : Type*} [MeasurableSpace X] (ρ : Measure X) :
    Measure (ι → X) := Measure.pi fun _ : ι => ρ

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [MeasurableSpace X] [Nonempty X]
variable (ρ : Measure X) [IsProbabilityMeasure ρ]

/-- averaging over coordinate `i` -/
noncomputable def Ai (i : ι) (Ψ : (ι → X) → ℝ) (U : ι → X) : ℝ :=
  ∫ u, Ψ (Function.update U i u) ∂ρ

theorem Ai_measurable (i : ι) {Ψ : (ι → X) → ℝ} (hΨ : Measurable Ψ) :
    Measurable (Ai ρ i Ψ) := by
  have h1 : Measurable fun p : (ι → X) × X => Ψ (Function.update p.1 i p.2) :=
    Measurable.comp (g := Ψ) (f := fun p : (ι → X) × X => Function.update p.1 i p.2)
      hΨ measurable_update'
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable

theorem measurePreserving_update (i : ι) :
    MeasurePreserving (fun p : (ι → X) × X => Function.update p.1 i p.2)
      ((Pm ι ρ).prod ρ) (Pm ι ρ) := by
  refine ⟨measurable_update', (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (ι → X) × X => Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi fun k => if k = i then Set.univ else s k) ×ˢ s i := by
    ext ⟨U, u⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun k => ?_, ?_⟩
      · by_cases hk : k = i
        · simp [hk]
        · have := h k
          simpa [Function.update_apply, hk] using this
      · have := h i
        simpa using this
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = i
      · subst hk; simpa using h2
      · have := h1 k
        simpa [Function.update_apply, hk] using this
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have e1 : ∏ k, ρ (if k = i then Set.univ else s k) = ∏ k ∈ Finset.univ.erase i, ρ (s k) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k => ρ (if k = i then Set.univ else s k))
      (Finset.mem_univ i)]
    rw [if_pos rfl, measure_univ, one_mul]
    exact Finset.prod_congr rfl (fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)])
  rw [e1, ← Finset.mul_prod_erase Finset.univ (fun k => ρ (s k)) (Finset.mem_univ i), mul_comm]

/-- resampling coordinate `i` preserves the product measure -/
theorem resample_integral (i : ι) {Ψ : (ι → X) → ℝ} (hΨ : Bdd Ψ) :
    ∫ U, Ai ρ i Ψ U ∂(Pm ι ρ) = ∫ U, Ψ U ∂(Pm ι ρ) := by
  have hmp := measurePreserving_update (ι := ι) ρ i
  have h1 := integral_map (μ := (Pm ι ρ).prod ρ) hmp.measurable.aemeasurable (f := Ψ)
    (by rw [hmp.map_eq]; exact hΨ.1.aestronglyMeasurable)
  rw [hmp.map_eq] at h1
  have hint : Integrable (fun p : (ι → X) × X => Ψ (Function.update p.1 i p.2))
      ((Pm ι ρ).prod ρ) := by
    obtain ⟨hm, C, hC⟩ := hΨ
    exact integrable_of_bdd (Measurable.comp (g := Ψ)
      (f := fun p : (ι → X) × X => Function.update p.1 i p.2) hm measurable_update')
      (fun p => hC _)
  calc ∫ U, Ai ρ i Ψ U ∂(Pm ι ρ)
      = ∫ p, Ψ (Function.update p.1 i p.2) ∂((Pm ι ρ).prod ρ) := (integral_prod _ hint).symm
    _ = ∫ U, Ψ U ∂(Pm ι ρ) := h1.symm

/-- one-site conditional expectation -/
noncomputable def nu (H : (ι → X) → ℝ) (i : ι) (U : ι → X) (h : X → ℝ) : ℝ :=
  (∫ u, h u * Real.exp (H (Function.update U i u)) ∂ρ) /
    ∫ u, Real.exp (H (Function.update U i u)) ∂ρ

/-- the Gibbs resampling operator at site `i` -/
noncomputable def Tk (H : (ι → X) → ℝ) (i : ι) (f : (ι → X) → ℝ) (U : ι → X) : ℝ :=
  nu ρ H i U (fun u => f (Function.update U i u))

noncomputable def Ez (H F : (ι → X) → ℝ) : ℝ := ∫ U, F U * Real.exp (H U) ∂(Pm ι ρ)
noncomputable def Zt (H : (ι → X) → ℝ) : ℝ := ∫ U, Real.exp (H U) ∂(Pm ι ρ)
noncomputable def mu (H F : (ι → X) → ℝ) : ℝ := Ez ρ H F / Zt ρ H

theorem Zi_pos {H : (ι → X) → ℝ} (hH : Bdd H) (i : ι) (U : ι → X) :
    0 < ∫ u, Real.exp (H (Function.update U i u)) ∂ρ := by
  obtain ⟨c, hc, hcH⟩ := (hH.comp_update U i).exp_ge
  exact pos_integral (μ := ρ) (hH.comp_update U i).exp hc hcH

theorem Zt_pos {H : (ι → X) → ℝ} (hH : Bdd H) : 0 < Zt ρ H := by
  obtain ⟨c, hc, hcH⟩ := hH.exp_ge
  exact pos_integral (μ := Pm ι ρ) hH.exp hc hcH

theorem nu_abs_le {H : (ι → X) → ℝ} (hH : Bdd H) (i : ι) (U : ι → X) {h : X → ℝ}
    (hh : Bdd h) {K : ℝ} (hK : ∀ u, |h u| ≤ K) : |nu ρ H i U h| ≤ K :=
  ratio_abs_le (μ := ρ) (hH.comp_update U i).exp (fun _ => Real.exp_pos _) (Zi_pos ρ hH i U) hh hK

theorem nu_sub {H : (ι → X) → ℝ} (hH : Bdd H) (i : ι) (U : ι → X) {h1 h2 : X → ℝ}
    (h1b : Bdd h1) (h2b : Bdd h2) :
    nu ρ H i U (fun u => h1 u - h2 u) = nu ρ H i U h1 - nu ρ H i U h2 :=
  ratio_sub (μ := ρ) (hH.comp_update U i).exp h1b h2b

theorem nu_const {H : (ι → X) → ℝ} (hH : Bdd H) (i : ι) (U : ι → X) (c : ℝ) :
    nu ρ H i U (fun _ => c) = c :=
  ratio_const (μ := ρ) (Zi_pos ρ hH i U) c

theorem Tk_update (H : (ι → X) → ℝ) (i : ι) (f : (ι → X) → ℝ) (U : ι → X) (v : X) :
    Tk ρ H i f (Function.update U i v) = Tk ρ H i f U := by
  unfold Tk nu
  simp only [Function.update_idem]

theorem Tk_eq (H : (ι → X) → ℝ) (i : ι) (f : (ι → X) → ℝ) (U : ι → X) :
    Tk ρ H i f U = Ai ρ i (fun V => f V * Real.exp (H V)) U
      / Ai ρ i (fun V => Real.exp (H V)) U := rfl

theorem Bdd_Tk {H : (ι → X) → ℝ} (hH : Bdd H) (i : ι) {f : (ι → X) → ℝ} (hf : Bdd f) :
    Bdd (Tk ρ H i f) := by
  have hm : Measurable (Tk ρ H i f) := by
    have h := (Ai_measurable ρ i (hf.mul hH.exp).1).div (Ai_measurable ρ i hH.exp.1)
    rw [show Tk ρ H i f = fun U => Ai ρ i (fun V => f V * Real.exp (H V)) U
      / Ai ρ i (fun V => Real.exp (H V)) U from funext (Tk_eq ρ H i f)]
    exact h
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨hm, C, fun U => nu_abs_le ρ hH i U (hf.comp_update U i) (fun u => hC _)⟩

/-- **L1** : the Gibbs measure is invariant under the resampling operators -/
theorem mu_Tk {H : (ι → X) → ℝ} (hH : Bdd H) (i : ι) {f : (ι → X) → ℝ} (hf : Bdd f) :
    mu ρ H (Tk ρ H i f) = mu ρ H f := by
  unfold mu Ez
  congr 1
  have hE : Bdd (fun V => Real.exp (H V)) := hH.exp
  have hfE : Bdd (fun V => f V * Real.exp (H V)) := hf.mul hE
  have hT : Bdd (Tk ρ H i f) := Bdd_Tk ρ hH i hf
  have hTE : Bdd (fun V => Tk ρ H i f V * Real.exp (H V)) := hT.mul hE
  have hZ : ∀ U, 0 < Ai ρ i (fun V => Real.exp (H V)) U := fun U => Zi_pos ρ hH i U
  have s2 : ∀ U, Ai ρ i (fun V => Tk ρ H i f V * Real.exp (H V)) U
      = Tk ρ H i f U * Ai ρ i (fun V => Real.exp (H V)) U := by
    intro U
    unfold Ai
    simp only [Tk_update]
    exact integral_const_mul _ _
  have s3 : ∀ U, Ai ρ i (fun V => Tk ρ H i f V * Real.exp (H V)) U
      = Ai ρ i (fun V => f V * Real.exp (H V)) U := by
    intro U
    rw [s2 U, Tk_eq]
    first
      | exact div_mul_cancel₀ _ (hZ U).ne'
      | field_simp [(hZ U).ne']
  exact (resample_integral ρ i hTE).symm.trans
    ((integral_congr_ae (ae_of_all _ s3)).trans (resample_integral ρ i hfE))

/-! linear structure of `Ez`, `mu` -/

theorem Ez_add {H F G : (ι → X) → ℝ} (hH : Bdd H) (hF : Bdd F) (hG : Bdd G) :
    Ez ρ H (fun U => F U + G U) = Ez ρ H F + Ez ρ H G := by
  unfold Ez
  rw [← integral_add (hF.mul hH.exp).integrable (hG.mul hH.exp).integrable]
  exact integral_congr_ae (ae_of_all _ fun U => add_mul _ _ _)

theorem Ez_sub {H F G : (ι → X) → ℝ} (hH : Bdd H) (hF : Bdd F) (hG : Bdd G) :
    Ez ρ H (fun U => F U - G U) = Ez ρ H F - Ez ρ H G := by
  unfold Ez
  rw [← integral_sub (hF.mul hH.exp).integrable (hG.mul hH.exp).integrable]
  exact integral_congr_ae (ae_of_all _ fun U => sub_mul _ _ _)

theorem Ez_const_mul (H F : (ι → X) → ℝ) (c : ℝ) :
    Ez ρ H (fun U => c * F U) = c * Ez ρ H F := by
  unfold Ez
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun U => mul_assoc _ _ _)

theorem Ez_const (H : (ι → X) → ℝ) (c : ℝ) : Ez ρ H (fun _ => c) = c * Zt ρ H := by
  unfold Ez Zt
  rw [← integral_const_mul]

theorem mu_sub {H F G : (ι → X) → ℝ} (hH : Bdd H) (hF : Bdd F) (hG : Bdd G) :
    mu ρ H (fun U => F U - G U) = mu ρ H F - mu ρ H G := by
  unfold mu
  rw [Ez_sub ρ hH hF hG, sub_div]

theorem mu_const {H : (ι → X) → ℝ} (hH : Bdd H) (c : ℝ) : mu ρ H (fun _ => c) = c := by
  unfold mu
  rw [Ez_const]
  exact mul_div_cancel_right₀ c (Zt_pos ρ hH).ne'

theorem mu_abs_le {H F : (ι → X) → ℝ} (hH : Bdd H) (hF : Bdd F) {K : ℝ} (hK : ∀ U, |F U| ≤ K) :
    |mu ρ H F| ≤ K :=
  ratio_abs_le (μ := Pm ι ρ) hH.exp (fun _ => Real.exp_pos _) (Zt_pos ρ hH) hF hK

/-- total oscillation -/
def Osc (f : (ι → X) → ℝ) (δ : ι → ℝ) : Prop :=
  ∀ j (U V : ι → X), (∀ k, k ≠ j → U k = V k) → |f U - f V| ≤ δ j

/-- influence bound -/
def Infl (H : (ι → X) → ℝ) (C : ι → ι → ℝ) : Prop :=
  ∀ i j, j ≠ i → ∀ (U V : ι → X), (∀ k, k ≠ j → U k = V k) → ∀ (h : X → ℝ) (D : ℝ),
    Bdd h → (∀ a b, |h a - h b| ≤ D) → |nu ρ H i U h - nu ρ H i V h| ≤ C i j * D

theorem Osc_total {f : (ι → X) → ℝ} {δ : ι → ℝ} (hosc : Osc f δ) (U V : ι → X) :
    |f U - f V| ≤ ∑ j, δ j := by
  have key : ∀ s : Finset ι, ∀ U V : ι → X, (∀ k, k ∉ s → U k = V k) →
      |f U - f V| ≤ ∑ j ∈ s, δ j := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro U V h
      have : U = V := funext fun k => h k (by simp)
      subst this
      simp
    | insert a s ha ih =>
      intro U V h
      have h1 : |f U - f (Function.update U a (V a))| ≤ δ a :=
        hosc a U _ (fun k hk => by simp [Function.update_apply, hk])
      have h2 : |f (Function.update U a (V a)) - f V| ≤ ∑ j ∈ s, δ j := by
        refine ih _ V (fun k hk => ?_)
        by_cases hka : k = a
        · subst hka; simp
        · simp only [Function.update_apply, hka, if_false]
          exact h k (by simp [hka, hk])
      rw [Finset.sum_insert ha]
      have h3 : |f U - f V| ≤ |f U - f (Function.update U a (V a))|
          + |f (Function.update U a (V a)) - f V| := by
        have := abs_add_le (f U - f (Function.update U a (V a)))
          (f (Function.update U a (V a)) - f V)
        simpa using this
      linarith
  exact key Finset.univ U V (fun k hk => absurd (Finset.mem_univ k) hk)

/-- **L3** -/
def stepδ (C : ι → ι → ℝ) (i : ι) (δ : ι → ℝ) : ι → ℝ :=
  fun j => if j = i then 0 else δ j + C i j * δ i

theorem Osc_Tk {H : (ι → X) → ℝ} (hH : Bdd H) {C : ι → ι → ℝ} (hInf : Infl ρ H C) (i : ι)
    {f : (ι → X) → ℝ} (hf : Bdd f) {δ : ι → ℝ} (hosc : Osc f δ) :
    Osc (Tk ρ H i f) (stepδ C i δ) := by
  intro j U V hUV
  by_cases hj : j = i
  · have hup : ∀ u, Function.update U i u = Function.update V i u := fun u => by
      funext k
      by_cases hk : k = i
      · simp [hk]
      · simp [Function.update_apply, hk, hUV k (by rw [hj]; exact hk)]
    have key : Tk ρ H i f U = Tk ρ H i f V := by
      unfold Tk nu
      simp only [hup]
    rw [key, sub_self, abs_zero]
    simp [stepδ, hj]
  · have hfU : Bdd (fun u : X => f (Function.update U i u)) := hf.comp_update U i
    have hfV : Bdd (fun u : X => f (Function.update V i u)) := hf.comp_update V i
    have t1 : |nu ρ H i U (fun u => f (Function.update U i u))
        - nu ρ H i U (fun u => f (Function.update V i u))| ≤ δ j := by
      rw [← nu_sub ρ hH i U hfU hfV]
      refine nu_abs_le ρ hH i U (hfU.sub hfV) (fun u => ?_)
      show |f (Function.update U i u) - f (Function.update V i u)| ≤ δ j
      refine hosc j _ _ (fun k hk => ?_)
      by_cases hki : k = i
      · simp [hki]
      · simp [Function.update_apply, hki, hUV k hk]
    have t2 : |nu ρ H i U (fun u => f (Function.update V i u))
        - nu ρ H i V (fun u => f (Function.update V i u))| ≤ C i j * δ i :=
      hInf i j hj U V hUV _ (δ i) hfV (fun a b => by
        refine hosc i _ _ (fun k hk => ?_)
        simp [Function.update_apply, hk])
    have h3 : |Tk ρ H i f U - Tk ρ H i f V| ≤ δ j + C i j * δ i := by
      have := abs_add_le (nu ρ H i U (fun u => f (Function.update U i u))
        - nu ρ H i U (fun u => f (Function.update V i u)))
        (nu ρ H i U (fun u => f (Function.update V i u))
        - nu ρ H i V (fun u => f (Function.update V i u)))
      have e : Tk ρ H i f U - Tk ρ H i f V
          = (nu ρ H i U (fun u => f (Function.update U i u))
            - nu ρ H i U (fun u => f (Function.update V i u)))
            + (nu ρ H i U (fun u => f (Function.update V i u))
            - nu ρ H i V (fun u => f (Function.update V i u))) := by
        unfold Tk; ring
      rw [e]
      linarith
    simpa [stepδ, hj] using h3

/-- **L4** one-step decrease of the weighted potential -/
theorem Phi_step {C : ι → ι → ℝ} {w : ι → ℝ} {θ : ℝ} (i : ι) (δ : ι → ℝ) (hδ : 0 ≤ δ i)
    (hθ : ∑ j ∈ Finset.univ.erase i, C i j * w j ≤ θ * w i) :
    ∑ j, w j * stepδ C i δ j ≤ ∑ j, w j * δ j - (1 - θ) * w i * δ i := by
  have h1 : ∀ j, w j * stepδ C i δ j
      = w j * δ j - (if j = i then w i * δ i else 0)
        + (if j = i then 0 else w j * C i j * δ i) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [stepδ]
    · simp only [stepδ, hj, if_false]; ring
  have h3 : ∑ j, (if j = i then w i * δ i else 0) = w i * δ i := by simp
  have h2 : ∑ j, (if j = i then (0 : ℝ) else w j * C i j * δ i)
      = (∑ j ∈ Finset.univ.erase i, C i j * w j) * δ i := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun j => if j = i then (0 : ℝ) else w j * C i j * δ i) (Finset.mem_univ i),
      Finset.sum_mul, if_pos rfl, zero_add]
    exact Finset.sum_congr rfl (fun j hj => by
      rw [if_neg (Finset.ne_of_mem_erase hj)]; ring)
  rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    h3, h2]
  have := mul_le_mul_of_nonneg_right hθ hδ
  nlinarith


theorem mu_const_mul {H : (ι → X) → ℝ} (F : (ι → X) → ℝ) (c : ℝ) :
    mu ρ H (fun U => c * F U) = c * mu ρ H F := by
  unfold mu
  rw [Ez_const_mul, mul_div_assoc]

/-- two Gibbs averages of a function of small oscillation are close -/
theorem mu_diff_bound {H1 H2 F : (ι → X) → ℝ} (h1 : Bdd H1) (h2 : Bdd H2) (hF : Bdd F)
    {ε : ι → ℝ} (hosc : Osc F ε) :
    |mu ρ H1 F - mu ρ H2 F| ≤ 2 * ∑ j, ε j := by
  obtain ⟨U0⟩ : Nonempty (ι → X) := inferInstance
  have hc : Bdd (fun _ : ι → X => F U0) := Bdd.const _
  have hFc : Bdd (fun U => F U - F U0) := hF.sub hc
  have hb : ∀ U, |F U - F U0| ≤ ∑ j, ε j := fun U => Osc_total hosc U U0
  have e1 := mu_sub ρ h1 hF hc
  have e2 := mu_sub ρ h2 hF hc
  rw [mu_const ρ h1] at e1
  rw [mu_const ρ h2] at e2
  have a1 := mu_abs_le ρ h1 hFc hb
  have a2 := mu_abs_le ρ h2 hFc hb
  have : mu ρ H1 F - mu ρ H2 F
      = mu ρ H1 (fun U => F U - F U0) - mu ρ H2 (fun U => F U - F U0) := by
    rw [e1, e2]; ring
  rw [this]
  have := abs_sub (mu ρ H1 (fun U => F U - F U0)) (mu ρ H2 (fun U => F U - F U0))
  linarith

end Generic

section Dyn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [MeasurableSpace X] [Nonempty X]
variable (ρ : Measure X) [IsProbabilityMeasure ρ]
variable {C : ι → ι → ℝ}

def dseq (C : ι → ι → ℝ) (s : ℕ → ι) (δ0 : ι → ℝ) : ℕ → ι → ℝ
  | 0 => δ0
  | k + 1 => stepδ C (s k) (dseq C s δ0 k)

noncomputable def fseq (H : (ι → X) → ℝ) (s : ℕ → ι) (f0 : (ι → X) → ℝ) :
    ℕ → (ι → X) → ℝ
  | 0 => f0
  | k + 1 => Tk ρ H (s k) (fseq H s f0 k)

theorem stepδ_nonneg (hC : ∀ i j, 0 ≤ C i j) {δ : ι → ℝ} (hδ : ∀ j, 0 ≤ δ j) (i : ι) :
    ∀ j, 0 ≤ stepδ C i δ j := by
  intro j
  unfold stepδ
  split_ifs
  · exact le_rfl
  · exact add_nonneg (hδ j) (mul_nonneg (hC i j) (hδ i))

theorem dseq_nonneg (hC : ∀ i j, 0 ≤ C i j) (s : ℕ → ι) {δ0 : ι → ℝ} (hδ0 : ∀ j, 0 ≤ δ0 j) :
    ∀ k j, 0 ≤ dseq C s δ0 k j := by
  intro k
  induction k with
  | zero => exact hδ0
  | succ k ih => exact stepδ_nonneg hC ih _

theorem fseq_good {H : (ι → X) → ℝ} (hH : Bdd H) (hC : ∀ i j, 0 ≤ C i j)
    (hInf : Infl ρ H C) (s : ℕ → ι) {f0 : (ι → X) → ℝ} (hf0 : Bdd f0) {δ0 : ι → ℝ}
    (hosc : Osc f0 δ0) :
    ∀ k, Bdd (fseq ρ H s f0 k) ∧ Osc (fseq ρ H s f0 k) (dseq C s δ0 k) := by
  intro k
  induction k with
  | zero => exact ⟨hf0, hosc⟩
  | succ k ih => exact ⟨Bdd_Tk ρ hH (s k) ih.1, Osc_Tk ρ hH hInf (s k) ih.1 ih.2⟩

theorem mu_fseq {H : (ι → X) → ℝ} (hH : Bdd H) (hC : ∀ i j, 0 ≤ C i j)
    (hInf : Infl ρ H C) (s : ℕ → ι) {f0 : (ι → X) → ℝ} (hf0 : Bdd f0) {δ0 : ι → ℝ}
    (hosc : Osc f0 δ0) :
    ∀ k, mu ρ H (fseq ρ H s f0 k) = mu ρ H f0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : fseq ρ H s f0 (k + 1) = Tk ρ H (s k) (fseq ρ H s f0 k) := rfl
    rw [e, mu_Tk ρ hH (s k) (fseq_good ρ hH hC hInf s hf0 hosc k).1, ih]

theorem phi_telescope (hC : ∀ i j, 0 ≤ C i j) {w : ι → ℝ} {θ : ℝ}
    (hθ : ∀ i, ∑ j ∈ Finset.univ.erase i, C i j * w j ≤ θ * w i) (s : ℕ → ι)
    {δ0 : ι → ℝ} (hδ0 : ∀ j, 0 ≤ δ0 j) (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 - θ) * w (s k) * dseq C s δ0 k (s k)
      + ∑ j, w j * dseq C s δ0 n j ≤ ∑ j, w j * δ0 j := by
  induction n with
  | zero => simp [dseq]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := Phi_step (C := C) (w := w) (θ := θ) (s n) (dseq C s δ0 n)
      (dseq_nonneg hC s hδ0 n (s n)) (hθ (s n))
    have e : dseq C s δ0 (n + 1) = stepδ C (s n) (dseq C s δ0 n) := rfl
    rw [e]
    linarith

theorem dseq_add_le (hC : ∀ i j, 0 ≤ C i j) (s : ℕ → ι) {δ0 : ι → ℝ} (hδ0 : ∀ j, 0 ≤ δ0 j)
    (j : ι) (k m : ℕ) :
    dseq C s δ0 (k + m) j ≤ dseq C s δ0 k j
      + ∑ l ∈ Finset.range m, C (s (k + l)) j * dseq C s δ0 (k + l) (s (k + l)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have step : dseq C s δ0 (k + m + 1) j ≤ dseq C s δ0 (k + m) j
        + C (s (k + m)) j * dseq C s δ0 (k + m) (s (k + m)) := by
      show stepδ C (s (k + m)) (dseq C s δ0 (k + m)) j ≤ _
      unfold stepδ
      split_ifs
      · exact add_nonneg (dseq_nonneg hC s hδ0 _ _)
          (mul_nonneg (hC _ _) (dseq_nonneg hC s hδ0 _ _))
      · exact le_rfl
    linarith

theorem Cm_ge (hC : ∀ i j, 0 ≤ C i j) (i j : ι) : C i j ≤ ∑ i', ∑ j', C i' j' := by
  calc C i j ≤ ∑ j', C i j' :=
        Finset.single_le_sum (f := fun j' => C i j') (fun j' _ => hC i j') (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', C i' j' :=
        Finset.single_le_sum (f := fun i' => ∑ j', C i' j')
          (fun i' _ => Finset.sum_nonneg fun j' _ => hC i' j') (Finset.mem_univ i)

theorem dseq_window (hC : ∀ i j, 0 ≤ C i j) (s : ℕ → ι) {δ0 : ι → ℝ} (hδ0 : ∀ j, 0 ≤ δ0 j)
    (j : ι) (k₀ : ℕ) (hk₀ : s k₀ = j) (P K : ℕ) (hP : P ≤ k₀ + 1) (hK : k₀ + 1 ≤ K) :
    dseq C s δ0 K j ≤ (∑ i, ∑ i', C i i') * ∑ l ∈ Finset.Ico P K, dseq C s δ0 l (s l) := by
  have h0 : dseq C s δ0 (k₀ + 1) j = 0 := by
    show stepδ C (s k₀) (dseq C s δ0 k₀) j = 0
    simp [stepδ, hk₀]
  obtain ⟨m, rfl⟩ : ∃ m, K = k₀ + 1 + m := ⟨K - (k₀ + 1), by omega⟩
  have h1 := dseq_add_le hC s hδ0 j (k₀ + 1) m
  rw [h0, zero_add] at h1
  refine h1.trans ?_
  calc ∑ l ∈ Finset.range m, C (s (k₀ + 1 + l)) j * dseq C s δ0 (k₀ + 1 + l) (s (k₀ + 1 + l))
      ≤ ∑ l ∈ Finset.range m,
          (∑ i, ∑ i', C i i') * dseq C s δ0 (k₀ + 1 + l) (s (k₀ + 1 + l)) := by
        refine Finset.sum_le_sum fun l _ => ?_
        exact mul_le_mul_of_nonneg_right (Cm_ge hC _ _) (dseq_nonneg hC s hδ0 _ _)
    _ = (∑ i, ∑ i', C i i') *
          ∑ l ∈ Finset.range m, dseq C s δ0 (k₀ + 1 + l) (s (k₀ + 1 + l)) := by
        rw [Finset.mul_sum]
    _ ≤ (∑ i, ∑ i', C i i') * ∑ l ∈ Finset.Ico P (k₀ + 1 + m), dseq C s δ0 l (s l) := by
        refine mul_le_mul_of_nonneg_left ?_
          (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => hC i i')
        have e : ∑ l ∈ Finset.range m, dseq C s δ0 (k₀ + 1 + l) (s (k₀ + 1 + l))
            = ∑ l ∈ Finset.Ico (k₀ + 1) (k₀ + 1 + m), dseq C s δ0 l (s l) := by
          rw [Finset.sum_Ico_eq_sum_range]
          simp
        rw [e]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hP le_rfl)
          (fun l _ _ => dseq_nonneg hC s hδ0 l _)

def sweep {n : ℕ} (e : ι ≃ Fin n) (hpos : 0 < n) (k : ℕ) : ι :=
  e.symm ⟨k % n, Nat.mod_lt _ hpos⟩

theorem sweep_visit {n : ℕ} (e : ι ≃ Fin n) (hpos : 0 < n) (q : ℕ) (j : ι) :
    sweep e hpos (n * q + (e j).val) = j := by
  have h : (n * q + (e j).val) % n = (e j).val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (e j).isLt]
  unfold sweep
  simp only [h, Fin.eta, Equiv.symm_apply_apply]

/-- **L5** : after enough sweeps the oscillation vector is as small as we like -/
theorem dseq_small (hC : ∀ i j, 0 ≤ C i j) {w : ι → ℝ} (hw1 : ∀ j, 1 ≤ w j) {θ : ℝ}
    (hθ1 : θ < 1) (hθ : ∀ i, ∑ j ∈ Finset.univ.erase i, C i j * w j ≤ θ * w i)
    {δ0 : ι → ℝ} (hδ0 : ∀ j, 0 ≤ δ0 j) {n : ℕ} (e : ι ≃ Fin n) (hpos : 0 < n)
    (s : ℕ → ι) (hvis : ∀ q j, s (n * q + (e j).val) = j) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∑ j, dseq C s δ0 K j < ε := by
  intro ε hε
  have hθpos : 0 < 1 - θ := sub_pos.2 hθ1
  have hsum : ∀ m : ℕ, ∑ k ∈ Finset.range m, dseq C s δ0 k (s k)
      ≤ (∑ j, w j * δ0 j) / (1 - θ) := by
    intro m
    rw [le_div_iff₀ hθpos]
    have h1 := phi_telescope hC hθ s hδ0 m
    have h2 : 0 ≤ ∑ j, w j * dseq C s δ0 m j := Finset.sum_nonneg fun j _ =>
      mul_nonneg (le_trans zero_le_one (hw1 j)) (dseq_nonneg hC s hδ0 m j)
    have h3 : ∑ k ∈ Finset.range m, dseq C s δ0 k (s k) * (1 - θ)
        ≤ ∑ k ∈ Finset.range m, (1 - θ) * w (s k) * dseq C s δ0 k (s k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h4 := dseq_nonneg hC s hδ0 k (s k)
      have h5 := mul_le_mul_of_nonneg_left (hw1 (s k)) (mul_nonneg h4 hθpos.le)
      nlinarith [h5]
    rw [← Finset.sum_mul] at h3
    linarith
  have hsm : Summable (fun k => dseq C s δ0 k (s k)) :=
    summable_of_sum_range_le (fun k => dseq_nonneg hC s hδ0 k (s k)) hsum
  have hS := hsm.hasSum.tendsto_sum_nat
  have t1 : Filter.Tendsto (fun q : ℕ => n * q + n) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun q hq => ?_⟩
    have h1 : q ≤ n * q := Nat.le_mul_of_pos_left q hpos
    omega
  have t2 : Filter.Tendsto (fun q : ℕ => n * q) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun q hq => ?_⟩
    have h1 : q ≤ n * q := Nat.le_mul_of_pos_left q hpos
    omega
  have hT := (hS.comp t1).sub (hS.comp t2)
  rw [sub_self] at hT
  have hCm0 : 0 ≤ ∑ i, ∑ i', C i i' :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => hC i i'
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hpos' : 0 < (Fintype.card ι : ℝ) * (∑ i, ∑ i', C i i') + 1 := by positivity
  have hε' : 0 < ε / ((Fintype.card ι : ℝ) * (∑ i, ∑ i', C i i') + 1) := div_pos hε hpos'
  obtain ⟨q, hq⟩ := (hT.eventually (gt_mem_nhds hε')).exists
  refine ⟨n * q + n, ?_⟩
  have hTq : ∑ l ∈ Finset.Ico (n * q) (n * q + n), dseq C s δ0 l (s l)
      < ε / ((Fintype.card ι : ℝ) * (∑ i, ∑ i', C i i') + 1) := by
    rw [Finset.sum_Ico_eq_sub _ (by omega)]
    simpa [Function.comp] using hq
  have hTq0 : 0 ≤ ∑ l ∈ Finset.Ico (n * q) (n * q + n), dseq C s δ0 l (s l) :=
    Finset.sum_nonneg fun l _ => dseq_nonneg hC s hδ0 l (s l)
  have hj : ∀ j, dseq C s δ0 (n * q + n) j
      ≤ (∑ i, ∑ i', C i i') * ∑ l ∈ Finset.Ico (n * q) (n * q + n), dseq C s δ0 l (s l) := by
    intro j
    have hr := (e j).isLt
    exact dseq_window hC s hδ0 j (n * q + (e j).val) (hvis q j) (n * q) (n * q + n)
      (by omega) (by omega)
  calc ∑ j, dseq C s δ0 (n * q + n) j
      ≤ ∑ _j : ι, (∑ i, ∑ i', C i i') *
          ∑ l ∈ Finset.Ico (n * q) (n * q + n), dseq C s δ0 l (s l) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = (Fintype.card ι : ℝ) * ((∑ i, ∑ i', C i i') *
          ∑ l ∈ Finset.Ico (n * q) (n * q + n), dseq C s δ0 l (s l)) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ ≤ ((Fintype.card ι : ℝ) * (∑ i, ∑ i', C i i') + 1) *
          ∑ l ∈ Finset.Ico (n * q) (n * q + n), dseq C s δ0 l (s l) := by
        nlinarith
    _ < ((Fintype.card ι : ℝ) * (∑ i, ∑ i', C i i') + 1) *
          (ε / ((Fintype.card ι : ℝ) * (∑ i, ∑ i', C i i') + 1)) :=
        mul_lt_mul_of_pos_left hTq hpos'
    _ = ε := by field_simp

/-! ### L6 and Theorem D -/

noncomputable def Hlog (H gt : (ι → X) → ℝ) : (ι → X) → ℝ := fun U => H U + Real.log (gt U)

theorem Bdd_Hlog {H gt : (ι → X) → ℝ} (hH : Bdd H) (hgt : Bdd gt) {M : ℝ} (hM : 0 < M)
    (hlo : ∀ U, M ≤ gt U) (hhi : ∀ U, gt U ≤ 2 * M) : Bdd (Hlog H gt) := by
  have hlog : Bdd (fun U => Real.log (gt U)) := by
    refine ⟨Measurable.comp (g := Real.log) (f := gt) Real.measurable_log hgt.1,
      |Real.log M| + |Real.log (2 * M)|, fun U => ?_⟩
    have h1 : Real.log M ≤ Real.log (gt U) := Real.log_le_log hM (hlo U)
    have h2 : Real.log (gt U) ≤ Real.log (2 * M) :=
      Real.log_le_log (lt_of_lt_of_le hM (hlo U)) (hhi U)
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log M), abs_nonneg (Real.log (2 * M))]
    · linarith [le_abs_self (Real.log (2 * M)), abs_nonneg (Real.log M)]
  exact hH.add hlog

theorem mu_Hlog {H gt : (ι → X) → ℝ} (hpos : ∀ U, 0 < gt U) (F : (ι → X) → ℝ) :
    mu ρ (Hlog H gt) F = Ez ρ H (fun U => F U * gt U) / Ez ρ H gt := by
  have e : ∀ U, Real.exp (Hlog H gt U) = gt U * Real.exp (H U) := fun U => by
    unfold Hlog
    rw [Real.exp_add, Real.exp_log (hpos U)]
    ring
  unfold mu Ez Zt
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun U => ?_)
    show F U * Real.exp (Hlog H gt U) = F U * gt U * Real.exp (H U)
    rw [e U]; ring
  · exact integral_congr_ae (ae_of_all _ fun U => e U)

theorem L6 {H gt : (ι → X) → ℝ} (hH : Bdd H) (hgt : Bdd gt) {M : ℝ} (hM : 0 < M)
    (hlo : ∀ U, M ≤ gt U) (hhi : ∀ U, gt U ≤ 2 * M)
    (B : Finset ι) (hgB : ∀ U V, (∀ k ∈ B, U k = V k) → gt U = gt V) (i : ι)
    {h : (ι → X) → ℝ} (hh : Bdd h) {δ : ι → ℝ} (hosc : Osc h δ) :
    |mu ρ (Hlog H gt) h - mu ρ (Hlog H gt) (Tk ρ H i h)| ≤ if i ∈ B then δ i else 0 := by
  have hH' := Bdd_Hlog hH hgt hM hlo hhi
  have hT := Bdd_Tk ρ hH i hh
  by_cases hi : i ∈ B
  · rw [if_pos hi]
    have hpt : ∀ U, |h U - Tk ρ H i h U| ≤ δ i := by
      intro U
      have e : nu ρ H i U (fun u => h U - h (Function.update U i u)) = h U - Tk ρ H i h U := by
        have := nu_sub ρ hH i U (Bdd.const (h U) : Bdd fun _ : X => h U) (hh.comp_update U i)
        rw [nu_const ρ hH i U] at this
        exact this
      rw [← e]
      refine nu_abs_le ρ hH i U ((Bdd.const (h U)).sub (hh.comp_update U i)) (fun u => ?_)
      show |h U - h (Function.update U i u)| ≤ δ i
      refine hosc i _ _ (fun k hk => ?_)
      simp [Function.update_apply, hk]
    rw [← mu_sub ρ hH' hh hT]
    exact mu_abs_le ρ hH' (hh.sub hT) hpt
  · rw [if_neg hi]
    have hpos : ∀ U, 0 < gt U := fun U => lt_of_lt_of_le hM (hlo U)
    have hTk : ∀ U, Tk ρ (Hlog H gt) i h U = Tk ρ H i h U := by
      intro U
      have hg' : ∀ u, gt (Function.update U i u) = gt U := fun u =>
        hgB _ _ (fun k hk => by
          have hki : k ≠ i := fun h' => hi (h' ▸ hk)
          simp [Function.update_apply, hki])
      have hexp : ∀ u, Real.exp (Hlog H gt (Function.update U i u))
          = gt U * Real.exp (H (Function.update U i u)) := fun u => by
        unfold Hlog
        rw [Real.exp_add, Real.exp_log (hpos _), hg' u]
        ring
      have e1 : Ai ρ i (fun V => h V * Real.exp (Hlog H gt V)) U
          = gt U * Ai ρ i (fun V => h V * Real.exp (H V)) U := by
        unfold Ai
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        show h (Function.update U i u) * Real.exp (Hlog H gt (Function.update U i u))
          = gt U * (h (Function.update U i u) * Real.exp (H (Function.update U i u)))
        rw [hexp u]; ring
      have e2 : Ai ρ i (fun V => Real.exp (Hlog H gt V)) U
          = gt U * Ai ρ i (fun V => Real.exp (H V)) U := by
        unfold Ai
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun u => hexp u)
      rw [Tk_eq, Tk_eq, e1, e2]
      exact mul_div_mul_left _ _ (hpos U).ne'
    have hfun : Tk ρ (Hlog H gt) i h = Tk ρ H i h := funext hTk
    rw [← hfun, mu_Tk ρ hH' i hh, sub_self, abs_zero]


theorem mu_add {H F G : (ι → X) → ℝ} (hH : Bdd H) (hF : Bdd F) (hG : Bdd G) :
    mu ρ H (fun U => F U + G U) = mu ρ H F + mu ρ H G := by
  unfold mu
  rw [Ez_add ρ hH hF hG, add_div]

theorem mu_tele {H gt : (ι → X) → ℝ} (hH : Bdd H) (hgt : Bdd gt) {M : ℝ} (hM : 0 < M)
    (hlo : ∀ U, M ≤ gt U) (hhi : ∀ U, gt U ≤ 2 * M)
    (B : Finset ι) (hgB : ∀ U V, (∀ k ∈ B, U k = V k) → gt U = gt V)
    (hC : ∀ i j, 0 ≤ C i j) (hInf : Infl ρ H C) (s : ℕ → ι) {f0 : (ι → X) → ℝ}
    (hf0 : Bdd f0) {δ0 : ι → ℝ} (hosc : Osc f0 δ0) :
    ∀ K, |mu ρ (Hlog H gt) (fseq ρ H s f0 K) - mu ρ (Hlog H gt) f0|
      ≤ ∑ k ∈ Finset.range K, (if s k ∈ B then dseq C s δ0 k (s k) else 0) := by
  intro K
  induction K with
  | zero => simp [fseq]
  | succ K ih =>
    have hg := fseq_good ρ hH hC hInf s hf0 hosc K
    have h6 := L6 ρ hH hgt hM hlo hhi B hgB (s K) hg.1 hg.2
    have e : fseq ρ H s f0 (K + 1) = Tk ρ H (s K) (fseq ρ H s f0 K) := rfl
    rw [Finset.sum_range_succ, e]
    have h3 := abs_sub_le (mu ρ (Hlog H gt) (Tk ρ H (s K) (fseq ρ H s f0 K)))
      (mu ρ (Hlog H gt) (fseq ρ H s f0 K)) (mu ρ (Hlog H gt) f0)
    have h4 := abs_sub_comm (mu ρ (Hlog H gt) (Tk ρ H (s K) (fseq ρ H s f0 K)))
      (mu ρ (Hlog H gt) (fseq ρ H s f0 K))
    linarith

/-- comparison of `μ_g f` and `μ f` -/
theorem comparison {H gt : (ι → X) → ℝ} (hH : Bdd H) (hgt : Bdd gt) {M : ℝ} (hM : 0 < M)
    (hlo : ∀ U, M ≤ gt U) (hhi : ∀ U, gt U ≤ 2 * M)
    (B : Finset ι) (hgB : ∀ U V, (∀ k ∈ B, U k = V k) → gt U = gt V)
    (hC : ∀ i j, 0 ≤ C i j) (hInf : Infl ρ H C) {w : ι → ℝ} (hw1 : ∀ j, 1 ≤ w j) {θ : ℝ}
    (hθ1 : θ < 1) (hθ : ∀ i, ∑ j ∈ Finset.univ.erase i, C i j * w j ≤ θ * w i)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ j ∈ B, 1 ≤ r * w j)
    {f : (ι → X) → ℝ} (hf : Bdd f) {δ : ι → ℝ} (hδ0 : ∀ j, 0 ≤ δ j) (hosc : Osc f δ) :
    ∀ ε : ℝ, 0 < ε →
      |mu ρ (Hlog H gt) f - mu ρ H f| ≤ r * ((∑ j, w j * δ j) / (1 - θ)) + ε := by
  intro ε hε
  rcases isEmpty_or_nonempty ι with hI | hI
  · have hU : ∀ U V : ι → X, U = V := fun U V => funext fun k => isEmptyElim k
    obtain ⟨U0⟩ : Nonempty (ι → X) := inferInstance
    have hH' := Bdd_Hlog hH hgt hM hlo hhi
    have h := mu_diff_bound ρ hH' hH hf (ε := δ) hosc
    have h0 : ∑ j, δ j = 0 := by simp
    rw [h0] at h
    have : 0 ≤ r * ((∑ j, w j * δ j) / (1 - θ)) := by simp
    linarith
  · have hpos : 0 < Fintype.card ι := Fintype.card_pos
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let s : ℕ → ι := sweep e hpos
    have hvis : ∀ q j, s (Fintype.card ι * q + (e j).val) = j := sweep_visit e hpos
    obtain ⟨K, hK⟩ := dseq_small hC hw1 hθ1 hθ hδ0 e hpos s hvis (ε / 2) (by linarith)
    have hg := fseq_good ρ hH hC hInf s hf hosc K
    have hH' := Bdd_Hlog hH hgt hM hlo hhi
    have t1 := mu_tele ρ hH hgt hM hlo hhi B hgB hC hInf s hf hosc K
    have t2 := mu_diff_bound ρ hH' hH hg.1 (ε := dseq C s δ K) hg.2
    have t3 := mu_fseq ρ hH hC hInf s hf hosc K
    have hθpos : 0 < 1 - θ := sub_pos.2 hθ1
    have hsum : ∑ k ∈ Finset.range K, (if s k ∈ B then dseq C s δ k (s k) else 0)
        ≤ r * ((∑ j, w j * δ j) / (1 - θ)) := by
      have h1 : ∑ k ∈ Finset.range K, (if s k ∈ B then dseq C s δ k (s k) else 0)
          ≤ ∑ k ∈ Finset.range K, r * (w (s k) * dseq C s δ k (s k)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have ha := dseq_nonneg hC s hδ0 k (s k)
        have hw0 : 0 ≤ w (s k) := le_trans zero_le_one (hw1 _)
        split_ifs with hk
        · have := hr _ hk
          nlinarith
        · exact mul_nonneg hr0 (mul_nonneg hw0 ha)
      have h2 := phi_telescope hC hθ s hδ0 K
      have h3 : 0 ≤ ∑ j, w j * dseq C s δ K j := Finset.sum_nonneg fun j _ =>
        mul_nonneg (le_trans zero_le_one (hw1 j)) (dseq_nonneg hC s hδ0 K j)
      have h4 : (1 - θ) * ∑ k ∈ Finset.range K, w (s k) * dseq C s δ k (s k)
          ≤ ∑ j, w j * δ j := by
        rw [Finset.mul_sum]
        have : ∑ k ∈ Finset.range K, (1 - θ) * (w (s k) * dseq C s δ k (s k))
            = ∑ k ∈ Finset.range K, (1 - θ) * w (s k) * dseq C s δ k (s k) :=
          Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
        rw [this]; linarith
      have h5 : ∑ k ∈ Finset.range K, w (s k) * dseq C s δ k (s k)
          ≤ (∑ j, w j * δ j) / (1 - θ) := by
        rw [le_div_iff₀ hθpos]; linarith
      refine h1.trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h5 hr0
    have h6 := abs_sub_le (mu ρ (Hlog H gt) f) (mu ρ (Hlog H gt) (fseq ρ H s f K))
      (mu ρ H f)
    rw [t3] at t2
    have h7 := abs_sub_comm (mu ρ (Hlog H gt) f) (mu ρ (Hlog H gt) (fseq ρ H s f K))
    have h8 : |mu ρ (Hlog H gt) (fseq ρ H s f K) - mu ρ H f|
        ≤ 2 * ∑ j, dseq C s δ K j := by
      exact t2
    linarith

theorem cov_eq {H f gt : (ι → X) → ℝ} (hH : Bdd H) (hf : Bdd f) (hgt : Bdd gt) {M : ℝ}
    (hM : 0 < M) (hlo : ∀ U, M ≤ gt U) :
    mu ρ H (fun U => f U * gt U) - mu ρ H f * mu ρ H gt
      = mu ρ H gt * (mu ρ (Hlog H gt) f - mu ρ H f) := by
  have hpos : ∀ U, 0 < gt U := fun U => lt_of_lt_of_le hM (hlo U)
  obtain ⟨c0, hc0, hcH⟩ := hH.exp_ge
  have hEz : 0 < Ez ρ H gt := by
    unfold Ez
    refine pos_integral (μ := Pm ι ρ) (G := fun U => gt U * Real.exp (H U)) (hgt.mul hH.exp)
      (c := M * c0) (mul_pos hM hc0) (fun U => ?_)
    exact mul_le_mul (hlo U) (hcH U) hc0.le (hpos U).le
  have hZ := (Zt_pos ρ hH).ne'
  have hE := hEz.ne'
  have h1 : mu ρ H (fun U => f U * gt U) = mu ρ (Hlog H gt) f * mu ρ H gt := by
    rw [mu_Hlog ρ hpos]
    unfold mu
    field_simp
  rw [h1]; ring

theorem cov_const {H f g : (ι → X) → ℝ} (hH : Bdd H) (hf : Bdd f)
    (hc : ∀ U V, g U = g V) :
    mu ρ H (fun U => f U * g U) = mu ρ H f * mu ρ H g := by
  obtain ⟨U0⟩ : Nonempty (ι → X) := inferInstance
  have hg : g = fun _ => g U0 := funext fun U => hc U U0
  have e1 : (fun U => f U * g U) = fun U => g U0 * f U :=
    funext fun U => by rw [hc U U0, mul_comm]
  rw [e1, mu_const_mul ρ f (g U0), hg, mu_const ρ hH]
  ring

/-- **Theorem D** -/
theorem dobrushin_D {H : (ι → X) → ℝ} (hH : Bdd H) (hC : ∀ i j, 0 ≤ C i j)
    (hInf : Infl ρ H C) (A B : Finset ι) (d : ι → ℕ) (R : ℕ)
    (hdA : ∀ i ∈ A, d i = 0) (hdB : ∀ i ∈ B, R ≤ d i)
    (hd : ∀ i j, j ≠ i → C i j ≠ 0 → d j ≤ d i + 1)
    (hsum : ∀ i, ∑ j ∈ Finset.univ.erase i, C i j ≤ 5 / 8)
    {f g : (ι → X) → ℝ} (hf : Bdd f) (hg : Bdd g) {δ : ι → ℝ} (hδ0 : ∀ j, 0 ≤ δ j)
    (hosc : Osc f δ) (hδA : ∀ j, j ∉ A → δ j = 0)
    (hgB : ∀ U V, (∀ k ∈ B, U k = V k) → g U = g V) {M : ℝ} (hM : 0 ≤ M)
    (hgM : ∀ U V, |g U - g V| ≤ M) :
    |mu ρ H (fun U => f U * g U) - mu ρ H f * mu ρ H g|
      ≤ 32 * M * (∑ j, δ j) * (2 / 3) ^ R := by
  have hRHS : 0 ≤ 32 * M * (∑ j, δ j) * (2 / 3 : ℝ) ^ R := by
    have : 0 ≤ ∑ j, δ j := Finset.sum_nonneg fun j _ => hδ0 j
    positivity
  by_cases hconst : ∀ U V, g U = g V
  · rw [cov_const ρ hH hf hconst, sub_self, abs_zero]; exact hRHS
  have hMpos : 0 < M := by
    rcases hM.lt_or_eq with h | h
    · exact h
    · exfalso; apply hconst; intro U V
      have := hgM U V
      rw [← h] at this
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    apply hconst; intro U V
    have : U = V := funext fun k => isEmptyElim k
    rw [this]
  obtain ⟨U0⟩ : Nonempty (ι → X) := inferInstance
  have hbdd : BddBelow (Set.range g) :=
    ⟨g U0 - M, by
      rintro _ ⟨U, rfl⟩
      have := abs_le.1 (hgM U U0)
      linarith [this.1]⟩
  obtain ⟨m, hm_le, hm_ge⟩ : ∃ m : ℝ, (∀ U, m ≤ g U) ∧ (∀ U, g U - M ≤ m) :=
    ⟨⨅ U, g U, fun U => ciInf_le hbdd U, fun U => le_ciInf fun V => by
      have := abs_le.1 (hgM U V)
      linarith [this.2]⟩
  let gt : (ι → X) → ℝ := fun U => g U - m + M
  have hgt : Bdd gt := (hg.sub (Bdd.const m)).add (Bdd.const M)
  have hlo : ∀ U, M ≤ gt U := fun U => by have := hm_le U; simp only [gt]; linarith
  have hhi : ∀ U, gt U ≤ 2 * M := fun U => by have := hm_ge U; simp only [gt]; linarith
  have hgtB : ∀ U V, (∀ k ∈ B, U k = V k) → gt U = gt V := fun U V h => by
    simp only [gt]; rw [hgB U V h]
  -- covariance reduces to the shifted function
  have hcov : mu ρ H (fun U => f U * g U) - mu ρ H f * mu ρ H g
      = mu ρ H (fun U => f U * gt U) - mu ρ H f * mu ρ H gt := by
    have e1 : (fun U => f U * g U) = fun U => f U * gt U + (m - M) * f U :=
      funext fun U => by simp only [gt]; ring
    have e2 : g = fun U => gt U + (m - M) := funext fun U => by simp only [gt]; ring
    have a1 := mu_add ρ hH (hf.mul hgt) ((Bdd.const (m - M)).mul hf)
    have a2 := mu_add ρ hH hgt (Bdd.const (m - M))
    have a3 := mu_const_mul ρ (H := H) f (m - M)
    have a4 := mu_const ρ hH (m - M)
    rw [e1, a1, a3]
    conv_lhs => rw [e2]
    rw [a2, a4]
    ring
  rw [hcov, cov_eq ρ hH hf hgt hMpos hlo, abs_mul]
  -- weights
  let w : ι → ℝ := fun j => (3 / 2 : ℝ) ^ (d j)
  have hw1 : ∀ j, 1 ≤ w j := fun j => one_le_pow₀ (by norm_num)
  have hθ : ∀ i, ∑ j ∈ Finset.univ.erase i, C i j * w j ≤ (15 / 16) * w i := by
    intro i
    have hwi : 0 ≤ w i := le_trans zero_le_one (hw1 i)
    have h1 : ∀ j ∈ Finset.univ.erase i, C i j * w j ≤ C i j * ((3 / 2) * w i) := by
      intro j hj
      by_cases h0 : C i j = 0
      · rw [h0]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (hC i j)
        have := hd i j (Finset.ne_of_mem_erase hj) h0
        show (3 / 2 : ℝ) ^ (d j) ≤ (3 / 2) * (3 / 2 : ℝ) ^ (d i)
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) this
    have h2 : ∑ j ∈ Finset.univ.erase i, C i j * w j
        ≤ (∑ j ∈ Finset.univ.erase i, C i j) * ((3 / 2) * w i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum h1
    have h3 := mul_le_mul_of_nonneg_right (hsum i) (by positivity : (0 : ℝ) ≤ (3 / 2) * w i)
    linarith
  have hr : ∀ j ∈ B, 1 ≤ (2 / 3 : ℝ) ^ R * w j := by
    intro j hj
    have h1 : (3 / 2 : ℝ) ^ R ≤ w j := pow_le_pow_right₀ (by norm_num) (hdB j hj)
    have h2 : (2 / 3 : ℝ) ^ R * (3 / 2) ^ R = 1 := by rw [← mul_pow]; norm_num
    have h3 : (0 : ℝ) < (2 / 3) ^ R := by positivity
    calc (1 : ℝ) = (2 / 3 : ℝ) ^ R * (3 / 2) ^ R := h2.symm
      _ ≤ (2 / 3 : ℝ) ^ R * w j := mul_le_mul_of_nonneg_left h1 h3.le
  have hΦ : ∑ j, w j * δ j = ∑ j, δ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ A
    · simp only [w, hdA j hj, pow_zero, one_mul]
    · rw [hδA j hj]; simp
  have hcomp := comparison ρ hH hgt hMpos hlo hhi B hgtB hC hInf (w := w) hw1
    (θ := 15 / 16) (by norm_num) hθ (r := (2 / 3 : ℝ) ^ R) (by positivity) hr hf hδ0 hosc
  have hmg : |mu ρ H gt| ≤ 2 * M :=
    mu_abs_le ρ hH hgt (fun U => by
      rw [abs_of_pos (lt_of_lt_of_le hMpos (hlo U))]; exact hhi U)
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  have hε : 0 < ε' / (2 * M) := by positivity
  have h := hcomp _ hε
  rw [hΦ] at h
  have e : (1 - (15 / 16 : ℝ)) = 1 / 16 := by norm_num
  rw [e] at h
  calc |mu ρ H gt| * |mu ρ (Hlog H gt) f - mu ρ H f|
      ≤ (2 * M) * ((2 / 3 : ℝ) ^ R * ((∑ j, δ j) / (1 / 16)) + ε' / (2 * M)) :=
        mul_le_mul hmg h (abs_nonneg _) (by positivity)
    _ = 32 * M * (∑ j, δ j) * (2 / 3 : ℝ) ^ R + ε' := by
        field_simp
        ring

end Dyn

end Dob
end YMN

#print axioms YMN.Dob.dobrushin_D
