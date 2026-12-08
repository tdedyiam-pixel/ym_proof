import Mathlib
import YmProof.SUN.YM_Lattice_Measure
import YmProof.SUN.YM_SUN_Instances
import YmProof.SUN.YM_Haar_SUN
import YmProof.SUN.YM_Kernel_PosDef

open MeasureTheory Filter Topology

namespace YMN
variable [Rank]
theorem pow_inner_expand {ι : Type} [Fintype ι] (x y : ι → ℝ) (n : ℕ) :
    (∑ a, x a * y a) ^ n = ∑ p : Fin n → ι, (∏ i, x (p i)) * (∏ i, y (p i)) := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset ι))
    (fun _ a => x a * y a)
  rw [Fintype.piFinset_univ] at h
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  exact Finset.sum_congr rfl fun p _ => Finset.prod_mul_distrib

theorem hasSum_exp_real (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

theorem partial_exp_bound (x A β : ℝ) (hβ : 0 ≤ β) (hx : |x| ≤ A) (N : ℕ) :
    |∑ n ∈ Finset.range N, (β * x) ^ n / (Nat.factorial n : ℝ)| ≤ Real.exp (β * A) := by
  calc |∑ n ∈ Finset.range N, (β * x) ^ n / (Nat.factorial n : ℝ)|
      ≤ ∑ n ∈ Finset.range N, |(β * x) ^ n / (Nat.factorial n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range N, (β * A) ^ n / (Nat.factorial n : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [abs_div, abs_pow, abs_mul, abs_of_nonneg hβ, Nat.abs_cast]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact pow_le_pow_left₀ (mul_nonneg hβ (abs_nonneg _)) (mul_le_mul_of_nonneg_left hx hβ) n
    _ ≤ Real.exp (β * A) :=
        Real.sum_le_exp_of_nonneg (mul_nonneg hβ (le_trans (abs_nonneg _) hx)) N

theorem norm_bound_aux {a b u v s G E : ℝ} (hG0 : 0 ≤ G) (hu : |u| ≤ G) (hv : |v| ≤ G)
    (hs : |s| ≤ E) : ‖a * (u * v * s) * b‖ ≤ ‖a‖ * ‖b‖ * (G * G * E) := by
  have h1 : |u * v * s| ≤ G * G * E := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hu hv (abs_nonneg _) hG0) hs (abs_nonneg _) (mul_nonneg hG0 hG0)
  calc ‖a * (u * v * s) * b‖ = ‖a‖ * ‖u * v * s‖ * ‖b‖ := by rw [norm_mul, norm_mul]
    _ = ‖a‖ * |u * v * s| * ‖b‖ := by rw [Real.norm_eq_abs (u * v * s)]
    _ ≤ ‖a‖ * (G * G * E) * ‖b‖ := by gcongr
    _ = ‖a‖ * ‖b‖ * (G * G * E) := by ring

theorem sum_aux (a b c : ℝ) (T : ℕ → ℝ) (N : ℕ) :
    a * (b * ∑ n ∈ Finset.range N, T n) * c = ∑ n ∈ Finset.range N, a * (b * T n) * c := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]

private lemma integrable_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_aux s f fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

section Gen
variable {X : Type*} [MeasurableSpace X]

theorem integrable_mul_bdd {μ : Measure X} {f w : X → ℝ} (hf : Integrable f μ)
    (hw : Measurable w) (C : ℝ) (hC : ∀ x, |w x| ≤ C) :
    Integrable (fun x => f x * w x) μ := by
  refine Integrable.mono' (hf.norm.mul_const C) ?_ (ae_of_all _ fun x => ?_)
  · exact hf.aestronglyMeasurable.mul hw.aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC x) (norm_nonneg _)

theorem term_nonneg {μ : Measure X} [IsProbabilityMeasure μ] {h : X → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ ∫ z, c * (h z.1 * h z.2) ∂(μ.prod μ) := by
  rw [integral_const_mul, integral_prod_mul]
  exact mul_nonneg hc (mul_self_nonneg _)

theorem integral_psd_exp_gram {μ : Measure X} [IsProbabilityMeasure μ]
    {ι : Type} [Fintype ι] (Φ : X → ι → ℝ) (hΦ : ∀ a, Measurable fun x => Φ x a)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ x a, |Φ x a| ≤ B)
    (g : X → ℝ) (hg : Measurable g) (G : ℝ) (hG0 : 0 ≤ G) (hG : ∀ x, |g x| ≤ G)
    {β : ℝ} (hβ : 0 ≤ β) {f : X → ℝ} (hf : Integrable f μ) :
    0 ≤ ∫ z, f z.1 * (g z.1 * g z.2 * Real.exp (β * ∑ a, Φ z.1 a * Φ z.2 a)) * f z.2
      ∂(μ.prod μ) := by
  classical
  have hK : ∀ z : X × X, |∑ a, Φ z.1 a * Φ z.2 a| ≤ (Fintype.card ι : ℝ) * (B * B) := by
    intro z
    calc |∑ a, Φ z.1 a * Φ z.2 a| ≤ ∑ a, |Φ z.1 a * Φ z.2 a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : ι, B * B := Finset.sum_le_sum fun a _ => by
          rw [abs_mul]; exact mul_le_mul (hB _ a) (hB _ a) (abs_nonneg _) hB0
      _ = (Fintype.card ι : ℝ) * (B * B) := by simp
  have hh : ∀ (n : ℕ) (p : Fin n → ι),
      Integrable (fun x => f x * (g x * ∏ i, Φ x (p i))) μ := by
    intro n p
    refine integrable_mul_bdd hf (hg.mul (Finset.measurable_prod _ fun i _ => hΦ (p i)))
      (G * B ^ n) (fun x => ?_)
    rw [abs_mul, Finset.abs_prod]
    refine mul_le_mul (hG x) ?_ (Finset.prod_nonneg fun i _ => abs_nonneg _) hG0
    calc ∏ i : Fin n, |Φ x (p i)| ≤ ∏ _i : Fin n, B := by
          gcongr with i _
          exact hB x (p i)
      _ = B ^ n := by simp
  have hn : ∀ (n : ℕ) (z : X × X),
      f z.1 * (g z.1 * g z.2 * ((β * ∑ a, Φ z.1 a * Φ z.2 a) ^ n / (Nat.factorial n : ℝ))) * f z.2
      = ∑ p : Fin n → ι, (β ^ n / (Nat.factorial n : ℝ)) *
          ((f z.1 * (g z.1 * ∏ i, Φ z.1 (p i))) * (f z.2 * (g z.2 * ∏ i, Φ z.2 (p i)))) := by
    intro n z
    rw [mul_pow, pow_inner_expand]
    simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  have key : ∀ N : ℕ, 0 ≤ ∫ z, f z.1 * (g z.1 * g z.2 *
      ∑ n ∈ Finset.range N, (β * ∑ a, Φ z.1 a * Φ z.2 a) ^ n / (Nat.factorial n : ℝ)) * f z.2
      ∂(μ.prod μ) := by
    intro N
    have hrw : (fun z : X × X => f z.1 * (g z.1 * g z.2 *
        ∑ n ∈ Finset.range N, (β * ∑ a, Φ z.1 a * Φ z.2 a) ^ n / (Nat.factorial n : ℝ)) * f z.2)
        = fun z => ∑ n ∈ Finset.range N, ∑ p : Fin n → ι, (β ^ n / (Nat.factorial n : ℝ)) *
          ((f z.1 * (g z.1 * ∏ i, Φ z.1 (p i))) * (f z.2 * (g z.2 * ∏ i, Φ z.2 (p i)))) := by
      funext z
      rw [sum_aux]
      exact Finset.sum_congr rfl fun n _ => hn n z
    rw [hrw, integral_sum_aux _ _ (fun n _ => ?_)]
    · refine Finset.sum_nonneg fun n _ => ?_
      rw [integral_sum_aux _ _ (fun p _ => ?_)]
      · exact Finset.sum_nonneg fun p _ =>
          term_nonneg (μ := μ) (h := fun x => f x * (g x * ∏ i, Φ x (p i)))
            (div_nonneg (pow_nonneg hβ n) (Nat.cast_nonneg _))
      · exact ((hh n p).mul_prod (hh n p)).const_mul _
    · exact integrable_sum_aux _ _ fun p _ => ((hh n p).mul_prod (hh n p)).const_mul _
  have hlim : Tendsto (fun N : ℕ => ∫ z, f z.1 * (g z.1 * g z.2 *
      ∑ n ∈ Finset.range N, (β * ∑ a, Φ z.1 a * Φ z.2 a) ^ n / (Nat.factorial n : ℝ)) * f z.2
      ∂(μ.prod μ)) atTop
      (𝓝 (∫ z, f z.1 * (g z.1 * g z.2 * Real.exp (β * ∑ a, Φ z.1 a * Φ z.2 a)) * f z.2
        ∂(μ.prod μ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z : X × X => ‖f z.1‖ * ‖f z.2‖ *
        (G * G * Real.exp (β * ((Fintype.card ι : ℝ) * (B * B))))) ?_ ?_ ?_ ?_
    · intro N
      have h1 : AEStronglyMeasurable (fun z : X × X => f z.1) (μ.prod μ) :=
        hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have h2 : AEStronglyMeasurable (fun z : X × X => f z.2) (μ.prod μ) :=
        hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have h3 : Measurable (fun z : X × X => g z.1 * g z.2 *
          ∑ n ∈ Finset.range N, (β * ∑ a, Φ z.1 a * Φ z.2 a) ^ n / (Nat.factorial n : ℝ)) := by
        refine ((hg.comp measurable_fst).mul (hg.comp measurable_snd)).mul
          (Finset.measurable_sum _ fun n _ => ?_)
        refine Measurable.div_const (Measurable.pow_const (measurable_const.mul
          (Finset.measurable_sum _ fun a _ => ?_)) n) _
        exact ((hΦ a).comp measurable_fst).mul ((hΦ a).comp measurable_snd)
      exact (h1.mul h3.aestronglyMeasurable).mul h2
    · exact (hf.norm.mul_prod hf.norm).mul_const _
    · intro N
      refine ae_of_all _ fun z => ?_
      exact norm_bound_aux hG0 (hG z.1) (hG z.2)
        (partial_exp_bound _ _ β hβ (hK z) N)
    · refine ae_of_all _ fun z => ?_
      have hs := (hasSum_exp_real (β * ∑ a, Φ z.1 a * Φ z.2 a)).tendsto_sum_nat
      exact ((hs.const_mul (g z.1 * g z.2)).const_mul (f z.1)).mul_const (f z.2)
  exact ge_of_tendsto' hlim key

end Gen

abbrev SliceIdx (L : ℕ) := (Fin 3 → Fin L) × Fin 3

abbrev SliceConfig (L : ℕ) := SliceIdx L → SUc

noncomputable def μSlice (L : ℕ) : Measure (SliceConfig L) :=
  Measure.pi (fun _ : SliceIdx L => haarSU3)

instance (L : ℕ) : IsProbabilityMeasure (μSlice L) := by
  unfold μSlice; infer_instance

def phi (U : SUc) (c : Fin Rank.n × Fin Rank.n × Bool) : ℝ :=
  if c.2.2 then ((U : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) c.2.1 c.1).re
  else ((U : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) c.2.1 c.1).im

theorem abs_phi_le (U : SUc) (c : Fin Rank.n × Fin Rank.n × Bool) : |phi U c| ≤ 1 := by
  have h := su3_entry_norm_le_one (U : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) U.2 c.2.1 c.1
  unfold phi
  by_cases hb : c.2.2 = true
  · simp only [hb, ↓reduceIte]; exact le_trans (Complex.abs_re_le_norm _) h
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact le_trans (Complex.abs_im_le_norm _) h

theorem continuous_phi (c : Fin Rank.n × Fin Rank.n × Bool) : Continuous fun U : SUc => phi U c := by
  unfold phi
  by_cases hb : c.2.2 = true
  · simp only [hb, ↓reduceIte]
    exact Complex.continuous_re.comp (continuous_subtype_val.matrix_elem _ _)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact Complex.continuous_im.comp (continuous_subtype_val.matrix_elem _ _)

theorem phi_inner (U V : SUc) :
    ∑ c : Fin Rank.n × Fin Rank.n × Bool, phi U c * phi V c = (Rank.n : ℝ) * nReTr (U⁻¹ * V) := by
  have e : ∑ c : Fin Rank.n × Fin Rank.n × Bool, phi U c * phi V c =
      ∑ i : Fin Rank.n, ∑ j : Fin Rank.n,
        (((U : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) j i).re * ((V : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) j i).re
         + ((U : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) j i).im * ((V : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) j i).im) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [phi]
  rw [e, nReTr_inv_mul, ← mul_assoc, mul_one_div, div_self rank_pos.ne', one_mul]

theorem integral_psd_slice (L : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (g : SliceConfig L → ℝ) (hg : Measurable g) (G : ℝ) (hG0 : 0 ≤ G) (hG : ∀ u, |g u| ≤ G)
    {f : SliceConfig L → ℝ} (hf : Integrable f (μSlice L)) :
    0 ≤ ∫ z, f z.1 * (g z.1 * g z.2 * ∏ l : SliceIdx L,
        Real.exp (β * nReTr ((z.1 l)⁻¹ * z.2 l))) * f z.2 ∂((μSlice L).prod (μSlice L)) := by
  have hΦ : ∀ a : SliceIdx L × (Fin Rank.n × Fin Rank.n × Bool),
      Measurable fun u : SliceConfig L => phi (u a.1) a.2 := fun a =>
    (continuous_phi a.2).measurable.comp (measurable_pi_apply a.1)
  have main := integral_psd_exp_gram (μ := μSlice L)
    (Φ := fun u (a : SliceIdx L × (Fin Rank.n × Fin Rank.n × Bool)) => phi (u a.1) a.2)
    hΦ 1 zero_le_one (fun u a => abs_phi_le _ _)
    g hg G hG0 hG (β := β / (Rank.n : ℝ)) (div_nonneg hβ rank_pos.le) hf
  have hexp : ∀ u v : SliceConfig L,
      ∏ l : SliceIdx L, Real.exp (β * nReTr ((u l)⁻¹ * v l))
        = Real.exp ((β / (Rank.n : ℝ)) * ∑ a : SliceIdx L × (Fin Rank.n × Fin Rank.n × Bool),
            phi (u a.1) a.2 * phi (v a.1) a.2) := by
    intro u v
    rw [← Real.exp_sum]
    congr 1
    have hsum : (∑ a : SliceIdx L × (Fin Rank.n × Fin Rank.n × Bool),
        phi (u a.1) a.2 * phi (v a.1) a.2)
        = ∑ l : SliceIdx L, (Rank.n : ℝ) * nReTr ((u l)⁻¹ * v l) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun l _ => phi_inner (u l) (v l)
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := rank_pos.ne'
    field_simp
  refine le_of_le_of_eq main ?_
  congr 1
  funext z
  rw [hexp]

end YMN