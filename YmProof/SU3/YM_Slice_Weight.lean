import Mathlib
import YmProof.SU3.YM_Integral_PSD
import YmProof.SU3.YM_Physical_Transfer

open MeasureTheory

namespace YM3

variable {L : ℕ} [NeZero L]

private lemma continuous_sum_aux {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_aux {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have h1 : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Shift of a spatial site in direction `μ` (periodic). -/
def shift3 (x : Fin 3 → Fin L) (μ : Fin 3) : Fin 3 → Fin L := Function.update x μ (x μ + 1)

/-- Spatial plaquette holonomy on a slice. -/
def plaq3 (U : SliceConfig L) (x : Fin 3 → Fin L) (μ ν : Fin 3) : SU3 :=
  U (x, μ) * U (shift3 x μ, ν) * (U (shift3 x ν, μ))⁻¹ * (U (x, ν))⁻¹

/-- Spatial Wilson action `β Σ_{x, μ<ν} (1 - ½Re tr U_p)` on one slice. -/
noncomputable def sliceSpatialAction (L : ℕ) [NeZero L] (β : ℝ) (U : SliceConfig L) : ℝ :=
  β * ∑ x : Fin 3 → Fin L, ∑ μ : Fin 3, ∑ ν : Fin 3,
    if μ < ν then 1 - nReTr (plaq3 U x μ ν) else 0

noncomputable def sliceWeight (L : ℕ) [NeZero L] (β : ℝ) (U : SliceConfig L) : ℝ :=
  Real.exp (-(sliceSpatialAction L β U) / 2)

theorem continuous_plaq3 (x : Fin 3 → Fin L) (μ ν : Fin 3) :
    Continuous fun U : SliceConfig L => plaq3 U x μ ν := by
  unfold plaq3
  have h : ∀ e : SliceIdx L, Continuous fun U : SliceConfig L => U e := fun e => continuous_apply e
  exact (((h _).mul (h _)).mul (h _).inv).mul (h _).inv

theorem continuous_sliceSpatialAction (β : ℝ) :
    Continuous fun U : SliceConfig L => sliceSpatialAction L β U := by
  unfold sliceSpatialAction
  refine continuous_const.mul ?_
  refine continuous_sum_aux _ _ fun x _ => ?_
  refine continuous_sum_aux _ _ fun μ _ => ?_
  refine continuous_sum_aux _ _ fun ν _ => ?_
  by_cases h : μ < ν
  · simp only [h, ite_true]
    exact continuous_const.sub (continuous_nReTr.comp (continuous_plaq3 x μ ν))
  · simp only [h, ite_false]
    exact continuous_const

theorem continuous_sliceWeight (β : ℝ) : Continuous (sliceWeight L β) :=
  Real.continuous_exp.comp ((continuous_sliceSpatialAction β).neg.div_const 2)

theorem measurable_sliceWeight (β : ℝ) : Measurable (sliceWeight L β) :=
  (continuous_sliceWeight β).measurable

theorem nReTr_le_one (U : SU3) : nReTr U ≤ 1 := by
  have h00 := le_trans (Complex.abs_re_le_norm ((U : Matrix (Fin 3) (Fin 3) ℂ) 0 0))
    (su3_entry_norm_le_one (U : Matrix (Fin 3) (Fin 3) ℂ) U.2 0 0)
  have h11 := le_trans (Complex.abs_re_le_norm ((U : Matrix (Fin 3) (Fin 3) ℂ) 1 1))
    (su3_entry_norm_le_one (U : Matrix (Fin 3) (Fin 3) ℂ) U.2 1 1)
  have h22 := le_trans (Complex.abs_re_le_norm ((U : Matrix (Fin 3) (Fin 3) ℂ) 2 2))
    (su3_entry_norm_le_one (U : Matrix (Fin 3) (Fin 3) ℂ) U.2 2 2)
  have h00' := (abs_le.mp h00).2
  have h11' := (abs_le.mp h11).2
  have h22' := (abs_le.mp h22).2
  unfold nReTr
  rw [Complex.add_re, Complex.add_re]
  linarith

theorem sliceSpatialAction_nonneg {β : ℝ} (hβ : 0 ≤ β) (U : SliceConfig L) :
    0 ≤ sliceSpatialAction L β U := by
  unfold sliceSpatialAction
  refine mul_nonneg hβ (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun μ _ =>
    Finset.sum_nonneg fun ν _ => ?_)
  by_cases h : μ < ν
  · simp only [h, ite_true, sub_nonneg]
    exact nReTr_le_one _
  · simp only [h, ite_false, le_refl]

theorem sliceWeight_bdd {β : ℝ} (hβ : 0 ≤ β) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ u, |sliceWeight L β u| ≤ G := by
  refine ⟨1, zero_le_one, fun u => ?_⟩
  unfold sliceWeight
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have hs := sliceSpatialAction_nonneg (L := L) hβ u
  linarith

/-- Slice kernel `k(u,v) = w(u) w(v) ∏_l exp(β nReTr(u_l⁻¹ v_l))`. -/
noncomputable def kSlice (L : ℕ) [NeZero L] (β : ℝ) (u v : SliceConfig L) : ℝ :=
  sliceWeight L β u * sliceWeight L β v *
    ∏ l : SliceIdx L, Real.exp (β * nReTr ((u l)⁻¹ * v l))

theorem continuous_kSlice (β : ℝ) :
    Continuous fun p : SliceConfig L × SliceConfig L => kSlice L β p.1 p.2 := by
  unfold kSlice
  refine (((continuous_sliceWeight β).comp continuous_fst).mul
    ((continuous_sliceWeight β).comp continuous_snd)).mul ?_
  refine continuous_prod_aux _ _ fun l _ => ?_
  refine Real.continuous_exp.comp (continuous_const.mul (continuous_nReTr.comp ?_))
  have h1 : Continuous fun p : SliceConfig L × SliceConfig L => p.1 l :=
    (continuous_apply l).comp continuous_fst
  have h2 : Continuous fun p : SliceConfig L × SliceConfig L => p.2 l :=
    (continuous_apply l).comp continuous_snd
  exact h1.inv.mul h2

theorem nReTr_symm (a b : SU3) : nReTr (a⁻¹ * b) = nReTr (b⁻¹ * a) := by
  have h1 := phi_inner a b
  have h2 := phi_inner b a
  have hs : ∑ c : Fin 3 × Fin 3 × Bool, phi a c * phi b c
      = ∑ c : Fin 3 × Fin 3 × Bool, phi b c * phi a c :=
    Finset.sum_congr rfl fun c _ => mul_comm _ _
  linarith

theorem kSlice_symm (β : ℝ) (u v : SliceConfig L) : kSlice L β u v = kSlice L β v u := by
  unfold kSlice
  rw [mul_comm (sliceWeight L β u) (sliceWeight L β v)]
  refine congrArg (sliceWeight L β v * sliceWeight L β u * ·) ?_
  exact Finset.prod_congr rfl fun l _ => by rw [nReTr_symm]

/-- Feed into the integral-PSD theorem: the slice kernel is integral-PSD for β ≥ 0. -/
theorem kSlice_hpsd (β : ℝ) (hβ : 0 ≤ β) (f : SliceConfig L → ℝ)
    (hf : Integrable f (μSlice L)) :
    0 ≤ ∫ z, f z.1 * kSlice L β z.1 z.2 * f z.2 ∂((μSlice L).prod (μSlice L)) := by
  obtain ⟨G, hG0, hG⟩ := sliceWeight_bdd (L := L) hβ
  have hg_meas : Measurable (sliceWeight L β) := measurable_sliceWeight β
  unfold kSlice
  exact slice_kernel_hpsd L β hβ (sliceWeight L β) hg_meas G hG0 hG f hf

end YM3