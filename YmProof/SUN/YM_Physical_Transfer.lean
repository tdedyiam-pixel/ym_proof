import Mathlib
import YmProof.SUN.YM_Slice_Transfer
import YmProof.SUN.YM_Integral_PSD

open MeasureTheory InnerProductSpace

namespace YMN
variable [Rank]
section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def IsKernelOp (k : X → X → ℝ) (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ f g : Lp ℝ 2 μ, ⟪T f, g⟫_ℝ = ∫ z, (f z.1) * k z.1 z.2 * (g z.2) ∂(μ.prod μ)

theorem lp_integrable (f : Lp ℝ 2 μ) : Integrable (f : X → ℝ) μ := by
  first
    | exact (Lp.memLp f).integrable one_le_two
    | exact MemLp.integrable one_le_two (Lp.memLp f)
    | exact (Lp.memℒp f).integrable one_le_two
    | exact Memℒp.integrable one_le_two (Lp.memℒp f)

theorem posSymm_of_kernelOp {k : X → X → ℝ} {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : IsKernelOp μ k T) (hk : ∀ x y, k x y = k y x)
    (hpsd : ∀ f : X → ℝ, Integrable f μ → 0 ≤ ∫ z, f z.1 * k z.1 z.2 * f z.2 ∂(μ.prod μ)) :
    PosSymm T := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [hT x y, ← real_inner_comm, hT y x]
    rw [← integral_prod_swap (fun z : X × X => (x z.1) * k z.1 z.2 * (y z.2))]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hk z.2 z.1]; ring
  · rw [hT x x]
    exact hpsd _ (lp_integrable μ x)

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem posSymm_compress {T P : H →L[ℝ] H} (hT : PosSymm T)
    (hPs : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) : PosSymm (P.comp (T.comp P)) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply]
    rw [hPs, hT.symm, ← hPs]
  · simp only [ContinuousLinearMap.comp_apply]
    rw [hPs]
    exact hT.nonneg (P x)

theorem rp_physical_bound (Pg T₀ Pb Qb : H →L[ℝ] H) (hT₀ : PosSymm T₀)
    (hPgs : ∀ x y : H, ⟪Pg x, y⟫_ℝ = ⟪x, Pg y⟫_ℝ)
    (hPQ : Pb + Qb = 1)
    (hPs : ∀ x y : H, ⟪Pb x, y⟫_ℝ = ⟪x, Pb y⟫_ℝ)
    (hQs : ∀ x y : H, ⟪Qb x, y⟫_ℝ = ⟪x, Qb y⟫_ℝ)
    (hPQ0 : ∀ x : H, Pb (Qb x) = 0) :
    ‖Qb.comp ((Pg.comp (T₀.comp Pg)).comp Pb)‖ ^ 2 ≤
      ‖Qb.comp ((Pg.comp (T₀.comp Pg)).comp Qb)‖ * ‖Pb.comp ((Pg.comp (T₀.comp Pg)).comp Pb)‖ :=
  cross_block_bound_pos Pb Qb _ (posSymm_compress hT₀ hPgs) hPQ hPs hQs hPQ0

end

theorem slice_kernel_hpsd (L : ℕ) (β : ℝ) (hβ : 0 ≤ β) (g : SliceConfig L → ℝ)
    (hg : Measurable g) (G : ℝ) (hG0 : 0 ≤ G) (hG : ∀ u, |g u| ≤ G)
    (f : SliceConfig L → ℝ) (hf : Integrable f (μSlice L)) :
    0 ≤ ∫ z, f z.1 *
      (fun u v : SliceConfig L => g u * g v * ∏ l : SliceIdx L,
        Real.exp (β * nReTr ((u l)⁻¹ * v l))) z.1 z.2 * f z.2
      ∂((μSlice L).prod (μSlice L)) :=
  integral_psd_slice L β hβ g hg G hG0 hG hf

end YMN