import Mathlib
import YmProof.SUN.YM_Trace

open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal NNReal

/-!
# Task C2: Perron data for the physical transfer operator `Tphys L β`

For fixed `L` and every `β ≥ 0`, with `T := Tphys L β` and `lam := ‖T‖`:
* `T` is compact (Hilbert–Schmidt, from `trace_sum`);
* `lam > 0` is an eigenvalue with a continuous, strictly positive, bounded eigenfunction `ψ`;
* `ψ` is simple, and `⟪T f, f⟫ ≤ lam1 ‖f‖²` for `f ⊥ ψ`, with `lam1 < lam`.

Part 1 is generic Hilbert-space material; part 2 is the kernel argument
(`kP ≥ c0 > 0` forces a top eigenvector to have constant sign).
-/

namespace YMN
variable [Rank]
namespace Perron

/-! ## 1. Generic Hilbert-space lemmas -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem rankOne_compact (a c : E) :
    IsCompactOperator ((ContinuousLinearMap.toSpanSingleton ℝ c).comp (innerSL ℝ a)) :=
  (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ a)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℝ c)

/-- a Hilbert–Schmidt operator is compact -/
theorem compact_of_hs {ι : Type*} (b : HilbertBasis ι ℝ E) (T : E →L[ℝ] E)
    (hs : Summable fun i => ‖T (b i)‖ ^ 2) : IsCompactOperator T := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : ℝ, HasSum (fun i => ‖T (b i)‖ ^ 2) A := ⟨_, hs.hasSum⟩
  have hA' : Tendsto (fun F : Finset ι => ∑ i ∈ F, ‖T (b i)‖ ^ 2) atTop (𝓝 A) := hA
  let R : ι → (E →L[ℝ] E) := fun i =>
    (ContinuousLinearMap.toSpanSingleton ℝ (T (b i))).comp (innerSL ℝ (b i))
  have hR : ∀ i, R i ∈ compactOperator (RingHom.id ℝ) E E := fun i =>
    rankOne_compact (b i) (T (b i))
  have hS : ∀ F : Finset ι, (∑ i ∈ F, R i) ∈ compactOperator (RingHom.id ℝ) E E := fun F =>
    Submodule.sum_mem _ (fun i _ => hR i)
  have hSf : ∀ (F : Finset ι) (f : E),
      (∑ i ∈ F, R i) f = ∑ i ∈ F, (b.repr f i) • T (b i) := by
    intro F f
    rw [ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show (ContinuousLinearMap.toSpanSingleton ℝ (T (b i))) (innerSL ℝ (b i) f) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, b.repr_apply_apply]
  have key : ∀ (F : Finset ι) (f : E),
      ‖T f - (∑ i ∈ F, R i) f‖ ≤ Real.sqrt (A - ∑ i ∈ F, ‖T (b i)‖ ^ 2) * ‖f‖ := by
    intro F f
    rw [hSf]
    have h1 : HasSum (fun i => b.repr f i • T (b i)) (T f) := by
      simpa only [map_smul] using (b.hasSum_repr f).mapL T
    have h2 : HasSum (fun i => if i ∈ F then b.repr f i • T (b i) else 0)
        (∑ i ∈ F, b.repr f i • T (b i)) := by
      have h : HasSum (fun i => if i ∈ F then b.repr f i • T (b i) else 0)
          (∑ i ∈ F, (if i ∈ F then b.repr f i • T (b i) else 0)) :=
        hasSum_sum_of_ne_finset_zero (fun i hi => if_neg hi)
      have e : ∑ i ∈ F, (if i ∈ F then b.repr f i • T (b i) else 0)
          = ∑ i ∈ F, b.repr f i • T (b i) :=
        Finset.sum_congr rfl (fun i hi => by simp [hi])
      rwa [e] at h
    have h3 := h1.sub h2
    have hlim : Tendsto (fun G : Finset ι => ‖∑ i ∈ G, (b.repr f i • T (b i) -
        (if i ∈ F then b.repr f i • T (b i) else 0))‖) atTop
        (𝓝 ‖T f - ∑ i ∈ F, b.repr f i • T (b i)‖) :=
      (continuous_norm.tendsto _).comp h3
    refine le_of_tendsto hlim (eventually_atTop.2 ⟨F, fun G hFG => ?_⟩)
    have hterm : ∀ i, ‖b.repr f i • T (b i) - (if i ∈ F then b.repr f i • T (b i) else 0)‖
        = |b.repr f i| * (if i ∈ F then 0 else ‖T (b i)‖) := by
      intro i
      by_cases hi : i ∈ F
      · simp [hi]
      · simp [hi, norm_smul, Real.norm_eq_abs]
    have hB : ∑ i ∈ G, |b.repr f i| ^ 2 ≤ ‖f‖ ^ 2 := by
      have := b.orthonormal.sum_inner_products_le (s := G) f
      simpa [b.repr_apply_apply, Real.norm_eq_abs] using this
    have hC : ∑ i ∈ G, (if i ∈ F then (0 : ℝ) else ‖T (b i)‖) ^ 2
        ≤ A - ∑ i ∈ F, ‖T (b i)‖ ^ 2 := by
      have e0 := Finset.sum_sdiff hFG (f := fun i => (if i ∈ F then (0 : ℝ) else ‖T (b i)‖) ^ 2)
      have hF0 : ∑ i ∈ F, (if i ∈ F then (0 : ℝ) else ‖T (b i)‖) ^ 2 = 0 :=
        Finset.sum_eq_zero (fun i hi => by simp [hi])
      have hGF : ∑ i ∈ G \ F, (if i ∈ F then (0 : ℝ) else ‖T (b i)‖) ^ 2
          = ∑ i ∈ G \ F, ‖T (b i)‖ ^ 2 :=
        Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_sdiff.1 hi).2])
      rw [hF0, add_zero, hGF] at e0
      have e2 := Finset.sum_sdiff hFG (f := fun i => ‖T (b i)‖ ^ 2)
      have e3 : ∑ i ∈ G, ‖T (b i)‖ ^ 2 ≤ A := sum_le_hasSum G (fun i _ => sq_nonneg _) hA
      linarith
    calc ‖∑ i ∈ G, (b.repr f i • T (b i) - (if i ∈ F then b.repr f i • T (b i) else 0))‖
        ≤ ∑ i ∈ G, ‖b.repr f i • T (b i) - (if i ∈ F then b.repr f i • T (b i) else 0)‖ :=
          norm_sum_le _ _
      _ = ∑ i ∈ G, |b.repr f i| * (if i ∈ F then 0 else ‖T (b i)‖) :=
          Finset.sum_congr rfl (fun i _ => hterm i)
      _ ≤ Real.sqrt (∑ i ∈ G, |b.repr f i| ^ 2) *
            Real.sqrt (∑ i ∈ G, (if i ∈ F then (0 : ℝ) else ‖T (b i)‖) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ ‖f‖ * Real.sqrt (A - ∑ i ∈ F, ‖T (b i)‖ ^ 2) := by
          refine mul_le_mul ?_ (Real.sqrt_le_sqrt hC) (Real.sqrt_nonneg _) (norm_nonneg _)
          calc Real.sqrt (∑ i ∈ G, |b.repr f i| ^ 2) ≤ Real.sqrt (‖f‖ ^ 2) :=
                Real.sqrt_le_sqrt hB
            _ = ‖f‖ := Real.sqrt_sq (norm_nonneg _)
      _ = Real.sqrt (A - ∑ i ∈ F, ‖T (b i)‖ ^ 2) * ‖f‖ := mul_comm _ _
  have hε : Tendsto (fun F : Finset ι => Real.sqrt (A - ∑ i ∈ F, ‖T (b i)‖ ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun F : Finset ι => A - ∑ i ∈ F, ‖T (b i)‖ ^ 2) atTop (𝓝 (A - A)) :=
      tendsto_const_nhds.sub hA'
    rw [sub_self] at h1
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    exact h2
  have hnorm : ∀ F : Finset ι,
      ‖(∑ i ∈ F, R i) - T‖ ≤ Real.sqrt (A - ∑ i ∈ F, ‖T (b i)‖ ^ 2) := by
    intro F
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun f => ?_)
    have := key F f
    rw [ContinuousLinearMap.sub_apply, norm_sub_rev]
    exact this
  have htend : Tendsto (fun F : Finset ι => ∑ i ∈ F, R i) atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun F => norm_nonneg _) hnorm hε
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall fun F => hS F)

/-- a compact, symmetric, positive operator with `‖T‖ > 0` has `‖T‖` as an eigenvalue -/
theorem top_eigen (T : E →L[ℝ] E) (hc : IsCompactOperator T)
    (hs : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (hp : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (hT : 0 < ‖T‖) :
    ∃ v : E, ‖v‖ = 1 ∧ T v = ‖T‖ • v := by
  have hsym : (T : E →ₗ[ℝ] E).IsSymmetric := fun x y => hs x y
  have hsa : IsSelfAdjoint T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 hsym
  have hrad : spectralRadius ℝ T = ‖T‖₊ :=
    ContinuousLinearMap.spectralRadius_eq_nnNorm (𝕜 := ℝ) T hsa
  rw [spectralRadius_eq_of_unital] at hrad
  have hK : IsCompact (spectrum ℝ T) := spectrum.isCompact T
  have hne : (spectrum ℝ T).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at hrad
    have h0 : ((‖T‖₊ : ℝ≥0) : ℝ≥0∞) = 0 := by rw [← hrad]; simp
    have h1 : ‖T‖₊ = 0 := by exact_mod_cast h0
    have hT0 : T = 0 := nnnorm_eq_zero.1 h1
    rw [hT0, norm_zero] at hT
    exact lt_irrefl _ hT
  obtain ⟨μ, hμK, hμmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have hμle : ‖μ‖ ≤ ‖T‖ := by
    have h1 : ((‖μ‖₊ : ℝ≥0) : ℝ≥0∞) ≤ ((‖T‖₊ : ℝ≥0) : ℝ≥0∞) := by
      rw [← hrad]
      exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℝ T) => ((‖k‖₊ : ℝ≥0) : ℝ≥0∞)) μ hμK
    have h2 : ‖μ‖₊ ≤ ‖T‖₊ := ENNReal.coe_le_coe.1 h1
    exact_mod_cast h2
  have hμge : ‖T‖ ≤ ‖μ‖ := by
    have h1 : ((‖T‖₊ : ℝ≥0) : ℝ≥0∞) ≤ ((‖μ‖₊ : ℝ≥0) : ℝ≥0∞) := by
      rw [← hrad]
      refine iSup₂_le (fun k hk => ENNReal.coe_le_coe.2 ?_)
      have := isMaxOn_iff.mp hμmax k hk
      exact_mod_cast this
    have h2 : ‖T‖₊ ≤ ‖μ‖₊ := ENNReal.coe_le_coe.1 h1
    exact_mod_cast h2
  have hμn : ‖μ‖ = ‖T‖ := le_antisymm hμle hμge
  have hμ0 : μ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hμn
    linarith
  have hev : Module.End.HasEigenvalue (T : Module.End ℝ E) μ :=
    (hc.hasEigenvalue_iff_mem_spectrum hμ0).2 hμK
  obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
  have hTv : T v = μ • v := by simpa using hv.apply_eq_smul
  have hv0 : v ≠ 0 := hv.2
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
  · have hTu : T (‖v‖⁻¹ • v) = μ • (‖v‖⁻¹ • v) := by
      rw [map_smul, hTv, smul_comm]
    have hμpos : 0 ≤ μ := by
      have h1 := hp (‖v‖⁻¹ • v)
      rw [hTu, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
      have h2 : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
      rw [h2] at h1
      linarith
    have hμeq : μ = ‖T‖ := by
      rw [← hμn, Real.norm_of_nonneg hμpos]
    rw [hTu, hμeq]

/-- deflation: a simple top eigenvector gives a gap below `‖T‖` on its orthogonal complement -/
theorem gap_of_simple (T : E →L[ℝ] E) (hc : IsCompactOperator T)
    (hs : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (hp : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ)
    (ψ : E) (hψ : ‖ψ‖ = 1) (hTψ : T ψ = ‖T‖ • ψ) (hlam : 0 < ‖T‖)
    (hsimple : ∀ v : E, ⟪ψ, v⟫_ℝ = 0 → T v = ‖T‖ • v → v = 0) :
    ∃ lam1 : ℝ, 0 ≤ lam1 ∧ lam1 < ‖T‖ ∧
      ∀ f : E, ⟪ψ, f⟫_ℝ = 0 → ⟪T f, f⟫_ℝ ≤ lam1 * ‖f‖ ^ 2 := by
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = ‖T‖ := ⟨_, rfl⟩
  rw [← hlamdef] at hTψ hlam hsimple ⊢
  have hψψ : ⟪ψ, ψ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hψ]; norm_num
  let P : E →L[ℝ] E := (ContinuousLinearMap.toSpanSingleton ℝ ψ).comp (innerSL ℝ ψ)
  let T' : E →L[ℝ] E := T - lam • P
  have hT'x : ∀ x, T' x = T x - (lam * ⟪ψ, x⟫_ℝ) • ψ := by
    intro x
    show T x - (lam • P) x = _
    rw [ContinuousLinearMap.smul_apply]
    show T x - lam • ((ContinuousLinearMap.toSpanSingleton ℝ ψ) (innerSL ℝ ψ x)) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, smul_smul]
  have hT'c : IsCompactOperator T' := by
    have h1 : T ∈ compactOperator (RingHom.id ℝ) E E := hc
    have h2 : P ∈ compactOperator (RingHom.id ℝ) E E := rankOne_compact ψ ψ
    have h3 : T - lam • P ∈ compactOperator (RingHom.id ℝ) E E :=
      Submodule.sub_mem _ h1 (Submodule.smul_mem _ lam h2)
    exact h3
  have hsym' : ∀ x y, ⟪T' x, y⟫_ℝ = ⟪x, T' y⟫_ℝ := by
    intro x y
    rw [hT'x, hT'x, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hs x y, real_inner_comm ψ x]
    ring
  have hdec0 : ∀ g : E, ⟪ψ, g⟫_ℝ = 0 → ∀ a : ℝ,
      ⟪T (g + a • ψ), g + a • ψ⟫_ℝ = ⟪T g, g⟫_ℝ + lam * a ^ 2 := by
    intro g hg a
    have hgψ' : ⟪g, ψ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hg
    have hTg : ⟪T g, ψ⟫_ℝ = 0 := by
      rw [hs g ψ, hTψ, real_inner_smul_right, hgψ', mul_zero]
    first
      | (simp only [map_add, map_smul, hTψ, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, hTg, hg, hψψ]
         ring)
      | simp only [map_add, map_smul, hTψ, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, hTg, hg, hψψ]
  have hdec : ∀ x : E, ⟪T x, x⟫_ℝ
      = ⟪T (x - ⟪ψ, x⟫_ℝ • ψ), x - ⟪ψ, x⟫_ℝ • ψ⟫_ℝ + lam * ⟪ψ, x⟫_ℝ ^ 2 := by
    intro x
    have hg : ⟪ψ, x - ⟪ψ, x⟫_ℝ • ψ⟫_ℝ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, hψψ]; ring
    have := hdec0 (x - ⟪ψ, x⟫_ℝ • ψ) hg ⟪ψ, x⟫_ℝ
    rw [sub_add_cancel] at this
    exact this
  have hpos' : ∀ x, 0 ≤ ⟪T' x, x⟫_ℝ := by
    intro x
    have h := hdec x
    have hg := hp (x - ⟪ψ, x⟫_ℝ • ψ)
    rw [hT'x, inner_sub_left, real_inner_smul_left]
    nlinarith [h, hg]
  have hperp : ∀ f : E, ⟪ψ, f⟫_ℝ = 0 → T' f = T f := by
    intro f hf
    rw [hT'x, hf, mul_zero, zero_smul, sub_zero]
  have hlt : ‖T'‖ < lam := by
    by_cases hm0 : ‖T'‖ = 0
    · rw [hm0]; exact hlam
    · have hmpos : 0 < ‖T'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hm0)
      obtain ⟨v, hv1, hTv⟩ := top_eigen T' hT'c hsym' hpos' hmpos
      have hle : ‖T'‖ ≤ lam := by
        have h1 : ⟪T' v, v⟫_ℝ = ‖T'‖ := by
          rw [hTv, real_inner_smul_left, real_inner_self_eq_norm_sq, hv1]; norm_num
        have h2 : ⟪T' v, v⟫_ℝ ≤ ⟪T v, v⟫_ℝ := by
          rw [hT'x, inner_sub_left, real_inner_smul_left]
          have : 0 ≤ lam * ⟪ψ, v⟫_ℝ * ⟪ψ, v⟫_ℝ := by
            have := sq_nonneg ⟪ψ, v⟫_ℝ
            nlinarith [hlam]
          linarith
        have h3 : ⟪T v, v⟫_ℝ ≤ lam := by
          have a1 : ⟪T v, v⟫_ℝ ≤ ‖T v‖ * ‖v‖ := real_inner_le_norm _ _
          have a2 : ‖T v‖ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
          rw [hv1] at a1 a2
          rw [← hlamdef] at a2
          linarith
        linarith
      refine lt_of_le_of_ne hle (fun heq => ?_)
      have e1 : ⟪ψ, T' v⟫_ℝ = 0 := by
        rw [hT'x, inner_sub_right, real_inner_smul_right, ← hs ψ v, hTψ, real_inner_smul_left,
          hψψ]
        ring
      have e2 : ⟪ψ, T' v⟫_ℝ = lam * ⟪ψ, v⟫_ℝ := by
        rw [hTv, heq, real_inner_smul_right]
      have hsv : ⟪ψ, v⟫_ℝ = 0 := by
        have h0 : lam * ⟪ψ, v⟫_ℝ = 0 := e2.symm.trans e1
        exact (mul_eq_zero.1 h0).resolve_left hlam.ne'
      have hTvl : T v = lam • v := by
        rw [← hperp v hsv, hTv, heq]
      have hv0 := hsimple v hsv hTvl
      rw [hv0, norm_zero] at hv1
      exact zero_ne_one hv1
  refine ⟨‖T'‖, norm_nonneg _, hlt, fun f hf => ?_⟩
  rw [← hperp f hf]
  have a1 : ⟪T' f, f⟫_ℝ ≤ ‖T' f‖ * ‖f‖ := real_inner_le_norm _ _
  have a2 : ‖T' f‖ ≤ ‖T'‖ * ‖f‖ := T'.le_opNorm f
  have a3 : ‖T' f‖ * ‖f‖ ≤ ‖T'‖ * ‖f‖ * ‖f‖ :=
    mul_le_mul_of_nonneg_right a2 (norm_nonneg _)
  nlinarith [a1, a3]

end Generic

/-! ## 2. The kernel `kP` of the physical transfer operator -/

section Kernel

variable {L : ℕ} [NeZero L]

theorem kSlice_lower (β : ℝ) : ∃ c0 : ℝ, 0 < c0 ∧ ∀ u v : SliceConfig L, c0 ≤ kSlice L β u v := by
  obtain ⟨p, -, hp⟩ := (isCompact_univ :
    IsCompact (Set.univ : Set (SliceConfig L × SliceConfig L))).exists_isMinOn
    Set.univ_nonempty (continuous_kSlice (L := L) β).continuousOn
  refine ⟨kSlice L β p.1 p.2, ?_, fun u v => ?_⟩
  · rw [kSlice_exp]; exact Real.exp_pos _
  · exact isMinOn_iff.mp hp (u, v) (Set.mem_univ _)

theorem continuous_kS_gauge (β : ℝ) (x y : SliceConfig L) :
    Continuous fun g : SliceGauge L => kSlice L β x (gact g y) := by
  have h1 : Continuous fun g : SliceGauge L => gact g y :=
    Continuous.comp (g := fun q : SliceGauge L × SliceConfig L => gact q.1 q.2)
      (f := fun g : SliceGauge L => (g, y)) (continuous_gact (L := L))
      (continuous_id.prodMk continuous_const)
  exact Continuous.comp (g := fun q : SliceConfig L × SliceConfig L => kSlice L β q.1 q.2)
    (f := fun g : SliceGauge L => (x, gact g y)) (continuous_kSlice (L := L) β)
    (continuous_const.prodMk h1)

theorem kP_lower (β : ℝ) : ∃ c0 : ℝ, 0 < c0 ∧ ∀ x y : SliceConfig L, c0 ≤ kP L β x y := by
  obtain ⟨c0, hc0, h⟩ := kSlice_lower (L := L) β
  obtain ⟨C, hC0, hC⟩ := kSlice_bdd (L := L) β
  refine ⟨c0, hc0, fun x y => ?_⟩
  have hint : Integrable (fun g : SliceGauge L => kSlice L β x (gact g y)) (μGauge L) :=
    integrable_of_bdd (continuous_kS_gauge β x y).measurable (fun g => hC x (gact g y))
  have hm := integral_mono (integrable_const c0) hint (fun g => h x (gact g y))
  have h2 : (μGauge L).real Set.univ = 1 := by simp
  rw [integral_const, h2, one_smul] at hm
  unfold kP
  exact hm

theorem kP_cont_left (β : ℝ) (y : SliceConfig L) :
    Continuous fun x : SliceConfig L => kP L β x y := by
  obtain ⟨C, hC0, hC⟩ := kSlice_bdd (L := L) β
  unfold kP
  refine continuous_of_dominated (F := fun x g => kSlice L β x (gact g y))
    (bound := fun _ => C)
    (fun x => (continuous_kS_gauge β x y).aestronglyMeasurable)
    (fun x => ae_of_all _ fun g => ?_) (integrable_const C) (ae_of_all _ fun g => ?_)
  · simpa [Real.norm_eq_abs] using hC x (gact g y)
  · exact Continuous.comp (g := fun q : SliceConfig L × SliceConfig L => kSlice L β q.1 q.2)
      (f := fun x : SliceConfig L => (x, gact g y)) (continuous_kSlice (L := L) β)
      (continuous_id.prodMk continuous_const)

theorem Tphys_apply_ae (β : ℝ) (f : Lp ℝ 2 (μSlice L)) :
    (Tphys L β f : SliceConfig L → ℝ) =ᵐ[μSlice L]
      fun x => ∫ y, kP L β x y * f y ∂(μSlice L) := by
  obtain ⟨C, hC0, hC⟩ := kP_bdd (L := L) β
  exact kernelOp_ae (kP_meas β) hC0 hC (kP_symm β) (Tphys_isKernelOp β) f

theorem measurable_row (β : ℝ) (x : SliceConfig L) : Measurable fun y => kP L β x y :=
  Measurable.comp (g := Function.uncurry (kP L β)) (f := fun y : SliceConfig L => (x, y))
    (kP_meas β) (measurable_const.prodMk measurable_id)

theorem integrable_row (β : ℝ) (f : Lp ℝ 2 (μSlice L)) (x : SliceConfig L) :
    Integrable (fun y => kP L β x y * f y) (μSlice L) := by
  obtain ⟨C, hC0, hC⟩ := kP_bdd (L := L) β
  refine Integrable.mono' ((lp_integrable (μSlice L) f).norm.const_mul C) ?_
    (ae_of_all _ fun y => ?_)
  · exact (measurable_row β x).aestronglyMeasurable.mul
      (lp_integrable (μSlice L) f).aestronglyMeasurable
  · calc ‖kP L β x y * f y‖ = |kP L β x y| * ‖f y‖ := by rw [norm_mul, Real.norm_eq_abs]
      _ ≤ C * ‖f y‖ := mul_le_mul_of_nonneg_right (hC x y) (norm_nonneg _)

theorem integrable_mul_Lp (f g : Lp ℝ 2 (μSlice L)) :
    Integrable (fun x => f x * g x) (μSlice L) := by
  have h := L2.integrable_inner (𝕜 := ℝ) f g
  refine h.congr (ae_of_all _ fun x => ?_)
  first
    | (simp [mul_comm]; done)
    | (simp; ring)

/-- (C2a) `Tphys` is compact: Hilbert–Schmidt via `trace_sum` -/
theorem compact_Tphys (β : ℝ) : IsCompactOperator (Tphys L β) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 (μSlice L))
  refine compact_of_hs b (Tphys L β) ?_
  have := (trace_sum β 0 b).1
  simpa using this

/-- `‖Tphys L β‖ > 0` -/
theorem lam_pos (β : ℝ) : 0 < ‖Tphys L β‖ := by
  obtain ⟨c0, hc0, hlow⟩ := kP_lower (L := L) β
  obtain ⟨C, hC0, hC⟩ := kP_bdd (L := L) β
  have he : MemLp (fun _ : SliceConfig L => (1 : ℝ)) 2 (μSlice L) := memLp_const 1
  obtain ⟨e, hee⟩ : ∃ e : Lp ℝ 2 (μSlice L),
      (e : SliceConfig L → ℝ) =ᵐ[μSlice L] fun _ => (1 : ℝ) :=
    ⟨he.toLp _, he.coeFn_toLp⟩
  have hen : ‖e‖ = 1 := by
    have h1 : ‖e‖ ^ 2 = 1 := by
      rw [norm_sq_Lp]
      have : ∫ x, (e x) ^ 2 ∂(μSlice L) = ∫ _x, (1 : ℝ) ∂(μSlice L) :=
        integral_congr_ae (by filter_upwards [hee] with x hx; rw [hx]; norm_num)
      rw [this]; simp
    have h0 := norm_nonneg e
    nlinarith
  have hint : Integrable (fun z : SliceConfig L × SliceConfig L => kP L β z.1 z.2)
      ((μSlice L).prod (μSlice L)) :=
    integrable_of_bdd (kP_meas β) (fun z => hC z.1 z.2)
  have hinner : c0 ≤ ⟪Tphys L β e, e⟫_ℝ := by
    rw [Tphys_isKernelOp β e e]
    have heq : ∫ z : SliceConfig L × SliceConfig L, e z.1 * kP L β z.1 z.2 * e z.2
          ∂((μSlice L).prod (μSlice L))
        = ∫ z : SliceConfig L × SliceConfig L, kP L β z.1 z.2 ∂((μSlice L).prod (μSlice L)) := by
      refine integral_congr_ae ?_
      have h2 : (fun z : SliceConfig L × SliceConfig L => (e : SliceConfig L → ℝ) z.2)
          =ᵐ[(μSlice L).prod (μSlice L)] fun _ => (1 : ℝ) :=
        Measure.quasiMeasurePreserving_snd.ae_eq_comp hee
      filter_upwards [ae_fst' (μSlice L) hee, h2] with z h1 h2
      have h1' : (e : SliceConfig L → ℝ) z.1 = 1 := h1
      have h2' : (e : SliceConfig L → ℝ) z.2 = 1 := h2
      rw [h1', h2']; ring
    rw [heq]
    have h3 := integral_mono (integrable_const c0) hint (fun z => hlow z.1 z.2)
    have h4 : ∫ _z : SliceConfig L × SliceConfig L, c0 ∂((μSlice L).prod (μSlice L)) = c0 := by
      simp
    linarith
  by_contra hneg
  have h0 : ‖Tphys L β‖ = 0 := le_antisymm (not_lt.1 hneg) (norm_nonneg _)
  have a1 : ⟪Tphys L β e, e⟫_ℝ ≤ ‖Tphys L β e‖ * ‖e‖ := real_inner_le_norm _ _
  have a2 : ‖Tphys L β e‖ ≤ ‖Tphys L β‖ * ‖e‖ := (Tphys L β).le_opNorm e
  rw [h0, hen] at a2
  rw [hen] at a1
  linarith

/-- `|u|` is again a top eigenvector -/
theorem abs_eigen (β : ℝ) (hβ : 0 ≤ β) (u : Lp ℝ 2 (μSlice L))
    (hu : Tphys L β u = ‖Tphys L β‖ • u) :
    ∃ w : Lp ℝ 2 (μSlice L), (w : SliceConfig L → ℝ) =ᵐ[μSlice L] (fun x => |u x|) ∧
      Tphys L β w = ‖Tphys L β‖ • w := by
  obtain ⟨C, hC0, hC⟩ := kP_bdd (L := L) β
  obtain ⟨c0, hc0, hlow⟩ := kP_lower (L := L) β
  have hmem : MemLp (fun x => |u x|) 2 (μSlice L) := (Lp.memLp u).abs
  obtain ⟨w, hwae⟩ : ∃ w : Lp ℝ 2 (μSlice L),
      (w : SliceConfig L → ℝ) =ᵐ[μSlice L] fun x => |u x| :=
    ⟨hmem.toLp _, hmem.coeFn_toLp⟩
  refine ⟨w, hwae, ?_⟩
  have hlam0 : 0 ≤ ‖Tphys L β‖ := norm_nonneg _
  have hwn : ‖w‖ = ‖u‖ := by
    have h1 : ‖w‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_Lp w, norm_sq_Lp u]
      refine integral_congr_ae ?_
      filter_upwards [hwae] with x hx
      rw [hx, sq_abs]
    first
      | exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
      | nlinarith [norm_nonneg w, norm_nonneg u, h1]
  have hTu : ⟪Tphys L β u, u⟫_ℝ = ‖Tphys L β‖ * ‖u‖ ^ 2 := by
    rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hmono : ⟪Tphys L β u, u⟫_ℝ ≤ ⟪Tphys L β w, w⟫_ℝ := by
    rw [Tphys_isKernelOp β u u, Tphys_isKernelOp β w w]
    refine integral_mono_ae (kern_integrable (μSlice L) (kP_meas β) hC u u)
      (kern_integrable (μSlice L) (kP_meas β) hC w w) ?_
    have h1 := ae_fst' (μSlice L) hwae
    have h2 : (fun z : SliceConfig L × SliceConfig L => (w : SliceConfig L → ℝ) z.2)
        =ᵐ[(μSlice L).prod (μSlice L)] fun z => |u z.2| :=
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hwae
    filter_upwards [h1, h2] with z hz1 hz2
    have hz1' : (w : SliceConfig L → ℝ) z.1 = |u z.1| := hz1
    have hz2' : (w : SliceConfig L → ℝ) z.2 = |u z.2| := hz2
    have hk : 0 ≤ kP L β z.1 z.2 := le_trans hc0.le (hlow _ _)
    have hab : u z.1 * u z.2 ≤ |u z.1| * |u z.2| := by
      rw [← abs_mul]; exact le_abs_self _
    show u z.1 * kP L β z.1 z.2 * u z.2 ≤ w z.1 * kP L β z.1 z.2 * w z.2
    rw [hz1', hz2']
    nlinarith [mul_le_mul_of_nonneg_left hab hk]
  have hge : ‖Tphys L β‖ * ‖w‖ ^ 2 ≤ ⟪Tphys L β w, w⟫_ℝ := by
    rw [hwn]; linarith [hTu, hmono]
  have hTw_le : ‖Tphys L β w‖ ≤ ‖Tphys L β‖ * ‖w‖ := (Tphys L β).le_opNorm w
  have hsq : ‖Tphys L β w - ‖Tphys L β‖ • w‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hlam0, mul_pow]
    have h1 : ‖Tphys L β w‖ ^ 2 ≤ (‖Tphys L β‖ * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hTw_le 2
    have h2 := mul_le_mul_of_nonneg_left hge hlam0
    nlinarith [h1, h2]
  have hz : ‖Tphys L β w - ‖Tphys L β‖ • w‖ = 0 := by
    have h := le_antisymm hsq (sq_nonneg _)
    exact (pow_eq_zero_iff two_ne_zero).1 h
  exact sub_eq_zero.1 (norm_eq_zero.1 hz)

/-- a top eigenvector has constant sign, because `kP > 0` -/
theorem sign_of_eigen (β : ℝ) (hβ : 0 ≤ β) (u : Lp ℝ 2 (μSlice L))
    (hu : Tphys L β u = ‖Tphys L β‖ • u) (hlam : 0 < ‖Tphys L β‖) :
    (∀ᵐ y ∂(μSlice L), 0 ≤ u y) ∨ (∀ᵐ y ∂(μSlice L), u y ≤ 0) := by
  obtain ⟨w, hwae, hTw⟩ := abs_eigen β hβ u hu
  obtain ⟨c0, hc0, hlow⟩ := kP_lower (L := L) β
  generalize ‖Tphys L β‖ = lam at hu hTw hlam
  have hua : ∀ᵐ x ∂(μSlice L), lam * u x = ∫ y, kP L β x y * u y ∂(μSlice L) := by
    filter_upwards [Tphys_apply_ae β u, Lp.coeFn_smul lam u] with x h1 h2
    rw [hu, h2] at h1
    simpa using h1
  have hwa : ∀ᵐ x ∂(μSlice L), lam * w x = ∫ y, kP L β x y * w y ∂(μSlice L) := by
    filter_upwards [Tphys_apply_ae β w, Lp.coeFn_smul lam w] with x h1 h2
    rw [hTw, h2] at h1
    simpa using h1
  have hwint : ∀ x, ∫ y, kP L β x y * w y ∂(μSlice L)
      = ∫ y, kP L β x y * |u y| ∂(μSlice L) := by
    intro x
    refine integral_congr_ae ?_
    filter_upwards [hwae] with y hy
    rw [hy]
  obtain ⟨x, hx1, hx2, hx3⟩ := (hua.and (hwa.and hwae)).exists
  have hkpos : ∀ y, 0 < kP L β x y := fun y => lt_of_lt_of_le hc0 (hlow x y)
  have hfi : Integrable (fun y => kP L β x y * u y) (μSlice L) := integrable_row β u x
  have hR : ∫ y, |kP L β x y * u y| ∂(μSlice L) = lam * |u x| := by
    have e1 : (fun y => |kP L β x y * u y|) = fun y => kP L β x y * |u y| := by
      funext y; rw [abs_mul, abs_of_pos (hkpos y)]
    have hx3' : (w : SliceConfig L → ℝ) x = |u x| := hx3
    rw [e1, ← hwint x, ← hx2, hx3']
  have hL : |∫ y, kP L β x y * u y ∂(μSlice L)| = lam * |u x| := by
    rw [← hx1, abs_mul, abs_of_pos hlam]
  have key1 : ∀ y, 0 ≤ kP L β x y * u y → 0 ≤ u y := fun y h => by
    by_contra hn
    push_neg at hn
    nlinarith [mul_pos (hkpos y) (neg_pos.2 hn)]
  have key2 : ∀ y, kP L β x y * u y ≤ 0 → u y ≤ 0 := fun y h => by
    by_contra hn
    push_neg at hn
    nlinarith [mul_pos (hkpos y) hn]
  rcases le_total 0 (∫ y, kP L β x y * u y ∂(μSlice L)) with hpos | hneg
  · left
    have h1 : ∫ y, |kP L β x y * u y| ∂(μSlice L) = ∫ y, kP L β x y * u y ∂(μSlice L) := by
      rw [hR, ← hL, abs_of_nonneg hpos]
    have h2 : ∫ y, (|kP L β x y * u y| - kP L β x y * u y) ∂(μSlice L) = 0 := by
      rw [integral_sub hfi.abs hfi, h1, sub_self]
    have hdi : Integrable (fun y => |kP L β x y * u y| - kP L β x y * u y) (μSlice L) :=
      hfi.abs.sub hfi
    have h3 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun y => by
        try simp only [Pi.zero_apply]
        linarith [le_abs_self (kP L β x y * u y)]) hdi).1 h2
    filter_upwards [h3] with y hy
    have hy' : |kP L β x y * u y| - kP L β x y * u y = 0 := hy
    have := abs_nonneg (kP L β x y * u y)
    exact key1 y (by linarith)
  · right
    have h1 : ∫ y, |kP L β x y * u y| ∂(μSlice L)
        = -∫ y, kP L β x y * u y ∂(μSlice L) := by
      rw [hR, ← hL, abs_of_nonpos hneg]
    have h2 : ∫ y, (|kP L β x y * u y| + kP L β x y * u y) ∂(μSlice L) = 0 := by
      rw [integral_add hfi.abs hfi, h1, neg_add_cancel]
    have hdi : Integrable (fun y => |kP L β x y * u y| + kP L β x y * u y) (μSlice L) :=
      hfi.abs.add hfi
    have h3 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun y => by
        try simp only [Pi.zero_apply]
        linarith [neg_abs_le (kP L β x y * u y)]) hdi).1 h2
    filter_upwards [h3] with y hy
    have hy' : |kP L β x y * u y| + kP L β x y * u y = 0 := hy
    have := abs_nonneg (kP L β x y * u y)
    exact key2 y (by linarith)

/-- a top eigenvector that is a.e. nonnegative -/
theorem exists_pos_eigen (β : ℝ) (hβ : 0 ≤ β) :
    ∃ v : Lp ℝ 2 (μSlice L), ‖v‖ = 1 ∧ Tphys L β v = ‖Tphys L β‖ • v ∧
      ∀ᵐ y ∂(μSlice L), 0 ≤ v y := by
  have hlam := lam_pos (L := L) β
  have hP := Tphys_posSymm (L := L) β hβ
  obtain ⟨v, hv1, hv⟩ :=
    top_eigen (Tphys L β) (compact_Tphys β) hP.symm hP.nonneg hlam
  rcases sign_of_eigen β hβ v hv hlam with h | h
  · exact ⟨v, hv1, hv, h⟩
  · refine ⟨-v, by rw [norm_neg, hv1], by rw [map_neg, hv, smul_neg], ?_⟩
    filter_upwards [h, Lp.coeFn_neg v] with y hy hy2
    rw [hy2]
    simpa using hy

/-- **C2.** Perron data for `Tphys L β`, every `β ≥ 0`. -/
theorem perron_exists (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    ∃ (ψ : SliceConfig L → ℝ) (cmin cmax lam1 : ℝ),
      Continuous ψ ∧ 0 < cmin ∧ (∀ x, cmin ≤ ψ x ∧ ψ x ≤ cmax) ∧
      ∫ x, ψ x ^ 2 ∂(μSlice L) = 1 ∧
      0 < ‖Tphys L β‖ ∧ 0 ≤ lam1 ∧ lam1 < ‖Tphys L β‖ ∧
      (∀ x, ∫ y, kP L β x y * ψ y ∂(μSlice L) = ‖Tphys L β‖ * ψ x) ∧
      (∀ f : Lp ℝ 2 (μSlice L), ∫ x, ψ x * f x ∂(μSlice L) = 0 →
        ⟪Tphys L β f, f⟫_ℝ ≤ lam1 * ‖f‖ ^ 2) := by
  obtain ⟨v, hv1, hTv, hvpos⟩ := exists_pos_eigen (L := L) β hβ
  have hlam := lam_pos (L := L) β
  obtain ⟨c0, hc0, hlow⟩ := kP_lower (L := L) β
  obtain ⟨C, hC0, hC⟩ := kP_bdd (L := L) β
  have hP := Tphys_posSymm (L := L) β hβ
  have hcT := compact_Tphys (L := L) β
  set lam := ‖Tphys L β‖ with hlam_def
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : SliceConfig L → ℝ,
      ∀ x, ψ x = lam⁻¹ * ∫ y, kP L β x y * v y ∂(μSlice L) := ⟨_, fun _ => rfl⟩
  have hψv : ∀ᵐ x ∂(μSlice L), ψ x = v x := by
    filter_upwards [Tphys_apply_ae β v, Lp.coeFn_smul lam v] with x h1 h2
    rw [hTv, h2] at h1
    have h1' : lam * v x = ∫ y, kP L β x y * v y ∂(μSlice L) := by simpa using h1
    rw [hψdef x, ← h1', inv_mul_cancel_left₀ hlam.ne']
  have hvint : Integrable (v : SliceConfig L → ℝ) (μSlice L) := lp_integrable (μSlice L) v
  have hm_nonneg : 0 ≤ ∫ y, v y ∂(μSlice L) := integral_nonneg_of_ae hvpos
  have hm_pos : 0 < ∫ y, v y ∂(μSlice L) := by
    rcases hm_nonneg.lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 := (integral_eq_zero_iff_of_nonneg_ae hvpos hvint).1 h.symm
      have hv0 : v = 0 := Lp.eq_zero_iff_ae_eq_zero.2 h0
      rw [hv0, norm_zero] at hv1
      exact zero_ne_one hv1
  set m := ∫ y, v y ∂(μSlice L) with hm
  have hlow' : ∀ x, lam⁻¹ * (c0 * m) ≤ ψ x := by
    intro x
    have h1 : c0 * m ≤ ∫ y, kP L β x y * v y ∂(μSlice L) := by
      have h2 : ∫ y, c0 * v y ∂(μSlice L) ≤ ∫ y, kP L β x y * v y ∂(μSlice L) :=
        integral_mono_ae (hvint.const_mul c0) (integrable_row β v x)
          (by
            filter_upwards [hvpos] with y hy
            exact mul_le_mul_of_nonneg_right (hlow x y) hy)
      rw [integral_const_mul] at h2
      exact h2
    rw [hψdef x]
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hlam.le)
  have hup' : ∀ x, ψ x ≤ lam⁻¹ * (C * m) := by
    intro x
    have h1 : ∫ y, kP L β x y * v y ∂(μSlice L) ≤ C * m := by
      have h2 : ∫ y, kP L β x y * v y ∂(μSlice L) ≤ ∫ y, C * v y ∂(μSlice L) :=
        integral_mono_ae (integrable_row β v x) (hvint.const_mul C)
          (by
            filter_upwards [hvpos] with y hy
            exact mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (hC x y)) hy)
      rw [integral_const_mul] at h2
      exact h2
    rw [hψdef x]
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hlam.le)
  have hψc : Continuous ψ := by
    have hfun : ψ = fun x => lam⁻¹ * ∫ y, kP L β x y * v y ∂(μSlice L) := funext hψdef
    rw [hfun]
    refine continuous_const.mul ?_
    refine continuous_of_dominated (F := fun x y => kP L β x y * v y)
      (bound := fun y => C * ‖v y‖) (fun x => ?_) (fun x => ae_of_all _ fun y => ?_)
      ((lp_integrable (μSlice L) v).norm.const_mul C) (ae_of_all _ fun y => ?_)
    · exact (measurable_row β x).aestronglyMeasurable.mul
        (lp_integrable (μSlice L) v).aestronglyMeasurable
    · calc ‖kP L β x y * v y‖ = |kP L β x y| * ‖v y‖ := by rw [norm_mul, Real.norm_eq_abs]
        _ ≤ C * ‖v y‖ := mul_le_mul_of_nonneg_right (hC x y) (norm_nonneg _)
    · exact (kP_cont_left β y).mul continuous_const
  have hnorm1 : ∫ x, ψ x ^ 2 ∂(μSlice L) = 1 := by
    have h1 : ∫ x, ψ x ^ 2 ∂(μSlice L) = ∫ x, (v x) ^ 2 ∂(μSlice L) :=
      integral_congr_ae (by filter_upwards [hψv] with x hx; rw [hx])
    rw [h1, ← norm_sq_Lp, hv1]; norm_num
  have heig : ∀ x, ∫ y, kP L β x y * ψ y ∂(μSlice L) = lam * ψ x := by
    intro x
    have h1 : ∫ y, kP L β x y * ψ y ∂(μSlice L) = ∫ y, kP L β x y * v y ∂(μSlice L) :=
      integral_congr_ae (by filter_upwards [hψv] with y hy; rw [hy])
    rw [h1, hψdef x, mul_inv_cancel_left₀ hlam.ne']
  have hcmin : 0 < lam⁻¹ * (c0 * m) := mul_pos (inv_pos.2 hlam) (mul_pos hc0 hm_pos)
  have hpos_ae : ∀ᵐ y ∂(μSlice L), 0 < v y := by
    filter_upwards [hψv] with y hy
    rw [← hy]
    exact lt_of_lt_of_le hcmin (hlow' y)
  have hz : ∀ a : Lp ℝ 2 (μSlice L), (∀ᵐ y ∂(μSlice L), 0 ≤ a y) →
      ∫ y, v y * a y ∂(μSlice L) = 0 → a = 0 := by
    intro a ha h0
    have hnn : 0 ≤ᵐ[μSlice L] fun y => v y * a y := by
      filter_upwards [hpos_ae, ha] with y h1 h2
      exact mul_nonneg h1.le h2
    have h1 := (integral_eq_zero_iff_of_nonneg_ae hnn (integrable_mul_Lp v a)).1 h0
    refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    filter_upwards [h1, hpos_ae] with y hy hpos
    have hy' : v y * a y = 0 := hy
    rcases mul_eq_zero.1 hy' with h | h
    · exact absurd h hpos.ne'
    · exact h
  have hsimple : ∀ u : Lp ℝ 2 (μSlice L), ⟪v, u⟫_ℝ = 0 → Tphys L β u = lam • u → u = 0 := by
    intro u hvu hTu
    have hvu' : ∫ y, v y * u y ∂(μSlice L) = 0 := by
      rw [← inner_Lp_eq v u]; exact hvu
    rcases sign_of_eigen β hβ u hTu hlam with h | h
    · exact hz u h hvu'
    · have hneg : -u = 0 := by
        refine hz (-u) ?_ ?_
        · filter_upwards [h, Lp.coeFn_neg u] with y hy hy2
          rw [hy2]
          simpa using hy
        · have hh : ∫ y, v y * (-u) y ∂(μSlice L) = -∫ y, v y * u y ∂(μSlice L) := by
            rw [← integral_neg]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_neg u] with y hy
            rw [hy]
            simp
          rw [hh, hvu', neg_zero]
      exact neg_eq_zero.1 hneg
  obtain ⟨lam1, h0, hlt, hgap⟩ :=
    gap_of_simple (Tphys L β) hcT hP.symm hP.nonneg v hv1 hTv hlam hsimple
  refine ⟨ψ, lam⁻¹ * (c0 * m), lam⁻¹ * (C * m), lam1, hψc, hcmin,
    fun x => ⟨hlow' x, hup' x⟩, hnorm1, hlam, h0, hlt, heig, ?_⟩
  intro f hf
  apply hgap f
  rw [inner_Lp_eq v f]
  have hh : ∫ x, v x * f x ∂(μSlice L) = ∫ x, ψ x * f x ∂(μSlice L) :=
    integral_congr_ae (by filter_upwards [hψv] with x hx; rw [hx])
  rw [hh]
  exact hf

end Kernel

end Perron
end YMN

#print axioms YMN.Perron.compact_of_hs
#print axioms YMN.Perron.top_eigen
#print axioms YMN.Perron.gap_of_simple
#print axioms YMN.Perron.compact_Tphys
#print axioms YMN.Perron.perron_exists
