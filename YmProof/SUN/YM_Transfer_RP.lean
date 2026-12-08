import Mathlib
import YmProof.SUN.YM_Lattice_Measure
import YmProof.SUN.YM_Reflection_Positivity

open InnerProductSpace

namespace YMN
variable [Rank]
section Split
variable {L : ℕ} [NeZero L] {G : Type*} [Group G]

def plaqTerm (phi : G → ℝ) (U : Link L → G) (x : Site L) (μ ν : Fin 4) : ℝ :=
  if μ < ν then 1 - phi (plaq U x μ ν) else 0

noncomputable def spatialAction (phi : G → ℝ) (β : ℝ) (U : Link L → G) : ℝ :=
  β * ∑ x : Site L, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ = 0 then 0 else plaqTerm phi U x μ ν

noncomputable def temporalAction (phi : G → ℝ) (β : ℝ) (U : Link L → G) : ℝ :=
  β * ∑ x : Site L, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ = 0 then plaqTerm phi U x μ ν else 0

theorem wilsonAction_split (phi : G → ℝ) (β : ℝ) (U : Link L → G) :
    wilsonAction phi β U = spatialAction phi β U + temporalAction phi β U := by
  unfold wilsonAction spatialAction temporalAction plaqTerm
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ν _ => ?_)
  by_cases h : μ = 0 <;> simp [h]

end Split

section Interface
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure RPFactorization (T : H →L[ℝ] H) where
  K : H →L[ℝ] H
  factor : ∀ x y : H, ⟪T x, y⟫_ℝ = ⟪K x, K y⟫_ℝ

theorem rp_interface (P Q T : H →L[ℝ] H) (R : RPFactorization T)
    (hPQ : P + Q = 1)
    (hPs : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hQs : ∀ x y : H, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ)
    (hPQ0 : ∀ x : H, P (Q x) = 0) :
    (∀ x y : H, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) ∧
    ‖Q.comp (T.comp P)‖ ^ 2 ≤ ‖Q.comp (T.comp Q)‖ * ‖P.comp (T.comp P)‖ :=
  ⟨hTs_of_factor T R.K R.factor,
   cross_block_bound P Q T R.K hPQ hPs hQs hPQ0 R.factor⟩

end Interface
end YMN