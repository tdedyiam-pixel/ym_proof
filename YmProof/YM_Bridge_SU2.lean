import Mathlib
import YmProof.YM_Bridge

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius

/-!
# The hypotheses of `YM.Bridge.integral_wilsonLaw` are satisfiable

We build `g1 : YangMills.GaugeGroup` with `n = 1`, `image` the determinant-one subgroup of the
`2 × 2` unitary group, `lieAlgebra` the traceless skew-Hermitian matrices (with the
`generates` field proved), and an isomorphism `e1 : g1.image ≃* SU2` which is continuous in both
directions and satisfies the trace identity.  `integral_wilsonLaw_SU2` is the bridge theorem for
this `g1`, with no hypothesis left on `e`.
-/

namespace YM
namespace BridgeSU2

/-! ## A. the Lie-algebra computation -/

/-- `exp(t X)` is unitary for skew-Hermitian `X`. -/
theorem exp_unitary {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ)
    (hX : Xᴴ = -X) (t : ℝ) :
    NormedSpace.exp (t • X) * star (NormedSpace.exp (t • X)) = 1 := by
  have hA : (t • X)ᴴ = -(t • X) := by
    rw [Matrix.conjTranspose_smul, star_trivial, hX, smul_neg]
  have h1 : star (NormedSpace.exp (t • X)) = NormedSpace.exp (-(t • X)) := by
    rw [← hA, Matrix.exp_conjTranspose]
    rfl
  have hc : Commute (t • X) (-(t • X)) := (Commute.refl (t • X)).neg_right
  rw [h1, ← Matrix.exp_add_of_commute _ _ hc, add_neg_cancel,
    NormedSpace.exp_zero]

/-- `det (exp (c H)) = exp (c tr H)` for Hermitian `H` (spectral theorem). -/
theorem det_exp_herm {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (c : ℂ) :
    (NormedSpace.exp (c • H)).det = Complex.exp (c * H.trace) := by
  obtain ⟨U, hU⟩ : ∃ U : Matrix n n ℂ, U = (hH.eigenvectorUnitary : Matrix n n ℂ) := ⟨_, rfl⟩
  have hUm : U ∈ Matrix.unitaryGroup n ℂ := by rw [hU]; exact hH.eigenvectorUnitary.2
  have h1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 hUm
  have h2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hUm
  obtain ⟨D, hD⟩ : ∃ D : Matrix n n ℂ,
      D = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := ⟨_, rfl⟩
  have hspec : H = U * D * star U := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    try rw [Unitary.coe_star] at h
    rw [hU, hD]
    exact h
  have hcH : c • H = U * (c • D) * star U := by
    conv_lhs => rw [hspec]
    rw [mul_smul_comm, smul_mul_assoc]
  let u : (Matrix n n ℂ)ˣ := ⟨U, star U, h1, h2⟩
  have hconj : NormedSpace.exp (U * (c • D) * star U)
      = U * NormedSpace.exp (c • D) * star U :=
    Matrix.exp_units_conj u (c • D)
  have hcD : c • D = Matrix.diagonal (fun i => c * (hH.eigenvalues i : ℂ)) := by
    rw [hD, ← Matrix.diagonal_smul]
    rfl
  have hexpD : NormedSpace.exp (c • D)
      = Matrix.diagonal (fun i => Complex.exp (c * (hH.eigenvalues i : ℂ))) := by
    rw [hcD, Matrix.exp_diagonal]
    congr 1
    funext i
    have := NormedSpace.map_exp (Pi.evalRingHom (fun _ : n => ℂ) i) (continuous_apply i)
      (fun j => c * (hH.eigenvalues j : ℂ))
    simpa [Complex.exp_eq_exp_ℂ] using this
  have hdetE : (NormedSpace.exp (c • D)).det = Complex.exp (c * H.trace) := by
    rw [hexpD, Matrix.det_diagonal, ← Complex.exp_sum, ← Finset.mul_sum,
      hH.trace_eq_sum_eigenvalues]
    try rfl
  have hUU : U.det * (star U).det = 1 := by
    rw [← Matrix.det_mul, h1, Matrix.det_one]
  rw [hcH, hconj, Matrix.det_mul, Matrix.det_mul, hdetE]
  calc U.det * Complex.exp (c * H.trace) * (star U).det
      = Complex.exp (c * H.trace) * (U.det * (star U).det) := by ring
    _ = Complex.exp (c * H.trace) := by rw [hUU, mul_one]

theorem det_exp_skew (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : Xᴴ = -X) (t : ℝ) :
    (NormedSpace.exp (t • X)).det = Complex.exp (t * X.trace) := by
  have hH : (Complex.I • X).IsHermitian := by
    show (Complex.I • X)ᴴ = Complex.I • X
    rw [Matrix.conjTranspose_smul, hX, smul_neg, Complex.star_def, Complex.conj_I, neg_smul,
      neg_neg]
  have hc : (-(Complex.I * (t : ℂ)) * Complex.I : ℂ) = (t : ℂ) := by
    linear_combination (-(t : ℂ)) * Complex.I_mul_I
  have e : (t • X : Matrix (Fin 2) (Fin 2) ℂ) = (-(Complex.I * (t : ℂ)) : ℂ) • (Complex.I • X) := by
    rw [smul_smul, hc, Complex.coe_smul]
  rw [e, det_exp_herm hH]
  congr 1
  rw [Matrix.trace_smul, smul_eq_mul]
  linear_combination (-(t : ℂ) * X.trace) * Complex.I_mul_I

/-- if `exp(tX)` is unitary for all real `t`, then `X` is skew-Hermitian. -/
theorem skew_of_exp_unitary (X : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ t : ℝ, star (NormedSpace.exp (t • X)) * NormedSpace.exp (t • X) = 1) :
    Xᴴ = -X := by
  have hE : ∀ t : ℝ, NormedSpace.exp (t • Xᴴ) * NormedSpace.exp (t • X) = 1 := by
    intro t
    have := h t
    rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
      star_trivial] at this
    exact this
  have d1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Xᴴ))
      (NormedSpace.exp ((0 : ℝ) • Xᴴ) * Xᴴ) 0 :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) Xᴴ 0
  have d2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X))
      (NormedSpace.exp ((0 : ℝ) • X) * X) 0 :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  have d3 := d1.mul d2
  have d4 : HasDerivAt
      (fun t : ℝ => NormedSpace.exp (t • Xᴴ) * NormedSpace.exp (t • X)) 0 0 := by
    have e : (fun t : ℝ => NormedSpace.exp (t • Xᴴ) * NormedSpace.exp (t • X))
        = fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) := funext hE
    rw [e]
    exact hasDerivAt_const _ _
  have h5 := d3.unique d4
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at h5
  exact eq_neg_of_add_eq_zero_left h5

/-- if `exp(tX)` has determinant one for all real `t` and `X` is skew-Hermitian, `tr X = 0`. -/
theorem trace_zero_of_det (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : Xᴴ = -X)
    (h : ∀ t : ℝ, (NormedSpace.exp (t • X)).det = 1) : X.trace = 0 := by
  have hz : ∀ t : ℝ, Complex.exp ((t : ℂ) * X.trace) = 1 := fun t => by
    rw [← det_exp_skew X hX t]; exact h t
  by_contra hne
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (hz 1)
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro rfl
    apply hne
    simpa using hm
  have hmR : ((m : ℝ)) ≠ 0 := by exact_mod_cast hm0
  have hmC : ((m : ℂ)) ≠ 0 := by exact_mod_cast hm0
  have h2 := hz (1 / (2 * (m : ℝ)))
  have e : (((1 / (2 * (m : ℝ)) : ℝ) : ℂ)) * X.trace = (Real.pi : ℂ) * Complex.I := by
    have hm' : X.trace = (m : ℂ) * (2 * Real.pi * Complex.I) := by simpa using hm
    rw [hm']
    push_cast
    field_simp
  rw [e, Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-! ## B. the gauge group -/

/-- the determinant-one subgroup of the `2 × 2` unitary group -/
def imgSub : Subgroup (YangMills.UnitaryRepresentation 1) where
  carrier := {u | (u.val : Matrix (Fin 2) (Fin 2) ℂ).det = 1}
  mul_mem' := by
    intro a b ha hb
    show ((a.val * b.val : Matrix (Fin 2) (Fin 2) ℂ)).det = 1
    rw [Matrix.det_mul, show (a.val : Matrix (Fin 2) (Fin 2) ℂ).det = 1 from ha,
      show (b.val : Matrix (Fin 2) (Fin 2) ℂ).det = 1 from hb, mul_one]
  one_mem' := by
    show (1 : Matrix (Fin 2) (Fin 2) ℂ).det = 1
    exact Matrix.det_one
  inv_mem' := by
    intro a ha
    show (star a.val : Matrix (Fin 2) (Fin 2) ℂ).det = 1
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      show (a.val : Matrix (Fin 2) (Fin 2) ℂ).det = 1 from ha]
    simp

theorem imgSub_closed :
    IsClosed ((imgSub : Subgroup (YangMills.UnitaryRepresentation 1)) :
      Set (YangMills.UnitaryRepresentation 1)) := by
  have h : Continuous fun u : YangMills.UnitaryRepresentation 1 =>
      (u.val : Matrix (Fin 2) (Fin 2) ℂ).det :=
    Continuous.matrix_det continuous_subtype_val
  exact isClosed_eq h continuous_const

/-- traceless skew-Hermitian matrices -/
def lieSub : Submodule ℝ (Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) where
  carrier := {X | Xᴴ = -X ∧ X.trace = 0}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨?_, ?_⟩
    · show (a + b)ᴴ = -(a + b)
      rw [Matrix.conjTranspose_add, ha1, hb1, neg_add]
    · show (a + b).trace = 0
      rw [Matrix.trace_add, ha2, hb2, add_zero]
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    rintro c a ⟨ha1, ha2⟩
    refine ⟨?_, ?_⟩
    · show (c • a)ᴴ = -(c • a)
      rw [Matrix.conjTranspose_smul, star_trivial, ha1, smul_neg]
    · show (c • a).trace = 0
      rw [Matrix.trace_smul, ha2, smul_zero]

theorem generates_g1 : ∀ X : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ,
    X ∈ lieSub ↔ ∀ t : ℝ, NormedSpace.exp (t • X) ∈
      Set.range (fun u : imgSub => (u.1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ)) := by
  intro X
  constructor
  · rintro ⟨hX1, hX2⟩ t
    have hmem : NormedSpace.exp (t • X) ∈ Matrix.unitaryGroup (Fin (1 + 1)) ℂ :=
      Matrix.mem_unitaryGroup_iff.2 (exp_unitary X hX1 t)
    have hdet : (NormedSpace.exp (t • X) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
      rw [det_exp_skew X hX1 t, hX2, mul_zero, Complex.exp_zero]
    exact ⟨⟨⟨NormedSpace.exp (t • X), hmem⟩, hdet⟩, rfl⟩
  · intro h
    have hu : ∀ t : ℝ, ∃ u : imgSub, (u.1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ)
        = NormedSpace.exp (t • X) := fun t => h t
    have hun : ∀ t : ℝ, star (NormedSpace.exp (t • X)) * NormedSpace.exp (t • X) = 1 := by
      intro t
      obtain ⟨u, hu'⟩ := hu t
      rw [← hu']
      exact Matrix.mem_unitaryGroup_iff'.1 u.1.2
    have hdetv : ∀ t : ℝ, (NormedSpace.exp (t • X)).det = 1 := by
      intro t
      obtain ⟨u, hu'⟩ := hu t
      rw [← hu']
      exact u.2
    have hskew := skew_of_exp_unitary X hun
    exact ⟨hskew, trace_zero_of_det X hskew hdetv⟩

/-- the gauge group `SU(2)` in the sense of `PublicTheory` -/
def g1 : YangMills.GaugeGroup where
  n := 1
  image := imgSub
  imageClosed := imgSub_closed
  lieAlgebra := lieSub
  generates := generates_g1

/-! ## C. the identification with `SU2` -/

def e1 : g1.image ≃* SU2 where
  toFun u := ⟨u.1.1, Matrix.mem_specialUnitaryGroup_iff.2 ⟨u.1.2, u.2⟩⟩
  invFun v := ⟨⟨v.1, (Matrix.mem_specialUnitaryGroup_iff.1 v.2).1⟩,
    (Matrix.mem_specialUnitaryGroup_iff.1 v.2).2⟩
  left_inv u := rfl
  right_inv v := rfl
  map_mul' a b := rfl

theorem he1 : Continuous e1 := by
  exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _

theorem hes1 : Continuous e1.symm := by
  refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
  exact continuous_subtype_val

theorem htr1 : ∀ u : g1.image,
    (u.val.val.trace).re / ((g1.n + 1 : ℕ) : ℝ) = halfReTr (e1 u) := by
  intro u
  have key : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      M.trace.re / (((1 + 1 : ℕ)) : ℝ) = (M 0 0 + M 1 1).re / 2 := fun M => by
    rw [Matrix.trace_fin_two]
    norm_num
  exact key u.val.val

/-! ## D. the bridge theorem, with no hypothesis on `e` -/

theorem integral_wilsonLaw_SU2 (l : ℕ+) [NeZero l.val] (ν : Measure g1.image)
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
    (F : (Link l.val → SU2) → ℝ) (hF : Measurable F) :
    ∫ U, F (YM.Bridge.toOurs g1 l e1 U) ∂(YangMills.wilsonLaw g1 l β ν)
      = Wil.muW β (fun V : TLink l.val l.val → SU2 =>
          F (fun x => V (YM.linkEquiv l.val x))) :=
  YM.Bridge.integral_wilsonLaw g1 l e1 htr1 he1 hes1 ν β F hF

end BridgeSU2
end YM

#print axioms YM.BridgeSU2.generates_g1
#print axioms YM.BridgeSU2.integral_wilsonLaw_SU2
