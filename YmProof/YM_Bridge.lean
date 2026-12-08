import YmProof.YM_Wilson_Decay
import YmProof.External.OpenAIYM.PublicWilson

/-!
# Bridge: the imported `wilsonLaw` (SU(2) case) is this project's Wilson measure

`g` is any imported gauge group whose elements are identified with `SU2` by a
continuous group isomorphism `e` preserving the normalised real trace.
-/

open MeasureTheory

namespace YM
namespace Bridge

variable (g : YangMills.GaugeGroup) (l : ℕ+) [NeZero l.val]

def siteEq : YM.Site l.val ≃ YangMills.Site l :=
  Equiv.piCongrRight fun _ => (ZMod.finEquiv l.val).toEquiv

def linkEq : YM.Link l.val ≃ (YangMills.Site l × YangMills.Axis) :=
  Equiv.prodCongr (siteEq l) (Equiv.refl (Fin 4))

theorem siteEq_shift (x : YM.Site l.val) (μ : Fin 4) :
    siteEq l (YM.shift x μ) = siteEq l x + Pi.single μ 1 := by
  funext a
  show ZMod.finEquiv l.val (Function.update x μ (x μ + 1) a)
    = ZMod.finEquiv l.val (x a) + (Pi.single μ (1 : ZMod l.val) : Fin 4 → ZMod l.val) a
  by_cases h : a = μ
  · subst h
    rw [Function.update_self, Pi.single_eq_same, map_add, map_one]
  · rw [Function.update_of_ne h, Pi.single_eq_of_ne h, add_zero]

theorem sum_directions (f : Fin 4 → Fin 4 → ℝ) :
    ∑ d : YangMills.Directions, f d.val.1 d.val.2
      = ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then f μ ν else 0 := by
  have h : ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2), f p.1 p.2
      = ∑ d : YangMills.Directions, f d.val.1 d.val.2 :=
    Finset.sum_subtype _ (fun p : Fin 4 × Fin 4 => by simp) (fun p => f p.1 p.2)
  rw [← h, Finset.sum_filter, Fintype.sum_prod_type]

variable (e : g.image ≃* SU2)

/-- an imported configuration, read as one of this project's configurations -/
def toOurs (U : YangMills.Configuration g l) : YM.Link l.val → SU2 :=
  fun x => e (U (linkEq l x))

theorem plaq_toOurs (U : YangMills.Configuration g l) (x : YM.Site l.val) (μ ν : Fin 4) :
    YM.plaq (toOurs g l e U) x μ ν = e (YangMills.plaquette U (siteEq l x) μ ν) := by
  have h : ∀ (y : YM.Site l.val) (κ : Fin 4), linkEq l (y, κ) = (siteEq l y, κ) :=
    fun _ _ => rfl
  unfold YM.plaq toOurs YangMills.plaquette
  simp only [h, siteEq_shift, map_mul, map_inv, mul_assoc]

variable (htr : ∀ u : g.image, (u.val.val.trace).re / ((g.n + 1 : ℕ) : ℝ) = halfReTr (e u))

include htr in
theorem energy_eq (β : ℝ) (U : YangMills.Configuration g l) :
    -β * YangMills.wilsonEnergy U = -(YM.wilsonAction halfReTr β (toOurs g l e U)) := by
  have h : YangMills.wilsonEnergy U
      = ∑ x : YM.Site l.val, ∑ μ : Fin 4, ∑ ν : Fin 4,
          if μ < ν then 1 - halfReTr (YM.plaq (toOurs g l e U) x μ ν) else 0 := by
    unfold YangMills.wilsonEnergy
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp (siteEq l)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sum_directions (fun μ ν => 1 - halfReTr (YM.plaq (toOurs g l e U) x μ ν))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [plaq_toOurs, ← htr]
  rw [h]
  unfold YM.wilsonAction
  ring

variable (he : Continuous e) (hes : Continuous e.symm)
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

include he hes in
theorem map_haar : Measure.map e ν = haarSU2 := by
  haveI : (Measure.map e ν).IsHaarMeasure := MulEquiv.isHaarMeasure_map ν e he hes
  haveI : IsProbabilityMeasure (Measure.map e ν) :=
    ⟨by rw [Measure.map_apply he.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- time-sliced link labels to imported link labels -/
def tau : TLink l.val l.val ≃ (YangMills.Site l × YangMills.Axis) :=
  (YM.linkEquiv l.val).symm.trans (linkEq l)

def toT (U : YangMills.Configuration g l) : TLink l.val l.val → SU2 :=
  fun t => e (U (tau l t))

include he hes in
theorem measurePreserving_toT :
    MeasurePreserving (toT g l e)
      (Measure.pi fun _ : YangMills.Site l × YangMills.Axis => ν)
      (Measure.pi fun _ : TLink l.val l.val => haarSU2) := by
  have h1 : MeasurePreserving
      (fun (U : YangMills.Configuration g l) (t : TLink l.val l.val) => U (tau l t))
      (Measure.pi fun _ : YangMills.Site l × YangMills.Axis => ν)
      (Measure.pi fun _ : TLink l.val l.val => ν) :=
    MeasurePreserving.symm _ (measurePreserving_piCongrLeft
      (α := fun _ : YangMills.Site l × YangMills.Axis => g.image) (fun _ => ν) (tau l))
  have h2 : MeasurePreserving
      (fun (V : TLink l.val l.val → g.image) (t : TLink l.val l.val) => e (V t))
      (Measure.pi fun _ : TLink l.val l.val => ν)
      (Measure.pi fun _ : TLink l.val l.val => haarSU2) :=
    measurePreserving_pi _ _ fun _ => ⟨he.measurable, map_haar g e he hes ν⟩
  exact h2.comp h1

set_option maxHeartbeats 1000000 in
attribute [local irreducible] action4 haarSU2 YangMills.wilsonEnergy in
include htr he hes in
/-- **Bridge**: expectations in the imported lattice law equal this project's `muW` -/
theorem integral_wilsonLaw (β : ℝ) (F : (YM.Link l.val → SU2) → ℝ) (hF : Measurable F) :
    ∫ U, F (toOurs g l e U) ∂(YangMills.wilsonLaw g l β ν)
      = Wil.muW β (fun V : TLink l.val l.val → SU2 =>
          F (fun x => V (YM.linkEquiv l.val x))) := by
  have hback : ∀ U, (fun x => toT g l e U (YM.linkEquiv l.val x)) = toOurs g l e U := by
    intro U
    funext x
    show e (U (linkEq l ((YM.linkEquiv l.val).symm (YM.linkEquiv l.val x)))) = e (U (linkEq l x))
    rw [Equiv.symm_apply_apply]
  have hdens : ∀ U : YangMills.Configuration g l,
      Real.exp (-β * YangMills.wilsonEnergy U) = Real.exp (-(action4 β (toT g l e U))) := by
    intro U
    rw [energy_eq g l e htr β U, action4_site, hback]
  have hmp := measurePreserving_toT g l e he hes ν
  have hexp : Measurable (fun V : TLink l.val l.val → SU2 => Real.exp (-(action4 β V))) :=
    Real.measurable_exp.comp (Wil.wilsonH_meas (L := l.val) (N := l.val) β)
  have hGm : Measurable (fun V : TLink l.val l.val → SU2 =>
      F (fun x => V (YM.linkEquiv l.val x))) :=
    hF.comp (measurable_pi_iff.2 fun x => measurable_pi_apply _)
  have hchange : ∀ G : (TLink l.val l.val → SU2) → ℝ, Measurable G →
      ∫ U, G (toT g l e U) ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => ν)
        = ∫ V, G V ∂(Measure.pi fun _ : TLink l.val l.val => haarSU2) := by
    intro G hG
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hG.aestronglyMeasurable]
  have hZ : ∫ U, Real.exp (-β * YangMills.wilsonEnergy U)
        ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => ν)
      = ∫ V, Real.exp (-(action4 β V)) ∂(Measure.pi fun _ : TLink l.val l.val => haarSU2) := by
    simp only [hdens]
    exact hchange (fun V => Real.exp (-(action4 β V))) hexp
  have hZ0 : 0 ≤ ∫ V, Real.exp (-(action4 β V))
      ∂(Measure.pi fun _ : TLink l.val l.val => haarSU2) :=
    integral_nonneg fun V => (Real.exp_pos _).le
  have hdm : Measurable (fun U : YangMills.Configuration g l =>
      Real.exp (-β * YangMills.wilsonEnergy U)) := by
    simp only [hdens]
    exact hexp.comp hmp.measurable
  unfold YangMills.wilsonLaw
  dsimp only
  rw [integral_withDensity_eq_integral_toReal_smul (hdm.div_const _).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hpt : ∀ U : YangMills.Configuration g l,
      (ENNReal.ofReal (Real.exp (-β * YangMills.wilsonEnergy U)
          / ∫ V, Real.exp (-β * YangMills.wilsonEnergy V)
              ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => ν))).toReal
        • F (toOurs g l e U)
      = (fun V : TLink l.val l.val → SU2 =>
          F (fun x => V (YM.linkEquiv l.val x)) * Real.exp (-(action4 β V))
            / ∫ W, Real.exp (-(action4 β W))
                ∂(Measure.pi fun _ : TLink l.val l.val => haarSU2)) (toT g l e U) := by
    intro U
    rw [hZ, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ0), hdens, smul_eq_mul]
    dsimp only
    rw [hback]
    ring
  rw [integral_congr_ae (ae_of_all _ hpt),
    hchange (fun V : TLink l.val l.val → SU2 =>
      F (fun x => V (YM.linkEquiv l.val x)) * Real.exp (-(action4 β V))
        / ∫ W, Real.exp (-(action4 β W))
            ∂(Measure.pi fun _ : TLink l.val l.val => haarSU2))
      ((hGm.mul hexp).div_const _),
    integral_div]
  unfold Wil.muW Dob.mu Dob.Ez Dob.Zt Dob.Pm Wil.wilsonH
  rfl

end Bridge
end YM

#print axioms YM.Bridge.integral_wilsonLaw
