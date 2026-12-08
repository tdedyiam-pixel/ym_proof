import YmProof.SUN.YM_UniformGap
import Confinement.SpecialUnitary

/-!
# SU(3) at strong coupling: mass gap and area law for the same lattice model

The area law is `Confinement.area_law_SU_exp` by Bharath G. Srivats
(https://github.com/bharathsrivats/fisher-lorentz-formalization, Apache 2.0).
The mass gap is `YMN.UG.gap_uniform` of this project.
This file only identifies the two lattice measures and states both together.
-/

open MeasureTheory

namespace YMN
variable [Rank]
namespace Bridge

variable {L N : ℕ} [NeZero L] [NeZero N]

section
variable {l m : ℕ}

/-- their links are our links -/
def e : Confinement.Link 3 (l + 1) (m + 1) ≃ TLink (l + 1) (m + 1) where
  toFun
    | Sum.inl (x, t, μ) => (((t : Fin (m + 1)), (x : Fin 3 → Fin (l + 1))), μ.succ)
    | Sum.inr (x, t) => (((t : Fin (m + 1)), (x : Fin 3 → Fin (l + 1))), 0)
  invFun p := Fin.cases (motive := fun _ => Confinement.Link 3 (l + 1) (m + 1))
    (Sum.inr (p.1.2, p.1.1)) (fun i => Sum.inl (p.1.2, p.1.1, i)) p.2
  left_inv := by
    rintro (⟨x, t, μ⟩ | ⟨x, t⟩) <;> rfl
  right_inv := by
    rintro ⟨⟨t, x⟩, μ⟩
    induction μ using Fin.cases <;> rfl

def Φ (U : TLink (l + 1) (m + 1) → SUc) : Confinement.Link 3 (l + 1) (m + 1) → SUc :=
  fun k => U (e k)

theorem shift3_eq (x : Fin 3 → Fin (l + 1)) (i : Fin 3) :
    shift3 x i = x + Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp [shift3]
  · simp [shift3, h]

theorem normTr_re (g : SUc) : (Confinement.normTr (N := Rank.n) g).re = nReTr g := by
  unfold Confinement.normTr nReTr
  exact Complex.div_natCast_re _ _

theorem Qv_eq (U : TLink (l + 1) (m + 1) → SUc) (t : Fin (m + 1)) (x : Fin 3 → Fin (l + 1))
    (i : Fin 3) :
    Confinement.Qv (Φ U) (x, t, i) = tplaq U (t, x) 0 i.succ := by
  have h : shift3 x i = (show Fin 3 → Fin (l + 1) from
      (show Confinement.Space 3 (l + 1) from x) + Confinement.e i) := shift3_eq x i
  show _ = U ((t, x), 0) * U ((t + 1, x), i.succ) * (U ((t, shift3 x i), 0))⁻¹
    * (U ((t, x), i.succ))⁻¹
  rw [h]
  rfl

theorem Qh_eq (U : TLink (l + 1) (m + 1) → SUc) (t : Fin (m + 1)) (x : Fin 3 → Fin (l + 1))
    (i j : Fin 3) :
    Confinement.Qh (Φ U) (x, t, i, j) = tplaq U (t, x) i.succ j.succ := by
  have h1 : shift3 x i = (show Fin 3 → Fin (l + 1) from
      (show Confinement.Space 3 (l + 1) from x) + Confinement.e i) := shift3_eq x i
  have h2 : shift3 x j = (show Fin 3 → Fin (l + 1) from
      (show Confinement.Space 3 (l + 1) from x) + Confinement.e j) := shift3_eq x j
  show _ = U ((t, x), i.succ) * U ((t, shift3 x i), j.succ)
    * (U ((t, shift3 x j), i.succ))⁻¹ * (U ((t, x), j.succ))⁻¹
  rw [h1, h2]
  rfl

theorem sum_plaq (U : TLink (l + 1) (m + 1) → SUc) :
    (∑ x : TSite (l + 1) (m + 1), ∑ μ : Fin 4, ∑ ν : Fin 4,
        if μ < ν then nReTr (tplaq U x μ ν) else 0)
      = Confinement.actionH (Confinement.normTr (N := Rank.n)) (Φ U)
        + Confinement.actionV (Confinement.normTr (N := Rank.n)) (Φ U) := by
  have gen : ∀ f : Fin 4 → Fin 4 → ℝ,
      (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then f μ ν else 0)
        = (∑ i : Fin 3, f 0 i.succ)
          + ∑ i : Fin 3, ∑ j : Fin 3, if i < j then f i.succ j.succ else 0 := by
    intro f
    simp [Fin.sum_univ_succ, Fin.succ_pos, Fin.succ_lt_succ_iff]
  have hsplit : ∀ x : TSite (l + 1) (m + 1),
      (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then nReTr (tplaq U x μ ν) else 0)
        = (∑ i : Fin 3, nReTr (tplaq U x 0 i.succ))
          + ∑ i : Fin 3, ∑ j : Fin 3,
              if i < j then nReTr (tplaq U x i.succ j.succ) else 0 :=
    fun x => gen fun μ ν => nReTr (tplaq U x μ ν)
  simp only [hsplit, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · unfold Confinement.actionH
    rw [Finset.sum_filter]
    have R : (∑ p : Confinement.HP 3 (l + 1) (m + 1),
          if p.2.2.1 < p.2.2.2 then (Confinement.normTr (N := Rank.n) (Confinement.Qh (Φ U) p)).re else 0)
        = ∑ x : Fin 3 → Fin (l + 1), ∑ t : Fin (m + 1), ∑ i : Fin 3, ∑ j : Fin 3,
            if i < j then nReTr (tplaq U (t, x) i.succ j.succ) else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact if_congr Iff.rfl ((normTr_re _).trans (congrArg nReTr (Qh_eq U t x i j))) rfl
    rw [R, Fintype.sum_prod_type]
    exact Finset.sum_comm
  · unfold Confinement.actionV
    have R : (∑ p : Confinement.VP 3 (l + 1) (m + 1),
          (Confinement.normTr (N := Rank.n) (Confinement.Qv (Φ U) p)).re)
        = ∑ x : Fin 3 → Fin (l + 1), ∑ t : Fin (m + 1), ∑ i : Fin 3,
            nReTr (tplaq U (t, x) 0 i.succ) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
      exact (normTr_re _).trans (congrArg nReTr (Qv_eq U t x i))
    rw [R, Fintype.sum_prod_type]
    exact Finset.sum_comm

theorem weight_eq (β : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ U : TLink (l + 1) (m + 1) → SUc,
    Real.exp (Wil.wilsonH β U)
      = c * Confinement.wilsonWeight (Confinement.normTr (N := Rank.n)) β (Φ U) := by
  refine ⟨Real.exp (-(β * ∑ _x : TSite (l + 1) (m + 1), ∑ μ : Fin 4, ∑ ν : Fin 4,
    if μ < ν then (1 : ℝ) else 0)), Real.exp_pos _, fun U => ?_⟩
  unfold Confinement.wilsonWeight
  rw [← Real.exp_add, ← sum_plaq]
  congr 1
  unfold Wil.wilsonH action4
  have : (∑ x : TSite (l + 1) (m + 1), ∑ μ : Fin 4, ∑ ν : Fin 4,
        if μ < ν then 1 - nReTr (tplaq U x μ ν) else 0)
      = (∑ _x : TSite (l + 1) (m + 1), ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then (1 : ℝ) else 0)
        - ∑ x : TSite (l + 1) (m + 1), ∑ μ : Fin 4, ∑ ν : Fin 4,
            if μ < ν then nReTr (tplaq U x μ ν) else 0 := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => ?_
    split_ifs <;> ring
  rw [this]
  ring

theorem haar_eq : (haarSU3 : Measure SUc) = Confinement.haarSU Rank.n := rfl

theorem mp : MeasurePreserving (Φ (l := l) (m := m))
    (Measure.pi fun _ : TLink (l + 1) (m + 1) => haarSU3)
    (Confinement.linkMeasure (n := 3) (L := l + 1) (Lt := m + 1) (Confinement.haarSU Rank.n)) := by
  have h := measurePreserving_piCongrLeft
    (fun _ : Confinement.Link 3 (l + 1) (m + 1) => Confinement.haarSU Rank.n) e.symm
  have eq : (Φ (l := l) (m := m)) = MeasurableEquiv.piCongrLeft
      (fun _ : Confinement.Link 3 (l + 1) (m + 1) => SUc) e.symm := by
    funext U k
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => SUc) (e := e.symm) U (e k)
    rw [e.symm_apply_apply] at this
    exact this.symm
  rw [eq, haar_eq]
  exact h

theorem integral_Φ (g : (Confinement.Link 3 (l + 1) (m + 1) → SUc) → ℝ) :
    ∫ U, g (Φ U) ∂(Measure.pi fun _ : TLink (l + 1) (m + 1) => haarSU3)
      = ∫ V, g V ∂(Confinement.linkMeasure (Confinement.haarSU Rank.n)) := by
  have h := measurePreserving_piCongrLeft
    (fun _ : Confinement.Link 3 (l + 1) (m + 1) => Confinement.haarSU Rank.n) e.symm
  have eq : ∀ U : TLink (l + 1) (m + 1) → SUc, Φ U = MeasurableEquiv.piCongrLeft
      (fun _ : Confinement.Link 3 (l + 1) (m + 1) => SUc) e.symm U := by
    intro U
    funext k
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => SUc) (e := e.symm) U (e k)
    rw [e.symm_apply_apply] at this
    exact this.symm
  simp only [eq]
  exact h.integral_comp' g

/-- our expectation is the real part of theirs -/
theorem muW_eq_re (β : ℝ) (f : (Confinement.Link 3 (l + 1) (m + 1) → SUc) → ℂ)
    (hf : Measurable f) (hf1 : ∀ V, ‖f V‖ ≤ 1) :
    Wil.muW (L := l + 1) (N := m + 1) β (fun U => (f (Φ U)).re)
      = (Confinement.gibbs (Confinement.haarSU Rank.n) (Confinement.normTr (N := Rank.n)) β f).re := by
  obtain ⟨c, hc, hw⟩ := weight_eq (l := l) (m := m) β
  set w : (Confinement.Link 3 (l + 1) (m + 1) → SUc) → ℝ :=
    Confinement.wilsonWeight (Confinement.normTr (N := Rank.n)) β with hwdef
  have num : ∫ U, (f (Φ U)).re * Real.exp (Wil.wilsonH β U)
        ∂(Measure.pi fun _ : TLink (l + 1) (m + 1) => haarSU3)
      = c * ∫ V, (f V).re * w V ∂(Confinement.linkMeasure (Confinement.haarSU Rank.n)) := by
    rw [← integral_const_mul, ← integral_Φ (fun V => c * ((f V).re * w V))]
    exact integral_congr_ae (ae_of_all _ fun U => by simp only [hw U]; ring)
  have den : ∫ U, Real.exp (Wil.wilsonH β U)
        ∂(Measure.pi fun _ : TLink (l + 1) (m + 1) => haarSU3)
      = c * ∫ V, w V ∂(Confinement.linkMeasure (Confinement.haarSU Rank.n)) := by
    rw [← integral_const_mul, ← integral_Φ (fun V => c * w V)]
    exact integral_congr_ae (ae_of_all _ fun U => hw U)
  have re_num : (∫ V, f V * ((w V : ℝ) : ℂ) ∂(Confinement.linkMeasure (Confinement.haarSU Rank.n))).re
      = ∫ V, (f V).re * w V ∂(Confinement.linkMeasure (Confinement.haarSU Rank.n)) := by
    by_cases hi : Integrable (fun V => f V * ((w V : ℝ) : ℂ))
        (Confinement.linkMeasure (n := 3) (L := l + 1) (Lt := m + 1) (Confinement.haarSU Rank.n))
    · have := integral_re hi
      simp only [RCLike.re_to_complex] at this
      rw [← this]
      exact integral_congr_ae (ae_of_all _ fun V => by simp [Complex.mul_re])
    · exfalso
      apply hi
      have hwc : Continuous w := by
        rw [hwdef]
        unfold Confinement.wilsonWeight Confinement.actionH Confinement.actionV
          Confinement.Qh Confinement.Qv Confinement.hor Confinement.ver Confinement.normTr
        refine Real.continuous_exp.comp (continuous_const.mul (Continuous.add ?_ ?_))
        all_goals
          refine continuous_finsetSum _ fun p _ => Complex.continuous_re.comp ?_
          refine (Continuous.matrix_trace (continuous_subtype_val.comp ?_)).div_const _
          fun_prop
      obtain ⟨B, hB⟩ := (isCompact_range hwc).isBounded.exists_norm_le
      refine Integrable.of_bound
        ((hf.mul (Complex.measurable_ofReal.comp hwc.measurable)).aestronglyMeasurable)
        (1 * B) (ae_of_all _ fun V => ?_)
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hf1 V) (hB _ ⟨V, rfl⟩) (norm_nonneg _) zero_le_one
  unfold Wil.muW Dob.mu Dob.Ez Dob.Zt Confinement.gibbs
  rw [← hwdef, Complex.div_ofReal_re, re_num, num, den, mul_div_mul_left _ _ hc.ne']

/-- real part of the normalised Wilson loop on an `R × T` rectangle -/
noncomputable def wloop (x : Fin 3 → Fin (l + 1)) (t₀ : Fin (m + 1)) (μ : Fin 3) (R T : ℕ)
    (U : TLink (l + 1) (m + 1) → SUc) : ℝ :=
  (Confinement.normTr (N := Rank.n) (Confinement.rectangle (Φ U) x t₀ μ R T)).re

theorem area_law (β : ℝ) (h0 : 0 < β) (h1 : β < 1 / 12) (hL : 3 ≤ l + 1) {R T : ℕ}
    (hR : R ≤ (l + 1) / 2) (hT : T ≤ m + 1) (x : Fin 3 → Fin (l + 1)) (t₀ : Fin (m + 1))
    (μ : Fin 3) :
    |Wil.muW (L := l + 1) (N := m + 1) β (wloop x t₀ μ R T)|
      ≤ Real.exp (Real.log (12 * β) * ((R : ℝ) * T) - Real.log (1 - 12 * β) * T) := by
  have hq : 4 * ((3 : ℕ) : ℝ) * |β| = 12 * β := by rw [abs_of_pos h0]; norm_num
  have key := Confinement.area_law_SU_exp (N := Rank.n) (n := 3) (L := l + 1) (Lt := m + 1) (R := R)
    (T := T) (le_of_lt Rank.two_lt) hL hR hT x t₀ μ β (by rw [hq]; linarith) (by rw [hq]; linarith)
  rw [hq] at key
  have hm : Measurable fun V : Confinement.Link 3 (l + 1) (m + 1) → SUc =>
      Confinement.normTr (N := Rank.n) (Confinement.rectangle V x t₀ μ R T) := by
    refine Continuous.measurable ?_
    unfold Confinement.normTr
    refine (Continuous.matrix_trace (continuous_subtype_val.comp ?_)).div_const _
    unfold Confinement.rectangle Confinement.vline Confinement.hline Confinement.hor
      Confinement.ver
    have hl : ∀ (n : ℕ) (g : ℕ → Confinement.Link 3 (l + 1) (m + 1)),
        Continuous fun V : Confinement.Link 3 (l + 1) (m + 1) → SUc =>
          ((List.range n).map fun i => V (g i)).prod := fun n g =>
      continuous_list_prod _ fun i _ => continuous_apply _
    exact (((hl _ _).mul (hl _ _)).mul (hl _ _).inv).mul (hl _ _).inv
  have h := muW_eq_re (l := l) (m := m) β _ hm
    (fun V => Confinement.normTr_le (lt_trans (by norm_num) Rank.two_lt) _)
  unfold wloop
  rw [h]
  exact (Complex.abs_re_le_norm _).trans key

end
end Bridge

/-- **SU(3), strong coupling: transfer-operator mass gap and Wilson area law, same model.** -/
theorem gap_and_area_law (l m : ℕ) (hL : 3 ≤ l + 1) (β : ℝ) (h0 : 0 < β) (h1 : β ≤ 1 / 36) :
    HasGap (Tphys (l + 1) β) (Real.log (3 / 2)) ∧
    ∀ (R T : ℕ), R ≤ (l + 1) / 2 → T ≤ m + 1 →
      ∀ (x : Fin 3 → Fin (l + 1)) (t₀ : Fin (m + 1)) (μ : Fin 3),
        |Wil.muW (L := l + 1) (N := m + 1) β (Bridge.wloop x t₀ μ R T)|
          ≤ Real.exp (Real.log (12 * β) * ((R : ℝ) * T) - Real.log (1 - 12 * β) * T) :=
  ⟨UG.gap_uniform (l + 1) β h0.le h1, fun _ _ hR hT x t₀ μ =>
    Bridge.area_law β h0 (lt_of_le_of_lt h1 (by norm_num)) hL hR hT x t₀ μ⟩

end YMN

#print axioms YMN.gap_and_area_law
