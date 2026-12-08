import Mathlib
import YmProof.YM_Gap

open MeasureTheory InnerProductSpace

namespace YM

variable {L N : ℕ} [NeZero L] [NeZero N]

-- direction 0 = time, i.succ = spatial direction i
abbrev TSite (L N : ℕ) := Fin N × (Fin 3 → Fin L)
abbrev TLink (L N : ℕ) := TSite L N × Fin 4

def tshift (x : TSite L N) (μ : Fin 4) : TSite L N :=
  Fin.cases (motive := fun _ => TSite L N) (x.1 + 1, x.2) (fun i => (x.1, shift3 x.2 i)) μ

def tplaq (U : TLink L N → SU2) (x : TSite L N) (μ ν : Fin 4) : SU2 :=
  U (x, μ) * U (tshift x μ, ν) * (U (tshift x ν, μ))⁻¹ * (U (x, ν))⁻¹

noncomputable def action4 (β : ℝ) (U : TLink L N → SU2) : ℝ :=
  β * ∑ x : TSite L N, ∑ μ : Fin 4, ∑ ν : Fin 4,
    if μ < ν then 1 - halfReTr (tplaq U x μ ν) else 0

noncomputable def Z4 (L N : ℕ) [NeZero L] [NeZero N] (β : ℝ) : ℝ :=
  ∫ U : TLink L N → SU2, Real.exp (-(action4 β U))
    ∂(Measure.pi fun _ : TLink L N => haarSU2)

def uSlice (U : TLink L N → SU2) (t : Fin N) : SliceConfig L :=
  fun e => U ((t, e.1), e.2.succ)

def gSlice (U : TLink L N → SU2) (t : Fin N) : SliceGauge L :=
  fun x => U ((t, x), 0)

noncomputable def μGauge (L : ℕ) [NeZero L] : Measure (SliceGauge L) :=
  Measure.pi fun _ => haarSU2

noncomputable def kP (L : ℕ) [NeZero L] (β : ℝ) (u v : SliceConfig L) : ℝ :=
  ∫ g, kSlice L β u (gact g v) ∂(μGauge L)

/-! ### Theorem 1 : Boltzmann weight factorises over time slices -/

theorem halfReTr_cyc (a b : SU2) : halfReTr (a * b) = halfReTr (b * a) := by
  have h := halfReTr_conj a (b * a)
  have e : a * (b * a) * a⁻¹ = a * b := by group
  rw [e] at h
  exact h

theorem kSlice_exp (β : ℝ) (u v : SliceConfig L) :
    kSlice L β u v = Real.exp (-(sliceSpatialAction L β u) / 2
      + -(sliceSpatialAction L β v) / 2
      + β * ∑ e : SliceIdx L, halfReTr ((u e)⁻¹ * v e)) := by
  unfold kSlice sliceWeight
  rw [Real.exp_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]

theorem tplaq_spatial (U : TLink L N → SU2) (t : Fin N) (y : Fin 3 → Fin L) (i j : Fin 3) :
    tplaq U (t, y) i.succ j.succ = plaq3 (uSlice U t) y i j := by
  first
    | rfl
    | simp [tplaq, plaq3, tshift, uSlice]

theorem tplaq_temporal (U : TLink L N → SU2) (t : Fin N) (y : Fin 3 → Fin L) (i : Fin 3) :
    tplaq U (t, y) 0 i.succ
      = gact (gSlice U t) (uSlice U (t + 1)) (y, i) * (uSlice U t (y, i))⁻¹ := by
  first
    | rfl
    | simp [tplaq, tshift, gact, gSlice, uSlice]

theorem halfReTr_temporal (U : TLink L N → SU2) (t : Fin N) (y : Fin 3 → Fin L) (i : Fin 3) :
    halfReTr (tplaq U (t, y) 0 i.succ)
      = halfReTr ((uSlice U t (y, i))⁻¹ * gact (gSlice U t) (uSlice U (t + 1)) (y, i)) := by
  rw [tplaq_temporal, halfReTr_cyc]

theorem slice_identity (U : TLink L N → SU2) (t : Fin N) (y : Fin 3 → Fin L) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then 1 - halfReTr (tplaq U (t, y) μ ν) else 0)
    = (∑ i : Fin 3, (1 - halfReTr ((uSlice U t (y, i))⁻¹
          * gact (gSlice U t) (uSlice U (t + 1)) (y, i))))
      + ∑ i : Fin 3, ∑ j : Fin 3,
          if i < j then 1 - halfReTr (plaq3 (uSlice U t) y i j) else 0 := by
  have e1 : ∀ f : Fin 4 → ℝ, ∑ μ, f μ = f 0 + ∑ i : Fin 3, f i.succ :=
    fun f => Fin.sum_univ_succ f
  simp only [e1, halfReTr_temporal, tplaq_spatial, Fin.succ_pos, Fin.succ_lt_succ_iff,
    lt_self_iff_false, Fin.not_lt_zero, if_true, if_false, zero_add]

theorem action4_eq (β : ℝ) (U : TLink L N → SU2) :
    action4 β U = ∑ t : Fin N, sliceSpatialAction L β (uSlice U t)
      + β * ((N : ℝ) * (3 * (L : ℝ) ^ 3))
      - β * ∑ t : Fin N, ∑ e : SliceIdx L,
          halfReTr ((uSlice U t e)⁻¹ * gact (gSlice U t) (uSlice U (t + 1)) e) := by
  have hS : ∀ t : Fin N, sliceSpatialAction L β (uSlice U t) =
      β * ∑ y : Fin 3 → Fin L, ∑ i : Fin 3, ∑ j : Fin 3,
        (if i < j then 1 - halfReTr (plaq3 (uSlice U t) y i j) else 0) := fun t => rfl
  have hE : ∀ t : Fin N, ∑ e : SliceIdx L,
      halfReTr ((uSlice U t e)⁻¹ * gact (gSlice U t) (uSlice U (t + 1)) e)
      = ∑ y : Fin 3 → Fin L, ∑ i : Fin 3,
        halfReTr ((uSlice U t (y, i))⁻¹ * gact (gSlice U t) (uSlice U (t + 1)) (y, i)) :=
    fun t => Fintype.sum_prod_type _
  have hper : ∀ t : Fin N, β * ∑ y : Fin 3 → Fin L,
      ((∑ i : Fin 3, (1 - halfReTr ((uSlice U t (y, i))⁻¹
          * gact (gSlice U t) (uSlice U (t + 1)) (y, i))))
        + ∑ i : Fin 3, ∑ j : Fin 3,
          if i < j then 1 - halfReTr (plaq3 (uSlice U t) y i j) else 0)
      = sliceSpatialAction L β (uSlice U t) + β * (3 * (L : ℝ) ^ 3)
        - β * ∑ e : SliceIdx L,
          halfReTr ((uSlice U t e)⁻¹ * gact (gSlice U t) (uSlice U (t + 1)) e) := by
    intro t
    rw [Finset.sum_add_distrib, hS t, hE t]
    have hc : ∑ y : Fin 3 → Fin L, ∑ i : Fin 3, (1 - halfReTr ((uSlice U t (y, i))⁻¹
          * gact (gSlice U t) (uSlice U (t + 1)) (y, i)))
        = 3 * (L : ℝ) ^ 3 - ∑ y : Fin 3 → Fin L, ∑ i : Fin 3,
          halfReTr ((uSlice U t (y, i))⁻¹ * gact (gSlice U t) (uSlice U (t + 1)) (y, i)) := by
      simp only [Finset.sum_sub_distrib]
      simp <;> ring
    rw [hc]
    ring
  unfold action4
  rw [Fintype.sum_prod_type]
  simp only [slice_identity U]
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun t _ => hper t), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [Finset.sum_const]
  ring
  exact (Finset.mul_sum Finset.univ _ β).symm

theorem boltz4_factor (β : ℝ) (U : TLink L N → SU2) :
    Real.exp (-(action4 β U)) =
      Real.exp (-(3 * β * (N : ℝ) * (L : ℝ) ^ 3)) *
        ∏ t : Fin N, kSlice L β (uSlice U t) (gact (gSlice U t) (uSlice U (t + 1))) := by
  have hk : ∀ t : Fin N, kSlice L β (uSlice U t) (gact (gSlice U t) (uSlice U (t + 1))) =
      Real.exp (-(sliceSpatialAction L β (uSlice U t)) / 2
        + -(sliceSpatialAction L β (uSlice U (t + 1))) / 2
        + β * ∑ e : SliceIdx L,
          halfReTr ((uSlice U t e)⁻¹ * gact (gSlice U t) (uSlice U (t + 1)) e)) := by
    intro t
    rw [kSlice_exp, sliceSpatialAction_gact]
  rw [Finset.prod_congr rfl (fun t _ => hk t), ← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [action4_eq]
  have hshift : ∑ t : Fin N, sliceSpatialAction L β (uSlice U (t + 1))
      = ∑ t : Fin N, sliceSpatialAction L β (uSlice U t) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin N)) (fun t => sliceSpatialAction L β (uSlice U t))
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_neg_distrib,
    ← Finset.mul_sum, hshift]
  ring


/-! ### Theorem 2 : splitting the link measure into slices and temporal links -/

instance (L : ℕ) [NeZero L] : IsProbabilityMeasure (μGauge L) := by
  unfold μGauge; infer_instance

/-- index bijection: links = (time, spatial link) ⊕ (time, temporal link) -/
def tlinkEquiv (L N : ℕ) [NeZero L] [NeZero N] :
    TLink L N ≃ (Fin N × SliceIdx L) ⊕ (Fin N × (Fin 3 → Fin L)) where
  toFun p := Fin.cases (motive := fun _ => (Fin N × SliceIdx L) ⊕ (Fin N × (Fin 3 → Fin L)))
    (Sum.inr (p.1.1, p.1.2)) (fun i => Sum.inl (p.1.1, (p.1.2, i))) p.2
  invFun s := Sum.elim (fun a => ((a.1, a.2.1), a.2.2.succ)) (fun b => ((b.1, b.2), 0)) s
  left_inv := by
    rintro ⟨⟨t, y⟩, μ⟩
    induction μ using Fin.cases <;> rfl
  right_inv := by
    rintro (⟨t, y, i⟩ | ⟨t, y⟩) <;> rfl

/-- `Function.uncurry` is measure preserving for finite products of one measure. -/
theorem measurePreserving_curry_symm {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ X).symm
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ)
      (Measure.pi fun _ : ι × κ => μ) where
  measurable := (MeasurableEquiv.curry ι κ X).symm.measurable
  map_eq := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [MeasurableEquiv.map_apply]
    have h : (MeasurableEquiv.curry ι κ X).symm ⁻¹' (Set.pi Set.univ s)
        = Set.pi Set.univ (fun i => Set.pi Set.univ (fun j => s (i, j))) := by
      ext f
      constructor
      · intro hf i _ j _
        exact hf (i, j) (Set.mem_univ _)
      · intro hf p _
        exact hf p.1 (Set.mem_univ _) p.2 (Set.mem_univ _)
    rw [h, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_prod_type]

theorem measurePreserving_curry {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ X)
      (Measure.pi fun _ : ι × κ => μ)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) :=
  (measurePreserving_curry_symm (ι := ι) (κ := κ) μ).symm (MeasurableEquiv.curry ι κ X).symm

def sliceSplit (U : TLink L N → SU2) :
    (Fin N → SliceConfig L) × (Fin N → SliceGauge L) :=
  (fun t => uSlice U t, fun t => gSlice U t)

theorem exists_slice_equiv :
    ∃ e : (TLink L N → SU2) ≃ᵐ (Fin N → SliceConfig L) × (Fin N → SliceGauge L),
      (∀ U, e U = sliceSplit U) ∧
      MeasurePreserving e (Measure.pi fun _ : TLink L N => haarSU2)
        ((Measure.pi fun _ : Fin N => μSlice L).prod (Measure.pi fun _ : Fin N => μGauge L)) := by
  let σ := tlinkEquiv L N
  let e1 := MeasurableEquiv.piCongrLeft
    (fun _ : (Fin N × SliceIdx L) ⊕ (Fin N × (Fin 3 → Fin L)) => SU2) σ
  let e2 := MeasurableEquiv.sumPiEquivProdPi
    (fun _ : (Fin N × SliceIdx L) ⊕ (Fin N × (Fin 3 → Fin L)) => SU2)
  let e3 := MeasurableEquiv.prodCongr (MeasurableEquiv.curry (Fin N) (SliceIdx L) SU2)
    (MeasurableEquiv.curry (Fin N) (Fin 3 → Fin L) SU2)
  refine ⟨e1.trans (e2.trans e3), ?_, ?_⟩
  · intro U
    refine Prod.ext (funext fun t => funext fun e => ?_) (funext fun t => funext fun x => ?_)
    · first
        | rfl
        | simp [e1, e2, e3, σ, tlinkEquiv, sliceSplit, uSlice, MeasurableEquiv.curry]
    · first
        | rfl
        | simp [e1, e2, e3, σ, tlinkEquiv, sliceSplit, gSlice, MeasurableEquiv.curry]
  · have h1 := measurePreserving_piCongrLeft
      (α := fun _ : (Fin N × SliceIdx L) ⊕ (Fin N × (Fin 3 → Fin L)) => SU2)
      (fun _ => haarSU2) σ
    have h2 := measurePreserving_sumPiEquivProdPi
      (X := fun _ : (Fin N × SliceIdx L) ⊕ (Fin N × (Fin 3 → Fin L)) => SU2)
      (fun _ => haarSU2)
    have h3a := measurePreserving_curry (ι := Fin N) (κ := SliceIdx L) (haarSU2)
    have h3b := measurePreserving_curry (ι := Fin N) (κ := Fin 3 → Fin L) (haarSU2)
    have h3 := h3a.prod h3b
    exact h3.comp (h2.comp h1)

theorem Z4_eq_slices (β : ℝ) :
    Z4 L N β = Real.exp (-(3 * β * (N : ℝ) * (L : ℝ) ^ 3)) *
      ∫ p : (Fin N → SliceConfig L) × (Fin N → SliceGauge L),
        ∏ t : Fin N, kSlice L β (p.1 t) (gact (p.2 t) (p.1 (t + 1)))
      ∂((Measure.pi fun _ : Fin N => μSlice L).prod
        (Measure.pi fun _ : Fin N => μGauge L)) := by
  obtain ⟨e, he, hmp⟩ := exists_slice_equiv (L := L) (N := N)
  set F : (Fin N → SliceConfig L) × (Fin N → SliceGauge L) → ℝ :=
    fun p => ∏ t : Fin N, kSlice L β (p.1 t) (gact (p.2 t) (p.1 (t + 1))) with hF
  unfold Z4
  have h1 : ∀ U : TLink L N → SU2, Real.exp (-(action4 β U))
      = Real.exp (-(3 * β * (N : ℝ) * (L : ℝ) ^ 3)) * F (e U) := by
    intro U
    rw [he U]
    exact boltz4_factor β U
  rw [integral_congr_ae (ae_of_all _ h1), integral_const_mul]
  congr 1
  exact hmp.integral_comp' F

/-! ### Theorem 3 : integrating out the temporal gauge variables -/

theorem continuous_gact :
    Continuous fun q : SliceGauge L × SliceConfig L => gact q.1 q.2 := by
  refine continuous_pi fun e => ?_
  have h1 : ∀ x : Fin 3 → Fin L,
      Continuous fun q : SliceGauge L × SliceConfig L => q.1 x := by
    intro x
    have h : Continuous fun g : SliceGauge L => g x := continuous_apply x
    exact h.comp continuous_fst
  have h2 : Continuous fun q : SliceGauge L × SliceConfig L => q.2 e := by
    have h : Continuous fun u : SliceConfig L => u e := continuous_apply e
    exact h.comp continuous_snd
  show Continuous fun q : SliceGauge L × SliceConfig L =>
    q.1 e.1 * q.2 e * (q.1 (shift3 e.1 e.2))⁻¹
  exact ((h1 e.1).mul h2).mul (h1 (shift3 e.1 e.2)).inv

theorem continuous_prod_trace {α ι : Type*} [TopologicalSpace α]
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

set_option maxHeartbeats 1000000 in
attribute [local irreducible] kSlice gact in
theorem continuous_slice_integrand (β : ℝ) :
    Continuous fun p : (Fin N → SliceConfig L) × (Fin N → SliceGauge L) =>
      ∏ t : Fin N, kSlice L β (p.1 t) (gact (p.2 t) (p.1 (t + 1))) := by
  refine continuous_prod_trace Finset.univ
    (fun t (p : (Fin N → SliceConfig L) × (Fin N → SliceGauge L)) =>
      kSlice L β (p.1 t) (gact (p.2 t) (p.1 (t + 1)))) fun t _ => ?_
  have hu : ∀ s : Fin N,
      Continuous fun p : (Fin N → SliceConfig L) × (Fin N → SliceGauge L) => p.1 s := by
    intro s
    have h : Continuous fun u : Fin N → SliceConfig L => u s := continuous_apply s
    exact h.comp continuous_fst
  have hv : Continuous fun p : (Fin N → SliceConfig L) × (Fin N → SliceGauge L) => p.2 t := by
    have h : Continuous fun g : Fin N → SliceGauge L => g t := continuous_apply t
    exact h.comp continuous_snd
  have hpair1 : Continuous fun p : (Fin N → SliceConfig L) × (Fin N → SliceGauge L) =>
      ((p.2 t, p.1 (t + 1)) : SliceGauge L × SliceConfig L) := hv.prodMk (hu (t + 1))
  have hg : Continuous fun p : (Fin N → SliceConfig L) × (Fin N → SliceGauge L) =>
      gact (p.2 t) (p.1 (t + 1)) :=
    Continuous.comp (g := fun q : SliceGauge L × SliceConfig L => gact q.1 q.2)
      (f := fun p : (Fin N → SliceConfig L) × (Fin N → SliceGauge L) => (p.2 t, p.1 (t + 1)))
      (continuous_gact (L := L)) hpair1
  have hpair2 : Continuous fun p : (Fin N → SliceConfig L) × (Fin N → SliceGauge L) =>
      ((p.1 t, gact (p.2 t) (p.1 (t + 1))) : SliceConfig L × SliceConfig L) := (hu t).prodMk hg
  exact Continuous.comp (g := fun q : SliceConfig L × SliceConfig L => kSlice L β q.1 q.2)
    (f := fun p : (Fin N → SliceConfig L) × (Fin N → SliceGauge L) =>
      (p.1 t, gact (p.2 t) (p.1 (t + 1))))
    (continuous_kSlice (L := L) β) hpair2

theorem Z4_eq_cyclic (β : ℝ) :
    Z4 L N β = Real.exp (-(3 * β * (N : ℝ) * (L : ℝ) ^ 3)) *
      ∫ u : Fin N → SliceConfig L, ∏ t : Fin N, kP L β (u t) (u (t + 1))
      ∂(Measure.pi fun _ : Fin N => μSlice L) := by
  rw [Z4_eq_slices]
  congr 1
  have hint : Integrable (fun p : (Fin N → SliceConfig L) × (Fin N → SliceGauge L) =>
      ∏ t : Fin N, kSlice L β (p.1 t) (gact (p.2 t) (p.1 (t + 1))))
      ((Measure.pi fun _ : Fin N => μSlice L).prod (Measure.pi fun _ : Fin N => μGauge L)) :=
    (continuous_slice_integrand (L := L) (N := N) β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  exact integral_fintype_prod_eq_prod
    (fun t (g : SliceGauge L) => kSlice L β (u t) (gact g (u (t + 1))))


/-! ### Theorem 4 : `Tphys` has the kernel `kP` (averaging route, no Koopman continuity) -/

section Thm4
variable {L : ℕ} [NeZero L]

theorem gact_mul (g h : SliceGauge L) (u : SliceConfig L) :
    gact g (gact h u) = gact (g * h) u := by
  funext e
  simp only [gact, Pi.mul_apply, mul_inv_rev]
  first
    | group
    | simp [mul_assoc]

theorem gact_one (u : SliceConfig L) : gact (1 : SliceGauge L) u = u := by
  funext e
  simp [gact]

theorem gact_inv' (g : SliceGauge L) (u : SliceConfig L) : gact g⁻¹ (gact g u) = u := by
  rw [gact_mul, inv_mul_cancel, gact_one]

theorem gact_inv'' (g : SliceGauge L) (u : SliceConfig L) : gact g (gact g⁻¹ u) = u := by
  rw [gact_mul, mul_inv_cancel, gact_one]

theorem continuous_gact_fixed (g : SliceGauge L) : Continuous (gact g) :=
  Continuous.comp (g := fun q : SliceGauge L × SliceConfig L => gact q.1 q.2)
    (f := fun u : SliceConfig L => (g, u)) (continuous_gact (L := L))
    (continuous_const.prodMk continuous_id)

noncomputable def gactEquiv (g : SliceGauge L) : SliceConfig L ≃ᵐ SliceConfig L where
  toFun := gact g
  invFun := gact g⁻¹
  left_inv := fun u => gact_inv' g u
  right_inv := fun u => gact_inv'' g u
  measurable_toFun := (continuous_gact_fixed g).measurable
  measurable_invFun := (continuous_gact_fixed g⁻¹).measurable

theorem gact_embedding (g : SliceGauge L) : MeasurableEmbedding (gact g) :=
  (gactEquiv g).measurableEmbedding

theorem measurePreserving_gauge_inv :
    MeasurePreserving (fun g : SliceGauge L => g⁻¹) (μGauge L) (μGauge L) := by
  unfold μGauge
  exact measurePreserving_pi (fun _ : Fin 3 → Fin L => haarSU2) (fun _ => haarSU2)
    (f := fun _ (x : SU2) => x⁻¹) (fun _ => Measure.measurePreserving_inv haarSU2)

theorem measurePreserving_gauge_mul_left (h : SliceGauge L) :
    MeasurePreserving (fun g : SliceGauge L => h * g) (μGauge L) (μGauge L) := by
  unfold μGauge
  exact measurePreserving_pi (fun _ : Fin 3 → Fin L => haarSU2) (fun _ => haarSU2)
    (f := fun x (y : SU2) => h x * y) (fun x => measurePreserving_mul_left haarSU2 (h x))

theorem gauge_inv_embedding : MeasurableEmbedding (fun g : SliceGauge L => g⁻¹) := by
  first
    | exact (Homeomorph.inv (SliceGauge L)).measurableEmbedding
    | exact (MeasurableEquiv.inv (SliceGauge L)).measurableEmbedding

theorem gauge_mul_left_embedding (h : SliceGauge L) :
    MeasurableEmbedding (fun g : SliceGauge L => h * g) := by
  first
    | exact (Homeomorph.mulLeft h).measurableEmbedding
    | exact (MeasurableEquiv.mulLeft h).measurableEmbedding

/-! kernel `kP`: measurability, bound, symmetry, gauge invariance -/

set_option maxHeartbeats 1000000 in
attribute [local irreducible] kSlice gact in
theorem continuous_kP_integrand (β : ℝ) :
    Continuous fun x : (SliceConfig L × SliceConfig L) × SliceGauge L =>
      kSlice L β x.1.1 (gact x.2 x.1.2) := by
  have hu : Continuous fun x : (SliceConfig L × SliceConfig L) × SliceGauge L => x.1.1 :=
    Continuous.comp (g := fun p : SliceConfig L × SliceConfig L => p.1)
      (f := fun x : (SliceConfig L × SliceConfig L) × SliceGauge L => x.1)
      continuous_fst continuous_fst
  have hv : Continuous fun x : (SliceConfig L × SliceConfig L) × SliceGauge L => x.1.2 :=
    Continuous.comp (g := fun p : SliceConfig L × SliceConfig L => p.2)
      (f := fun x : (SliceConfig L × SliceConfig L) × SliceGauge L => x.1)
      continuous_snd continuous_fst
  have hg : Continuous fun x : (SliceConfig L × SliceConfig L) × SliceGauge L => x.2 :=
    continuous_snd
  have hp1 : Continuous fun x : (SliceConfig L × SliceConfig L) × SliceGauge L =>
      ((x.2, x.1.2) : SliceGauge L × SliceConfig L) := hg.prodMk hv
  have hga : Continuous fun x : (SliceConfig L × SliceConfig L) × SliceGauge L =>
      gact x.2 x.1.2 :=
    Continuous.comp (g := fun q : SliceGauge L × SliceConfig L => gact q.1 q.2)
      (f := fun x : (SliceConfig L × SliceConfig L) × SliceGauge L => (x.2, x.1.2))
      (continuous_gact (L := L)) hp1
  have hp2 : Continuous fun x : (SliceConfig L × SliceConfig L) × SliceGauge L =>
      ((x.1.1, gact x.2 x.1.2) : SliceConfig L × SliceConfig L) := hu.prodMk hga
  exact Continuous.comp (g := fun q : SliceConfig L × SliceConfig L => kSlice L β q.1 q.2)
    (f := fun x : (SliceConfig L × SliceConfig L) × SliceGauge L =>
      (x.1.1, gact x.2 x.1.2))
    (continuous_kSlice (L := L) β) hp2

theorem kP_meas (β : ℝ) : Measurable (Function.uncurry (kP L β)) := by
  have h := ((continuous_kP_integrand (L := L) β).measurable.stronglyMeasurable
    ).integral_prod_right' (ν := μGauge L)
  exact h.measurable

theorem kP_bdd (β : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u v, |kP L β u v| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := kSlice_bdd (L := L) β
  refine ⟨C, hC0, fun u v => ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := μGauge L)
    (f := fun g : SliceGauge L => kSlice L β u (gact g v)) (C := C)
    (ae_of_all _ fun g => by simpa [Real.norm_eq_abs] using hC u (gact g v))
  have h2 : (μGauge L).real Set.univ = 1 := by simp
  rw [h2, mul_one] at h
  simpa [kP, Real.norm_eq_abs] using h

theorem kP_symm (β : ℝ) (u v : SliceConfig L) : kP L β u v = kP L β v u := by
  unfold kP
  have h1 : ∀ g : SliceGauge L,
      kSlice L β u (gact g v) = kSlice L β v (gact g⁻¹ u) := by
    intro g
    rw [kSlice_symm β u (gact g v)]
    have h := kSlice_gact β g⁻¹ (gact g v) u
    rw [gact_inv'] at h
    exact h.symm
  have h2 : ∫ g : SliceGauge L, kSlice L β u (gact g v) ∂(μGauge L)
      = ∫ g : SliceGauge L, kSlice L β v (gact g⁻¹ u) ∂(μGauge L) :=
    integral_congr_ae (ae_of_all _ h1)
  rw [h2]
  exact measurePreserving_gauge_inv.integral_comp gauge_inv_embedding
    (fun g : SliceGauge L => kSlice L β v (gact g u))

theorem kP_inv_left (β : ℝ) (h : SliceGauge L) (u v : SliceConfig L) :
    kP L β (gact h u) v = kP L β u v := by
  unfold kP
  have h1 : ∀ g : SliceGauge L,
      kSlice L β (gact h u) (gact g v) = kSlice L β u (gact (h⁻¹ * g) v) := by
    intro g
    have e := kSlice_gact β h⁻¹ (gact h u) (gact g v)
    rw [gact_inv', gact_mul] at e
    exact e.symm
  have h2 : ∫ g : SliceGauge L, kSlice L β (gact h u) (gact g v) ∂(μGauge L)
      = ∫ g : SliceGauge L, kSlice L β u (gact (h⁻¹ * g) v) ∂(μGauge L) :=
    integral_congr_ae (ae_of_all _ h1)
  rw [h2]
  exact (measurePreserving_gauge_mul_left h⁻¹).integral_comp (gauge_mul_left_embedding h⁻¹)
    (fun g : SliceGauge L => kSlice L β u (gact g v))

noncomputable def Tk (β : ℝ) : Lp ℝ 2 (μSlice L) →L[ℝ] Lp ℝ 2 (μSlice L) :=
  kernelOp (μSlice L) (kP_meas β) (kP_bdd (L := L) β).choose_spec.1
    (kP_bdd (L := L) β).choose_spec.2 (kP_symm β)

theorem Tk_isKernelOp (β : ℝ) : IsKernelOp (μSlice L) (kP L β) (Tk β) :=
  kernelOp_isKernelOp _ _ _ _ _

/-! Koopman operators: composition law and unitarity (no continuity needed) -/

theorem Uop_comp (h k : SliceGauge L) (f : Lp ℝ 2 (μSlice L)) :
    Uop h (Uop k f) = Uop (k * h) f := by
  apply Lp.ext
  have a1 := Uop_coe h (Uop k f)
  have a2 := Uop_coe k f
  have a3 := Uop_coe (k * h) f
  have a4 := (measurePreserving_gact h).quasiMeasurePreserving.ae_eq_comp a2
  filter_upwards [a1, a3, a4] with u x1 x3 x4
  exact x1.trans (x4.trans ((congrArg (f : SliceConfig L → ℝ) (gact_mul k h u)).trans x3.symm))

theorem Uop_one (f : Lp ℝ 2 (μSlice L)) : Uop (1 : SliceGauge L) f = f := by
  apply Lp.ext
  filter_upwards [Uop_coe (1 : SliceGauge L) f] with u hu
  simpa [Function.comp, gact_one] using hu

theorem Uop_inner_map (h : SliceGauge L) (a b : Lp ℝ 2 (μSlice L)) :
    ⟪Uop h a, Uop h b⟫_ℝ = ⟪a, b⟫_ℝ := by
  first
    | exact LinearIsometry.inner_map_map
        (Lp.compMeasurePreservingₗᵢ ℝ (gact h) (measurePreserving_gact h)) a b
    | simpa [Uop] using LinearIsometry.inner_map_map
        (Lp.compMeasurePreservingₗᵢ ℝ (gact h) (measurePreserving_gact h)) a b

theorem Uop_inv_cancel (h : SliceGauge L) (y : Lp ℝ 2 (μSlice L)) :
    Uop h (Uop h⁻¹ y) = y := by
  rw [Uop_comp, inv_mul_cancel, Uop_one]

/-- a gauge-invariant kernel in the first variable is invariant under `Uop` in `Bform` -/
theorem Bform_Uop_left {K : SliceConfig L → SliceConfig L → ℝ}
    (hK : ∀ h u v, K (gact h u) v = K u v) (h : SliceGauge L) (f g : Lp ℝ 2 (μSlice L)) :
    Bform (μSlice L) K (Uop h f) g = Bform (μSlice L) K f g := by
  unfold Bform
  have e1 : (fun z : SliceConfig L × SliceConfig L =>
        (Uop h f : SliceConfig L → ℝ) z.1 * K z.1 z.2 * g z.2)
      =ᵐ[(μSlice L).prod (μSlice L)]
      (fun z => (f : SliceConfig L → ℝ) (gact h z.1) * K (gact h z.1) z.2 * g z.2) := by
    have := ae_fst' (μSlice L) (Uop_coe h f)
    filter_upwards [this] with z hz
    have hz' : (Uop h f : SliceConfig L → ℝ) z.1 = (f : SliceConfig L → ℝ) (gact h z.1) := hz
    show (Uop h f : SliceConfig L → ℝ) z.1 * K z.1 z.2 * g z.2
      = (f : SliceConfig L → ℝ) (gact h z.1) * K (gact h z.1) z.2 * g z.2
    rw [hz', hK]
  rw [integral_congr_ae e1]
  have hmp := (measurePreserving_gact h).prod (MeasurePreserving.id (μSlice L))
  have hemb : MeasurableEmbedding (Prod.map (gact h) (id : SliceConfig L → SliceConfig L)) :=
    ((gactEquiv h).prodCongr (MeasurableEquiv.refl (SliceConfig L))).measurableEmbedding
  exact hmp.integral_comp hemb
    (fun z : SliceConfig L × SliceConfig L => (f : SliceConfig L → ℝ) z.1 * K z.1 z.2 * g z.2)

theorem kP_Bform_invariant (β : ℝ) (h : SliceGauge L) (f g : Lp ℝ 2 (μSlice L)) :
    Bform (μSlice L) (kP L β) (Uop h f) g = Bform (μSlice L) (kP L β) f g :=
  Bform_Uop_left (kP_inv_left β) h f g

theorem Tk_invariant (β : ℝ) (g : Lp ℝ 2 (μSlice L)) (h : SliceGauge L) :
    Uop h (Tk β g) = Tk β g := by
  apply ext_inner_right ℝ
  intro y
  have hy : Uop h (Uop h⁻¹ y) = y := Uop_inv_cancel h y
  calc ⟪Uop h (Tk β g), y⟫_ℝ = ⟪Uop h (Tk β g), Uop h (Uop h⁻¹ y)⟫_ℝ := by rw [hy]
    _ = ⟪Tk β g, Uop h⁻¹ y⟫_ℝ := Uop_inner_map h _ _
    _ = Bform (μSlice L) (kP L β) g (Uop h⁻¹ y) := Tk_isKernelOp β g _
    _ = Bform (μSlice L) (kP L β) (Uop h⁻¹ y) g := Bform_symm (μSlice L) (kP_symm β) _ _
    _ = Bform (μSlice L) (kP L β) y g := by
        have := kP_Bform_invariant β h⁻¹ y g
        exact this
    _ = Bform (μSlice L) (kP L β) g y := Bform_symm (μSlice L) (kP_symm β) _ _
    _ = ⟪Tk β g, y⟫_ℝ := (Tk_isKernelOp β g y).symm

/-! orthogonality: `kP` only sees the gauge-invariant parts -/

theorem Bform_kP_proj_left (β : ℝ) (f g : Lp ℝ 2 (μSlice L)) :
    Bform (μSlice L) (kP L β) f g = Bform (μSlice L) (kP L β) (Pgauge L f) g := by
  have hmem : Tk β g ∈ invSub L := mem_invSub.2 (fun h => Tk_invariant β g h)
  have horth : f - Pgauge L f ∈ (invSub L)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal (K := invSub L) f
  have h0 : ⟪Tk β g, f - Pgauge L f⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hmem horth
  rw [inner_sub_right, sub_eq_zero] at h0
  calc Bform (μSlice L) (kP L β) f g = Bform (μSlice L) (kP L β) g f :=
        Bform_symm (μSlice L) (kP_symm β) _ _
    _ = ⟪Tk β g, f⟫_ℝ := (Tk_isKernelOp β g f).symm
    _ = ⟪Tk β g, Pgauge L f⟫_ℝ := h0
    _ = Bform (μSlice L) (kP L β) g (Pgauge L f) := Tk_isKernelOp β g _
    _ = Bform (μSlice L) (kP L β) (Pgauge L f) g := Bform_symm (μSlice L) (kP_symm β) _ _

theorem Bform_kP_proj (β : ℝ) (f g : Lp ℝ 2 (μSlice L)) :
    Bform (μSlice L) (kP L β) f g
      = Bform (μSlice L) (kP L β) (Pgauge L f) (Pgauge L g) := by
  calc Bform (μSlice L) (kP L β) f g = Bform (μSlice L) (kP L β) (Pgauge L f) g :=
        Bform_kP_proj_left β f g
    _ = Bform (μSlice L) (kP L β) g (Pgauge L f) := Bform_symm (μSlice L) (kP_symm β) _ _
    _ = Bform (μSlice L) (kP L β) (Pgauge L g) (Pgauge L f) := Bform_kP_proj_left β g _
    _ = Bform (μSlice L) (kP L β) (Pgauge L f) (Pgauge L g) :=
        Bform_symm (μSlice L) (kP_symm β) _ _

/-! on gauge-invariant functions `kP` and `kSlice` give the same form (Fubini) -/

noncomputable abbrev ρ3 (L : ℕ) [NeZero L] : Measure ((SliceConfig L × SliceConfig L) × SliceGauge L) :=
  ((μSlice L).prod (μSlice L)).prod (μGauge L)

theorem Bform_kP_eq_of_inv (β : ℝ) {f g : Lp ℝ 2 (μSlice L)}
    (hf : f ∈ invSub L) (hg : g ∈ invSub L) :
    Bform (μSlice L) (kP L β) f g = Bform (μSlice L) (kSlice L β) f g := by
  obtain ⟨C, hC0, hC⟩ := kSlice_bdd (L := L) β
  have hfi := lp_integrable (μSlice L) f
  have hgi := lp_integrable (μSlice L) g
  have hginv : ∀ g' : SliceGauge L,
      (fun v => (g : SliceConfig L → ℝ) (gact g' v)) =ᵐ[μSlice L] (g : SliceConfig L → ℝ) := by
    intro g'
    have h1 := Uop_coe g' g
    have h2 : Uop g' g = g := (mem_invSub.1 hg) g'
    rw [h2] at h1
    exact h1.symm
  have hA : ∀ z : SliceConfig L × SliceConfig L,
      (f : SliceConfig L → ℝ) z.1 * kP L β z.1 z.2 * (g : SliceConfig L → ℝ) z.2
        = ∫ g' : SliceGauge L, (f : SliceConfig L → ℝ) z.1 * kSlice L β z.1 (gact g' z.2)
            * (g : SliceConfig L → ℝ) z.2 ∂(μGauge L) := by
    intro z
    unfold kP
    rw [integral_mul_const, integral_const_mul]
  have hB : Bform (μSlice L) (kP L β) f g
      = ∫ z : SliceConfig L × SliceConfig L, ∫ g' : SliceGauge L,
          (f : SliceConfig L → ℝ) z.1 * kSlice L β z.1 (gact g' z.2)
            * (g : SliceConfig L → ℝ) z.2 ∂(μGauge L) ∂((μSlice L).prod (μSlice L)) := by
    unfold Bform
    exact integral_congr_ae (ae_of_all _ hA)
  have hint : Integrable (Function.uncurry fun (z : SliceConfig L × SliceConfig L)
      (g' : SliceGauge L) => (f : SliceConfig L → ℝ) z.1 * kSlice L β z.1 (gact g' z.2)
        * (g : SliceConfig L → ℝ) z.2) (ρ3 L) := by
    have hdom0 := (hfi.norm.mul_prod hgi.norm).const_mul C
    have hdom : Integrable (fun p : (SliceConfig L × SliceConfig L) × SliceGauge L =>
        C * (‖(f : SliceConfig L → ℝ) p.1.1‖ * ‖(g : SliceConfig L → ℝ) p.1.2‖)) (ρ3 L) := by
      have := hdom0.mul_prod (integrable_const (1 : ℝ) :
        Integrable (fun _ : SliceGauge L => (1 : ℝ)) (μGauge L))
      simpa only [mul_one] using this
    refine Integrable.mono' hdom ?_ (ae_of_all _ fun p => ?_)
    · have m1 : AEStronglyMeasurable
          (fun p : (SliceConfig L × SliceConfig L) × SliceGauge L => (f : SliceConfig L → ℝ) p.1.1)
          (ρ3 L) :=
        (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst)
      have m2 : AEStronglyMeasurable
          (fun p : (SliceConfig L × SliceConfig L) × SliceGauge L => (g : SliceConfig L → ℝ) p.1.2)
          (ρ3 L) :=
        (Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst)
      have m3 : AEStronglyMeasurable
          (fun p : (SliceConfig L × SliceConfig L) × SliceGauge L =>
            kSlice L β p.1.1 (gact p.2 p.1.2)) (ρ3 L) :=
        (continuous_kP_integrand (L := L) β).measurable.aestronglyMeasurable
      exact (m1.mul m3).mul m2
    · show ‖(f : SliceConfig L → ℝ) p.1.1 * kSlice L β p.1.1 (gact p.2 p.1.2)
          * (g : SliceConfig L → ℝ) p.1.2‖
        ≤ C * (‖(f : SliceConfig L → ℝ) p.1.1‖ * ‖(g : SliceConfig L → ℝ) p.1.2‖)
      calc ‖(f : SliceConfig L → ℝ) p.1.1 * kSlice L β p.1.1 (gact p.2 p.1.2)
              * (g : SliceConfig L → ℝ) p.1.2‖
          = ‖(f : SliceConfig L → ℝ) p.1.1‖ * |kSlice L β p.1.1 (gact p.2 p.1.2)|
              * ‖(g : SliceConfig L → ℝ) p.1.2‖ := by
            rw [norm_mul, norm_mul, Real.norm_eq_abs (kSlice L β p.1.1 (gact p.2 p.1.2))]
        _ ≤ ‖(f : SliceConfig L → ℝ) p.1.1‖ * C * ‖(g : SliceConfig L → ℝ) p.1.2‖ := by
            gcongr; exact hC _ _
        _ = C * (‖(f : SliceConfig L → ℝ) p.1.1‖ * ‖(g : SliceConfig L → ℝ) p.1.2‖) := by ring
  have hstep : ∀ g' : SliceGauge L,
      ∫ z : SliceConfig L × SliceConfig L, (f : SliceConfig L → ℝ) z.1 * kSlice L β z.1 (gact g' z.2)
        * (g : SliceConfig L → ℝ) z.2 ∂((μSlice L).prod (μSlice L))
      = Bform (μSlice L) (kSlice L β) f g := by
    intro g'
    have e : (fun z : SliceConfig L × SliceConfig L => (f : SliceConfig L → ℝ) z.1
          * kSlice L β z.1 (gact g' z.2) * (g : SliceConfig L → ℝ) z.2)
        =ᵐ[(μSlice L).prod (μSlice L)]
        ((fun z : SliceConfig L × SliceConfig L => (f : SliceConfig L → ℝ) z.1
          * kSlice L β z.1 z.2 * (g : SliceConfig L → ℝ) z.2) ∘ Prod.map id (gact g')) := by
      have := (Measure.quasiMeasurePreserving_snd (μ := μSlice L) (ν := μSlice L)).ae_eq_comp
        (hginv g')
      filter_upwards [this] with z hz
      have hz' : (g : SliceConfig L → ℝ) (gact g' z.2) = (g : SliceConfig L → ℝ) z.2 := hz
      show (f : SliceConfig L → ℝ) z.1 * kSlice L β z.1 (gact g' z.2) * (g : SliceConfig L → ℝ) z.2
        = (f : SliceConfig L → ℝ) z.1 * kSlice L β z.1 (gact g' z.2)
          * (g : SliceConfig L → ℝ) (gact g' z.2)
      rw [hz']
    rw [integral_congr_ae e]
    have hmp := (MeasurePreserving.id (μSlice L)).prod (measurePreserving_gact g')
    have hemb : MeasurableEmbedding (Prod.map (id : SliceConfig L → SliceConfig L) (gact g')) :=
      ((MeasurableEquiv.refl (SliceConfig L)).prodCongr (gactEquiv g')).measurableEmbedding
    exact hmp.integral_comp hemb
      (fun z : SliceConfig L × SliceConfig L => (f : SliceConfig L → ℝ) z.1 * kSlice L β z.1 z.2
        * (g : SliceConfig L → ℝ) z.2)
  rw [hB, integral_integral_swap hint]
  calc ∫ g' : SliceGauge L, ∫ z : SliceConfig L × SliceConfig L,
        (f : SliceConfig L → ℝ) z.1 * kSlice L β z.1 (gact g' z.2) * (g : SliceConfig L → ℝ) z.2
          ∂((μSlice L).prod (μSlice L)) ∂(μGauge L)
      = ∫ _g' : SliceGauge L, Bform (μSlice L) (kSlice L β) f g ∂(μGauge L) :=
        integral_congr_ae (ae_of_all _ hstep)
    _ = Bform (μSlice L) (kSlice L β) f g := by
        first
          | simp
          | (rw [integral_const]; simp)

theorem Tphys_inner_gen (β : ℝ) (f g : Lp ℝ 2 (μSlice L)) :
    ⟪Tphys L β f, g⟫_ℝ
      = Bform (μSlice L) (kSlice L β) (Pgauge L f) (Pgauge L g) := by
  have h1 : Tphys L β f = Pgauge L (T0 L β (Pgauge L f)) := by
    first
      | rfl
      | simp [Tphys]
  rw [h1, Pgauge_symm]
  exact T0_isKernelOp β (Pgauge L f) (Pgauge L g)

theorem Tphys_isKernelOp (β : ℝ) :
    IsKernelOp (μSlice L) (kP L β) (Tphys L β) := by
  intro f g
  rw [Tphys_inner_gen]
  show _ = Bform (μSlice L) (kP L β) f g
  rw [Bform_kP_proj β f g, Bform_kP_eq_of_inv β (Pgauge_mem f) (Pgauge_mem g)]

end Thm4

/-! ### Theorem 6 : `Z4 L L` is the existing partition function `Z` -/

section Thm6
variable {L : ℕ} [NeZero L]

def siteEquiv (L : ℕ) : (Fin 4 → Fin L) ≃ TSite L L where
  toFun x := (x 0, fun i => x i.succ)
  invFun p := (Fin.cons (α := fun _ => Fin L) p.1 p.2 : Fin 4 → Fin L)
  left_inv x := by
    funext i
    induction i using Fin.cases <;> rfl
  right_inv p := rfl

def linkEquiv (L : ℕ) : Link L ≃ TLink L L :=
  Equiv.prodCongr (siteEquiv L) (Equiv.refl (Fin 4))

theorem tshift_site (x : Site L) (μ : Fin 4) :
    tshift (siteEquiv L x) μ = siteEquiv L (shift x μ) := by
  induction μ using Fin.cases with
  | zero =>
    refine Prod.ext ?_ ?_
    · change x 0 + 1 = Function.update x 0 (x 0 + 1) 0
      rw [Function.update_self]
    · funext i
      change x i.succ = Function.update x 0 (x 0 + 1) i.succ
      rw [Function.update_of_ne (Fin.succ_ne_zero i)]
  | succ j =>
    refine Prod.ext ?_ ?_
    · change x 0 = Function.update x j.succ (x j.succ + 1) 0
      rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
    · funext i
      change Function.update (fun k : Fin 3 => x k.succ) j (x j.succ + 1) i
        = Function.update x j.succ (x j.succ + 1) i.succ
      by_cases h : i = j
      · subst h
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne h,
          Function.update_of_ne (fun e => h (Fin.succ_inj.mp e))]

theorem tplaq_site (U : TLink L L → SU2) (x : Site L) (μ ν : Fin 4) :
    tplaq U (siteEquiv L x) μ ν = plaq (fun l : Link L => U (linkEquiv L l)) x μ ν := by
  unfold tplaq plaq
  rw [tshift_site, tshift_site]
  rfl

theorem action4_site (β : ℝ) (U : TLink L L → SU2) :
    action4 β U = wilsonAction halfReTr β (fun l : Link L => U (linkEquiv L l)) := by
  unfold action4 wilsonAction
  congr 1
  rw [← Equiv.sum_comp (siteEquiv L)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [tplaq_site]

set_option maxHeartbeats 1000000 in
attribute [local irreducible] wilsonAction haarSU2 in
theorem Z4_eq_Z (β : ℝ) : Z4 L L β = Z (L := L) haarSU2 halfReTr β := by
  unfold Z4 Z boltz haarProd
  let e := MeasurableEquiv.piCongrLeft (fun _ : Link L => SU2) (linkEquiv L).symm
  have hmp : MeasurePreserving e (Measure.pi fun _ : TLink L L => haarSU2)
      (Measure.pi fun _ : Link L => haarSU2) :=
    measurePreserving_piCongrLeft (α := fun _ : Link L => SU2) (fun _ => haarSU2)
      (linkEquiv L).symm
  have he : ∀ U : TLink L L → SU2, e U = fun l : Link L => U (linkEquiv L l) := by
    intro U
    funext l
    have key := Equiv.piCongrLeft_apply_apply (fun _ : Link L => SU2) (linkEquiv L).symm U
      (linkEquiv L l)
    rw [Equiv.symm_apply_apply] at key
    exact key
  have h : ∀ U : TLink L L → SU2, Real.exp (-(action4 β U))
      = Real.exp (-(wilsonAction halfReTr β (e U))) := by
    intro U
    rw [action4_site, he U]
  rw [integral_congr_ae (ae_of_all _ h)]
  exact hmp.integral_comp' (fun V : Link L → SU2 => Real.exp (-(wilsonAction halfReTr β V)))

end Thm6

/-! ### Theorem 5, stage 1 : iterated kernels, open chain, cyclic integral = ∫∫ K² -/

section Thm5a

/-- composition of kernels on the slice space -/
noncomputable def kcomp (k₁ k₂ : SliceConfig L → SliceConfig L → ℝ) (x z : SliceConfig L) : ℝ :=
  ∫ y, k₁ x y * k₂ y z ∂(μSlice L)

def GoodK (k : SliceConfig L → SliceConfig L → ℝ) : Prop :=
  Measurable (Function.uncurry k) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |k x y| ≤ C

theorem integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using h x)

theorem GoodK.kcomp {k₁ k₂ : SliceConfig L → SliceConfig L → ℝ}
    (h₁ : GoodK k₁) (h₂ : GoodK k₂) : GoodK (kcomp k₁ k₂) := by
  obtain ⟨m₁, C₁, hC₁, b₁⟩ := h₁
  obtain ⟨m₂, C₂, hC₂, b₂⟩ := h₂
  refine ⟨?_, C₁ * C₂, mul_nonneg hC₁ hC₂, fun x z => ?_⟩
  · have a1 : Measurable fun q : (SliceConfig L × SliceConfig L) × SliceConfig L =>
        k₁ q.1.1 q.2 :=
      m₁.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have a2 : Measurable fun q : (SliceConfig L × SliceConfig L) × SliceConfig L =>
        k₂ q.2 q.1.2 :=
      m₂.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have hm : Measurable fun q : (SliceConfig L × SliceConfig L) × SliceConfig L =>
        k₁ q.1.1 q.2 * k₂ q.2 q.1.2 := a1.mul a2
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := μSlice L)).measurable
  · have h := norm_integral_le_of_norm_le_const (μ := μSlice L)
      (f := fun y => k₁ x y * k₂ y z) (C := C₁ * C₂)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (b₁ x y) (b₂ y z) (abs_nonneg _) hC₁)
    have h2 : (μSlice L).real Set.univ = 1 := by simp
    rw [h2, mul_one] at h
    rw [Real.norm_eq_abs] at h
    exact h

theorem goodK_kP (β : ℝ) : GoodK (kP L β) := ⟨kP_meas β, kP_bdd β⟩

set_option maxHeartbeats 1000000
attribute [local irreducible] kP kSlice gact

theorem measurable_kP_comp {α : Type*} [MeasurableSpace α] (β : ℝ)
    {f g : α → SliceConfig L} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => kP L β (f a) (g a) := by
  have hk : Measurable fun q : SliceConfig L × SliceConfig L => kP L β q.1 q.2 := kP_meas β
  exact Measurable.comp (g := fun q : SliceConfig L × SliceConfig L => kP L β q.1 q.2)
    (f := fun a => (f a, g a)) hk (hf.prodMk hg)

/-- `Kk β m` is the kernel of the `(m+1)`-st power: `Kk β 0 = kP`. -/
noncomputable def Kk (β : ℝ) (m : ℕ) : SliceConfig L → SliceConfig L → ℝ :=
  (kcomp (kP L β))^[m] (kP L β)

theorem Kk_zero (β : ℝ) : Kk (L := L) β 0 = kP L β := rfl

theorem Kk_succ (β : ℝ) (m : ℕ) : Kk (L := L) β (m + 1) = kcomp (kP L β) (Kk β m) :=
  Function.iterate_succ_apply' _ _ _

theorem goodK_Kk (β : ℝ) (m : ℕ) : GoodK (Kk (L := L) β m) := by
  induction m with
  | zero => exact goodK_kP β
  | succ m ih => rw [Kk_succ]; exact (goodK_kP β).kcomp ih

attribute [local irreducible] Kk

/-- semigroup law: `K_{a+b+2} = K_{a+1} ∘ K_{b+1}` -/
theorem Kk_add (β : ℝ) (a b : ℕ) (x z : SliceConfig L) :
    Kk β (a + b + 1) x z = ∫ y, Kk β a x y * Kk β b y z ∂(μSlice L) := by
  induction a generalizing x z with
  | zero =>
    rw [Nat.zero_add, Kk_zero]
    exact congrFun (congrFun (Kk_succ β b) x) z
  | succ a ih =>
    have e : a + 1 + b + 1 = (a + b + 1) + 1 := by omega
    rw [e, Kk_succ β (a + b + 1)]
    show (∫ w, kP L β x w * Kk β (a + b + 1) w z ∂(μSlice L)) = _
    have hA := goodK_Kk (L := L) β a
    have hB := goodK_Kk (L := L) β b
    have hP := goodK_kP (L := L) β
    obtain ⟨mA, CA, hCA, bA⟩ := hA
    obtain ⟨mB, CB, hCB, bB⟩ := hB
    obtain ⟨mP, CP, hCP, bP⟩ := hP
    -- rewrite inner Kk (a+b+1) by IH
    have h1 : ∀ w, kP L β x w * Kk β (a + b + 1) w z
        = ∫ y, kP L β x w * (Kk β a w y * Kk β b y z) ∂(μSlice L) := by
      intro w
      rw [ih w z, integral_const_mul]
    simp_rw [h1]
    -- Fubini swap: ∫ w ∫ y F(w,y) = ∫ y ∫ w F(w,y)
    have hF : Measurable fun q : SliceConfig L × SliceConfig L =>
        kP L β x q.1 * (Kk β a q.1 q.2 * Kk β b q.2 z) := by
      have c1 : Measurable fun q : SliceConfig L × SliceConfig L => kP L β x q.1 :=
        measurable_kP_comp β measurable_const measurable_fst
      have c2 : Measurable fun q : SliceConfig L × SliceConfig L => Kk β a q.1 q.2 := mA
      have c3 : Measurable fun q : SliceConfig L × SliceConfig L => Kk β b q.2 z :=
        mB.comp (measurable_snd.prodMk measurable_const)
      exact c1.mul (c2.mul c3)
    have hI : Integrable (Function.uncurry fun w y : SliceConfig L =>
        kP L β x w * (Kk β a w y * Kk β b y z)) ((μSlice L).prod (μSlice L)) :=
      integrable_of_bdd (C := CP * (CA * CB)) hF fun q => by
        show |kP L β x q.1 * (Kk β a q.1 q.2 * Kk β b q.2 z)| ≤ CP * (CA * CB)
        rw [abs_mul, abs_mul]
        exact mul_le_mul (bP _ _) (mul_le_mul (bA _ _) (bB _ _) (abs_nonneg _) hCA)
          (by positivity) hCP
    rw [integral_integral_swap hI]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    rw [Kk_succ β a]
    show _ = (∫ w, kP L β x w * Kk β a w y ∂(μSlice L)) * Kk β b y z
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    ring

theorem Kk_symm (β : ℝ) (m : ℕ) (x y : SliceConfig L) : Kk β m x y = Kk β m y x := by
  induction m generalizing x y with
  | zero =>
    rw [Kk_zero]
    exact kP_symm β x y
  | succ m ih =>
    have e1 : Kk β (m + 1) x y = ∫ w, kP L β x w * Kk β m w y ∂(μSlice L) :=
      congrFun (congrFun (Kk_succ β m) x) y
    have e2 : Kk β (m + 1) y x = ∫ w, Kk β m y w * kP L β w x ∂(μSlice L) := by
      rw [← Kk_zero (L := L) β]
      exact Kk_add (L := L) β m 0 y x
    rw [e1, e2]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show kP L β x w * Kk β m w y = Kk β m y w * kP L β w x
    rw [ih w y, kP_symm β w x, mul_comm]

/-! open chain and cyclic integral -/

noncomputable def chainP (β : ℝ) {M : ℕ} (y : Fin (M + 1) → SliceConfig L) : ℝ :=
  ∏ t : Fin M, kP L β (y t.castSucc) (y t.succ)

noncomputable def Cyc (β : ℝ) (M : ℕ) (k : SliceConfig L → SliceConfig L → ℝ) : ℝ :=
  ∫ y : Fin (M + 1) → SliceConfig L, chainP β y * k (y (Fin.last M)) (y 0)
    ∂(Measure.pi fun _ => μSlice L)

theorem chainP_meas (β : ℝ) (M : ℕ) : Measurable (chainP (L := L) β (M := M)) := by
  unfold chainP
  exact Finset.measurable_prod _ fun t _ =>
    measurable_kP_comp β (measurable_pi_apply _) (measurable_pi_apply _)

theorem chainP_bdd (β : ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin (M + 1) → SliceConfig L, |chainP β y| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := kP_bdd (L := L) β
  refine ⟨C ^ M, pow_nonneg hC0 M, fun y => ?_⟩
  unfold chainP
  rw [Finset.abs_prod]
  have key : ∀ u : Finset (Fin M),
      ∏ t ∈ u, |kP L β (y t.castSucc) (y t.succ)| ≤ C ^ u.card := by
    intro u
    classical
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hC _ _) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) hC0
  simpa using key Finset.univ

theorem integral_split_last (M : ℕ) (G : SliceConfig L × (Fin M → SliceConfig L) → ℝ) :
    ∫ x : Fin (M + 1) → SliceConfig L, G (x (Fin.last M), fun j => x j.castSucc)
      ∂(Measure.pi fun _ => μSlice L)
    = ∫ p, G p ∂((μSlice L).prod (Measure.pi fun _ : Fin M => μSlice L)) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) => μSlice L) (Fin.last M)
  have h1 : ∀ x : Fin (M + 1) → SliceConfig L,
      (MeasurableEquiv.piFinSuccAbove (fun _ => SliceConfig L) (Fin.last M)) x
        = (x (Fin.last M), fun j => x j.castSucc) := by
    intro x
    refine Prod.ext rfl (funext fun j => ?_)
    show x ((Fin.last M).succAbove j) = x j.castSucc
    rw [Fin.succAbove_last]
  have h2 := hmp.integral_comp' (g := G)
  rw [← h2]
  exact integral_congr_ae (ae_of_all _ fun x => congrArg G (h1 x).symm)

theorem integrand_split (β : ℝ) (M : ℕ) (k : SliceConfig L → SliceConfig L → ℝ)
    (x : Fin (M + 2) → SliceConfig L) :
    chainP β x * k (x (Fin.last (M + 1))) (x 0)
      = (chainP β (fun j : Fin (M + 1) => x j.castSucc)
          * kP L β (x (Fin.last M).castSucc) (x (Fin.last (M + 1))))
        * k (x (Fin.last (M + 1))) (x 0) := by
  unfold chainP
  rw [Fin.prod_univ_castSucc]
  have e1 : ∀ i : Fin M, x i.castSucc.succ = x i.succ.castSucc :=
    fun i => by rw [Fin.succ_castSucc]
  simp only [e1, Fin.succ_last] <;> rfl

theorem Cyc_succ (β : ℝ) (M : ℕ) {k : SliceConfig L → SliceConfig L → ℝ} (hk : GoodK k) :
    Cyc β (M + 1) k = Cyc β M (kcomp (kP L β) k) := by
  obtain ⟨mk, Ck, hCk, bk⟩ := hk
  obtain ⟨Cc, hCc, bc⟩ := chainP_bdd (L := L) β M
  obtain ⟨CP, hCP, bP⟩ := kP_bdd (L := L) β
  set G : SliceConfig L × (Fin (M + 1) → SliceConfig L) → ℝ := fun p =>
    (chainP β p.2 * kP L β (p.2 (Fin.last M)) p.1) * k p.1 (p.2 0) with hG
  have hGm : Measurable G := by
    have a1 : Measurable fun p : SliceConfig L × (Fin (M + 1) → SliceConfig L) => chainP β p.2 :=
      (chainP_meas β M).comp measurable_snd
    have a2 : Measurable fun p : SliceConfig L × (Fin (M + 1) → SliceConfig L) =>
        kP L β (p.2 (Fin.last M)) p.1 :=
      measurable_kP_comp β ((measurable_pi_apply _).comp measurable_snd) measurable_fst
    have a3 : Measurable fun p : SliceConfig L × (Fin (M + 1) → SliceConfig L) =>
        k p.1 (p.2 0) := by
      have hk' : Measurable fun q : SliceConfig L × SliceConfig L => k q.1 q.2 := mk
      exact Measurable.comp (g := fun q : SliceConfig L × SliceConfig L => k q.1 q.2)
        (f := fun p : SliceConfig L × (Fin (M + 1) → SliceConfig L) => (p.1, p.2 0)) hk'
        (measurable_fst.prodMk ((measurable_pi_apply (0 : Fin (M + 1))).comp measurable_snd))
    exact (a1.mul a2).mul a3
  have hGi : Integrable G ((μSlice L).prod (Measure.pi fun _ : Fin (M + 1) => μSlice L)) :=
    integrable_of_bdd (C := Cc * CP * Ck) hGm fun p => by
      show |(chainP β p.2 * kP L β (p.2 (Fin.last M)) p.1) * k p.1 (p.2 0)| ≤ _
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (bc _) (bP _ _) (abs_nonneg _) hCc) (bk _ _)
        (abs_nonneg _) (by positivity)
  unfold Cyc
  have h1 : ∀ x : Fin (M + 1 + 1) → SliceConfig L,
      chainP β x * k (x (Fin.last (M + 1))) (x 0)
        = G (x (Fin.last (M + 1)), fun j => x j.castSucc) := by
    intro x
    rw [integrand_split] <;> rfl
  rw [integral_congr_ae (ae_of_all _ h1), integral_split_last (M + 1) G,
    integral_prod_symm _ hGi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show (∫ ℓ, (chainP β y * kP L β (y (Fin.last M)) ℓ) * k ℓ (y 0) ∂(μSlice L))
    = chainP β y * kcomp (kP L β) k (y (Fin.last M)) (y 0)
  simp only [mul_assoc]
  rw [integral_const_mul] <;> rfl

theorem Cyc_eq (β : ℝ) (M : ℕ) :
    ∀ {k : SliceConfig L → SliceConfig L → ℝ}, GoodK k →
      Cyc β M k = ∫ x, ((kcomp (kP L β))^[M] k) x x ∂(μSlice L) := by
  induction M with
  | zero =>
    intro k hk
    unfold Cyc
    have h1 : ∀ y : Fin (0 + 1) → SliceConfig L,
        chainP β y * k (y (Fin.last 0)) (y 0)
          = (fun p : SliceConfig L × (Fin 0 → SliceConfig L) => k p.1 p.1)
              (y (Fin.last 0), fun j => y j.castSucc) := by
      intro y
      have : y 0 = y (Fin.last 0) := rfl
      simp [chainP, this]
    rw [integral_congr_ae (ae_of_all _ h1),
      integral_split_last 0 (fun p : SliceConfig L × (Fin 0 → SliceConfig L) => k p.1 p.1),
      integral_fun_fst (fun x => k x x)]
    simp
  | succ M ih =>
    intro k hk
    rw [Cyc_succ β M hk, ih ((goodK_kP β).kcomp hk), Function.iterate_succ_apply]

/-- trace identity at kernel level: `∫ K_{2n}(x,x) = ∫∫ K_n(x,y)²` (index shift: `Kk (n-1)`) -/
theorem trace_kernel (β : ℝ) (m : ℕ) :
    ∫ x, Kk β (m + m + 1) x x ∂(μSlice L)
      = ∫ x, ∫ y, (Kk β m x y) ^ 2 ∂(μSlice L) ∂(μSlice L) := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show Kk β (m + m + 1) x x = ∫ y, (Kk β m x y) ^ 2 ∂(μSlice L)
  rw [Kk_add]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show Kk β m x y * Kk β m y x = Kk β m x y ^ 2
  rw [Kk_symm β m y x, sq]

theorem Cyc_Kk (β : ℝ) (M : ℕ) :
    Cyc β M (kP L β) = ∫ x, Kk β M x x ∂(μSlice L) := by
  unfold Kk
  exact Cyc_eq β M (goodK_kP β)

end Thm5a

/-! ### Theorem 5, stage 2 : kernel of `Tphys^(m+1)`, Parseval, trace formula -/

section Thm5b

attribute [local irreducible] kP kSlice gact
attribute [local irreducible] Kk

theorem inner_Lp_eq (f g : Lp ℝ 2 (μSlice L)) :
    ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂(μSlice L) := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  first
    | (simp [mul_comm]; done)
    | (simp; ring)

theorem norm_sq_Lp (f : Lp ℝ 2 (μSlice L)) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂(μSlice L) := by
  rw [← real_inner_self_eq_norm_sq, inner_Lp_eq]
  exact integral_congr_ae (ae_of_all _ fun x => (sq (f x)).symm)

theorem measurable_kernel_apply {k : SliceConfig L → SliceConfig L → ℝ}
    (hk : Measurable (Function.uncurry k)) (f : Lp ℝ 2 (μSlice L)) :
    Measurable fun x => ∫ y, k x y * f y ∂(μSlice L) := by
  have hf : StronglyMeasurable (f : SliceConfig L → ℝ) := Lp.stronglyMeasurable f
  have h2 : Measurable fun q : SliceConfig L × SliceConfig L => (f : SliceConfig L → ℝ) q.2 :=
    Measurable.comp (g := (f : SliceConfig L → ℝ)) (f := Prod.snd) hf.measurable measurable_snd
  have h1 : Measurable fun q : SliceConfig L × SliceConfig L => k q.1 q.2 := hk
  have hm : Measurable fun q : SliceConfig L × SliceConfig L => k q.1 q.2 * f q.2 := h1.mul h2
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := μSlice L)).measurable

theorem kernel_apply_bound {k : SliceConfig L → SliceConfig L → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x y, |k x y| ≤ C) (f : Lp ℝ 2 (μSlice L)) (x : SliceConfig L) :
    |∫ y, k x y * f y ∂(μSlice L)| ≤ C * ‖f‖ := by
  have hf := lp_integrable (μSlice L) f
  calc |∫ y, k x y * f y ∂(μSlice L)| = ‖∫ y, k x y * f y ∂(μSlice L)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖k x y * f y‖ ∂(μSlice L) := norm_integral_le_integral_norm _
    _ ≤ ∫ y, C * ‖f y‖ ∂(μSlice L) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _)
          (hf.norm.const_mul C) (ae_of_all _ fun y => ?_)
        show ‖k x y * (f : SliceConfig L → ℝ) y‖ ≤ C * ‖(f : SliceConfig L → ℝ) y‖
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hC x y) (norm_nonneg _)
    _ = C * ∫ y, ‖f y‖ ∂(μSlice L) := integral_const_mul _ _
    _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_left (l1_le_norm (μSlice L) f) hC0

theorem integrable_kernel_mul_f {k : SliceConfig L → SliceConfig L → ℝ}
    (hk : Measurable (Function.uncurry k)) {C : ℝ} (hC : ∀ x y, |k x y| ≤ C)
    (f : Lp ℝ 2 (μSlice L)) :
    Integrable (fun z : SliceConfig L × SliceConfig L => k z.1 z.2 * f z.2)
      ((μSlice L).prod (μSlice L)) := by
  have hf := lp_integrable (μSlice L) f
  refine Integrable.mono' (((integrable_const (1 : ℝ)).mul_prod hf.norm).const_mul C) ?_
    (ae_of_all _ fun z => ?_)
  · exact hk.aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  · calc ‖k z.1 z.2 * f z.2‖ = |k z.1 z.2| * ‖f z.2‖ := by rw [norm_mul, Real.norm_eq_abs]
      _ ≤ C * (1 * ‖f z.2‖) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)

/-- (P1) a symmetric bounded kernel operator acts pointwise by integration -/
theorem kernelOp_ae {k : SliceConfig L → SliceConfig L → ℝ}
    (hk : Measurable (Function.uncurry k)) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |k x y| ≤ C)
    (hsym : ∀ x y, k x y = k y x)
    {T : Lp ℝ 2 (μSlice L) →L[ℝ] Lp ℝ 2 (μSlice L)} (hT : IsKernelOp (μSlice L) k T)
    (f : Lp ℝ 2 (μSlice L)) :
    (T f : SliceConfig L → ℝ) =ᵐ[μSlice L] fun x => ∫ y, k x y * f y ∂(μSlice L) := by
  have hmeas := measurable_kernel_apply hk f
  have hmem : MemLp (fun x => ∫ y, k x y * f y ∂(μSlice L)) 2 (μSlice L) :=
    MemLp.of_bound hmeas.aestronglyMeasurable (C * ‖f‖) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact kernel_apply_bound hC0 hC f x)
  obtain ⟨H, hH⟩ : ∃ H : Lp ℝ 2 (μSlice L),
      (H : SliceConfig L → ℝ) =ᵐ[μSlice L] fun x => ∫ y, k x y * f y ∂(μSlice L) :=
    ⟨hmem.toLp _, hmem.coeFn_toLp⟩
  have key : ∀ g : Lp ℝ 2 (μSlice L), ⟪T f, g⟫_ℝ = ⟪H, g⟫_ℝ := by
    intro g
    rw [hT f g, inner_Lp_eq]
    have e1 : ∫ z : SliceConfig L × SliceConfig L, f z.1 * k z.1 z.2 * g z.2
          ∂((μSlice L).prod (μSlice L))
        = ∫ b, ∫ a, f a * k a b * g b ∂(μSlice L) ∂(μSlice L) :=
      integral_prod_symm _ (kern_integrable (μSlice L) hk hC f g)
    rw [e1]
    refine integral_congr_ae ?_
    filter_upwards [hH] with b hb
    rw [hb, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    show f a * k a b * g b = k b a * f a * g b
    rw [hsym a b]; ring
  have hTH : T f = H := by
    first
      | exact ext_inner_right ℝ key
      | exact ext_inner_right key
  rw [hTH]
  exact hH

theorem kernel_fubini {k₁ k₂ : SliceConfig L → SliceConfig L → ℝ}
    (h₁ : GoodK k₁) (h₂ : GoodK k₂) (f : Lp ℝ 2 (μSlice L)) (x : SliceConfig L) :
    ∫ y, k₁ x y * (∫ w, k₂ y w * f w ∂(μSlice L)) ∂(μSlice L)
      = ∫ w, (∫ y, k₁ x y * k₂ y w ∂(μSlice L)) * f w ∂(μSlice L) := by
  obtain ⟨m₁, C₁, hC₁, b₁⟩ := h₁
  obtain ⟨m₂, C₂, hC₂, b₂⟩ := h₂
  have e1 : ∀ y, k₁ x y * (∫ w, k₂ y w * f w ∂(μSlice L))
      = ∫ w, k₁ x y * k₂ y w * f w ∂(μSlice L) := by
    intro y
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w => (mul_assoc _ _ _).symm)
  have e2 : ∫ y, k₁ x y * (∫ w, k₂ y w * f w ∂(μSlice L)) ∂(μSlice L)
      = ∫ y, ∫ w, k₁ x y * k₂ y w * f w ∂(μSlice L) ∂(μSlice L) :=
    integral_congr_ae (ae_of_all _ e1)
  have hk' : Measurable (Function.uncurry fun y w : SliceConfig L => k₁ x y * k₂ y w) := by
    have a1 : Measurable fun q : SliceConfig L × SliceConfig L => k₁ x q.1 :=
      Measurable.comp (g := Function.uncurry k₁) (f := fun q : SliceConfig L × SliceConfig L => (x, q.1))
        m₁ (measurable_const.prodMk measurable_fst)
    exact a1.mul m₂
  have hb : ∀ y w : SliceConfig L, |k₁ x y * k₂ y w| ≤ C₁ * C₂ := fun y w => by
    rw [abs_mul]; exact mul_le_mul (b₁ x y) (b₂ y w) (abs_nonneg _) hC₁
  have hI : Integrable (Function.uncurry fun y w : SliceConfig L => k₁ x y * k₂ y w * f w)
      ((μSlice L).prod (μSlice L)) :=
    integrable_kernel_mul_f hk' hb f
  rw [e2, integral_integral_swap hI]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show ∫ y, k₁ x y * k₂ y w * f w ∂(μSlice L) = (∫ y, k₁ x y * k₂ y w ∂(μSlice L)) * f w
  rw [integral_mul_const]

/-- the pointwise kernel of `Tphys^(m+1)` is `Kk β m` -/
theorem pow_ae (β : ℝ) (m : ℕ) (f : Lp ℝ 2 (μSlice L)) :
    (((Tphys L β) ^ (m + 1)) f : SliceConfig L → ℝ) =ᵐ[μSlice L]
      fun x => ∫ y, Kk β m x y * f y ∂(μSlice L) := by
  obtain ⟨hmeasP, CP, hCP0, hCP⟩ := goodK_kP (L := L) β
  induction m generalizing f with
  | zero =>
    rw [zero_add, pow_one, Kk_zero]
    exact kernelOp_ae hmeasP hCP0 hCP (kP_symm β) (Tphys_isKernelOp β) f
  | succ m ih =>
    have e : ((Tphys L β) ^ (m + 1 + 1)) f = Tphys L β (((Tphys L β) ^ (m + 1)) f) := by
      rw [pow_succ', ContinuousLinearMap.mul_apply]
    rw [e]
    have h1 := kernelOp_ae hmeasP hCP0 hCP (kP_symm β) (Tphys_isKernelOp β)
      (((Tphys L β) ^ (m + 1)) f)
    have h2 := ih f
    filter_upwards [h1] with x hx
    rw [hx]
    have h3 : ∫ y, kP L β x y * (((Tphys L β) ^ (m + 1)) f) y ∂(μSlice L)
        = ∫ y, kP L β x y * (∫ w, Kk β m y w * f w ∂(μSlice L)) ∂(μSlice L) := by
      refine integral_congr_ae ?_
      filter_upwards [h2] with y hy
      rw [hy]
    rw [h3, kernel_fubini (goodK_kP β) (goodK_Kk β m) f x, Kk_succ]
    rfl

theorem countable_of_hilbertBasis {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (μSlice L))) : Countable ι := by
  have hon := b.orthonormal
  have hdisj : (Set.univ : Set ι).PairwiseDisjoint fun i => Metric.ball (b i) (1 / 2) := by
    intro i _ j _ hij
    show Disjoint (Metric.ball (b i) (1 / 2)) (Metric.ball (b j) (1 / 2))
    rw [Set.disjoint_left]
    intro z hzi hzj
    have h1 : dist z (b i) < 1 / 2 := Metric.mem_ball.1 hzi
    have h2 : dist z (b j) < 1 / 2 := Metric.mem_ball.1 hzj
    have h3 := dist_triangle (b i) z (b j)
    rw [dist_comm (b i) z] at h3
    have h4 : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hon.1 i, hon.1 j, hon.2 hij]; norm_num
    have h5 : dist (b i) (b j) = ‖b i - b j‖ := dist_eq_norm _ _
    nlinarith [norm_nonneg (b i - b j)]
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  haveI : SecondCountableTopology (Lp ℝ 2 (μSlice L)) := MeasureTheory.Lp.SecondCountableTopology
  have hc := hdisj.countable_of_isOpen (fun i _ => Metric.isOpen_ball)
    (fun i _ => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  exact Set.countable_univ_iff.1 hc

theorem kernel_memLp (β : ℝ) (m : ℕ) (x : SliceConfig L) :
    MemLp (fun y => Kk β m x y) 2 (μSlice L) := by
  obtain ⟨hmeas, C, hC0, hC⟩ := goodK_Kk (L := L) β m
  have hm : Measurable fun y : SliceConfig L => Kk β m x y :=
    Measurable.comp (g := Function.uncurry (Kk β m)) (f := fun y : SliceConfig L => (x, y))
      hmeas (measurable_const.prodMk measurable_id)
  exact MemLp.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hC x y)

theorem parseval_row {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 (μSlice L)))
    (β : ℝ) (m : ℕ) (x : SliceConfig L) :
    HasSum (fun i => (∫ y, Kk β m x y * b i y ∂(μSlice L)) ^ 2)
      (∫ y, (Kk β m x y) ^ 2 ∂(μSlice L)) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Lp ℝ 2 (μSlice L),
      (Φ : SliceConfig L → ℝ) =ᵐ[μSlice L] fun y => Kk β m x y :=
    ⟨(kernel_memLp β m x).toLp _, (kernel_memLp β m x).coeFn_toLp⟩
  have hHS := b.hasSum_inner_mul_inner Φ Φ
  have hc : ∀ i, ⟪Φ, b i⟫_ℝ = ∫ y, Kk β m x y * b i y ∂(μSlice L) := fun i => by
    rw [inner_Lp_eq]
    refine integral_congr_ae ?_
    filter_upwards [hΦ] with y hy
    rw [hy]
  have h1 : ∀ i, ⟪Φ, b i⟫_ℝ * ⟪b i, Φ⟫_ℝ = (∫ y, Kk β m x y * b i y ∂(μSlice L)) ^ 2 :=
    fun i => by rw [real_inner_comm Φ (b i), hc i, sq]
  have h2 : ⟪Φ, Φ⟫_ℝ = ∫ y, (Kk β m x y) ^ 2 ∂(μSlice L) := by
    rw [inner_Lp_eq]
    refine integral_congr_ae ?_
    filter_upwards [hΦ] with y hy
    rw [hy, sq]
  simpa only [h1, h2] using hHS

theorem rowsq_integrable (β : ℝ) (m : ℕ) :
    Integrable (fun x => ∫ y, (Kk β m x y) ^ 2 ∂(μSlice L)) (μSlice L) := by
  obtain ⟨hmeas, C, hC0, hC⟩ := goodK_Kk (L := L) β m
  have h0 : Measurable fun q : SliceConfig L × SliceConfig L => Kk β m q.1 q.2 := hmeas
  have hm : Measurable fun q : SliceConfig L × SliceConfig L => (Kk β m q.1 q.2) ^ 2 :=
    h0.pow_const 2
  have hmx : Measurable fun x => ∫ y, (Kk β m x y) ^ 2 ∂(μSlice L) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := μSlice L)).measurable
  refine integrable_of_bdd (C := C ^ 2) hmx fun x => ?_
  have h := norm_integral_le_of_norm_le_const (μ := μSlice L)
    (f := fun y => (Kk β m x y) ^ 2) (C := C ^ 2)
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_pow]
      have := hC x y
      gcongr)
  have h2 : (μSlice L).real Set.univ = 1 := by simp
  rw [h2, mul_one] at h
  simpa [Real.norm_eq_abs] using h

theorem trace_sum (β : ℝ) (m : ℕ) {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 (μSlice L))) :
    Summable (fun i => ‖((Tphys L β) ^ (m + 1)) (b i)‖ ^ 2) ∧
    ∑' i, ‖((Tphys L β) ^ (m + 1)) (b i)‖ ^ 2
      = ∫ x, ∫ y, (Kk β m x y) ^ 2 ∂(μSlice L) ∂(μSlice L) := by
  haveI : Countable ι := countable_of_hilbertBasis b
  obtain ⟨F, hFx⟩ : ∃ F : ι → SliceConfig L → ℝ, ∀ i x,
      F i x = ((((Tphys L β) ^ (m + 1)) (b i) : SliceConfig L → ℝ) x) ^ 2 :=
    ⟨fun i x => ((((Tphys L β) ^ (m + 1)) (b i) : SliceConfig L → ℝ) x) ^ 2, fun _ _ => rfl⟩
  have hFeq : ∀ i, F i = fun x => ((((Tphys L β) ^ (m + 1)) (b i) : SliceConfig L → ℝ) x) ^ 2 :=
    fun i => funext (hFx i)
  have hFi : ∀ i, Integrable (F i) (μSlice L) := fun i => by
    rw [hFeq i]; exact (Lp.memLp _).integrable_sq
  have hFn : ∀ i, ∫ x, F i x ∂(μSlice L) = ‖((Tphys L β) ^ (m + 1)) (b i)‖ ^ 2 := fun i => by
    rw [hFeq i]; exact (norm_sq_Lp _).symm
  have hae : ∀ᵐ x ∂(μSlice L),
      HasSum (fun i => F i x) (∫ y, (Kk β m x y) ^ 2 ∂(μSlice L)) := by
    have h1 : ∀ᵐ x ∂(μSlice L), ∀ i,
        (((Tphys L β) ^ (m + 1)) (b i) : SliceConfig L → ℝ) x
          = ∫ y, Kk β m x y * b i y ∂(μSlice L) :=
      ae_all_iff.2 fun i => pow_ae β m (b i)
    filter_upwards [h1] with x hx
    have := parseval_row b β m x
    simp only [hFx, hx]
    exact this
  have hrow := rowsq_integrable (L := L) β m
  have hsum : ∀ u : Finset ι, ∑ i ∈ u, ‖((Tphys L β) ^ (m + 1)) (b i)‖ ^ 2
      ≤ ∫ x, ∫ y, (Kk β m x y) ^ 2 ∂(μSlice L) ∂(μSlice L) := by
    intro u
    calc ∑ i ∈ u, ‖((Tphys L β) ^ (m + 1)) (b i)‖ ^ 2
        = ∑ i ∈ u, ∫ x, F i x ∂(μSlice L) := Finset.sum_congr rfl fun i _ => (hFn i).symm
      _ = ∫ x, ∑ i ∈ u, F i x ∂(μSlice L) := (integral_finsetSum u fun i _ => hFi i).symm
      _ ≤ ∫ x, ∫ y, (Kk β m x y) ^ 2 ∂(μSlice L) ∂(μSlice L) := by
          refine integral_mono_ae (integrable_finsetSum u fun i _ => hFi i) hrow ?_
          filter_upwards [hae] with x hx
          exact sum_le_hasSum u (fun i _ => by rw [hFx]; exact sq_nonneg _) hx
  have hsumm : Summable (fun i => ‖((Tphys L β) ^ (m + 1)) (b i)‖ ^ 2) :=
    summable_of_sum_le (fun i => sq_nonneg _) hsum
  refine ⟨hsumm, le_antisymm (Real.tsum_le_of_sum_le (fun i => sq_nonneg _) hsum) ?_⟩
  have hnorm : Summable fun i => ∫ a, ‖F i a‖ ∂(μSlice L) := by
    refine hsumm.congr fun i => ?_
    rw [← hFn i]
    exact integral_congr_ae (ae_of_all _ fun a =>
      (Real.norm_of_nonneg (by rw [hFx]; exact sq_nonneg _)).symm)
  have h3 := integral_tsum_of_summable_integral_norm hFi hnorm
  have h4 : ∫ x, ∑' i, F i x ∂(μSlice L)
      = ∫ x, ∫ y, (Kk β m x y) ^ 2 ∂(μSlice L) ∂(μSlice L) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    exact hx.tsum_eq
  calc ∫ x, ∫ y, (Kk β m x y) ^ 2 ∂(μSlice L) ∂(μSlice L)
      = ∫ x, ∑' i, F i x ∂(μSlice L) := h4.symm
    _ = ∑' i, ∫ x, F i x ∂(μSlice L) := h3.symm
    _ = ∑' i, ‖((Tphys L β) ^ (m + 1)) (b i)‖ ^ 2 := tsum_congr hFn
    _ ≤ ∑' i, ‖((Tphys L β) ^ (m + 1)) (b i)‖ ^ 2 := le_rfl

theorem Z4_eq_Kk (β : ℝ) (N : ℕ) [NeZero N] (M : ℕ) (hM : N = M + 1) :
    Z4 L N β = Real.exp (-(3 * β * (N : ℝ) * (L : ℝ) ^ 3)) * ∫ x, Kk β M x x ∂(μSlice L) := by
  subst hM
  rw [Z4_eq_cyclic, ← Cyc_Kk]
  congr 1
  unfold Cyc
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  show ∏ t : Fin (M + 1), kP L β (u t) (u (t + 1))
    = chainP β u * kP L β (u (Fin.last M)) (u 0)
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.coeSucc_eq_succ, Fin.last_add_one] <;> rfl

theorem Z4_eq_trace (β : ℝ) (n : ℕ) (hn : 1 ≤ n) [NeZero (2 * n)]
    {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 (μSlice L))) :
    Summable (fun i => ‖((Tphys L β) ^ n) (b i)‖ ^ 2) ∧
    Z4 L (2 * n) β = Real.exp (-(6 * β * (n : ℝ) * (L : ℝ) ^ 3)) *
      ∑' i, ‖((Tphys L β) ^ n) (b i)‖ ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hs, he⟩ := trace_sum β m b
  refine ⟨hs, ?_⟩
  have hcast : (3 * β * ((2 * (m + 1) : ℕ) : ℝ) * (L : ℝ) ^ 3)
      = 6 * β * ((m + 1 : ℕ) : ℝ) * (L : ℝ) ^ 3 := by
    push_cast; ring
  rw [Z4_eq_Kk β (2 * (m + 1)) (m + m + 1) (by omega), he, trace_kernel β m, hcast]

end Thm5b

#print axioms boltz4_factor
#print axioms Z4_eq_slices
#print axioms Z4_eq_cyclic

#print axioms Tphys_isKernelOp
#print axioms Z4_eq_Z
#print axioms Cyc_Kk
#print axioms trace_kernel
#print axioms Kk_symm
#print axioms kernelOp_ae
#print axioms pow_ae
#print axioms countable_of_hilbertBasis
#print axioms trace_sum
#print axioms Z4_eq_Kk
#print axioms Z4_eq_trace

end YM
