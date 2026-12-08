import Mathlib
import YmProof.N2.YM_Slab
import YmProof.SUN.YM_Confinement

/-!
# Area law for `SU(N)`, `N ≥ 3`, when `24 β < N²`, for rectangles of width `≥ R0`

Condition on all spatial links.  The time links of different time layers are then independent,
and each layer is the slab model of `YM_Slab`.  The Wilson loop factorises over the layers into
two-point functions at distance `R`.  (Durhuus–Fröhlich; Cao–Nissim–Sheffield.)
-/

open MeasureTheory Matrix
open scoped Matrix.Norms.Frobenius

set_option maxHeartbeats 1000000

namespace YMN.Area
variable [Rank]
open YM.Step

/-! ## expansion of an ordered product of matrices -/

section Paths
variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommSemiring R]

theorem prod_entry (T : ℕ) (M : ℕ → Matrix n n R) (a b : n) :
    ((List.range T).map M).prod a b
      = ∑ p : Fin T → n,
          (if (Fin.cons a p : Fin (T + 1) → n) (Fin.last T) = b then (1 : R) else 0)
            * ∏ i : Fin T, M i.val ((Fin.cons a p : Fin (T + 1) → n) i.castSucc) (p i) := by
  induction T generalizing M a with
  | zero =>
    simp [Matrix.one_apply]
  | succ T ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, Matrix.mul_apply,
      ← (Fin.consEquiv (fun _ : Fin (T + 1) => n)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih (M ∘ Nat.succ) c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e : (Fin.consEquiv (fun _ : Fin (T + 1) => n)) (c, p) = Fin.cons c p := rfl
    have l : (Fin.cons a (Fin.cons c p : Fin (T + 1) → n) : Fin (T + 2) → n) (Fin.last (T + 1))
        = (Fin.cons c p : Fin (T + 1) → n) (Fin.last T) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    rw [e, l, Fin.prod_univ_succ (n := T)]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.val_zero, Fin.val_succ,
      Fin.castSucc_succ, Fin.cons_succ, Function.comp_apply, Nat.succ_eq_add_one]
    ring

end Paths

/-! ## splitting the links into spatial and temporal ones -/

variable {L N : ℕ} [NeZero L] [NeZero N]

abbrev SpCfg (L N : ℕ) [Rank] := Fin N → (N2.Site L × Fin 3 → SUc)
abbrev TmCfg (L N : ℕ) [Rank] := Fin N → (N2.Site L → SUc)

noncomputable def μV (L N : ℕ) [NeZero L] [NeZero N] : Measure (SpCfg L N) :=
  Measure.pi fun _ => Measure.pi fun _ => haarSU3

noncomputable def μQ (L N : ℕ) [NeZero L] [NeZero N] : Measure (TmCfg L N) :=
  Measure.pi fun _ => Measure.pi fun _ => haarSU3

instance : IsProbabilityMeasure (μV L N) := by unfold μV; infer_instance
instance : IsProbabilityMeasure (μQ L N) := by unfold μQ; infer_instance

def glue (z : SpCfg L N × TmCfg L N) : TLink L N → SUc := fun k =>
  Fin.cases (motive := fun _ => SUc) (z.2 k.1.1 k.1.2) (fun i => z.1 k.1.1 (k.1.2, i)) k.2

theorem glue_zero (z : SpCfg L N × TmCfg L N) (t : Fin N) (x : N2.Site L) :
    glue z ((t, x), 0) = z.2 t x := rfl

theorem glue_succ (z : SpCfg L N × TmCfg L N) (t : Fin N) (x : N2.Site L) (i : Fin 3) :
    glue z ((t, x), i.succ) = z.1 t (x, i) := rfl

theorem continuous_glue : Continuous (glue (L := L) (N := N)) := by
  refine continuous_pi fun k => ?_
  obtain ⟨⟨t, x⟩, μ⟩ := k
  induction μ using Fin.cases with
  | zero =>
    exact (continuous_apply x).comp ((continuous_apply t).comp continuous_snd)
  | succ i =>
    exact (continuous_apply (x, i)).comp ((continuous_apply t).comp continuous_fst)

theorem map_glue :
    Measure.map (glue (L := L) (N := N)) ((μV L N).prod (μQ L N))
      = Measure.pi fun _ : TLink L N => haarSU3 := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply continuous_glue.measurable (MeasurableSet.univ_pi hs)]
  have e : glue (L := L) (N := N) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi fun t => Set.univ.pi fun p : N2.Site L × Fin 3 => s ((t, p.1), p.2.succ))
        ×ˢ (Set.univ.pi fun t => Set.univ.pi fun x : N2.Site L => s ((t, x), 0)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun t p => h ((t, p.1), p.2.succ), fun t x => h ((t, x), 0)⟩
    · rintro ⟨h1, h2⟩ ⟨⟨t, x⟩, μ⟩
      induction μ using Fin.cases with
      | zero => exact h2 t x
      | succ i => exact h1 t (x, i)
  rw [e, Measure.prod_prod]
  unfold μV μQ
  simp only [Measure.pi_pi]
  simp only [Fintype.prod_prod_type, Fin.prod_univ_succ (n := 3), Finset.prod_mul_distrib]
  rw [mul_comm]

theorem integral_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (TLink L N → SUc) → E) (hF : Continuous F) :
    ∫ U, F U ∂(Measure.pi fun _ : TLink L N => haarSU3)
      = ∫ V, ∫ Q, F (glue (V, Q)) ∂(μQ L N) ∂(μV L N) := by
  have hFg : Continuous fun z : SpCfg L N × TmCfg L N => F (glue z) := hF.comp continuous_glue
  have hi : Integrable (fun z => F (glue z)) ((μV L N).prod (μQ L N)) :=
    hFg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← map_glue, integral_map continuous_glue.measurable.aemeasurable
    hF.aestronglyMeasurable, integral_prod _ hi]

/-! ## the action, layer by layer -/

/-- the slab model of time layer `t`, with the spatial links frozen -/
noncomputable def layer (hL : 2 ≤ L) (V : SpCfg L N) (t : Fin N) :
    N2.Slab (N2.Site L) (N2.Site L × Fin 3) :=
  N2.torus hL (fun p => (V (t + 1) p : Mt)) (fun p => (V t p : Mt)ᴴ)
    (fun p => (isSU_val _).1) (fun p => N2.unit_H (isSU_val _).1)

noncomputable def spat (β : ℝ) (V : SpCfg L N) : ℝ :=
  -β * ∑ t : Fin N, ∑ x : N2.Site L,
    ((∑ _i : Fin 3, (1 : ℝ))
      + ∑ i : Fin 3, ∑ j : Fin 3,
          if i < j then
            1 - nReTr (V t (x, i) * V t (N2.shift x i, j) * (V t (N2.shift x j, i))⁻¹
              * (V t (x, j))⁻¹)
          else 0)

theorem temporal (hL : 2 ≤ L) (V : SpCfg L N) (Q : TmCfg L N) (t : Fin N) (x : N2.Site L)
    (i : Fin 3) :
    nReTr (tplaq (glue (V, Q)) (t, x) 0 i.succ)
      = N2.term (layer hL V t) (Q t) (x, i) / Rank.n := rfl

theorem wilson_split (hL : 2 ≤ L) (β : ℝ) (V : SpCfg L N) (Q : TmCfg L N) :
    Wil.wilsonH β (glue (V, Q))
      = spat β V + ∑ t : Fin N, N2.slabH (layer hL V t) β (Q t) := by
  have site : ∀ (t : Fin N) (x : N2.Site L),
      (∑ μ : Fin 4, ∑ ν : Fin 4,
          if μ < ν then 1 - nReTr (tplaq (glue (V, Q)) (t, x) μ ν) else 0)
        = ((∑ _i : Fin 3, (1 : ℝ))
            + ∑ i : Fin 3, ∑ j : Fin 3,
              if i < j then
                1 - nReTr (V t (x, i) * V t (N2.shift x i, j) * (V t (N2.shift x j, i))⁻¹
                  * (V t (x, j))⁻¹)
              else 0)
          - ∑ i : Fin 3, N2.term (layer hL V t) (Q t) (x, i) / Rank.n := by
    intro t x
    have z : ∀ ν : Fin 4, ¬ (ν < 0) := fun ν => Fin.not_lt_zero ν
    rw [Fin.sum_univ_succ (n := 3)]
    have first : (∑ ν : Fin 4,
          if (0 : Fin 4) < ν then 1 - nReTr (tplaq (glue (V, Q)) (t, x) 0 ν) else 0)
        = ∑ i : Fin 3, (1 - N2.term (layer hL V t) (Q t) (x, i) / Rank.n) := by
      rw [Fin.sum_univ_succ (n := 3), if_neg (z 0), zero_add]
      exact Finset.sum_congr rfl fun i _ => by
        rw [if_pos (Fin.succ_pos i), temporal hL]
    have rest : (∑ i : Fin 3, ∑ ν : Fin 4,
          if i.succ < ν then 1 - nReTr (tplaq (glue (V, Q)) (t, x) i.succ ν) else 0)
        = ∑ i : Fin 3, ∑ j : Fin 3,
          if i < j then
            1 - nReTr (V t (x, i) * V t (N2.shift x i, j) * (V t (N2.shift x j, i))⁻¹
              * (V t (x, j))⁻¹)
          else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ (n := 3), if_neg (z _), zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i < j
      · rw [if_pos h, if_pos (Fin.succ_lt_succ_iff.2 h)]
        rfl
      · rw [if_neg h, if_neg (fun h' => h (Fin.succ_lt_succ_iff.1 h'))]
    rw [first, rest, Finset.sum_sub_distrib]
    ring
  have slab : ∀ t : Fin N, N2.slabH (layer hL V t) β (Q t)
      = β * ∑ x : N2.Site L, ∑ i : Fin 3, N2.term (layer hL V t) (Q t) (x, i) / Rank.n := by
    intro t
    unfold N2.slabH
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_div]
    ring
  unfold Wil.wilsonH action4 spat
  rw [Fintype.sum_prod_type]
  simp only [site, slab, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-! ## the loop -/

section Loop
variable {l m : ℕ}

/-- time `t₀ + i`, with the cyclic arithmetic used by `Confinement` -/
def tm (t₀ : Fin (m + 1)) (i : ℕ) : Fin (m + 1) :=
  (show ZMod (m + 1) from t₀) + (i : ZMod (m + 1))

def endpt (x : Fin 3 → Fin (l + 1)) (μ : Fin 3) (R : ℕ) : Fin 3 → Fin (l + 1) :=
  (show Confinement.Space 3 (l + 1) from x) + (R : ZMod (l + 1)) • Confinement.e μ

/-- spatial side of the rectangle at time `t` -/
noncomputable def side (V : SpCfg (l + 1) (m + 1)) (x : Fin 3 → Fin (l + 1)) (t : Fin (m + 1))
    (μ : Fin 3) (R : ℕ) : SUc :=
  ((List.range R).map fun j : ℕ => V t (endpt x μ j, μ)).prod

/-- the temporal side of the rectangle above the spatial site `y` -/
noncomputable def tline (Q : TmCfg (l + 1) (m + 1)) (y : Fin 3 → Fin (l + 1)) (t₀ : Fin (m + 1))
    (T : ℕ) : SUc :=
  ((List.range T).map fun i : ℕ => Q (tm t₀ i) y).prod

theorem rect_glue (V : SpCfg (l + 1) (m + 1)) (Q : TmCfg (l + 1) (m + 1))
    (x : Fin 3 → Fin (l + 1)) (t₀ : Fin (m + 1)) (μ : Fin 3) (R T : ℕ) :
    Confinement.rectangle (Bridge.Φ (glue (V, Q))) x t₀ μ R T
      = tline Q x t₀ T * side V x (tm t₀ T) μ R
        * (tline Q (endpt x μ R) t₀ T)⁻¹ * (side V x t₀ μ R)⁻¹ := rfl

theorem coe_list_prod (T : ℕ) (f : ℕ → SUc) :
    ((((List.range T).map f).prod : SUc) : Mt) = ((List.range T).map fun i => (f i : Mt)).prod := by
  have := map_list_prod (Matrix.specialUnitaryGroup (Fin Rank.n) ℂ).subtype ((List.range T).map f)
  rw [List.map_map] at this
  exact this

/-- trace of the loop in matrix entries -/
theorem trace_loop (P H1 P' H0 : SUc) :
    trace ((P * H1 * P'⁻¹ * H0⁻¹ : SUc) : Mt)
      = ∑ a, ∑ b, ∑ c, ∑ d, (H1 : Mt) b c * star ((H0 : Mt) a d)
          * ((P : Mt) a b * star ((P' : Mt) d c)) := by
  have e : ((P * H1 * P'⁻¹ * H0⁻¹ : SUc) : Mt)
      = (P : Mt) * (H1 : Mt) * (P' : Mt)ᴴ * (H0 : Mt)ᴴ := rfl
  rw [e]
  unfold trace
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  -- indices are summed in the order d, c, b
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

end Loop

/-! ## one layer -/

section Layers
variable {l m : ℕ}

noncomputable def wl (hL : 2 ≤ l + 1) (β : ℝ) (V : SpCfg (l + 1) (m + 1)) (t : Fin (m + 1))
    (q : N2.Site (l + 1) → SUc) : ℝ :=
  Real.exp (N2.slabH (layer hL V t) β q)

noncomputable def Zl (hL : 2 ≤ l + 1) (β : ℝ) (V : SpCfg (l + 1) (m + 1)) (t : Fin (m + 1)) : ℝ :=
  ∫ q, wl hL β V t q ∂(Measure.pi fun _ : N2.Site (l + 1) => haarSU3)

theorem cont_slabH {ι E : Type*} [Fintype ι] [Fintype E] (S : N2.Slab ι E) (β : ℝ) :
    Continuous (N2.slabH S β) := by
  unfold N2.slabH N2.term
  refine continuous_const.mul (continuous_finsetSum _ fun e _ => ?_)
  refine Complex.continuous_re.comp (Continuous.matrix_trace ?_)
  exact (((continuous_subtype_val.comp (continuous_apply _)).matrix_mul continuous_const).matrix_mul
    (continuous_subtype_val.comp (continuous_apply _)).matrix_conjTranspose).matrix_mul
    continuous_const

theorem cont_wl (hL : 2 ≤ l + 1) (β : ℝ) (V : SpCfg (l + 1) (m + 1)) (t : Fin (m + 1)) :
    Continuous (wl hL β V t) :=
  Real.continuous_exp.comp (cont_slabH _ β)

theorem integ {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] [SecondCountableTopologyEither X E]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Zl_pos (hL : 2 ≤ l + 1) (β : ℝ) (V : SpCfg (l + 1) (m + 1)) (t : Fin (m + 1)) :
    0 < Zl hL β V t :=
  integral_exp_pos (integ (cont_wl hL β V t))

noncomputable def pair (x y : N2.Site (l + 1)) (a b c d : Fin Rank.n)
    (q : N2.Site (l + 1) → SUc) : ℂ :=
  (q x).1 a b * star ((q y).1 c d)

theorem cont_entry (x : N2.Site (l + 1)) (a b : Fin Rank.n) :
    Continuous fun q : N2.Site (l + 1) → SUc => (q x).1 a b :=
  (continuous_subtype_val.comp (continuous_apply x)).matrix_elem a b

theorem cont_pair (x y : N2.Site (l + 1)) (a b c d : Fin Rank.n) :
    Continuous (pair x y a b c d) :=
  (cont_entry x a b).mul (cont_entry y c d).star

/-- the two point bound of the slab model, for one frozen layer, as a complex number -/
def TwoPt (β C ρ : ℝ) (hL : 2 ≤ l + 1) : Prop :=
  ∀ (V : SpCfg (l + 1) (m + 1)) (t : Fin (m + 1)) (x y : N2.Site (l + 1)) (a b : Fin Rank.n)
    (a' b' : Fin Rank.n) (φ ψ : ℂ →L[ℝ] ℝ), (∀ w, |φ w| ≤ ‖w‖) → (∀ w, |ψ w| ≤ ‖w‖) →
      |YMN.Dob.mu haarSU3 (N2.slabH (layer hL V t) β)
          (fun q => φ ((q x).1 a b) * ψ ((q y).1 a' b'))| ≤ C * ρ ^ (N2.tdist x y)

theorem pair_bound {β C ρ : ℝ} {hL : 2 ≤ l + 1} (h2 : TwoPt (m := m) β C ρ hL)
    (V : SpCfg (l + 1) (m + 1)) (t : Fin (m + 1)) (x y : N2.Site (l + 1))
    (a b c d : Fin Rank.n) :
    ‖∫ q, pair x y a b c d q * (wl hL β V t q : ℂ)
        ∂(Measure.pi fun _ : N2.Site (l + 1) => haarSU3)‖
      ≤ 4 * C * ρ ^ (N2.tdist x y) * Zl hL β V t := by
  set μ := (Measure.pi fun _ : N2.Site (l + 1) => (haarSU3 : Measure SUc)) with hμ
  have Z0 := Zl_pos hL β V t
  have hr : ∀ w : ℂ, |Complex.reCLM w| ≤ ‖w‖ := fun w => Complex.abs_re_le_norm w
  have hi : ∀ w : ℂ, |Complex.imCLM w| ≤ ‖w‖ := fun w => Complex.abs_im_le_norm w
  have each : ∀ (φ ψ : ℂ →L[ℝ] ℝ), (∀ w, |φ w| ≤ ‖w‖) → (∀ w, |ψ w| ≤ ‖w‖) →
      |∫ q, φ ((q x).1 a b) * ψ ((q y).1 c d) * wl hL β V t q ∂μ|
        ≤ C * ρ ^ (N2.tdist x y) * Zl hL β V t := by
    intro φ ψ hφ hψ
    have h := h2 V t x y a b c d φ ψ hφ hψ
    have e : YMN.Dob.mu haarSU3 (N2.slabH (layer hL V t) β)
          (fun q => φ ((q x).1 a b) * ψ ((q y).1 c d))
        = (∫ q, φ ((q x).1 a b) * ψ ((q y).1 c d) * wl hL β V t q ∂μ) / Zl hL β V t := rfl
    rw [e, abs_div, abs_of_pos Z0, div_le_iff₀ Z0] at h
    exact h
  have ci : ∀ (φ ψ : ℂ →L[ℝ] ℝ),
      Integrable (fun q => φ ((q x).1 a b) * ψ ((q y).1 c d) * wl hL β V t q) μ := fun φ ψ =>
    integ (((φ.continuous.comp (cont_entry x a b)).mul
      (ψ.continuous.comp (cont_entry y c d))).mul (cont_wl hL β V t))
  have cz : Integrable (fun q => pair x y a b c d q * (wl hL β V t q : ℂ)) μ :=
    integ ((cont_pair x y a b c d).mul (Complex.continuous_ofReal.comp (cont_wl hL β V t)))
  set z := ∫ q, pair x y a b c d q * (wl hL β V t q : ℂ) ∂μ with hz
  have re : z.re = (∫ q, Complex.reCLM ((q x).1 a b) * Complex.reCLM ((q y).1 c d)
        * wl hL β V t q ∂μ)
      + ∫ q, Complex.imCLM ((q x).1 a b) * Complex.imCLM ((q y).1 c d) * wl hL β V t q ∂μ := by
    rw [← integral_add (ci _ _) (ci _ _), hz, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm cz]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [pair, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have im : z.im = (∫ q, Complex.imCLM ((q x).1 a b) * Complex.reCLM ((q y).1 c d)
        * wl hL β V t q ∂μ)
      - ∫ q, Complex.reCLM ((q x).1 a b) * Complex.imCLM ((q y).1 c d) * wl hL β V t q ∂μ := by
    rw [← integral_sub (ci _ _) (ci _ _), hz, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm cz]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [pair, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  have h1 := each _ _ hr hr
  have h2' := each _ _ hi hi
  have h3 := each _ _ hi hr
  have h4 := each _ _ hr hi
  have A : |z.re| ≤ 2 * (C * ρ ^ (N2.tdist x y) * Zl hL β V t) := by
    rw [re]; exact (abs_add_le _ _).trans (by linarith)
  have B : |z.im| ≤ 2 * (C * ρ ^ (N2.tdist x y) * Zl hL β V t) := by
    rw [im]; exact (abs_sub _ _).trans (by linarith)
  calc |z.re| + |z.im| ≤ 4 * (C * ρ ^ (N2.tdist x y) * Zl hL β V t) := by linarith
    _ = 4 * C * ρ ^ (N2.tdist x y) * Zl hL β V t := by ring

/-! ## all layers -/

theorem tm_inj (t₀ : Fin (m + 1)) {T : ℕ} (hT : T ≤ m + 1) :
    Function.Injective fun i : Fin T => tm t₀ i.val := by
  intro i j h
  have h' : ((i.val : ℕ) : ZMod (m + 1)) = ((j.val : ℕ) : ZMod (m + 1)) :=
    add_left_cancel (a := (show ZMod (m + 1) from t₀)) h
  have v := congrArg ZMod.val h'
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hT),
    Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hT)] at v
  exact Fin.ext v

theorem layers_bound (hL : 2 ≤ l + 1) (β : ℝ) (V : SpCfg (l + 1) (m + 1)) (t₀ : Fin (m + 1))
    {T : ℕ} (hT : T ≤ m + 1) (g : Fin T → (N2.Site (l + 1) → SUc) → ℂ) {B : ℝ}
    (hg : ∀ i, ‖∫ q, g i q * (wl hL β V (tm t₀ i.val) q : ℂ)
        ∂(Measure.pi fun _ : N2.Site (l + 1) => haarSU3)‖ ≤ B * Zl hL β V (tm t₀ i.val)) :
    ‖∫ Q, (∏ i, g i (Q (tm t₀ i.val))) * ∏ t, (wl hL β V t (Q t) : ℂ) ∂(μQ (l + 1) (m + 1))‖
      ≤ B ^ T * ∏ t, Zl hL β V t := by
  set τ : Fin T → Fin (m + 1) := fun i => tm t₀ i.val with hτ
  have inj : Function.Injective τ := tm_inj t₀ hT
  set h : Fin (m + 1) → (N2.Site (l + 1) → SUc) → ℂ := fun t q =>
    (∏ i ∈ Finset.univ.filter (fun i => τ i = t), g i q) * (wl hL β V t q : ℂ) with hh
  have e : ∀ Q : TmCfg (l + 1) (m + 1),
      (∏ i, g i (Q (τ i))) * ∏ t, (wl hL β V t (Q t) : ℂ) = ∏ t, h t (Q t) := by
    intro Q
    simp only [hh, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_fiberwise Finset.univ τ (fun i => g i (Q (τ i)))]
    refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  have fub : ∫ Q, ∏ t, h t (Q t) ∂(μQ (l + 1) (m + 1))
      = ∏ t, ∫ q, h t q ∂(Measure.pi fun _ : N2.Site (l + 1) => haarSU3) :=
    integral_fintype_prod_eq_prod h
  have each : ∀ t, ‖∫ q, h t q ∂(Measure.pi fun _ : N2.Site (l + 1) => haarSU3)‖
      ≤ (if t ∈ Finset.univ.image τ then B else 1) * Zl hL β V t := by
    intro t
    by_cases ht : t ∈ Finset.univ.image τ
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.1 ht
      have f : Finset.univ.filter (fun j => τ j = t) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hj => inj (hj.trans hi.symm), fun hj => hj ▸ hi⟩
      rw [if_pos ht]
      simp only [hh, f, Finset.prod_singleton]
      rw [← hi]
      exact hg i
    · have f : Finset.univ.filter (fun j => τ j = t) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun j _ hj => ht ?_
        exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
      rw [if_neg ht, one_mul]
      simp only [hh, f, Finset.prod_empty, one_mul]
      rw [integral_complex_ofReal, Complex.norm_real]
      exact le_of_eq (Real.norm_of_nonneg (Zl_pos hL β V t).le)
  rw [integral_congr_ae (ae_of_all _ e), fub, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t _ => each t).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
    Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

/-! ## the conditional expectation of the loop -/

theorem line_entry (Q : TmCfg (l + 1) (m + 1)) (y : N2.Site (l + 1)) (t₀ : Fin (m + 1)) (T : ℕ)
    (a b : Fin Rank.n) :
    (tline Q y t₀ T).1 a b = ∑ p : Fin T → Fin Rank.n,
      (if (Fin.cons a p : Fin (T + 1) → Fin Rank.n) (Fin.last T) = b then (1 : ℂ) else 0)
        * ∏ i : Fin T, (Q (tm t₀ i.val) y).1
            ((Fin.cons a p : Fin (T + 1) → Fin Rank.n) i.castSucc) (p i) := by
  unfold tline
  rw [coe_list_prod, prod_entry]

theorem cont_tline (y : N2.Site (l + 1)) (t₀ : Fin (m + 1)) (T : ℕ) :
    Continuous fun Q : TmCfg (l + 1) (m + 1) => tline Q y t₀ T :=
  continuous_list_prod _ fun _ _ => (continuous_apply y).comp (continuous_apply _)

theorem two_lines {β C ρ : ℝ} {hL : 2 ≤ l + 1} (h2 : TwoPt (m := m) β C ρ hL)
    (V : SpCfg (l + 1) (m + 1)) (x y : N2.Site (l + 1)) (t₀ : Fin (m + 1)) {T : ℕ}
    (hT : T ≤ m + 1) (a b c d : Fin Rank.n) :
    ‖∫ Q, ((tline Q x t₀ T).1 a b * star ((tline Q y t₀ T).1 d c))
        * ∏ t, (wl hL β V t (Q t) : ℂ) ∂(μQ (l + 1) (m + 1))‖
      ≤ ((Rank.n : ℝ) ^ 2 * (4 * C * ρ ^ (N2.tdist x y))) ^ T * ∏ t, Zl hL β V t := by
  set B := 4 * C * ρ ^ (N2.tdist x y) with hB
  set δ : Fin Rank.n → Fin Rank.n → (Fin T → Fin Rank.n) → ℂ := fun a b p =>
    if (Fin.cons a p : Fin (T + 1) → Fin Rank.n) (Fin.last T) = b then (1 : ℂ) else 0 with hδ
  set g : (Fin T → Fin Rank.n) → (Fin T → Fin Rank.n) → Fin T → (N2.Site (l + 1) → SUc) → ℂ :=
    fun p r i => pair x y ((Fin.cons a p : Fin (T + 1) → Fin Rank.n) i.castSucc) (p i)
      ((Fin.cons d r : Fin (T + 1) → Fin Rank.n) i.castSucc) (r i) with hg
  have e : ∀ Q : TmCfg (l + 1) (m + 1),
      ((tline Q x t₀ T).1 a b * star ((tline Q y t₀ T).1 d c))
          * ∏ t, (wl hL β V t (Q t) : ℂ)
        = ∑ p, ∑ r, (δ a b p * star (δ d c r))
            * ((∏ i, g p r i (Q (tm t₀ i.val))) * ∏ t, (wl hL β V t (Q t) : ℂ)) := by
    intro Q
    rw [line_entry, line_entry, star_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hg, hδ, pair, star_mul', star_prod, Finset.prod_mul_distrib]
    ring
  have ci : ∀ p r, Integrable (fun Q : TmCfg (l + 1) (m + 1) => (δ a b p * star (δ d c r))
      * ((∏ i, g p r i (Q (tm t₀ i.val))) * ∏ t, (wl hL β V t (Q t) : ℂ)))
      (μQ (l + 1) (m + 1)) := fun p r =>
    integ (continuous_const.mul
      ((continuous_finsetProd _ fun i _ => (cont_pair _ _ _ _ _ _).comp (continuous_apply _)).mul
        (continuous_finsetProd _ fun t _ =>
          Complex.continuous_ofReal.comp ((cont_wl hL β V t).comp (continuous_apply t)))))
  rw [integral_congr_ae (ae_of_all _ e),
    integral_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ => ci p r]
  have Zp : 0 ≤ ∏ t, Zl hL β V t := Finset.prod_nonneg fun t _ => (Zl_pos hL β V t).le
  have one : ∀ p r, ‖∫ Q, (δ a b p * star (δ d c r))
      * ((∏ i, g p r i (Q (tm t₀ i.val))) * ∏ t, (wl hL β V t (Q t) : ℂ))
        ∂(μQ (l + 1) (m + 1))‖ ≤ B ^ T * ∏ t, Zl hL β V t := by
    intro p r
    rw [integral_const_mul, norm_mul]
    have d1 : ‖δ a b p * star (δ d c r)‖ ≤ 1 := by
      rw [norm_mul, norm_star]
      have u : ∀ a b p, ‖δ a b p‖ ≤ 1 := fun a b p => by
        simp only [hδ]; split_ifs <;> simp
      exact mul_le_one₀ (u _ _ _) (norm_nonneg _) (u _ _ _)
    have lb := layers_bound hL β V t₀ hT (g p r) (B := B)
      (fun i => pair_bound h2 V _ x y _ _ _ _)
    exact (mul_le_mul d1 lb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  refine (norm_sum_le _ _).trans ?_
  have inner : ∀ p, ‖∫ Q, ∑ r, (δ a b p * star (δ d c r))
      * ((∏ i, g p r i (Q (tm t₀ i.val))) * ∏ t, (wl hL β V t (Q t) : ℂ))
        ∂(μQ (l + 1) (m + 1))‖
      ≤ ∑ _r : Fin T → Fin Rank.n, B ^ T * ∏ t, Zl hL β V t := fun p => by
    rw [integral_finsetSum _ fun r _ => ci p r]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => one p r)
  refine (Finset.sum_le_sum fun p _ => inner p).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  simp only [hB, mul_pow, ← pow_mul]
  ring

theorem cond_loop {β C ρ : ℝ} {hL : 2 ≤ l + 1} (h2 : TwoPt (m := m) β C ρ hL)
    (V : SpCfg (l + 1) (m + 1)) (x : N2.Site (l + 1)) (t₀ : Fin (m + 1)) (μ : Fin 3) (R : ℕ)
    {T : ℕ} (hT : T ≤ m + 1) :
    |∫ Q, Bridge.wloop x t₀ μ R T (glue (V, Q)) * ∏ t, wl hL β V t (Q t) ∂(μQ (l + 1) (m + 1))|
      ≤ (Rank.n : ℝ) ^ 3
          * ((Rank.n : ℝ) ^ 2 * (4 * C * ρ ^ (N2.tdist x (endpt x μ R)))) ^ T
          * ∏ t, Zl hL β V t := by
  set y := endpt x μ R with hy
  set H1 := side V x (tm t₀ T) μ R with hH1
  set H0 := side V x t₀ μ R with hH0
  set K := ((Rank.n : ℝ) ^ 2 * (4 * C * ρ ^ (N2.tdist x y))) ^ T * ∏ t, Zl hL β V t with hK
  set G : TmCfg (l + 1) (m + 1) → ℂ := fun Q =>
    trace ((Confinement.rectangle (Bridge.Φ (glue (V, Q))) x t₀ μ R T : SUc) : Mt)
      * ∏ t, (wl hL β V t (Q t) : ℂ) with hG
  have n0 : (0 : ℝ) < Rank.n := rank_pos
  have cw : Continuous fun Q : TmCfg (l + 1) (m + 1) => ∏ t, (wl hL β V t (Q t) : ℂ) :=
    continuous_finsetProd _ fun t _ =>
      Complex.continuous_ofReal.comp ((cont_wl hL β V t).comp (continuous_apply t))
  have ct : ∀ (z : N2.Site (l + 1)) (a b : Fin Rank.n),
      Continuous fun Q : TmCfg (l + 1) (m + 1) => (tline Q z t₀ T).1 a b := fun z a b =>
    (continuous_subtype_val.comp (cont_tline z t₀ T)).matrix_elem a b
  have ci : ∀ a b c d : Fin Rank.n, Integrable (fun Q : TmCfg (l + 1) (m + 1) =>
      (H1.1 b c * star (H0.1 a d))
        * (((tline Q x t₀ T).1 a b * star ((tline Q y t₀ T).1 d c))
          * ∏ t, (wl hL β V t (Q t) : ℂ))) (μQ (l + 1) (m + 1)) := fun a b c d =>
    integ (continuous_const.mul (((ct x a b).mul (ct y d c).star).mul cw))
  have eG : ∀ Q, G Q = ∑ a, ∑ b, ∑ c, ∑ d, (H1.1 b c * star (H0.1 a d))
      * (((tline Q x t₀ T).1 a b * star ((tline Q y t₀ T).1 d c))
        * ∏ t, (wl hL β V t (Q t) : ℂ)) := by
    intro Q
    simp only [hG, rect_glue]
    rw [trace_loop]
    simp only [Finset.sum_mul, ← hy, ← hH1, ← hH0, mul_assoc]
  have iG : Integrable G (μQ (l + 1) (m + 1)) := by
    rw [funext eG]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => ci a b c d
  have bG : ‖∫ Q, G Q ∂(μQ (l + 1) (m + 1))‖ ≤ (Rank.n : ℝ) ^ 4 * K := by
    have sumb : ∀ (F : Fin Rank.n → TmCfg (l + 1) (m + 1) → ℂ) (M : ℝ),
        (∀ a, Integrable (F a) (μQ (l + 1) (m + 1))) →
        (∀ a, ‖∫ Q, F a Q ∂(μQ (l + 1) (m + 1))‖ ≤ M) →
        ‖∫ Q, ∑ a, F a Q ∂(μQ (l + 1) (m + 1))‖ ≤ (Rank.n : ℝ) * M := by
      intro F M hi hb
      rw [integral_finsetSum _ fun a _ => hi a]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => hb a).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have one : ∀ a b c d : Fin Rank.n, ‖∫ Q, (H1.1 b c * star (H0.1 a d))
        * (((tline Q x t₀ T).1 a b * star ((tline Q y t₀ T).1 d c))
          * ∏ t, (wl hL β V t (Q t) : ℂ)) ∂(μQ (l + 1) (m + 1))‖ ≤ K := by
      intro a b c d
      rw [integral_const_mul, norm_mul]
      have u : ‖H1.1 b c * star (H0.1 a d)‖ ≤ 1 := by
        rw [norm_mul, norm_star]
        exact mul_le_one₀ (N2.entry_le_one _ _ _) (norm_nonneg _) (N2.entry_le_one _ _ _)
      exact (mul_le_mul u (two_lines h2 V x y t₀ hT a b c d) (norm_nonneg _) zero_le_one).trans
        (le_of_eq (one_mul _))
    rw [integral_congr_ae (ae_of_all _ eG)]
    refine (sumb _ ((Rank.n : ℝ) * ((Rank.n : ℝ) * ((Rank.n : ℝ) * K))) ?_ ?_).trans
      (le_of_eq (by ring))
    · exact fun a => integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
        integrable_finsetSum _ fun d _ => ci a b c d
    intro a
    refine sumb _ _ (fun b => integrable_finsetSum _ fun c _ =>
      integrable_finsetSum _ fun d _ => ci a b c d) fun b => ?_
    refine sumb _ _ (fun c => integrable_finsetSum _ fun d _ => ci a b c d) fun c => ?_
    exact sumb _ _ (fun d => ci a b c d) fun d => one a b c d
  have eW : ∀ Q : TmCfg (l + 1) (m + 1),
      Bridge.wloop x t₀ μ R T (glue (V, Q)) * ∏ t, wl hL β V t (Q t) = (G Q).re / Rank.n := by
    intro Q
    have p : (∏ t, (wl hL β V t (Q t) : ℂ)) = ((∏ t, wl hL β V t (Q t) : ℝ) : ℂ) := by
      push_cast; rfl
    simp only [hG, p, Complex.re_mul_ofReal]
    unfold Bridge.wloop Confinement.normTr
    rw [Complex.div_natCast_re]
    ring
  rw [integral_congr_ae (ae_of_all _ eW), integral_div, abs_div, abs_of_pos n0, div_le_iff₀ n0]
  have re : ∫ Q, (G Q).re ∂(μQ (l + 1) (m + 1)) = (∫ Q, G Q ∂(μQ (l + 1) (m + 1))).re :=
    integral_re iG
  rw [re]
  refine (Complex.abs_re_le_norm _).trans (bG.trans (le_of_eq ?_))
  rw [hK]; ring

/-! ## the full Wilson measure -/

theorem cont_wloop (x : Fin 3 → Fin (l + 1)) (t₀ : Fin (m + 1)) (μ : Fin 3) (R T : ℕ) :
    Continuous (Bridge.wloop (l := l) (m := m) x t₀ μ R T) := by
  have hΦ : Continuous (Bridge.Φ (l := l) (m := m)) :=
    continuous_pi fun k => continuous_apply _
  have h : Continuous fun V : Confinement.Link 3 (l + 1) (m + 1) → SUc =>
      Confinement.rectangle V x t₀ μ R T := by
    unfold Confinement.rectangle Confinement.vline Confinement.hline Confinement.hor
      Confinement.ver
    have hl : ∀ (n : ℕ) (g : ℕ → Confinement.Link 3 (l + 1) (m + 1)),
        Continuous fun V : Confinement.Link 3 (l + 1) (m + 1) → SUc =>
          ((List.range n).map fun i => V (g i)).prod := fun n g =>
      continuous_list_prod _ fun i _ => continuous_apply _
    exact (((hl _ _).mul (hl _ _)).mul (hl _ _).inv).mul (hl _ _).inv
  unfold Bridge.wloop Confinement.normTr
  exact Complex.continuous_re.comp
    ((Continuous.matrix_trace (continuous_subtype_val.comp (h.comp hΦ))).div_const _)

theorem muW_bound {β C ρ : ℝ} (β0 : 0 ≤ β) {hL : 2 ≤ l + 1} (h2 : TwoPt (m := m) β C ρ hL)
    (x : Fin 3 → Fin (l + 1)) (t₀ : Fin (m + 1)) (μ : Fin 3) (R : ℕ) {T : ℕ} (hT : T ≤ m + 1) :
    |Wil.muW (L := l + 1) (N := m + 1) β (Bridge.wloop x t₀ μ R T)|
      ≤ (Rank.n : ℝ) ^ 3
          * ((Rank.n : ℝ) ^ 2 * (4 * C * ρ ^ (N2.tdist x (endpt x μ R)))) ^ T := by
  set K := (Rank.n : ℝ) ^ 3
    * ((Rank.n : ℝ) ^ 2 * (4 * C * ρ ^ (N2.tdist x (endpt x μ R)))) ^ T with hK
  have cH : Continuous (Wil.wilsonH (L := l + 1) (N := m + 1) β) := by
    have e : (Wil.wilsonH (L := l + 1) (N := m + 1) β)
        = fun U => -(β * ∑ p : Wil.PI (l + 1) (m + 1), Wil.ptm U p) := funext (Wil.wilsonH_eq β)
    rw [e]
    exact (continuous_const.mul (continuous_finsetSum _ fun p _ => Wil.continuous_ptm p)).neg
  have cE : Continuous fun U : TLink (l + 1) (m + 1) → SUc => Real.exp (Wil.wilsonH β U) :=
    Real.continuous_exp.comp cH
  have cF : Continuous fun U : TLink (l + 1) (m + 1) → SUc =>
      Bridge.wloop x t₀ μ R T U * Real.exp (Wil.wilsonH β U) :=
    (cont_wloop x t₀ μ R T).mul cE
  have ew : ∀ (V : SpCfg (l + 1) (m + 1)) (Q : TmCfg (l + 1) (m + 1)),
      Real.exp (Wil.wilsonH β (glue (V, Q)))
        = Real.exp (spat β V) * ∏ t, wl hL β V t (Q t) := fun V Q => by
    rw [wilson_split hL, Real.exp_add, Real.exp_sum]
    rfl
  have den : ∀ V : SpCfg (l + 1) (m + 1),
      ∫ Q, Real.exp (Wil.wilsonH β (glue (V, Q))) ∂(μQ (l + 1) (m + 1))
        = Real.exp (spat β V) * ∏ t, Zl hL β V t := by
    intro V
    simp only [ew]
    rw [integral_const_mul]
    congr 1
    exact integral_fintype_prod_eq_prod (fun t q => wl hL β V t q)
  have num : ∀ V : SpCfg (l + 1) (m + 1),
      ‖∫ Q, Bridge.wloop x t₀ μ R T (glue (V, Q)) * Real.exp (Wil.wilsonH β (glue (V, Q)))
          ∂(μQ (l + 1) (m + 1))‖
        ≤ K * ∫ Q, Real.exp (Wil.wilsonH β (glue (V, Q))) ∂(μQ (l + 1) (m + 1)) := by
    intro V
    have e : ∀ Q : TmCfg (l + 1) (m + 1),
        Bridge.wloop x t₀ μ R T (glue (V, Q)) * Real.exp (Wil.wilsonH β (glue (V, Q)))
          = Real.exp (spat β V)
            * (Bridge.wloop x t₀ μ R T (glue (V, Q)) * ∏ t, wl hL β V t (Q t)) := fun Q => by
      rw [ew]; ring
    rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, den, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have c := cond_loop h2 V x t₀ μ R hT
    calc _ ≤ Real.exp (spat β V) * (K * ∏ t, Zl hL β V t) :=
          mul_le_mul_of_nonneg_left c (Real.exp_pos _).le
      _ = K * (Real.exp (spat β V) * ∏ t, Zl hL β V t) := by ring
  have Z0 : 0 < ∫ U, Real.exp (Wil.wilsonH β U)
      ∂(Measure.pi fun _ : TLink (l + 1) (m + 1) => haarSU3) :=
    integral_exp_pos (integ cE)
  have e : Wil.muW (L := l + 1) (N := m + 1) β (Bridge.wloop x t₀ μ R T)
      = (∫ U, Bridge.wloop x t₀ μ R T U * Real.exp (Wil.wilsonH β U)
            ∂(Measure.pi fun _ : TLink (l + 1) (m + 1) => haarSU3))
        / ∫ U, Real.exp (Wil.wilsonH β U)
            ∂(Measure.pi fun _ : TLink (l + 1) (m + 1) => haarSU3) := rfl
  rw [e, abs_div, abs_of_pos Z0, div_le_iff₀ Z0, integral_split _ cF, integral_split _ cE,
    ← integral_const_mul, ← Real.norm_eq_abs]
  have iE : Integrable (fun z : SpCfg (l + 1) (m + 1) × TmCfg (l + 1) (m + 1) =>
      Real.exp (Wil.wilsonH β (glue z))) ((μV (l + 1) (m + 1)).prod (μQ (l + 1) (m + 1))) :=
    integ (cE.comp continuous_glue)
  exact norm_integral_le_of_norm_le (iE.integral_prod_left.const_mul K) (ae_of_all _ num)

theorem tdist_end (x : Fin 3 → Fin (l + 1)) (μ : Fin 3) {R : ℕ} (hR : R ≤ (l + 1) / 2) :
    N2.tdist x (endpt x μ R) = R := by
  have at_μ : endpt x μ R μ = (show ZMod (l + 1) from x μ) + (R : ZMod (l + 1)) := by
    show (show ZMod (l + 1) from x μ) + (R : ZMod (l + 1)) * (Pi.single μ 1 : Fin 3 → ZMod (l+1)) μ
      = _
    rw [Pi.single_eq_same, mul_one]
  have off : ∀ ν, ν ≠ μ → endpt x μ R ν = x ν := by
    intro ν hν
    show (show ZMod (l + 1) from x ν) + (R : ZMod (l + 1)) * (Pi.single μ 1 : Fin 3 → ZMod (l+1)) ν
      = (show ZMod (l + 1) from x ν)
    rw [Pi.single_eq_of_ne hν, mul_zero, add_zero]
  unfold N2.tdist
  rw [Finset.sum_eq_single μ (fun ν _ hν => by rw [off ν hν, Wil.cdist_self])
    (fun h => absurd (Finset.mem_univ _) h), at_μ]
  have lt : R < l + 1 := by omega
  have v : ((R : ZMod (l + 1))).val = R := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt lt]
  have d1 : (show ZMod (l + 1) from x μ) + (R : ZMod (l + 1)) - (show ZMod (l + 1) from x μ)
      = (R : ZMod (l + 1)) := by ring
  have d2 : (show ZMod (l + 1) from x μ) - ((show ZMod (l + 1) from x μ) + (R : ZMod (l + 1)))
      = -(R : ZMod (l + 1)) := by ring
  show min (ZMod.val ((show ZMod (l + 1) from x μ) + (R : ZMod (l + 1))
        - (show ZMod (l + 1) from x μ)))
      (ZMod.val ((show ZMod (l + 1) from x μ)
        - ((show ZMod (l + 1) from x μ) + (R : ZMod (l + 1))))) = R
  rw [d1, d2, v, ZMod.neg_val, v]
  split_ifs with h
  · have : R = 0 := by rw [← v, h, ZMod.val_zero]
    omega
  · omega

end Layers

end YMN.Area

/-- **Area law for every `SU(Nc)`, `Nc ≥ 3`, when `24 β < Nc²`**, for all rectangles of width
`R ≥ R0`.  `R0` and the string tension `σ > 0` do not depend on the lattice size. -/
theorem area_law_SUN_N2 (Nc : ℕ) (hNc : 3 ≤ Nc) (β : ℝ) (h0 : 0 ≤ β)
    (h1 : 24 * β < (Nc : ℝ) ^ 2) :
    letI : YMN.Rank := ⟨Nc, hNc⟩
    ∃ σ : ℝ, 0 < σ ∧ ∃ R0 : ℕ, ∀ (l m R T : ℕ), 1 ≤ l → R0 ≤ R → R ≤ (l + 1) / 2 → T ≤ m + 1 →
      ∀ (x : Fin 3 → Fin (l + 1)) (t₀ : Fin (m + 1)) (μ : Fin 3),
        |YMN.Wil.muW (L := l + 1) (N := m + 1) β (YMN.Bridge.wloop x t₀ μ R T)|
          ≤ (Nc : ℝ) ^ 3 * Real.exp (-(σ * ((R : ℝ) * T))) := by
  letI : YMN.Rank := ⟨Nc, hNc⟩
  obtain ⟨C, C0, slab⟩ := slab_mass_gap_SUN Nc hNc β h0 h1
  set ρ := (1 + 12 * β / ((Nc : ℝ) ^ 2 - 12 * β)) / 2 with hρ
  have den : 0 < (Nc : ℝ) ^ 2 - 12 * β := by linarith
  have θ0 : 0 ≤ 12 * β / ((Nc : ℝ) ^ 2 - 12 * β) := div_nonneg (by linarith) den.le
  have θ1 : 12 * β / ((Nc : ℝ) ^ 2 - 12 * β) < 1 := by rw [div_lt_one den]; linarith
  have ρ0 : 0 < ρ := by rw [hρ]; linarith
  have ρ1 : ρ < 1 := by rw [hρ]; linarith
  set s := Real.sqrt ρ with hs
  have s0 : 0 < s := Real.sqrt_pos.2 ρ0
  have s1 : s < 1 := by
    have := Real.sqrt_lt_sqrt ρ0.le ρ1
    rwa [Real.sqrt_one] at this
  have ss : s * s = ρ := Real.mul_self_sqrt ρ0.le
  set A := (Nc : ℝ) ^ 2 * (4 * C) with hA
  have A0 : 0 ≤ A := by positivity
  obtain ⟨R0, hR0⟩ := exists_pow_lt_of_lt_one (x := 1 / (A + 1)) (by positivity) s1
  refine ⟨-Real.log s, neg_pos.2 (Real.log_neg s0 s1), R0, ?_⟩
  intro l m R T hl hR hRl hT x t₀ μ
  have hL : 2 ≤ l + 1 := by omega
  have h2 : YMN.Area.TwoPt (m := m) β C ρ hL := by
    intro V t y z a b a' b' φ ψ hφ hψ
    exact slab (l + 1) hL _ _ _ _ y z a b a' b' φ ψ hφ hψ
  have main := YMN.Area.muW_bound h0 h2 x t₀ μ R hT
  rw [YMN.Area.tdist_end x μ hRl] at main
  refine main.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have key : (Nc : ℝ) ^ 2 * (4 * C * ρ ^ R) ≤ s ^ R := by
    have small : A * s ^ R ≤ 1 := by
      have a : s ^ R ≤ 1 / (A + 1) :=
        (pow_le_pow_of_le_one s0.le s1.le hR).trans hR0.le
      have b : A * s ^ R ≤ A * (1 / (A + 1)) := mul_le_mul_of_nonneg_left a A0
      have c : A * (1 / (A + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      exact b.trans c
    have e : (Nc : ℝ) ^ 2 * (4 * C * ρ ^ R) = (A * s ^ R) * s ^ R := by
      rw [hA, ← ss, mul_pow]; ring
    rw [e]
    exact (mul_le_mul_of_nonneg_right small (pow_nonneg s0.le _)).trans (le_of_eq (one_mul _))
  have ex : Real.exp (-(-Real.log s * ((R : ℝ) * T))) = (s ^ R) ^ T := by
    rw [neg_mul, neg_neg, ← pow_mul, mul_comm, ← Nat.cast_mul, Real.exp_nat_mul,
      Real.exp_log s0]
  rw [ex]
  have base : 0 ≤ (Nc : ℝ) ^ 2 * (4 * C * ρ ^ R) := by positivity
  exact pow_le_pow_left₀ base key T

#print axioms area_law_SUN_N2
