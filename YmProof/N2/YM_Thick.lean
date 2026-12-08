import Mathlib
import YmProof.N2.YM_AreaFull
import YmProof.N2.YM_N2Gap

/-!
# Conditional area law from a thick slab

Cut time into blocks of `κ + 1` layers and freeze only the spatial links at the block boundaries.
If the two-point function of the temporal segments in one block decays exponentially, uniformly
in the two frozen boundaries, then the Wilson loop obeys an area law.  No condition on `β`
other than `0 ≤ β` is used.
-/

open MeasureTheory Matrix
open scoped Matrix.Norms.Frobenius

set_option maxHeartbeats 1000000

namespace YMN.Thick
variable [Rank]
open YM.Step YMN.Area

/-! ## abstract blocks -/

section Abstract
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {ν : Measure X} [IsProbabilityMeasure ν] {l m : ℕ}

theorem blocks_bound (w : Fin (m + 1) → X → ℝ) (Z : Fin (m + 1) → ℝ)
    (hZ : ∀ t, Z t = ∫ q, w t q ∂ν) (hZ0 : ∀ t, 0 ≤ Z t) (j₀ : Fin (m + 1))
    {T : ℕ} (hT : T ≤ m + 1) (g : Fin T → X → ℂ) {B : ℝ}
    (hg : ∀ i, ‖∫ q, g i q * (w (tm j₀ i.val) q : ℂ) ∂ν‖ ≤ B * Z (tm j₀ i.val)) :
    ‖∫ Q, (∏ i, g i (Q (tm j₀ i.val))) * ∏ t, (w t (Q t) : ℂ)
        ∂(Measure.pi fun _ : Fin (m + 1) => ν)‖ ≤ B ^ T * ∏ t, Z t := by
  set τ : Fin T → Fin (m + 1) := fun i => tm j₀ i.val with hτ
  have inj : Function.Injective τ := tm_inj j₀ hT
  set h : Fin (m + 1) → X → ℂ := fun t q =>
    (∏ i ∈ Finset.univ.filter (fun i => τ i = t), g i q) * (w t q : ℂ) with hh
  have e : ∀ Q : Fin (m + 1) → X,
      (∏ i, g i (Q (τ i))) * ∏ t, (w t (Q t) : ℂ) = ∏ t, h t (Q t) := by
    intro Q
    simp only [hh, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_fiberwise Finset.univ τ (fun i => g i (Q (τ i)))]
    refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  have fub : ∫ Q, ∏ t, h t (Q t) ∂(Measure.pi fun _ : Fin (m + 1) => ν)
      = ∏ t, ∫ q, h t q ∂ν := integral_fintype_prod_eq_prod h
  have each : ∀ t, ‖∫ q, h t q ∂ν‖ ≤ (if t ∈ Finset.univ.image τ then B else 1) * Z t := by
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
      rw [integral_complex_ofReal, Complex.norm_real, ← hZ]
      exact le_of_eq (Real.norm_of_nonneg (hZ0 t))
  rw [integral_congr_ae (ae_of_all _ e), fub, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t _ => each t).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
    Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

/-- product of the segments of `T` consecutive blocks above the site `y` -/
noncomputable def long (line : X → N2.Site (l + 1) → SUc) (Q : Fin (m + 1) → X)
    (y : N2.Site (l + 1)) (j₀ : Fin (m + 1)) (T : ℕ) : SUc :=
  ((List.range T).map fun i : ℕ => line (Q (tm j₀ i)) y).prod

noncomputable def pr (line : X → N2.Site (l + 1) → SUc) (x y : N2.Site (l + 1))
    (a b c d : Fin Rank.n) (q : X) : ℂ :=
  (line q x).1 a b * star ((line q y).1 c d)

variable {line : X → N2.Site (l + 1) → SUc}

theorem cont_ent (hl : Continuous line) (x : N2.Site (l + 1)) (a b : Fin Rank.n) :
    Continuous fun q => (line q x).1 a b :=
  (continuous_subtype_val.comp ((continuous_apply x).comp hl)).matrix_elem a b

theorem cont_pr (hl : Continuous line) (x y : N2.Site (l + 1)) (a b c d : Fin Rank.n) :
    Continuous (pr line x y a b c d) :=
  (cont_ent hl x a b).mul (cont_ent hl y c d).star

theorem cont_long (hl : Continuous line) (y : N2.Site (l + 1)) (j₀ : Fin (m + 1)) (T : ℕ) :
    Continuous fun Q : Fin (m + 1) → X => long line Q y j₀ T :=
  continuous_list_prod _ fun _ _ => (continuous_apply y).comp (hl.comp (continuous_apply _))

theorem long_entry (Q : Fin (m + 1) → X) (y : N2.Site (l + 1)) (j₀ : Fin (m + 1)) (T : ℕ)
    (a b : Fin Rank.n) :
    (long line Q y j₀ T).1 a b = ∑ p : Fin T → Fin Rank.n,
      (if (Fin.cons a p : Fin (T + 1) → Fin Rank.n) (Fin.last T) = b then (1 : ℂ) else 0)
        * ∏ i : Fin T, (line (Q (tm j₀ i.val)) y).1
            ((Fin.cons a p : Fin (T + 1) → Fin Rank.n) i.castSucc) (p i) := by
  unfold long
  rw [coe_list_prod, prod_entry]

variable {w : Fin (m + 1) → X → ℝ} {Z : Fin (m + 1) → ℝ} {B : ℝ}

theorem two_long (hl : Continuous line) (hw : ∀ t, Continuous (w t))
    (hZ : ∀ t, Z t = ∫ q, w t q ∂ν) (hZ0 : ∀ t, 0 ≤ Z t) (x y : N2.Site (l + 1))
    (hb : ∀ t a b c d, ‖∫ q, pr line x y a b c d q * (w t q : ℂ) ∂ν‖ ≤ B * Z t)
    (j₀ : Fin (m + 1)) {T : ℕ} (hT : T ≤ m + 1) (a b c d : Fin Rank.n) :
    ‖∫ Q, ((long line Q x j₀ T).1 a b * star ((long line Q y j₀ T).1 d c))
        * ∏ t, (w t (Q t) : ℂ) ∂(Measure.pi fun _ : Fin (m + 1) => ν)‖
      ≤ ((Rank.n : ℝ) ^ 2 * B) ^ T * ∏ t, Z t := by
  set δ : Fin Rank.n → Fin Rank.n → (Fin T → Fin Rank.n) → ℂ := fun a b p =>
    if (Fin.cons a p : Fin (T + 1) → Fin Rank.n) (Fin.last T) = b then (1 : ℂ) else 0 with hδ
  set g : (Fin T → Fin Rank.n) → (Fin T → Fin Rank.n) → Fin T → X → ℂ :=
    fun p r i => pr line x y ((Fin.cons a p : Fin (T + 1) → Fin Rank.n) i.castSucc) (p i)
      ((Fin.cons d r : Fin (T + 1) → Fin Rank.n) i.castSucc) (r i) with hg
  have e : ∀ Q : Fin (m + 1) → X,
      ((long line Q x j₀ T).1 a b * star ((long line Q y j₀ T).1 d c)) * ∏ t, (w t (Q t) : ℂ)
        = ∑ p, ∑ r, (δ a b p * star (δ d c r))
            * ((∏ i, g p r i (Q (tm j₀ i.val))) * ∏ t, (w t (Q t) : ℂ)) := by
    intro Q
    rw [long_entry, long_entry, star_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hg, hδ, pr, star_mul', star_prod, Finset.prod_mul_distrib]
    ring
  have cw : Continuous fun Q : Fin (m + 1) → X => ∏ t, (w t (Q t) : ℂ) :=
    continuous_finsetProd _ fun t _ =>
      Complex.continuous_ofReal.comp ((hw t).comp (continuous_apply t))
  have ci : ∀ p r, Integrable (fun Q : Fin (m + 1) → X => (δ a b p * star (δ d c r))
      * ((∏ i, g p r i (Q (tm j₀ i.val))) * ∏ t, (w t (Q t) : ℂ)))
      (Measure.pi fun _ : Fin (m + 1) => ν) := fun p r =>
    integ (continuous_const.mul
      ((continuous_finsetProd _ fun i _ => (cont_pr hl _ _ _ _ _ _).comp (continuous_apply _)).mul
        cw))
  rw [integral_congr_ae (ae_of_all _ e),
    integral_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ => ci p r]
  have one : ∀ p r, ‖∫ Q, (δ a b p * star (δ d c r))
      * ((∏ i, g p r i (Q (tm j₀ i.val))) * ∏ t, (w t (Q t) : ℂ))
        ∂(Measure.pi fun _ : Fin (m + 1) => ν)‖ ≤ B ^ T * ∏ t, Z t := by
    intro p r
    rw [integral_const_mul, norm_mul]
    have d1 : ‖δ a b p * star (δ d c r)‖ ≤ 1 := by
      rw [norm_mul, norm_star]
      have u : ∀ a b p, ‖δ a b p‖ ≤ 1 := fun a b p => by
        simp only [hδ]; split_ifs <;> simp
      exact mul_le_one₀ (u _ _ _) (norm_nonneg _) (u _ _ _)
    have lb := blocks_bound (ν := ν) w Z hZ hZ0 j₀ hT (g p r) (B := B)
      (fun i => hb _ _ _ _ _)
    exact (mul_le_mul d1 lb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  refine (norm_sum_le _ _).trans ?_
  have inner : ∀ p, ‖∫ Q, ∑ r, (δ a b p * star (δ d c r))
      * ((∏ i, g p r i (Q (tm j₀ i.val))) * ∏ t, (w t (Q t) : ℂ))
        ∂(Measure.pi fun _ : Fin (m + 1) => ν)‖
      ≤ ∑ _r : Fin T → Fin Rank.n, B ^ T * ∏ t, Z t := fun p => by
    rw [integral_finsetSum _ fun r _ => ci p r]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => one p r)
  refine (Finset.sum_le_sum fun p _ => inner p).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  simp only [mul_pow, ← pow_mul]
  ring

theorem loop_bound (hl : Continuous line) (hw : ∀ t, Continuous (w t))
    (hZ : ∀ t, Z t = ∫ q, w t q ∂ν) (hZ0 : ∀ t, 0 ≤ Z t) (x y : N2.Site (l + 1))
    (hb : ∀ t a b c d, ‖∫ q, pr line x y a b c d q * (w t q : ℂ) ∂ν‖ ≤ B * Z t)
    (j₀ : Fin (m + 1)) {T : ℕ} (hT : T ≤ m + 1) (H1 H0 : SUc) :
    |∫ Q, nReTr (long line Q x j₀ T * H1 * (long line Q y j₀ T)⁻¹ * H0⁻¹) * ∏ t, w t (Q t)
        ∂(Measure.pi fun _ : Fin (m + 1) => ν)|
      ≤ (Rank.n : ℝ) ^ 3 * ((Rank.n : ℝ) ^ 2 * B) ^ T * ∏ t, Z t := by
  set μ := (Measure.pi fun _ : Fin (m + 1) => ν) with hμ
  set K := ((Rank.n : ℝ) ^ 2 * B) ^ T * ∏ t, Z t with hK
  set G : (Fin (m + 1) → X) → ℂ := fun Q =>
    trace ((long line Q x j₀ T * H1 * (long line Q y j₀ T)⁻¹ * H0⁻¹ : SUc) : Mt)
      * ∏ t, (w t (Q t) : ℂ) with hG
  have n0 : (0 : ℝ) < Rank.n := rank_pos
  have cw : Continuous fun Q : Fin (m + 1) → X => ∏ t, (w t (Q t) : ℂ) :=
    continuous_finsetProd _ fun t _ =>
      Complex.continuous_ofReal.comp ((hw t).comp (continuous_apply t))
  have ct : ∀ (z : N2.Site (l + 1)) (a b : Fin Rank.n),
      Continuous fun Q : Fin (m + 1) → X => (long line Q z j₀ T).1 a b := fun z a b =>
    (continuous_subtype_val.comp (cont_long hl z j₀ T)).matrix_elem a b
  have ci : ∀ a b c d : Fin Rank.n, Integrable (fun Q : Fin (m + 1) → X =>
      (H1.1 b c * star (H0.1 a d))
        * (((long line Q x j₀ T).1 a b * star ((long line Q y j₀ T).1 d c))
          * ∏ t, (w t (Q t) : ℂ))) μ := fun a b c d =>
    integ (continuous_const.mul (((ct x a b).mul (ct y d c).star).mul cw))
  have eG : ∀ Q, G Q = ∑ a, ∑ b, ∑ c, ∑ d, (H1.1 b c * star (H0.1 a d))
      * (((long line Q x j₀ T).1 a b * star ((long line Q y j₀ T).1 d c))
        * ∏ t, (w t (Q t) : ℂ)) := by
    intro Q
    simp only [hG]
    rw [trace_loop]
    simp only [Finset.sum_mul, mul_assoc]
  have iG : Integrable G μ := by
    rw [funext eG]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => ci a b c d
  have bG : ‖∫ Q, G Q ∂μ‖ ≤ (Rank.n : ℝ) ^ 4 * K := by
    have sumb : ∀ (F : Fin Rank.n → (Fin (m + 1) → X) → ℂ) (M : ℝ),
        (∀ a, Integrable (F a) μ) → (∀ a, ‖∫ Q, F a Q ∂μ‖ ≤ M) →
        ‖∫ Q, ∑ a, F a Q ∂μ‖ ≤ (Rank.n : ℝ) * M := by
      intro F M hi hb
      rw [integral_finsetSum _ fun a _ => hi a]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => hb a).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have one : ∀ a b c d : Fin Rank.n, ‖∫ Q, (H1.1 b c * star (H0.1 a d))
        * (((long line Q x j₀ T).1 a b * star ((long line Q y j₀ T).1 d c))
          * ∏ t, (w t (Q t) : ℂ)) ∂μ‖ ≤ K := by
      intro a b c d
      rw [integral_const_mul, norm_mul]
      have u : ‖H1.1 b c * star (H0.1 a d)‖ ≤ 1 := by
        rw [norm_mul, norm_star]
        exact mul_le_one₀ (N2.entry_le_one _ _ _) (norm_nonneg _) (N2.entry_le_one _ _ _)
      exact (mul_le_mul u (two_long hl hw hZ hZ0 x y hb j₀ hT a b c d) (norm_nonneg _)
        zero_le_one).trans (le_of_eq (one_mul _))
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
  have eW : ∀ Q : Fin (m + 1) → X,
      nReTr (long line Q x j₀ T * H1 * (long line Q y j₀ T)⁻¹ * H0⁻¹) * ∏ t, w t (Q t)
        = (G Q).re / Rank.n := by
    intro Q
    have p : (∏ t, (w t (Q t) : ℂ)) = ((∏ t, w t (Q t) : ℝ) : ℂ) := by push_cast; rfl
    simp only [hG, p, Complex.re_mul_ofReal]
    unfold nReTr
    ring
  rw [integral_congr_ae (ae_of_all _ eW), integral_div, abs_div, abs_of_pos n0, div_le_iff₀ n0]
  have re : ∫ Q, (G Q).re ∂μ = (∫ Q, G Q ∂μ).re := integral_re iG
  rw [re]
  refine (Complex.abs_re_le_norm _).trans (bG.trans (le_of_eq ?_))
  rw [hK]; ring

end Abstract

/-! ## the thick slab of the Wilson model -/

variable {l m κ : ℕ}

abbrev Sp (l : ℕ) [Rank] := N2.Site (l + 1) × Fin 3 → SUc
/-- the free links of one block: all temporal links, and the interior spatial links -/
abbrev Blk (l κ : ℕ) [Rank] :=
  (Fin (κ + 1) → N2.Site (l + 1) → SUc) × (Fin κ → Sp l)

noncomputable def νB (l κ : ℕ) : Measure (Blk l κ) :=
  (Measure.pi fun _ => Measure.pi fun _ => haarSU3).prod
    (Measure.pi fun _ => Measure.pi fun _ => haarSU3)

instance : IsProbabilityMeasure (νB l κ) := by unfold νB; infer_instance

/-- spatial links of the `κ + 2` time slices of a block with boundaries `a`, `b` -/
def full (a b : Sp l) (q : Blk l κ) : Fin (κ + 2) → Sp l :=
  Fin.snoc (α := fun _ => Sp l) (Fin.cons (α := fun _ => Sp l) a q.2) b

noncomputable def splaq (v : Sp l) (x : N2.Site (l + 1)) (i j : Fin 3) : SUc :=
  v (x, i) * v (N2.shift x i, j) * (v (N2.shift x j, i))⁻¹ * (v (x, j))⁻¹

noncomputable def sps (v : Sp l) : ℝ :=
  ∑ x : N2.Site (l + 1), ∑ i : Fin 3, ∑ j : Fin 3, if i < j then nReTr (splaq v x i j) else 0

noncomputable def tms (a b : Sp l) (q : Blk l κ) (s : Fin (κ + 1)) : ℝ :=
  ∑ x : N2.Site (l + 1), ∑ i : Fin 3,
    nReTr (q.1 s x * full a b q s.succ (x, i) * (q.1 s (N2.shift x i))⁻¹
      * (full a b q s.castSucc (x, i))⁻¹)

/-- the Boltzmann exponent of one block -/
noncomputable def blockH (β : ℝ) (a b : Sp l) (q : Blk l κ) : ℝ :=
  β * ((∑ s : Fin (κ + 1), tms a b q s) + ∑ s : Fin κ, sps (q.2 s))

/-- the temporal segment of a block above the site `y` -/
noncomputable def bline (q : Blk l κ) (y : N2.Site (l + 1)) : SUc :=
  (List.ofFn fun s : Fin (κ + 1) => q.1 s y).prod

/-- **the slab condition**: exponential decay of the two-point function of one block,
uniformly in the two frozen boundaries -/
def SlabCond (l κ : ℕ) (β C ρ : ℝ) : Prop :=
  ∀ (a b : Sp l) (x y : N2.Site (l + 1)) (p q r s : Fin Rank.n),
    ‖∫ z, pr bline x y p q r s z * (Real.exp (blockH (κ := κ) β a b z) : ℂ) ∂(νB l κ)‖
      ≤ C * ρ ^ (N2.tdist x y) * ∫ z, Real.exp (blockH (κ := κ) β a b z) ∂(νB l κ)

theorem cont_bline : Continuous (bline (l := l) (κ := κ)) := by
  refine continuous_pi fun y => ?_
  unfold bline
  simp only [List.ofFn_eq_map]
  exact continuous_list_prod _ fun s _ =>
    (continuous_apply y).comp ((continuous_apply s).comp continuous_fst)

theorem cont_nReTr : Continuous (nReTr : SUc → ℝ) := by
  have e : (nReTr : SUc → ℝ) = fun g : SUc => (trace g.1).re / Rank.n := rfl
  rw [e]
  exact (Complex.continuous_re.comp
    (Continuous.matrix_trace continuous_subtype_val)).div_const _

theorem cont_full {α : Type*} [TopologicalSpace α] {a b : α → Sp l} {q : α → Blk l κ}
    (ha : Continuous a) (hb : Continuous b) (hq : Continuous q) (s : Fin (κ + 2))
    (p : N2.Site (l + 1) × Fin 3) : Continuous fun z => full (a z) (b z) (q z) s p := by
  unfold full
  induction s using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact (continuous_apply p).comp hb
  | cast s =>
    simp only [Fin.snoc_castSucc]
    induction s using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact (continuous_apply p).comp ha
    | succ s =>
      simp only [Fin.cons_succ]
      exact (continuous_apply p).comp ((continuous_apply s).comp (continuous_snd.comp hq))

theorem cont_sps {α : Type*} [TopologicalSpace α] {v : α → Sp l} (hv : Continuous v) :
    Continuous fun z => sps (v z) := by
  have h : ∀ p, Continuous fun z => v z p := fun p => (continuous_apply p).comp hv
  unfold sps splaq
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_
  split_ifs
  · exact cont_nReTr.comp ((((h _).mul (h _)).mul (h _).inv).mul (h _).inv)
  · exact continuous_const

theorem cont_blockH (β : ℝ) (a b : Sp l) : Continuous (blockH (κ := κ) β a b) := by
  have A : Continuous fun q : Blk l κ => ∑ s, tms a b q s := by
    refine continuous_finsetSum _ fun s _ => ?_
    unfold tms
    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => ?_
    have h1 : ∀ y, Continuous fun q : Blk l κ => q.1 s y := fun y =>
      (continuous_apply y).comp ((continuous_apply s).comp continuous_fst)
    have h2 : ∀ t, Continuous fun q : Blk l κ => full a b q t (x, i) := fun t =>
      cont_full continuous_const continuous_const continuous_id t _
    exact cont_nReTr.comp ((((h1 _).mul (h2 _)).mul (h1 _).inv).mul (h2 _).inv)
  have B : Continuous fun q : Blk l κ => ∑ s : Fin κ, sps (q.2 s) :=
    continuous_finsetSum _ fun s _ =>
      cont_sps (v := fun q : Blk l κ => q.2 s) ((continuous_apply s).comp continuous_snd)
  exact continuous_const.mul (A.add B)

/-! ## splitting the whole lattice into blocks -/

/-- time slice `s` of block `j` -/
def ix (j : Fin (m + 1)) (s : Fin (κ + 1)) : Fin (m * (κ + 1) + κ + 1) :=
  finCongr (by ring) (finProdFinEquiv (j, s))

theorem ix_val (j : Fin (m + 1)) (s : Fin (κ + 1)) :
    (ix j s).val = s.val + (κ + 1) * j.val := rfl

def ixE (m κ : ℕ) : Fin (m + 1) × Fin (κ + 1) ≃ Fin (m * (κ + 1) + κ + 1) :=
  finProdFinEquiv.trans (finCongr (by ring))

theorem tm_val {n : ℕ} (t : Fin (n + 1)) (i : ℕ) : (tm t i).val = (t.val + i) % (n + 1) := by
  show ZMod.val ((show ZMod (n + 1) from t) + (i : ZMod (n + 1))) = _
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  rfl

theorem tm_ix (j₀ : Fin (m + 1)) (a : ℕ) (s : Fin (κ + 1)) :
    tm (ix j₀ (0 : Fin (κ + 1))) (a * (κ + 1) + s.val) = ix (tm j₀ a) s := by
  apply Fin.ext
  rw [tm_val, ix_val, ix_val, tm_val]
  have e : (0 : Fin (κ + 1)).val + (κ + 1) * j₀.val + (a * (κ + 1) + s.val)
      = s.val + (κ + 1) * (j₀.val + a) := by
    rw [Fin.val_zero]; ring
  have N : m * (κ + 1) + κ + 1 = (κ + 1) * (m + 1) := by ring
  rw [e, N, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt,
    Nat.add_mul_div_left _ _ (Nat.succ_pos κ), Nat.div_eq_of_lt s.isLt, zero_add]

theorem ix_next_in (j : Fin (m + 1)) (s : Fin κ) :
    ix j s.castSucc + 1 = ix j s.succ := by
  apply Fin.ext
  have h : (ix j s.castSucc).val + 1 < m * (κ + 1) + κ + 1 := by
    rw [ix_val, Fin.val_castSucc]
    have : (κ + 1) * j.val ≤ (κ + 1) * m := Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 j.isLt)
    nlinarith [s.isLt]
  rw [Fin.val_add_one_of_lt (by
    rw [Fin.lt_def, Fin.val_last]; omega), ix_val, ix_val, Fin.val_castSucc, Fin.val_succ]
  ring

theorem ix_next_out (j : Fin (m + 1)) :
    ix j (Fin.last κ) + 1 = ix (j + 1) (0 : Fin (κ + 1)) := by
  apply Fin.ext
  rw [Fin.val_add, ix_val, ix_val, Fin.val_last, Fin.val_zero, zero_add]
  have N : m * (κ + 1) + κ + 1 = (κ + 1) * (m + 1) := by ring
  have o : (1 : Fin (m * (κ + 1) + κ + 1)).val = 1 % ((κ + 1) * (m + 1)) := by
    rw [Fin.val_one', N]
  rw [o, N, Nat.add_mod_mod]
  have e : κ + (κ + 1) * j.val + 1 = (κ + 1) * (j.val + 1) := by ring
  rw [e, Nat.mul_mod_mul_left, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

abbrev Fz (l m : ℕ) [Rank] := Fin (m + 1) → Sp l
abbrev Fr (l m κ : ℕ) [Rank] := Fin (m + 1) → Blk l κ

noncomputable def μF (l m : ℕ) : Measure (Fz l m) :=
  Measure.pi fun _ => Measure.pi fun _ => haarSU3
noncomputable def μR (l m κ : ℕ) : Measure (Fr l m κ) := Measure.pi fun _ => νB l κ

instance : IsProbabilityMeasure (μF l m) := by unfold μF; infer_instance
instance : IsProbabilityMeasure (μR l m κ) := by unfold μR; infer_instance

instance : BorelSpace (Blk l κ) := Prod.borelSpace

instance : BorelSpace (Fr l m κ) :=
  haveI : BorelSpace (Blk l κ) := Prod.borelSpace
  Pi.borelSpace

abbrev Lk (l m κ : ℕ) := TLink (l + 1) (m * (κ + 1) + κ + 1)

def gl (z : Fz l m × Fr l m κ) : Lk l m κ → SUc := fun k =>
  let p := (ixE m κ).symm k.1.1
  Fin.cases (motive := fun _ => SUc) ((z.2 p.1).1 p.2 k.1.2)
    (fun i => Fin.cons (α := fun _ => Sp l) (z.1 p.1) (z.2 p.1).2 p.2 (k.1.2, i)) k.2

theorem ixE_symm (j : Fin (m + 1)) (s : Fin (κ + 1)) : (ixE m κ).symm (ix j s) = (j, s) :=
  (ixE m κ).symm_apply_apply (j, s)

theorem gl_zero (z : Fz l m × Fr l m κ) (j : Fin (m + 1)) (s : Fin (κ + 1))
    (x : N2.Site (l + 1)) : gl z ((ix j s, x), 0) = (z.2 j).1 s x := by
  unfold gl
  simp only [ixE_symm, Fin.cases_zero]

theorem gl_succ (z : Fz l m × Fr l m κ) (j : Fin (m + 1)) (s : Fin (κ + 1))
    (x : N2.Site (l + 1)) (i : Fin 3) :
    gl z ((ix j s, x), i.succ)
      = Fin.cons (α := fun _ => Sp l) (z.1 j) (z.2 j).2 s (x, i) := by
  unfold gl
  simp only [ixE_symm, Fin.cases_succ]

theorem every (t : Fin (m * (κ + 1) + κ + 1)) :
    ∃ (j : Fin (m + 1)) (s : Fin (κ + 1)), t = ix j s :=
  ⟨((ixE m κ).symm t).1, ((ixE m κ).symm t).2, ((ixE m κ).apply_symm_apply t).symm⟩

theorem continuous_gl : Continuous (gl (l := l) (m := m) (κ := κ)) := by
  refine continuous_pi fun k => ?_
  obtain ⟨⟨t, x⟩, μ⟩ := k
  obtain ⟨j, s, rfl⟩ := every t
  induction μ using Fin.cases with
  | zero =>
    simp only [gl_zero]
    exact (continuous_apply x).comp ((continuous_apply s).comp
      (continuous_fst.comp ((continuous_apply j).comp continuous_snd)))
  | succ i =>
    simp only [gl_succ]
    induction s using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact (continuous_apply (x, i)).comp ((continuous_apply j).comp continuous_fst)
    | succ s =>
      simp only [Fin.cons_succ]
      exact (continuous_apply (x, i)).comp ((continuous_apply s).comp
        (continuous_snd.comp ((continuous_apply j).comp continuous_snd)))

theorem map_gl :
    Measure.map (gl (l := l) (m := m) (κ := κ)) ((μF l m).prod (μR l m κ))
      = Measure.pi fun _ : Lk l m κ => haarSU3 := by
  refine (Measure.pi_eq fun S hS => ?_).symm
  rw [Measure.map_apply continuous_gl.measurable (MeasurableSet.univ_pi hS)]
  have e : gl (l := l) (m := m) (κ := κ) ⁻¹' (Set.univ.pi S)
      = (Set.univ.pi fun j => Set.univ.pi fun p : N2.Site (l + 1) × Fin 3 =>
            S ((ix j 0, p.1), p.2.succ))
        ×ˢ (Set.univ.pi fun j =>
            (Set.univ.pi fun s => Set.univ.pi fun x => S ((ix j s, x), 0))
            ×ˢ (Set.univ.pi fun s : Fin κ => Set.univ.pi fun p : N2.Site (l + 1) × Fin 3 =>
                  S ((ix j s.succ, p.1), p.2.succ))) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j p => ?_, fun j => ⟨fun s x => ?_, fun s p => ?_⟩⟩
      · have := h ((ix j 0, p.1), p.2.succ)
        rwa [gl_succ, Fin.cons_zero] at this
      · have := h ((ix j s, x), 0)
        rwa [gl_zero] at this
      · have := h ((ix j s.succ, p.1), p.2.succ)
        rwa [gl_succ, Fin.cons_succ] at this
    · rintro ⟨h1, h2⟩ ⟨⟨t, x⟩, μ⟩
      obtain ⟨j, s, rfl⟩ := every t
      induction μ using Fin.cases with
      | zero => rw [gl_zero]; exact (h2 j).1 s x
      | succ i =>
        rw [gl_succ]
        induction s using Fin.cases with
        | zero => rw [Fin.cons_zero]; exact h1 j (x, i)
        | succ s => rw [Fin.cons_succ]; exact (h2 j).2 s (x, i)
  rw [e, Measure.prod_prod]
  unfold μF μR νB
  simp only [Measure.pi_pi, Measure.prod_prod]
  have r : ∏ k : Lk l m κ, haarSU3 (S k)
      = ∏ j : Fin (m + 1), ∏ s : Fin (κ + 1), ∏ x : N2.Site (l + 1), ∏ μ : Fin 4,
          haarSU3 (S ((ix j s, x), μ)) := by
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type, ← (ixE m κ).prod_comp,
      Fintype.prod_prod_type]
    rfl
  rw [r]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have sp : ∀ s : Fin (κ + 1), (∏ x : N2.Site (l + 1), ∏ μ : Fin 4, haarSU3 (S ((ix j s, x), μ)))
      = (∏ x : N2.Site (l + 1), haarSU3 (S ((ix j s, x), 0)))
        * ∏ p : N2.Site (l + 1) × Fin 3, haarSU3 (S ((ix j s, p.1), p.2.succ)) := by
    intro s
    rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => Fin.prod_univ_succ (n := 3) _
  simp only [sp]
  rw [Finset.prod_mul_distrib,
    Fin.prod_univ_succ (n := κ)
      (fun s => ∏ p : N2.Site (l + 1) × Fin 3, haarSU3 (S ((ix j s, p.1), p.2.succ)))]
  ac_rfl

/-! ## the action, block by block -/

noncomputable def spt (β : ℝ) (V : Fz l m) : ℝ :=
  -β * ((∑ _t : Fin (m * (κ + 1) + κ + 1), ∑ _x : N2.Site (l + 1),
        ((∑ _i : Fin 3, (1 : ℝ))
          + ∑ i : Fin 3, ∑ j : Fin 3, if i < j then (1 : ℝ) else 0))
      - ∑ j, sps (V j))

theorem slice_next (V : Fz l m) (Q : Fr l m κ) (j : Fin (m + 1)) (s : Fin (κ + 1))
    (x : N2.Site (l + 1)) (i : Fin 3) :
    gl (V, Q) ((ix j s + 1, x), i.succ) = full (V j) (V (j + 1)) (Q j) s.succ (x, i) := by
  unfold full
  induction s using Fin.lastCases with
  | last =>
    rw [ix_next_out, gl_succ, Fin.cons_zero, Fin.succ_last, Fin.snoc_last]
  | cast s =>
    rw [ix_next_in, gl_succ, Fin.succ_castSucc, Fin.snoc_castSucc]

theorem slice_here (V : Fz l m) (Q : Fr l m κ) (j : Fin (m + 1)) (s : Fin (κ + 1))
    (x : N2.Site (l + 1)) (i : Fin 3) :
    gl (V, Q) ((ix j s, x), i.succ) = full (V j) (V (j + 1)) (Q j) s.castSucc (x, i) := by
  unfold full
  rw [Fin.snoc_castSucc, gl_succ]

theorem wilson_split (β : ℝ) (V : Fz l m) (Q : Fr l m κ) :
    Wil.wilsonH β (gl (V, Q))
      = spt (κ := κ) β V + ∑ j, blockH β (V j) (V (j + 1)) (Q j) := by
  set c : ℝ := (∑ _i : Fin 3, (1 : ℝ))
      + ∑ i : Fin 3, ∑ j : Fin 3, if i < j then (1 : ℝ) else 0 with hc
  set v : Fin (m + 1) → Fin (κ + 1) → Sp l := fun j s =>
    Fin.cons (α := fun _ => Sp l) (V j) (Q j).2 s with hv
  have site : ∀ (j : Fin (m + 1)) (s : Fin (κ + 1)) (x : N2.Site (l + 1)),
      (∑ μ : Fin 4, ∑ ν : Fin 4,
          if μ < ν then 1 - nReTr (tplaq (gl (V, Q)) (ix j s, x) μ ν) else 0)
        = c - ((∑ i : Fin 3, nReTr ((Q j).1 s x * full (V j) (V (j + 1)) (Q j) s.succ (x, i)
                * ((Q j).1 s (N2.shift x i))⁻¹
                * (full (V j) (V (j + 1)) (Q j) s.castSucc (x, i))⁻¹))
            + ∑ i : Fin 3, ∑ k : Fin 3, if i < k then nReTr (splaq (v j s) x i k) else 0) := by
    intro j s x
    have z : ∀ ν : Fin 4, ¬ (ν < 0) := fun ν => Fin.not_lt_zero ν
    have tp : ∀ i : Fin 3, tplaq (gl (V, Q)) (ix j s, x) 0 i.succ
        = (Q j).1 s x * full (V j) (V (j + 1)) (Q j) s.succ (x, i)
            * ((Q j).1 s (N2.shift x i))⁻¹
            * (full (V j) (V (j + 1)) (Q j) s.castSucc (x, i))⁻¹ := by
      intro i
      rw [← gl_zero (V, Q) j s x, ← gl_zero (V, Q) j s (N2.shift x i), ← slice_next V Q j s x i,
        ← slice_here V Q j s x i]
      rfl
    have sp : ∀ i k : Fin 3, tplaq (gl (V, Q)) (ix j s, x) i.succ k.succ
        = splaq (v j s) x i k := by
      intro i k
      simp only [splaq, hv]
      rw [← gl_succ (V, Q) j s x i, ← gl_succ (V, Q) j s (N2.shift x i) k,
        ← gl_succ (V, Q) j s (N2.shift x k) i, ← gl_succ (V, Q) j s x k]
      rfl
    rw [Fin.sum_univ_succ (n := 3)]
    have first : (∑ ν : Fin 4,
          if (0 : Fin 4) < ν then 1 - nReTr (tplaq (gl (V, Q)) (ix j s, x) 0 ν) else 0)
        = ∑ i : Fin 3, (1 - nReTr (tplaq (gl (V, Q)) (ix j s, x) 0 i.succ)) := by
      rw [Fin.sum_univ_succ (n := 3), if_neg (z 0), zero_add]
      exact Finset.sum_congr rfl fun i _ => by rw [if_pos (Fin.succ_pos i)]
    have rest : (∑ i : Fin 3, ∑ ν : Fin 4,
          if i.succ < ν then 1 - nReTr (tplaq (gl (V, Q)) (ix j s, x) i.succ ν) else 0)
        = (∑ i : Fin 3, ∑ k : Fin 3, if i < k then (1 : ℝ) else 0)
          - ∑ i : Fin 3, ∑ k : Fin 3, if i < k then nReTr (splaq (v j s) x i k) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ (n := 3), if_neg (z _), zero_add, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : i < k
      · rw [if_pos h, if_pos h, if_pos (Fin.succ_lt_succ_iff.2 h), sp]
      · rw [if_neg h, if_neg h, if_neg (fun h' => h (Fin.succ_lt_succ_iff.1 h')), sub_zero]
    rw [first, rest, Finset.sum_sub_distrib]
    simp only [tp, hc]
    ring
  have blk : ∀ j : Fin (m + 1),
      (∑ s : Fin (κ + 1), ∑ x : N2.Site (l + 1), ∑ μ : Fin 4, ∑ ν : Fin 4,
          if μ < ν then 1 - nReTr (tplaq (gl (V, Q)) (ix j s, x) μ ν) else 0)
        = (∑ _s : Fin (κ + 1), ∑ _x : N2.Site (l + 1), c)
          - ((∑ s, tms (V j) (V (j + 1)) (Q j) s) + (sps (V j) + ∑ s : Fin κ, sps ((Q j).2 s))) := by
    intro j
    have e : (∑ s : Fin (κ + 1), sps (v j s)) = sps (V j) + ∑ s : Fin κ, sps ((Q j).2 s) := by
      rw [Fin.sum_univ_succ]
      simp only [hv, Fin.cons_zero, Fin.cons_succ]
    rw [← e]
    simp only [site, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rfl
  have all : (∑ t : TSite (l + 1) (m * (κ + 1) + κ + 1), ∑ μ : Fin 4, ∑ ν : Fin 4,
          if μ < ν then 1 - nReTr (tplaq (gl (V, Q)) t μ ν) else 0)
      = ∑ j : Fin (m + 1), ∑ s : Fin (κ + 1), ∑ x : N2.Site (l + 1), ∑ μ : Fin 4, ∑ ν : Fin 4,
          if μ < ν then 1 - nReTr (tplaq (gl (V, Q)) (ix j s, x) μ ν) else 0 := by
    rw [Fintype.sum_prod_type, ← (ixE m κ).sum_comp, Fintype.sum_prod_type]
    rfl
  have cnt : (∑ _t : Fin (m * (κ + 1) + κ + 1), ∑ _x : N2.Site (l + 1), c)
      = ∑ _j : Fin (m + 1), ∑ _s : Fin (κ + 1), ∑ _x : N2.Site (l + 1), c := by
    rw [← (ixE m κ).sum_comp, Fintype.sum_prod_type]
  unfold Wil.wilsonH action4 spt blockH
  rw [all, ← hc, cnt]
  simp only [blk, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-! ## the loop -/

theorem list_blocks (f : ℕ → SUc) (n k : ℕ) :
    ((List.range (n * k)).map f).prod
      = ((List.range n).map fun a => ((List.range k).map fun s => f (a * k + s)).prod).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, List.prod_append, List.map_map, ih,
      List.range_succ, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rfl

theorem tline_blocks (V : Fz l m) (Q : Fr l m κ) (y : N2.Site (l + 1)) (j₀ : Fin (m + 1))
    (n : ℕ) :
    ((List.range (n * (κ + 1))).map fun i : ℕ =>
        gl (V, Q) ((tm (ix j₀ (0 : Fin (κ + 1))) i, y), 0)).prod
      = long bline Q y j₀ n := by
  rw [list_blocks]
  unfold long bline
  congr 1
  refine List.map_congr_left fun a _ => ?_
  congr 1
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply, tm_ix, gl_zero]

theorem rect_blocks (V : Fz l m) (Q : Fr l m κ) (x : Fin 3 → Fin (l + 1)) (j₀ : Fin (m + 1))
    (μ : Fin 3) (R n : ℕ) :
    Confinement.rectangle (Bridge.Φ (gl (V, Q))) x (ix j₀ (0 : Fin (κ + 1))) μ R (n * (κ + 1))
      = long bline Q x j₀ n * side V x (tm j₀ n) μ R
          * (long bline Q (endpt x μ R) j₀ n)⁻¹ * (side V x j₀ μ R)⁻¹ := by
  have gen : ∀ (U : Lk l m κ → SUc) (t₀ : Fin (m * (κ + 1) + κ + 1)) (T : ℕ),
      Confinement.rectangle (Bridge.Φ U) x t₀ μ R T
        = ((List.range T).map fun i : ℕ => U ((tm t₀ i, x), 0)).prod
          * ((List.range R).map fun r : ℕ => U ((tm t₀ T, endpt x μ r), μ.succ)).prod
          * (((List.range T).map fun i : ℕ => U ((tm t₀ i, endpt x μ R), 0)).prod)⁻¹
          * (((List.range R).map fun r : ℕ => U ((t₀, endpt x μ r), μ.succ)).prod)⁻¹ :=
    fun U t₀ T => rfl
  have top : tm (ix j₀ (0 : Fin (κ + 1))) (n * (κ + 1)) = ix (tm j₀ n) (0 : Fin (κ + 1)) := by
    have := tm_ix j₀ n (0 : Fin (κ + 1))
    rwa [Fin.val_zero, add_zero] at this
  have sd : ∀ j : Fin (m + 1),
      ((List.range R).map fun r : ℕ =>
          gl (V, Q) ((ix j (0 : Fin (κ + 1)), endpt x μ r), μ.succ)).prod = side V x j μ R := by
    intro j
    unfold side
    congr 1
    refine List.map_congr_left fun r _ => ?_
    rw [gl_succ, Fin.cons_zero]
  rw [gen, tline_blocks, tline_blocks, top, sd, sd]

theorem muW_bound (β C ρ : ℝ) (h : SlabCond l κ β C ρ) (x : Fin 3 → Fin (l + 1))
    (j₀ : Fin (m + 1)) (μ : Fin 3) (R : ℕ) {n : ℕ} (hn : n ≤ m + 1) :
    |Wil.muW (L := l + 1) (N := m * (κ + 1) + κ + 1) β
        (Bridge.wloop (m := m * (κ + 1) + κ) x (ix j₀ (0 : Fin (κ + 1))) μ R (n * (κ + 1)))|
      ≤ (Rank.n : ℝ) ^ 3
          * ((Rank.n : ℝ) ^ 2 * (C * ρ ^ (N2.tdist x (endpt x μ R)))) ^ n := by
  set W := Bridge.wloop (m := m * (κ + 1) + κ) x (ix j₀ (0 : Fin (κ + 1))) μ R (n * (κ + 1))
    with hW
  set K := (Rank.n : ℝ) ^ 3
    * ((Rank.n : ℝ) ^ 2 * (C * ρ ^ (N2.tdist x (endpt x μ R)))) ^ n with hK
  have cH : Continuous (Wil.wilsonH (L := l + 1) (N := m * (κ + 1) + κ + 1) β) := by
    have e : (Wil.wilsonH (L := l + 1) (N := m * (κ + 1) + κ + 1) β)
        = fun U => -(β * ∑ p : Wil.PI (l + 1) (m * (κ + 1) + κ + 1), Wil.ptm U p) :=
      funext (Wil.wilsonH_eq β)
    rw [e]
    exact (continuous_const.mul (continuous_finsetSum _ fun p _ => Wil.continuous_ptm p)).neg
  have cE : Continuous fun U : Lk l m κ → SUc => Real.exp (Wil.wilsonH β U) :=
    Real.continuous_exp.comp cH
  have cF : Continuous fun U : Lk l m κ → SUc => W U * Real.exp (Wil.wilsonH β U) :=
    (cont_wloop _ _ _ _ _).mul cE
  have split : ∀ (F : (Lk l m κ → SUc) → ℝ), Continuous F →
      ∫ U, F U ∂(Measure.pi fun _ : Lk l m κ => haarSU3)
        = ∫ V, ∫ Q, F (gl (V, Q)) ∂(μR l m κ) ∂(μF l m) := by
    intro F hF
    have hi : Integrable (fun z : Fz l m × Fr l m κ => F (gl z)) ((μF l m).prod (μR l m κ)) :=
      integ (hF.comp continuous_gl)
    rw [← map_gl, integral_map continuous_gl.measurable.aemeasurable hF.aestronglyMeasurable,
      integral_prod _ hi]
  set w : Fz l m → Fin (m + 1) → Blk l κ → ℝ := fun V j q =>
    Real.exp (blockH β (V j) (V (j + 1)) q) with hw
  set Z : Fz l m → Fin (m + 1) → ℝ := fun V j => ∫ q, w V j q ∂(νB l κ) with hZ
  have cw : ∀ V j, Continuous (w V j) := fun V j => Real.continuous_exp.comp (cont_blockH β _ _)
  have Zp : ∀ V j, 0 < Z V j := fun V j => integral_exp_pos (integ (cw V j))
  have ew : ∀ (V : Fz l m) (Q : Fr l m κ),
      Real.exp (Wil.wilsonH β (gl (V, Q)))
        = Real.exp (spt (κ := κ) β V) * ∏ j, w V j (Q j) := fun V Q => by
    rw [wilson_split, Real.exp_add, Real.exp_sum]
  have den : ∀ V : Fz l m, ∫ Q, Real.exp (Wil.wilsonH β (gl (V, Q))) ∂(μR l m κ)
      = Real.exp (spt (κ := κ) β V) * ∏ j, Z V j := by
    intro V
    simp only [ew]
    rw [integral_const_mul]
    congr 1
    exact integral_fintype_prod_eq_prod (fun j q => w V j q)
  have num : ∀ V : Fz l m,
      ‖∫ Q, W (gl (V, Q)) * Real.exp (Wil.wilsonH β (gl (V, Q))) ∂(μR l m κ)‖
        ≤ K * ∫ Q, Real.exp (Wil.wilsonH β (gl (V, Q))) ∂(μR l m κ) := by
    intro V
    have e : ∀ Q : Fr l m κ, W (gl (V, Q)) * Real.exp (Wil.wilsonH β (gl (V, Q)))
        = Real.exp (spt (κ := κ) β V)
          * (nReTr (long bline Q x j₀ n * side V x (tm j₀ n) μ R
              * (long bline Q (endpt x μ R) j₀ n)⁻¹ * (side V x j₀ μ R)⁻¹)
            * ∏ j, w V j (Q j)) := fun Q => by
      have l1 : W (gl (V, Q)) = nReTr (long bline Q x j₀ n * side V x (tm j₀ n) μ R
          * (long bline Q (endpt x μ R) j₀ n)⁻¹ * (side V x j₀ μ R)⁻¹) := by
        rw [hW]
        unfold Bridge.wloop
        rw [rect_blocks, Bridge.normTr_re]
      rw [ew, l1]; ring
    rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, den, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have c := loop_bound (ν := νB l κ) (line := bline) (w := w V) (Z := Z V)
      (B := C * ρ ^ (N2.tdist x (endpt x μ R))) cont_bline (cw V) (fun _ => rfl)
      (fun j => (Zp V j).le) x (endpt x μ R)
      (fun j a b c d => h (V j) (V (j + 1)) x (endpt x μ R) a b c d) j₀ hn
      (side V x (tm j₀ n) μ R) (side V x j₀ μ R)
    calc _ ≤ Real.exp (spt (κ := κ) β V) * (K * ∏ j, Z V j) :=
          mul_le_mul_of_nonneg_left c (Real.exp_pos _).le
      _ = K * (Real.exp (spt (κ := κ) β V) * ∏ j, Z V j) := by ring
  have Z0 : 0 < ∫ U, Real.exp (Wil.wilsonH β U) ∂(Measure.pi fun _ : Lk l m κ => haarSU3) :=
    integral_exp_pos (integ cE)
  have e : Wil.muW (L := l + 1) (N := m * (κ + 1) + κ + 1) β W
      = (∫ U, W U * Real.exp (Wil.wilsonH β U) ∂(Measure.pi fun _ : Lk l m κ => haarSU3))
        / ∫ U, Real.exp (Wil.wilsonH β U) ∂(Measure.pi fun _ : Lk l m κ => haarSU3) := rfl
  rw [e, abs_div, abs_of_pos Z0, div_le_iff₀ Z0, split _ cF, split _ cE,
    ← integral_const_mul, ← Real.norm_eq_abs]
  have iE : Integrable (fun z : Fz l m × Fr l m κ => Real.exp (Wil.wilsonH β (gl z)))
      ((μF l m).prod (μR l m κ)) := integ (cE.comp continuous_gl)
  exact norm_integral_le_of_norm_le (iE.integral_prod_left.const_mul K) (ae_of_all _ num)

/-! ## one layer: the condition does hold when `24 β < N²` -/

theorem cond_one_of_twoPt {β C ρ : ℝ} {hL : 2 ≤ l + 1} (h2 : TwoPt (m := 1) β C ρ hL) :
    SlabCond l 0 β (4 * C) ρ := by
  intro a b x y p q r s
  set V : SpCfg (l + 1) 2 := ![a, b] with hV
  have main := pair_bound h2 V 0 x y p q r s
  set μ := (Measure.pi fun _ : N2.Site (l + 1) => (haarSU3 : Measure SUc)) with hμ
  have mp : MeasurePreserving (fun z : Blk l 0 => z.1 0) (νB l 0) μ := by
    have f : MeasurePreserving (fun z : Blk l 0 => z.1) (νB l 0)
        (Measure.pi fun _ : Fin 1 => μ) := measurePreserving_fst
    exact (measurePreserving_eval (fun _ : Fin 1 => μ) 0).comp f
  have tr : ∀ F : (N2.Site (l + 1) → SUc) → ℂ, Continuous F →
      ∫ z, F (z.1 0) ∂(νB l 0) = ∫ g, F g ∂μ := by
    intro F hF
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable hF.aestronglyMeasurable]
  have eH : ∀ z : Blk l 0, blockH β a b z = N2.slabH (layer hL V 0) β (z.1 0) := by
    intro z
    have lo : ∀ p, full a b z (0 : Fin 1).castSucc p = a p := fun p => by
      unfold full; rw [Fin.snoc_castSucc, Fin.cons_zero]
    have hi : ∀ p, full a b z (0 : Fin 1).succ p = b p := fun p => by
      unfold full
      rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, Fin.snoc_last]
    unfold blockH tms N2.slabH
    rw [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, Fintype.sum_prod_type]
    simp only [lo, hi]
    have t : ∀ (x : N2.Site (l + 1)) (i : Fin 3),
        nReTr (z.1 0 x * b (x, i) * (z.1 0 (N2.shift x i))⁻¹ * (a (x, i))⁻¹)
          = N2.term (layer hL V 0) (z.1 0) (x, i) / Rank.n := fun x i => rfl
    simp only [t, ← Finset.sum_div]
    ring
  have eb : ∀ (z : Blk l 0) (y : N2.Site (l + 1)), bline z y = z.1 0 y := by
    intro z y
    unfold bline
    simp
  have e1 : ∫ z, pr bline x y p q r s z * (Real.exp (blockH (κ := 0) β a b z) : ℂ) ∂(νB l 0)
      = ∫ g, pair x y p q r s g * (wl hL β V 0 g : ℂ) ∂μ := by
    rw [← tr (fun g => pair x y p q r s g * (wl hL β V 0 g : ℂ))
      ((cont_pair x y p q r s).mul (Complex.continuous_ofReal.comp (cont_wl hL β V 0)))]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [pr, pair, wl, eb, eH]
  have e2 : ∫ z, Real.exp (blockH (κ := 0) β a b z) ∂(νB l 0) = Zl hL β V 0 := by
    rw [show Zl hL β V 0 = ∫ g, wl hL β V 0 g ∂μ from rfl, ← mp.map_eq, integral_map mp.measurable.aemeasurable
      (cont_wl hL β V 0).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [eH, wl])
  rw [e1, e2]
  exact main

end YMN.Thick

/-- **Conditional area law from a thick slab**, for every `SU(Nc)`, `Nc ≥ 3`, and every `β ≥ 0`.
If blocks of `κ + 1` time layers satisfy the slab condition with constants `C`, `ρ`, then Wilson
loops of width `R ≥ R0` and height `n (κ + 1)` decay like `exp (-σ R n)`. -/
theorem area_law_of_thick_slab (Nc : ℕ) (hNc : 3 ≤ Nc) (κ : ℕ) (β C ρ : ℝ) (C0 : 0 ≤ C)
    (ρ0 : 0 < ρ) (ρ1 : ρ < 1) :
    letI : YMN.Rank := ⟨Nc, hNc⟩
    ∃ σ : ℝ, 0 < σ ∧ ∃ R0 : ℕ, ∀ (l m R n : ℕ), YMN.Thick.SlabCond l κ β C ρ →
      R0 ≤ R → R ≤ (l + 1) / 2 → n ≤ m + 1 →
      ∀ (x : Fin 3 → Fin (l + 1)) (j₀ : Fin (m + 1)) (μ : Fin 3),
        |YMN.Wil.muW (L := l + 1) (N := m * (κ + 1) + κ + 1) β
            (YMN.Bridge.wloop (m := m * (κ + 1) + κ) x (YMN.Thick.ix j₀ (0 : Fin (κ + 1))) μ R
              (n * (κ + 1)))|
          ≤ (Nc : ℝ) ^ 3 * Real.exp (-(σ * ((R : ℝ) * n))) := by
  letI : YMN.Rank := ⟨Nc, hNc⟩
  set s := Real.sqrt ρ with hs
  have s0 : 0 < s := Real.sqrt_pos.2 ρ0
  have s1 : s < 1 := by
    have := Real.sqrt_lt_sqrt ρ0.le ρ1
    rwa [Real.sqrt_one] at this
  have ss : s * s = ρ := Real.mul_self_sqrt ρ0.le
  set A := (Nc : ℝ) ^ 2 * C with hA
  have A0 : 0 ≤ A := by positivity
  obtain ⟨R0, hR0⟩ := exists_pow_lt_of_lt_one (x := 1 / (A + 1)) (by positivity) s1
  refine ⟨-Real.log s, neg_pos.2 (Real.log_neg s0 s1), R0, ?_⟩
  intro l m R n h hR hRl hn x j₀ μ
  have main := YMN.Thick.muW_bound β C ρ h x j₀ μ R hn
  rw [YMN.Area.tdist_end x μ hRl] at main
  refine main.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have key : (Nc : ℝ) ^ 2 * (C * ρ ^ R) ≤ s ^ R := by
    have small : A * s ^ R ≤ 1 := by
      have a : s ^ R ≤ 1 / (A + 1) := (pow_le_pow_of_le_one s0.le s1.le hR).trans hR0.le
      have b : A * s ^ R ≤ A * (1 / (A + 1)) := mul_le_mul_of_nonneg_left a A0
      have c : A * (1 / (A + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      exact b.trans c
    have e : (Nc : ℝ) ^ 2 * (C * ρ ^ R) = (A * s ^ R) * s ^ R := by
      rw [hA, ← ss, mul_pow]; ring
    rw [e]
    exact (mul_le_mul_of_nonneg_right small (pow_nonneg s0.le _)).trans (le_of_eq (one_mul _))
  have ex : Real.exp (-(-Real.log s * ((R : ℝ) * n))) = (s ^ R) ^ n := by
    rw [neg_mul, neg_neg, ← pow_mul, mul_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log s0]
  rw [ex]
  have base : 0 ≤ (Nc : ℝ) ^ 2 * (C * ρ ^ R) := by positivity
  exact pow_le_pow_left₀ base key n

/-- the slab condition is not empty: it holds for one layer when `24 β < Nc²` -/
theorem slab_condition_one_layer (Nc : ℕ) (hNc : 3 ≤ Nc) (β : ℝ) (h0 : 0 ≤ β)
    (h1 : 24 * β < (Nc : ℝ) ^ 2) :
    letI : YMN.Rank := ⟨Nc, hNc⟩
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ l : ℕ, 1 ≤ l → YMN.Thick.SlabCond l 0 β C ρ := by
  letI : YMN.Rank := ⟨Nc, hNc⟩
  obtain ⟨C, C0, slab⟩ := slab_mass_gap_SUN Nc hNc β h0 h1
  set ρ := (1 + 12 * β / ((Nc : ℝ) ^ 2 - 12 * β)) / 2 with hρ
  have den : 0 < (Nc : ℝ) ^ 2 - 12 * β := by linarith
  have θ0 : 0 ≤ 12 * β / ((Nc : ℝ) ^ 2 - 12 * β) := div_nonneg (by linarith) den.le
  have θ1 : 12 * β / ((Nc : ℝ) ^ 2 - 12 * β) < 1 := by rw [div_lt_one den]; linarith
  refine ⟨4 * C, ρ, by positivity, by rw [hρ]; linarith, by rw [hρ]; linarith, fun l hl => ?_⟩
  have hL : 2 ≤ l + 1 := by omega
  have h2 : YMN.Area.TwoPt (m := 1) β C ρ hL := by
    intro V t y z a b a' b' φ ψ hφ hψ
    exact slab (l + 1) hL _ _ _ _ y z a b a' b' φ ψ hφ hψ
  exact YMN.Thick.cond_one_of_twoPt h2

#print axioms area_law_of_thick_slab
#print axioms slab_condition_one_layer

/-- **Both statements together** for `48 β < Nc²`: the transfer-operator gap, uniform in the
spatial size (`YM_N2Gap`), and the area law for all rectangles (`YM_AreaFull`). -/
theorem gap_and_area_SUN (Nc : ℕ) (hNc : 3 ≤ Nc) (β : ℝ) (h0 : 0 ≤ β)
    (h1 : 48 * β < (Nc : ℝ) ^ 2) :
    letI : YMN.Rank := ⟨Nc, hNc⟩
    (∀ (L : ℕ) [NeZero L], 2 ≤ L →
      YMN.HasGap (YMN.Tphys L β)
        (-Real.log ((1 + 36 * β / ((Nc : ℝ) ^ 2 - 12 * β)) / 2))) ∧
    (∃ σ : ℝ, 0 < σ ∧ ∃ K : ℝ, ∀ (l R T : ℕ), 1 ≤ l → R ≤ (l + 1) / 2 → T ≤ (l + 1) / 2 →
      ∀ (x : Fin 3 → Fin (l + 1)) (t₀ : Fin (l + 1)) (μ : Fin 3),
        |YMN.Wil.muW (L := l + 1) (N := l + 1) β (YMN.Bridge.wloop x t₀ μ R T)|
          ≤ K * Real.exp (-(σ * ((R : ℝ) * T)))) :=
  ⟨fun L _ hL => mass_gap_SUN_N2 Nc hNc L hL β h0 h1,
    area_law_all_loops_SUN Nc hNc β h0 (by linarith)⟩

#print axioms gap_and_area_SUN
