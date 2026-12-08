import Mathlib
import YmProof.SUN.YM_UniformGap
import YmProof.YM_SUN

open MeasureTheory InnerProductSpace Filter Topology

set_option maxHeartbeats 1000000

/-!
# SU(3): a much wider strong-coupling window, `gap_uniform_wide`

For all `L ≥ 2` and `0 ≤ β ≤ 2/15`, the physical transfer operator `Tphys L β` has
`HasGap (Tphys L β) (Real.log (10/9))`.

The new input is a single-link influence bound that uses the exact second moment of a
linear field on SU(3) (`YM_SUN.suN_moment`). The rest follows `YM_Dobrushin`,
`YM_Wilson_Decay`, `YM_Moment`, `YM_UniformGap` with the constants changed.
`gap_uniform` (`β ≤ 1/36`, every `L ≥ 1`) is unchanged.
-/

namespace YMN
variable [Rank]
namespace Wide

/-! ## 1. numerics -/

theorem row_num (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 2 / 15) :
    18 * (β * Real.exp (3 * β) * Real.sqrt 2 / 6) ≤ 22 / 25 := by
  have hs : Real.sqrt 2 ≤ 71 / 50 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h10 : Real.exp (1 / 10) ≤ 10 / 9 := by
    refine (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_
    norm_num
  have he : Real.exp (3 * β) ≤ 153 / 100 := by
    calc Real.exp (3 * β) ≤ Real.exp ((4 : ℕ) * (1 / 10)) := by
          apply Real.exp_le_exp.2; push_cast; linarith
      _ = Real.exp (1 / 10) ^ 4 := Real.exp_nat_mul _ _
      _ ≤ (10 / 9) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le h10 4
      _ ≤ 153 / 100 := by norm_num
  have a : β * Real.exp (3 * β) ≤ 2 / 15 * (153 / 100) :=
    mul_le_mul h1 he (Real.exp_pos _).le (by norm_num)
  have b : β * Real.exp (3 * β) * Real.sqrt 2 ≤ 2 / 15 * (153 / 100) * (71 / 50) :=
    mul_le_mul a hs (Real.sqrt_nonneg _) (by norm_num)
  linarith

/-! ## 2. the single link -/

theorem lf_trace (A : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) (u : SUc) :
    YM.SUNLink.trField (N := Rank.n) A u = (Matrix.trace (A * u.1)).re / (Rank.n : ℝ) := rfl

theorem hr_trace (g : SUc) : nReTr g = (Matrix.trace g.1).re / (Rank.n : ℝ) := rfl

theorem lin_dir (a b u : SUc) :
    nReTr (a * u * b) = YM.SUNLink.trField (N := Rank.n) (b * a : SUc).1 u := by
  rw [hr_trace, lf_trace]
  have e : (a * u * b : SUc).1 = a.1 * u.1 * b.1 := rfl
  have e' : (b * a : SUc).1 = b.1 * a.1 := rfl
  rw [e, e', Matrix.trace_mul_cycle]

theorem lin_inv (a b u : SUc) :
    nReTr (a * u⁻¹ * b) = YM.SUNLink.trField (N := Rank.n) (a⁻¹ * b⁻¹ : SUc).1 u := by
  rw [hr_trace, lf_trace]
  have e : (a * u⁻¹ * b : SUc).1 = a.1 * star u.1 * b.1 := rfl
  have e' : (a⁻¹ * b⁻¹ : SUc).1 = star a.1 * star b.1 := rfl
  have e2 : star (a.1 * star u.1 * b.1) = star b.1 * u.1 * star a.1 := by
    rw [star_mul, star_mul, star_star, Matrix.mul_assoc]
  have e3 : (Matrix.trace (a.1 * star u.1 * b.1)).re
      = (Matrix.trace (star (a.1 * star u.1 * b.1))).re := by
    rw [Matrix.star_eq_conjTranspose (a.1 * star u.1 * b.1), Matrix.trace_conjTranspose,
      Complex.star_def, Complex.conj_re]
  rw [e, e', e3, e2, Matrix.trace_mul_cycle]

theorem lf_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin Rank.n) (Fin Rank.n) ℂ) (β : ℝ)
    (u : SUc) :
    YM.SUNLink.trField (N := Rank.n) ((β : ℂ) • ∑ p ∈ s, M p) u
      = β * ∑ p ∈ s, YM.SUNLink.trField (N := Rank.n) (M p) u := by
  simp only [lf_trace]
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.re_sum, ← Finset.sum_div, mul_div_assoc]

/-- squared Frobenius norm -/
noncomputable def frob (A : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) : ℝ :=
  ∑ a, ∑ b, Complex.normSq (A a b)

theorem frob_unit (W : SUc) : frob W.1 = (Rank.n : ℝ) := by
  have h : W.1 * star W.1 = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 W.2).1
  have row : ∀ a, ∑ b, Complex.normSq (W.1 a b) = 1 := by
    intro a
    have h2 := congrFun (congrFun h a) a
    rw [Matrix.mul_apply] at h2
    simp only [Matrix.star_apply, Matrix.one_apply_eq] at h2
    have h3 : ((∑ b, Complex.normSq (W.1 a b) : ℝ) : ℂ) = 1 := by
      push_cast
      rw [← h2]
      exact Finset.sum_congr rfl fun b _ => by rw [Complex.star_def, Complex.mul_conj]
    exact_mod_cast h3
  unfold frob
  simp only [row, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem normSq_sub_le' (a b : ℂ) :
    Complex.normSq (a - b) ≤ 2 * (Complex.normSq a + Complex.normSq b) := by
  have h1 := Complex.normSq_add a b
  have h2 := Complex.normSq_sub a b
  have h3 := Complex.normSq_nonneg (a + b)
  linarith

theorem frob_sub_unit (W W' : SUc) : frob (W.1 - W'.1) ≤ 4 * (Rank.n : ℝ) := by
  have : frob (W.1 - W'.1) ≤ 2 * (frob W.1 + frob W'.1) := by
    unfold frob
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← mul_add]
    exact normSq_sub_le' _ _
  rw [frob_unit, frob_unit] at this
  linarith

theorem normSq_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    Complex.normSq (∑ p ∈ s, f p) ≤ (s.card : ℝ) * ∑ p ∈ s, Complex.normSq (f p) := by
  simp only [Complex.normSq_eq_norm_sq]
  have a : ‖∑ p ∈ s, f p‖ ^ 2 ≤ (∑ p ∈ s, ‖f p‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  exact a.trans sq_sum_le_card_mul_sum_sq

theorem frob_sum_le {ι : Type*} (s : Finset ι) (M M' : ι → SUc) (β : ℝ) :
    frob ((β : ℂ) • ∑ p ∈ s, ((M' p).1 - (M p).1)) ≤ 4 * (Rank.n : ℝ) * β ^ 2 * (s.card : ℝ) ^ 2 := by
  have entry : ∀ a b : Fin Rank.n,
      Complex.normSq (((β : ℂ) • ∑ p ∈ s, ((M' p).1 - (M p).1)) a b)
        ≤ β ^ 2 * ((s.card : ℝ) *
            ∑ p ∈ s, Complex.normSq (((M' p).1 - (M p).1) a b)) := by
    intro a b
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, ← sq]
    exact mul_le_mul_of_nonneg_left (normSq_sum_le s _) (sq_nonneg _)
  have h1 : frob ((β : ℂ) • ∑ p ∈ s, ((M' p).1 - (M p).1))
      ≤ β ^ 2 * ((s.card : ℝ) * ∑ p ∈ s, frob ((M' p).1 - (M p).1)) := by
    unfold frob
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => entry a b).trans
      (le_of_eq ?_)
    simp only [← Finset.mul_sum]
    congr 2
    calc ∑ a : Fin Rank.n, ∑ b : Fin Rank.n, ∑ p ∈ s, Complex.normSq (((M' p).1 - (M p).1) a b)
        = ∑ a : Fin Rank.n, ∑ p ∈ s, ∑ b : Fin Rank.n, Complex.normSq (((M' p).1 - (M p).1) a b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have h2 : ∑ p ∈ s, frob ((M' p).1 - (M p).1) ≤ (s.card : ℝ) * (4 * (Rank.n : ℝ)) := by
    refine (Finset.sum_le_sum fun p _ => frob_sub_unit (M' p) (M p)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  refine h1.trans ?_
  have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) s.card)
  have := mul_le_mul_of_nonneg_left this (sq_nonneg β)
  exact this.trans (le_of_eq (by ring))

/-- The measurable structure used by the project is the subtype one. -/
theorem meas_eq : (instMeasurableSpaceSU3 : MeasurableSpace SUc) = Subtype.instMeasurableSpace := by
  have : BorelSpace (Matrix (Fin Rank.n) (Fin Rank.n) ℂ) :=
    inferInstanceAs (BorelSpace (Fin Rank.n → Fin Rank.n → ℂ))
  have b : @BorelSpace SUc _ Subtype.instMeasurableSpace := Subtype.borelSpace _
  exact instBorelSU3.measurable_eq.trans b.measurable_eq.symm

theorem link_bound3 (A H : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) (f : SUc → ℝ) (hf : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C)
    (c M R V : ℝ) (hM : ∀ U, |f U - c| ≤ M)
    (hR : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ U : SUc,
      |YM.SUNLink.trField (N := Rank.n) A U + s * YM.SUNLink.trField (N := Rank.n) H U| ≤ R)
    (hV : (∑ i, ∑ j, Complex.normSq (H i j)) / (2 * (Rank.n : ℝ) ^ 3) ≤ V) (hVpos : 0 < V) :
    |YM.SUNLink.tmean haarSU3 f (YM.SUNLink.trField (N := Rank.n) (A + H))
        - YM.SUNLink.tmean haarSU3 f (YM.SUNLink.trField (N := Rank.n) A)|
      ≤ M * Real.sqrt (Real.exp R * V) := by
  have key : ∀ (m : MeasurableSpace SUc), m = Subtype.instMeasurableSpace →
      ∀ (μ : @Measure SUc m), @IsProbabilityMeasure SUc m μ →
      @Measure.IsMulLeftInvariant SUc m _ μ → @Measurable SUc ℝ m _ f →
      |@YM.SUNLink.tmean SUc m μ f (YM.SUNLink.trField (N := Rank.n) (A + H))
          - @YM.SUNLink.tmean SUc m μ f (YM.SUNLink.trField (N := Rank.n) A)|
        ≤ M * Real.sqrt (Real.exp R * V) := by
    intro m hm μ hμ hμ' hfm
    subst hm
    exact @YM.SUNLink.suN_link_bound_explicit Rank.n Rank.two_lt μ hμ hμ' A H f
      (@YM.SUNLink.Bdd.mk SUc Subtype.instMeasurableSpace f hfm hfb) c M R V hM hR hV hVpos
  exact key _ meas_eq haarSU3 inferInstance inferInstance hf

/-! ## 3. plaquettes through one link -/

section Wilson

variable {L N : ℕ} [NeZero L] [NeZero N]

theorem fin_add_one_ne {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) : a + 1 ≠ a := by
  intro h
  have h1 : (1 : Fin n) = 0 := add_left_cancel (a := a) (by rw [h, add_zero])
  have := congrArg Fin.val h1
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  exact one_ne_zero this

theorem tshift_ne (hL : 2 ≤ L) (hN : 2 ≤ N) (x : TSite L N) (κ : Fin 4) : tshift x κ ≠ x := by
  induction κ using Fin.cases with
  | zero =>
    intro h
    have h1 : x.1 + 1 = x.1 := by
      have := congrArg Prod.fst h
      simpa [tshift] using this
    exact fin_add_one_ne hN _ h1
  | succ i =>
    intro h
    have h1 : shift3 x.2 i = x.2 := by
      have := congrArg Prod.snd h
      simpa [tshift] using this
    have h2 := congrFun h1 i
    rw [shift3, Function.update_self] at h2
    exact fin_add_one_ne hL _ h2

theorem of_dir (f : SUc → SUc) (a b : SUc) (h : ∀ u, f u = a * u * b) :
    ∃ W : SUc, ∀ u : SUc, nReTr (f u) = YM.SUNLink.trField (N := Rank.n) W.1 u :=
  ⟨b * a, fun u => by rw [h u, lin_dir]⟩

theorem of_inv (f : SUc → SUc) (a b : SUc) (h : ∀ u, f u = a * u⁻¹ * b) :
    ∃ W : SUc, ∀ u : SUc, nReTr (f u) = YM.SUNLink.trField (N := Rank.n) W.1 u :=
  ⟨a⁻¹ * b⁻¹, fun u => by rw [h u, lin_inv]⟩

theorem plaq_linear (hL : 2 ≤ L) (hN : 2 ≤ N) (U : TLink L N → SUc) (i : TLink L N)
    (p : Wil.PI L N) (hlt : p.2.1 < p.2.2) (hi : i ∈ Wil.plk p) :
    ∃ W : SUc, ∀ u : SUc,
      nReTr (tplaq (Function.update U i u) p.1 p.2.1 p.2.2) = YM.SUNLink.trField (N := Rank.n) W.1 u := by
  obtain ⟨x, μ, ν⟩ := p
  dsimp only at hlt hi ⊢
  have hμν : μ ≠ ν := hlt.ne
  have d12 : ((x, μ) : TLink L N) ≠ (tshift x μ, ν) := fun h => hμν (congrArg Prod.snd h)
  have d13 : ((x, μ) : TLink L N) ≠ (tshift x ν, μ) := fun h =>
    tshift_ne hL hN x ν (congrArg Prod.fst h).symm
  have d14 : ((x, μ) : TLink L N) ≠ (x, ν) := fun h => hμν (congrArg Prod.snd h)
  have d23 : ((tshift x μ, ν) : TLink L N) ≠ (tshift x ν, μ) := fun h =>
    hμν (congrArg Prod.snd h).symm
  have d24 : ((tshift x μ, ν) : TLink L N) ≠ (x, ν) := fun h =>
    tshift_ne hL hN x μ (congrArg Prod.fst h)
  have d34 : ((tshift x ν, μ) : TLink L N) ≠ (x, ν) := fun h => hμν (congrArg Prod.snd h)
  rw [Wil.mem_plk_iff] at hi
  have hi' : i = (x, μ) ∨ i = (tshift x μ, ν) ∨ i = (tshift x ν, μ) ∨ i = (x, ν) := by
    simpa only [Prod.ext_iff] using hi
  unfold tplaq
  rcases hi' with rfl | rfl | rfl | rfl
  · refine of_dir _ 1 (U (tshift x μ, ν) * (U (tshift x ν, μ))⁻¹ * (U (x, ν))⁻¹) (fun u => ?_)
    rw [Function.update_self, Function.update_of_ne d12.symm, Function.update_of_ne d13.symm,
      Function.update_of_ne d14.symm]
    simp only [one_mul, mul_assoc]
  · refine of_dir _ (U (x, μ)) ((U (tshift x ν, μ))⁻¹ * (U (x, ν))⁻¹) (fun u => ?_)
    rw [Function.update_self, Function.update_of_ne d12, Function.update_of_ne d23.symm,
      Function.update_of_ne d24.symm]
    simp only [mul_assoc]
  · refine of_inv _ (U (x, μ) * U (tshift x μ, ν)) ((U (x, ν))⁻¹) (fun u => ?_)
    rw [Function.update_self, Function.update_of_ne d13, Function.update_of_ne d23,
      Function.update_of_ne d34.symm]
  · refine of_inv _ (U (x, μ) * U (tshift x μ, ν) * (U (tshift x ν, μ))⁻¹) 1 (fun u => ?_)
    rw [Function.update_self, Function.update_of_ne d14, Function.update_of_ne d24,
      Function.update_of_ne d34, mul_one]

/-- the Wilson action seen by one link is a linear field plus a constant -/
theorem local_field (hL : 2 ≤ L) (hN : 2 ≤ N) (β : ℝ) (hβ : 0 ≤ β)
    (U : TLink L N → SUc) (i : TLink L N) :
    ∃ M : Wil.PI L N → SUc,
      (∀ p ∈ Wil.pof i, ∀ u : SUc, nReTr (tplaq (Function.update U i u) p.1 p.2.1 p.2.2)
          = YM.SUNLink.trField (N := Rank.n) (M p).1 u) ∧
      ∃ c : ℝ,
      (∀ u, Wil.wilsonH β (Function.update U i u)
          = YM.SUNLink.trField (N := Rank.n) ((β : ℂ) • ∑ p ∈ Wil.pof i, (M p).1) u + c) ∧
      (∀ u, |YM.SUNLink.trField (N := Rank.n) ((β : ℂ) • ∑ p ∈ Wil.pof i, (M p).1) u| ≤ 6 * β) := by
  have hex : ∀ p : Wil.PI L N, ∃ W : SUc, p ∈ Wil.pof i → ∀ u : SUc,
      nReTr (tplaq (Function.update U i u) p.1 p.2.1 p.2.2) = YM.SUNLink.trField (N := Rank.n) W.1 u := by
    intro p
    by_cases hp : p ∈ Wil.pof i
    · obtain ⟨hlt, hmem⟩ := (Finset.mem_filter.1 hp).2
      obtain ⟨W, hW⟩ := plaq_linear hL hN U i p hlt hmem
      exact ⟨W, fun _ => hW⟩
    · exact ⟨1, fun h => absurd h hp⟩
  choose M hM using hex
  have val : ∀ u : SUc, YM.SUNLink.trField (N := Rank.n) ((β : ℂ) • ∑ p ∈ Wil.pof i, (M p).1) u
      = β * ∑ p ∈ Wil.pof i,
          nReTr (tplaq (Function.update U i u) p.1 p.2.1 p.2.2) := by
    intro u
    rw [lf_sum]
    exact congrArg (β * ·) (Finset.sum_congr rfl fun p hp => (hM p hp u).symm)
  obtain ⟨rest, hrest⟩ : ∃ rest : ℝ, rest = ∑ p ∈ Finset.univ.filter
      (fun p : Wil.PI L N => ¬ (p.2.1 < p.2.2 ∧ i ∈ Wil.plk p)), Wil.ptm U p := ⟨_, rfl⟩
  refine ⟨M, hM, -(β * (((Wil.pof i).card : ℝ) + rest)), fun u => ?_, fun u => ?_⟩
  · have split := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Wil.PI L N => p.2.1 < p.2.2 ∧ i ∈ Wil.plk p)
      (fun p => Wil.ptm (Function.update U i u) p)
    have first : ∑ p ∈ Finset.univ.filter
          (fun p : Wil.PI L N => p.2.1 < p.2.2 ∧ i ∈ Wil.plk p),
          Wil.ptm (Function.update U i u) p
        = ((Wil.pof i).card : ℝ) - ∑ p ∈ Wil.pof i,
            nReTr (tplaq (Function.update U i u) p.1 p.2.1 p.2.2) := by
      have e : ∀ p ∈ Wil.pof i, Wil.ptm (Function.update U i u) p
          = 1 - nReTr (tplaq (Function.update U i u) p.1 p.2.1 p.2.2) := by
        intro p hp
        have hlt := ((Finset.mem_filter.1 hp).2).1
        simp only [Wil.ptm, if_pos hlt]
      have e0 : Finset.univ.filter (fun p : Wil.PI L N => p.2.1 < p.2.2 ∧ i ∈ Wil.plk p)
          = Wil.pof i := by
        unfold Wil.pof
        first | rfl | congr
      rw [e0, Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    have second : ∑ p ∈ Finset.univ.filter
          (fun p : Wil.PI L N => ¬ (p.2.1 < p.2.2 ∧ i ∈ Wil.plk p)),
          Wil.ptm (Function.update U i u) p = rest := by
      rw [hrest]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := (Finset.mem_filter.1 hp).2
      by_cases hlt : p.2.1 < p.2.2
      · have hi : i ∉ Wil.plk p := fun h => hp' ⟨hlt, h⟩
        exact Wil.ptm_congr fun k hk => by
          have hki : k ≠ i := fun h => hi (h ▸ hk)
          simp [Function.update_apply, hki]
      · simp only [Wil.ptm, if_neg hlt]
    rw [Wil.wilsonH_eq, val, ← split, first, second]
    ring
  · rw [val, abs_mul, abs_of_nonneg hβ, mul_comm 6 β]
    refine mul_le_mul_of_nonneg_left ?_ hβ
    calc |∑ p ∈ Wil.pof i, nReTr (tplaq (Function.update U i u) p.1 p.2.1 p.2.2)|
        ≤ ∑ p ∈ Wil.pof i,
            |nReTr (tplaq (Function.update U i u) p.1 p.2.1 p.2.2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ Wil.pof i, (1 : ℝ) := Finset.sum_le_sum fun p _ =>
          abs_le.2 ⟨neg_one_le_nReTr _, nReTr_le_one _⟩
      _ ≤ 6 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Wil.card_pof_le i

/-! ## 4. the sharper influence bound -/

theorem infl_wide (hL : 2 ≤ L) (hN : 2 ≤ N) (β : ℝ) (h0 : 0 ≤ β) :
    Dob.Infl haarSU3 (Wil.wilsonH (L := L) (N := N) β)
      (fun i j => (β * Real.exp (3 * β) * Real.sqrt 2 / 6) * (Wil.nn i j : ℝ)) := by
  intro i j hji U V hUV h D hh hD
  obtain ⟨MU, hMU, cU, hU, hUb⟩ := local_field hL hN β h0 U i
  obtain ⟨MV, hMV, cV, hV, hVb⟩ := local_field hL hN β h0 V i
  -- plaquettes that do not see `j` keep the same matrix
  set MV' : Wil.PI L N → SUc := fun p => if j ∈ Wil.plk p then MV p else MU p with hMV'
  have same : ∀ p ∈ Wil.pof i, ∀ u : SUc,
      YM.SUNLink.trField (N := Rank.n) (MV' p).1 u = YM.SUNLink.trField (N := Rank.n) (MV p).1 u := by
    intro p hp u
    by_cases hj : j ∈ Wil.plk p
    · simp only [hMV', if_pos hj]
    · simp only [hMV', if_neg hj]
      rw [← hMU p hp u, ← hMV p hp u]
      have hlt := ((Finset.mem_filter.1 hp).2).1
      have hc : Wil.ptm (Function.update U i u) p = Wil.ptm (Function.update V i u) p :=
        Wil.ptm_congr fun k hk => by
          have hkj : k ≠ j := fun h => hj (h ▸ hk)
          by_cases hki : k = i
          · subst hki; simp
          · simp [Function.update_of_ne hki, hUV k hkj]
      simp only [Wil.ptm, if_pos hlt] at hc
      linarith
  set AU : Matrix (Fin Rank.n) (Fin Rank.n) ℂ := (β : ℂ) • ∑ p ∈ Wil.pof i, (MU p).1 with hAU
  set AV : Matrix (Fin Rank.n) (Fin Rank.n) ℂ := (β : ℂ) • ∑ p ∈ Wil.pof i, (MV' p).1 with hAV'
  have fieldV : ∀ u : SUc, YM.SUNLink.trField (N := Rank.n) AV u
      = YM.SUNLink.trField (N := Rank.n) ((β : ℂ) • ∑ p ∈ Wil.pof i, (MV p).1) u := by
    intro u
    rw [hAV', lf_sum, lf_sum]
    exact congrArg (β * ·) (Finset.sum_congr rfl fun p hp => same p hp u)
  replace hV : ∀ u, Wil.wilsonH β (Function.update V i u)
      = YM.SUNLink.trField (N := Rank.n) AV u + cV := fun u => by rw [fieldV]; exact hV u
  replace hVb : ∀ u, |YM.SUNLink.trField (N := Rank.n) AV u| ≤ 6 * β := fun u => by
    rw [fieldV]; exact hVb u
  obtain ⟨H, hH⟩ : ∃ H : Matrix (Fin Rank.n) (Fin Rank.n) ℂ, H = AV - AU := ⟨_, rfl⟩
  have hAV : AV = AU + H := by rw [hH]; abel
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (Wil.nn i j : ℝ) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _)
    (hD (Classical.arbitrary SUc) (Classical.arbitrary SUc))
  have hHs : H = (β : ℂ) • ∑ p ∈ Wil.pset i j, ((MV' p).1 - (MU p).1) := by
    rw [hH, hAV', hAU, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    symm
    refine Finset.sum_subset (fun p hp => ?_) (fun p hp hnp => ?_)
    · have h' := (Finset.mem_filter.1 hp).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h'.1, h'.2.1⟩
    · have h' := (Finset.mem_filter.1 hp).2
      have hj : j ∉ Wil.plk p := fun hj =>
        hnp (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'.1, h'.2, hj⟩)
      simp only [hMV', if_neg hj, sub_self]
  have hfrob : frob H ≤ 4 * (Rank.n : ℝ) * β ^ 2 * n ^ 2 := by
    rw [hHs, hn]
    exact frob_sum_le _ MU MV' β
  have nuEq : ∀ (W : TLink L N → SUc) (A : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) (c : ℝ),
      (∀ u, Wil.wilsonH β (Function.update W i u) = YM.SUNLink.trField (N := Rank.n) A u + c) →
      Dob.nu haarSU3 (Wil.wilsonH β) i W h
        = YM.SUNLink.tmean haarSU3 h (YM.SUNLink.trField (N := Rank.n) A) := by
    intro W A c hW
    have e : (fun u : SUc => Real.exp (Wil.wilsonH β (Function.update W i u)))
        = fun u => Real.exp c * Real.exp (YM.SUNLink.trField (N := Rank.n) A u) :=
      funext fun u => by rw [hW u, Real.exp_add, mul_comm]
    show Wil.avg haarSU3 (fun u : SUc => Real.exp (Wil.wilsonH β (Function.update W i u))) h = _
    rw [e]
    exact Wil.avg_scale haarSU3 _ h (Real.exp_pos c)
  show |Dob.nu haarSU3 (Wil.wilsonH β) i U h - Dob.nu haarSU3 (Wil.wilsonH β) i V h|
    ≤ β * Real.exp (3 * β) * Real.sqrt 2 / 6 * (Wil.nn i j : ℝ) * D
  rw [← hn]
  rw [nuEq U AU cU hU, nuEq V AV cV hV, abs_sub_comm]
  have hrhs : 0 ≤ β * Real.exp (3 * β) * Real.sqrt 2 / 6 * n * D := by
    have := Real.sqrt_nonneg (2 : ℝ)
    have := (Real.exp_pos (3 * β)).le
    positivity
  rcases (mul_nonneg h0 hn0).lt_or_eq with hpos | hz
  swap
  · have hH0 : H = 0 := by
      rcases mul_eq_zero.1 hz.symm with hb | hn'
      · rw [hHs, hb]; simp
      · have : Wil.pset i j = ∅ := by
          apply Finset.card_eq_zero.1
          have : (Wil.nn i j : ℝ) = 0 := by rw [← hn]; exact hn'
          exact_mod_cast this
        rw [hHs, this]; simp
    rw [hAV, hH0, add_zero, sub_self, abs_zero]
    exact hrhs
  obtain ⟨c, hc⟩ := Wil.exists_mid hh hD
  have hR : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u : SUc,
      |YM.SUNLink.trField (N := Rank.n) AU u + s * YM.SUNLink.trField (N := Rank.n) H u| ≤ 6 * β := by
    intro s hs u
    have e : YM.SUNLink.trField (N := Rank.n) AU u + s * YM.SUNLink.trField (N := Rank.n) H u
        = (1 - s) * YM.SUNLink.trField (N := Rank.n) AU u + s * YM.SUNLink.trField (N := Rank.n) AV u := by
      rw [hAV, YM.SUNLink.trField_add]; ring
    have h1s : 0 ≤ 1 - s := by linarith [hs.2]
    rw [e]
    calc |(1 - s) * YM.SUNLink.trField (N := Rank.n) AU u + s * YM.SUNLink.trField (N := Rank.n) AV u|
        ≤ |(1 - s) * YM.SUNLink.trField (N := Rank.n) AU u|
            + |s * YM.SUNLink.trField (N := Rank.n) AV u| := abs_add_le _ _
      _ = (1 - s) * |YM.SUNLink.trField (N := Rank.n) AU u|
            + s * |YM.SUNLink.trField (N := Rank.n) AV u| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1s, abs_of_nonneg hs.1]
      _ ≤ (1 - s) * (6 * β) + s * (6 * β) :=
          add_le_add (mul_le_mul_of_nonneg_left (hUb u) h1s)
            (mul_le_mul_of_nonneg_left (hVb u) hs.1)
      _ = 6 * β := by ring
  have hVsq : (∑ a, ∑ b, Complex.normSq (H a b)) / (2 * (Rank.n : ℝ) ^ 3)
      ≤ 2 / 9 * (β * n) ^ 2 := by
    have e : (∑ a, ∑ b, Complex.normSq (H a b)) = frob H := rfl
    have hr : (3 : ℝ) ≤ (Rank.n : ℝ) := by exact_mod_cast Rank.two_lt
    have h9 : (9 : ℝ) ≤ (Rank.n : ℝ) ^ 2 := by nlinarith
    have hden : (0 : ℝ) < 2 * (Rank.n : ℝ) ^ 3 := by
      have := rank_pos
      positivity
    rw [e, div_le_iff₀ hden]
    refine hfrob.trans ?_
    have hk : (0 : ℝ) ≤ (Rank.n : ℝ) * (β * n) ^ 2 :=
      mul_nonneg rank_pos.le (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h9 hk]
  have key := link_bound3 AU H h hh.1 hh.2 c (D / 2) (6 * β) (2 / 9 * (β * n) ^ 2) hc hR hVsq
    (mul_pos (by norm_num) (pow_pos hpos 2))
  rw [← hAV] at key
  refine key.trans (le_of_eq ?_)
  have e1 : Real.sqrt (Real.exp (6 * β) * (2 / 9 * (β * n) ^ 2))
      = Real.exp (3 * β) * (Real.sqrt 2 / 3 * (β * n)) := by
    rw [Real.sqrt_eq_iff_mul_self_eq]
    · have e6 : Real.exp (6 * β) = Real.exp (3 * β) * Real.exp (3 * β) := by
        rw [← Real.exp_add]; ring_nf
      have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [e6]
      linear_combination
        (-(Real.exp (3 * β) * Real.exp (3 * β) * (β * n) ^ 2 / 9)) * s2
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) (sq_nonneg _))
    · have := Real.sqrt_nonneg (2 : ℝ)
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (by positivity) (mul_nonneg h0 hn0))
  rw [e1]
  ring

theorem sum_C_wide (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 2 / 15) (i : TLink L N) :
    ∑ j ∈ Finset.univ.erase i,
      (β * Real.exp (3 * β) * Real.sqrt 2 / 6) * (Wil.nn i j : ℝ) ≤ 22 / 25 := by
  rw [← Finset.mul_sum]
  have hS : (∑ j ∈ Finset.univ.erase i, (Wil.nn i j : ℝ)) ≤ 18 := by
    exact_mod_cast Wil.sum_nn_le i
  have hc : 0 ≤ β * Real.exp (3 * β) * Real.sqrt 2 / 6 := by
    have := Real.sqrt_nonneg (2 : ℝ)
    have := (Real.exp_pos (3 * β)).le
    positivity
  refine (mul_le_mul_of_nonneg_left hS hc).trans (le_trans (le_of_eq ?_) (row_num β h0 h1))
  ring

end Wilson
end Wide
end YMN

namespace YMN
variable [Rank]
namespace Dob

section Dyn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [MeasurableSpace X] [Nonempty X]
variable (ρ : Measure X) [IsProbabilityMeasure ρ]
variable {C : ι → ι → ℝ}

theorem dobrushin_wide {H : (ι → X) → ℝ} (hH : Bdd H) (hC : ∀ i j, 0 ≤ C i j)
    (hInf : Infl ρ H C) (A B : Finset ι) (d : ι → ℕ) (R : ℕ)
    (hdA : ∀ i ∈ A, d i = 0) (hdB : ∀ i ∈ B, R ≤ d i)
    (hd : ∀ i j, j ≠ i → C i j ≠ 0 → d j ≤ d i + 1)
    (hsum : ∀ i, ∑ j ∈ Finset.univ.erase i, C i j ≤ 22 / 25)
    {f g : (ι → X) → ℝ} (hf : Bdd f) (hg : Bdd g) {δ : ι → ℝ} (hδ0 : ∀ j, 0 ≤ δ j)
    (hosc : Osc f δ) (hδA : ∀ j, j ∉ A → δ j = 0)
    (hgB : ∀ U V, (∀ k ∈ B, U k = V k) → g U = g V) {M : ℝ} (hM : 0 ≤ M)
    (hgM : ∀ U V, |g U - g V| ≤ M) :
    |mu ρ H (fun U => f U * g U) - mu ρ H f * mu ρ H g|
      ≤ 90 * M * (∑ j, δ j) * (9 / 10) ^ R := by
  have hRHS : 0 ≤ 90 * M * (∑ j, δ j) * (9 / 10 : ℝ) ^ R := by
    have : 0 ≤ ∑ j, δ j := Finset.sum_nonneg fun j _ => hδ0 j
    positivity
  by_cases hconst : ∀ U V, g U = g V
  · rw [cov_const ρ hH hf hconst, sub_self, abs_zero]; exact hRHS
  have hMpos : 0 < M := by
    rcases hM.lt_or_eq with h | h
    · exact h
    · exfalso; apply hconst; intro U V
      have := hgM U V
      rw [← h] at this
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    apply hconst; intro U V
    have : U = V := funext fun k => isEmptyElim k
    rw [this]
  obtain ⟨U0⟩ : Nonempty (ι → X) := inferInstance
  have hbdd : BddBelow (Set.range g) :=
    ⟨g U0 - M, by
      rintro _ ⟨U, rfl⟩
      have := abs_le.1 (hgM U U0)
      linarith [this.1]⟩
  obtain ⟨m, hm_le, hm_ge⟩ : ∃ m : ℝ, (∀ U, m ≤ g U) ∧ (∀ U, g U - M ≤ m) :=
    ⟨⨅ U, g U, fun U => ciInf_le hbdd U, fun U => le_ciInf fun V => by
      have := abs_le.1 (hgM U V)
      linarith [this.2]⟩
  let gt : (ι → X) → ℝ := fun U => g U - m + M
  have hgt : Bdd gt := (hg.sub (Bdd.const m)).add (Bdd.const M)
  have hlo : ∀ U, M ≤ gt U := fun U => by have := hm_le U; simp only [gt]; linarith
  have hhi : ∀ U, gt U ≤ 2 * M := fun U => by have := hm_ge U; simp only [gt]; linarith
  have hgtB : ∀ U V, (∀ k ∈ B, U k = V k) → gt U = gt V := fun U V h => by
    simp only [gt]; rw [hgB U V h]
  -- covariance reduces to the shifted function
  have hcov : mu ρ H (fun U => f U * g U) - mu ρ H f * mu ρ H g
      = mu ρ H (fun U => f U * gt U) - mu ρ H f * mu ρ H gt := by
    have e1 : (fun U => f U * g U) = fun U => f U * gt U + (m - M) * f U :=
      funext fun U => by simp only [gt]; ring
    have e2 : g = fun U => gt U + (m - M) := funext fun U => by simp only [gt]; ring
    have a1 := mu_add ρ hH (hf.mul hgt) ((Bdd.const (m - M)).mul hf)
    have a2 := mu_add ρ hH hgt (Bdd.const (m - M))
    have a3 := mu_const_mul ρ (H := H) f (m - M)
    have a4 := mu_const ρ hH (m - M)
    rw [e1, a1, a3]
    conv_lhs => rw [e2]
    rw [a2, a4]
    ring
  rw [hcov, cov_eq ρ hH hf hgt hMpos hlo, abs_mul]
  -- weights
  let w : ι → ℝ := fun j => (10 / 9 : ℝ) ^ (d j)
  have hw1 : ∀ j, 1 ≤ w j := fun j => one_le_pow₀ (by norm_num)
  have hθ : ∀ i, ∑ j ∈ Finset.univ.erase i, C i j * w j ≤ (44 / 45) * w i := by
    intro i
    have hwi : 0 ≤ w i := le_trans zero_le_one (hw1 i)
    have h1 : ∀ j ∈ Finset.univ.erase i, C i j * w j ≤ C i j * ((10 / 9) * w i) := by
      intro j hj
      by_cases h0 : C i j = 0
      · rw [h0]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (hC i j)
        have := hd i j (Finset.ne_of_mem_erase hj) h0
        show (10 / 9 : ℝ) ^ (d j) ≤ (10 / 9) * (10 / 9 : ℝ) ^ (d i)
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) this
    have h2 : ∑ j ∈ Finset.univ.erase i, C i j * w j
        ≤ (∑ j ∈ Finset.univ.erase i, C i j) * ((10 / 9) * w i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum h1
    have h3 := mul_le_mul_of_nonneg_right (hsum i) (by positivity : (0 : ℝ) ≤ (10 / 9) * w i)
    linarith
  have hr : ∀ j ∈ B, 1 ≤ (9 / 10 : ℝ) ^ R * w j := by
    intro j hj
    have h1 : (10 / 9 : ℝ) ^ R ≤ w j := pow_le_pow_right₀ (by norm_num) (hdB j hj)
    have h2 : (9 / 10 : ℝ) ^ R * (10 / 9) ^ R = 1 := by rw [← mul_pow]; norm_num
    have h3 : (0 : ℝ) < (9 / 10) ^ R := by positivity
    calc (1 : ℝ) = (9 / 10 : ℝ) ^ R * (10 / 9) ^ R := h2.symm
      _ ≤ (9 / 10 : ℝ) ^ R * w j := mul_le_mul_of_nonneg_left h1 h3.le
  have hΦ : ∑ j, w j * δ j = ∑ j, δ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ A
    · simp only [w, hdA j hj, pow_zero, one_mul]
    · rw [hδA j hj]; simp
  have hcomp := comparison ρ hH hgt hMpos hlo hhi B hgtB hC hInf (w := w) hw1
    (θ := 44 / 45) (by norm_num) hθ (r := (9 / 10 : ℝ) ^ R) (by positivity) hr hf hδ0 hosc
  have hmg : |mu ρ H gt| ≤ 2 * M :=
    mu_abs_le ρ hH hgt (fun U => by
      rw [abs_of_pos (lt_of_lt_of_le hMpos (hlo U))]; exact hhi U)
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  have hε : 0 < ε' / (2 * M) := by positivity
  have h := hcomp _ hε
  rw [hΦ] at h
  have e : (1 - (44 / 45 : ℝ)) = 1 / 45 := by norm_num
  rw [e] at h
  calc |mu ρ H gt| * |mu ρ (Hlog H gt) f - mu ρ H f|
      ≤ (2 * M) * ((9 / 10 : ℝ) ^ R * ((∑ j, δ j) / (1 / 45)) + ε' / (2 * M)) :=
        mul_le_mul hmg h (abs_nonneg _) (by positivity)
    _ = 90 * M * (∑ j, δ j) * (9 / 10 : ℝ) ^ R + ε' := by
        field_simp
        ring

end Dyn
end Dob
end YMN

namespace YMN
variable [Rank]
namespace Wil
section Wilson

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **B1** : Dobrushin–Theorem D for the 4D Wilson measure, all `L`, `N ≥ 1`, `0 ≤ β ≤ 2/15` -/
theorem wilson_D_wide (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 2 / 15) (hL : 2 ≤ L) (hN : 2 ≤ N)
    (A B : Finset (TLink L N)) (d : TLink L N → ℕ) (R : ℕ)
    (hdA : ∀ i ∈ A, d i = 0) (hdB : ∀ i ∈ B, R ≤ d i)
    (hd : ∀ i j, j ≠ i → Share i j → d j ≤ d i + 1)
    {f g : (TLink L N → SUc) → ℝ} (hf : Dob.Bdd f) (hg : Dob.Bdd g)
    {δ : TLink L N → ℝ} (hδ0 : ∀ j, 0 ≤ δ j) (hosc : Dob.Osc f δ)
    (hδA : ∀ j, j ∉ A → δ j = 0)
    (hgB : ∀ U V, (∀ k ∈ B, U k = V k) → g U = g V) {M : ℝ} (hM : 0 ≤ M)
    (hgM : ∀ U V, |g U - g V| ≤ M) :
    |muW β (fun U => f U * g U) - muW β f * muW β g|
      ≤ 90 * M * (∑ j, δ j) * (9 / 10) ^ R := by
  have hC : ∀ i j : TLink L N, 0 ≤ (β * Real.exp (3 * β) * Real.sqrt 2 / 6) * (nn i j : ℝ) := fun i j => by positivity
  exact Dob.dobrushin_wide haarSU3 (C := fun i j => (β * Real.exp (3 * β) * Real.sqrt 2 / 6) * (nn i j : ℝ))
    (wilsonH_bdd h0) hC (Wide.infl_wide hL hN β h0) A B d R hdA hdB
    (fun i j hji hCne => hd i j hji (share_of_nn (fun hn => hCne (by simp [hn]))))
    (fun i => Wide.sum_C_wide β h0 h1 i) hf hg hδ0 hosc hδA hgB hM hgM

theorem wilson_decay_wide (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 2 / 15) (hL : 2 ≤ L) (hN : 2 ≤ N)
    {F G : SliceConfig L → ℝ} (hF : Dob.Bdd F) (hG : Dob.Bdd G) {a b : ℝ}
    (hFa : ∀ u, |F u| ≤ a) (hGb : ∀ u, |G u| ≤ b) (t0 t1 : Fin N) :
    |muW β (fun U : TLink L N → SUc => F (uSlice U t0) * G (uSlice U t1))
        - muW β (fun U : TLink L N → SUc => F (uSlice U t0))
          * muW β (fun U : TLink L N → SUc => G (uSlice U t1))|
      ≤ 90 * (2 * b) * ((Fintype.card (SliceIdx L) : ℝ) * (2 * a))
          * (9 / 10) ^ (min (t1 - t0).val (t0 - t1).val) := by
  classical
  have ha0 : 0 ≤ a := le_trans (abs_nonneg _) (hFa (fun _ => 1))
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hGb (fun _ => 1))
  obtain ⟨A, hA⟩ : ∃ A : Finset (TLink L N), A = Finset.univ.image
      (fun e : SliceIdx L => (((t0, e.1), e.2.succ) : TLink L N)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset (TLink L N), B = Finset.univ.image
      (fun e : SliceIdx L => (((t1, e.1), e.2.succ) : TLink L N)) := ⟨_, rfl⟩
  have hfm : Dob.Bdd (fun U : TLink L N → SUc => F (uSlice U t0)) :=
    ⟨Measurable.comp (g := F) (f := fun U : TLink L N → SUc => uSlice U t0)
      hF.1 (measurable_uSlice t0), a, fun U => hFa _⟩
  have hgm : Dob.Bdd (fun U : TLink L N → SUc => G (uSlice U t1)) :=
    ⟨Measurable.comp (g := G) (f := fun U : TLink L N → SUc => uSlice U t1)
      hG.1 (measurable_uSlice t1), b, fun U => hGb _⟩
  have hdA : ∀ i ∈ A, (fun l : TLink L N => cdist t0 l.1.1) i = 0 := by
    intro i hi
    rw [hA] at hi
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hi
    exact cdist_self t0
  have hdB : ∀ i ∈ B, min (t1 - t0).val (t0 - t1).val ≤ (fun l : TLink L N => cdist t0 l.1.1) i := by
    intro i hi
    rw [hB] at hi
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hi
    exact le_refl _
  have hd : ∀ i j : TLink L N, j ≠ i → Share i j →
      (fun l : TLink L N => cdist t0 l.1.1) j ≤ (fun l : TLink L N => cdist t0 l.1.1) i + 1 := by
    intro i j _ hs
    obtain ⟨p, _, hi, hj⟩ := hs
    show cdist t0 j.1.1 ≤ cdist t0 i.1.1 + 1
    rcases time_mem hi with h1' | h1' <;> rcases time_mem hj with h2' | h2'
    · rw [h1', h2']; omega
    · rw [h1', h2']; exact (cdist_succ t0 p.1.1).1.trans (le_refl _)
    · rw [h1', h2']; exact (cdist_succ t0 p.1.1).2
    · rw [h1', h2']; omega
  obtain ⟨δ, hδ⟩ : ∃ δ : TLink L N → ℝ, δ = fun j => if j ∈ A then 2 * a else 0 := ⟨_, rfl⟩
  have hδ0 : ∀ j, 0 ≤ δ j := fun j => by
    rw [hδ]; dsimp only; split_ifs
    · linarith
    · exact le_rfl
  have hδA : ∀ j, j ∉ A → δ j = 0 := fun j hj => by
    rw [hδ]; dsimp only; rw [if_neg hj]
  have hosc : Dob.Osc (fun U : TLink L N → SUc => F (uSlice U t0)) δ := by
    intro j U V hUV
    by_cases hj : j ∈ A
    · have : δ j = 2 * a := by rw [hδ]; dsimp only; rw [if_pos hj]
      rw [this]
      calc |F (uSlice U t0) - F (uSlice V t0)| ≤ |F (uSlice U t0)| + |F (uSlice V t0)| :=
            abs_sub _ _
        _ ≤ 2 * a := by linarith [hFa (uSlice U t0), hFa (uSlice V t0)]
    · have e : uSlice U t0 = uSlice V t0 := by
        funext e
        have hne : (((t0, e.1), e.2.succ) : TLink L N) ≠ j := fun h => hj (by
          rw [hA]; exact Finset.mem_image.2 ⟨e, Finset.mem_univ _, h⟩)
        exact hUV _ hne
      show |F (uSlice U t0) - F (uSlice V t0)| ≤ δ j
      rw [e, sub_self, abs_zero, hδA j hj]
  have hgB : ∀ U V : TLink L N → SUc, (∀ k ∈ B, U k = V k) →
      G (uSlice U t1) = G (uSlice V t1) := by
    intro U V hUV
    have e : uSlice U t1 = uSlice V t1 := by
      funext e
      exact hUV _ (by rw [hB]; exact Finset.mem_image.2 ⟨e, Finset.mem_univ _, rfl⟩)
    rw [e]
  have hM : (0 : ℝ) ≤ 2 * b := by linarith
  have hgM : ∀ U V : TLink L N → SUc, |G (uSlice U t1) - G (uSlice V t1)| ≤ 2 * b := fun U V =>
    calc |G (uSlice U t1) - G (uSlice V t1)| ≤ |G (uSlice U t1)| + |G (uSlice V t1)| :=
          abs_sub _ _
      _ ≤ 2 * b := by linarith [hGb (uSlice U t1), hGb (uSlice V t1)]
  have key := wilson_D_wide β h0 h1 hL hN A B (fun l : TLink L N => cdist t0 l.1.1)
    (min (t1 - t0).val (t0 - t1).val) hdA hdB hd hfm hgm hδ0 hosc hδA hgB hM hgM
  have hsum : ∑ j, δ j ≤ (Fintype.card (SliceIdx L) : ℝ) * (2 * a) := by
    have e : ∑ j, δ j = ∑ j ∈ A, 2 * a := by
      rw [hδ]
      simp only [Finset.sum_ite_mem, Finset.univ_inter]
    rw [e, Finset.sum_const, nsmul_eq_mul]
    have hc : (A.card : ℝ) ≤ (Fintype.card (SliceIdx L) : ℝ) := by
      have : A.card ≤ Fintype.card (SliceIdx L) := by
        rw [hA]
        exact Finset.card_image_le.trans (by rw [Finset.card_univ])
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hc (by linarith)
  refine key.trans ?_
  have hp : 0 ≤ (9 / 10 : ℝ) ^ (min (t1 - t0).val (t0 - t1).val) := by positivity
  have h32 : 0 ≤ 90 * (2 * b) := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum h32) hp

end Wilson
end Wil
end YMN

namespace YMN
variable [Rank]
namespace Moment

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **C5** -/
theorem moment_gap_wide (A : H →L[ℝ] H) (hsa : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) (g : H) {K : ℝ}
    (hK : ∀ t : ℕ, 1 ≤ t → ⟪g, (A ^ t) g⟫_ℝ ≤ K * (9 / 10) ^ t) :
    ⟪g, A g⟫_ℝ ≤ (9 / 10) * ‖g‖ ^ 2 := by
  by_cases hg : g = 0
  · subst hg; simp
  have hb0 : 0 < ‖g‖ ^ 2 := pow_pos (norm_pos_iff.2 hg) 2
  have hb1 : 0 ≤ ⟪g, A g⟫_ℝ := by
    rw [← real_inner_comm g (A g)]; exact hpos g
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ⟪g, A g⟫_ℝ / ‖g‖ ^ 2 := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  -- r^(2^n) ≤ b_{2^n} / ‖g‖²
  have hind : ∀ n : ℕ, r ^ (2 ^ n) ≤ ⟪g, (A ^ (2 ^ n)) g⟫_ℝ / ‖g‖ ^ 2 := by
    intro n
    induction n with
    | zero => simp [hr]
    | succ n ih =>
      have e2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      have h1 : r ^ (2 ^ (n + 1)) = (r ^ (2 ^ n)) ^ 2 := by
        rw [pow_succ, pow_mul]
      have h2 : (r ^ (2 ^ n)) ^ 2 ≤ (⟪g, (A ^ (2 ^ n)) g⟫_ℝ / ‖g‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg hr0 _) ih 2
      have hcs := moment_cs A hsa g (2 ^ n)
      have h3 : (⟪g, (A ^ (2 ^ n)) g⟫_ℝ / ‖g‖ ^ 2) ^ 2
          ≤ ⟪g, (A ^ (2 ^ n + 2 ^ n)) g⟫_ℝ / ‖g‖ ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) hb0]
        calc ⟪g, (A ^ (2 ^ n)) g⟫_ℝ ^ 2 * ‖g‖ ^ 2
            ≤ (‖g‖ ^ 2 * ⟪g, (A ^ (2 ^ n + 2 ^ n)) g⟫_ℝ) * ‖g‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hcs hb0.le
          _ = ⟪g, (A ^ (2 ^ n + 2 ^ n)) g⟫_ℝ * (‖g‖ ^ 2) ^ 2 := by ring
      rw [h1, e2]
      exact h2.trans h3
  -- (10/9 r)^(2^n) ≤ K / ‖g‖²
  have hbound : ∀ n : ℕ, (r * (10 / 9)) ^ (2 ^ n) ≤ K / ‖g‖ ^ 2 := by
    intro n
    have hK' := hK (2 ^ n) (Nat.one_le_two_pow)
    have h0 : ⟪g, (A ^ (2 ^ n)) g⟫_ℝ / ‖g‖ ^ 2 ≤ K * (9 / 10) ^ (2 ^ n) / ‖g‖ ^ 2 := by
      first
        | exact div_le_div_of_nonneg_right hK' hb0.le
        | exact (div_le_div_iff_of_pos_right hb0).2 hK'
        | (gcongr)
    have h1 := (hind n).trans h0
    have h2 : (r * (10 / 9)) ^ (2 ^ n) = r ^ (2 ^ n) * (10 / 9) ^ (2 ^ n) := mul_pow _ _ _
    rw [h2]
    calc r ^ (2 ^ n) * (10 / 9) ^ (2 ^ n)
        ≤ (K * (9 / 10) ^ (2 ^ n) / ‖g‖ ^ 2) * (10 / 9) ^ (2 ^ n) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = K / ‖g‖ ^ 2 := by
          have : (9 / 10 : ℝ) ^ (2 ^ n) * (10 / 9) ^ (2 ^ n) = 1 := by
            rw [← mul_pow]; norm_num
          calc K * (9 / 10) ^ (2 ^ n) / ‖g‖ ^ 2 * (10 / 9) ^ (2 ^ n)
              = K / ‖g‖ ^ 2 * ((9 / 10) ^ (2 ^ n) * (10 / 9) ^ (2 ^ n)) := by ring
            _ = K / ‖g‖ ^ 2 := by rw [this, mul_one]
  have hρ : r * (10 / 9) ≤ 1 := by
    by_contra hcon
    have hρ1 : 1 < r * (10 / 9) := lt_of_not_ge hcon
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K / ‖g‖ ^ 2) hρ1
    have hn2 : n ≤ 2 ^ n := by
      first
        | exact (Nat.lt_two_pow_self).le
        | exact (Nat.lt_two_pow n).le
        | exact (Nat.lt_pow_self (by norm_num)).le
    have := pow_le_pow_right₀ hρ1.le hn2
    have := hbound n
    linarith
  have hr1 : r ≤ 9 / 10 := by linarith
  rw [hr, div_le_iff₀ hb0] at hr1
  linarith

end Moment
end YMN

namespace YMN
variable [Rank]
namespace UG

section Wide
variable {L : ℕ} [NeZero L] {β : ℝ} {ψ : SliceConfig L → ℝ} {cmin cmax lam1 : ℝ}

theorem nlim_bound_wide (hD : PD L β ψ cmin cmax lam1) (hβ : 0 ≤ β) (hβ1 : β ≤ 2 / 15) (hL : 2 ≤ L)
    {F : SliceConfig L → ℝ} (hF : Measurable F) {a : ℝ} (ha0 : 0 ≤ a)
    (hFa : ∀ u, |F u| ≤ a) (s : ℕ) :
    (∫ x, ∫ y, F x * Kk β s x y * F y * (ψ y * ψ x) ∂(μSlice L) ∂(μSlice L))
        / ‖Tphys L β‖ ^ (s + 1)
      - (∫ x, F x * (ψ x * ψ x) ∂(μSlice L)) * (∫ x, F x * (ψ x * ψ x) ∂(μSlice L))
      ≤ 90 * (2 * a) * ((Fintype.card (SliceIdx L) : ℝ) * (2 * a)) * (9 / 10) ^ (s + 1) := by
  have hlam := hD.lam_pos
  have hlam0 : ‖Tphys L β‖ ≠ 0 := hlam.ne'
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ x, F x * (ψ x * ψ x) ∂(μSlice L) := ⟨_, rfl⟩
  obtain ⟨Nl, hNl⟩ : ∃ Nl : ℝ,
      Nl = ∫ x, ∫ y, F x * Kk β s x y * F y * (ψ y * ψ x) ∂(μSlice L) ∂(μSlice L) := ⟨_, rfl⟩
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ,
      Kb = 90 * (2 * a) * ((Fintype.card (SliceIdx L) : ℝ) * (2 * a)) * (9 / 10) ^ (s + 1) :=
    ⟨_, rfl⟩
  rw [← hc, ← hNl, ← hKb]
  obtain ⟨Nm, hNm⟩ : ∃ Nm : ℕ → ℝ, ∀ j, Nm j
      = ∫ x, ∫ y, F x * Kk β s x y * F y * Kk β (j + 1) y x ∂(μSlice L) ∂(μSlice L) :=
    ⟨fun j => ∫ x, ∫ y, F x * Kk β s x y * F y * Kk β (j + 1) y x ∂(μSlice L) ∂(μSlice L),
      fun j => rfl⟩
  obtain ⟨Dj, hDj⟩ : ∃ Dj : ℕ → ℝ, ∀ j, Dj j
      = ∫ x, Kk β (j + (s + 1) + 1) x x ∂(μSlice L) :=
    ⟨fun j => ∫ x, Kk β (j + (s + 1) + 1) x x ∂(μSlice L), fun j => rfl⟩
  obtain ⟨nj, hnj⟩ : ∃ nj : ℕ → ℝ, ∀ j, nj j
      = ∫ x, F x * Kk β (j + (s + 1) + 1) x x ∂(μSlice L) :=
    ⟨fun j => ∫ x, F x * Kk β (j + (s + 1) + 1) x x ∂(μSlice L), fun j => rfl⟩
  have hA : Tendsto (fun j : ℕ => Nm j / ‖Tphys L β‖ ^ (j + 2)) atTop (𝓝 Nl) := by
    have h := num_tendsto hD hβ hF hF ha0 ha0 hFa hFa s
    rw [← hNl] at h
    refine h.congr (fun j => ?_)
    simp only [hNm]
  have hB : Tendsto (fun j : ℕ => nj j / ‖Tphys L β‖ ^ (j + (s + 1) + 2)) atTop (𝓝 c) := by
    have h := (diag_tendsto hD hβ hF ha0 hFa).comp (tendsto_add_atTop_nat (s + 1))
    rw [← hc] at h
    refine h.congr (fun j => ?_)
    simp only [hnj, Function.comp_apply]
  have hCt : Tendsto (fun j : ℕ => Dj j / ‖Tphys L β‖ ^ (j + (s + 1) + 2)) atTop (𝓝 1) := by
    have h := (diag_tendsto hD hβ (F := fun _ => (1 : ℝ)) measurable_const zero_le_one
      (fun _ => by simp)).comp (tendsto_add_atTop_nat (s + 1))
    have e2 : ∫ x, (fun _ : SliceConfig L => (1 : ℝ)) x * (ψ x * ψ x) ∂(μSlice L) = 1 := by
      calc ∫ x, (fun _ : SliceConfig L => (1 : ℝ)) x * (ψ x * ψ x) ∂(μSlice L)
          = ∫ x, ψ x ^ 2 ∂(μSlice L) := integral_congr_ae (ae_of_all _ fun x => by ring)
        _ = 1 := hD.norm1
    rw [e2] at h
    refine h.congr (fun j => ?_)
    simp only [hDj, Function.comp_apply, one_mul]
  have hne1 : (1 : ℝ) * ‖Tphys L β‖ ^ (s + 1) ≠ 0 :=
    mul_ne_zero one_ne_zero (pow_ne_zero _ hlam0)
  have hlim := (hA.div (hCt.mul_const (‖Tphys L β‖ ^ (s + 1))) hne1).sub
    ((hB.div hCt one_ne_zero).mul (hB.div hCt one_ne_zero))
  have ha2 : 0 ≤ 2 * a := by linarith
  have hK0 : 0 ≤ 90 * (2 * a) * ((Fintype.card (SliceIdx L) : ℝ) * (2 * a)) :=
    mul_nonneg (mul_nonneg (by norm_num) ha2) (mul_nonneg (Nat.cast_nonneg _) ha2)
  have key : ∀ j : ℕ, s ≤ j →
      |Nm j / Dj j - (nj j / Dj j) * (nj j / Dj j)| ≤ Kb := by
    intro j hj
    have htN : s + 1 < s + 1 + (j + 1) + 1 := by omega
    have h2 := Corr.muW_two (N := s + 1 + (j + 1) + 1) β hF hF hFa hFa s (j + 1) rfl htN
    have h1F := Corr.muW_one_F (N := s + 1 + (j + 1) + 1) β hF hFa (j + (s + 1) + 1) (by omega)
    have h1G := Corr.muW_one_G (N := s + 1 + (j + 1) + 1) β hF hFa (s + 1)
      (j + (s + 1) + 1) (by omega) htN
    have hdec := Wil.wilson_decay_wide (N := s + 1 + (j + 1) + 1) β hβ hβ1 hL (by omega) ⟨hF, a, hFa⟩ ⟨hF, a, hFa⟩
      hFa hFa (0 : Fin (s + 1 + (j + 1) + 1)) ⟨s + 1, htN⟩
    have eD : (∫ x, Kk β (s + 1 + (j + 1)) x x ∂(μSlice L))
        = ∫ x, Kk β (j + (s + 1) + 1) x x ∂(μSlice L) := by
      rw [show s + 1 + (j + 1) = j + (s + 1) + 1 by omega]
    rw [h2, eD, h1F, h1G] at hdec
    rw [hNm j, hDj j, hnj j]
    refine hdec.trans ?_
    rw [hKb]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (cyc_min_ge (s + 1) htN (by omega) (by omega))) hK0
  have hle : Nl / (1 * ‖Tphys L β‖ ^ (s + 1)) - c / 1 * (c / 1) ≤ Kb :=
    le_of_tendsto hlim (eventually_atTop.2 ⟨s, fun j hj => by
      have h1 := alg_ratio (Nm j) (Dj j) (nj j) ‖Tphys L β‖ (j + 2) (s + 1) (j + (s + 1) + 2)
        hlam0 (by omega)
      have h2 := key j hj
      calc _ = Nm j / Dj j - (nj j / Dj j) * (nj j / Dj j) := h1.symm
        _ ≤ |Nm j / Dj j - (nj j / Dj j) * (nj j / Dj j)| := le_abs_self _
        _ ≤ Kb := h2⟩)
  rw [one_mul, div_one] at hle
  exact hle

theorem corr_op_wide (hD : PD L β ψ cmin cmax lam1) (hβ : 0 ≤ β) (hβ1 : β ≤ 2 / 15) (hL : 2 ≤ L)
    {psiL : Lp ℝ 2 (μSlice L)} (hpsi : (psiL : SliceConfig L → ℝ) =ᵐ[μSlice L] ψ)
    {F : SliceConfig L → ℝ} (hF : Measurable F) {a : ℝ} (ha0 : 0 ≤ a)
    (hFa : ∀ u, |F u| ≤ a) {fL : Lp ℝ 2 (μSlice L)}
    (hfL : (fL : SliceConfig L → ℝ) =ᵐ[μSlice L] fun x => F x * ψ x) (s : ℕ) :
    ⟪fL - ⟪psiL, fL⟫_ℝ • psiL, ((Tphys L β) ^ (s + 1)) (fL - ⟪psiL, fL⟫_ℝ • psiL)⟫_ℝ
      ≤ ‖Tphys L β‖ ^ (s + 1)
        * (90 * (2 * a) * ((Fintype.card (SliceIdx L) : ℝ) * (2 * a)) * (9 / 10) ^ (s + 1)) := by
  obtain ⟨hT, hn⟩ := psiL_props hD hpsi
  have hlam := hD.lam_pos
  have hP := Tphys_posSymm (L := L) β hβ
  have hgap := gap_lp hD hpsi
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ⟪psiL, fL⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨gL, hg⟩ : ∃ gL : Lp ℝ 2 (μSlice L), gL = fL - c • psiL := ⟨_, rfl⟩
  rw [← hc, ← hg]
  have hc' : c = ∫ x, F x * (ψ x * ψ x) ∂(μSlice L) := by
    rw [hc, inner_Lp_eq]
    refine integral_congr_ae ?_
    filter_upwards [hpsi, hfL] with x h1 h2
    rw [h1, h2]
    ring
  have hperp : ⟪psiL, gL⟫_ℝ = 0 := by
    rw [hg, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, ← hc]
    ring
  have hfdec : fL = gL + c • psiL := by rw [hg]; abel
  have hT1 : ((Tphys L β) ^ (s + 1)) fL
      = ((Tphys L β) ^ (s + 1)) gL + (c * ‖Tphys L β‖ ^ (s + 1)) • psiL := by
    rw [hfdec, map_add, map_smul, pow_eig (Tphys L β) psiL ‖Tphys L β‖ hT (s + 1), smul_smul]
  have hgp : ⟪gL, psiL⟫_ℝ = 0 := (real_inner_comm psiL gL).trans hperp
  have hpg : ⟪psiL, ((Tphys L β) ^ (s + 1)) gL⟫_ℝ = 0 :=
    (perp_pow (Tphys L β) hP psiL ‖Tphys L β‖ lam1 hT hD.lam1_nn hgap (s + 1) gL hperp).1
  have hpp : ⟪psiL, psiL⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  have hin : ⟪fL, ((Tphys L β) ^ (s + 1)) fL⟫_ℝ
      = ⟪gL, ((Tphys L β) ^ (s + 1)) gL⟫_ℝ + c ^ 2 * ‖Tphys L β‖ ^ (s + 1) := by
    rw [hT1, hfdec]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hgp, hpg, hpp]
    ring
  have hnl := nlim_bound_wide hD hβ hβ1 hL hF ha0 hFa s
  rw [nlim_eq_inner hD hfL s, ← hc'] at hnl
  have h2 : ⟪fL, ((Tphys L β) ^ (s + 1)) fL⟫_ℝ / ‖Tphys L β‖ ^ (s + 1)
      ≤ 90 * (2 * a) * ((Fintype.card (SliceIdx L) : ℝ) * (2 * a)) * (9 / 10) ^ (s + 1) + c * c := by
    linarith [hnl]
  have h3 := (div_le_iff₀ (pow_pos hlam (s + 1))).1 h2
  nlinarith [h3, hin]

theorem gap_bdd_wide (hD : PD L β ψ cmin cmax lam1) (hβ : 0 ≤ β) (hβ1 : β ≤ 2 / 15) (hL : 2 ≤ L)
    {psiL : Lp ℝ 2 (μSlice L)} (hpsi : (psiL : SliceConfig L → ℝ) =ᵐ[μSlice L] ψ)
    {h : SliceConfig L → ℝ} (hh : Measurable h) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |h x| ≤ C)
    {e : Lp ℝ 2 (μSlice L)} (he : (e : SliceConfig L → ℝ) =ᵐ[μSlice L] h)
    (hperp : ⟪psiL, e⟫_ℝ = 0) :
    ⟪Tphys L β e, e⟫_ℝ ≤ 9 / 10 * ‖Tphys L β‖ * ‖e‖ ^ 2 := by
  have hlam := hD.lam_pos
  have hP := Tphys_posSymm (L := L) β hβ
  have hcmin := hD.cmin_pos
  obtain ⟨F, hF⟩ : ∃ F : SliceConfig L → ℝ, F = fun x => h x / ψ x := ⟨_, rfl⟩
  have hFm : Measurable F := by rw [hF]; exact hh.div hD.cont.measurable
  have hψpos : ∀ x, 0 < ψ x := fun x => lt_of_lt_of_le hcmin (hD.bnd x).1
  have ha0 : 0 ≤ C / cmin := div_nonneg hC0 hcmin.le
  have hFa : ∀ x, |F x| ≤ C / cmin := by
    intro x
    rw [hF]
    show |h x / ψ x| ≤ C / cmin
    rw [abs_div, abs_of_pos (hψpos x), div_le_iff₀ (hψpos x)]
    calc |h x| ≤ C := hC x
      _ = C / cmin * cmin := (div_mul_cancel₀ _ hcmin.ne').symm
      _ ≤ C / cmin * ψ x := mul_le_mul_of_nonneg_left (hD.bnd x).1 ha0
  have hfL : (e : SliceConfig L → ℝ) =ᵐ[μSlice L] fun x => F x * ψ x := by
    filter_upwards [he] with x hx
    rw [hx, hF]
    show h x = h x / ψ x * ψ x
    rw [div_mul_cancel₀ _ (hψpos x).ne']
  have hcorr := fun s : ℕ => corr_op_wide hD hβ hβ1 hL hpsi hFm ha0 hFa hfL s
  have hKK : ∀ s : ℕ, ⟪e, ((Tphys L β) ^ (s + 1)) e⟫_ℝ
      ≤ ‖Tphys L β‖ ^ (s + 1) * (90 * (2 * (C / cmin))
        * ((Fintype.card (SliceIdx L) : ℝ) * (2 * (C / cmin))) * (9 / 10) ^ (s + 1)) := by
    intro s
    have hc := hcorr s
    rw [hperp, zero_smul, sub_zero] at hc
    exact hc
  have hsa : ∀ x y : Lp ℝ 2 (μSlice L),
      ⟪((‖Tphys L β‖⁻¹ : ℝ) • Tphys L β) x, y⟫_ℝ = ⟪x, ((‖Tphys L β‖⁻¹ : ℝ) • Tphys L β) y⟫_ℝ := by
    intro x y
    simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    rw [hP.symm x y]
  have hpos : ∀ x : Lp ℝ 2 (μSlice L),
      0 ≤ ⟪((‖Tphys L β‖⁻¹ : ℝ) • Tphys L β) x, x⟫_ℝ := by
    intro x
    rw [ContinuousLinearMap.smul_apply, real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.2 hlam.le) (hP.nonneg x)
  have hK : ∀ t : ℕ, 1 ≤ t → ⟪e, (((‖Tphys L β‖⁻¹ : ℝ) • Tphys L β) ^ t) e⟫_ℝ
      ≤ (90 * (2 * (C / cmin)) * ((Fintype.card (SliceIdx L) : ℝ) * (2 * (C / cmin))))
        * (9 / 10) ^ t := by
    intro t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [smul_pow_apply, real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hKK s) (pow_nonneg (inv_nonneg.2 hlam.le) (s + 1))
    refine h1.trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam.ne', one_pow, one_mul]
  have hmg := YMN.Moment.moment_gap_wide ((‖Tphys L β‖⁻¹ : ℝ) • Tphys L β) hsa hpos e hK
  rw [ContinuousLinearMap.smul_apply, real_inner_smul_right, real_inner_comm] at hmg
  have h2 := mul_le_mul_of_nonneg_left hmg hlam.le
  rw [mul_inv_cancel_left₀ hlam.ne'] at h2
  calc ⟪Tphys L β e, e⟫_ℝ ≤ ‖Tphys L β‖ * (9 / 10 * ‖e‖ ^ 2) := h2
    _ = 9 / 10 * ‖Tphys L β‖ * ‖e‖ ^ 2 := by ring

theorem gap_all_wide (hD : PD L β ψ cmin cmax lam1) (hβ : 0 ≤ β) (hβ1 : β ≤ 2 / 15) (hL : 2 ≤ L)
    {psiL : Lp ℝ 2 (μSlice L)} (hpsi : (psiL : SliceConfig L → ℝ) =ᵐ[μSlice L] ψ)
    (f : Lp ℝ 2 (μSlice L)) (hf : ⟪psiL, f⟫_ℝ = 0) :
    ⟪Tphys L β f, f⟫_ℝ ≤ 9 / 10 * ‖Tphys L β‖ * ‖f‖ ^ 2 := by
  obtain ⟨hT, hn⟩ := psiL_props hD hpsi
  have hcm := cmax_nonneg hD
  have hpp : ⟪psiL, psiL⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hmem : f ∈ closure (Set.range
      ((↑) : Lp.simpleFunc ℝ 2 (μSlice L) → Lp ℝ 2 (μSlice L))) :=
    Lp.simpleFunc.denseRange ENNReal.ofNat_ne_top f
  obtain ⟨u, hu_mem, hu⟩ := mem_closure_iff_seq_limit.1 hmem
  choose s hs using hu_mem
  obtain ⟨v, hv⟩ : ∃ v : ℕ → Lp ℝ 2 (μSlice L),
      ∀ n, v n = u n - ⟪psiL, u n⟫_ℝ • psiL := ⟨_, fun _ => rfl⟩
  have hQn : ∀ n, ⟪Tphys L β (v n), v n⟫_ℝ - 9 / 10 * ‖Tphys L β‖ * ‖v n‖ ^ 2 ≤ 0 := by
    intro n
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ⟪psiL, u n⟫_ℝ := ⟨_, rfl⟩
    obtain ⟨Cs, hCs⟩ := MeasureTheory.SimpleFunc.exists_forall_norm_le
      (Lp.simpleFunc.toSimpleFunc (s n))
    have hCs0 : 0 ≤ Cs := le_trans (norm_nonneg _) (hCs (fun _ => 1))
    have hperp : ⟪psiL, v n⟫_ℝ = 0 := by
      rw [hv, inner_sub_right, real_inner_smul_right, hpp, ← ha]; ring
    have hts := Lp.simpleFunc.toSimpleFunc_eq_toFun (s n)
    rw [hs n] at hts
    have hae : (v n : SliceConfig L → ℝ) =ᵐ[μSlice L]
        fun x => (Lp.simpleFunc.toSimpleFunc (s n)) x - a * ψ x := by
      rw [hv, ← ha]
      filter_upwards [Lp.coeFn_sub (u n) (a • psiL), Lp.coeFn_smul a psiL, hpsi, hts]
        with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, ← h4]
    have hmeas : Measurable fun x => (Lp.simpleFunc.toSimpleFunc (s n)) x - a * ψ x :=
      (MeasureTheory.SimpleFunc.measurable _).sub (measurable_const.mul hD.cont.measurable)
    have hbd : ∀ x, |(Lp.simpleFunc.toSimpleFunc (s n)) x - a * ψ x| ≤ Cs + |a| * cmax := by
      intro x
      calc |(Lp.simpleFunc.toSimpleFunc (s n)) x - a * ψ x|
          ≤ |(Lp.simpleFunc.toSimpleFunc (s n)) x| + |a * ψ x| := abs_sub _ _
        _ ≤ Cs + |a| * cmax := by
          rw [abs_mul]
          have h1 : |(Lp.simpleFunc.toSimpleFunc (s n)) x| ≤ Cs := by
            have := hCs x
            rwa [Real.norm_eq_abs] at this
          exact add_le_add h1 (mul_le_mul_of_nonneg_left (psi_abs hD x) (abs_nonneg _))
    have := gap_bdd_wide hD hβ hβ1 hL hpsi hmeas (add_nonneg hCs0 (mul_nonneg (abs_nonneg _) hcm)) hbd
      hae hperp
    linarith
  have h1 : Tendsto (fun n => ⟪psiL, u n⟫_ℝ) atTop (𝓝 0) := by
    have := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := psiL)) hu
    rwa [hf] at this
  have h2 := h1.smul_const psiL
  have h3 := hu.sub h2
  simp only [zero_smul, sub_zero] at h3
  have hvt : Tendsto v atTop (𝓝 f) := Tendsto.congr (fun n => (hv n).symm) h3
  have hQc : Continuous fun e : Lp ℝ 2 (μSlice L) =>
      ⟪Tphys L β e, e⟫_ℝ - 9 / 10 * ‖Tphys L β‖ * ‖e‖ ^ 2 :=
    ((Tphys L β).continuous.inner continuous_id).sub
      (continuous_const.mul (continuous_norm.pow 2))
  have hlim := le_of_tendsto' ((hQc.tendsto f).comp hvt) hQn
  try simp only [Function.comp_apply] at hlim
  linarith

end Wide

theorem gap_uniform_wide (L : ℕ) [NeZero L] (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 2 / 15) (hL : 2 ≤ L) :
    HasGap (Tphys L β) (Real.log (10 / 9)) := by
  obtain ⟨ψ, cmin, cmax, lam1, hD⟩ := PD_exists (L := L) h0
  obtain ⟨psiL, hpsi⟩ := exists_lp (L := L) hD.cont.measurable (psi_abs hD)
  refine ⟨Real.log_pos (by norm_num), ?_, psiL, fun f hf => ?_⟩
  · intro h
    have := hD.lam_pos
    rw [h, norm_zero] at this
    exact lt_irrefl _ this
  · have h2 : Real.exp (-Real.log (10 / 9)) = 9 / 10 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [h2]
    exact gap_all_wide hD h0 h1 hL hpsi f hf

end UG
end YMN

#print axioms YMN.UG.gap_uniform_wide
