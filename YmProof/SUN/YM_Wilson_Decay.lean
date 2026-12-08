import Mathlib
import YmProof.SUN.YM_Dobrushin

open MeasureTheory

namespace YMN
variable [Rank]
namespace Wil

/-! # Task B, Part 2 : the Wilson measure satisfies Dobrushin's condition, and time decay -/

/-! ## A. one-site perturbation estimate -/

theorem key_alg (a m s t : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 3) (hst : s * t = 1)
    (ht : 1 - a ≤ t) (hs1 : 1 ≤ s) (hm1 : t ≤ m) (hm2 : m ≤ s) :
    2 * (m - t) * (s - m) ≤ 6 / 5 * a * m * (s - t) := by
  have ht2 : 2 / 3 ≤ t := by linarith
  have hm0 : 0 < m := by linarith
  have h1 : (m - t) * (s - m) ≤ m * (s + t - 2) := by nlinarith [sq_nonneg (m - 1), hst]
  have h2 : s + t - 2 = (s - 1) * (1 - t) := by linear_combination hst
  have h4 : s - t = (s - 1) * (1 + t) := by linear_combination (-1 : ℝ) * hst
  have h5 : 2 * (1 - t) ≤ 6 / 5 * a * (1 + t) := by
    nlinarith [mul_nonneg ha0 (sub_nonneg.2 ht2)]
  calc 2 * (m - t) * (s - m) = 2 * ((m - t) * (s - m)) := by ring
    _ ≤ 2 * (m * (s + t - 2)) := by linarith
    _ = m * (s - 1) * (2 * (1 - t)) := by rw [h2]; ring
    _ ≤ m * (s - 1) * (6 / 5 * a * (1 + t)) :=
        mul_le_mul_of_nonneg_left h5 (mul_nonneg hm0.le (sub_nonneg.2 hs1))
    _ = 6 / 5 * a * m * (s - t) := by rw [h4]; ring

theorem key_real (a m : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 3) (hm1 : Real.exp (-a) ≤ m)
    (hm2 : m ≤ Real.exp a) :
    2 * (m - Real.exp (-a)) * (Real.exp a - m)
      ≤ 6 / 5 * a * m * (Real.exp a - Real.exp (-a)) := by
  refine key_alg a m (Real.exp a) (Real.exp (-a)) ha0 ha ?_ ?_ (Real.one_le_exp ha0) hm1 hm2
  · rw [← Real.exp_add]; simp
  · have := Real.add_one_le_exp (-a); linarith

theorem chord_ineq {l s m q : ℝ} (hm1 : l ≤ m) (hm2 : m ≤ s) (hq1 : l ≤ q) (hq2 : q ≤ s) :
    (s - l) * |q - m| ≤ (m - l) * (s - l) + (q - l) * (s + l - 2 * m) := by
  rcases le_total m q with hq | hq
  · rw [abs_of_nonneg (sub_nonneg.2 hq)]
    nlinarith [mul_nonneg (sub_nonneg.2 hm1) (sub_nonneg.2 hq2)]
  · rw [abs_of_nonpos (sub_nonpos.2 hq)]
    nlinarith [mul_nonneg (sub_nonneg.2 hm2) (sub_nonneg.2 hq1)]

section Core

variable {X : Type*} [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]

/-- weighted average of `f` with weight `E` -/
noncomputable def avg (E f : X → ℝ) : ℝ := (∫ u, f u * E u ∂ρ) / ∫ u, E u ∂ρ

theorem avg_scale (E f : X → ℝ) {c : ℝ} (hc : 0 < c) :
    avg ρ (fun u => c * E u) f = avg ρ E f := by
  unfold avg
  have e1 : ∀ u, f u * (c * E u) = c * (f u * E u) := fun u => by ring
  simp only [e1, integral_const_mul]
  exact mul_div_mul_left _ _ hc.ne'

theorem exists_mid [Nonempty X] {h : X → ℝ} (hh : Dob.Bdd h) {D : ℝ}
    (hD : ∀ x y, |h x - h y| ≤ D) : ∃ c : ℝ, ∀ x, |h x - c| ≤ D / 2 := by
  obtain ⟨_, C, hC⟩ := hh
  have hbA : BddAbove (Set.range h) :=
    ⟨C, by rintro _ ⟨x, rfl⟩; exact le_trans (le_abs_self _) (hC x)⟩
  have hbB : BddBelow (Set.range h) :=
    ⟨-C, by rintro _ ⟨x, rfl⟩; exact neg_le_of_abs_le (hC x)⟩
  refine ⟨((⨆ x, h x) + ⨅ x, h x) / 2, fun x => ?_⟩
  have h1 : h x ≤ ⨆ x, h x := le_ciSup hbA x
  have h2 : ⨅ x, h x ≤ h x := ciInf_le hbB x
  have h3 : (⨆ x, h x) - ⨅ x, h x ≤ D := by
    have h4 : ∀ y, h y ≤ (⨅ x, h x) + D := fun y => by
      have h5 : ∀ z, h y - D ≤ h z := fun z => by
        have := abs_le.1 (hD y z); linarith [this.2]
      have := le_ciInf h5
      linarith
    have := ciSup_le h4
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- **I2, analytic core** : a perturbation `e^k` of the weight, `|k| ≤ a`, moves the average of
a function of oscillation `D` by at most `(3/5) a D`. -/
theorem core [Nonempty X] {E k h : X → ℝ} {a D c0 : ℝ}
    (hE : Dob.Bdd E) (hc0 : 0 < c0) (hcE : ∀ u, c0 ≤ E u)
    (hk : Dob.Bdd k) (hka : ∀ u, |k u| ≤ a) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 3)
    (hh : Dob.Bdd h) (hD : ∀ x y, |h x - h y| ≤ D) :
    |avg ρ (fun u => Real.exp (k u) * E u) h - avg ρ E h| ≤ 3 / 5 * a * D := by
  by_cases ha_zero : a = 0
  · have hk0 : ∀ u, k u = 0 := fun u => by
      have := hka u
      rw [ha_zero] at this
      exact abs_nonpos_iff.1 this
    have e : (fun u => Real.exp (k u) * E u) = E := funext fun u => by rw [hk0 u]; simp
    rw [e, sub_self, abs_zero, ha_zero]
    simp
  have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
  have hD0 : 0 ≤ D :=
    le_trans (abs_nonneg _) (hD (Classical.arbitrary X) (Classical.arbitrary X))
  obtain ⟨c, hc⟩ := exists_mid hh hD
  obtain ⟨l, hl⟩ : ∃ l, l = Real.exp (-a) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.exp a := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; exact Real.exp_pos _
  have hls : l < s := by rw [hl, hs]; exact Real.exp_lt_exp.2 (by linarith)
  have hql : ∀ u, l ≤ Real.exp (k u) := fun u => by
    rw [hl]; exact Real.exp_le_exp.2 (abs_le.1 (hka u)).1
  have hqs : ∀ u, Real.exp (k u) ≤ s := fun u => by
    rw [hs]; exact Real.exp_le_exp.2 (abs_le.1 (hka u)).2
  have hΔ : 0 < s - l := sub_pos.2 hls
  have hEi : Integrable E ρ := hE.integrable
  have hqb : Dob.Bdd (fun u => Real.exp (k u)) := hk.exp
  have hqEb : Dob.Bdd (fun u => Real.exp (k u) * E u) := hqb.mul hE
  have hqEi : Integrable (fun u => Real.exp (k u) * E u) ρ := hqEb.integrable
  have hZpos : 0 < ∫ u, E u ∂ρ := Dob.pos_integral (μ := ρ) hE hc0 hcE
  obtain ⟨Z, hZd⟩ : ∃ Z, (∫ u, E u ∂ρ) = Z := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P, (∫ u, Real.exp (k u) * E u ∂ρ) = P := ⟨_, rfl⟩
  rw [hZd] at hZpos
  have hEnn : ∀ u, 0 ≤ E u := fun u => le_trans hc0.le (hcE u)
  have hPl : l * Z ≤ P := by
    have := integral_mono (hEi.const_mul l) hqEi
      (fun u => mul_le_mul_of_nonneg_right (hql u) (hEnn u))
    rw [integral_const_mul, hZd, hPd] at this
    exact this
  have hPs : P ≤ s * Z := by
    have := integral_mono hqEi (hEi.const_mul s)
      (fun u => mul_le_mul_of_nonneg_right (hqs u) (hEnn u))
    rw [integral_const_mul, hZd, hPd] at this
    exact this
  have hPpos : 0 < P := lt_of_lt_of_le (mul_pos hl0 hZpos) hPl
  obtain ⟨m, hm⟩ : ∃ m, m = P / Z := ⟨_, rfl⟩
  have hPm : P = m * Z := by
    rw [hm]
    first
      | exact (div_mul_cancel₀ P hZpos.ne').symm
      | field_simp [hZpos.ne']
  have hm1 : l ≤ m := by rw [hm, le_div_iff₀ hZpos]; exact hPl
  have hm2 : m ≤ s := by rw [hm, div_le_iff₀ hZpos]; exact hPs
  have hm1' : Real.exp (-a) ≤ m := by rw [← hl]; exact hm1
  have hm2' : m ≤ Real.exp a := by rw [← hs]; exact hm2
  have hkey := key_real a m ha0 ha hm1' hm2'
  rw [← hl, ← hs] at hkey
  -- the three integrals
  have iG : Integrable (fun u => (Real.exp (k u) - m) * E u) ρ :=
    ((hqb.sub (Dob.Bdd.const m)).mul hE).integrable
  have hG0 : ∫ u, (Real.exp (k u) - m) * E u ∂ρ = 0 := by
    have e : (fun u => (Real.exp (k u) - m) * E u)
        = fun u => Real.exp (k u) * E u - m * E u := funext fun u => by ring
    rw [e, integral_sub hqEi (hEi.const_mul m), integral_const_mul, hPd, hZd, hPm]
    ring
  obtain ⟨A', hA'd⟩ : ∃ A', (∫ u, h u * (Real.exp (k u) * E u) ∂ρ) = A' := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A, (∫ u, h u * E u ∂ρ) = A := ⟨_, rfl⟩
  have i1 : Integrable (fun u => h u * (Real.exp (k u) * E u)) ρ := (hh.mul hqEb).integrable
  have i2 : Integrable (fun u => h u * E u) ρ := (hh.mul hE).integrable
  have iHG : Integrable (fun u => h u * ((Real.exp (k u) - m) * E u)) ρ :=
    (hh.mul ((hqb.sub (Dob.Bdd.const m)).mul hE)).integrable
  have hG1 : ∫ u, h u * ((Real.exp (k u) - m) * E u) ∂ρ = A' - m * A := by
    have e : (fun u => h u * ((Real.exp (k u) - m) * E u))
        = fun u => h u * (Real.exp (k u) * E u) - m * (h u * E u) :=
      funext fun u => by ring
    rw [e, integral_sub i1 (i2.const_mul m), integral_const_mul, hA'd, hAd]
  have hF : ∫ u, (h u - c) * ((Real.exp (k u) - m) * E u) ∂ρ = A' - m * A := by
    have e : (fun u => (h u - c) * ((Real.exp (k u) - m) * E u))
        = fun u => h u * ((Real.exp (k u) - m) * E u) - c * ((Real.exp (k u) - m) * E u) :=
      funext fun u => by ring
    rw [e, integral_sub iHG (iG.const_mul c), integral_const_mul, hG1, hG0]
    ring
  have hfi : ∫ u, (s - l) * ((h u - c) * ((Real.exp (k u) - m) * E u)) ∂ρ
      = (s - l) * (A' - m * A) := by
    rw [integral_const_mul, hF]
  -- pointwise chord bound
  have hpt : ∀ u, (s - l) * |(h u - c) * ((Real.exp (k u) - m) * E u)|
      ≤ D / 2 * ((m - l) * (s - l) + (Real.exp (k u) - l) * (s + l - 2 * m)) * E u := by
    intro u
    have hEu : 0 < E u := lt_of_lt_of_le hc0 (hcE u)
    have h1 := hc u
    have h2 := chord_ineq hm1 hm2 (hql u) (hqs u)
    rw [abs_mul, abs_mul, abs_of_pos hEu]
    have h3 : 0 ≤ (s - l) * |Real.exp (k u) - m| := mul_nonneg hΔ.le (abs_nonneg _)
    calc (s - l) * (|h u - c| * (|Real.exp (k u) - m| * E u))
        = |h u - c| * ((s - l) * |Real.exp (k u) - m|) * E u := by ring
      _ ≤ D / 2 * ((m - l) * (s - l) + (Real.exp (k u) - l) * (s + l - 2 * m)) * E u := by
        have : |h u - c| * ((s - l) * |Real.exp (k u) - m|)
            ≤ D / 2 * ((m - l) * (s - l) + (Real.exp (k u) - l) * (s + l - 2 * m)) :=
          mul_le_mul h1 h2 h3 (by linarith)
        exact mul_le_mul_of_nonneg_right this hEu.le
  obtain ⟨α, hα⟩ : ∃ α, α = D / 2 * ((m - l) * (s - l) - l * (s + l - 2 * m)) := ⟨_, rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β', β' = D / 2 * (s + l - 2 * m) := ⟨_, rfl⟩
  have eψ : (fun u => D / 2 * ((m - l) * (s - l) + (Real.exp (k u) - l) * (s + l - 2 * m)) * E u)
      = fun u => α * E u + β' * (Real.exp (k u) * E u) :=
    funext fun u => by rw [hα, hβ']; ring
  have hψi : Integrable
      (fun u => D / 2 * ((m - l) * (s - l) + (Real.exp (k u) - l) * (s + l - 2 * m)) * E u) ρ := by
    rw [eψ]; exact (hEi.const_mul α).add (hqEi.const_mul β')
  have hψint : ∫ u, D / 2 * ((m - l) * (s - l) + (Real.exp (k u) - l) * (s + l - 2 * m)) * E u ∂ρ
      = α * Z + β' * P := by
    rw [eψ, integral_add (hEi.const_mul α) (hqEi.const_mul β'), integral_const_mul,
      integral_const_mul, hZd, hPd]
  have hbound : ‖∫ u, (s - l) * ((h u - c) * ((Real.exp (k u) - m) * E u)) ∂ρ‖
      ≤ ∫ u, D / 2 * ((m - l) * (s - l) + (Real.exp (k u) - l) * (s + l - 2 * m)) * E u ∂ρ :=
    norm_integral_le_of_norm_le hψi (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hΔ]
      exact hpt u)
  rw [hfi, hψint, Real.norm_eq_abs, abs_mul, abs_of_pos hΔ] at hbound
  have hfin : (s - l) * |A' - m * A| ≤ D * Z * ((m - l) * (s - m)) := by
    refine hbound.trans (le_of_eq ?_)
    rw [hPm, hα, hβ']
    ring
  have hX : |A' - m * A| ≤ 3 / 5 * a * D * (m * Z) := by
    have h1 := mul_le_mul_of_nonneg_left hkey (mul_nonneg hD0 hZpos.le)
    refine le_of_mul_le_mul_left ?_ hΔ
    nlinarith [hfin, h1]
  show |(∫ u, h u * (Real.exp (k u) * E u) ∂ρ) / (∫ u, Real.exp (k u) * E u ∂ρ)
      - (∫ u, h u * E u ∂ρ) / ∫ u, E u ∂ρ| ≤ 3 / 5 * a * D
  rw [hA'd, hPd, hAd, hZd]
  have hPne := hPpos.ne'
  have hZne := hZpos.ne'
  have e : A' / P - A / Z = (A' - m * A) / P := by
    rw [hm]
    first
      | (field_simp; ring)
      | field_simp
  rw [e, abs_div, abs_of_pos hPpos, div_le_iff₀ hPpos, hPm]
  exact hX

end Core

/-! ## B. plaquettes, locality, counting -/

section Wilson

variable {L N : ℕ} [NeZero L] [NeZero N]

theorem shift3_inj (i : Fin 3) {x x' : Fin 3 → Fin L} (h : shift3 x i = shift3 x' i) :
    x = x' := by
  funext k
  have hk := congrFun h k
  by_cases hki : k = i
  · subst hki
    simpa [shift3] using hk
  · simpa [shift3, Function.update_apply, hki] using hk

theorem tshift_inj (κ : Fin 4) {x x' : TSite L N} (h : tshift x κ = tshift x' κ) : x = x' := by
  have h1 : (tshift x κ).1 = (tshift x' κ).1 := by rw [h]
  have h2 : (tshift x κ).2 = (tshift x' κ).2 := by rw [h]
  cases κ using Fin.cases with
  | zero =>
    simp only [tshift, Fin.cases_zero] at h1 h2
    exact Prod.ext (add_right_cancel h1) h2
  | succ i =>
    simp only [tshift, Fin.cases_succ] at h1 h2
    exact Prod.ext h1 (shift3_inj i h2)

theorem tshift_time (x : TSite L N) (μ : Fin 4) :
    (tshift x μ).1 = x.1 ∨ (tshift x μ).1 = x.1 + 1 := by
  cases μ using Fin.cases with
  | zero => right; simp [tshift]
  | succ i => left; simp [tshift]

/-- plaquette index : base point and two directions -/
abbrev PI (L N : ℕ) := TSite L N × Fin 4 × Fin 4

/-- the (at most four) links of a plaquette -/
def plk (p : PI L N) : Finset (TLink L N) :=
  {(p.1, p.2.1), (tshift p.1 p.2.1, p.2.2), (tshift p.1 p.2.2, p.2.1), (p.1, p.2.2)}

theorem card_plk_le (p : PI L N) : (plk p).card ≤ 4 := by
  unfold plk
  exact Finset.card_le_four

theorem mem_plk_iff (i : TLink L N) (p : PI L N) :
    i ∈ plk p ↔ (i.1 = p.1 ∧ i.2 = p.2.1) ∨ (i.1 = tshift p.1 p.2.1 ∧ i.2 = p.2.2)
      ∨ (i.1 = tshift p.1 p.2.2 ∧ i.2 = p.2.1) ∨ (i.1 = p.1 ∧ i.2 = p.2.2) := by
  simp only [plk, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]

theorem time_mem {i : TLink L N} {p : PI L N} (h : i ∈ plk p) :
    i.1.1 = p.1.1 ∨ i.1.1 = p.1.1 + 1 := by
  rw [mem_plk_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · left; rw [h1]
  · rw [h1]; exact tshift_time _ _
  · rw [h1]; exact tshift_time _ _
  · left; rw [h1]

/-- single-plaquette action term -/
noncomputable def ptm (U : TLink L N → SUc) (p : PI L N) : ℝ :=
  if p.2.1 < p.2.2 then 1 - nReTr (tplaq U p.1 p.2.1 p.2.2) else 0

theorem action4_ptm (β : ℝ) (U : TLink L N → SUc) :
    action4 β U = β * ∑ p : PI L N, ptm U p := by
  unfold action4 ptm
  simp only [Fintype.sum_prod_type]

theorem ptm_nonneg (U : TLink L N → SUc) (p : PI L N) : 0 ≤ ptm U p := by
  unfold ptm
  split_ifs
  · linarith [nReTr_le_one (tplaq U p.1 p.2.1 p.2.2)]
  · exact le_rfl

theorem ptm_le_two (U : TLink L N → SUc) (p : PI L N) : ptm U p ≤ 2 := by
  unfold ptm
  split_ifs
  · linarith [neg_one_le_nReTr (tplaq U p.1 p.2.1 p.2.2)]
  · norm_num

theorem ptm_congr {U V : TLink L N → SUc} {p : PI L N} (h : ∀ k ∈ plk p, U k = V k) :
    ptm U p = ptm V p := by
  have h1 : U (p.1, p.2.1) = V (p.1, p.2.1) := h _ (by simp [plk])
  have h2 : U (tshift p.1 p.2.1, p.2.2) = V (tshift p.1 p.2.1, p.2.2) := h _ (by simp [plk])
  have h3 : U (tshift p.1 p.2.2, p.2.1) = V (tshift p.1 p.2.2, p.2.1) := h _ (by simp [plk])
  have h4 : U (p.1, p.2.2) = V (p.1, p.2.2) := h _ (by simp [plk])
  unfold ptm tplaq
  rw [h1, h2, h3, h4]

theorem continuous_tplaq (x : TSite L N) (μ ν : Fin 4) :
    Continuous (fun U : TLink L N → SUc => tplaq U x μ ν) := by
  unfold tplaq
  have h1 : ∀ k : TLink L N, Continuous (fun U : TLink L N → SUc => U k) :=
    fun k => continuous_apply k
  exact (((h1 _).mul (h1 _)).mul (h1 _).inv).mul (h1 _).inv

theorem continuous_ptm (p : PI L N) : Continuous (fun U : TLink L N → SUc => ptm U p) := by
  by_cases hc : p.2.1 < p.2.2
  · have e : (fun U : TLink L N → SUc => ptm U p)
        = fun U => 1 - nReTr (tplaq U p.1 p.2.1 p.2.2) :=
      funext fun U => by simp only [ptm, if_pos hc]
    rw [e]
    exact continuous_const.sub (continuous_nReTr.comp (continuous_tplaq p.1 p.2.1 p.2.2))
  · have e : (fun U : TLink L N → SUc => ptm U p) = fun _ => (0 : ℝ) :=
      funext fun U => by simp only [ptm, if_neg hc]
    rw [e]
    exact continuous_const

/-- the Wilson Hamiltonian `H = -S` -/
noncomputable def wilsonH (β : ℝ) (U : TLink L N → SUc) : ℝ := -(action4 β U)

theorem wilsonH_eq (β : ℝ) (U : TLink L N → SUc) :
    wilsonH β U = -(β * ∑ p : PI L N, ptm U p) := by
  unfold wilsonH
  rw [action4_ptm]

theorem wilsonH_meas (β : ℝ) : Measurable (wilsonH (L := L) (N := N) β) := by
  have e : (wilsonH (L := L) (N := N) β)
      = fun U => -(β * ∑ p : PI L N, ptm U p) := funext (wilsonH_eq β)
  rw [e]
  exact (measurable_const.mul (Finset.measurable_sum _ fun p _ =>
    (continuous_ptm p).measurable)).neg

theorem wilsonH_bdd {β : ℝ} (hβ : 0 ≤ β) : Dob.Bdd (wilsonH (L := L) (N := N) β) := by
  refine ⟨wilsonH_meas β, β * ((Fintype.card (PI L N) : ℝ) * 2), fun U => ?_⟩
  rw [wilsonH_eq, abs_neg,
    abs_of_nonneg (mul_nonneg hβ (Finset.sum_nonneg fun p _ => ptm_nonneg U p))]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  calc ∑ p : PI L N, ptm U p ≤ ∑ _p : PI L N, (2 : ℝ) :=
        Finset.sum_le_sum fun p _ => ptm_le_two U p
    _ = (Fintype.card (PI L N) : ℝ) * 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### counting -/

/-- plaquette indices containing both links -/
def pset (i j : TLink L N) : Finset (PI L N) :=
  Finset.univ.filter (fun p => p.2.1 < p.2.2 ∧ i ∈ plk p ∧ j ∈ plk p)

/-- number of plaquettes containing both links -/
def nn (i j : TLink L N) : ℕ := (pset i j).card

/-- plaquette indices containing a link -/
def pof (i : TLink L N) : Finset (PI L N) :=
  Finset.univ.filter (fun p => p.2.1 < p.2.2 ∧ i ∈ plk p)

theorem pof_struct {i : TLink L N} {p : PI L N} (hp : p ∈ pof i) :
    (p.2.1 < p.2.2) ∧ (p.2.1 = i.2 ∨ p.2.2 = i.2) ∧
      (p.1 = i.1 ∨ tshift p.1 (if p.2.2 = i.2 then p.2.1 else p.2.2) = i.1) := by
  obtain ⟨hlt, hmem⟩ := (Finset.mem_filter.1 hp).2
  refine ⟨hlt, ?_⟩
  rw [mem_plk_iff] at hmem
  rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inl h2.symm, Or.inl h1.symm⟩
  · refine ⟨Or.inr h2.symm, Or.inr ?_⟩
    rw [if_pos h2.symm]
    exact h1.symm
  · refine ⟨Or.inl h2.symm, Or.inr ?_⟩
    have hne : ¬ p.2.2 = i.2 := fun h => by
      rw [h2] at h
      have := hlt
      rw [h] at this
      exact lt_irrefl _ this
    rw [if_neg hne]
    exact h1.symm
  · exact ⟨Or.inr h2.symm, Or.inl h1.symm⟩

/-- the injection used to count plaquettes through a link -/
def phiI (i : TLink L N) (p : PI L N) : Fin 4 × Bool :=
  ((if p.2.2 = i.2 then p.2.1 else p.2.2), decide (p.1 = i.1))

theorem card_pof_le (i : TLink L N) : (pof i).card ≤ 6 := by
  have hmaps : ∀ p ∈ pof i,
      phiI i p ∈ (Finset.univ.erase i.2) ×ˢ (Finset.univ : Finset Bool) := by
    intro p hp
    obtain ⟨hpl, hpd, hpx⟩ := pof_struct hp
    refine Finset.mem_product.2 ⟨Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, Finset.mem_univ _⟩
    show (if p.2.2 = i.2 then p.2.1 else p.2.2) ≠ i.2
    by_cases hp2 : p.2.2 = i.2
    · rw [if_pos hp2]
      intro h
      have h' : p.2.1 = p.2.2 := h.trans hp2.symm
      have := hpl
      rw [h'] at this
      exact lt_irrefl _ this
    · rw [if_neg hp2]
      exact hp2
  have hinj : Set.InjOn (phiI i) (pof i : Set (PI L N)) := by
    intro p hp q hq hφ
    obtain ⟨hpl, hpd, hpx⟩ := pof_struct (Finset.mem_coe.1 hp)
    obtain ⟨hql, hqd, hqx⟩ := pof_struct (Finset.mem_coe.1 hq)
    obtain ⟨hκ, hb⟩ := Prod.ext_iff.1 hφ
    simp only [phiI] at hκ hb
    have hb' := decide_eq_decide.1 hb
    have hpair : p.2 = q.2 := by
      by_cases hp2 : p.2.2 = i.2 <;> by_cases hq2 : q.2.2 = i.2
      · rw [if_pos hp2, if_pos hq2] at hκ
        exact Prod.ext hκ (hp2.trans hq2.symm)
      · rw [if_pos hp2, if_neg hq2] at hκ
        have hqμ : q.2.1 = i.2 := hqd.resolve_right hq2
        exfalso
        have h1 : p.2.1 < i.2 := by rw [hp2] at hpl; exact hpl
        have h2 : i.2 < q.2.2 := by rw [hqμ] at hql; exact hql
        rw [hκ] at h1
        exact lt_asymm h1 h2
      · rw [if_neg hp2, if_pos hq2] at hκ
        have hpμ : p.2.1 = i.2 := hpd.resolve_right hp2
        exfalso
        have h1 : q.2.1 < i.2 := by rw [hq2] at hql; exact hql
        have h2 : i.2 < p.2.2 := by rw [hpμ] at hpl; exact hpl
        rw [← hκ] at h1
        exact lt_asymm h1 h2
      · rw [if_neg hp2, if_neg hq2] at hκ
        have hpμ := hpd.resolve_right hp2
        have hqμ := hqd.resolve_right hq2
        exact Prod.ext (hpμ.trans hqμ.symm) hκ
    have hx : p.1 = q.1 := by
      by_cases hpx1 : p.1 = i.1
      · have hqx1 : q.1 = i.1 := hb'.1 hpx1
        exact hpx1.trans hqx1.symm
      · have hqx1 : ¬ q.1 = i.1 := fun h => hpx1 (hb'.2 h)
        have e1 := hpx.resolve_left hpx1
        have e2 := hqx.resolve_left hqx1
        rw [hκ] at e1
        exact tshift_inj _ (e1.trans e2.symm)
    exact Prod.ext hx hpair
  calc (pof i).card ≤ ((Finset.univ.erase i.2) ×ˢ (Finset.univ : Finset Bool)).card :=
        Finset.card_le_card_of_injOn (phiI i)
          (fun p hp => Finset.mem_coe.2 (hmaps p (Finset.mem_coe.1 hp))) hinj
    _ = 6 := by
        rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp

/-- **I1** : two links lie together in at most six plaquettes -/
theorem nn_le_six (i j : TLink L N) : nn i j ≤ 6 := by
  unfold nn
  refine le_trans (Finset.card_le_card ?_) (card_pof_le i)
  intro p hp
  have := (Finset.mem_filter.1 hp).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this.1, this.2.1⟩

/-- **I1** : `∑_{j ≠ i} n_{ij} ≤ 18` -/
theorem sum_nn_le (i : TLink L N) : ∑ j ∈ Finset.univ.erase i, nn i j ≤ 18 := by
  have h1 : ∀ j, nn i j = ∑ p : PI L N,
      (if p.2.1 < p.2.2 ∧ i ∈ plk p ∧ j ∈ plk p then 1 else 0) := fun j => by
    unfold nn pset
    exact Finset.card_filter _ _
  have h2 : ∀ p : PI L N, ∑ j ∈ Finset.univ.erase i,
      (if p.2.1 < p.2.2 ∧ i ∈ plk p ∧ j ∈ plk p then 1 else 0)
      ≤ (if p.2.1 < p.2.2 ∧ i ∈ plk p then 3 else 0) := by
    intro p
    by_cases hc : p.2.1 < p.2.2 ∧ i ∈ plk p
    · rw [if_pos hc]
      have e : ∀ j, (if p.2.1 < p.2.2 ∧ i ∈ plk p ∧ j ∈ plk p then 1 else 0)
          = (if j ∈ plk p then 1 else 0) := fun j => by
        by_cases hj : j ∈ plk p
        · rw [if_pos ⟨hc.1, hc.2, hj⟩, if_pos hj]
        · rw [if_neg (fun h => hj h.2.2), if_neg hj]
      simp only [e]
      rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one]
      have hsub : Finset.univ.erase i ∩ plk p = (plk p).erase i := by
        ext j; simp [Finset.mem_erase, Finset.mem_inter]
      rw [hsub, Finset.card_erase_of_mem hc.2]
      have := card_plk_le p
      omega
    · rw [if_neg hc]
      refine le_of_eq (Finset.sum_eq_zero fun j _ => ?_)
      rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩)]
  simp only [h1]
  rw [Finset.sum_comm]
  calc ∑ p : PI L N, ∑ j ∈ Finset.univ.erase i,
        (if p.2.1 < p.2.2 ∧ i ∈ plk p ∧ j ∈ plk p then 1 else 0)
      ≤ ∑ p : PI L N, (if p.2.1 < p.2.2 ∧ i ∈ plk p then 3 else 0) :=
        Finset.sum_le_sum fun p _ => h2 p
    _ = (pof i).card * 3 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        first | rfl | skip
    _ ≤ 18 := by have := card_pof_le i; omega

/-- two links share a plaquette -/
def Share (i j : TLink L N) : Prop :=
  ∃ p : PI L N, p.2.1 < p.2.2 ∧ i ∈ plk p ∧ j ∈ plk p

theorem share_of_nn {i j : TLink L N} (h : nn i j ≠ 0) : Share i j := by
  unfold nn at h
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  exact ⟨p, (Finset.mem_filter.1 hp).2⟩

/-! ### dependence of the one-site conditional law on a second link -/

theorem diff_outside {U V : TLink L N → SUc} {i j : TLink L N}
    (hUV : ∀ k, k ≠ j → U k = V k) (u : SUc) (p : PI L N)
    (hp : ¬ (p.2.1 < p.2.2 ∧ i ∈ plk p ∧ j ∈ plk p)) :
    ptm (Function.update V i u) p - ptm (Function.update U i u) p = ptm V p - ptm U p := by
  by_cases hlt : p.2.1 < p.2.2
  · by_cases hi : i ∈ plk p
    · have hj : j ∉ plk p := fun hj => hp ⟨hlt, hi, hj⟩
      have e1 : ptm (Function.update V i u) p = ptm (Function.update U i u) p :=
        ptm_congr (fun k hk => by
          by_cases hki : k = i
          · subst hki; simp
          · have hkj : k ≠ j := fun h => hj (h ▸ hk)
            simp [Function.update_apply, hki, (hUV k hkj).symm])
      have e2 : ptm V p = ptm U p :=
        ptm_congr (fun k hk => (hUV k (fun h => hj (h ▸ hk))).symm)
      rw [e1, e2]; simp
    · have e1 : ptm (Function.update V i u) p = ptm V p :=
        ptm_congr (fun k hk => by
          have hki : k ≠ i := fun h => hi (h ▸ hk)
          simp [Function.update_apply, hki])
      have e2 : ptm (Function.update U i u) p = ptm U p :=
        ptm_congr (fun k hk => by
          have hki : k ≠ i := fun h => hi (h ▸ hk)
          simp [Function.update_apply, hki])
      rw [e1, e2]
  · have z : ∀ W : TLink L N → SUc, ptm W p = 0 := fun W => by simp only [ptm, if_neg hlt]
    rw [z, z, z, z]

attribute [local irreducible] ptm in
theorem wilsonH_update_decomp (β : ℝ) (hβ : 0 ≤ β) (i j : TLink L N)
    {U V : TLink L N → SUc} (hUV : ∀ k, k ≠ j → U k = V k) :
    ∃ κ : ℝ, ∃ k : SUc → ℝ, Measurable k ∧ (∀ u, |k u| ≤ 2 * β * (nn i j : ℝ)) ∧
      ∀ u, wilsonH β (Function.update V i u)
        = wilsonH β (Function.update U i u) + k u + κ := by
  have hmu : ∀ (W : TLink L N → SUc) (p : PI L N),
      Measurable (fun u : SUc => ptm (Function.update W i u) p) := fun W p =>
    Measurable.comp (g := fun W' : TLink L N → SUc => ptm W' p) (f := Function.update W i)
      (continuous_ptm p).measurable (measurable_update W (a := i))
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ p ∈ Finset.univ.filter
      (fun p : PI L N => ¬ (p.2.1 < p.2.2 ∧ i ∈ plk p ∧ j ∈ plk p)), (ptm V p - ptm U p) :=
    ⟨_, rfl⟩
  refine ⟨-β * T, fun u => -β * ∑ p ∈ pset i j,
    (ptm (Function.update V i u) p - ptm (Function.update U i u) p), ?_, ?_, ?_⟩
  · exact measurable_const.mul (Finset.measurable_sum _ fun p _ => (hmu V p).sub (hmu U p))
  · intro u
    rw [abs_mul, abs_neg, abs_of_nonneg hβ]
    have hb : |∑ p ∈ pset i j, (ptm (Function.update V i u) p - ptm (Function.update U i u) p)|
        ≤ (nn i j : ℝ) * 2 := by
      calc _ ≤ ∑ p ∈ pset i j,
            |ptm (Function.update V i u) p - ptm (Function.update U i u) p| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ pset i j, (2 : ℝ) := Finset.sum_le_sum fun p _ => by
          have a1 := ptm_nonneg (Function.update V i u) p
          have a2 := ptm_le_two (Function.update V i u) p
          have a3 := ptm_nonneg (Function.update U i u) p
          have a4 := ptm_le_two (Function.update U i u) p
          exact abs_le.2 ⟨by linarith, by linarith⟩
        _ = (nn i j : ℝ) * 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; rfl
    nlinarith [hb]
  · intro u
    have h2 : ∑ p : PI L N, (ptm (Function.update V i u) p - ptm (Function.update U i u) p)
        = (∑ p ∈ pset i j, (ptm (Function.update V i u) p - ptm (Function.update U i u) p))
          + T := by
      rw [hT]
      have := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : PI L N => p.2.1 < p.2.2 ∧ i ∈ plk p ∧ j ∈ plk p)
        (fun p => ptm (Function.update V i u) p - ptm (Function.update U i u) p)).symm
      rw [this]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr (by unfold pset; first | rfl | congr) fun _ _ => rfl) ?_
      exact Finset.sum_congr rfl fun p hp =>
        diff_outside hUV u p (Finset.mem_filter.1 hp).2
    rw [Finset.sum_sub_distrib] at h2
    rw [wilsonH_eq, wilsonH_eq]
    have h3 : ∑ p : PI L N, ptm (Function.update V i u) p
        = ∑ p : PI L N, ptm (Function.update U i u) p
          + ((∑ p ∈ pset i j, (ptm (Function.update V i u) p - ptm (Function.update U i u) p))
          + T) := by linarith
    rw [h3]
    ring

/-- **I2** : `C i j = (5/4) β n_{ij}` is an influence bound for the Wilson measure -/
theorem infl_wilson (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 36) :
    Dob.Infl haarSU3 (wilsonH (L := L) (N := N) β)
      (fun i j => (5 / 4) * β * (nn i j : ℝ)) := by
  intro i j hji U V hUV h D hh hD
  obtain ⟨κ, k, hkm, hkb, hdec⟩ := wilsonH_update_decomp β h0 i j hUV
  have hnn : (nn i j : ℝ) ≤ 6 := by exact_mod_cast nn_le_six i j
  have hnn0 : (0 : ℝ) ≤ (nn i j : ℝ) := Nat.cast_nonneg _
  have hβn : β * (nn i j : ℝ) ≤ 1 / 36 * 6 :=
    mul_le_mul h1 hnn hnn0 (by norm_num)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * β * (nn i j : ℝ) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have ha3 : a ≤ 1 / 3 := by rw [ha]; nlinarith [hβn]
  have hH : Dob.Bdd (wilsonH (L := L) (N := N) β) := wilsonH_bdd h0
  have hEb : Dob.Bdd (fun u : SUc => Real.exp (wilsonH β (Function.update U i u))) :=
    (hH.comp_update U i).exp
  obtain ⟨c0, hc0, hcE⟩ := (hH.comp_update U i).exp_ge
  have hkB : Dob.Bdd k := ⟨hkm, 2 * β * (nn i j : ℝ), hkb⟩
  have hcore := core haarSU3 (E := fun u : SUc => Real.exp (wilsonH β (Function.update U i u)))
    (k := k) (h := h) (a := a) (D := D) (c0 := c0) hEb hc0 hcE hkB
    (fun u => by rw [ha]; exact hkb u) ha0 ha3 hh hD
  have hnuU : Dob.nu haarSU3 (wilsonH β) i U h
      = avg haarSU3 (fun u : SUc => Real.exp (wilsonH β (Function.update U i u))) h := rfl
  have hnuV : Dob.nu haarSU3 (wilsonH β) i V h
      = avg haarSU3 (fun u => Real.exp (k u)
          * Real.exp (wilsonH β (Function.update U i u))) h := by
    have e : (fun u : SUc => Real.exp (wilsonH β (Function.update V i u)))
        = fun u => Real.exp κ * (Real.exp (k u)
          * Real.exp (wilsonH β (Function.update U i u))) :=
      funext fun u => by
        rw [hdec u, Real.exp_add, Real.exp_add]; ring
    show avg haarSU3 (fun u : SUc => Real.exp (wilsonH β (Function.update V i u))) h = _
    rw [e]
    exact avg_scale haarSU3 _ h (Real.exp_pos κ)
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD (Classical.arbitrary SUc) (Classical.arbitrary SUc))
  show |Dob.nu haarSU3 (wilsonH β) i U h - Dob.nu haarSU3 (wilsonH β) i V h|
    ≤ (5 / 4) * β * (nn i j : ℝ) * D
  rw [hnuU, hnuV, abs_sub_comm]
  refine hcore.trans ?_
  rw [ha]
  nlinarith [mul_nonneg (mul_nonneg h0 hnn0) hD0]

/-- **I3** -/
theorem sum_C_le (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 36) (i : TLink L N) :
    ∑ j ∈ Finset.univ.erase i, (5 / 4) * β * (nn i j : ℝ) ≤ 5 / 8 := by
  rw [← Finset.mul_sum]
  have hS : (∑ j ∈ Finset.univ.erase i, (nn i j : ℝ)) ≤ 18 := by
    exact_mod_cast sum_nn_le i
  have hS0 : 0 ≤ ∑ j ∈ Finset.univ.erase i, (nn i j : ℝ) :=
    Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hS), mul_nonneg (sub_nonneg.2 h1) hS0]

/-- Gibbs average for the Wilson measure -/
noncomputable def muW (β : ℝ) (F : (TLink L N → SUc) → ℝ) : ℝ :=
  Dob.mu haarSU3 (wilsonH (L := L) (N := N) β) F

/-- **B1** : Dobrushin–Theorem D for the 4D Wilson measure, all `L`, `N ≥ 1`, `0 ≤ β ≤ 1/36` -/
theorem wilson_D (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 36)
    (A B : Finset (TLink L N)) (d : TLink L N → ℕ) (R : ℕ)
    (hdA : ∀ i ∈ A, d i = 0) (hdB : ∀ i ∈ B, R ≤ d i)
    (hd : ∀ i j, j ≠ i → Share i j → d j ≤ d i + 1)
    {f g : (TLink L N → SUc) → ℝ} (hf : Dob.Bdd f) (hg : Dob.Bdd g)
    {δ : TLink L N → ℝ} (hδ0 : ∀ j, 0 ≤ δ j) (hosc : Dob.Osc f δ)
    (hδA : ∀ j, j ∉ A → δ j = 0)
    (hgB : ∀ U V, (∀ k ∈ B, U k = V k) → g U = g V) {M : ℝ} (hM : 0 ≤ M)
    (hgM : ∀ U V, |g U - g V| ≤ M) :
    |muW β (fun U => f U * g U) - muW β f * muW β g|
      ≤ 32 * M * (∑ j, δ j) * (2 / 3) ^ R := by
  have hC : ∀ i j : TLink L N, 0 ≤ (5 / 4) * β * (nn i j : ℝ) := fun i j => by positivity
  exact Dob.dobrushin_D haarSU3 (C := fun i j => (5 / 4) * β * (nn i j : ℝ))
    (wilsonH_bdd h0) hC (infl_wilson β h0 h1) A B d R hdA hdB
    (fun i j hji hCne => hd i j hji (share_of_nn (fun hn => hCne (by simp [hn]))))
    (fun i => sum_C_le β h0 h1 i) hf hg hδ0 hosc hδA hgB hM hgM

/-! ## C. cyclic time distance -/

theorem mod_succ_cases (a N : ℕ) (ha : a < N) :
    (a + 1) % N = a + 1 ∨ (a + 1 = N ∧ (a + 1) % N = 0) := by
  rcases Nat.lt_or_ge (a + 1) N with h | h
  · left; exact Nat.mod_eq_of_lt h
  · right
    have : a + 1 = N := by omega
    exact ⟨this, by rw [this]; exact Nat.mod_self N⟩

theorem sum_mod_zero_cases (s N : ℕ) (hN : 0 < N) (h : s < 2 * N) (hm : s % N = 0) :
    s = 0 ∨ s = N := by
  rcases Nat.lt_or_ge s N with h1 | h1
  · left; rw [Nat.mod_eq_of_lt h1] at hm; exact hm
  · right
    have h2 : s % N = (s - N) % N := Nat.mod_eq_sub_mod h1
    have h3 : (s - N) % N = s - N := Nat.mod_eq_of_lt (by omega)
    omega

/-- cyclic distance of time `t` from `t0` -/
def cdist (t0 t : Fin N) : ℕ := min (t - t0).val (t0 - t).val

theorem cdist_self (t0 : Fin N) : cdist t0 t0 = 0 := by
  simp [cdist]

theorem cdist_succ (t0 t : Fin N) :
    cdist t0 (t + 1) ≤ cdist t0 t + 1 ∧ cdist t0 t ≤ cdist t0 (t + 1) + 1 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have e1 : t + 1 - t0 = (t - t0) + 1 := add_sub_right_comm t 1 t0
  have e2 : t0 - t = (t0 - (t + 1)) + 1 := by abel
  have e3 : (t - t0) + (t0 - t) = 0 := by abel
  have e4 : (t + 1 - t0) + (t0 - (t + 1)) = 0 := by abel
  obtain ⟨x, hx⟩ : ∃ x, x = (t - t0).val := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (t0 - t).val := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = (t + 1 - t0).val := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = (t0 - (t + 1)).val := ⟨_, rfl⟩
  have hxl : x < N := by rw [hx]; exact (t - t0).isLt
  have hyl : y < N := by rw [hy]; exact (t0 - t).isLt
  have hxl' : x' < N := by rw [hx']; exact (t + 1 - t0).isLt
  have hyl' : y' < N := by rw [hy']; exact (t0 - (t + 1)).isLt
  have hr1 : x' = (x + 1) % N := by
    rw [hx', hx, e1, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hr2 : y = (y' + 1) % N := by
    rw [hy, hy']
    conv_lhs => rw [e2]
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hr3 : (x + y) % N = 0 := by
    have := congrArg Fin.val e3
    rw [Fin.val_add, Fin.val_zero] at this
    rw [hx, hy]; exact this
  have hr4 : (x' + y') % N = 0 := by
    have := congrArg Fin.val e4
    rw [Fin.val_add, Fin.val_zero] at this
    rw [hx', hy']; exact this
  have c1 := mod_succ_cases x N hxl
  have c2 := mod_succ_cases y' N hyl'
  have c3 := sum_mod_zero_cases (x + y) N hN (by omega) hr3
  have c4 := sum_mod_zero_cases (x' + y') N hN (by omega) hr4
  unfold cdist
  rw [← hx, ← hy, ← hx', ← hy']
  constructor <;> omega

/-! ## D. B2 : time decay -/

theorem measurable_uSlice (t : Fin N) :
    Measurable (fun U : TLink L N → SUc => uSlice U t) := by
  refine measurable_pi_iff.2 fun e => ?_
  exact measurable_pi_apply _

/-- **B2** : decay of correlations between two time slices of the 4D Wilson measure,
all `L, N ≥ 1`, `0 ≤ β ≤ 1/36`, rate `2/3` -/
theorem wilson_decay (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 36)
    {F G : SliceConfig L → ℝ} (hF : Dob.Bdd F) (hG : Dob.Bdd G) {a b : ℝ}
    (hFa : ∀ u, |F u| ≤ a) (hGb : ∀ u, |G u| ≤ b) (t0 t1 : Fin N) :
    |muW β (fun U : TLink L N → SUc => F (uSlice U t0) * G (uSlice U t1))
        - muW β (fun U : TLink L N → SUc => F (uSlice U t0))
          * muW β (fun U : TLink L N → SUc => G (uSlice U t1))|
      ≤ 32 * (2 * b) * ((Fintype.card (SliceIdx L) : ℝ) * (2 * a))
          * (2 / 3) ^ (min (t1 - t0).val (t0 - t1).val) := by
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
  have key := wilson_D β h0 h1 A B (fun l : TLink L N => cdist t0 l.1.1)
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
  have hp : 0 ≤ (2 / 3 : ℝ) ^ (min (t1 - t0).val (t0 - t1).val) := by positivity
  have h32 : 0 ≤ 32 * (2 * b) := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum h32) hp

end Wilson

end Wil
end YMN

#print axioms YMN.Wil.wilson_D
#print axioms YMN.Wil.wilson_decay
