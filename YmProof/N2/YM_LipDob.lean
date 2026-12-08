import Mathlib
import YmProof.N2.YM_Influence
import YmProof.SUN.YM_WideGap

/-!
Dobrushin's comparison argument with the oscillation measured by Lipschitz constants,
applied to the 4D Wilson measure.  The influence is `link_influence`.
-/

open MeasureTheory Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

namespace YMN
namespace N2
open YM.Step Dob
variable [Rank]

/-- `g` is `L`-Lipschitz along one-parameter subgroups. -/
def LipG (L : ℝ) (g : SUc → ℝ) : Prop :=
  ∀ (u v : SUc) (X : Mt), IsSu X → (v : Mt) = exp X * (u : Mt) → |g v - g u| ≤ L * ‖X‖

theorem lipG_lipS {L : ℝ} {g : SUc → ℝ} (h : LipG L g) : LipS L g := by
  intro U hU X hX
  have h1 : IsSU (exp X * U) := isSU_mul (isSU_exp hX) hU
  have a := ext_val g (mk _ h1)
  have b := ext_val g (mk _ hU)
  have c := h (mk _ hU) (mk _ h1) X hX rfl
  rw [← a, ← b] at c
  exact c

/-- a bound by the Frobenius distance gives the Lipschitz property -/
theorem lipG_of_dist {L : ℝ} (hL : 0 ≤ L) {g : SUc → ℝ}
    (h : ∀ u v : SUc, |g v - g u| ≤ L * ‖(v : Mt) - (u : Mt)‖) : LipG L g := by
  intro u v X hX e
  refine (h u v).trans (mul_le_mul_of_nonneg_left ?_ hL)
  have : (v : Mt) - u = (exp X - 1) * (u : Mt) := by
    rw [e, Matrix.sub_mul, Matrix.one_mul]
  rw [this, norm_unitary_right (isSU_val u)]
  exact YM.Curv.exp_sub_one_le X hX.1

/-- diameter of `SU(N)` in this sense -/
theorem lipG_diam : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (L : ℝ), 0 ≤ L → ∀ g : SUc → ℝ, LipG L g → ∀ x y : SUc, |g x - g y| ≤ L * D := by
  obtain ⟨D, D0, h⟩ := lipS_osc
  exact ⟨D, D0, fun L hL g hg x y => h L hL g (lipG_lipS hg) x y⟩

section Dyn
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {C : ι → ι → ℝ}

def LOsc (f : (ι → SUc) → ℝ) (δ : ι → ℝ) : Prop :=
  ∀ j (U : ι → SUc), LipG (δ j) (fun u => f (Function.update U j u))

def InflL (H : (ι → SUc) → ℝ) (C : ι → ι → ℝ) : Prop :=
  ∀ i j, j ≠ i → ∀ (U : ι → SUc) (v : SUc) (X : Mt), IsSu X → (v : Mt) = exp X * (U j : Mt) →
    ∀ (h : SUc → ℝ) (D : ℝ), Bdd h → 0 ≤ D → LipG D h →
      |Dob.nu haarSU3 H i (Function.update U j v) h - Dob.nu haarSU3 H i U h| ≤ C i j * ‖X‖ * D

theorem LOsc_Tk {H : (ι → SUc) → ℝ} (hH : Bdd H) (hInf : InflL H C) (i : ι)
    {f : (ι → SUc) → ℝ} (hf : Bdd f) {δ : ι → ℝ} (hδ : ∀ j, 0 ≤ δ j) (hosc : LOsc f δ) :
    LOsc (Dob.Tk haarSU3 H i f) (stepδ C i δ) := by
  intro j U u v X hX e
  by_cases hj : j = i
  · subst hj
    have key : Dob.Tk haarSU3 H j f (Function.update U j v) = Dob.Tk haarSU3 H j f (Function.update U j u) := by
      rw [Dob.Tk_update, Dob.Tk_update]
    simp only [stepδ, if_true, zero_mul]
    rw [key, sub_self, abs_zero]
  · set Uu := Function.update U j u with hUu
    set Uv := Function.update U j v with hUv
    have eUv : Uv = Function.update Uu j v := by rw [hUu, hUv, Function.update_idem]
    have eUj : Uu j = u := by rw [hUu, Function.update_self]
    have hfU : Bdd (fun w : SUc => f (Function.update Uu i w)) := hf.comp_update Uu i
    have hfV : Bdd (fun w : SUc => f (Function.update Uv i w)) := hf.comp_update Uv i
    have t1 : |Dob.nu haarSU3 H i Uu (fun w => f (Function.update Uv i w))
        - Dob.nu haarSU3 H i Uu (fun w => f (Function.update Uu i w))| ≤ δ j * ‖X‖ := by
      rw [← nu_sub haarSU3 hH i Uu hfV hfU]
      refine nu_abs_le haarSU3 hH i Uu (hfV.sub hfU) (fun w => ?_)
      have a : Function.update Uu i w = Function.update (Function.update U i w) j u := by
        rw [hUu, Function.update_comm hj]
      have b : Function.update Uv i w = Function.update (Function.update U i w) j v := by
        rw [hUv, Function.update_comm hj]
      show |f (Function.update Uv i w) - f (Function.update Uu i w)| ≤ δ j * ‖X‖
      rw [a, b]
      exact hosc j (Function.update U i w) u v X hX e
    have t2 : |Dob.nu haarSU3 H i Uv (fun w => f (Function.update Uv i w))
        - Dob.nu haarSU3 H i Uu (fun w => f (Function.update Uv i w))| ≤ C i j * ‖X‖ * δ i := by
      have h := hInf i j hj Uu v X hX (by rw [eUj]; exact e) _ (δ i) hfV (hδ i) (hosc i Uv)
      rwa [← eUv] at h
    have h3 := abs_sub_le (Dob.nu haarSU3 H i Uv (fun w => f (Function.update Uv i w)))
      (Dob.nu haarSU3 H i Uu (fun w => f (Function.update Uv i w)))
      (Dob.nu haarSU3 H i Uu (fun w => f (Function.update Uu i w)))
    have e2 : stepδ C i δ j * ‖X‖ = δ j * ‖X‖ + C i j * ‖X‖ * δ i := by
      simp only [stepδ, if_neg hj]; ring
    rw [e2]
    unfold Dob.Tk
    linarith

theorem fseq_good_L {H : (ι → SUc) → ℝ} (hH : Bdd H) (hC : ∀ i j, 0 ≤ C i j)
    (hInf : InflL H C) (s : ℕ → ι) {f0 : (ι → SUc) → ℝ} (hf0 : Bdd f0) {δ0 : ι → ℝ}
    (hδ0 : ∀ j, 0 ≤ δ0 j) (hosc : LOsc f0 δ0) :
    ∀ k, Bdd (fseq haarSU3 H s f0 k) ∧ LOsc (fseq haarSU3 H s f0 k) (dseq C s δ0 k) := by
  intro k
  induction k with
  | zero => exact ⟨hf0, hosc⟩
  | succ k ih =>
    exact ⟨Bdd_Tk haarSU3 hH (s k) ih.1,
      LOsc_Tk hH hInf (s k) ih.1 (dseq_nonneg hC s hδ0 k) ih.2⟩

theorem mu_fseq_L {H : (ι → SUc) → ℝ} (hH : Bdd H) (s : ℕ → ι) {f0 : (ι → SUc) → ℝ}
    (hg : ∀ k, Bdd (fseq haarSU3 H s f0 k)) :
    ∀ k, Dob.mu haarSU3 H (fseq haarSU3 H s f0 k) = Dob.mu haarSU3 H f0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : fseq haarSU3 H s f0 (k + 1) = Dob.Tk haarSU3 H (s k) (fseq haarSU3 H s f0 k) := rfl
    rw [e, mu_Tk haarSU3 hH (s k) (hg k), ih]

theorem LOsc_Osc {D : ℝ} (hD : ∀ (L : ℝ), 0 ≤ L → ∀ g : SUc → ℝ, LipG L g → ∀ x y : SUc,
      |g x - g y| ≤ L * D)
    {f : (ι → SUc) → ℝ} {δ : ι → ℝ} (hδ : ∀ j, 0 ≤ δ j) (hosc : LOsc f δ) :
    Osc f (fun j => δ j * D) := by
  intro j U V hUV
  have h := hD (δ j) (hδ j) _ (hosc j U) (U j) (V j)
  have e : Function.update U j (V j) = V := by
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · rw [Function.update_of_ne hk, hUV k hk]
  rwa [Function.update_eq_self, e] at h

theorem comparison_L {D : ℝ} (D0 : 0 ≤ D)
    (hD : ∀ (L : ℝ), 0 ≤ L → ∀ g : SUc → ℝ, LipG L g → ∀ x y : SUc, |g x - g y| ≤ L * D)
    {H gt : (ι → SUc) → ℝ} (hH : Bdd H) (hgt : Bdd gt) {M : ℝ} (hM : 0 < M)
    (hlo : ∀ U, M ≤ gt U) (hhi : ∀ U, gt U ≤ 2 * M)
    (B : Finset ι) (hgB : ∀ U V, (∀ k ∈ B, U k = V k) → gt U = gt V)
    (hC : ∀ i j, 0 ≤ C i j) (hInf : InflL H C) {w : ι → ℝ} (hw1 : ∀ j, 1 ≤ w j) {θ : ℝ}
    (hθ1 : θ < 1) (hθ : ∀ i, ∑ j ∈ Finset.univ.erase i, C i j * w j ≤ θ * w i)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ j ∈ B, 1 ≤ r * w j)
    {f : (ι → SUc) → ℝ} (hf : Bdd f) {δ : ι → ℝ} (hδ0 : ∀ j, 0 ≤ δ j) (hosc : LOsc f δ)
    (hne : Nonempty ι) :
    ∀ ε : ℝ, 0 < ε →
      |Dob.mu haarSU3 (Hlog H gt) f - Dob.mu haarSU3 H f|
        ≤ D * (r * ((∑ j, w j * δ j) / (1 - θ))) + ε := by
  intro ε hε
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let s : ℕ → ι := sweep e hpos
  have hvis : ∀ q j, s (Fintype.card ι * q + (e j).val) = j := sweep_visit e hpos
  have hε' : 0 < ε / (2 * D + 1) := by positivity
  obtain ⟨K, hK⟩ := dseq_small hC hw1 hθ1 hθ hδ0 e hpos s hvis _ hε'
  have hg := fseq_good_L hH hC hInf s hf hδ0 hosc
  have hH' := Bdd_Hlog hH hgt hM hlo hhi
  have gosc : ∀ k, Osc (fseq haarSU3 H s f k) (fun j => dseq C s δ k j * D) := fun k =>
    LOsc_Osc hD (dseq_nonneg hC s hδ0 k) (hg k).2
  have t1 : ∀ n, |Dob.mu haarSU3 (Hlog H gt) (fseq haarSU3 H s f n) - Dob.mu haarSU3 (Hlog H gt) f|
      ≤ ∑ k ∈ Finset.range n, (if s k ∈ B then dseq C s δ k (s k) * D else 0) := by
    intro n
    induction n with
    | zero => simp [fseq]
    | succ n ih =>
      have h6 := L6 haarSU3 hH hgt hM hlo hhi B hgB (s n) (hg n).1 (gosc n)
      have e1 : fseq haarSU3 H s f (n + 1) = Dob.Tk haarSU3 H (s n) (fseq haarSU3 H s f n) := rfl
      rw [Finset.sum_range_succ, e1]
      have h3 := abs_sub_le (Dob.mu haarSU3 (Hlog H gt) (Dob.Tk haarSU3 H (s n) (fseq haarSU3 H s f n)))
        (Dob.mu haarSU3 (Hlog H gt) (fseq haarSU3 H s f n)) (Dob.mu haarSU3 (Hlog H gt) f)
      have h4 := abs_sub_comm
        (Dob.mu haarSU3 (Hlog H gt) (Dob.Tk haarSU3 H (s n) (fseq haarSU3 H s f n)))
        (Dob.mu haarSU3 (Hlog H gt) (fseq haarSU3 H s f n))
      linarith
  have t2 := mu_diff_bound haarSU3 hH' hH (hg K).1 (ε := fun j => dseq C s δ K j * D) (gosc K)
  have t3 := mu_fseq_L hH s (fun k => (hg k).1) K
  have hθpos : 0 < 1 - θ := sub_pos.2 hθ1
  have hsum : ∑ k ∈ Finset.range K, (if s k ∈ B then dseq C s δ k (s k) * D else 0)
      ≤ D * (r * ((∑ j, w j * δ j) / (1 - θ))) := by
    have h1 : ∑ k ∈ Finset.range K, (if s k ∈ B then dseq C s δ k (s k) * D else 0)
        ≤ ∑ k ∈ Finset.range K, (D * r) * (w (s k) * dseq C s δ k (s k)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have ha := dseq_nonneg hC s hδ0 k (s k)
      have hw0 : 0 ≤ w (s k) := le_trans zero_le_one (hw1 _)
      split_ifs with hk
      · have := mul_le_mul_of_nonneg_right (hr _ hk) (mul_nonneg ha D0)
        rw [one_mul] at this
        exact this.trans (le_of_eq (by ring))
      · exact mul_nonneg (mul_nonneg D0 hr0) (mul_nonneg hw0 ha)
    have h2 := phi_telescope hC hθ s hδ0 K
    have h3 : 0 ≤ ∑ j, w j * dseq C s δ K j := Finset.sum_nonneg fun j _ =>
      mul_nonneg (le_trans zero_le_one (hw1 j)) (dseq_nonneg hC s hδ0 K j)
    have h4 : (1 - θ) * ∑ k ∈ Finset.range K, w (s k) * dseq C s δ k (s k)
        ≤ ∑ j, w j * δ j := by
      rw [Finset.mul_sum]
      have : ∑ k ∈ Finset.range K, (1 - θ) * (w (s k) * dseq C s δ k (s k))
          = ∑ k ∈ Finset.range K, (1 - θ) * w (s k) * dseq C s δ k (s k) :=
        Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
      rw [this]; linarith
    have h5 : ∑ k ∈ Finset.range K, w (s k) * dseq C s δ k (s k)
        ≤ (∑ j, w j * δ j) / (1 - θ) := by
      rw [le_div_iff₀ hθpos]; linarith
    refine h1.trans ?_
    rw [← Finset.mul_sum, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h5 (mul_nonneg D0 hr0)
  have h6 := abs_sub_le (Dob.mu haarSU3 (Hlog H gt) f)
    (Dob.mu haarSU3 (Hlog H gt) (fseq haarSU3 H s f K)) (Dob.mu haarSU3 H f)
  rw [t3] at t2
  have h7 := abs_sub_comm (Dob.mu haarSU3 (Hlog H gt) f)
    (Dob.mu haarSU3 (Hlog H gt) (fseq haarSU3 H s f K))
  have h8 : 2 * ∑ j, dseq C s δ K j * D ≤ ε := by
    rw [← Finset.sum_mul]
    have a : (∑ j, dseq C s δ K j) * D ≤ ε / (2 * D + 1) * D :=
      mul_le_mul_of_nonneg_right hK.le D0
    have b : 2 * (ε / (2 * D + 1) * D) ≤ ε := by
      have : 2 * (ε / (2 * D + 1) * D) = ε * (2 * D) / (2 * D + 1) := by ring
      rw [this, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have h9 := t1 K
  linarith

/-- exponential decay of covariances, `θ₀` = the Dobrushin row sum -/
theorem dobrushin_L {D : ℝ} (D0 : 0 ≤ D)
    (hD : ∀ (L : ℝ), 0 ≤ L → ∀ g : SUc → ℝ, LipG L g → ∀ x y : SUc, |g x - g y| ≤ L * D)
    {H : (ι → SUc) → ℝ} (hH : Bdd H) (hC : ∀ i j, 0 ≤ C i j)
    (hInf : InflL H C) (A B : Finset ι) (d : ι → ℕ) (R : ℕ)
    (hdA : ∀ i ∈ A, d i = 0) (hdB : ∀ i ∈ B, R ≤ d i)
    (hd : ∀ i j, j ≠ i → C i j ≠ 0 → d j ≤ d i + 1)
    {θ0 : ℝ} (t0 : 0 ≤ θ0) (t1 : θ0 < 1)
    (hsum : ∀ i, ∑ j ∈ Finset.univ.erase i, C i j ≤ θ0)
    {f g : (ι → SUc) → ℝ} (hf : Bdd f) (hg : Bdd g) {δ : ι → ℝ} (hδ0 : ∀ j, 0 ≤ δ j)
    (hosc : LOsc f δ) (hδA : ∀ j, j ∉ A → δ j = 0)
    (hgB : ∀ U V, (∀ k ∈ B, U k = V k) → g U = g V) {M : ℝ} (hM : 0 ≤ M)
    (hgM : ∀ U V, |g U - g V| ≤ M) :
    |Dob.mu haarSU3 H (fun U => f U * g U) - Dob.mu haarSU3 H f * Dob.mu haarSU3 H g|
      ≤ 2 * M * D * ((∑ j, δ j) / (1 - 2 * θ0 / (1 + θ0))) * ((1 + θ0) / 2) ^ R := by
  have h1t : (0:ℝ) < 1 + θ0 := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 / (1 + θ0) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (1 + θ0) / 2 := ⟨_, rfl⟩
  obtain ⟨θ, hθd⟩ : ∃ θ : ℝ, θ = 2 * θ0 / (1 + θ0) := ⟨_, rfl⟩
  rw [← hθd, ← hq]
  have a1 : 1 ≤ a := by rw [ha, le_div_iff₀ h1t]; linarith
  have q0 : 0 ≤ q := by rw [hq]; linarith
  have qa : q * a = 1 := by rw [hq, ha]; field_simp
  have aθ : a * θ0 = θ := by rw [ha, hθd]; ring
  have θ1 : θ < 1 := by rw [hθd, div_lt_one h1t]; linarith
  have hθpos : 0 < 1 - θ := sub_pos.2 θ1
  have hS : 0 ≤ ∑ j, δ j := Finset.sum_nonneg fun j _ => hδ0 j
  have hRHS : 0 ≤ 2 * M * D * ((∑ j, δ j) / (1 - θ)) * q ^ R := by
    have : 0 ≤ (∑ j, δ j) / (1 - θ) := div_nonneg hS hθpos.le
    positivity
  by_cases hconst : ∀ U V, g U = g V
  · rw [cov_const haarSU3 hH hf hconst, sub_self, abs_zero]; exact hRHS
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
  obtain ⟨U0⟩ : Nonempty (ι → SUc) := inferInstance
  have hbdd : BddBelow (Set.range g) :=
    ⟨g U0 - M, by
      rintro _ ⟨U, rfl⟩
      have := abs_le.1 (hgM U U0)
      linarith [this.1]⟩
  obtain ⟨m, hm_le, hm_ge⟩ : ∃ m : ℝ, (∀ U, m ≤ g U) ∧ (∀ U, g U - M ≤ m) :=
    ⟨⨅ U, g U, fun U => ciInf_le hbdd U, fun U => le_ciInf fun V => by
      have := abs_le.1 (hgM U V)
      linarith [this.2]⟩
  let gt : (ι → SUc) → ℝ := fun U => g U - m + M
  have hgt : Bdd gt := (hg.sub (Bdd.const m)).add (Bdd.const M)
  have hlo : ∀ U, M ≤ gt U := fun U => by have := hm_le U; simp only [gt]; linarith
  have hhi : ∀ U, gt U ≤ 2 * M := fun U => by have := hm_ge U; simp only [gt]; linarith
  have hgtB : ∀ U V, (∀ k ∈ B, U k = V k) → gt U = gt V := fun U V h => by
    simp only [gt]; rw [hgB U V h]
  have hcov : Dob.mu haarSU3 H (fun U => f U * g U) - Dob.mu haarSU3 H f * Dob.mu haarSU3 H g
      = Dob.mu haarSU3 H (fun U => f U * gt U)
        - Dob.mu haarSU3 H f * Dob.mu haarSU3 H gt := by
    have e1 : (fun U => f U * g U) = fun U => f U * gt U + (m - M) * f U :=
      funext fun U => by simp only [gt]; ring
    have e2 : g = fun U => gt U + (m - M) := funext fun U => by simp only [gt]; ring
    have a1 := mu_add haarSU3 hH (hf.mul hgt) ((Bdd.const (m - M)).mul hf)
    have a2 := mu_add haarSU3 hH hgt (Bdd.const (m - M))
    have a3 := mu_const_mul haarSU3 (H := H) f (m - M)
    have a4 := mu_const haarSU3 hH (m - M)
    rw [e1, a1, a3]
    conv_lhs => rw [e2]
    rw [a2, a4]
    ring
  rw [hcov, cov_eq haarSU3 hH hf hgt hMpos hlo, abs_mul]
  let w : ι → ℝ := fun j => a ^ (d j)
  have hw1 : ∀ j, 1 ≤ w j := fun j => one_le_pow₀ a1
  have hθ : ∀ i, ∑ j ∈ Finset.univ.erase i, C i j * w j ≤ θ * w i := by
    intro i
    have hwi : 0 ≤ w i := le_trans zero_le_one (hw1 i)
    have h1 : ∀ j ∈ Finset.univ.erase i, C i j * w j ≤ C i j * (a * w i) := by
      intro j hj
      by_cases h0 : C i j = 0
      · rw [h0]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (hC i j)
        have := hd i j (Finset.ne_of_mem_erase hj) h0
        show a ^ (d j) ≤ a * a ^ (d i)
        rw [← pow_succ']
        exact pow_le_pow_right₀ a1 this
    have h2 : ∑ j ∈ Finset.univ.erase i, C i j * w j
        ≤ (∑ j ∈ Finset.univ.erase i, C i j) * (a * w i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum h1
    have h3 := mul_le_mul_of_nonneg_right (hsum i)
      (mul_nonneg (zero_le_one.trans a1) hwi)
    refine h2.trans (h3.trans (le_of_eq ?_))
    rw [← aθ]; ring
  have hr : ∀ j ∈ B, 1 ≤ q ^ R * w j := by
    intro j hj
    have h1 : a ^ R ≤ w j := pow_le_pow_right₀ a1 (hdB j hj)
    have h2 : q ^ R * a ^ R = 1 := by rw [← mul_pow, qa, one_pow]
    calc (1 : ℝ) = q ^ R * a ^ R := h2.symm
      _ ≤ q ^ R * w j := mul_le_mul_of_nonneg_left h1 (pow_nonneg q0 _)
  have hΦ : ∑ j, w j * δ j = ∑ j, δ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ A
    · simp only [w, hdA j hj, pow_zero, one_mul]
    · rw [hδA j hj]; simp
  have hcomp := comparison_L D0 hD hH hgt hMpos hlo hhi B hgtB hC hInf (w := w) hw1
    θ1 hθ (r := q ^ R) (pow_nonneg q0 _) hr hf hδ0 hosc hne
  have hmg : |Dob.mu haarSU3 H gt| ≤ 2 * M :=
    mu_abs_le haarSU3 hH hgt (fun U => by
      rw [abs_of_pos (lt_of_lt_of_le hMpos (hlo U))]; exact hhi U)
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  have hε : 0 < ε' / (2 * M) := by positivity
  have h := hcomp _ hε
  rw [hΦ] at h
  refine (mul_le_mul hmg h (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  field_simp

end Dyn

/-! ## the Wilson measure -/

section Wilson
variable {L N : ℕ} [NeZero L] [NeZero N]
open Wil Wide

/-- the staple of plaquette `p` seen from link `i` -/
noncomputable def staple (U : TLink L N → SUc) (i : TLink L N) (p : Wil.PI L N) : SUc :=
  if i = (p.1, p.2.1) then
    U (tshift p.1 p.2.1, p.2.2) * (U (tshift p.1 p.2.2, p.2.1))⁻¹ * (U (p.1, p.2.2))⁻¹
  else if i = (tshift p.1 p.2.1, p.2.2) then
    (U (tshift p.1 p.2.2, p.2.1))⁻¹ * (U (p.1, p.2.2))⁻¹ * U (p.1, p.2.1)
  else if i = (tshift p.1 p.2.2, p.2.1) then
    (U (tshift p.1 p.2.1, p.2.2))⁻¹ * (U (p.1, p.2.1))⁻¹ * U (p.1, p.2.2)
  else U (tshift p.1 p.2.1, p.2.2) |> fun b => (U (tshift p.1 p.2.2, p.2.1)) * b⁻¹ * (U (p.1, p.2.1))⁻¹

theorem links_distinct (hL : 2 ≤ L) (hN : 2 ≤ N) (p : Wil.PI L N) (hlt : p.2.1 < p.2.2) :
    [((p.1, p.2.1) : TLink L N), (tshift p.1 p.2.1, p.2.2), (tshift p.1 p.2.2, p.2.1),
      (p.1, p.2.2)].Nodup := by
  obtain ⟨x, μ, ν⟩ := p
  dsimp only at hlt ⊢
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
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨d12, d13, d14⟩, ⟨d23, d24⟩, d34⟩

theorem staple_linear (hL : 2 ≤ L) (hN : 2 ≤ N) (U : TLink L N → SUc) (i : TLink L N)
    (p : Wil.PI L N) (hlt : p.2.1 < p.2.2) (hi : i ∈ Wil.plk p) (u : SUc) :
    nReTr (tplaq (Function.update U i u) p.1 p.2.1 p.2.2)
      = YM.SUNLink.trField (N := Rank.n) (staple U i p).1 u := by
  have nd := links_distinct hL hN p hlt
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at nd
  obtain ⟨⟨d12, d13, d14⟩, ⟨d23, d24⟩, d34⟩ := nd
  rw [Wil.mem_plk_iff] at hi
  have hi' : i = (p.1, p.2.1) ∨ i = (tshift p.1 p.2.1, p.2.2) ∨ i = (tshift p.1 p.2.2, p.2.1)
      ∨ i = (p.1, p.2.2) := by
    simpa only [Prod.ext_iff] using hi
  unfold tplaq staple
  rcases hi' with h | h | h | h <;> subst h
  · rw [if_pos rfl, Function.update_self, Function.update_of_ne (Ne.symm d12),
      Function.update_of_ne (Ne.symm d13), Function.update_of_ne (Ne.symm d14)]
    have e := lin_dir 1 (U (tshift p.1 p.2.1, p.2.2) * (U (tshift p.1 p.2.2, p.2.1))⁻¹
      * (U (p.1, p.2.2))⁻¹) u
    simp only [one_mul, mul_one, mul_assoc] at e ⊢
    exact e
  · rw [if_neg (Ne.symm d12), if_pos rfl, Function.update_self, Function.update_of_ne d12,
      Function.update_of_ne (Ne.symm d23), Function.update_of_ne (Ne.symm d24)]
    have e := lin_dir (U (p.1, p.2.1)) ((U (tshift p.1 p.2.2, p.2.1))⁻¹ * (U (p.1, p.2.2))⁻¹) u
    simp only [mul_assoc] at e ⊢
    exact e
  · rw [if_neg (Ne.symm d13), if_neg (Ne.symm d23), if_pos rfl, Function.update_self,
      Function.update_of_ne d13, Function.update_of_ne d23, Function.update_of_ne (Ne.symm d34)]
    have e := lin_inv (U (p.1, p.2.1) * U (tshift p.1 p.2.1, p.2.2)) ((U (p.1, p.2.2))⁻¹) u
    simp only [_root_.mul_inv_rev, inv_inv, mul_assoc] at e ⊢
    exact e
  · rw [if_neg (Ne.symm d14), if_neg (Ne.symm d24), if_neg (Ne.symm d34), Function.update_self,
      Function.update_of_ne d14, Function.update_of_ne d24, Function.update_of_ne d34]
    have e := lin_inv (U (p.1, p.2.1) * U (tshift p.1 p.2.1, p.2.2)
      * (U (tshift p.1 p.2.2, p.2.1))⁻¹) 1 u
    simp only [_root_.mul_inv_rev, inv_inv, inv_one, mul_one, mul_assoc] at e ⊢
    exact e

theorem norm_inv_sub (a b : SUc) : ‖((a⁻¹ : SUc) : Mt) - ((b⁻¹ : SUc) : Mt)‖ = ‖(a : Mt) - (b : Mt)‖ := by
  have e : ((a⁻¹ : SUc) : Mt) - ((b⁻¹ : SUc) : Mt) = ((a : Mt) - (b : Mt))ᴴ := by
    rw [conjTranspose_sub]; rfl
  rw [e, frobenius_norm_conjTranspose]

theorem norm_mul_sub (a b c d : SUc) :
    ‖((a * b : SUc) : Mt) - ((c * d : SUc) : Mt)‖ ≤ ‖(a : Mt) - (c : Mt)‖ + ‖(b : Mt) - (d : Mt)‖ := by
  have e : ((a * b : SUc) : Mt) - ((c * d : SUc) : Mt)
      = ((a : Mt) - (c : Mt)) * (b : Mt) + (c : Mt) * ((b : Mt) - (d : Mt)) := by
    show (a : Mt) * (b : Mt) - (c : Mt) * (d : Mt) = _
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_unitary_right (isSU_val b), norm_unitary_left (isSU_val c)]

theorem norm_mul3_sub (a b c a' b' c' : SUc) :
    ‖((a * b * c : SUc) : Mt) - ((a' * b' * c' : SUc) : Mt)‖
      ≤ ‖(a : Mt) - (a' : Mt)‖ + ‖(b : Mt) - (b' : Mt)‖ + ‖(c : Mt) - (c' : Mt)‖ :=
  (norm_mul_sub _ _ _ _).trans (add_le_add (norm_mul_sub _ _ _ _) le_rfl)

theorem staple_diff (hL : 2 ≤ L) (hN : 2 ≤ N) (U : TLink L N → SUc) (i j : TLink L N) (v : SUc)
    (p : Wil.PI L N) (hlt : p.2.1 < p.2.2) (hi : i ∈ Wil.plk p) (hji : j ≠ i) :
    ‖(staple (Function.update U j v) i p).1 - (staple U i p).1‖
      ≤ if j ∈ Wil.plk p then ‖(v : Mt) - (U j : Mt)‖ else 0 := by
  have nd := links_distinct hL hN p hlt
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at nd
  obtain ⟨⟨d12, d13, d14⟩, ⟨d23, d24⟩, d34⟩ := nd
  set V := Function.update U j v with hV
  set Δ : TLink L N → ℝ := fun k => ‖(V k : Mt) - (U k : Mt)‖ with hΔ
  have Δ0 : ∀ k, k ≠ j → Δ k = 0 := fun k hk => by
    simp only [hΔ, hV, Function.update_of_ne hk, sub_self, norm_zero]
  have Δj : Δ j = ‖(v : Mt) - (U j : Mt)‖ := by simp only [hΔ, hV, Function.update_self]
  have three : ∀ a b c : TLink L N, a ≠ b → a ≠ c → b ≠ c → (j ∈ Wil.plk p ↔ j = a ∨ j = b ∨ j = c) →
      Δ a + Δ b + Δ c ≤ if j ∈ Wil.plk p then ‖(v : Mt) - (U j : Mt)‖ else 0 := by
    intro a b c ab ac bc hm
    by_cases h : j ∈ Wil.plk p
    · rw [if_pos h, ← Δj]
      rcases hm.1 h with e | e | e
      · rw [← e] at ab ac ⊢
        rw [Δ0 b ab.symm, Δ0 c ac.symm]; linarith
      · rw [← e] at ab bc ⊢
        rw [Δ0 a ab, Δ0 c bc.symm]; linarith
      · rw [← e] at ac bc ⊢
        rw [Δ0 a ac, Δ0 b bc]; linarith
    · rw [if_neg h]
      have n := fun e => h (hm.2 e)
      rw [Δ0 a (fun e => n (Or.inl e.symm)), Δ0 b (fun e => n (Or.inr (Or.inl e.symm))),
        Δ0 c (fun e => n (Or.inr (Or.inr e.symm)))]
      linarith
  have mem : j ∈ Wil.plk p ↔ j = (p.1, p.2.1) ∨ j = (tshift p.1 p.2.1, p.2.2)
      ∨ j = (tshift p.1 p.2.2, p.2.1) ∨ j = (p.1, p.2.2) := by
    simp [Wil.plk]
  have hi' : i = (p.1, p.2.1) ∨ i = (tshift p.1 p.2.1, p.2.2) ∨ i = (tshift p.1 p.2.2, p.2.1)
      ∨ i = (p.1, p.2.2) := by
    simpa [Wil.plk] using hi
  unfold staple
  rcases hi' with h | h | h | h <;> subst h
  · simp only [if_pos]
    refine (norm_mul3_sub _ _ _ _ _ _).trans ?_
    rw [norm_inv_sub, norm_inv_sub]
    refine three _ _ _ d23 d24 d34 ?_
    rw [mem]; simp only [hji, false_or]
  · simp only [if_neg (Ne.symm d12), if_true]
    refine (norm_mul3_sub _ _ _ _ _ _).trans ?_
    rw [norm_inv_sub, norm_inv_sub]
    refine three _ _ _ d34 (Ne.symm d13) (Ne.symm d14) ?_
    rw [mem]; simp only [hji, false_or]; tauto
  · simp only [if_neg (Ne.symm d13), if_neg (Ne.symm d23), if_true]
    refine (norm_mul3_sub _ _ _ _ _ _).trans ?_
    rw [norm_inv_sub, norm_inv_sub]
    refine three _ _ _ (Ne.symm d12) d24 d14 ?_
    rw [mem]; simp only [hji, false_or]; tauto
  · simp only [if_neg (Ne.symm d14), if_neg (Ne.symm d24), if_neg (Ne.symm d34)]
    refine (norm_mul3_sub _ _ _ _ _ _).trans ?_
    rw [norm_inv_sub, norm_inv_sub]
    refine three _ _ _ (Ne.symm d23) (Ne.symm d13) (Ne.symm d12) ?_
    rw [mem]; simp only [hji, or_false]
    constructor <;> intro h <;> rcases h with h | h | h
    exacts [Or.inr (Or.inr h), Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h),
      Or.inl h]

/-- the force felt by link `i` -/
noncomputable def force (β : ℝ) (U : TLink L N → SUc) (i : TLink L N) : Mt :=
  ((β / Rank.n : ℝ)) • ∑ p ∈ Wil.pof i, (staple U i p).1

theorem force_field (β : ℝ) (U : TLink L N → SUc) (i : TLink L N) (u : SUc) :
    (Matrix.trace (force β U i * u.1)).re
      = β * ∑ p ∈ Wil.pof i, YM.SUNLink.trField (N := Rank.n) (staple U i p).1 u := by
  unfold force
  simp only [lf_trace]
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum, Complex.smul_re,
    smul_eq_mul, Complex.re_sum, ← Finset.sum_div]
  ring

theorem force_opLe (β : ℝ) (hβ : 0 ≤ β) (U : TLink L N → SUc) (i : TLink L N) :
    OpLe (6 * β / Rank.n) (force β U i) := by
  have n0 : (0:ℝ) < Rank.n := rank_pos
  have c0 : 0 ≤ β / Rank.n := div_nonneg hβ n0.le
  have card : ((Wil.pof i).card : ℝ) ≤ 6 := by exact_mod_cast Wil.card_pof_le i
  have key : ∀ (b : ℝ) (f : Wil.PI L N → Mt), (∀ p ∈ Wil.pof i, ‖f p‖ = b) → 0 ≤ b →
      ‖(β / Rank.n : ℝ) • ∑ p ∈ Wil.pof i, f p‖ ≤ 6 * β / Rank.n * b := by
    intro b f hf b0
    rw [norm_smul, Real.norm_of_nonneg c0]
    have s : ‖∑ p ∈ Wil.pof i, f p‖ ≤ 6 * b := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_congr rfl hf, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right card b0
    exact (mul_le_mul_of_nonneg_left s c0).trans (le_of_eq (by ring))
  intro B
  unfold force
  refine ⟨?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.sum_mul]
    exact key ‖B‖ _ (fun p _ => norm_unitary_left (isSU_val _) _) (norm_nonneg _)
  · rw [Matrix.mul_smul, Matrix.mul_sum]
    exact key ‖B‖ _ (fun p _ => norm_unitary_right (isSU_val _) _) (norm_nonneg _)

theorem nu_eq (hL : 2 ≤ L) (hN : 2 ≤ N) (β : ℝ) (hβ : 0 ≤ β) (U : TLink L N → SUc)
    (i : TLink L N) (h : SUc → ℝ) :
    Dob.nu haarSU3 (Wil.wilsonH β) i U h = YM.Step.mu (force β U i) h := by
  obtain ⟨M, hM, c, hc, _⟩ := local_field hL hN β hβ U i
  have field : ∀ u : SUc, Wil.wilsonH β (Function.update U i u)
      = (Matrix.trace (force β U i * u.1)).re + c := by
    intro u
    rw [hc u, lf_sum, force_field]
    congr 2
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hlt, hmem⟩ := (Finset.mem_filter.1 hp).2
    rw [← hM p hp u, staple_linear hL hN U i p hlt hmem u]
  unfold Dob.nu YM.Step.mu
  have e : ∀ u : SUc, Real.exp (Wil.wilsonH β (Function.update U i u))
      = Real.exp c * wt (force β U i) u := fun u => by
    rw [field u, Real.exp_add, mul_comm]; rfl
  have e1 : (∫ u, h u * Real.exp (Wil.wilsonH β (Function.update U i u)) ∂haarSU3)
      = Real.exp c * ∫ u, h u * wt (force β U i) u ∂haarSU3 := by
    rw [← integral_const_mul]
    congr 1; funext u; rw [e u]; ring
  have e2 : (∫ u, Real.exp (Wil.wilsonH β (Function.update U i u)) ∂haarSU3)
      = Real.exp c * ∫ u, wt (force β U i) u ∂haarSU3 := by
    rw [← integral_const_mul]
    congr 1; funext u; rw [e u]
  rw [e1, e2, mul_div_mul_left _ _ (Real.exp_pos c).ne']

/-- Dobrushin matrix of the Wilson measure -/
noncomputable def Cn (β : ℝ) (i j : TLink L N) : ℝ :=
  (β / Rank.n) / (Rank.n / 2 - 6 * β / Rank.n) * (Wil.nn i j : ℝ)

theorem infl_N2 (hL : 2 ≤ L) (hN : 2 ≤ N) (β : ℝ) (hβ : 0 ≤ β)
    (hh : 6 * β / (Rank.n : ℝ) < Rank.n / 2) :
    InflL (Wil.wilsonH (L := L) (N := N) β) (Cn β) := by
  intro i j hji U v X hX e h D hb D0 hlip
  have n0 : (0:ℝ) < Rank.n := rank_pos
  have c0 : 0 ≤ β / Rank.n := div_nonneg hβ n0.le
  have κp : 0 < (Rank.n : ℝ) / 2 - 6 * β / Rank.n := by linarith
  set V := Function.update U j v with hV
  set K : Mt := force β V i - force β U i with hK
  have sum : force β V i = force β U i + K := by rw [hK]; abel
  have inf := link_influence (6 * β / Rank.n) (div_nonneg (by linarith) n0.le) hh
    (force β U i) K (force_opLe β hβ U i) h hb.1 D D0 (lipG_lipS hlip)
  rw [← sum, ← nu_eq hL hN β hβ, ← nu_eq hL hN β hβ] at inf
  have dist : ‖(v : Mt) - (U j : Mt)‖ ≤ ‖X‖ := by
    have : (v : Mt) - U j = (exp X - 1) * (U j : Mt) := by
      rw [e, Matrix.sub_mul, Matrix.one_mul]
    rw [this, norm_unitary_right (isSU_val _)]
    exact YM.Curv.exp_sub_one_le X hX.1
  have Kb : ‖K‖ ≤ (β / Rank.n) * ((Wil.nn i j : ℝ) * ‖X‖) := by
    have e1 : K = (β / Rank.n : ℝ) • ∑ p ∈ Wil.pof i, ((staple V i p).1 - (staple U i p).1) := by
      rw [hK]; unfold force; rw [← smul_sub, Finset.sum_sub_distrib]
    rw [e1, norm_smul, Real.norm_of_nonneg c0]
    refine mul_le_mul_of_nonneg_left ?_ c0
    refine (norm_sum_le _ _).trans ?_
    have step : ∀ p ∈ Wil.pof i, ‖(staple V i p).1 - (staple U i p).1‖
        ≤ if j ∈ Wil.plk p then ‖X‖ else 0 := by
      intro p hp
      obtain ⟨hlt, hmem⟩ := (Finset.mem_filter.1 hp).2
      refine (staple_diff hL hN U i j v p hlt hmem hji).trans ?_
      split_ifs
      · exact dist
      · exact le_rfl
    refine (Finset.sum_le_sum step).trans (le_of_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (Wil.pof i).filter (fun p => j ∈ Wil.plk p) = Wil.pset i j := by
      unfold Wil.pof Wil.pset
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun p _ => by rw [and_assoc]
    rw [this]; rfl
  refine inf.trans ?_
  unfold Cn
  have a := mul_le_mul_of_nonneg_right Kb D0
  refine (div_le_div_of_nonneg_right a κp.le).trans (le_of_eq ?_)
  ring

/-- the Dobrushin row sum, `36 β / (N² - 12 β)` -/
noncomputable def theta (β : ℝ) : ℝ := 36 * β / ((Rank.n : ℝ) ^ 2 - 12 * β)

theorem window (β : ℝ) (hβ : 0 ≤ β) (h : 48 * β < (Rank.n : ℝ) ^ 2) :
    6 * β / (Rank.n : ℝ) < Rank.n / 2 ∧ 0 ≤ theta β ∧ theta β < 1 ∧
      18 * ((β / Rank.n) / (Rank.n / 2 - 6 * β / Rank.n)) = theta β := by
  have n0 : (0:ℝ) < Rank.n := rank_pos
  have d : 0 < (Rank.n : ℝ) ^ 2 - 12 * β := by linarith
  have h1 : 6 * β / (Rank.n : ℝ) < Rank.n / 2 := by
    rw [div_lt_iff₀ n0]; nlinarith
  refine ⟨h1, div_nonneg (by linarith) d.le, ?_, ?_⟩
  · unfold theta; rw [div_lt_one d]; linarith
  · unfold theta
    have e : (Rank.n : ℝ) / 2 - 6 * β / Rank.n = ((Rank.n : ℝ) ^ 2 - 12 * β) / (2 * Rank.n) := by
      field_simp; ring
    rw [e]
    have := n0.ne'
    have := d.ne'
    field_simp
    ring

/-- decay of correlations of the 4D Wilson measure for `48 β < N²` -/
theorem wilson_D_N2 (β : ℝ) (h0 : 0 ≤ β) (h1 : 48 * β < (Rank.n : ℝ) ^ 2) (hL : 2 ≤ L)
    (hN : 2 ≤ N) {D : ℝ} (D0 : 0 ≤ D)
    (hD : ∀ (l : ℝ), 0 ≤ l → ∀ g : SUc → ℝ, LipG l g → ∀ x y : SUc, |g x - g y| ≤ l * D)
    (A B : Finset (TLink L N)) (d : TLink L N → ℕ) (R : ℕ)
    (hdA : ∀ i ∈ A, d i = 0) (hdB : ∀ i ∈ B, R ≤ d i)
    (hd : ∀ i j, j ≠ i → Wil.Share i j → d j ≤ d i + 1)
    {f g : (TLink L N → SUc) → ℝ} (hf : Dob.Bdd f) (hg : Dob.Bdd g)
    {δ : TLink L N → ℝ} (hδ0 : ∀ j, 0 ≤ δ j) (hosc : LOsc f δ)
    (hδA : ∀ j, j ∉ A → δ j = 0)
    (hgB : ∀ U V, (∀ k ∈ B, U k = V k) → g U = g V) {M : ℝ} (hM : 0 ≤ M)
    (hgM : ∀ U V, |g U - g V| ≤ M) :
    |Wil.muW β (fun U => f U * g U) - Wil.muW β f * Wil.muW β g|
      ≤ 2 * M * D * ((∑ j, δ j) / (1 - 2 * theta β / (1 + theta β)))
          * ((1 + theta β) / 2) ^ R := by
  obtain ⟨hh, t0, t1, te⟩ := window β h0 h1
  have n0 : (0:ℝ) < Rank.n := rank_pos
  have κp : 0 < (Rank.n : ℝ) / 2 - 6 * β / Rank.n := by linarith
  have c0 : 0 ≤ (β / Rank.n) / (Rank.n / 2 - 6 * β / Rank.n) :=
    div_nonneg (div_nonneg h0 n0.le) κp.le
  have hC : ∀ i j : TLink L N, 0 ≤ Cn β i j := fun i j => mul_nonneg c0 (Nat.cast_nonneg _)
  have hsum : ∀ i : TLink L N, ∑ j ∈ Finset.univ.erase i, Cn β i j ≤ theta β := by
    intro i
    unfold Cn
    rw [← Finset.mul_sum, ← te]
    have hS : (∑ j ∈ Finset.univ.erase i, (Wil.nn i j : ℝ)) ≤ 18 := by
      exact_mod_cast Wil.sum_nn_le i
    exact (mul_le_mul_of_nonneg_left hS c0).trans (le_of_eq (mul_comm _ _))
  exact dobrushin_L D0 hD (Wil.wilsonH_bdd h0) hC (infl_N2 hL hN β h0 hh) A B d R hdA hdB
    (fun i j hji hCne => hd i j hji (Wil.share_of_nn (fun hn => hCne (by simp [Cn, hn]))))
    t0 t1 hsum hf hg hδ0 hosc hδA hgB hM hgM

end Wilson
end N2
end YMN

#print axioms YMN.N2.wilson_D_N2
