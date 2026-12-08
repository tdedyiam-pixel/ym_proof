import Mathlib
import YmProof.N2.YM_LipDob

/-!
# Mass gap for `SU(N)` lattice gauge theory in the window `48 β < N²`
-/

open MeasureTheory InnerProductSpace Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

set_option maxHeartbeats 1000000

namespace YMN
variable [Rank]
namespace N2
open YM.Step Dob

noncomputable def Dn : ℝ := Classical.choose lipG_diam

theorem Dn_spec : 0 ≤ Dn ∧
    ∀ (l : ℝ), 0 ≤ l → ∀ g : SUc → ℝ, LipG l g → ∀ x y : SUc, |g x - g y| ≤ l * Dn :=
  Classical.choose_spec lipG_diam

/-- the contraction ratio per time step -/
noncomputable def qn (β : ℝ) : ℝ := (1 + theta β) / 2

theorem qn_mem {β : ℝ} (hβ : 0 ≤ β) (hβ1 : 48 * β < (Rank.n : ℝ) ^ 2) : 0 < qn β ∧ qn β < 1 := by
  obtain ⟨_, t0, t1, _⟩ := window β hβ hβ1
  unfold qn
  constructor <;> linarith

def SliceLip {L : ℕ} [NeZero L] (C : ℝ) (F : SliceConfig L → ℝ) : Prop :=
  ∀ u v : SliceConfig L, |F v - F u| ≤ C * ∑ l, ‖(v l : Mt) - (u l : Mt)‖

noncomputable def Kdec (L : ℕ) [NeZero L] (β a C : ℝ) : ℝ :=
  2 * (2 * a) * Dn
    * (((Fintype.card (SliceIdx L) : ℝ) * C) / (1 - 2 * theta β / (1 + theta β)))

theorem Kdec_den {β : ℝ} (hβ : 0 ≤ β) (hβ1 : 48 * β < (Rank.n : ℝ) ^ 2) :
    0 < 1 - 2 * theta β / (1 + theta β) := by
  obtain ⟨_, t0, t1, _⟩ := window β hβ hβ1
  have : 2 * theta β / (1 + theta β) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  linarith

theorem Kdec_nonneg {L : ℕ} [NeZero L] {β a C : ℝ} (hβ : 0 ≤ β)
    (hβ1 : 48 * β < (Rank.n : ℝ) ^ 2) (ha : 0 ≤ a) (hC : 0 ≤ C) : 0 ≤ Kdec L β a C := by
  have := Dn_spec.1
  have := Kdec_den hβ hβ1
  unfold Kdec
  positivity

theorem wilson_decay_N2 {L N : ℕ} [NeZero L] [NeZero N] (β : ℝ) (h0 : 0 ≤ β)
    (h1 : 48 * β < (Rank.n : ℝ) ^ 2) (hL : 2 ≤ L) (hN : 2 ≤ N)
    {F : SliceConfig L → ℝ} (hF : Measurable F) {a : ℝ} (ha0 : 0 ≤ a)
    (hFa : ∀ u, |F u| ≤ a) {C : ℝ} (hC0 : 0 ≤ C) (hFL : SliceLip C F) (t0 t1 : Fin N) :
    |Wil.muW β (fun U : TLink L N → SUc => F (uSlice U t0) * F (uSlice U t1))
        - Wil.muW β (fun U : TLink L N → SUc => F (uSlice U t0))
          * Wil.muW β (fun U : TLink L N → SUc => F (uSlice U t1))|
      ≤ Kdec L β a C * qn β ^ (min (t1 - t0).val (t0 - t1).val) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset (TLink L N), A = Finset.univ.image
      (fun e : SliceIdx L => (((t0, e.1), e.2.succ) : TLink L N)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset (TLink L N), B = Finset.univ.image
      (fun e : SliceIdx L => (((t1, e.1), e.2.succ) : TLink L N)) := ⟨_, rfl⟩
  have hfm : Dob.Bdd (fun U : TLink L N → SUc => F (uSlice U t0)) :=
    ⟨Measurable.comp (g := F) (f := fun U : TLink L N → SUc => uSlice U t0)
      hF (Wil.measurable_uSlice t0), a, fun U => hFa _⟩
  have hgm : Dob.Bdd (fun U : TLink L N → SUc => F (uSlice U t1)) :=
    ⟨Measurable.comp (g := F) (f := fun U : TLink L N → SUc => uSlice U t1)
      hF (Wil.measurable_uSlice t1), a, fun U => hFa _⟩
  have hdA : ∀ i ∈ A, (fun l : TLink L N => Wil.cdist t0 l.1.1) i = 0 := by
    intro i hi
    rw [hA] at hi
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hi
    exact Wil.cdist_self t0
  have hdB : ∀ i ∈ B, min (t1 - t0).val (t0 - t1).val
      ≤ (fun l : TLink L N => Wil.cdist t0 l.1.1) i := by
    intro i hi
    rw [hB] at hi
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hi
    exact le_refl _
  have hd : ∀ i j : TLink L N, j ≠ i → Wil.Share i j →
      (fun l : TLink L N => Wil.cdist t0 l.1.1) j
        ≤ (fun l : TLink L N => Wil.cdist t0 l.1.1) i + 1 := by
    intro i j _ hs
    obtain ⟨p, _, hi, hj⟩ := hs
    show Wil.cdist t0 j.1.1 ≤ Wil.cdist t0 i.1.1 + 1
    rcases Wil.time_mem hi with h1' | h1' <;> rcases Wil.time_mem hj with h2' | h2'
    · rw [h1', h2']; omega
    · rw [h1', h2']; exact (Wil.cdist_succ t0 p.1.1).1.trans (le_refl _)
    · rw [h1', h2']; exact (Wil.cdist_succ t0 p.1.1).2
    · rw [h1', h2']; omega
  obtain ⟨δ, hδ⟩ : ∃ δ : TLink L N → ℝ, δ = fun j => if j ∈ A then C else 0 := ⟨_, rfl⟩
  have hδ0 : ∀ j, 0 ≤ δ j := fun j => by
    rw [hδ]; dsimp only; split_ifs
    · exact hC0
    · exact le_rfl
  have hδA : ∀ j, j ∉ A → δ j = 0 := fun j hj => by
    rw [hδ]; dsimp only; rw [if_neg hj]
  have hosc : LOsc (fun U : TLink L N → SUc => F (uSlice U t0)) δ := by
    intro j U
    by_cases hj : j ∈ A
    · have : δ j = C := by rw [hδ]; dsimp only; rw [if_pos hj]
      rw [this]
      refine lipG_of_dist hC0 fun u v => ?_
      refine (hFL _ _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      rw [hA] at hj
      obtain ⟨e0, _, he0⟩ := Finset.mem_image.1 hj
      have : ∀ l : SliceIdx L,
          ‖(uSlice (Function.update U j v) t0 l : Mt) - (uSlice (Function.update U j u) t0 l : Mt)‖
            = if l = e0 then ‖(v : Mt) - (u : Mt)‖ else 0 := by
        intro l
        unfold uSlice
        by_cases hl : l = e0
        · subst hl; rw [if_pos rfl, he0, Function.update_self, Function.update_self]
        · have ne : (((t0, l.1), l.2.succ) : TLink L N) ≠ j := by
            rw [← he0]
            intro h
            apply hl
            have a1 := congrArg (fun z : TLink L N => z.1.2) h
            have a2 := congrArg (fun z : TLink L N => z.2) h
            exact Prod.ext a1 (Fin.succ_injective _ a2)
          rw [if_neg hl, Function.update_of_ne ne, Function.update_of_ne ne, sub_self, norm_zero]
      rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_ite_eq' Finset.univ e0,
        if_pos (Finset.mem_univ _)]
    · rw [hδA j hj]
      intro u v X _ _
      have e : ∀ w : SUc, uSlice (Function.update U j w) t0 = uSlice U t0 := by
        intro w
        funext e
        have hne : (((t0, e.1), e.2.succ) : TLink L N) ≠ j := fun h => hj (by
          rw [hA]; exact Finset.mem_image.2 ⟨e, Finset.mem_univ _, h⟩)
        exact Function.update_of_ne hne _ _
      simp only [e, sub_self, abs_zero, zero_mul, le_refl]
  have hgB : ∀ U V : TLink L N → SUc, (∀ k ∈ B, U k = V k) →
      F (uSlice U t1) = F (uSlice V t1) := by
    intro U V hUV
    have e : uSlice U t1 = uSlice V t1 := by
      funext e
      exact hUV _ (by rw [hB]; exact Finset.mem_image.2 ⟨e, Finset.mem_univ _, rfl⟩)
    rw [e]
  have hM : (0 : ℝ) ≤ 2 * a := by linarith
  have hgM : ∀ U V : TLink L N → SUc, |F (uSlice U t1) - F (uSlice V t1)| ≤ 2 * a := fun U V =>
    calc |F (uSlice U t1) - F (uSlice V t1)| ≤ |F (uSlice U t1)| + |F (uSlice V t1)| :=
          abs_sub _ _
      _ ≤ 2 * a := by linarith [hFa (uSlice U t1), hFa (uSlice V t1)]
  have key := wilson_D_N2 β h0 h1 hL hN Dn_spec.1 Dn_spec.2 A B
    (fun l : TLink L N => Wil.cdist t0 l.1.1)
    (min (t1 - t0).val (t0 - t1).val) hdA hdB hd hfm hgm hδ0 hosc hδA hgB hM hgM
  have hsum : ∑ j, δ j ≤ (Fintype.card (SliceIdx L) : ℝ) * C := by
    have e : ∑ j, δ j = ∑ j ∈ A, C := by
      rw [hδ]
      simp only [Finset.sum_ite_mem, Finset.univ_inter]
    rw [e, Finset.sum_const, nsmul_eq_mul]
    have hc : (A.card : ℝ) ≤ (Fintype.card (SliceIdx L) : ℝ) := by
      have : A.card ≤ Fintype.card (SliceIdx L) := by
        rw [hA]
        exact Finset.card_image_le.trans (by rw [Finset.card_univ])
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hc hC0
  refine key.trans ?_
  have den := Kdec_den h0 h1
  have D0 := Dn_spec.1
  unfold Kdec qn
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hsum den.le) (by positivity)) ?_
  exact pow_nonneg (qn_mem h0 h1).1.le _

/-! ## the moment argument -/

section Mom
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open YMN.Moment

/-- **C5** -/
theorem moment_gap_q (q : ℝ) (q0 : 0 < q) (A : H →L[ℝ] H) (hsa : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) (g : H) {K : ℝ}
    (hK : ∀ t : ℕ, 1 ≤ t → ⟪g, (A ^ t) g⟫_ℝ ≤ K * q ^ t) :
    ⟪g, A g⟫_ℝ ≤ q * ‖g‖ ^ 2 := by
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
  have hbound : ∀ n : ℕ, (r * q⁻¹) ^ (2 ^ n) ≤ K / ‖g‖ ^ 2 := by
    intro n
    have hK' := hK (2 ^ n) (Nat.one_le_two_pow)
    have h0 : ⟪g, (A ^ (2 ^ n)) g⟫_ℝ / ‖g‖ ^ 2 ≤ K * q ^ (2 ^ n) / ‖g‖ ^ 2 := by
      first
        | exact div_le_div_of_nonneg_right hK' hb0.le
        | exact (div_le_div_iff_of_pos_right hb0).2 hK'
        | (gcongr)
    have h1 := (hind n).trans h0
    have h2 : (r * q⁻¹) ^ (2 ^ n) = r ^ (2 ^ n) * q⁻¹ ^ (2 ^ n) := mul_pow _ _ _
    rw [h2]
    calc r ^ (2 ^ n) * q⁻¹ ^ (2 ^ n)
        ≤ (K * q ^ (2 ^ n) / ‖g‖ ^ 2) * q⁻¹ ^ (2 ^ n) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = K / ‖g‖ ^ 2 := by
          have : q ^ (2 ^ n) * q⁻¹ ^ (2 ^ n) = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ q0.ne', one_pow]
          calc K * q ^ (2 ^ n) / ‖g‖ ^ 2 * q⁻¹ ^ (2 ^ n)
              = K / ‖g‖ ^ 2 * (q ^ (2 ^ n) * q⁻¹ ^ (2 ^ n)) := by ring
            _ = K / ‖g‖ ^ 2 := by rw [this, mul_one]
  have hρ : r * q⁻¹ ≤ 1 := by
    by_contra hcon
    have hρ1 : 1 < r * q⁻¹ := lt_of_not_ge hcon
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K / ‖g‖ ^ 2) hρ1
    have hn2 : n ≤ 2 ^ n := by
      first
        | exact (Nat.lt_two_pow_self).le
        | exact (Nat.lt_two_pow n).le
        | exact (Nat.lt_pow_self (by norm_num)).le
    have := pow_le_pow_right₀ hρ1.le hn2
    have := hbound n
    linarith
  have hr1 : r ≤ q := by
    have := mul_le_mul_of_nonneg_right hρ q0.le
    rwa [one_mul, inv_mul_cancel_right₀ q0.ne'] at this
  rw [hr, div_le_iff₀ hb0] at hr1
  linarith

end Mom

/-! ## the transfer operator -/

section Transfer
open YMN.UG
variable {L : ℕ} [NeZero L] {β : ℝ} {ψ : SliceConfig L → ℝ} {cmin cmax lam1 : ℝ}

theorem nlim_bound_N2 (hD : PD L β ψ cmin cmax lam1) (hβ : 0 ≤ β) (hβ1 : 48 * β < (Rank.n : ℝ) ^ 2) (hL : 2 ≤ L)
    {F : SliceConfig L → ℝ} (hF : Measurable F) {a : ℝ} (ha0 : 0 ≤ a)
    (hFa : ∀ u, |F u| ≤ a) {C : ℝ} (hC0 : 0 ≤ C) (hFL : SliceLip C F) (s : ℕ) :
    (∫ x, ∫ y, F x * Kk β s x y * F y * (ψ y * ψ x) ∂(μSlice L) ∂(μSlice L))
        / ‖Tphys L β‖ ^ (s + 1)
      - (∫ x, F x * (ψ x * ψ x) ∂(μSlice L)) * (∫ x, F x * (ψ x * ψ x) ∂(μSlice L))
      ≤ Kdec L β a C * qn β ^ (s + 1) := by
  have hlam := hD.lam_pos
  have hlam0 : ‖Tphys L β‖ ≠ 0 := hlam.ne'
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ x, F x * (ψ x * ψ x) ∂(μSlice L) := ⟨_, rfl⟩
  obtain ⟨Nl, hNl⟩ : ∃ Nl : ℝ,
      Nl = ∫ x, ∫ y, F x * Kk β s x y * F y * (ψ y * ψ x) ∂(μSlice L) ∂(μSlice L) := ⟨_, rfl⟩
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ,
      Kb = Kdec L β a C * qn β ^ (s + 1) :=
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
  have hK0 : 0 ≤ Kdec L β a C := Kdec_nonneg hβ hβ1 ha0 hC0
  obtain ⟨q0, q1⟩ := qn_mem hβ hβ1
  have key : ∀ j : ℕ, s ≤ j →
      |Nm j / Dj j - (nj j / Dj j) * (nj j / Dj j)| ≤ Kb := by
    intro j hj
    have htN : s + 1 < s + 1 + (j + 1) + 1 := by omega
    have h2 := Corr.muW_two (N := s + 1 + (j + 1) + 1) β hF hF hFa hFa s (j + 1) rfl htN
    have h1F := Corr.muW_one_F (N := s + 1 + (j + 1) + 1) β hF hFa (j + (s + 1) + 1) (by omega)
    have h1G := Corr.muW_one_G (N := s + 1 + (j + 1) + 1) β hF hFa (s + 1)
      (j + (s + 1) + 1) (by omega) htN
    have hdec := wilson_decay_N2 (N := s + 1 + (j + 1) + 1) β hβ hβ1 hL (by omega) hF ha0 hFa hC0 hFL
      (0 : Fin (s + 1 + (j + 1) + 1)) ⟨s + 1, htN⟩
    have eD : (∫ x, Kk β (s + 1 + (j + 1)) x x ∂(μSlice L))
        = ∫ x, Kk β (j + (s + 1) + 1) x x ∂(μSlice L) := by
      rw [show s + 1 + (j + 1) = j + (s + 1) + 1 by omega]
    rw [h2, eD, h1F, h1G] at hdec
    rw [hNm j, hDj j, hnj j]
    refine hdec.trans ?_
    rw [hKb]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one q0.le q1.le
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

theorem corr_op_N2 (hD : PD L β ψ cmin cmax lam1) (hβ : 0 ≤ β) (hβ1 : 48 * β < (Rank.n : ℝ) ^ 2) (hL : 2 ≤ L)
    {psiL : Lp ℝ 2 (μSlice L)} (hpsi : (psiL : SliceConfig L → ℝ) =ᵐ[μSlice L] ψ)
    {F : SliceConfig L → ℝ} (hF : Measurable F) {a : ℝ} (ha0 : 0 ≤ a)
    (hFa : ∀ u, |F u| ≤ a) {C : ℝ} (hC0 : 0 ≤ C) (hFL : SliceLip C F) {fL : Lp ℝ 2 (μSlice L)}
    (hfL : (fL : SliceConfig L → ℝ) =ᵐ[μSlice L] fun x => F x * ψ x) (s : ℕ) :
    ⟪fL - ⟪psiL, fL⟫_ℝ • psiL, ((Tphys L β) ^ (s + 1)) (fL - ⟪psiL, fL⟫_ℝ • psiL)⟫_ℝ
      ≤ ‖Tphys L β‖ ^ (s + 1) * (Kdec L β a C * qn β ^ (s + 1)) := by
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
  have hnl := nlim_bound_N2 hD hβ hβ1 hL hF ha0 hFa hC0 hFL s
  rw [nlim_eq_inner hD hfL s, ← hc'] at hnl
  have h2 : ⟪fL, ((Tphys L β) ^ (s + 1)) fL⟫_ℝ / ‖Tphys L β‖ ^ (s + 1)
      ≤ Kdec L β a C * qn β ^ (s + 1) + c * c := by
    linarith [hnl]
  have h3 := (div_le_iff₀ (pow_pos hlam (s + 1))).1 h2
  nlinarith [h3, hin]

theorem gap_lip (hD : PD L β ψ cmin cmax lam1) (hβ : 0 ≤ β) (hβ1 : 48 * β < (Rank.n : ℝ) ^ 2)
    (hL : 2 ≤ L)
    {psiL : Lp ℝ 2 (μSlice L)} (hpsi : (psiL : SliceConfig L → ℝ) =ᵐ[μSlice L] ψ)
    {F : SliceConfig L → ℝ} (hF : Measurable F) {a : ℝ} (ha0 : 0 ≤ a)
    (hFa : ∀ u, |F u| ≤ a) {C : ℝ} (hC0 : 0 ≤ C) (hFL : SliceLip C F) {fL : Lp ℝ 2 (μSlice L)}
    (hfL : (fL : SliceConfig L → ℝ) =ᵐ[μSlice L] fun x => F x * ψ x) :
    ⟪Tphys L β (fL - ⟪psiL, fL⟫_ℝ • psiL), fL - ⟪psiL, fL⟫_ℝ • psiL⟫_ℝ
      ≤ qn β * ‖Tphys L β‖ * ‖fL - ⟪psiL, fL⟫_ℝ • psiL‖ ^ 2 := by
  have hlam := hD.lam_pos
  have hP := Tphys_posSymm (L := L) β hβ
  have hcorr := fun s : ℕ => corr_op_N2 hD hβ hβ1 hL hpsi hF ha0 hFa hC0 hFL hfL s
  obtain ⟨e, he⟩ : ∃ e : Lp ℝ 2 (μSlice L), e = fL - ⟪psiL, fL⟫_ℝ • psiL := ⟨_, rfl⟩
  simp only [← he] at hcorr ⊢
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
      ≤ Kdec L β a C * qn β ^ t := by
    intro t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [smul_pow_apply, real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hcorr s) (pow_nonneg (inv_nonneg.2 hlam.le) (s + 1))
    refine h1.trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam.ne', one_pow, one_mul]
  have hmg := moment_gap_q (qn β) (qn_mem hβ hβ1).1 ((‖Tphys L β‖⁻¹ : ℝ) • Tphys L β) hsa hpos e hK
  rw [ContinuousLinearMap.smul_apply, real_inner_smul_right, real_inner_comm] at hmg
  have h2 := mul_le_mul_of_nonneg_left hmg hlam.le
  rw [mul_inv_cancel_left₀ hlam.ne'] at h2
  calc ⟪Tphys L β e, e⟫_ℝ ≤ ‖Tphys L β‖ * (qn β * ‖e‖ ^ 2) := h2
    _ = qn β * ‖Tphys L β‖ * ‖e‖ ^ 2 := by ring

/-! ### Lipschitz functions are dense -/

theorem sliceLip_continuous {C : ℝ} {F : SliceConfig L → ℝ} (h : SliceLip C F) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro u
  have c : Continuous (fun v : SliceConfig L => C * ∑ l, ‖(v l : Mt) - (u l : Mt)‖) := by
    refine continuous_const.mul (continuous_finsetSum _ fun l _ => ?_)
    exact ((continuous_subtype_val.comp (continuous_apply l)).sub continuous_const).norm
  have z : Tendsto (fun v : SliceConfig L => C * ∑ l, ‖(v l : Mt) - (u l : Mt)‖) (𝓝 u) (𝓝 0) := by
    have := c.tendsto u
    simpa using this
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun v => h u v) z)

noncomputable def lipAlg (L : ℕ) [NeZero L] : Subalgebra ℝ C(SliceConfig L, ℝ) where
  carrier := {F | ∃ C, 0 ≤ C ∧ SliceLip C F}
  mul_mem' := by
    rintro F G ⟨C1, c1, h1⟩ ⟨C2, c2, h2⟩
    refine ⟨‖F‖ * C2 + ‖G‖ * C1, by positivity, fun u v => ?_⟩
    have e : (F * G) v - (F * G) u = F v * (G v - G u) + G u * (F v - F u) := by
      simp only [ContinuousMap.mul_apply]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a := mul_le_mul (F.norm_coe_le_norm v) (h2 u v) (abs_nonneg _) (norm_nonneg F)
    have b := mul_le_mul (G.norm_coe_le_norm u) (h1 u v) (abs_nonneg _) (norm_nonneg G)
    rw [Real.norm_eq_abs] at a b
    exact (add_le_add a b).trans (le_of_eq (by ring))
  add_mem' := by
    rintro F G ⟨C1, c1, h1⟩ ⟨C2, c2, h2⟩
    refine ⟨C1 + C2, add_nonneg c1 c2, fun u v => ?_⟩
    have e : (F + G) v - (F + G) u = (F v - F u) + (G v - G u) := by
      simp only [ContinuousMap.add_apply]; ring
    rw [e, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h1 u v) (h2 u v))
  algebraMap_mem' := by
    intro r
    refine ⟨0, le_rfl, fun u v => ?_⟩
    simp

theorem lipAlg_separates : (lipAlg L).SeparatesPoints := by
  intro u v huv
  obtain ⟨l, hl⟩ := Function.ne_iff.1 huv
  have hm : (u l : Mt) ≠ (v l : Mt) := fun h => hl (Subtype.ext h)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hm
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
  have entry : ∀ (A : Mt), ‖A i j‖ ≤ ‖A‖ := by
    intro A
    have h1 : ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
      rw [YM.Curv.norm_sq_eq_fsq]
      simp only [YM.Curv.fsq]
      rw [← Complex.normSq_eq_norm_sq]
      refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, Complex.normSq (A a b))
        (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun b => Complex.normSq (A i b))
        (fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  have make : ∀ (φ : ℂ →L[ℝ] ℝ), (∀ z, |φ z| ≤ ‖z‖) → φ ((u l : Mt) i j) ≠ φ ((v l : Mt) i j) →
      ∃ f ∈ (fun f : C(SliceConfig L, ℝ) => (f : SliceConfig L → ℝ)) '' (lipAlg L : Set _),
        f u ≠ f v := by
    intro φ hφ hne
    have c : Continuous (fun w : SliceConfig L => φ ((w l : Mt) i j)) :=
      φ.continuous.comp
        ((continuous_subtype_val.comp (continuous_apply l)).matrix_elem i j)
    refine ⟨_, ⟨⟨_, c⟩, ?_, rfl⟩, hne⟩
    refine ⟨1, zero_le_one, fun x y => ?_⟩
    show |φ ((y l : Mt) i j) - φ ((x l : Mt) i j)| ≤ _
    rw [← map_sub, one_mul]
    refine (hφ _).trans ?_
    have := entry ((y l : Mt) - (x l : Mt))
    exact this.trans (Finset.single_le_sum
      (f := fun k => ‖(y k : Mt) - (x k : Mt)‖) (fun k _ => norm_nonneg _) (Finset.mem_univ l))
  by_cases hr : ((u l : Mt) i j).re = ((v l : Mt) i j).re
  · refine make Complex.imCLM (fun z => Complex.abs_im_le_norm z) ?_
    exact fun h => hj (Complex.ext hr h)
  · exact make Complex.reCLM (fun z => Complex.abs_re_le_norm z) hr

theorem lip_dense (g : Lp ℝ 2 (μSlice L)) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : C(SliceConfig L, ℝ), F ∈ lipAlg L ∧
      ‖ContinuousMap.toLp 2 (μSlice L) ℝ F - g‖ < ε := by
  have top := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints (lipAlg L)
    lipAlg_separates
  have d1 : DenseRange (ContinuousMap.toLp (E := ℝ) 2 (μSlice L) ℝ) :=
    ContinuousMap.toLp_denseRange ℝ (μSlice L) ℝ (by norm_num)
  have d2 : Dense (lipAlg L : Set C(SliceConfig L, ℝ)) := by
    intro f
    have : f ∈ (lipAlg L).topologicalClosure := by rw [top]; trivial
    exact this
  have d3 := d1.dense_image (ContinuousMap.toLp (E := ℝ) 2 (μSlice L) ℝ).continuous d2
  obtain ⟨y, ⟨F, hF, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 (d3 g) ε hε
  exact ⟨F, hF, by rwa [dist_comm, dist_eq_norm] at hy⟩

theorem gap_all_N2 (hD : PD L β ψ cmin cmax lam1) (hβ : 0 ≤ β)
    (hβ1 : 48 * β < (Rank.n : ℝ) ^ 2) (hL : 2 ≤ L)
    {psiL : Lp ℝ 2 (μSlice L)} (hpsi : (psiL : SliceConfig L → ℝ) =ᵐ[μSlice L] ψ)
    (f : Lp ℝ 2 (μSlice L)) (hf : ⟪psiL, f⟫_ℝ = 0) :
    ⟪Tphys L β f, f⟫_ℝ ≤ qn β * ‖Tphys L β‖ * ‖f‖ ^ 2 := by
  have hcmin := hD.cmin_pos
  have hcm := cmax_nonneg hD
  have hψpos : ∀ x, 0 < ψ x := fun x => lt_of_lt_of_le hcmin (hD.bnd x).1
  have g0m : MemLp (fun x => f x / ψ x) 2 (μSlice L) := by
    refine MemLp.of_le_mul (c := cmin⁻¹) (Lp.memLp f)
      ((Lp.aestronglyMeasurable f).aemeasurable.div hD.cont.measurable.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_div, Real.norm_of_nonneg (hψpos x).le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hcmin (hD.bnd x).1
  obtain ⟨g0, hg0⟩ : ∃ g0 : Lp ℝ 2 (μSlice L),
      (g0 : SliceConfig L → ℝ) =ᵐ[μSlice L] fun x => f x / ψ x := ⟨g0m.toLp _, g0m.coeFn_toLp⟩
  have approx : ∀ n : ℕ, ∃ F : C(SliceConfig L, ℝ), F ∈ lipAlg L ∧
      ‖ContinuousMap.toLp 2 (μSlice L) ℝ F - g0‖ < 1 / ((n : ℝ) + 1) := fun n =>
    lip_dense g0 _ (by positivity)
  choose F hFm hFd using approx
  have lp : ∀ n, ∃ w : Lp ℝ 2 (μSlice L),
      (w : SliceConfig L → ℝ) =ᵐ[μSlice L] fun x => F n x * ψ x := by
    intro n
    refine exists_lp (L := L) ((F n).continuous.measurable.mul hD.cont.measurable)
      (C := ‖F n‖ * cmax) (fun x => ?_)
    rw [abs_mul]
    have a := (F n).norm_coe_le_norm x
    rw [Real.norm_eq_abs] at a
    exact mul_le_mul a (psi_abs hD x) (abs_nonneg _) (norm_nonneg _)
  choose u hu using lp
  have close : ∀ n, ‖u n - f‖ ≤ cmax * (1 / ((n : ℝ) + 1)) := by
    intro n
    have b : ‖u n - f‖ ≤ cmax * ‖ContinuousMap.toLp 2 (μSlice L) ℝ (F n) - g0‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [Lp.coeFn_sub (u n) f, hu n,
        Lp.coeFn_sub (ContinuousMap.toLp 2 (μSlice L) ℝ (F n)) g0,
        ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (μSlice L) (𝕜 := ℝ) (F n), hg0]
        with x h1 h2 h3 h4 h5
      rw [h1, h3, Pi.sub_apply, Pi.sub_apply, h2, h4, h5]
      have e : F n x * ψ x - f x = ψ x * (F n x - f x / ψ x) := by
        have := (hψpos x).ne'
        field_simp
      rw [e, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      exact psi_abs hD x
    exact b.trans (mul_le_mul_of_nonneg_left (hFd n).le hcm)
  have hu_t : Tendsto u atTop (𝓝 f) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) close ?_)
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul cmax
    rwa [mul_zero] at this
  obtain ⟨v, hv⟩ : ∃ v : ℕ → Lp ℝ 2 (μSlice L),
      ∀ n, v n = u n - ⟪psiL, u n⟫_ℝ • psiL := ⟨_, fun _ => rfl⟩
  have hQn : ∀ n, ⟪Tphys L β (v n), v n⟫_ℝ - qn β * ‖Tphys L β‖ * ‖v n‖ ^ 2 ≤ 0 := by
    intro n
    obtain ⟨C, C0, hC⟩ := hFm n
    have hFa : ∀ x, |F n x| ≤ ‖F n‖ := fun x => by
      rw [← Real.norm_eq_abs]; exact (F n).norm_coe_le_norm x
    have := gap_lip hD hβ hβ1 hL hpsi (F n).continuous.measurable (norm_nonneg _) hFa C0 hC (hu n)
    rw [← hv n] at this
    linarith
  have h1 : Tendsto (fun n => ⟪psiL, u n⟫_ℝ) atTop (𝓝 0) := by
    have := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := psiL)) hu_t
    rwa [hf] at this
  have h2 := h1.smul_const psiL
  have h3 := hu_t.sub h2
  simp only [zero_smul, sub_zero] at h3
  have hvt : Tendsto v atTop (𝓝 f) := Tendsto.congr (fun n => (hv n).symm) h3
  have hQc : Continuous fun e : Lp ℝ 2 (μSlice L) =>
      ⟪Tphys L β e, e⟫_ℝ - qn β * ‖Tphys L β‖ * ‖e‖ ^ 2 :=
    ((Tphys L β).continuous.inner continuous_id).sub
      (continuous_const.mul (continuous_norm.pow 2))
  have hlim := le_of_tendsto' ((hQc.tendsto f).comp hvt) hQn
  try simp only [Function.comp_apply] at hlim
  linarith

end Transfer

theorem gap_N2 (L : ℕ) [NeZero L] (β : ℝ) (h0 : 0 ≤ β) (h1 : 48 * β < (Rank.n : ℝ) ^ 2)
    (hL : 2 ≤ L) : HasGap (Tphys L β) (-Real.log (qn β)) := by
  obtain ⟨q0, q1⟩ := qn_mem h0 h1
  obtain ⟨ψ, cmin, cmax, lam1, hD⟩ := YMN.UG.PD_exists (L := L) h0
  obtain ⟨psiL, hpsi⟩ := YMN.UG.exists_lp (L := L) hD.cont.measurable (YMN.UG.psi_abs hD)
  refine ⟨neg_pos.2 (Real.log_neg q0 q1), ?_, psiL, fun f hf => ?_⟩
  · intro h
    have := hD.lam_pos
    rw [h, norm_zero] at this
    exact lt_irrefl _ this
  · rw [neg_neg, Real.exp_log q0]
    exact gap_all_N2 hD h0 h1 hL hpsi f hf

end N2
end YMN

/-- **Mass gap for every `SU(Nc)`, `Nc ≥ 3`, whenever `48 β < Nc²`.**
The gap does not depend on the lattice size `L`. -/
theorem mass_gap_SUN_N2 (Nc : ℕ) (hNc : 3 ≤ Nc) (L : ℕ) [NeZero L] (hL : 2 ≤ L) (β : ℝ)
    (h0 : 0 ≤ β) (h1 : 48 * β < (Nc : ℝ) ^ 2) :
    letI : YMN.Rank := ⟨Nc, hNc⟩
    YMN.HasGap (YMN.Tphys L β)
      (-Real.log ((1 + 36 * β / ((Nc : ℝ) ^ 2 - 12 * β)) / 2)) := by
  letI : YMN.Rank := ⟨Nc, hNc⟩
  exact YMN.N2.gap_N2 L β h0 h1 hL

#print axioms mass_gap_SUN_N2
