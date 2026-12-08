import Mathlib
import YmProof.N2.YM_Area

/-!
# Area law for **all** rectangles on the `L⁴` torus, `SU(N)`, `24 β < N²`

`YM_Area` covers rectangles of spatial width `R ≥ R0`.  Swapping the time axis with the spatial
axis `μ` exchanges `R` and `T`; the remaining rectangles are bounded in size.
-/

open MeasureTheory Matrix

set_option maxHeartbeats 1000000

namespace YMN.Area
variable [Rank]
variable {l : ℕ}

/-! ## the swap of the time axis with the spatial axis `μ` -/

def sw (μ : Fin 3) (s : TSite (l + 1) (l + 1)) : TSite (l + 1) (l + 1) :=
  (s.2 μ, Function.update s.2 μ s.1)

def sd (μ : Fin 3) (d : Fin 4) : Fin 4 := Equiv.swap 0 μ.succ d

def coord (s : TSite (l + 1) (l + 1)) : Fin 4 → Fin (l + 1) := Fin.cons s.1 s.2

theorem coord_inj : Function.Injective (coord (l := l)) := by
  intro a b h
  refine Prod.ext (congrFun h 0) (funext fun i => congrFun h i.succ)

theorem coord_shift (s : TSite (l + 1) (l + 1)) (d : Fin 4) :
    coord (tshift s d) = Function.update (coord s) d (coord s d + 1) := by
  unfold coord
  induction d using Fin.cases with
  | zero =>
    show (Fin.cons (s.1 + 1) s.2 : Fin 4 → Fin (l + 1)) = _
    rw [Fin.cons_zero, Fin.update_cons_zero]
  | succ i =>
    show (Fin.cons s.1 (shift3 s.2 i) : Fin 4 → Fin (l + 1)) = _
    rw [Fin.cons_succ, ← Fin.cons_update]
    rfl

theorem coord_sw (μ : Fin 3) (s : TSite (l + 1) (l + 1)) :
    coord (sw μ s) = coord s ∘ Equiv.swap 0 μ.succ := by
  funext d
  unfold coord sw
  rw [Function.comp_apply]
  induction d using Fin.cases with
  | zero => rw [Equiv.swap_apply_left, Fin.cons_zero, Fin.cons_succ]
  | succ i =>
    rw [Fin.cons_succ]
    by_cases h : i = μ
    · subst h
      rw [Equiv.swap_apply_right, Fin.cons_zero]
      dsimp only
      rw [Function.update_self]
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i)
          (fun e => h (Fin.succ_injective _ e)), Fin.cons_succ]
      dsimp only
      rw [Function.update_of_ne h]

theorem sw_shift (μ : Fin 3) (s : TSite (l + 1) (l + 1)) (d : Fin 4) :
    sw μ (tshift s d) = tshift (sw μ s) (sd μ d) := by
  apply coord_inj
  rw [coord_sw, coord_shift, coord_shift, coord_sw]
  unfold sd
  have h := Function.update_comp_equiv (coord s) (Equiv.swap (0 : Fin 4) μ.succ) d
    (coord s d + 1)
  rw [Equiv.symm_swap] at h
  rw [h]
  simp only [Function.comp_apply, Equiv.swap_apply_self]

theorem sw_sw (μ : Fin 3) (s : TSite (l + 1) (l + 1)) : sw μ (sw μ s) = s := by
  unfold sw
  simp only [Function.update_self, Function.update_idem, Function.update_eq_self]

theorem sd_sd (μ : Fin 3) (d : Fin 4) : sd μ (sd μ d) = d := Equiv.swap_apply_self _ _ _

def swS (μ : Fin 3) : TSite (l + 1) (l + 1) ≃ TSite (l + 1) (l + 1) :=
  ⟨sw μ, sw μ, sw_sw μ, sw_sw μ⟩

def swL (μ : Fin 3) : TLink (l + 1) (l + 1) ≃ TLink (l + 1) (l + 1) where
  toFun k := (sw μ k.1, sd μ k.2)
  invFun k := (sw μ k.1, sd μ k.2)
  left_inv k := by simp only [sw_sw, sd_sd]
  right_inv k := by simp only [sw_sw, sd_sd]

def swU (μ : Fin 3) (U : TLink (l + 1) (l + 1) → SUc) : TLink (l + 1) (l + 1) → SUc :=
  fun k => U (swL μ k)

theorem plaq_sw (μ : Fin 3) (U : TLink (l + 1) (l + 1) → SUc) (s : TSite (l + 1) (l + 1))
    (a b : Fin 4) : tplaq (swU μ U) s a b = tplaq U (sw μ s) (sd μ a) (sd μ b) := by
  unfold tplaq swU
  show U (sw μ s, sd μ a) * U (sw μ (tshift s a), sd μ b)
      * (U (sw μ (tshift s b), sd μ a))⁻¹ * (U (sw μ s, sd μ b))⁻¹ = _
  rw [sw_shift, sw_shift]

theorem nReTr_inv (g : SUc) : nReTr g⁻¹ = nReTr g := by
  unfold nReTr
  have e : ((g⁻¹ : SUc) : Matrix (Fin Rank.n) (Fin Rank.n) ℂ)
      = (g : Matrix (Fin Rank.n) (Fin Rank.n) ℂ)ᴴ := rfl
  rw [e, trace_conjTranspose]
  simp

/-- half the sum over all ordered pairs is the sum over `a < b` -/
theorem half (g : Fin 4 → Fin 4 → ℝ) (symm : ∀ a b, g b a = g a b) (diag : ∀ a, g a a = 0) :
    (∑ a, ∑ b, if a < b then g a b else 0) = (∑ a, ∑ b, g a b) / 2 := by
  have e : ∀ a b : Fin 4, g a b
      = (if a < b then g a b else 0) + (if b < a then g b a else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le), add_zero]
    · subst h; rw [if_neg (lt_irrefl _), diag, add_zero]
    · rw [if_neg (not_lt.2 h.le), if_pos h, zero_add, symm]
  have s : (∑ a, ∑ b, g a b)
      = (∑ a, ∑ b, if a < b then g a b else 0) + ∑ a, ∑ b : Fin 4, if b < a then g b a else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => e a b
  have c : (∑ a, ∑ b : Fin 4, if b < a then g b a else 0)
      = ∑ a, ∑ b, if a < b then g a b else 0 := Finset.sum_comm
  rw [s, c]; ring

theorem wilson_sw (μ : Fin 3) (β : ℝ) (U : TLink (l + 1) (l + 1) → SUc) :
    Wil.wilsonH β (swU μ U) = Wil.wilsonH β U := by
  have hs : ∀ (V : TLink (l + 1) (l + 1) → SUc) (s : TSite (l + 1) (l + 1)),
      (∑ a : Fin 4, ∑ b : Fin 4, if a < b then 1 - nReTr (tplaq V s a b) else 0)
        = (∑ a : Fin 4, ∑ b : Fin 4, (1 - nReTr (tplaq V s a b))) / 2 := by
    intro V s
    refine half (fun a b => 1 - nReTr (tplaq V s a b)) (fun a b => ?_) (fun a => ?_)
    · have : tplaq V s b a = (tplaq V s a b)⁻¹ := by
        unfold tplaq
        simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
      show 1 - nReTr (tplaq V s b a) = 1 - nReTr (tplaq V s a b)
      rw [this, nReTr_inv]
    · have : tplaq V s a a = 1 := by
        unfold tplaq
        rw [mul_inv_cancel_right, mul_inv_cancel]
      have one : nReTr (1 : SUc) = 1 := by
        unfold nReTr
        have e : ((1 : SUc) : Matrix (Fin Rank.n) (Fin Rank.n) ℂ) = 1 := rfl
        rw [e, trace_one, Fintype.card_fin, Complex.natCast_re, div_self rank_pos.ne']
      show 1 - nReTr (tplaq V s a a) = 0
      rw [this, one, sub_self]
  unfold Wil.wilsonH action4
  refine congrArg (fun z => -(β * z)) ?_
  simp only [hs]
  simp only [plaq_sw]
  refine Fintype.sum_equiv (swS μ) _ _ fun s => ?_
  refine congrArg (· / 2) ?_
  refine Fintype.sum_equiv (Equiv.swap (0 : Fin 4) μ.succ) _ _ fun a => ?_
  exact Fintype.sum_equiv (Equiv.swap (0 : Fin 4) μ.succ) _ _ fun b => rfl

theorem integral_sw (μ : Fin 3) (F : (TLink (l + 1) (l + 1) → SUc) → ℝ) :
    ∫ U, F (swU μ U) ∂(Measure.pi fun _ : TLink (l + 1) (l + 1) => haarSU3)
      = ∫ U, F U ∂(Measure.pi fun _ : TLink (l + 1) (l + 1) => haarSU3) := by
  have h := measurePreserving_piCongrLeft (fun _ : TLink (l + 1) (l + 1) => (haarSU3 : Measure SUc))
    (swL μ).symm
  have e : ∀ U : TLink (l + 1) (l + 1) → SUc,
      (MeasurableEquiv.piCongrLeft (fun _ => SUc) (swL μ).symm) U = swU μ U := by
    intro U
    funext k
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : TLink (l + 1) (l + 1) => SUc)
      (swL μ).symm U (swL μ k)
    rwa [Equiv.symm_apply_apply] at this
  have := h.integral_comp' F
  simp only [e] at this
  exact this

theorem muW_sw (μ : Fin 3) (β : ℝ) (F : (TLink (l + 1) (l + 1) → SUc) → ℝ) :
    Wil.muW (L := l + 1) (N := l + 1) β (fun U => F (swU μ U))
      = Wil.muW (L := l + 1) (N := l + 1) β F := by
  unfold Wil.muW Dob.mu Dob.Ez Dob.Zt Dob.Pm
  have n := integral_sw μ (fun U => F U * Real.exp (Wil.wilsonH β U))
  simp only [wilson_sw] at n
  rw [n]

/-! ## the loop under the swap -/

noncomputable def vp (U : TLink (l + 1) (l + 1) → SUc) (x : Fin 3 → Fin (l + 1))
    (t : Fin (l + 1)) (T : ℕ) : SUc :=
  ((List.range T).map fun i : ℕ => U ((tm t i, x), 0)).prod

noncomputable def hp (U : TLink (l + 1) (l + 1) → SUc) (x : Fin 3 → Fin (l + 1))
    (t : Fin (l + 1)) (μ : Fin 3) (R : ℕ) : SUc :=
  ((List.range R).map fun j : ℕ => U ((t, endpt x μ j), μ.succ)).prod

theorem rect_eq (U : TLink (l + 1) (l + 1) → SUc) (x : Fin 3 → Fin (l + 1)) (t : Fin (l + 1))
    (μ : Fin 3) (R T : ℕ) :
    Confinement.rectangle (Bridge.Φ U) x t μ R T
      = vp U x t T * hp U x (tm t T) μ R * (vp U (endpt x μ R) t T)⁻¹ * (hp U x t μ R)⁻¹ := rfl

theorem endpt_eq (x : Fin 3 → Fin (l + 1)) (μ : Fin 3) (j : ℕ) :
    endpt x μ j = Function.update x μ (tm (x μ) j) := by
  funext ν
  by_cases h : ν = μ
  · subst h
    rw [Function.update_self]
    show (show ZMod (l + 1) from x ν) + (j : ZMod (l + 1)) * (Pi.single ν 1 : Fin 3 → ZMod (l+1)) ν
      = (show ZMod (l + 1) from x ν) + (j : ZMod (l + 1))
    rw [Pi.single_eq_same, mul_one]
  · rw [Function.update_of_ne h]
    show (show ZMod (l + 1) from x ν) + (j : ZMod (l + 1)) * (Pi.single μ 1 : Fin 3 → ZMod (l+1)) ν
      = (show ZMod (l + 1) from x ν)
    rw [Pi.single_eq_of_ne h, mul_zero, add_zero]

theorem sw_upd (μ : Fin 3) (x : Fin 3 → Fin (l + 1)) (t s : Fin (l + 1)) :
    sw μ (t, Function.update x μ s) = (s, Function.update x μ t) := by
  unfold sw
  simp only [Function.update_self, Function.update_idem]

theorem swU_time (μ : Fin 3) (U : TLink (l + 1) (l + 1) → SUc) (s : TSite (l + 1) (l + 1)) :
    swU μ U (s, 0) = U (sw μ s, μ.succ) := by
  show U (sw μ s, sd μ 0) = _
  unfold sd
  rw [Equiv.swap_apply_left]

theorem swU_space (μ : Fin 3) (U : TLink (l + 1) (l + 1) → SUc) (s : TSite (l + 1) (l + 1)) :
    swU μ U (s, μ.succ) = U (sw μ s, 0) := by
  show U (sw μ s, sd μ μ.succ) = _
  unfold sd
  rw [Equiv.swap_apply_right]

theorem vp_sw (μ : Fin 3) (U : TLink (l + 1) (l + 1) → SUc) (x : Fin 3 → Fin (l + 1))
    (t s : Fin (l + 1)) (T : ℕ) :
    vp (swU μ U) (Function.update x μ s) t T = hp U (Function.update x μ t) s μ T := by
  unfold vp hp
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  rw [swU_time, sw_upd, endpt_eq, Function.update_self, Function.update_idem]

theorem hp_sw (μ : Fin 3) (U : TLink (l + 1) (l + 1) → SUc) (x : Fin 3 → Fin (l + 1))
    (t : Fin (l + 1)) (R : ℕ) :
    hp (swU μ U) x t μ R = vp U (Function.update x μ t) (x μ) R := by
  unfold vp hp
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  rw [swU_space, endpt_eq, sw_upd]

theorem rect_sw (μ : Fin 3) (U : TLink (l + 1) (l + 1) → SUc) (x : Fin 3 → Fin (l + 1))
    (t : Fin (l + 1)) (R T : ℕ) :
    Confinement.rectangle (Bridge.Φ (swU μ U)) x t μ R T
      = (Confinement.rectangle (Bridge.Φ U) (Function.update x μ t) (x μ) μ T R)⁻¹ := by
  rw [rect_eq]
  refine Eq.trans ?_
    (congrArg (fun g : SUc => g⁻¹) (rect_eq U (Function.update x μ t) (x μ) μ T R)).symm
  have a : vp (swU μ U) x t T = hp U (Function.update x μ t) (x μ) μ T := by
    have h := vp_sw μ U x t (x μ) T
    rwa [Function.update_eq_self] at h
  have b : hp (swU μ U) x (tm t T) μ R
      = vp U (endpt (Function.update x μ t) μ T) (x μ) R := by
    rw [hp_sw, endpt_eq, Function.update_self, Function.update_idem]
  have c : vp (swU μ U) (endpt x μ R) t T
      = hp U (Function.update x μ t) (tm (x μ) R) μ T := by
    rw [endpt_eq, vp_sw]
  have d : hp (swU μ U) x t μ R = vp U (Function.update x μ t) (x μ) R := hp_sw μ U x t R
  rw [a, b, c, d]
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]

theorem wloop_sw (μ : Fin 3) (U : TLink (l + 1) (l + 1) → SUc) (x : Fin 3 → Fin (l + 1))
    (t : Fin (l + 1)) (R T : ℕ) :
    Bridge.wloop x t μ R T (swU μ U)
      = Bridge.wloop (Function.update x μ t) (x μ) μ T R U := by
  unfold Bridge.wloop
  rw [rect_sw]
  exact (Bridge.normTr_re _).trans ((nReTr_inv _).trans (Bridge.normTr_re _).symm)

theorem loop_swap (β : ℝ) (x : Fin 3 → Fin (l + 1)) (t : Fin (l + 1)) (μ : Fin 3) (R T : ℕ) :
    Wil.muW (L := l + 1) (N := l + 1) β (Bridge.wloop x t μ R T)
      = Wil.muW (L := l + 1) (N := l + 1) β
          (Bridge.wloop (Function.update x μ t) (x μ) μ T R) := by
  rw [← muW_sw μ β (Bridge.wloop x t μ R T)]
  exact congrArg _ (funext fun U => wloop_sw μ U x t R T)

theorem loop_le_one {β : ℝ} (x : Fin 3 → Fin (l + 1)) (t : Fin (l + 1)) (μ : Fin 3) (R T : ℕ) :
    |Wil.muW (L := l + 1) (N := l + 1) β (Bridge.wloop x t μ R T)| ≤ 1 := by
  have cH : Continuous (Wil.wilsonH (L := l + 1) (N := l + 1) β) := by
    have e : (Wil.wilsonH (L := l + 1) (N := l + 1) β)
        = fun U => -(β * ∑ p : Wil.PI (l + 1) (l + 1), Wil.ptm U p) := funext (Wil.wilsonH_eq β)
    rw [e]
    exact (continuous_const.mul (continuous_finsetSum _ fun p _ => Wil.continuous_ptm p)).neg
  have cE : Continuous fun U : TLink (l + 1) (l + 1) → SUc => Real.exp (Wil.wilsonH β U) :=
    Real.continuous_exp.comp cH
  have Z0 : 0 < ∫ U, Real.exp (Wil.wilsonH β U)
      ∂(Measure.pi fun _ : TLink (l + 1) (l + 1) => haarSU3) :=
    integral_exp_pos (integ cE)
  have e : Wil.muW (L := l + 1) (N := l + 1) β (Bridge.wloop x t μ R T)
      = (∫ U, Bridge.wloop x t μ R T U * Real.exp (Wil.wilsonH β U)
            ∂(Measure.pi fun _ : TLink (l + 1) (l + 1) => haarSU3))
        / ∫ U, Real.exp (Wil.wilsonH β U)
            ∂(Measure.pi fun _ : TLink (l + 1) (l + 1) => haarSU3) := rfl
  rw [e, abs_div, abs_of_pos Z0, div_le_one Z0, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integ cE) (ae_of_all _ fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have w : |Bridge.wloop x t μ R T U| ≤ 1 := by
    unfold Bridge.wloop
    exact (Complex.abs_re_le_norm _).trans
      (Confinement.normTr_le (lt_trans (by norm_num) Rank.two_lt) _)
  exact (mul_le_mul_of_nonneg_right w (Real.exp_pos _).le).trans (le_of_eq (one_mul _))

end YMN.Area

/-- **Wilson area law for every `SU(Nc)`, `Nc ≥ 3`, when `24 β < Nc²`, all rectangles.**
Periodic `L⁴` lattice, `L = l + 1 ≥ 2`, sides `R, T ≤ L/2`.  The constant `K` and the string
tension `σ > 0` do not depend on `L`. -/
theorem area_law_all_loops_SUN (Nc : ℕ) (hNc : 3 ≤ Nc) (β : ℝ) (h0 : 0 ≤ β)
    (h1 : 24 * β < (Nc : ℝ) ^ 2) :
    letI : YMN.Rank := ⟨Nc, hNc⟩
    ∃ σ : ℝ, 0 < σ ∧ ∃ K : ℝ, ∀ (l R T : ℕ), 1 ≤ l → R ≤ (l + 1) / 2 → T ≤ (l + 1) / 2 →
      ∀ (x : Fin 3 → Fin (l + 1)) (t₀ : Fin (l + 1)) (μ : Fin 3),
        |YMN.Wil.muW (L := l + 1) (N := l + 1) β (YMN.Bridge.wloop x t₀ μ R T)|
          ≤ K * Real.exp (-(σ * ((R : ℝ) * T))) := by
  letI : YMN.Rank := ⟨Nc, hNc⟩
  obtain ⟨σ, σ0, R0, main⟩ := area_law_SUN_N2 Nc hNc β h0 h1
  have n1 : (1 : ℝ) ≤ (Nc : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (le_trans (by norm_num) hNc))
  set E := Real.exp (σ * ((R0 : ℝ) * R0)) with hE
  have E1 : 1 ≤ E := Real.one_le_exp (mul_nonneg σ0.le (by positivity))
  refine ⟨σ, σ0, (Nc : ℝ) ^ 3 * E, fun l R T hl hR hT x t₀ μ => ?_⟩
  have up : (Nc : ℝ) ^ 3 ≤ (Nc : ℝ) ^ 3 * E := le_mul_of_one_le_right (by positivity) E1
  have e0 := (Real.exp_pos (-(σ * ((R : ℝ) * T)))).le
  by_cases a : R0 ≤ R
  · exact (main l l R T hl a hR (by omega) x t₀ μ).trans (mul_le_mul_of_nonneg_right up e0)
  by_cases b : R0 ≤ T
  · rw [YMN.Area.loop_swap]
    have h := main l l T R hl b hT (by omega) (Function.update x μ t₀) (x μ) μ
    rw [mul_comm (T : ℝ)] at h
    exact h.trans (mul_le_mul_of_nonneg_right up e0)
  · have small : (R : ℝ) * T ≤ (R0 : ℝ) * R0 := by
      have hr : (R : ℝ) ≤ R0 := by exact_mod_cast (by omega : R ≤ R0)
      have ht : (T : ℝ) ≤ R0 := by exact_mod_cast (by omega : T ≤ R0)
      exact mul_le_mul hr ht (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have one : 1 ≤ E * Real.exp (-(σ * ((R : ℝ) * T))) := by
      rw [hE, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left small σ0.le
      linarith
    refine (YMN.Area.loop_le_one x t₀ μ R T).trans ?_
    rw [mul_assoc]
    exact one.trans (le_mul_of_one_le_left (mul_nonneg (by positivity) e0) n1)

#print axioms area_law_all_loops_SUN
