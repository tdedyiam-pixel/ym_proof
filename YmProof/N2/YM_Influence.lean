import Mathlib
import YmProof.N2.YM_Link

/-!
The single-link influence theorem.
-/

open Matrix NormedSpace MeasureTheory Filter
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace YM.Step
open YMN YM.Noise

section Abstract
variable {F0 : Type*} [NormedAddCommGroup F0] [InnerProductSpace ℝ F0] [FiniteDimensional ℝ F0]
  [MeasurableSpace F0] [BorelSpace F0]

theorem abs_exp_rem (x : ℝ) : |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp |x| := by
  rcases le_total |x| 1 with h | h
  · refine (Real.abs_exp_sub_one_sub_id_le h).trans ?_
    exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (abs_nonneg _))
  · have p : 0 ≤ Real.exp x - 1 - x := by
      have := Real.add_one_le_exp x; linarith
    rw [abs_of_nonneg p]
    have sq1 : 1 ≤ x ^ 2 := by
      rw [← sq_abs]; exact one_le_pow₀ h
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0]
      have := Real.exp_pos x
      have := le_mul_of_one_le_left this.le sq1
      linarith
    · have a : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 h0
      have b : |x| ≤ x ^ 2 := by
        rw [← sq_abs, sq]; exact le_mul_of_one_le_left (abs_nonneg _) h
      have c : x ^ 2 ≤ x ^ 2 * Real.exp |x| :=
        le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (abs_nonneg _))
      rw [abs_of_nonpos h0] at b c ⊢
      linarith

/-- Second order expansion of a tilted average in an extra tilt of size `σ`. -/
theorem tilt_second (c k : ℝ) (hc : 0 ≤ c) (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ L : ℝ) (ψ q G : F0 → ℝ), 0 < σ → σ ≤ 1 → 0 ≤ L →
      Measurable ψ → (∀ y, |ψ y| ≤ c * σ * ‖y‖) → Measurable q → (∀ y, |q y| ≤ k * σ * ‖y‖) →
      Measurable G → (∀ y, |G y| ≤ L * σ * ‖y‖) →
      |YM.Tilt.T (fun y => ψ y + q y) G - YM.Tilt.T ψ G|
        ≤ |YM.Tilt.T ψ (fun y => q y * G y) - YM.Tilt.T ψ q * YM.Tilt.T ψ G| + C * σ ^ 3 * L := by
  set K : ℝ → ℝ := fun a => YM.Tilt.J F0 (a + c) / YM.Tilt.J F0 (-c) with hK
  have Kp : ∀ a, 0 ≤ K a := fun a => (div_pos (YM.Tilt.J_pos _) (YM.Tilt.J_pos _)).le
  set m : ℝ := YM.Tilt.J F0 (-(c + k)) / YM.Tilt.J F0 c with hm
  have mp : 0 < m := div_pos (YM.Tilt.J_pos _) (YM.Tilt.J_pos _)
  set C0 : ℝ := (k * (K 2 + K 1 * K 1)) * (k * K 1 + k ^ 2 * K (2 + k))
    + (k ^ 2 * K (3 + k) + k ^ 2 * K (2 + k) * K 1) with hC0
  have C00 : 0 ≤ C0 := by
    have := Kp 1; have := Kp 2; have := Kp (2+k); have := Kp (3+k); positivity
  refine ⟨C0 / m, div_nonneg C00 mp.le, ?_⟩
  intro σ L ψ q G σp σ1 hL ψm ψb qm qb Gm Gb
  have σ0 := σp.le
  have ti := YM.Tilt.tilt_int (E := F0) hc σ0 σ1 ψm ψb
  have tl := YM.Tilt.T_le (E := F0) hc σ0 σ1 ψm ψb
  have hD := YM.Tilt.D_pos (E := F0) hc σ0 σ1 ψm ψb
  have ny : ∀ y : F0, ‖y‖ ≤ Real.exp ‖y‖ := fun y => by
    have := Real.add_one_le_exp ‖y‖; linarith
  set r : F0 → ℝ := fun y => Real.exp (q y) - 1 - q y with hr
  have rm : Measurable r := (qm.exp.sub_const 1).sub qm
  have Gb1 : ∀ y, |G y| ≤ (L * σ) * Real.exp (1 * ‖y‖) := fun y => by
    rw [one_mul]
    exact (Gb y).trans (mul_le_mul_of_nonneg_left (ny y) (mul_nonneg hL σ0))
  have qb1 : ∀ y, |q y| ≤ (k * σ) * Real.exp (1 * ‖y‖) := fun y => by
    rw [one_mul]
    exact (qb y).trans (mul_le_mul_of_nonneg_left (ny y) (mul_nonneg hk σ0))
  have qk : ∀ y, |q y| ≤ k * ‖y‖ := fun y =>
    (qb y).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hk σ1) (norm_nonneg _))
  have rb : ∀ y, |r y| ≤ (k ^ 2 * σ ^ 2) * Real.exp ((2 + k) * ‖y‖) := by
    intro y
    refine (abs_exp_rem (q y)).trans ?_
    have a : q y ^ 2 ≤ (k * σ * Real.exp ‖y‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((qb y).trans (mul_le_mul_of_nonneg_left (ny y) (mul_nonneg hk σ0))) 2
    have b : Real.exp |q y| ≤ Real.exp (k * ‖y‖) := Real.exp_le_exp.2 (qk y)
    refine (mul_le_mul a b (Real.exp_pos _).le (sq_nonneg _)).trans (le_of_eq ?_)
    have e : Real.exp ((2 + k) * ‖y‖) = Real.exp ‖y‖ ^ 2 * Real.exp (k * ‖y‖) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e]; ring
  have qGb : ∀ y, |q y * G y| ≤ (k * σ * (L * σ)) * Real.exp (2 * ‖y‖) := fun y => by
    have e : Real.exp (2 * ‖y‖) = Real.exp (1 * ‖y‖) * Real.exp (1 * ‖y‖) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [abs_mul, e]
    exact (mul_le_mul (qb1 y) (Gb1 y) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have rGb : ∀ y, |r y * G y| ≤ (k ^ 2 * σ ^ 2 * (L * σ)) * Real.exp ((3 + k) * ‖y‖) := fun y => by
    have e : Real.exp ((3 + k) * ‖y‖) = Real.exp ((2 + k) * ‖y‖) * Real.exp (1 * ‖y‖) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [abs_mul, e]
    exact (mul_le_mul (rb y) (Gb1 y) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have iD : Integrable (fun y => Real.exp (ψ y) * YM.Tilt.w y) := by
    simpa using (ti (fun _ => 1) 1 0 zero_le_one measurable_const (fun y => by simp)).1
  have iq := (ti q _ 1 (mul_nonneg hk σ0) qm qb1).1
  have ir := (ti r _ _ (by positivity) rm rb).1
  have iG := (ti G _ 1 (mul_nonneg hL σ0) Gm Gb1).1
  have iqG := (ti _ _ _ (by positivity) (qm.mul Gm) qGb).1
  have irG := (ti _ _ _ (by positivity) (rm.mul Gm) rGb).1
  have lin : ∀ (a b d : F0 → ℝ), Integrable a → Integrable b → Integrable d →
      ∫ y, (a y + b y + d y) = (∫ y, a y) + (∫ y, b y) + ∫ y, d y := by
    intro a b d ha hb hd
    have h : Integrable (fun y => a y + b y) := ha.add hb
    rw [integral_add h hd, integral_add ha hb]
  have ex : ∀ y, Real.exp (ψ y + q y) = Real.exp (ψ y) * (1 + q y + r y) := fun y => by
    rw [Real.exp_add, hr]; ring
  set D := ∫ y, Real.exp (ψ y) * YM.Tilt.w y with hDd
  have nG : ∫ y, G y * Real.exp (ψ y + q y) * YM.Tilt.w y
      = (∫ y, G y * Real.exp (ψ y) * YM.Tilt.w y)
        + (∫ y, (q y * G y) * Real.exp (ψ y) * YM.Tilt.w y)
        + ∫ y, (r y * G y) * Real.exp (ψ y) * YM.Tilt.w y := by
    rw [← lin (fun y => G y * Real.exp (ψ y) * YM.Tilt.w y)
      (fun y => (q y * G y) * Real.exp (ψ y) * YM.Tilt.w y)
      (fun y => (r y * G y) * Real.exp (ψ y) * YM.Tilt.w y) iG iqG irG]
    congr 1; funext y; rw [ex y]; ring
  have n1 : ∫ y, Real.exp (ψ y + q y) * YM.Tilt.w y
      = D + (∫ y, q y * Real.exp (ψ y) * YM.Tilt.w y)
        + ∫ y, r y * Real.exp (ψ y) * YM.Tilt.w y := by
    rw [hDd, ← lin (fun y => Real.exp (ψ y) * YM.Tilt.w y)
      (fun y => q y * Real.exp (ψ y) * YM.Tilt.w y)
      (fun y => r y * Real.exp (ψ y) * YM.Tilt.w y) iD iq ir]
    congr 1; funext y; rw [ex y]; ring
  set a := YM.Tilt.T ψ G with ha
  set b := YM.Tilt.T ψ (fun y => q y * G y) with hb
  set d := YM.Tilt.T ψ (fun y => r y * G y) with hd
  set e := YM.Tilt.T ψ q with he
  set f := YM.Tilt.T ψ r with hf
  have Ga : |a| ≤ (L * σ) * K 1 := tl G _ 1 (mul_nonneg hL σ0) Gm Gb1
  have eb : |e| ≤ (k * σ) * K 1 := tl q _ 1 (mul_nonneg hk σ0) qm qb1
  have fb : |f| ≤ (k ^ 2 * σ ^ 2) * K (2 + k) := tl r _ _ (by positivity) rm rb
  have bb : |b| ≤ (k * σ * (L * σ)) * K 2 := tl _ _ _ (by positivity) (qm.mul Gm) qGb
  have db : |d| ≤ (k ^ 2 * σ ^ 2 * (L * σ)) * K (3 + k) :=
    tl _ _ _ (by positivity) (rm.mul Gm) rGb
  have den : m ≤ 1 + e + f := by
    have val : (1 + e + f) = (∫ y, Real.exp (ψ y + q y) * YM.Tilt.w y) / D := by
      rw [n1, he, hf]
      unfold YM.Tilt.T
      rw [← hDd]
      field_simp
    have low : YM.Tilt.J F0 (-(c + k)) ≤ ∫ y, Real.exp (ψ y + q y) * YM.Tilt.w y := by
      have s : ∀ y, |ψ y + q y| ≤ (c + k) * σ * ‖y‖ := fun y => by
        refine (abs_add_le _ _).trans ((add_le_add (ψb y) (qb y)).trans (le_of_eq (by ring)))
      exact YM.Tilt.D_ge (by positivity) σ0 σ1 (ψm.add qm) s
    have up : D ≤ YM.Tilt.J F0 c := by
      have h := (ti (fun _ => 1) 1 0 zero_le_one measurable_const (fun y => by simp)).2
      simp only [one_mul, zero_add] at h
      exact (le_abs_self _).trans h
    rw [val, hm]
    exact div_le_div₀ ((YM.Tilt.J_pos _).le.trans low) low hD up
  have den0 : 0 < 1 + e + f := mp.trans_le den
  have val : YM.Tilt.T (fun y => ψ y + q y) G = (a + b + d) / (1 + e + f) := by
    unfold YM.Tilt.T at ha hb hd he hf ⊢
    rw [nG, n1, ha, hb, hd, he, hf, ← hDd]
    field_simp
  have diff : YM.Tilt.T (fun y => ψ y + q y) G - a
      = (b - e * a) + ((b - e * a) * (-(e + f)) + (d - f * a)) / (1 + e + f) := by
    rw [val]; field_simp; ring
  rw [diff]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_div, abs_of_pos den0]
  have cov1 : |b - e * a| ≤ σ ^ 2 * L * (k * (K 2 + K 1 * K 1)) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have x := mul_le_mul eb Ga (abs_nonneg _) (by have := Kp 1; positivity)
    exact (add_le_add bb x).trans (le_of_eq (by ring))
  have ef : |-(e + f)| ≤ σ * (k * K 1 + k ^ 2 * K (2 + k)) := by
    rw [abs_neg]
    refine (abs_add_le _ _).trans ?_
    have s : σ ^ 2 ≤ σ := by
      rw [sq]; exact mul_le_of_le_one_left σ0 σ1
    have x := mul_le_mul_of_nonneg_left s
      (show 0 ≤ k ^ 2 * K (2 + k) by have := Kp (2+k); positivity)
    nlinarith [eb, fb]
  have df : |d - f * a| ≤ σ ^ 3 * L * (k ^ 2 * K (3 + k) + k ^ 2 * K (2 + k) * K 1) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have x := mul_le_mul fb Ga (abs_nonneg _) (by have := Kp (2+k); positivity)
    exact (add_le_add db x).trans (le_of_eq (by ring))
  have num : |(b - e * a) * (-(e + f)) + (d - f * a)| ≤ σ ^ 3 * L * C0 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have x := mul_le_mul cov1 ef (abs_nonneg _) (by
      have := Kp 1; have := Kp 2; positivity)
    exact (add_le_add x df).trans (le_of_eq (by rw [hC0]; ring))
  have : σ ^ 3 * L * C0 / m = C0 / m * σ ^ 3 * L := by ring
  rw [← this]
  exact div_le_div₀ (by positivity) num mp den

theorem T_abs_le (c σ M : ℝ) (hc : 0 ≤ c) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (ψ F : F0 → ℝ)
    (ψm : Measurable ψ) (ψb : ∀ y, |ψ y| ≤ c * σ * ‖y‖) (Fb : ∀ y, |F y| ≤ M) :
    |YM.Tilt.T ψ F| ≤ M := by
  have hD := YM.Tilt.D_pos (E := F0) hc hσ0 hσ1 ψm ψb
  have iD : Integrable (fun y => Real.exp (ψ y) * YM.Tilt.w y) := by
    simpa using (YM.Tilt.tilt_int hc hσ0 hσ1 ψm ψb (fun _ => 1) 1 0 zero_le_one measurable_const
      (fun y => by simp)).1
  unfold YM.Tilt.T
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (iD.const_mul M) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp,
    abs_of_pos (show 0 < YM.Tilt.w y from Real.exp_pos _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Fb y) (Real.exp_pos _).le)
    (Real.exp_pos _).le

end Abstract

variable [Rank]

/-- Lipschitz functions on `SU(N)` have bounded oscillation. -/
theorem lipS_osc : ∃ D : ℝ, 0 ≤ D ∧ ∀ M : ℝ, 0 ≤ M → ∀ g : SUc → ℝ, LipS M g →
    ∀ x y : SUc, |g x - g y| ≤ M * D := by
  obtain ⟨D, D0, surj⟩ := exp_surj (n := Fin Rank.n)
  refine ⟨D, D0, fun M M0 g hg x y => ?_⟩
  have hR : IsSU ((x : Mt) * (y : Mt)ᴴ) := isSU_mul (isSU_val x) (isSU_conjT (isSU_val y))
  obtain ⟨X, hX, he, hn⟩ := surj _ hR
  have h := hg y (isSU_val y) X hX
  have e : exp X * (y : Mt) = x := by
    rw [he, Matrix.mul_assoc, (isSU_val y).1, Matrix.mul_one]
  rw [e, ext_val, ext_val] at h
  exact h.trans (mul_le_mul_of_nonneg_left hn M0)

/-- Changing the force `H → H + K` changes the step by `(σ²/2) ‖K‖` per unit Lipschitz constant. -/
theorem step_perturb (H K : Mt) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ M : ℝ, 0 ≤ M → ∀ g : SUc → ℝ, Measurable g →
      LipS M g → ∀ U : SUc,
      |PS σ (H + K) g U - PS σ H g U| ≤ (σ ^ 2 * ‖K‖ / 2 + C * σ ^ 3) * M := by
  obtain ⟨C2, C20, sec⟩ := tilt_second (F0 := E (Fin Rank.n)) ‖H‖ ‖K‖ (norm_nonneg _)
    (norm_nonneg _)
  obtain ⟨Cc, Cc0, cov⟩ := YM.Tilt.cov_bound (E := E (Fin Rank.n)) ‖H‖ 2 ‖K‖ (‖K‖ / 2)
    (norm_nonneg _) (norm_nonneg _) (by positivity)
  refine ⟨C2 + Cc, add_nonneg C20 Cc0, fun σ σp σ1 M M0 g gm hg U => ?_⟩
  have σ0 := σp.le
  have hU := isSU_val U
  set ψ := psi σ H (U : Mt) with hψ
  set q := psi σ K (U : Mt) with hq
  set G : E (Fin Rank.n) → ℝ := fun y => ext g (pt σ (U : Mt) y) - g U with hG
  have ψm : Measurable ψ := meas_psi σ H U
  have qm : Measurable q := meas_psi σ K U
  have ψb : ∀ y, |ψ y| ≤ ‖H‖ * σ * ‖y‖ := psi_bound σ H σ0 U
  have qb : ∀ y, |q y| ≤ ‖K‖ * σ * ‖y‖ := psi_bound σ K σ0 U
  have Fm : Measurable (fun y => ext g (pt σ (U : Mt) y)) :=
    (measurable_ext gm).comp (cont_pt σ (U : Mt)).measurable
  have Gm : Measurable G := Fm.sub_const _
  have Gb : ∀ y, |G y| ≤ M * σ * ‖y‖ := by
    intro y
    have h := hg U hU (σ • eta y) (isSu_smul (eta_isSu y) σ)
    rw [ext_val] at h
    refine h.trans ?_
    rw [norm_smul, Real.norm_of_nonneg σ0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_eta_le y) σ0) M0
  have psum : psi σ (H + K) (U : Mt) = fun y => ψ y + q y := by
    funext y
    simp only [hψ, hq, psi, pot]
    rw [Matrix.add_mul, trace_add, Complex.add_re, add_div]
  have ny : ∀ y : E (Fin Rank.n), ‖y‖ ≤ Real.exp (1 * ‖y‖) := fun y => by
    have := Real.add_one_le_exp ‖y‖; rw [one_mul]; linarith
  have Gb1 : ∀ y, |G y| ≤ (M * σ) * Real.exp (1 * ‖y‖) := fun y =>
    (Gb y).trans (mul_le_mul_of_nonneg_left (ny y) (mul_nonneg M0 σ0))
  have addc : ∀ (p : E (Fin Rank.n) → ℝ) (c : ℝ), 0 ≤ c → Measurable p →
      (∀ y, |p y| ≤ c * σ * ‖y‖) →
      YM.Tilt.T p (fun y => ext g (pt σ (U : Mt) y)) = YM.Tilt.T p G + g U := by
    intro p c c0 pm pb
    have ti := YM.Tilt.tilt_int (E := E (Fin Rank.n)) c0 σ0 σ1 pm pb
    have hD := (YM.Tilt.D_pos (E := E (Fin Rank.n)) c0 σ0 σ1 pm pb).ne'
    have iG := (ti G _ 1 (mul_nonneg M0 σ0) Gm Gb1).1
    have iD : Integrable (fun y => Real.exp (p y) * YM.Tilt.w y) := by
      simpa using (ti (fun _ => 1) 1 0 zero_le_one measurable_const (fun y => by simp)).1
    have ik : Integrable (fun y => g U * (Real.exp (p y) * YM.Tilt.w y)) := iD.const_mul _
    unfold YM.Tilt.T
    have : ∫ y, ext g (pt σ (U : Mt) y) * Real.exp (p y) * YM.Tilt.w y
        = (∫ y, G y * Real.exp (p y) * YM.Tilt.w y) + g U * ∫ y, Real.exp (p y) * YM.Tilt.w y := by
      rw [← integral_const_mul, ← integral_add iG ik]
      congr 1; funext y; simp only [hG]; ring
    rw [this, add_div, mul_div_assoc, div_self hD, mul_one]
  have sumb : ∀ y, |ψ y + q y| ≤ (‖H‖ + ‖K‖) * σ * ‖y‖ := fun y =>
    (abs_add_le _ _).trans ((add_le_add (ψb y) (qb y)).trans (le_of_eq (by ring)))
  have val : PS σ (H + K) g U - PS σ H g U
      = YM.Tilt.T (fun y => ψ y + q y) G - YM.Tilt.T ψ G := by
    unfold PS P
    rw [psum, ← hψ, addc (fun y => ψ y + q y) (‖H‖ + ‖K‖) (by positivity) (ψm.add qm) sumb,
      addc ψ ‖H‖ (norm_nonneg _) ψm ψb]
    ring
  rw [val]
  -- the covariance
  have flin : ∃ v : E (Fin Rank.n), ‖v‖ ≤ ‖K‖ / 2 ∧ ∀ y, ⟪v, y⟫ = pot K (eta y * (U : Mt)) := by
    let l0 : E (Fin Rank.n) →ₗ[ℝ] ℝ :=
      { toFun := fun y => pot K (eta y * (U : Mt))
        map_add' := fun x y => by
          rw [eta_add, Matrix.add_mul, pot_add]
        map_smul' := fun c y => by
          simp only [pot, eta_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
            Complex.smul_re, smul_eq_mul, RingHom.id_apply]
          ring }
    set v := (InnerProductSpace.toDual ℝ (E (Fin Rank.n))).symm l0.toContinuousLinearMap with hv
    have hi : ∀ y, ⟪v, y⟫ = pot K (eta y * (U : Mt)) := fun y => by
      rw [hv, InnerProductSpace.toDual_symm_apply]; rfl
    refine ⟨v, ?_, hi⟩
    have : ‖v‖ ^ 2 ≤ ‖K‖ / 2 * ‖v‖ := by
      rw [← real_inner_self_eq_norm_sq, hi]
      refine (le_abs_self _).trans ((abs_pot_le _ _).trans ?_)
      rw [norm_unitary_right hU]
      have := mul_le_mul_of_nonneg_left (norm_eta_le v) (norm_nonneg K)
      linarith
    rcases eq_or_lt_of_le (norm_nonneg v) with h1 | h1
    · rw [← h1]; positivity
    · rw [sq] at this
      exact le_of_mul_le_mul_right this h1
  obtain ⟨v, vn, vi⟩ := flin
  have Glip : ∀ y s, |s| ≤ 1 → |G (y + s • v) - G y| ≤ |s| * (M * σ * ‖v‖) := by
    intro y s _
    have h1 := lip_line M M0 (ext g) hg (σ • eta y) (σ • (s • eta v)) (U : Mt)
      (isSu_smul (eta_isSu y) σ) (isSu_smul (isSu_smul (eta_isSu v) s) σ) hU
    have e : σ • eta y + σ • (s • eta v) = σ • eta (y + s • v) := by
      rw [eta_add, eta_smul, smul_add]
    rw [e] at h1
    have e2 : G (y + s • v) - G y
        = ext g (exp (σ • eta (y + s • v)) * (U : Mt)) - ext g (exp (σ • eta y) * (U : Mt)) := by
      simp only [hG, pt]; ring
    rw [e2]
    refine h1.trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg σ0, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_left (norm_eta_le v)
      (mul_nonneg M0 (mul_nonneg σ0 (abs_nonneg s)))
    linarith
  have qrem : ∀ y, |q y - 0 - σ * ⟪v, y⟫| ≤ ‖K‖ * σ ^ 2 * Real.exp (2 * ‖y‖) := by
    intro y
    set a := σ • eta y with ha
    set r := exp a - 1 - a with hr
    have asu : IsSu a := isSu_smul (eta_isSu y) σ
    have e : q y - 0 - σ * ⟪v, y⟫ = pot K (r * (U : Mt)) := by
      have lin : σ * ⟪v, y⟫ = pot K (a * (U : Mt)) := by
        rw [vi, ha]
        simp only [pot, Matrix.smul_mul, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
        ring
      have s : pt σ (U : Mt) y - U = r * (U : Mt) + a * (U : Mt) := by
        rw [hr, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]
        unfold pt
        rw [← ha]; abel
      rw [lin, sub_zero, hq]
      unfold psi
      rw [s, pot_add]; ring
    rw [e]
    refine (abs_pot_le _ _).trans ?_
    rw [norm_unitary_right hU]
    have r1 : ‖r‖ ≤ 2 * ‖a‖ ^ 2 := YM.Curv.exp_sub_one_sub_le a asu.1
    have a1 : ‖a‖ ≤ σ * Real.exp ‖y‖ := by
      rw [ha, norm_smul, Real.norm_of_nonneg σ0]
      have := ny y; rw [one_mul] at this
      exact mul_le_mul_of_nonneg_left ((norm_eta_le y).trans this) σ0
    have a2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
    have e2 : Real.exp (2 * ‖y‖) = Real.exp ‖y‖ ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have r2 : ‖r‖ ≤ 2 * (σ ^ 2 * Real.exp (2 * ‖y‖)) := by
      rw [e2, ← mul_pow]; linarith
    have := mul_le_mul_of_nonneg_left r2 (norm_nonneg K)
    nlinarith
  have cv := cov σ M 0 ψ q G v σp σ1 M0 vn ψm ψb Gm Gb Glip qm qrem
  have s2 := sec σ M ψ q G σp σ1 M0 ψm ψb qm qb Gm Gb
  refine s2.trans ?_
  have x := mul_le_mul_of_nonneg_left vn (mul_nonneg (sq_nonneg σ) M0)
  nlinarith

theorem measure_limit (H : Mt) (f : SUc → ℝ) (fm : Measurable f) (B : ℝ) (fb : ∀ U, |f U| ≤ B) :
    Tendsto (fun σ => ∫ U, f U ∂(nu σ H)) (𝓝[>] 0) (𝓝 (mu H f)) := by
  set J0 := YM.Tilt.J (E (Fin Rank.n)) 0 with hJ0
  have J0p : 0 < J0 := YM.Tilt.J_pos _
  set C := ‖H‖ * YM.Tilt.J (E (Fin Rank.n)) (‖H‖ + 1) with hC
  have ev : ∀ᶠ σ in 𝓝[>] (0:ℝ), 0 < σ ∧ σ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with σ h1 h2
    exact ⟨h1, le_of_lt h2⟩
  have lim : ∀ (g : SUc → ℝ), Measurable g → ∀ Bg : ℝ, (∀ U, |g U| ≤ Bg) →
      Tendsto (fun σ => ∫ U, g U * rho σ H U ∂haarSU3) (𝓝[>] 0)
        (𝓝 (J0 * ∫ U, g U * wt H U ∂haarSU3)) := by
    intro g gm Bg gb
    obtain ⟨W, W0, hW⟩ := bdd_wt H
    have Bg0 : 0 ≤ Bg := (abs_nonneg _).trans (gb 1)
    have C0 : 0 ≤ C := mul_nonneg (norm_nonneg _) (YM.Tilt.J_pos _).le
    have bound : ∀ᶠ σ in 𝓝[>] (0:ℝ),
        ‖(∫ U, g U * rho σ H U ∂haarSU3) - J0 * ∫ U, g U * wt H U ∂haarSU3‖
          ≤ Bg * W * (σ * C) := by
      filter_upwards [ev] with σ hσ
      have i1 := int_rho σ hσ.1.le hσ.2 H g gm Bg gb
      have i2 : Integrable (fun U => J0 * (g U * wt H U)) haarSU3 :=
        (int_wt H g gm Bg gb).const_mul J0
      rw [← integral_const_mul, ← integral_sub i1 i2]
      refine (norm_integral_le_of_norm_le_const (C := Bg * W * (σ * C))
        (Eventually.of_forall fun U => ?_)).trans (le_of_eq (by simp))
      have e : g U * rho σ H U - J0 * (g U * wt H U) = g U * wt H U * (Dk σ H U - J0) := by
        unfold rho; ring
      have dc := Dk_close σ H hσ.1.le hσ.2 U
      rw [mul_zero, add_zero, ← hC, ← hJ0] at dc
      rw [e, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (show 0 < wt H U from Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul (gb U) (hW U) (Real.exp_pos _).le Bg0) dc (abs_nonneg _)
        (mul_nonneg Bg0 W0)
    have z : Tendsto (fun σ : ℝ => Bg * W * (σ * C)) (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous (fun σ : ℝ => Bg * W * (σ * C)) := by fun_prop
      have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      simpa using this
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) bound z)
  have n := lim f fm B fb
  have d := lim (fun _ => 1) measurable_const 1 (by simp)
  simp only [one_mul] at d
  have Zw : 0 < ∫ U, wt H U ∂haarSU3 := by
    refine pos_int _ ?_ (fun U => Real.exp_pos _)
    simpa using int_wt H (fun _ => 1) measurable_const 1 (by simp)
  have q := n.div d (mul_pos J0p Zw).ne'
  rw [mul_div_mul_left _ _ J0p.ne'] at q
  refine q.congr' ?_
  filter_upwards [ev] with σ hσ
  rw [integral_nu σ hσ.1.le hσ.2]
  rfl

/-- **Single-link influence theorem.** -/
theorem link_influence (h : ℝ) (h0 : 0 ≤ h) (hh : h < Rank.n / 2) (H K : Mt) (hH : OpLe h H)
    (f : SUc → ℝ) (fm : Measurable f) (L : ℝ) (hL : 0 ≤ L) (hf : LipS L f) :
    |mu (H + K) f - mu H f| ≤ ‖K‖ * L / (Rank.n / 2 - h) := by
  set κ : ℝ := Rank.n / 2 - h with hκ
  have κp : 0 < κ := by rw [hκ]; linarith
  have card : (Fintype.card (Fin Rank.n) : ℝ) = Rank.n := by simp
  obtain ⟨C, C0, contract⟩ := step_contract (n := Fin Rank.n) h h0
  obtain ⟨C', C'0, pert⟩ := step_perturb H K
  obtain ⟨D, D0, osc⟩ := lipS_osc
  have bd : ∀ M : ℝ, 0 ≤ M → ∀ g : SUc → ℝ, LipS M g → ∀ U, |g U| ≤ |g 1| + M * D := by
    intro M M0 g hg U
    have a := osc M M0 g hg U 1
    have b := abs_sub_abs_le_abs_sub (g U) (g 1)
    linarith
  have main : ∀ᶠ σ in 𝓝[>] (0:ℝ),
      |(∫ U, f U ∂(nu σ (H + K))) - ∫ U, f U ∂(nu σ H)|
        ≤ (‖K‖ / 2 + C' * σ) * L / (κ / 2 - C * σ) := by
    have small : ∀ c : ℝ, ∀ b : ℝ, 0 < b → ∀ᶠ σ in 𝓝[>] (0:ℝ), c * σ < b := by
      intro c b bp
      have t : Tendsto (fun σ : ℝ => c * σ) (𝓝[>] 0) (𝓝 0) := by
        have cc : Continuous (fun σ : ℝ => c * σ) := by fun_prop
        have := (cc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
        simpa using this
      exact t.eventually_lt_const bp
    filter_upwards [self_mem_nhdsWithin, small 1 1 one_pos, small C (κ / 2) (by positivity),
      small κ 1 one_pos] with σ σp s1 s2 s3
    have σp' : 0 < σ := σp
    have σ0 := σp'.le
    have σ1 : σ ≤ 1 := by linarith
    set q : ℝ := 1 - σ ^ 2 * κ / 2 + C * σ ^ 3 with hq
    set b : ℝ := σ ^ 2 * ‖K‖ / 2 + C' * σ ^ 3 with hbb
    have q0 : 0 ≤ q := by
      have a : σ ^ 2 * κ ≤ 1 := by
        have : σ ^ 2 * κ ≤ κ * σ := by
          rw [sq, mul_comm κ]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left σ0 σ1) κp.le
        linarith
      have : 0 ≤ C * σ ^ 3 := by positivity
      rw [hq]; linarith
    have gap : 1 - q = σ ^ 2 * (κ / 2 - C * σ) := by rw [hq]; ring
    have q1 : q < 1 := by
      have : 0 < σ ^ 2 * (κ / 2 - C * σ) := mul_pos (pow_pos σp' 2) (by linarith)
      linarith
    have b0 : 0 ≤ b := by positivity
    haveI := prob_nu σ σ0 σ1 H
    haveI := prob_nu σ σ0 σ1 (H + K)
    have intg : ∀ (m : Measure SUc) [IsProbabilityMeasure m] (g : SUc → ℝ), Measurable g →
        ∀ Bg : ℝ, (∀ U, |g U| ≤ Bg) → Integrable g m := fun m _ g gm Bg gb =>
      Integrable.of_bound gm.aestronglyMeasurable Bg (Eventually.of_forall gb)
    have PSb : ∀ (A : Mt) (g : SUc → ℝ) (Bg : ℝ), (∀ U, |g U| ≤ Bg) → ∀ U,
        |PS σ A g U| ≤ Bg := by
      intro A g Bg gb U
      refine T_abs_le ‖A‖ σ Bg (norm_nonneg _) σ0 σ1 _ _ (meas_psi σ A U) (psi_bound σ A σ0 U)
        fun y => ?_
      rw [← act_val, ext_val]
      exact gb _
    have res := YM.Engine.stationary_compare (nu σ H) (nu σ (H + K))
      (fun M g => Measurable g ∧ 0 ≤ M ∧ LipS M g) (PS σ H) (PS σ (H + K)) q b D L q0 q1 b0 hL
      (fun M g hg => by
        obtain ⟨gm, M0, gl⟩ := hg
        have gb := bd M M0 g gl
        exact ⟨intg _ g gm _ gb, intg _ g gm _ gb,
          intg _ _ (meas_PS σ _ gm) _ (PSb _ g _ gb)⟩)
      (fun M g hg x y => osc M hg.2.1 g hg.2.2 x y)
      (fun M g M0 hg => by
        obtain ⟨gm, _, gl⟩ := hg
        refine ⟨meas_PS σ H gm, mul_nonneg q0 M0, ?_⟩
        have c := contract σ σp' σ1 H hH M M0 (ext g) (measurable_ext gm) gl
        rw [card, ← hκ, ← hq, mul_comm M q] at c
        exact lip_restrict c)
      (fun M g hg => by
        obtain ⟨gm, M0, gl⟩ := hg
        exact invariant σ σ0 σ1 H g gm _ (bd M M0 g gl))
      (fun M g hg => by
        obtain ⟨gm, M0, gl⟩ := hg
        exact invariant σ σ0 σ1 (H + K) g gm _ (bd M M0 g gl))
      (fun M g M0 hg x => by
        obtain ⟨gm, _, gl⟩ := hg
        exact pert σ σp' σ1 M M0 g gm gl x)
      f ⟨fm, hL, hf⟩
    refine res.trans (le_of_eq ?_)
    have ne : κ / 2 - C * σ ≠ 0 := by linarith
    have σne := σp'.ne'
    rw [gap, hbb]
    field_simp
  have fb := bd L hL f hf
  have l1 := measure_limit (H + K) f fm _ fb
  have l2 := measure_limit H f fm _ fb
  have lhs := (l1.sub l2).abs
  have rhs : Tendsto (fun σ : ℝ => (‖K‖ / 2 + C' * σ) * L / (κ / 2 - C * σ)) (𝓝[>] 0)
      (𝓝 (‖K‖ * L / κ)) := by
    have n : Tendsto (fun σ : ℝ => (‖K‖ / 2 + C' * σ) * L) (𝓝 0) (𝓝 ((‖K‖ / 2 + C' * 0) * L)) :=
      Continuous.tendsto (by fun_prop) 0
    have d : Tendsto (fun σ : ℝ => κ / 2 - C * σ) (𝓝 0) (𝓝 (κ / 2 - C * 0)) :=
      Continuous.tendsto (by fun_prop) 0
    have q := n.div d (by rw [mul_zero, sub_zero]; positivity)
    have e : (‖K‖ / 2 + C' * 0) * L / (κ / 2 - C * 0) = ‖K‖ * L / κ := by
      rw [mul_zero, mul_zero, add_zero, sub_zero]
      field_simp
    rw [e] at q
    exact q.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto lhs rhs main

end YM.Step

#print axioms YM.Step.link_influence
