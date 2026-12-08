import Mathlib
import YmProof.N2.YM_Curvature
import YmProof.N2.YM_Geometry
import YmProof.N2.YM_Log
import YmProof.N2.YM_Noise

/-!
Deterministic estimates on `SU(N)` and the Lipschitz class `Good`.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

namespace YM.Step
open YM.Curv

variable {n : Type*} [Fintype n] [DecidableEq n]

def IsSU (U : Matrix n n ℂ) : Prop := Uᴴ * U = 1 ∧ U.det = 1
def IsSu (X : Matrix n n ℂ) : Prop := Xᴴ = -X ∧ X.trace = 0

theorem isSu_smul {X : Matrix n n ℂ} (h : IsSu X) (t : ℝ) : IsSu (t • X) := by
  refine ⟨?_, by rw [trace_smul, h.2, smul_zero]⟩
  rw [conjTranspose_smul, h.1, star_trivial, smul_neg]

theorem isSu_add {X Y : Matrix n n ℂ} (h : IsSu X) (k : IsSu Y) : IsSu (X + Y) := by
  refine ⟨?_, by rw [trace_add, h.2, k.2, add_zero]⟩
  rw [conjTranspose_add, h.1, k.1, neg_add]

theorem isSU_exp {X : Matrix n n ℂ} (h : IsSu X) : IsSU (exp X) :=
  ⟨exp_skew_unitary X h.1, by rw [det_exp_skew X h.1, h.2, Complex.exp_zero]⟩

theorem isSU_mul {U V : Matrix n n ℂ} (h : IsSU U) (k : IsSU V) : IsSU (U * V) := by
  refine ⟨?_, by rw [det_mul, h.2, k.2, one_mul]⟩
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, h.1, Matrix.one_mul, k.1]

theorem isSU_conjT {U : Matrix n n ℂ} (h : IsSU U) : IsSU Uᴴ := by
  refine ⟨?_, by rw [det_conjTranspose, h.2, star_one]⟩
  rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.1 h.1

theorem norm_unitary_left {U : Matrix n n ℂ} (h : IsSU U) (A) : ‖U * A‖ = ‖A‖ := norm_left U A h.1
theorem norm_unitary_right {U : Matrix n n ℂ} (h : IsSU U) (A) : ‖A * U‖ = ‖A‖ := norm_right U A h.1

/-- `‖exp (a + δ) - exp a‖ ≤ ‖δ‖` for skew-Hermitian matrices. -/
theorem exp_perturb (a d : Matrix n n ℂ) (ha : aᴴ = -a) (hd : dᴴ = -d) :
    ‖exp (a + d) - exp a‖ ≤ ‖d‖ := by
  have sk : ∀ (X : Matrix n n ℂ), Xᴴ = -X → ∀ t : ℝ, (t • X)ᴴ = -(t • X) := fun X hX t => by
    rw [conjTranspose_smul, hX, star_trivial, smul_neg]
  have had : (a + d)ᴴ = -(a + d) := by rw [conjTranspose_add, ha, hd, neg_add]
  set F : ℝ → Matrix n n ℂ := fun s => exp (s • (a + d)) * exp ((1 - s) • a) with hF
  have der : ∀ s : ℝ, HasDerivAt F (exp (s • (a + d)) * d * exp ((1 - s) • a)) s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (a + d) s
    have h2 : HasDerivAt (fun s : ℝ => exp ((1 - s) • a)) (-(a * exp ((1 - s) • a))) s := by
      have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) a (1 - s)).scomp s
        ((hasDerivAt_id s).const_sub 1)
      rw [neg_smul, one_smul] at h
      exact h
    refine (h1.mul h2).congr_deriv ?_
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, ← Matrix.mul_assoc _ a]
    abel
  have bound := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := F) (C := ‖d‖)
    (fun s _ => (der s).hasDerivWithinAt) (fun s _ => by
      rw [norm_right _ _ (exp_skew_unitary _ (sk a ha _)),
        norm_left _ _ (exp_skew_unitary _ (sk _ had _))])
  simpa [hF] using bound

/-- The Lipschitz class: variation along left multiplication on `SU(N)`. -/
def Lip (L : ℝ) (g : Matrix n n ℂ → ℝ) : Prop :=
  ∀ U, IsSU U → ∀ X, IsSu X → |g (exp X * U) - g U| ≤ L * ‖X‖

/-- Small elements of `SU(N)` are exponentials of small elements of `su(N)`. -/
theorem small_log (R : Matrix n n ℂ) (hR : IsSU R)
    (h : (Fintype.card n + 1 : ℝ) * ‖R - 1‖ ^ 2 < 4) :
    ∃ X, IsSu X ∧ exp X = R ∧ ‖X‖ ≤ 2 * ‖R - 1‖ ∧ ‖X‖ ≤ ‖R - 1‖ + 8 * ‖R - 1‖ ^ 2 := by
  obtain ⟨X, hX, he, hb, htr⟩ := exists_log R hR.1 h
  have h2 : ‖X‖ ≤ 2 * ‖R - 1‖ :=
    hb.trans (mul_le_mul_of_nonneg_right (by have := Real.pi_le_four; linarith) (norm_nonneg _))
  refine ⟨X, ⟨hX, htr hR.2⟩, he, h2, ?_⟩
  have a := exp_sub_one_sub_le X hX
  rw [he] at a
  have b := norm_sub_norm_le X (R - 1)
  rw [norm_sub_rev X (R - 1)] at b
  have c := pow_le_pow_left₀ (norm_nonneg X) h2 2
  nlinarith

theorem eventually_small (c : ℝ) :
    ∀ᶠ s in nhds (0 : ℝ), (Fintype.card n + 1 : ℝ) * (c * s) ^ 2 < 4 := by
  have : Filter.Tendsto (fun s : ℝ => (Fintype.card n + 1 : ℝ) * (c * s) ^ 2) (nhds 0)
      (nhds ((Fintype.card n + 1 : ℝ) * (c * 0) ^ 2)) :=
    (Continuous.tendsto (by fun_prop) 0)
  rw [mul_zero, zero_pow two_ne_zero, mul_zero] at this
  exact this.eventually_lt_const (by norm_num)

/-- A bound that holds up to a quadratic error on small pieces holds exactly. -/
theorem subdivide (f : ℝ → ℝ) (K C t0 : ℝ) (ht0 : 0 < t0)
    (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → t < t0 → s + t ≤ 1 → |f (s + t) - f s| ≤ K * t + C * t ^ 2) :
    |f 1 - f 0| ≤ K := by
  have key : ∀ᶠ m : ℕ in Filter.atTop, |f 1 - f 0| ≤ K + C * (1 / (m : ℝ)) := by
    have hlim : Filter.Tendsto (fun m : ℕ => 1 / (m : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [hlim.eventually_lt_const ht0, Filter.eventually_gt_atTop 0] with m hm hm0
    have mp : (0 : ℝ) < m := by exact_mod_cast hm0
    set t : ℝ := 1 / (m : ℝ) with ht
    have tp : 0 ≤ t := by positivity
    have tel : f 1 - f 0 = ∑ k ∈ Finset.range m, (f ((k : ℝ) * t + t) - f ((k : ℝ) * t)) := by
      have e : ∀ k : ℕ, (k : ℝ) * t + t = ((k + 1 : ℕ) : ℝ) * t := fun k => by push_cast; ring
      simp only [e]
      rw [Finset.sum_range_sub (fun k : ℕ => f ((k : ℝ) * t))]
      have : (m : ℝ) * t = 1 := by rw [ht]; field_simp
      simp [this]
    rw [tel]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have each : ∀ k ∈ Finset.range m, |f ((k : ℝ) * t + t) - f ((k : ℝ) * t)|
        ≤ K * t + C * t ^ 2 := by
      intro k hk
      refine h _ t (by positivity) tp hm ?_
      have : ((k : ℝ) + 1) ≤ m := by exact_mod_cast Finset.mem_range.1 hk
      have e : (k : ℝ) * t + t = ((k : ℝ) + 1) / m := by rw [ht]; ring
      rw [e, div_le_one mp]; exact this
    refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ht]
    field_simp
  have lim : Filter.Tendsto (fun m : ℕ => K + C * (1 / (m : ℝ))) Filter.atTop (nhds (K + C * 0)) :=
    tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul C)
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto lim key

/-- `Lip` also controls differences along straight lines in `su(N)`. -/
theorem lip_line (L : ℝ) (hL : 0 ≤ L) (g : Matrix n n ℂ → ℝ) (hg : Lip L g)
    (a d U : Matrix n n ℂ) (ha : IsSu a) (hd : IsSu d) (hU : IsSU U) :
    |g (exp (a + d) * U) - g (exp a * U)| ≤ L * ‖d‖ := by
  set P : ℝ → Matrix n n ℂ := fun s => exp (a + s • d) with hP
  have hPsu : ∀ s, IsSU (P s) := fun s => isSU_exp (isSu_add ha (isSu_smul hd s))
  obtain ⟨t0, ht0, hsm⟩ := Metric.eventually_nhds_iff.1 (eventually_small (n := n) ‖d‖)
  have := subdivide (fun s => g (P s * U)) (L * ‖d‖) (L * (8 * ‖d‖ ^ 2)) t0 ht0 (by
    intro s t _ ht htt _
    set R := P (s + t) * (P s)ᴴ with hR
    have hRsu : IsSU R := isSU_mul (hPsu _) (isSU_conjT (hPsu _))
    have hRP : R * P s = P (s + t) := by
      rw [hR, Matrix.mul_assoc, (hPsu s).1, Matrix.mul_one]
    have hR1 : ‖R - 1‖ ≤ ‖d‖ * t := by
      have e : R - 1 = (P (s + t) - P s) * (P s)ᴴ := by
        rw [Matrix.sub_mul, mul_eq_one_comm.1 (hPsu s).1, hR]
      rw [e, norm_unitary_right (isSU_conjT (hPsu s))]
      have h := exp_perturb (a + s • d) (t • d) (isSu_add ha (isSu_smul hd s)).1
        (isSu_smul hd t).1
      rw [norm_smul, Real.norm_of_nonneg ht, mul_comm] at h
      simpa [hP, add_smul, add_assoc] using h
    have hsmall : (Fintype.card n + 1 : ℝ) * ‖R - 1‖ ^ 2 < 4 := by
      have a1 := hsm (y := t) (by rwa [Real.dist_0_eq_abs, abs_of_nonneg ht])
      refine lt_of_le_of_lt ?_ a1
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR1 2) (by positivity)
    obtain ⟨X, hX, he, _, hX2⟩ := small_log R hRsu hsmall
    have h := hg (P s * U) (isSU_mul (hPsu s) hU) X hX
    rw [he, ← Matrix.mul_assoc, hRP] at h
    refine h.trans ?_
    have c := pow_le_pow_left₀ (norm_nonneg _) hR1 2
    have : ‖X‖ ≤ ‖d‖ * t + 8 * (‖d‖ * t) ^ 2 := by linarith
    exact (mul_le_mul_of_nonneg_left this hL).trans (le_of_eq (by ring)))
  simpa [hP] using this

/-- `exp a * exp b` is close to `exp (a + b)`. -/
theorem exp_mul_exp (a b : Matrix n n ℂ) (ha : IsSu a) (hb : IsSu b) (τ : ℝ)
    (h1 : ‖a‖ ≤ τ / 2) (h2 : ‖b‖ ≤ τ / 2) : ‖exp a * exp b - exp (a + b)‖ ≤ 4 * τ ^ 2 := by
  have e : exp a * exp b - exp (a + b)
      = (exp a - 1 - a) * exp b + a * (exp b - 1) + (exp b - 1 - b)
        - (exp (a + b) - 1 - (a + b)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have t1 : ‖(exp a - 1 - a) * exp b‖ ≤ 2 * ‖a‖ ^ 2 := by
    rw [norm_unitary_right (isSU_exp hb)]; exact exp_sub_one_sub_le a ha.1
  have t2 : ‖a * (exp b - 1)‖ ≤ ‖a‖ * ‖b‖ :=
    (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (exp_sub_one_le b hb.1) (norm_nonneg _))
  have t3 := exp_sub_one_sub_le b hb.1
  have t4 := exp_sub_one_sub_le (a + b) (isSu_add ha hb).1
  have t5 : ‖a + b‖ ≤ τ := (norm_add_le _ _).trans (by linarith)
  have na := norm_nonneg a
  have nb := norm_nonneg b
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have u := norm_add₃_le (a := (exp a - 1 - a) * exp b) (b := a * (exp b - 1))
    (c := exp b - 1 - b)
  have s1 := pow_le_pow_left₀ na h1 2
  have s2 := pow_le_pow_left₀ nb h2 2
  have s3 := pow_le_pow_left₀ (norm_nonneg _) t5 2
  have s4 := mul_le_mul h1 h2 nb (na.trans h1)
  nlinarith [sq_nonneg τ]

/-- Second order expansion of conjugation by `exp a`. -/
theorem ad_remainder (a A : Matrix n n ℂ) (ha : IsSu a) :
    ‖exp a * A * (exp a)ᴴ - A - (a * A - A * a)‖ ≤ 13 * ‖a‖ ^ 2 * ‖A‖ := by
  set k := ‖a‖ with hk
  have k0 : 0 ≤ k := norm_nonneg _
  have A0 := norm_nonneg A
  by_cases hk1 : k ≤ 1
  · set r := exp a - 1 - a with hr
    have rn : ‖r‖ ≤ 2 * k ^ 2 := exp_sub_one_sub_le a ha.1
    have rn' : ‖rᴴ‖ ≤ 2 * k ^ 2 := by rwa [frobenius_norm_conjTranspose]
    have eE : exp a = 1 + a + r := by rw [hr]; abel
    have eH : (exp a)ᴴ = 1 - a + rᴴ := by
      rw [eE, conjTranspose_add, conjTranspose_add, conjTranspose_one, ha.1, ← sub_eq_add_neg]
    have e : exp a * A * (exp a)ᴴ - A - (a * A - A * a)
        = A * rᴴ - a * A * a + a * A * rᴴ + r * A - r * A * a + r * A * rᴴ := by
      rw [eH, eE]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    have m3 : ∀ p q s : Matrix n n ℂ, ∀ x y z : ℝ, ‖p‖ ≤ x → ‖q‖ ≤ y → ‖s‖ ≤ z →
        ‖p * q * s‖ ≤ x * y * z := fun p q s x y z hp hq hs =>
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hp hq (norm_nonneg _) ((norm_nonneg _).trans hp))) hs (norm_nonneg _)
        (mul_nonneg ((norm_nonneg _).trans hp) ((norm_nonneg _).trans hq)))
    have m2 : ∀ p q : Matrix n n ℂ, ∀ x y : ℝ, ‖p‖ ≤ x → ‖q‖ ≤ y → ‖p * q‖ ≤ x * y :=
      fun p q x y hp hq =>
        (norm_mul_le _ _).trans (mul_le_mul hp hq (norm_nonneg _) ((norm_nonneg _).trans hp))
    have b1 := m2 A rᴴ _ _ le_rfl rn'
    have b2 := m3 a A a _ _ _ (le_of_eq hk.symm) le_rfl (le_of_eq hk.symm)
    have b3 := m3 a A rᴴ _ _ _ (le_of_eq hk.symm) le_rfl rn'
    have b4 := m2 r A _ _ rn le_rfl
    have b5 := m3 r A a _ _ _ rn le_rfl (le_of_eq hk.symm)
    have b6 := m3 r A rᴴ _ _ _ rn le_rfl rn'
    have tri : ‖A * rᴴ - a * A * a + a * A * rᴴ + r * A - r * A * a + r * A * rᴴ‖
        ≤ ‖A * rᴴ‖ + ‖a * A * a‖ + ‖a * A * rᴴ‖ + ‖r * A‖ + ‖r * A * a‖ + ‖r * A * rᴴ‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact norm_sub_le _ _
    rw [e]
    refine tri.trans ?_
    have k3 : k ^ 3 ≤ k ^ 2 := pow_le_pow_of_le_one k0 hk1 (by norm_num)
    have k4 : k ^ 4 ≤ k ^ 2 := pow_le_pow_of_le_one k0 hk1 (by norm_num)
    have c3 := mul_le_mul_of_nonneg_left k3 A0
    have c4 := mul_le_mul_of_nonneg_left k4 A0
    nlinarith
  · have h1 : 1 < k := not_le.1 hk1
    have u : IsSU (exp a) := isSU_exp ha
    have n1 : ‖exp a * A * (exp a)ᴴ‖ = ‖A‖ := norm_conj _ _ u.1
    have n2 : ‖a * A - A * a‖ ≤ 2 * k * ‖A‖ := by
      refine (norm_sub_le _ _).trans ?_
      have x := norm_mul_le a A
      have y := norm_mul_le A a
      rw [← hk] at x y
      linarith
    refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le (exp a * A * (exp a)ᴴ) A
    have kk : k ≤ k ^ 2 := by nlinarith
    have : 1 ≤ k ^ 2 := by linarith
    have c1 := mul_le_mul_of_nonneg_right this A0
    have c2 := mul_le_mul_of_nonneg_right kk A0
    nlinarith

end YM.Step

#print axioms YM.Step.lip_line
#print axioms YM.Step.ad_remainder
