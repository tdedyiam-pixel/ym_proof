import Mathlib

open InnerProductSpace

namespace YM3
namespace Moment

/-! # Task C, step C5 : moment inequality for a positive self-adjoint operator

If `A` is positive self-adjoint on a real inner product space and
`⟪g, A^t g⟫ ≤ K (2/3)^t` for all `t ≥ 1`, then `⟪g, A g⟫ ≤ (2/3) ‖g‖²`. -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem selfadj_pow (A : H →L[ℝ] H) (hsa : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (p : ℕ) :
    ∀ x y, ⟪(A ^ p) x, y⟫_ℝ = ⟪x, (A ^ p) y⟫_ℝ := by
  induction p with
  | zero => intro x y; simp
  | succ p ih =>
    intro x y
    have e : ∀ z, (A ^ (p + 1)) z = A ((A ^ p) z) := fun z => by
      rw [pow_succ', ContinuousLinearMap.mul_apply]
    have e' : ∀ z, (A ^ (p + 1)) z = (A ^ p) (A z) := fun z => by
      rw [pow_succ, ContinuousLinearMap.mul_apply]
    rw [e x, hsa, ih, e' y]

/-- Cauchy–Schwarz for the moments `b_p = ⟪g, A^p g⟫`: `b_p² ≤ b_0 b_{2p}`. -/
theorem moment_cs (A : H →L[ℝ] H) (hsa : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (g : H) (p : ℕ) :
    ⟪g, (A ^ p) g⟫_ℝ ^ 2 ≤ ‖g‖ ^ 2 * ⟪g, (A ^ (p + p)) g⟫_ℝ := by
  have h := real_inner_mul_inner_self_le g ((A ^ p) g)
  have e : ⟪(A ^ p) g, (A ^ p) g⟫_ℝ = ⟪g, (A ^ (p + p)) g⟫_ℝ := by
    rw [selfadj_pow A hsa p g ((A ^ p) g), pow_add, ContinuousLinearMap.mul_apply]
  rw [e, real_inner_self_eq_norm_sq] at h
  rw [sq]
  exact h

/-- **C5** -/
theorem moment_gap (A : H →L[ℝ] H) (hsa : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) (g : H) {K : ℝ}
    (hK : ∀ t : ℕ, 1 ≤ t → ⟪g, (A ^ t) g⟫_ℝ ≤ K * (2 / 3) ^ t) :
    ⟪g, A g⟫_ℝ ≤ (2 / 3) * ‖g‖ ^ 2 := by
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
  -- (3/2 r)^(2^n) ≤ K / ‖g‖²
  have hbound : ∀ n : ℕ, (r * (3 / 2)) ^ (2 ^ n) ≤ K / ‖g‖ ^ 2 := by
    intro n
    have hK' := hK (2 ^ n) (Nat.one_le_two_pow)
    have h0 : ⟪g, (A ^ (2 ^ n)) g⟫_ℝ / ‖g‖ ^ 2 ≤ K * (2 / 3) ^ (2 ^ n) / ‖g‖ ^ 2 := by
      first
        | exact div_le_div_of_nonneg_right hK' hb0.le
        | exact (div_le_div_iff_of_pos_right hb0).2 hK'
        | (gcongr)
    have h1 := (hind n).trans h0
    have h2 : (r * (3 / 2)) ^ (2 ^ n) = r ^ (2 ^ n) * (3 / 2) ^ (2 ^ n) := mul_pow _ _ _
    rw [h2]
    calc r ^ (2 ^ n) * (3 / 2) ^ (2 ^ n)
        ≤ (K * (2 / 3) ^ (2 ^ n) / ‖g‖ ^ 2) * (3 / 2) ^ (2 ^ n) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = K / ‖g‖ ^ 2 := by
          have : (2 / 3 : ℝ) ^ (2 ^ n) * (3 / 2) ^ (2 ^ n) = 1 := by
            rw [← mul_pow]; norm_num
          calc K * (2 / 3) ^ (2 ^ n) / ‖g‖ ^ 2 * (3 / 2) ^ (2 ^ n)
              = K / ‖g‖ ^ 2 * ((2 / 3) ^ (2 ^ n) * (3 / 2) ^ (2 ^ n)) := by ring
            _ = K / ‖g‖ ^ 2 := by rw [this, mul_one]
  have hρ : r * (3 / 2) ≤ 1 := by
    by_contra hcon
    have hρ1 : 1 < r * (3 / 2) := lt_of_not_ge hcon
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K / ‖g‖ ^ 2) hρ1
    have hn2 : n ≤ 2 ^ n := by
      first
        | exact (Nat.lt_two_pow_self).le
        | exact (Nat.lt_two_pow n).le
        | exact (Nat.lt_pow_self (by norm_num)).le
    have := pow_le_pow_right₀ hρ1.le hn2
    have := hbound n
    linarith
  have hr1 : r ≤ 2 / 3 := by linarith
  rw [hr, div_le_iff₀ hb0] at hr1
  linarith

end Moment
end YM3

#print axioms YM3.Moment.moment_gap
