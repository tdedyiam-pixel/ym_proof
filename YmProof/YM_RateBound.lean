import Mathlib

theorem rate_bound (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1/11) :
    9 * β * Real.sqrt (Real.cosh (6 * β)) ≤ 9/10 := by
  have hx : (6 * β) ^ 2 / 2 ≤ 18/121 := by nlinarith
  have hy : (6 * β) ^ 2 / 2 < 1 := by linarith
  have hc : Real.cosh (6 * β) ≤ 121/100 := by
    refine (Real.cosh_le_exp_half_sq _).trans ?_
    refine (Real.exp_bound_div_one_sub_of_interval (by positivity) hy).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hs : Real.sqrt (Real.cosh (6 * β)) ≤ 11/10 := by
    rw [Real.sqrt_le_left (by norm_num)]
    exact hc.trans (by norm_num)
  calc 9 * β * Real.sqrt (Real.cosh (6 * β))
      ≤ 9 * (1/11) * (11/10) :=
        mul_le_mul (by linarith) hs (Real.sqrt_nonneg _) (by norm_num)
    _ = 9/10 := by norm_num

#print axioms rate_bound
