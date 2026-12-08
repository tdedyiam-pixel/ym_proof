import Mathlib

open InnerProductSpace

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_sq_split (P Q : H →L[ℝ] H)
    (hPQ : P + Q = 1)
    (hPs : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hPQ0 : ∀ x : H, P (Q x) = 0) (u : H) :
    ‖u‖ ^ 2 = ‖P u‖ ^ 2 + ‖Q u‖ ^ 2 := by
  have hx : ∀ x : H, P x + Q x = x := by
    intro x
    have h := congrArg (fun f : H →L[ℝ] H => f x) hPQ
    simpa using h
  have hort : ⟪P u, Q u⟫_ℝ = 0 := by
    rw [hPs, hPQ0, inner_zero_right]
  have h := norm_add_sq_real (P u) (Q u)
  rw [hx u, hort] at h
  linarith

theorem schur_block_inequality
    (P Q T : H →L[ℝ] H)
    (hPQ : P + Q = 1)
    (hPs : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hQs : ∀ x y : H, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ)
    (hPQ0 : ∀ x : H, P (Q x) = 0)
    (hTs : ∀ x y : H, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {a b c lam : ℝ}
    (hb : ‖P.comp (T.comp P)‖ ≤ b)
    (ha : ‖Q.comp (T.comp Q)‖ ≤ a)
    (hc : ‖Q.comp (T.comp P)‖ ≤ c)
    (u : H) (hu : T u = lam • u) :
    lam * (‖P u‖ ^ 2 + ‖Q u‖ ^ 2)
      ≤ b * ‖P u‖ ^ 2 + 2 * c * ‖P u‖ * ‖Q u‖ + a * ‖Q u‖ ^ 2 := by
  have hx : ∀ x : H, P x + Q x = x := by
    intro x
    have h := congrArg (fun f : H →L[ℝ] H => f x) hPQ
    simpa using h
  have hQz : ∀ z : H, Q z = z - P z := fun z => eq_sub_of_add_eq' (hx z)
  have hPP : ∀ x : H, P (P x) = P x := by
    intro x
    have h1 : P (P x + Q x) = P (P x) + P (Q x) := map_add P _ _
    rw [hx x, hPQ0 x, add_zero] at h1
    exact h1.symm
  have hQP : ∀ x : H, Q (P x) = 0 := by
    intro x
    rw [hQz, hPP, sub_self]
  have hQQ : ∀ x : H, Q (Q x) = Q x := by
    intro x
    have h1 : Q (P x + Q x) = Q (P x) + Q (Q x) := map_add Q _ _
    rw [hx x, hQP x, zero_add] at h1
    exact h1.symm
  have hn : ‖u‖ ^ 2 = ‖P u‖ ^ 2 + ‖Q u‖ ^ 2 := norm_sq_split P Q hPQ hPs hPQ0 u
  have hTu : ⟪T u, u⟫_ℝ = lam * ‖u‖ ^ 2 := by
    rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hexp : ⟪T u, u⟫_ℝ = ⟪T (P u), P u⟫_ℝ + ⟪T (P u), Q u⟫_ℝ
      + ⟪T (Q u), P u⟫_ℝ + ⟪T (Q u), Q u⟫_ℝ := by
    have e : T u = T (P u) + T (Q u) := by
      rw [← T.map_add, hx u]
    calc ⟪T u, u⟫_ℝ = ⟪T (P u) + T (Q u), P u + Q u⟫_ℝ := by rw [← e, hx u]
      _ = _ := by
        simp only [inner_add_left, inner_add_right]
        ring
  have h1 : ⟪T (P u), P u⟫_ℝ ≤ b * ‖P u‖ ^ 2 := by
    have e1 : ⟪T (P u), P u⟫_ℝ = ⟪P (T (P u)), P u⟫_ℝ := by
      rw [hPs, hPP]
    have e2 : ‖P (T (P u))‖ ≤ b * ‖P u‖ := by
      have h := (P.comp (T.comp P)).le_opNorm (P u)
      have e : (P.comp (T.comp P)) (P u) = P (T (P u)) := by
        show P (T (P (P u))) = P (T (P u))
        rw [hPP u]
      rw [e] at h
      exact h.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    calc ⟪T (P u), P u⟫_ℝ = ⟪P (T (P u)), P u⟫_ℝ := e1
      _ ≤ ‖P (T (P u))‖ * ‖P u‖ := real_inner_le_norm _ _
      _ ≤ (b * ‖P u‖) * ‖P u‖ := mul_le_mul_of_nonneg_right e2 (norm_nonneg _)
      _ = b * ‖P u‖ ^ 2 := by ring
  have h2 : ⟪T (Q u), Q u⟫_ℝ ≤ a * ‖Q u‖ ^ 2 := by
    have e1 : ⟪T (Q u), Q u⟫_ℝ = ⟪Q (T (Q u)), Q u⟫_ℝ := by
      rw [hQs, hQQ]
    have e2 : ‖Q (T (Q u))‖ ≤ a * ‖Q u‖ := by
      have h := (Q.comp (T.comp Q)).le_opNorm (Q u)
      have e : (Q.comp (T.comp Q)) (Q u) = Q (T (Q u)) := by
        show Q (T (Q (Q u))) = Q (T (Q u))
        rw [hQQ u]
      rw [e] at h
      exact h.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    calc ⟪T (Q u), Q u⟫_ℝ = ⟪Q (T (Q u)), Q u⟫_ℝ := e1
      _ ≤ ‖Q (T (Q u))‖ * ‖Q u‖ := real_inner_le_norm _ _
      _ ≤ (a * ‖Q u‖) * ‖Q u‖ := mul_le_mul_of_nonneg_right e2 (norm_nonneg _)
      _ = a * ‖Q u‖ ^ 2 := by ring
  have h3 : ⟪T (P u), Q u⟫_ℝ ≤ c * ‖P u‖ * ‖Q u‖ := by
    have e1 : ⟪T (P u), Q u⟫_ℝ = ⟪Q (T (P u)), Q u⟫_ℝ := by
      rw [hQs, hQQ]
    have e2 : ‖Q (T (P u))‖ ≤ c * ‖P u‖ := by
      have h := (Q.comp (T.comp P)).le_opNorm (P u)
      have e : (Q.comp (T.comp P)) (P u) = Q (T (P u)) := by
        show Q (T (P (P u))) = Q (T (P u))
        rw [hPP u]
      rw [e] at h
      exact h.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    calc ⟪T (P u), Q u⟫_ℝ = ⟪Q (T (P u)), Q u⟫_ℝ := e1
      _ ≤ ‖Q (T (P u))‖ * ‖Q u‖ := real_inner_le_norm _ _
      _ ≤ (c * ‖P u‖) * ‖Q u‖ := mul_le_mul_of_nonneg_right e2 (norm_nonneg _)
  have h4 : ⟪T (Q u), P u⟫_ℝ = ⟪T (P u), Q u⟫_ℝ := by
    rw [hTs]
    exact real_inner_comm _ _
  have hsum : lam * ‖u‖ ^ 2
      ≤ b * ‖P u‖ ^ 2 + 2 * c * ‖P u‖ * ‖Q u‖ + a * ‖Q u‖ ^ 2 := by
    rw [← hTu, hexp]
    linarith [h1, h2, h3, h4]
  rw [hn] at hsum
  exact hsum

theorem hSchur_of_operators
    (P Q T : H →L[ℝ] H)
    (hPQ : P + Q = 1)
    (hPs : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hQs : ∀ x y : H, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ)
    (hPQ0 : ∀ x : H, P (Q x) = 0)
    (hTs : ∀ x y : H, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {a b c m : ℝ}
    (hb : ‖P.comp (T.comp P)‖ ≤ b)
    (ha : ‖Q.comp (T.comp Q)‖ ≤ a)
    (hc : ‖Q.comp (T.comp P)‖ ≤ c)
    (u : H) (hu0 : u ≠ 0) (hu : T u = Real.exp (-m) • u) :
    ∃ x y : ℝ, 0 < x ^ 2 + y ^ 2 ∧
      Real.exp (-m) * (x ^ 2 + y ^ 2) ≤ b * x ^ 2 + 2 * c * x * y + a * y ^ 2 := by
  refine ⟨‖P u‖, ‖Q u‖, ?_, schur_block_inequality P Q T hPQ hPs hQs hPQ0 hTs hb ha hc u hu⟩
  rw [← norm_sq_split P Q hPQ hPs hPQ0 u]
  exact pow_pos (norm_pos_iff.mpr hu0) 2

end

theorem rp_block_bound {a b c x y lam : ℝ} (ha : 0 < a)
    (hc2 : c ^ 2 ≤ a * b) (hxy : 0 < x ^ 2 + y ^ 2)
    (hq : lam * (x ^ 2 + y ^ 2) ≤ b * x ^ 2 + 2 * c * x * y + a * y ^ 2) :
    lam ≤ a + b := by
  have key : 0 ≤ a * x ^ 2 + b * y ^ 2 - 2 * c * x * y := by
    have h1 : 0 ≤ a * (a * x ^ 2 + b * y ^ 2 - 2 * c * x * y) := by
      nlinarith [sq_nonneg (a * x - c * y), mul_nonneg (sub_nonneg.2 hc2) (sq_nonneg y)]
    by_contra hneg
    push Not at hneg
    nlinarith [mul_pos ha (neg_pos.mpr hneg)]
  have h2 : lam * (x ^ 2 + y ^ 2) ≤ (a + b) * (x ^ 2 + y ^ 2) := by
    nlinarith [key]
  exact le_of_mul_le_mul_right h2 hxy

theorem gap_of_rp_blocks {a b c x y m η : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc2 : c ^ 2 ≤ a * b) (hab : a + b ≤ 1 - η) (hxy : 0 < x ^ 2 + y ^ 2)
    (hq : Real.exp (-m) * (x ^ 2 + y ^ 2) ≤ b * x ^ 2 + 2 * c * x * y + a * y ^ 2) :
    η ≤ m := by
  have _ := hb
  have h := rp_block_bound ha hc2 hxy hq
  have h2 : Real.exp (-m) ≤ Real.exp (-η) := by
    calc Real.exp (-m) ≤ a + b := h
      _ ≤ 1 - η := hab
      _ ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have := Real.exp_le_exp.mp h2
  linarith
