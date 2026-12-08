import Mathlib

open InnerProductSpace

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem hTs_of_factor (T K : H →L[ℝ] H)
    (hT : ∀ x y : H, ⟪T x, y⟫_ℝ = ⟪K x, K y⟫_ℝ) :
    ∀ x y : H, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := by
  intro x y
  calc ⟪T x, y⟫_ℝ = ⟪K x, K y⟫_ℝ := hT x y
    _ = ⟪K y, K x⟫_ℝ := (real_inner_comm _ _).symm
    _ = ⟪T y, x⟫_ℝ := (hT y x).symm
    _ = ⟪x, T y⟫_ℝ := real_inner_comm x (T y)

theorem T_nonneg_of_factor (T K : H →L[ℝ] H)
    (hT : ∀ x y : H, ⟪T x, y⟫_ℝ = ⟪K x, K y⟫_ℝ) (x : H) : 0 ≤ ⟪T x, x⟫_ℝ := by
  rw [hT, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem cs_T (T K : H →L[ℝ] H)
    (hT : ∀ x y : H, ⟪T x, y⟫_ℝ = ⟪K x, K y⟫_ℝ) (u v : H) :
    ⟪T u, v⟫_ℝ ^ 2 ≤ ⟪T u, u⟫_ℝ * ⟪T v, v⟫_ℝ := by
  have h := real_inner_mul_inner_self_le (K u) (K v)
  rw [hT u v, hT u u, hT v v]
  nlinarith [h]

theorem quad_le (R T : H →L[ℝ] H)
    (hRs : ∀ x y : H, ⟪R x, y⟫_ℝ = ⟪x, R y⟫_ℝ) (x : H) :
    ⟪T (R x), R x⟫_ℝ ≤ ‖R.comp (T.comp R)‖ * ‖x‖ ^ 2 := by
  have e1 : ⟪T (R x), R x⟫_ℝ = ⟪R (T (R x)), x⟫_ℝ := by rw [hRs]
  calc ⟪T (R x), R x⟫_ℝ = ⟪R (T (R x)), x⟫_ℝ := e1
    _ ≤ ‖R (T (R x))‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ (‖R.comp (T.comp R)‖ * ‖x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right ((R.comp (T.comp R)).le_opNorm x) (norm_nonneg _)
    _ = ‖R.comp (T.comp R)‖ * ‖x‖ ^ 2 := by ring

theorem cross_block_bound (P Q T K : H →L[ℝ] H)
    (hPQ : P + Q = 1)
    (hPs : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hQs : ∀ x y : H, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ)
    (hPQ0 : ∀ x : H, P (Q x) = 0)
    (hT : ∀ x y : H, ⟪T x, y⟫_ℝ = ⟪K x, K y⟫_ℝ) :
    ‖Q.comp (T.comp P)‖ ^ 2 ≤ ‖Q.comp (T.comp Q)‖ * ‖P.comp (T.comp P)‖ := by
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
  have ha0 : 0 ≤ ‖Q.comp (T.comp Q)‖ := norm_nonneg _
  have hb0 : 0 ≤ ‖P.comp (T.comp P)‖ := norm_nonneg _
  have hs0 : 0 ≤ Real.sqrt (‖Q.comp (T.comp Q)‖ * ‖P.comp (T.comp P)‖) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (‖Q.comp (T.comp Q)‖ * ‖P.comp (T.comp P)‖) ^ 2
      = ‖Q.comp (T.comp Q)‖ * ‖P.comp (T.comp P)‖ := Real.sq_sqrt (mul_nonneg ha0 hb0)
  have key : ∀ x : H, ‖Q (T (P x))‖
      ≤ Real.sqrt (‖Q.comp (T.comp Q)‖ * ‖P.comp (T.comp P)‖) * ‖x‖ := by
    intro x
    have hQw : Q (Q (T (P x))) = Q (T (P x)) := hQQ _
    have hw2 : ‖Q (T (P x))‖ ^ 2 = ⟪T (P x), Q (T (P x))⟫_ℝ := by
      calc ‖Q (T (P x))‖ ^ 2 = ⟪Q (T (P x)), Q (T (P x))⟫_ℝ :=
            (real_inner_self_eq_norm_sq _).symm
        _ = ⟪T (P x), Q (Q (T (P x)))⟫_ℝ := by rw [hQs]
        _ = ⟪T (P x), Q (T (P x))⟫_ℝ := by rw [hQw]
    have hcs := cs_T T K hT (P x) (Q (T (P x)))
    have hX : ⟪T (P x), P x⟫_ℝ ≤ ‖P.comp (T.comp P)‖ * ‖x‖ ^ 2 := quad_le P T hPs x
    have hY : ⟪T (Q (T (P x))), Q (T (P x))⟫_ℝ
        ≤ ‖Q.comp (T.comp Q)‖ * ‖Q (T (P x))‖ ^ 2 := by
      have h := quad_le Q T hQs (Q (T (P x)))
      rw [hQw] at h
      exact h
    have hX0 : 0 ≤ ⟪T (P x), P x⟫_ℝ := T_nonneg_of_factor T K hT _
    have hY0 : 0 ≤ ⟪T (Q (T (P x))), Q (T (P x))⟫_ℝ := T_nonneg_of_factor T K hT _
    have hXY : ⟪T (P x), P x⟫_ℝ * ⟪T (Q (T (P x))), Q (T (P x))⟫_ℝ
        ≤ (‖P.comp (T.comp P)‖ * ‖x‖ ^ 2) * (‖Q.comp (T.comp Q)‖ * ‖Q (T (P x))‖ ^ 2) :=
      mul_le_mul hX hY hY0 (mul_nonneg hb0 (sq_nonneg _))
    have h4 : (‖Q (T (P x))‖ ^ 2) ^ 2
        ≤ (‖P.comp (T.comp P)‖ * ‖x‖ ^ 2) * (‖Q.comp (T.comp Q)‖ * ‖Q (T (P x))‖ ^ 2) := by
      nth_rw 1 [hw2]
      exact hcs.trans hXY
    have hsq2 : ‖Q (T (P x))‖ ^ 2
        ≤ ‖Q.comp (T.comp Q)‖ * ‖P.comp (T.comp P)‖ * ‖x‖ ^ 2 := by
      by_cases hn : ‖Q (T (P x))‖ ^ 2 = 0
      · rw [hn]; positivity
      · have hpos : 0 < ‖Q (T (P x))‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn)
        by_contra hlt
        push Not at hlt
        nlinarith [mul_lt_mul_of_pos_right hlt hpos]
    by_contra hgt
    push Not at hgt
    have hs : 0 ≤ Real.sqrt (‖Q.comp (T.comp Q)‖ * ‖P.comp (T.comp P)‖) * ‖x‖ :=
      mul_nonneg hs0 (norm_nonneg _)
    nlinarith [mul_self_lt_mul_self hs hgt, hsq, sq_nonneg ‖x‖]
  have hop : ‖Q.comp (T.comp P)‖ ≤ Real.sqrt (‖Q.comp (T.comp Q)‖ * ‖P.comp (T.comp P)‖) :=
    ContinuousLinearMap.opNorm_le_bound _ hs0 (fun x => key x)
  calc ‖Q.comp (T.comp P)‖ ^ 2
      ≤ Real.sqrt (‖Q.comp (T.comp Q)‖ * ‖P.comp (T.comp P)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = ‖Q.comp (T.comp Q)‖ * ‖P.comp (T.comp P)‖ := hsq

end