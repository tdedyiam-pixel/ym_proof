import Mathlib

/-!
# First bricks of the `β < N²/48` route (see `SUN/ROUTE_N2_2026-12-08.md`)

* `casimir` : the curvature of `SU(N)`, written with matrix units.
* `midpoint_norm` : the exact length of the coupled displacement `(A + g A g*)/2`.
* `coupled_step` : `exp(h η h*) h² = h exp(η) h` for unitary `h`.
-/

open Matrix NormedSpace

namespace YM.Curv

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- squared Frobenius norm -/
noncomputable def fsq (A : Matrix n n ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (A i j)

theorem fsq_trace (A : Matrix n n ℂ) : (fsq A : ℂ) = trace (A * Aᴴ) := by
  unfold fsq trace
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj]

/-- **Casimir identity.** -/
theorem casimir (A : Matrix n n ℂ) :
    ∑ p, ∑ q, fsq (single p q (1 : ℂ) * A - A * single p q 1)
      = 2 * (Fintype.card n : ℝ) * fsq A - 2 * Complex.normSq (trace A) := by
  have one : ∀ p q : n, (fsq (single p q (1 : ℂ) * A - A * single p q 1) : ℂ)
      = (∑ j, A q j * star (A q j)) + (∑ i, A i p * star (A i p))
        - A q q * star (A p p) - A p p * star (A q q) := by
    intro p q
    rw [fsq_trace, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_single, star_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      trace_sub, trace_sub, trace_sub]
    have t1 : trace (single p q (1 : ℂ) * A * (Aᴴ * single q p 1))
        = ∑ j, A q j * star (A q j) := by
      rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        single_mul_single_same, mul_one, Matrix.mul_assoc, trace_single_mul, one_smul,
        Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [conjTranspose_apply]
    have t2 : trace (A * single p q (1 : ℂ) * (single q p 1 * Aᴴ))
        = ∑ i, A i p * star (A i p) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (single p q (1 : ℂ)),
        single_mul_single_same, mul_one, trace_mul_comm, Matrix.mul_assoc,
        trace_single_mul, one_smul, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [conjTranspose_apply, mul_comm]
    have t3 : trace (single p q (1 : ℂ) * A * (single q p 1 * Aᴴ))
        = A q q * star (A p p) := by
      rw [Matrix.mul_assoc, trace_single_mul, one_smul, ← Matrix.mul_assoc, Matrix.mul_apply,
        Finset.sum_eq_single p]
      · rw [mul_single_apply_same, mul_one, conjTranspose_apply]
      · intro b _ hb
        rw [mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
      · simp
    have t4 : trace (A * single p q (1 : ℂ) * (Aᴴ * single q p 1))
        = A p p * star (A q q) := by
      have c : trace (A * single p q (1 : ℂ) * (Aᴴ * single q p 1))
          = trace (single p q (1 : ℂ) * Aᴴ * (single q p 1 * A)) := by
        rw [Matrix.mul_assoc, trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [c, Matrix.mul_assoc, trace_single_mul, one_smul, ← Matrix.mul_assoc, Matrix.mul_apply,
        Finset.sum_eq_single p]
      · rw [mul_single_apply_same, mul_one, conjTranspose_apply, mul_comm]
      · intro b _ hb
        rw [mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
      · simp
    rw [t1, t2, t3, t4]
    ring
  have hF : (∑ i, ∑ j, A i j * star (A i j)) = (fsq A : ℂ) := by
    unfold fsq
    push_cast
    simp only [Complex.star_def, Complex.mul_conj]
  have htr : (∑ p, ∑ q, A q q * star (A p p)) = (Complex.normSq (trace A) : ℂ) := by
    rw [← Complex.mul_conj, ← Complex.star_def]
    unfold trace
    simp only [diag_apply, star_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
  have htr' : (∑ p, ∑ q, A p p * star (A q q)) = (Complex.normSq (trace A) : ℂ) := by
    rw [Finset.sum_comm]; exact htr
  have main : ((∑ p, ∑ q, fsq (single p q (1 : ℂ) * A - A * single p q 1) : ℝ) : ℂ)
      = ((2 * (Fintype.card n : ℝ) * fsq A - 2 * Complex.normSq (trace A) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_sum, one, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [htr, htr']
    have s1 : (∑ _p : n, ∑ q : n, ∑ j, A q j * star (A q j))
        = (Fintype.card n : ℂ) * (fsq A : ℂ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hF]
    have s2 : (∑ p : n, ∑ _q : n, ∑ i, A i p * star (A i p))
        = (Fintype.card n : ℂ) * (fsq A : ℂ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm, hF]
    rw [s1, s2]
    push_cast
    ring
  exact_mod_cast main

theorem fsq_conj (g A : Matrix n n ℂ) (hg : gᴴ * g = 1) : fsq (g * A * gᴴ) = fsq A := by
  have : (fsq (g * A * gᴴ) : ℂ) = (fsq A : ℂ) := by
    rw [fsq_trace, fsq_trace]
    have e : g * A * gᴴ * (g * A * gᴴ)ᴴ = g * (A * Aᴴ) * gᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc gᴴ g, hg, Matrix.one_mul]
    rw [e, trace_mul_cycle, hg, Matrix.one_mul]
  exact_mod_cast this

/-- **Exact contraction identity.** -/
theorem midpoint_norm (g A : Matrix n n ℂ) (hg : gᴴ * g = 1) :
    fsq ((2⁻¹ : ℂ) • (A + g * A * gᴴ)) = fsq A - fsq (g * A * gᴴ - A) / 4 := by
  have key : ∀ x y : ℂ, Complex.normSq (2⁻¹ * (x + y))
      = (Complex.normSq x + Complex.normSq y) / 2 - Complex.normSq (y - x) / 4 := by
    intro x y
    simp [Complex.normSq_apply]
    ring
  have h : fsq ((2⁻¹ : ℂ) • (A + g * A * gᴴ))
      = (fsq A + fsq (g * A * gᴴ)) / 2 - fsq (g * A * gᴴ - A) / 4 := by
    unfold fsq
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, key,
      Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  rw [h, fsq_conj g A hg]
  ring

/-- **The synchronous coupling step.** -/
theorem coupled_step (h η : Matrix n n ℂ) (hh : hᴴ * h = 1) :
    exp (h * η * hᴴ) * (h * h) = h * exp η * h := by
  have hh' : h * hᴴ = 1 := mul_eq_one_comm.1 hh
  let u : (Matrix n n ℂ)ˣ := ⟨h, hᴴ, hh', hh⟩
  have e : exp (h * η * hᴴ) = h * exp η * hᴴ := Matrix.exp_units_conj u η
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc hᴴ h h, hh, Matrix.one_mul]

end YM.Curv

#print axioms YM.Curv.casimir
#print axioms YM.Curv.midpoint_norm
#print axioms YM.Curv.coupled_step
