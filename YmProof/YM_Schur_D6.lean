import Mathlib

/-!
# YM_Schur_D6.lean

STATUS: NOT COMPILED. No Lean toolchain was available in the session that produced this file
(installation was blocked), so none of the proofs below has been checked by Lean. Lemma names
(for example `div_le_iff₀`, `lowerSemicontinuous_ciSup`) and tactic steps may need adjustment
for the Mathlib version in use. The file contains no `sorry` and no `axiom`.

What is and is not formalized:
* Formalized (real-number analysis): the Schur-type block inequalities, a compactness lemma
  (`crossover_uniform_gap`), continuity of a supremum of equicontinuous functions, and log-Lipschitz
  propagation of a positive gap.
* NOT formalized, taken as hypotheses of `crossover_uniform_gap_D6` / `_D2`:
  - `hSchur`: existence of a top eigenvector u with x = |P u|, y = |Q u| and the 2x2 block inequality
    (operator theory, 5.16.2);
  - `hsep`   : UV/IR separation  a <= b - eps0;
  - `hb`     : IR bound  b <= 1 - eta;
  - `hc`     : cross-term bound  c^2 <= (1/2) eps0 (1 - eta - b).
  None of these is proved for the Yang-Mills measure. In particular hsep, hb, hc are exactly the
  statements (UV), (IR), (X) that remain open. The measurements in the research note give at most
  numerical evidence about them, and the single-observable estimates there are not operator-norm bounds.
-/

open Set Filter Topology

/-- Lemma U: a supremum of continuous decay ratios is lower semicontinuous,
    so the gap m = -log (sup r) is only upper semicontinuous. -/
theorem decay_lowerSemicontinuous (r : ℝ → ℕ → ℝ)
    (hr : ∀ t, Continuous fun β => r β t) (hle : ∀ β t, r β t ≤ 1) :
    LowerSemicontinuous fun β => ⨆ t, r β t :=
  lowerSemicontinuous_ciSup (f := fun t β => r β t)
    (fun β => ⟨1, by rintro _ ⟨t, rfl⟩; exact hle β t⟩)
    (fun t => (hr t).lowerSemicontinuous)

/-- A finite family of positive numbers has a positive lower bound. -/
theorem finite_pos_lower_bound (t : Finset ℝ) (g : ℝ → ℝ)
    (hg : ∀ x ∈ t, 0 < g x) : ∃ c > 0, ∀ x ∈ t, c ≤ g x := by
  classical
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact ⟨1, one_pos, by simp⟩
  · have himg : (t.image g).Nonempty := ht.image g
    refine ⟨(t.image g).min' himg, ?_, ?_⟩
    · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (Finset.min'_mem _ himg)
      rw [← hxe]
      exact hg x hx
    · intro x hx
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem g hx)

/-- Lemma W: a finite-size criterion that is an open condition in β,
    verified at every point of a compact window K, gives one uniform gap bound. -/
theorem crossover_uniform_gap
    (K : Set ℝ) (hK : IsCompact K) (m : ℝ → ℝ)
    (D : ℕ → ℝ → ℝ) (hD : ∀ ℓ, Continuous (D ℓ))
    (gapLB : ℕ → ℝ → ℝ) (hpos : ∀ ℓ δ, 0 < δ → 0 < gapLB ℓ δ)
    (hgap : ∀ ℓ δ β, 0 < δ → D ℓ β ≤ 1 - δ → gapLB ℓ δ ≤ m β)
    (hDS : ∀ β ∈ K, ∃ ℓ, D ℓ β < 1) :
    ∃ c > 0, ∀ β ∈ K, c ≤ m β := by
  classical
  have hch : ∀ β : ℝ, ∃ ℓ : ℕ, ∃ δ : ℝ, β ∈ K → (0 < δ ∧ D ℓ β < 1 - δ) := by
    intro β
    by_cases hβ : β ∈ K
    · obtain ⟨ℓ, hℓ⟩ := hDS β hβ
      exact ⟨ℓ, (1 - D ℓ β) / 2, fun _ => ⟨by linarith, by linarith⟩⟩
    · exact ⟨0, 1, fun h => absurd h hβ⟩
  choose ℓ δ hℓδ using hch
  have hUopen : ∀ β : ℝ, IsOpen {β' | D (ℓ β) β' < 1 - δ β} := fun β =>
    isOpen_lt (hD (ℓ β)) continuous_const
  have hUnhds : ∀ β ∈ K, {β' | D (ℓ β) β' < 1 - δ β} ∈ 𝓝 β := fun β hβ =>
    (hUopen β).mem_nhds (hℓδ β hβ).2
  obtain ⟨t, htK, hcover⟩ :=
    hK.elim_nhds_subcover (fun β => {β' | D (ℓ β) β' < 1 - δ β}) hUnhds
  obtain ⟨c, hc, hct⟩ := finite_pos_lower_bound t
    (fun β => gapLB (ℓ β) (δ β)) (fun β hβ => hpos _ _ (hℓδ β (htK β hβ)).1)
  refine ⟨c, hc, fun β hβ => ?_⟩
  have hmem := hcover hβ
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨x, hx, hβx⟩ := hmem
  have hβx' : D (ℓ x) β < 1 - δ x := hβx
  exact (hct x hx).trans (hgap (ℓ x) (δ x) β (hℓδ x (htK x hx)).1 (le_of_lt hβx'))

/-- Schur step: from the 2x2 block quadratic form to a bound on the top eigenvalue. -/
theorem block_bound {a b c δ x y lam : ℝ}
    (ha : a ≤ 1 - δ) (hb : b ≤ 1 - δ) (hc0 : 0 ≤ c) (hc : c ≤ δ / 2)
    (hxy : 0 < x ^ 2 + y ^ 2)
    (hq : lam * (x ^ 2 + y ^ 2) ≤ b * x ^ 2 + 2 * c * x * y + a * y ^ 2) :
    lam ≤ 1 - δ / 2 := by
  have h1 : c ≤ 1 - δ / 2 - b := by linarith
  have h2 : c ≤ 1 - δ / 2 - a := by linarith
  have key : lam * (x ^ 2 + y ^ 2) ≤ (1 - δ / 2) * (x ^ 2 + y ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg x),
               mul_le_mul_of_nonneg_right h2 (sq_nonneg y),
               mul_nonneg hc0 (sq_nonneg (x - y))]
  exact le_of_mul_le_mul_right key hxy

/-- Sharp form: lam ≤ b + c^2 / (b - a) when a < b. -/
theorem schur_sharp {a b c x y lam : ℝ} (hab : a < b)
    (hxy : 0 < x ^ 2 + y ^ 2)
    (hq : lam * (x ^ 2 + y ^ 2) ≤ b * x ^ 2 + 2 * c * x * y + a * y ^ 2) :
    lam ≤ b + c ^ 2 / (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have e : c ^ 2 / (b - a) * x ^ 2 + (b - a + c ^ 2 / (b - a)) * y ^ 2 - 2 * c * x * y
      = (c * x - (b - a) * y) ^ 2 / (b - a) + c ^ 2 / (b - a) * y ^ 2 := by
    field_simp
    ring
  have h2 : 0 ≤ (c * x - (b - a) * y) ^ 2 / (b - a) := div_nonneg (sq_nonneg _) hba.le
  have h3 : 0 ≤ c ^ 2 / (b - a) * y ^ 2 := by positivity
  have key : lam * (x ^ 2 + y ^ 2) ≤ (b + c ^ 2 / (b - a)) * (x ^ 2 + y ^ 2) := by
    nlinarith [e, h2, h3]
  exact le_of_mul_le_mul_right key hxy

/-- From lam = exp(-g) ≤ 1 - δ/2 to g ≥ δ/2. -/
theorem gap_of_blocks {g a b c δ x y : ℝ}
    (ha : a ≤ 1 - δ) (hb : b ≤ 1 - δ) (hc0 : 0 ≤ c) (hc : c ≤ δ / 2)
    (hxy : 0 < x ^ 2 + y ^ 2)
    (hq : Real.exp (-g) * (x ^ 2 + y ^ 2) ≤ b * x ^ 2 + 2 * c * x * y + a * y ^ 2) :
    δ / 2 ≤ g := by
  have hlam := block_bound ha hb hc0 hc hxy hq
  have hl : Real.log (Real.exp (-g)) ≤ Real.exp (-g) - 1 :=
    Real.log_le_sub_one_of_pos (Real.exp_pos _)
  rw [Real.log_exp] at hl
  linarith

/-- Equicontinuity plus a uniform upper bound makes the supremum continuous. -/
theorem continuous_iSup_of_equicont {ι : Type*} [Nonempty ι] (f : ι → ℝ → ℝ) (M : ℝ)
    (hM : ∀ i x, f i x ≤ M)
    (hEq : ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ i y, |y - x| < δ → |f i y - f i x| < ε) :
    Continuous (fun x => ⨆ i, f i x) := by
  have hbdd : ∀ x, BddAbove (Set.range fun i => f i x) :=
    fun x => ⟨M, by rintro _ ⟨i, rfl⟩; exact hM i x⟩
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, h⟩ := hEq x (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hy' : |y - x| < δ := by simpa [Real.dist_eq] using hy
  have hi : ∀ i, |f i y - f i x| < ε / 2 := fun i => h i y hy'
  have h1 : (⨆ i, f i y) ≤ (⨆ i, f i x) + ε / 2 :=
    ciSup_le (fun i => by
      have h' := (abs_lt.mp (hi i)).2
      have h'' := le_ciSup (hbdd x) i
      linarith)
  have h2 : (⨆ i, f i x) ≤ (⨆ i, f i y) + ε / 2 :=
    ciSup_le (fun i => by
      have h' := (abs_lt.mp (hi i)).1
      have h'' := le_ciSup (hbdd y) i
      linarith)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Log-Lipschitz propagation of a positive gap (the integrated form of hypothesis (G)). -/
theorem gap_propagate (m : ℝ → ℝ) (C β0 β : ℝ) (hm0 : 0 < m β0) (hm : 0 < m β)
    (hL : |Real.log (m β) - Real.log (m β0)| ≤ C * |β - β0|) :
    m β0 * Real.exp (-(C * |β - β0|)) ≤ m β := by
  have h := (abs_le.mp hL).1
  have h2 : Real.exp (Real.log (m β0) + -(C * |β - β0|)) ≤ Real.exp (Real.log (m β)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_add, Real.exp_log hm0, Real.exp_log hm] at h2
  exact h2

/-- Candidate D, corrected. a, b, c are the block norms at depth n, coupling β, volume index L.
    mm β L is the true gap. -/
theorem crossover_uniform_gap_D2
    (K : Set ℝ) (hK : IsCompact K)
    (a b c : ℕ → ℝ → ℕ → ℝ) (mm : ℝ → ℕ → ℝ)
    (hbdd : ∀ n β L, max (a n β L) (b n β L) ≤ 1)
    (hEq : ∀ n x, ∀ ε > 0, ∃ δ > 0, ∀ L y, |y - x| < δ →
      |max (a n y L) (b n y L) - max (a n x L) (b n x L)| < ε)
    (hSchur : ∀ n β L, ∃ x y : ℝ, 0 < x ^ 2 + y ^ 2 ∧
      Real.exp (-(mm β L)) * (x ^ 2 + y ^ 2) ≤
        b n β L * x ^ 2 + 2 * c n β L * x * y + a n β L * y ^ 2)
    (hX : ∀ n (δ β : ℝ), 0 < δ → (⨆ L, max (a n β L) (b n β L)) ≤ 1 - δ →
      ∀ L, 0 ≤ c n β L ∧ c n β L ≤ δ / 2)
    (hcontr : ∀ β ∈ K, ∃ n, (⨆ L, max (a n β L) (b n β L)) < 1) :
    ∃ c0 > 0, ∀ β ∈ K, c0 ≤ ⨅ L, mm β L := by
  have hD : ∀ (n : ℕ) (δ β : ℝ), 0 < δ → (⨆ L, max (a n β L) (b n β L)) ≤ 1 - δ →
      δ / 2 ≤ ⨅ L, mm β L := by
    intro n δ β hδ hρ
    apply le_ciInf
    intro L
    have hb' : BddAbove (Set.range fun L => max (a n β L) (b n β L)) :=
      ⟨1, by rintro _ ⟨L', rfl⟩; exact hbdd n β L'⟩
    have hle : max (a n β L) (b n β L) ≤ 1 - δ := (le_ciSup hb' L).trans hρ
    obtain ⟨hc0, hc⟩ := hX n δ β hδ hρ L
    obtain ⟨x, y, hxy, hq⟩ := hSchur n β L
    exact gap_of_blocks (le_trans (le_max_left _ _) hle)
      (le_trans (le_max_right _ _) hle) hc0 hc hxy hq
  exact crossover_uniform_gap K hK (fun β => ⨅ L, mm β L)
    (fun n β => ⨆ L, max (a n β L) (b n β L))
    (fun n => continuous_iSup_of_equicont (fun L β => max (a n β L) (b n β L)) 1
      (fun L β => hbdd n β L) (hEq n))
    (fun n δ => δ / 2) (fun n δ hδ => half_pos hδ) hD hcontr

/-- D6. Uses `schur_sharp` (proved above) instead of taking it as a hypothesis.
    Interface hypotheses connecting operator-level bounds to the gap:
    hSchur (block quadratic form), hsep (a <= b - eps0), hb (b <= 1 - eta),
    hc (c^2 <= eps0 (1 - eta - b) / 2). -/
theorem crossover_uniform_gap_D6
    (K : Set ℝ) (η ε0 : ℝ) (m a b c : ℝ → ℝ)
    (hη : 0 < η) (hε0 : 0 < ε0)
    (hSchur : ∀ β ∈ K, ∃ x y : ℝ, 0 < x ^ 2 + y ^ 2 ∧
      Real.exp (-(m β)) * (x ^ 2 + y ^ 2) ≤ b β * x ^ 2 + 2 * c β * x * y + a β * y ^ 2)
    (hsep : ∀ β ∈ K, a β ≤ b β - ε0)
    (hb : ∀ β ∈ K, b β ≤ 1 - η)
    (hc : ∀ β ∈ K, (c β) ^ 2 ≤ (1 / 2) * ε0 * (1 - η - b β)) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ β ∈ K, c0 ≤ m β := by
  refine ⟨η, hη, fun β hβ => ?_⟩
  have hlt : a β < b β := by linarith [hsep β hβ]
  have hba : 0 < b β - a β := sub_pos.mpr hlt
  have hX : 0 ≤ (1 - η - b β) / 2 := by linarith [hb β hβ]
  have h1 : (c β) ^ 2 ≤ (1 - η - b β) / 2 * (b β - a β) := by
    have h := mul_le_mul_of_nonneg_left (hsep β hβ) hX
    nlinarith [hc β hβ, h]
  have h2 : (c β) ^ 2 / (b β - a β) ≤ (1 - η - b β) / 2 := (div_le_iff₀ hba).mpr h1
  obtain ⟨x, y, hxy, hq⟩ := hSchur β hβ
  have hs := schur_sharp hlt hxy hq
  have hex : Real.exp (-(m β)) ≤ Real.exp (-η) := by
    calc Real.exp (-(m β)) ≤ b β + (c β) ^ 2 / (b β - a β) := hs
      _ ≤ 1 - η := by linarith [hb β hβ]
      _ ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have := Real.exp_le_exp.mp hex
  linarith
