import Mathlib
import YmProof.SUN.YM_Wilson_Decay

open MeasureTheory

namespace YMN
variable [Rank]
namespace Corr

/-! # Task C, step C1 : correlation formula for the 4D Wilson measure

For `F G` bounded measurable on `SliceConfig L` and `1 ≤ t < N`
`∫ F(u_0) G(u_t) e^{-S} = e^{-3βNL³} ∬ F x · K_{t-1}(x,y) · G y · K_{N-t-1}(y,x)`,
with the kernels `Kk β m` of `Tphys^(m+1)`. -/

variable {L N : ℕ} [NeZero L] [NeZero N]

/-! ### Step 1 : slice decomposition with an insertion -/

theorem slices_insertion (β : ℝ) {Φ : (Fin N → SliceConfig L) → ℝ} (hΦ : Measurable Φ)
    {C : ℝ} (hC : ∀ u, |Φ u| ≤ C) :
    ∫ U : TLink L N → SUc, Φ (fun t => uSlice U t) * Real.exp (-(action4 β U))
        ∂(Measure.pi fun _ : TLink L N => haarSU3)
      = Real.exp (-(3 * β * (N : ℝ) * (L : ℝ) ^ 3)) *
        ∫ u : Fin N → SliceConfig L, Φ u * ∏ t : Fin N, kP L β (u t) (u (t + 1))
          ∂(Measure.pi fun _ : Fin N => μSlice L) := by
  obtain ⟨e, he, hmp⟩ := exists_slice_equiv (L := L) (N := N)
  set F : (Fin N → SliceConfig L) × (Fin N → SliceGauge L) → ℝ :=
    fun p => Φ p.1 * ∏ t : Fin N, kSlice L β (p.1 t) (gact (p.2 t) (p.1 (t + 1))) with hF
  have h1 : ∀ U : TLink L N → SUc, Φ (fun t => uSlice U t) * Real.exp (-(action4 β U))
      = Real.exp (-(3 * β * (N : ℝ) * (L : ℝ) ^ 3)) * F (e U) := by
    intro U
    have hb := boltz4_factor β U
    rw [he U]
    simp only [hF, sliceSplit, hb]
    ring
  rw [integral_congr_ae (ae_of_all _ h1), integral_const_mul]
  congr 1
  have h2 : ∫ U, F (e U) ∂(Measure.pi fun _ : TLink L N => haarSU3)
      = ∫ p, F p ∂((Measure.pi fun _ : Fin N => μSlice L).prod
        (Measure.pi fun _ : Fin N => μGauge L)) := hmp.integral_comp' F
  rw [h2]
  have hint0 : Integrable (fun p : (Fin N → SliceConfig L) × (Fin N → SliceGauge L) =>
      ∏ t : Fin N, kSlice L β (p.1 t) (gact (p.2 t) (p.1 (t + 1))))
      ((Measure.pi fun _ : Fin N => μSlice L).prod (Measure.pi fun _ : Fin N => μGauge L)) :=
    (continuous_slice_integrand (L := L) (N := N) β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hΦ1 : Measurable fun p : (Fin N → SliceConfig L) × (Fin N → SliceGauge L) => Φ p.1 :=
    Measurable.comp (g := Φ) (f := fun p : (Fin N → SliceConfig L) × (Fin N → SliceGauge L) => p.1)
      hΦ measurable_fst
  have hint : Integrable F ((Measure.pi fun _ : Fin N => μSlice L).prod
      (Measure.pi fun _ : Fin N => μGauge L)) :=
    hint0.bdd_mul (f := fun p : (Fin N → SliceConfig L) × (Fin N → SliceGauge L) => Φ p.1)
      (c := C) hΦ1.aestronglyMeasurable
      (ae_of_all _ fun p => (Real.norm_eq_abs _).le.trans (hC p.1))
  rw [integral_prod F hint]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  show ∫ g, Φ u * ∏ t : Fin N, kSlice L β (u t) (gact (g t) (u (t + 1)))
      ∂(Measure.pi fun _ : Fin N => μGauge L)
    = Φ u * ∏ t : Fin N, kP L β (u t) (u (t + 1))
  rw [integral_const_mul]
  congr 1
  exact integral_fintype_prod_eq_prod
    (fun t (g : SliceGauge L) => kSlice L β (u t) (gact g (u (t + 1))))

/-! ### Step 2 : kernel calculus -/

theorem kcomp_assoc {k₁ k₂ k₃ : SliceConfig L → SliceConfig L → ℝ}
    (h₁ : GoodK k₁) (h₂ : GoodK k₂) (h₃ : GoodK k₃) (x z : SliceConfig L) :
    kcomp (kcomp k₁ k₂) k₃ x z = kcomp k₁ (kcomp k₂ k₃) x z := by
  obtain ⟨m₁, C₁, hC₁, b₁⟩ := h₁
  obtain ⟨m₂, C₂, hC₂, b₂⟩ := h₂
  obtain ⟨m₃, C₃, hC₃, b₃⟩ := h₃
  have hF : Measurable fun q : SliceConfig L × SliceConfig L =>
      k₁ x q.1 * (k₂ q.1 q.2 * k₃ q.2 z) := by
    have c1 : Measurable fun q : SliceConfig L × SliceConfig L => k₁ x q.1 :=
      Measurable.comp (g := fun r : SliceConfig L × SliceConfig L => k₁ r.1 r.2)
        (f := fun q : SliceConfig L × SliceConfig L => (x, q.1)) m₁
        (measurable_const.prodMk measurable_fst)
    have c2 : Measurable fun q : SliceConfig L × SliceConfig L => k₂ q.1 q.2 := m₂
    have c3 : Measurable fun q : SliceConfig L × SliceConfig L => k₃ q.2 z :=
      Measurable.comp (g := fun r : SliceConfig L × SliceConfig L => k₃ r.1 r.2)
        (f := fun q : SliceConfig L × SliceConfig L => (q.2, z)) m₃
        (measurable_snd.prodMk measurable_const)
    exact c1.mul (c2.mul c3)
  have hI : Integrable (Function.uncurry fun w y : SliceConfig L =>
      k₁ x w * (k₂ w y * k₃ y z)) ((μSlice L).prod (μSlice L)) :=
    integrable_of_bdd (C := C₁ * (C₂ * C₃)) hF fun q => by
      show |k₁ x q.1 * (k₂ q.1 q.2 * k₃ q.2 z)| ≤ C₁ * (C₂ * C₃)
      rw [abs_mul, abs_mul]
      exact mul_le_mul (b₁ _ _) (mul_le_mul (b₂ _ _) (b₃ _ _) (abs_nonneg _) hC₂)
        (by positivity) hC₁
  show (∫ y, (∫ w, k₁ x w * k₂ w y ∂(μSlice L)) * k₃ y z ∂(μSlice L))
      = ∫ w, k₁ x w * (∫ y, k₂ w y * k₃ y z ∂(μSlice L)) ∂(μSlice L)
  have e1 : ∀ y, (∫ w, k₁ x w * k₂ w y ∂(μSlice L)) * k₃ y z
      = ∫ w, k₁ x w * (k₂ w y * k₃ y z) ∂(μSlice L) := fun y => by
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun w => by ring)
  have e2 : ∀ w, k₁ x w * (∫ y, k₂ w y * k₃ y z ∂(μSlice L))
      = ∫ y, k₁ x w * (k₂ w y * k₃ y z) ∂(μSlice L) := fun w => by
    rw [integral_const_mul]
  refine (integral_congr_ae (ae_of_all _ e1)).trans ?_
  refine ((integral_integral_swap hI).symm).trans ?_
  exact integral_congr_ae (ae_of_all _ fun w => (e2 w).symm)

theorem iter_kcomp (β : ℝ) (m : ℕ) {k : SliceConfig L → SliceConfig L → ℝ} (hk : GoodK k) :
    (kcomp (kP L β))^[m + 1] k = kcomp (Kk β m) k := by
  induction m with
  | zero =>
    rw [Function.iterate_one, Kk_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Kk_succ]
    funext x z
    exact (kcomp_assoc (goodK_kP β) (goodK_Kk β m) hk x z).symm

theorem prod_cyc_eq (β : ℝ) (M : ℕ) (u : Fin (M + 1) → SliceConfig L) :
    ∏ t : Fin (M + 1), kP L β (u t) (u (t + 1))
      = chainP β u * kP L β (u (Fin.last M)) (u 0) := by
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.coeSucc_eq_succ, Fin.last_add_one] <;> rfl

/-! ### Step 3 : cyclic integral with weights -/

/-- cyclic integral with a weight `W` on the open chain -/
noncomputable def CycW (β : ℝ) (M : ℕ) (W : (Fin (M + 1) → SliceConfig L) → ℝ)
    (k : SliceConfig L → SliceConfig L → ℝ) : ℝ :=
  ∫ y : Fin (M + 1) → SliceConfig L, W y * (chainP β y * k (y (Fin.last M)) (y 0))
    ∂(Measure.pi fun _ => μSlice L)

theorem CycW_succ (β : ℝ) (M : ℕ) {W : (Fin (M + 1) → SliceConfig L) → ℝ}
    {W' : (Fin (M + 1 + 1) → SliceConfig L) → ℝ}
    (hW : Measurable W) {CW : ℝ} (hWb : ∀ y, |W y| ≤ CW)
    (hWW : ∀ x, W' x = W (fun j => x j.castSucc))
    {k : SliceConfig L → SliceConfig L → ℝ} (hk : GoodK k) :
    CycW β (M + 1) W' k = CycW β M W (kcomp (kP L β) k) := by
  obtain ⟨mk, Ck, hCk, bk⟩ := hk
  obtain ⟨Cc, hCc, bc⟩ := chainP_bdd (L := L) β M
  obtain ⟨CP, hCP, bP⟩ := kP_bdd (L := L) β
  have hCW : 0 ≤ CW := le_trans (abs_nonneg _) (hWb (fun _ _ => 1))
  set G : SliceConfig L × (Fin (M + 1) → SliceConfig L) → ℝ := fun p =>
    W p.2 * ((chainP β p.2 * kP L β (p.2 (Fin.last M)) p.1) * k p.1 (p.2 0)) with hG
  have hGm : Measurable G := by
    have a0 : Measurable fun p : SliceConfig L × (Fin (M + 1) → SliceConfig L) => W p.2 :=
      hW.comp measurable_snd
    have a1 : Measurable fun p : SliceConfig L × (Fin (M + 1) → SliceConfig L) => chainP β p.2 :=
      (chainP_meas β M).comp measurable_snd
    have a2 : Measurable fun p : SliceConfig L × (Fin (M + 1) → SliceConfig L) =>
        kP L β (p.2 (Fin.last M)) p.1 :=
      measurable_kP_comp β ((measurable_pi_apply _).comp measurable_snd) measurable_fst
    have a3 : Measurable fun p : SliceConfig L × (Fin (M + 1) → SliceConfig L) =>
        k p.1 (p.2 0) := by
      have hk' : Measurable fun q : SliceConfig L × SliceConfig L => k q.1 q.2 := mk
      exact Measurable.comp (g := fun q : SliceConfig L × SliceConfig L => k q.1 q.2)
        (f := fun p : SliceConfig L × (Fin (M + 1) → SliceConfig L) => (p.1, p.2 0)) hk'
        (measurable_fst.prodMk ((measurable_pi_apply (0 : Fin (M + 1))).comp measurable_snd))
    exact a0.mul ((a1.mul a2).mul a3)
  have hGi : Integrable G ((μSlice L).prod (Measure.pi fun _ : Fin (M + 1) => μSlice L)) :=
    integrable_of_bdd (C := CW * (Cc * CP * Ck)) hGm fun p => by
      show |W p.2 * ((chainP β p.2 * kP L β (p.2 (Fin.last M)) p.1) * k p.1 (p.2 0))| ≤ _
      rw [abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (hWb _)
        (mul_le_mul (mul_le_mul (bc _) (bP _ _) (abs_nonneg _) hCc) (bk _ _)
          (abs_nonneg _) (by positivity)) (by positivity) hCW
  unfold CycW
  have h1 : ∀ x : Fin (M + 1 + 1) → SliceConfig L,
      W' x * (chainP β x * k (x (Fin.last (M + 1))) (x 0))
        = G (x (Fin.last (M + 1)), fun j => x j.castSucc) := by
    intro x
    rw [hWW x, integrand_split] <;> rfl
  rw [integral_congr_ae (ae_of_all _ h1), integral_split_last (M + 1) G,
    integral_prod_symm _ hGi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show (∫ ℓ, W y * ((chainP β y * kP L β (y (Fin.last M)) ℓ) * k ℓ (y 0)) ∂(μSlice L))
    = W y * (chainP β y * kcomp (kP L β) k (y (Fin.last M)) (y 0))
  have e : ∀ ℓ, W y * ((chainP β y * kP L β (y (Fin.last M)) ℓ) * k ℓ (y 0))
      = (W y * chainP β y) * (kP L β (y (Fin.last M)) ℓ * k ℓ (y 0)) := fun ℓ => by ring
  rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, mul_assoc]
  rfl

/-- the weight inserting `F` at time `0` and `G` at time `t` on a chain of length `t + p` -/
def Wins (F G : SliceConfig L → ℝ) (t p : ℕ) : (Fin (t + p + 1) → SliceConfig L) → ℝ :=
  fun y => F (y 0) * G (y ⟨t, Nat.lt_succ_of_le (Nat.le_add_right t p)⟩)

theorem Wins_meas {F G : SliceConfig L → ℝ} (hF : Measurable F) (hG : Measurable G) (t p : ℕ) :
    Measurable (Wins F G t p) := by
  have a1 : Measurable fun y : Fin (t + p + 1) → SliceConfig L => F (y 0) :=
    Measurable.comp (g := F) (f := fun y : Fin (t + p + 1) → SliceConfig L => y 0) hF
      (measurable_pi_apply 0)
  have a2 : Measurable fun y : Fin (t + p + 1) → SliceConfig L =>
      G (y ⟨t, Nat.lt_succ_of_le (Nat.le_add_right t p)⟩) :=
    Measurable.comp (g := G)
      (f := fun y : Fin (t + p + 1) → SliceConfig L =>
        y ⟨t, Nat.lt_succ_of_le (Nat.le_add_right t p)⟩) hG (measurable_pi_apply _)
  exact a1.mul a2

theorem Wins_bdd {F G : SliceConfig L → ℝ} {a b : ℝ} (ha0 : 0 ≤ a)
    (hFa : ∀ u, |F u| ≤ a) (hGb : ∀ u, |G u| ≤ b) (t p : ℕ)
    (y : Fin (t + p + 1) → SliceConfig L) : |Wins F G t p y| ≤ a * b := by
  unfold Wins
  rw [abs_mul]
  exact mul_le_mul (hFa _) (hGb _) (abs_nonneg _) ha0

theorem Wins_succ (F G : SliceConfig L → ℝ) (t p : ℕ) (x : Fin (t + p + 1 + 1) → SliceConfig L) :
    Wins F G t (p + 1) x = Wins F G t p (fun j => x j.castSucc) := by
  first
    | rfl
    | simp [Wins]

theorem goodK_ins {F G : SliceConfig L → ℝ} (hF : Measurable F) (hG : Measurable G)
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hFa : ∀ u, |F u| ≤ a) (hGb : ∀ u, |G u| ≤ b)
    {k : SliceConfig L → SliceConfig L → ℝ} (hk : GoodK k) :
    GoodK (fun z x => F x * G z * k z x) := by
  obtain ⟨mk, Ck, hCk, bk⟩ := hk
  refine ⟨?_, a * b * Ck, by positivity, fun z x => ?_⟩
  · have m1 : Measurable fun q : SliceConfig L × SliceConfig L => F q.2 := hF.comp measurable_snd
    have m2 : Measurable fun q : SliceConfig L × SliceConfig L => G q.1 := hG.comp measurable_fst
    exact (m1.mul m2).mul mk
  · show |F x * G z * k z x| ≤ a * b * Ck
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hFa x) (hGb z) (abs_nonneg _) ha0) (bk z x)
      (abs_nonneg _) (by positivity)

theorem CycW_peel (β : ℝ) {F G : SliceConfig L → ℝ} (hF : Measurable F) (hG : Measurable G)
    {a b : ℝ} (ha0 : 0 ≤ a) (hFa : ∀ u, |F u| ≤ a) (hGb : ∀ u, |G u| ≤ b) (t : ℕ) :
    ∀ p : ℕ, ∀ {k : SliceConfig L → SliceConfig L → ℝ}, GoodK k →
      CycW β (t + p) (Wins F G t p) k
        = CycW β t (fun y => F (y 0) * G (y (Fin.last t))) ((kcomp (kP L β))^[p] k) := by
  intro p
  induction p with
  | zero => intro k hk; rfl
  | succ p ih =>
    intro k hk
    have h1 : CycW β (t + p + 1) (Wins F G t (p + 1)) k
        = CycW β (t + p) (Wins F G t p) (kcomp (kP L β) k) :=
      CycW_succ β (t + p) (Wins_meas hF hG t p) (Wins_bdd ha0 hFa hGb t p)
        (Wins_succ F G t p) hk
    have h2 := ih ((goodK_kP β).kcomp hk)
    rw [Function.iterate_succ_apply]
    exact h1.trans h2

theorem CycW_base (β : ℝ) {F G : SliceConfig L → ℝ} (hF : Measurable F) (hG : Measurable G)
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hFa : ∀ u, |F u| ≤ a) (hGb : ∀ u, |G u| ≤ b) (t : ℕ)
    {k : SliceConfig L → SliceConfig L → ℝ} (hk : GoodK k) :
    CycW β t (fun y => F (y 0) * G (y (Fin.last t))) k
      = ∫ x, ((kcomp (kP L β))^[t] (fun z x => F x * G z * k z x)) x x ∂(μSlice L) := by
  have hkf := goodK_ins hF hG ha0 hb0 hFa hGb hk
  rw [← Cyc_eq β t hkf]
  unfold CycW Cyc
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show F (y 0) * G (y (Fin.last t)) * (chainP β y * k (y (Fin.last t)) (y 0))
    = chainP β y * (F (y 0) * G (y (Fin.last t)) * k (y (Fin.last t)) (y 0))
  ring

/-! ### Step 4 : the correlation formula -/

theorem corr_core (β : ℝ) {F G : SliceConfig L → ℝ} (hF : Measurable F) (hG : Measurable G)
    {a b : ℝ} (hFa : ∀ u, |F u| ≤ a) (hGb : ∀ u, |G u| ≤ b)
    (t p : ℕ) (hN : N = t + p + 1) (htN : t < N) :
    ∫ U : TLink L N → SUc, F (uSlice U 0) * G (uSlice U ⟨t, htN⟩) * Real.exp (-(action4 β U))
        ∂(Measure.pi fun _ : TLink L N => haarSU3)
      = Real.exp (-(3 * β * (N : ℝ) * (L : ℝ) ^ 3)) *
        ∫ x, ((kcomp (kP L β))^[t] (fun z x => F x * G z * Kk β p z x)) x x ∂(μSlice L) := by
  subst hN
  have ha0 : 0 ≤ a := le_trans (abs_nonneg _) (hFa (fun _ => 1))
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hGb (fun _ => 1))
  have hΦm : Measurable (fun u : Fin (t + p + 1) → SliceConfig L => F (u 0) * G (u ⟨t, htN⟩)) :=
    Wins_meas hF hG t p
  have h := slices_insertion (L := L) (N := t + p + 1) β hΦm (C := a * b)
    (fun u => Wins_bdd ha0 hFa hGb t p u)
  refine h.trans ?_
  congr 1
  have e1 : ∫ u : Fin (t + p + 1) → SliceConfig L,
      (F (u 0) * G (u ⟨t, htN⟩)) * ∏ s : Fin (t + p + 1), kP L β (u s) (u (s + 1))
        ∂(Measure.pi fun _ : Fin (t + p + 1) => μSlice L)
      = CycW β (t + p) (Wins F G t p) (kP L β) := by
    unfold CycW
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [prod_cyc_eq β (t + p) u]
    try rfl
  have e2 : CycW β (t + p) (Wins F G t p) (kP L β)
      = CycW β t (fun y => F (y 0) * G (y (Fin.last t))) (Kk β p) :=
    CycW_peel β hF hG ha0 hFa hGb t p (goodK_kP β)
  have e3 := CycW_base β hF hG ha0 hb0 hFa hGb t (goodK_Kk (L := L) β p)
  exact e1.trans (e2.trans e3)

/-- two-point formula, `t = t' + 1 ≥ 1` -/
theorem corr_two (β : ℝ) {F G : SliceConfig L → ℝ} (hF : Measurable F) (hG : Measurable G)
    {a b : ℝ} (hFa : ∀ u, |F u| ≤ a) (hGb : ∀ u, |G u| ≤ b)
    (t' p : ℕ) (hN : N = t' + 1 + p + 1) (htN : t' + 1 < N) :
    ∫ U : TLink L N → SUc, F (uSlice U 0) * G (uSlice U ⟨t' + 1, htN⟩)
        * Real.exp (-(action4 β U)) ∂(Measure.pi fun _ : TLink L N => haarSU3)
      = Real.exp (-(3 * β * (N : ℝ) * (L : ℝ) ^ 3)) *
        ∫ x, ∫ y, F x * Kk β t' x y * G y * Kk β p y x ∂(μSlice L) ∂(μSlice L) := by
  have ha0 : 0 ≤ a := le_trans (abs_nonneg _) (hFa (fun _ => 1))
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hGb (fun _ => 1))
  rw [corr_core β hF hG hFa hGb (t' + 1) p hN htN, iter_kcomp β t'
    (goodK_ins hF hG ha0 hb0 hFa hGb (goodK_Kk (L := L) β p))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show ∫ y, Kk β t' x y * (F x * G y * Kk β p y x) ∂(μSlice L)
    = ∫ y, F x * Kk β t' x y * G y * Kk β p y x ∂(μSlice L)
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

/-- the swap of integrals used for one-point functions at positive times -/
theorem swap_kk (β : ℝ) {G : SliceConfig L → ℝ} (hG : Measurable G)
    {b : ℝ} (hGb : ∀ u, |G u| ≤ b) (t' p' : ℕ) :
    ∫ x, ∫ y, (1 : ℝ) * Kk β t' x y * G y * Kk β p' y x ∂(μSlice L) ∂(μSlice L)
      = ∫ y, G y * Kk β (p' + t' + 1) y y ∂(μSlice L) := by
  obtain ⟨m1, C1, hC1, b1⟩ := goodK_Kk (L := L) β t'
  obtain ⟨m2, C2, hC2, b2⟩ := goodK_Kk (L := L) β p'
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hGb (fun _ => 1))
  have hm : Measurable fun q : SliceConfig L × SliceConfig L =>
      (1 : ℝ) * Kk β t' q.1 q.2 * G q.2 * Kk β p' q.2 q.1 := by
    have c1 : Measurable fun q : SliceConfig L × SliceConfig L => Kk β t' q.1 q.2 := m1
    have c2 : Measurable fun q : SliceConfig L × SliceConfig L => G q.2 := hG.comp measurable_snd
    have c3 : Measurable fun q : SliceConfig L × SliceConfig L => Kk β p' q.2 q.1 :=
      Measurable.comp (g := fun r : SliceConfig L × SliceConfig L => Kk β p' r.1 r.2)
        (f := fun q : SliceConfig L × SliceConfig L => (q.2, q.1)) m2
        (measurable_snd.prodMk measurable_fst)
    exact ((measurable_const.mul c1).mul c2).mul c3
  have hI : Integrable (Function.uncurry fun x y : SliceConfig L =>
      (1 : ℝ) * Kk β t' x y * G y * Kk β p' y x) ((μSlice L).prod (μSlice L)) :=
    integrable_of_bdd (C := 1 * C1 * b * C2) hm fun q => by
      show |(1 : ℝ) * Kk β t' q.1 q.2 * G q.2 * Kk β p' q.2 q.1| ≤ 1 * C1 * b * C2
      rw [abs_mul, abs_mul, abs_mul, abs_one]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul le_rfl (b1 _ _) (abs_nonneg _) zero_le_one) (hGb _)
          (abs_nonneg _) (by positivity))
        (b2 _ _) (abs_nonneg _) (by positivity)
  rw [integral_integral_swap hI]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have e : ∀ x, (1 : ℝ) * Kk β t' x y * G y * Kk β p' y x
      = G y * (Kk β p' y x * Kk β t' x y) := fun x => by ring
  dsimp only
  rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, Kk_add β p' t' y y]

/-- one-point formula for the observable at time `0` -/
theorem corr_one_F (β : ℝ) {F : SliceConfig L → ℝ} (hF : Measurable F)
    {a : ℝ} (hFa : ∀ u, |F u| ≤ a) (p : ℕ) (hN : N = p + 1) :
    ∫ U : TLink L N → SUc, F (uSlice U 0) * Real.exp (-(action4 β U))
        ∂(Measure.pi fun _ : TLink L N => haarSU3)
      = Real.exp (-(3 * β * (N : ℝ) * (L : ℝ) ^ 3)) * ∫ x, F x * Kk β p x x ∂(μSlice L) := by
  have htN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h := corr_core β (G := fun _ => (1 : ℝ)) hF measurable_const hFa
    (b := 1) (fun _ => by simp) 0 p (by omega) htN
  have hL : ∫ U : TLink L N → SUc, F (uSlice U 0) * Real.exp (-(action4 β U))
        ∂(Measure.pi fun _ : TLink L N => haarSU3)
      = ∫ U : TLink L N → SUc, F (uSlice U 0) * (fun _ : SliceConfig L => (1 : ℝ))
          (uSlice U ⟨0, htN⟩) * Real.exp (-(action4 β U))
        ∂(Measure.pi fun _ : TLink L N => haarSU3) :=
    integral_congr_ae (ae_of_all _ fun U => by simp)
  rw [hL, h]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show F x * 1 * Kk β p x x = F x * Kk β p x x
  rw [mul_one]

/-- one-point formula for an observable at an arbitrary time `t < N` -/
theorem corr_one_G (β : ℝ) {G : SliceConfig L → ℝ} (hG : Measurable G)
    {b : ℝ} (hGb : ∀ u, |G u| ≤ b) (t p : ℕ) (hN : N = p + 1) (htN : t < N) :
    ∫ U : TLink L N → SUc, G (uSlice U ⟨t, htN⟩) * Real.exp (-(action4 β U))
        ∂(Measure.pi fun _ : TLink L N => haarSU3)
      = Real.exp (-(3 * β * (N : ℝ) * (L : ℝ) ^ 3)) * ∫ y, G y * Kk β p y y ∂(μSlice L) := by
  have hL : ∫ U : TLink L N → SUc, G (uSlice U ⟨t, htN⟩) * Real.exp (-(action4 β U))
        ∂(Measure.pi fun _ : TLink L N => haarSU3)
      = ∫ U : TLink L N → SUc, (fun _ : SliceConfig L => (1 : ℝ)) (uSlice U 0)
          * G (uSlice U ⟨t, htN⟩) * Real.exp (-(action4 β U))
        ∂(Measure.pi fun _ : TLink L N => haarSU3) :=
    integral_congr_ae (ae_of_all _ fun U => by simp)
  rw [hL]
  rcases t with _ | t'
  · have h := corr_core β (F := fun _ => (1 : ℝ)) measurable_const hG (a := 1)
      (fun _ => by simp) hGb 0 p (by omega) htN
    rw [h]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show 1 * G x * Kk β p x x = G x * Kk β p x x
    rw [one_mul]
  · obtain ⟨p', hp'⟩ : ∃ p', p = t' + 1 + p' := ⟨p - (t' + 1), by omega⟩
    have h := corr_two β (F := fun _ => (1 : ℝ)) measurable_const hG (a := 1)
      (fun _ => by simp) hGb t' p' (by omega) htN
    rw [h]
    congr 1
    have e := swap_kk β hG hGb t' p'
    have e2 : p' + t' + 1 = p := by omega
    rw [e2] at e
    exact e

/-! ### Step 5 : the normalised averages `muW` -/

theorem muW_eq (β : ℝ) (f : (TLink L N → SUc) → ℝ) :
    Wil.muW β f = (∫ U : TLink L N → SUc, f U * Real.exp (-(action4 β U))
        ∂(Measure.pi fun _ : TLink L N => haarSU3)) / Z4 L N β := by
  first
    | rfl
    | (unfold Wil.muW Dob.mu Dob.Ez Dob.Zt Z4 Wil.wilsonH; rfl)

theorem muW_of (β : ℝ) (f : (TLink L N → SUc) → ℝ) (A : ℝ) (p : ℕ) (hN : N = p + 1)
    (h : ∫ U : TLink L N → SUc, f U * Real.exp (-(action4 β U))
        ∂(Measure.pi fun _ : TLink L N => haarSU3)
      = Real.exp (-(3 * β * (N : ℝ) * (L : ℝ) ^ 3)) * A) :
    Wil.muW β f = A / ∫ x, Kk β p x x ∂(μSlice L) := by
  rw [muW_eq, h, Z4_eq_Kk β N p hN]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- `⟨F(u_0)⟩ = ∫ F K_{N-1}(x,x) / ∫ K_{N-1}(x,x)` -/
theorem muW_one_F (β : ℝ) {F : SliceConfig L → ℝ} (hF : Measurable F)
    {a : ℝ} (hFa : ∀ u, |F u| ≤ a) (p : ℕ) (hN : N = p + 1) :
    Wil.muW β (fun U : TLink L N → SUc => F (uSlice U 0))
      = (∫ x, F x * Kk β p x x ∂(μSlice L)) / ∫ x, Kk β p x x ∂(μSlice L) :=
  muW_of β _ _ p hN (corr_one_F β hF hFa p hN)

/-- `⟨G(u_t)⟩ = ∫ G K_{N-1}(y,y) / ∫ K_{N-1}(y,y)` for every `t` -/
theorem muW_one_G (β : ℝ) {G : SliceConfig L → ℝ} (hG : Measurable G)
    {b : ℝ} (hGb : ∀ u, |G u| ≤ b) (t p : ℕ) (hN : N = p + 1) (htN : t < N) :
    Wil.muW β (fun U : TLink L N → SUc => G (uSlice U ⟨t, htN⟩))
      = (∫ y, G y * Kk β p y y ∂(μSlice L)) / ∫ x, Kk β p x x ∂(μSlice L) :=
  muW_of β _ _ p hN (corr_one_G β hG hGb t p hN htN)

/-- **C1** : `⟨F(u_0) G(u_{t'+1})⟩ = ∬ F K_{t'} G K_{N-t'-2} / ∫ K_{N-1}(x,x)`;
here `N = t' + 1 + p + 1`, i.e. `N - 1 = t' + 1 + p` -/
theorem muW_two (β : ℝ) {F G : SliceConfig L → ℝ} (hF : Measurable F) (hG : Measurable G)
    {a b : ℝ} (hFa : ∀ u, |F u| ≤ a) (hGb : ∀ u, |G u| ≤ b)
    (t' p : ℕ) (hN : N = t' + 1 + p + 1) (htN : t' + 1 < N) :
    Wil.muW β (fun U : TLink L N → SUc => F (uSlice U 0) * G (uSlice U ⟨t' + 1, htN⟩))
      = (∫ x, ∫ y, F x * Kk β t' x y * G y * Kk β p y x ∂(μSlice L) ∂(μSlice L))
        / ∫ x, Kk β (t' + 1 + p) x x ∂(μSlice L) :=
  muW_of β _ _ (t' + 1 + p) hN (corr_two β hF hG hFa hGb t' p hN htN)

/-- the same, for `t : Fin N` with `1 ≤ t`, in the form used by `wilson_decay` -/
theorem muW_two_fin (β : ℝ) {F G : SliceConfig L → ℝ} (hF : Measurable F) (hG : Measurable G)
    {a b : ℝ} (hFa : ∀ u, |F u| ≤ a) (hGb : ∀ u, |G u| ≤ b)
    (t : Fin N) (ht : 1 ≤ t.val) :
    Wil.muW β (fun U : TLink L N → SUc => F (uSlice U 0) * G (uSlice U t))
      = (∫ x, ∫ y, F x * Kk β (t.val - 1) x y * G y * Kk β (N - t.val - 1) y x
            ∂(μSlice L) ∂(μSlice L))
        / ∫ x, Kk β (N - 1) x x ∂(μSlice L) := by
  have htl := t.isLt
  obtain ⟨t', ht'⟩ : ∃ t', t.val = t' + 1 := ⟨t.val - 1, by omega⟩
  have hN : N = t' + 1 + (N - t.val - 1) + 1 := by omega
  have h := muW_two β hF hG hFa hGb t' (N - t.val - 1) hN (by omega)
  have e : (⟨t' + 1, by omega⟩ : Fin N) = t := Fin.ext ht'.symm
  rw [e] at h
  have h1 : t.val - 1 = t' := by omega
  have h2 : N - 1 = t' + 1 + (N - t.val - 1) := by omega
  rw [h1, h2]
  exact h

end Corr
end YMN

#print axioms YMN.Corr.muW_two
#print axioms YMN.Corr.muW_two_fin
#print axioms YMN.Corr.muW_one_F
#print axioms YMN.Corr.muW_one_G
