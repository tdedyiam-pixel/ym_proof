import Mathlib
import YmProof.N2.YM_LipDob

/-!
# The Durhuus–Fröhlich mass-gap condition for `SU(N)` when `24 β < N²`

The slab "σ-model": spins `Q x ∈ SU(N)` on the sites of a three dimensional slice, action
`(β/N) Σ_e Re tr (Q_x A_e Q_y⁻¹ B_e)` with arbitrary frozen unitary matrices `A_e`, `B_e`.
We prove: all two-point functions of matrix entries decay exponentially, uniformly in the
frozen fields and in the size of the lattice (cf. Cao–Nissim–Sheffield, arXiv:2509.04688).
-/

open MeasureTheory Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

set_option maxHeartbeats 1000000

namespace YMN.N2
open YM.Step Dob
variable [Rank]
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- a finite graph with frozen unitary fields on its edges -/
structure Slab (ι E : Type*) [Rank] where
  src : E → ι
  tgt : E → ι
  ne : ∀ e, src e ≠ tgt e
  A : E → Mt
  B : E → Mt
  hA : ∀ e, (A e)ᴴ * A e = 1
  hB : ∀ e, (B e)ᴴ * B e = 1

variable (S : Slab ι E)

noncomputable def term (Q : ι → SUc) (e : E) : ℝ :=
  (trace ((Q (S.src e)).1 * S.A e * ((Q (S.tgt e)).1)ᴴ * S.B e)).re

noncomputable def slabH (β : ℝ) (Q : ι → SUc) : ℝ := (β / Rank.n) * ∑ e, term S Q e

/-- the matrix the other end of `e` imposes on site `i` -/
noncomputable def other (Q : ι → SUc) (i : ι) (e : E) : Mt :=
  if S.src e = i then S.A e * ((Q (S.tgt e)).1)ᴴ * S.B e
  else (S.A e)ᴴ * ((Q (S.src e)).1)ᴴ * (S.B e)ᴴ

def inc (i : ι) : Finset E := Finset.univ.filter (fun e => S.src e = i ∨ S.tgt e = i)

noncomputable def sforce (β : ℝ) (Q : ι → SUc) (i : ι) : Mt :=
  (β / Rank.n : ℝ) • ∑ e ∈ inc S i, other S Q i e

/-- number of edges joining `i` and `j` -/
def mult (i j : ι) : ℕ := ((inc S i).filter (fun e => S.src e = j ∨ S.tgt e = j)).card

theorem unit_mul {a b : Mt} (ha : aᴴ * a = 1) (hb : bᴴ * b = 1) : (a * b)ᴴ * (a * b) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ, ha, Matrix.one_mul, hb]

theorem unit_H {a : Mt} (ha : aᴴ * a = 1) : (aᴴ)ᴴ * aᴴ = 1 := by
  rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.1 ha

theorem other_unit (Q : ι → SUc) (i : ι) (e : E) : (other S Q i e)ᴴ * other S Q i e = 1 := by
  unfold other
  split_ifs
  · exact unit_mul (unit_mul (S.hA e) (unit_H (isSU_val _).1)) (S.hB e)
  · exact unit_mul (unit_mul (unit_H (S.hA e)) (unit_H (isSU_val _).1)) (unit_H (S.hB e))

theorem norm_uL {a : Mt} (ha : aᴴ * a = 1) (b : Mt) : ‖a * b‖ = ‖b‖ := YM.Curv.norm_left a b ha

theorem norm_uR {a : Mt} (ha : aᴴ * a = 1) (b : Mt) : ‖b * a‖ = ‖b‖ :=
  YM.Curv.norm_right a b ha

theorem term_inc (Q : ι → SUc) (i : ι) (u : SUc) (e : E) (he : e ∈ inc S i) :
    term S (Function.update Q i u) e = (trace (other S Q i e * u.1)).re := by
  have h := (Finset.mem_filter.1 he).2
  unfold term other
  by_cases hs : S.src e = i
  · have ht : S.tgt e ≠ i := fun ht => S.ne e (hs.trans ht.symm)
    rw [if_pos hs, hs, Function.update_self, Function.update_of_ne ht]
    congr 1
    rw [trace_mul_comm (S.A e * ((Q (S.tgt e)).1)ᴴ * S.B e)]
    simp only [Matrix.mul_assoc]
  · have ht : S.tgt e = i := h.resolve_left hs
    rw [if_neg hs, ht, Function.update_of_ne hs, Function.update_self]
    have : ((Q (S.src e)).1 * S.A e * (u.1)ᴴ * S.B e)ᴴ
        = (S.B e)ᴴ * u.1 * ((S.A e)ᴴ * ((Q (S.src e)).1)ᴴ) := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have r : ∀ M : Mt, (trace M).re = (trace Mᴴ).re := fun M => by
      rw [trace_conjTranspose]; simp
    rw [r, this, trace_mul_comm ((S.B e)ᴴ * u.1), trace_mul_comm _ u.1]
    congr 1
    rw [trace_mul_comm u.1]
    congr 1
    simp only [Matrix.mul_assoc]

theorem term_not (Q : ι → SUc) (i : ι) (u : SUc) (e : E) (he : e ∉ inc S i) :
    term S (Function.update Q i u) e = term S Q e := by
  have h : ¬ (S.src e = i ∨ S.tgt e = i) := fun h =>
    he (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  rw [not_or] at h
  unfold term
  rw [Function.update_of_ne h.1, Function.update_of_ne h.2]

theorem slab_field (β : ℝ) (Q : ι → SUc) (i : ι) :
    ∃ c : ℝ, ∀ u : SUc, slabH S β (Function.update Q i u)
      = (trace (sforce S β Q i * u.1)).re + c := by
  refine ⟨(β / Rank.n) * ∑ e ∈ Finset.univ \ inc S i, term S Q e, fun u => ?_⟩
  unfold slabH sforce
  rw [Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum,
    Complex.re_sum, ← mul_add]
  refine congrArg (fun s => (β / (Rank.n : ℝ)) * s) ?_
  have h1 : ∑ e ∈ inc S i, term S (Function.update Q i u) e
      = ∑ e ∈ inc S i, (trace (other S Q i e * u.1)).re :=
    Finset.sum_congr rfl fun e he => term_inc S Q i u e he
  have h2 : ∑ e ∈ Finset.univ \ inc S i, term S (Function.update Q i u) e
      = ∑ e ∈ Finset.univ \ inc S i, term S Q e :=
    Finset.sum_congr rfl fun e he => term_not S Q i u e (Finset.mem_sdiff.1 he).2
  rw [← Finset.sum_sdiff (Finset.subset_univ (inc S i)), h1, h2, add_comm]

theorem slab_bdd (β : ℝ) : Dob.Bdd (slabH S β) := by
  have c : Continuous (slabH S β) := by
    unfold slabH term
    refine continuous_const.mul (continuous_finsetSum _ fun e _ => ?_)
    refine Complex.continuous_re.comp (Continuous.matrix_trace ?_)
    exact (((continuous_subtype_val.comp (continuous_apply _)).matrix_mul continuous_const).matrix_mul
      (continuous_subtype_val.comp (continuous_apply _)).matrix_conjTranspose).matrix_mul
      continuous_const
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  exact ⟨c.measurable, C, fun Q => by simpa [Real.norm_eq_abs] using hC Q (Set.mem_univ _)⟩

theorem slab_nu (β : ℝ) (Q : ι → SUc) (i : ι) (h : SUc → ℝ) :
    Dob.nu haarSU3 (slabH S β) i Q h = YM.Step.mu (sforce S β Q i) h := by
  obtain ⟨c, field⟩ := slab_field S β Q i
  unfold Dob.nu YM.Step.mu
  have e : ∀ u : SUc, Real.exp (slabH S β (Function.update Q i u))
      = Real.exp c * wt (sforce S β Q i) u := fun u => by
    rw [field u, Real.exp_add, mul_comm]; rfl
  have e1 : (∫ u, h u * Real.exp (slabH S β (Function.update Q i u)) ∂haarSU3)
      = Real.exp c * ∫ u, h u * wt (sforce S β Q i) u ∂haarSU3 := by
    rw [← integral_const_mul]
    congr 1; funext u; rw [e u]; ring
  have e2 : (∫ u, Real.exp (slabH S β (Function.update Q i u)) ∂haarSU3)
      = Real.exp c * ∫ u, wt (sforce S β Q i) u ∂haarSU3 := by
    rw [← integral_const_mul]
    congr 1; funext u; rw [e u]
  rw [e1, e2, mul_div_mul_left _ _ (Real.exp_pos c).ne']

theorem sforce_opLe (β : ℝ) (hβ : 0 ≤ β) (k : ℕ) (hk : ∀ i, (inc S i).card ≤ k)
    (Q : ι → SUc) (i : ι) : OpLe (k * β / Rank.n) (sforce S β Q i) := by
  have n0 : (0:ℝ) < Rank.n := rank_pos
  have c0 : 0 ≤ β / Rank.n := div_nonneg hβ n0.le
  have card : ((inc S i).card : ℝ) ≤ k := by exact_mod_cast hk i
  have key : ∀ (b : ℝ) (f : E → Mt), (∀ e ∈ inc S i, ‖f e‖ = b) → 0 ≤ b →
      ‖(β / Rank.n : ℝ) • ∑ e ∈ inc S i, f e‖ ≤ k * β / Rank.n * b := by
    intro b f hf b0
    rw [norm_smul, Real.norm_of_nonneg c0]
    have s : ‖∑ e ∈ inc S i, f e‖ ≤ k * b := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_congr rfl hf, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right card b0
    exact (mul_le_mul_of_nonneg_left s c0).trans (le_of_eq (by ring))
  intro M
  unfold sforce
  refine ⟨?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.sum_mul]
    exact key ‖M‖ _ (fun e _ => norm_uL (other_unit S Q i e) _) (norm_nonneg _)
  · rw [Matrix.mul_smul, Matrix.mul_sum]
    exact key ‖M‖ _ (fun e _ => norm_uR (other_unit S Q i e) _) (norm_nonneg _)

theorem other_diff (Q : ι → SUc) (i j : ι) (v : SUc) (hji : j ≠ i) (e : E) (he : e ∈ inc S i) :
    ‖other S (Function.update Q j v) i e - other S Q i e‖
      ≤ if (S.src e = j ∨ S.tgt e = j) then ‖(v : Mt) - (Q j : Mt)‖ else 0 := by
  have h := (Finset.mem_filter.1 he).2
  have key : ∀ (a b x y : Mt), aᴴ * a = 1 → bᴴ * b = 1 → ‖a * xᴴ * b - a * yᴴ * b‖ = ‖x - y‖ := by
    intro a b x y ha hb
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, norm_uR hb, norm_uL ha, ← conjTranspose_sub,
      Matrix.frobenius_norm_conjTranspose]
  have upd : ∀ k : ι, k ≠ i → (S.src e = k ∨ S.tgt e = k) →
      ‖((Function.update Q j v k : SUc) : Mt) - (Q k : Mt)‖
        ≤ if (S.src e = j ∨ S.tgt e = j) then ‖(v : Mt) - (Q j : Mt)‖ else 0 := by
    intro k _ hk
    by_cases hkj : k = j
    · subst hkj; rw [if_pos hk, Function.update_self]
    · rw [Function.update_of_ne hkj, sub_self, norm_zero]
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
  unfold other
  by_cases hs : S.src e = i
  · have ht : S.tgt e ≠ i := fun ht => S.ne e (hs.trans ht.symm)
    rw [if_pos hs, if_pos hs, key _ _ _ _ (S.hA e) (S.hB e)]
    exact upd _ ht (Or.inr rfl)
  · rw [if_neg hs, if_neg hs, key _ _ _ _ (unit_H (S.hA e)) (unit_H (S.hB e))]
    exact upd _ hs (Or.inl rfl)

noncomputable def Cs (β : ℝ) (k : ℕ) (i j : ι) : ℝ :=
  (β / Rank.n) / (Rank.n / 2 - k * β / Rank.n) * (mult S i j : ℝ)

theorem slab_infl (β : ℝ) (hβ : 0 ≤ β) (k : ℕ) (hk : ∀ i, (inc S i).card ≤ k)
    (hh : k * β / (Rank.n : ℝ) < Rank.n / 2) : InflL (slabH S β) (Cs S β k) := by
  intro i j hji U v X hX e h D hb D0 hlip
  have n0 : (0:ℝ) < Rank.n := rank_pos
  have c0 : 0 ≤ β / Rank.n := div_nonneg hβ n0.le
  have κp : 0 < (Rank.n : ℝ) / 2 - k * β / Rank.n := by linarith
  set V := Function.update U j v with hV
  set K : Mt := sforce S β V i - sforce S β U i with hK
  have sum : sforce S β V i = sforce S β U i + K := by rw [hK]; abel
  have inf := link_influence (k * β / Rank.n)
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hβ) n0.le) hh
    (sforce S β U i) K (sforce_opLe S β hβ k hk U i) h hb.1 D D0 (lipG_lipS hlip)
  rw [← sum, ← slab_nu S β, ← slab_nu S β] at inf
  have dist : ‖(v : Mt) - (U j : Mt)‖ ≤ ‖X‖ := by
    have : (v : Mt) - U j = (exp X - 1) * (U j : Mt) := by
      rw [e, Matrix.sub_mul, Matrix.one_mul]
    rw [this, norm_unitary_right (isSU_val _)]
    exact YM.Curv.exp_sub_one_le X hX.1
  have Kb : ‖K‖ ≤ (β / Rank.n) * ((mult S i j : ℝ) * ‖X‖) := by
    have e1 : K = (β / Rank.n : ℝ) • ∑ e ∈ inc S i, (other S V i e - other S U i e) := by
      rw [hK]; unfold sforce; rw [← smul_sub, Finset.sum_sub_distrib]
    rw [e1, norm_smul, Real.norm_of_nonneg c0]
    refine mul_le_mul_of_nonneg_left ?_ c0
    refine (norm_sum_le _ _).trans ?_
    have step : ∀ e ∈ inc S i, ‖other S V i e - other S U i e‖
        ≤ if (S.src e = j ∨ S.tgt e = j) then ‖X‖ else 0 := by
      intro e he
      refine (other_diff S U i j v hji e he).trans ?_
      split_ifs
      · exact dist
      · exact le_rfl
    refine (Finset.sum_le_sum step).trans (le_of_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  refine inf.trans ?_
  unfold Cs
  have a := mul_le_mul_of_nonneg_right Kb D0
  refine (div_le_div_of_nonneg_right a κp.le).trans (le_of_eq ?_)
  ring

theorem row_mult (k : ℕ) (hk : ∀ i, (inc S i).card ≤ k) (i : ι) :
    ∑ j ∈ Finset.univ.erase i, mult S i j ≤ k := by
  refine le_trans ?_ (hk i)
  unfold mult
  rw [← Finset.card_biUnion]
  · refine Finset.card_le_card fun e he => ?_
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 he
    exact (Finset.mem_filter.1 hj).1
  · intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro e h1 h2
    have m := (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
    have x := (Finset.mem_filter.1 h1).2
    have y := (Finset.mem_filter.1 h2).2
    have na : a ≠ i := (Finset.mem_erase.1 ha).1
    have nb : b ≠ i := (Finset.mem_erase.1 hb).1
    rcases m with m | m <;> rcases x with x | x <;> rcases y with y | y
    all_goals first
      | exact hab (x.symm.trans y)
      | exact na (x.symm.trans m)
      | exact nb (y.symm.trans m)

/-- Dobrushin row sum of the slab model with `k = 6` neighbours -/
noncomputable def theta6 (β : ℝ) : ℝ := 12 * β / ((Rank.n : ℝ) ^ 2 - 12 * β)

theorem window6 (β : ℝ) (hβ : 0 ≤ β) (h : 24 * β < (Rank.n : ℝ) ^ 2) :
    ((6:ℕ):ℝ) * β / (Rank.n : ℝ) < Rank.n / 2 ∧ 0 ≤ theta6 β ∧ theta6 β < 1 ∧
      ((6:ℕ):ℝ) * ((β / Rank.n) / (Rank.n / 2 - ((6:ℕ):ℝ) * β / Rank.n)) = theta6 β := by
  have n0 : (0:ℝ) < Rank.n := rank_pos
  have d : 0 < (Rank.n : ℝ) ^ 2 - 12 * β := by linarith
  have h1 : ((6:ℕ):ℝ) * β / (Rank.n : ℝ) < Rank.n / 2 := by
    rw [div_lt_iff₀ n0]; push_cast; nlinarith
  refine ⟨h1, div_nonneg (by linarith) d.le, ?_, ?_⟩
  · unfold theta6; rw [div_lt_one d]; linarith
  · unfold theta6
    push_cast
    have e : (Rank.n : ℝ) / 2 - 6 * β / Rank.n = ((Rank.n : ℝ) ^ 2 - 12 * β) / (2 * Rank.n) := by
      field_simp; ring
    rw [e]
    have := n0.ne'
    have := d.ne'
    field_simp
    ring

/-! ## centre symmetry -/

theorem exists_centre : ∃ z : SUc, ∃ ζ : ℂ, ζ ≠ 1 ∧ (z : Mt) = ζ • (1 : Mt) ∧ star ζ * ζ = 1 := by
  have n3 : 2 < Rank.n := Rank.two_lt
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / Rank.n) with hζ
  have prim := Complex.isPrimitiveRoot_exp Rank.n (by omega)
  have pow : ζ ^ Rank.n = 1 := prim.pow_eq_one
  have ne1 : ζ ≠ 1 := prim.ne_one (by omega)
  have un : star ζ * ζ = 1 := by
    have : ‖ζ‖ = 1 := prim.norm'_eq_one (by omega)
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, this]
    norm_num
  have su : IsSU (ζ • (1 : Mt)) := by
    constructor
    · rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, un,
        one_smul]
    · rw [det_smul, det_one, mul_one, Fintype.card_fin, pow]
  exact ⟨mk _ su, ζ, ne1, rfl, un⟩

theorem slabH_centre (β : ℝ) (z : SUc) (ζ : ℂ) (hz : (z : Mt) = ζ • (1 : Mt))
    (un : star ζ * ζ = 1) (Q : ι → SUc) : slabH S β (fun i => z * Q i) = slabH S β Q := by
  have v : ∀ i, ((z * Q i : SUc) : Mt) = ζ • (Q i : Mt) := fun i => by
    have : ((z * Q i : SUc) : Mt) = (z : Mt) * (Q i : Mt) := rfl
    rw [this, hz, Matrix.smul_mul, Matrix.one_mul]
  have un' : ζ * star ζ = 1 := by rw [mul_comm]; exact un
  have t : ∀ e, term S (fun i => z * Q i) e = term S Q e := fun e => by
    show (trace (((z * Q (S.src e) : SUc) : Mt) * S.A e * (((z * Q (S.tgt e) : SUc) : Mt))ᴴ * S.B e)).re
      = (trace ((Q (S.src e) : Mt) * S.A e * ((Q (S.tgt e) : Mt))ᴴ * S.B e)).re
    rw [v, v, conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, un, un', one_smul]
  exact congrArg (fun s => (β / (Rank.n : ℝ)) * s) (Finset.sum_congr rfl fun e _ => t e)

/-- a function which picks up the factor `ζ` under the centre has mean zero -/
theorem centre_mean (β : ℝ) (i : ι) (a b : Fin Rank.n) (φ : ℂ →L[ℝ] ℝ) :
    Dob.mu haarSU3 (slabH S β) (fun Q => φ ((Q i : Mt) a b)) = 0 := by
  obtain ⟨z, ζ, ne1, hz, un⟩ := exists_centre
  have mp : MeasurePreserving (fun (Q : ι → SUc) (k : ι) => z * Q k)
      (Measure.pi fun _ : ι => haarSU3) (Measure.pi fun _ : ι => haarSU3) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_mul_left haarSU3 z
  have emb : MeasurableEmbedding (fun (Q : ι → SUc) (k : ι) => z * Q k) :=
    (MeasurableEquiv.piCongrRight fun _ : ι => MeasurableEquiv.mulLeft z).measurableEmbedding
  set J : ℂ := ∫ Q : ι → SUc, ((Q i : Mt) a b) * (Real.exp (slabH S β Q) : ℂ)
    ∂(Measure.pi fun _ : ι => haarSU3) with hJ
  have Jz : J = ζ * J := by
    conv_lhs => rw [hJ, ← mp.integral_comp emb]
    rw [hJ, ← integral_const_mul]
    congr 1
    funext Q
    have : ((z * Q i : SUc) : Mt) a b = ζ * (Q i : Mt) a b := by
      have : ((z * Q i : SUc) : Mt) = (z : Mt) * (Q i : Mt) := rfl
      rw [this, hz, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    rw [this, slabH_centre S β z ζ hz un, mul_assoc]
  have J0 : J = 0 := by
    have : (1 - ζ) * J = 0 := by rw [sub_mul, one_mul, ← Jz, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm ne1))
  have int : Integrable (fun Q : ι → SUc => ((Q i : Mt) a b) * (Real.exp (slabH S β Q) : ℂ))
      (Measure.pi fun _ : ι => haarSU3) := by
    have c1 : Continuous (fun Q : ι → SUc => ((Q i : Mt) a b)) :=
      (continuous_subtype_val.comp (continuous_apply i)).matrix_elem a b
    have c2 : Continuous (slabH S β) := by
      unfold slabH term
      refine continuous_const.mul (continuous_finsetSum _ fun e _ => ?_)
      refine Complex.continuous_re.comp (Continuous.matrix_trace ?_)
      exact (((continuous_subtype_val.comp (continuous_apply _)).matrix_mul
        continuous_const).matrix_mul
        (continuous_subtype_val.comp (continuous_apply _)).matrix_conjTranspose).matrix_mul
        continuous_const
    exact (c1.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp c2))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold Dob.mu Dob.Ez
  have : ∫ Q : ι → SUc, φ ((Q i : Mt) a b) * Real.exp (slabH S β Q)
      ∂(Measure.pi fun _ : ι => haarSU3) = φ J := by
    rw [hJ, ← φ.integral_comp_comm int]
    congr 1
    funext Q
    rw [mul_comm ((Q i : Mt) a b), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
  change (∫ Q : ι → SUc, φ ((Q i : Mt) a b) * Real.exp (slabH S β Q)
      ∂(Measure.pi fun _ : ι => haarSU3)) / _ = 0
  rw [this, J0, map_zero, zero_div]

/-! ## decay of two-point functions -/

theorem entry_le (A : Mt) (a b : Fin Rank.n) : ‖A a b‖ ≤ ‖A‖ := by
  have h1 : ‖A a b‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [YM.Curv.norm_sq_eq_fsq]
    simp only [YM.Curv.fsq]
    rw [← Complex.normSq_eq_norm_sq]
    refine le_trans ?_ (Finset.single_le_sum (f := fun x => ∑ y, Complex.normSq (A x y))
      (fun x _ => Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun y => Complex.normSq (A a y))
      (fun y _ => Complex.normSq_nonneg _) (Finset.mem_univ b)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

theorem entry_le_one (u : SUc) (a b : Fin Rank.n) : ‖(u : Mt) a b‖ ≤ 1 := by
  have h : ∑ x, Complex.normSq ((u : Mt) x b) = 1 := by
    have h1 := congrFun (congrFun (isSU_val u).1 b) b
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.re_sum, Complex.one_re] at h2
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h2
    rw [conjTranspose_apply, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have h3 : Complex.normSq ((u : Mt) a b) ≤ 1 := h ▸ Finset.single_le_sum
    (f := fun x => Complex.normSq ((u : Mt) x b)) (fun _ _ => Complex.normSq_nonneg _)
    (Finset.mem_univ a)
  rw [Complex.normSq_eq_norm_sq] at h3
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by rwa [one_pow])

/-- **The Durhuus–Fröhlich condition.** Two-point functions of matrix entries in the slab model
decay exponentially, uniformly in the frozen fields and the size of the graph. -/
theorem slab_two_point (β : ℝ) (h0 : 0 ≤ β) (h1 : 24 * β < (Rank.n : ℝ) ^ 2)
    (hk : ∀ i, (inc S i).card ≤ 6) {D : ℝ} (D0 : 0 ≤ D)
    (hD : ∀ (l : ℝ), 0 ≤ l → ∀ g : SUc → ℝ, LipG l g → ∀ x y : SUc, |g x - g y| ≤ l * D)
    (x y : ι) (d : ι → ℕ) (R : ℕ) (hx : d x = 0) (hy : R ≤ d y)
    (hstep : ∀ e, d (S.src e) ≤ d (S.tgt e) + 1 ∧ d (S.tgt e) ≤ d (S.src e) + 1)
    (a b a' b' : Fin Rank.n) (φ ψ : ℂ →L[ℝ] ℝ) (hφ : ∀ w, |φ w| ≤ ‖w‖) (hψ : ∀ w, |ψ w| ≤ ‖w‖) :
    |Dob.mu haarSU3 (slabH S β) (fun Q => φ ((Q x : Mt) a b) * ψ ((Q y : Mt) a' b'))|
      ≤ 4 * D * (1 / (1 - 2 * theta6 β / (1 + theta6 β))) * ((1 + theta6 β) / 2) ^ R := by
  obtain ⟨hh, t0, t1, te⟩ := window6 β h0 h1
  have n0 : (0:ℝ) < Rank.n := rank_pos
  have κp : 0 < (Rank.n : ℝ) / 2 - ((6:ℕ):ℝ) * β / Rank.n := by linarith
  have c0 : 0 ≤ (β / Rank.n) / (Rank.n / 2 - ((6:ℕ):ℝ) * β / Rank.n) :=
    div_nonneg (div_nonneg h0 n0.le) κp.le
  have hC : ∀ i j : ι, 0 ≤ Cs S β 6 i j := fun i j => mul_nonneg c0 (Nat.cast_nonneg _)
  have hsum : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, Cs S β 6 i j ≤ theta6 β := by
    intro i
    unfold Cs
    rw [← Finset.mul_sum, ← te]
    have hS : (∑ j ∈ Finset.univ.erase i, (mult S i j : ℝ)) ≤ ((6:ℕ):ℝ) := by
      exact_mod_cast row_mult S 6 hk i
    exact (mul_le_mul_of_nonneg_left hS c0).trans (le_of_eq (mul_comm _ _))
  have bddOf : ∀ (i : ι) (c d' : Fin Rank.n) (χ : ℂ →L[ℝ] ℝ), (∀ w, |χ w| ≤ ‖w‖) →
      Dob.Bdd (fun Q : ι → SUc => χ ((Q i : Mt) c d')) := by
    intro i c d' χ hχ
    refine ⟨(χ.continuous.comp
      ((continuous_subtype_val.comp (continuous_apply i)).matrix_elem c d')).measurable, 1, ?_⟩
    exact fun Q => (hχ _).trans (entry_le_one _ _ _)
  set f : (ι → SUc) → ℝ := fun Q => φ ((Q x : Mt) a b) with hf
  set g : (ι → SUc) → ℝ := fun Q => ψ ((Q y : Mt) a' b') with hg
  set δ : ι → ℝ := fun j => if j = x then 1 else 0 with hδ
  have hosc : LOsc f δ := by
    intro j U
    by_cases hj : j = x
    · have : δ j = 1 := by rw [hδ]; exact if_pos hj
      rw [this]
      refine lipG_of_dist zero_le_one fun u v => ?_
      simp only [hf, hj, Function.update_self]
      rw [← map_sub, one_mul]
      refine (hφ _).trans ?_
      exact entry_le ((v : Mt) - (u : Mt)) a b
    · have : δ j = 0 := by rw [hδ]; exact if_neg hj
      rw [this]
      intro u v X _ _
      simp only [hf, Function.update_of_ne (Ne.symm hj), sub_self, abs_zero, zero_mul, le_refl]
  have key := dobrushin_L D0 hD (slab_bdd S β) hC (slab_infl S β h0 6 hk hh) {x} {y} d R
    (fun i hi => by rw [Finset.mem_singleton.1 hi]; exact hx)
    (fun i hi => by rw [Finset.mem_singleton.1 hi]; exact hy)
    (fun i j _ hne => by
      have hm : mult S i j ≠ 0 := fun h => hne (by simp [Cs, h])
      obtain ⟨e, he⟩ := Finset.card_ne_zero.1 hm
      obtain ⟨he1, hj⟩ := Finset.mem_filter.1 he
      have hi := (Finset.mem_filter.1 he1).2
      have s := hstep e
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [← hi, ← hj] <;> omega)
    t0 t1 hsum (f := f) (g := g) (bddOf x a b φ hφ) (bddOf y a' b' ψ hψ) (δ := δ)
    (fun j => by rw [hδ]; dsimp only; split_ifs <;> norm_num) hosc
    (fun j hj => by rw [hδ]; exact if_neg (fun h => hj (Finset.mem_singleton.2 h)))
    (fun U V hUV => by simp only [hg, hUV y (Finset.mem_singleton_self y)])
    (M := 2) zero_le_two
    (fun U V => by
      have a1 : |g U| ≤ 1 := (hψ _).trans (entry_le_one _ _ _)
      have a2 : |g V| ≤ 1 := (hψ _).trans (entry_le_one _ _ _)
      calc |g U - g V| ≤ |g U| + |g V| := abs_sub _ _
        _ ≤ 2 := by linarith)
  have m0 : Dob.mu haarSU3 (slabH S β) f = 0 := centre_mean S β x a b φ
  have sδ : ∑ j, δ j = 1 := by
    rw [hδ]; simp
  rw [m0, zero_mul, sub_zero, sδ] at key
  refine key.trans (le_of_eq ?_)
  ring

/-! ## the three dimensional periodic slice -/

section Torus
variable {L : ℕ} [NeZero L]

abbrev Site (L : ℕ) := Fin 3 → Fin L

def shift (x : Site L) (μ : Fin 3) : Site L := Function.update x μ (x μ + 1)

theorem shift_ne (hL : 2 ≤ L) (x : Site L) (μ : Fin 3) : x ≠ shift x μ := by
  intro h
  have h1 := congrFun h μ
  unfold shift at h1
  rw [Function.update_self] at h1
  have h2 : (1 : Fin L) = 0 := by
    have := congrArg (fun t => t - x μ) h1
    simpa using this.symm
  have h3 := congrArg Fin.val h2
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h3
  omega

def torus (hL : 2 ≤ L) (A B : Site L × Fin 3 → Mt) (hA : ∀ e, (A e)ᴴ * A e = 1)
    (hB : ∀ e, (B e)ᴴ * B e = 1) : Slab (Site L) (Site L × Fin 3) where
  src e := e.1
  tgt e := shift e.1 e.2
  ne e := shift_ne hL e.1 e.2
  A := A
  B := B
  hA := hA
  hB := hB

theorem torus_deg (hL : 2 ≤ L) (A B : Site L × Fin 3 → Mt) (hA : ∀ e, (A e)ᴴ * A e = 1)
    (hB : ∀ e, (B e)ᴴ * B e = 1) (i : Site L) : (inc (torus hL A B hA hB) i).card ≤ 6 := by
  have sub : inc (torus hL A B hA hB) i
      ⊆ (Finset.univ.image fun μ : Fin 3 => (i, μ))
        ∪ (Finset.univ.image fun μ : Fin 3 => (Function.update i μ (i μ - 1), μ)) := by
    intro e he
    have h := (Finset.mem_filter.1 he).2
    rw [Finset.mem_union]
    rcases h with h | h
    · refine Or.inl (Finset.mem_image.2 ⟨e.2, Finset.mem_univ _, ?_⟩)
      have : e.1 = i := h
      rw [← this]
    · refine Or.inr (Finset.mem_image.2 ⟨e.2, Finset.mem_univ _, ?_⟩)
      have h' : shift e.1 e.2 = i := h
      have : Function.update i e.2 (i e.2 - 1) = e.1 := by
        rw [← h']
        unfold shift
        rw [Function.update_self, add_sub_cancel_right, Function.update_idem,
          Function.update_eq_self]
      rw [this]
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  have a := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3)))
    (f := fun μ : Fin 3 => (i, μ))
  have b := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3)))
    (f := fun μ : Fin 3 => (Function.update i μ (i μ - 1), μ))
  simp only [Finset.card_univ, Fintype.card_fin] at a b
  omega

/-- periodic `ℓ¹` distance on the slice -/
def tdist (x y : Site L) : ℕ := ∑ μ, Wil.cdist (x μ) (y μ)

theorem tdist_self (x : Site L) : tdist x x = 0 :=
  Finset.sum_eq_zero fun μ _ => Wil.cdist_self (x μ)

theorem tdist_step (x z : Site L) (μ : Fin 3) :
    tdist x z ≤ tdist x (shift z μ) + 1 ∧ tdist x (shift z μ) ≤ tdist x z + 1 := by
  have split : ∀ w : Site L, tdist x w
      = Wil.cdist (x μ) (w μ) + ∑ ν ∈ Finset.univ.erase μ, Wil.cdist (x ν) (w ν) := fun w =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ μ)).symm
  have rest : ∑ ν ∈ Finset.univ.erase μ, Wil.cdist (x ν) (shift z μ ν)
      = ∑ ν ∈ Finset.univ.erase μ, Wil.cdist (x ν) (z ν) := by
    refine Finset.sum_congr rfl fun ν hν => ?_
    unfold shift
    rw [Function.update_of_ne (Finset.mem_erase.1 hν).1]
  have at_μ : shift z μ μ = z μ + 1 := by unfold shift; rw [Function.update_self]
  have c := Wil.cdist_succ (x μ) (z μ)
  rw [split z, split (shift z μ), rest, at_μ]
  omega

end Torus

end YMN.N2

/-- **Slab mass gap for every `SU(Nc)`, `Nc ≥ 3`, when `24 β < Nc²`.**
The constant `C` and the rate do not depend on the lattice size `L` or on the frozen fields. -/
theorem slab_mass_gap_SUN (Nc : ℕ) (hNc : 3 ≤ Nc) (β : ℝ) (h0 : 0 ≤ β)
    (h1 : 24 * β < (Nc : ℝ) ^ 2) :
    letI : YMN.Rank := ⟨Nc, hNc⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (hL : 2 ≤ L)
      (A B : YMN.N2.Site L × Fin 3 → YM.Step.Mt)
      (hA : ∀ e, (A e).conjTranspose * A e = 1) (hB : ∀ e, (B e).conjTranspose * B e = 1)
      (x y : YMN.N2.Site L) (a b a' b' : Fin Nc) (φ ψ : ℂ →L[ℝ] ℝ),
      (∀ w, |φ w| ≤ ‖w‖) → (∀ w, |ψ w| ≤ ‖w‖) →
      |YMN.Dob.mu YMN.haarSU3 (YMN.N2.slabH (YMN.N2.torus hL A B hA hB) β)
          (fun Q => φ ((Q x).1 a b) * ψ ((Q y).1 a' b'))|
        ≤ C * ((1 + 12 * β / ((Nc : ℝ) ^ 2 - 12 * β)) / 2) ^ (YMN.N2.tdist x y) := by
  letI : YMN.Rank := ⟨Nc, hNc⟩
  obtain ⟨D, D0, hD⟩ := YMN.N2.lipG_diam
  have w := YMN.N2.window6 β h0 h1
  have den : 0 < 1 - 2 * YMN.N2.theta6 β / (1 + YMN.N2.theta6 β) := by
    obtain ⟨_, t0, t1, _⟩ := w
    have : 2 * YMN.N2.theta6 β / (1 + YMN.N2.theta6 β) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith
  refine ⟨4 * D * (1 / (1 - 2 * YMN.N2.theta6 β / (1 + YMN.N2.theta6 β))),
    mul_nonneg (mul_nonneg (by norm_num) D0) (div_nonneg zero_le_one den.le), ?_⟩
  intro L _ hL A B hA hB x y a b a' b' φ ψ hφ hψ
  exact YMN.N2.slab_two_point (YMN.N2.torus hL A B hA hB) β h0 h1
    (YMN.N2.torus_deg hL A B hA hB) D0 hD x y (YMN.N2.tdist x) (YMN.N2.tdist x y)
    (YMN.N2.tdist_self x) le_rfl (fun e => YMN.N2.tdist_step x e.1 e.2) a b a' b' φ ψ hφ hψ

#print axioms slab_mass_gap_SUN
