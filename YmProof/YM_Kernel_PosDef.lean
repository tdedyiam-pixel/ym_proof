import Mathlib
import YmProof.YM_Lattice_Measure

open Filter Topology

namespace YM

def PSDKernel {X : Type*} (k : X → X → ℝ) : Prop :=
  ∀ (s : Finset X) (c : X → ℝ), 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * k i j

def GramKernel {X : Type*} (k : X → X → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (F : X → ι → ℝ), ∀ x y, k x y = ∑ a, F x a * F y a

namespace GramKernel
variable {X : Type*}

theorem psd {k : X → X → ℝ} (h : GramKernel k) : PSDKernel k := by
  obtain ⟨ι, hι, F, hF⟩ := h
  intro s c
  have e : ∑ i ∈ s, ∑ j ∈ s, c i * c j * k i j
      = ∑ a, (∑ i ∈ s, c i * F i a) * (∑ j ∈ s, c j * F j a) := by
    calc ∑ i ∈ s, ∑ j ∈ s, c i * c j * k i j
        = ∑ i ∈ s, ∑ j ∈ s, ∑ a, (c i * F i a) * (c j * F j a) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hF, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ i ∈ s, ∑ a, ∑ j ∈ s, (c i * F i a) * (c j * F j a) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a, ∑ i ∈ s, ∑ j ∈ s, (c i * F i a) * (c j * F j a) := Finset.sum_comm
      _ = ∑ a, (∑ i ∈ s, c i * F i a) * (∑ j ∈ s, c j * F j a) :=
          Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul_sum]
  rw [e]
  exact Finset.sum_nonneg fun a _ => mul_self_nonneg _

theorem const_one : GramKernel (fun _ _ : X => (1 : ℝ)) :=
  ⟨Unit, inferInstance, fun _ _ => 1, fun x y => by simp⟩

theorem add {k l : X → X → ℝ} (hk : GramKernel k) (hl : GramKernel l) :
    GramKernel (fun x y => k x y + l x y) := by
  obtain ⟨ι, hι, F, hF⟩ := hk
  obtain ⟨κ, hκ, G, hG⟩ := hl
  refine ⟨ι ⊕ κ, inferInstance, fun x => Sum.elim (F x) (G x), fun x y => ?_⟩
  dsimp only
  rw [Fintype.sum_sum_type, hF, hG]
  simp

theorem mul {k l : X → X → ℝ} (hk : GramKernel k) (hl : GramKernel l) :
    GramKernel (fun x y => k x y * l x y) := by
  obtain ⟨ι, hι, F, hF⟩ := hk
  obtain ⟨κ, hκ, G, hG⟩ := hl
  refine ⟨ι × κ, inferInstance, fun x p => F x p.1 * G x p.2, fun x y => ?_⟩
  dsimp only
  rw [hF, hG, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem smul_nonneg {k : X → X → ℝ} (hk : GramKernel k) {c : ℝ} (hc : 0 ≤ c) :
    GramKernel (fun x y => c * k x y) := by
  obtain ⟨ι, hι, F, hF⟩ := hk
  refine ⟨ι, hι, fun x a => Real.sqrt c * F x a, fun x y => ?_⟩
  dsimp only
  rw [hF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc
  calc c * (F x a * F y a) = (Real.sqrt c * Real.sqrt c) * (F x a * F y a) := by rw [this]
    _ = _ := by ring

theorem pow {k : X → X → ℝ} (hk : GramKernel k) (n : ℕ) :
    GramKernel (fun x y => k x y ^ n) := by
  induction n with
  | zero => simpa using (const_one (X := X))
  | succ n ih =>
    have := ih.mul hk
    simpa [pow_succ] using this

theorem comap {Y : Type*} {k : X → X → ℝ} (hk : GramKernel k) (f : Y → X) :
    GramKernel (fun y z => k (f y) (f z)) := by
  obtain ⟨ι, hι, F, hF⟩ := hk
  exact ⟨ι, hι, fun y => F (f y), fun y z => hF _ _⟩

theorem congr_fun {k l : X → X → ℝ} (hk : GramKernel k) (h : ∀ x y, k x y = l x y) :
    GramKernel l := by
  have : k = l := funext fun x => funext fun y => h x y
  exact this ▸ hk

theorem finset_sum {ι : Type*} (s : Finset ι) {k : ι → X → X → ℝ}
    (h : ∀ i ∈ s, GramKernel (k i)) : GramKernel (fun x y => ∑ i ∈ s, k i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Empty, inferInstance, fun _ _ => 0, fun x y => by simp⟩
  | insert a s ha ih =>
    have h1 : GramKernel (k a) := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

end GramKernel

namespace PSDKernel
variable {X : Type*}

theorem conj {k : X → X → ℝ} (h : PSDKernel k) (g : X → ℝ) :
    PSDKernel (fun x y => g x * g y * k x y) := by
  intro s c
  have := h s (fun i => c i * g i)
  exact le_of_le_of_eq this
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

end PSDKernel

private lemma tendsto_sum_aux {ι : Type*} (s : Finset ι) (f : ℕ → ι → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n => ∑ i ∈ s, f n i) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem psd_exp_of_gram {X : Type*} {K : X → X → ℝ} (hK : GramKernel K) {β : ℝ} (hβ : 0 ≤ β) :
    PSDKernel (fun x y => Real.exp (β * K x y)) := by
  let S : ℕ → X → X → ℝ := fun N x y =>
    ∑ n ∈ Finset.range N, (β * K x y) ^ n / (Nat.factorial n : ℝ)
  have hSg : ∀ N, GramKernel (S N) := by
    intro N
    refine GramKernel.finset_sum (Finset.range N) (fun n _ => ?_)
    have h1 := (hK.pow n).smul_nonneg (c := β ^ n / (Nat.factorial n : ℝ))
      (div_nonneg (pow_nonneg hβ n) (Nat.cast_nonneg _))
    refine h1.congr_fun ?_
    intro x y
    first | ring | (rw [mul_pow]; ring)
  have hlim : ∀ x y, Tendsto (fun N => S N x y) atTop (𝓝 (Real.exp (β * K x y))) := by
    intro x y
    have hs : HasSum (fun n : ℕ => (β * K x y) ^ n / (Nat.factorial n : ℝ))
        (Real.exp (β * K x y)) := by
      rw [Real.exp_eq_exp_ℝ]
      first
        | exact NormedSpace.expSeries_div_hasSum_exp ℝ _
        | exact NormedSpace.expSeries_div_hasSum_exp _
    exact hs.tendsto_sum_nat
  intro s c
  have ht : Tendsto (fun N => ∑ i ∈ s, ∑ j ∈ s, c i * c j * S N i j) atTop
      (𝓝 (∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.exp (β * K i j))) := by
    refine tendsto_sum_aux s _ _ fun i _ => tendsto_sum_aux s _ _ fun j _ => ?_
    exact (hlim i j).const_mul _
  exact ge_of_tendsto ht (Eventually.of_forall fun N => (hSg N).psd s c)

section SU2Link

theorem retr_star_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ((star A * B).trace).re =
      ∑ i : Fin 2, ∑ j : Fin 2, ((A j i).re * (B j i).re + (A j i).im * (B j i).im) := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]

theorem coe_inv_mul (U V : SU2) :
    (((U⁻¹ * V : SU2)) : Matrix (Fin 2) (Fin 2) ℂ)
      = star (U : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ) := by
  rfl

theorem halfReTr_inv_mul (U V : SU2) :
    halfReTr (U⁻¹ * V) =
      (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
        (((U : Matrix (Fin 2) (Fin 2) ℂ) j i).re * ((V : Matrix (Fin 2) (Fin 2) ℂ) j i).re
         + ((U : Matrix (Fin 2) (Fin 2) ℂ) j i).im * ((V : Matrix (Fin 2) (Fin 2) ℂ) j i).im) := by
  rw [← retr_star_mul, ← coe_inv_mul]
  unfold halfReTr
  simp [Matrix.trace, Fin.sum_univ_two]
  ring

theorem gram_halfReTr : GramKernel (fun U V : SU2 => halfReTr (U⁻¹ * V)) := by
  have g0 : GramKernel (fun U V : SU2 =>
      ∑ i : Fin 2, ∑ j : Fin 2,
        (((U : Matrix (Fin 2) (Fin 2) ℂ) j i).re * ((V : Matrix (Fin 2) (Fin 2) ℂ) j i).re
         + ((U : Matrix (Fin 2) (Fin 2) ℂ) j i).im * ((V : Matrix (Fin 2) (Fin 2) ℂ) j i).im)) := by
    refine ⟨Fin 2 × Fin 2 × Bool, inferInstance,
      fun U a => if a.2.2 then ((U : Matrix (Fin 2) (Fin 2) ℂ) a.2.1 a.1).re
                 else ((U : Matrix (Fin 2) (Fin 2) ℂ) a.2.1 a.1).im, fun U V => ?_⟩
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have g1 := g0.smul_nonneg (c := (1 / 2 : ℝ)) (by norm_num)
  exact g1.congr_fun fun U V => (halfReTr_inv_mul U V).symm

theorem psd_link (β : ℝ) (hβ : 0 ≤ β) :
    PSDKernel (fun U V : SU2 => Real.exp (β * halfReTr (U⁻¹ * V))) :=
  psd_exp_of_gram gram_halfReTr hβ

theorem psd_sliceKernel {ι : Type*} [Fintype ι] (β : ℝ) (hβ : 0 ≤ β) (g : (ι → SU2) → ℝ) :
    PSDKernel (fun u v : ι → SU2 =>
      g u * g v * ∏ l : ι, Real.exp (β * halfReTr ((u l)⁻¹ * v l))) := by
  have hG : GramKernel (fun u v : ι → SU2 => ∑ l : ι, halfReTr ((u l)⁻¹ * v l)) :=
    GramKernel.finset_sum Finset.univ fun l _ => gram_halfReTr.comap (fun u : ι → SU2 => u l)
  have hP := psd_exp_of_gram hG hβ
  have hP' : PSDKernel (fun u v : ι → SU2 =>
      ∏ l : ι, Real.exp (β * halfReTr ((u l)⁻¹ * v l))) := by
    intro s c
    have := hP s c
    refine le_of_le_of_eq this (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    dsimp only
    rw [Finset.mul_sum, Real.exp_sum]
  exact hP'.conj g

end SU2Link

end YM