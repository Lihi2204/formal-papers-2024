module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Maleki Almani, Foad Shokrollahi,
   Tommi Sottinen, "Hedging in Jump Diffusion Model with Transaction Costs", arXiv:2408.10785
   (v1), https://arxiv.org/abs/2408.10785. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10785.JumpDiffusion
public import TauCeti.Probability.Distributions.Gaussian.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Tilted
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi

/-!
# Conditional Moments and Conditional Expectations for Jump-Diffusion Models

This module formalizes the conditional prediction lemmas from Section 2 (Preliminaries) of
Almani, Shokrollahi, and Sottinen, *Hedging in Jump Diffusion Model with Transaction Costs*
(`arXiv:2408.10785v1`), with respect to the joint jump-diffusion filtration
`ℱ_u = jumpDiffusionFiltration W N ξ ... u`.

## Main declarations

* `Papers.«arxiv-2408.10785».integrable_one_add_pow_iff_forall_integrable_pow` — equivalence
  between integrability of `(1 + x) ^ k` and integrability of all moments `x ^ j` (`j ≤ k`) under
  a probability measure supported on `(-1, ∞)`.
* `Papers.«arxiv-2408.10785».IsJumpDiffusion.condExp_bsPrice_pow` — conditional `k`-th moment of
  the geometric Brownian motion component `S^BS_t` given `ℱ_u` (`eq: hat_BSk`).
* `Papers.«arxiv-2408.10785».IsJumpDiffusion.condExp_jdPrice_pow` — conditional `k`-th moment of
  the jump-diffusion price `S_t` given `ℱ_u` (`eq: hat_Sk`), together with specializations
  `condExp_jdPrice_one` (`eq: hat_S`) and `condExp_jdPrice_two` (`eq: hat_S2`).
* `Papers.«arxiv-2408.10785».IsJumpDiffusion.condExp_comp_bsPrice` and
  `Papers.«arxiv-2408.10785».IsJumpDiffusion.condExp_comp_bsPrice_pdf` — conditional expectation
  of `f(t, S^BS_t)` given `ℱ_u` (`eq: hat_f`), in measure and Gaussian density forms.
* `Papers.«arxiv-2408.10785».IsJumpDiffusion.condExp_jdPrice_mul_comp_bsPrice` and
  `Papers.«arxiv-2408.10785».IsJumpDiffusion.condExp_jdPrice_mul_comp_bsPrice_pdf` — conditional
  expectation of `S_t · f(t, S^BS_t)` given `ℱ_u` (`eq: hat_sf`), in measure and density forms.

## Source correspondence

* `HedgingWJ.tex` lines 234--304 (Section 2): Lemma 2.1 (`lmm: Con_Moments`, equations
  `eq: hat_Sk`, `eq: hat_BSk`, `eq: hat_S`, `eq: hat_S2`) and Lemma 2.2 (`lmm: Con_f`, equations
  `eq: hat_f`, `eq: hat_sf`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2408_10785

/-! ### 1. Jump Moment Integrability and Binomial Expansion -/

section JumpMoments

private lemma one_add_pow_eq_sum (x : ℝ) (k : ℕ) :
    (1 + x) ^ k = ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * x ^ j := by
  rw [add_comm 1 x, add_pow]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [one_pow, mul_one]; ring

private lemma integrable_finset_sum_real {F : Measure ℝ} {ι : Type*} (s : Finset ι)
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, Integrable (g i) F) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {F : Measure ℝ} {ι : Type*} (s : Finset ι)
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, Integrable (g i) F) :
    ∫ x, ∑ i ∈ s, g i x ∂F = ∑ i ∈ s, ∫ x, g i x ∂F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Integrability of `x ^ j` for all `j ≤ k` implies integrability of `(1 + x) ^ k`. -/
theorem integrable_one_add_pow_of_forall_integrable_pow {F : Measure ℝ} {k : ℕ}
    (hmom : ∀ j ≤ k, Integrable (fun x : ℝ ↦ x ^ j) F) :
    Integrable (fun x : ℝ ↦ (1 + x) ^ k) F := by
  simp_rw [one_add_pow_eq_sum _ k]
  exact integrable_finset_sum_real _ fun j hj ↦
    (hmom j (Nat.le_of_lt_succ (Finset.mem_range.1 hj))).const_mul _

/-- Under a probability measure `F` supported on `(-1, ∞)`, integrability of `(1 + x) ^ k`
implies integrability of `x ^ j` for all `j ≤ k`. -/
theorem forall_integrable_pow_of_integrable_one_add_pow {F : Measure ℝ} [IsProbabilityMeasure F]
    (hpos : ∀ᵐ x ∂F, -1 < x) {k : ℕ} (hint : Integrable (fun x : ℝ ↦ (1 + x) ^ k) F) :
    ∀ j ≤ k, Integrable (fun x : ℝ ↦ x ^ j) F := by
  intro j hjk
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ j) F := by fun_prop
  have hdom : Integrable (fun x : ℝ ↦ (2 : ℝ) ^ j * (1 + (1 + x) ^ k)) F :=
    ((integrable_const (1 : ℝ)).add hint).const_mul ((2 : ℝ) ^ j)
  refine hdom.mono' hmeas ?_
  filter_upwards [hpos] with x hx
  have hy0 : 0 ≤ 1 + x := by linarith
  have hxabs : |x| ≤ 2 * max 1 (1 + x) := by
    rw [abs_le]
    constructor
    · have h1 : (1 : ℝ) ≤ max 1 (1 + x) := le_max_left 1 (1 + x)
      linarith
    · have h2 : 1 + x ≤ max 1 (1 + x) := le_max_right 1 (1 + x)
      linarith
  have hpow : ‖x ^ j‖ ≤ (2 * max 1 (1 + x)) ^ j := by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg x) hxabs j
  have hmax : (max 1 (1 + x)) ^ j ≤ 1 + (1 + x) ^ k := by
    rcases le_total (1 + x) 1 with hle | hge
    · rw [max_eq_left hle, one_pow]
      linarith [pow_nonneg hy0 k]
    · rw [max_eq_right hge]
      calc (1 + x) ^ j ≤ (1 + x) ^ k := pow_le_pow_right₀ hge hjk
        _ ≤ 1 + (1 + x) ^ k := le_add_of_nonneg_left zero_le_one
  calc ‖x ^ j‖ ≤ (2 * max 1 (1 + x)) ^ j := hpow
    _ = (2 : ℝ) ^ j * (max 1 (1 + x)) ^ j := mul_pow 2 (max 1 (1 + x)) j
    _ ≤ (2 : ℝ) ^ j * (1 + (1 + x) ^ k) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)

/-- Equivalence between integrability of `(1 + x) ^ k` and integrability of all moments `x ^ j`
(`j ≤ k`) under a probability measure `F` supported on `(-1, ∞)`. -/
theorem integrable_one_add_pow_iff_forall_integrable_pow {F : Measure ℝ} [IsProbabilityMeasure F]
    (hpos : ∀ᵐ x ∂F, -1 < x) (k : ℕ) :
    Integrable (fun x : ℝ ↦ (1 + x) ^ k) F ↔ ∀ j ≤ k, Integrable (fun x : ℝ ↦ x ^ j) F :=
  ⟨forall_integrable_pow_of_integrable_one_add_pow hpos,
   integrable_one_add_pow_of_forall_integrable_pow⟩

/-- Binomial expansion of `E[(1 + ξ)^k] - 1 = ∑_{j=1}^k binom(k, j) ε_j` under a probability
measure `F`. -/
theorem integral_one_add_pow_sub_one {F : Measure ℝ} [IsProbabilityMeasure F] {k : ℕ}
    (hmom : ∀ j ≤ k, Integrable (fun x : ℝ ↦ x ^ j) F) :
    ∫ x, (1 + x) ^ k ∂F - 1 =
      ∑ j ∈ Finset.Icc 1 k, (Nat.choose k j : ℝ) * jumpMoment F j := by
  simp_rw [one_add_pow_eq_sum _ k]
  rw [integral_finset_sum_real _ fun j hj ↦
    (hmom j (Nat.le_of_lt_succ (Finset.mem_range.1 hj))).const_mul _]
  simp_rw [integral_const_mul, ← jumpMoment_def]
  rw [Finset.sum_range_succ']
  have h0 : (Nat.choose k 0 : ℝ) * jumpMoment F 0 = 1 := by simp [jumpMoment_def]
  rw [h0, add_sub_cancel_right]
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro _ _ _ _ h; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.2 (by omega), by omega⟩
  · intro _ _; rfl

/-- Specialization of `integral_one_add_pow_sub_one` to `k = 1`: `E[1 + ξ] - 1 = ε_1`. -/
theorem integral_one_add_sub_one {F : Measure ℝ} [IsProbabilityMeasure F]
    (hmom : Integrable (fun x : ℝ ↦ x) F) :
    ∫ x, (1 + x) ∂F - 1 = jumpMoment F 1 := by
  have hmom' : ∀ j ≤ 1, Integrable (fun x : ℝ ↦ x ^ j) F := fun j hj ↦ by
    interval_cases j
    · simp
    · simpa only [pow_one] using hmom
  simpa using integral_one_add_pow_sub_one (k := 1) hmom'

end JumpMoments

/-! ### 2. Internal Product-Measure and Compound-Jump Integrals -/

section InternalIntegrals

private lemma measurable_prod_nat_pi {f : ℕ → (ℕ → ℝ) → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun q : ℕ × (ℕ → ℝ) ↦ f q.1 q.2) := fun s hs ↦ by
  have heq : (fun q : ℕ × (ℕ → ℝ) ↦ f q.1 q.2) ⁻¹' s =
      ⋃ n : ℕ, ({n} : Set ℕ) ×ˢ (f n ⁻¹' s) := by ext ⟨n, y⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ (measurableSet_singleton n).prod (hf n hs)

private lemma measurable_prod_one_add_pow (k n : ℕ) :
    Measurable (fun y : ℕ → ℝ ↦ ∏ j ∈ Finset.range n, (1 + y j) ^ k) :=
  Finset.measurable_prod _ fun j _ ↦
    ((measurable_const.add (measurable_pi_apply j)).pow_const k)

private lemma exp_linear_gaussianReal_integrable (m : ℝ) (v : ℝ≥0) (a b : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (a + b * z)) (gaussianReal m v) := by
  simp_rw [Real.exp_add]
  exact (integrable_exp_mul_gaussianReal (μ := m) (v := v) b).const_mul (Real.exp a)

private lemma exp_linear_gaussianReal_integral (m : ℝ) (v : ℝ≥0) (a b : ℝ) :
    ∫ z : ℝ, Real.exp (a + b * z) ∂gaussianReal m v =
      Real.exp (a + m * b + (v : ℝ) * b ^ 2 / 2) := by
  have heq : (fun z : ℝ ↦ Real.exp (a + b * z)) = fun z ↦ Real.exp a * Real.exp (b * z) :=
    funext fun _ ↦ Real.exp_add _ _
  have hmgf : ∫ z : ℝ, Real.exp (b * z) ∂gaussianReal m v =
      Real.exp (m * b + (v : ℝ) * b ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := m) (v := v)) b
  rw [heq, integral_const_mul, hmgf, ← Real.exp_add]
  congr 1; ring

private lemma indepFun_prod_range_eval_infinitePi {F : Measure ℝ} [IsProbabilityMeasure F]
    (k n : ℕ) :
    IndepFun (fun y : ℕ → ℝ ↦ ∏ j ∈ Finset.range n, (1 + y j) ^ k)
      (fun y : ℕ → ℝ ↦ (1 + y n) ^ k) (Measure.infinitePi fun _ ↦ F) := by
  have h_eval := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ F)
  have hdisj : Disjoint (Set.Iio n) ({n} : Set ℕ) := Set.disjoint_singleton_right.2 (by simp)
  have hind_sub := ProbabilityTheory.indep_iSup_of_disjoint
    (fun j ↦ (measurable_pi_apply j).comap_le) h_eval.iIndep hdisj
  let m1 : MeasurableSpace (ℕ → ℝ) :=
    ⨆ j ∈ Set.Iio n, MeasurableSpace.comap (fun y : ℕ → ℝ ↦ y j) inferInstance
  let m2 : MeasurableSpace (ℕ → ℝ) :=
    ⨆ j ∈ ({n} : Set ℕ), MeasurableSpace.comap (fun y : ℕ → ℝ ↦ y j) inferInstance
  have hm1 : Measurable[m1] (fun y : ℕ → ℝ ↦ ∏ j ∈ Finset.range n, (1 + y j) ^ k) :=
    Finset.measurable_prod _ fun j hj ↦
      (measurable_const.add ((Measurable.of_comap_le le_rfl).mono
        (le_iSup₂ (f := fun i (_ : i ∈ Set.Iio n) ↦
          MeasurableSpace.comap (fun y : ℕ → ℝ ↦ y i) inferInstance)
          j (Finset.mem_range.1 hj)) le_rfl)).pow_const k
  have hm2 : Measurable[m2] (fun y : ℕ → ℝ ↦ (1 + y n) ^ k) :=
    (measurable_const.add ((Measurable.of_comap_le le_rfl).mono
      (le_iSup₂ (f := fun i (_ : i ∈ ({n} : Set ℕ)) ↦
        MeasurableSpace.comap (fun y : ℕ → ℝ ↦ y i) inferInstance) n rfl) le_rfl)).pow_const k
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le hind_sub hm1.comap_le hm2.comap_le

private lemma infinitePi_eval_one_add_pow_integrable {F : Measure ℝ} [IsProbabilityMeasure F]
    {k : ℕ} (hint : Integrable (fun x : ℝ ↦ (1 + x) ^ k) F) (n : ℕ) :
    Integrable (fun y : ℕ → ℝ ↦ (1 + y n) ^ k) (Measure.infinitePi fun _ ↦ F) := by
  have hm : Measurable (fun x : ℝ ↦ (1 + x) ^ k) := by fun_prop
  refine (integrable_map_measure hm.aestronglyMeasurable
    (measurable_pi_apply n).aemeasurable).1 ?_
  rwa [Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ F) n]

private lemma infinitePi_eval_one_add_pow_integral {F : Measure ℝ} [IsProbabilityMeasure F]
    (k n : ℕ) :
    ∫ y : ℕ → ℝ, (1 + y n) ^ k ∂(Measure.infinitePi fun _ ↦ F) = ∫ x : ℝ, (1 + x) ^ k ∂F := by
  have hmap : Measure.map (fun y : ℕ → ℝ ↦ y n) (Measure.infinitePi fun _ ↦ F) = F :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ F) n
  have hm : Measurable (fun x : ℝ ↦ (1 + x) ^ k) := by fun_prop
  have hev : Measurable (fun y : ℕ → ℝ ↦ y n) := measurable_pi_apply n
  calc ∫ y : ℕ → ℝ, (1 + y n) ^ k ∂(Measure.infinitePi fun _ ↦ F)
      = ∫ x : ℝ, (1 + x) ^ k ∂Measure.map (fun y : ℕ → ℝ ↦ y n) (Measure.infinitePi fun _ ↦ F) :=
          (integral_map hev.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ x : ℝ, (1 + x) ^ k ∂F := by rw [hmap]

private lemma infinitePi_prod_one_add_pow_integrable {F : Measure ℝ} [IsProbabilityMeasure F]
    {k : ℕ} (hint : Integrable (fun x : ℝ ↦ (1 + x) ^ k) F) (n : ℕ) :
    Integrable (fun y : ℕ → ℝ ↦ ∏ j ∈ Finset.range n, (1 + y j) ^ k)
      (Measure.infinitePi fun _ ↦ F) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsucc : (fun y : ℕ → ℝ ↦ ∏ j ∈ Finset.range (n + 1), (1 + y j) ^ k) =
        (fun y : ℕ → ℝ ↦ ∏ j ∈ Finset.range n, (1 + y j) ^ k) *
          (fun y : ℕ → ℝ ↦ (1 + y n) ^ k) :=
      funext fun y ↦ Finset.prod_range_succ (fun j ↦ (1 + y j) ^ k) n
    rw [hsucc]
    exact (indepFun_prod_range_eval_infinitePi k n).integrable_mul ih
      (infinitePi_eval_one_add_pow_integrable hint n)

private lemma infinitePi_prod_one_add_pow_integral {F : Measure ℝ} [IsProbabilityMeasure F]
    (k n : ℕ) :
    ∫ y : ℕ → ℝ, ∏ j ∈ Finset.range n, (1 + y j) ^ k ∂(Measure.infinitePi fun _ ↦ F) =
      (∫ x : ℝ, (1 + x) ^ k ∂F) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.prod_range_succ]
    have hm_eval : Measurable (fun y : ℕ → ℝ ↦ (1 + y n) ^ k) := by fun_prop
    rw [(indepFun_prod_range_eval_infinitePi k n).integral_fun_mul_eq_mul_integral
      (measurable_prod_one_add_pow k n).aestronglyMeasurable
      hm_eval.aestronglyMeasurable, ih, infinitePi_eval_one_add_pow_integral k n, pow_succ]

private lemma poisson_pow_integrable (r : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun n : ℕ ↦ c ^ n) (poissonMeasure r) := by
  refine ⟨by fun_prop, ?_⟩
  have hlint := TauCeti.Probability.lintegral_ofReal_poissonMeasure
    (f := fun n : ℕ ↦ c ^ n) (fun n ↦ pow_nonneg hc n) r
    (TauCeti.Probability.hasSum_pow_poissonMeasure r c)
  have hnn : (fun n : ℕ ↦ ‖c ^ n‖ₑ) = fun n ↦ ENNReal.ofReal (c ^ n) :=
    funext fun n ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg hc n)]
  change ∫⁻ n : ℕ, ‖c ^ n‖ₑ ∂poissonMeasure r < ⊤
  rw [hnn, hlint]
  exact ENNReal.ofReal_lt_top

private lemma poisson_pow_integral (r : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) :
    ∫ n : ℕ, c ^ n ∂(poissonMeasure r) = Real.exp ((c - 1) * (r : ℝ)) := by
  have hlint := TauCeti.Probability.lintegral_ofReal_poissonMeasure
    (f := fun n : ℕ ↦ c ^ n) (fun n ↦ pow_nonneg hc n) r
    (TauCeti.Probability.hasSum_pow_poissonMeasure r c)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun n ↦ pow_nonneg hc n) (by fun_prop),
    hlint, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

private lemma jump_increment_prod_integrable {F : Measure ℝ} [IsProbabilityMeasure F]
    (hpos : ∀ᵐ x ∂F, -1 < x) (r : ℝ≥0) {k : ℕ} (hint : Integrable (fun x : ℝ ↦ (1 + x) ^ k) F) :
    Integrable (fun q : ℕ × (ℕ → ℝ) ↦ ∏ j ∈ Finset.range q.1, (1 + q.2 j) ^ k)
      ((poissonMeasure r).prod (Measure.infinitePi fun _ ↦ F)) := by
  let μπ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ F
  have hmeas : Measurable (fun q : ℕ × (ℕ → ℝ) ↦ ∏ j ∈ Finset.range q.1, (1 + q.2 j) ^ k) :=
    measurable_prod_nat_pi fun n ↦ measurable_prod_one_add_pow k n
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun n ↦ infinitePi_prod_one_add_pow_integrable hint n, ?_⟩
  have hc0 : 0 ≤ ∫ x : ℝ, (1 + x) ^ k ∂F := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hpos] with x hx
    exact pow_nonneg (by linarith) k
  have hnorm : (fun n : ℕ ↦ ∫ y : ℕ → ℝ, ‖∏ j ∈ Finset.range n, (1 + y j) ^ k‖ ∂μπ) =
      fun n ↦ (∫ x : ℝ, (1 + x) ^ k ∂F) ^ n := funext fun n ↦ by
    have hall : ∀ᵐ y ∂μπ, ∀ j ∈ Finset.range n, -1 < y j := by
      simp_rw [← Finset.mem_coe]
      rw [ae_ball_iff (Finset.countable_toSet _)]
      intro j _
      have hmap : Measure.map (fun y : ℕ → ℝ ↦ y j) μπ = F :=
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ F) j
      exact (ae_map_iff (measurable_pi_apply j).aemeasurable
        (measurableSet_Ioi (a := (-1 : ℝ)))).1 (hmap.symm ▸ hpos)
    have hae : ∀ᵐ y ∂μπ,
        ‖∏ j ∈ Finset.range n, (1 + y j) ^ k‖ = ∏ j ∈ Finset.range n, (1 + y j) ^ k := by
      filter_upwards [hall] with y hy
      exact Real.norm_of_nonneg (Finset.prod_nonneg fun j hj ↦ pow_nonneg (by linarith [hy j hj]) k)
    rw [integral_congr_ae hae, infinitePi_prod_one_add_pow_integral k n]
  rw [hnorm]
  exact poisson_pow_integrable r hc0

private lemma jump_increment_prod_integral {F : Measure ℝ} [IsProbabilityMeasure F]
    (hpos : ∀ᵐ x ∂F, -1 < x) (r : ℝ≥0) {k : ℕ} (hint : Integrable (fun x : ℝ ↦ (1 + x) ^ k) F) :
    ∫ q : ℕ × (ℕ → ℝ), ∏ j ∈ Finset.range q.1, (1 + q.2 j) ^ k
        ∂((poissonMeasure r).prod (Measure.infinitePi fun _ ↦ F)) =
      Real.exp (((∫ x : ℝ, (1 + x) ^ k ∂F) - 1) * (r : ℝ)) := by
  rw [integral_prod _ (jump_increment_prod_integrable hpos r hint),
    show (fun n : ℕ ↦ ∫ y : ℕ → ℝ, ∏ j ∈ Finset.range n, (1 + y j) ^ k
      ∂Measure.infinitePi fun _ ↦ F) = fun n ↦ (∫ x : ℝ, (1 + x) ^ k ∂F) ^ n from
      funext fun n ↦ infinitePi_prod_one_add_pow_integral k n]
  refine poisson_pow_integral r (integral_nonneg_of_ae ?_)
  filter_upwards [hpos] with x hx
  exact pow_nonneg (by linarith) k

end InternalIntegrals

/-! ### 3. Conditional Moments (`lmm: Con_Moments`) -/

section ConditionalMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ≥0} {F : Measure ℝ}
  {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}

namespace IsJumpDiffusion

/-- Under `IsJumpDiffusion`, the common jump law `F` is supported on `(-1, ∞)`. -/
theorem ae_jump_gt_neg_one (hJD : IsJumpDiffusion P lam F W N ξ) :
    ∀ᵐ x ∂F, -1 < x := by
  rw [← (hJD.hasLaw_xi 0).map_eq,
    ae_map_iff (hJD.measurable_xi 0).aemeasurable (measurableSet_Ioi (a := (-1 : ℝ)))]
  exact ae_of_all _ fun ω ↦ hJD.jump_gt_neg_one 0 ω

/-- Integrability of `(S^BS_t)^k` for every `k : ℕ` and `t : ℝ≥0`. -/
theorem integrable_bsPrice_pow (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ : ℝ) (t : ℝ≥0) (k : ℕ) :
    Integrable (fun ω ↦ (bsPrice S₀ μ σ W t ω) ^ k) P := by
  have h1 : Integrable (fun ω ↦ (bsPrice 1 μ σ W t ω) ^ (k : ℝ)) P := by
    simpa only [bsPrice_def] using
      hJD.isBrownian.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion 1 μ σ (k : ℝ) t
  have heq : (fun ω ↦ (bsPrice S₀ μ σ W t ω) ^ k) =
      fun ω ↦ S₀ ^ k * (bsPrice 1 μ σ W t ω) ^ (k : ℝ) := by
    ext ω
    have hpos : 0 ≤ bsPrice 1 μ σ W t ω := by
      rw [bsPrice_def]
      exact (TauCeti.Probability.geometricBrownianMotion_pos zero_lt_one μ σ W t ω).le
    rw [bsPrice_apply, bsPrice_apply, one_mul, mul_pow, Real.rpow_natCast]
  rw [heq]
  exact h1.const_mul (S₀ ^ k)

/-- **Conditional `k`-th moment of `S^BS_t` (`eq: hat_BSk`)**: for `u ≤ t` and `k : ℕ`,
`E[(S^BS_t)^k | ℱ_u] = (S^BS_u)^k exp((k μ + k(k - 1) σ² / 2)(t - u))`. -/
theorem condExp_bsPrice_pow (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ : ℝ) {u t : ℝ≥0} (hut : u ≤ t) (k : ℕ) :
    P[fun ω ↦ (bsPrice S₀ μ σ W t ω) ^ k |
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi) u] =ᵐ[P]
      fun ω ↦ (bsPrice S₀ μ σ W u ω) ^ k *
        Real.exp (((k : ℝ) * μ + (k : ℝ) * ((k : ℝ) - 1) * σ ^ 2 / 2) *
          ((t : ℝ) - (u : ℝ))) := by
  have : IsProbabilityMeasure P := hJD.isProbabilityMeasure
  let ℱ := jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
    hJD.measurable_xi
  have h1 := hJD.isFilteredPreBrownianReal.condExp_rpow_geometricBrownianMotion 1 μ σ (k : ℝ) hut
  have heq_lhs : (fun ω ↦ (bsPrice S₀ μ σ W t ω) ^ k) =
      (S₀ ^ k) • fun ω ↦ TauCeti.Probability.geometricBrownianMotion 1 μ σ W t ω ^ (k : ℝ) := by
    ext ω
    have hpos : 0 ≤ TauCeti.Probability.geometricBrownianMotion 1 μ σ W t ω :=
      (TauCeti.Probability.geometricBrownianMotion_pos zero_lt_one μ σ W t ω).le
    rw [Pi.smul_apply, smul_eq_mul, bsPrice_apply,
      TauCeti.Probability.geometricBrownianMotion_def, one_mul, mul_pow, Real.rpow_natCast]
  rw [heq_lhs]
  filter_upwards [condExp_smul (𝕜 := ℝ) (S₀ ^ k)
    (fun ω ↦ TauCeti.Probability.geometricBrownianMotion 1 μ σ W t ω ^ (k : ℝ)) (ℱ u), h1]
    with ω hsmul hgbm
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hgbm]
  have hpos_u : 0 ≤ TauCeti.Probability.geometricBrownianMotion 1 μ σ W u ω :=
    (TauCeti.Probability.geometricBrownianMotion_pos zero_lt_one μ σ W u ω).le
  rw [Real.rpow_natCast, bsPrice_apply, TauCeti.Probability.geometricBrownianMotion_def,
    one_mul, mul_pow]
  ring

/-- Integrability of `S_t ^ k` when the jump distribution `F` has finite moments up to order
`k`. -/
theorem integrable_jdPrice_pow (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ : ℝ) (t : ℝ≥0) (k : ℕ) (hmom : ∀ j ≤ k, Integrable (fun x : ℝ ↦ x ^ j) F) :
    Integrable (fun ω ↦ (jdPrice S₀ μ σ W N ξ t ω) ^ k) P := by
  have : IsProbabilityMeasure P := hJD.isProbabilityMeasure
  have : IsProbabilityMeasure F := hJD.isProbabilityMeasure_jump
  have h0t : (0 : ℝ≥0) ≤ t := bot_le
  have hint_one_add : Integrable (fun x : ℝ ↦ (1 + x) ^ k) F :=
    integrable_one_add_pow_of_forall_integrable_pow hmom
  let g : ℝ × ℕ × (ℕ → ℝ) → ℝ := fun p ↦
    Real.exp ((k : ℝ) * ((μ - σ ^ 2 / 2) * (t : ℝ) + σ * p.1)) *
      ∏ j ∈ Finset.range p.2.1, (1 + p.2.2 j) ^ k
  have hg_int : Integrable g (futureLaw lam F 0 t) := by
    rw [futureLaw_def, tsub_zero]
    have h1 : Integrable
        (fun z : ℝ ↦ Real.exp ((k : ℝ) * ((μ - σ ^ 2 / 2) * (t : ℝ) + σ * z)))
        (gaussianReal 0 t) := by
      have heq : (fun z : ℝ ↦ Real.exp ((k : ℝ) * ((μ - σ ^ 2 / 2) * (t : ℝ) + σ * z))) =
          fun z ↦ Real.exp ((k : ℝ) * (μ - σ ^ 2 / 2) * (t : ℝ) + ((k : ℝ) * σ) * z) :=
        funext fun _ ↦ by ring_nf
      rw [heq]
      exact exp_linear_gaussianReal_integrable 0 t _ _
    exact h1.mul_prod
      (jump_increment_prod_integrable hJD.ae_jump_gt_neg_one (lam * t) hint_one_add)
  have hgY_int : Integrable (g ∘ futureTriple W N ξ 0 t) P := by
    have hmeas_g : Measurable g :=
      (measurable_exp.comp (measurable_const.mul
        (measurable_const.add (measurable_const.mul measurable_fst)))).mul
        ((measurable_prod_nat_pi fun n ↦ measurable_prod_one_add_pow k n).comp measurable_snd)
    rw [← (hJD.hasLaw_futureTriple h0t).map_eq] at hg_int
    exact (integrable_map_measure hmeas_g.aestronglyMeasurable
      (hJD.measurable_futureTriple 0 t).aemeasurable).1 hg_int
  have hae : (fun ω ↦ (jdPrice S₀ μ σ W N ξ t ω) ^ k) =ᵐ[P]
      fun ω ↦ S₀ ^ k * (g ∘ futureTriple W N ξ 0 t) ω := by
    filter_upwards [hJD.isBrownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hW0
    have hfac := jdPrice_eq_mul S₀ μ σ W (N := N) (ξ := ξ) hJD.isPoisson.monotone h0t ω
    have h0 : jdPrice S₀ μ σ W N ξ 0 ω = S₀ := by
      rw [jdPrice_def, bsPrice_apply, hW0, jumpFactor_zero hJD.isPoisson.zero]; simp
    rw [hfac, h0, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Finset.prod_pow]
    simp only [Function.comp_apply, futureTriple_apply, hW0, sub_zero, NNReal.coe_zero, g]
    ring
  exact (hgY_int.const_mul (S₀ ^ k)).congr hae.symm

/-- Integrability of `S_t` when the jump distribution `F` has finite first moment. -/
theorem integrable_jdPrice (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ : ℝ) (t : ℝ≥0) (hmom : Integrable (fun x : ℝ ↦ x) F) :
    Integrable (jdPrice S₀ μ σ W N ξ t) P := by
  have : IsProbabilityMeasure F := hJD.isProbabilityMeasure_jump
  have hmom' : ∀ j ≤ 1, Integrable (fun x : ℝ ↦ x ^ j) F := fun j hj ↦ by
    interval_cases j
    · simp
    · simpa only [pow_one] using hmom
  simpa only [pow_one] using hJD.integrable_jdPrice_pow S₀ μ σ t 1 hmom'

/-- **Conditional `k`-th moment of `S_t` (`eq: hat_Sk`)**: for `u ≤ t` and `k : ℕ`,
`E[S_t^k | ℱ_u] = S_u^k exp((k μ + k(k - 1) σ² / 2 + λ ∑_{j=1}^k binom(k, j) ε_j)(t - u))`. -/
theorem condExp_jdPrice_pow (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ : ℝ) {u t : ℝ≥0} (hut : u ≤ t) (k : ℕ)
    (hmom : ∀ j ≤ k, Integrable (fun x : ℝ ↦ x ^ j) F) :
    P[fun ω ↦ (jdPrice S₀ μ σ W N ξ t ω) ^ k |
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi) u] =ᵐ[P]
      fun ω ↦ (jdPrice S₀ μ σ W N ξ u ω) ^ k *
        Real.exp (((k : ℝ) * μ + (k : ℝ) * ((k : ℝ) - 1) * σ ^ 2 / 2 +
          (lam : ℝ) * ∑ j ∈ Finset.Icc 1 k, (Nat.choose k j : ℝ) * jumpMoment F j) *
            ((t : ℝ) - (u : ℝ))) := by
  have : IsProbabilityMeasure P := hJD.isProbabilityMeasure
  have : IsProbabilityMeasure F := hJD.isProbabilityMeasure_jump
  let ℱ := jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
    hJD.measurable_xi
  let X : Ω → ℝ := fun ω ↦ (jdPrice S₀ μ σ W N ξ u ω) ^ k
  let Y : Ω → ℝ × ℕ × (ℕ → ℝ) := futureTriple W N ξ u t
  let Φ : ℝ × (ℝ × ℕ × (ℕ → ℝ)) → ℝ := fun p ↦
    p.1 * (Real.exp ((k : ℝ) * ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * p.2.1)) *
      ∏ j ∈ Finset.range p.2.2.1, (1 + p.2.2.2 j) ^ k)
  have hX_meas : Measurable[ℱ u] X :=
    (hJD.measurable_jdPrice_filtration S₀ μ σ u).pow_const k
  have hΦ_meas : Measurable Φ :=
    measurable_fst.mul ((measurable_exp.comp (measurable_const.mul
      (measurable_const.add (measurable_const.mul (measurable_fst.comp measurable_snd))))).mul
      ((measurable_prod_nat_pi fun n ↦ measurable_prod_one_add_pow k n).comp
        (measurable_snd.comp measurable_snd)))
  have hcomp_eq : (fun ω ↦ (jdPrice S₀ μ σ W N ξ t ω) ^ k) = fun ω ↦ Φ (X ω, Y ω) := by
    ext ω
    rw [jdPrice_eq_mul S₀ μ σ W (N := N) (ξ := ξ) hJD.isPoisson.monotone hut ω,
      mul_pow, mul_pow, ← Real.exp_nat_mul, ← Finset.prod_pow]
    simp only [Φ, X, Y, futureTriple_apply]; ring
  rw [hcomp_eq]
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    ((ℱ).le u) hX_meas (hJD.measurable_futureTriple u t) (hJD.indep_futureTriple hut)
    hΦ_meas.stronglyMeasurable (hcomp_eq ▸ hJD.integrable_jdPrice_pow S₀ μ σ t k hmom)
  filter_upwards [hce] with ω hω
  rw [hω, (hJD.hasLaw_futureTriple hut).map_eq]
  simp only [Φ, X, futureLaw_def]
  rw [integral_const_mul, integral_prod_mul
    (f := fun z : ℝ ↦ Real.exp ((k : ℝ) * ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z)))
    (g := fun q : ℕ × (ℕ → ℝ) ↦ ∏ j ∈ Finset.range q.1, (1 + q.2 j) ^ k)]
  have hgauss_eq :
      (fun z : ℝ ↦ Real.exp ((k : ℝ) * ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z))) =
        fun z ↦ Real.exp ((k : ℝ) * (μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) +
          ((k : ℝ) * σ) * z) := funext fun _ ↦ by ring_nf
  have hgauss := exp_linear_gaussianReal_integral 0 (t - u)
    ((k : ℝ) * (μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ))) ((k : ℝ) * σ)
  have hjump := jump_increment_prod_integral hJD.ae_jump_gt_neg_one (lam * (t - u))
    (integrable_one_add_pow_of_forall_integrable_pow hmom)
  rw [hgauss_eq, hgauss, hjump, ← Real.exp_add]
  congr 1; congr 1
  rw [integral_one_add_pow_sub_one hmom, NNReal.coe_mul, NNReal.coe_sub hut]
  ring

/-- **Conditional mean of `S_t` (`eq: hat_S`)**:
`E[S_t | ℱ_u] = S_u exp((μ + λ ε_1)(t - u))`. -/
theorem condExp_jdPrice_one (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ : ℝ) {u t : ℝ≥0} (hut : u ≤ t) (hmom : Integrable (fun x : ℝ ↦ x) F) :
    P[jdPrice S₀ μ σ W N ξ t |
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi) u] =ᵐ[P]
      fun ω ↦ jdPrice S₀ μ σ W N ξ u ω *
        Real.exp ((μ + (lam : ℝ) * jumpMoment F 1) * ((t : ℝ) - (u : ℝ))) := by
  have : IsProbabilityMeasure F := hJD.isProbabilityMeasure_jump
  have hmom' : ∀ j ≤ 1, Integrable (fun x : ℝ ↦ x ^ j) F := fun j hj ↦ by
    interval_cases j
    · simp
    · simpa only [pow_one] using hmom
  have h1 := hJD.condExp_jdPrice_pow S₀ μ σ hut 1 hmom'
  rw [show (fun ω ↦ (jdPrice S₀ μ σ W N ξ t ω) ^ 1) = jdPrice S₀ μ σ W N ξ t from
    funext fun _ ↦ pow_one _] at h1
  filter_upwards [h1] with ω hω
  rw [hω]
  simp only [Nat.cast_one, one_mul, sub_self, zero_mul, zero_div, add_zero, pow_one,
    Finset.Icc_self, Finset.sum_singleton, Nat.choose_self]

/-- **Conditional second moment of `S_t` (`eq: hat_S2`)**:
`E[S_t^2 | ℱ_u] = S_u^2 exp((2 μ + σ² + 2 λ ε_1 + λ ε_2)(t - u))`. -/
theorem condExp_jdPrice_two (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ : ℝ) {u t : ℝ≥0} (hut : u ≤ t)
    (hmom1 : Integrable (fun x : ℝ ↦ x) F) (hmom2 : Integrable (fun x : ℝ ↦ x ^ 2) F) :
    P[fun ω ↦ (jdPrice S₀ μ σ W N ξ t ω) ^ 2 |
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi) u] =ᵐ[P]
      fun ω ↦ (jdPrice S₀ μ σ W N ξ u ω) ^ 2 *
        Real.exp ((2 * μ + σ ^ 2 + 2 * (lam : ℝ) * jumpMoment F 1 +
          (lam : ℝ) * jumpMoment F 2) * ((t : ℝ) - (u : ℝ))) := by
  have : IsProbabilityMeasure F := hJD.isProbabilityMeasure_jump
  have hmom' : ∀ j ≤ 2, Integrable (fun x : ℝ ↦ x ^ j) F := fun j hj ↦ by
    interval_cases j
    · simp
    · simpa only [pow_one] using hmom1
    · exact hmom2
  filter_upwards [hJD.condExp_jdPrice_pow S₀ μ σ hut 2 hmom'] with ω hω
  rw [hω]
  congr 1; congr 1
  have hsum : ∑ j ∈ Finset.Icc 1 2, (Nat.choose 2 j : ℝ) * jumpMoment F j =
      2 * jumpMoment F 1 + jumpMoment F 2 := by
    rw [show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by omega)]; norm_num
  rw [hsum]; push_cast; ring

end IsJumpDiffusion

end ConditionalMoments

/-! ### 4. Conditional Expectations of Functions of `S^BS_t` (`lmm: Con_f`) -/

section ConditionalExpectations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ≥0} {F : Measure ℝ}
  {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}

namespace IsJumpDiffusion

/-- **Conditional expectation of `f(t, S^BS_t)` (`eq: hat_f`, general measure form)**:
for `u ≤ t` and measurable `f(t, ·)`,
`E[f(t, S^BS_t) | ℱ_u]` is the Gaussian integral of
`z ↦ f(t, S^BS_u exp((μ - σ² / 2)(t - u) + σ z))` under `N(0, t - u)`. -/
theorem condExp_comp_bsPrice (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ : ℝ) {u t : ℝ≥0} (hut : u ≤ t) {f : ℝ → ℝ → ℝ}
    (hf : Measurable (f (t : ℝ)))
    (hint : Integrable (fun ω ↦ f t (bsPrice S₀ μ σ W t ω)) P) :
    P[fun ω ↦ f t (bsPrice S₀ μ σ W t ω) |
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi) u] =ᵐ[P]
      fun ω ↦ ∫ z, f t (bsPrice S₀ μ σ W u ω *
        Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z)) ∂gaussianReal 0 (t - u) := by
  have : IsProbabilityMeasure P := hJD.isProbabilityMeasure
  let ℱ := jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
    hJD.measurable_xi
  let Φ : ℝ × ℝ → ℝ := fun p ↦
    f t (p.1 * Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * p.2))
  have hΦ_meas : Measurable Φ :=
    hf.comp (measurable_fst.mul (measurable_exp.comp
      (measurable_const.add (measurable_const.mul measurable_snd))))
  have hcomp_eq : (fun ω ↦ f t (bsPrice S₀ μ σ W t ω)) =
      fun ω ↦ Φ (bsPrice S₀ μ σ W u ω, (W t - W u) ω) :=
    funext fun ω ↦ by simp only [Φ, Pi.sub_apply]; rw [bsPrice_eq_mul S₀ μ σ W u t ω]
  rw [hcomp_eq]
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    ((ℱ).le u) (hJD.measurable_bsPrice_filtration S₀ μ σ u)
    ((hJD.measurable_W t).sub (hJD.measurable_W u))
    (hJD.isFilteredPreBrownianReal.indep_sub hut) hΦ_meas.stronglyMeasurable (hcomp_eq ▸ hint)
  filter_upwards [hce] with ω hω
  rw [hω, (hJD.isBrownian.toIsPreBrownianReal.hasLaw_sub_of_le hut).map_eq]

/-- **Conditional expectation of `f(t, S^BS_t)` (`eq: hat_f`, Gaussian density form)**:
for `u < t`, `E[f(t, S^BS_t) | ℱ_u]` is given by integrating against the normal density
`gaussianPDFReal 0 (t - u)`. -/
theorem condExp_comp_bsPrice_pdf (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ : ℝ) {u t : ℝ≥0} (hut : u < t) {f : ℝ → ℝ → ℝ}
    (hf : Measurable (f (t : ℝ)))
    (hint : Integrable (fun ω ↦ f t (bsPrice S₀ μ σ W t ω)) P) :
    P[fun ω ↦ f t (bsPrice S₀ μ σ W t ω) |
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi) u] =ᵐ[P]
      fun ω ↦ ∫ z, f t (bsPrice S₀ μ σ W u ω *
        Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z)) *
          gaussianPDFReal 0 (t - u) z := by
  have hv : t - u ≠ 0 := (tsub_pos_of_lt hut).ne'
  filter_upwards [hJD.condExp_comp_bsPrice S₀ μ σ hut.le hf hint] with ω hω
  rw [hω, ProbabilityTheory.integral_gaussianReal_eq_integral_smul (E := ℝ) hv]
  congr 1 with z
  simp only [smul_eq_mul]; rw [mul_comm]

/-- **Conditional expectation of `S_t · f(t, S^BS_t)` (`eq: hat_sf`, general measure form)**:
for `u ≤ t` and measurable `f(t, ·)`, `E[S_t · f(t, S^BS_t) | ℱ_u]` factors into
`S_u exp((μ + λ ε_1 - σ² / 2)(t - u))` times the `N(0, t - u)` integral of
`z ↦ exp(σ z) f(t, S^BS_u exp((μ - σ² / 2)(t - u) + σ z))`. -/
theorem condExp_jdPrice_mul_comp_bsPrice (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ : ℝ) {u t : ℝ≥0} (hut : u ≤ t) {f : ℝ → ℝ → ℝ}
    (hf : Measurable (f (t : ℝ)))
    (hmom : Integrable (fun x : ℝ ↦ x) F)
    (hint : Integrable (fun ω ↦ jdPrice S₀ μ σ W N ξ t ω * f t (bsPrice S₀ μ σ W t ω)) P) :
    P[fun ω ↦ jdPrice S₀ μ σ W N ξ t ω * f t (bsPrice S₀ μ σ W t ω) |
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi) u] =ᵐ[P]
      fun ω ↦ jdPrice S₀ μ σ W N ξ u ω *
        Real.exp ((μ + (lam : ℝ) * jumpMoment F 1 - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ))) *
        ∫ z, Real.exp (σ * z) * f t (bsPrice S₀ μ σ W u ω *
          Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z)) ∂gaussianReal 0 (t - u) := by
  have : IsProbabilityMeasure P := hJD.isProbabilityMeasure
  have : IsProbabilityMeasure F := hJD.isProbabilityMeasure_jump
  let ℱ := jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
    hJD.measurable_xi
  let X : Ω → ℝ × ℝ := fun ω ↦ (bsPrice S₀ μ σ W u ω, jdPrice S₀ μ σ W N ξ u ω)
  let Y : Ω → ℝ × ℕ × (ℕ → ℝ) := futureTriple W N ξ u t
  let Φ : (ℝ × ℝ) × (ℝ × ℕ × (ℕ → ℝ)) → ℝ := fun p ↦
    (p.1.2 * Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)))) *
      ((Real.exp (σ * p.2.1) *
        f t (p.1.1 * Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * p.2.1))) *
        ∏ j ∈ Finset.range p.2.2.1, (1 + p.2.2.2 j))
  have hX_meas : Measurable[ℱ u] X :=
    (hJD.measurable_bsPrice_filtration S₀ μ σ u).prodMk
      (hJD.measurable_jdPrice_filtration S₀ μ σ u)
  have hΦ_meas : Measurable Φ :=
    ((measurable_snd.comp measurable_fst).mul measurable_const).mul
      (((measurable_exp.comp (measurable_const.mul (measurable_fst.comp measurable_snd))).mul
        (hf.comp ((measurable_fst.comp measurable_fst).mul (measurable_exp.comp
          (measurable_const.add (measurable_const.mul (measurable_fst.comp measurable_snd))))))).mul
        ((measurable_prod_nat_pi fun n ↦
          Finset.measurable_prod _ fun j _ ↦ measurable_const.add (measurable_pi_apply j)).comp
          (measurable_snd.comp measurable_snd)))
  have hcomp_eq : (fun ω ↦ jdPrice S₀ μ σ W N ξ t ω * f t (bsPrice S₀ μ σ W t ω)) =
      fun ω ↦ Φ (X ω, Y ω) := funext fun ω ↦ by
    simp only [Φ, X, Y, futureTriple_apply]
    rw [jdPrice_eq_mul S₀ μ σ W (N := N) (ξ := ξ) hJD.isPoisson.monotone hut ω,
      bsPrice_eq_mul S₀ μ σ W u t ω, Real.exp_add]
    ring
  rw [hcomp_eq]
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    ((ℱ).le u) hX_meas (hJD.measurable_futureTriple u t) (hJD.indep_futureTriple hut)
    hΦ_meas.stronglyMeasurable (hcomp_eq ▸ hint)
  filter_upwards [hce] with ω hω
  rw [hω, (hJD.hasLaw_futureTriple hut).map_eq]
  simp only [Φ, X, futureLaw_def]
  rw [integral_const_mul, integral_prod_mul
    (f := fun z : ℝ ↦ Real.exp (σ * z) * f t (bsPrice S₀ μ σ W u ω *
      Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z)))
    (g := fun q : ℕ × (ℕ → ℝ) ↦ ∏ j ∈ Finset.range q.1, (1 + q.2 j))]
  have hint_one_add : Integrable (fun x : ℝ ↦ (1 + x) ^ 1) F :=
    integrable_one_add_pow_of_forall_integrable_pow fun j hj ↦ by
      interval_cases j
      · simp
      · simpa only [pow_one] using hmom
  have hjump : ∫ q : ℕ × (ℕ → ℝ), ∏ j ∈ Finset.range q.1, (1 + q.2 j)
      ∂((poissonMeasure (lam * (t - u))).prod (Measure.infinitePi fun _ ↦ F)) =
        Real.exp (((∫ x : ℝ, (1 + x) ∂F) - 1) * ((lam * (t - u) : ℝ≥0) : ℝ)) := by
    simpa using jump_increment_prod_integral hJD.ae_jump_gt_neg_one (lam * (t - u)) hint_one_add
  rw [hjump, integral_one_add_sub_one hmom]
  simp only [NNReal.coe_mul, NNReal.coe_sub hut]
  calc jdPrice S₀ μ σ W N ξ u ω * Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ))) *
        ((∫ z, Real.exp (σ * z) * f t (bsPrice S₀ μ σ W u ω *
          Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z)) ∂gaussianReal 0 (t - u)) *
          Real.exp (jumpMoment F 1 * ((lam : ℝ) * ((t : ℝ) - (u : ℝ)))))
      = jdPrice S₀ μ σ W N ξ u ω *
          (Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ))) *
            Real.exp (jumpMoment F 1 * ((lam : ℝ) * ((t : ℝ) - (u : ℝ))))) *
          ∫ z, Real.exp (σ * z) * f t (bsPrice S₀ μ σ W u ω *
            Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z)) ∂gaussianReal 0 (t - u) := by
          ring
    _ = jdPrice S₀ μ σ W N ξ u ω *
          Real.exp ((μ + (lam : ℝ) * jumpMoment F 1 - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ))) *
          ∫ z, Real.exp (σ * z) * f t (bsPrice S₀ μ σ W u ω *
            Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z)) ∂gaussianReal 0 (t - u) := by
          rw [← Real.exp_add]; congr 2; congr 1; ring

/-- **Conditional expectation of `S_t · f(t, S^BS_t)` (`eq: hat_sf`, Gaussian density form)**:
for `u < t`, `E[S_t · f(t, S^BS_t) | ℱ_u]` is given by integrating against the normal density
`gaussianPDFReal 0 (t - u)`. -/
theorem condExp_jdPrice_mul_comp_bsPrice_pdf (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ : ℝ) {u t : ℝ≥0} (hut : u < t) {f : ℝ → ℝ → ℝ}
    (hf : Measurable (f (t : ℝ)))
    (hmom : Integrable (fun x : ℝ ↦ x) F)
    (hint : Integrable (fun ω ↦ jdPrice S₀ μ σ W N ξ t ω * f t (bsPrice S₀ μ σ W t ω)) P) :
    P[fun ω ↦ jdPrice S₀ μ σ W N ξ t ω * f t (bsPrice S₀ μ σ W t ω) |
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi) u] =ᵐ[P]
      fun ω ↦ jdPrice S₀ μ σ W N ξ u ω *
        Real.exp ((μ + (lam : ℝ) * jumpMoment F 1 - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ))) *
        ∫ z, Real.exp (σ * z) * f t (bsPrice S₀ μ σ W u ω *
          Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z)) *
            gaussianPDFReal 0 (t - u) z := by
  have hv : t - u ≠ 0 := (tsub_pos_of_lt hut).ne'
  filter_upwards [hJD.condExp_jdPrice_mul_comp_bsPrice S₀ μ σ hut.le hf hmom hint] with ω hω
  rw [hω, ProbabilityTheory.integral_gaussianReal_eq_integral_smul (E := ℝ) hv]
  congr 1; congr 1 with z; simp only [smul_eq_mul]; ring

end IsJumpDiffusion

end ConditionalExpectations

end Papers.arxiv_2408_10785
