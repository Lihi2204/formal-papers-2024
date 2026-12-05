/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Boyi Liu, Zhuoran Yang, Zhaoran
   Wang, Mengdi Wang, "Double Duality: Variational Primal-Dual Policy Optimization for
   Constrained Reinforcement Learning", arXiv:2402.10810 (v1), https://arxiv.org/abs/2402.10810v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_10810/README.md.
-/

public import Papers.arxiv_2402_10810.LowRankConfidence
public import Papers.arxiv_2402_10810.OnlinePrimalDual
public import Papers.arxiv_2402_10810.EllipticalAndFreedman

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Probability.MonteCarlo.Ergodicity
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Low-Rank MDP One-Step-Back Inequality, Estimation Error, and Regret Bounds

Formalizes uniform-action exploration mixtures, the one-step-back inequality (`lem:look_back`),
non-asymptotic low-rank estimation error (`lem:appendix-error-lowrank`), the main low-rank
C²MDP regret/violation theorem (`thm:main-thm-lowrank`), and the Section 4.5 Multi-objective and
Feasibility corollaries from `main.tex` (`arXiv:2402.10810v1`).

## Main declarations

* `Papers.arxiv_2402_10810.unifActionMeasure`,
  `Papers.arxiv_2402_10810.lowRankExploreMeasure`,
  `Papers.arxiv_2402_10810.lowRankHistVisitation`,
  `Papers.arxiv_2402_10810.lowRankHistExplore`,
  `Papers.arxiv_2402_10810.lowRankExpectedCov`: exploration distributions and expected feature
  covariance matrices (`alg:OE_low_rank`).
* `Papers.arxiv_2402_10810.lowRank_look_back`,
  `Papers.arxiv_2402_10810.lowRank_initial_stage_bound`,
  `Papers.arxiv_2402_10810.lowRank_initial_stage_bound_zero`,
  `Papers.arxiv_2402_10810.lowRank_norm_kernelEmbedding_sub_le`: one-step-back inequality
  (`lem:look_back`), `h = 0` stage boundary bounds, and low-rank simulation lemma.
* `Papers.arxiv_2402_10810.lowRankEstErrorBound`,
  `Papers.arxiv_2402_10810.lowRank_estimation_error_prob`,
  `Papers.arxiv_2402_10810.lowRank_estimation_error_prob_prod`: non-asymptotic low-rank
  estimation error (`lem:appendix-error-lowrank`, general and product classes).
* `Papers.arxiv_2402_10810.lowRank_main_regret_and_violation_prob`,
  `Papers.arxiv_2402_10810.lowRank_main_regret_and_violation_prob_prod`,
  `Papers.arxiv_2402_10810.lowRank_unconstrained_regret_prob`,
  `Papers.arxiv_2402_10810.lowRank_multiObjective_regret_and_violation_prob`,
  `Papers.arxiv_2402_10810.lowRank_feasibility_regret_prob`: Main Low-Rank Theorem
  (`thm:main-thm-lowrank`) and Section 4.5 Multi-objective / Feasibility corollaries.

## Source correspondence & errata

Read against `main.tex` (`arXiv:2402.10810v1`, Secs. 4.3–4.5,
App. D). Notes: `lowRank_look_back` applies to `h = k + 1` (`1 ≤ h < H`) while stage `h = 0` is
handled by `lowRank_initial_stage_bound`; `thm:main-thm-lowrank` (`main.tex:900`) cites
Algorithms 1 and 3 (`alg:OPDO` and `alg:OE_low_rank`) rather than Algorithms 2 and 3; see
`README.md#formalization-notes`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory BigOperators InnerProductSpace
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.Elementwise

namespace Papers.arxiv_2402_10810

section UniformActionAndMixtures

private lemma sq_abs_le {x C : ℝ} (h : |x| ≤ C) : |x ^ 2| ≤ C ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma integrable_abs_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
  (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hC x))

private lemma abs_integral_le_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  simpa [Real.norm_eq_abs, probReal_univ] using norm_integral_le_of_norm_le_const (μ := μ)
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hC x))

private lemma integrable_kernel_int {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ] {f : α × β → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ p, |f p| ≤ C) :
    Integrable (fun a ↦ ∫ b, f (a, b) ∂κ a) μ :=
  integrable_abs_bdd μ hf.stronglyMeasurable.integral_kernel_prod_right'.measurable
    fun a ↦ abs_integral_le_of_le fun b ↦ hC (a, b)

private lemma isProbabilityMeasure_range_mix {α : Type*} [MeasurableSpace α] {t : ℕ} (ht : 1 ≤ t)
    (μ : ℕ → Measure α) (hμ : ∀ i < t, IsProbabilityMeasure (μ i)) :
    IsProbabilityMeasure ((t : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range t, μ i) := ⟨by
  rw [smul_apply, smul_eq_mul, sum_apply, show ∑ i ∈ Finset.range t, μ i Set.univ = (t : ℝ≥0∞)
    from by simpa using Finset.sum_congr rfl fun i hi ↦ (hμ i (Finset.mem_range.1 hi)).measure_univ]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top _)⟩

private lemma integral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α] {s : Finset ι}
    {μ : ι → Measure α} {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) ∧ ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂μ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsi := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfi := hf i (Finset.mem_insert_self i s); rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨integrable_add_measure.2 ⟨hfi, hsi.1⟩,
      (integral_add_measure hfi hsi.1).trans (by rw [hsi.2])⟩

private lemma mul_integral_range_mix {α : Type*} [MeasurableSpace α] (t : ℕ) (μ : ℕ → Measure α)
    {f : α → ℝ} (hf : ∀ i < t, Integrable f (μ i)) : (t : ℝ) * ∫ x, f x ∂((t : ℝ≥0∞)⁻¹ •
      ∑ i ∈ Finset.range t, μ i) = ∑ i ∈ Finset.range t, ∫ x, f x ∂μ i := by
  rcases Nat.eq_zero_or_pos t with rfl | ht; · simp
  rw [integral_smul_measure, (integral_finset_sum_measure' fun i hi ↦ hf i
    (Finset.mem_range.1 hi)).2, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 ht.ne'), one_mul]

/-- Uniform probability distribution `u(a) = |A|⁻¹ ∑ δ_a` on finite `A` (`main.tex:706, 915`). -/
def unifActionMeasure (A : Type*) [MeasurableSpace A] [Fintype A] : Measure A :=
  (Fintype.card A : ℝ≥0∞)⁻¹ • ∑ a : A, Measure.dirac a
theorem unifActionMeasure_def (A : Type*) [MeasurableSpace A] [Fintype A] : unifActionMeasure A =
    (Fintype.card A : ℝ≥0∞)⁻¹ • ∑ a : A, Measure.dirac a := by unfold unifActionMeasure; rfl

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

instance instIsProbabilityMeasure_unifActionMeasure [Fintype A] [Nonempty A] :
    IsProbabilityMeasure (unifActionMeasure A) := ⟨by
  rw [unifActionMeasure_def, smul_apply, smul_eq_mul, sum_apply,
    show ∑ a : A, Measure.dirac a Set.univ = (Fintype.card A : ℝ≥0∞) from by simp]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)⟩

/-- Bochner integration against `unifActionMeasure A` equals the uniform average over `A`. -/
theorem integral_unifActionMeasure [Fintype A] {g : A → ℝ} (hg : Measurable g) :
    ∫ a, g a ∂unifActionMeasure A = (Fintype.card A : ℝ)⁻¹ * ∑ a : A, g a := by
  by_cases hA : IsEmpty A
  · simp [unifActionMeasure_def, Finset.univ_eq_empty]
  · have : Nonempty A := not_isEmpty_iff.1 hA
    rw [unifActionMeasure_def, integral_smul_measure, (integral_finset_sum_measure' fun a _ ↦
      integrable_dirac' hg.stronglyMeasurable (by simp)).2, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul]
    exact congrArg _ (Finset.sum_congr rfl fun a _ ↦ integral_dirac' g a hg.stronglyMeasurable)

/-- Exploration state-action law `d_{π,h}(s_h) u(a_h)` (`main.tex:915`). -/
def lowRankExploreMeasure {H : ℕ} [Fintype A] (P : EpisodicKernel S A H)
    (π : MarkovPolicy S A H) (sBar : S) (h : Fin H) : Measure (S × A) :=
  stageStateMeasure P π sBar h.1 ⊗ₘ Kernel.const S (unifActionMeasure A)
theorem lowRankExploreMeasure_def {H : ℕ} [Fintype A] (P : EpisodicKernel S A H)
    (π : MarkovPolicy S A H) (sBar : S) (h : Fin H) : lowRankExploreMeasure P π sBar h =
      stageStateMeasure P π sBar h.1 ⊗ₘ Kernel.const S (unifActionMeasure A) := by
  unfold lowRankExploreMeasure; rfl
instance instIsProbabilityMeasure_lowRankExploreMeasure {H : ℕ} [Fintype A] [Nonempty A]
    (P : EpisodicKernel S A H) (π : MarkovPolicy S A H) (sBar : S) (h : Fin H) :
    IsProbabilityMeasure (lowRankExploreMeasure P π sBar h) := by
  have := isProbabilityMeasure_stageStateMeasure P π sBar h.isLt.le
  exact ⟨by rw [lowRankExploreMeasure_def, Measure.compProd_apply_univ, measure_univ]⟩

/-- Importance-sampling domination (`main.tex:1340-1344`). -/
theorem integral_stageVisitation_le_card_mul_explore {H : ℕ} [Fintype A] [Nonempty A]
    (P : EpisodicKernel S A H) (π π' : MarkovPolicy S A H) (sBar : S) (h : Fin H)
    {f : S × A → ℝ} (hf_m : Measurable f) (hf_0 : ∀ sa, 0 ≤ f sa) {C : ℝ} (hf_C : ∀ sa, f sa ≤ C) :
    ∫ sa, f sa ∂(stageStateMeasure P π' sBar h.1 ⊗ₘ π.policy h) ≤
      (Fintype.card A : ℝ) * ∫ sa, f sa ∂lowRankExploreMeasure P π' sBar h := by
  have := isProbabilityMeasure_stageStateMeasure P π' sBar h.isLt.le
  have : IsProbabilityMeasure (stageStateMeasure P π' sBar h.1 ⊗ₘ π.policy h) :=
    ⟨by rw [Measure.compProd_apply_univ, measure_univ]⟩
  have hf_abs : ∀ sa, |f sa| ≤ C := fun sa ↦ (abs_of_nonneg (hf_0 sa)).trans_le (hf_C sa)
  rw [Measure.integral_compProd (integrable_abs_bdd _ hf_m hf_abs), lowRankExploreMeasure_def,
    Measure.integral_compProd (integrable_abs_bdd _ hf_m hf_abs), ← integral_const_mul]
  refine integral_mono (integrable_kernel_int _ (π.policy h) hf_m hf_abs)
    ((integrable_kernel_int _ (Kernel.const S (unifActionMeasure A)) hf_m hf_abs).const_mul _)
    fun s ↦ ?_
  have hfa : Measurable (fun a ↦ f (s, a)) := hf_m.comp (measurable_const.prodMk measurable_id)
  have hsum : ∫ a, f (s, a) ∂π.policy h s ≤ ∑ b : A, f (s, b) :=
    (integral_mono (integrable_abs_bdd _ hfa fun a ↦ hf_abs (s, a)) (integrable_const _) fun a ↦
      Finset.single_le_sum (fun b _ ↦ hf_0 (s, b)) (Finset.mem_univ a)).trans_eq
      (by simp [probReal_univ])
  rwa [Kernel.const_apply, integral_unifActionMeasure hfa, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

/-- Historical empirical visitation mixture `ρ^t_h = t⁻¹ ∑_{i < t} d_{π^i, h}` (`main.tex:915`). -/
def lowRankHistVisitation {H : ℕ} (P : EpisodicKernel S A H) (πPast : ℕ → MarkovPolicy S A H)
    (sBar : S) (h : Fin H) (t : ℕ) : Measure (S × A) :=
  (t : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range t, stageVisitation P (πPast i) sBar h
theorem lowRankHistVisitation_def {H : ℕ} (P : EpisodicKernel S A H)
    (πPast : ℕ → MarkovPolicy S A H) (sBar : S) (h : Fin H) (t : ℕ) :
    lowRankHistVisitation P πPast sBar h t = (t : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range t,
      stageVisitation P (πPast i) sBar h := by unfold lowRankHistVisitation; rfl
theorem isProbabilityMeasure_lowRankHistVisitation {H : ℕ} (P : EpisodicKernel S A H)
    (πPast : ℕ → MarkovPolicy S A H) (sBar : S) (h : Fin H) {t : ℕ} (ht : 1 ≤ t) :
    IsProbabilityMeasure (lowRankHistVisitation P πPast sBar h t) :=
  lowRankHistVisitation_def P πPast sBar h t ▸ isProbabilityMeasure_range_mix ht _ fun _ _ ↦
    inferInstance
theorem mul_integral_lowRankHistVisitation {H : ℕ} (P : EpisodicKernel S A H)
    (πPast : ℕ → MarkovPolicy S A H) (sBar : S) (h : Fin H) (t : ℕ) {f : S × A → ℝ}
    (hf_m : Measurable f) {C : ℝ} (hf_C : ∀ sa, |f sa| ≤ C) :
    (t : ℝ) * ∫ sa, f sa ∂lowRankHistVisitation P πPast sBar h t =
      ∑ i ∈ Finset.range t, ∫ sa, f sa ∂stageVisitation P (πPast i) sBar h :=
  lowRankHistVisitation_def P πPast sBar h t ▸
    mul_integral_range_mix t _ fun _ _ ↦ integrable_abs_bdd _ hf_m hf_C

/-- Historical exploration mixture `ρ̂^t_h = t⁻¹ ∑_{i < t} d̂_{π^i, h}` (`main.tex:915`). -/
def lowRankHistExplore {H : ℕ} [Fintype A] (P : EpisodicKernel S A H)
    (πPast : ℕ → MarkovPolicy S A H) (sBar : S) (h : Fin H) (t : ℕ) : Measure (S × A) :=
  (t : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range t, lowRankExploreMeasure P (πPast i) sBar h
theorem lowRankHistExplore_def {H : ℕ} [Fintype A] (P : EpisodicKernel S A H)
    (πPast : ℕ → MarkovPolicy S A H) (sBar : S) (h : Fin H) (t : ℕ) :
    lowRankHistExplore P πPast sBar h t = (t : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range t,
      lowRankExploreMeasure P (πPast i) sBar h := by unfold lowRankHistExplore; rfl
theorem isProbabilityMeasure_lowRankHistExplore {H : ℕ} [Fintype A] [Nonempty A]
    (P : EpisodicKernel S A H) (πPast : ℕ → MarkovPolicy S A H) (sBar : S) (h : Fin H)
    {t : ℕ} (ht : 1 ≤ t) : IsProbabilityMeasure (lowRankHistExplore P πPast sBar h t) :=
  lowRankHistExplore_def P πPast sBar h t ▸ isProbabilityMeasure_range_mix ht _ fun _ _ ↦
    inferInstance
theorem mul_integral_lowRankHistExplore {H : ℕ} [Fintype A] [Nonempty A]
    (P : EpisodicKernel S A H) (πPast : ℕ → MarkovPolicy S A H) (sBar : S) (h : Fin H) (t : ℕ)
    {f : S × A → ℝ} (hf_m : Measurable f) {C : ℝ} (hf_C : ∀ sa, |f sa| ≤ C) :
    (t : ℝ) * ∫ sa, f sa ∂lowRankHistExplore P πPast sBar h t =
      ∑ i ∈ Finset.range t, ∫ sa, f sa ∂lowRankExploreMeasure P (πPast i) sBar h :=
  lowRankHistExplore_def P πPast sBar h t ▸
    mul_integral_range_mix t _ fun _ _ ↦ integrable_abs_bdd _ hf_m hf_C

end UniformActionAndMixtures

section OneStepBackAndInitialStage

private lemma sq_integral_le_integral_sq_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_m : Measurable f) {C : ℝ} (hf_C : ∀ x, |f x| ≤ C) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ :=
  (Even.convexOn_pow (by decide : Even 2) (𝕜 := ℝ)).map_integral_le (continuous_pow 2).continuousOn
    isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _) (integrable_abs_bdd μ hf_m hf_C)
    (integrable_abs_bdd μ (hf_m.pow_const 2) fun x ↦ sq_abs_le (hf_C x))

private lemma inner_toEuclideanLin_eq_dot {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) : ⟪u, M.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma inner_toEuclideanLin_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪M.toEuclideanLin u, v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, hM.eq, real_inner_comm,
    inner_toEuclideanLin_eq_dot, dotProduct_comm]

private lemma inv_sqrt_props {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    ((CFC.sqrt M)⁻¹).IsHermitian ∧ (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ ∧
      (CFC.sqrt M)⁻¹ * CFC.sqrt M = 1 :=
  ⟨by change ((CFC.sqrt M)⁻¹)ᴴ = _; rw [Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose, (CFC.sqrt_nonneg M).star_eq],
   by rw [hM.posSemidef.inv_sqrt, CFC.sqrt_mul_sqrt_self M⁻¹ hM.inv.posSemidef.nonneg],
   Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1
     (hM.isStrictlyPositive.isUnit_cfcSqrt M))⟩

private lemma toEuclideanLin_mul_apply {d : ℕ} (M₁ M₂ : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (M₁ * M₂).toEuclideanLin x = M₁.toEuclideanLin (M₂.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin]

private lemma norm_inv_cfcSqrt_toEuclideanLin_sq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    ‖((CFC.sqrt M)⁻¹).toEuclideanLin v‖ ^ 2 = ⟪v, (M⁻¹).toEuclideanLin v⟫_ℝ := by
  obtain ⟨hsym, hsq, _⟩ := inv_sqrt_props hM
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_symm hsym, ← toEuclideanLin_mul_apply,
    hsq, real_inner_comm]

private lemma matLM_integral_vecMulVec {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {d : ℕ} {ϕ : α → EuclideanSpace ℝ (Fin d)} (hϕ_m : Measurable ϕ)
    (hϕ_bd : ∀ x, ‖ϕ x‖ ≤ 1) (L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ) :
    L (∫ x, Matrix.vecMulVec (ϕ x).ofLp (ϕ x).ofLp ∂μ) =
      ∫ x, L (Matrix.vecMulVec (ϕ x).ofLp (ϕ x).ofLp) ∂μ := by
  let mLM : (Fin d → Fin d → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hint : Integrable (fun x i j ↦ (ϕ x).ofLp i * (ϕ x).ofLp j) μ := Integrable.of_bound
    (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ((EuclideanSpace.proj (𝕜 := ℝ)
      i).continuous.measurable.comp hϕ_m).mul ((EuclideanSpace.proj (𝕜 := ℝ)
      j).continuous.measurable.comp hϕ_m)).aestronglyMeasurable 1 (ae_of_all _ fun x ↦
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ (pi_norm_le_iff_of_nonneg zero_le_one).2
        fun j ↦ by rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul ((PiLp.norm_apply_le _
          i).trans (hϕ_bd x)) ((PiLp.norm_apply_le _ j).trans (hϕ_bd x)) (abs_nonneg _)
          zero_le_one).trans_eq (mul_one _))
  exact (congrArg L (mLM.toContinuousLinearMap.integral_comp_comm hint)).trans
    ((L.comp mLM).toContinuousLinearMap.integral_comp_comm hint).symm

private def matQuadLM {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ
  where
  toFun M := ⟪v, M.toEuclideanLin v⟫_ℝ
  map_add' _ _ := by simp [map_add, inner_add_right]
  map_smul' _ _ := by simp [map_smul, real_inner_smul_right]

private lemma matQuadLM_vecMulVec {d : ℕ} (v u : EuclideanSpace ℝ (Fin d)) :
    matQuadLM v (Matrix.vecMulVec u.ofLp u.ofLp) = ⟪v, u⟫_ℝ ^ 2 := by
  rw [matQuadLM, LinearMap.coe_mk, AddHom.coe_mk, inner_toEuclideanLin_eq_dot]
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, sq]
  calc ∑ i, v.ofLp i * ∑ j, (u.ofLp i * u.ofLp j) * v.ofLp j
      = ∑ i, (v.ofLp i * u.ofLp i) * ∑ j, u.ofLp j * v.ofLp j :=
        Finset.sum_congr rfl fun i _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]
    _ = (∑ i, u.ofLp i * v.ofLp i) * ∑ j, u.ofLp j * v.ofLp j := by
        rw [← Finset.sum_mul]; simp_rw [mul_comm (v.ofLp _)]

private lemma posSemidef_integral_vecMulVec {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {d : ℕ} {ϕ : α → EuclideanSpace ℝ (Fin d)} (hϕ_m : Measurable ϕ)
    (hϕ_bd : ∀ x, ‖ϕ x‖ ≤ 1) : let G := ∫ x, Matrix.vecMulVec (ϕ x).ofLp (ϕ x).ofLp ∂μ
    G.PosSemidef ∧ G.trace ≤ 1 ∧ G ≤ 1 := by
  intro G
  have hsym : G.IsHermitian := by
    ext i j; let e (r c : Fin d) : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M ↦ M r c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    change e j i G = e i j G
    rw [matLM_integral_vecMulVec μ hϕ_m hϕ_bd (e j i), matLM_integral_vecMulVec μ hϕ_m hϕ_bd]
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm ((ϕ x).ofLp j) ((ϕ x).ofLp i))
  have hquad (v : EuclideanSpace ℝ (Fin d)) :
      ⟪v, G.toEuclideanLin v⟫_ℝ = ∫ x, ⟪v, ϕ x⟫_ℝ ^ 2 ∂μ := by
    change matQuadLM v G = _; rw [matLM_integral_vecMulVec μ hϕ_m hϕ_bd (matQuadLM v)]
    simp_rw [matQuadLM_vecMulVec]
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun v ↦ ?_, ?_, ?_⟩
  · simpa [show v ⬝ᵥ G *ᵥ v = ∫ x, ⟪WithLp.toLp 2 v, ϕ x⟫_ℝ ^ 2 ∂μ from
      (inner_toEuclideanLin_eq_dot G (WithLp.toLp 2 v) _).symm.trans (hquad _)] using
      integral_nonneg fun x ↦ sq_nonneg _
  · change Matrix.traceLinearMap (Fin d) ℝ ℝ G ≤ 1
    rw [matLM_integral_vecMulVec μ hϕ_m hϕ_bd (Matrix.traceLinearMap (Fin d) ℝ ℝ)]
    simp_rw [show ∀ x, Matrix.traceLinearMap (Fin d) ℝ ℝ
        (Matrix.vecMulVec (ϕ x).ofLp (ϕ x).ofLp) = ‖ϕ x‖ ^ 2 from fun x ↦ by
      change (Matrix.vecMulVec (ϕ x).ofLp (ϕ x).ofLp).trace = _
      rw [Matrix.trace_vecMulVec, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]]
    have hm : Measurable (fun x ↦ ‖ϕ x‖ ^ 2) := (continuous_norm.measurable.comp hϕ_m).pow_const 2
    exact (integral_mono (integrable_abs_bdd μ hm fun x ↦ (sq_abs_le (by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hϕ_bd x)).trans_eq (one_pow 2))
      (integrable_const _) fun x ↦ (pow_le_pow_left₀ (norm_nonneg _) (hϕ_bd x) 2).trans_eq
        (one_pow 2)).trans_eq (by simp [probReal_univ])
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub hsym)
      fun v ↦ ?_
    let vLp := WithLp.toLp 2 v; have hq := hquad vLp; rw [inner_toEuclideanLin_eq_dot] at hq
    have h1 : v ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ v = ‖vLp‖ ^ 2 := by
      rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]; simp [vLp, dotProduct, sq]
    have hbd : ∀ x, |⟪vLp, ϕ x⟫_ℝ ^ 2| ≤ ‖vLp‖ ^ 2 := fun x ↦ sq_abs_le
      ((abs_real_inner_le_norm vLp (ϕ x)).trans (mul_le_of_le_one_right (norm_nonneg _) (hϕ_bd x)))
    have hle : ∫ x, ⟪vLp, ϕ x⟫_ℝ ^ 2 ∂μ ≤ ‖vLp‖ ^ 2 := (integral_mono (integrable_abs_bdd μ
      (((continuous_const.inner continuous_id).measurable.comp hϕ_m).pow_const 2) hbd)
      (integrable_const _) fun x ↦ (le_abs_self _).trans (hbd x)).trans_eq (by simp [probReal_univ])
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]; linarith

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Expected feature covariance `Σ_{ρ^t_h, ϕ*_h} = lam I + ∑_{i<t} 𝔼_{d_{π^i,h}}[ϕ* ϕ*ᵀ]`. -/
def lowRankExpectedCov {d H : ℕ} (lam : ℝ) (PStar : EpisodicKernel S A H)
    (ϕStar : S × A → EuclideanSpace ℝ (Fin d)) (πPast : ℕ → MarkovPolicy S A H)
    (sBar : S) (h : Fin H) (t : ℕ) : Matrix (Fin d) (Fin d) ℝ := matrixSeq lam (fun i ↦
  ∫ sa, Matrix.vecMulVec (ϕStar sa).ofLp (ϕStar sa).ofLp ∂stageVisitation PStar (πPast i) sBar h) t
theorem lowRankExpectedCov_def {d H : ℕ} (lam : ℝ) (PStar : EpisodicKernel S A H)
    (ϕStar : S × A → EuclideanSpace ℝ (Fin d)) (πPast : ℕ → MarkovPolicy S A H) (sBar : S)
    (h : Fin H) (t : ℕ) : lowRankExpectedCov lam PStar ϕStar πPast sBar h t = matrixSeq lam
      (fun i ↦ ∫ sa, Matrix.vecMulVec (ϕStar sa).ofLp (ϕStar sa).ofLp ∂stageVisitation PStar
        (πPast i) sBar h) t := by unfold lowRankExpectedCov; rfl
theorem posDef_lowRankExpectedCov {d H : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (PStar : EpisodicKernel S A H) {ϕStar : S × A → EuclideanSpace ℝ (Fin d)}
    (hϕ_m : Measurable ϕStar) (hϕ_bd : ∀ sa, ‖ϕStar sa‖ ≤ 1)
    (πPast : ℕ → MarkovPolicy S A H) (sBar : S) (h : Fin H) (t : ℕ) :
    (lowRankExpectedCov lam PStar ϕStar πPast sBar h t).PosDef :=
  lowRankExpectedCov_def lam PStar ϕStar πPast sBar h t ▸
    posDef_matrixSeq hlam (fun _ ↦ (posSemidef_integral_vecMulVec hϕ_m hϕ_bd).1) t

private lemma integral_stageVisitation_succ {H : ℕ} (P : EpisodicKernel S A H)
    (π π' : MarkovPolicy S A H) (sBar : S) {k : ℕ} (hk1 : k + 1 < H) {u : S × A → ℝ}
    (hu_m : Measurable u) {C : ℝ} (hu_C : ∀ sa, |u sa| ≤ C) :
    let h : Fin H := ⟨k + 1, hk1⟩; let hk := Nat.lt_of_succ_lt hk1
    ∫ sa, u sa ∂(stageStateMeasure P π' sBar h.1 ⊗ₘ π.policy h) =
      ∫ saPrev, ∫ s', (∫ a, u (s', a) ∂π.policy h s') ∂P.kernel ⟨k, hk⟩ saPrev
        ∂stageVisitation P π' sBar ⟨k, hk⟩ := by
  intro h hk; have := isProbabilityMeasure_stageStateMeasure P π' sBar hk1.le
  have : IsProbabilityMeasure (stageStateMeasure P π' sBar h.1 ⊗ₘ π.policy h) :=
    ⟨by rw [Measure.compProd_apply_univ, measure_univ]⟩
  rw [Measure.integral_compProd (integrable_abs_bdd _ hu_m hu_C)]
  change ∫ s', ∫ a, u (s', a) ∂π.policy h s' ∂stageStateMeasure P π' sBar (k + 1) = _
  rw [stageStateMeasure_succ_of_lt P π' sBar hk, ← stageVisitation_def P π' sBar ⟨k, hk⟩]
  exact Measure.integral_bind (P.kernel ⟨k, hk⟩).measurable.aemeasurable
    (integrable_kernel_int _ (π.policy h) hu_m hu_C)

/-- **One-Step-Back Inequality (`lem:look_back`, `main.tex:929-938, 1314-1347`)**. -/
theorem lowRank_look_back [Fintype A] [Nonempty A] {ν : Measure S} [SigmaFinite ν]
    {d H : ℕ} {lam D : ℝ} (hlam : 0 < lam) (hD : 0 ≤ D)
    (mStar : Fin H → LowRankStageParam S A ν d) {k : ℕ} (hk1 : k + 1 < H)
    (π : MarkovPolicy S A H) (πPast : ℕ → MarkovPolicy S A H) (sBar : S) (t : ℕ)
    {f : S × A → ℝ} (hf_m : Measurable f) (hf_bd : ∀ sa, |f sa| ≤ D) :
    let PStar := lowRankEpisodicKernel mStar
    let h : Fin H := ⟨k + 1, hk1⟩; let hPrev : Fin H := ⟨k, Nat.lt_of_succ_lt hk1⟩
    |∫ sa, f sa ∂stageVisitation PStar π sBar h| ≤ (∫ saPrev, ‖((CFC.sqrt (lowRankExpectedCov lam
      PStar (mStar hPrev).ϕ πPast sBar hPrev t))⁻¹).toEuclideanLin ((mStar hPrev).ϕ saPrev)‖
      ∂stageVisitation PStar π sBar hPrev) * Real.sqrt ((Fintype.card A : ℝ) *
      (∑ i ∈ Finset.range t, ∫ sa, f sa ^ 2 ∂lowRankExploreMeasure PStar (πPast i) sBar h) +
      lam * (d : ℝ) * D ^ 2) := by
  intro PStar h hPrev
  let ϕ := (mStar hPrev).ϕ; let μs := (mStar hPrev).μ; let kS := lowRankStageKernel (mStar hPrev)
  let cov := lowRankExpectedCov lam PStar ϕ πPast sBar hPrev t
  have hcov : cov.PosDef := posDef_lowRankExpectedCov hlam PStar (mStar hPrev).measurable_ϕ
    (mStar hPrev).norm_ϕ_le πPast sBar hPrev t
  let R := (CFC.sqrt cov)⁻¹; let Rlin := LinearMap.toContinuousLinearMap R.toEuclideanLin
  have hint_R : Integrable (fun saPrev ↦ ‖R.toEuclideanLin (ϕ saPrev)‖)
      (stageVisitation PStar π sBar hPrev) := Integrable.of_bound
    (continuous_norm.measurable.comp (Rlin.continuous.measurable.comp
      (mStar hPrev).measurable_ϕ)).aestronglyMeasurable ‖Rlin‖ (ae_of_all _ fun saPrev ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (Rlin.le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) ((mStar hPrev).norm_ϕ_le saPrev)))
  have hnonneg : ∀ {u : S × A → ℝ}, Measurable u → (∀ sa, 0 ≤ u sa) → (∀ sa, u sa ≤ D) →
      ∫ sa, u sa ∂stageVisitation PStar π sBar h ≤
        (∫ saPrev, ‖R.toEuclideanLin (ϕ saPrev)‖ ∂stageVisitation PStar π sBar hPrev) *
          Real.sqrt ((Fintype.card A : ℝ) * (∑ i ∈ Finset.range t, ∫ sa, u sa ^ 2
            ∂lowRankExploreMeasure PStar (πPast i) sBar h) + lam * (d : ℝ) * D ^ 2) :=
    fun {u} hu_m hu_0 hu_D ↦ by
    rcases eq_or_lt_of_le hD with rfl | hD_pos
    · simp only [show ∀ sa, u sa = 0 from fun sa ↦ le_antisymm (hu_D sa) (hu_0 sa), integral_zero]
      exact mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (Real.sqrt_nonneg _)
    have hu_abs : ∀ sa, |u sa| ≤ D := fun sa ↦ (abs_of_nonneg (hu_0 sa)).trans_le (hu_D sa)
    let g : S → ℝ := fun s' ↦ ∫ a, u (s', a) ∂π.policy h s'
    have hg_m : Measurable g := hu_m.stronglyMeasurable.integral_kernel_prod_right'.measurable
    have hg_abs : ∀ s', |g s'| ≤ D := fun s' ↦ abs_integral_le_of_le fun a ↦ hu_abs (s', a)
    let g0 : S → ℝ := fun s' ↦ g s' / D
    have hg0_bd : ∀ s', 0 ≤ g0 s' ∧ g0 s' ≤ 1 := fun s' ↦ ⟨div_nonneg (integral_nonneg fun a ↦
      hu_0 (s', a)) hD_pos.le, (div_le_one hD_pos).2 ((le_abs_self _).trans (hg_abs s'))⟩
    have hsmul_eq : (fun s' ↦ g s' • μs s') = fun s' ↦ D • (g0 s' • μs s') :=
      funext fun s' ↦ by dsimp only [g0]; rw [smul_smul, mul_div_cancel₀ _ hD_pos.ne']
    let w : EuclideanSpace ℝ (Fin d) := ∫ s', g s' • μs s' ∂ν
    have hw_norm : ‖w‖ ≤ D * Real.sqrt d := by
      rw [show w = D • ∫ s', g0 s' • μs s' ∂ν by dsimp only [w]; rw [hsmul_eq, integral_smul],
        norm_smul, Real.norm_of_nonneg hD_pos.le]
      exact mul_le_mul_of_nonneg_left ((mStar hPrev).norm_integral_μ_le g0 (hg_m.div_const D)
        hg0_bd) hD_pos.le
    have hw_eq (sa : S × A) : ∫ s', g s' ∂kS sa = ⟪ϕ sa, w⟫_ℝ := by
      have hint_μ : Integrable (fun s' ↦ g s' • μs s') ν := by
        rw [hsmul_eq]; exact ((mStar hPrev).integrable_μ g0 (hg_m.div_const D) hg0_bd).smul D
      rw [integral_lowRankStageKernel, show (fun s' ↦ ⟪ϕ sa, μs s'⟫_ℝ • g s') = fun s' ↦
        (innerSL ℝ (ϕ sa)) (g s' • μs s') from funext fun s' ↦ by simp [mul_comm],
        (innerSL ℝ (ϕ sa)).integral_comp_comm hint_μ, innerSL_apply_apply]
    have hLHS : ∫ sa, u sa ∂stageVisitation PStar π sBar h =
        ∫ saPrev, ⟪ϕ saPrev, w⟫_ℝ ∂stageVisitation PStar π sBar hPrev := by
      rw [stageVisitation_def, integral_stageVisitation_succ PStar π π sBar hk1 hu_m hu_abs]
      dsimp only [PStar]; simp_rw [lowRankEpisodicKernel_kernel]
      exact integral_congr_ae (ae_of_all _ fun saPrev ↦ hw_eq saPrev)
    have hRHS_sq : ‖(CFC.sqrt cov).toEuclideanLin w‖ ^ 2 ≤ (Fintype.card A : ℝ) *
        (∑ i ∈ Finset.range t, ∫ sa, u sa ^ 2 ∂lowRankExploreMeasure PStar (πPast i) sBar h) +
        lam * (d : ℝ) * D ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_symm (Matrix.LE.le.posSemidef
        (CFC.sqrt_nonneg cov)).isHermitian, ← toEuclideanLin_mul_apply,
        CFC.sqrt_mul_sqrt_self cov hcov.posSemidef.nonneg, real_inner_comm]
      change matQuadLM w cov ≤ _; dsimp only [cov, lowRankExpectedCov]
      rw [matrixSeq_def, map_add, map_smul, map_sum, smul_eq_mul]
      have hlam_bd : lam * matQuadLM w 1 ≤ lam * (d : ℝ) * D ^ 2 := by
        have h1 : matQuadLM w (1 : Matrix (Fin d) (Fin d) ℝ) = ‖w‖ ^ 2 := by
          rw [matQuadLM, LinearMap.coe_mk, AddHom.coe_mk, inner_toEuclideanLin_eq_dot,
            Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
        have hw_sq : ‖w‖ ^ 2 ≤ (d : ℝ) * D ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) hw_norm 2).trans_eq
            (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_comm])
        rw [h1]; nlinarith [hlam.le]
      have hsum_bd : ∑ i ∈ Finset.range t, matQuadLM w (∫ sa, Matrix.vecMulVec (ϕ sa).ofLp
          (ϕ sa).ofLp ∂stageVisitation PStar (πPast i) sBar hPrev) ≤ (Fintype.card A : ℝ) *
          ∑ i ∈ Finset.range t, ∫ sa, u sa ^ 2 ∂lowRankExploreMeasure PStar (πPast i) sBar h := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [matLM_integral_vecMulVec _ (mStar hPrev).measurable_ϕ (mStar hPrev).norm_ϕ_le
          (matQuadLM w)]
        simp_rw [matQuadLM_vecMulVec]
        simp_rw [show ∀ sa, ⟪w, (mStar hPrev).ϕ sa⟫_ℝ = ∫ s', g s' ∂kS sa from
          fun sa ↦ (real_inner_comm _ _).trans (hw_eq sa).symm]
        have hu2_abs : ∀ sa, |u sa ^ 2| ≤ D ^ 2 := fun sa ↦ sq_abs_le (hu_abs sa)
        have hu2_m : Measurable (fun sa ↦ u sa ^ 2) := hu_m.pow_const 2
        have hm_u2 :=
          (hu2_m.stronglyMeasurable.integral_kernel_prod_right' (κ := π.policy h)).measurable
        calc ∫ sa, (∫ s', g s' ∂kS sa) ^ 2 ∂stageVisitation PStar (πPast i) sBar hPrev
            ≤ ∫ sa, ∫ s', (∫ a, u (s', a) ^ 2 ∂π.policy h s') ∂kS sa
                ∂stageVisitation PStar (πPast i) sBar hPrev := integral_mono
              (integrable_abs_bdd _
                ((hg_m.stronglyMeasurable.integral_kernel (κ := kS)).measurable.pow_const 2)
                fun _ ↦ sq_abs_le (abs_integral_le_of_le hg_abs))
              (integrable_abs_bdd _ (hm_u2.stronglyMeasurable.integral_kernel (κ := kS)).measurable
                fun _ ↦ abs_integral_le_of_le fun _ ↦ abs_integral_le_of_le fun _ ↦ hu2_abs _)
              fun sa ↦ (sq_integral_le_integral_sq_prob hg_m hg_abs).trans (integral_mono
                (integrable_abs_bdd _ (hg_m.pow_const 2) fun s' ↦ sq_abs_le (hg_abs s'))
                (integrable_kernel_int _ (π.policy h) hu2_m hu2_abs) fun s' ↦
                sq_integral_le_integral_sq_prob (hu_m.comp (measurable_const.prodMk measurable_id))
                  fun a ↦ hu_abs (s', a))
          _ = ∫ sa, u sa ^ 2 ∂(stageStateMeasure PStar (πPast i) sBar h.1 ⊗ₘ π.policy h) := by
              have hs :=
                (integral_stageVisitation_succ PStar π (πPast i) sBar hk1 hu2_m hu2_abs).symm
              dsimp only [PStar, kS] at hs ⊢; rw [lowRankEpisodicKernel_kernel] at hs; exact hs
          _ ≤ (Fintype.card A : ℝ) * ∫ sa, u sa ^ 2 ∂lowRankExploreMeasure PStar (πPast i) sBar h :=
              integral_stageVisitation_le_card_mul_explore PStar π (πPast i) sBar h hu2_m
                (fun _ ↦ sq_nonneg _) fun sa ↦ (le_abs_self _).trans (hu2_abs sa)
      linarith
    have hS_norm := Real.le_sqrt_of_sq_le hRHS_sq; rw [hLHS, ← integral_mul_const]
    refine integral_mono (integrable_abs_bdd _
      ((continuous_id.inner continuous_const).measurable.comp (mStar hPrev).measurable_ϕ)
      fun saPrev ↦ (abs_real_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) ((mStar hPrev).norm_ϕ_le saPrev)))
      (hint_R.mul_const _) fun saPrev ↦ ?_
    obtain ⟨hRsym, _, hRS⟩ := inv_sqrt_props hcov
    have h1 : (R * CFC.sqrt cov).toEuclideanLin w = w := by
      rw [hRS]; ext j; simp [Matrix.toEuclideanLin]
    have heq : ⟪ϕ saPrev, w⟫_ℝ =
        ⟪R.toEuclideanLin (ϕ saPrev), (CFC.sqrt cov).toEuclideanLin w⟫_ℝ := by
      conv_lhs => rw [← h1, toEuclideanLin_mul_apply, inner_toEuclideanLin_symm hRsym]
    rw [heq]; exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hS_norm (norm_nonneg _)))
  have h1 : |∫ sa, f sa ∂stageVisitation PStar π sBar h| ≤
      ∫ sa, |f sa| ∂stageVisitation PStar π sBar h := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  simpa only [sq_abs] using h1.trans (hnonneg (continuous_abs.measurable.comp hf_m)
    (fun _ ↦ abs_nonneg _) hf_bd)

/-- Initial-stage (`h = 0`, `t = 0`) expectation bound `|∫ f ∂d_{π,0}| ≤ D`. -/
theorem lowRank_initial_stage_bound_zero {H : ℕ} (hH : 0 < H) (PStar : EpisodicKernel S A H)
    (π : MarkovPolicy S A H) (sBar : S) {f : S × A → ℝ} {D : ℝ} (hf_bd : ∀ sa, |f sa| ≤ D) :
    |∫ sa, f sa ∂stageVisitation PStar π sBar ⟨0, hH⟩| ≤ D := abs_integral_le_of_le hf_bd

/-- Initial-stage (`h = 0`, `1 ≤ t`) exploration bound (`main.tex:1354` boundary case). -/
theorem lowRank_initial_stage_bound [Fintype A] [Nonempty A] {H : ℕ} (hH : 0 < H)
    (PStar : EpisodicKernel S A H) (π : MarkovPolicy S A H) (πPast : ℕ → MarkovPolicy S A H)
    (sBar : S) {t : ℕ} (ht : 1 ≤ t) {f : S × A → ℝ} (hf_m : Measurable f)
    {D : ℝ} (hf_bd : ∀ sa, |f sa| ≤ D) : |∫ sa, f sa ∂stageVisitation PStar π sBar ⟨0, hH⟩| ≤
      Real.sqrt ((Fintype.card A : ℝ) * (∑ i ∈ Finset.range t, ∫ sa, f sa ^ 2
        ∂lowRankExploreMeasure PStar (πPast i) sBar ⟨0, hH⟩) / (t : ℝ)) := by
  let h0 : Fin H := ⟨0, hH⟩
  have hsq := sq_integral_le_integral_sq_prob (μ := stageVisitation PStar π sBar h0) hf_m hf_bd
  have hsum : (t : ℝ) * (∫ sa, f sa ∂stageVisitation PStar π sBar h0) ^ 2 ≤
      (Fintype.card A : ℝ) * ∑ i ∈ Finset.range t, ∫ sa, f sa ^ 2
        ∂lowRankExploreMeasure PStar (πPast i) sBar h0 := by
    rw [Finset.mul_sum]; refine (by simp : (t : ℝ) * _ = ∑ _i ∈ Finset.range t, _).trans_le
      (Finset.sum_le_sum fun i _ ↦ hsq.trans ?_)
    rw [stageVisitation_def, show stageStateMeasure PStar π sBar h0.1 =
      stageStateMeasure PStar (πPast i) sBar h0.1 by simp [h0]]
    exact integral_stageVisitation_le_card_mul_explore PStar π (πPast i) sBar h0 (hf_m.pow_const 2)
      (fun _ ↦ sq_nonneg _) fun sa ↦ (le_abs_self _).trans (sq_abs_le (hf_bd sa))
  exact Real.le_sqrt_of_sq_le
    (by rw [sq_abs, le_div_iff₀ (Nat.cast_pos.2 ht), mul_comm]; exact hsum)

/-- Elementary telescoping sum `∑_{1 ≤ t < T} 1 / √t ≤ 2 √T`. -/
theorem sum_Ico_one_div_sqrt_le (T : ℕ) :
    ∑ t ∈ Finset.Ico 1 T, (1 / Real.sqrt (t : ℝ)) ≤ 2 * Real.sqrt (T : ℝ) := by
  have hrange : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 / Real.sqrt ((j : ℝ) + 1)) ≤ 2 * Real.sqrt N :=
    fun N ↦ by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]; have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hstep : 1 / Real.sqrt ((m : ℝ) + 1) ≤ 2 * (Real.sqrt ((m : ℝ) + 1) - Real.sqrt m) := by
          rw [div_le_iff₀ (Real.sqrt_pos.2 hpos)]
          have hmul : (Real.sqrt ((m : ℝ) + 1) - Real.sqrt m) *
              (Real.sqrt ((m : ℝ) + 1) + Real.sqrt m) = 1 := by
            rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hpos.le, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
          nlinarith [sub_nonneg.2 (Real.sqrt_le_sqrt (show (m : ℝ) ≤ (m : ℝ) + 1 by linarith))]
        push_cast; linarith
  rcases Nat.eq_zero_or_pos T with rfl | hT; · simp
  have hIco : Finset.Ico 1 T = (Finset.range (T - 1)).map (addLeftEmbedding 1) := by
    ext t; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨t - 1, by omega, by omega⟩, fun ⟨j, hj, hjt⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hIco, Finset.sum_map]
  exact (Finset.sum_le_sum fun j _ ↦ le_of_eq (by simp [addLeftEmbedding_apply, add_comm])).trans
    ((hrange (T - 1)).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le T 1)) zero_le_two))

end OneStepBackAndInitialStage

section LowRankEstimationError

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- **Kernel-Embedding Simulation Bound (`eq:bound-difference`, `main.tex:1306-1312`)**. -/
theorem lowRank_norm_kernelEmbedding_sub_le {H dψ : ℕ}
    (P PStar : EpisodicKernel S A H) (π : MarkovPolicy S A H)
    {ψ : Fin H → S × A → EuclideanSpace ℝ (Fin dψ)} (hψ_sm : ∀ h, StronglyMeasurable (ψ h))
    {B : ℝ} (hB : 0 ≤ B) (hψ_bd : ∀ h sa, ‖ψ h sa‖ ≤ B)
    (htv : ∀ h : Fin H, Measurable (fun sa ↦ tvDist (P.kernel h sa) (PStar.kernel h sa)))
    (sBar : S) : ‖kernelEmbedding P ψ π sBar - kernelEmbedding PStar ψ π sBar‖ ≤ B * Real.sqrt H *
      ∑ h : Fin H, ∫ sa, tvDist (P.kernel h sa) (PStar.kernel h sa)
        ∂stageVisitation PStar π sBar h := by
  let v := kernelEmbedding P ψ π sBar - kernelEmbedding PStar ψ π sBar; change ‖v‖ ≤ _
  by_cases hv : v = 0
  · rw [hv, norm_zero]; exact mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg H))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ tvDist_nonneg)
  let x : EuclideanSpace ℝ (Fin H × Fin dψ) := ‖v‖⁻¹ • v
  have hx_v : ⟪x, v⟫_ℝ = ‖v‖ := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
    ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv), one_mul]
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  let c : Fin H → S × A → ℝ := fun h sa ↦ ⟪blockSlice x h, ψ h sa⟫_ℝ
  have hc_sm : ∀ h, StronglyMeasurable (c h) := fun h ↦
    (continuous_const.inner continuous_id).comp_stronglyMeasurable (hψ_sm h)
  have hθ : ∑ h : Fin H, ‖blockSlice x h‖ ^ 2 ≤ 1 := by
    rw [← one_pow 2, ← hx_norm, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun h _ ↦ by rw [EuclideanSpace.norm_sq_eq]; simp).le
  have hbd_θ : ∀ h sa, |c h sa| ≤ B * ‖blockSlice x h‖ := fun h sa ↦ by
    dsimp only [c]; rw [mul_comm]; exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hψ_bd h sa) (norm_nonneg _))
  have hbd_B : ∀ h sa, |c h sa| ≤ B := fun h sa ↦ (hbd_θ h sa).trans (mul_le_of_le_one_right hB (by
    have h1 := Finset.single_le_sum (f := fun h' : Fin H ↦ ‖blockSlice x h'‖ ^ 2)
      (fun h' _ ↦ sq_nonneg _) (Finset.mem_univ h)
    nlinarith [norm_nonneg (blockSlice x h), h1.trans hθ]))
  rw [← hx_v, inner_sub_right, inner_kernelEmbedding_eq_valueFun P hψ_sm hψ_bd,
    inner_kernelEmbedding_eq_valueFun PStar hψ_sm hψ_bd,
    valueFun_sub_eq_of_same_cost P PStar π hc_sm hbd_B sBar, Finset.mul_sum]
  simp_rw [kernelEval_def]; refine Finset.sum_le_sum fun h _ ↦ ?_
  have hV_sm := valueFun_stronglyMeasurable P π hc_sm (h.1 + 1)
  have hV_bd : ∀ s', |valueFun P π c (h.1 + 1) s'| ≤ B * Real.sqrt H := fun s' ↦
    abs_valueFun_le_sqrt P π hc_sm hB (θ := fun h' ↦ ‖blockSlice x h'‖) hθ
      (fun h' sa ↦ (hbd_θ h' sa).trans_eq (by rw [abs_of_nonneg (norm_nonneg _)])) h.isLt s'
  rw [← integral_const_mul]
  exact integral_mono
    (integrable_abs_bdd _ ((hV_sm.integral_kernel (κ := P.kernel h)).measurable.sub
      (hV_sm.integral_kernel (κ := PStar.kernel h)).measurable) fun sa ↦ (abs_sub _ _).trans
      (add_le_add (abs_integral_le_of_le (μ := P.kernel h sa) hV_bd)
        (abs_integral_le_of_le (μ := PStar.kernel h sa) hV_bd)))
    ((integrable_abs_bdd _ (htv h) fun sa ↦ by
      rw [abs_of_nonneg tvDist_nonneg]; exact tvDist_le_add.trans_eq
        (by rw [probReal_univ, probReal_univ, one_add_one_eq_two])).const_mul (B * Real.sqrt H))
    fun sa ↦ (le_abs_self _).trans (abs_integral_sub_integral_le_mul_tvDist hV_sm.measurable hV_bd)

/-- Explicit non-asymptotic low-rank estimation error upper bound (`lem:appendix-error-lowrank`). -/
def lowRankEstErrorBound (H T A_card d Mcard : ℕ) (B δ : ℝ) : ℝ :=
  let L := max (Real.log ((4 * (T : ℝ) * (H : ℝ) * (Mcard : ℝ)) / δ)) 0
  B * Real.sqrt H * ((2 + 2 * Real.sqrt ((A_card : ℝ) * 176 * L * (T : ℝ))) + ((H - 1 : ℕ) : ℝ) *
    Real.sqrt ((A_card : ℝ) * 176 * L + 4 * (d : ℝ)) *
      Real.sqrt (2 * (d : ℝ) * (T : ℝ) * Real.log (1 + (T : ℝ) / (d : ℝ))))
theorem lowRankEstErrorBound_def (H T A_card d Mcard : ℕ) (B δ : ℝ) :
    lowRankEstErrorBound H T A_card d Mcard B δ =
      let L := max (Real.log ((4 * (T : ℝ) * (H : ℝ) * (Mcard : ℝ)) / δ)) 0
      B * Real.sqrt H * ((2 + 2 * Real.sqrt ((A_card : ℝ) * 176 * L * (T : ℝ))) +
        ((H - 1 : ℕ) : ℝ) * Real.sqrt ((A_card : ℝ) * 176 * L + 4 * (d : ℝ)) *
          Real.sqrt (2 * (d : ℝ) * (T : ℝ) * Real.log (1 + (T : ℝ) / (d : ℝ)))) := by
  unfold lowRankEstErrorBound; rfl
theorem lowRankEstErrorBound_nonneg {H T A_card d Mcard : ℕ} {B δ : ℝ} (hB : 0 ≤ B) :
    0 ≤ lowRankEstErrorBound H T A_card d Mcard B δ := by
  rw [lowRankEstErrorBound_def]; have hlog : 0 ≤ Real.log (1 + (T : ℝ) / (d : ℝ)) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (T : ℝ) / (d : ℝ) by positivity]); positivity
theorem lowRankEstErrorBound_mono_Mcard {H T A_card d M₁ M₂ : ℕ} {B δ : ℝ}
    (hB : 0 ≤ B) (hT : 0 < T) (hH : 0 < H) (hδ : 0 < δ) (hM₁ : 0 < M₁) (hM : M₁ ≤ M₂) :
    lowRankEstErrorBound H T A_card d M₁ B δ ≤ lowRankEstErrorBound H T A_card d M₂ B δ := by
  rw [lowRankEstErrorBound_def, lowRankEstErrorBound_def]; dsimp only
  have hlog_le : max (Real.log ((4 * (T : ℝ) * (H : ℝ) * (M₁ : ℝ)) / δ)) 0 ≤
      max (Real.log ((4 * (T : ℝ) * (H : ℝ) * (M₂ : ℝ)) / δ)) 0 :=
    max_le_max_right 0 (Real.log_le_log (by positivity) (by gcongr))
  gcongr

private lemma stage_succ_tv_sum_le [Fintype A] [Nonempty A] {ν : Measure S} [SigmaFinite ν]
    {H T d : ℕ} (mStar : Fin H → LowRankStageParam S A ν d) (πPast : ℕ → MarkovPolicy S A H)
    (sBar : S) {k : ℕ} (hk1 : k + 1 < H) {f : ℕ → S × A → ℝ}
    (hf_m : ∀ t < T, Measurable (f t)) (hf_bd : ∀ t < T, ∀ sa, |f t sa| ≤ 2) {L : ℝ}
    (hball : ∀ t < T, ∑ i ∈ Finset.range t, ∫ sa, f t sa ^ 2
      ∂lowRankExploreMeasure (lowRankEpisodicKernel mStar) (πPast i) sBar ⟨k + 1, hk1⟩ ≤ 176 * L) :
    ∑ t ∈ Finset.range T, ∫ sa, f t sa ∂stageVisitation (lowRankEpisodicKernel mStar)
      (πPast t) sBar ⟨k + 1, hk1⟩ ≤ Real.sqrt ((Fintype.card A : ℝ) * 176 * L + 4 * (d : ℝ)) *
        Real.sqrt (2 * (d : ℝ) * (T : ℝ) * Real.log (1 + (T : ℝ) / (d : ℝ))) := by
  let PStar := lowRankEpisodicKernel mStar
  let h : Fin H := ⟨k + 1, hk1⟩; let hPrev : Fin H := ⟨k, Nat.lt_of_succ_lt hk1⟩
  let ϕ := (mStar hPrev).ϕ
  let u (t : ℕ) : ℝ := ∫ saPrev, ‖((CFC.sqrt (lowRankExpectedCov 1 PStar ϕ πPast sBar hPrev
    t))⁻¹).toEuclideanLin (ϕ saPrev)‖ ∂stageVisitation PStar (πPast t) sBar hPrev
  let ξ : ℝ := Real.sqrt ((Fintype.card A : ℝ) * 176 * L + 4 * (d : ℝ))
  have hstep : ∀ t ∈ Finset.range T,
      ∫ sa, f t sa ∂stageVisitation PStar (πPast t) sBar h ≤ u t * ξ := fun t ht ↦ by
    have htT := Finset.mem_range.1 ht
    refine ((le_abs_self _).trans (lowRank_look_back zero_lt_one (by norm_num : (0 : ℝ) ≤ 2)
      mStar hk1 (πPast t) πPast sBar t (hf_m t htT) (hf_bd t htT))).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (integral_nonneg fun _ ↦ norm_nonneg _))
    nlinarith [hball t htT, show (0 : ℝ) ≤ (Fintype.card A : ℝ) by positivity]
  let G (i : ℕ) : Matrix (Fin d) (Fin d) ℝ := ∫ saPrev, Matrix.vecMulVec (ϕ saPrev).ofLp
    (ϕ saPrev).ofLp ∂stageVisitation PStar (πPast i) sBar hPrev
  have hG_props : ∀ i, (G i).PosSemidef ∧ (G i).trace ≤ 1 ∧ G i ≤ 1 :=
    fun _ ↦ posSemidef_integral_vecMulVec (mStar hPrev).measurable_ϕ (mStar hPrev).norm_ϕ_le
  have hu_sq (t : ℕ) : (u t) ^ 2 ≤ (G t * (matrixSeq 1 G t)⁻¹).trace := by
    let covT := lowRankExpectedCov 1 PStar ϕ πPast sBar hPrev t
    have hcovT : covT.PosDef := posDef_lowRankExpectedCov zero_lt_one PStar
      (mStar hPrev).measurable_ϕ (mStar hPrev).norm_ϕ_le πPast sBar hPrev t
    let R := (CFC.sqrt covT)⁻¹; let Rlin := LinearMap.toContinuousLinearMap R.toEuclideanLin
    have hj : (u t) ^ 2 ≤ ∫ saPrev, ‖R.toEuclideanLin (ϕ saPrev)‖ ^ 2
        ∂stageVisitation PStar (πPast t) sBar hPrev :=
      sq_integral_le_integral_sq_prob (f := fun saPrev ↦ ‖R.toEuclideanLin (ϕ saPrev)‖)
        (C := ‖Rlin‖) (Rlin.continuous.measurable.comp (mStar hPrev).measurable_ϕ).norm
        (fun saPrev ↦ by
          rw [abs_of_nonneg (norm_nonneg _)]
          exact (Rlin.le_opNorm _).trans
            (mul_le_of_le_one_right (norm_nonneg _) ((mStar hPrev).norm_ϕ_le saPrev)))
    let trLM : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M ↦ (M * covT⁻¹).trace, map_add' := fun _ _ ↦ by rw [Matrix.add_mul,
          Matrix.trace_add], map_smul' := fun _ _ ↦ by simp [Matrix.trace_smul] }
    have hpt_tr : (fun saPrev ↦ ‖R.toEuclideanLin (ϕ saPrev)‖ ^ 2) = fun saPrev ↦
        trLM (Matrix.vecMulVec (ϕ saPrev).ofLp (ϕ saPrev).ofLp) := funext fun saPrev ↦ by
      rw [norm_inv_cfcSqrt_toEuclideanLin_sq hcovT]
      simp only [trLM, LinearMap.coe_mk, AddHom.coe_mk, inner_toEuclideanLin_eq_dot, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        have hij : covT⁻¹ j i = covT⁻¹ i j := by
          simpa using congrArg (· i j) hcovT.inv.posSemidef.isHermitian.eq
        rw [hij]; ring
    rw [← lowRankExpectedCov_def 1 PStar ϕ πPast sBar hPrev t, show (G t * covT⁻¹).trace =
      trLM (G t) from rfl, matLM_integral_vecMulVec (stageVisitation PStar (πPast t) sBar hPrev)
      (mStar hPrev).measurable_ϕ (mStar hPrev).norm_ϕ_le trLM]
    exact hj.trans_eq (by rw [hpt_tr])
  have hpot := sum_trace_mul_matrixSeq_inv_le_log (B := 1) le_rfl (fun i ↦ (hG_props i).1)
    (fun i ↦ (hG_props i).2.2) (fun i _ ↦ (hG_props i).2.1.trans_eq (one_pow 2).symm) (T := T)
  rw [one_pow, mul_one, mul_one] at hpot
  have hcs : (∑ t ∈ Finset.range T, u t) ^ 2 ≤ (T : ℝ) * ∑ t ∈ Finset.range T, u t ^ 2 := by
    simpa [Finset.card_range] using sq_sum_le_card_mul_sum_sq (s := Finset.range T) (f := u)
  have hu_sum : ∑ t ∈ Finset.range T, u t ≤ Real.sqrt (2 * (d : ℝ) * (T : ℝ) *
      Real.log (1 + (T : ℝ) / (d : ℝ))) := Real.le_sqrt_of_sq_le (hcs.trans (by
    have h1 := (Finset.sum_le_sum fun t _ ↦ hu_sq t).trans hpot
    nlinarith [Nat.cast_nonneg (α := ℝ) T]))
  exact ((Finset.sum_le_sum hstep).trans_eq (Finset.sum_mul _ _ _).symm).trans (by
    rw [mul_comm ξ]; exact mul_le_mul_of_nonneg_right hu_sum (Real.sqrt_nonneg _))

private lemma optimism_value_diff_mixed_le_zero {H dψ : ℕ} (T : ℕ)
    (PStar : EpisodicKernel S A H) {ψ : Fin H → S × A → EuclideanSpace ℝ (Fin dψ)}
    (hψ_sm : ∀ h, StronglyMeasurable (ψ h)) {B : ℝ} (hψ_bd : ∀ h p, ‖ψ h p‖ ≤ B) (sBar : S)
    (C : ℕ → Set (EpisodicKernel S A H)) (PAlg : ℕ → EpisodicKernel S A H)
    (πAlg : ℕ → MarkovPolicy S A H) (θ : ℕ → EuclideanSpace ℝ (Fin H × Fin dψ))
    (mStar : MixedPolicy S A H) (hmem : ∀ t < T, PStar ∈ C t)
    (hopt : ∀ t < T, ∀ (π : MarkovPolicy S A H) (P : EpisodicKernel S A H), P ∈ C t →
      valueFun (PAlg t) (πAlg t) (fun h p ↦ ⟪blockSlice (θ t) h, ψ h p⟫_ℝ) 0 sBar ≤
      valueFun P π (fun h p ↦ ⟪blockSlice (θ t) h, ψ h p⟫_ℝ) 0 sBar) :
    ∑ t ∈ Finset.range T,
      ⟪θ t, kernelEmbedding (PAlg t) ψ (πAlg t) sBar - mixedKernelEmbedding PStar ψ mStar sBar⟫_ℝ ≤
      0 := by
  refine Finset.sum_nonpos fun t ht ↦ ?_; have htT := Finset.mem_range.1 ht
  rw [mixedKernelEmbedding_def, inner_sub_right, inner_sum,
    show ⟪θ t, kernelEmbedding (PAlg t) ψ (πAlg t) sBar⟫_ℝ = ∑ i, mStar.weights i *
      ⟪θ t, kernelEmbedding (PAlg t) ψ (πAlg t) sBar⟫_ℝ by rw [← Finset.sum_mul,
      mStar.sum_weights, one_mul], ← Finset.sum_sub_distrib]
  refine Finset.sum_nonpos fun i _ ↦ ?_; rw [real_inner_smul_right, ← mul_sub]
  refine mul_nonpos_of_nonneg_of_nonpos (mStar.weights_nonneg i) ?_
  rw [inner_kernelEmbedding_eq_valueFun (PAlg t) hψ_sm hψ_bd,
    inner_kernelEmbedding_eq_valueFun PStar hψ_sm hψ_bd]
  exact sub_nonpos.2 (hopt t htT (mStar.policies i) PStar (hmem t htT))

end LowRankEstimationError

section LowRankShared

variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] {m0 : MeasurableSpace Ω}
  [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
  [Fintype A] [Nonempty A] {ν : Measure S} [SigmaFinite ν] {H T d dψ : ℕ}
  (hT : 0 < T) (hH : 0 < H) {M : Finset (LowRankStageParam S A ν d)}
  {mStar : Fin H → LowRankStageParam S A ν d} (hmStar : ∀ h, mStar h ∈ M)
  {PAlg : ℕ → Ω → EpisodicKernel S A H} {πAlg : ℕ → Ω → MarkovPolicy S A H} (sBar : S)
  (hd_meas : ∀ i < T, ∀ h : Fin H,
    Measurable[ℱ i] fun ω ↦ lowRankExploreMeasure (lowRankEpisodicKernel mStar) (πAlg i ω) sBar h)
  {Z : ℕ → Fin H → Ω → S × A} (hZ : ∀ i < T, ∀ h, Measurable[ℱ (i + 1)] (Z i h))
  {Y : ℕ → Fin H → Ω → S} (hY : ∀ i < T, ∀ h, Measurable[ℱ (i + 1)] (Y i h))
  (hcond : ∀ i < T, ∀ h : Fin H, ∀ᵐ ω ∂μ.trim (ℱ.le i),
    (condExpKernel μ (ℱ i) ω).map (fun y ↦ (Z i h y, Y i h y)) =
      lowRankExploreMeasure (lowRankEpisodicKernel mStar) (πAlg i ω) sBar h ⊗ₘ
        lowRankStageKernel (mStar h))
  {mHat : ℕ → Fin H → Ω → LowRankStageParam S A ν d}
  (hmle : ∀ t < T, ∀ h, IsLowRankStageMLE M (fun i ↦ Z i h) (fun i ↦ Y i h) t (mHat t h))
  {δ : ℝ} (hδ : 0 < δ) (hPAlg_mem : ∀ t < T, ∀ ω, lowRankEpisodicKernel mStar ∈
      lowRankConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω →
    PAlg t ω ∈ lowRankConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω)
  {ψ : Fin H → S × A → EuclideanSpace ℝ (Fin dψ)} (hψ_sm : ∀ h, StronglyMeasurable (ψ h))
  {B : ℝ} (hB : 0 ≤ B) (hψ_bd : ∀ h sa, ‖ψ h sa‖ ≤ B)

include ℱ hT hH hmStar hd_meas hZ hY hcond hmle hδ hPAlg_mem hψ_sm hB hψ_bd

/-- **Low-Rank Estimation Error (`lem:appendix-error-lowrank`, `main.tex:940-946, 1298-1380`)**. -/
theorem lowRank_estimation_error_prob :
    let PStar := lowRankEpisodicKernel mStar
    1 - δ ≤ μ.real {ω |
      (∀ t < T, PStar ∈ lowRankConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω) ∧
      (T : ℝ) * ‖mixedKernelEmbedding PStar ψ (uniformMixPolicy hT fun t ↦ πAlg t.1 ω) sBar -
          (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, kernelEmbedding (PAlg t ω) ψ (πAlg t ω) sBar‖ ≤
        lowRankEstErrorBound H T (Fintype.card A) d M.card B δ} := by
  intro PStar
  have hshrink := lowRank_shrink_ball_prob hT hH hmStar
    (dHat := fun i h ω ↦ lowRankExploreMeasure PStar (πAlg i ω) sBar h)
    (fun _ _ _ _ ↦ inferInstance) hd_meas hZ hY hcond hmle hδ
  refine hshrink.trans (measureReal_mono (fun ω hω ↦ ⟨hω.1, ?_⟩) (measure_ne_top μ _))
  let L := max (Real.log ((4 * (T : ℝ) * (H : ℝ) * (M.card : ℝ)) / δ)) 0
  let dTV (t : ℕ) (h : Fin H) (sa : S × A) : ℝ :=
    tvDist ((PAlg t ω).kernel h sa) (PStar.kernel h sa)
  have hm_ex :
      ∀ t < T, ∃ m : Fin H → LowRankStageParam S A ν d, lowRankEpisodicKernel m = PAlg t ω :=
    fun t ht ↦ let ⟨m, _, hm⟩ :=
      mem_lowRankConfidenceSet_iff.1 (hPAlg_mem t ht ω (hω.1 t ht)); ⟨m, hm⟩
  have htv_m : ∀ t < T, ∀ h : Fin H, Measurable (dTV t h) := fun t ht h ↦ by
    obtain ⟨m, hm⟩ := hm_ex t ht; dsimp only [dTV, PStar]; rw [← hm]
    simp_rw [lowRankEpisodicKernel_kernel]
    exact measurable_tvDist_lowRankStageKernel (m h) (mStar h)
  have htv_bd : ∀ t < T, ∀ h : Fin H, ∀ sa, |dTV t h sa| ≤ 2 := fun t ht h sa ↦ by
    obtain ⟨m, hm⟩ := hm_ex t ht; dsimp only [dTV, PStar]
    rw [abs_of_nonneg tvDist_nonneg, ← hm]; simp_rw [lowRankEpisodicKernel_kernel]
    exact tvDist_lowRankStageKernel_le_two (m h) (mStar h) sa
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hnorm_split : (T : ℝ) * ‖mixedKernelEmbedding PStar ψ
        (uniformMixPolicy hT fun t ↦ πAlg t.1 ω) sBar -
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, kernelEmbedding (PAlg t ω) ψ (πAlg t ω) sBar‖ ≤
      B * Real.sqrt H * ∑ h : Fin H, ∑ t ∈ Finset.range T,
        ∫ sa, dTV t h sa ∂stageVisitation PStar (πAlg t ω) sBar h := by
    calc _ = ‖(T : ℝ) • ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, kernelEmbedding PStar ψ (πAlg t ω) sBar -
            (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, kernelEmbedding (PAlg t ω) ψ (πAlg t ω) sBar)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hT_pos.le, mixedKernelEmbedding_uniformMix,
            Fin.sum_univ_eq_sum_range (fun t ↦ kernelEmbedding PStar ψ (πAlg t ω) sBar)]
      _ = ‖∑ t ∈ Finset.range T, (kernelEmbedding PStar ψ (πAlg t ω) sBar -
            kernelEmbedding (PAlg t ω) ψ (πAlg t ω) sBar)‖ := by
          rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hT_pos.ne', one_smul, one_smul,
            Finset.sum_sub_distrib]
      _ ≤ ∑ t ∈ Finset.range T, B * Real.sqrt H * ∑ h : Fin H,
            ∫ sa, dTV t h sa ∂stageVisitation PStar (πAlg t ω) sBar h := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_); rw [norm_sub_rev]
          exact lowRank_norm_kernelEmbedding_sub_le _ _ _ hψ_sm hB hψ_bd
            (htv_m t (Finset.mem_range.1 ht)) sBar
      _ = _ := by rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm
  have h0_bd : ∑ t ∈ Finset.range T, ∫ sa, dTV t ⟨0, hH⟩ sa ∂stageVisitation PStar (πAlg t ω)
      sBar ⟨0, hH⟩ ≤ 2 + 2 * Real.sqrt ((Fintype.card A : ℝ) * 176 * L * (T : ℝ)) := by
    rw [show Finset.range T = insert 0 (Finset.Ico 1 T) from by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    have h0_term := (le_abs_self _).trans (lowRank_initial_stage_bound_zero hH PStar
      (πAlg 0 ω) sBar (htv_bd 0 hT ⟨0, hH⟩))
    have hico : ∑ t ∈ Finset.Ico 1 T, ∫ sa, dTV t ⟨0, hH⟩ sa ∂stageVisitation PStar (πAlg t ω)
        sBar ⟨0, hH⟩ ≤ 2 * Real.sqrt ((Fintype.card A : ℝ) * 176 * L * (T : ℝ)) :=
      calc _ ≤ ∑ t ∈ Finset.Ico 1 T, Real.sqrt ((Fintype.card A : ℝ) * 176 * L) *
              (1 / Real.sqrt (t : ℝ)) := Finset.sum_le_sum fun t ht ↦ by
            obtain ⟨ht1, htT⟩ := Finset.mem_Ico.1 ht
            have hbd := (le_abs_self _).trans (lowRank_initial_stage_bound hH PStar (πAlg t ω)
              (fun i ↦ πAlg i ω) sBar ht1 (htv_m t htT ⟨0, hH⟩) (htv_bd t htT ⟨0, hH⟩))
            have hb : ∑ i ∈ Finset.range t, ∫ sa, dTV t ⟨0, hH⟩ sa ^ 2
                ∂lowRankExploreMeasure PStar (πAlg i ω) sBar ⟨0, hH⟩ ≤ 176 * L := by
              simpa only [dTV, PStar] using (hω.2 t htT (PAlg t ω)
                (hPAlg_mem t htT ω (hω.1 t htT)) ⟨0, hH⟩).trans
                (mul_le_mul_of_nonneg_left (le_max_left _ 0) (by norm_num))
            have hsq : (Fintype.card A : ℝ) * (∑ i ∈ Finset.range t, ∫ sa, dTV t ⟨0, hH⟩ sa ^ 2
                ∂lowRankExploreMeasure PStar (πAlg i ω) sBar ⟨0, hH⟩) / (t : ℝ) ≤
                ((Fintype.card A : ℝ) * 176 * L) / (t : ℝ) := by rw [mul_assoc]; gcongr
            exact hbd.trans ((Real.sqrt_le_sqrt hsq).trans_eq
              (by rw [Real.sqrt_div (by positivity), div_eq_mul_one_div]))
        _ ≤ Real.sqrt ((Fintype.card A : ℝ) * 176 * L) * (2 * Real.sqrt (T : ℝ)) :=
            (Finset.mul_sum _ _ _).symm.trans_le
              (mul_le_mul_of_nonneg_left (sum_Ico_one_div_sqrt_le T) (Real.sqrt_nonneg _))
        _ = 2 * Real.sqrt ((Fintype.card A : ℝ) * 176 * L * (T : ℝ)) := by
            rw [mul_left_comm, ← Real.sqrt_mul (by positivity)]
    linarith
  have hstages : ∑ h : Fin H, ∑ t ∈ Finset.range T,
      ∫ sa, dTV t h sa ∂stageVisitation PStar (πAlg t ω) sBar h ≤
      (2 + 2 * Real.sqrt ((Fintype.card A : ℝ) * 176 * L * (T : ℝ))) + ((H - 1 : ℕ) : ℝ) *
        Real.sqrt ((Fintype.card A : ℝ) * 176 * L + 4 * (d : ℝ)) *
        Real.sqrt (2 * (d : ℝ) * (T : ℝ) * Real.log (1 + (T : ℝ) / (d : ℝ))) := by
    let gH (h : Fin H) : ℝ := ∑ t ∈ Finset.range T,
      ∫ sa, dTV t h sa ∂stageVisitation PStar (πAlg t ω) sBar h
    rw [← Finset.add_sum_erase Finset.univ gH (Finset.mem_univ ⟨0, hH⟩)]
    let C := Real.sqrt ((Fintype.card A : ℝ) * 176 * L + 4 * (d : ℝ)) *
      Real.sqrt (2 * (d : ℝ) * (T : ℝ) * Real.log (1 + (T : ℝ) / (d : ℝ)))
    have herase : ∑ h ∈ Finset.univ.erase (⟨0, hH⟩ : Fin H), gH h ≤ ((H - 1 : ℕ) : ℝ) * C :=
      (Finset.sum_le_sum (g := fun _ ↦ C) fun h hh ↦ by
        have hpos : 0 < h.1 := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.1 hh).1 (Fin.ext h0)
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have hk1 : k + 1 < H := by omega
        rw [show h = ⟨k + 1, hk1⟩ from Fin.ext hk]; dsimp only [gH, dTV, PStar, C]
        exact stage_succ_tv_sum_le mStar (fun i ↦ πAlg i ω) sBar hk1
          (fun t ht ↦ htv_m t ht _) (fun t ht ↦ htv_bd t ht _) fun t ht ↦
          (hω.2 t ht (PAlg t ω) (hPAlg_mem t ht ω (hω.1 t ht)) ⟨k + 1, hk1⟩).trans
            (mul_le_mul_of_nonneg_left (le_max_left _ 0) (by norm_num))).trans_eq
          (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul])
    linarith [h0_bd, herase]
  rw [lowRankEstErrorBound_def]
  exact hnorm_split.trans (mul_le_mul_of_nonneg_left hstages (mul_nonneg hB (Real.sqrt_nonneg H)))

/-- Product-class (`|M| ≤ |Θ| * |Υ|`) variant of `lowRank_estimation_error_prob`. -/
theorem lowRank_estimation_error_prob_prod (Θ : Finset (S × A → EuclideanSpace ℝ (Fin d)))
    (Υ : Finset (S → EuclideanSpace ℝ (Fin d))) (hM : ∀ m ∈ M, m.ϕ ∈ Θ ∧ m.μ ∈ Υ) :
    let PStar := lowRankEpisodicKernel mStar
    1 - δ ≤ μ.real {ω |
      (∀ t < T, PStar ∈ lowRankConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω) ∧
      (T : ℝ) * ‖mixedKernelEmbedding PStar ψ (uniformMixPolicy hT fun t ↦ πAlg t.1 ω) sBar -
          (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, kernelEmbedding (PAlg t ω) ψ (πAlg t ω) sBar‖ ≤
        lowRankEstErrorBound H T (Fintype.card A) d (Θ.card * Υ.card) B δ} := by
  intro PStar
  have hmono := lowRankEstErrorBound_mono_Mcard (H := H) (T := T) (A_card := Fintype.card A)
    (d := d) hB hT hH hδ (Finset.card_pos.2 ⟨mStar ⟨0, hH⟩, hmStar _⟩)
    (card_lowRankStageParam_le_mul M Θ Υ hM)
  exact (lowRank_estimation_error_prob hT hH hmStar sBar hd_meas hZ hY hcond hmle hδ hPAlg_mem
    hψ_sm hB hψ_bd).trans (measureReal_mono (fun ω hω ↦ ⟨hω.1, hω.2.trans hmono⟩)
      (measure_ne_top μ _))

section MainAndApps

variable {q u : Ω → ℕ → WithLp 2 (EuclideanSpace ℝ (Fin H × Fin dψ) ×
    WithLp 2 (EuclideanSpace ℝ (Fin H × Fin dψ) × ℝ))}
  (hopt : ∀ t < T, ∀ ω, lowRankEpisodicKernel mStar ∈
      lowRankConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω →
    ∀ (π : MarkovPolicy S A H) (P : EpisodicKernel S A H),
      P ∈ lowRankConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω →
      valueFun (PAlg t ω) (πAlg t ω)
        (fun h p ↦ ⟪blockSlice ((q ω t).fst + (q ω t).snd.fst) h, ψ h p⟫_ℝ) 0 sBar ≤
      valueFun P π (fun h p ↦ ⟪blockSlice ((q ω t).fst + (q ω t).snd.fst) h, ψ h p⟫_ℝ) 0 sBar)

include hopt

/-- **Main Low-Rank C²MDP Theorem (`thm:main-thm-lowrank`, `main.tex:899-908`)**. -/
theorem lowRank_main_regret_and_violation_prob {f g : EuclideanSpace ℝ (Fin H × Fin dψ) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : LipschitzWith 1 f)
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_lip : LipschitzWith 1 g)
    {psi' psiStar : EuclideanSpace ℝ (Fin H × Fin dψ)}
    (hpsi' : psi' ∈ visitationSet (lowRankEpisodicKernel mStar) ψ sBar) (hgpsi' : g psi' < 0)
    (hpsiStar : psiStar ∈ visitationSet (lowRankEpisodicKernel mStar) ψ sBar)
    (hgpsiStar : g psiStar ≤ 0)
    (hmin : IsMinOn f {x ∈ visitationSet (lowRankEpisodicKernel mStar) ψ sBar | g x ≤ 0} psiStar)
    {Γ G_g : ℝ} (hΓ_pos : 0 < Γ) (hΓ : slaterMultiplierBound f g psi' psiStar ≤ Γ)
    (hg_bd : ∀ x ∈ Metric.closedBall 0 (B * Real.sqrt H), |g x| ≤ G_g)
    (htraj : ∀ ω, (∀ t < T, lowRankEpisodicKernel mStar ∈
        lowRankConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω) →
      IsOPDODualTraj (Metric.closedBall 0 (B * Real.sqrt H)) f g Γ T
        (fun _ ↦ opdoDualRadius Γ / (opdoDualGradBound (B * Real.sqrt H) G_g * Real.sqrt T))
        (fun t ↦ kernelEmbedding (PAlg t ω) ψ (πAlg t ω) sBar) (q ω) (u ω)) :
    let PStar := lowRankEpisodicKernel mStar
    let Δ_est := lowRankEstErrorBound H T (Fintype.card A) d M.card B δ
    let R_opdo := opdoDualRadius Γ * opdoDualGradBound (B * Real.sqrt H) G_g * Real.sqrt T
    1 - δ ≤ μ.real {ω |
      let psiHat := mixedKernelEmbedding PStar ψ (uniformMixPolicy hT fun t ↦ πAlg t.1 ω) sBar
      c2mdpRegret T f psiHat psiStar ≤ Δ_est + R_opdo ∧
        c2mdpViolation T g psiHat ≤ ((1 + 2 * Γ) * Δ_est + R_opdo) / Γ} := by
  intro PStar Δ_est R_opdo
  obtain ⟨γStar, _, hγStar_le, hsad⟩ := exists_lagrangianSaddle_visitationSet_of_slater PStar ψ sBar
    (hf_conv.subset (Set.subset_univ _) (convex_visitationSet PStar ψ sBar))
    (hg_conv.subset (Set.subset_univ _) (convex_visitationSet PStar ψ sBar))
    hpsi' hgpsi' hpsiStar hgpsiStar hmin
  obtain ⟨mStarPol, rfl⟩ := (mem_visitationSet_iff PStar ψ sBar psiStar).1 hpsiStar
  refine (lowRank_estimation_error_prob hT hH hmStar sBar hd_meas hZ hY hcond hmle hδ hPAlg_mem
    hψ_sm hB hψ_bd).trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
  simp_rw [c2mdpRegret_def, c2mdpViolation_def]
  exact opdo_regret_and_violation_of_proxy_dist (convex_closedBall 0 (B * Real.sqrt H))
    hf_conv hf_lip hg_conv hg_lip hΓ_pos (lowRankEstErrorBound_nonneg hB)
    (fun _ hx ↦ mem_closedBall_zero_iff.1 hx) hg_bd hT (fun t _ ↦ mem_closedBall_zero_iff.2
      (norm_kernelEmbedding_le hB (PAlg t ω) hψ_sm hψ_bd (πAlg t ω) sBar)) (htraj ω hω.1)
    (mem_closedBall_zero_iff.2 (norm_mixedKernelEmbedding_le hB PStar hψ_sm hψ_bd mStarPol sBar))
    ((mem_visitationSet_iff _ _ _ _).2 ⟨_, rfl⟩) hsad (hγStar_le.trans hΓ)
    (optimism_value_diff_mixed_le_zero T PStar hψ_sm hψ_bd sBar
      (fun t ↦ lowRankConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω)
      (fun t ↦ PAlg t ω) (fun t ↦ πAlg t ω) (fun t ↦ (q ω t).fst + (q ω t).snd.fst)
      mStarPol hω.1 (fun t ht π P hP ↦ hopt t ht ω (hω.1 t ht) π P hP)) hω.2

/-- Product-class (`|M| ≤ |Θ| * |Υ|`) corollary of `lowRank_main_regret_and_violation_prob`. -/
theorem lowRank_main_regret_and_violation_prob_prod (Θ : Finset (S × A → EuclideanSpace ℝ (Fin d)))
    (Υ : Finset (S → EuclideanSpace ℝ (Fin d))) (hM : ∀ m ∈ M, m.ϕ ∈ Θ ∧ m.μ ∈ Υ)
    {f g : EuclideanSpace ℝ (Fin H × Fin dψ) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : LipschitzWith 1 f)
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_lip : LipschitzWith 1 g)
    {psi' psiStar : EuclideanSpace ℝ (Fin H × Fin dψ)}
    (hpsi' : psi' ∈ visitationSet (lowRankEpisodicKernel mStar) ψ sBar) (hgpsi' : g psi' < 0)
    (hpsiStar : psiStar ∈ visitationSet (lowRankEpisodicKernel mStar) ψ sBar)
    (hgpsiStar : g psiStar ≤ 0)
    (hmin : IsMinOn f {x ∈ visitationSet (lowRankEpisodicKernel mStar) ψ sBar | g x ≤ 0} psiStar)
    {Γ G_g : ℝ} (hΓ_pos : 0 < Γ) (hΓ : slaterMultiplierBound f g psi' psiStar ≤ Γ)
    (hg_bd : ∀ x ∈ Metric.closedBall 0 (B * Real.sqrt H), |g x| ≤ G_g)
    (htraj : ∀ ω, (∀ t < T, lowRankEpisodicKernel mStar ∈
        lowRankConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω) →
      IsOPDODualTraj (Metric.closedBall 0 (B * Real.sqrt H)) f g Γ T
        (fun _ ↦ opdoDualRadius Γ / (opdoDualGradBound (B * Real.sqrt H) G_g * Real.sqrt T))
        (fun t ↦ kernelEmbedding (PAlg t ω) ψ (πAlg t ω) sBar) (q ω) (u ω)) :
    let PStar := lowRankEpisodicKernel mStar
    let Δ_est := lowRankEstErrorBound H T (Fintype.card A) d (Θ.card * Υ.card) B δ
    let R_opdo := opdoDualRadius Γ * opdoDualGradBound (B * Real.sqrt H) G_g * Real.sqrt T
    1 - δ ≤ μ.real {ω |
      let psiHat := mixedKernelEmbedding PStar ψ (uniformMixPolicy hT fun t ↦ πAlg t.1 ω) sBar
      c2mdpRegret T f psiHat psiStar ≤ Δ_est + R_opdo ∧
        c2mdpViolation T g psiHat ≤ ((1 + 2 * Γ) * Δ_est + R_opdo) / Γ} := by
  intro PStar Δ_est R_opdo
  have hmono := lowRankEstErrorBound_mono_Mcard (H := H) (T := T) (A_card := Fintype.card A)
    (d := d) hB hT hH hδ (Finset.card_pos.2 ⟨mStar ⟨0, hH⟩, hmStar _⟩)
    (card_lowRankStageParam_le_mul M Θ Υ hM)
  exact (lowRank_main_regret_and_violation_prob hT hH hmStar sBar hd_meas hZ hY hcond hmle hδ
    hPAlg_mem hψ_sm hB hψ_bd hopt hf_conv hf_lip hg_conv hg_lip hpsi' hgpsi' hpsiStar hgpsiStar
    hmin hΓ_pos hΓ hg_bd htraj).trans (measureReal_mono
      (fun ω ⟨hr, hv⟩ ↦ ⟨hr.trans (by gcongr), hv.trans (by gcongr)⟩) (measure_ne_top μ _))

/-- Unconstrained (`Γ = 0`, `g = 0`) specialization via `opdo_regret_proxy_le`. -/
theorem lowRank_unconstrained_regret_prob {f : EuclideanSpace ℝ (Fin H × Fin dψ) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : LipschitzWith 1 f)
    {psiStar : EuclideanSpace ℝ (Fin H × Fin dψ)}
    (hpsiStar : psiStar ∈ visitationSet (lowRankEpisodicKernel mStar) ψ sBar)
    (htraj : ∀ ω, (∀ t < T, lowRankEpisodicKernel mStar ∈
        lowRankConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω) →
      IsOPDODualTraj (Metric.closedBall 0 (B * Real.sqrt H)) f (fun _ ↦ 0) 0 T
        (fun _ ↦ opdoDualRadius 0 / (opdoDualGradBound (B * Real.sqrt H) 0 * Real.sqrt T))
        (fun t ↦ kernelEmbedding (PAlg t ω) ψ (πAlg t ω) sBar) (q ω) (u ω)) :
    let PStar := lowRankEpisodicKernel mStar
    1 - δ ≤ μ.real {ω |
      c2mdpRegret T f (mixedKernelEmbedding PStar ψ (uniformMixPolicy hT fun t ↦ πAlg t.1 ω) sBar)
        psiStar ≤ lowRankEstErrorBound H T (Fintype.card A) d M.card B δ +
          opdoDualRadius 0 * opdoDualGradBound (B * Real.sqrt H) 0 * Real.sqrt T} := by
  intro PStar
  obtain ⟨mStarPol, rfl⟩ := (mem_visitationSet_iff PStar ψ sBar psiStar).1 hpsiStar
  refine (lowRank_estimation_error_prob hT hH hmStar sBar hd_meas hZ hY hcond hmle hδ hPAlg_mem
    hψ_sm hB hψ_bd).trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
  let psiPolicy := mixedKernelEmbedding PStar ψ (uniformMixPolicy hT fun t ↦ πAlg t.1 ω) sBar
  let psiHat := (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, kernelEmbedding (PAlg t ω) ψ (πAlg t ω) sBar
  have hreg := opdo_regret_proxy_le (convex_closedBall 0 (B * Real.sqrt H)) hf_conv hf_lip
    (convexOn_const 0 convex_univ) (LipschitzWith.const' 0) le_rfl
    (fun _ hx ↦ mem_closedBall_zero_iff.1 hx) (fun _ _ ↦ by simp) hT (fun t _ ↦
      mem_closedBall_zero_iff.2 (norm_kernelEmbedding_le hB (PAlg t ω) hψ_sm hψ_bd (πAlg t ω) sBar))
    (htraj ω hω.1)
    (mem_closedBall_zero_iff.2 (norm_mixedKernelEmbedding_le hB PStar hψ_sm hψ_bd mStarPol sBar))
    le_rfl (optimism_value_diff_mixed_le_zero T PStar hψ_sm hψ_bd sBar
      (fun t ↦ lowRankConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω)
      (fun t ↦ PAlg t ω) (fun t ↦ πAlg t ω) (fun t ↦ (q ω t).fst + (q ω t).snd.fst)
      mStarPol hω.1 (fun t ht π P hP ↦ hopt t ht ω (hω.1 t ht) π P hP))
  have hf_diff : f psiPolicy - f psiHat ≤ ‖psiPolicy - psiHat‖ := (le_abs_self _).trans
    (by simpa [Real.dist_eq, dist_eq_norm] using hf_lip.dist_le_mul psiPolicy psiHat)
  simp_rw [c2mdpRegret_def]; change (T : ℝ) * (f psiPolicy - f _) ≤ _
  linarith [show (T : ℝ) * (f psiPolicy - f _) = (T : ℝ) * (f psiPolicy - f psiHat) +
    (T : ℝ) * (f psiHat - f _) by ring, mul_le_mul_of_nonneg_left hf_diff (Nat.cast_nonneg T),
    show (T : ℝ) * ‖psiPolicy - psiHat‖ ≤ _ from hω.2]

/-- **Section 4.5 Corollary 2 (Multi-objective MDP, `main.tex:969-982`)**. -/
theorem lowRank_multiObjective_regret_and_violation_prob {I : ℕ}
    {h₁ h₂ : EuclideanSpace ℝ (Fin I) → ℝ} (hh₁_conv : ConvexOn ℝ Set.univ h₁)
    (hh₁_lip : LipschitzWith 1 h₁) (hh₂_conv : ConvexOn ℝ Set.univ h₂)
    (hh₂_lip : LipschitzWith 1 h₂) (θ : Fin I → Fin H → EuclideanSpace ℝ (Fin dψ))
    {Rθ : ℝ} (hRθ : 0 ≤ Rθ) (hθ : ∀ i h, ‖θ i h‖ ≤ Rθ)
    {psi' psiStar : EuclideanSpace ℝ (Fin H × Fin dψ)}
    (hpsi' : psi' ∈ visitationSet (lowRankEpisodicKernel mStar) ψ sBar)
    (hh₂' : h₂ (multiObjectiveValueMap θ psi') < 0)
    (hpsiStar : psiStar ∈ visitationSet (lowRankEpisodicKernel mStar) ψ sBar)
    (hh₂Star : h₂ (multiObjectiveValueMap θ psiStar) ≤ 0)
    (hmin : IsMinOn (fun x ↦ h₁ (multiObjectiveValueMap θ x))
      {x ∈ visitationSet (lowRankEpisodicKernel mStar) ψ sBar |
        h₂ (multiObjectiveValueMap θ x) ≤ 0} psiStar)
    {Γ G_g₀ : ℝ} (hΓ_pos : 0 < Γ)
    (hΓ : slaterMultiplierBound (fun x ↦ h₁ (multiObjectiveValueMap θ x))
      (fun x ↦ h₂ (multiObjectiveValueMap θ x)) psi' psiStar ≤ Γ)
    (hg_bd : ∀ x ∈ Metric.closedBall 0 (B * Real.sqrt H), |h₂ (multiObjectiveValueMap θ x)| ≤ G_g₀)
    (htraj : ∀ ω, (∀ t < T, lowRankEpisodicKernel mStar ∈
        lowRankConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω) →
      let L_scale := max (Rθ * Real.sqrt ((H * I : ℕ) : ℝ)) 1
      IsOPDODualTraj (Metric.closedBall 0 (B * Real.sqrt H))
        (fun x ↦ L_scale⁻¹ * h₁ (multiObjectiveValueMap θ x))
        (fun x ↦ L_scale⁻¹ * h₂ (multiObjectiveValueMap θ x)) Γ T (fun _ ↦ opdoDualRadius Γ /
          (opdoDualGradBound (B * Real.sqrt H) (L_scale⁻¹ * G_g₀) * Real.sqrt T))
        (fun t ↦ kernelEmbedding (PAlg t ω) ψ (πAlg t ω) sBar) (q ω) (u ω)) :
    let PStar := lowRankEpisodicKernel mStar
    let L_scale := max (Rθ * Real.sqrt ((H * I : ℕ) : ℝ)) 1
    let Δ_est := lowRankEstErrorBound H T (Fintype.card A) d M.card B δ
    let R_opdo := opdoDualRadius Γ *
      opdoDualGradBound (B * Real.sqrt H) (L_scale⁻¹ * G_g₀) * Real.sqrt T
    1 - δ ≤ μ.real {ω |
      let psiHat := mixedKernelEmbedding PStar ψ (uniformMixPolicy hT fun t ↦ πAlg t.1 ω) sBar
      c2mdpRegret T (fun x ↦ h₁ (multiObjectiveValueMap θ x)) psiHat psiStar ≤
          L_scale * (Δ_est + R_opdo) ∧
        c2mdpViolation T (fun x ↦ h₂ (multiObjectiveValueMap θ x)) psiHat ≤
          L_scale * (((1 + 2 * Γ) * Δ_est + R_opdo) / Γ)} := by
  intro PStar L_scale Δ_est R_opdo
  have hL_pos : 0 < L_scale := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let f : EuclideanSpace ℝ (Fin H × Fin dψ) → ℝ :=
    fun x ↦ L_scale⁻¹ * h₁ (multiObjectiveValueMap θ x)
  let g : EuclideanSpace ℝ (Fin H × Fin dψ) → ℝ :=
    fun x ↦ L_scale⁻¹ * h₂ (multiObjectiveValueMap θ x)
  have hconv_comp : ∀ {φ : EuclideanSpace ℝ (Fin I) → ℝ}, ConvexOn ℝ Set.univ φ →
      ConvexOn ℝ Set.univ (fun x ↦ L_scale⁻¹ * φ (multiObjectiveValueMap θ x)) := fun hφ ↦
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have h2 := hφ.2 (Set.mem_univ (multiObjectiveValueMap θ x))
        (Set.mem_univ (multiObjectiveValueMap θ y)) ha hb hab
      simp only [smul_eq_mul, map_add, map_smul] at h2 ⊢; nlinarith [inv_nonneg.2 hL_pos.le]⟩
  have hlip_comp : ∀ {φ : EuclideanSpace ℝ (Fin I) → ℝ}, LipschitzWith 1 φ →
      LipschitzWith 1 (fun x ↦ L_scale⁻¹ * φ (multiObjectiveValueMap θ x)) := fun hφ ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, ← mul_sub, abs_mul,
        abs_of_nonneg (inv_nonneg.2 hL_pos.le)]
      have hd := hφ.dist_le_mul (multiObjectiveValueMap θ x) (multiObjectiveValueMap θ y)
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub] at hd
      exact (inv_mul_le_iff₀ hL_pos).2 (hd.trans ((norm_multiObjectiveValueMap_le θ hRθ hθ
        (x - y)).trans (mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg _))))
  have hmin' : IsMinOn f {x ∈ visitationSet PStar ψ sBar | g x ≤ 0} psiStar := fun x hx ↦
    mul_le_mul_of_nonneg_left (hmin ⟨hx.1, (mul_le_mul_iff_of_pos_left (inv_pos.2 hL_pos)).1
      (by simpa [g] using hx.2)⟩) (inv_nonneg.2 hL_pos.le)
  have hΓ' : slaterMultiplierBound f g psi' psiStar ≤ Γ := le_trans (le_of_eq (by
    rw [slaterMultiplierBound_def, slaterMultiplierBound_def]; dsimp only [f, g]
    field_simp [(inv_pos.2 hL_pos).ne'])) hΓ
  refine (lowRank_main_regret_and_violation_prob hT hH hmStar sBar hd_meas hZ hY hcond hmle hδ
    hPAlg_mem hψ_sm hB hψ_bd hopt (hconv_comp hh₁_conv) (hlip_comp hh₁_lip)
    (hconv_comp hh₂_conv) (hlip_comp hh₂_lip) hpsi' (mul_neg_of_pos_of_neg (inv_pos.2 hL_pos) hh₂')
    hpsiStar (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hL_pos.le) hh₂Star) hmin' hΓ_pos hΓ'
    (fun x hx ↦ by rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hL_pos.le)]; exact
      mul_le_mul_of_nonneg_left (hg_bd x hx) (inv_nonneg.2 hL_pos.le)) htraj).trans
    (measureReal_mono (fun ω ⟨hr, hv⟩ ↦ ?_) (measure_ne_top μ _))
  let psiHat := mixedKernelEmbedding PStar ψ (uniformMixPolicy hT fun t ↦ πAlg t.1 ω) sBar
  simp_rw [c2mdpRegret_def, c2mdpViolation_def] at hr hv ⊢
  have hr' : (T : ℝ) * (h₁ (multiObjectiveValueMap θ psiHat) -
      h₁ (multiObjectiveValueMap θ psiStar)) = L_scale * ((T : ℝ) *
      (L_scale⁻¹ * h₁ (multiObjectiveValueMap θ psiHat) -
        L_scale⁻¹ * h₁ (multiObjectiveValueMap θ psiStar))) := by field_simp [hL_pos.ne']
  have hv' : (T : ℝ) * h₂ (multiObjectiveValueMap θ psiHat) =
      L_scale * ((T : ℝ) * (L_scale⁻¹ * h₂ (multiObjectiveValueMap θ psiHat))) := by
    field_simp [hL_pos.ne']
  exact ⟨hr' ▸ mul_le_mul_of_nonneg_left hr hL_pos.le,
    hv' ▸ mul_le_mul_of_nonneg_left hv hL_pos.le⟩

/-- **Section 4.5 Corollary 2 (Feasibility Learning, `main.tex:974`)**. -/
theorem lowRank_feasibility_regret_prob {W : Set (EuclideanSpace ℝ (Fin H × Fin dψ))}
    (hW_ne : W.Nonempty) (hW_conv : Convex ℝ W)
    {psiStar : EuclideanSpace ℝ (Fin H × Fin dψ)}
    (hpsiStar : psiStar ∈ visitationSet (lowRankEpisodicKernel mStar) ψ sBar)
    (htraj : ∀ ω, (∀ t < T, lowRankEpisodicKernel mStar ∈
        lowRankConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω) →
      IsOPDODualTraj (Metric.closedBall 0 (B * Real.sqrt H)) (feasibilityObj W) (fun _ ↦ 0) 0 T
        (fun _ ↦ opdoDualRadius 0 / (opdoDualGradBound (B * Real.sqrt H) 0 * Real.sqrt T))
        (fun t ↦ kernelEmbedding (PAlg t ω) ψ (πAlg t ω) sBar) (q ω) (u ω)) :
    let PStar := lowRankEpisodicKernel mStar
    1 - δ ≤ μ.real {ω | c2mdpRegret T (feasibilityObj W)
        (mixedKernelEmbedding PStar ψ (uniformMixPolicy hT fun t ↦ πAlg t.1 ω) sBar) psiStar ≤
      lowRankEstErrorBound H T (Fintype.card A) d M.card B δ +
        opdoDualRadius 0 * opdoDualGradBound (B * Real.sqrt H) 0 * Real.sqrt T} :=
  lowRank_unconstrained_regret_prob hT hH hmStar sBar hd_meas hZ hY hcond hmle hδ hPAlg_mem
    hψ_sm hB hψ_bd hopt (convexOn_feasibilityObj hW_ne hW_conv) (lipschitzWith_feasibilityObj W)
    hpsiStar htraj

end MainAndApps

end LowRankShared

end Papers.arxiv_2402_10810
