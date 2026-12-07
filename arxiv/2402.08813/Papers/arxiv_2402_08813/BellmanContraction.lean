module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berk Bozkurt, Aditya Mahajan, Ashutosh
   Nayyar, Yi Ouyang, "Model approximation in MDPs with unbounded per-step cost",
   arXiv:2402.08813v1, https://arxiv.org/abs/2402.08813v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08813.Defs

import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Bellman Contraction, Fixed-Point Value Identification, and Mismatch Functionals

Weighted-norm contraction and fixed-point theory for the policy Bellman operator `B^π` under
`(κ, w)`-policy stability, identification of the unique fixed point in `B_w(S)` with the
infinite-horizon discounted value function `valueFn`, greedy policy optimality, model-approximation
assumptions, and Bellman mismatch functionals.

## Main declarations

* `Papers.arxiv_2402_08813.bellmanOpSub`, `Papers.arxiv_2402_08813.bellmanOpSub_mem_valueSet`,
  `Papers.arxiv_2402_08813.bellmanOpSub_mono`,
  `Papers.arxiv_2402_08813.norm_bellmanOpSub_sub_le`,
  `Papers.arxiv_2402_08813.dist_bellmanOpSub_le`,
  `Papers.arxiv_2402_08813.norm_bellmanOpReal_sub_le`: action of `B^π` on `B_w(S)` and `V_w`,
  monotonicity, and `(γ * κ)`-contraction in the `w`-weighted supremum norm.
* `Papers.arxiv_2402_08813.policyValueSub`, `Papers.arxiv_2402_08813.policyValueFun`,
  `Papers.arxiv_2402_08813.policyValueFun_unique`,
  `Papers.arxiv_2402_08813.valueFn_eq_coe_policyValueFun`: unique fixed point of `B^π` in `B_w(S)`
  via closed-subset Banach contraction and identification with `valueFn M π`.
* `Papers.arxiv_2402_08813.policyValueFun_eq_optValueFun_of_greedy`,
  `Papers.arxiv_2402_08813.isOptimalPolicy_of_greedy`,
  `Papers.arxiv_2402_08813.bellmanOptOpEReal_le_bellmanOpEReal`: optimality of stable greedy
  policies and upper bounding `B^\star v` by `B^π v`.
* `Papers.arxiv_2402_08813.AssmDPSolvable`, `Papers.arxiv_2402_08813.AssmStability`,
  `Papers.arxiv_2402_08813.AssmN1`, `Papers.arxiv_2402_08813.AssmN2`: standing DP-solvability
  and policy-stability assumptions for model approximation.
* `Papers.arxiv_2402_08813.bellmanMismatchPair`,
  `Papers.arxiv_2402_08813.bellmanMismatchPolicy`,
  `Papers.arxiv_2402_08813.bellmanMismatchOpt`,
  `Papers.arxiv_2402_08813.bellmanOptMismatchEReal`: Bellman mismatch functionals and greedy
  bridge lemmas to `V^\star` and `\hat V^\star`.

All declarations use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08813v1`):
* `Lemma 1` (`main.tex:306-324`, `1281-1317`): `bellmanOpSub_mem_valueSet`,
  `norm_bellmanOpSub_sub_le`, `policyValueFun_unique`, `valueFn_eq_coe_policyValueFun`.
* `Assumption 1` (`main.tex:332-334`): `AssmDPSolvable`.
* `Assumption 2` and greedy optimality (`main.tex:369-376`): `AssmStability`,
  `policyValueFun_eq_optValueFun_of_greedy`, `isOptimalPolicy_of_greedy`.
* `Assumptions 3 and 4` (`main.tex:381-386`): `AssmN1`, `AssmN2`.
* `Definition 7` (`main.tex:390-412`): `bellmanMismatchPair`,
  `bellmanMismatchPolicy`, `bellmanMismatchOpt`, `bellmanOptMismatchEReal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2402_08813

/-! ### 1. Weighted-Norm Bellman Operator and Contraction -/

section BellmanOperator

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Any element `v : measurableWeightedSubmodule S w` is integrable under every measure `μ` for
which the weight `w` is integrable. -/
theorem integrable_of_mem_measurableWeightedSubmodule {w : S → ℝ} {μ : Measure S}
    (hμ : Integrable w μ) (v : measurableWeightedSubmodule S w) :
    Integrable (v : WeightedSupFun S w) μ := by
  obtain ⟨C, _, hC⟩ := (v : WeightedSupFun S w).bdd
  exact (hμ.const_mul C).mono' (mem_measurableWeightedSubmodule_iff.mp v.2).aestronglyMeasurable
    (ae_of_all _ hC)

/-- Any measurable `v : WeightedSupFun S w` is integrable under every measure `μ` for which `w`
is integrable. -/
theorem integrable_of_measurable_weightedSupFun {w : S → ℝ} {μ : Measure S}
    (hμ : Integrable w μ) {v : WeightedSupFun S w} (hv : Measurable v) :
    Integrable v μ :=
  integrable_of_mem_measurableWeightedSubmodule hμ ⟨v, mem_measurableWeightedSubmodule_iff.mpr hv⟩

/-- If `v : S → ℝ` is measurable and `π` is a Markov policy, then `bellmanOpReal M π v` is
measurable. -/
theorem measurable_bellmanOpReal (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {v : S → ℝ} (hv : Measurable v) :
    Measurable (bellmanOpReal M π v) := by
  have : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
  have hint : Measurable fun s ↦ ∫ s', v s' ∂(policyNextKernel M π s) :=
    ((hv.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right').measurable
  have heq : bellmanOpReal M π v =
      fun s ↦ policyCost M π s + M.γ * ∫ s', v s' ∂(policyNextKernel M π s) :=
    funext fun s ↦ bellmanOpReal_def M π v s
  rw [heq]
  exact (measurable_policyCost M π).add (measurable_const.mul hint)

private theorem cMin_le_policyCost (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {s : S} (hc : Integrable (fun a ↦ M.cost (s, a)) (π s)) :
    M.cMin ≤ policyCost M π s := by
  rw [policyCost_def]
  calc M.cMin = ∫ _, M.cMin ∂(π s) := by simp [integral_const, probReal_univ]
    _ ≤ ∫ a, M.cost (s, a) ∂(π s) :=
        integral_mono (integrable_const _) hc fun a ↦ M.cMin_le (s, a)

private theorem bellmanOpReal_bdd_weighted (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ : ℝ} {π : Kernel S A} (hπ : IsPolicyStable M κ w π)
    {v : WeightedSupFun S w} (hv : Measurable v) :
    ∃ C ≥ 0, ∀ s, |bellmanOpReal M π v s| ≤ C * w s := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  obtain ⟨C, hC, hcost⟩ := hπ.cost_bdd
  refine ⟨C + M.γ * ‖v‖ * κ,
    add_nonneg hC (mul_nonneg (mul_nonneg M.γ_nonneg (norm_nonneg v)) hπ.κ_pos.le), fun s ↦ ?_⟩
  have hint := integrable_of_measurable_weightedSupFun (hπ.integrable_weight s) hv
  have h1 : |∫ s', v s' ∂(policyNextKernel M π s)| ≤ ‖v‖ * (κ * w s) := by
    calc |∫ s', v s' ∂(policyNextKernel M π s)|
        ≤ ∫ s', |v s'| ∂(policyNextKernel M π s) := abs_integral_le_integral_abs
      _ ≤ ∫ s', ‖v‖ * w s' ∂(policyNextKernel M π s) :=
          integral_mono hint.abs ((hπ.integrable_weight s).const_mul ‖v‖)
            (WeightedSupFun.abs_apply_le_norm_mul v)
      _ = ‖v‖ * ∫ s', w s' ∂(policyNextKernel M π s) := integral_const_mul _ _
      _ ≤ ‖v‖ * (κ * w s) := mul_le_mul_of_nonneg_left (hπ.drift s) (norm_nonneg v)
  rw [bellmanOpReal_def]
  calc |policyCost M π s + M.γ * ∫ s', v s' ∂(policyNextKernel M π s)|
      ≤ |policyCost M π s| + |M.γ * ∫ s', v s' ∂(policyNextKernel M π s)| := abs_add_le _ _
    _ = |policyCost M π s| + M.γ * |∫ s', v s' ∂(policyNextKernel M π s)| := by
        rw [abs_mul, abs_of_nonneg M.γ_nonneg]
    _ ≤ C * w s + M.γ * (‖v‖ * (κ * w s)) :=
        add_le_add (hcost s) (mul_le_mul_of_nonneg_left h1 M.γ_nonneg)
    _ = (C + M.γ * ‖v‖ * κ) * w s := by ring

/-- The policy Bellman operator `B^π` restricted to the measurable weighted Banach space
`B_w(S)` (`lem:bounded` part 1). -/
def bellmanOpSub (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ} {π : Kernel S A}
    [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π) (v : measurableWeightedSubmodule S w) :
    measurableWeightedSubmodule S w :=
  let hv : Measurable (v : WeightedSupFun S w) := mem_measurableWeightedSubmodule_iff.mp v.2
  ⟨WeightedSupFun.ofFun (bellmanOpReal M π (v : WeightedSupFun S w))
      (bellmanOpReal_bdd_weighted M hw hπ hv).choose_spec.1
      (bellmanOpReal_bdd_weighted M hw hπ hv).choose_spec.2,
    mem_measurableWeightedSubmodule_iff.mpr (measurable_bellmanOpReal M π hv)⟩

/-- Definitional expansion of `bellmanOpSub` as a `WeightedSupFun`. -/
theorem bellmanOpSub_def (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π)
    (v : measurableWeightedSubmodule S w) :
    ((bellmanOpSub M hw hπ v : WeightedSupFun S w) : S → ℝ) =
      bellmanOpReal M π (v : WeightedSupFun S w) :=
  by rfl

/-- Pointwise evaluation of `bellmanOpSub`. -/
@[simp]
theorem bellmanOpSub_apply (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π)
    (v : measurableWeightedSubmodule S w) (s : S) :
    (bellmanOpSub M hw hπ v : WeightedSupFun S w) s =
      bellmanOpReal M π (v : WeightedSupFun S w) s :=
  by rfl

/-- Lower bound preservation: if `M.cMinDiv ≤ v` pointwise and `v` is integrable under
`P_π(·|s)`, then `M.cMinDiv ≤ bellmanOpReal M π v s`. -/
theorem cMinDiv_le_bellmanOpReal (M : MDP S A) {w : S → ℝ} {κ : ℝ} {π : Kernel S A}
    [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π) {v : S → ℝ}
    (hv_int : ∀ s, Integrable v (policyNextKernel M π s)) (hv_lb : ∀ s, M.cMinDiv ≤ v s)
    (s : S) :
    M.cMinDiv ≤ bellmanOpReal M π v s := by
  have : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
  have hc : M.cMin ≤ policyCost M π s := cMin_le_policyCost M π (hπ.integrable_cost s)
  have hv : M.cMinDiv ≤ ∫ s', v s' ∂(policyNextKernel M π s) := by
    calc M.cMinDiv = ∫ _, M.cMinDiv ∂(policyNextKernel M π s) := by
          simp [integral_const, probReal_univ]
      _ ≤ ∫ s', v s' ∂(policyNextKernel M π s) :=
          integral_mono (integrable_const _) (hv_int s) hv_lb
  have h1γ : 1 - M.γ ≠ 0 := M.one_sub_γ_pos.ne'
  have hid : M.cMin + M.γ * M.cMinDiv = M.cMinDiv := by
    rw [MDP.cMinDiv_def]
    field_simp [h1γ]
    ring
  rw [bellmanOpReal_def]
  linarith [mul_le_mul_of_nonneg_left hv M.γ_nonneg]

/-- `bellmanOpReal M π` maps `valueSet M w` into `valueSet M w` (`lem:bounded` part 1). -/
theorem bellmanOpReal_mem_valueSet (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π)
    {v : WeightedSupFun S w} (hv : v ∈ valueSet M w) :
    ∃ v' ∈ valueSet M w, ∀ s, v' s = bellmanOpReal M π v s := by
  obtain ⟨hv_m, hv_lb⟩ := mem_valueSet_iff.mp hv
  let sub : measurableWeightedSubmodule S w := ⟨v, mem_measurableWeightedSubmodule_iff.mpr hv_m⟩
  refine ⟨(bellmanOpSub M hw hπ sub : WeightedSupFun S w), ?_, fun s ↦ (rfl)⟩
  exact mem_valueSet_iff.mpr
    ⟨mem_measurableWeightedSubmodule_iff.mp (bellmanOpSub M hw hπ sub).2,
      fun s ↦ cMinDiv_le_bellmanOpReal M hπ
        (fun s' ↦ integrable_of_measurable_weightedSupFun (hπ.integrable_weight s') hv_m)
        hv_lb s⟩

/-- `bellmanOpSub` preserves `valueSet M w` (`lem:bounded` part 1). -/
theorem bellmanOpSub_mem_valueSet (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π)
    {v : measurableWeightedSubmodule S w} (hv : (v : WeightedSupFun S w) ∈ valueSet M w) :
    (bellmanOpSub M hw hπ v : WeightedSupFun S w) ∈ valueSet M w :=
  mem_valueSet_iff.mpr
    ⟨mem_measurableWeightedSubmodule_iff.mp (bellmanOpSub M hw hπ v).2,
      fun s ↦ cMinDiv_le_bellmanOpReal M hπ
        (fun s' ↦ integrable_of_mem_measurableWeightedSubmodule (hπ.integrable_weight s') v)
        (mem_valueSet_iff.mp hv).2 s⟩

/-- Pointwise monotonicity of `bellmanOpSub` on `measurableWeightedSubmodule S w`. -/
theorem bellmanOpSub_mono (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π)
    {v₁ v₂ : measurableWeightedSubmodule S w} (hle : v₁ ≤ v₂) :
    bellmanOpSub M hw hπ v₁ ≤ bellmanOpSub M hw hπ v₂ := by
  intro s
  change bellmanOpReal M π (v₁ : WeightedSupFun S w) s ≤
    bellmanOpReal M π (v₂ : WeightedSupFun S w) s
  rw [bellmanOpReal_def, bellmanOpReal_def]
  have hint₁ := integrable_of_mem_measurableWeightedSubmodule (hπ.integrable_weight s) v₁
  have hint₂ := integrable_of_mem_measurableWeightedSubmodule (hπ.integrable_weight s) v₂
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (integral_mono hint₁ hint₂ fun s' ↦ hle s') M.γ_nonneg)

/-- Pointwise Lipschitz bound for `bellmanOpReal M π` (`lem:bounded` part 2). -/
theorem abs_bellmanOpReal_sub_le (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    {π : Kernel S A} (hπ : IsPolicyStable M κ w π)
    {v₁ v₂ : WeightedSupFun S w} (hv₁ : Measurable v₁) (hv₂ : Measurable v₂) (s : S) :
    |bellmanOpReal M π v₁ s - bellmanOpReal M π v₂ s| ≤ (M.γ * κ) * ‖v₁ - v₂‖ * w s := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  have hint₁ := integrable_of_measurable_weightedSupFun (hπ.integrable_weight s) hv₁
  have hint₂ := integrable_of_measurable_weightedSupFun (hπ.integrable_weight s) hv₂
  rw [bellmanOpReal_def, bellmanOpReal_def]
  have hsub : (policyCost M π s + M.γ * ∫ s', v₁ s' ∂(policyNextKernel M π s)) -
      (policyCost M π s + M.γ * ∫ s', v₂ s' ∂(policyNextKernel M π s)) =
      M.γ * ∫ s', (v₁ s' - v₂ s') ∂(policyNextKernel M π s) := by
    rw [integral_sub hint₁ hint₂]; ring
  rw [hsub, abs_mul, abs_of_nonneg M.γ_nonneg]
  have hbd : |∫ s', (v₁ s' - v₂ s') ∂(policyNextKernel M π s)| ≤ ‖v₁ - v₂‖ * (κ * w s) := by
    calc |∫ s', (v₁ s' - v₂ s') ∂(policyNextKernel M π s)|
        ≤ ∫ s', |v₁ s' - v₂ s'| ∂(policyNextKernel M π s) := abs_integral_le_integral_abs
      _ ≤ ∫ s', ‖v₁ - v₂‖ * w s' ∂(policyNextKernel M π s) := by
          refine integral_mono (hint₁.sub hint₂).abs ((hπ.integrable_weight s).const_mul _)
            fun s' ↦ ?_
          simpa [WeightedSupFun.coe_sub] using WeightedSupFun.abs_apply_le_norm_mul (v₁ - v₂) s'
      _ = ‖v₁ - v₂‖ * ∫ s', w s' ∂(policyNextKernel M π s) := integral_const_mul _ _
      _ ≤ ‖v₁ - v₂‖ * (κ * w s) := mul_le_mul_of_nonneg_left (hπ.drift s) (norm_nonneg _)
  calc M.γ * |∫ s', (v₁ s' - v₂ s') ∂(policyNextKernel M π s)|
      ≤ M.γ * (‖v₁ - v₂‖ * (κ * w s)) := mul_le_mul_of_nonneg_left hbd M.γ_nonneg
    _ = (M.γ * κ) * ‖v₁ - v₂‖ * w s := by ring

/-- Weighted-norm contraction for any `u₁ u₂ : WeightedSupFun S w` agreeing pointwise with
`bellmanOpReal M π v₁` and `bellmanOpReal M π v₂`. -/
theorem norm_sub_le_of_eq_bellmanOpReal (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    {π : Kernel S A} (hπ : IsPolicyStable M κ w π)
    {v₁ v₂ u₁ u₂ : WeightedSupFun S w} (hv₁ : Measurable v₁) (hv₂ : Measurable v₂)
    (hu₁ : ∀ s, u₁ s = bellmanOpReal M π v₁ s) (hu₂ : ∀ s, u₂ s = bellmanOpReal M π v₂ s) :
    ‖u₁ - u₂‖ ≤ (M.γ * κ) * ‖v₁ - v₂‖ := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  refine (WeightedSupFun.norm_le_iff
    (mul_nonneg (mul_nonneg M.γ_nonneg hπ.κ_pos.le) (norm_nonneg _))).mpr fun s ↦ ?_
  rw [WeightedSupFun.coe_sub, hu₁ s, hu₂ s]
  exact abs_bellmanOpReal_sub_le M hw hπ hv₁ hv₂ s

/-- Weighted-norm contraction of `bellmanOpReal` directly on measurable `WeightedSupFun S w`
elements (`lem:bounded` part 2). -/
theorem norm_bellmanOpReal_sub_le (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π)
    {v₁ v₂ : WeightedSupFun S w} (hv₁ : Measurable v₁) (hv₂ : Measurable v₂) :
    ‖(bellmanOpSub M hw hπ ⟨v₁, mem_measurableWeightedSubmodule_iff.mpr hv₁⟩ :
        WeightedSupFun S w) -
      (bellmanOpSub M hw hπ ⟨v₂, mem_measurableWeightedSubmodule_iff.mpr hv₂⟩ :
        WeightedSupFun S w)‖ ≤
      (M.γ * κ) * ‖v₁ - v₂‖ :=
  norm_sub_le_of_eq_bellmanOpReal M hw hπ hv₁ hv₂ (fun _ ↦ (rfl)) (fun _ ↦ (rfl))

/-- Weighted-norm contraction of `bellmanOpSub` on `measurableWeightedSubmodule S w`
(`lem:bounded` part 2). -/
theorem norm_bellmanOpSub_sub_le (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    [IsPosWeight w] {κ : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) (v₁ v₂ : measurableWeightedSubmodule S w) :
    ‖bellmanOpSub M hw hπ v₁ - bellmanOpSub M hw hπ v₂‖ ≤ (M.γ * κ) * ‖v₁ - v₂‖ :=
  norm_bellmanOpReal_sub_le M hw hπ
    (mem_measurableWeightedSubmodule_iff.mp v₁.2) (mem_measurableWeightedSubmodule_iff.mp v₂.2)

/-- Metric contraction of `bellmanOpSub` on `measurableWeightedSubmodule S w` (`lem:bounded`
part 2). -/
theorem dist_bellmanOpSub_le (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    [IsPosWeight w] {κ : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) (v₁ v₂ : measurableWeightedSubmodule S w) :
    dist (bellmanOpSub M hw hπ v₁) (bellmanOpSub M hw hπ v₂) ≤ (M.γ * κ) * dist v₁ v₂ := by
  simpa only [dist_eq_norm] using norm_bellmanOpSub_sub_le M hw hπ v₁ v₂

end BellmanOperator

/-! ### 2. Unique Fixed Point and Path-Law Identification -/

section FixedPointAndPathLaw

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- The unique fixed point of `bellmanOpSub M hw hπ` in the measurable weighted Banach space
`B_w(S)`, constructed via `closedContractingFixedPoint` on `Set.univ`. -/
def policyValueSub (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ} {π : Kernel S A}
    [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π) :
    measurableWeightedSubmodule S w :=
  have : IsPosWeight w := isPosWeight_of_one_le hw
  have : CompleteSpace (measurableWeightedSubmodule S w) :=
    completeSpace_measurableWeightedSubmodule w
  closedContractingFixedPoint (Set.univ_nonempty) isClosed_univ
    (Set.mapsTo_univ (bellmanOpSub M hw hπ) Set.univ)
    (mul_nonneg M.γ_nonneg hπ.κ_pos.le) hπ.γ_mul_κ_lt_one
    (fun z₁ _ z₂ _ ↦ dist_bellmanOpSub_le M hw hπ z₁ z₂)

/-- The fixed-point policy value function viewed in `WeightedSupFun S w`. -/
def policyValueFun (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ} {π : Kernel S A}
    [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π) :
    WeightedSupFun S w :=
  (policyValueSub M hw hπ : WeightedSupFun S w)

/-- Measurability of `policyValueFun`. -/
theorem measurable_policyValueFun (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π) :
    Measurable (policyValueFun M hw hπ) :=
  mem_measurableWeightedSubmodule_iff.mp (policyValueSub M hw hπ).2

/-- Fixed-point equation `B^π (policyValueFun) = policyValueFun` in real form. -/
theorem bellmanOpReal_policyValueFun (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π) (s : S) :
    bellmanOpReal M π (policyValueFun M hw hπ) s = policyValueFun M hw hπ s := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  have : CompleteSpace (measurableWeightedSubmodule S w) :=
    completeSpace_measurableWeightedSubmodule w
  have hfix := closedContractingFixedPoint_isFixedPt (Set.univ_nonempty) isClosed_univ
    (Set.mapsTo_univ (bellmanOpSub M hw hπ) Set.univ)
    (mul_nonneg M.γ_nonneg hπ.κ_pos.le) hπ.γ_mul_κ_lt_one
    (fun z₁ _ z₂ _ ↦ dist_bellmanOpSub_le M hw hπ z₁ z₂)
  exact congrArg (fun f : measurableWeightedSubmodule S w ↦ (f : WeightedSupFun S w) s) hfix

/-- Fixed-point equation `B^π (policyValueFun) = policyValueFun` in extended-real form. -/
theorem bellmanOpEReal_policyValueFun (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π) (s : S) :
    bellmanOpEReal M π (policyValueFun M hw hπ) s = (policyValueFun M hw hπ s : EReal) := by
  have hint : Integrable (policyValueFun M hw hπ) (policyNextKernel M π s) :=
    integrable_of_mem_measurableWeightedSubmodule (hπ.integrable_weight s)
      (policyValueSub M hw hπ)
  rw [bellmanOpEReal_eq_coe_real M π (hπ.integrable_cost s) hint,
    bellmanOpReal_policyValueFun M hw hπ s]

/-- `policyValueFun` belongs to the closed value-function cone `valueSet M w` (`lem:bounded`
part 3). -/
theorem policyValueFun_mem_valueSet (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π) :
    policyValueFun M hw hπ ∈ valueSet M w := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  have : CompleteSpace (measurableWeightedSubmodule S w) :=
    completeSpace_measurableWeightedSubmodule w
  have hm0 : Measurable (constWeightedSupFun hw M.cMinDiv) := by
    have hfun : (constWeightedSupFun hw M.cMinDiv : S → ℝ) = fun _ ↦ M.cMinDiv :=
      funext (constWeightedSupFun_apply hw M.cMinDiv)
    rw [hfun]
    exact measurable_const
  let v₀ : measurableWeightedSubmodule S w :=
    ⟨constWeightedSupFun hw M.cMinDiv, mem_measurableWeightedSubmodule_iff.mpr hm0⟩
  have hiter : ∀ n : ℕ,
      ((bellmanOpSub M hw hπ)^[n] v₀ : WeightedSupFun S w) ∈ valueSet M w := fun n ↦ by
    induction n with
    | zero => exact const_cMinDiv_mem_valueSet M hw
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact bellmanOpSub_mem_valueSet M hw hπ ih
  have htend := tendsto_iterate_closedContractingFixedPoint (Set.univ_nonempty) isClosed_univ
    (Set.mapsTo_univ (bellmanOpSub M hw hπ) Set.univ)
    (mul_nonneg M.γ_nonneg hπ.κ_pos.le) hπ.γ_mul_κ_lt_one
    (fun z₁ _ z₂ _ ↦ dist_bellmanOpSub_le M hw hπ z₁ z₂) (Set.mem_univ v₀)
  exact (isClosed_valueSet M).mem_of_tendsto
    (continuous_subtype_val.continuousAt.tendsto.comp htend) (Eventually.of_forall hiter)

/-- Uniqueness of the solution to `B^π v = v` in `measurableWeightedSubmodule S w`
(`lem:bounded` part 3). -/
theorem policyValueFun_unique (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π)
    {v : measurableWeightedSubmodule S w}
    (hv : ∀ s, bellmanOpReal M π (v : WeightedSupFun S w) s = (v : WeightedSupFun S w) s) :
    v = policyValueSub M hw hπ := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  have : CompleteSpace (measurableWeightedSubmodule S w) :=
    completeSpace_measurableWeightedSubmodule w
  refine closedContractingFixedPoint_unique (Set.univ_nonempty) isClosed_univ
    (Set.mapsTo_univ (bellmanOpSub M hw hπ) Set.univ)
    (mul_nonneg M.γ_nonneg hπ.κ_pos.le) hπ.γ_mul_κ_lt_one
    (fun z₁ _ z₂ _ ↦ dist_bellmanOpSub_le M hw hπ z₁ z₂) (Set.mem_univ v) ?_
  exact Subtype.ext (WeightedSupFun.ext fun s ↦ hv s)

/-- Uniqueness of the solution to `B^π v = v` among measurable elements of `WeightedSupFun S w`. -/
theorem eq_policyValueFun_of_bellmanOpReal (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ : ℝ} {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π)
    {v : WeightedSupFun S w} (hv_m : Measurable v)
    (hv : ∀ s, bellmanOpReal M π v s = v s) :
    v = policyValueFun M hw hπ :=
  congrArg Subtype.val
    (policyValueFun_unique M hw hπ (v := ⟨v, mem_measurableWeightedSubmodule_iff.mpr hv_m⟩) hv)

private def policyNextOp (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π) :
    measurableWeightedSubmodule S w →ₗ[ℝ] measurableWeightedSubmodule S w where
  toFun v :=
    ⟨WeightedSupFun.ofFun (fun s ↦ ∫ s', (v : WeightedSupFun S w) s' ∂(policyNextKernel M π s))
      (by
        have : IsPosWeight w := isPosWeight_of_one_le hw
        exact mul_nonneg (norm_nonneg (v : WeightedSupFun S w)) hπ.κ_pos.le)
      (fun s ↦ by
        have : IsPosWeight w := isPosWeight_of_one_le hw
        have hint := integrable_of_mem_measurableWeightedSubmodule (hπ.integrable_weight s) v
        calc |∫ s', (v : WeightedSupFun S w) s' ∂(policyNextKernel M π s)|
            ≤ ∫ s', |(v : WeightedSupFun S w) s'| ∂(policyNextKernel M π s) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ s', ‖(v : WeightedSupFun S w)‖ * w s' ∂(policyNextKernel M π s) :=
              integral_mono hint.abs ((hπ.integrable_weight s).const_mul _)
                (WeightedSupFun.abs_apply_le_norm_mul (v : WeightedSupFun S w))
          _ = ‖(v : WeightedSupFun S w)‖ * ∫ s', w s' ∂(policyNextKernel M π s) :=
              integral_const_mul _ _
          _ ≤ ‖(v : WeightedSupFun S w)‖ * (κ * w s) :=
              mul_le_mul_of_nonneg_left (hπ.drift s) (norm_nonneg _)
          _ = ‖(v : WeightedSupFun S w)‖ * κ * w s := (mul_assoc _ _ _).symm),
    by
      have : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
      have hv_m : Measurable (v : WeightedSupFun S w) := mem_measurableWeightedSubmodule_iff.mp v.2
      exact mem_measurableWeightedSubmodule_iff.mpr
        ((hv_m.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right').measurable⟩
  map_add' u v := by
    refine Subtype.ext (WeightedSupFun.ext fun s ↦ ?_)
    exact integral_add (integrable_of_mem_measurableWeightedSubmodule (hπ.integrable_weight s) u)
      (integrable_of_mem_measurableWeightedSubmodule (hπ.integrable_weight s) v)
  map_smul' c v := Subtype.ext (WeightedSupFun.ext fun _ ↦ integral_smul c _)

private theorem policyNextOp_apply (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π)
    (v : measurableWeightedSubmodule S w) (s : S) :
    (policyNextOp M hw hπ v : WeightedSupFun S w) s =
      ∫ s', (v : WeightedSupFun S w) s' ∂(policyNextKernel M π s) :=
  (rfl)

private def absMeasurableSub {w : S → ℝ} (v : measurableWeightedSubmodule S w) :
    measurableWeightedSubmodule S w :=
  ⟨WeightedSupFun.ofFun (fun s ↦ |(v : WeightedSupFun S w) s|)
      (v : WeightedSupFun S w).bdd.choose_spec.1
      (fun s ↦ by simpa [abs_abs] using (v : WeightedSupFun S w).bdd.choose_spec.2 s),
    mem_measurableWeightedSubmodule_iff.mpr
      (continuous_abs.measurable.comp (mem_measurableWeightedSubmodule_iff.mp v.2))⟩

private theorem absMeasurableSub_apply {w : S → ℝ} (v : measurableWeightedSubmodule S w) (s : S) :
    (absMeasurableSub v : WeightedSupFun S w) s = |(v : WeightedSupFun S w) s| :=
  (rfl)

private theorem integrable_and_integral_pow_policyNextKernel (M : MDP S A) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) (t : ℕ) (v : measurableWeightedSubmodule S w) (s : S) :
    Integrable (v : WeightedSupFun S w) (((policyNextKernel M π) ^ t) s) ∧
      ∫ s', (v : WeightedSupFun S w) s' ∂(((policyNextKernel M π) ^ t) s) =
        ((policyNextOp M hw hπ)^[t] v : WeightedSupFun S w) s := by
  revert v s
  induction t with
  | zero =>
    intro v s
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, Function.iterate_zero_apply]
    exact ⟨integrable_dirac' (mem_measurableWeightedSubmodule_iff.mp v.2).stronglyMeasurable
        eNorm_lt_top,
      integral_dirac' _ s (mem_measurableWeightedSubmodule_iff.mp v.2).stronglyMeasurable⟩
  | succ t ih =>
    intro v s
    have hpow : (policyNextKernel M π) ^ (t + 1) =
        (policyNextKernel M π) ∘ₖ ((policyNextKernel M π) ^ t) := by
      rw [add_comm t 1, pow_add, pow_one]; exact (rfl)
    have : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
    have hint_succ : Integrable (v : WeightedSupFun S w)
        (((policyNextKernel M π) ^ (t + 1)) s) := by
      rw [hpow]
      refine (ProbabilityTheory.integrable_comp_iff
        (mem_measurableWeightedSubmodule_iff.mp v.2).aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · exact Eventually.of_forall fun y ↦
          integrable_of_mem_measurableWeightedSubmodule (hπ.integrable_weight y) v
      · have heq : (fun y ↦ ∫ z, ‖(v : WeightedSupFun S w) z‖ ∂(policyNextKernel M π y)) =
            (policyNextOp M hw hπ (absMeasurableSub v) : WeightedSupFun S w) := by
          funext y
          simp only [policyNextOp_apply, absMeasurableSub_apply, Real.norm_eq_abs]
        rw [heq]
        exact (ih (policyNextOp M hw hπ (absMeasurableSub v)) s).1
    refine ⟨hint_succ, ?_⟩
    rw [hpow] at hint_succ ⊢
    rw [ProbabilityTheory.Kernel.integral_comp hint_succ]
    have heq : (fun x ↦ ∫ y, (v : WeightedSupFun S w) y ∂(policyNextKernel M π x)) =
        (policyNextOp M hw hπ v : WeightedSupFun S w) := by
      funext x
      rw [policyNextOp_apply]
    rw [heq, (ih (policyNextOp M hw hπ v) s).2, Function.iterate_succ_apply]

private theorem iterate_bellmanOpSub_zero (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ : ℝ} {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π) (n : ℕ) :
    (bellmanOpSub M hw hπ)^[n] 0 =
      ∑ t ∈ Finset.range n, (M.γ ^ t) • ((policyNextOp M hw hπ)^[t] (bellmanOpSub M hw hπ 0)) := by
  have hstep : ∀ v : measurableWeightedSubmodule S w,
      bellmanOpSub M hw hπ v = bellmanOpSub M hw hπ 0 + M.γ • policyNextOp M hw hπ v := fun v ↦ by
    refine Subtype.ext (WeightedSupFun.ext fun s ↦ ?_)
    rw [bellmanOpSub_apply, bellmanOpReal_def, Submodule.coe_add, Submodule.coe_smul,
      WeightedSupFun.coe_add, WeightedSupFun.coe_smul, bellmanOpSub_apply, bellmanOpReal_def,
      policyNextOp_apply]
    simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hstep, map_sum, Finset.smul_sum]
    symm
    rw [Finset.sum_range_succ', pow_zero, one_smul, Function.iterate_zero_apply, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_smul, smul_smul, pow_succ', Function.iterate_succ_apply']

omit [MeasurableSpace S] in
private theorem weightedSupFun_sum_apply {w : S → ℝ} (u : Finset ℕ)
    (f : ℕ → WeightedSupFun S w) (s : S) :
    (∑ t ∈ u, f t) s = ∑ t ∈ u, f t s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, WeightedSupFun.coe_add, ih]

private theorem lintegral_pathMeasure_cost_sub (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ : ℝ} {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π)
    (t : ℕ) (s : S) :
    ∫⁻ ω, ENNReal.ofReal (M.cost (ω t) - M.cMin) ∂(pathMeasure M π s) =
      ENNReal.ofReal
        (((policyNextOp M hw hπ)^[t] (bellmanOpSub M hw hπ 0) : WeightedSupFun S w) s -
          M.cMin) := by
  let e : Kernel S (S × A) := Kernel.id ×ₖ π
  have hinter : e ∘ₖ (policyNextKernel M π) = (stepKernel M π) ∘ₖ e := by
    rw [policyNextKernel_def, stepKernel_def, Kernel.comp_assoc]
  have hinter_pow := ProbabilityTheory.Kernel.comp_pow_eq_pow_comp_of_comp_eq hinter t
  have hmap : (pathMeasure M π s).map (fun ω ↦ ω t) =
      (e ∘ₖ ((policyNextKernel M π) ^ t)) s := by
    rw [pathMeasure_def, Measure.markovChainLaw_map_eval, ← Kernel.comp_apply, hinter_pow]
  let g : S × A → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (M.cost p - M.cMin)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (M.measurable_cost.sub measurable_const)
  have h1 : ∫⁻ ω, g (ω t) ∂(pathMeasure M π s) =
      ∫⁻ s', ∫⁻ a, g (s', a) ∂(π s') ∂(((policyNextKernel M π) ^ t) s) := by
    rw [← lintegral_map hg (measurable_pi_apply t), hmap, Kernel.lintegral_comp _ _ _ hg]
    exact lintegral_congr fun s' ↦ Kernel.lintegral_id_prod hg π s'
  have hinner : ∀ s', ∫⁻ a, g (s', a) ∂(π s') =
      ENNReal.ofReal ((bellmanOpSub M hw hπ 0 : WeightedSupFun S w) s' - M.cMin) := by
    intro s'
    have hsub : (bellmanOpSub M hw hπ 0 : WeightedSupFun S w) s' - M.cMin =
        ∫ a, (M.cost (s', a) - M.cMin) ∂(π s') := by
      rw [integral_sub (hπ.integrable_cost s') (integrable_const M.cMin)]
      simp [bellmanOpSub_apply, bellmanOpReal_def, policyCost_def, integral_const, probReal_univ]
    have hcost_int : Integrable (fun a ↦ M.cost (s', a) - M.cMin) (π s') :=
      (hπ.integrable_cost s').sub (integrable_const M.cMin)
    rw [hsub, ofReal_integral_eq_lintegral_ofReal hcost_int
      (ae_of_all _ fun a ↦ sub_nonneg.mpr (M.cMin_le (s', a)))]
  have hP_markov : IsMarkovKernel ((policyNextKernel M π) ^ t) := by
    have : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
    infer_instance
  have hint_t := integrable_and_integral_pow_policyNextKernel M hw hπ t (bellmanOpSub M hw hπ 0) s
  have houter_int :
      Integrable (fun s' ↦ (bellmanOpSub M hw hπ 0 : WeightedSupFun S w) s' - M.cMin)
        (((policyNextKernel M π) ^ t) s) :=
    hint_t.1.sub (integrable_const M.cMin)
  have houter_nn : 0 ≤ᵐ[((policyNextKernel M π) ^ t) s]
      fun s' ↦ (bellmanOpSub M hw hπ 0 : WeightedSupFun S w) s' - M.cMin := by
    refine ae_of_all _ fun s' ↦ sub_nonneg.mpr ?_
    simpa [bellmanOpSub_apply, bellmanOpReal_def] using
      cMin_le_policyCost M π (hπ.integrable_cost s')
  have houter_eq :
      ∫ s', ((bellmanOpSub M hw hπ 0 : WeightedSupFun S w) s' - M.cMin)
          ∂(((policyNextKernel M π) ^ t) s) =
        ((policyNextOp M hw hπ)^[t] (bellmanOpSub M hw hπ 0) : WeightedSupFun S w) s - M.cMin := by
    rw [integral_sub hint_t.1 (integrable_const M.cMin), hint_t.2]
    simp [integral_const, probReal_univ]
  rw [h1, lintegral_congr hinner, ← houter_eq,
    ← ofReal_integral_eq_lintegral_ofReal houter_int houter_nn]

/-- Identification of the unique fixed point `policyValueFun` with the infinite-horizon
discounted value function `valueFn` (`lem:bounded` part 3). -/
theorem valueFn_eq_coe_policyValueFun (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π) (s : S) :
    valueFn M π s = (policyValueFun M hw hπ s : EReal) := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  let cPi := bellmanOpSub M hw hπ 0
  let g : ℕ → ℝ := fun t ↦
    M.γ ^ t * (((policyNextOp M hw hπ)^[t] cPi : WeightedSupFun S w) s - M.cMin)
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ by
    refine mul_nonneg (pow_nonneg M.γ_nonneg t) ?_
    have hsub_nn : ∀ s', 0 ≤ (cPi : WeightedSupFun S w) s' - M.cMin := fun s' ↦ by
      refine sub_nonneg.mpr ?_
      simpa [cPi, bellmanOpSub_apply, bellmanOpReal_def] using
        cMin_le_policyCost M π (hπ.integrable_cost s')
    have hP_markov : IsMarkovKernel ((policyNextKernel M π) ^ t) := by
      have : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
      infer_instance
    have hint_t := integrable_and_integral_pow_policyNextKernel M hw hπ t cPi s
    rw [← hint_t.2]
    calc (0 : ℝ) ≤ ∫ s', ((cPi : WeightedSupFun S w) s' - M.cMin)
            ∂(((policyNextKernel M π) ^ t) s) := integral_nonneg hsub_nn
      _ = ∫ s', (cPi : WeightedSupFun S w) s' ∂(((policyNextKernel M π) ^ t) s) - M.cMin := by
          rw [integral_sub hint_t.1 (integrable_const M.cMin)]
          simp [integral_const, probReal_univ]
  have hterm : ∀ t : ℕ, ENNReal.ofReal (M.γ ^ t) *
      ∫⁻ ω, ENNReal.ofReal (M.cost (ω t) - M.cMin) ∂(pathMeasure M π s) =
      ENNReal.ofReal (g t) := fun t ↦ by
    rw [lintegral_pathMeasure_cost_sub M hw hπ t s, ← ENNReal.ofReal_mul (pow_nonneg M.γ_nonneg t)]
  have hpart : ∀ n : ℕ, ∑ t ∈ Finset.range n, ENNReal.ofReal (g t) =
      ENNReal.ofReal (((bellmanOpSub M hw hπ)^[n] 0 : WeightedSupFun S w) s -
        M.cMin * ∑ t ∈ Finset.range n, M.γ ^ t) := fun n ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ hg_nn t]
    congr 1
    rw [iterate_bellmanOpSub_zero M hw hπ n, Submodule.coe_sum, weightedSupFun_sum_apply]
    simp only [g, Submodule.coe_smul, WeightedSupFun.coe_smul, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have htend_iter : Tendsto
      (fun n ↦ ((bellmanOpSub M hw hπ)^[n] 0 : WeightedSupFun S w) s)
      atTop (𝓝 (policyValueFun M hw hπ s)) := by
    have : CompleteSpace (measurableWeightedSubmodule S w) :=
      completeSpace_measurableWeightedSubmodule w
    have h1 := tendsto_iterate_closedContractingFixedPoint (Set.univ_nonempty) isClosed_univ
      (Set.mapsTo_univ (bellmanOpSub M hw hπ) Set.univ)
      (mul_nonneg M.γ_nonneg hπ.κ_pos.le) hπ.γ_mul_κ_lt_one
      (fun z₁ _ z₂ _ ↦ dist_bellmanOpSub_le M hw hπ z₁ z₂) (Set.mem_univ (0 : _))
    exact (WeightedSupFun.continuous_apply s).continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp h1)
  have htend_geom : Tendsto (fun n ↦ M.cMin * ∑ t ∈ Finset.range n, M.γ ^ t)
      atTop (𝓝 M.cMinDiv) := by
    have hg1 := (hasSum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).tendsto_sum_nat
    simpa [MDP.cMinDiv_def, div_eq_mul_inv] using hg1.const_mul M.cMin
  have htend_real : Tendsto (fun n ↦ ENNReal.ofReal (((bellmanOpSub M hw hπ)^[n] 0 :
      WeightedSupFun S w) s - M.cMin * ∑ t ∈ Finset.range n, M.γ ^ t))
      atTop (𝓝 (ENNReal.ofReal (policyValueFun M hw hπ s - M.cMinDiv))) :=
    ENNReal.tendsto_ofReal (htend_iter.sub htend_geom)
  have htend_tsum : Tendsto (fun n ↦ ∑ t ∈ Finset.range n, ENNReal.ofReal (g t))
      atTop (𝓝 (∑' t : ℕ, ENNReal.ofReal (g t))) :=
    CompleteLattice.summable.hasSum.tendsto_sum_nat
  simp_rw [hpart] at htend_tsum
  have htsum_eq : (∑' t : ℕ, ENNReal.ofReal (M.γ ^ t) *
      ∫⁻ ω, ENNReal.ofReal (M.cost (ω t) - M.cMin) ∂(pathMeasure M π s)) =
      ENNReal.ofReal (policyValueFun M hw hπ s - M.cMinDiv) := by
    simp_rw [hterm]
    exact tendsto_nhds_unique htend_tsum htend_real
  have hdiff_nn : 0 ≤ policyValueFun M hw hπ s - M.cMinDiv :=
    sub_nonneg.mpr ((mem_valueSet_iff.mp (policyValueFun_mem_valueSet M hw hπ)).2 s)
  rw [valueFn_def, htsum_eq, EReal.coe_ennreal_ofReal, max_eq_left hdiff_nn, ← EReal.coe_add,
    add_sub_cancel]

/-- Any `(κ, w)`-stable policy that is one-step greedy with respect to `optValueFun hDP` has
`policyValueFun = optValueFun hDP`. -/
theorem policyValueFun_eq_optValueFun_of_greedy {M : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (hDP : IsDPSolvable M w) {κ : ℝ} {π : Kernel S A}
    [IsMarkovKernel π] (hgreedy : π ∈ greedySet M (optValueFun hDP))
    (hπ : IsPolicyStable M κ w π) :
    policyValueFun M hw hπ = optValueFun hDP := by
  have hv_m : Measurable (optValueFun hDP) := (mem_valueSet_iff.mp (optValueFun_mem hDP)).1
  symm
  refine eq_policyValueFun_of_bellmanOpReal M hw hπ hv_m fun s ↦ ?_
  have hint := integrable_of_measurable_weightedSupFun (hπ.integrable_weight s) hv_m
  have h1 := ((mem_greedySet_iff.mp hgreedy).2 s).trans (bellmanOptOpEReal_optValueFun hDP s)
  rw [bellmanOpEReal_eq_coe_real M π (hπ.integrable_cost s) hint] at h1
  exact EReal.coe_eq_coe_iff.mp h1

/-- Any `(κ, w)`-stable policy that is one-step greedy with respect to `optValueFun hDP` attains
`optValueFun hDP` as its value function. -/
theorem valueFn_eq_optValueFun_of_greedy {M : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (hDP : IsDPSolvable M w) {κ : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hgreedy : π ∈ greedySet M (optValueFun hDP)) (hπ : IsPolicyStable M κ w π) (s : S) :
    valueFn M π s = (optValueFun hDP s : EReal) := by
  rw [valueFn_eq_coe_policyValueFun M hw hπ s,
    policyValueFun_eq_optValueFun_of_greedy hw hDP hgreedy hπ]

/-- Any `(κ, w)`-stable policy that is one-step greedy with respect to `optValueFun hDP` is
optimal for `M`. -/
theorem isOptimalPolicy_of_greedy {M : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (hDP : IsDPSolvable M w) {κ : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hgreedy : π ∈ greedySet M (optValueFun hDP)) (hπ : IsPolicyStable M κ w π) :
    IsOptimalPolicy M π := by
  rw [isOptimalPolicy_iff]
  intro π' _ s
  rw [valueFn_eq_optValueFun_of_greedy hw hDP hgreedy hπ s]
  exact optValueFun_le_valueFn hDP π' s

/-- For any Markov policy `π` and measurable `v` bounded below by `b` with `c(s, ·)`
`π(s)`-integrable and `v` `P_π(·|s)`-integrable, `bellmanOptOpEReal M v s ≤ bellmanOpReal M π v s`.
-/
theorem bellmanOptOpEReal_le_bellmanOpEReal (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {v : S → ℝ} (hv : Measurable v) {b : ℝ} (hb : ∀ s', b ≤ v s') {s : S}
    (hc : Integrable (fun a ↦ M.cost (s, a)) (π s))
    (hv_int : Integrable v (policyNextKernel M π s)) :
    bellmanOptOpEReal M v s ≤ (bellmanOpReal M π v s : EReal) := by
  let f : A → ℝ≥0∞ := fun a ↦ ∫⁻ s', ENNReal.ofReal (v s' - b) ∂(M.kernel (s, a))
  have hm_sub : Measurable fun s' ↦ ENNReal.ofReal (v s' - b) :=
    ENNReal.measurable_ofReal.comp (hv.sub measurable_const)
  have hf_meas : Measurable f := hm_sub.lintegral_kernel.comp measurable_prodMk_left
  have hP_markov : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
  have hv_sub_int : Integrable (fun s' ↦ v s' - b) (policyNextKernel M π s) :=
    hv_int.sub (integrable_const b)
  have hv_sub_nn : 0 ≤ᵐ[policyNextKernel M π s] fun s' ↦ v s' - b :=
    ae_of_all _ fun s' ↦ sub_nonneg.mpr (hb s')
  have hlint_f : ∫⁻ a, f a ∂(π s) =
      ENNReal.ofReal (∫ s', (v s' - b) ∂(policyNextKernel M π s)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hv_sub_int hv_sub_nn,
      lintegral_policyNextKernel M π hm_sub s]
  have hlint_ne_top : ∫⁻ a, f a ∂(π s) ≠ ∞ := by rw [hlint_f]; exact ENNReal.ofReal_ne_top
  have h_ae_lt : ∀ᵐ a ∂(π s), f a < ⊤ := ae_lt_top hf_meas hlint_ne_top
  have hf_real_int : Integrable (fun a ↦ (f a).toReal) (π s) :=
    integrable_toReal_of_lintegral_ne_top hf_meas.aemeasurable hlint_ne_top
  have hf_real_sum : ∫ a, (f a).toReal ∂(π s) = ∫ s', (v s' - b) ∂(policyNextKernel M π s) := by
    rw [integral_toReal hf_meas.aemeasurable h_ae_lt, hlint_f, ENNReal.toReal_ofReal]
    exact integral_nonneg fun s' ↦ sub_nonneg.mpr (hb s')
  let g : A → ℝ := fun a ↦ M.cost (s, a) + M.γ * (b + (f a).toReal)
  have hg_int : Integrable g (π s) := hc.add (((integrable_const b).add hf_real_int).const_mul M.γ)
  have hg_integral : ∫ a, g a ∂(π s) = bellmanOpReal M π v s := by
    have hsum : ∫ a, g a ∂(π s) =
        ∫ a, M.cost (s, a) ∂(π s) + M.γ * (∫ _, b ∂(π s) + ∫ a, (f a).toReal ∂(π s)) := by
      have h1 : Integrable (fun a ↦ b + (f a).toReal) (π s) := (integrable_const b).add hf_real_int
      have h2 : Integrable (fun a ↦ M.γ * (b + (f a).toReal)) (π s) := h1.const_mul M.γ
      dsimp only [g]
      rw [integral_add hc h2, integral_const_mul, integral_add (integrable_const b) hf_real_int]
    rw [hsum, hf_real_sum, integral_const, probReal_univ, one_smul,
      integral_sub hv_int (integrable_const b), integral_const, probReal_univ, one_smul,
      add_sub_cancel, bellmanOpReal_def, policyCost_def]
  have hN : π s {a | ¬ f a < ⊤} = 0 := ae_iff.mp h_ae_lt
  obtain ⟨a, ha_mem, ha_le⟩ := exists_notMem_null_le_integral hg_int hN
  have ha_ne_top : f a ≠ ∞ := (not_not.mp ha_mem).ne
  have hext : extIntegral v (M.kernel (s, a)) = ((b + (f a).toReal : ℝ) : EReal) := by
    rw [extIntegral_eq_coe_add_lintegral_sub hv hb (M.kernel (s, a)),
      ← EReal.coe_ennreal_toReal ha_ne_top, ← EReal.coe_add]
  have hact : bellmanActionEReal M v s a = (g a : EReal) := by
    rw [bellmanActionEReal_def, hext, ← EReal.coe_mul, ← EReal.coe_add]
  rw [hg_integral] at ha_le
  rw [bellmanOptOpEReal_def]
  exact (iInf_le (bellmanActionEReal M v s) a).trans
    (hact.le.trans (EReal.coe_le_coe_iff.mpr ha_le))

/-- Real-valued comparison `bellmanOptOpReal M v s ≤ bellmanOpReal M π v s` under the hypotheses
of `bellmanOptOpEReal_le_bellmanOpEReal`. -/
theorem bellmanOptOpReal_le_bellmanOpReal (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {v : S → ℝ} (hv : Measurable v) {b : ℝ} (hb : ∀ s', b ≤ v s') {s : S}
    (hc : Integrable (fun a ↦ M.cost (s, a)) (π s))
    (hv_int : Integrable v (policyNextKernel M π s)) :
    bellmanOptOpReal M v s ≤ bellmanOpReal M π v s := by
  have hle := bellmanOptOpEReal_le_bellmanOpEReal M π hv hb hc hv_int
  have hnt : bellmanOptOpEReal M v s ≠ ⊤ := (hle.trans_lt (EReal.coe_lt_top _)).ne
  rw [← EReal.coe_le_coe_iff, coe_bellmanOptOpReal_eq_of_ne_top M hb hnt]
  exact hle

end FixedPointAndPathLaw

/-! ### 3. Model Approximation Assumptions and Bellman Mismatch Functionals -/

section AssumptionsAndMismatch

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Standing DP-solvability assumption (`assm:DP-solvability`): `M` and `Mhat` share the same
discount factor `γ` and are both DP-solvable with respect to `w`. -/
structure AssmDPSolvable (M Mhat : MDP S A) (w : S → ℝ) : Prop where
  /-- Common discount factor `Mhat.γ = M.γ`. -/
  γ_eq : Mhat.γ = M.γ
  /-- DP-solvability of the original model `M`. -/
  origDP : IsDPSolvable M w
  /-- DP-solvability of the approximate model `Mhat`. -/
  hatDP : IsDPSolvable Mhat w

/-- Equational characterization of `AssmDPSolvable`. -/
theorem assmDPSolvable_iff {M Mhat : MDP S A} {w : S → ℝ} :
    AssmDPSolvable M Mhat w ↔ Mhat.γ = M.γ ∧ IsDPSolvable M w ∧ IsDPSolvable Mhat w :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Optimal value function `V^\star` of the original model `M` from `AssmDPSolvable`. -/
def AssmDPSolvable.origOptVal {M Mhat : MDP S A} {w : S → ℝ}
    (hDP : AssmDPSolvable M Mhat w) : WeightedSupFun S w :=
  optValueFun hDP.origDP

/-- Definitional expansion of `AssmDPSolvable.origOptVal`. -/
theorem AssmDPSolvable.origOptVal_def {M Mhat : MDP S A} {w : S → ℝ}
    (hDP : AssmDPSolvable M Mhat w) :
    hDP.origOptVal = optValueFun hDP.origDP :=
  by rfl

/-- Optimal value function `\hat V^\star` of the approximate model `Mhat` from
`AssmDPSolvable`. -/
def AssmDPSolvable.hatOptVal {M Mhat : MDP S A} {w : S → ℝ}
    (hDP : AssmDPSolvable M Mhat w) : WeightedSupFun S w :=
  optValueFun hDP.hatDP

/-- Definitional expansion of `AssmDPSolvable.hatOptVal`. -/
theorem AssmDPSolvable.hatOptVal_def {M Mhat : MDP S A} {w : S → ℝ}
    (hDP : AssmDPSolvable M Mhat w) :
    hDP.hatOptVal = optValueFun hDP.hatDP :=
  by rfl

/-- `hDP.origOptVal` belongs to `valueSet M w`. -/
theorem AssmDPSolvable.origOptVal_mem {M Mhat : MDP S A} {w : S → ℝ}
    (hDP : AssmDPSolvable M Mhat w) :
    hDP.origOptVal ∈ valueSet M w :=
  optValueFun_mem hDP.origDP

/-- `hDP.hatOptVal` belongs to `valueSet Mhat w`. -/
theorem AssmDPSolvable.hatOptVal_mem {M Mhat : MDP S A} {w : S → ℝ}
    (hDP : AssmDPSolvable M Mhat w) :
    hDP.hatOptVal ∈ valueSet Mhat w :=
  optValueFun_mem hDP.hatDP

/-- Standing policy-stability assumption (`assm:stability`): both `G(V^\star) ∩ Π_S(κ, w)` and
`\hat G(\hat V^\star) ∩ Π_S(κ, w) ∩ \hat Π_S(κ, w)` are nonempty. -/
structure AssmStability (M Mhat : MDP S A) (κ : ℝ) (w : S → ℝ)
    (hDP : AssmDPSolvable M Mhat w) : Prop where
  /-- Existence of a `(κ, w)`-stable one-step greedy policy for `M` at `V^\star`. -/
  orig_nonempty : (greedySet M hDP.origOptVal ∩ policyStableSet M κ w).Nonempty
  /-- Existence of a jointly `(κ, w)`-stable one-step greedy policy for `Mhat` at `\hat V^\star`.
  -/
  hat_nonempty :
    (greedySet Mhat hDP.hatOptVal ∩ policyStableSet M κ w ∩ policyStableSet Mhat κ w).Nonempty

/-- Equational characterization of `AssmStability`. -/
theorem assmStability_iff {M Mhat : MDP S A} {κ : ℝ} {w : S → ℝ}
    (hDP : AssmDPSolvable M Mhat w) :
    AssmStability M Mhat κ w hDP ↔
      (greedySet M hDP.origOptVal ∩ policyStableSet M κ w).Nonempty ∧
      (greedySet Mhat hDP.hatOptVal ∩ policyStableSet M κ w ∩ policyStableSet Mhat κ w).Nonempty :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- One-step lookahead stability assumption (`ass:N1`):
`G(\hat V^\star) ∩ Π_S(κ, w)` is nonempty. -/
def AssmN1 (M Mhat : MDP S A) (κ : ℝ) (w : S → ℝ) (hDP : AssmDPSolvable M Mhat w) : Prop :=
  (greedySet M hDP.hatOptVal ∩ policyStableSet M κ w).Nonempty

/-- Equational characterization of `AssmN1`. -/
theorem assmN1_iff {M Mhat : MDP S A} {κ : ℝ} {w : S → ℝ} (hDP : AssmDPSolvable M Mhat w) :
    AssmN1 M Mhat κ w hDP ↔ (greedySet M hDP.hatOptVal ∩ policyStableSet M κ w).Nonempty := by
  change (greedySet M hDP.hatOptVal ∩ policyStableSet M κ w).Nonempty ↔ _
  exact Iff.rfl

/-- One-step lookahead stability assumption (`ass:N2`):
`\hat G(V^\star) ∩ \hat Π_S(κ, w)` is nonempty. -/
def AssmN2 (M Mhat : MDP S A) (κ : ℝ) (w : S → ℝ) (hDP : AssmDPSolvable M Mhat w) : Prop :=
  (greedySet Mhat hDP.origOptVal ∩ policyStableSet Mhat κ w).Nonempty

/-- Equational characterization of `AssmN2`. -/
theorem assmN2_iff {M Mhat : MDP S A} {κ : ℝ} {w : S → ℝ} (hDP : AssmDPSolvable M Mhat w) :
    AssmN2 M Mhat κ w hDP ↔
      (greedySet Mhat hDP.origOptVal ∩ policyStableSet Mhat κ w).Nonempty := by
  change (greedySet Mhat hDP.origOptVal ∩ policyStableSet Mhat κ w).Nonempty ↔ _
  exact Iff.rfl

/-- Two-policy Bellman mismatch functional `D_w^{π, \hat π} v = ‖B^π v - \hat B^{\hat π} v‖_w`
(`def:bellman_mismatch`). -/
def bellmanMismatchPair (M Mhat : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ κhat : ℝ} {π πhat : Kernel S A} [IsMarkovKernel π] [IsMarkovKernel πhat]
    (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w πhat)
    (v : WeightedSupFun S w) (hv : Measurable v) : ℝ :=
  ‖(bellmanOpSub M hw hπ ⟨v, mem_measurableWeightedSubmodule_iff.mpr hv⟩ : WeightedSupFun S w) -
    (bellmanOpSub Mhat hw hπhat ⟨v, mem_measurableWeightedSubmodule_iff.mpr hv⟩ :
      WeightedSupFun S w)‖

/-- Definitional expansion of `bellmanMismatchPair`. -/
theorem bellmanMismatchPair_def (M Mhat : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ κhat : ℝ} {π πhat : Kernel S A} [IsMarkovKernel π] [IsMarkovKernel πhat]
    (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w πhat)
    (v : WeightedSupFun S w) (hv : Measurable v) :
    bellmanMismatchPair M Mhat hw hπ hπhat v hv =
      ‖(bellmanOpSub M hw hπ ⟨v, mem_measurableWeightedSubmodule_iff.mpr hv⟩ :
          WeightedSupFun S w) -
        (bellmanOpSub Mhat hw hπhat ⟨v, mem_measurableWeightedSubmodule_iff.mpr hv⟩ :
          WeightedSupFun S w)‖ :=
  (rfl)

/-- Nonnegativity of `bellmanMismatchPair`. -/
theorem bellmanMismatchPair_nonneg (M Mhat : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ κhat : ℝ} {π πhat : Kernel S A} [IsMarkovKernel π] [IsMarkovKernel πhat]
    (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w πhat)
    (v : WeightedSupFun S w) (hv : Measurable v) :
    0 ≤ bellmanMismatchPair M Mhat hw hπ hπhat v hv := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  exact norm_nonneg _

/-- Pointwise weighted bound from `bellmanMismatchPair`. -/
theorem abs_bellmanOpReal_sub_le_bellmanMismatchPair_mul (M Mhat : MDP S A) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} {π πhat : Kernel S A} [IsMarkovKernel π]
    [IsMarkovKernel πhat] (hπ : IsPolicyStable M κ w π)
    (hπhat : IsPolicyStable Mhat κhat w πhat) (v : WeightedSupFun S w) (hv : Measurable v)
    (s : S) :
    |bellmanOpReal M π v s - bellmanOpReal Mhat πhat v s| ≤
      bellmanMismatchPair M Mhat hw hπ hπhat v hv * w s := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  simpa [bellmanMismatchPair_def, WeightedSupFun.coe_sub] using
    WeightedSupFun.abs_apply_le_norm_mul
      ((bellmanOpSub M hw hπ ⟨v, mem_measurableWeightedSubmodule_iff.mpr hv⟩ :
          WeightedSupFun S w) -
        (bellmanOpSub Mhat hw hπhat ⟨v, mem_measurableWeightedSubmodule_iff.mpr hv⟩ :
          WeightedSupFun S w)) s

/-- Single-policy Bellman mismatch functional `D_w^π v = ‖B^π v - \hat B^π v‖_w`
(`def:bellman_mismatch`). -/
def bellmanMismatchPolicy (M Mhat : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ κhat : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w π)
    (v : WeightedSupFun S w) (hv : Measurable v) : ℝ :=
  bellmanMismatchPair M Mhat hw hπ hπhat v hv

/-- Identification `bellmanMismatchPolicy = bellmanMismatchPair`. -/
theorem bellmanMismatchPolicy_eq_pair (M Mhat : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ κhat : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w π)
    (v : WeightedSupFun S w) (hv : Measurable v) :
    bellmanMismatchPolicy M Mhat hw hπ hπhat v hv =
      bellmanMismatchPair M Mhat hw hπ hπhat v hv :=
  (rfl)

/-- Definitional expansion of `bellmanMismatchPolicy`. -/
theorem bellmanMismatchPolicy_def (M Mhat : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ κhat : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w π)
    (v : WeightedSupFun S w) (hv : Measurable v) :
    bellmanMismatchPolicy M Mhat hw hπ hπhat v hv =
      ‖(bellmanOpSub M hw hπ ⟨v, mem_measurableWeightedSubmodule_iff.mpr hv⟩ :
          WeightedSupFun S w) -
        (bellmanOpSub Mhat hw hπhat ⟨v, mem_measurableWeightedSubmodule_iff.mpr hv⟩ :
          WeightedSupFun S w)‖ :=
  (rfl)

/-- Nonnegativity of `bellmanMismatchPolicy`. -/
theorem bellmanMismatchPolicy_nonneg (M Mhat : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ κhat : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w π)
    (v : WeightedSupFun S w) (hv : Measurable v) :
    0 ≤ bellmanMismatchPolicy M Mhat hw hπ hπhat v hv :=
  bellmanMismatchPair_nonneg M Mhat hw hπ hπhat v hv

/-- Pointwise weighted bound from `bellmanMismatchPolicy`. -/
theorem abs_bellmanOpReal_sub_le_bellmanMismatchPolicy_mul (M Mhat : MDP S A) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w π)
    (v : WeightedSupFun S w) (hv : Measurable v) (s : S) :
    |bellmanOpReal M π v s - bellmanOpReal Mhat π v s| ≤
      bellmanMismatchPolicy M Mhat hw hπ hπhat v hv * w s :=
  abs_bellmanOpReal_sub_le_bellmanMismatchPair_mul M Mhat hw hπ hπhat v hv s

/-- Inclusion `valueSet M w ⊆ valueSet Mhat w` when `Mhat.γ = M.γ` and `Mhat.cMin ≤ M.cMin`. -/
theorem valueSet_subset_of_cMin_le {M Mhat : MDP S A} {w : S → ℝ}
    (hγ : Mhat.γ = M.γ) (hc : Mhat.cMin ≤ M.cMin) :
    valueSet M w ⊆ valueSet Mhat w := by
  intro v hv
  obtain ⟨hv_m, hv_lb⟩ := mem_valueSet_iff.mp hv
  refine mem_valueSet_iff.mpr ⟨hv_m, fun s ↦ le_trans ?_ (hv_lb s)⟩
  rw [MDP.cMinDiv_def, MDP.cMinDiv_def, hγ]
  exact div_le_div_of_nonneg_right hc M.one_sub_γ_pos.le

/-- Equality `valueSet M w = valueSet Mhat w` when `Mhat.γ = M.γ` and `Mhat.cMin = M.cMin`. -/
theorem valueSet_eq_of_cMin_eq {M Mhat : MDP S A} {w : S → ℝ}
    (hγ : Mhat.γ = M.γ) (hc : Mhat.cMin = M.cMin) :
    valueSet M w = valueSet Mhat w :=
  Subset.antisymm (valueSet_subset_of_cMin_le hγ hc.le)
    (valueSet_subset_of_cMin_le hγ.symm hc.symm.le)

/-- Bellman optimality mismatch functional `D_w^\star v = ‖B^\star v - \hat B^\star v‖_w` for
`v` lying in both `valueSet M w` and `valueSet Mhat w` (`def:bellman_mismatch`). -/
def bellmanMismatchOpt (M Mhat : MDP S A) {w : S → ℝ} (hDP : AssmDPSolvable M Mhat w)
    (v : WeightedSupFun S w) (hv : v ∈ valueSet M w) (hvhat : v ∈ valueSet Mhat w) : ℝ :=
  ‖bellmanOptFun hDP.origDP v hv - bellmanOptFun hDP.hatDP v hvhat‖

/-- Definitional expansion of `bellmanMismatchOpt`. -/
theorem bellmanMismatchOpt_def (M Mhat : MDP S A) {w : S → ℝ} (hDP : AssmDPSolvable M Mhat w)
    (v : WeightedSupFun S w) (hv : v ∈ valueSet M w) (hvhat : v ∈ valueSet Mhat w) :
    bellmanMismatchOpt M Mhat hDP v hv hvhat =
      ‖bellmanOptFun hDP.origDP v hv - bellmanOptFun hDP.hatDP v hvhat‖ :=
  by rfl

/-- Nonnegativity of `bellmanMismatchOpt`. -/
theorem bellmanMismatchOpt_nonneg (M Mhat : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (hDP : AssmDPSolvable M Mhat w) (v : WeightedSupFun S w) (hv : v ∈ valueSet M w)
    (hvhat : v ∈ valueSet Mhat w) :
    0 ≤ bellmanMismatchOpt M Mhat hDP v hv hvhat := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  rw [bellmanMismatchOpt_def M Mhat hDP]
  exact norm_nonneg _

/-- Pointwise weighted bound from `bellmanMismatchOpt`. -/
theorem abs_bellmanOptOpReal_sub_le_bellmanMismatchOpt_mul (M Mhat : MDP S A) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (hDP : AssmDPSolvable M Mhat w) (v : WeightedSupFun S w)
    (hv : v ∈ valueSet M w) (hvhat : v ∈ valueSet Mhat w) (s : S) :
    |bellmanOptOpReal M v s - bellmanOptOpReal Mhat v s| ≤
      bellmanMismatchOpt M Mhat hDP v hv hvhat * w s := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  simpa [bellmanMismatchOpt_def, WeightedSupFun.coe_sub] using
    WeightedSupFun.abs_apply_le_norm_mul
      (bellmanOptFun hDP.origDP v hv - bellmanOptFun hDP.hatDP v hvhat) s

/-- Extended-real Bellman optimality mismatch functional `D_w^\star v` in `ℝ≥0∞`, guarding
against `⊤`, `⊥`, and nonpositive weights so that `V^\star` and `\hat V^\star` do not need to
share a common `cMin` lower bound. -/
def bellmanOptMismatchEReal (M Mhat : MDP S A) (w : S → ℝ) (v : S → ℝ) : ℝ≥0∞ :=
  ⨆ s : S,
    if bellmanOptOpEReal M v s = ⊤ ∨ bellmanOptOpEReal M v s = ⊥ ∨
        bellmanOptOpEReal Mhat v s = ⊤ ∨ bellmanOptOpEReal Mhat v s = ⊥ ∨ w s ≤ 0
    then ⊤
    else ENNReal.ofReal (|bellmanOptOpReal M v s - bellmanOptOpReal Mhat v s| / w s)

/-- Definitional expansion of `bellmanOptMismatchEReal`. -/
theorem bellmanOptMismatchEReal_def (M Mhat : MDP S A) (w : S → ℝ) (v : S → ℝ) :
    bellmanOptMismatchEReal M Mhat w v =
      ⨆ s : S,
        if bellmanOptOpEReal M v s = ⊤ ∨ bellmanOptOpEReal M v s = ⊥ ∨
            bellmanOptOpEReal Mhat v s = ⊤ ∨ bellmanOptOpEReal Mhat v s = ⊥ ∨ w s ≤ 0
        then ⊤
        else ENNReal.ofReal (|bellmanOptOpReal M v s - bellmanOptOpReal Mhat v s| / w s) :=
  (rfl)

/-- Pointwise weighted bound from `bellmanOptMismatchEReal` whenever it is finite and `w ≥ 1`. -/
theorem abs_bellmanOptOpReal_sub_le_bellmanOptMismatchEReal_mul (M Mhat : MDP S A)
    {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {v : S → ℝ}
    (hfin : bellmanOptMismatchEReal M Mhat w v ≠ ⊤) (s : S) :
    |bellmanOptOpReal M v s - bellmanOptOpReal Mhat v s| ≤
      (bellmanOptMismatchEReal M Mhat w v).toReal * w s := by
  have hle := le_iSup (fun s' ↦
    if bellmanOptOpEReal M v s' = ⊤ ∨ bellmanOptOpEReal M v s' = ⊥ ∨
      bellmanOptOpEReal Mhat v s' = ⊤ ∨ bellmanOptOpEReal Mhat v s' = ⊥ ∨ w s' ≤ 0
    then ⊤
    else ENNReal.ofReal (|bellmanOptOpReal M v s' - bellmanOptOpReal Mhat v s'| / w s')) s
  rw [← bellmanOptMismatchEReal_def] at hle
  split_ifs at hle with hcond
  · exact absurd (top_unique hle) hfin
  · have hws : 0 < w s := zero_lt_one.trans_le (hw s)
    have hle_real : |bellmanOptOpReal M v s - bellmanOptOpReal Mhat v s| / w s ≤
        (bellmanOptMismatchEReal M Mhat w v).toReal := by
      rw [← ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hws.le)]
      exact ENNReal.toReal_mono hfin hle
    exact (div_le_iff₀ hws).mp hle_real

omit [MeasurableSpace S] in
private theorem ofReal_norm_eq_iSup {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (f : WeightedSupFun S w) :
    ENNReal.ofReal ‖f‖ = ⨆ s : S, ENNReal.ofReal (|f s| / w s) := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  apply le_antisymm
  · rw [ENNReal.ofReal_le_iff_le_toReal]
    · by_cases hne : (⨆ s : S, ENNReal.ofReal (|f s| / w s)) = ⊤
      · exfalso
        have hbd : (⨆ s : S, ENNReal.ofReal (|f s| / w s)) ≤ ENNReal.ofReal ‖f‖ :=
          iSup_le fun s ↦ ENNReal.ofReal_le_ofReal (WeightedSupFun.abs_div_weight_le_norm f s)
        exact ENNReal.ofReal_ne_top (top_unique (hne ▸ hbd))
      · refine (WeightedSupFun.norm_le_iff ENNReal.toReal_nonneg).mpr fun s ↦ ?_
        have hws : 0 < w s := zero_lt_one.trans_le (hw s)
        refine (div_le_iff₀ hws).mp ?_
        rw [← ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hws.le)]
        exact ENNReal.toReal_mono hne (le_iSup (fun s' ↦ ENNReal.ofReal (|f s'| / w s')) s)
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (iSup_le fun s ↦ ENNReal.ofReal_le_ofReal (WeightedSupFun.abs_div_weight_le_norm f s))
  · exact iSup_le fun s ↦ ENNReal.ofReal_le_ofReal (WeightedSupFun.abs_div_weight_le_norm f s)

/-- Identification of `bellmanOptMismatchEReal` with `ENNReal.ofReal (bellmanMismatchOpt ...)`
when `v` belongs to both `valueSet M w` and `valueSet Mhat w`. -/
theorem bellmanOptMismatchEReal_eq_ofReal_bellmanMismatchOpt (M Mhat : MDP S A) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (hDP : AssmDPSolvable M Mhat w) (v : WeightedSupFun S w)
    (hv : v ∈ valueSet M w) (hvhat : v ∈ valueSet Mhat w) :
    bellmanOptMismatchEReal M Mhat w v =
      ENNReal.ofReal (bellmanMismatchOpt M Mhat hDP v hv hvhat) := by
  rw [bellmanMismatchOpt_def, ofReal_norm_eq_iSup hw, bellmanOptMismatchEReal_def]
  congr 1
  funext s
  have h1 : bellmanOptOpEReal M v s ≠ ⊤ := hDP.origDP.opt_ne_top v hv s
  have h2 : bellmanOptOpEReal M v s ≠ ⊥ :=
    bellmanOptOpEReal_ne_bot_of_bddBelow M (mem_valueSet_iff.mp hv).2 s
  have h3 : bellmanOptOpEReal Mhat v s ≠ ⊤ := hDP.hatDP.opt_ne_top v hvhat s
  have h4 : bellmanOptOpEReal Mhat v s ≠ ⊥ :=
    bellmanOptOpEReal_ne_bot_of_bddBelow Mhat (mem_valueSet_iff.mp hvhat).2 s
  have h5 : ¬ w s ≤ 0 := not_le.mpr (zero_lt_one.trans_le (hw s))
  simp [h1, h2, h3, h4, h5, WeightedSupFun.coe_sub]

/-- Bridge lemma: if `μ` is `(κ₁, w)`-stable and one-step greedy for `M` at `v`, and `μhat` is
`(κ₂, w)`-stable and one-step greedy for `Mhat` at `v`, then `bellmanOptMismatchEReal M Mhat w v`
equals `ENNReal.ofReal (bellmanMismatchPair M Mhat hw hμ hμhat v hv)`. -/
theorem bellmanOptMismatchEReal_eq_ofReal_pair_of_greedy (M Mhat : MDP S A) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} {μ μhat : Kernel S A} [IsMarkovKernel μ]
    [IsMarkovKernel μhat] (hμ : IsPolicyStable M κ w μ)
    (hμhat : IsPolicyStable Mhat κhat w μhat) {v : WeightedSupFun S w} (hv : Measurable v)
    (hgr : μ ∈ greedySet M v) (hgrhat : μhat ∈ greedySet Mhat v) :
    bellmanOptMismatchEReal M Mhat w v =
      ENNReal.ofReal (bellmanMismatchPair M Mhat hw hμ hμhat v hv) := by
  rw [bellmanMismatchPair_def, ofReal_norm_eq_iSup hw, bellmanOptMismatchEReal_def]
  congr 1
  funext s
  have hint1 := integrable_of_measurable_weightedSupFun (hμ.integrable_weight s) hv
  have hint2 := integrable_of_measurable_weightedSupFun (hμhat.integrable_weight s) hv
  have heq1 : bellmanOptOpEReal M v s = (bellmanOpReal M μ v s : EReal) := by
    rw [← (mem_greedySet_iff.mp hgr).2 s,
      bellmanOpEReal_eq_coe_real M μ (hμ.integrable_cost s) hint1]
  have heq2 : bellmanOptOpEReal Mhat v s = (bellmanOpReal Mhat μhat v s : EReal) := by
    rw [← (mem_greedySet_iff.mp hgrhat).2 s,
      bellmanOpEReal_eq_coe_real Mhat μhat (hμhat.integrable_cost s) hint2]
  have h5 : ¬ w s ≤ 0 := not_le.mpr (zero_lt_one.trans_le (hw s))
  simp [h5, WeightedSupFun.coe_sub, bellmanOptOpReal_def, heq1, heq2]

/-- Bridge lemma at `\hat V^\star` (`ass:N1`): without assuming `M.cMin = Mhat.cMin`, any
`μstar ∈ G(\hat V^\star) ∩ Π_S(κ, w)` and `πhatstar ∈ \hat G(\hat V^\star) ∩ \hat Π_S(κ, w)`
give `bellmanOptMismatchEReal M Mhat w hDP.hatOptVal =
ENNReal.ofReal (D^{μstar, πhatstar} \hat V^\star)`. -/
theorem bellmanOptMismatchEReal_hatOptVal_eq (M Mhat : MDP S A) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (hDP : AssmDPSolvable M Mhat w) {κ κhat : ℝ}
    {μstar πhatstar : Kernel S A} [IsMarkovKernel μstar] [IsMarkovKernel πhatstar]
    (hμ : μstar ∈ greedySet M hDP.hatOptVal) (hμ_st : IsPolicyStable M κ w μstar)
    (hπhat : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_st : IsPolicyStable Mhat κhat w πhatstar) :
    bellmanOptMismatchEReal M Mhat w hDP.hatOptVal =
      ENNReal.ofReal (bellmanMismatchPair M Mhat hw hμ_st hπhat_st hDP.hatOptVal
        (mem_valueSet_iff.mp hDP.hatOptVal_mem).1) :=
  bellmanOptMismatchEReal_eq_ofReal_pair_of_greedy M Mhat hw hμ_st hπhat_st
    (mem_valueSet_iff.mp hDP.hatOptVal_mem).1 hμ hπhat

/-- Bridge lemma at `V^\star` (`ass:N2`): without assuming `M.cMin = Mhat.cMin`, any
`πstar ∈ G(V^\star) ∩ Π_S(κ, w)` and `μhatstar ∈ \hat G(V^\star) ∩ \hat Π_S(κ, w)` give
`bellmanOptMismatchEReal M Mhat w hDP.origOptVal =
ENNReal.ofReal (D^{πstar, μhatstar} V^\star)`. -/
theorem bellmanOptMismatchEReal_origOptVal_eq (M Mhat : MDP S A) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (hDP : AssmDPSolvable M Mhat w) {κ κhat : ℝ}
    {πstar μhatstar : Kernel S A} [IsMarkovKernel πstar] [IsMarkovKernel μhatstar]
    (hπ : πstar ∈ greedySet M hDP.origOptVal) (hπ_st : IsPolicyStable M κ w πstar)
    (hμhat : μhatstar ∈ greedySet Mhat hDP.origOptVal)
    (hμhat_st : IsPolicyStable Mhat κhat w μhatstar) :
    bellmanOptMismatchEReal M Mhat w hDP.origOptVal =
      ENNReal.ofReal (bellmanMismatchPair M Mhat hw hπ_st hμhat_st hDP.origOptVal
        (mem_valueSet_iff.mp hDP.origOptVal_mem).1) :=
  bellmanOptMismatchEReal_eq_ofReal_pair_of_greedy M Mhat hw hπ_st hμhat_st
    (mem_valueSet_iff.mp hDP.origOptVal_mem).1 hπ hμhat

end AssumptionsAndMismatch

end Papers.arxiv_2402_08813

end
