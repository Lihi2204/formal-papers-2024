module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Boufelja Y., Anthony Quinn, Robert
   Shorten, "Randomized Transport Plans via Hierarchical Fully Probabilistic Design",
   arXiv:2408.02701 (v2), https://arxiv.org/abs/2408.02701. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2408_02701.BaseFpdOt
public import Papers.arxiv_2408_02701.Defs
public import Papers.arxiv_2408_02701.ParametricSimplex
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.Moments.Pi

/-!
# Diversity Index, Eligible Contracts, and Contract-Cost Markov Bounds

Algorithmic fairness and diversity theory for randomized transport plans in Hierarchical Fully
Probabilistic Design for Optimal Transport (`arXiv:2408.02701v2`), formalized on
`ProbabilityMeasure (Fin m × Fin n)`, `InformationTheory.shannonEntropyReal`,
`TauCeti.transportCost`, and `openCornerSimplex` under standard Lean axioms.

## Main declarations

* `planPerplexity`, `diversityIndex`, `simplexToMeasure`, `simplexPlanEntropy`,
  `parametricDiversityIndex`, `condSourcePlan`: per-plan perplexity, hyperprior 1-diversity
  index, discrete coordinate bridge, `[1, m * n]` bounds, Dirac/uniform characterizations,
  Jensen inequality, and `[1, m]` conditional worker perplexity bounds.
* `contractActivationProb`, `eligibleContracts`, `simplexContractActivationProb`,
  `simplexEligibleContracts`, `empiricalActivationFreq`: contract activation probabilities,
  eligible contracts, asymptotic marginal-uncertainty regimes, uniform-hyperprior symmetry and
  universal eligibility, deterministic `⌊1 / υ⌋₊` sparsity, and `O(1 / (4 N))` MSE convergence.
* `contractMarginalCost`, `discreteKantorovichCost`,
  `sum_contractMarginalCost_eq_discreteKantorovichCost`,
  `contractMarginalCost_le_discreteKantorovichCost`,
  `markov_contractMarginalCost_ge_discreteKantorovichCost`: random marginal contract cost,
  Kantorovich cost decomposition, optimal-coupling dominance, and the Markov tail bound.

## Source correspondence

Read against `main.tex` (`arXiv:2408.02701v2`):
* `\label{simulations}`,
  `\label{def:fairness_def1}` (lines 884–982): `planPerplexity`, `diversityIndex`,
  `simplexPlanEntropy`, `parametricDiversityIndex`, `condSourcePlan`, and associated bounds.
* `\label{sec:marketmatching}`, `\label{def:fairness_def2}`
  (lines 983–1041): `contractActivationProb`, `eligibleContracts`, `simplexEligibleContracts`,
  `eligibleContracts_gibbsHyperprior_zero`, `simplexContractActivationProb_uniform_eq`,
  `simplexEligibleContracts_uniform_eq_univ_iff`, `exists_isCoupling_of_mem_eligibleContracts`,
  `tendsto_gibbsHyperprior_activation_isCoupling`, `card_eligibleContracts_dirac_le`, and
  `empiricalActivationFreq` moments/concentration.
* `\label{remark:randomness}`, `\label{eq:markov}` (lines 1043–1071):
  `contractMarginalCost`, `discreteKantorovichCost`, optimal-coupling bounds, and Markov bound.

## Formalization Notes

* In `\label{eq:assymetric_burden_ot}` (`main.tex` line 1057), for any optimal coupling
  `π^o ∈ Π(μ₀, ν₀)` under nonnegative `C`, the marginal contract costs sum to `KD_2^2(μ₀, ν₀)`,
  so `c_{i,j}(π^o) ≤ KD_2^2(μ₀, ν₀)` (`contractMarginalCost_le_discreteKantorovichCost`). Under
  randomized HFPD-OT draws with relaxed marginals, `c_{i₀, j₀}(π) > KD_2^2(μ₀, ν₀)` is
  satisfiable (`exists_contractMarginalCost_gt_discreteKantorovichCost`) and `\label{eq:markov}`
  holds verbatim (`markov_contractMarginalCost_ge_discreteKantorovichCost`).
-/

public section
noncomputable section

namespace Papers.arxiv_2408_02701

open MeasureTheory InformationTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### 1. Perplexity, 1-diversity index, parametric coordinate bridge, and agent diversity -/

private theorem measurable_real_singleton {m n : ℕ} (ij : Fin m × Fin n) :
    Measurable (fun π : ProbabilityMeasure (Fin m × Fin n) ↦
      (π : Measure (Fin m × Fin n)).real {ij}) := by
  have hm := evalPlanKernel.measurable_coe (measurableSet_singleton ij)
  simpa only [Measure.real_def, evalPlanKernel_apply] using hm.ennreal_toReal

private theorem measurable_shannonEntropyReal_coe {m n : ℕ} :
    Measurable (fun π : ProbabilityMeasure (Fin m × Fin n) ↦
      shannonEntropyReal (π : Measure (Fin m × Fin n))) := by
  have heq : (fun π : ProbabilityMeasure (Fin m × Fin n) ↦
      shannonEntropyReal (π : Measure (Fin m × Fin n))) =
      fun π : ProbabilityMeasure (Fin m × Fin n) ↦
        ∑ z : Fin m × Fin n, Real.negMulLog ((π : Measure (Fin m × Fin n)).real {z}) :=
    funext fun π ↦ shannonEntropyReal_def (π : Measure (Fin m × Fin n))
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun z _ ↦
    Real.continuous_negMulLog.measurable.comp (measurable_real_singleton z)

/-- Per-plan perplexity `exp(H(π))` of `π : ProbabilityMeasure (Fin m × Fin n)`. -/
def planPerplexity {m n : ℕ} (π : ProbabilityMeasure (Fin m × Fin n)) : ℝ :=
  Real.exp (shannonEntropyReal (π : Measure (Fin m × Fin n)))
theorem planPerplexity_def {m n : ℕ} (π : ProbabilityMeasure (Fin m × Fin n)) :
    planPerplexity π = Real.exp (shannonEntropyReal (π : Measure (Fin m × Fin n))) := by rfl

/-- Measurability of `planPerplexity` on `ProbabilityMeasure (Fin m × Fin n)`. -/
@[fun_prop] theorem measurable_planPerplexity {m n : ℕ} :
    Measurable (planPerplexity (m := m) (n := n)) :=
  Real.continuous_exp.measurable.comp measurable_shannonEntropyReal_coe

/-- Hyperprior 1-diversity index `D(S) = E_S[exp(H(π))]` over random transport plans. -/
def diversityIndex {m n : ℕ} (S : Measure (ProbabilityMeasure (Fin m × Fin n))) : ℝ :=
  ∫ π, planPerplexity π ∂S
theorem diversityIndex_def {m n : ℕ} (S : Measure (ProbabilityMeasure (Fin m × Fin n))) :
    diversityIndex S = ∫ π, planPerplexity π ∂S := by rfl

/-- Sharp perplexity bounds `1 ≤ planPerplexity π ≤ m * n` on `Fin m × Fin n`. -/
theorem planPerplexity_bounds {m n : ℕ} [NeZero m] [NeZero n]
    (π : ProbabilityMeasure (Fin m × Fin n)) :
    1 ≤ planPerplexity π ∧ planPerplexity π ≤ (m * n : ℝ) := by
  rw [planPerplexity_def]
  refine ⟨Real.one_le_exp (shannonEntropyReal_nonneg (π : Measure (Fin m × Fin n))), ?_⟩
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hle := shannonEntropyReal_le_log_card (π : Measure (Fin m × Fin n))
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at hle
  exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log (mul_pos hm hn))

/-- Minimum perplexity `planPerplexity π = 1` holds iff `π` is a Dirac point mass. -/
theorem planPerplexity_eq_one_iff {m n : ℕ} (π : ProbabilityMeasure (Fin m × Fin n)) :
    planPerplexity π = 1 ↔ ∃ z : Fin m × Fin n, (π : Measure (Fin m × Fin n)) = Measure.dirac z :=
  by rw [planPerplexity_def, Real.exp_eq_one_iff, shannonEntropyReal_eq_zero_iff]

/-- Maximum perplexity `planPerplexity π = m * n` holds iff `π` is uniform on `Fin m × Fin n`. -/
theorem planPerplexity_eq_mul_iff {m n : ℕ} [NeZero m] [NeZero n]
    (π : ProbabilityMeasure (Fin m × Fin n)) :
    planPerplexity π = (m * n : ℝ) ↔
      ∀ z : Fin m × Fin n, (π : Measure (Fin m × Fin n)) {z} = (m * n : ℝ≥0∞)⁻¹ := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [planPerplexity_def, ← Real.exp_log (mul_pos hm hn), Real.exp_injective.eq_iff]
  have hcard : (Fintype.card (Fin m × Fin n) : ℝ) = (m : ℝ) * (n : ℝ) := by
    simp [Fintype.card_prod]
  have hcard_enn : (Fintype.card (Fin m × Fin n) : ℝ≥0∞) = (m : ℝ≥0∞) * (n : ℝ≥0∞) := by
    simp [Fintype.card_prod]
  rw [← hcard, shannonEntropyReal_eq_log_card_iff, hcard_enn]

/-- On any finite hyperprior `S`, `shannonEntropyReal` is integrable. -/
theorem integrable_shannonEntropyReal_coe {m n : ℕ}
    (S : Measure (ProbabilityMeasure (Fin m × Fin n))) [IsFiniteMeasure S] :
    Integrable (fun π : ProbabilityMeasure (Fin m × Fin n) ↦
      shannonEntropyReal (π : Measure (Fin m × Fin n))) S := by
  refine Integrable.of_bound measurable_shannonEntropyReal_coe.aestronglyMeasurable
    (Real.log (Fintype.card (Fin m × Fin n))) (Eventually.of_forall fun π ↦ ?_)
  rw [Real.norm_of_nonneg (shannonEntropyReal_nonneg (π : Measure (Fin m × Fin n)))]
  exact shannonEntropyReal_le_log_card (π : Measure (Fin m × Fin n))

/-- On any finite hyperprior `S`, `planPerplexity` is integrable. -/
theorem integrable_planPerplexity {m n : ℕ} [NeZero m] [NeZero n]
    (S : Measure (ProbabilityMeasure (Fin m × Fin n))) [IsFiniteMeasure S] :
    Integrable (planPerplexity (m := m) (n := n)) S := by
  refine Integrable.of_bound measurable_planPerplexity.aestronglyMeasurable (m * n : ℝ)
    (Eventually.of_forall fun π ↦ ?_)
  have hb := planPerplexity_bounds π
  rw [Real.norm_of_nonneg (zero_le_one.trans hb.1)]; exact hb.2

/-- For any probability hyperprior `S`, the 1-diversity index lies in `[1, m * n]`. -/
theorem diversityIndex_bounds {m n : ℕ} [NeZero m] [NeZero n]
    (S : Measure (ProbabilityMeasure (Fin m × Fin n))) [IsProbabilityMeasure S] :
    1 ≤ diversityIndex S ∧ diversityIndex S ≤ (m * n : ℝ) := by
  rw [diversityIndex_def]; have hint := integrable_planPerplexity S
  exact ⟨(by simp : (1 : ℝ) = ∫ _, (1 : ℝ) ∂S).trans_le
      (integral_mono (integrable_const _) hint fun π ↦ (planPerplexity_bounds π).1),
    (integral_mono hint (integrable_const _) fun π ↦ (planPerplexity_bounds π).2).trans_eq
      (by simp)⟩

/-- Evaluating `diversityIndex` at `Measure.dirac π₀` recovers `planPerplexity π₀`. -/
@[simp] theorem diversityIndex_dirac {m n : ℕ} (π₀ : ProbabilityMeasure (Fin m × Fin n)) :
    diversityIndex (Measure.dirac π₀) = planPerplexity π₀ := by
  rw [diversityIndex_def]
  exact integral_dirac' planPerplexity π₀ measurable_planPerplexity.stronglyMeasurable

/-- Jensen comparison `exp(E_S[H(π)]) ≤ diversityIndex S` for any probability hyperprior `S`. -/
theorem exp_integral_shannonEntropyReal_le_diversityIndex {m n : ℕ} [NeZero m] [NeZero n]
    (S : Measure (ProbabilityMeasure (Fin m × Fin n))) [IsProbabilityMeasure S] :
    Real.exp (∫ π, shannonEntropyReal (π : Measure (Fin m × Fin n)) ∂S) ≤ diversityIndex S := by
  rw [diversityIndex_def]
  exact ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) (integrable_shannonEntropyReal_coe S)
    (integrable_planPerplexity S)

/-- Discrete measure associated with a weight function `p : α → ℝ`. -/
def simplexToMeasure {α : Type*} [MeasurableSpace α] (p : α → ℝ) : Measure α :=
  Measure.sum (fun z : α ↦ ENNReal.ofReal (p z) • Measure.dirac z)
theorem simplexToMeasure_def {α : Type*} [MeasurableSpace α] (p : α → ℝ) :
    simplexToMeasure p = Measure.sum (fun z : α ↦ ENNReal.ofReal (p z) • Measure.dirac z) := by
  rfl

/-- Real singleton mass `(simplexToMeasure p).real {z}` equals `p z` whenever `0 ≤ p z`. -/
@[simp] theorem simplexToMeasure_real_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : α → ℝ} {z : α} (hpz : 0 ≤ p z) :
    (simplexToMeasure p).real {z} = p z := by
  classical
  cases nonempty_fintype α
  have happ : simplexToMeasure p {z} = ENNReal.ofReal (p z) := by
    rw [simplexToMeasure_def, Measure.sum_apply_of_countable, tsum_fintype]
    simp [Measure.dirac_apply' _ (measurableSet_singleton z), Set.indicator_apply]
  rw [Measure.real_def, happ, ENNReal.toReal_ofReal hpz]

/-- Whenever `p ∈ openStdSimplex α`, `simplexToMeasure p` is a probability measure on `α`. -/
theorem isProbabilityMeasure_simplexToMeasure {α : Type*} [Finite α] [MeasurableSpace α]
    {p : α → ℝ} (hp : p ∈ openStdSimplex α) : IsProbabilityMeasure (simplexToMeasure p) := by
  cases nonempty_fintype α
  obtain ⟨hpos, hsum⟩ := mem_openStdSimplex_iff.mp hp
  refine ⟨?_⟩
  rw [simplexToMeasure_def, Measure.sum_apply_of_countable, tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ (hpos z).le, hsum, ENNReal.ofReal_one]

/-- Shannon entropy `-∑_{i=1}^m ∑_{j=1}^n p_{i,j} log p_{i,j}` of a matrix plan `p`. -/
def simplexPlanEntropy {m n : ℕ} (p : Fin m × Fin n → ℝ) : ℝ :=
  -∑ i : Fin m, ∑ j : Fin n, p (i, j) * Real.log (p (i, j))
theorem simplexPlanEntropy_def {m n : ℕ} (p : Fin m × Fin n → ℝ) :
    simplexPlanEntropy p = -∑ i : Fin m, ∑ j : Fin n, p (i, j) * Real.log (p (i, j)) := by rfl

/-- Coordinate entropy `simplexPlanEntropy p` equals `∑ q, Real.negMulLog (p q)`. -/
theorem simplexPlanEntropy_eq_sum_negMulLog {m n : ℕ} (p : Fin m × Fin n → ℝ) :
    simplexPlanEntropy p = ∑ q : Fin m × Fin n, Real.negMulLog (p q) := by
  rw [simplexPlanEntropy_def, ← Fintype.sum_prod_type (fun q ↦ p q * Real.log (p q)),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [Real.negMulLog, neg_mul]

/-- For `0 ≤ p`, `simplexPlanEntropy p` equals `shannonEntropyReal (simplexToMeasure p)`. -/
theorem shannonEntropyReal_simplexToMeasure {m n : ℕ} {p : Fin m × Fin n → ℝ}
    (hp : ∀ q, 0 ≤ p q) : shannonEntropyReal (simplexToMeasure p) = simplexPlanEntropy p := by
  rw [shannonEntropyReal_def, simplexPlanEntropy_eq_sum_negMulLog]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [simplexToMeasure_real_singleton (hp q)]

/-- Parametric 1-diversity index integrating `exp(H(cornerToPlan u))` against `S_dens`. -/
def parametricDiversityIndex {m n : ℕ} [NeZero m] [NeZero n]
    (S_dens : (Fin (m * n - 1) → ℝ) → ℝ) : ℝ :=
  ∫ u in openCornerSimplex (m * n - 1), Real.exp (simplexPlanEntropy (cornerToPlan u)) * S_dens u
theorem parametricDiversityIndex_def {m n : ℕ} [NeZero m] [NeZero n]
    (S_dens : (Fin (m * n - 1) → ℝ) → ℝ) : parametricDiversityIndex S_dens =
      ∫ u in openCornerSimplex (m * n - 1),
        Real.exp (simplexPlanEntropy (cornerToPlan u)) * S_dens u := by rfl

/-- On `openStdSimplex (Fin m × Fin n)`, `exp(simplexPlanEntropy p)` lies in `[1, m * n]`. -/
theorem exp_simplexPlanEntropy_bounds {m n : ℕ} [NeZero m] [NeZero n]
    {p : Fin m × Fin n → ℝ} (hp : p ∈ openStdSimplex (Fin m × Fin n)) :
    1 ≤ Real.exp (simplexPlanEntropy p) ∧ Real.exp (simplexPlanEntropy p) ≤ (m * n : ℝ) := by
  let π : ProbabilityMeasure (Fin m × Fin n) :=
    ⟨simplexToMeasure p, isProbabilityMeasure_simplexToMeasure hp⟩
  have heq : Real.exp (simplexPlanEntropy p) = planPerplexity π := by
    rw [planPerplexity_def, ProbabilityMeasure.coe_mk,
      shannonEntropyReal_simplexToMeasure fun q ↦ ((mem_openStdSimplex_iff.mp hp).1 q).le]
  exact heq ▸ planPerplexity_bounds π

/-- Any nonnegative probability density `S_dens` on `openCornerSimplex (m * n - 1)` satisfies
`parametricDiversityIndex S_dens ∈ [1, m * n]`. -/
theorem parametricDiversityIndex_bounds {m n : ℕ} [NeZero m] [NeZero n]
    {S_dens : (Fin (m * n - 1) → ℝ) → ℝ}
    (hint : IntegrableOn S_dens (openCornerSimplex (m * n - 1)) volume)
    (hnn : ∀ u ∈ openCornerSimplex (m * n - 1), 0 ≤ S_dens u)
    (hmass : ∫ u in openCornerSimplex (m * n - 1), S_dens u = 1) :
    1 ≤ parametricDiversityIndex S_dens ∧ parametricDiversityIndex S_dens ≤ (m * n : ℝ) := by
  have hm_set := measurableSet_openCornerSimplex (m * n - 1)
  have hterm : ∀ q : Fin m × Fin n, Continuous (fun u : Fin (m * n - 1) → ℝ ↦
      Real.negMulLog (cornerToPlan (m := m) (n := n) u q)) := fun q ↦
    Real.continuous_negMulLog.comp ((continuous_apply q).comp (continuous_cornerToPlan m n))
  have hcont_ent : Continuous (fun u : Fin (m * n - 1) → ℝ ↦
      Real.exp (simplexPlanEntropy (cornerToPlan (m := m) (n := n) u))) := by
    simp_rw [simplexPlanEntropy_eq_sum_negMulLog]; fun_prop
  have hprod_int :
      IntegrableOn (fun u ↦ Real.exp (simplexPlanEntropy (cornerToPlan u)) * S_dens u)
        (openCornerSimplex (m * n - 1)) volume := by
    refine (hint.const_mul (m * n : ℝ)).mono'
      (hcont_ent.aestronglyMeasurable.mul hint.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' hm_set]; refine Eventually.of_forall fun u hu ↦ ?_
    have hb := exp_simplexPlanEntropy_bounds (cornerToPlan_mem_openStdSimplex_iff.mpr hu)
    rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hb.1) (hnn u hu))]
    exact mul_le_mul_of_nonneg_right hb.2 (hnn u hu)
  rw [parametricDiversityIndex_def]
  have h1 : (1 : ℝ) = ∫ u in openCornerSimplex (m * n - 1), 1 * S_dens u := by simp [hmass]
  exact ⟨h1.trans_le (setIntegral_mono_on (hint.const_mul 1) hprod_int hm_set fun u hu ↦
      mul_le_mul_of_nonneg_right
        (exp_simplexPlanEntropy_bounds (cornerToPlan_mem_openStdSimplex_iff.mpr hu)).1
        (hnn u hu)),
    (setIntegral_mono_on hprod_int (hint.const_mul (m * n : ℝ)) hm_set fun u hu ↦
      mul_le_mul_of_nonneg_right
        (exp_simplexPlanEntropy_bounds (cornerToPlan_mem_openStdSimplex_iff.mpr hu)).2
        (hnn u hu)).trans_eq (by rw [integral_const_mul, hmass, mul_one])⟩

/-- Conditional worker distribution `p(·, j) / colMarginal p j` on `Fin m` for company `j`. -/
def condSourcePlan {m n : ℕ} (p : Fin m × Fin n → ℝ) (j : Fin n) (i : Fin m) : ℝ :=
  p (i, j) / colMarginal p j
theorem condSourcePlan_def {m n : ℕ} (p : Fin m × Fin n → ℝ) (j : Fin n) :
    condSourcePlan p j = fun i ↦ p (i, j) / colMarginal p j := by rfl
@[simp] theorem condSourcePlan_apply {m n : ℕ} (p : Fin m × Fin n → ℝ) (j : Fin n) (i : Fin m) :
    condSourcePlan p j i = p (i, j) / colMarginal p j := by rfl

/-- Conditioning `p ∈ openStdSimplex (Fin m × Fin n)` on `j` yields a plan in `openStdSimplex`. -/
theorem condSourcePlan_mem_openStdSimplex {m n : ℕ} [NeZero m] {p : Fin m × Fin n → ℝ}
    (hp : p ∈ openStdSimplex (Fin m × Fin n)) (j : Fin n) :
    condSourcePlan p j ∈ openStdSimplex (Fin m) := by
  have hcol : 0 < colMarginal p j :=
    (mem_openStdSimplex_iff.mp (colMarginal_mem_openStdSimplex hp)).1 j
  rw [mem_openStdSimplex_iff]
  refine ⟨fun i ↦ div_pos ((mem_openStdSimplex_iff.mp hp).1 (i, j)) hcol, ?_⟩
  simp_rw [condSourcePlan_apply, ← Finset.sum_div, ← colMarginal_apply]; exact div_self hcol.ne'

/-- Conditional worker perplexity for company `j : Fin n` lies in `[1, m]`. -/
theorem exp_condSourcePlan_entropy_bounds {m n : ℕ} [NeZero m] {p : Fin m × Fin n → ℝ}
    (hp : p ∈ openStdSimplex (Fin m × Fin n)) (j : Fin n) :
    1 ≤ Real.exp (∑ i : Fin m, Real.negMulLog (condSourcePlan p j i)) ∧
      Real.exp (∑ i : Fin m, Real.negMulLog (condSourcePlan p j i)) ≤ (m : ℝ) := by
  have hcond := condSourcePlan_mem_openStdSimplex hp j
  let μ : Measure (Fin m) := simplexToMeasure (condSourcePlan p j)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_simplexToMeasure hcond
  have hent : ∑ i : Fin m, Real.negMulLog (condSourcePlan p j i) = shannonEntropyReal μ := by
    rw [shannonEntropyReal_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [simplexToMeasure_real_singleton ((mem_openStdSimplex_iff.mp hcond).1 i).le]
  rw [hent]; refine ⟨Real.one_le_exp (shannonEntropyReal_nonneg μ), ?_⟩
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hle := shannonEntropyReal_le_log_card μ
  rw [Fintype.card_fin] at hle; exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log hm)

/-! ### 2. Eligible contracts, asymptotic regimes, and empirical frequency maps -/

private theorem measurableSet_activeContract {m n : ℕ} (υ : ℝ) (ij : Fin m × Fin n) :
    MeasurableSet {π : ProbabilityMeasure (Fin m × Fin n) |
      υ ≤ (π : Measure (Fin m × Fin n)).real {ij}} :=
  measurable_real_singleton ij measurableSet_Ici

/-- Probability `S.real {π | υ ≤ π_{i,j}}` that contract `ij` carries mass at least `υ`. -/
def contractActivationProb {m n : ℕ} (S : Measure (ProbabilityMeasure (Fin m × Fin n)))
    (υ : ℝ) (ij : Fin m × Fin n) : ℝ :=
  S.real {π : ProbabilityMeasure (Fin m × Fin n) | υ ≤ (π : Measure (Fin m × Fin n)).real {ij}}
theorem contractActivationProb_def {m n : ℕ} (S : Measure (ProbabilityMeasure (Fin m × Fin n)))
    (υ : ℝ) (ij : Fin m × Fin n) : contractActivationProb S υ ij =
      S.real {π : ProbabilityMeasure (Fin m × Fin n) |
        υ ≤ (π : Measure (Fin m × Fin n)).real {ij}} := by rfl

/-- Indicator integral representation `contractActivationProb S υ ij = E_S[1(π_{i,j} ≥ υ)]`. -/
theorem contractActivationProb_eq_integral_indicator {m n : ℕ}
    (S : Measure (ProbabilityMeasure (Fin m × Fin n))) (υ : ℝ) (ij : Fin m × Fin n) :
    contractActivationProb S υ ij = ∫ π, ({π : ProbabilityMeasure (Fin m × Fin n) |
        υ ≤ (π : Measure (Fin m × Fin n)).real {ij}}).indicator (fun _ ↦ (1 : ℝ)) π ∂S := by
  rw [contractActivationProb_def, integral_indicator (measurableSet_activeContract υ ij),
    setIntegral_const, smul_eq_mul, mul_one]

/-- Eligible contracts `Π_E = {ij | 0 < contractActivationProb S υ ij}` under hyperprior `S`. -/
def eligibleContracts {m n : ℕ} (S : Measure (ProbabilityMeasure (Fin m × Fin n)))
    (υ : ℝ) : Set (Fin m × Fin n) := {ij | 0 < contractActivationProb S υ ij}
theorem eligibleContracts_def {m n : ℕ} (S : Measure (ProbabilityMeasure (Fin m × Fin n)))
    (υ : ℝ) : eligibleContracts S υ = {ij | 0 < contractActivationProb S υ ij} := by rfl
@[simp] theorem mem_eligibleContracts_iff {m n : ℕ}
    {S : Measure (ProbabilityMeasure (Fin m × Fin n))} {υ : ℝ} {ij : Fin m × Fin n} :
    ij ∈ eligibleContracts S υ ↔ 0 < contractActivationProb S υ ij := by rfl

/-- Parametric contract activation probability on `openCornerSimplex (m * n - 1)`. -/
def simplexContractActivationProb {m n : ℕ} [NeZero m] [NeZero n]
    (S_dens : (Fin (m * n - 1) → ℝ) → ℝ) (υ : ℝ) (ij : Fin m × Fin n) : ℝ :=
  ∫ u in {u ∈ openCornerSimplex (m * n - 1) | υ ≤ cornerToPlan u ij}, S_dens u
theorem simplexContractActivationProb_def {m n : ℕ} [NeZero m] [NeZero n]
    (S_dens : (Fin (m * n - 1) → ℝ) → ℝ) (υ : ℝ) (ij : Fin m × Fin n) :
    simplexContractActivationProb S_dens υ ij =
      ∫ u in {u ∈ openCornerSimplex (m * n - 1) | υ ≤ cornerToPlan u ij}, S_dens u := by rfl

/-- Parametric eligible contracts `{ij | 0 < simplexContractActivationProb S_dens υ ij}`. -/
def simplexEligibleContracts {m n : ℕ} [NeZero m] [NeZero n]
    (S_dens : (Fin (m * n - 1) → ℝ) → ℝ) (υ : ℝ) : Set (Fin m × Fin n) :=
  {ij | 0 < simplexContractActivationProb S_dens υ ij}
theorem simplexEligibleContracts_def {m n : ℕ} [NeZero m] [NeZero n]
    (S_dens : (Fin (m * n - 1) → ℝ) → ℝ) (υ : ℝ) :
    simplexEligibleContracts S_dens υ = {ij | 0 < simplexContractActivationProb S_dens υ ij} := by
  rfl
@[simp] theorem mem_simplexEligibleContracts_iff {m n : ℕ} [NeZero m] [NeZero n]
    {S_dens : (Fin (m * n - 1) → ℝ) → ℝ} {υ : ℝ} {ij : Fin m × Fin n} :
    ij ∈ simplexEligibleContracts S_dens υ ↔
      0 < simplexContractActivationProb S_dens υ ij := by rfl

/-- Unbounded marginal uncertainty (`lam = 0`): activation probabilities reduce to
`normalizedAdaptedHyperprior S_I π_I`. -/
theorem contractActivationProb_gibbsHyperprior_zero {m n : ℕ}
    {S_I : Measure (ProbabilityMeasure (Fin m × Fin n))} [IsFiniteMeasure S_I]
    {π_I : Measure (Fin m × Fin n)} [IsFiniteMeasure π_I] {μ₀ : Measure (Fin m)}
    {ν₀ : Measure (Fin n)} (hZ : 0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ 0)
    (υ : ℝ) (ij : Fin m × Fin n) :
    contractActivationProb (gibbsHyperprior S_I π_I μ₀ ν₀ 0) υ ij =
      contractActivationProb (normalizedAdaptedHyperprior S_I π_I) υ ij := by
  rw [gibbsHyperprior_zero_eq_normalizedAdaptedHyperprior hZ]

/-- Unbounded marginal uncertainty (`lam = 0`): `eligibleContracts` reduces to
`normalizedAdaptedHyperprior S_I π_I`. -/
theorem eligibleContracts_gibbsHyperprior_zero {m n : ℕ}
    {S_I : Measure (ProbabilityMeasure (Fin m × Fin n))} [IsFiniteMeasure S_I]
    {π_I : Measure (Fin m × Fin n)} [IsFiniteMeasure π_I] {μ₀ : Measure (Fin m)}
    {ν₀ : Measure (Fin n)} (hZ : 0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ 0) (υ : ℝ) :
    eligibleContracts (gibbsHyperprior S_I π_I μ₀ ν₀ 0) υ =
      eligibleContracts (normalizedAdaptedHyperprior S_I π_I) υ := by
  rw [gibbsHyperprior_zero_eq_normalizedAdaptedHyperprior hZ]

private theorem volume_activeCornerSlice_eq {q : ℕ} (υ : ℝ) (a b : Fin (q + 1)) :
    volume {u ∈ openCornerSimplex q | υ ≤ cornerToSimplex u a} =
      volume {u ∈ openCornerSimplex q | υ ≤ cornerToSimplex u b} := by
  suffices h0 : ∀ {r : ℕ} (k : Fin (1 + r + 1)),
      volume {u ∈ openCornerSimplex (1 + r) | υ ≤ cornerToSimplex u k} =
        volume {u ∈ openCornerSimplex (1 + r) | υ ≤ cornerToSimplex u (Fin.castSucc 0)} by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      exact congrArg (fun x ↦ volume {u ∈ openCornerSimplex 0 | υ ≤ cornerToSimplex u x})
        (Subsingleton.elim a b)
    · obtain ⟨r, rfl⟩ : ∃ r, q = 1 + r := ⟨q - 1, (Nat.add_sub_of_le hq).symm⟩
      exact (h0 a).trans (h0 b).symm
  intro r k; induction k using Fin.lastCases with
  | cast idx =>
    classical
    let σ : Equiv.Perm (Fin (1 + r)) := Equiv.swap 0 idx
    let Φ := MeasurableEquiv.piCongrLeft (fun _ : Fin (1 + r) ↦ ℝ) σ
    have hmp : MeasurePreserving Φ volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin (1 + r) ↦ ℝ) σ
    have hm0 : MeasurableSet
        {w ∈ openCornerSimplex (1 + r) | υ ≤ cornerToSimplex w (Fin.castSucc 0)} :=
      (measurableSet_openCornerSimplex (1 + r)).inter
        (((continuous_apply _).comp (continuous_cornerToSimplex _)).measurable measurableSet_Ici)
    rw [← hmp.measure_preimage hm0.nullMeasurableSet]; congr 1; ext u
    have hΦ_apply : ∀ j : Fin (1 + r), Φ u j = u (σ j) := fun j ↦ by
      change Equiv.piCongrLeft (fun _ : Fin (1 + r) ↦ ℝ) σ u j = u (σ j)
      conv_lhs => rw [← σ.apply_symm_apply j, Equiv.piCongrLeft_apply_apply]
      rw [Equiv.symm_swap]
    have hmem : Φ u ∈ openCornerSimplex (1 + r) ↔ u ∈ openCornerSimplex (1 + r) := by
      simp only [mem_openCornerSimplex_iff, hΦ_apply, Equiv.sum_comp σ u]
      exact and_congr_left fun _ ↦
        ⟨fun h j ↦ by simpa [σ, Equiv.swap_apply_self] using h (σ j), fun h j ↦ h (σ j)⟩
    have hval :
        cornerToSimplex (Φ u) (Fin.castSucc 0) = cornerToSimplex u (Fin.castSucc idx) := by
      rw [cornerToSimplex_castSucc, cornerToSimplex_castSucc, hΦ_apply, Equiv.swap_apply_left]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmem, hval]
  | last =>
    let e1 : (Fin 1 → ℝ) × (Fin r → ℝ) ≃ᵐ (Fin (1 + r) → ℝ) :=
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1 ⊕ Fin r ↦ ℝ)).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (1 + r) ↦ ℝ) finSumFinEquiv)
    let Ψ : ℝ × (Fin r → ℝ) ≃ᵐ (Fin (1 + r) → ℝ) :=
      ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm.prodCongr (MeasurableEquiv.refl _)).trans e1
    have hΨ_mp : MeasurePreserving Ψ (volume.prod volume) volume :=
      (((volume_measurePreserving_piCongrLeft (fun _ : Fin (1 + r) ↦ ℝ) finSumFinEquiv).comp
        (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 1 ⊕ Fin r ↦ ℝ))).comp
        ((volume_preserving_funUnique (Fin 1) ℝ).symm.prod (MeasurePreserving.id volume)))
    have hΨ_apply : ∀ p : ℝ × (Fin r → ℝ), Ψ p = consFirstCoord p.1 p.2 := fun p ↦ by
      ext j; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective j
      simp only [Ψ, e1, consFirstCoord_def, MeasurableEquiv.trans_apply,
        MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
      cases x <;> simp <;> rfl
    let S_last := {u ∈ openCornerSimplex (1 + r) | υ ≤ cornerToSimplex u (Fin.last (1 + r))}
    let S_zero := {u ∈ openCornerSimplex (1 + r) | υ ≤ cornerToSimplex u (Fin.castSucc 0)}
    have hm_last : MeasurableSet S_last := (measurableSet_openCornerSimplex (1 + r)).inter
      (((continuous_apply _).comp (continuous_cornerToSimplex _)).measurable measurableSet_Ici)
    have hm_zero : MeasurableSet S_zero := (measurableSet_openCornerSimplex (1 + r)).inter
      (((continuous_apply _).comp (continuous_cornerToSimplex _)).measurable measurableSet_Ici)
    rw [← hΨ_mp.measure_preimage hm_last.nullMeasurableSet,
      ← hΨ_mp.measure_preimage hm_zero.nullMeasurableSet,
      Measure.prod_apply_symm (Ψ.measurable hm_last),
      Measure.prod_apply_symm (Ψ.measurable hm_zero)]
    refine lintegral_congr fun u₀ ↦ ?_
    let c : ℝ := 1 - ∑ j : Fin r, u₀ j
    have hmeas_zero_u₀ : MeasurableSet ((fun t : ℝ ↦ (t, u₀)) ⁻¹' (Ψ ⁻¹' S_zero)) :=
      (continuous_id.prodMk continuous_const).measurable (Ψ.measurable hm_zero)
    rw [← (Measure.measurePreserving_sub_left (volume : Measure ℝ) c).measure_preimage
      hmeas_zero_u₀.nullMeasurableSet]; congr 1; ext t
    simp only [Set.mem_preimage, hΨ_apply]
    have hlast : cornerToSimplex (consFirstCoord t u₀) (Fin.last (1 + r)) = c - t := by
      rw [cornerToSimplex_last, consFirstCoord_def, Fin.sum_univ_add, Fin.sum_univ_one]
      simp only [Fin.append_left, Fin.append_right, c]; ring
    have hzero : cornerToSimplex (consFirstCoord (c - t) u₀) (Fin.castSucc 0) = c - t := by
      rw [cornerToSimplex_castSucc, consFirstCoord_def]
      exact Fin.append_left (fun _ : Fin 1 ↦ c - t) u₀ 0
    by_cases hu₀ : u₀ ∈ openCornerSimplex r
    · simp only [S_last, S_zero, Set.mem_ofPred_eq,
        consFirstCoord_mem_openCornerSimplex_iff_mem_Ioo hu₀, Set.mem_Ioo, hlast, hzero, c]
      exact and_congr_left fun _ ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    · have hnot : ∀ s : ℝ, consFirstCoord s u₀ ∉ openCornerSimplex (1 + r) := fun s hm ↦ by
        rw [consFirstCoord_def] at hm
        obtain ⟨h1, h2⟩ := fin_append_mem_openCornerSimplex_iff.mp hm
        rw [mem_openCornerSimplex_iff] at h1
        rw [mem_scaledOpenCornerSimplex_iff, Fin.sum_univ_one] at h2
        exact hu₀ (mem_openCornerSimplex_iff.mpr ⟨h2.1, by linarith [h1.1 0, h2.2]⟩)
      simp only [S_last, S_zero, Set.mem_ofPred_eq, hnot t, hnot (c - t), false_and]

/-- Under the uniform simplex hyperprior `simplexNormalizedDensity (fun _ ↦ 1)`, all contracts
`p, q : Fin m × Fin n` have equal activation probability for every threshold `υ`. -/
theorem simplexContractActivationProb_uniform_eq {m n : ℕ} [NeZero m] [NeZero n]
    (υ : ℝ) (p q : Fin m × Fin n) :
    simplexContractActivationProb (simplexNormalizedDensity (fun _ ↦ (1 : ℝ))) υ p =
      simplexContractActivationProb (simplexNormalizedDensity (fun _ ↦ (1 : ℝ))) υ q := by
  let e : Fin m × Fin n ≃ Fin (m * n - 1 + 1) := finProdFinEquiv.trans
    (finCongr (Nat.sub_add_cancel (Nat.mul_pos (NeZero.pos m) (NeZero.pos n)))).symm
  have hact : ∀ ij : Fin m × Fin n,
      simplexContractActivationProb (simplexNormalizedDensity (fun _ ↦ (1 : ℝ))) υ ij =
        (volume {u ∈ openCornerSimplex (m * n - 1) | υ ≤ cornerToSimplex u (e ij)}).toReal /
          volume.real (openCornerSimplex (m * n - 1)) := fun ij ↦ by
    have hset : {u ∈ openCornerSimplex (m * n - 1) | υ ≤ cornerToPlan u ij} =
        {u ∈ openCornerSimplex (m * n - 1) | υ ≤ cornerToSimplex u (e ij)} := by
      ext u; simp [cornerToPlan_def, e]
    have hm : MeasurableSet {u ∈ openCornerSimplex (m * n - 1) | υ ≤ cornerToSimplex u (e ij)} :=
      (measurableSet_openCornerSimplex _).inter
        (((continuous_apply _).comp (continuous_cornerToSimplex _)).measurable measurableSet_Ici)
    rw [simplexContractActivationProb_def, hset]
    have hcongr : EqOn (simplexNormalizedDensity (fun _ : Fin (m * n - 1) → ℝ ↦ (1 : ℝ)))
        (fun _ ↦ (volume.real (openCornerSimplex (m * n - 1)))⁻¹)
        {u ∈ openCornerSimplex (m * n - 1) | υ ≤ cornerToSimplex u (e ij)} := fun u hu ↦ by
      rw [simplexNormalizedDensity_def, Set.indicator_of_mem hu.1, setIntegral_const, smul_eq_mul,
        mul_one, one_div]
    rw [setIntegral_congr_fun hm hcongr, setIntegral_const, smul_eq_mul, Measure.real_def,
      div_eq_mul_inv]
  rw [hact p, hact q, volume_activeCornerSlice_eq υ (e p) (e q)]

/-- When `2 ≤ m * n`, every contract is eligible under the uniform simplex hyperprior iff `υ < 1`,
whereas for `1 ≤ υ` no contract is eligible. -/
theorem simplexEligibleContracts_uniform_eq_univ_iff {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : 2 ≤ m * n) (υ : ℝ) :
    simplexEligibleContracts (m := m) (n := n) (simplexNormalizedDensity (fun _ ↦ (1 : ℝ))) υ =
      Set.univ ↔ υ < 1 := by
  let q := m * n - 1
  have hq1 : 1 ≤ q := Nat.le_sub_of_add_le hmn
  let e : Fin m × Fin n ≃ Fin (q + 1) := finProdFinEquiv.trans
    (finCongr (Nat.sub_add_cancel (Nat.mul_pos (NeZero.pos m) (NeZero.pos n)))).symm
  constructor
  · intro huniv; by_contra hge; push Not at hge
    have hmem : ((0 : Fin m), (0 : Fin n)) ∈
        simplexEligibleContracts (simplexNormalizedDensity (fun _ ↦ (1 : ℝ))) υ :=
      huniv ▸ Set.mem_univ ((0 : Fin m), (0 : Fin n))
    rw [mem_simplexEligibleContracts_iff, simplexContractActivationProb_def] at hmem
    have hempty : {u ∈ openCornerSimplex q | υ ≤ cornerToPlan u ((0 : Fin m), (0 : Fin n))} =
        ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hu
      have hp := cornerToPlan_mem_openStdSimplex_iff.mpr hu
      obtain ⟨hpos, hsum⟩ := mem_openStdSimplex_iff.mp hp
      have hcard : 1 < Fintype.card (Fin m × Fin n) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
      obtain ⟨kl, hne⟩ := Fintype.exists_ne_of_one_lt_card hcard ((0 : Fin m), (0 : Fin n))
      have hpair : cornerToPlan u ((0 : Fin m), (0 : Fin n)) + cornerToPlan u kl ≤ 1 := by
        classical
        calc cornerToPlan u ((0 : Fin m), (0 : Fin n)) + cornerToPlan u kl
            = ∑ z ∈ ({((0 : Fin m), (0 : Fin n)), kl} : Finset (Fin m × Fin n)),
                cornerToPlan u z := by rw [Finset.sum_pair hne.symm]
          _ ≤ ∑ z : Fin m × Fin n, cornerToPlan u z :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ ↦ (hpos z).le
          _ = 1 := hsum
      linarith [hpos kl]
    rw [hempty, setIntegral_empty] at hmem; exact lt_irrefl 0 hmem
  · intro hυ; ext ij; simp only [Set.mem_univ, iff_true, mem_simplexEligibleContracts_iff]
    let p₀ : Fin m × Fin n := e.symm (Fin.castSucc ⟨0, hq1⟩)
    rw [simplexContractActivationProb_uniform_eq υ ij p₀, simplexContractActivationProb_def]
    have hZ_pos : 0 < volume.real (openCornerSimplex q) := ENNReal.toReal_pos
      (volume_openCornerSimplex_pos q).ne' (volume_openCornerSimplex_lt_top q).ne
    let U : Set (Fin q → ℝ) := openCornerSimplex q ∩ {u | υ < u ⟨0, hq1⟩}
    have hU_open : IsOpen U := (isOpen_openCornerSimplex q).inter
      (isOpen_lt continuous_const (continuous_apply (⟨0, hq1⟩ : Fin q)))
    have hU_nonempty : U.Nonempty := by
      let a : ℝ := max ((υ + 1) / 2) (1 / 2)
      have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have ha_gt : υ < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have ha_lt : a < 1 := max_lt (by linarith) (by norm_num)
      let b : ℝ := (1 - a) / (2 * (q : ℝ))
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
      have hb_pos : 0 < b := div_pos (sub_pos.mpr ha_lt) (by positivity)
      refine ⟨fun r ↦ if r = ⟨0, hq1⟩ then a else b,
        mem_openCornerSimplex_iff.mpr ⟨fun r ↦ ?_, ?_⟩, by simp [ha_gt]⟩
      · split_ifs <;> assumption
      · classical
        have hle : ∑ r : Fin q, (if r = ⟨0, hq1⟩ then a else b) ≤ a + ∑ _ : Fin q, b := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨0, hq1⟩ : Fin q)),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, add_comm]
          gcongr
          calc ∑ x ∈ Finset.univ.erase (⟨0, hq1⟩ : Fin q), (if x = ⟨0, hq1⟩ then a else b)
              = ∑ _ ∈ Finset.univ.erase (⟨0, hq1⟩ : Fin q), b := Finset.sum_congr rfl fun x hx ↦
                ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hx)
            _ ≤ ∑ _ : Fin q, b := Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.erase_subset _ _) fun _ _ _ ↦ hb_pos.le
        have hsum_b : ∑ _ : Fin q, b = (1 - a) / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, b]
          field_simp [hq_pos.ne']
        linarith
    have hsub : U ⊆ {u ∈ openCornerSimplex q | υ ≤ cornerToPlan u p₀} := fun u hu ↦ by
      refine ⟨hu.1, ?_⟩
      have hp₀ : cornerToPlan u p₀ = u ⟨0, hq1⟩ := by
        rw [cornerToPlan_def]; change cornerToSimplex u (e p₀) = u ⟨0, hq1⟩
        rw [show e p₀ = Fin.castSucc ⟨0, hq1⟩ from e.apply_symm_apply _, cornerToSimplex_castSucc]
      exact hp₀ ▸ hu.2.le
    have hvol_pos : 0 < volume {u ∈ openCornerSimplex q | υ ≤ cornerToPlan u p₀} :=
      (hU_open.measure_pos volume hU_nonempty).trans_le (measure_mono hsub)
    have hvol_lt : volume {u ∈ openCornerSimplex q | υ ≤ cornerToPlan u p₀} < ∞ :=
      (measure_mono (s := {u ∈ openCornerSimplex q | υ ≤ cornerToPlan u p₀})
        (t := openCornerSimplex q) fun _ hu ↦ hu.1).trans_lt (volume_openCornerSimplex_lt_top q)
    have hm : MeasurableSet {u ∈ openCornerSimplex q | υ ≤ cornerToPlan u p₀} :=
      (measurableSet_openCornerSimplex q).inter
        (((continuous_apply p₀).comp (continuous_cornerToPlan m n)).measurable measurableSet_Ici)
    have hcongr : EqOn (simplexNormalizedDensity (fun _ : Fin q → ℝ ↦ (1 : ℝ)))
        (fun _ ↦ (volume.real (openCornerSimplex q))⁻¹)
        {u ∈ openCornerSimplex q | υ ≤ cornerToPlan u p₀} := fun u hu ↦ by
      rw [simplexNormalizedDensity_def, Set.indicator_of_mem hu.1, setIntegral_const, smul_eq_mul,
        mul_one, one_div]
    rw [setIntegral_congr_fun hm hcongr, setIntegral_const, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne) (inv_pos.mpr hZ_pos)

/-- Crisp marginal coupling support: if `S` is supported `S`-a.e. on `Π(μ₀, ν₀)`, then every
`ij ∈ eligibleContracts S υ` is activated by a coupling `π ∈ Π(μ₀, ν₀)` and satisfies
`υ ≤ min (μ₀.real {ij.1}) (ν₀.real {ij.2})`. -/
theorem exists_isCoupling_of_mem_eligibleContracts {m n : ℕ}
    {S : Measure (ProbabilityMeasure (Fin m × Fin n))} {μ₀ : Measure (Fin m)}
    {ν₀ : Measure (Fin n)} {υ : ℝ} {ij : Fin m × Fin n}
    (hcoup : ∀ᵐ π : ProbabilityMeasure (Fin m × Fin n) ∂S,
      TauCeti.IsCoupling (π : Measure (Fin m × Fin n)) μ₀ ν₀)
    (hij : ij ∈ eligibleContracts S υ) :
    (∃ π : ProbabilityMeasure (Fin m × Fin n),
        TauCeti.IsCoupling (π : Measure (Fin m × Fin n)) μ₀ ν₀ ∧
          υ ≤ (π : Measure (Fin m × Fin n)).real {ij}) ∧
      υ ≤ min (μ₀.real {ij.1}) (ν₀.real {ij.2}) := by
  rw [mem_eligibleContracts_iff, contractActivationProb_def, Measure.real_def] at hij
  have hne : S {π : ProbabilityMeasure (Fin m × Fin n) |
      υ ≤ (π : Measure (Fin m × Fin n)).real {ij}} ≠ 0 := fun h0 ↦ by
    rw [h0, ENNReal.toReal_zero] at hij; exact lt_irrefl 0 hij
  have hfreq : ∃ π : ProbabilityMeasure (Fin m × Fin n),
      (υ ≤ (π : Measure (Fin m × Fin n)).real {ij}) ∧
        TauCeti.IsCoupling (π : Measure (Fin m × Fin n)) μ₀ ν₀ := by
    by_contra hno; push Not at hno; apply hne; rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hcoup] with π hπ hact; exact absurd hπ (hno π hact)
  obtain ⟨π, hact, hπ⟩ := hfreq
  have hprob_μ : IsProbabilityMeasure μ₀ := ⟨by rw [hπ.measure_univ_left]; exact measure_univ⟩
  have hprob_ν : IsProbabilityMeasure ν₀ := ⟨by rw [hπ.measure_univ_right]; exact measure_univ⟩
  have hle_μ : (π : Measure (Fin m × Fin n)).real {ij} ≤ μ₀.real {ij.1} := by
    rw [Measure.real_def, Measure.real_def, ← hπ.measure_prod_univ (measurableSet_singleton ij.1)]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.singleton_subset_iff.mpr ⟨rfl, trivial⟩))
  have hle_ν : (π : Measure (Fin m × Fin n)).real {ij} ≤ ν₀.real {ij.2} := by
    rw [Measure.real_def, Measure.real_def, ← hπ.measure_univ_prod (measurableSet_singleton ij.2)]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.singleton_subset_iff.mpr ⟨trivial, rfl⟩))
  exact ⟨⟨π, hπ, hact⟩, le_min (hact.trans hle_μ) (hact.trans hle_ν)⟩

/-- Vanishing marginal-uncertainty limit (`t → ∞`): along `lam = ![t, t]`, active-contract mass
under `gibbsHyperprior` converges to the conditioned adapted hyperprior on `Π(μ₀, ν₀)`. -/
theorem tendsto_gibbsHyperprior_activation_isCoupling {m n : ℕ}
    {S_I : Measure (ProbabilityMeasure (Fin m × Fin n))} [IsFiniteMeasure S_I]
    {π_I : Measure (Fin m × Fin n)} [IsFiniteMeasure π_I] {μ₀ : Measure (Fin m)}
    [IsProbabilityMeasure μ₀] {ν₀ : Measure (Fin n)} [IsProbabilityMeasure ν₀]
    (hcoup : adaptedHyperpriorMeasure S_I π_I {π : ProbabilityMeasure (Fin m × Fin n) |
      TauCeti.IsCoupling (π : Measure (Fin m × Fin n)) μ₀ ν₀} ≠ 0)
    (υ : ℝ) (ij : Fin m × Fin n) :
    Tendsto (fun t : ℝ≥0 ↦ gibbsHyperprior S_I π_I μ₀ ν₀ ![t, t]
        {π : ProbabilityMeasure (Fin m × Fin n) |
          υ ≤ (π : Measure (Fin m × Fin n)).real {ij}}) atTop
      (𝓝 (((adaptedHyperpriorMeasure S_I π_I).restrict {π : ProbabilityMeasure (Fin m × Fin n) |
          TauCeti.IsCoupling (π : Measure (Fin m × Fin n)) μ₀ ν₀}
          {π : ProbabilityMeasure (Fin m × Fin n) |
            υ ≤ (π : Measure (Fin m × Fin n)).real {ij}}) /
        adaptedHyperpriorMeasure S_I π_I {π : ProbabilityMeasure (Fin m × Fin n) |
          TauCeti.IsCoupling (π : Measure (Fin m × Fin n)) μ₀ ν₀})) :=
  tendsto_gibbsHyperprior_restrict_isCoupling hcoup (measurableSet_activeContract υ ij)

/-- For `Measure.dirac π₀`, `contractActivationProb` is the `0`–`1` indicator of `υ ≤ π₀ {ij}`. -/
@[simp] theorem contractActivationProb_dirac {m n : ℕ} (π₀ : ProbabilityMeasure (Fin m × Fin n))
    (υ : ℝ) (ij : Fin m × Fin n) : contractActivationProb (Measure.dirac π₀) υ ij =
      if υ ≤ (π₀ : Measure (Fin m × Fin n)).real {ij} then 1 else 0 := by
  rw [contractActivationProb_def, Measure.real_def,
    Measure.dirac_apply' _ (measurableSet_activeContract υ ij)]
  by_cases h : υ ≤ (π₀ : Measure (Fin m × Fin n)).real {ij}
  · rw [Set.indicator_of_mem h, Pi.one_apply, ENNReal.toReal_one,
      ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  · rw [Set.indicator_of_notMem h, ENNReal.toReal_zero,
      ite_eq_right_iff.mpr fun hp ↦ absurd hp h]

/-- For `Measure.dirac π₀`, `eligibleContracts` is the set of contracts with `υ ≤ π₀ {ij}`. -/
@[simp] theorem eligibleContracts_dirac {m n : ℕ} (π₀ : ProbabilityMeasure (Fin m × Fin n))
    (υ : ℝ) : eligibleContracts (Measure.dirac π₀) υ =
      {ij | υ ≤ (π₀ : Measure (Fin m × Fin n)).real {ij}} := by
  ext ij; rw [mem_eligibleContracts_iff, contractActivationProb_dirac, Set.mem_ofPred_eq]
  split_ifs with h
  · exact iff_of_true zero_lt_one h
  · exact iff_of_false (lt_irrefl 0) h

/-- Sparsity of deterministic plans: for `0 < υ`, `π₀` activates at most `⌊1 / υ⌋₊` contracts. -/
theorem card_eligibleContracts_dirac_le {m n : ℕ} (π₀ : ProbabilityMeasure (Fin m × Fin n))
    {υ : ℝ} (hυ : 0 < υ) : ∀ F : Finset (Fin m × Fin n),
      (↑F : Set (Fin m × Fin n)) ⊆ eligibleContracts (Measure.dirac π₀) υ →
        (F.card : ℝ) ≤ 1 / υ ∧ F.card ≤ ⌊1 / υ⌋₊ := by
  intro F hsub
  have hmul : (F.card : ℝ) * υ ≤ 1 := by
    calc (F.card : ℝ) * υ = ∑ _ ∈ F, υ := by simp
      _ ≤ ∑ ij ∈ F, (π₀ : Measure (Fin m × Fin n)).real {ij} := Finset.sum_le_sum fun ij hij ↦ by
        have hm := hsub hij; rwa [eligibleContracts_dirac, Set.mem_ofPred_eq] at hm
      _ ≤ ∑ ij : Fin m × Fin n, (π₀ : Measure (Fin m × Fin n)).real {ij} :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
          fun _ _ _ ↦ measureReal_nonneg
      _ = (π₀ : Measure (Fin m × Fin n)).real (↑(Finset.univ : Finset (Fin m × Fin n))) :=
        sum_measureReal_singleton Finset.univ
      _ = 1 := by simp
  have hdiv : (F.card : ℝ) ≤ 1 / υ := (le_div_iff₀ hυ).mpr hmul
  exact ⟨hdiv, Nat.le_floor hdiv⟩

/-- Cardinality `Nat.card (eligibleContracts (Measure.dirac π₀) υ) ≤ ⌊1 / υ⌋₊` for `0 < υ`. -/
theorem natCard_eligibleContracts_dirac_le {m n : ℕ} (π₀ : ProbabilityMeasure (Fin m × Fin n))
    {υ : ℝ} (hυ : 0 < υ) : Nat.card (eligibleContracts (Measure.dirac π₀) υ) ≤ ⌊1 / υ⌋₊ := by
  classical
  let F := (eligibleContracts (Measure.dirac π₀) υ).toFinset
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  exact (card_eligibleContracts_dirac_le π₀ hυ F (by simp [F])).2

private def activeIndicator {m n : ℕ} (υ : ℝ) (ij : Fin m × Fin n)
    (π : ProbabilityMeasure (Fin m × Fin n)) : ℝ :=
  if υ ≤ (π : Measure (Fin m × Fin n)).real {ij} then 1 else 0

private theorem activeIndicator_eq_setIndicator {m n : ℕ} (υ : ℝ) (ij : Fin m × Fin n) :
    activeIndicator υ ij = {π : ProbabilityMeasure (Fin m × Fin n) |
      υ ≤ (π : Measure (Fin m × Fin n)).real {ij}}.indicator (fun _ ↦ (1 : ℝ)) := by
  ext π; by_cases h : υ ≤ (π : Measure (Fin m × Fin n)).real {ij}
  · rw [activeIndicator, ite_eq_left_iff.mpr fun hn ↦ absurd h hn, Set.indicator_of_mem h]
  · rw [activeIndicator, ite_eq_right_iff.mpr fun hp ↦ absurd hp h, Set.indicator_of_notMem h]

private theorem measurable_activeIndicator {m n : ℕ} (υ : ℝ) (ij : Fin m × Fin n) :
    Measurable (activeIndicator υ ij) :=
  activeIndicator_eq_setIndicator υ ij ▸
    measurable_const.indicator (measurableSet_activeContract υ ij)

private theorem activeIndicator_mem_Icc {m n : ℕ} (υ : ℝ) (ij : Fin m × Fin n)
    (π : ProbabilityMeasure (Fin m × Fin n)) : activeIndicator υ ij π ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [activeIndicator]; split_ifs <;> constructor <;> norm_num

/-- Empirical activation frequency of contract `ij` across `N` independent plan draws. -/
def empiricalActivationFreq {m n : ℕ} (N : ℕ) (υ : ℝ) (ij : Fin m × Fin n)
    (πs : Fin N → ProbabilityMeasure (Fin m × Fin n)) : ℝ :=
  (∑ k : Fin N, if υ ≤ (πs k : Measure (Fin m × Fin n)).real {ij} then (1 : ℝ) else 0) / (N : ℝ)
theorem empiricalActivationFreq_def {m n : ℕ} (N : ℕ) (υ : ℝ) (ij : Fin m × Fin n)
    (πs : Fin N → ProbabilityMeasure (Fin m × Fin n)) : empiricalActivationFreq N υ ij πs =
      (∑ k : Fin N, if υ ≤ (πs k : Measure (Fin m × Fin n)).real {ij} then (1 : ℝ) else 0) /
        (N : ℝ) := by rfl

/-- Unbiasedness of the `N`-sample empirical activation frequency map for `N ≥ 1`. -/
theorem integral_empiricalActivationFreq {m n N : ℕ} [NeZero N]
    (S : Measure (ProbabilityMeasure (Fin m × Fin n))) [IsProbabilityMeasure S]
    (υ : ℝ) (ij : Fin m × Fin n) :
    ∫ πs, empiricalActivationFreq N υ ij πs ∂Measure.pi (fun _ : Fin N ↦ S) =
      contractActivationProb S υ ij := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hf_lp : MemLp (activeIndicator υ ij) 2 S :=
    memLp_of_bounded (Eventually.of_forall (activeIndicator_mem_Icc υ ij))
      (measurable_activeIndicator υ ij).aestronglyMeasurable 2
  have hf_mean : ∫ π, activeIndicator υ ij π ∂S = contractActivationProb S υ ij := by
    rw [activeIndicator_eq_setIndicator, ← contractActivationProb_eq_integral_indicator]
  have heq : empiricalActivationFreq N υ ij =
      fun πs : Fin N → ProbabilityMeasure (Fin m × Fin n) ↦
        (∑ k : Fin N, activeIndicator υ ij (πs k)) / (N : ℝ) := rfl
  rw [heq, MeasureTheory.integral_div, integral_finsetSum _ fun k _ ↦
    integrable_comp_eval (hf_lp.integrable one_le_two)]
  rw [Finset.sum_congr rfl fun k _ ↦ integral_comp_eval (μ := fun _ : Fin N ↦ S) (i := k)
      (measurable_activeIndicator υ ij).aestronglyMeasurable,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hf_mean,
    mul_div_cancel_left₀ _ hN]

/-- Mean-squared error of the `N`-sample activation frequency is at most `1 / (4 * N)`. -/
theorem mse_empiricalActivationFreq_le {m n N : ℕ} [NeZero N]
    (S : Measure (ProbabilityMeasure (Fin m × Fin n))) [IsProbabilityMeasure S]
    (υ : ℝ) (ij : Fin m × Fin n) :
    ∫ πs, (empiricalActivationFreq N υ ij πs - contractActivationProb S υ ij) ^ 2
        ∂Measure.pi (fun _ : Fin N ↦ S) ≤ 1 / (4 * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hf_meas := measurable_activeIndicator υ ij
  have hf_lp : MemLp (activeIndicator υ ij) 2 S :=
    memLp_of_bounded (Eventually.of_forall (activeIndicator_mem_Icc υ ij))
      hf_meas.aestronglyMeasurable 2
  have hX : ∀ _ : Fin N, MemLp (fun π ↦ activeIndicator υ ij π * (N : ℝ)⁻¹) 2 S :=
    fun _ ↦ hf_lp.mul_const _
  have hsum : empiricalActivationFreq N υ ij =
      ∑ k : Fin N, fun πs : Fin N → ProbabilityMeasure (Fin m × Fin n) ↦
        activeIndicator υ ij (πs k) * (N : ℝ)⁻¹ := by
    ext πs; simp only [empiricalActivationFreq_def, activeIndicator, Finset.sum_apply,
      div_eq_mul_inv, Finset.sum_mul]
  have hemp_meas : Measurable (empiricalActivationFreq N υ ij) := by
    have heq_fn : empiricalActivationFreq N υ ij =
        fun πs : Fin N → ProbabilityMeasure (Fin m × Fin n) ↦
          (∑ k : Fin N, activeIndicator υ ij (πs k)) / (N : ℝ) := rfl
    rw [heq_fn]
    exact (Finset.measurable_sum (Finset.univ : Finset (Fin N)) fun k _ ↦
      hf_meas.comp (measurable_pi_apply k)).div_const (N : ℝ)
  have hvar_eq : Var[empiricalActivationFreq N υ ij; Measure.pi (fun _ : Fin N ↦ S)] =
      ∫ πs, (empiricalActivationFreq N υ ij πs - contractActivationProb S υ ij) ^ 2
        ∂Measure.pi (fun _ : Fin N ↦ S) := by
    rw [variance_eq_integral hemp_meas.aemeasurable, integral_empiricalActivationFreq]
  have hvar_sum : Var[empiricalActivationFreq N υ ij; Measure.pi (fun _ : Fin N ↦ S)] =
      Var[activeIndicator υ ij; S] / (N : ℝ) := by
    rw [hsum, variance_sum_pi hX, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, variance_mul_const]; field_simp [hN_pos.ne']
  have hvar_le : Var[activeIndicator υ ij; S] ≤ 1 / 4 := by
    have hb := variance_le_sq_of_bounded (μ := S)
      (Eventually.of_forall (activeIndicator_mem_Icc υ ij)) hf_meas.aemeasurable
    norm_num at hb; exact hb
  rw [← hvar_eq, hvar_sum]
  exact (div_le_div_of_nonneg_right hvar_le hN_pos.le).trans_eq (by ring)

/-- Ergodic `L²` convergence of `empiricalActivationFreq` to `contractActivationProb`. -/
theorem tendsto_mse_empiricalActivationFreq_zero {m n : ℕ}
    (S : Measure (ProbabilityMeasure (Fin m × Fin n))) [IsProbabilityMeasure S]
    (υ : ℝ) (ij : Fin m × Fin n) : Tendsto (fun N : ℕ ↦
      ∫ πs : Fin N → ProbabilityMeasure (Fin m × Fin n),
        (empiricalActivationFreq N υ ij πs - contractActivationProb S υ ij) ^ 2
        ∂Measure.pi (fun _ : Fin N ↦ S)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ ↦ 1 / (4 * (N : ℝ))) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩; exact mse_empiricalActivationFreq_le S υ ij

/-- Chebyshev tail concentration of `empiricalActivationFreq` around `contractActivationProb`. -/
theorem measureReal_deviation_empiricalActivationFreq_le {m n N : ℕ} [NeZero N]
    (S : Measure (ProbabilityMeasure (Fin m × Fin n))) [IsProbabilityMeasure S]
    (υ : ℝ) (ij : Fin m × Fin n) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin N ↦ S).real
        {πs | δ ≤ |empiricalActivationFreq N υ ij πs - contractActivationProb S υ ij|} ≤
      1 / (4 * (N : ℝ) * δ ^ 2) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have hf_mean : ∫ π, activeIndicator υ ij π ∂S = contractActivationProb S υ ij := by
    rw [activeIndicator_eq_setIndicator, ← contractActivationProb_eq_integral_indicator]
  have hdev := TauCeti.measureReal_pi_deviation_le (ι := Fin N) (ν := S)
    (measurable_activeIndicator υ ij).aemeasurable
    (Eventually.of_forall (activeIndicator_mem_Icc υ ij)) hδ
  rw [Fintype.card_fin, hf_mean] at hdev
  have heq : (1 : ℝ) / 4 / ((N : ℝ) * δ ^ 2) = 1 / (4 * (N : ℝ) * δ ^ 2) := by ring
  simpa only [empiricalActivationFreq_def, activeIndicator, heq] using hdev

/-! ### 3. Random marginal contract cost, Kantorovich optimality, and Markov inequality -/

/-- Random marginal transport cost `c_{i,j}(π) = π_{i,j} C_{i,j}` of contract `ij` under `π`. -/
def contractMarginalCost {m n : ℕ} (C : Fin m × Fin n → ℝ) (ij : Fin m × Fin n)
    (π : ProbabilityMeasure (Fin m × Fin n)) : ℝ :=
  (π : Measure (Fin m × Fin n)).real {ij} * C ij
theorem contractMarginalCost_def {m n : ℕ} (C : Fin m × Fin n → ℝ) (ij : Fin m × Fin n)
    (π : ProbabilityMeasure (Fin m × Fin n)) :
    contractMarginalCost C ij π = (π : Measure (Fin m × Fin n)).real {ij} * C ij := by rfl

/-- Measurability of `contractMarginalCost C ij` on `ProbabilityMeasure (Fin m × Fin n)`. -/
@[fun_prop] theorem measurable_contractMarginalCost {m n : ℕ} (C : Fin m × Fin n → ℝ)
    (ij : Fin m × Fin n) : Measurable (contractMarginalCost C ij) :=
  (measurable_real_singleton ij).mul_const (C ij)

/-- Integrability of `contractMarginalCost C ij` under any finite hyperprior `S`. -/
theorem integrable_contractMarginalCost {m n : ℕ}
    (S : Measure (ProbabilityMeasure (Fin m × Fin n))) [IsFiniteMeasure S]
    (C : Fin m × Fin n → ℝ) (ij : Fin m × Fin n) : Integrable (contractMarginalCost C ij) S := by
  refine Integrable.of_bound (measurable_contractMarginalCost C ij).aestronglyMeasurable |C ij|
    (Eventually.of_forall fun π ↦ ?_)
  rw [contractMarginalCost_def, norm_mul, Real.norm_of_nonneg measureReal_nonneg,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) measureReal_le_one

/-- Expected marginal contract cost equals `(expectedPlan S).real {ij} * C ij`. -/
theorem integral_contractMarginalCost {m n : ℕ}
    (S : Measure (ProbabilityMeasure (Fin m × Fin n))) (C : Fin m × Fin n → ℝ)
    (ij : Fin m × Fin n) :
    ∫ π, contractMarginalCost C ij π ∂S = (expectedPlan S).real {ij} * C ij := by
  simp_rw [contractMarginalCost_def]; rw [integral_mul_const]; congr 1
  have hm : Measurable (fun π : ProbabilityMeasure (Fin m × Fin n) ↦
      (π : Measure (Fin m × Fin n)) {ij}) := by
    simpa only [evalPlanKernel_apply] using
      evalPlanKernel.measurable_coe (measurableSet_singleton ij)
  have hlt : ∀ᵐ π : ProbabilityMeasure (Fin m × Fin n) ∂S,
      (π : Measure (Fin m × Fin n)) {ij} < ∞ :=
    Eventually.of_forall fun π ↦ measure_lt_top (π : Measure (Fin m × Fin n)) {ij}
  simp_rw [Measure.real_def]
  rw [integral_toReal hm.aemeasurable hlt, expectedPlan_apply S (measurableSet_singleton ij)]

/-- Real-valued discrete Monge–Kantorovich optimal transport cost on `Fin m × Fin n`. -/
def discreteKantorovichCost {m n : ℕ} (C : Fin m × Fin n → ℝ≥0)
    (μ₀ : Measure (Fin m)) (ν₀ : Measure (Fin n)) : ℝ :=
  (TauCeti.transportCost (fun z ↦ (C z : ℝ≥0∞)) μ₀ ν₀).toReal
theorem discreteKantorovichCost_def {m n : ℕ} (C : Fin m × Fin n → ℝ≥0)
    (μ₀ : Measure (Fin m)) (ν₀ : Measure (Fin n)) : discreteKantorovichCost C μ₀ ν₀ =
      (TauCeti.transportCost (fun z ↦ (C z : ℝ≥0∞)) μ₀ ν₀).toReal := by rfl

/-- Nonnegativity of `discreteKantorovichCost`. -/
theorem discreteKantorovichCost_nonneg {m n : ℕ} (C : Fin m × Fin n → ℝ≥0)
    (μ₀ : Measure (Fin m)) (ν₀ : Measure (Fin n)) : 0 ≤ discreteKantorovichCost C μ₀ ν₀ :=
  ENNReal.toReal_nonneg

/-- Total transport cost `(∫⁻ z, C z ∂π).toReal` equals the sum of `contractMarginalCost`. -/
theorem toReal_lintegral_eq_sum_contractMarginalCost {m n : ℕ} (C : Fin m × Fin n → ℝ≥0)
    (π : ProbabilityMeasure (Fin m × Fin n)) :
    (∫⁻ z, (C z : ℝ≥0∞) ∂(π : Measure (Fin m × Fin n))).toReal =
      ∑ ij : Fin m × Fin n, contractMarginalCost (fun z ↦ (C z : ℝ)) ij π := by
  rw [lintegral_fintype]
  have hfin : ∀ ij : Fin m × Fin n,
      (C ij : ℝ≥0∞) * (π : Measure (Fin m × Fin n)) {ij} ≠ ∞ := fun ij ↦
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_sum fun ij _ ↦ hfin ij]; refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, contractMarginalCost_def, Measure.real_def,
    mul_comm]

/-- For any optimal coupling `π₀` of `(μ₀, ν₀)`, the sum of marginal contract costs equals
`discreteKantorovichCost C μ₀ ν₀`. -/
theorem sum_contractMarginalCost_eq_discreteKantorovichCost {m n : ℕ} (C : Fin m × Fin n → ℝ≥0)
    {μ₀ : Measure (Fin m)} {ν₀ : Measure (Fin n)} {π₀ : ProbabilityMeasure (Fin m × Fin n)}
    (hopt : TauCeti.IsOptimalCoupling (fun z ↦ (C z : ℝ≥0∞))
      (π₀ : Measure (Fin m × Fin n)) μ₀ ν₀) :
    ∑ ij : Fin m × Fin n, contractMarginalCost (fun z ↦ (C z : ℝ)) ij π₀ =
      discreteKantorovichCost C μ₀ ν₀ := by
  rw [← toReal_lintegral_eq_sum_contractMarginalCost C π₀, hopt.lintegral_eq,
    discreteKantorovichCost_def]

/-- Under any optimal coupling `π₀` of `(μ₀, ν₀)`, every contract satisfies
`contractMarginalCost (fun z ↦ (C z : ℝ)) ij π₀ ≤ discreteKantorovichCost C μ₀ ν₀`. -/
theorem contractMarginalCost_le_discreteKantorovichCost {m n : ℕ} (C : Fin m × Fin n → ℝ≥0)
    {μ₀ : Measure (Fin m)} {ν₀ : Measure (Fin n)} {π₀ : ProbabilityMeasure (Fin m × Fin n)}
    (hopt : TauCeti.IsOptimalCoupling (fun z ↦ (C z : ℝ≥0∞))
      (π₀ : Measure (Fin m × Fin n)) μ₀ ν₀) (ij : Fin m × Fin n) :
    contractMarginalCost (fun z ↦ (C z : ℝ)) ij π₀ ≤ discreteKantorovichCost C μ₀ ν₀ := by
  rw [← sum_contractMarginalCost_eq_discreteKantorovichCost C hopt]
  exact Finset.single_le_sum (fun kl _ ↦ mul_nonneg measureReal_nonneg (NNReal.coe_nonneg _))
    (Finset.mem_univ ij)

/-- Concrete `2 × 2` witness on `openStdSimplex (Fin 2 × Fin 2)` where a single contract's
marginal cost strictly exceeds a positive `discreteKantorovichCost C μ₀ ν₀`. -/
theorem exists_contractMarginalCost_gt_discreteKantorovichCost :
    ∃ (C : Fin 2 × Fin 2 → ℝ≥0) (μ₀ : Measure (Fin 2)) (ν₀ : Measure (Fin 2))
      (_ : IsProbabilityMeasure μ₀) (_ : IsProbabilityMeasure ν₀)
      (π : ProbabilityMeasure (Fin 2 × Fin 2)) (ij : Fin 2 × Fin 2),
      0 < discreteKantorovichCost C μ₀ ν₀ ∧
        discreteKantorovichCost C μ₀ ν₀ < contractMarginalCost (fun z ↦ (C z : ℝ)) ij π := by
  let C : Fin 2 × Fin 2 → ℝ≥0 := fun z ↦ if z = ((1 : Fin 2), (1 : Fin 2)) then 4 else 1
  let p : Fin 2 × Fin 2 → ℝ := fun z ↦ if z = ((1 : Fin 2), (1 : Fin 2)) then 3 / 4 else 1 / 12
  have hp : p ∈ openStdSimplex (Fin 2 × Fin 2) := by
    rw [mem_openStdSimplex_iff]
    refine ⟨fun z ↦ by dsimp [p]; split_ifs <;> norm_num, ?_⟩
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [p]; norm_num
  let π : ProbabilityMeasure (Fin 2 × Fin 2) :=
    ⟨simplexToMeasure p, isProbabilityMeasure_simplexToMeasure hp⟩
  refine ⟨C, Measure.dirac 0, Measure.dirac 0, Measure.dirac.isProbabilityMeasure,
    Measure.dirac.isProbabilityMeasure, π, (1, 1), ?_, ?_⟩
  · rw [discreteKantorovichCost_def, TauCeti.transportCost_dirac_dirac (measurable_of_finite _)]
    dsimp [C]; norm_num
  · rw [discreteKantorovichCost_def, TauCeti.transportCost_dirac_dirac (measurable_of_finite _),
      contractMarginalCost_def, ProbabilityMeasure.coe_mk,
      simplexToMeasure_real_singleton (by dsimp [p]; norm_num)]
    dsimp [C, p]; norm_num

/-- Markov upper bound on the probability that `contractMarginalCost` reaches or exceeds a
positive `discreteKantorovichCost C μ₀ ν₀`. -/
theorem markov_contractMarginalCost_ge_discreteKantorovichCost {m n : ℕ}
    (S : Measure (ProbabilityMeasure (Fin m × Fin n))) [IsProbabilityMeasure S]
    (C : Fin m × Fin n → ℝ≥0) {μ₀ : Measure (Fin m)} {ν₀ : Measure (Fin n)}
    (ij : Fin m × Fin n) (hKD : 0 < discreteKantorovichCost C μ₀ ν₀) :
    S.real {π : ProbabilityMeasure (Fin m × Fin n) |
        discreteKantorovichCost C μ₀ ν₀ ≤ contractMarginalCost (fun z ↦ (C z : ℝ)) ij π} ≤
      (∫ π, contractMarginalCost (fun z ↦ (C z : ℝ)) ij π ∂S) /
        discreteKantorovichCost C μ₀ ν₀ :=
  (le_div_iff₀' hKD).mpr (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ ↦ mul_nonneg measureReal_nonneg (NNReal.coe_nonneg _))
    (integrable_contractMarginalCost S (fun z ↦ (C z : ℝ)) ij)
    (discreteKantorovichCost C μ₀ ν₀))

/-- Barycentric form of the contract-cost Markov bound in terms of `expectedPlan S`. -/
theorem markov_contractMarginalCost_ge_discreteKantorovichCost_expectedPlan {m n : ℕ}
    (S : Measure (ProbabilityMeasure (Fin m × Fin n))) [IsProbabilityMeasure S]
    (C : Fin m × Fin n → ℝ≥0) {μ₀ : Measure (Fin m)} {ν₀ : Measure (Fin n)}
    (ij : Fin m × Fin n) (hKD : 0 < discreteKantorovichCost C μ₀ ν₀) :
    S.real {π : ProbabilityMeasure (Fin m × Fin n) |
        discreteKantorovichCost C μ₀ ν₀ ≤ contractMarginalCost (fun z ↦ (C z : ℝ)) ij π} ≤
      ((expectedPlan S).real {ij} * (C ij : ℝ)) / discreteKantorovichCost C μ₀ ν₀ := by
  rw [← integral_contractMarginalCost S (fun z ↦ (C z : ℝ)) ij]
  exact markov_contractMarginalCost_ge_discreteKantorovichCost S C ij hKD

end Papers.arxiv_2408_02701
