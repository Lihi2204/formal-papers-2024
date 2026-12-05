module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Omar Shaikh Omar, Peter
   Richtárik, "MindFlayer SGD: Efficient Parallel SGD in the Presence of Heterogeneous and Random
   Worker Compute Times", arXiv:2410.04285, https://arxiv.org/abs/2410.04285. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04285.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Vecna SGD: Heterogeneous Parallel SGD under Random Worker Compute Times

Formalization of Appendix C (`Heterogeneous Regime`, `Vecna SGD`) and Appendix H (`Proofs for
Heterogeneous Regime`) of `paper.tex` (`arXiv:2410.04285v2`). All
results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_04285.VecnaSample`, `Papers.arxiv_2410_04285.vecnaStepMeasure`,
  `Papers.arxiv_2410_04285.vecnaProb`, `Papers.arxiv_2410_04285.vecnaClientAccum`,
  `Papers.arxiv_2410_04285.vecnaGrad`, `Papers.arxiv_2410_04285.vecnaIterates`: sample space,
  product step measure, completion probabilities, client trial sum, normalized gradient estimator,
  and iterate sequence.
* `Papers.arxiv_2410_04285.vecnaGrad_stronglyMeasurable`,
  `Papers.arxiv_2410_04285.gradient_heterogObjective_eq`,
  `Papers.arxiv_2410_04285.lemma_heteromindflayer_unbiased`,
  `Papers.arxiv_2410_04285.lemma_heteromindflayer_unbiased_gradient`: strong measurability and
  unbiasedness of `vecnaGrad`.
* `Papers.arxiv_2410_04285.deltaInf`, `Papers.arxiv_2410_04285.deltaInf_nonneg`,
  `Papers.arxiv_2410_04285.vecnaAlpha`, `Papers.arxiv_2410_04285.vecnaZeta`,
  `Papers.arxiv_2410_04285.lemma_heteromindflayer_variance`,
  `Papers.arxiv_2410_04285.vecnaGrad_isStochasticGradABC`: heterogeneity gap, second-moment
  bound, and `Optimization.IsStochasticGradABC` instance.
* `Papers.arxiv_2410_04285.vecnaIterBound`,
  `Papers.arxiv_2410_04285.theorem_heteromindflayer_convergence`: iteration complexity guarantee.
* `Papers.arxiv_2410_04285.vecnaTrialTime`, `Papers.arxiv_2410_04285.vecnaClientRoundTime`,
  `Papers.arxiv_2410_04285.vecnaRoundTime`, `Papers.arxiv_2410_04285.vecnaTotalTime`,
  `Papers.arxiv_2410_04285.lemma_vecna_time_complexity`,
  `Papers.arxiv_2410_04285.lemma_vecna_time_complexity_exact`,
  `Papers.arxiv_2410_04285.vecnaTimeBound`, `Papers.arxiv_2410_04285.vecnaBatch`,
  `Papers.arxiv_2410_04285.theorem_heteromindflayer_time_complexity`: per-trial/round time
  accounting, optimal trial counts, and `288`-constant total time complexity bound.
* `Papers.arxiv_2410_04285.nonvacuity_vecna_time_complexity`: non-degenerate 2-worker
  heterogeneous witness with `0 < deltaInf`, distinct compute bases, and straggling delays.

## Source correspondence

From `paper.tex`:
* `\label{alg_heteromindflayer}`, `\label{alg_heteromindflayer_sgd}`:
  `VecnaSample`, `vecnaStepMeasure`, `vecnaProb`, `vecnaClientAccum`, `vecnaGrad`, `vecnaIterates`.
* `\label{lemma_heteromindflayer_unbiased}`: `lemma_heteromindflayer_unbiased`,
  `lemma_heteromindflayer_unbiased_gradient`.
* `\label{lemma_heteromindflayer_variance}`: `deltaInf`, `deltaInf_nonneg`, `vecnaAlpha`,
  `vecnaZeta`, `lemma_heteromindflayer_variance`, `vecnaGrad_isStochasticGradABC`.
* `\label{theorem_heteromindflayer_convergence}`: `theorem_heteromindflayer_convergence`.
* `\label{lemma_vecna_time_complexity}`: `vecnaRoundTime`, `vecnaTotalTime`,
  `lemma_vecna_time_complexity`.
* `\label{theorem_heteromindflayer_time_complexity}`: `vecnaTimeBound`, `vecnaBatch`,
  `theorem_heteromindflayer_time_complexity`.

## Formalization Notes

* `\label{lemma_heteromindflayer_variance}`: the source statement writes
  `\Delta = f(x^0) - f^{\inf}` instead of `f(x) - f^{\inf}`, whereas the proof establishes the
  bound with `f(x) - f^{\inf}`; formalized with `heterogObjective fNode x - fInf`.
* `\label{theorem_heteromindflayer_time_complexity}`: the source statement omits `\zeta` from the
  third branch of `\gamma`, and the appendix restatement alters the final term of the bound by
  dropping `\max` and `\Delta^{\inf}`; formalized with `Optimization.sgdStepSize L α 1 ζ ε K` and
  the main-body bound `vecnaTimeBound`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2410_04285

/-! ### Vecna SGD sample space, gradient estimator, and iterates -/

section VecnaSetup

/-- Single-round product sample space for `Vecna SGD`: each worker `i : Fin n` draws `B i`
independent pairs `(ξ_i^j, η_i^j) : Ωg i × ℝ` of a gradient sample and random compute delay. -/
abbrev VecnaSample {n : ℕ} (B : Fin n → ℕ) (Ωg : Fin n → Type*) :=
  (p : Σ i : Fin n, Fin (B i)) → Ωg p.1 × ℝ

/-- Product probability measure for one `Vecna SGD` iteration, making all worker trials
`(ξ_i^j, η_i^j)` mutually independent with `ξ_i^j ∼ ν i` independent of `η_i^j ∼ μTime i`. -/
def vecnaStepMeasure {n : ℕ} {Ωg : Fin n → Type*} [∀ i, MeasurableSpace (Ωg i)]
    (ν : ∀ i, Measure (Ωg i)) (μTime : Fin n → Measure ℝ) (B : Fin n → ℕ) :
    Measure (VecnaSample B Ωg) :=
  Measure.pi fun p ↦ (ν p.1).prod (μTime p.1)

/-- Definitional expansion of `vecnaStepMeasure`. -/
theorem vecnaStepMeasure_def {n : ℕ} {Ωg : Fin n → Type*} [∀ i, MeasurableSpace (Ωg i)]
    (ν : ∀ i, Measure (Ωg i)) (μTime : Fin n → Measure ℝ) (B : Fin n → ℕ) :
    vecnaStepMeasure ν μTime B = Measure.pi fun p ↦ (ν p.1).prod (μTime p.1) := by rfl

instance instIsProbabilityMeasureVecnaStepMeasure {n : ℕ} {Ωg : Fin n → Type*}
    [∀ i, MeasurableSpace (Ωg i)] (ν : ∀ i, Measure (Ωg i)) (μTime : Fin n → Measure ℝ)
    (B : Fin n → ℕ) [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (μTime i)] :
    IsProbabilityMeasure (vecnaStepMeasure ν μTime B) := by
  rw [vecnaStepMeasure_def]; infer_instance

/-- Completion probability `p i = P(η_i ≤ t i)` of worker `i` within allotted time `t i`. -/
def vecnaProb {n : ℕ} (μTime : Fin n → Measure ℝ) (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  (μTime i).real (Set.Iic (t i))

/-- Evaluation formula for `vecnaProb`. -/
@[simp] theorem vecnaProb_apply {n : ℕ} (μTime : Fin n → Measure ℝ) (t : Fin n → ℝ) (i : Fin n) :
    vecnaProb μTime t i = (μTime i).real (Set.Iic (t i)) := by rfl

/-- Nonnegativity of `vecnaProb`. -/
theorem vecnaProb_nonneg {n : ℕ} (μTime : Fin n → Measure ℝ) (t : Fin n → ℝ) (i : Fin n) :
    0 ≤ vecnaProb μTime t i := by rw [vecnaProb_apply]; exact measureReal_nonneg

/-- Upper bound `vecnaProb μTime t i ≤ 1` when `μTime i` is a probability measure. -/
theorem vecnaProb_le_one {n : ℕ} (μTime : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μTime i)]
    (t : Fin n → ℝ) (i : Fin n) : vecnaProb μTime t i ≤ 1 := by
  rw [vecnaProb_apply]; exact measureReal_le_one

/-- Client `i` accumulated gradient sum over its `B i` trials completing within time `t i`. -/
def vecnaClientAccum {E : Type*} {n : ℕ} {Ωg : Fin n → Type*} [AddCommMonoid E]
    (gNode : ∀ i : Fin n, E → Ωg i → E) (t : Fin n → ℝ) (B : Fin n → ℕ) (i : Fin n) (x : E)
    (ω : VecnaSample B Ωg) : E :=
  ∑ j : Fin (B i), if (ω ⟨i, j⟩).2 ≤ t i then gNode i x (ω ⟨i, j⟩).1 else 0

/-- Evaluation formula for `vecnaClientAccum`. -/
@[simp] theorem vecnaClientAccum_apply {E : Type*} {n : ℕ} {Ωg : Fin n → Type*} [AddCommMonoid E]
    (gNode : ∀ i : Fin n, E → Ωg i → E) (t : Fin n → ℝ) (B : Fin n → ℕ) (i : Fin n) (x : E)
    (ω : VecnaSample B Ωg) :
    vecnaClientAccum gNode t B i x ω =
      ∑ j : Fin (B i), if (ω ⟨i, j⟩).2 ≤ t i then gNode i x (ω ⟨i, j⟩).1 else 0 := by rfl

/-- `Vecna SGD` stochastic gradient estimator normalized by expected client batch sizes `p i * B i`:
`g(x, ω) = n⁻¹ • ∑ i, (p i * B i)⁻¹ • ∑ j, I(η_i^j ≤ t i) g_i(x, ξ_i^j)`. -/
def vecnaGrad {E : Type*} {n : ℕ} {Ωg : Fin n → Type*} [AddCommMonoid E] [Module ℝ E]
    (gNode : ∀ i : Fin n, E → Ωg i → E) (t : Fin n → ℝ) (B : Fin n → ℕ) (p : Fin n → ℝ)
    (x : E) (ω : VecnaSample B Ωg) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, (p i * (B i : ℝ))⁻¹ •
    ∑ j : Fin (B i), if (ω ⟨i, j⟩).2 ≤ t i then gNode i x (ω ⟨i, j⟩).1 else 0

/-- Evaluation formula for `vecnaGrad`. -/
@[simp] theorem vecnaGrad_apply {E : Type*} {n : ℕ} {Ωg : Fin n → Type*} [AddCommMonoid E]
    [Module ℝ E] (gNode : ∀ i : Fin n, E → Ωg i → E) (t : Fin n → ℝ) (B : Fin n → ℕ)
    (p : Fin n → ℝ) (x : E) (ω : VecnaSample B Ωg) :
    vecnaGrad gNode t B p x ω =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (p i * (B i : ℝ))⁻¹ •
        ∑ j : Fin (B i), if (ω ⟨i, j⟩).2 ≤ t i then gNode i x (ω ⟨i, j⟩).1 else 0 := by rfl

/-- Decomposition of `vecnaGrad` into averaged normalized `vecnaClientAccum` client sums. -/
theorem vecnaGrad_eq_avg_clientAccum {E : Type*} {n : ℕ} {Ωg : Fin n → Type*}
    [AddCommMonoid E] [Module ℝ E] (gNode : ∀ i : Fin n, E → Ωg i → E) (t : Fin n → ℝ)
    (B : Fin n → ℕ) (p : Fin n → ℝ) (x : E) (ω : VecnaSample B Ωg) :
    vecnaGrad gNode t B p x ω =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (p i * (B i : ℝ))⁻¹ • vecnaClientAccum gNode t B i x ω := by rfl

/-- `Vecna SGD` iterate sequence `x_{k+1} = x_k - γ • vecnaGrad gNode t B p x_k (ξ k ω)`. -/
def vecnaIterates {E Ω : Type*} [AddCommGroup E] [Module ℝ E] (x₀ : E) {n : ℕ}
    {Ωg : Fin n → Type*} (gNode : ∀ i : Fin n, E → Ωg i → E) (t : Fin n → ℝ) (B : Fin n → ℕ)
    (p : Fin n → ℝ) (γ : ℝ) (ξ : ℕ → Ω → VecnaSample B Ωg) : ℕ → Ω → E :=
  Optimization.sgdIterates (fun _ ↦ x₀) (vecnaGrad gNode t B p) γ ξ

/-- Definitional expansion of `vecnaIterates`. -/
theorem vecnaIterates_def {E Ω : Type*} [AddCommGroup E] [Module ℝ E] (x₀ : E) {n : ℕ}
    {Ωg : Fin n → Type*} (gNode : ∀ i : Fin n, E → Ωg i → E) (t : Fin n → ℝ) (B : Fin n → ℕ)
    (p : Fin n → ℝ) (γ : ℝ) (ξ : ℕ → Ω → VecnaSample B Ωg) :
    vecnaIterates x₀ gNode t B p γ ξ =
      Optimization.sgdIterates (fun _ ↦ x₀) (vecnaGrad gNode t B p) γ ξ := by rfl

/-- Initial iterate `vecnaIterates ... 0 ω = x₀`. -/
@[simp] theorem vecnaIterates_zero {E Ω : Type*} [AddCommGroup E] [Module ℝ E] (x₀ : E) {n : ℕ}
    {Ωg : Fin n → Type*} (gNode : ∀ i : Fin n, E → Ωg i → E) (t : Fin n → ℝ) (B : Fin n → ℕ)
    (p : Fin n → ℝ) (γ : ℝ) (ξ : ℕ → Ω → VecnaSample B Ωg) (ω : Ω) :
    vecnaIterates x₀ gNode t B p γ ξ 0 ω = x₀ := by simp [vecnaIterates_def]

/-- One-step update `vecnaIterates ... (k + 1) ω`. -/
@[simp] theorem vecnaIterates_succ {E Ω : Type*} [AddCommGroup E] [Module ℝ E] (x₀ : E) {n : ℕ}
    {Ωg : Fin n → Type*} (gNode : ∀ i : Fin n, E → Ωg i → E) (t : Fin n → ℝ) (B : Fin n → ℕ)
    (p : Fin n → ℝ) (γ : ℝ) (ξ : ℕ → Ω → VecnaSample B Ωg) (k : ℕ) (ω : Ω) :
    vecnaIterates x₀ gNode t B p γ ξ (k + 1) ω =
      vecnaIterates x₀ gNode t B p γ ξ k ω -
        γ • vecnaGrad gNode t B p (vecnaIterates x₀ gNode t B p γ ξ k ω) (ξ k ω) := by
  simp [vecnaIterates_def]

/-- Joint strong measurability of `Function.uncurry (vecnaGrad gNode t B p)` whenever each local
stochastic gradient `Function.uncurry (gNode i)` is strongly measurable. -/
theorem vecnaGrad_stronglyMeasurable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {n : ℕ} {Ωg : Fin n → Type*} [∀ i, MeasurableSpace (Ωg i)]
    {gNode : ∀ i : Fin n, E → Ωg i → E}
    (hg_sm : ∀ i : Fin n, StronglyMeasurable (Function.uncurry (gNode i)))
    (t : Fin n → ℝ) (B : Fin n → ℕ) (p : Fin n → ℝ) :
    StronglyMeasurable (Function.uncurry (vecnaGrad gNode t B p)) := by
  rw [show Function.uncurry (vecnaGrad gNode t B p) =
      fun q : E × VecnaSample B Ωg ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, (p i * (B i : ℝ))⁻¹ •
        ∑ j : Fin (B i), if (q.2 ⟨i, j⟩).2 ≤ t i then gNode i q.1 (q.2 ⟨i, j⟩).1 else 0 from
      funext fun q ↦ vecnaGrad_apply gNode t B p q.1 q.2]
  refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_).const_smul (n : ℝ)⁻¹
  refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_).const_smul (p i * B i)⁻¹
  have hcoord : Measurable (fun q : E × VecnaSample B Ωg ↦ q.2 ⟨i, j⟩) :=
    (measurable_pi_apply (⟨i, j⟩ : Σ a : Fin n, Fin (B a))).comp measurable_snd
  exact ((hg_sm i).comp_measurable (measurable_fst.prodMk (measurable_fst.comp hcoord))).ite
    (measurableSet_Iic.preimage (measurable_snd.comp hcoord)) stronglyMeasurable_const

end VecnaSetup

/-! ### Unbiasedness of the Vecna SGD gradient estimator -/

section Unbiasedness

private def vecnaTrialFun {E : Type*} [Zero E] {n : ℕ} {Ωg : Fin n → Type*}
    (gNode : ∀ i : Fin n, E → Ωg i → E) (t : Fin n → ℝ) (i : Fin n) (x : E) : Ωg i × ℝ → E :=
  fun z ↦ if z.2 ≤ t i then gNode i x z.1 else 0

private lemma memLp_vecnaTrialFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {Ωg : Fin n → Type*} [∀ i, MeasurableSpace (Ωg i)] {ν : ∀ i, Measure (Ωg i)}
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {gradfNode : Fin n → E → E} {gNode : ∀ i : Fin n, E → Ωg i → E} {σSq : ℝ}
    (hvar : ∀ i : Fin n, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) σSq)
    (t : Fin n → ℝ) (i : Fin n) (x : E) :
    MemLp (vecnaTrialFun gNode t i x) 2 ((ν i).prod (μTime i)) := by
  rw [show vecnaTrialFun gNode t i x =
      (Prod.snd ⁻¹' Set.Iic (t i)).indicator (fun z : Ωg i × ℝ ↦ gNode i x z.1) by
    ext z; by_cases hz : z.2 ≤ t i <;> simp [vecnaTrialFun, hz]]
  exact (((hvar i).memLp x).comp_measurePreserving MeasureTheory.measurePreserving_fst).indicator
    (measurableSet_Iic.preimage measurable_snd).nullMeasurableSet

private lemma integral_comp_measurePreserving {α β G : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → G} (hg : AEStronglyMeasurable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  have hg_map : AEStronglyMeasurable g (μ.map f) := by rwa [hf.map_eq]
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg_map]

private lemma integral_vecnaTrialFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {Ωg : Fin n → Type*} [∀ i, MeasurableSpace (Ωg i)]
    {ν : ∀ i, Measure (Ωg i)} [∀ i, IsProbabilityMeasure (ν i)] {μTime : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μTime i)] {gradfNode : Fin n → E → E}
    {gNode : ∀ i : Fin n, E → Ωg i → E} {σSq : ℝ}
    (hvar : ∀ i : Fin n, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) σSq)
    (t : Fin n → ℝ) (i : Fin n) (x : E) :
    ∫ z : Ωg i × ℝ, vecnaTrialFun gNode t i x z ∂((ν i).prod (μTime i)) =
      vecnaProb μTime t i • gradfNode i x := by
  rw [integral_prod _ ((memLp_vecnaTrialFun hvar t i x).integrable one_le_two)]
  simp_rw [show ∀ ξ : Ωg i, (∫ η : ℝ, vecnaTrialFun gNode t i x (ξ, η) ∂(μTime i)) =
      vecnaProb μTime t i • gNode i x ξ from fun ξ ↦ by
    rw [show (fun η : ℝ ↦ vecnaTrialFun gNode t i x (ξ, η)) =
          (Set.Iic (t i)).indicator (fun _ ↦ gNode i x ξ) by
        ext η; by_cases hη : η ≤ t i <;> simp [vecnaTrialFun, hη],
      integral_indicator_const (gNode i x ξ) measurableSet_Iic, vecnaProb_apply]]
  rw [integral_smul, (hvar i).integral_eq x]

/-- Gradient of `heterogObjective fNode` as the uniform average of per-worker gradients. -/
theorem gradient_heterogObjective_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {fNode : Fin n → E → ℝ} {gradfNode : Fin n → E → E} {x : E}
    (hgrad : ∀ i : Fin n, HasGradientAt (fNode i) (gradfNode i x) x) :
    gradient (heterogObjective fNode) x = (n : ℝ)⁻¹ • ∑ i : Fin n, gradfNode i x := by
  rw [show heterogObjective fNode = fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, fNode i y from
      funext fun y ↦ heterogObjective_apply fNode y,
    PaperLib.Optimization.gradient_avg fNode fun i ↦ (hgrad i).differentiableAt]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hgrad i).gradient

/-- Unbiasedness of `vecnaGrad` under `vecnaStepMeasure`:
`E[vecnaGrad gNode t B p x] = n⁻¹ • ∑ i, gradfNode i x`. -/
theorem lemma_heteromindflayer_unbiased {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ} {Ωg : Fin n → Type*}
    [∀ i, MeasurableSpace (Ωg i)] {ν : ∀ i, Measure (Ωg i)} [∀ i, IsProbabilityMeasure (ν i)]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {gradfNode : Fin n → E → E} {gNode : ∀ i : Fin n, E → Ωg i → E} {σSq : ℝ}
    (hvar : ∀ i : Fin n, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) σSq)
    {t : Fin n → ℝ} {B : Fin n → ℕ} {p : Fin n → ℝ} (hB : ∀ i : Fin n, 0 < B i)
    (hp : ∀ i : Fin n, p i = vecnaProb μTime t i) (hp_pos : ∀ i : Fin n, 0 < p i) (x : E) :
    ∫ ω, vecnaGrad gNode t B p x ω ∂(vecnaStepMeasure ν μTime B) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gradfNode i x := by
  let μStep := vecnaStepMeasure ν μTime B
  have hmp : ∀ idx : (Σ i : Fin n, Fin (B i)),
      MeasurePreserving (fun ω : VecnaSample B Ωg ↦ ω idx) μStep ((ν idx.1).prod (μTime idx.1)) :=
    fun idx ↦ measurePreserving_eval (fun q ↦ (ν q.1).prod (μTime q.1)) idx
  have htrial_int : ∀ i : Fin n, ∀ j : Fin (B i),
      Integrable (fun ω : VecnaSample B Ωg ↦ vecnaTrialFun gNode t i x (ω ⟨i, j⟩)) μStep :=
    fun i j ↦ ((memLp_vecnaTrialFun hvar t i x).comp_measurePreserving
      (hmp ⟨i, j⟩)).integrable one_le_two
  have htrial_eq : ∀ i : Fin n, ∀ j : Fin (B i),
      ∫ ω : VecnaSample B Ωg, vecnaTrialFun gNode t i x (ω ⟨i, j⟩) ∂μStep =
        p i • gradfNode i x := fun i j ↦ by
    rw [integral_comp_measurePreserving (hmp ⟨i, j⟩)
      (memLp_vecnaTrialFun hvar t i x).aestronglyMeasurable,
      integral_vecnaTrialFun hvar t i x, hp i]
  have hfun : vecnaGrad gNode t B p x =
      fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, (p i * (B i : ℝ))⁻¹ •
        ∑ j : Fin (B i), vecnaTrialFun gNode t i x (ω ⟨i, j⟩) := rfl
  rw [hfun, integral_smul, integral_finsetSum Finset.univ]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul, integral_finsetSum Finset.univ fun j _ ↦ htrial_int i j]
    simp_rw [htrial_eq i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hBi : (B i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hB i).ne'
    have hpi : p i ≠ 0 := (hp_pos i).ne'
    rw [show (p i * (B i : ℝ))⁻¹ * ((B i : ℝ) * p i) = 1 by field_simp [hpi, hBi], one_smul]
  · exact fun i _ ↦ (integrable_finsetSum Finset.univ fun j _ ↦ htrial_int i j).smul _

/-- Unbiasedness of `vecnaGrad` directly against `gradient (heterogObjective fNode) x`. -/
theorem lemma_heteromindflayer_unbiased_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ} {Ωg : Fin n → Type*}
    [∀ i, MeasurableSpace (Ωg i)] {ν : ∀ i, Measure (Ωg i)} [∀ i, IsProbabilityMeasure (ν i)]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)] {fNode : Fin n → E → ℝ}
    {gradfNode : Fin n → E → E} {gNode : ∀ i : Fin n, E → Ωg i → E} {σSq : ℝ}
    (hvar : ∀ i : Fin n, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) σSq)
    {t : Fin n → ℝ} {B : Fin n → ℕ} {p : Fin n → ℝ} (hB : ∀ i : Fin n, 0 < B i)
    (hp : ∀ i : Fin n, p i = vecnaProb μTime t i) (hp_pos : ∀ i : Fin n, 0 < p i) (x : E)
    (hgrad : ∀ i : Fin n, HasGradientAt (fNode i) (gradfNode i x) x) :
    ∫ ω, vecnaGrad gNode t B p x ω ∂(vecnaStepMeasure ν μTime B) =
      gradient (heterogObjective fNode) x := by
  rw [lemma_heteromindflayer_unbiased hvar hB hp hp_pos x, gradient_heterogObjective_eq hgrad]

end Unbiasedness

/-! ### Heterogeneity gap, second-moment bound, and `(A, B, C)` condition -/

section VarianceBound

/-- Heterogeneous infimum gap `Δ^{inf} := ∑ i : Fin n, (fInf - fNodeInf i)`. -/
def deltaInf {n : ℕ} (fInf : ℝ) (fNodeInf : Fin n → ℝ) : ℝ := ∑ i : Fin n, (fInf - fNodeInf i)

/-- Evaluation formula for `deltaInf`. -/
@[simp] theorem deltaInf_apply {n : ℕ} (fInf : ℝ) (fNodeInf : Fin n → ℝ) :
    deltaInf fInf fNodeInf = ∑ i : Fin n, (fInf - fNodeInf i) := by rfl

/-- Nonnegativity of `deltaInf` when `0 < n`, `fInf` is the greatest lower bound of
`heterogObjective fNode`, and each `fNodeInf i` globally lower-bounds `fNode i`. -/
theorem deltaInf_nonneg {E : Type*} {n : ℕ} (hn : 0 < n) {fNode : Fin n → E → ℝ}
    {fInf : ℝ} {fNodeInf : Fin n → ℝ} (hfInf : IsGLB (Set.range (heterogObjective fNode)) fInf)
    (hlowNode : ∀ i : Fin n, ∀ y : E, fNodeInf i ≤ fNode i y) :
    0 ≤ deltaInf fInf fNodeInf := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hle : (n : ℝ)⁻¹ * ∑ i : Fin n, fNodeInf i ≤ fInf := hfInf.2 fun _ ⟨y, hy⟩ ↦ by
    rw [← hy, heterogObjective_apply]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hlowNode i y)
      (inv_nonneg.2 hn_pos.le)
  have hmul := mul_le_mul_of_nonneg_left hle hn_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
  rw [deltaInf_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- First expected-smoothness constant `α = (L / n) * max_i ((1 - p i) / (p i * B i))` for
`Vecna SGD` (`0` when `n = 0`). -/
def vecnaAlpha {n : ℕ} (L : ℝ) (p : Fin n → ℝ) (B : Fin n → ℕ) : ℝ :=
  if h : 0 < n then
    (L / n) * Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ (1 - p i) / (p i * B i))
  else 0

/-- Definitional expansion of `vecnaAlpha`. -/
theorem vecnaAlpha_def {n : ℕ} (L : ℝ) (p : Fin n → ℝ) (B : Fin n → ℕ) :
    vecnaAlpha L p B = if h : 0 < n then
      (L / n) * Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ (1 - p i) / (p i * B i))
    else 0 := by rfl

/-- Evaluation formula for `vecnaAlpha` when `0 < n`. -/
theorem vecnaAlpha_eq_of_pos {n : ℕ} (hn : 0 < n) (L : ℝ) (p : Fin n → ℝ) (B : Fin n → ℕ) :
    vecnaAlpha L p B =
      (L / n) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (1 - p i) / (p i * B i)) :=
  by simp [vecnaAlpha_def, hn]

/-- Nonnegativity of `vecnaAlpha` under `0 ≤ L` and `0 ≤ p i ≤ 1`. -/
theorem vecnaAlpha_nonneg {n : ℕ} {L : ℝ} {p : Fin n → ℝ} (B : Fin n → ℕ) (hL : 0 ≤ L)
    (hp0 : ∀ i : Fin n, 0 ≤ p i) (hp1 : ∀ i : Fin n, p i ≤ 1) : 0 ≤ vecnaAlpha L p B := by
  by_cases hn : 0 < n
  · rw [vecnaAlpha_eq_of_pos hn]
    exact mul_nonneg (div_nonneg hL (Nat.cast_nonneg n))
      (Finset.le_sup'_of_le (f := fun i ↦ (1 - p i) / (p i * B i))
        (Finset.mem_univ (⟨0, hn⟩ : Fin n))
        (div_nonneg (sub_nonneg.2 (hp1 _)) (mul_nonneg (hp0 _) (Nat.cast_nonneg _))))
  · simp [vecnaAlpha_def, hn]

/-- Additive variance constant
`ζ = σ² / n² * ∑ i, (p i * B i)⁻¹ + (2 * L / n) * max_i ((1 - p i) / (p i * B i)) * Δ^{inf}`
(`0` when `n = 0`). -/
def vecnaZeta {n : ℕ} (L σSq : ℝ) (p : Fin n → ℝ) (B : Fin n → ℕ) (deltaInfVal : ℝ) : ℝ :=
  if h : 0 < n then
    σSq / (n : ℝ) ^ 2 * ∑ i : Fin n, (p i * (B i : ℝ))⁻¹ +
      (2 * L / n) * Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
        (fun i ↦ (1 - p i) / (p i * (B i : ℝ))) * deltaInfVal
  else 0

/-- Definitional expansion of `vecnaZeta`. -/
theorem vecnaZeta_def {n : ℕ} (L σSq : ℝ) (p : Fin n → ℝ) (B : Fin n → ℕ) (deltaInfVal : ℝ) :
    vecnaZeta L σSq p B deltaInfVal = if h : 0 < n then
      σSq / (n : ℝ) ^ 2 * ∑ i : Fin n, (p i * (B i : ℝ))⁻¹ +
        (2 * L / n) * Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
          (fun i ↦ (1 - p i) / (p i * (B i : ℝ))) * deltaInfVal
    else 0 := by rfl

/-- Evaluation formula for `vecnaZeta` when `0 < n`. -/
theorem vecnaZeta_eq_of_pos {n : ℕ} (hn : 0 < n) (L σSq : ℝ) (p : Fin n → ℝ) (B : Fin n → ℕ)
    (deltaInfVal : ℝ) :
    vecnaZeta L σSq p B deltaInfVal =
      σSq / (n : ℝ) ^ 2 * ∑ i : Fin n, (p i * (B i : ℝ))⁻¹ +
        (2 * L / n) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i ↦ (1 - p i) / (p i * (B i : ℝ))) * deltaInfVal := by simp [vecnaZeta_def, hn]

/-- Nonnegativity of `vecnaZeta` under `0 ≤ L`, `0 ≤ σSq`, `0 ≤ p i ≤ 1`, and `0 ≤ deltaInfVal`. -/
theorem vecnaZeta_nonneg {n : ℕ} {L σSq deltaInfVal : ℝ} {p : Fin n → ℝ} (B : Fin n → ℕ)
    (hL : 0 ≤ L) (hσ : 0 ≤ σSq) (hp0 : ∀ i : Fin n, 0 ≤ p i) (hp1 : ∀ i : Fin n, p i ≤ 1)
    (hδ : 0 ≤ deltaInfVal) : 0 ≤ vecnaZeta L σSq p B deltaInfVal := by
  by_cases hn : 0 < n
  · rw [vecnaZeta_eq_of_pos hn]
    have hsup : 0 ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ (1 - p i) / (p i * (B i : ℝ))) :=
      Finset.le_sup'_of_le (f := fun i ↦ (1 - p i) / (p i * (B i : ℝ)))
        (Finset.mem_univ (⟨0, hn⟩ : Fin n))
        (div_nonneg (sub_nonneg.2 (hp1 _)) (mul_nonneg (hp0 _) (Nat.cast_nonneg _)))
    exact add_nonneg (mul_nonneg (div_nonneg hσ (sq_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ inv_nonneg.2 (mul_nonneg (hp0 i) (Nat.cast_nonneg _))))
      (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hL) (Nat.cast_nonneg n)) hsup)
        hδ)
  · simp [vecnaZeta_def, hn]

private lemma integral_norm_sq_vecnaTrialFun_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ} {Ωg : Fin n → Type*}
    [∀ i, MeasurableSpace (Ωg i)] {ν : ∀ i, Measure (Ωg i)} [∀ i, IsProbabilityMeasure (ν i)]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {gradfNode : Fin n → E → E} {gNode : ∀ i : Fin n, E → Ωg i → E} {σSq : ℝ}
    (hvar : ∀ i : Fin n, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) σSq)
    (t : Fin n → ℝ) (i : Fin n) (x : E) :
    ∫ z : Ωg i × ℝ, ‖vecnaTrialFun gNode t i x z‖ ^ 2 ∂((ν i).prod (μTime i)) ≤
      vecnaProb μTime t i * (‖gradfNode i x‖ ^ 2 + σSq) := by
  rw [integral_prod _ ((memLp_vecnaTrialFun hvar t i x).integrable_norm_pow (by norm_num))]
  simp_rw [show ∀ ξ : Ωg i, (∫ η : ℝ, ‖vecnaTrialFun gNode t i x (ξ, η)‖ ^ 2 ∂(μTime i)) =
      vecnaProb μTime t i * ‖gNode i x ξ‖ ^ 2 from fun ξ ↦ by
    rw [show (fun η : ℝ ↦ ‖vecnaTrialFun gNode t i x (ξ, η)‖ ^ 2) =
          (Set.Iic (t i)).indicator (fun _ ↦ ‖gNode i x ξ‖ ^ 2) by
        ext η; by_cases hη : η ≤ t i <;> simp [vecnaTrialFun, hη],
      integral_indicator_const (‖gNode i x ξ‖ ^ 2) measurableSet_Iic, vecnaProb_apply, smul_eq_mul],
    integral_const_mul]
  have hvar_bd : ∫ ξ : Ωg i, ‖gNode i x ξ‖ ^ 2 ∂(ν i) ≤ ‖gradfNode i x‖ ^ 2 + σSq := by
    rw [Optimization.integral_norm_sq_eq_norm_integral_sq_add_variance ((hvar i).memLp x),
      (hvar i).integral_eq x]
    linarith [(hvar i).variance_le x]
  exact mul_le_mul_of_nonneg_left hvar_bd (vecnaProb_nonneg μTime t i)

private lemma vecnaGrad_eq_sum_sigma {E : Type*} {n : ℕ} {Ωg : Fin n → Type*}
    [AddCommMonoid E] [Module ℝ E] (gNode : ∀ i : Fin n, E → Ωg i → E) (t : Fin n → ℝ)
    (B : Fin n → ℕ) (p : Fin n → ℝ) (x : E) (ω : VecnaSample B Ωg) :
    vecnaGrad gNode t B p x ω =
      ∑ idx : (Σ i : Fin n, Fin (B i)),
        ((n : ℝ)⁻¹ * (p idx.1 * (B idx.1 : ℝ))⁻¹) • vecnaTrialFun gNode t idx.1 x (ω idx) := by
  rw [vecnaGrad_apply, Finset.smul_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, Finset.smul_sum]; rfl

/-- Square-integrability (`MemLp _ 2`) of `vecnaGrad gNode t B p x` under `vecnaStepMeasure`. -/
theorem vecnaGrad_memLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {Ωg : Fin n → Type*} [∀ i, MeasurableSpace (Ωg i)] {ν : ∀ i, Measure (Ωg i)}
    [∀ i, IsProbabilityMeasure (ν i)] {μTime : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μTime i)] {gradfNode : Fin n → E → E}
    {gNode : ∀ i : Fin n, E → Ωg i → E} {σSq : ℝ}
    (hvar : ∀ i : Fin n, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) σSq)
    (t : Fin n → ℝ) (B : Fin n → ℕ) (p : Fin n → ℝ) (x : E) :
    MemLp (vecnaGrad gNode t B p x) 2 (vecnaStepMeasure ν μTime B) := by
  rw [show vecnaGrad gNode t B p x = ∑ idx ∈ (Finset.univ : Finset (Σ i : Fin n, Fin (B i))),
        fun ω : VecnaSample B Ωg ↦ ((n : ℝ)⁻¹ * (p idx.1 * (B idx.1 : ℝ))⁻¹) •
          vecnaTrialFun gNode t idx.1 x (ω idx) by
    ext ω; simpa [Finset.sum_apply] using vecnaGrad_eq_sum_sigma gNode t B p x ω]
  exact memLp_finsetSum' Finset.univ fun idx _ ↦
    ((memLp_vecnaTrialFun hvar t idx.1 x).comp_measurePreserving
      (measurePreserving_eval (fun q ↦ (ν q.1).prod (μTime q.1)) idx)).const_smul _

/-- Second-moment variance bound for `Vecna SGD`:
`E[‖vecnaGrad x‖²] ≤ 2 α (f(x) - f^{inf}) + ‖∇ f(x)‖² + ζ`. -/
theorem lemma_heteromindflayer_variance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 0 < n) {Ωg : Fin n → Type*} [∀ i, MeasurableSpace (Ωg i)]
    {ν : ∀ i, Measure (Ωg i)} [∀ i, IsProbabilityMeasure (ν i)] {μTime : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μTime i)] {L fInf σSq : ℝ} {fNode : Fin n → E → ℝ}
    {gradfNode : Fin n → E → E} {fNodeInf : Fin n → ℝ} {gNode : ∀ i : Fin n, E → Ωg i → E}
    (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fNode i) (gradfNode i))
    (hfInf : IsGLB (Set.range (heterogObjective fNode)) fInf)
    (hlowNode : ∀ i : Fin n, ∀ y : E, fNodeInf i ≤ fNode i y)
    (hvar : ∀ i : Fin n, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) σSq)
    {t : Fin n → ℝ} {B : Fin n → ℕ} {p : Fin n → ℝ} (hB : ∀ i : Fin n, 0 < B i)
    (hp : ∀ i : Fin n, p i = vecnaProb μTime t i) (hp_pos : ∀ i : Fin n, 0 < p i) (x : E) :
    ∫ ω, ‖vecnaGrad gNode t B p x ω‖ ^ 2 ∂(vecnaStepMeasure ν μTime B) ≤
      2 * vecnaAlpha L p B * (heterogObjective fNode x - fInf) +
        ‖gradient (heterogObjective fNode) x‖ ^ 2 +
        vecnaZeta L σSq p B (deltaInf fInf fNodeInf) := by
  let μStep := vecnaStepMeasure ν μTime B
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hL : 0 ≤ L := (hf ⟨0, hn⟩).nonneg
  let c : Fin n → ℝ := fun i ↦ (n : ℝ)⁻¹ * (p i * (B i : ℝ))⁻¹
  let Z : ∀ idx : (Σ i : Fin n, Fin (B i)), Ωg idx.1 × ℝ → E :=
    fun idx z ↦ c idx.1 • vecnaTrialFun gNode t idx.1 x z
  let X : (Σ i : Fin n, Fin (B i)) → VecnaSample B Ωg → E := fun idx ω ↦ Z idx (ω idx)
  have hZ_L2 : ∀ idx, MemLp (Z idx) 2 ((ν idx.1).prod (μTime idx.1)) := fun idx ↦
    (memLp_vecnaTrialFun hvar t idx.1 x).const_smul (c idx.1)
  have hmp : ∀ idx : (Σ i : Fin n, Fin (B i)),
      MeasurePreserving (fun ω : VecnaSample B Ωg ↦ ω idx) μStep ((ν idx.1).prod (μTime idx.1)) :=
    fun idx ↦ measurePreserving_eval (fun q ↦ (ν q.1).prod (μTime q.1)) idx
  have hX_L2 : ∀ idx, MemLp (X idx) 2 μStep := fun idx ↦
    (hZ_L2 idx).comp_measurePreserving (hmp idx)
  have hX_indep : Pairwise fun a b ↦ IndepFun (X a) (X b) μStep := by
    have hi : iIndepFun (fun idx (ω : VecnaSample B Ωg) ↦ Z idx (ω idx)) μStep := by
      simpa [μStep, vecnaStepMeasure_def] using
        iIndepFun_pi (μ := fun q : (Σ i : Fin n, Fin (B i)) ↦ (ν q.1).prod (μTime q.1))
          (X := Z) fun idx ↦ (hZ_L2 idx).aestronglyMeasurable.aemeasurable
    exact fun a b hab ↦ hi.indepFun hab
  have hgrad_eq : vecnaGrad gNode t B p x = fun ω ↦ ∑ idx, X idx ω :=
    funext fun ω ↦ vecnaGrad_eq_sum_sigma gNode t B p x ω
  have hdecomp := Optimization.integral_norm_sum_sq_of_indepFun hX_indep hX_L2
  have hmean_X : ∀ idx : (Σ i : Fin n, Fin (B i)),
      ∫ ω, X idx ω ∂μStep = (c idx.1 * p idx.1) • gradfNode idx.1 x := fun idx ↦ by
    rw [integral_comp_measurePreserving (hmp idx) (hZ_L2 idx).aestronglyMeasurable]
    simp only [Z, integral_smul, integral_vecnaTrialFun hvar t idx.1 x, hp idx.1, smul_smul]
  have hsum_mean : ∑ idx, ∫ ω, X idx ω ∂μStep = gradient (heterogObjective fNode) x := by
    have hgrad_node : ∀ i : Fin n, HasGradientAt (fNode i) (gradfNode i x) x := fun i ↦
      hasGradientAt_iff_hasFDerivAt.2 (((hf i).hasFDerivAt x).congr_fderiv (by ext v; simp))
    rw [gradient_heterogObjective_eq hgrad_node, Finset.smul_sum]
    simp_rw [hmean_X, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hBi : (B i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hB i).ne'
    have hpi : p i ≠ 0 := (hp_pos i).ne'
    rw [show (B i : ℝ) * (c i * p i) = (n : ℝ)⁻¹ by dsimp [c]; field_simp [hpi, hBi]]
  have hvar_idx : ∀ idx : (Σ i : Fin n, Fin (B i)),
      ∫ ω, ‖X idx ω‖ ^ 2 ∂μStep - ‖∫ ω, X idx ω ∂μStep‖ ^ 2 ≤
        (n : ℝ)⁻¹ ^ 2 * (p idx.1 * (B idx.1 : ℝ) ^ 2)⁻¹ *
          (σSq + (1 - p idx.1) * ‖gradfNode idx.1 x‖ ^ 2) := fun idx ↦ by
    have hsq_le : ∫ ω, ‖X idx ω‖ ^ 2 ∂μStep ≤
        (c idx.1) ^ 2 * (p idx.1 * (‖gradfNode idx.1 x‖ ^ 2 + σSq)) := by
      have haesm : AEStronglyMeasurable (fun z : Ωg idx.1 × ℝ ↦ ‖Z idx z‖ ^ 2)
          ((ν idx.1).prod (μTime idx.1)) := (hZ_L2 idx).aestronglyMeasurable.norm.pow 2
      rw [integral_comp_measurePreserving (hmp idx) haesm]
      simp_rw [Z, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul, hp idx.1]
      exact mul_le_mul_of_nonneg_left
        (integral_norm_sq_vecnaTrialFun_le hvar t idx.1 x) (sq_nonneg _)
    have hnorm_mean : ‖∫ ω, X idx ω ∂μStep‖ ^ 2 =
        (c idx.1 * p idx.1) ^ 2 * ‖gradfNode idx.1 x‖ ^ 2 := by
      rw [hmean_X, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hBi : (B idx.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hB idx.1).ne'
    have hpi : p idx.1 ≠ 0 := (hp_pos idx.1).ne'
    have halg : (c idx.1) ^ 2 * (p idx.1 * (‖gradfNode idx.1 x‖ ^ 2 + σSq)) -
        (c idx.1 * p idx.1) ^ 2 * ‖gradfNode idx.1 x‖ ^ 2 =
        (n : ℝ)⁻¹ ^ 2 * (p idx.1 * (B idx.1 : ℝ) ^ 2)⁻¹ *
          (σSq + (1 - p idx.1) * ‖gradfNode idx.1 x‖ ^ 2) := by
      dsimp [c]; field_simp [hpi, hBi]; ring
    linarith
  have hvar_sum :
      ∑ idx, (∫ ω, ‖X idx ω‖ ^ 2 ∂μStep - ‖∫ ω, X idx ω ∂μStep‖ ^ 2) ≤
        σSq / (n : ℝ) ^ 2 * ∑ i : Fin n, (p i * (B i : ℝ))⁻¹ +
          (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ((1 - p i) / (p i * B i)) * ‖gradfNode i x‖ ^ 2 :=
    calc ∑ idx, (∫ ω, ‖X idx ω‖ ^ 2 ∂μStep - ‖∫ ω, X idx ω ∂μStep‖ ^ 2)
        ≤ ∑ idx : (Σ i : Fin n, Fin (B i)),
            ((n : ℝ)⁻¹ ^ 2 * (p idx.1 * (B idx.1 : ℝ) ^ 2)⁻¹ *
              (σSq + (1 - p idx.1) * ‖gradfNode idx.1 x‖ ^ 2)) :=
          Finset.sum_le_sum fun idx _ ↦ hvar_idx idx
      _ = ∑ i : Fin n, (B i : ℝ) * ((n : ℝ)⁻¹ ^ 2 * (p i * (B i : ℝ) ^ 2)⁻¹ *
            (σSq + (1 - p i) * ‖gradfNode i x‖ ^ 2)) := by
          rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = σSq / (n : ℝ) ^ 2 * ∑ i : Fin n, (p i * (B i : ℝ))⁻¹ +
            (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ((1 - p i) / (p i * B i)) * ‖gradfNode i x‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hBi : (B i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hB i).ne'
          have hpi : p i ≠ 0 := (hp_pos i).ne'
          field_simp [hn_pos.ne', hpi, hBi]
  let M : ℝ := Finset.univ.sup' hne (fun i ↦ (1 - p i) / (p i * (B i : ℝ)))
  have hM_nn : 0 ≤ M := Finset.le_sup'_of_le (f := fun i ↦ (1 - p i) / (p i * B i))
    (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    (div_nonneg (sub_nonneg.2 (hp _ ▸ vecnaProb_le_one μTime t _))
      (mul_nonneg (hp_pos _).le (Nat.cast_nonneg _)))
  have hhet_term :
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ((1 - p i) / (p i * B i)) * ‖gradfNode i x‖ ^ 2 ≤
        2 * vecnaAlpha L p B * (heterogObjective fNode x - fInf) +
          (2 * L / n) * M * deltaInf fInf fNodeInf := by
    have h1 : ∑ i : Fin n, ((1 - p i) / (p i * B i)) * ‖gradfNode i x‖ ^ 2 ≤
        ∑ i : Fin n, M * (2 * L * (fNode i x - fNodeInf i)) := Finset.sum_le_sum fun i _ ↦
      mul_le_mul (Finset.le_sup' (fun j ↦ (1 - p j) / (p j * B j)) (Finset.mem_univ i))
        (PaperLib.Optimization.HasLipschitzGrad.norm_grad_sq_le_two_mul_sub (hf i)
          (hlowNode i) x) (sq_nonneg _) hM_nn
    have h2 : (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, M * (2 * L * (fNode i x - fNodeInf i)) =
        (2 * L / n) * M * (heterogObjective fNode x - fInf) +
          (2 * L / n) * M * ((n : ℝ)⁻¹ * deltaInf fInf fNodeInf) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum,
        show ∑ i : Fin n, (fNode i x - fNodeInf i) =
          (∑ i : Fin n, fNode i x) - (n : ℝ) * fInf + deltaInf fInf fNodeInf by
        rw [deltaInf_apply, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring,
        heterogObjective_apply]
      field_simp [hn_pos.ne']
    have h3 : (2 * L / n) * M * ((n : ℝ)⁻¹ * deltaInf fInf fNodeInf) ≤
        (2 * L / n) * M * deltaInf fInf fNodeInf :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (deltaInf_nonneg hn hfInf hlowNode)
          (inv_le_one_of_one_le₀ (by exact_mod_cast hn)))
        (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hL) hn_pos.le) hM_nn)
    rw [show 2 * vecnaAlpha L p B = (2 * L / n) * M by
      rw [vecnaAlpha_eq_of_pos hn]; change 2 * ((L / n) * M) = (2 * L / n) * M; ring]
    exact ((mul_le_mul_of_nonneg_left h1 (sq_nonneg (n : ℝ)⁻¹)).trans_eq h2).trans (by linarith)
  rw [hgrad_eq, hdecomp, hsum_mean, vecnaZeta_eq_of_pos hn]
  change ‖gradient (heterogObjective fNode) x‖ ^ 2 +
      ∑ idx, (∫ ω, ‖X idx ω‖ ^ 2 ∂μStep - ‖∫ ω, X idx ω ∂μStep‖ ^ 2) ≤
      2 * vecnaAlpha L p B * (heterogObjective fNode x - fInf) +
        ‖gradient (heterogObjective fNode) x‖ ^ 2 +
        (σSq / (n : ℝ) ^ 2 * ∑ i : Fin n, (p i * (B i : ℝ))⁻¹ +
          (2 * L / n) * M * deltaInf fInf fNodeInf)
  linarith

/-- `vecnaGrad` satisfies `Optimization.IsStochasticGradABC` with `A = vecnaAlpha L p B`,
`B = 1`, and `C = vecnaZeta L σSq p B (deltaInf fInf fNodeInf)`. -/
theorem vecnaGrad_isStochasticGradABC {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 0 < n) {Ωg : Fin n → Type*} [∀ i, MeasurableSpace (Ωg i)]
    {ν : ∀ i, Measure (Ωg i)} [∀ i, IsProbabilityMeasure (ν i)] {μTime : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μTime i)] {L fInf σSq : ℝ} {fNode : Fin n → E → ℝ}
    {gradfNode : Fin n → E → E} {fNodeInf : Fin n → ℝ} {gNode : ∀ i : Fin n, E → Ωg i → E}
    (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fNode i) (gradfNode i))
    (hfInf : IsGLB (Set.range (heterogObjective fNode)) fInf)
    (hlowNode : ∀ i : Fin n, ∀ y : E, fNodeInf i ≤ fNode i y)
    (hvar : ∀ i : Fin n, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) σSq)
    {t : Fin n → ℝ} {B : Fin n → ℕ} {p : Fin n → ℝ} (hB : ∀ i : Fin n, 0 < B i)
    (hp : ∀ i : Fin n, p i = vecnaProb μTime t i) (hp_pos : ∀ i : Fin n, 0 < p i) :
    Optimization.IsStochasticGradABC (heterogObjective fNode)
      (gradient (heterogObjective fNode)) fInf (vecnaAlpha L p B) 1
      (vecnaZeta L σSq p B (deltaInf fInf fNodeInf))
      (vecnaGrad gNode t B p) (vecnaStepMeasure ν μTime B) := by
  have hL : 0 ≤ L := (hf ⟨0, hn⟩).nonneg
  have hσ : 0 ≤ σSq := (hvar ⟨0, hn⟩).nonneg
  have hp0 : ∀ i : Fin n, 0 ≤ p i := fun i ↦ (hp_pos i).le
  have hp1 : ∀ i : Fin n, p i ≤ 1 := fun i ↦ hp i ▸ vecnaProb_le_one μTime t i
  rw [Optimization.isStochasticGradABC_iff]
  refine ⟨vecnaAlpha_nonneg B hL hp0 hp1, zero_le_one,
    vecnaZeta_nonneg B hL hσ hp0 hp1 (deltaInf_nonneg hn hfInf hlowNode),
    fun x ↦ vecnaGrad_memLp hvar t B p x, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact lemma_heteromindflayer_unbiased_gradient hvar hB hp hp_pos x fun i ↦
      hasGradientAt_iff_hasFDerivAt.2 (((hf i).hasFDerivAt x).congr_fderiv (by ext v; simp))
  · linarith [lemma_heteromindflayer_variance hn hf hfInf hlowNode hvar hB hp hp_pos x]

end VarianceBound

/-! ### Convergence rate of Vecna SGD -/

section ConvergenceTheory

/-- Iteration lower bound `(12 * Δ * L / ε) * max 1 (max (12 * Δ * α / ε) (2 * ζ / ε))` for
`Vecna SGD`. -/
def vecnaIterBound {n : ℕ} (L σSq Δ deltaInfVal ε : ℝ) (p : Fin n → ℝ) (B : Fin n → ℕ) : ℝ :=
  (12 * Δ * L / ε) *
    max 1 (max (12 * Δ * vecnaAlpha L p B / ε) (2 * vecnaZeta L σSq p B deltaInfVal / ε))

/-- Evaluation formula for `vecnaIterBound`. -/
@[simp] theorem vecnaIterBound_apply {n : ℕ} (L σSq Δ deltaInfVal ε : ℝ) (p : Fin n → ℝ)
    (B : Fin n → ℕ) :
    vecnaIterBound L σSq Δ deltaInfVal ε p B = (12 * Δ * L / ε) *
      max 1 (max (12 * Δ * vecnaAlpha L p B / ε)
        (2 * vecnaZeta L σSq p B deltaInfVal / ε)) := by rfl

/-- Nonnegativity of `vecnaIterBound` when `0 ≤ L`, `0 ≤ Δ`, and `0 ≤ ε`. -/
theorem vecnaIterBound_nonneg {n : ℕ} {L σSq Δ deltaInfVal ε : ℝ} (p : Fin n → ℝ) (B : Fin n → ℕ)
    (hL : 0 ≤ L) (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε) : 0 ≤ vecnaIterBound L σSq Δ deltaInfVal ε p B := by
  rw [vecnaIterBound_apply]
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΔ) hL) hε)
    (le_trans zero_le_one (le_max_left _ _))

private lemma heterogObjective_hasLipschitzGrad_of_node {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ} {L : ℝ} {fNode : Fin n → E → ℝ}
    {gradfNode : Fin n → E → E} (hL : 0 ≤ L)
    (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fNode i) (gradfNode i)) :
    TauCeti.HasLipschitzGrad L (heterogObjective fNode) (gradient (heterogObjective fNode)) :=
  heterogObjective_hasLipschitzGrad hL fun i ↦ by
    rw [show gradient (fNode i) = gradfNode i from
      funext fun y ↦ PaperLib.Optimization.HasLipschitzGrad.gradient_eq (hf i) y]
    exact hf i

/-- **Iteration convergence of Vecna SGD**:
with `γ = Optimization.sgdStepSize L (vecnaAlpha L p B) 1 (vecnaZeta ...) ε K` and
`K ≥ vecnaIterBound ...`, some iterate `k ≤ K` satisfies `E[‖∇ f(x_k)‖²] ≤ ε`. -/
theorem theorem_heteromindflayer_convergence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 0 < n) {Ωg : Fin n → Type*} [∀ i, MeasurableSpace (Ωg i)]
    {ν : ∀ i, Measure (Ωg i)} [∀ i, IsProbabilityMeasure (ν i)] {μTime : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μTime i)] {L fInf σSq ε : ℝ} {fNode : Fin n → E → ℝ}
    {gradfNode : Fin n → E → E} {fNodeInf : Fin n → ℝ} {gNode : ∀ i : Fin n, E → Ωg i → E}
    (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fNode i) (gradfNode i))
    (hfInf : IsGLB (Set.range (heterogObjective fNode)) fInf)
    (hlowNode : ∀ i : Fin n, ∀ y : E, fNodeInf i ≤ fNode i y)
    (hvar : ∀ i : Fin n, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) σSq)
    (hg_sm : ∀ i : Fin n, StronglyMeasurable (Function.uncurry (gNode i)))
    (hL : 0 < L) (hε : 0 < ε) {t : Fin n → ℝ} {B : Fin n → ℕ} {p : Fin n → ℝ}
    (hB : ∀ i : Fin n, 0 < B i) (hp : ∀ i : Fin n, p i = vecnaProb μTime t i)
    (hp_pos : ∀ i : Fin n, 0 < p i) (x₀ : E) {K : ℕ}
    (hK : (12 * initialGap (heterogObjective fNode) fInf x₀ * L / ε) *
      max 1 (max (12 * initialGap (heterogObjective fNode) fInf x₀ * vecnaAlpha L p B / ε)
        (2 * vecnaZeta L σSq p B (deltaInf fInf fNodeInf) / ε)) ≤ K) :
    ∃ k ≤ K,
      ∫ ω : ℕ → VecnaSample B Ωg,
        ‖gradient (heterogObjective fNode)
          (vecnaIterates x₀ gNode t B p
            (Optimization.sgdStepSize L (vecnaAlpha L p B) 1
              (vecnaZeta L σSq p B (deltaInf fInf fNodeInf)) ε K)
            (fun m ω ↦ ω m) k ω)‖ ^ 2
          ∂(Measure.infinitePi (fun _ ↦ vecnaStepMeasure ν μTime B)) ≤ ε :=
  Optimization.sgd_abc_convergence_infinitePi (heterogObjective_hasLipschitzGrad_of_node hL.le hf)
    (fun x ↦ hfInf.1 (Set.mem_range_self x))
    (vecnaGrad_isStochasticGradABC hn hf hfInf hlowNode hvar hB hp hp_pos)
    (vecnaGrad_stronglyMeasurable hg_sm t B p) hL zero_lt_one hε x₀
    (by simpa [initialGap_apply] using hK)

end ConvergenceTheory

/-! ### Round time, total runtime, and time complexity for fixed `(B, t)` -/

section RoundTimeAndFixedComplexity

/-- Time spent by client `i` in a single trial with base compute time `τ`, budget `t`, and
random delay `η`: `τ + η` when `η ≤ t`, and `τ + t` otherwise. -/
def vecnaTrialTime (τ t η : ℝ) : ℝ :=
  if η ≤ t then workerComputeTimeReal τ η else workerComputeTimeReal τ t

/-- Evaluation formula for `vecnaTrialTime`. -/
@[simp] theorem vecnaTrialTime_apply (τ t η : ℝ) :
    vecnaTrialTime τ t η =
      if η ≤ t then workerComputeTimeReal τ η else workerComputeTimeReal τ t := by rfl

/-- Deterministic per-trial upper bound `vecnaTrialTime τ t η ≤ τ + t`. -/
theorem vecnaTrialTime_le (τ t η : ℝ) : vecnaTrialTime τ t η ≤ τ + t := by
  rw [vecnaTrialTime_apply]; split_ifs with h <;> simp [workerComputeTimeReal_apply, h]

/-- Nonnegativity of `vecnaTrialTime` when `0 ≤ τ`, `0 ≤ t`, and `0 ≤ η`. -/
theorem vecnaTrialTime_nonneg {τ t η : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hη : 0 ≤ η) :
    0 ≤ vecnaTrialTime τ t η := by
  rw [vecnaTrialTime_apply]
  split_ifs
  · simp [workerComputeTimeReal_apply]; linarith
  · simp [workerComputeTimeReal_apply]; linarith

/-- Time taken by client `i` to finish all `B i` trials in a round `ω`. -/
def vecnaClientRoundTime {n : ℕ} {Ωg : Fin n → Type*} (τ t : Fin n → ℝ) (B : Fin n → ℕ)
    (i : Fin n) (ω : VecnaSample B Ωg) : ℝ :=
  ∑ j : Fin (B i), vecnaTrialTime (τ i) (t i) (ω ⟨i, j⟩).2

/-- Evaluation formula for `vecnaClientRoundTime`. -/
@[simp] theorem vecnaClientRoundTime_apply {n : ℕ} {Ωg : Fin n → Type*} (τ t : Fin n → ℝ)
    (B : Fin n → ℕ) (i : Fin n) (ω : VecnaSample B Ωg) :
    vecnaClientRoundTime τ t B i ω = ∑ j : Fin (B i), vecnaTrialTime (τ i) (t i) (ω ⟨i, j⟩).2 :=
  by rfl

/-- Deterministic per-client round-time bound
`vecnaClientRoundTime τ t B i ω ≤ B i * (τ i + t i)`. -/
theorem vecnaClientRoundTime_le {n : ℕ} {Ωg : Fin n → Type*} (τ t : Fin n → ℝ) (B : Fin n → ℕ)
    (i : Fin n) (ω : VecnaSample B Ωg) :
    vecnaClientRoundTime τ t B i ω ≤ (B i : ℝ) * (τ i + t i) := by
  rw [vecnaClientRoundTime_apply]
  calc ∑ j : Fin (B i), vecnaTrialTime (τ i) (t i) (ω ⟨i, j⟩).2
      ≤ ∑ _j : Fin (B i), (τ i + t i) := Finset.sum_le_sum fun j _ ↦ vecnaTrialTime_le _ _ _
    _ = (B i : ℝ) * (τ i + t i) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Wall-clock duration of one `Vecna SGD` round `ω`, defined as `max_i vecnaClientRoundTime`
(`0` when `n = 0`). -/
def vecnaRoundTime {n : ℕ} {Ωg : Fin n → Type*} (τ t : Fin n → ℝ) (B : Fin n → ℕ)
    (ω : VecnaSample B Ωg) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ vecnaClientRoundTime τ t B i ω)
  else 0

/-- Definitional expansion of `vecnaRoundTime`. -/
theorem vecnaRoundTime_def {n : ℕ} {Ωg : Fin n → Type*} (τ t : Fin n → ℝ) (B : Fin n → ℕ)
    (ω : VecnaSample B Ωg) :
    vecnaRoundTime τ t B ω = if h : 0 < n then
      Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ vecnaClientRoundTime τ t B i ω)
    else 0 := by rfl

/-- Evaluation formula for `vecnaRoundTime` when `0 < n`. -/
theorem vecnaRoundTime_eq_of_pos {n : ℕ} (hn : 0 < n) {Ωg : Fin n → Type*} (τ t : Fin n → ℝ)
    (B : Fin n → ℕ) (ω : VecnaSample B Ωg) :
    vecnaRoundTime τ t B ω =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ vecnaClientRoundTime τ t B i ω) := by
  simp [vecnaRoundTime_def, hn]

/-- Deterministic per-round time bound `vecnaRoundTime ≤ max_i B i * (τ i + t i)`. -/
theorem vecnaRoundTime_le {n : ℕ} (hn : 0 < n) {Ωg : Fin n → Type*} (τ t : Fin n → ℝ)
    (B : Fin n → ℕ) (ω : VecnaSample B Ωg) :
    vecnaRoundTime τ t B ω ≤
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (B i : ℝ) * (τ i + t i)) := by
  rw [vecnaRoundTime_eq_of_pos hn]
  exact Finset.sup'_le _ _ fun i _ ↦ (vecnaClientRoundTime_le τ t B i ω).trans
    (Finset.le_sup' (fun j ↦ (B j : ℝ) * (τ j + t j)) (Finset.mem_univ i))

/-- Nonnegativity of `vecnaRoundTime` when `0 ≤ τ`, `0 ≤ t`, and all delays are nonnegative. -/
theorem vecnaRoundTime_nonneg {n : ℕ} {Ωg : Fin n → Type*} {τ t : Fin n → ℝ} {B : Fin n → ℕ}
    {ω : VecnaSample B Ωg} (hτ : ∀ i, 0 ≤ τ i) (ht : ∀ i, 0 ≤ t i)
    (hη : ∀ i j, 0 ≤ (ω ⟨i, j⟩).2) : 0 ≤ vecnaRoundTime τ t B ω := by
  by_cases hn : 0 < n
  · rw [vecnaRoundTime_eq_of_pos hn]
    exact Finset.le_sup'_of_le (f := fun i ↦ vecnaClientRoundTime τ t B i ω)
      (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      (Finset.sum_nonneg fun j _ ↦ vecnaTrialTime_nonneg (hτ _) (ht _) (hη _ j))
  · simp [vecnaRoundTime_def, hn]

/-- Total wall-clock time across `k` iterations of `Vecna SGD` on trajectory `ω`. -/
def vecnaTotalTime {n : ℕ} {Ωg : Fin n → Type*} (τ t : Fin n → ℝ) (B : Fin n → ℕ)
    (k : ℕ) (ω : ℕ → VecnaSample B Ωg) : ℝ :=
  ∑ m ∈ Finset.range k, vecnaRoundTime τ t B (ω m)

/-- Definitional expansion of `vecnaTotalTime`. -/
theorem vecnaTotalTime_def {n : ℕ} {Ωg : Fin n → Type*} (τ t : Fin n → ℝ) (B : Fin n → ℕ)
    (k : ℕ) (ω : ℕ → VecnaSample B Ωg) :
    vecnaTotalTime τ t B k ω = ∑ m ∈ Finset.range k, vecnaRoundTime τ t B (ω m) := by rfl

/-- Evaluation formula for `vecnaTotalTime`. -/
@[simp] theorem vecnaTotalTime_apply {n : ℕ} {Ωg : Fin n → Type*} (τ t : Fin n → ℝ) (B : Fin n → ℕ)
    (k : ℕ) (ω : ℕ → VecnaSample B Ωg) :
    vecnaTotalTime τ t B k ω = ∑ m ∈ Finset.range k, vecnaRoundTime τ t B (ω m) := by rfl

/-- Zero iterations take zero time. -/
theorem vecnaTotalTime_zero {n : ℕ} {Ωg : Fin n → Type*} (τ t : Fin n → ℝ) (B : Fin n → ℕ)
    (ω : ℕ → VecnaSample B Ωg) : vecnaTotalTime τ t B 0 ω = 0 := by simp [vecnaTotalTime_apply]

/-- Deterministic bound `vecnaTotalTime τ t B k ω ≤ k * max_i B i * (τ i + t i)`. -/
theorem vecnaTotalTime_le {n : ℕ} (hn : 0 < n) {Ωg : Fin n → Type*} (τ t : Fin n → ℝ)
    (B : Fin n → ℕ) (k : ℕ) (ω : ℕ → VecnaSample B Ωg) :
    vecnaTotalTime τ t B k ω ≤
      (k : ℝ) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (B i : ℝ) * (τ i + t i)) :=
  calc ∑ m ∈ Finset.range k, vecnaRoundTime τ t B (ω m)
      ≤ ∑ _m ∈ Finset.range k, Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i ↦ (B i : ℝ) * (τ i + t i)) :=
        Finset.sum_le_sum fun m _ ↦ vecnaRoundTime_le hn τ t B (ω m)
    _ = (k : ℝ) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i ↦ (B i : ℝ) * (τ i + t i)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Time complexity of Vecna SGD for fixed batch sizes `B` and thresholds `t`**: under the
standing heterogeneous assumptions and `K ≥ vecnaIterBound ...`, some iterate `k ≤ K` reaches
`E[‖∇ f(x_k)‖²] ≤ ε` within wall-clock time at most `K * max_i B i * (τ i + t i)` on every
sample trajectory. -/
theorem lemma_vecna_time_complexity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 0 < n) {Ωg : Fin n → Type*} [∀ i, MeasurableSpace (Ωg i)]
    {ν : ∀ i, Measure (Ωg i)} [∀ i, IsProbabilityMeasure (ν i)] {μTime : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μTime i)] {L fInf σSq ε : ℝ} {fNode : Fin n → E → ℝ}
    {gradfNode : Fin n → E → E} {fNodeInf : Fin n → ℝ} {gNode : ∀ i : Fin n, E → Ωg i → E}
    (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fNode i) (gradfNode i))
    (hfInf : IsGLB (Set.range (heterogObjective fNode)) fInf)
    (hlowNode : ∀ i : Fin n, ∀ y : E, fNodeInf i ≤ fNode i y)
    (hvar : ∀ i : Fin n, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) σSq)
    (hg_sm : ∀ i : Fin n, StronglyMeasurable (Function.uncurry (gNode i)))
    (hL : 0 < L) (hε : 0 < ε) {τ t : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 ≤ τ i)
    (ht : ∀ i : Fin n, 0 ≤ t i) {B : Fin n → ℕ} {p : Fin n → ℝ} (hB : ∀ i : Fin n, 0 < B i)
    (hp : ∀ i : Fin n, p i = vecnaProb μTime t i) (hp_pos : ∀ i : Fin n, 0 < p i) (x₀ : E) {K : ℕ}
    (hK : (12 * initialGap (heterogObjective fNode) fInf x₀ * L / ε) *
      max 1 (max (12 * initialGap (heterogObjective fNode) fInf x₀ * vecnaAlpha L p B / ε)
        (2 * vecnaZeta L σSq p B (deltaInf fInf fNodeInf) / ε)) ≤ K) :
    ∃ k ≤ K,
      (∫ ω : ℕ → VecnaSample B Ωg,
        ‖gradient (heterogObjective fNode)
          (vecnaIterates x₀ gNode t B p
            (Optimization.sgdStepSize L (vecnaAlpha L p B) 1
              (vecnaZeta L σSq p B (deltaInf fInf fNodeInf)) ε K)
            (fun m ω ↦ ω m) k ω)‖ ^ 2
          ∂(Measure.infinitePi (fun _ ↦ vecnaStepMeasure ν μTime B)) ≤ ε) ∧
      ∀ ω : ℕ → VecnaSample B Ωg,
        vecnaTotalTime τ t B k ω ≤
          (K : ℝ) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun i ↦ (B i : ℝ) * (τ i + t i)) := by
  obtain ⟨k, hkK, hconv⟩ := theorem_heteromindflayer_convergence hn hf hfInf hlowNode hvar hg_sm
    hL hε hB hp hp_pos x₀ hK
  refine ⟨k, hkK, hconv, fun ω ↦ (vecnaTotalTime_le hn τ t B k ω).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hkK)
    (Finset.le_sup'_of_le (f := fun i ↦ (B i : ℝ) * (τ i + t i))
      (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hτ _) (ht _))))

/-- Exact ceiling-free wall-clock complexity of `Vecna SGD` for fixed `(B, t)` (`paper.tex:1974`):
with `K = Nat.ceil (vecnaIterBound ...)`, some iterate `k ≤ K` reaches `E[‖∇f(x_k)‖²] ≤ ε` within
wall-clock time `≤ max_i (B_i (τ_i + t_i)) * vecnaIterBound ...` on every sample trajectory. -/
theorem lemma_vecna_time_complexity_exact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 0 < n) {Ωg : Fin n → Type*} [∀ i, MeasurableSpace (Ωg i)]
    {ν : ∀ i, Measure (Ωg i)} [∀ i, IsProbabilityMeasure (ν i)] {μTime : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μTime i)] {L fInf σSq ε : ℝ} {fNode : Fin n → E → ℝ}
    {gradfNode : Fin n → E → E} {fNodeInf : Fin n → ℝ} {gNode : ∀ i : Fin n, E → Ωg i → E}
    (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fNode i) (gradfNode i))
    (hfInf : IsGLB (Set.range (heterogObjective fNode)) fInf)
    (hlowNode : ∀ i : Fin n, ∀ y : E, fNodeInf i ≤ fNode i y)
    (hvar : ∀ i : Fin n, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) σSq)
    (hg_sm : ∀ i : Fin n, StronglyMeasurable (Function.uncurry (gNode i)))
    (hL : 0 < L) (hε : 0 < ε) {τ t : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 ≤ τ i)
    (ht : ∀ i : Fin n, 0 ≤ t i) {B : Fin n → ℕ} {p : Fin n → ℝ} (hB : ∀ i : Fin n, 0 < B i)
    (hp : ∀ i : Fin n, p i = vecnaProb μTime t i) (hp_pos : ∀ i : Fin n, 0 < p i) (x₀ : E) :
    let Δ := initialGap (heterogObjective fNode) fInf x₀
    let ΔInf := deltaInf fInf fNodeInf
    let Bound := vecnaIterBound L σSq Δ ΔInf ε p B
    let K := Nat.ceil Bound
    ∃ k ≤ K,
      (∫ ω : ℕ → VecnaSample B Ωg,
        ‖gradient (heterogObjective fNode)
          (vecnaIterates x₀ gNode t B p
            (Optimization.sgdStepSize L (vecnaAlpha L p B) 1 (vecnaZeta L σSq p B ΔInf) ε K)
            (fun m ω ↦ ω m) k ω)‖ ^ 2
          ∂(Measure.infinitePi (fun _ ↦ vecnaStepMeasure ν μTime B)) ≤ ε) ∧
      ∀ ω : ℕ → VecnaSample B Ωg,
        vecnaTotalTime τ t B k ω ≤
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (B i : ℝ) * (τ i + t i)) *
            Bound := by
  intro Δ ΔInf Bound K
  obtain ⟨k, hkK, hk_le, hconv⟩ := classical_sgd_convergence_ceil_infinitePi
    (heterogObjective_hasLipschitzGrad_of_node hL.le hf) (fun x ↦ hfInf.1 (Set.mem_range_self x))
    (vecnaGrad_isStochasticGradABC hn hf hfInf hlowNode hvar hB hp hp_pos)
    (vecnaGrad_stronglyMeasurable hg_sm t B p) hL zero_lt_one hε x₀
  have hcap_nn : 0 ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i ↦ (B i : ℝ) * (τ i + t i)) :=
    Finset.le_sup'_of_le (f := fun i ↦ (B i : ℝ) * (τ i + t i))
      (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hτ _) (ht _)))
  exact ⟨k, hkK, hconv, fun ω ↦ (vecnaTotalTime_le hn τ t B k ω).trans
    ((mul_comm (k : ℝ) _).trans_le (mul_le_mul_of_nonneg_left hk_le hcap_nn))⟩

end RoundTimeAndFixedComplexity

/-! ### Optimal batch selection and main time-complexity theorem -/

section TimeComplexity

/-- Characteristic round-time budget `T` for `Vecna SGD` (`0` when `n = 0`):
`max_i (τ i + t i) + (n⁻¹ ∑ i, (τ i + t i) / p i) * (σ² / (n ε)) +
  max_i ((1 - p i) / p i * (τ i + t i)) * (L (Δ + Δ^{inf}) / (n ε))`. -/
def vecnaTimeBound {n : ℕ} (τ t p : Fin n → ℝ) (L σSq Δ deltaInfVal ε : ℝ) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ τ i + t i) +
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (τ i + t i) / p i) * (σSq / ((n : ℝ) * ε)) +
      Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ ((1 - p i) / p i) * (τ i + t i)) *
        (L * (Δ + deltaInfVal) / ((n : ℝ) * ε))
  else 0

/-- Definitional expansion of `vecnaTimeBound`. -/
theorem vecnaTimeBound_def {n : ℕ} (τ t p : Fin n → ℝ) (L σSq Δ deltaInfVal ε : ℝ) :
    vecnaTimeBound τ t p L σSq Δ deltaInfVal ε = if h : 0 < n then
      Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ τ i + t i) +
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (τ i + t i) / p i) * (σSq / ((n : ℝ) * ε)) +
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ ((1 - p i) / p i) * (τ i + t i)) *
          (L * (Δ + deltaInfVal) / ((n : ℝ) * ε))
    else 0 := by rfl

/-- Evaluation formula for `vecnaTimeBound` when `0 < n`. -/
theorem vecnaTimeBound_eq_of_pos {n : ℕ} (hn : 0 < n) (τ t p : Fin n → ℝ)
    (L σSq Δ deltaInfVal ε : ℝ) :
    vecnaTimeBound τ t p L σSq Δ deltaInfVal ε =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ τ i + t i) +
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (τ i + t i) / p i) * (σSq / ((n : ℝ) * ε)) +
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ((1 - p i) / p i) * (τ i + t i)) *
          (L * (Δ + deltaInfVal) / ((n : ℝ) * ε)) := by simp [vecnaTimeBound_def, hn]

/-- Optimal trial count `B i = ⌈T / (τ i + t i)⌉` for worker `i`. -/
def vecnaBatch {n : ℕ} (T : ℝ) (τ t : Fin n → ℝ) (i : Fin n) : ℕ := Nat.ceil (T / (τ i + t i))

/-- Definitional expansion of `vecnaBatch`. -/
theorem vecnaBatch_def {n : ℕ} (T : ℝ) (τ t : Fin n → ℝ) (i : Fin n) :
    vecnaBatch T τ t i = Nat.ceil (T / (τ i + t i)) := by rfl

/-- Evaluation formula for `vecnaBatch`. -/
@[simp] theorem vecnaBatch_apply {n : ℕ} (T : ℝ) (τ t : Fin n → ℝ) (i : Fin n) :
    vecnaBatch T τ t i = Nat.ceil (T / (τ i + t i)) := by rfl

private lemma vecnaTimeBound_terms_nonneg {n : ℕ} (hn : 0 < n) {τ t p : Fin n → ℝ}
    {L σSq Δ deltaInfVal ε : ℝ} (hτt : ∀ i, 0 < τ i + t i) (hp_pos : ∀ i, 0 < p i)
    (hp_le : ∀ i, p i ≤ 1) (hL : 0 ≤ L) (hσ : 0 ≤ σSq) (hΔ : 0 ≤ Δ)
    (hδ : 0 ≤ deltaInfVal) (hε : 0 < ε) :
    0 < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ τ i + t i) ∧
      0 ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, (τ i + t i) / p i) * (σSq / ((n : ℝ) * ε)) ∧
      0 ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ ((1 - p i) / p i) * (τ i + t i)) * (L * (Δ + deltaInfVal) / ((n : ℝ) * ε)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨lt_of_lt_of_le (hτt ⟨0, hn⟩)
      (Finset.le_sup' (fun i ↦ τ i + t i) (Finset.mem_univ (⟨0, hn⟩ : Fin n))),
    mul_nonneg (mul_nonneg (inv_nonneg.2 hn_pos.le)
      (Finset.sum_nonneg fun i _ ↦ div_nonneg (hτt i).le (hp_pos i).le))
      (div_nonneg hσ (mul_nonneg hn_pos.le hε.le)),
    mul_nonneg (Finset.le_sup'_of_le (f := fun i ↦ ((1 - p i) / p i) * (τ i + t i))
      (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      (mul_nonneg (div_nonneg (sub_nonneg.2 (hp_le _)) (hp_pos _).le) (hτt _).le))
      (div_nonneg (mul_nonneg hL (add_nonneg hΔ hδ)) (mul_nonneg hn_pos.le hε.le))⟩

/-- Positivity of `vecnaTimeBound` under standard parameter assumptions. -/
theorem vecnaTimeBound_pos {n : ℕ} (hn : 0 < n) {τ t p : Fin n → ℝ} {L σSq Δ deltaInfVal ε : ℝ}
    (hτt : ∀ i, 0 < τ i + t i) (hp_pos : ∀ i, 0 < p i) (hp_le : ∀ i, p i ≤ 1) (hL : 0 ≤ L)
    (hσ : 0 ≤ σSq) (hΔ : 0 ≤ Δ) (hδ : 0 ≤ deltaInfVal) (hε : 0 < ε) :
    0 < vecnaTimeBound τ t p L σSq Δ deltaInfVal ε := by
  rw [vecnaTimeBound_eq_of_pos hn]
  obtain ⟨h0, hU, hV⟩ := vecnaTimeBound_terms_nonneg hn hτt hp_pos hp_le hL hσ hΔ hδ hε; linarith

/-- Positivity of the optimal batch counts `vecnaBatch T τ t i`. -/
theorem vecnaBatch_pos {n : ℕ} (hn : 0 < n) {τ t p : Fin n → ℝ} {L σSq Δ deltaInfVal ε : ℝ}
    (hτt : ∀ i, 0 < τ i + t i) (hp_pos : ∀ i, 0 < p i) (hp_le : ∀ i, p i ≤ 1) (hL : 0 ≤ L)
    (hσ : 0 ≤ σSq) (hΔ : 0 ≤ Δ) (hδ : 0 ≤ deltaInfVal) (hε : 0 < ε) (i : Fin n) :
    0 < vecnaBatch (vecnaTimeBound τ t p L σSq Δ deltaInfVal ε) τ t i := by
  rw [vecnaBatch_apply]
  exact Nat.ceil_pos.2 (div_pos (vecnaTimeBound_pos hn hτt hp_pos hp_le hL hσ hΔ hδ hε) (hτt i))

private lemma one_le_batchReal {n : ℕ} (hn : 0 < n) {τ t p : Fin n → ℝ}
    {L σSq Δ deltaInfVal ε : ℝ} (hτt : ∀ i, 0 < τ i + t i) (hp_pos : ∀ i, 0 < p i)
    (hp_le : ∀ i, p i ≤ 1) (hL : 0 ≤ L) (hσ : 0 ≤ σSq) (hΔ : 0 ≤ Δ)
    (hδ : 0 ≤ deltaInfVal) (hε : 0 < ε) (i : Fin n) :
    1 ≤ vecnaTimeBound τ t p L σSq Δ deltaInfVal ε / (τ i + t i) := by
  rw [one_le_div (hτt i), vecnaTimeBound_eq_of_pos hn]
  obtain ⟨_, hU, hV⟩ := vecnaTimeBound_terms_nonneg hn hτt hp_pos hp_le hL hσ hΔ hδ hε
  linarith [Finset.le_sup' (fun j ↦ τ j + t j) (Finset.mem_univ i)]

private lemma maxFactor_mul_roundCap_le_twelve_mul_T {n : ℕ} (hn : 0 < n)
    {τ t p : Fin n → ℝ} {L σSq Δ deltaInfVal ε : ℝ} (hτt : ∀ i, 0 < τ i + t i)
    (hp_pos : ∀ i, 0 < p i) (hp_le : ∀ i, p i ≤ 1) (hL : 0 ≤ L) (hσ : 0 ≤ σSq)
    (hΔ : 0 ≤ Δ) (hδ : 0 ≤ deltaInfVal) (hε : 0 < ε) :
    let T := vecnaTimeBound τ t p L σSq Δ deltaInfVal ε
    let B := vecnaBatch T τ t
    max (1 : ℝ) (max (12 * Δ * vecnaAlpha L p B / ε)
        (2 * vecnaZeta L σSq p B deltaInfVal / ε)) *
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (B i : ℝ) * (τ i + t i)) ≤
        12 * T := by
  intro T B
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let M0 := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ τ i + t i)
  let U := ((n : ℝ)⁻¹ * ∑ i : Fin n, (τ i + t i) / p i) * (σSq / ((n : ℝ) * ε))
  let V := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun i ↦ ((1 - p i) / p i) * (τ i + t i)) * (L * (Δ + deltaInfVal) / ((n : ℝ) * ε))
  have hT_eq : T = M0 + U + V := vecnaTimeBound_eq_of_pos hn τ t p L σSq Δ deltaInfVal ε
  have hTpos : 0 < T := vecnaTimeBound_pos hn hτt hp_pos hp_le hL hσ hΔ hδ hε
  obtain ⟨_, hU, hV⟩ := vecnaTimeBound_terms_nonneg hn hτt hp_pos hp_le hL hσ hΔ hδ hε
  have hle_b : ∀ i : Fin n, T / (τ i + t i) ≤ (B i : ℝ) := fun i ↦ Nat.le_ceil _
  have hb_pos : ∀ i : Fin n, 0 < T / (τ i + t i) := fun i ↦ div_pos hTpos (hτt i)
  have hsup_le : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i ↦ (1 - p i) / (p i * (B i : ℝ))) ≤
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (1 - p i) / p i * (τ i + t i)) / T :=
    Finset.sup'_le _ _ fun i _ ↦ by
      have hmul := mul_le_mul_of_nonneg_left (inv_anti₀ (hb_pos i) (hle_b i))
        (div_nonneg (sub_nonneg.2 (hp_le i)) (hp_pos i).le)
      have hterm : (1 - p i) / (p i * (B i : ℝ)) ≤ ((1 - p i) / p i * (τ i + t i)) / T := by
        rwa [show (1 - p i) / p i * (B i : ℝ)⁻¹ = (1 - p i) / (p i * B i) by
            field_simp [(hp_pos i).ne'],
          show (1 - p i) / p i * (T / (τ i + t i))⁻¹ = ((1 - p i) / p i * (τ i + t i)) / T by
            field_simp [(hp_pos i).ne', (hτt i).ne', hTpos.ne']] at hmul
      exact hterm.trans (div_le_div_of_nonneg_right
        (Finset.le_sup' (fun j ↦ (1 - p j) / p j * (τ j + t j)) (Finset.mem_univ i)) hTpos.le)
  have hsupV_nn : 0 ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i ↦ (1 - p i) / p i * (τ i + t i)) :=
    Finset.le_sup'_of_le (f := fun i ↦ (1 - p i) / p i * (τ i + t i))
      (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      (mul_nonneg (div_nonneg (sub_nonneg.2 (hp_le _)) (hp_pos _).le) (hτt _).le)
  have hα_le : 12 * Δ * vecnaAlpha L p B / ε ≤ 12 * (V / T) := by
    rw [vecnaAlpha_eq_of_pos hn]
    have hΔ_le : Δ ≤ Δ + deltaInfVal := le_add_of_nonneg_right hδ
    calc 12 * Δ * ((L / n) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun i ↦ (1 - p i) / (p i * (B i : ℝ)))) / ε
        = (12 * Δ * L / ((n : ℝ) * ε)) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun i ↦ (1 - p i) / (p i * (B i : ℝ))) := by field_simp [hn_pos.ne', hε.ne']
      _ ≤ (12 * Δ * L / ((n : ℝ) * ε)) * (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun i ↦ (1 - p i) / p i * (τ i + t i)) / T) :=
          mul_le_mul_of_nonneg_left hsup_le (by positivity)
      _ ≤ (12 * (Δ + deltaInfVal) * L / ((n : ℝ) * ε)) *
            (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
              (fun i ↦ (1 - p i) / p i * (τ i + t i)) / T) := by gcongr
      _ = 12 * (V / T) := by dsimp [V]; field_simp [hn_pos.ne', hε.ne', hTpos.ne']
  have hζ_le : 2 * vecnaZeta L σSq p B deltaInfVal / ε ≤ 2 * (U / T) + 4 * (V / T) := by
    rw [vecnaZeta_eq_of_pos hn, mul_add, add_div]
    have hsum_le : ∑ i : Fin n, (p i * (B i : ℝ))⁻¹ ≤ (∑ i : Fin n, (τ i + t i) / p i) / T := by
      rw [Finset.sum_div]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hmul := mul_le_mul_of_nonneg_left (inv_anti₀ (hb_pos i) (hle_b i))
        (inv_nonneg.2 (hp_pos i).le)
      rwa [(mul_inv _ _).symm,
        show (p i)⁻¹ * (T / (τ i + t i))⁻¹ = ((τ i + t i) / p i) / T by
          field_simp [(hp_pos i).ne', (hτt i).ne', hTpos.ne']] at hmul
    have h1 : 2 * (σSq / (n : ℝ) ^ 2 * ∑ i : Fin n, (p i * (B i : ℝ))⁻¹) / ε ≤ 2 * (U / T) :=
      calc 2 * (σSq / (n : ℝ) ^ 2 * ∑ i : Fin n, (p i * (B i : ℝ))⁻¹) / ε
          = (2 * σSq / ((n : ℝ) ^ 2 * ε)) * ∑ i : Fin n, (p i * (B i : ℝ))⁻¹ := by
            field_simp [hn_pos.ne', hε.ne']
        _ ≤ (2 * σSq / ((n : ℝ) ^ 2 * ε)) * ((∑ i : Fin n, (τ i + t i) / p i) / T) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 2 * (U / T) := by dsimp [U]; field_simp [hn_pos.ne', hε.ne', hTpos.ne']
    have h2 : 2 * ((2 * L / n) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i ↦ (1 - p i) / (p i * (B i : ℝ))) * deltaInfVal) / ε ≤ 4 * (V / T) := by
      have hδ_le : deltaInfVal ≤ Δ + deltaInfVal := le_add_of_nonneg_left hΔ
      calc 2 * ((2 * L / n) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
              (fun i ↦ (1 - p i) / (p i * (B i : ℝ))) * deltaInfVal) / ε
          = (4 * L * deltaInfVal / ((n : ℝ) * ε)) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
              (fun i ↦ (1 - p i) / (p i * (B i : ℝ))) := by field_simp [hn_pos.ne', hε.ne']; ring
        _ ≤ (4 * L * deltaInfVal / ((n : ℝ) * ε)) * (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
              (fun i ↦ (1 - p i) / p i * (τ i + t i)) / T) :=
            mul_le_mul_of_nonneg_left hsup_le (by positivity)
        _ ≤ (4 * L * (Δ + deltaInfVal) / ((n : ℝ) * ε)) *
              (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
                (fun i ↦ (1 - p i) / p i * (τ i + t i)) / T) := by gcongr
        _ = 4 * (V / T) := by dsimp [V]; field_simp [hn_pos.ne', hε.ne', hTpos.ne']
    exact add_le_add h1 h2
  have hmax_uv :
      max (12 * Δ * vecnaAlpha L p B / ε) (2 * vecnaZeta L σSq p B deltaInfVal / ε) ≤
        12 * ((U + V) / T) := by
    have hUV_le : 2 * (U / T) + 4 * (V / T) ≤ 12 * ((U + V) / T) := by
      have hdiv := div_le_div_of_nonneg_right (by linarith : 2 * U + 4 * V ≤ 12 * (U + V)) hTpos.le
      simpa [add_div, mul_div_assoc] using hdiv
    exact max_le (hα_le.trans (by gcongr; linarith)) (hζ_le.trans hUV_le)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun i ↦ (B i : ℝ) * (τ i + t i))
  rw [hi]
  set b : ℝ := T / (τ i + t i)
  have hb1 : 1 ≤ b := one_le_batchReal hn hτt hp_pos hp_le hL hσ hΔ hδ hε i
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  rcases le_total (1 : ℝ)
      (max (12 * Δ * vecnaAlpha L p B / ε) (2 * vecnaZeta L σSq p B deltaInfVal / ε)) with
    hle1 | hgt1
  · rw [max_eq_right hle1]
    have hUV_b : (U + V) / T ≤ (b - 1) / b := by
      have h1 : (U + V) / T = 1 - M0 / T := by
        have hUVM0 : M0 + U + V ≠ 0 := hT_eq ▸ hTpos.ne'
        rw [hT_eq]; field_simp [hUVM0]; ring
      have h2 : (b - 1) / b = 1 - (τ i + t i) / T := by
        dsimp [b]; field_simp [(hτt i).ne', hTpos.ne']
      have h3 : (τ i + t i) / T ≤ M0 / T :=
        div_le_div_of_nonneg_right (Finset.le_sup' (fun j ↦ τ j + t j) (Finset.mem_univ i)) hTpos.le
      linarith
    have hB_mul_sub : (B i : ℝ) * (b - 1) ≤ b ^ 2 := by
      calc (B i : ℝ) * (b - 1)
          ≤ (b + 1) * (b - 1) :=
            mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hb_pos.le).le (sub_nonneg.2 hb1)
        _ = b ^ 2 - 1 := by ring
        _ ≤ b ^ 2 := sub_le_self _ zero_le_one
    have hBi_nn : 0 ≤ (B i : ℝ) * (τ i + t i) := mul_nonneg (Nat.cast_nonneg _) (hτt i).le
    calc max (12 * Δ * vecnaAlpha L p B / ε)
            (2 * vecnaZeta L σSq p B deltaInfVal / ε) * ((B i : ℝ) * (τ i + t i))
        ≤ (12 * ((U + V) / T)) * ((B i : ℝ) * (τ i + t i)) :=
          mul_le_mul_of_nonneg_right hmax_uv hBi_nn
      _ ≤ (12 * ((b - 1) / b)) * ((B i : ℝ) * (τ i + t i)) := by gcongr
      _ = 12 * ((B i : ℝ) * (b - 1) / b ^ 2) * T := by
          dsimp [b]; field_simp [(hτt i).ne', hTpos.ne']
      _ ≤ 12 * (b ^ 2 / b ^ 2) * T := by gcongr
      _ = 12 * T := by field_simp [hb_pos.ne']
  · rw [max_eq_left hgt1, one_mul]
    have hceil : (B i : ℝ) ≤ 2 * b := by
      change (Nat.ceil b : ℝ) ≤ 2 * b; linarith [Nat.ceil_lt_add_one hb_pos.le]
    have hmul := mul_le_mul_of_nonneg_right hceil (hτt i).le
    rw [mul_assoc, div_mul_cancel₀ _ (hτt i).ne'] at hmul
    linarith

/-- Continuous bound `vecnaIterBound * max_i B i (τ i + t i) ≤ 288 * (Δ * L / ε) * T`. -/
theorem vecnaIterBound_mul_roundCap_le {n : ℕ} (hn : 0 < n) {τ t p : Fin n → ℝ}
    {L σSq Δ deltaInfVal ε : ℝ} (hτt : ∀ i, 0 < τ i + t i) (hp_pos : ∀ i, 0 < p i)
    (hp_le : ∀ i, p i ≤ 1) (hL : 0 ≤ L) (hσ : 0 ≤ σSq) (hΔ : 0 ≤ Δ)
    (hδ : 0 ≤ deltaInfVal) (hε : 0 < ε) :
    let T := vecnaTimeBound τ t p L σSq Δ deltaInfVal ε
    let B := vecnaBatch T τ t
    vecnaIterBound L σSq Δ deltaInfVal ε p B *
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (B i : ℝ) * (τ i + t i)) ≤
      288 * (Δ * L / ε) * T := by
  intro T B
  rw [vecnaIterBound_apply, mul_assoc]
  have h12 := maxFactor_mul_roundCap_le_twelve_mul_T hn hτt hp_pos hp_le hL hσ hΔ hδ hε
  have hT_nn : 0 ≤ T := (vecnaTimeBound_pos hn hτt hp_pos hp_le hL hσ hΔ hδ hε).le
  calc (12 * Δ * L / ε) * (max (1 : ℝ) (max (12 * Δ * vecnaAlpha L p B / ε)
          (2 * vecnaZeta L σSq p B deltaInfVal / ε)) *
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (B i : ℝ) * (τ i + t i)))
      ≤ (12 * Δ * L / ε) * (12 * T) := mul_le_mul_of_nonneg_left h12 (by positivity)
    _ = 144 * (Δ * L / ε) * T := by ring
    _ ≤ 288 * (Δ * L / ε) * T := by
        nlinarith [mul_nonneg (div_nonneg (mul_nonneg hΔ hL) hε.le) hT_nn]

/-- Integer-ceiling bound: when `1 ≤ vecnaIterBound`, taking `K = ⌈vecnaIterBound⌉` still
satisfies `(K : ℝ) * max_i B i (τ i + t i) ≤ 288 * (Δ * L / ε) * T`. -/
theorem vecnaIterCeil_mul_roundCap_le {n : ℕ} (hn : 0 < n) {τ t p : Fin n → ℝ}
    {L σSq Δ deltaInfVal ε : ℝ} (hτt : ∀ i, 0 < τ i + t i) (hp_pos : ∀ i, 0 < p i)
    (hp_le : ∀ i, p i ≤ 1) (hL : 0 ≤ L) (hσ : 0 ≤ σSq) (hΔ : 0 ≤ Δ) (hδ : 0 ≤ deltaInfVal)
    (hε : 0 < ε) (hK1 : 1 ≤ vecnaIterBound L σSq Δ deltaInfVal ε p
      (vecnaBatch (vecnaTimeBound τ t p L σSq Δ deltaInfVal ε) τ t)) :
    let T := vecnaTimeBound τ t p L σSq Δ deltaInfVal ε
    let B := vecnaBatch T τ t
    let K := Nat.ceil (vecnaIterBound L σSq Δ deltaInfVal ε p B)
    (K : ℝ) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (B i : ℝ) * (τ i + t i)) ≤
      288 * (Δ * L / ε) * T := by
  intro T B K
  have h12 := maxFactor_mul_roundCap_le_twelve_mul_T hn hτt hp_pos hp_le hL hσ hΔ hδ hε
  have hK_le : (K : ℝ) ≤ 2 * vecnaIterBound L σSq Δ deltaInfVal ε p B := by
    have hlt : (K : ℝ) < vecnaIterBound L σSq Δ deltaInfVal ε p B + 1 :=
      Nat.ceil_lt_add_one (zero_le_one.trans hK1)
    linarith
  have hcap_nn : 0 ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i ↦ (B i : ℝ) * (τ i + t i)) :=
    Finset.le_sup'_of_le (f := fun i ↦ (B i : ℝ) * (τ i + t i))
      (Finset.mem_univ (⟨0, hn⟩ : Fin n)) (mul_nonneg (Nat.cast_nonneg _) (hτt _).le)
  calc (K : ℝ) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (B i : ℝ) * (τ i + t i))
      ≤ (2 * vecnaIterBound L σSq Δ deltaInfVal ε p B) *
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (B i : ℝ) * (τ i + t i)) :=
        mul_le_mul_of_nonneg_right hK_le hcap_nn
    _ = 2 * (12 * Δ * L / ε) * (max (1 : ℝ) (max (12 * Δ * vecnaAlpha L p B / ε)
          (2 * vecnaZeta L σSq p B deltaInfVal / ε)) *
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (B i : ℝ) * (τ i + t i))) := by
        rw [vecnaIterBound_apply]; ring
    _ ≤ 2 * (12 * Δ * L / ε) * (12 * T) := mul_le_mul_of_nonneg_left h12 (by positivity)
    _ = 288 * (Δ * L / ε) * T := by ring

/-- **Total wall-clock time complexity of Vecna SGD** with stepsize
`Optimization.sgdStepSize L α 1 ζ ε K`, optimal batch sizes `B i = ⌈T / (τ i + t i)⌉`, and
`K = ⌈vecnaIterBound ...⌉`: guarantees an `ε`-stationary iterate `k ≤ K` within wall-clock time
`≤ 288 * (Δ * L / ε) * T` on every sample trajectory. -/
theorem theorem_heteromindflayer_time_complexity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 0 < n) {Ωg : Fin n → Type*} [∀ i, MeasurableSpace (Ωg i)]
    {ν : ∀ i, Measure (Ωg i)} [∀ i, IsProbabilityMeasure (ν i)] {μTime : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μTime i)] {L fInf σSq ε : ℝ} {fNode : Fin n → E → ℝ}
    {gradfNode : Fin n → E → E} {fNodeInf : Fin n → ℝ} {gNode : ∀ i : Fin n, E → Ωg i → E}
    (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fNode i) (gradfNode i))
    (hfInf : IsGLB (Set.range (heterogObjective fNode)) fInf)
    (hlowNode : ∀ i : Fin n, ∀ y : E, fNodeInf i ≤ fNode i y)
    (hvar : ∀ i : Fin n, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) σSq)
    (hg_sm : ∀ i : Fin n, StronglyMeasurable (Function.uncurry (gNode i)))
    (hL : 0 < L) (hε : 0 < ε) (τ t : Fin n → ℝ) (hτ : ∀ i : Fin n, 0 < τ i)
    (ht : ∀ i : Fin n, 0 ≤ t i) {p : Fin n → ℝ} (hp : ∀ i : Fin n, p i = vecnaProb μTime t i)
    (hp_pos : ∀ i : Fin n, 0 < p i) (x₀ : E) :
    let Δ := initialGap (heterogObjective fNode) fInf x₀
    let ΔInf := deltaInf fInf fNodeInf
    let T := vecnaTimeBound τ t p L σSq Δ ΔInf ε
    let B := vecnaBatch T τ t
    let α := vecnaAlpha L p B
    let ζ := vecnaZeta L σSq p B ΔInf
    let K := Nat.ceil (vecnaIterBound L σSq Δ ΔInf ε p B)
    let γ := Optimization.sgdStepSize L α 1 ζ ε K
    ∃ k ≤ K,
      (∫ ω : ℕ → VecnaSample B Ωg,
        ‖gradient (heterogObjective fNode)
          (vecnaIterates x₀ gNode t B p γ (fun m ω ↦ ω m) k ω)‖ ^ 2
          ∂(Measure.infinitePi (fun _ ↦ vecnaStepMeasure ν μTime B)) ≤ ε) ∧
      ∀ ω : ℕ → VecnaSample B Ωg, vecnaTotalTime τ t B k ω ≤ 288 * (Δ * L / ε) * T := by
  intro Δ ΔInf T B α ζ K γ
  have hτt : ∀ i, 0 < τ i + t i := fun i ↦ add_pos_of_pos_of_nonneg (hτ i) (ht i)
  have hp_le : ∀ i, p i ≤ 1 := fun i ↦ hp i ▸ vecnaProb_le_one μTime t i
  have hσ : 0 ≤ σSq := (hvar ⟨0, hn⟩).nonneg
  have hlow : ∀ y : E, fInf ≤ heterogObjective fNode y := fun y ↦ hfInf.1 (Set.mem_range_self y)
  have hΔ : 0 ≤ Δ := initialGap_nonneg hlow x₀
  have hδ : 0 ≤ ΔInf := deltaInf_nonneg hn hfInf hlowNode
  have hT_nn : 0 ≤ T := (vecnaTimeBound_pos hn hτt hp_pos hp_le hL.le hσ hΔ hδ hε).le
  by_cases hK1 : 1 ≤ vecnaIterBound L σSq Δ ΔInf ε p B
  · have hK_le : (12 * Δ * L / ε) * max 1 (max (12 * Δ * α / ε) (2 * ζ / ε)) ≤ K := by
      dsimp only [K, α, ζ]; rw [← vecnaIterBound_apply]; exact Nat.le_ceil _
    obtain ⟨k, hkK, hconv, htime⟩ := lemma_vecna_time_complexity hn hf hfInf hlowNode hvar hg_sm
      hL hε (fun i ↦ (hτ i).le) ht
      (vecnaBatch_pos hn hτt hp_pos hp_le hL.le hσ hΔ hδ hε) hp hp_pos x₀ hK_le
    exact ⟨k, hkK, hconv, fun ω ↦
      (htime ω).trans (vecnaIterCeil_mul_roundCap_le hn hτt hp_pos hp_le hL.le hσ hΔ hδ hε hK1)⟩
  · push Not at hK1
    refine ⟨0, Nat.zero_le K, ?_, fun ω ↦ ?_⟩
    · have hgrad0 : ‖gradient (heterogObjective fNode) x₀‖ ^ 2 ≤ 2 * L * Δ := by
        rw [show Δ = heterogObjective fNode x₀ - fInf from initialGap_apply _ _ _]
        exact PaperLib.Optimization.HasLipschitzGrad.norm_grad_sq_le_two_mul_sub
          (heterogObjective_hasLipschitzGrad_of_node hL.le hf) hlow x₀
      have h12 : 12 * Δ * L / ε < 1 := lt_of_le_of_lt
        (by rw [vecnaIterBound_apply]
            exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)) hK1
      have h2LΔ : 2 * L * Δ ≤ ε := by linarith [(div_lt_one hε).1 h12]
      simp only [vecnaIterates_zero, integral_const, probReal_univ, one_smul]
      exact hgrad0.trans h2LΔ
    · rw [vecnaTotalTime_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg hΔ hL.le) hε.le)) hT_nn

end TimeComplexity

/-! ### Nontrivial 2-worker heterogeneous witness -/

section Witness

private lemma hasLipschitzGrad_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    TauCeti.HasLipschitzGrad 1 (fun x : E ↦ ‖x - c‖ ^ 2 / 2) (fun x : E ↦ x - c) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp⟩
  have hcomp : HasFDerivAt (fun y : E ↦ (2 : ℝ)⁻¹ • ‖y - c‖ ^ 2)
      ((2 : ℝ)⁻¹ • (2 • innerSL ℝ (x - c))) x :=
    (((hasStrictFDerivAt_norm_sq (x - c)).hasFDerivAt).comp x
      ((hasFDerivAt_id x).sub_const c)).const_smul (2 : ℝ)⁻¹
  rw [show (fun y : E ↦ (2 : ℝ)⁻¹ • ‖y - c‖ ^ 2) = fun y : E ↦ ‖y - c‖ ^ 2 / 2 from
      funext fun y ↦ by simp [div_eq_inv_mul]] at hcomp
  exact hcomp.congr_fderiv (by ext v; simp [nsmul_eq_mul])

private lemma isProb_twoPoint {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal a • Measure.dirac (0 : ℝ) + ENNReal.ofReal b • Measure.dirac (2 : ℝ)) := by
  refine ⟨?_⟩
  rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

private lemma vecnaProb_twoPoint {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (ENNReal.ofReal a • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal b • Measure.dirac (2 : ℝ)).real (Set.Iic 1) = a := by
  rw [measureReal_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
  have h0 : (0 : ℝ) ∈ Set.Iic (1 : ℝ) := by norm_num
  have h2 : (2 : ℝ) ∉ Set.Iic (1 : ℝ) := by norm_num
  simp [h0, h2, ENNReal.toReal_ofReal ha]

/-- Concrete non-degenerate 2-worker heterogeneous joint non-vacuity witness on
`EuclideanSpace ℝ (Fin 1)` with `fNode 0 x = ‖x - e₀‖² / 2`, `fNode 1 x = ‖x + e₀‖² / 2`,
`fInf = 1 / 2`, `deltaInf = 1 > 0`, distinct worker compute times `τ = (1, 2)`, straggling
completion probabilities `p = (1/2, 1/4)`, unit-variance Gaussian gradient noise `σ² = 1`,
non-stationary initial point `x₀ = e₀`, and target accuracy `ε = 1 / 4`, inhabiting all hypotheses
and conclusions of `theorem_heteromindflayer_time_complexity`. -/
theorem nonvacuity_vecna_time_complexity :
    ∃ (fNode : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradfNode : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (fNodeInf : Fin 2 → ℝ) (fInf : ℝ)
      (ν : Fin 2 → Measure ℝ) (μTime : Fin 2 → Measure ℝ)
      (gNode : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (τ t p : Fin 2 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure (ν 0) ∧ IsProbabilityMeasure (ν 1) ∧
      IsProbabilityMeasure (μTime 0) ∧ IsProbabilityMeasure (μTime 1) ∧
      (∀ i, TauCeti.HasLipschitzGrad 1 (fNode i) (gradfNode i)) ∧
      IsGLB (Set.range (heterogObjective fNode)) fInf ∧
      (∀ i y, fNodeInf i ≤ fNode i y) ∧
      (∀ i, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) 1) ∧
      (∀ i, StronglyMeasurable (Function.uncurry (gNode i))) ∧
      (∀ i, 0 < τ i) ∧ (∀ i, 0 ≤ t i) ∧
      (∀ i, p i = vecnaProb μTime t i) ∧ (∀ i, 0 < p i) ∧
      0 < deltaInf fInf fNodeInf ∧
      0 < initialGap (heterogObjective fNode) fInf x₀ ∧
      1 / 4 < ‖gradient (heterogObjective fNode) x₀‖ ^ 2 ∧
      let Δ := initialGap (heterogObjective fNode) fInf x₀
      let ΔInf := deltaInf fInf fNodeInf
      let T := vecnaTimeBound τ t p 1 1 Δ ΔInf (1 / 4)
      let B := vecnaBatch T τ t
      let α := vecnaAlpha 1 p B
      let ζ := vecnaZeta 1 1 p B ΔInf
      let K := Nat.ceil (vecnaIterBound 1 1 Δ ΔInf (1 / 4) p B)
      let γ := Optimization.sgdStepSize 1 α 1 ζ (1 / 4) K
      0 < α ∧ 0 < ζ ∧
      ∃ k ≤ K,
        (∫ ω : ℕ → VecnaSample B (fun _ ↦ ℝ),
          ‖gradient (heterogObjective fNode)
            (vecnaIterates x₀ gNode t B p γ (fun m ω ↦ ω m) k ω)‖ ^ 2
            ∂(Measure.infinitePi (fun _ ↦ vecnaStepMeasure ν μTime B)) ≤ 1 / 4) ∧
        ∀ ω : ℕ → VecnaSample B (fun _ ↦ ℝ),
          vecnaTotalTime τ t B k ω ≤ 288 * (Δ * 1 / (1 / 4)) * T := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let c : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e₀, -e₀]
  let fNode : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i x ↦ ‖x - c i‖ ^ 2 / 2
  let gradfNode : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun i x ↦ x - c i
  let fNodeInf : Fin 2 → ℝ := fun _ ↦ 0
  let fInf : ℝ := 1 / 2
  let ν : Fin 2 → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let μ₀ : Measure ℝ :=
    ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 2
  let μ₁ : Measure ℝ :=
    ENNReal.ofReal (1 / 4) • Measure.dirac 0 + ENNReal.ofReal (3 / 4) • Measure.dirac 2
  let μTime : Fin 2 → Measure ℝ := ![μ₀, μ₁]
  let gNode : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun i x s ↦ gradfNode i x + s • e₀
  let τ : Fin 2 → ℝ := ![1, 2]
  let t : Fin 2 → ℝ := fun _ ↦ 1
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  let x₀ : EuclideanSpace ℝ (Fin 1) := e₀
  have hν : ∀ i : Fin 2, IsProbabilityMeasure (ν i) := fun _ ↦ inferInstance
  have hμ : ∀ i : Fin 2, IsProbabilityMeasure (μTime i) := fun i ↦ by
    fin_cases i
    · exact isProb_twoPoint (by norm_num) (by norm_num) (by norm_num)
    · exact isProb_twoPoint (by norm_num) (by norm_num) (by norm_num)
  have hf : ∀ i, TauCeti.HasLipschitzGrad 1 (fNode i) (gradfNode i) := fun i ↦
    hasLipschitzGrad_half_norm_sq_sub (c i)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  have hobj : ∀ x : EuclideanSpace ℝ (Fin 1), heterogObjective fNode x = (‖x‖ ^ 2 + 1) / 2 :=
    fun x ↦ by
      rw [heterogObjective_apply, Fin.sum_univ_two]
      have hpar := parallelogram_law_with_norm ℝ x e₀
      have he₀_sq : ‖e₀‖ ^ 2 = 1 := by rw [he₀_norm]; norm_num
      dsimp [fNode]; rw [show c 0 = e₀ from rfl, show c 1 = -e₀ from rfl, sub_neg_eq_add]; linarith
  have hfInf : IsGLB (Set.range (heterogObjective fNode)) fInf :=
    ⟨fun _ ⟨x, hx⟩ ↦ by rw [← hx, hobj x]; nlinarith [sq_nonneg ‖x‖],
     fun b hb ↦ (show heterogObjective fNode 0 = fInf by rw [hobj 0]; norm_num [fInf]) ▸
       hb (Set.mem_range_self 0)⟩
  have hlowNode : ∀ i y, fNodeInf i ≤ fNode i y := fun i y ↦ by dsimp [fNodeInf, fNode]; positivity
  have hvar : ∀ i, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) 1 := fun i ↦ by
    have hid : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    have hmean : ∫ s : ℝ, s ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
    have hsq : ∫ s : ℝ, s ^ 2 ∂gaussianReal 0 1 = 1 := by
      have hv : Var[fun s : ℝ ↦ s; gaussianReal 0 1] = 1 := by simp
      rw [variance_eq_integral measurable_id'.aemeasurable, hmean] at hv; simpa using hv
    have hse₀ : MemLp (fun s : ℝ ↦ s • e₀) 2 (gaussianReal 0 1) :=
      hid.smul (memLp_const (p := ∞) e₀)
    rw [isUnbiasedVarianceBounded_iff]
    refine ⟨zero_le_one, fun x ↦ (memLp_const (gradfNode i x)).add hse₀, fun x ↦ ?_, fun x ↦ ?_⟩
    · have hadd := integral_add (integrable_const (gradfNode i x)) (hse₀.integrable one_le_two)
      change ∫ s : ℝ, gradfNode i x + s • e₀ ∂(gaussianReal 0 1) = gradfNode i x
      rw [hadd, integral_const, probReal_univ, one_smul, integral_smul_const, hmean, zero_smul,
        add_zero]
    · simp_rw [show ∀ s : ℝ, ‖gNode i x s - gradfNode i x‖ ^ 2 = s ^ 2 from
        fun s ↦ by simp [gNode, norm_smul, he₀_norm]]
      exact hsq.le
  have hg_sm : ∀ i, StronglyMeasurable (Function.uncurry (gNode i)) := fun i ↦
    (((hf i).continuous_grad.comp continuous_fst).add
      (continuous_snd.smul continuous_const)).stronglyMeasurable
  have hτ : ∀ i, 0 < τ i := fun i ↦ by fin_cases i <;> norm_num [τ]
  have ht : ∀ i, 0 ≤ t i := fun _ ↦ zero_le_one
  have hp : ∀ i, p i = vecnaProb μTime t i := fun i ↦ by
    fin_cases i
    · change (1 / 2 : ℝ) = μ₀.real (Set.Iic 1); exact (vecnaProb_twoPoint (by norm_num) _).symm
    · change (1 / 4 : ℝ) = μ₁.real (Set.Iic 1); exact (vecnaProb_twoPoint (by norm_num) _).symm
  have hp_pos : ∀ i, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hdelta : deltaInf fInf fNodeInf = 1 := by
    rw [deltaInf_apply, Fin.sum_univ_two]; norm_num [fInf, fNodeInf]
  have hgap : initialGap (heterogObjective fNode) fInf x₀ = 1 / 2 := by
    rw [initialGap_apply, hobj x₀]; simp only [x₀, he₀_norm, one_pow, fInf]; norm_num
  have hgrad0_sq : 1 / 4 < ‖gradient (heterogObjective fNode) x₀‖ ^ 2 := by
    have hgrad_all : ∀ i, HasGradientAt (fNode i) (gradfNode i x₀) x₀ := fun i ↦
      hasGradientAt_iff_hasFDerivAt.2 (((hf i).hasFDerivAt x₀).congr_fderiv (by ext v; simp))
    rw [gradient_heterogObjective_eq hgrad_all, Fin.sum_univ_two]
    have hsum : (2 : ℝ)⁻¹ • (gradfNode 0 x₀ + gradfNode 1 x₀) = e₀ := by
      ext j; simp [gradfNode, c, x₀]; ring
    simp only [Nat.cast_ofNat]; rw [hsum, he₀_norm]; norm_num
  have hn : (0 : ℕ) < 2 := by norm_num
  let Δ := initialGap (heterogObjective fNode) fInf x₀
  let ΔInf := deltaInf fInf fNodeInf
  let T := vecnaTimeBound τ t p 1 1 Δ ΔInf (1 / 4)
  let B := vecnaBatch T τ t
  have hB_pos : ∀ i : Fin 2, 0 < B i :=
    vecnaBatch_pos hn (fun i ↦ add_pos_of_pos_of_nonneg (hτ i) (ht i)) hp_pos
      (fun i ↦ hp i ▸ vecnaProb_le_one μTime t i) zero_le_one zero_le_one
      (by linarith [hgap]) (by linarith [hdelta]) (by norm_num)
  have hα_pos : 0 < vecnaAlpha 1 p B := by
    rw [vecnaAlpha_eq_of_pos hn]
    refine mul_pos (by norm_num) (lt_of_lt_of_le (b := (1 - p 0) / (p 0 * (B 0 : ℝ))) ?_
      (Finset.le_sup' (fun i ↦ (1 - p i) / (p i * (B i : ℝ))) (Finset.mem_univ 0)))
    have hB0 : (0 : ℝ) < B 0 := Nat.cast_pos.2 (hB_pos 0)
    rw [show p 0 = 1 / 2 from rfl]; positivity
  have hζ_pos : 0 < vecnaZeta 1 1 p B ΔInf := by
    rw [vecnaZeta_eq_of_pos hn]
    have h1 : 0 < (1 : ℝ) / (2 : ℝ) ^ 2 * ∑ i : Fin 2, (p i * (B i : ℝ))⁻¹ :=
      mul_pos (by norm_num) (Finset.sum_pos
        (fun i _ ↦ inv_pos.2 (mul_pos (hp_pos i) (Nat.cast_pos.2 (hB_pos i))))
        ⟨0, Finset.mem_univ _⟩)
    have h2 : 0 ≤ (2 * (1 : ℝ) / 2) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ (1 - p i) / (p i * (B i : ℝ))) * ΔInf :=
      mul_nonneg (mul_nonneg (by norm_num)
        (Finset.le_sup'_of_le (f := fun i ↦ (1 - p i) / (p i * (B i : ℝ)))
          (Finset.mem_univ (0 : Fin 2)) (by rw [show p 0 = 1 / 2 from rfl]; positivity)))
        (by linarith [hdelta])
    linarith
  obtain ⟨k, hkK, hconv, htime⟩ := theorem_heteromindflayer_time_complexity hn hf hfInf hlowNode
    hvar hg_sm zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4) τ t hτ ht hp hp_pos x₀
  exact ⟨fNode, gradfNode, fNodeInf, fInf, ν, μTime, gNode, τ, t, p, x₀,
    hν 0, hν 1, hμ 0, hμ 1, hf, hfInf, hlowNode, hvar, hg_sm, hτ, ht, hp, hp_pos,
    by linarith [hdelta], by linarith [hgap], hgrad0_sq, hα_pos, hζ_pos, k, hkK, hconv, htime⟩

/-- Under nondecreasing worker time budgets `τ_0 + t_0 ≤ ⋯ ≤ τ_{n-1} + t_{n-1}`, the leading term
`max_i (τ_i + t_i)` of `vecnaTimeBound` equals `τ_{n-1} + t_{n-1}` (`paper.tex:1300`). -/
theorem vecnaTimeBound_sup_eq_last_of_mono {n : ℕ} (hn : 0 < n) {τ t : Fin n → ℝ}
    (hmono : Monotone (fun i : Fin n ↦ τ i + t i)) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ τ i + t i) =
      τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ + t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
  le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ hmono (Fin.le_iff_val_le_val.2 (Nat.le_sub_one_of_lt i.isLt)))
    (Finset.le_sup' (fun i ↦ τ i + t i) (Finset.mem_univ _))

end Witness

end Papers.arxiv_2410_04285

end
