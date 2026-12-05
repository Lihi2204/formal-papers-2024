module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Guo, Zhongqiang Ren, Chen Wang,
   "iMTSP: Solving Min-Max Multiple Traveling Salesman Problem with Imperative Learning",
   arXiv:2405.00285, https://arxiv.org/abs/2405.00285. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2405_00285.ControlVariate

import CslibFrontier.GameTheory.PredictionMarket.LMSR
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Score-Function Gradient Estimators and Surrogate Variance Gradient

Formalizes Section 4.3 (`Gradient`, `Control Variate`, and `Surrogate Network`, `main.tex:221-233,
306-328`) of Guo, Ren, and Wang,
*iMTSP: Solving Min-Max Multiple Traveling Salesman Problem with Imperative Learning*
(`arXiv:2405.00285`).

## Main definitions

* `Papers.arxiv_2405_00285.discretePMF`: canonical `PMF 𝒜` built from a nonnegative normalized
  probability vector on a finite allocation space `𝒜`.
* `Papers.arxiv_2405_00285.expectedCost`: expected lower-level cost `𝔼_{a ~ P_θ}[L(a)]`.
* `Papers.arxiv_2405_00285.scoreFDeriv` and `scoreDeriv`: score function `∇_θ log P_θ(a)`.
* `Papers.arxiv_2405_00285.reinforceFDeriv` and `reinforceDeriv`: log-derivative / REINFORCE
  gradient estimator `L(a) ∇_θ log P_θ(a)` (`main.tex:231`).
* `Papers.arxiv_2405_00285.cvGradFDeriv` and `cvGradDeriv`: control-variate gradient estimator
  `[L(a) - c(a)] ∇_θ log P_θ(a) + ∇_θ 𝔼_{a' ~ P_θ}[c(a')]` (repaired Equations (11)–(12),
  `main.tex:306-315`).
* `Papers.arxiv_2405_00285.deterministicSurrogateGradDeriv`: literal deterministic-`L'`
  estimator `[L(a) - s(θ)] ∂_θ log P_θ(a) + ∂_θ s(θ)` (`main.tex:309-317`).
* `Papers.arxiv_2405_00285.surrogateObjective`: surrogate variance objective
  `U_γ = Var(∂U_θ/∂θ)` (`main.tex:319`).

## Main results

* `Papers.arxiv_2405_00285.hasFDerivAt_expectedCost_eq_score` and
  `hasDerivAt_expectedCost_eq_score`: exact log-derivative (REINFORCE) identity (`main.tex:231`).
* `Papers.arxiv_2405_00285.expected_baselineReinforceFDeriv_eq_fderiv`: unbiasedness of a
  deterministic baseline `b`.
* `Papers.arxiv_2405_00285.cvGradDeriv_eq_controlVariate`: `cvGradDeriv` equals
  `controlVariate` at `ζ = -1` applied to the allocation and surrogate score estimators.
* `Papers.arxiv_2405_00285.expected_cvGradFDeriv_eq_fderiv` and
  `expected_cvGradDeriv_eq_deriv`: unbiasedness of the sample-dependent control-variate gradient
  estimator.
* `Papers.arxiv_2405_00285.expected_deterministicSurrogateGradDeriv_eq` and
  `counterexample_deterministic_surrogate_biased`: exact bias `+∂_θ s(θ)` when `L' = s(P(θ); γ)`
  is independent of the discrete allocation sample (`main.tex:306-317`, see `README.md`
  `## Formalization Notes`).
* `Papers.arxiv_2405_00285.hasDerivAt_variance_eq_deriv_expected_sq` and
  `hasDerivAt_surrogateObjective_cvGrad`: surrogate variance-gradient identity
  `∂U_γ/∂γ = ∂/∂γ 𝔼[(∂U_θ/∂θ)²]` (Equation `\label{eq:grad-gamma}`, `main.tex:324-325`).
* `Papers.arxiv_2405_00285.counterexample_surrogate_expected_sq_deriv_nonzero`: refutation of
  the prose claim at `main.tex:327` that `∂/∂γ 𝔼[(∂U_θ/∂θ)²]` vanishes identically (the vanishing
  term is `∂/∂γ (𝔼[∂U_θ/∂θ])²`; see `README.md` `## Formalization Notes`).
* `Papers.arxiv_2405_00285.nonvacuity_gradient_estimator`: concrete softmax witness exhibiting
  unbiasedness, strict variance reduction over REINFORCE, and Equation `\label{eq:grad-gamma}`.
-/

public section

namespace Papers.arxiv_2405_00285

open MeasureTheory ProbabilityTheory Cslib.GameTheory.PredictionMarket
open scoped ENNReal

section DiscretePMF

variable {𝒜 : Type*} [Fintype 𝒜]

/-- Canonical `PMF 𝒜` built from a nonnegative normalized real weight vector `p : 𝒜 → ℝ`. -/
noncomputable def discretePMF (p : 𝒜 → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) : PMF 𝒜 :=
  ⟨fun a ↦ ENNReal.ofReal (p a), by
    have h : ∑ a, ENNReal.ofReal (p a) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hp a), hsum, ENNReal.ofReal_one]
    rw [← h]
    exact hasSum_fintype _⟩

/-- Pointwise real probability mass of `discretePMF`. -/
theorem discretePMF_toReal (p : 𝒜 → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) (a : 𝒜) :
    (discretePMF p hp hsum a).toReal = p a :=
  ENNReal.toReal_ofReal (hp a)

/-- Expectation under `(discretePMF p hp hsum).toMeasure` is the finite weighted sum
`∑ a, p a * f a`. -/
theorem integral_discretePMF_toMeasure [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (p : 𝒜 → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) (f : 𝒜 → ℝ) :
    ∫ a, f a ∂(discretePMF p hp hsum).toMeasure = ∑ a, p a * f a := by
  rw [PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [discretePMF_toReal, smul_eq_mul]

/-- Every real function on a finite measurable singleton space is square-integrable under
`(discretePMF p hp hsum).toMeasure`. -/
theorem memLp_discretePMF_toMeasure [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (p : 𝒜 → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) (f : 𝒜 → ℝ) :
    MemLp f 2 (discretePMF p hp hsum).toMeasure := by
  have hmeas : AEStronglyMeasurable f (discretePMF p hp hsum).toMeasure :=
    (measurable_of_finite f).aestronglyMeasurable
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ a : 𝒜, ‖f a‖ ≤ C := by
    by_cases hne : (Finset.univ : Finset 𝒜).Nonempty
    · obtain ⟨a₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun a ↦ ‖f a‖) hne
      exact ⟨‖f a₀‖, fun a ↦ hmax a (Finset.mem_univ a)⟩
    · refine ⟨0, fun a ↦ ?_⟩
      exact absurd ⟨a, Finset.mem_univ a⟩ hne
  exact (memLp_top_of_bound hmeas C (Filter.Eventually.of_forall hC)).mono_exponent le_top

/-- Finite-sum formula `Var[f; μ] = ∑ p_a f_a² - (∑ p_a f_a)²` for `(discretePMF p).toMeasure`. -/
theorem variance_discretePMF_toMeasure [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (p : 𝒜 → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) (f : 𝒜 → ℝ) :
    Var[f; (discretePMF p hp hsum).toMeasure] =
      (∑ a, p a * (f a) ^ 2) - (∑ a, p a * f a) ^ 2 := by
  rw [variance_eq_sub (memLp_discretePMF_toMeasure p hp hsum f)]
  rw [integral_discretePMF_toMeasure, integral_discretePMF_toMeasure]
  rfl

end DiscretePMF

section FrechetScore

variable {𝒜 E : Type*} [Fintype 𝒜] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Expected lower-level cost `𝔼_{a ~ P_θ}[L(a)] = ∑_a P_θ(a) L(a)`. -/
def expectedCost (P : E → 𝒜 → ℝ) (L : 𝒜 → ℝ) (θ : E) : ℝ :=
  ∑ a, P θ a * L a

/-- Score function `∇_θ log P_θ(a)` as a continuous linear functional `E →L[ℝ] ℝ`. -/
noncomputable def scoreFDeriv (P : E → 𝒜 → ℝ) (θ₀ : E) (a : 𝒜) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun θ ↦ Real.log (P θ a)) θ₀

/-- Single-sample REINFORCE / log-derivative gradient estimator `L(a) • ∇_θ log P_θ(a)`
(`main.tex:231`). -/
noncomputable def reinforceFDeriv (P : E → 𝒜 → ℝ) (L : 𝒜 → ℝ) (θ₀ : E) (a : 𝒜) : E →L[ℝ] ℝ :=
  L a • scoreFDeriv P θ₀ a

/-- Baseline REINFORCE gradient estimator `(L(a) - b) • ∇_θ log P_θ(a)`. -/
noncomputable def baselineReinforceFDeriv (P : E → 𝒜 → ℝ) (L : 𝒜 → ℝ) (b : ℝ)
    (θ₀ : E) (a : 𝒜) : E →L[ℝ] ℝ :=
  (L a - b) • scoreFDeriv P θ₀ a

/-- Control-variate gradient estimator with sample-dependent surrogate `c : 𝒜 → ℝ`:
`(L(a) - c(a)) • ∇_θ log P_θ(a) + ∇_θ 𝔼_{a' ~ P_θ}[c(a')]`
(repaired Equations (11)–(12), `main.tex:306-315`). -/
noncomputable def cvGradFDeriv (P : E → 𝒜 → ℝ) (L c : 𝒜 → ℝ) (θ₀ : E) (a : 𝒜) : E →L[ℝ] ℝ :=
  (L a - c a) • scoreFDeriv P θ₀ a + fderiv ℝ (expectedCost P c) θ₀

omit [Fintype 𝒜] in
/-- Identity `P_θ(a) • ∇_θ log P_θ(a) = ∇_θ P_θ(a)` when `0 < P_θ(a)`. -/
theorem prob_smul_scoreFDeriv {P : E → 𝒜 → ℝ} {θ₀ : E} {a : 𝒜}
    (hpos : 0 < P θ₀ a) (hdiff : DifferentiableAt ℝ (fun θ ↦ P θ a) θ₀) :
    P θ₀ a • scoreFDeriv P θ₀ a = fderiv ℝ (fun θ ↦ P θ a) θ₀ := by
  rw [scoreFDeriv, fderiv.log hdiff hpos.ne', smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- **Zero expected score**: `∑_a P_θ(a) • ∇_θ log P_θ(a) = 0`. -/
theorem sum_prob_smul_scoreFDeriv_eq_zero {P : E → 𝒜 → ℝ} {θ₀ : E}
    (hsum : ∀ θ, ∑ a, P θ a = 1) (hpos : ∀ a, 0 < P θ₀ a)
    (hdiff : ∀ a, DifferentiableAt ℝ (fun θ ↦ P θ a) θ₀) :
    ∑ a, P θ₀ a • scoreFDeriv P θ₀ a = 0 := by
  have h1 : HasFDerivAt (fun θ ↦ ∑ a, P θ a) (∑ a, fderiv ℝ (fun θ ↦ P θ a) θ₀) θ₀ :=
    HasFDerivAt.fun_sum fun a _ ↦ (hdiff a).hasFDerivAt
  have hconst : (fun θ ↦ ∑ a, P θ a) = fun _ ↦ (1 : ℝ) := funext hsum
  rw [hconst] at h1
  have hzero : ∑ a, fderiv ℝ (fun θ ↦ P θ a) θ₀ = 0 :=
    h1.unique (hasFDerivAt_const (1 : ℝ) θ₀)
  calc ∑ a, P θ₀ a • scoreFDeriv P θ₀ a
      = ∑ a, fderiv ℝ (fun θ ↦ P θ a) θ₀ :=
        Finset.sum_congr rfl fun a _ ↦ prob_smul_scoreFDeriv (hpos a) (hdiff a)
    _ = 0 := hzero

/-- **Log-derivative / REINFORCE identity (Fréchet form)** (`main.tex:231`):
`∇_θ 𝔼_{a ~ P_θ}[L(a)] = 𝔼_{a ~ P_θ}[L(a) • ∇_θ log P_θ(a)]`. -/
theorem hasFDerivAt_expectedCost_eq_score {P : E → 𝒜 → ℝ} {L : 𝒜 → ℝ} {θ₀ : E}
    (hpos : ∀ a, 0 < P θ₀ a) (hdiff : ∀ a, DifferentiableAt ℝ (fun θ ↦ P θ a) θ₀) :
    HasFDerivAt (expectedCost P L) (∑ a, P θ₀ a • reinforceFDeriv P L θ₀ a) θ₀ := by
  have hterm : ∀ a ∈ (Finset.univ : Finset 𝒜),
      HasFDerivAt (fun θ ↦ P θ a * L a) (P θ₀ a • reinforceFDeriv P L θ₀ a) θ₀ := by
    intro a _
    have hmul : HasFDerivAt (fun θ ↦ P θ a * L a)
        (L a • fderiv ℝ (fun θ ↦ P θ a) θ₀) θ₀ :=
      (hdiff a).hasFDerivAt.mul_const (L a)
    have hEq : P θ₀ a • reinforceFDeriv P L θ₀ a = L a • fderiv ℝ (fun θ ↦ P θ a) θ₀ := by
      rw [reinforceFDeriv, smul_comm, prob_smul_scoreFDeriv (hpos a) (hdiff a)]
    rwa [hEq]
  exact HasFDerivAt.fun_sum hterm

/-- Expectation of the REINFORCE estimator equals `fderiv ℝ (expectedCost P L) θ₀`. -/
theorem fderiv_expectedCost_eq_expected_reinforce {P : E → 𝒜 → ℝ} {L : 𝒜 → ℝ} {θ₀ : E}
    (hpos : ∀ a, 0 < P θ₀ a) (hdiff : ∀ a, DifferentiableAt ℝ (fun θ ↦ P θ a) θ₀) :
    fderiv ℝ (expectedCost P L) θ₀ = ∑ a, P θ₀ a • reinforceFDeriv P L θ₀ a :=
  (hasFDerivAt_expectedCost_eq_score hpos hdiff).fderiv

/-- **Unbiasedness of baseline REINFORCE**: subtracting any sample-independent baseline `b : ℝ`
preserves the expectation `fderiv ℝ (expectedCost P L) θ₀`. -/
theorem expected_baselineReinforceFDeriv_eq_fderiv {P : E → 𝒜 → ℝ} {L : 𝒜 → ℝ} {θ₀ : E}
    (hsum : ∀ θ, ∑ a, P θ a = 1) (hpos : ∀ a, 0 < P θ₀ a)
    (hdiff : ∀ a, DifferentiableAt ℝ (fun θ ↦ P θ a) θ₀) (b : ℝ) :
    ∑ a, P θ₀ a • baselineReinforceFDeriv P L b θ₀ a = fderiv ℝ (expectedCost P L) θ₀ := by
  calc ∑ a, P θ₀ a • baselineReinforceFDeriv P L b θ₀ a
      = ∑ a, (P θ₀ a • reinforceFDeriv P L θ₀ a - b • (P θ₀ a • scoreFDeriv P θ₀ a)) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [baselineReinforceFDeriv, reinforceFDeriv, sub_smul, smul_sub, smul_comm (P θ₀ a) b]
    _ = (∑ a, P θ₀ a • reinforceFDeriv P L θ₀ a) - b • (∑ a, P θ₀ a • scoreFDeriv P θ₀ a) := by
        rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
    _ = fderiv ℝ (expectedCost P L) θ₀ := by
        rw [sum_prob_smul_scoreFDeriv_eq_zero hsum hpos hdiff, smul_zero, sub_zero,
          fderiv_expectedCost_eq_expected_reinforce hpos hdiff]

/-- **Unbiasedness of the control-variate gradient estimator (Fréchet form)**
(repaired Equations (11)–(12), `main.tex:306-315`): for any sample-dependent surrogate
`c : 𝒜 → ℝ`, the estimator `[L(a) - c(a)] • ∇_θ log P_θ(a) + ∇_θ 𝔼_{a' ~ P_θ}[c(a')]` has
exact expectation `∇_θ 𝔼_{a ~ P_θ}[L(a)]`. -/
theorem expected_cvGradFDeriv_eq_fderiv {P : E → 𝒜 → ℝ} {L c : 𝒜 → ℝ} {θ₀ : E}
    (hsum : ∀ θ, ∑ a, P θ a = 1) (hpos : ∀ a, 0 < P θ₀ a)
    (hdiff : ∀ a, DifferentiableAt ℝ (fun θ ↦ P θ a) θ₀) :
    ∑ a, P θ₀ a • cvGradFDeriv P L c θ₀ a = fderiv ℝ (expectedCost P L) θ₀ := by
  have hsplit : ∑ a, P θ₀ a • cvGradFDeriv P L c θ₀ a =
      (∑ a, P θ₀ a • reinforceFDeriv P L θ₀ a) - (∑ a, P θ₀ a • reinforceFDeriv P c θ₀ a) +
        (∑ a, P θ₀ a) • fderiv ℝ (expectedCost P c) θ₀ := by
    have hpt : ∀ a : 𝒜, P θ₀ a • cvGradFDeriv P L c θ₀ a =
        (P θ₀ a • reinforceFDeriv P L θ₀ a - P θ₀ a • reinforceFDeriv P c θ₀ a) +
          P θ₀ a • fderiv ℝ (expectedCost P c) θ₀ := fun a ↦ by
      simp only [cvGradFDeriv, reinforceFDeriv, sub_smul, smul_add, smul_sub]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_smul]
  rw [hsplit, ← fderiv_expectedCost_eq_expected_reinforce hpos hdiff,
    ← fderiv_expectedCost_eq_expected_reinforce hpos hdiff, hsum θ₀, one_smul, sub_add_cancel]

end FrechetScore

section ScalarAndSurrogate

variable {𝒜 : Type*} [Fintype 𝒜]

/-- Scalar score function `∂_θ log P_θ(a)` for `θ : ℝ`. -/
noncomputable def scoreDeriv (P : ℝ → 𝒜 → ℝ) (θ₀ : ℝ) (a : 𝒜) : ℝ :=
  deriv (fun θ ↦ Real.log (P θ a)) θ₀

/-- Scalar REINFORCE estimator `L(a) * ∂_θ log P_θ(a)` (`main.tex:231`). -/
noncomputable def reinforceDeriv (P : ℝ → 𝒜 → ℝ) (L : 𝒜 → ℝ) (θ₀ : ℝ) (a : 𝒜) : ℝ :=
  L a * scoreDeriv P θ₀ a

/-- Scalar control-variate gradient estimator with sample-dependent surrogate `c : 𝒜 → ℝ`:
`(L(a) - c(a)) * ∂_θ log P_θ(a) + ∂_θ 𝔼_{a' ~ P_θ}[c(a')]`
(repaired Equations (11)–(12), `main.tex:306-315`). -/
noncomputable def cvGradDeriv (P : ℝ → 𝒜 → ℝ) (L c : 𝒜 → ℝ) (θ₀ : ℝ) (a : 𝒜) : ℝ :=
  (L a - c a) * scoreDeriv P θ₀ a + deriv (expectedCost P c) θ₀

/-- Literal deterministic-surrogate gradient formula
`(L(a) - s(θ₀)) * ∂_θ log P_θ(a) + ∂_θ s(θ₀)` corresponding to reading `L' = s(P(θ); γ)` as
independent of the discrete allocation sample `a` (`main.tex:309-317`). -/
noncomputable def deterministicSurrogateGradDeriv (P : ℝ → 𝒜 → ℝ) (L : 𝒜 → ℝ)
    (s : ℝ → ℝ) (θ₀ : ℝ) (a : 𝒜) : ℝ :=
  (L a - s θ₀) * scoreDeriv P θ₀ a + deriv s θ₀

/-- Upper-level surrogate network objective `U_γ = Var(G(γ))` (`main.tex:319`). -/
noncomputable def surrogateObjective [MeasurableSpace 𝒜] (μ : Measure 𝒜)
    (G : ℝ → 𝒜 → ℝ) (γ : ℝ) : ℝ :=
  Var[G γ; μ]

omit [Fintype 𝒜] in
/-- Identity `P_θ(a) * ∂_θ log P_θ(a) = ∂_θ P_θ(a)` when `0 < P_θ(a)`. -/
theorem prob_mul_scoreDeriv {P : ℝ → 𝒜 → ℝ} {θ₀ : ℝ} {a : 𝒜}
    (hpos : 0 < P θ₀ a) (hdiff : DifferentiableAt ℝ (fun θ ↦ P θ a) θ₀) :
    P θ₀ a * scoreDeriv P θ₀ a = deriv (fun θ ↦ P θ a) θ₀ := by
  rw [scoreDeriv, deriv.log hdiff hpos.ne', mul_div_cancel₀ _ hpos.ne']

/-- Scalar zero expected score: `∑_a P_θ(a) * ∂_θ log P_θ(a) = 0`. -/
theorem sum_prob_mul_scoreDeriv_eq_zero {P : ℝ → 𝒜 → ℝ} {θ₀ : ℝ}
    (hsum : ∀ θ, ∑ a, P θ a = 1) (hpos : ∀ a, 0 < P θ₀ a)
    (hdiff : ∀ a, DifferentiableAt ℝ (fun θ ↦ P θ a) θ₀) :
    ∑ a, P θ₀ a * scoreDeriv P θ₀ a = 0 := by
  have h1 : HasDerivAt (fun θ ↦ ∑ a, P θ a) (∑ a, deriv (fun θ ↦ P θ a) θ₀) θ₀ :=
    HasDerivAt.fun_sum fun a _ ↦ (hdiff a).hasDerivAt
  have hconst : (fun θ ↦ ∑ a, P θ a) = fun _ ↦ (1 : ℝ) := funext hsum
  rw [hconst] at h1
  have hzero : ∑ a, deriv (fun θ ↦ P θ a) θ₀ = 0 := h1.unique (hasDerivAt_const θ₀ (1 : ℝ))
  calc ∑ a, P θ₀ a * scoreDeriv P θ₀ a
      = ∑ a, deriv (fun θ ↦ P θ a) θ₀ :=
        Finset.sum_congr rfl fun a _ ↦ prob_mul_scoreDeriv (hpos a) (hdiff a)
    _ = 0 := hzero

/-- **Scalar log-derivative / REINFORCE identity** (`main.tex:231`):
`HasDerivAt (expectedCost P L) (∑_a P_θ(a) * (L(a) * ∂_θ log P_θ(a))) θ₀`. -/
theorem hasDerivAt_expectedCost_eq_score {P : ℝ → 𝒜 → ℝ} {L : 𝒜 → ℝ} {θ₀ : ℝ}
    (hpos : ∀ a, 0 < P θ₀ a) (hdiff : ∀ a, DifferentiableAt ℝ (fun θ ↦ P θ a) θ₀) :
    HasDerivAt (expectedCost P L) (∑ a, P θ₀ a * reinforceDeriv P L θ₀ a) θ₀ := by
  have hterm : ∀ a ∈ (Finset.univ : Finset 𝒜),
      HasDerivAt (fun θ ↦ P θ a * L a) (P θ₀ a * reinforceDeriv P L θ₀ a) θ₀ := by
    intro a _
    have hmul : HasDerivAt (fun θ ↦ P θ a * L a) (deriv (fun θ ↦ P θ a) θ₀ * L a) θ₀ :=
      (hdiff a).hasDerivAt.mul_const (L a)
    have hEq : P θ₀ a * reinforceDeriv P L θ₀ a = deriv (fun θ ↦ P θ a) θ₀ * L a := by
      rw [reinforceDeriv, ← mul_assoc, mul_comm (P θ₀ a) (L a), mul_assoc,
        prob_mul_scoreDeriv (hpos a) (hdiff a), mul_comm]
    rwa [hEq]
  exact HasDerivAt.fun_sum hterm

/-- Derivative of `expectedCost P L` equals the expected scalar REINFORCE estimator. -/
theorem deriv_expectedCost_eq_expected_reinforce {P : ℝ → 𝒜 → ℝ} {L : 𝒜 → ℝ} {θ₀ : ℝ}
    (hpos : ∀ a, 0 < P θ₀ a) (hdiff : ∀ a, DifferentiableAt ℝ (fun θ ↦ P θ a) θ₀) :
    deriv (expectedCost P L) θ₀ = ∑ a, P θ₀ a * reinforceDeriv P L θ₀ a :=
  (hasDerivAt_expectedCost_eq_score hpos hdiff).deriv

/-- **Connection to Lemma 1 (`controlVariate`)** (`main.tex:306-315`): `cvGradDeriv` is literally
the control-variate estimator `controlVariate` at `ζ = -1` applied to `h = reinforceDeriv P L θ₀`
and `c_score = reinforceDeriv P c θ₀`. -/
theorem cvGradDeriv_eq_controlVariate [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {P : ℝ → 𝒜 → ℝ} {L c : 𝒜 → ℝ} {θ₀ : ℝ}
    (hsum : ∀ θ, ∑ a, P θ a = 1) (hpos : ∀ a, 0 < P θ₀ a)
    (hdiff : ∀ a, DifferentiableAt ℝ (fun θ ↦ P θ a) θ₀) (a : 𝒜) :
    cvGradDeriv P L c θ₀ a =
      controlVariate (reinforceDeriv P L θ₀) (reinforceDeriv P c θ₀)
        (discretePMF (P θ₀) (fun x ↦ (hpos x).le) (hsum θ₀)).toMeasure (-1) a := by
  rw [controlVariate_neg_one, integral_discretePMF_toMeasure,
    ← deriv_expectedCost_eq_expected_reinforce hpos hdiff,
    cvGradDeriv, reinforceDeriv, reinforceDeriv]
  ring

/-- **Unbiasedness of scalar `cvGradDeriv`** (repaired Equation (12), `main.tex:306-315`):
`∑_a P_θ(a) * cvGradDeriv P L c θ₀ a = deriv (expectedCost P L) θ₀`. -/
theorem expected_cvGradDeriv_eq_deriv {P : ℝ → 𝒜 → ℝ} {L c : 𝒜 → ℝ} {θ₀ : ℝ}
    (hsum : ∀ θ, ∑ a, P θ a = 1) (hpos : ∀ a, 0 < P θ₀ a)
    (hdiff : ∀ a, DifferentiableAt ℝ (fun θ ↦ P θ a) θ₀) :
    ∑ a, P θ₀ a * cvGradDeriv P L c θ₀ a = deriv (expectedCost P L) θ₀ := by
  have hsplit : ∑ a, P θ₀ a * cvGradDeriv P L c θ₀ a =
      (∑ a, P θ₀ a * reinforceDeriv P L θ₀ a) - (∑ a, P θ₀ a * reinforceDeriv P c θ₀ a) +
        (∑ a, P θ₀ a) * deriv (expectedCost P c) θ₀ := by
    have hpt : ∀ a : 𝒜, P θ₀ a * cvGradDeriv P L c θ₀ a =
        (P θ₀ a * reinforceDeriv P L θ₀ a - P θ₀ a * reinforceDeriv P c θ₀ a) +
          P θ₀ a * deriv (expectedCost P c) θ₀ := fun a ↦ by
      simp only [cvGradDeriv, reinforceDeriv]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hsplit, ← deriv_expectedCost_eq_expected_reinforce hpos hdiff,
    ← deriv_expectedCost_eq_expected_reinforce hpos hdiff, hsum θ₀]
  ring

/-- **Exact bias of the deterministic-`L'` estimator** (`main.tex:309-317`): if `L' = s(θ₀)` is
independent of the sampled allocation `a`, then
`𝔼[(L(a) - s(θ₀)) ∂_θ log P_θ(a) + ∂_θ s(θ₀)] = ∂_θ 𝔼[L] + ∂_θ s(θ₀)`. -/
theorem expected_deterministicSurrogateGradDeriv_eq {P : ℝ → 𝒜 → ℝ} {L : 𝒜 → ℝ} {s : ℝ → ℝ}
    {θ₀ : ℝ} (hsum : ∀ θ, ∑ a, P θ a = 1) (hpos : ∀ a, 0 < P θ₀ a)
    (hdiff : ∀ a, DifferentiableAt ℝ (fun θ ↦ P θ a) θ₀) :
    ∑ a, P θ₀ a * deterministicSurrogateGradDeriv P L s θ₀ a =
      deriv (expectedCost P L) θ₀ + deriv s θ₀ := by
  have hsplit : ∑ a, P θ₀ a * deterministicSurrogateGradDeriv P L s θ₀ a =
      (∑ a, P θ₀ a * reinforceDeriv P L θ₀ a) -
        s θ₀ * (∑ a, P θ₀ a * scoreDeriv P θ₀ a) +
        (∑ a, P θ₀ a) * deriv s θ₀ := by
    have hpt : ∀ a : 𝒜, P θ₀ a * deterministicSurrogateGradDeriv P L s θ₀ a =
        (P θ₀ a * reinforceDeriv P L θ₀ a - s θ₀ * (P θ₀ a * scoreDeriv P θ₀ a)) +
          P θ₀ a * deriv s θ₀ := fun a ↦ by
      simp only [deterministicSurrogateGradDeriv, reinforceDeriv]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [hsplit, ← deriv_expectedCost_eq_expected_reinforce hpos hdiff,
    sum_prob_mul_scoreDeriv_eq_zero hsum hpos hdiff, hsum θ₀]
  ring

/-- **Surrogate variance-gradient simplification** (Equation `\label{eq:grad-gamma}`,
`main.tex:322-325`): for any finite probability distribution `μ = (discretePMF p hp hsum).toMeasure`
and any differentiable family `G : ℝ → 𝒜 → ℝ` whose mean has zero derivative at `γ₀`,
`∂/∂γ Var[G(γ); μ] = ∂/∂γ 𝔼[G(γ)²]`. -/
theorem hasDerivAt_variance_eq_deriv_expected_sq [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {p : 𝒜 → ℝ} (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    {G : ℝ → 𝒜 → ℝ} {γ₀ : ℝ} (hG : ∀ a, DifferentiableAt ℝ (fun γ ↦ G γ a) γ₀)
    (hmean : deriv (fun γ ↦ ∫ a, G γ a ∂(discretePMF p hp hsum).toMeasure) γ₀ = 0) :
    HasDerivAt (fun γ ↦ Var[G γ; (discretePMF p hp hsum).toMeasure])
      (deriv (fun γ ↦ ∫ a, (G γ a) ^ 2 ∂(discretePMF p hp hsum).toMeasure) γ₀) γ₀ := by
  let μ := (discretePMF p hp hsum).toMeasure
  have hvarEq : (fun γ ↦ Var[G γ; μ]) =
      fun γ ↦ (∫ a, (G γ a) ^ 2 ∂μ) - (∫ a, G γ a ∂μ) ^ 2 := by
    ext γ
    rw [variance_discretePMF_toMeasure p hp hsum (G γ),
      integral_discretePMF_toMeasure, integral_discretePMF_toMeasure]
  rw [hvarEq]
  have hsqDiff : DifferentiableAt ℝ (fun γ ↦ ∫ a, (G γ a) ^ 2 ∂μ) γ₀ := by
    have heq : (fun γ ↦ ∫ a, (G γ a) ^ 2 ∂μ) = fun γ ↦ ∑ a, p a * (G γ a) ^ 2 := by
      ext γ
      exact integral_discretePMF_toMeasure p hp hsum _
    rw [heq]
    exact DifferentiableAt.fun_sum fun a _ ↦ ((hG a).pow 2).const_mul (p a)
  have hmeanDiff : DifferentiableAt ℝ (fun γ ↦ ∫ a, G γ a ∂μ) γ₀ := by
    have heq : (fun γ ↦ ∫ a, G γ a ∂μ) = fun γ ↦ ∑ a, p a * G γ a := by
      ext γ
      exact integral_discretePMF_toMeasure p hp hsum _
    rw [heq]
    exact DifferentiableAt.fun_sum fun a _ ↦ (hG a).const_mul (p a)
  have hmeanSq : HasDerivAt (fun γ ↦ (∫ a, G γ a ∂μ) ^ 2) 0 γ₀ := by
    have hpow := HasDerivAt.fun_pow hmeanDiff.hasDerivAt 2
    rw [hmean] at hpow
    simpa using hpow
  simpa using HasDerivAt.fun_sub hsqDiff.hasDerivAt hmeanSq

/-- **End-to-end surrogate network variance gradient** (Equation `\label{eq:grad-gamma}`,
`main.tex:319-325`): for the unbiased control-variate gradient estimator `cvGradDeriv P L (c γ) θ₀`
with a `γ`-differentiable surrogate `c : ℝ → 𝒜 → ℝ`, the gradient of `U_γ = Var(∂U_θ/∂θ)` equals
`∂/∂γ 𝔼[(∂U_θ/∂θ)²]` because `𝔼[∂U_θ/∂θ] = ∂_θ 𝔼[L]` is independent of `γ`. -/
theorem hasDerivAt_surrogateObjective_cvGrad [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {P : ℝ → 𝒜 → ℝ} {L : 𝒜 → ℝ} {c : ℝ → 𝒜 → ℝ} {θ₀ γ₀ : ℝ}
    (hsum : ∀ θ, ∑ a, P θ a = 1) (hpos : ∀ a, 0 < P θ₀ a)
    (hdiffP : ∀ a, DifferentiableAt ℝ (fun θ ↦ P θ a) θ₀)
    (hdiffC : ∀ a, DifferentiableAt ℝ (fun γ ↦ c γ a) γ₀) :
    HasDerivAt
      (surrogateObjective (discretePMF (P θ₀) (fun a ↦ (hpos a).le) (hsum θ₀)).toMeasure
        (fun γ ↦ cvGradDeriv P L (c γ) θ₀))
      (deriv (fun γ ↦ ∫ a, (cvGradDeriv P L (c γ) θ₀ a) ^ 2 ∂
        (discretePMF (P θ₀) (fun a ↦ (hpos a).le) (hsum θ₀)).toMeasure) γ₀) γ₀ := by
  let μ := (discretePMF (P θ₀) (fun a ↦ (hpos a).le) (hsum θ₀)).toMeasure
  have hGdiff : ∀ a, DifferentiableAt ℝ (fun γ ↦ cvGradDeriv P L (c γ) θ₀ a) γ₀ := by
    intro a
    have hderivExp : (fun γ ↦ deriv (expectedCost P (c γ)) θ₀) =
        fun γ ↦ ∑ a', (P θ₀ a' * scoreDeriv P θ₀ a') * c γ a' := by
      ext γ
      rw [deriv_expectedCost_eq_expected_reinforce hpos hdiffP]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [reinforceDeriv]
      ring
    have h1 : DifferentiableAt ℝ (fun γ ↦ (L a - c γ a) * scoreDeriv P θ₀ a) γ₀ :=
      ((differentiableAt_const (L a)).sub (hdiffC a)).mul_const _
    have h2 : DifferentiableAt ℝ (fun γ ↦ deriv (expectedCost P (c γ)) θ₀) γ₀ := by
      rw [hderivExp]
      exact DifferentiableAt.fun_sum fun a' _ ↦ (hdiffC a').const_mul _
    exact h1.add h2
  have hconstMean : (fun γ ↦ ∫ a, cvGradDeriv P L (c γ) θ₀ a ∂μ) =
      fun _ ↦ deriv (expectedCost P L) θ₀ := by
    ext γ
    rw [integral_discretePMF_toMeasure, expected_cvGradDeriv_eq_deriv hsum hpos hdiffP]
  have hmeanZero : deriv (fun γ ↦ ∫ a, cvGradDeriv P L (c γ) θ₀ a ∂μ) γ₀ = 0 := by
    rw [hconstMean, deriv_const]
  exact hasDerivAt_variance_eq_deriv_expected_sq (fun a ↦ (hpos a).le) (hsum θ₀) hGdiff hmeanZero

end ScalarAndSurrogate

section CounterexamplesAndWitness

private noncomputable def twoStateSoftmax (θ : ℝ) (a : Fin 2) : ℝ :=
  lmsrPrice 1 (fun i : Fin 2 ↦ if i = 0 then θ else 0) a

private theorem twoStateSoftmax_pos (θ : ℝ) (a : Fin 2) : 0 < twoStateSoftmax θ a :=
  lmsrPrice_pos 1 _ a

private theorem sum_twoStateSoftmax (θ : ℝ) : ∑ a : Fin 2, twoStateSoftmax θ a = 1 :=
  sum_lmsrPrice 1 _

private theorem twoStateSoftmax_zero_eq (a : Fin 2) : twoStateSoftmax 0 a = 1 / 2 := by
  simp only [twoStateSoftmax, lmsrPrice_apply, div_one, Fin.sum_univ_two, ite_self, Real.exp_zero]
  fin_cases a <;> norm_num

private theorem twoStateSoftmax_at_zero_idx (θ : ℝ) :
    twoStateSoftmax θ 0 = Real.exp θ / (Real.exp θ + 1) := by
  simp [twoStateSoftmax, lmsrPrice_apply, Fin.sum_univ_two]

private theorem twoStateSoftmax_at_one_idx (θ : ℝ) :
    twoStateSoftmax θ 1 = 1 / (Real.exp θ + 1) := by
  simp [twoStateSoftmax, lmsrPrice_apply, Fin.sum_univ_two]

private theorem differentiableAt_twoStateSoftmax (θ : ℝ) (a : Fin 2) :
    DifferentiableAt ℝ (fun t ↦ twoStateSoftmax t a) θ := by
  have hdenPos : 0 < Real.exp θ + 1 := by linarith [Real.exp_pos θ]
  have hden : DifferentiableAt ℝ (fun t : ℝ ↦ Real.exp t + 1) θ :=
    Real.differentiableAt_exp.add (differentiableAt_const 1)
  fin_cases a
  · change DifferentiableAt ℝ (fun t ↦ twoStateSoftmax t 0) θ
    simp_rw [twoStateSoftmax_at_zero_idx]
    exact Real.differentiableAt_exp.fun_div hden hdenPos.ne'
  · change DifferentiableAt ℝ (fun t ↦ twoStateSoftmax t 1) θ
    simp_rw [twoStateSoftmax_at_one_idx]
    exact (differentiableAt_const 1).fun_div hden hdenPos.ne'

private theorem deriv_twoStateSoftmax_zero_at_zero :
    deriv (fun t ↦ twoStateSoftmax t 0) 0 = 1 / 4 := by
  simp_rw [twoStateSoftmax_at_zero_idx]
  have hden : HasDerivAt (fun t : ℝ ↦ Real.exp t + 1) 1 0 := by
    have h := HasDerivAt.fun_add (Real.hasDerivAt_exp 0) (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    simpa using h
  have hd := HasDerivAt.fun_div (Real.hasDerivAt_exp 0) hden (by norm_num)
  rw [hd.deriv]
  norm_num

private theorem deriv_twoStateSoftmax_one_at_zero :
    deriv (fun t ↦ twoStateSoftmax t 1) 0 = -1 / 4 := by
  simp_rw [twoStateSoftmax_at_one_idx]
  have hden : HasDerivAt (fun t : ℝ ↦ Real.exp t + 1) 1 0 := by
    have h := HasDerivAt.fun_add (Real.hasDerivAt_exp 0) (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    simpa using h
  have hd := HasDerivAt.fun_div (hasDerivAt_const (0 : ℝ) (1 : ℝ)) hden (by norm_num)
  rw [hd.deriv]
  norm_num

private theorem scoreDeriv_twoStateSoftmax_zero_at_zero :
    scoreDeriv twoStateSoftmax 0 0 = 1 / 2 := by
  have hmul := prob_mul_scoreDeriv (twoStateSoftmax_pos 0 0) (differentiableAt_twoStateSoftmax 0 0)
  rw [twoStateSoftmax_zero_eq, deriv_twoStateSoftmax_zero_at_zero] at hmul
  linarith

private theorem scoreDeriv_twoStateSoftmax_one_at_zero :
    scoreDeriv twoStateSoftmax 0 1 = -1 / 2 := by
  have hmul := prob_mul_scoreDeriv (twoStateSoftmax_pos 0 1) (differentiableAt_twoStateSoftmax 0 1)
  rw [twoStateSoftmax_zero_eq, deriv_twoStateSoftmax_one_at_zero] at hmul
  linarith

/-- **Counterexample to unbiasedness with deterministic `L' = s(P(θ); γ)`**
(Section 4.3, `main.tex:306-317`; see `README.md` `## Formalization Notes`): on a smooth, strictly
positive two-allocation softmax family `P_θ` with non-constant cost `L = ![1, 3]` and smooth
deterministic surrogate `s(θ) = θ`, the literal deterministic-`L'` formula
`[L(a) - s(θ)] ∂_θ log P_θ(a) + ∂_θ s(θ)` has bias `∂_θ s(0) = 1 ≠ 0` and is therefore biased. -/
theorem counterexample_deterministic_surrogate_biased :
    ∃ (P : ℝ → Fin 2 → ℝ) (L : Fin 2 → ℝ) (s : ℝ → ℝ) (θ₀ : ℝ),
      (∀ θ, ∑ a, P θ a = 1) ∧
      (∀ a, 0 < P θ₀ a) ∧
      (∀ a, DifferentiableAt ℝ (fun θ ↦ P θ a) θ₀) ∧
      DifferentiableAt ℝ s θ₀ ∧
      ∑ a, P θ₀ a * deterministicSurrogateGradDeriv P L s θ₀ a ≠
        deriv (expectedCost P L) θ₀ := by
  refine ⟨twoStateSoftmax, ![1, 3], id, 0, sum_twoStateSoftmax, twoStateSoftmax_pos 0,
    differentiableAt_twoStateSoftmax 0, differentiableAt_id, ?_⟩
  rw [expected_deterministicSurrogateGradDeriv_eq sum_twoStateSoftmax (twoStateSoftmax_pos 0)
    (differentiableAt_twoStateSoftmax 0), deriv_id]
  linarith

/-- **Counterexample to the prose claim at `main.tex:327`** (see `README.md`
`## Formalization Notes`): for the unbiased control-variate gradient estimator `G(γ) = cvGradDeriv`
on the two-allocation softmax family with `L = ![0, 2]` and `c(γ) = ![0, γ]` at `θ₀ = 0, γ₀ = 0`,
the squared-expectation derivative `∂/∂γ (𝔼[G(γ)])²` is `0`, whereas the second-moment derivative
`∂/∂γ 𝔼[G(γ)²]` is nonzero (`-1/4 ≠ 0`). -/
theorem counterexample_surrogate_expected_sq_deriv_nonzero :
    ∃ (P : ℝ → Fin 2 → ℝ) (L : Fin 2 → ℝ) (c : ℝ → Fin 2 → ℝ) (θ₀ γ₀ : ℝ)
      (hsum : ∀ θ, ∑ a, P θ a = 1) (hpos : ∀ a, 0 < P θ₀ a),
      (∀ a, DifferentiableAt ℝ (fun θ ↦ P θ a) θ₀) ∧
      (∀ a, DifferentiableAt ℝ (fun γ ↦ c γ a) γ₀) ∧
      deriv (fun γ ↦ (∫ a, cvGradDeriv P L (c γ) θ₀ a ∂
        (discretePMF (P θ₀) (fun a ↦ (hpos a).le) (hsum θ₀)).toMeasure) ^ 2) γ₀ = 0 ∧
      deriv (fun γ ↦ ∫ a, (cvGradDeriv P L (c γ) θ₀ a) ^ 2 ∂
        (discretePMF (P θ₀) (fun a ↦ (hpos a).le) (hsum θ₀)).toMeasure) γ₀ ≠ 0 := by
  let L : Fin 2 → ℝ := ![0, 2]
  let c : ℝ → Fin 2 → ℝ := fun γ ↦ ![0, γ]
  refine ⟨twoStateSoftmax, L, c, 0, 0, sum_twoStateSoftmax, twoStateSoftmax_pos 0,
    differentiableAt_twoStateSoftmax 0, ?_, ?_, ?_⟩
  · intro a
    fin_cases a
    · simp [c]
    · simp [c]
  · have hconst : (fun γ ↦ (∫ a, cvGradDeriv twoStateSoftmax L (c γ) 0 a ∂
        (discretePMF (twoStateSoftmax 0) (fun a ↦ (twoStateSoftmax_pos 0 a).le)
          (sum_twoStateSoftmax 0)).toMeasure) ^ 2) =
        fun _ ↦ (deriv (expectedCost twoStateSoftmax L) 0) ^ 2 := by
      ext γ
      rw [integral_discretePMF_toMeasure,
        expected_cvGradDeriv_eq_deriv sum_twoStateSoftmax (twoStateSoftmax_pos 0)
          (differentiableAt_twoStateSoftmax 0)]
    rw [hconst, deriv_const]
  · have hformula : (fun γ ↦ ∫ a, (cvGradDeriv twoStateSoftmax L (c γ) 0 a) ^ 2 ∂
        (discretePMF (twoStateSoftmax 0) (fun a ↦ (twoStateSoftmax_pos 0 a).le)
          (sum_twoStateSoftmax 0)).toMeasure) =
        fun γ ↦ (1 / 16 : ℝ) * γ ^ 2 - (1 / 4 : ℝ) * γ + 1 / 2 := by
      ext γ
      rw [integral_discretePMF_toMeasure, Fin.sum_univ_two]
      have hderivC : deriv (expectedCost twoStateSoftmax (c γ)) 0 = -γ / 4 := by
        rw [deriv_expectedCost_eq_expected_reinforce (twoStateSoftmax_pos 0)
          (differentiableAt_twoStateSoftmax 0), Fin.sum_univ_two]
        simp only [reinforceDeriv, twoStateSoftmax_zero_eq,
          scoreDeriv_twoStateSoftmax_zero_at_zero, scoreDeriv_twoStateSoftmax_one_at_zero,
          c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      simp only [cvGradDeriv, twoStateSoftmax_zero_eq,
        scoreDeriv_twoStateSoftmax_zero_at_zero, scoreDeriv_twoStateSoftmax_one_at_zero,
        hderivC, L, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hformula]
    have hd : HasDerivAt (fun γ : ℝ ↦ (1 / 16 : ℝ) * γ ^ 2 - (1 / 4 : ℝ) * γ + 1 / 2)
        (-1 / 4) 0 := by
      have h1 : HasDerivAt (fun γ : ℝ ↦ (1 / 16 : ℝ) * γ ^ 2)
          ((1 / 16 : ℝ) * (2 * 0 ^ (2 - 1))) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 16 : ℝ)
      have h2 : HasDerivAt (fun γ : ℝ ↦ (1 / 4 : ℝ) * γ) (1 / 4 : ℝ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 4 : ℝ)
      have h3 := (HasDerivAt.fun_sub h1 h2).fun_add (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ))
      convert h3 using 1
      norm_num
    rw [hd.deriv]
    norm_num

/-- Non-vacuity witness for the control-variate gradient estimator and Equation
`\label{eq:grad-gamma}` on a two-allocation softmax family with `L = ![0, 2]` and surrogate
`c(γ) = ![0, γ]`: verifies exact unbiasedness for all `γ`, strict variance reduction at `γ = 1`
compared to vanilla REINFORCE (`γ = 0`), and Equation `\label{eq:grad-gamma}`. -/
theorem nonvacuity_gradient_estimator :
    ∃ (P : ℝ → Fin 2 → ℝ) (L : Fin 2 → ℝ) (c : ℝ → Fin 2 → ℝ) (θ₀ γ₀ : ℝ)
      (hsum : ∀ θ, ∑ a, P θ a = 1) (hpos : ∀ a, 0 < P θ₀ a),
      (∀ γ, ∫ a, cvGradDeriv P L (c γ) θ₀ a ∂
        (discretePMF (P θ₀) (fun a ↦ (hpos a).le) (hsum θ₀)).toMeasure =
        deriv (expectedCost P L) θ₀) ∧
      Var[cvGradDeriv P L (c 1) θ₀;
        (discretePMF (P θ₀) (fun a ↦ (hpos a).le) (hsum θ₀)).toMeasure] <
        Var[reinforceDeriv P L θ₀;
          (discretePMF (P θ₀) (fun a ↦ (hpos a).le) (hsum θ₀)).toMeasure] ∧
      deriv (surrogateObjective
        (discretePMF (P θ₀) (fun a ↦ (hpos a).le) (hsum θ₀)).toMeasure
        (fun γ ↦ cvGradDeriv P L (c γ) θ₀)) γ₀ =
        deriv (fun γ ↦ ∫ a, (cvGradDeriv P L (c γ) θ₀ a) ^ 2 ∂
          (discretePMF (P θ₀) (fun a ↦ (hpos a).le) (hsum θ₀)).toMeasure) γ₀ := by
  let L : Fin 2 → ℝ := ![0, 2]
  let c : ℝ → Fin 2 → ℝ := fun γ ↦ ![0, γ]
  refine ⟨twoStateSoftmax, L, c, 0, 1, sum_twoStateSoftmax, twoStateSoftmax_pos 0, ?_, ?_, ?_⟩
  · intro γ
    rw [integral_discretePMF_toMeasure,
      expected_cvGradDeriv_eq_deriv sum_twoStateSoftmax (twoStateSoftmax_pos 0)
        (differentiableAt_twoStateSoftmax 0)]
  · have hderivC1 : deriv (expectedCost twoStateSoftmax (c 1)) 0 = -1 / 4 := by
      rw [deriv_expectedCost_eq_expected_reinforce (twoStateSoftmax_pos 0)
        (differentiableAt_twoStateSoftmax 0), Fin.sum_univ_two]
      simp only [reinforceDeriv, twoStateSoftmax_zero_eq,
        scoreDeriv_twoStateSoftmax_zero_at_zero, scoreDeriv_twoStateSoftmax_one_at_zero,
        c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [variance_discretePMF_toMeasure, variance_discretePMF_toMeasure,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [cvGradDeriv, reinforceDeriv, twoStateSoftmax_zero_eq,
      scoreDeriv_twoStateSoftmax_zero_at_zero, scoreDeriv_twoStateSoftmax_one_at_zero,
      hderivC1, L, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · refine (hasDerivAt_surrogateObjective_cvGrad sum_twoStateSoftmax (twoStateSoftmax_pos 0)
      (differentiableAt_twoStateSoftmax 0) ?_).deriv
    intro a
    fin_cases a
    · simp [c]
    · simp [c]

end CounterexamplesAndWitness

end Papers.arxiv_2405_00285
