module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houssem Sifaou, Osvaldo Simeone,
   "Semi-Supervised Learning via Cross-Prediction-Powered Inference for Wireless Systems",
   arXiv:2405.15415 (v1), https://arxiv.org/abs/2405.15415v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2405_15415.Losses

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Moments.Variance

/-!
# Minimizer Predicates, Asymptotic Sandwich Covariance, and Optimal Tuning

This module formalizes the global minimizer predicates, mean squared error (MSE) objective,
average predictor, asymptotic sandwich covariance matrices, closed-form optimal tuning parameter
(general and scalar mean-estimation specialization), and `[0, 1]` clipping optimality from
Sections II–IV of Sifaou and Simeone, *Semi-Supervised Learning via Cross-Prediction-Powered
Inference for Wireless Systems* (`arXiv:2405.15415v1`), in Lean under standard Lean axioms.

## Main declarations

* `IsPopulationMinimizer`, `IsErmMinimizer`, `IsSsMinimizer`, `IsPpiMinimizer`,
  `IsTunedPpiMinimizer`, `IsCppiMinimizer`, `IsTunedCppiMinimizer`: global `IsMinOn ... Set.univ`
  minimizer predicates with `_def`, `@[simp, grind =] *_iff`, and tuning-parameter reductions.
* `cppiMSE`, `IsOptimalTuning`, `IsOptimalUnitTuning`,
  `cppiMSE_eq_norm_sub_sq_add_trace_covMatrix`: MSE functional and bias–variance decomposition.
* `avgPredictor`, `integral_model_eq_avgPredictor`, `V_fbar`, `V_Delta`, `sigmaCppi`:
  average predictor and asymptotic covariance matrices with `PosSemidef`, `IsHermitian`, and
  quadratic / trace expansions in `lam`.
* `lambdaOpt`, `isMinOn_trace_sigmaCppi_lambdaOpt`, `isMinOn_trace_sigmaCppi_iff_eq_lambdaOpt`,
  `clipUnit`, `isMinOn_Icc_trace_sigmaCppi_clipUnit`, `isMinOn_Icc_trace_sigmaCppi_iff_eq_clipUnit`,
  `lambdaOptMean`, `lambdaOpt_mean_eq`, `isMinOn_trace_sigmaCppi_mean_lambdaOptMean`,
  `exists_sigmaCppi_lambdaOpt_witness`: optimal tuning parameter, `[0, 1]` clipping optimality,
  mean-estimation specialization, and 2D intended-domain witness.

## Source correspondence

From `arxiv_version.tex` (`arXiv:2405.15415v1`):

* Sections II–III & IV-A (`\eqref{estimand}`, `\eqref{classic}`, `\eqref{SS_est}`, `\eqref{ppi}`,
  `\eqref{tppi}`, `\eqref{cp}`, `\eqref{tcp}`, `\eqref{lam_star}`): `IsPopulationMinimizer`,
  `IsErmMinimizer`, `IsSsMinimizer`, `IsPpiMinimizer`, `IsTunedPpiMinimizer`, `IsCppiMinimizer`,
  `IsTunedCppiMinimizer`, `cppiMSE`, `IsOptimalTuning`, `IsOptimalUnitTuning`.
* Section IV-B (`\eqref{average_predictor}`, `\eqref{vf}`, `\eqref{vdelta}`, `\eqref{sigma}`,
  `\eqref{opt_lam}`): `avgPredictor`, `integral_model_eq_avgPredictor`, `V_fbar`, `V_Delta`,
  `sigmaCppi`, `lambdaOpt`, `isMinOn_trace_sigmaCppi_lambdaOpt`,
  `isMinOn_trace_sigmaCppi_iff_eq_lambdaOpt`.
* Section IV-C (`\eqref{opt_lam_mean}`, line 594 clipping): `clipUnit`,
  `isMinOn_Icc_trace_sigmaCppi_clipUnit`, `lambdaOptMean`, `lambdaOpt_mean_eq`,
  `isMinOn_trace_sigmaCppi_mean_lambdaOptMean`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15415

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Global Minimizer Predicates and Mean Squared Error -/

section Minimizers

variable {Θ 𝒳 𝒴 : Type*} {n N K : ℕ}

/-- `θ` globally minimizes the population loss `populationLoss loss P_XY`. -/
def IsPopulationMinimizer [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (loss : Θ → 𝒳 → 𝒴 → ℝ) (P_XY : Measure (𝒳 × 𝒴)) (θ : Θ) : Prop :=
  IsMinOn (populationLoss loss P_XY) Set.univ θ

/-- Definitional expansion of `IsPopulationMinimizer`. -/
lemma isPopulationMinimizer_def [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (loss : Θ → 𝒳 → 𝒴 → ℝ) (P_XY : Measure (𝒳 × 𝒴)) (θ : Θ) :
    IsPopulationMinimizer loss P_XY θ = IsMinOn (populationLoss loss P_XY) Set.univ θ := by rfl

/-- Characterization of `IsPopulationMinimizer`. -/
@[simp, grind =] lemma isPopulationMinimizer_iff [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (loss : Θ → 𝒳 → 𝒴 → ℝ) (P_XY : Measure (𝒳 × 𝒴)) (θ : Θ) :
    IsPopulationMinimizer loss P_XY θ ↔
      ∀ θ' : Θ, populationLoss loss P_XY θ ≤ populationLoss loss P_XY θ' := by
  simp [IsPopulationMinimizer, IsMinOn, IsMinFilter]

/-- `θ` globally minimizes the empirical risk `ermLoss loss X Y`. -/
def IsErmMinimizer (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (θ : Θ) : Prop :=
  IsMinOn (ermLoss loss X Y) Set.univ θ

/-- Definitional expansion of `IsErmMinimizer`. -/
lemma isErmMinimizer_def (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (θ : Θ) :
    IsErmMinimizer loss X Y θ = IsMinOn (ermLoss loss X Y) Set.univ θ := by rfl

/-- Characterization of `IsErmMinimizer`. -/
@[simp, grind =] lemma isErmMinimizer_iff (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳)
    (Y : Fin n → 𝒴) (θ : Θ) :
    IsErmMinimizer loss X Y θ ↔ ∀ θ' : Θ, ermLoss loss X Y θ ≤ ermLoss loss X Y θ' := by
  simp [IsErmMinimizer, IsMinOn, IsMinFilter]

/-- `θ` globally minimizes the semi-supervised loss `ssLoss loss X Y Xtilde f γ`. -/
def IsSsMinimizer (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (γ : ℝ) (θ : Θ) : Prop :=
  IsMinOn (ssLoss loss X Y Xtilde f γ) Set.univ θ

/-- Definitional expansion of `IsSsMinimizer`. -/
lemma isSsMinimizer_def (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (γ : ℝ) (θ : Θ) :
    IsSsMinimizer loss X Y Xtilde f γ θ = IsMinOn (ssLoss loss X Y Xtilde f γ) Set.univ θ := by rfl

/-- Characterization of `IsSsMinimizer`. -/
@[simp, grind =] lemma isSsMinimizer_iff (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳)
    (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (γ : ℝ) (θ : Θ) :
    IsSsMinimizer loss X Y Xtilde f γ θ ↔
      ∀ θ' : Θ, ssLoss loss X Y Xtilde f γ θ ≤ ssLoss loss X Y Xtilde f γ θ' := by
  simp [IsSsMinimizer, IsMinOn, IsMinFilter]

/-- `θ` globally minimizes the prediction-powered inference loss `ppiLoss loss X Y Xtilde f`. -/
def IsPpiMinimizer (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (θ : Θ) : Prop :=
  IsMinOn (ppiLoss loss X Y Xtilde f) Set.univ θ

/-- Definitional expansion of `IsPpiMinimizer`. -/
lemma isPpiMinimizer_def (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (θ : Θ) :
    IsPpiMinimizer loss X Y Xtilde f θ = IsMinOn (ppiLoss loss X Y Xtilde f) Set.univ θ := by rfl

/-- Characterization of `IsPpiMinimizer`. -/
@[simp, grind =] lemma isPpiMinimizer_iff (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳)
    (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (θ : Θ) :
    IsPpiMinimizer loss X Y Xtilde f θ ↔
      ∀ θ' : Θ, ppiLoss loss X Y Xtilde f θ ≤ ppiLoss loss X Y Xtilde f θ' := by
  simp [IsPpiMinimizer, IsMinOn, IsMinFilter]

/-- `θ` globally minimizes the tuned PPI loss `tunedPpiLoss loss X Y Xtilde f lam`. -/
def IsTunedPpiMinimizer (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (lam : ℝ) (θ : Θ) : Prop :=
  IsMinOn (tunedPpiLoss loss X Y Xtilde f lam) Set.univ θ

/-- Definitional expansion of `IsTunedPpiMinimizer`. -/
lemma isTunedPpiMinimizer_def (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (lam : ℝ) (θ : Θ) :
    IsTunedPpiMinimizer loss X Y Xtilde f lam θ =
      IsMinOn (tunedPpiLoss loss X Y Xtilde f lam) Set.univ θ := by rfl

/-- Characterization of `IsTunedPpiMinimizer`. -/
@[simp, grind =] lemma isTunedPpiMinimizer_iff (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳)
    (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (lam : ℝ) (θ : Θ) :
    IsTunedPpiMinimizer loss X Y Xtilde f lam θ ↔
      ∀ θ' : Θ, tunedPpiLoss loss X Y Xtilde f lam θ ≤
        tunedPpiLoss loss X Y Xtilde f lam θ' := by
  simp [IsTunedPpiMinimizer, IsMinOn, IsMinFilter]

/-- `θ` globally minimizes the CPPI loss `cppiLoss loss X Y Xtilde fold f`. -/
def IsCppiMinimizer (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴) (θ : Θ) : Prop :=
  IsMinOn (cppiLoss loss X Y Xtilde fold f) Set.univ θ

/-- Definitional expansion of `IsCppiMinimizer`. -/
lemma isCppiMinimizer_def (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴) (θ : Θ) :
    IsCppiMinimizer loss X Y Xtilde fold f θ =
      IsMinOn (cppiLoss loss X Y Xtilde fold f) Set.univ θ := by rfl

/-- Characterization of `IsCppiMinimizer`. -/
@[simp, grind =] lemma isCppiMinimizer_iff (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳)
    (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴)
    (θ : Θ) :
    IsCppiMinimizer loss X Y Xtilde fold f θ ↔
      ∀ θ' : Θ, cppiLoss loss X Y Xtilde fold f θ ≤ cppiLoss loss X Y Xtilde fold f θ' := by
  simp [IsCppiMinimizer, IsMinOn, IsMinFilter]

/-- `θ` globally minimizes the tuned CPPI loss `tunedCppiLoss loss X Y Xtilde fold f lam`. -/
def IsTunedCppiMinimizer (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴) (lam : ℝ)
    (θ : Θ) : Prop :=
  IsMinOn (tunedCppiLoss loss X Y Xtilde fold f lam) Set.univ θ

/-- Definitional expansion of `IsTunedCppiMinimizer`. -/
lemma isTunedCppiMinimizer_def (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴) (lam : ℝ) (θ : Θ) :
    IsTunedCppiMinimizer loss X Y Xtilde fold f lam θ =
      IsMinOn (tunedCppiLoss loss X Y Xtilde fold f lam) Set.univ θ := by rfl

/-- Characterization of `IsTunedCppiMinimizer`. -/
@[simp, grind =] lemma isTunedCppiMinimizer_iff (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳)
    (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴)
    (lam : ℝ) (θ : Θ) :
    IsTunedCppiMinimizer loss X Y Xtilde fold f lam θ ↔
      ∀ θ' : Θ, tunedCppiLoss loss X Y Xtilde fold f lam θ ≤
        tunedCppiLoss loss X Y Xtilde fold f lam θ' := by
  simp [IsTunedCppiMinimizer, IsMinOn, IsMinFilter]

/-- At `lam = 0`, tuned PPI minimizers coincide with ERM minimizers. -/
theorem isTunedPpiMinimizer_zero_iff (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (θ : Θ) :
    IsTunedPpiMinimizer loss X Y Xtilde f 0 θ ↔ IsErmMinimizer loss X Y θ := by
  have heq : tunedPpiLoss loss X Y Xtilde f 0 = ermLoss loss X Y :=
    funext (tunedPpiLoss_zero loss X Y Xtilde f)
  simp only [isTunedPpiMinimizer_def, isErmMinimizer_def, heq]

/-- At `lam = 1`, tuned PPI minimizers coincide with PPI minimizers. -/
theorem isTunedPpiMinimizer_one_iff (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (θ : Θ) :
    IsTunedPpiMinimizer loss X Y Xtilde f 1 θ ↔ IsPpiMinimizer loss X Y Xtilde f θ := by
  have heq : tunedPpiLoss loss X Y Xtilde f 1 = ppiLoss loss X Y Xtilde f :=
    funext (tunedPpiLoss_one loss X Y Xtilde f)
  simp only [isTunedPpiMinimizer_def, isPpiMinimizer_def, heq]

/-- At `lam = 0`, tuned CPPI minimizers coincide with ERM minimizers. -/
theorem isTunedCppiMinimizer_zero_iff (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴) (θ : Θ) :
    IsTunedCppiMinimizer loss X Y Xtilde fold f 0 θ ↔ IsErmMinimizer loss X Y θ := by
  have heq : tunedCppiLoss loss X Y Xtilde fold f 0 = ermLoss loss X Y :=
    funext (tunedCppiLoss_zero loss X Y Xtilde fold f)
  simp only [isTunedCppiMinimizer_def, isErmMinimizer_def, heq]

/-- At `lam = 1`, tuned CPPI minimizers coincide with CPPI minimizers. -/
theorem isTunedCppiMinimizer_one_iff (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴) (θ : Θ) :
    IsTunedCppiMinimizer loss X Y Xtilde fold f 1 θ ↔
      IsCppiMinimizer loss X Y Xtilde fold f θ := by
  have heq : tunedCppiLoss loss X Y Xtilde fold f 1 = cppiLoss loss X Y Xtilde fold f :=
    funext (tunedCppiLoss_one loss X Y Xtilde fold f)
  simp only [isTunedCppiMinimizer_def, isCppiMinimizer_def, heq]

/-- When all `K > 0` fold predictors equal `g`, tuned CPPI minimizers reduce to tuned PPI
minimizers. -/
theorem isTunedCppiMinimizer_const_predictor_iff (loss : Θ → 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳)
    (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K) (g : 𝒳 → 𝒴) (hK : 0 < K)
    (lam : ℝ) (θ : Θ) :
    IsTunedCppiMinimizer loss X Y Xtilde fold (fun _ ↦ g) lam θ ↔
      IsTunedPpiMinimizer loss X Y Xtilde g lam θ := by
  have heq : tunedCppiLoss loss X Y Xtilde fold (fun _ ↦ g) lam =
      tunedPpiLoss loss X Y Xtilde g lam :=
    funext (tunedCppiLoss_const_predictor loss X Y Xtilde fold g hK lam)
  simp only [isTunedCppiMinimizer_def, isTunedPpiMinimizer_def, heq]

end Minimizers

section MeanSquaredError

variable {Ω Θ : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Θ]

/-- Mean squared error $\mathbb{E}[\|\hat\theta - \theta^\star\|_2^2]$ of an estimator `θ_hat`
around `θstar` under `P`. -/
def cppiMSE (θ_hat : Ω → Θ) (θstar : Θ) (P : Measure Ω) : ℝ :=
  ∫ ω, ‖θ_hat ω - θstar‖ ^ 2 ∂P

/-- Definitional expansion of `cppiMSE`. -/
lemma cppiMSE_def (θ_hat : Ω → Θ) (θstar : Θ) (P : Measure Ω) :
    cppiMSE θ_hat θstar P = ∫ ω, ‖θ_hat ω - θstar‖ ^ 2 ∂P := by rfl

/-- `cppiMSE` is always nonnegative. -/
lemma cppiMSE_nonneg (θ_hat : Ω → Θ) (θstar : Θ) (P : Measure Ω) :
    0 ≤ cppiMSE θ_hat θstar P :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- `lamStar` globally minimizes `cppiMSE (θ_hat lam) θstar P` over `lam : ℝ`. -/
def IsOptimalTuning (θ_hat : ℝ → Ω → Θ) (θstar : Θ) (P : Measure Ω) (lamStar : ℝ) : Prop :=
  IsMinOn (fun lam ↦ cppiMSE (θ_hat lam) θstar P) Set.univ lamStar

/-- Definitional expansion of `IsOptimalTuning`. -/
lemma isOptimalTuning_def (θ_hat : ℝ → Ω → Θ) (θstar : Θ) (P : Measure Ω) (lamStar : ℝ) :
    IsOptimalTuning θ_hat θstar P lamStar =
      IsMinOn (fun lam ↦ cppiMSE (θ_hat lam) θstar P) Set.univ lamStar := by rfl

/-- Characterization of `IsOptimalTuning`. -/
@[simp, grind =] lemma isOptimalTuning_iff (θ_hat : ℝ → Ω → Θ) (θstar : Θ) (P : Measure Ω)
    (lamStar : ℝ) :
    IsOptimalTuning θ_hat θstar P lamStar ↔
      ∀ lam : ℝ, cppiMSE (θ_hat lamStar) θstar P ≤ cppiMSE (θ_hat lam) θstar P := by
  simp [IsOptimalTuning, IsMinOn, IsMinFilter]

/-- `lamStar ∈ [0, 1]` minimizes `cppiMSE (θ_hat lam) θstar P` over `[0, 1]`. -/
def IsOptimalUnitTuning (θ_hat : ℝ → Ω → Θ) (θstar : Θ) (P : Measure Ω)
    (lamStar : ℝ) : Prop :=
  lamStar ∈ Set.Icc (0 : ℝ) 1 ∧
    IsMinOn (fun lam ↦ cppiMSE (θ_hat lam) θstar P) (Set.Icc (0 : ℝ) 1) lamStar

/-- Definitional expansion of `IsOptimalUnitTuning`. -/
lemma isOptimalUnitTuning_def (θ_hat : ℝ → Ω → Θ) (θstar : Θ) (P : Measure Ω) (lamStar : ℝ) :
    IsOptimalUnitTuning θ_hat θstar P lamStar =
      (lamStar ∈ Set.Icc (0 : ℝ) 1 ∧
        IsMinOn (fun lam ↦ cppiMSE (θ_hat lam) θstar P) (Set.Icc (0 : ℝ) 1) lamStar) := by rfl

/-- Characterization of `IsOptimalUnitTuning`. -/
@[simp, grind =] lemma isOptimalUnitTuning_iff (θ_hat : ℝ → Ω → Θ) (θstar : Θ) (P : Measure Ω)
    (lamStar : ℝ) :
    IsOptimalUnitTuning θ_hat θstar P lamStar ↔
      lamStar ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          cppiMSE (θ_hat lamStar) θstar P ≤ cppiMSE (θ_hat lam) θstar P := by
  simp [IsOptimalUnitTuning, IsMinOn, IsMinFilter]

/-- An unconstrained optimal tuning parameter lying in `[0, 1]` is also optimal over `[0, 1]`. -/
theorem IsOptimalTuning.isOptimalUnitTuning {θ_hat : ℝ → Ω → Θ} {θstar : Θ} {P : Measure Ω}
    {lamStar : ℝ} (hopt : IsOptimalTuning θ_hat θstar P lamStar)
    (hmem : lamStar ∈ Set.Icc (0 : ℝ) 1) :
    IsOptimalUnitTuning θ_hat θstar P lamStar :=
  ⟨hmem, fun lam _ ↦ (isOptimalTuning_iff θ_hat θstar P lamStar).mp hopt lam⟩

/-- Bias–variance decomposition of `cppiMSE` on finite-dimensional Euclidean space:
`E[‖θ_hat - θstar‖²] = ‖E[θ_hat] - θstar‖² + tr(Cov(θ_hat))`. -/
theorem cppiMSE_eq_norm_sub_sq_add_trace_covMatrix {I₀ : Type*} [Fintype I₀] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ_hat : Ω → EuclideanSpace ℝ I₀} (hθ : MemLp θ_hat 2 P)
    (θstar : EuclideanSpace ℝ I₀) :
    cppiMSE θ_hat θstar P =
      ‖∫ ω, θ_hat ω ∂P - θstar‖ ^ 2 + Matrix.trace (TauCeti.covMatrix (P.map θ_hat)) := by
  have hAEM : AEMeasurable θ_hat P := hθ.aestronglyMeasurable.aemeasurable
  have hMapLp : MemLp id 2 (P.map θ_hat) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hAEM).mpr hθ
  have hmean : ∫ x, x ∂(P.map θ_hat) = ∫ ω, θ_hat ω ∂P :=
    integral_map hAEM aestronglyMeasurable_id
  have hmap_int : ∫ ω, ‖θ_hat ω - θstar‖ ^ 2 ∂P = ∫ x, ‖x - θstar‖ ^ 2 ∂(P.map θ_hat) :=
    (integral_map hAEM
      (((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable)).symm
  rw [cppiMSE_def, hmap_int]
  simpa only [Function.comp_def, id_eq, hmean] using
    TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (P.map θ_hat) hMapLp θstar

end MeanSquaredError

/-! ### 2. Average Predictor and CPPI Asymptotic Covariance Matrices -/

section AvgPredictorAndMatrices

section AvgPredictor

variable {Ω 𝒳 𝒴 : Type*} {K : ℕ} [MeasurableSpace Ω] [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]

/-- Average predictor $\bar f(x) = \mathbb{E}[f^{(1)}(x)]$ computed from fold `0` (`K > 0`). -/
def avgPredictor (hK : 0 < K) (model : Fin K → Ω → 𝒳 → 𝒴) (P : Measure Ω) (x : 𝒳) : 𝒴 :=
  ∫ ω, model ⟨0, hK⟩ ω x ∂P

/-- Definitional expansion of `avgPredictor`. -/
lemma avgPredictor_def (hK : 0 < K) (model : Fin K → Ω → 𝒳 → 𝒴) (P : Measure Ω) :
    avgPredictor hK model P = fun x ↦ ∫ ω, model ⟨0, hK⟩ ω x ∂P := by rfl

/-- Pointwise evaluation formula for `avgPredictor`. -/
@[simp, grind =] lemma avgPredictor_apply (hK : 0 < K) (model : Fin K → Ω → 𝒳 → 𝒴)
    (P : Measure Ω) (x : 𝒳) :
    avgPredictor hK model P x = ∫ ω, model ⟨0, hK⟩ ω x ∂P := by rfl

/-- When the fold predictors `k ↦ model k` are identically distributed under `P`, every
fold `k` has expectation equal to `avgPredictor hK model P x`. -/
theorem integral_model_eq_avgPredictor [MeasurableSpace 𝒴] [BorelSpace 𝒴] (hK : 0 < K)
    {model : Fin K → Ω → 𝒳 → 𝒴} {P : Measure Ω}
    (hident : ∀ k : Fin K,
      IdentDistrib (fun ω x ↦ model k ω x) (fun ω x ↦ model ⟨0, hK⟩ ω x) P P)
    (k : Fin K) (x : 𝒳) :
    ∫ ω, model k ω x ∂P = avgPredictor hK model P x :=
  ((hident k).comp (measurable_pi_apply x)).integral_eq

/-- Pointwise `IdentDistrib` version of `integral_model_eq_avgPredictor`: if `ω ↦ model k ω x`
is identically distributed with `ω ↦ model ⟨0, hK⟩ ω x` for each `x`, their expectations equal
`avgPredictor hK model P x`. -/
theorem integral_model_eq_avgPredictor_pointwise [MeasurableSpace 𝒴] [BorelSpace 𝒴] (hK : 0 < K)
    {model : Fin K → Ω → 𝒳 → 𝒴} {P : Measure Ω}
    (hident : ∀ (k : Fin K) (x : 𝒳),
      IdentDistrib (fun ω ↦ model k ω x) (fun ω ↦ model ⟨0, hK⟩ ω x) P P)
    (k : Fin K) (x : 𝒳) :
    ∫ ω, model k ω x ∂P = avgPredictor hK model P x :=
  (hident k x).integral_eq

end AvgPredictor

section CovarianceMatrices

variable {𝒳 𝒴 I₀ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Unlabeled gradient variance contribution $V_{\bar f, \theta^\star}^\lambda =
\lambda^2 \mathrm{Var}(\nabla \ell_{\theta^\star}^{\bar f})$ under `P_X`. -/
def V_fbar (P_X : Measure 𝒳) (g_fbar : 𝒳 → EuclideanSpace ℝ I₀) (lam : ℝ) : Matrix I₀ I₀ ℝ :=
  lam ^ 2 • crossCovMatrix P_X g_fbar g_fbar

/-- Definitional expansion of `V_fbar`. -/
lemma V_fbar_def (P_X : Measure 𝒳) (g_fbar : 𝒳 → EuclideanSpace ℝ I₀) (lam : ℝ) :
    V_fbar P_X g_fbar lam = lam ^ 2 • crossCovMatrix P_X g_fbar g_fbar := by rfl

/-- Entrywise formula for `V_fbar`. -/
@[simp, grind =] lemma V_fbar_apply (P_X : Measure 𝒳) (g_fbar : 𝒳 → EuclideanSpace ℝ I₀)
    (lam : ℝ) (i j : I₀) :
    V_fbar P_X g_fbar lam i j = lam ^ 2 * cov[fun x ↦ g_fbar x i, fun x ↦ g_fbar x j; P_X] := by
  simp [V_fbar]

/-- Labeled residual gradient variance contribution $V_{\Delta, \theta^\star}^\lambda =
\mathrm{Var}(\nabla \ell_{\theta^\star} - \lambda \nabla \ell_{\theta^\star}^{\bar f})$
under `P_XY`. -/
def V_Delta (P_XY : Measure (𝒳 × 𝒴)) (g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀)
    (g_fbar : 𝒳 → EuclideanSpace ℝ I₀) (lam : ℝ) : Matrix I₀ I₀ ℝ :=
  crossCovMatrix P_XY (fun z ↦ g_true z - lam • g_fbar z.1)
    (fun z ↦ g_true z - lam • g_fbar z.1)

/-- Definitional expansion of `V_Delta`. -/
lemma V_Delta_def (P_XY : Measure (𝒳 × 𝒴)) (g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀)
    (g_fbar : 𝒳 → EuclideanSpace ℝ I₀) (lam : ℝ) :
    V_Delta P_XY g_true g_fbar lam =
      crossCovMatrix P_XY (fun z ↦ g_true z - lam • g_fbar z.1)
        (fun z ↦ g_true z - lam • g_fbar z.1) := by rfl

/-- Entrywise formula for `V_Delta`. -/
@[simp, grind =] lemma V_Delta_apply (P_XY : Measure (𝒳 × 𝒴))
    (g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀) (g_fbar : 𝒳 → EuclideanSpace ℝ I₀) (lam : ℝ)
    (i j : I₀) :
    V_Delta P_XY g_true g_fbar lam i j =
      cov[fun z ↦ g_true z i - lam * g_fbar z.1 i,
        fun z ↦ g_true z j - lam * g_fbar z.1 j; P_XY] := by simp [V_Delta]

/-- `V_fbar` is symmetric positive semidefinite for any square-integrable `g_fbar`. -/
theorem posSemidef_V_fbar [Fintype I₀] {P_X : Measure 𝒳} [IsFiniteMeasure P_X]
    {g_fbar : 𝒳 → EuclideanSpace ℝ I₀} (hg : MemLp g_fbar 2 P_X) (lam : ℝ) :
    (V_fbar P_X g_fbar lam).PosSemidef := by
  classical
  rw [V_fbar_def, crossCovMatrix_self_eq_covMatrix_map hg.aestronglyMeasurable.aemeasurable]
  exact (posSemidef_covMatrix_map hg).smul (sq_nonneg lam)

/-- `V_Delta` is symmetric positive semidefinite for square-integrable `g_true` and `g_fbar`. -/
theorem posSemidef_V_Delta [Fintype I₀] {P_XY : Measure (𝒳 × 𝒴)} [IsFiniteMeasure P_XY]
    {g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀} {g_fbar : 𝒳 → EuclideanSpace ℝ I₀}
    (hg_true : MemLp g_true 2 P_XY) (hg_fbar : MemLp (fun z : 𝒳 × 𝒴 ↦ g_fbar z.1) 2 P_XY)
    (lam : ℝ) :
    (V_Delta P_XY g_true g_fbar lam).PosSemidef := by
  classical
  have hsub : MemLp (fun z : 𝒳 × 𝒴 ↦ g_true z - lam • g_fbar z.1) 2 P_XY :=
    hg_true.sub (hg_fbar.const_smul lam)
  rw [V_Delta_def, crossCovMatrix_self_eq_covMatrix_map hsub.aestronglyMeasurable.aemeasurable]
  exact posSemidef_covMatrix_map hsub

private lemma crossCovMatrix_fbar_eq_fst [Finite I₀] {P_XY : Measure (𝒳 × 𝒴)}
    {g_fbar : 𝒳 → EuclideanSpace ℝ I₀} (hg_fbar : AEMeasurable g_fbar (P_XY.map Prod.fst)) :
    crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar =
      crossCovMatrix P_XY (fun z : 𝒳 × 𝒴 ↦ g_fbar z.1) (fun z : 𝒳 × 𝒴 ↦ g_fbar z.1) := by
  have := Fintype.ofFinite I₀
  ext i j
  have hi : AEStronglyMeasurable (fun x : 𝒳 ↦ g_fbar x i) (P_XY.map Prod.fst) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.aemeasurable.comp_aemeasurable
      hg_fbar).aestronglyMeasurable
  have hj : AEStronglyMeasurable (fun x : 𝒳 ↦ g_fbar x j) (P_XY.map Prod.fst) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.aemeasurable.comp_aemeasurable
      hg_fbar).aestronglyMeasurable
  rw [crossCovMatrix_apply, crossCovMatrix_apply]
  simpa only [Function.comp_def] using covariance_map hi hj measurable_fst.aemeasurable

/-- Quadratic expansion of `V_Delta` in `lam`:
$V_\Delta^\lambda = \mathrm{Var}(g_{\mathrm{true}}) -
\lambda(\mathrm{Cov}(g_{\mathrm{true}}, g_{\bar f}) +
\mathrm{Cov}(g_{\bar f}, g_{\mathrm{true}})) + \lambda^2 \mathrm{Var}(g_{\bar f})$. -/
theorem V_Delta_eq_quadratic [Fintype I₀] {P_XY : Measure (𝒳 × 𝒴)} [IsFiniteMeasure P_XY]
    {g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀} {g_fbar : 𝒳 → EuclideanSpace ℝ I₀}
    (hg_true : MemLp g_true 2 P_XY) (hg_fbar : MemLp g_fbar 2 (P_XY.map Prod.fst))
    (lam : ℝ) :
    V_Delta P_XY g_true g_fbar lam =
      crossCovMatrix P_XY g_true g_true -
        lam • (crossCovMatrix P_XY g_true (fun z ↦ g_fbar z.1) +
          crossCovMatrix P_XY (fun z ↦ g_fbar z.1) g_true) +
        lam ^ 2 • crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar := by
  have hg_fbar' : MemLp (fun z : 𝒳 × 𝒴 ↦ g_fbar z.1) 2 P_XY :=
    hg_fbar.comp_measurePreserving ⟨measurable_fst, rfl⟩
  rw [crossCovMatrix_fbar_eq_fst hg_fbar.aestronglyMeasurable.aemeasurable]
  ext i j
  have h1i : MemLp (fun z : 𝒳 × 𝒴 ↦ g_true z i) 2 P_XY :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hg_true
  have h1j : MemLp (fun z : 𝒳 × 𝒴 ↦ g_true z j) 2 P_XY :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hg_true
  have h2i : MemLp (fun z : 𝒳 × 𝒴 ↦ g_fbar z.1 i) 2 P_XY :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hg_fbar'
  have h2j : MemLp (fun z : 𝒳 × 𝒴 ↦ g_fbar z.1 j) 2 P_XY :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hg_fbar'
  have hsi : MemLp (fun z : 𝒳 × 𝒴 ↦ lam * g_fbar z.1 i) 2 P_XY := h2i.const_mul lam
  have hsj : MemLp (fun z : 𝒳 × 𝒴 ↦ lam * g_fbar z.1 j) 2 P_XY := h2j.const_mul lam
  simp only [V_Delta_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    crossCovMatrix_apply, smul_eq_mul]
  rw [covariance_fun_sub_fun_sub h1i hsi h1j hsj, covariance_const_mul_left,
    covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_right]
  ring

variable [Fintype I₀] [DecidableEq I₀]

/-- Asymptotic sandwich covariance matrix of tuned CPPI:
$\Sigma_\lambda = H_{\theta^\star}^{-1} (r V_{\bar f, \theta^\star}^\lambda +
V_{\Delta, \theta^\star}^\lambda) H_{\theta^\star}^{-1}$. -/
def sigmaCppi (P_XY : Measure (𝒳 × 𝒴)) (H_star : Matrix I₀ I₀ ℝ)
    (g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀) (g_fbar : 𝒳 → EuclideanSpace ℝ I₀)
    (r lam : ℝ) : Matrix I₀ I₀ ℝ :=
  H_star⁻¹ * (r • V_fbar (P_XY.map Prod.fst) g_fbar lam + V_Delta P_XY g_true g_fbar lam) *
    H_star⁻¹

/-- Definitional expansion of `sigmaCppi`. -/
lemma sigmaCppi_def (P_XY : Measure (𝒳 × 𝒴)) (H_star : Matrix I₀ I₀ ℝ)
    (g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀) (g_fbar : 𝒳 → EuclideanSpace ℝ I₀) (r lam : ℝ) :
    sigmaCppi P_XY H_star g_true g_fbar r lam =
      H_star⁻¹ * (r • V_fbar (P_XY.map Prod.fst) g_fbar lam + V_Delta P_XY g_true g_fbar lam) *
        H_star⁻¹ := by rfl

/-- `sigmaCppi` is symmetric (`IsHermitian`) whenever `H_star` is symmetric. -/
theorem isHermitian_sigmaCppi {P_XY : Measure (𝒳 × 𝒴)} {H_star : Matrix I₀ I₀ ℝ}
    (hH : H_star.IsHermitian) (g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀)
    (g_fbar : 𝒳 → EuclideanSpace ℝ I₀) (r lam : ℝ) :
    (sigmaCppi P_XY H_star g_true g_fbar r lam).IsHermitian := by
  have hVf : (V_fbar (P_XY.map Prod.fst) g_fbar lam).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]; intro i j
    simp only [V_fbar_apply, covariance_comm]
  have hVd : (V_Delta P_XY g_true g_fbar lam).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]; intro i j
    simp only [V_Delta_apply, covariance_comm]
  have hmid : (r • V_fbar (P_XY.map Prod.fst) g_fbar lam +
      V_Delta P_XY g_true g_fbar lam).IsHermitian :=
    (hVf.smul (IsSelfAdjoint.all r)).add hVd
  have hsym := Matrix.isHermitian_mul_mul_conjTranspose H_star⁻¹ hmid
  simpa only [sigmaCppi_def, hH.inv.eq] using hsym

/-- `sigmaCppi` is positive semidefinite when `0 ≤ r`, `H_star` is symmetric, and `g_true`,
`g_fbar` have finite second moments. -/
theorem posSemidef_sigmaCppi {P_XY : Measure (𝒳 × 𝒴)} [IsFiniteMeasure P_XY]
    {H_star : Matrix I₀ I₀ ℝ} (hH : H_star.IsHermitian)
    {g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀} {g_fbar : 𝒳 → EuclideanSpace ℝ I₀}
    (hg_true : MemLp g_true 2 P_XY) (hg_fbar : MemLp g_fbar 2 (P_XY.map Prod.fst))
    {r : ℝ} (hr : 0 ≤ r) (lam : ℝ) :
    (sigmaCppi P_XY H_star g_true g_fbar r lam).PosSemidef := by
  have hg_fbar' : MemLp (fun z : 𝒳 × 𝒴 ↦ g_fbar z.1) 2 P_XY :=
    hg_fbar.comp_measurePreserving ⟨measurable_fst, rfl⟩
  have hmid : (r • V_fbar (P_XY.map Prod.fst) g_fbar lam +
      V_Delta P_XY g_true g_fbar lam).PosSemidef :=
    ((posSemidef_V_fbar hg_fbar lam).smul hr).add (posSemidef_V_Delta hg_true hg_fbar' lam)
  simpa only [sigmaCppi_def, hH.inv.eq] using hmid.mul_mul_conjTranspose_same H_star⁻¹

/-- Quadratic expansion of `sigmaCppi` in `lam`. -/
theorem sigmaCppi_eq_quadratic {P_XY : Measure (𝒳 × 𝒴)} [IsFiniteMeasure P_XY]
    (H_star : Matrix I₀ I₀ ℝ) {g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀}
    {g_fbar : 𝒳 → EuclideanSpace ℝ I₀} (hg_true : MemLp g_true 2 P_XY)
    (hg_fbar : MemLp g_fbar 2 (P_XY.map Prod.fst)) (r lam : ℝ) :
    sigmaCppi P_XY H_star g_true g_fbar r lam =
      H_star⁻¹ * crossCovMatrix P_XY g_true g_true * H_star⁻¹ -
        lam • (H_star⁻¹ * (crossCovMatrix P_XY g_true (fun z ↦ g_fbar z.1) +
          crossCovMatrix P_XY (fun z ↦ g_fbar z.1) g_true) * H_star⁻¹) +
        ((1 + r) * lam ^ 2) •
          (H_star⁻¹ * crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar * H_star⁻¹) := by
  have hVf : V_fbar (P_XY.map Prod.fst) g_fbar lam =
      lam ^ 2 • crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar := rfl
  rw [sigmaCppi_def, hVf, V_Delta_eq_quadratic hg_true hg_fbar lam]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Quadratic polynomial formula for `Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r lam)`. -/
theorem trace_sigmaCppi_eq_quadratic {P_XY : Measure (𝒳 × 𝒴)} [IsFiniteMeasure P_XY]
    (H_star : Matrix I₀ I₀ ℝ) {g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀}
    {g_fbar : 𝒳 → EuclideanSpace ℝ I₀} (hg_true : MemLp g_true 2 P_XY)
    (hg_fbar : MemLp g_fbar 2 (P_XY.map Prod.fst)) (r lam : ℝ) :
    Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r lam) =
      ((1 + r) * Matrix.trace
          (H_star⁻¹ * crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar * H_star⁻¹)) * lam ^ 2 -
        Matrix.trace (H_star⁻¹ * (crossCovMatrix P_XY g_true (fun z ↦ g_fbar z.1) +
          crossCovMatrix P_XY (fun z ↦ g_fbar z.1) g_true) * H_star⁻¹) * lam +
        Matrix.trace (H_star⁻¹ * crossCovMatrix P_XY g_true g_true * H_star⁻¹) := by
  rw [sigmaCppi_eq_quadratic H_star hg_true hg_fbar r lam,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul]
  ring

end CovarianceMatrices

end AvgPredictorAndMatrices

/-! ### 3. Closed-Form Optimal Tuning Parameter, `[0, 1]` Clipping, and Mean Specialization -/

section OptimalTuning

private lemma quadratic_sub_vertex {a : ℝ} (ha : 0 < a) (b c lam : ℝ) :
    (a * lam ^ 2 - b * lam + c) - (a * (b / (2 * a)) ^ 2 - b * (b / (2 * a)) + c) =
      a * (lam - b / (2 * a)) ^ 2 := by
  have ha0 : a ≠ 0 := ha.ne'
  field_simp [ha0]; ring

private lemma eq_zero_of_forall_neg_mul_add_nonneg {b c : ℝ} (h : ∀ x : ℝ, 0 ≤ -b * x + c) :
    b = 0 := by
  by_contra hb
  have hx := h ((c + 1) / b)
  have hcalc : -b * ((c + 1) / b) + c = -1 := by field_simp [hb]; ring
  linarith

/-- Closed-form asymptotic optimal tuning parameter
$\lambda^\star = \frac{\mathrm{tr}(H_{\theta^\star}^{-1}(\mathrm{Cov}(g, g_{\bar f}) +
\mathrm{Cov}(g_{\bar f}, g)) H_{\theta^\star}^{-1})}{2(1 + r)
\mathrm{tr}(H_{\theta^\star}^{-1} \mathrm{Var}(g_{\bar f}) H_{\theta^\star}^{-1})}$. -/
def lambdaOpt {𝒳 𝒴 I₀ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype I₀] [DecidableEq I₀] (P_XY : Measure (𝒳 × 𝒴)) (H_star : Matrix I₀ I₀ ℝ)
    (g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀) (g_fbar : 𝒳 → EuclideanSpace ℝ I₀) (r : ℝ) : ℝ :=
  Matrix.trace (H_star⁻¹ * (crossCovMatrix P_XY g_true (fun z ↦ g_fbar z.1) +
      crossCovMatrix P_XY (fun z ↦ g_fbar z.1) g_true) * H_star⁻¹) /
    (2 * (1 + r) * Matrix.trace
      (H_star⁻¹ * crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar * H_star⁻¹))

/-- Definitional expansion of `lambdaOpt`. -/
lemma lambdaOpt_def {𝒳 𝒴 I₀ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype I₀] [DecidableEq I₀] (P_XY : Measure (𝒳 × 𝒴)) (H_star : Matrix I₀ I₀ ℝ)
    (g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀) (g_fbar : 𝒳 → EuclideanSpace ℝ I₀) (r : ℝ) :
    lambdaOpt P_XY H_star g_true g_fbar r =
      Matrix.trace (H_star⁻¹ * (crossCovMatrix P_XY g_true (fun z ↦ g_fbar z.1) +
          crossCovMatrix P_XY (fun z ↦ g_fbar z.1) g_true) * H_star⁻¹) /
        (2 * (1 + r) * Matrix.trace
          (H_star⁻¹ * crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar * H_star⁻¹)) := by rfl

/-- `lambdaOpt` globally minimizes `lam ↦ Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r lam)`
for any symmetric `H_star`, `0 ≤ r`, and square-integrable `g_true`, `g_fbar`. -/
theorem isMinOn_trace_sigmaCppi_lambdaOpt {𝒳 𝒴 I₀ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Fintype I₀] [DecidableEq I₀] {P_XY : Measure (𝒳 × 𝒴)}
    [IsFiniteMeasure P_XY] {H_star : Matrix I₀ I₀ ℝ} (hH : H_star.IsHermitian)
    {g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀} {g_fbar : 𝒳 → EuclideanSpace ℝ I₀}
    (hg_true : MemLp g_true 2 P_XY) (hg_fbar : MemLp g_fbar 2 (P_XY.map Prod.fst))
    {r : ℝ} (hr : 0 ≤ r) :
    IsMinOn (fun lam ↦ Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r lam)) Set.univ
      (lambdaOpt P_XY H_star g_true g_fbar r) := by
  let A := Matrix.trace (H_star⁻¹ * crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar * H_star⁻¹)
  let B := Matrix.trace (H_star⁻¹ * (crossCovMatrix P_XY g_true (fun z ↦ g_fbar z.1) +
      crossCovMatrix P_XY (fun z ↦ g_fbar z.1) g_true) * H_star⁻¹)
  let C := Matrix.trace (H_star⁻¹ * crossCovMatrix P_XY g_true g_true * H_star⁻¹)
  have hA_psd : (H_star⁻¹ * crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar *
      H_star⁻¹).PosSemidef := by
    have h1 := posSemidef_V_fbar hg_fbar 1
    simp only [V_fbar_def, one_pow, one_smul] at h1
    simpa only [hH.inv.eq] using h1.mul_mul_conjTranspose_same H_star⁻¹
  have hA_nn : 0 ≤ A := hA_psd.trace_nonneg
  have hq : ∀ lam, Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r lam) =
      ((1 + r) * A) * lam ^ 2 - B * lam + C :=
    trace_sigmaCppi_eq_quadratic H_star hg_true hg_fbar r
  have hlam : lambdaOpt P_XY H_star g_true g_fbar r = B / (2 * ((1 + r) * A)) := by
    rw [lambdaOpt_def]; ring
  intro lam _
  change Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r
      (lambdaOpt P_XY H_star g_true g_fbar r)) ≤
    Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r lam)
  rw [hlam, hq, hq]
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have htr_nn : ∀ x : ℝ, 0 ≤ -B * x + C := fun x ↦ by
      have hpsd := (posSemidef_sigmaCppi hH hg_true hg_fbar hr x).trace_nonneg
      rw [hq x, ← hA0] at hpsd; linarith
    have hB0 : B = 0 := eq_zero_of_forall_neg_mul_add_nonneg htr_nn
    simp [← hA0, hB0]
  · have ha_pos : 0 < (1 + r) * A := mul_pos (by linarith) hA_pos
    have hsub := quadratic_sub_vertex ha_pos B C lam
    nlinarith [sq_nonneg (lam - B / (2 * ((1 + r) * A)))]

/-- When `0 < tr(H_star⁻¹ Var(g_fbar) H_star⁻¹)` and `0 ≤ r`, `lambdaOpt` is the unique global
minimizer of `lam ↦ Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r lam)`. -/
theorem isMinOn_trace_sigmaCppi_iff_eq_lambdaOpt {𝒳 𝒴 I₀ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Fintype I₀] [DecidableEq I₀] {P_XY : Measure (𝒳 × 𝒴)}
    [IsFiniteMeasure P_XY] (H_star : Matrix I₀ I₀ ℝ)
    {g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀} {g_fbar : 𝒳 → EuclideanSpace ℝ I₀}
    (hg_true : MemLp g_true 2 P_XY) (hg_fbar : MemLp g_fbar 2 (P_XY.map Prod.fst))
    {r : ℝ} (hr : 0 ≤ r)
    (htr : 0 < Matrix.trace
      (H_star⁻¹ * crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar * H_star⁻¹))
    (lam : ℝ) :
    IsMinOn (fun t ↦ Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r t)) Set.univ lam ↔
      lam = lambdaOpt P_XY H_star g_true g_fbar r := by
  let A := Matrix.trace (H_star⁻¹ * crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar * H_star⁻¹)
  let B := Matrix.trace (H_star⁻¹ * (crossCovMatrix P_XY g_true (fun z ↦ g_fbar z.1) +
      crossCovMatrix P_XY (fun z ↦ g_fbar z.1) g_true) * H_star⁻¹)
  let C := Matrix.trace (H_star⁻¹ * crossCovMatrix P_XY g_true g_true * H_star⁻¹)
  have ha_pos : 0 < (1 + r) * A := mul_pos (by linarith) htr
  have hlam : lambdaOpt P_XY H_star g_true g_fbar r = B / (2 * ((1 + r) * A)) := by
    rw [lambdaOpt_def]; ring
  have hq : ∀ t, Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r t) =
      ((1 + r) * A) * t ^ 2 - B * t + C :=
    trace_sigmaCppi_eq_quadratic H_star hg_true hg_fbar r
  constructor
  · intro hmin
    have hle := hmin (mem_univ (B / (2 * ((1 + r) * A))))
    change Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r lam) ≤
      Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r (B / (2 * ((1 + r) * A)))) at hle
    rw [hq, hq] at hle
    have hsub := quadratic_sub_vertex ha_pos B C lam
    have hsq_le : ((1 + r) * A) * (lam - B / (2 * ((1 + r) * A))) ^ 2 ≤ 0 := by linarith
    have hsq0 : (lam - B / (2 * ((1 + r) * A))) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsq_le ha_pos) (sq_nonneg _)
    rw [hlam]; linarith [sq_eq_zero_iff.mp hsq0]
  · rintro rfl t _
    change Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r
        (lambdaOpt P_XY H_star g_true g_fbar r)) ≤
      Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r t)
    rw [hlam, hq, hq]
    have hsub := quadratic_sub_vertex ha_pos B C t
    nlinarith [sq_nonneg (t - B / (2 * ((1 + r) * A)))]

/-- Projection (clipping) of a real scalar onto the unit tuning interval `[0, 1]`. -/
def clipUnit (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Definitional expansion of `clipUnit`. -/
lemma clipUnit_def (x : ℝ) : clipUnit x = max 0 (min 1 x) := by rfl

/-- `clipUnit x` always lies in `Set.Icc (0 : ℝ) 1`. -/
lemma clipUnit_mem_Icc (x : ℝ) : clipUnit x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

/-- `clipUnit` fixes every element of `Set.Icc (0 : ℝ) 1`. -/
@[simp] lemma clipUnit_eq_self {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clipUnit x = x := by
  rw [clipUnit_def, min_eq_right hx.2, max_eq_right hx.1]

/-- `clipUnit` is `1`-Lipschitz (`|clipUnit x - clipUnit y| ≤ |x - y|`). -/
lemma abs_clipUnit_sub_le (x y : ℝ) : |clipUnit x - clipUnit y| ≤ |x - y| := by
  simp only [clipUnit_def, max_def, min_def]
  split_ifs <;> revert ‹_› <;> intro _ <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private lemma clipUnit_sq_sub_le {x₀ t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (clipUnit x₀ - x₀) ^ 2 ≤ (t - x₀) ^ 2 := by
  rcases lt_trichotomy x₀ 0 with hx0 | rfl | hx_pos
  · have hc : clipUnit x₀ = 0 := by
      rw [clipUnit_def, min_eq_right (by linarith), max_eq_left hx0.le]
    rw [hc]; nlinarith [ht.1]
  · simp [sq_nonneg]
  · rcases le_or_gt x₀ 1 with hx1 | hx1
    · rw [clipUnit_eq_self ⟨hx_pos.le, hx1⟩, sub_self, zero_pow (by decide)]; exact sq_nonneg _
    · have hc : clipUnit x₀ = 1 := by
        rw [clipUnit_def, min_eq_left hx1.le, max_eq_right zero_le_one]
      rw [hc]; nlinarith [ht.2]

private lemma clipUnit_sq_sub_lt {x₀ t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hne : t ≠ clipUnit x₀) : (clipUnit x₀ - x₀) ^ 2 < (t - x₀) ^ 2 := by
  rcases lt_trichotomy x₀ 0 with hx0 | rfl | hx_pos
  · have hc : clipUnit x₀ = 0 := by
      rw [clipUnit_def, min_eq_right (by linarith), max_eq_left hx0.le]
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm (hc ▸ hne))
    rw [hc]; nlinarith
  · have hc : clipUnit 0 = 0 := by simp
    have ht0 : t ≠ 0 := hc ▸ hne
    rw [hc, sub_zero, sub_zero, zero_pow (by decide)]; exact sq_pos_of_ne_zero ht0
  · rcases le_or_gt x₀ 1 with hx1 | hx1
    · have hc : clipUnit x₀ = x₀ := clipUnit_eq_self ⟨hx_pos.le, hx1⟩
      rw [hc, sub_self, zero_pow (by decide)]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (hc ▸ hne))
    · have hc : clipUnit x₀ = 1 := by
        rw [clipUnit_def, min_eq_left hx1.le, max_eq_right zero_le_one]
      have ht_lt : t < 1 := lt_of_le_of_ne ht.2 (hc ▸ hne)
      rw [hc]; nlinarith

/-- Clipping `lambdaOpt` to `[0, 1]` minimizes `Matrix.trace (sigmaCppi ... lam)` over
`Set.Icc (0 : ℝ) 1`. -/
theorem isMinOn_Icc_trace_sigmaCppi_clipUnit {𝒳 𝒴 I₀ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Fintype I₀] [DecidableEq I₀] {P_XY : Measure (𝒳 × 𝒴)}
    [IsFiniteMeasure P_XY] {H_star : Matrix I₀ I₀ ℝ} (hH : H_star.IsHermitian)
    {g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀} {g_fbar : 𝒳 → EuclideanSpace ℝ I₀}
    (hg_true : MemLp g_true 2 P_XY) (hg_fbar : MemLp g_fbar 2 (P_XY.map Prod.fst))
    {r : ℝ} (hr : 0 ≤ r) :
    IsMinOn (fun lam ↦ Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r lam))
      (Set.Icc (0 : ℝ) 1) (clipUnit (lambdaOpt P_XY H_star g_true g_fbar r)) := by
  let A := Matrix.trace (H_star⁻¹ * crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar * H_star⁻¹)
  let B := Matrix.trace (H_star⁻¹ * (crossCovMatrix P_XY g_true (fun z ↦ g_fbar z.1) +
      crossCovMatrix P_XY (fun z ↦ g_fbar z.1) g_true) * H_star⁻¹)
  let C := Matrix.trace (H_star⁻¹ * crossCovMatrix P_XY g_true g_true * H_star⁻¹)
  have hA_psd : (H_star⁻¹ * crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar *
      H_star⁻¹).PosSemidef := by
    have h1 := posSemidef_V_fbar hg_fbar 1
    simp only [V_fbar_def, one_pow, one_smul] at h1
    simpa only [hH.inv.eq] using h1.mul_mul_conjTranspose_same H_star⁻¹
  have hA_nn : 0 ≤ A := hA_psd.trace_nonneg
  have hq : ∀ t, Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r t) =
      ((1 + r) * A) * t ^ 2 - B * t + C :=
    trace_sigmaCppi_eq_quadratic H_star hg_true hg_fbar r
  have hlam : lambdaOpt P_XY H_star g_true g_fbar r = B / (2 * ((1 + r) * A)) := by
    rw [lambdaOpt_def]; ring
  intro t ht
  change Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r
      (clipUnit (lambdaOpt P_XY H_star g_true g_fbar r))) ≤
    Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r t)
  rw [hlam, hq, hq]
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have htr_nn : ∀ x : ℝ, 0 ≤ -B * x + C := fun x ↦ by
      have hpsd := (posSemidef_sigmaCppi hH hg_true hg_fbar hr x).trace_nonneg
      rw [hq x, ← hA0] at hpsd; linarith
    have hB0 : B = 0 := eq_zero_of_forall_neg_mul_add_nonneg htr_nn
    simp [← hA0, hB0]
  · have ha_pos : 0 < (1 + r) * A := mul_pos (by linarith) hA_pos
    have h1 := quadratic_sub_vertex ha_pos B C (clipUnit (B / (2 * ((1 + r) * A))))
    have h2 := quadratic_sub_vertex ha_pos B C t
    have hsq := clipUnit_sq_sub_le (x₀ := B / (2 * ((1 + r) * A))) ht
    nlinarith [mul_le_mul_of_nonneg_left hsq ha_pos.le]

/-- When `0 < tr(H_star⁻¹ Var(g_fbar) H_star⁻¹)` and `0 ≤ r`, `clipUnit (lambdaOpt ...)` is the
unique minimizer of `Matrix.trace (sigmaCppi ... lam)` in `Set.Icc (0 : ℝ) 1`. -/
theorem isMinOn_Icc_trace_sigmaCppi_iff_eq_clipUnit {𝒳 𝒴 I₀ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Fintype I₀] [DecidableEq I₀] {P_XY : Measure (𝒳 × 𝒴)}
    [IsFiniteMeasure P_XY] {H_star : Matrix I₀ I₀ ℝ} (hH : H_star.IsHermitian)
    {g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀} {g_fbar : 𝒳 → EuclideanSpace ℝ I₀}
    (hg_true : MemLp g_true 2 P_XY) (hg_fbar : MemLp g_fbar 2 (P_XY.map Prod.fst))
    {r : ℝ} (hr : 0 ≤ r)
    (htr : 0 < Matrix.trace
      (H_star⁻¹ * crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar * H_star⁻¹))
    {lam : ℝ} (hmem : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsMinOn (fun t ↦ Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r t))
      (Set.Icc (0 : ℝ) 1) lam ↔
      lam = clipUnit (lambdaOpt P_XY H_star g_true g_fbar r) := by
  let A := Matrix.trace (H_star⁻¹ * crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar * H_star⁻¹)
  let B := Matrix.trace (H_star⁻¹ * (crossCovMatrix P_XY g_true (fun z ↦ g_fbar z.1) +
      crossCovMatrix P_XY (fun z ↦ g_fbar z.1) g_true) * H_star⁻¹)
  let C := Matrix.trace (H_star⁻¹ * crossCovMatrix P_XY g_true g_true * H_star⁻¹)
  have ha_pos : 0 < (1 + r) * A := mul_pos (by linarith) htr
  have hlam : lambdaOpt P_XY H_star g_true g_fbar r = B / (2 * ((1 + r) * A)) := by
    rw [lambdaOpt_def]; ring
  have hq : ∀ t, Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r t) =
      ((1 + r) * A) * t ^ 2 - B * t + C :=
    trace_sigmaCppi_eq_quadratic H_star hg_true hg_fbar r
  constructor
  · intro hmin
    by_contra hne
    have hle := hmin (clipUnit_mem_Icc (lambdaOpt P_XY H_star g_true g_fbar r))
    change Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r lam) ≤
      Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r
        (clipUnit (lambdaOpt P_XY H_star g_true g_fbar r))) at hle
    rw [hlam, hq, hq] at hle
    have h1 := quadratic_sub_vertex ha_pos B C (clipUnit (B / (2 * ((1 + r) * A))))
    have h2 := quadratic_sub_vertex ha_pos B C lam
    have hlt := clipUnit_sq_sub_lt (x₀ := B / (2 * ((1 + r) * A))) hmem (hlam ▸ hne)
    nlinarith [mul_lt_mul_of_pos_left hlt ha_pos]
  · rintro rfl
    exact isMinOn_Icc_trace_sigmaCppi_clipUnit hH hg_true hg_fbar hr

/-- Simplified optimal tuning parameter $\lambda^\star = \frac{\mathrm{Cov}(Y, \bar f(X))}{(1 + r)
\mathrm{Var}(\bar f(X))}$ for scalar mean estimation $\ell_\theta(x, y) = (y - \theta)^2$. -/
def lambdaOptMean {𝒳 : Type*} [MeasurableSpace 𝒳] (P_XY : Measure (𝒳 × ℝ))
    (fbar : 𝒳 → ℝ) (r : ℝ) : ℝ :=
  cov[Prod.snd, fun z : 𝒳 × ℝ ↦ fbar z.1; P_XY] / ((1 + r) * Var[fbar; P_XY.map Prod.fst])

/-- Definitional expansion of `lambdaOptMean`. -/
lemma lambdaOptMean_def {𝒳 : Type*} [MeasurableSpace 𝒳] (P_XY : Measure (𝒳 × ℝ))
    (fbar : 𝒳 → ℝ) (r : ℝ) :
    lambdaOptMean P_XY fbar r =
      cov[Prod.snd, fun z : 𝒳 × ℝ ↦ fbar z.1; P_XY] /
        ((1 + r) * Var[fbar; P_XY.map Prod.fst]) := by rfl

/-- For 1D mean estimation (`I₀ = Fin 1`, Hessian `2 • 1`, gradients `2(θstar - y)` and
`2(θstar - fbar x)`), `lambdaOpt` simplifies identically to `lambdaOptMean`. -/
theorem lambdaOpt_mean_eq {𝒳 : Type*} [MeasurableSpace 𝒳] {P_XY : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P_XY] {fbar : 𝒳 → ℝ}
    (hY : MemLp (Prod.snd : 𝒳 × ℝ → ℝ) 2 P_XY) (hfbar : MemLp fbar 2 (P_XY.map Prod.fst))
    (θstar r : ℝ) :
    lambdaOpt P_XY ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun z : 𝒳 × ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (θstar - z.2)))
      (fun x : 𝒳 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (θstar - fbar x))) r =
      lambdaOptMean P_XY fbar r := by
  have hInv : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    simp [smul_smul]
  have hfbar' : MemLp (fun z : 𝒳 × ℝ ↦ fbar z.1) 2 P_XY :=
    hfbar.comp_measurePreserving ⟨measurable_fst, rfl⟩
  have hcov : cov[fun z : 𝒳 × ℝ ↦ 2 * (θstar - z.2),
      fun z : 𝒳 × ℝ ↦ 2 * (θstar - fbar z.1); P_XY] =
      4 * cov[Prod.snd, fun z : 𝒳 × ℝ ↦ fbar z.1; P_XY] := by
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_sub_left (hY.integrable one_le_two),
      covariance_const_sub_right (hfbar'.integrable one_le_two)]; ring
  have hcov_symm : cov[fun z : 𝒳 × ℝ ↦ 2 * (θstar - fbar z.1),
      fun z : 𝒳 × ℝ ↦ 2 * (θstar - z.2); P_XY] =
      4 * cov[Prod.snd, fun z : 𝒳 × ℝ ↦ fbar z.1; P_XY] := by
    rw [covariance_comm, hcov]
  have hvar : cov[fun x : 𝒳 ↦ 2 * (θstar - fbar x),
      fun x : 𝒳 ↦ 2 * (θstar - fbar x); P_XY.map Prod.fst] =
      4 * Var[fbar; P_XY.map Prod.fst] := by
    have : IsProbabilityMeasure (P_XY.map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_sub_left (hfbar.integrable one_le_two),
      covariance_const_sub_right (hfbar.integrable one_le_two),
      covariance_self hfbar.aemeasurable]; ring
  rw [lambdaOpt_def, lambdaOptMean_def, hInv]
  simp only [Matrix.trace_fin_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, crossCovMatrix_apply,
    smul_eq_mul, hcov, hcov_symm, hvar]
  have hnum : 2⁻¹ * (2⁻¹ * (4 * cov[Prod.snd, fun z : 𝒳 × ℝ ↦ fbar z.1; P_XY] +
      4 * cov[Prod.snd, fun z : 𝒳 × ℝ ↦ fbar z.1; P_XY])) =
      2 * cov[Prod.snd, fun z : 𝒳 × ℝ ↦ fbar z.1; P_XY] := by ring
  have hden : 2 * (1 + r) * (2⁻¹ * (2⁻¹ * (4 * Var[fbar; P_XY.map Prod.fst]))) =
      2 * ((1 + r) * Var[fbar; P_XY.map Prod.fst]) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]

/-- `lambdaOptMean` globally minimizes the 1D mean-estimation asymptotic variance trace. -/
theorem isMinOn_trace_sigmaCppi_mean_lambdaOptMean {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P_XY : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P_XY] {fbar : 𝒳 → ℝ}
    (hY : MemLp (Prod.snd : 𝒳 × ℝ → ℝ) 2 P_XY) (hfbar : MemLp fbar 2 (P_XY.map Prod.fst))
    (θstar : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsMinOn (fun lam ↦ Matrix.trace (sigmaCppi P_XY ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun z : 𝒳 × ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (θstar - z.2)))
      (fun x : 𝒳 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (θstar - fbar x))) r lam))
      Set.univ (lambdaOptMean P_XY fbar r) := by
  rw [← lambdaOpt_mean_eq hY hfbar θstar r]
  have hH : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian :=
    Matrix.isHermitian_one.smul (IsSelfAdjoint.all 2)
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 (1 : ℝ))
  have hL : ∀ c : ℝ, L c = WithLp.toLp 2 (fun _ : Fin 1 ↦ c) := fun c ↦ by
    ext i; fin_cases i; simp [L]
  have hg_true : MemLp (fun z : 𝒳 × ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (θstar - z.2)))
      2 P_XY := by
    simp_rw [← hL]; exact L.comp_memLp' (((memLp_const θstar).sub hY).const_mul 2)
  have hg_fbar : MemLp (fun x : 𝒳 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (θstar - fbar x)))
      2 (P_XY.map Prod.fst) := by
    have : IsProbabilityMeasure (P_XY.map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    simp_rw [← hL]; exact L.comp_memLp' (((memLp_const θstar).sub hfbar).const_mul 2)
  exact isMinOn_trace_sigmaCppi_lambdaOpt hH hg_true hg_fbar hr

/-- Concrete 2D (`I₀ = Fin 2`) non-vacuity witness verifying positive trace denominator, interior
optimal tuning parameter `lambdaOpt ∈ Set.Ioo (0 : ℝ) 1`, unique global trace minimization, and
`clipUnit` invariance. -/
theorem exists_sigmaCppi_lambdaOpt_witness :
    ∃ (P_XY : Measure (Bool × Bool)) (H_star : Matrix (Fin 2) (Fin 2) ℝ)
      (g_true : Bool × Bool → EuclideanSpace ℝ (Fin 2))
      (g_fbar : Bool → EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      IsProbabilityMeasure P_XY ∧ H_star.PosDef ∧ 0 < r ∧
      0 < Matrix.trace
        (H_star⁻¹ * crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar * H_star⁻¹) ∧
      lambdaOpt P_XY H_star g_true g_fbar r = 1 / 2 ∧
      lambdaOpt P_XY H_star g_true g_fbar r ∈ Set.Ioo (0 : ℝ) 1 ∧
      clipUnit (lambdaOpt P_XY H_star g_true g_fbar r) = 1 / 2 ∧
      (∀ lam : ℝ, IsMinOn (fun t ↦ Matrix.trace (sigmaCppi P_XY H_star g_true g_fbar r t))
        Set.univ lam ↔ lam = 1 / 2) := by
  let μ₀ : Measure Bool := (2 : ENNReal)⁻¹ • Measure.count
  have hProb₀ : IsProbabilityMeasure μ₀ :=
    ⟨by simp [μ₀, Measure.count_apply_finite, ENNReal.inv_mul_cancel]⟩
  let P_XY : Measure (Bool × Bool) := μ₀.map (fun b ↦ (b, b))
  have hm : Measurable (fun b : Bool ↦ (b, b)) := measurable_of_finite _
  have hProb : IsProbabilityMeasure P_XY :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hProb₀
  have hPX : P_XY.map Prod.fst = μ₀ := by
    dsimp [P_XY]; rw [Measure.map_map measurable_fst hm]; exact Measure.map_id
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let g_true : Bool × Bool → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 ![sgn z.1, sgn z.2]
  let g_fbar : Bool → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![sgn x, sgn x]
  have hsgn_int : ∫ b : Bool, sgn b ∂μ₀ = 0 := by
    simp [μ₀, sgn, integral_fintype, ENNReal.toReal_inv]
  have hsgn_var : cov[sgn, sgn; μ₀] = 1 := by
    rw [covariance_self (measurable_of_finite sgn).aemeasurable,
      variance_of_integral_eq_zero (measurable_of_finite sgn).aemeasurable hsgn_int]
    simp [μ₀, sgn, integral_fintype, ENNReal.toReal_inv]
  have hcov_XY : ∀ i j : Fin 2,
      cov[fun z : Bool × Bool ↦ g_true z i, fun z : Bool × Bool ↦ g_fbar z.1 j; P_XY] = 1 :=
    fun i j ↦ by
      have hi : (fun z : Bool × Bool ↦ g_true z i) ∘ (fun b : Bool ↦ (b, b)) = sgn := by
        ext b; fin_cases i <;> rfl
      have hj : (fun z : Bool × Bool ↦ g_fbar z.1 j) ∘ (fun b : Bool ↦ (b, b)) = sgn := by
        ext b; fin_cases j <;> rfl
      rw [covariance_map (measurable_of_finite _).aestronglyMeasurable
        (measurable_of_finite _).aestronglyMeasurable hm.aemeasurable, hi, hj, hsgn_var]
  have hInv1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have htr_den : Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
      crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹) = 2 := by
    rw [hInv1, Matrix.one_mul, Matrix.mul_one, hPX, Matrix.trace, Fin.sum_univ_two]
    have h0 : g_fbar = fun x ↦ WithLp.toLp 2 ![sgn x, sgn x] := rfl
    simp only [Matrix.diag_apply, crossCovMatrix_apply, h0,
      Matrix.cons_val_zero, Matrix.cons_val_one, hsgn_var]; norm_num
  have htr_num : Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
      (crossCovMatrix P_XY g_true (fun z ↦ g_fbar z.1) +
        crossCovMatrix P_XY (fun z ↦ g_fbar z.1) g_true) *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹) = 4 := by
    rw [hInv1, Matrix.one_mul, Matrix.mul_one, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.add_apply, crossCovMatrix_apply]
    rw [covariance_comm (fun z : Bool × Bool ↦ g_fbar z.1 0),
      covariance_comm (fun z : Bool × Bool ↦ g_fbar z.1 1), hcov_XY 0 0, hcov_XY 1 1]; norm_num
  have hlam : lambdaOpt P_XY 1 g_true g_fbar 1 = 1 / 2 := by
    rw [lambdaOpt_def, htr_num, htr_den]; norm_num
  have hg_true_Lp : MemLp g_true 2 P_XY := MemLp.of_discrete
  have hg_fbar_Lp : MemLp g_fbar 2 (P_XY.map Prod.fst) := MemLp.of_discrete
  refine ⟨P_XY, 1, g_true, g_fbar, 1, hProb, Matrix.PosDef.one, zero_lt_one,
    by rw [htr_den]; norm_num, hlam, by rw [hlam]; constructor <;> norm_num,
    by rw [hlam, clipUnit_eq_self ⟨by norm_num, by norm_num⟩], fun lam ↦ ?_⟩
  rw [isMinOn_trace_sigmaCppi_iff_eq_lambdaOpt 1 hg_true_Lp hg_fbar_Lp zero_le_one
    (by rw [htr_den]; norm_num), hlam]

end OptimalTuning

end Papers.arxiv_2405_15415
