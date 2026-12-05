module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mahdi El-Mhamdi, Lê-Nguyên Hoang, "On
   Goodhart's law, with an application to value alignment", arXiv:2410.09638 (v1),
   https://arxiv.org/abs/2410.09638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Density
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Model Setup and General Conditioned Moment Formulas for Goodhart's Law

This module formalizes Section 2 (`model.tex`) and Appendix A (`appendix.tex`, Section
`app:general_facts`) of El-Mahdi El-Mhamdi and Lê-Nguyên Hoang, *"On Goodhart's law, with an
application to value alignment"* (`arXiv:2410.09638v1`).

## Main declarations

* `Papers.«arxiv-2410.09638».noiseToSignalSq`: the squared noise-to-signal ratio
  $\varepsilon^2 = \mathrm{Var}(\xi) / \mathrm{Var}(G)$.
* `Papers.«arxiv-2410.09638».topQuantileEvent`,
  `Papers.«arxiv-2410.09638».IsTopQuantileThreshold`: the top-$\alpha$ selection event
  $\{\omega \mid m \le M(\omega)\}$ and threshold predicate $\mathbb{P}[M \ge m] = \alpha$.
* `Papers.«arxiv-2410.09638».condMeasureAbove`, `Papers.«arxiv-2410.09638».condExpAbove`,
  `Papers.«arxiv-2410.09638».condVarAbove`, `Papers.«arxiv-2410.09638».condCovAbove`,
  `Papers.«arxiv-2410.09638».condCorrAbove`: conditional probability measure, expectation,
  variance, covariance, and Pearson correlation given $M \ge m$.
* `Papers.«arxiv-2410.09638».noiseToSignalSq_eq_sq`,
  `Papers.«arxiv-2410.09638».corr_indep_add_eq`: the unconditioned correlation formula
  $\rho = 1 / \sqrt{1 + \varepsilon^2}$ for $M = G + \xi$ with independent $G$ and $\xi$.
* `Papers.«arxiv-2410.09638».condVarAbove_eq_sub`,
  `Papers.«arxiv-2410.09638».condCovAbove_eq_sub`,
  `Papers.«arxiv-2410.09638».condCorrAbove_eq_decomp`: conditional variance/covariance moment
  identities and the decomposition of $\rho_\alpha$ in terms of $\mathrm{Var}_\alpha(G)$,
  $\mathrm{Var}_\alpha(\xi)$, and $\mathrm{Cov}_\alpha(G, \xi)$.
* `Papers.«arxiv-2410.09638».map_prod_condMeasureAbove_eq_withDensity`,
  `Papers.«arxiv-2410.09638».isTopQuantileThreshold_eq_integral_tail`,
  `Papers.«arxiv-2410.09638».condExpAbove_fubini_formula`,
  `Papers.«arxiv-2410.09638».condExpAbove_goal_integral`,
  `Papers.«arxiv-2410.09638».condExpAbove_noise_integral`,
  `Papers.«arxiv-2410.09638».condExpAbove_goal_sq_integral`,
  `Papers.«arxiv-2410.09638».condExpAbove_noise_sq_integral`,
  `Papers.«arxiv-2410.09638».condExpAbove_goal_mul_noise_integral`: conditioned joint density and
  Fubini iterated-integral formulas for independent $G$ and $\xi$ with Lebesgue densities.
* `Papers.«arxiv-2410.09638».canonicalModelMeasure`, `Papers.«arxiv-2410.09638».canonicalGoal`,
  `Papers.«arxiv-2410.09638».canonicalNoise`, `Papers.«arxiv-2410.09638».hasLaw_canonicalGoal`,
  `Papers.«arxiv-2410.09638».hasLaw_canonicalNoise`,
  `Papers.«arxiv-2410.09638».indepFun_canonicalGoal_canonicalNoise`: canonical product-space
  realization of independent goal and discrepancy variables.

## Source correspondence

* `\label{sec:model}` (`model.tex`, lines 12–28) in `arXiv:2410.09638v1`:
  `noiseToSignalSq`, `topQuantileEvent`, `IsTopQuantileThreshold`, `condMeasureAbove`,
  `condExpAbove`, `condVarAbove`, `condCovAbove`, `condCorrAbove`, `noiseToSignalSq_eq_sq`,
  `corr_indep_add_eq`.
* `\label{app:general_facts}` (`appendix.tex`, lines 6–39) in `arXiv:2410.09638v1`:
  `map_prod_condMeasureAbove_eq_withDensity`, `isTopQuantileThreshold_eq_integral_tail`,
  `condExpAbove_fubini_formula`, `condExpAbove_goal_integral`, `condExpAbove_noise_integral`,
  `condExpAbove_goal_sq_integral`, `condExpAbove_noise_sq_integral`,
  `condExpAbove_goal_mul_noise_integral`, `condVarAbove_eq_sub`, `condCovAbove_eq_sub`,
  `condCorrAbove_eq_decomp`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2410_09638

/-! ### 1. Core Definitions -/

section CoreDefinitions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The squared noise-to-signal ratio $\varepsilon^2 = \mathrm{Var}(\xi) / \mathrm{Var}(G)$ of a
discrepancy $\xi$ relative to a true goal $G$ under a measure `P`. -/
def noiseToSignalSq (G ξ : Ω → ℝ) (P : Measure Ω) : ℝ :=
  Var[ξ; P] / Var[G; P]

/-- Definitional unfolding of `noiseToSignalSq`. -/
theorem noiseToSignalSq_def (G ξ : Ω → ℝ) (P : Measure Ω) :
    noiseToSignalSq G ξ P = Var[ξ; P] / Var[G; P] := rfl

/-- The squared noise-to-signal ratio is always nonnegative. -/
theorem noiseToSignalSq_nonneg (G ξ : Ω → ℝ) (P : Measure Ω) :
    0 ≤ noiseToSignalSq G ξ P :=
  div_nonneg (variance_nonneg ξ P) (variance_nonneg G P)

/-- The upper-tail selection event $\{\omega \in \Omega \mid m \le M(\omega)\}$ where the proxy
measure `M` meets or exceeds the threshold `m`. -/
def topQuantileEvent (M : Ω → ℝ) (m : ℝ) : Set Ω :=
  {ω | m ≤ M ω}

/-- Definitional unfolding of `topQuantileEvent`. -/
theorem topQuantileEvent_def (M : Ω → ℝ) (m : ℝ) :
    topQuantileEvent M m = {ω | m ≤ M ω} := rfl

/-- Membership characterization for `topQuantileEvent`. -/
@[simp, grind =]
theorem mem_topQuantileEvent_iff (M : Ω → ℝ) (m : ℝ) (ω : Ω) :
    ω ∈ topQuantileEvent M m ↔ m ≤ M ω := Iff.rfl

/-- If `M` is measurable, then the upper-tail selection event `topQuantileEvent M m` is
measurable. -/
theorem measurableSet_topQuantileEvent {M : Ω → ℝ} (hM : Measurable M) (m : ℝ) :
    MeasurableSet (topQuantileEvent M m) :=
  measurableSet_le measurable_const hM

/-- Predicate asserting that `m` is a top-$\alpha$ quantile threshold for `M` under `P`, i.e.,
$\mathbb{P}[M \ge m] = \alpha$. -/
def IsTopQuantileThreshold (M : Ω → ℝ) (P : Measure Ω) (α m : ℝ) : Prop :=
  P.real {ω | m ≤ M ω} = α

/-- Definitional unfolding of `IsTopQuantileThreshold`. -/
theorem isTopQuantileThreshold_def (M : Ω → ℝ) (P : Measure Ω) (α m : ℝ) :
    IsTopQuantileThreshold M P α m = (P.real {ω | m ≤ M ω} = α) := rfl

/-- Unfolding characterization of `IsTopQuantileThreshold`. -/
@[simp, grind =]
theorem isTopQuantileThreshold_iff (M : Ω → ℝ) (P : Measure Ω) (α m : ℝ) :
    IsTopQuantileThreshold M P α m ↔ P.real {ω | m ≤ M ω} = α := Iff.rfl

/-- Extracting the real tail probability from `IsTopQuantileThreshold`. -/
theorem IsTopQuantileThreshold.measureReal_eq {M : Ω → ℝ} {P : Measure Ω} {α m : ℝ}
    (h : IsTopQuantileThreshold M P α m) :
    P.real (topQuantileEvent M m) = α := h

/-- Extracting the `ℝ≥0∞`-valued tail probability from `IsTopQuantileThreshold` under a finite
measure. -/
theorem IsTopQuantileThreshold.measure_eq_ofReal {M : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {α m : ℝ} (h : IsTopQuantileThreshold M P α m) :
    P (topQuantileEvent M m) = ENNReal.ofReal α := by
  rw [← h.measureReal_eq, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- A top-$\alpha$ quantile threshold with $\alpha > 0$ defines a selection event of nonzero
measure. -/
theorem IsTopQuantileThreshold.measure_ne_zero {M : Ω → ℝ} {P : Measure Ω} {α m : ℝ}
    (hα : 0 < α) (h : IsTopQuantileThreshold M P α m) :
    P (topQuantileEvent M m) ≠ 0 := by
  intro hzero
  have hreal : P.real (topQuantileEvent M m) = 0 := by simp [Measure.real, hzero]
  linarith [h.measureReal_eq]

/-- The conditional probability measure $\mathbb{P}_\alpha[\cdot] = \mathbb{P}[\cdot \mid M \ge m]$
obtained by conditioning `P` on the event $\{M \ge m\}$. -/
def condMeasureAbove (M : Ω → ℝ) (P : Measure Ω) (m : ℝ) : Measure Ω :=
  P[| {ω | m ≤ M ω}]

/-- Definitional unfolding of `condMeasureAbove`. -/
theorem condMeasureAbove_def (M : Ω → ℝ) (P : Measure Ω) (m : ℝ) :
    condMeasureAbove M P m = P[| {ω | m ≤ M ω}] := rfl

/-- Explicit scaling-and-restriction formula for `condMeasureAbove`. -/
theorem condMeasureAbove_eq_smul_restrict (M : Ω → ℝ) (P : Measure Ω) (m : ℝ) :
    condMeasureAbove M P m = (P {ω | m ≤ M ω})⁻¹ • P.restrict {ω | m ≤ M ω} := rfl

/-- `condMeasureAbove M P m` is absolutely continuous with respect to `P`. -/
theorem condMeasureAbove_absolutelyContinuous (M : Ω → ℝ) (P : Measure Ω) (m : ℝ) :
    condMeasureAbove M P m ≪ P :=
  cond_absolutelyContinuous

/-- When `P` is a finite measure and `{ω | m ≤ M ω}` has nonzero measure, `condMeasureAbove M P m`
is a probability measure. -/
theorem isProbabilityMeasure_condMeasureAbove {M : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℝ} (hc : P {ω | m ≤ M ω} ≠ 0) :
    IsProbabilityMeasure (condMeasureAbove M P m) :=
  cond_isProbabilityMeasure hc

/-- When `P` is a finite measure and `m` is a top-$\alpha$ quantile threshold for `M` with
$\alpha > 0$, `condMeasureAbove M P m` is a probability measure. -/
theorem isProbabilityMeasure_condMeasureAbove_of_threshold {M : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] {α m : ℝ} (hα : 0 < α) (h : IsTopQuantileThreshold M P α m) :
    IsProbabilityMeasure (condMeasureAbove M P m) :=
  isProbabilityMeasure_condMeasureAbove (h.measure_ne_zero hα)

/-- Membership in $L^p(P)$ is preserved under conditioning on $\{M \ge m\}$. -/
theorem memLp_condMeasureAbove {X M : Ω → ℝ} {P : Measure Ω} {m : ℝ} {p : ℝ≥0∞}
    (hX : MemLp X p P) :
    MemLp X p (condMeasureAbove M P m) := by
  rcases eq_or_ne (P {ω | m ≤ M ω}) 0 with hc | hc
  · rw [condMeasureAbove_def, cond_eq_zero_of_meas_eq_zero hc]
    simp
  · rw [condMeasureAbove_eq_smul_restrict]
    exact (hX.restrict {ω | m ≤ M ω}).smul_measure (ENNReal.inv_ne_top.mpr hc)

/-- The conditioned expectation $\mathbb{E}_\alpha[X] = \mathbb{E}[X \mid M \ge m]$. -/
def condExpAbove (X M : Ω → ℝ) (P : Measure Ω) (m : ℝ) : ℝ :=
  ∫ ω, X ω ∂(condMeasureAbove M P m)

/-- Definitional unfolding of `condExpAbove`. -/
theorem condExpAbove_def (X M : Ω → ℝ) (P : Measure Ω) (m : ℝ) :
    condExpAbove X M P m = ∫ ω, X ω ∂(condMeasureAbove M P m) := rfl

/-- Ratio formula $\mathbb{E}[X \mid M \ge m] = \left(\int_{M \ge m} X \, dP\right) / P[M \ge m]$
for `condExpAbove`. -/
theorem condExpAbove_eq_div (X M : Ω → ℝ) (P : Measure Ω) (m : ℝ) :
    condExpAbove X M P m = (∫ ω in {ω | m ≤ M ω}, X ω ∂P) / P.real {ω | m ≤ M ω} := by
  rw [condExpAbove_def, condMeasureAbove_eq_smul_restrict, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul, inv_mul_eq_div, Measure.real]

/-- Almost-everywhere congruence for `condExpAbove`. -/
theorem condExpAbove_congr_ae {X X' M : Ω → ℝ} {P : Measure Ω} {m : ℝ}
    (h : X =ᵐ[condMeasureAbove M P m] X') :
    condExpAbove X M P m = condExpAbove X' M P m :=
  integral_congr_ae h

/-- The conditioned variance $\mathrm{Var}_\alpha(X) = \mathrm{Var}(X \mid M \ge m)$. -/
def condVarAbove (X M : Ω → ℝ) (P : Measure Ω) (m : ℝ) : ℝ :=
  Var[X; condMeasureAbove M P m]

/-- Definitional unfolding of `condVarAbove`. -/
theorem condVarAbove_def (X M : Ω → ℝ) (P : Measure Ω) (m : ℝ) :
    condVarAbove X M P m = Var[X; condMeasureAbove M P m] := rfl

/-- The conditioned covariance $\mathrm{Cov}_\alpha(X, Y) = \mathrm{Cov}(X, Y \mid M \ge m)$. -/
def condCovAbove (X Y M : Ω → ℝ) (P : Measure Ω) (m : ℝ) : ℝ :=
  cov[X, Y; condMeasureAbove M P m]

/-- Definitional unfolding of `condCovAbove`. -/
theorem condCovAbove_def (X Y M : Ω → ℝ) (P : Measure Ω) (m : ℝ) :
    condCovAbove X Y M P m = cov[X, Y; condMeasureAbove M P m] := rfl

/-- Symmetry of `condCovAbove` in its two random-variable arguments. -/
theorem condCovAbove_comm (X Y M : Ω → ℝ) (P : Measure Ω) (m : ℝ) :
    condCovAbove X Y M P m = condCovAbove Y X M P m :=
  covariance_comm X Y

/-- The conditioned Pearson correlation $\rho_\alpha = \mathrm{Corr}_\alpha(G, M)$ between the
goal $G$ and the proxy measure $M$ given $M \ge m$. -/
def condCorrAbove (G M : Ω → ℝ) (P : Measure Ω) (m : ℝ) : ℝ :=
  pearsonCorr G M (condMeasureAbove M P m)

/-- Definitional unfolding of `condCorrAbove`. -/
theorem condCorrAbove_def (G M : Ω → ℝ) (P : Measure Ω) (m : ℝ) :
    condCorrAbove G M P m = pearsonCorr G M (condMeasureAbove M P m) := rfl

/-- Expansion of `condCorrAbove` as $\mathrm{Cov}_\alpha(G, M) / \sqrt{\mathrm{Var}_\alpha(G)
\mathrm{Var}_\alpha(M)}$. -/
theorem condCorrAbove_eq (G M : Ω → ℝ) (P : Measure Ω) (m : ℝ) :
    condCorrAbove G M P m =
      condCovAbove G M M P m / (√(condVarAbove G M P m) * √(condVarAbove M M P m)) :=
  pearsonCorr_def G M (condMeasureAbove M P m)

end CoreDefinitions

/-! ### 2. Unconditioned Correlation Formula -/

section UnconditionedCorrelation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- When $\mathrm{Var}(G) > 0$ and $\mathrm{Var}(\xi) = \varepsilon^2 \mathrm{Var}(G)$, the
squared noise-to-signal ratio `noiseToSignalSq G ξ P` equals $\varepsilon^2$. -/
theorem noiseToSignalSq_eq_sq {G ξ : Ω → ℝ} {P : Measure Ω} {ε : ℝ}
    (hVG : 0 < Var[G; P]) (hVξ : Var[ξ; P] = ε ^ 2 * Var[G; P]) :
    noiseToSignalSq G ξ P = ε ^ 2 := by
  rw [noiseToSignalSq_def, hVξ, mul_div_cancel_right₀ _ hVG.ne']

/-- **Unconditioned correlation formula**: if $M = G + \xi$ where $G$ and $\xi$ are independent,
square-integrable under a probability measure $P$, $\mathrm{Var}(G) > 0$, and
$\mathrm{Var}(\xi) = \varepsilon^2 \mathrm{Var}(G)$, then $\mathrm{Corr}(M, G) =
1 / \sqrt{1 + \varepsilon^2}$. -/
theorem corr_indep_add_eq {P : Measure Ω} [IsProbabilityMeasure P] {G ξ : Ω → ℝ} {ε : ℝ}
    (hIndep : IndepFun G ξ P) (hG : MemLp G 2 P) (hξ : MemLp ξ 2 P)
    (hVG : 0 < Var[G; P]) (hVξ : Var[ξ; P] = ε ^ 2 * Var[G; P]) :
    pearsonCorr (fun ω ↦ G ω + ξ ω) G P = 1 / √(1 + ε ^ 2) := by
  have hcov : cov[fun ω ↦ G ω + ξ ω, G; P] = Var[G; P] := by
    change cov[G + ξ, G; P] = Var[G; P]
    rw [covariance_add_left hG hξ hG, covariance_self hG.aemeasurable,
      hIndep.symm.covariance_eq_zero hξ hG, add_zero]
  have hvar : Var[fun ω ↦ G ω + ξ ω; P] = (1 + ε ^ 2) * Var[G; P] := by
    rw [hIndep.variance_fun_add hG hξ, hVξ]
    ring
  have hpos : 0 ≤ 1 + ε ^ 2 := by positivity
  rw [pearsonCorr_def, hcov, hvar, Real.sqrt_mul hpos, mul_assoc,
    Real.mul_self_sqrt hVG.le, div_mul_cancel_right₀ hVG.ne', one_div]

end UnconditionedCorrelation

/-! ### 3. Conditioned Variance, Covariance, and Correlation Decomposition -/

section ConditionedDecomposition

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Variance-expectation identity $\mathrm{Var}_\alpha(X) = \mathbb{E}_\alpha[X^2] -
\mathbb{E}_\alpha[X]^2$ on the top-quantile conditioned space. -/
theorem condVarAbove_eq_sub {P : Measure Ω} [IsFiniteMeasure P] {X M : Ω → ℝ} {m : ℝ}
    (hc : P {ω | m ≤ M ω} ≠ 0) (hX : MemLp X 2 P) :
    condVarAbove X M P m =
      condExpAbove (fun ω ↦ X ω ^ 2) M P m - (condExpAbove X M P m) ^ 2 := by
  have _ : IsProbabilityMeasure (condMeasureAbove M P m) :=
    isProbabilityMeasure_condMeasureAbove hc
  exact variance_eq_sub (memLp_condMeasureAbove hX)

/-- Covariance-expectation identity $\mathrm{Cov}_\alpha(X, Y) = \mathbb{E}_\alpha[XY] -
\mathbb{E}_\alpha[X] \mathbb{E}_\alpha[Y]$ on the top-quantile conditioned space. -/
theorem condCovAbove_eq_sub {P : Measure Ω} [IsFiniteMeasure P] {X Y M : Ω → ℝ} {m : ℝ}
    (hc : P {ω | m ≤ M ω} ≠ 0) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    condCovAbove X Y M P m =
      condExpAbove (fun ω ↦ X ω * Y ω) M P m -
        condExpAbove X M P m * condExpAbove Y M P m := by
  have _ : IsProbabilityMeasure (condMeasureAbove M P m) :=
    isProbabilityMeasure_condMeasureAbove hc
  exact covariance_eq_sub (memLp_condMeasureAbove hX) (memLp_condMeasureAbove hY)

/-- **Conditioned correlation decomposition**: when $M = G + \xi$ and $P[M \ge m] \neq 0$,
$\rho_\alpha = \frac{\mathrm{Var}_\alpha(G) + \mathrm{Cov}_\alpha(G, \xi)}
{\sqrt{\mathrm{Var}_\alpha(G)(\mathrm{Var}_\alpha(G) + \mathrm{Var}_\alpha(\xi) +
2\mathrm{Cov}_\alpha(G, \xi))}}$. -/
theorem condCorrAbove_eq_decomp {P : Measure Ω} [IsFiniteMeasure P] {G ξ M : Ω → ℝ} {m : ℝ}
    (hM : M = fun ω ↦ G ω + ξ ω) (hc : P {ω | m ≤ M ω} ≠ 0)
    (hG : MemLp G 2 P) (hξ : MemLp ξ 2 P) :
    condCorrAbove G M P m =
      (condVarAbove G M P m + condCovAbove G ξ M P m) /
        (√(condVarAbove G M P m) *
          √(condVarAbove G M P m + condVarAbove ξ M P m + 2 * condCovAbove G ξ M P m)) := by
  have _ : IsProbabilityMeasure (condMeasureAbove M P m) :=
    isProbabilityMeasure_condMeasureAbove hc
  have hGα : MemLp G 2 (condMeasureAbove M P m) := memLp_condMeasureAbove hG
  have hξα : MemLp ξ 2 (condMeasureAbove M P m) := memLp_condMeasureAbove hξ
  have hcov : cov[G, M; condMeasureAbove M P m] =
      Var[G; condMeasureAbove M P m] + cov[G, ξ; condMeasureAbove M P m] := by
    calc
      cov[G, M; condMeasureAbove M P m]
        = cov[G, G + ξ; condMeasureAbove M P m] := by rw [hM]; rfl
      _ = Var[G; condMeasureAbove M P m] + cov[G, ξ; condMeasureAbove M P m] := by
        rw [covariance_add_right hGα hGα hξα, covariance_self hGα.aemeasurable]
  have hvar : Var[M; condMeasureAbove M P m] =
      Var[G; condMeasureAbove M P m] + Var[ξ; condMeasureAbove M P m] +
        2 * cov[G, ξ; condMeasureAbove M P m] := by
    calc
      Var[M; condMeasureAbove M P m]
        = Var[G + ξ; condMeasureAbove M P m] := by rw [hM]; rfl
      _ = Var[G; condMeasureAbove M P m] + Var[ξ; condMeasureAbove M P m] +
            2 * cov[G, ξ; condMeasureAbove M P m] := by
        rw [variance_add hGα hξα]
        ring
  rw [condCorrAbove_eq, condCovAbove_def, condVarAbove_def, condVarAbove_def,
    condVarAbove_def, condCovAbove_def, hcov, hvar]

end ConditionedDecomposition

/-! ### 4. Conditioned Joint Density and Fubini Integral Formulas -/

section DensityAndFubini

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma prod_withDensity_densities {pG pξ : ℝ → ℝ} (hpG : Measurable pG)
    (hpξ : Measurable pξ) (hpξ_nonneg : ∀ x, 0 ≤ pξ x) :
    (volume.withDensity (fun g ↦ ENNReal.ofReal (pG g))).prod
        (volume.withDensity (fun x ↦ ENNReal.ofReal (pξ x))) =
      volume.withDensity (fun z : ℝ × ℝ ↦ ENNReal.ofReal (pξ z.2 * pG z.1)) := by
  rw [Measure.volume_eq_prod, prod_withDensity (by fun_prop) (by fun_prop)]
  congr 1 with z
  rw [mul_comm, ← ENNReal.ofReal_mul (hpξ_nonneg z.2)]

/-- **Conditioned joint density formula**: when $G$ and $\xi$ are independent with Lebesgue
densities $p^G$ and $p^\xi$ and $\alpha = \mathbb{P}[G + \xi \ge m] > 0$, the joint law of
$(G, \xi)$ under $\mathbb{P}_\alpha$ has Lebesgue density
$p_\alpha[g, x] = \frac{p^\xi(x) p^G(g)}{\alpha} \mathbf{1}_{g + x \ge m}$. -/
theorem map_prod_condMeasureAbove_eq_withDensity {P : Measure Ω} [IsFiniteMeasure P]
    {G ξ : Ω → ℝ} {pG pξ : ℝ → ℝ} {α m : ℝ} (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (volume.withDensity (fun g ↦ ENNReal.ofReal (pG g))) P)
    (hξ : HasLaw ξ (volume.withDensity (fun x ↦ ENNReal.ofReal (pξ x))) P)
    (hpG : Measurable pG) (hpξ : Measurable pξ)
    (hpG_nonneg : ∀ g, 0 ≤ pG g) (hpξ_nonneg : ∀ x, 0 ≤ pξ x)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) :
    (condMeasureAbove (fun ω ↦ G ω + ξ ω) P m).map (fun ω ↦ (G ω, ξ ω)) =
      volume.withDensity (fun z : ℝ × ℝ ↦
        ENNReal.ofReal
          ({z : ℝ × ℝ | m ≤ z.1 + z.2}.indicator (fun z ↦ pξ z.2 * pG z.1 / α) z)) := by
  let Z : Ω → ℝ × ℝ := fun ω ↦ (G ω, ξ ω)
  let A : Set (ℝ × ℝ) := {z | m ≤ z.1 + z.2}
  let E : Set Ω := {ω | m ≤ G ω + ξ ω}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_fst.add measurable_snd)
  have hZ : AEMeasurable Z P := hG.aemeasurable.prodMk hξ.aemeasurable
  have hLawZ := hIndep.hasLaw_prod hG hξ
  have hPE : P E = ENNReal.ofReal α := hα.measure_eq_ofReal
  have hPE_inv_ne_top : (P E)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (hα.measure_ne_zero hα_pos)
  have hres : (P.restrict E).map Z = (P.map Z).restrict A :=
    (Measure.restrict_map_of_aemeasurable hZ hA).symm
  rw [condMeasureAbove_eq_smul_restrict, Measure.map_smul _ hZ.restrict]
  change (P E)⁻¹ • (P.restrict E).map Z = _
  rw [hres, hLawZ.map_eq, prod_withDensity_densities hpG hpξ hpξ_nonneg,
    restrict_withDensity hA, ← withDensity_indicator hA,
    ← withDensity_smul' _ _ hPE_inv_ne_top]
  congr 1 with z
  by_cases hz : z ∈ A
  · have hz' : z ∈ {z : ℝ × ℝ | m ≤ z.1 + z.2} := hz
    simp only [Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hz, Set.indicator_of_mem hz', hPE]
    rw [← ENNReal.ofReal_inv_of_pos hα_pos,
      ← ENNReal.ofReal_mul' (mul_nonneg (hpξ_nonneg z.2) (hpG_nonneg z.1)), inv_mul_eq_div]
  · have hz' : z ∉ {z : ℝ × ℝ | m ≤ z.1 + z.2} := hz
    simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']

/-- `HasLaw` reformulation of `map_prod_condMeasureAbove_eq_withDensity`. -/
theorem hasLaw_prod_condMeasureAbove {P : Measure Ω} [IsFiniteMeasure P]
    {G ξ : Ω → ℝ} {pG pξ : ℝ → ℝ} {α m : ℝ} (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (volume.withDensity (fun g ↦ ENNReal.ofReal (pG g))) P)
    (hξ : HasLaw ξ (volume.withDensity (fun x ↦ ENNReal.ofReal (pξ x))) P)
    (hpG : Measurable pG) (hpξ : Measurable pξ)
    (hpG_nonneg : ∀ g, 0 ≤ pG g) (hpξ_nonneg : ∀ x, 0 ≤ pξ x)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) :
    HasLaw (fun ω ↦ (G ω, ξ ω))
      (volume.withDensity (fun z : ℝ × ℝ ↦
        ENNReal.ofReal
          ({z : ℝ × ℝ | m ≤ z.1 + z.2}.indicator (fun z ↦ pξ z.2 * pG z.1 / α) z)))
      (condMeasureAbove (fun ω ↦ G ω + ξ ω) P m) where
  aemeasurable := (hG.aemeasurable.prodMk hξ.aemeasurable).mono_ac
    (condMeasureAbove_absolutelyContinuous _ _ _)
  map_eq :=
    map_prod_condMeasureAbove_eq_withDensity hIndep hG hξ hpG hpξ hpG_nonneg hpξ_nonneg hα_pos hα

/-- Set-integral Fubini representation over $\{G + \xi \ge m\}$ for independent $G$ and $\xi$ with
Lebesgue densities $p^G$ and $p^\xi$. -/
theorem setIntegral_topQuantile_prod {P : Measure Ω} [IsFiniteMeasure P]
    {G ξ : Ω → ℝ} {pG pξ : ℝ → ℝ} {m : ℝ} {f : ℝ × ℝ → ℝ}
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (volume.withDensity (fun g ↦ ENNReal.ofReal (pG g))) P)
    (hξ : HasLaw ξ (volume.withDensity (fun x ↦ ENNReal.ofReal (pξ x))) P)
    (hpG : Measurable pG) (hpξ : Measurable pξ)
    (hpG_nonneg : ∀ g, 0 ≤ pG g) (hpξ_nonneg : ∀ x, 0 ≤ pξ x)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_int : Integrable (fun ω ↦ f (G ω, ξ ω)) P) :
    ∫ ω in {ω | m ≤ G ω + ξ ω}, f (G ω, ξ ω) ∂P =
      ∫ g, (∫ x in Set.Ici (m - g), f (g, x) * pξ x) * pG g := by
  let Z : Ω → ℝ × ℝ := fun ω ↦ (G ω, ξ ω)
  let A : Set (ℝ × ℝ) := {z | m ≤ z.1 + z.2}
  let E : Set Ω := {ω | m ≤ G ω + ξ ω}
  let dens : ℝ × ℝ → ℝ := fun z ↦ pξ z.2 * pG z.1
  let μprod : Measure (ℝ × ℝ) := volume.withDensity (fun z ↦ ENNReal.ofReal (dens z))
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_fst.add measurable_snd)
  have hZ : AEMeasurable Z P := hG.aemeasurable.prodMk hξ.aemeasurable
  have hLawZ : HasLaw Z μprod P := by
    have h := hIndep.hasLaw_prod hG hξ
    rwa [prod_withDensity_densities hpG hpξ hpξ_nonneg] at h
  have hdens_meas : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (dens z)) := by fun_prop
  have hdens_nonneg : ∀ z : ℝ × ℝ, 0 ≤ dens z :=
    fun z ↦ mul_nonneg (hpξ_nonneg z.2) (hpG_nonneg z.1)
  have hdens_lt_top : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), ENNReal.ofReal (dens z) < ∞ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hZ_res : AEMeasurable Z (P.restrict E) := hZ.restrict
  have hmap_res : (P.restrict E).map Z = μprod.restrict A := by
    change (P.restrict (Z ⁻¹' A)).map Z = μprod.restrict A
    rw [← Measure.restrict_map_of_aemeasurable hZ hA, hLawZ.map_eq]
  have hf_ac : AEStronglyMeasurable f ((P.restrict E).map Z) := by
    rw [hmap_res]
    exact hf_meas.mono_ac (Measure.restrict_le_self.absolutelyContinuous.trans
      (withDensity_absolutelyContinuous _ _))
  have hf_ind_int : Integrable (A.indicator f) μprod := by
    rw [integrable_indicator_iff hA]
    change Integrable f (μprod.restrict A)
    rw [← hmap_res]
    exact (integrable_map_measure hf_ac hZ_res).mpr hf_int.integrableOn
  have hf_vol_int : Integrable (fun z : ℝ × ℝ ↦ A.indicator f z * dens z)
      (volume.prod volume) := by
    have h1 := (integrable_withDensity_iff hdens_meas hdens_lt_top).mp hf_ind_int
    rw [← Measure.volume_eq_prod]
    refine h1.congr (.of_forall fun z ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hdens_nonneg z)]
  have hpoint : ∀ g x : ℝ,
      A.indicator f (g, x) * dens (g, x) =
        (Set.Ici (m - g)).indicator (fun x ↦ f (g, x) * pξ x) x * pG g := by
    intro g x
    by_cases hx : m - g ≤ x
    · have hz : (g, x) ∈ A := by change m ≤ g + x; linarith
      simp only [Set.indicator_of_mem hz, Set.indicator_of_mem (Set.mem_Ici.mpr hx), dens]
      ring
    · have hz : (g, x) ∉ A := by change ¬(m ≤ g + x); linarith
      have hx' : x ∉ Set.Ici (m - g) := by simpa using hx
      simp [hz, hx']
  calc
    ∫ ω in E, f (G ω, ξ ω) ∂P
      = ∫ z, f z ∂((P.restrict E).map Z) := (integral_map hZ_res hf_ac).symm
    _ = ∫ z in A, f z ∂μprod := by rw [hmap_res]
    _ = ∫ z, A.indicator f z ∂μprod := (integral_indicator hA).symm
    _ = ∫ z, (ENNReal.ofReal (dens z)).toReal • A.indicator f z ∂volume :=
      integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top _
    _ = ∫ z, A.indicator f z * dens z ∂(volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hdens_nonneg z), smul_eq_mul, mul_comm]
    _ = ∫ g, ∫ x, A.indicator f (g, x) * dens (g, x) ∂volume ∂volume :=
      integral_prod _ hf_vol_int
    _ = ∫ g, (∫ x in Set.Ici (m - g), f (g, x) * pξ x) * pG g := by
      refine integral_congr_ae (.of_forall fun g ↦ ?_)
      simp_rw [hpoint g]
      rw [integral_mul_const, integral_indicator measurableSet_Ici]

/-- **Tail probability Fubini formula**: for independent $G$ and $\xi$ with Lebesgue densities
$p^G$ and $p^\xi$,
$\mathbb{P}[G + \xi \ge m] = \int_{-\infty}^\infty \left(\int_{m - g}^\infty p^\xi(x)\,dx\right)
p^G(g)\,dg$. -/
theorem isTopQuantileThreshold_eq_integral_tail {P : Measure Ω} [IsFiniteMeasure P]
    {G ξ : Ω → ℝ} {pG pξ : ℝ → ℝ} (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (volume.withDensity (fun g ↦ ENNReal.ofReal (pG g))) P)
    (hξ : HasLaw ξ (volume.withDensity (fun x ↦ ENNReal.ofReal (pξ x))) P)
    (hpG : Measurable pG) (hpξ : Measurable pξ)
    (hpG_nonneg : ∀ g, 0 ≤ pG g) (hpξ_nonneg : ∀ x, 0 ≤ pξ x) (m : ℝ) :
    P.real {ω | m ≤ G ω + ξ ω} = ∫ g, (∫ x in Set.Ici (m - g), pξ x) * pG g := by
  have h := setIntegral_topQuantile_prod (m := m) (f := fun _ : ℝ × ℝ ↦ (1 : ℝ))
    hIndep hG hξ hpG hpξ hpG_nonneg hpξ_nonneg aestronglyMeasurable_const (integrable_const 1)
  simpa using h

/-- Equivalence characterizing `IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m` via the
iterated tail integral. -/
theorem isTopQuantileThreshold_iff_eq_integral_tail {P : Measure Ω} [IsFiniteMeasure P]
    {G ξ : Ω → ℝ} {pG pξ : ℝ → ℝ} (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (volume.withDensity (fun g ↦ ENNReal.ofReal (pG g))) P)
    (hξ : HasLaw ξ (volume.withDensity (fun x ↦ ENNReal.ofReal (pξ x))) P)
    (hpG : Measurable pG) (hpξ : Measurable pξ)
    (hpG_nonneg : ∀ g, 0 ≤ pG g) (hpξ_nonneg : ∀ x, 0 ≤ pξ x) (α m : ℝ) :
    IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m ↔
      (∫ g, (∫ x in Set.Ici (m - g), pξ x) * pG g) = α := by
  rw [isTopQuantileThreshold_iff,
    isTopQuantileThreshold_eq_integral_tail hIndep hG hξ hpG hpξ hpG_nonneg hpξ_nonneg m]

/-- **General conditioned expectation Fubini formula**: for independent $G$ and $\xi$ with
Lebesgue densities $p^G$ and $p^\xi$, $\alpha = \mathbb{P}[G + \xi \ge m] > 0$, and an integrable
functional $f(G, \xi)$,
$\mathbb{E}_\alpha[f(G, \xi)] = \frac{1}{\alpha} \int_{-\infty}^\infty
\left(\int_{m - g}^\infty f(g, x) p^\xi(x)\,dx\right) p^G(g)\,dg$. -/
theorem condExpAbove_fubini_formula {P : Measure Ω} [IsFiniteMeasure P]
    {G ξ : Ω → ℝ} {pG pξ : ℝ → ℝ} {α m : ℝ} {f : ℝ × ℝ → ℝ}
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (volume.withDensity (fun g ↦ ENNReal.ofReal (pG g))) P)
    (hξ : HasLaw ξ (volume.withDensity (fun x ↦ ENNReal.ofReal (pξ x))) P)
    (hpG : Measurable pG) (hpξ : Measurable pξ)
    (hpG_nonneg : ∀ g, 0 ≤ pG g) (hpξ_nonneg : ∀ x, 0 ≤ pξ x)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_int : Integrable (fun ω ↦ f (G ω, ξ ω)) P) :
    condExpAbove (fun ω ↦ f (G ω, ξ ω)) (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ∫ g, (∫ x in Set.Ici (m - g), f (g, x) * pξ x) * pG g := by
  have hα' : P.real {ω | m ≤ G ω + ξ ω} = α := hα
  rw [condExpAbove_eq_div, hα',
    setIntegral_topQuantile_prod hIndep hG hξ hpG hpξ hpG_nonneg hpξ_nonneg hf_meas hf_int]
  field_simp [hα_pos.ne']

/-- Iterated integral formula for $\mathbb{E}_\alpha[G]$. -/
theorem condExpAbove_goal_integral {P : Measure Ω} [IsFiniteMeasure P]
    {G ξ : Ω → ℝ} {pG pξ : ℝ → ℝ} {α m : ℝ}
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (volume.withDensity (fun g ↦ ENNReal.ofReal (pG g))) P)
    (hξ : HasLaw ξ (volume.withDensity (fun x ↦ ENNReal.ofReal (pξ x))) P)
    (hpG : Measurable pG) (hpξ : Measurable pξ)
    (hpG_nonneg : ∀ g, 0 ≤ pG g) (hpξ_nonneg : ∀ x, 0 ≤ pξ x)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG_int : Integrable G P) :
    condExpAbove G (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ∫ g, (∫ x in Set.Ici (m - g), pξ x) * g * pG g := by
  rw [condExpAbove_fubini_formula (f := Prod.fst) hIndep hG hξ hpG hpξ hpG_nonneg hpξ_nonneg
    hα_pos hα measurable_fst.aestronglyMeasurable hG_int]
  congr 1
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  rw [integral_const_mul, mul_comm g]

/-- Iterated integral formula for $\mathbb{E}_\alpha[\xi]$. -/
theorem condExpAbove_noise_integral {P : Measure Ω} [IsFiniteMeasure P]
    {G ξ : Ω → ℝ} {pG pξ : ℝ → ℝ} {α m : ℝ}
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (volume.withDensity (fun g ↦ ENNReal.ofReal (pG g))) P)
    (hξ : HasLaw ξ (volume.withDensity (fun x ↦ ENNReal.ofReal (pξ x))) P)
    (hpG : Measurable pG) (hpξ : Measurable pξ)
    (hpG_nonneg : ∀ g, 0 ≤ pG g) (hpξ_nonneg : ∀ x, 0 ≤ pξ x)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hξ_int : Integrable ξ P) :
    condExpAbove ξ (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ∫ g, (∫ x in Set.Ici (m - g), x * pξ x) * pG g :=
  condExpAbove_fubini_formula (f := Prod.snd) hIndep hG hξ hpG hpξ hpG_nonneg hpξ_nonneg
    hα_pos hα measurable_snd.aestronglyMeasurable hξ_int

/-- Iterated integral formula for $\mathbb{E}_\alpha[G^2]$. -/
theorem condExpAbove_goal_sq_integral {P : Measure Ω} [IsFiniteMeasure P]
    {G ξ : Ω → ℝ} {pG pξ : ℝ → ℝ} {α m : ℝ}
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (volume.withDensity (fun g ↦ ENNReal.ofReal (pG g))) P)
    (hξ : HasLaw ξ (volume.withDensity (fun x ↦ ENNReal.ofReal (pξ x))) P)
    (hpG : Measurable pG) (hpξ : Measurable pξ)
    (hpG_nonneg : ∀ g, 0 ≤ pG g) (hpξ_nonneg : ∀ x, 0 ≤ pξ x)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG_sq : Integrable (fun ω ↦ G ω ^ 2) P) :
    condExpAbove (fun ω ↦ G ω ^ 2) (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ∫ g, (∫ x in Set.Ici (m - g), pξ x) * g ^ 2 * pG g := by
  rw [condExpAbove_fubini_formula (f := fun z : ℝ × ℝ ↦ z.1 ^ 2) hIndep hG hξ hpG hpξ
    hpG_nonneg hpξ_nonneg hα_pos hα (measurable_fst.pow_const 2).aestronglyMeasurable hG_sq]
  congr 1
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  rw [integral_const_mul, mul_comm (g ^ 2)]

/-- Iterated integral formula for $\mathbb{E}_\alpha[\xi^2]$. -/
theorem condExpAbove_noise_sq_integral {P : Measure Ω} [IsFiniteMeasure P]
    {G ξ : Ω → ℝ} {pG pξ : ℝ → ℝ} {α m : ℝ}
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (volume.withDensity (fun g ↦ ENNReal.ofReal (pG g))) P)
    (hξ : HasLaw ξ (volume.withDensity (fun x ↦ ENNReal.ofReal (pξ x))) P)
    (hpG : Measurable pG) (hpξ : Measurable pξ)
    (hpG_nonneg : ∀ g, 0 ≤ pG g) (hpξ_nonneg : ∀ x, 0 ≤ pξ x)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hξ_sq : Integrable (fun ω ↦ ξ ω ^ 2) P) :
    condExpAbove (fun ω ↦ ξ ω ^ 2) (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ∫ g, (∫ x in Set.Ici (m - g), x ^ 2 * pξ x) * pG g :=
  condExpAbove_fubini_formula (f := fun z : ℝ × ℝ ↦ z.2 ^ 2) hIndep hG hξ hpG hpξ
    hpG_nonneg hpξ_nonneg hα_pos hα (measurable_snd.pow_const 2).aestronglyMeasurable hξ_sq

/-- Iterated integral formula for $\mathbb{E}_\alpha[G \xi]$. -/
theorem condExpAbove_goal_mul_noise_integral {P : Measure Ω} [IsFiniteMeasure P]
    {G ξ : Ω → ℝ} {pG pξ : ℝ → ℝ} {α m : ℝ}
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (volume.withDensity (fun g ↦ ENNReal.ofReal (pG g))) P)
    (hξ : HasLaw ξ (volume.withDensity (fun x ↦ ENNReal.ofReal (pξ x))) P)
    (hpG : Measurable pG) (hpξ : Measurable pξ)
    (hpG_nonneg : ∀ g, 0 ≤ pG g) (hpξ_nonneg : ∀ x, 0 ≤ pξ x)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG_int : Integrable G P) (hξ_int : Integrable ξ P) :
    condExpAbove (fun ω ↦ G ω * ξ ω) (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ∫ g, (∫ x in Set.Ici (m - g), x * pξ x) * g * pG g := by
  have hprod_int : Integrable (fun ω ↦ G ω * ξ ω) P := hIndep.integrable_mul hG_int hξ_int
  rw [condExpAbove_fubini_formula (f := fun z : ℝ × ℝ ↦ z.1 * z.2) hIndep hG hξ hpG hpξ
    hpG_nonneg hpξ_nonneg hα_pos hα (measurable_fst.mul measurable_snd).aestronglyMeasurable
    hprod_int]
  congr 1
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  have hmul : (fun x ↦ g * x * pξ x) = fun x ↦ g * (x * pξ x) := by ext x; ring
  rw [hmul, integral_const_mul, mul_comm g]

end DensityAndFubini

/-! ### 5. Canonical Product-Space Realization -/

section CanonicalRealization

/-- The canonical product probability measure $\mu_G \otimes \mu_\xi$ on $\mathbb{R} \times
\mathbb{R}$ realizing independent goal and discrepancy variables with prescribed laws. -/
def canonicalModelMeasure (μG μξ : Measure ℝ) : Measure (ℝ × ℝ) :=
  μG.prod μξ

/-- Definitional unfolding of `canonicalModelMeasure`. -/
theorem canonicalModelMeasure_def (μG μξ : Measure ℝ) :
    canonicalModelMeasure μG μξ = μG.prod μξ := rfl

/-- The product of two probability measures on `ℝ` is a probability measure under
`canonicalModelMeasure`. -/
instance instIsProbabilityMeasureCanonicalModelMeasure (μG μξ : Measure ℝ)
    [IsProbabilityMeasure μG] [IsProbabilityMeasure μξ] :
    IsProbabilityMeasure (canonicalModelMeasure μG μξ) :=
  inferInstanceAs (IsProbabilityMeasure (μG.prod μξ))

/-- The product of two $\sigma$-finite measures on `ℝ` is $\sigma$-finite under
`canonicalModelMeasure`. -/
instance instSigmaFiniteCanonicalModelMeasure (μG μξ : Measure ℝ)
    [SigmaFinite μG] [SigmaFinite μξ] :
    SigmaFinite (canonicalModelMeasure μG μξ) :=
  inferInstanceAs (SigmaFinite (μG.prod μξ))

/-- The canonical goal random variable $G(g, x) = g$ on $\mathbb{R} \times \mathbb{R}$. -/
def canonicalGoal : ℝ × ℝ → ℝ :=
  Prod.fst

/-- Definitional unfolding of `canonicalGoal`. -/
theorem canonicalGoal_def : canonicalGoal = Prod.fst := rfl

/-- Pointwise evaluation of `canonicalGoal`. -/
@[simp, grind =]
theorem canonicalGoal_apply (z : ℝ × ℝ) : canonicalGoal z = z.1 := rfl

/-- `canonicalGoal` is measurable. -/
@[fun_prop]
theorem measurable_canonicalGoal : Measurable canonicalGoal :=
  measurable_fst

/-- The canonical discrepancy random variable $\xi(g, x) = x$ on $\mathbb{R} \times \mathbb{R}$. -/
def canonicalNoise : ℝ × ℝ → ℝ :=
  Prod.snd

/-- Definitional unfolding of `canonicalNoise`. -/
theorem canonicalNoise_def : canonicalNoise = Prod.snd := rfl

/-- Pointwise evaluation of `canonicalNoise`. -/
@[simp, grind =]
theorem canonicalNoise_apply (z : ℝ × ℝ) : canonicalNoise z = z.2 := rfl

/-- `canonicalNoise` is measurable. -/
@[fun_prop]
theorem measurable_canonicalNoise : Measurable canonicalNoise :=
  measurable_snd

/-- Under `canonicalModelMeasure μG μξ` (with `μξ` a probability measure), `canonicalGoal` has
law `μG`. -/
theorem hasLaw_canonicalGoal (μG μξ : Measure ℝ) [IsProbabilityMeasure μξ] :
    HasLaw canonicalGoal μG (canonicalModelMeasure μG μξ) where
  aemeasurable := measurable_fst.aemeasurable
  map_eq := by simp [canonicalModelMeasure_def, canonicalGoal_def]

/-- Under `canonicalModelMeasure μG μξ` (with `μG` a probability measure and `μξ` $\sigma$-finite),
`canonicalNoise` has law `μξ`. -/
theorem hasLaw_canonicalNoise (μG μξ : Measure ℝ) [IsProbabilityMeasure μG] [SFinite μξ] :
    HasLaw canonicalNoise μξ (canonicalModelMeasure μG μξ) where
  aemeasurable := measurable_snd.aemeasurable
  map_eq := by simp [canonicalModelMeasure_def, canonicalNoise_def]

/-- Under `canonicalModelMeasure μG μξ` for probability measures `μG` and `μξ`, `canonicalGoal`
and `canonicalNoise` are independent. -/
theorem indepFun_canonicalGoal_canonicalNoise (μG μξ : Measure ℝ)
    [IsProbabilityMeasure μG] [IsProbabilityMeasure μξ] :
    IndepFun canonicalGoal canonicalNoise (canonicalModelMeasure μG μξ) :=
  indepFun_prod (X := id) (Y := id) measurable_id measurable_id

end CanonicalRealization

end Papers.arxiv_2410_09638
