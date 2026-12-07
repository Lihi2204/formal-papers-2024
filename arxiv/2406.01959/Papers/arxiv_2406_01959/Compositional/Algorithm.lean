module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Sifan Yang, Yibo Wang, Lijun
   Zhang, "Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions",
   arXiv:2406.01959 (arXiv:2406.01959v1), https://arxiv.org/abs/2406.01959. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.AdaptivePowerSum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2406_01959.Basic

import PaperLib.Probability.StochasticApproximation.Storm
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Compositional Ada-STORM: Problem Formulation and Algorithm Iterates

Formalization of Section 4 (`alg:storm_cp`, `ass4`, `asm:stochastic2+`, `asm:stochastic4+`),
derived deterministic smoothness `TauCeti.HasLipschitzGrad (L * C ^ 2 + C * L)`, and the
repaired independent-`ζ` Compositional STORM iterates (`CP-u`, `CP-v`) from Wei Jiang, Sifan
Yang, Yibo Wang, and Lijun Zhang, *Adaptive Variance Reduction for Stochastic Optimization under
Weaker Assumptions* (`arXiv:2406.01959v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_01959.CompositionalStormProblem`,
  `Papers.arxiv_2406_01959.compositionalGrad`,
  `Papers.arxiv_2406_01959.CompositionalStormProblem.hasLipschitzGrad`: two-level stochastic
  compositional optimization problem on separable complete real inner product spaces `H₁, H₂` and
  derived deterministic `(L * C ^ 2 + C * L)`-smoothness of `f ∘ g`.
* `Papers.arxiv_2406_01959.compositionalStormState`,
  `Papers.arxiv_2406_01959.compositionalStormX`,
  `Papers.arxiv_2406_01959.compositionalStormU`,
  `Papers.arxiv_2406_01959.compositionalStormV`,
  `Papers.arxiv_2406_01959.compositionalStormEta`: repaired independent-`ζ` Compositional STORM
  iterates and adaptive clipped step sizes (`alg:storm_cp`).

## Source correspondence

From `neurips_2024.tex` (`arXiv:2406.01959v2`):
* Section 4:
  `CompositionalStormProblem`, `CompositionalStormProblem.hasLipschitzGrad`.
* Section 4:
  `compositionalStormX`, `compositionalStormU`, `compositionalStormV`, `compositionalStormEta`.

## Implementation notes & source discrepancies

* `CompositionalStormProblem` encodes literal Assumptions 4–6 (`L²` smoothness/Lipschitzness of
  `gradfEst`/`dgEst`/`gEst`, `C`-Lipschitzness of `f` via `hF_lip`, and `σ²` variances), from which
  `CompositionalStormProblem.toMomentProblem` derives the `CompositionalStormMomentProblem` second-
  moment constant `√(2 * C ^ 2 + 2 * σ ^ 2)` (`integral_gradfEst_sq_le`, `integral_dgEst_sq_le`).
* See `Papers.arxiv_2406_01959.Compositional` and `README.md#formalization-notes` for
  counterexamples and repairs for the unbatched `v₁` draw in `alg:storm_cp` and the shared-`ζ`
  coupling in eq. `(881)`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_01959

/-! ### 1. Problem formulation (`ass4`, `asm:stochastic2+`, `asm:stochastic4+`) -/

section ProblemFormulation

/-- Stochastic compositional non-convex optimization problem `min_x f(g(x))` on separable
complete real inner product spaces `H₁, H₂` with outer noise `(Ξ, μ)` and inner noise `(Ζ, ν)`,
bundling literal Assumptions 4–6 (`L²`-smoothness of `gradfEst`/`dgEst`, `C`-Lipschitzness of
`f` and `C²`-mean-square Lipschitzness of `gEst`, bounded variances `σ²`, global lower bound
`FStar`, and Carathéodory `L²` regularity). -/
structure CompositionalStormProblem (H₁ H₂ Ξ Ζ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [MeasurableSpace H₁] [BorelSpace H₁] [SecondCountableTopology H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [MeasurableSpace H₂] [BorelSpace H₂] [SecondCountableTopology H₂]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ] (μ : Measure Ξ) (ν : Measure Ζ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] where
  /-- Outer objective function `f : H₂ → ℝ`. -/
  f : H₂ → ℝ
  /-- Exact outer gradient `∇f : H₂ → H₂`. -/
  gradf : H₂ → H₂
  /-- Stochastic outer gradient estimator `(y, ξ) ↦ ∇f(y; ξ)`. -/
  gradfEst : H₂ → Ξ → H₂
  /-- Inner mapping `g : H₁ → H₂`. -/
  g : H₁ → H₂
  /-- Exact Fréchet derivative `Dg : H₁ → (H₁ →L[ℝ] H₂)`. -/
  dg : H₁ → H₁ →L[ℝ] H₂
  /-- Stochastic inner value estimator `(x, ζ) ↦ g(x; ζ)`. -/
  gEst : H₁ → Ζ → H₂
  /-- Stochastic inner Fréchet derivative estimator `(x, ζ) ↦ Dg(x; ζ)`. -/
  dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)
  /-- Initial iterate `x₁` (0-indexed `x₀`). -/
  x₀ : H₁
  /-- Gradient/Jacobian average smoothness constant `L ≥ 0`. -/
  L : ℝ
  /-- Lipschitz constant `C ≥ 0` of `f` and `gEst`. -/
  C : ℝ
  /-- Oracle variance bound `σ ≥ 0`. -/
  σ : ℝ
  /-- Global lower bound `F_* ≤ inf_x f(g(x))`. -/
  FStar : ℝ
  /-- Initial suboptimality bound `Δ_F ≥ f(g(x₀)) - F_*`. -/
  ΔF : ℝ
  hL_nonneg : 0 ≤ L
  hC_nonneg : 0 ≤ C
  hσ_nonneg : 0 ≤ σ
  hFDeriv_f : ∀ y : H₂, HasFDerivAt f (innerSL ℝ (gradf y)) y
  hFDeriv_g : ∀ x : H₁, HasFDerivAt g (dg x) x
  hF_lip : ∀ y₁ y₂ : H₂, ‖f y₁ - f y₂‖ ≤ C * ‖y₁ - y₂‖
  hGradfEst_cont : ∀ ξ : Ξ, Continuous (fun y ↦ gradfEst y ξ)
  hGradfEst_meas : ∀ y : H₂, StronglyMeasurable (gradfEst y)
  hGradfEst_L2 : ∀ y : H₂, MemLp (gradfEst y) 2 μ
  hGradfEst_unbiased : ∀ y : H₂, ∫ ξ, gradfEst y ξ ∂μ = gradf y
  hGradfEst_smooth : ∀ y₁ y₂ : H₂,
    ∫ ξ, ‖gradfEst y₁ ξ - gradfEst y₂ ξ‖ ^ 2 ∂μ ≤ L ^ 2 * ‖y₁ - y₂‖ ^ 2
  hGradfEst_var : ∀ y : H₂, ∫ ξ, ‖gradfEst y ξ - gradf y‖ ^ 2 ∂μ ≤ σ ^ 2
  hGEst_cont : ∀ ζ : Ζ, Continuous (fun x ↦ gEst x ζ)
  hGEst_meas : ∀ x : H₁, StronglyMeasurable (gEst x)
  hGEst_L2 : ∀ x : H₁, MemLp (gEst x) 2 ν
  hGEst_unbiased : ∀ x : H₁, ∫ ζ, gEst x ζ ∂ν = g x
  hGEst_lip : ∀ x₁ x₂ : H₁, ∫ ζ, ‖gEst x₁ ζ - gEst x₂ ζ‖ ^ 2 ∂ν ≤ C ^ 2 * ‖x₁ - x₂‖ ^ 2
  hGEst_var : ∀ x : H₁, ∫ ζ, ‖gEst x ζ - g x‖ ^ 2 ∂ν ≤ σ ^ 2
  hDgEst_cont : ∀ ζ : Ζ, Continuous (fun x ↦ dgEst x ζ)
  hDgEst_meas : ∀ x : H₁, StronglyMeasurable (dgEst x)
  hDgEst_L2 : ∀ x : H₁, MemLp (dgEst x) 2 ν
  hDgEst_unbiased : ∀ x : H₁, ∫ ζ, dgEst x ζ ∂ν = dg x
  hDgEst_smooth : ∀ x₁ x₂ : H₁,
    ∫ ζ, ‖dgEst x₁ ζ - dgEst x₂ ζ‖ ^ 2 ∂ν ≤ L ^ 2 * ‖x₁ - x₂‖ ^ 2
  hDgEst_var : ∀ x : H₁, ∫ ζ, ‖dgEst x ζ - dg x‖ ^ 2 ∂ν ≤ σ ^ 2
  hF_lower : ∀ x : H₁, FStar ≤ f (g x)
  hInit_gap : f (g x₀) - FStar ≤ ΔF

/-- Moment-bounded helper bundle used across Appendix C recursions with derived effective second
moment constant `C' = √(2 C² + 2 σ²)`. -/
structure CompositionalStormMomentProblem (H₁ H₂ Ξ Ζ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [MeasurableSpace H₁] [BorelSpace H₁] [SecondCountableTopology H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [MeasurableSpace H₂] [BorelSpace H₂] [SecondCountableTopology H₂]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ] (μ : Measure Ξ) (ν : Measure Ζ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] where
  /-- Outer objective function `f : H₂ → ℝ`. -/
  f : H₂ → ℝ
  /-- Exact outer gradient `∇f : H₂ → H₂`. -/
  gradf : H₂ → H₂
  /-- Stochastic outer gradient estimator `(y, ξ) ↦ ∇f(y; ξ)`. -/
  gradfEst : H₂ → Ξ → H₂
  /-- Inner mapping `g : H₁ → H₂`. -/
  g : H₁ → H₂
  /-- Exact Fréchet derivative `Dg : H₁ → (H₁ →L[ℝ] H₂)`. -/
  dg : H₁ → H₁ →L[ℝ] H₂
  /-- Stochastic inner value estimator `(x, ζ) ↦ g(x; ζ)`. -/
  gEst : H₁ → Ζ → H₂
  /-- Stochastic inner Fréchet derivative estimator `(x, ζ) ↦ Dg(x; ζ)`. -/
  dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)
  /-- Initial iterate `x₁` (0-indexed `x₀`). -/
  x₀ : H₁
  /-- Gradient/Jacobian average smoothness constant `L ≥ 0`. -/
  L : ℝ
  /-- Derived Lipschitz / gradient-norm second-moment bound `C ≥ 0`. -/
  C : ℝ
  /-- Oracle variance bound `σ ≥ 0`. -/
  σ : ℝ
  /-- Global lower bound `F_* ≤ inf_x f(g(x))`. -/
  FStar : ℝ
  /-- Initial suboptimality bound `Δ_F ≥ f(g(x₀)) - F_*`. -/
  ΔF : ℝ
  hL_nonneg : 0 ≤ L
  hC_nonneg : 0 ≤ C
  hσ_nonneg : 0 ≤ σ
  hFDeriv_f : ∀ y : H₂, HasFDerivAt f (innerSL ℝ (gradf y)) y
  hFDeriv_g : ∀ x : H₁, HasFDerivAt g (dg x) x
  hGradfEst_cont : ∀ ξ : Ξ, Continuous (fun y ↦ gradfEst y ξ)
  hGradfEst_meas : ∀ y : H₂, StronglyMeasurable (gradfEst y)
  hGradfEst_L2 : ∀ y : H₂, MemLp (gradfEst y) 2 μ
  hGradfEst_unbiased : ∀ y : H₂, ∫ ξ, gradfEst y ξ ∂μ = gradf y
  hGradfEst_smooth : ∀ y₁ y₂ : H₂,
    ∫ ξ, ‖gradfEst y₁ ξ - gradfEst y₂ ξ‖ ^ 2 ∂μ ≤ L ^ 2 * ‖y₁ - y₂‖ ^ 2
  hGradfEst_sq : ∀ y : H₂, ∫ ξ, ‖gradfEst y ξ‖ ^ 2 ∂μ ≤ C ^ 2
  hGradfEst_var : ∀ y : H₂, ∫ ξ, ‖gradfEst y ξ - gradf y‖ ^ 2 ∂μ ≤ σ ^ 2
  hGEst_cont : ∀ ζ : Ζ, Continuous (fun x ↦ gEst x ζ)
  hGEst_meas : ∀ x : H₁, StronglyMeasurable (gEst x)
  hGEst_L2 : ∀ x : H₁, MemLp (gEst x) 2 ν
  hGEst_unbiased : ∀ x : H₁, ∫ ζ, gEst x ζ ∂ν = g x
  hGEst_lip : ∀ x₁ x₂ : H₁, ∫ ζ, ‖gEst x₁ ζ - gEst x₂ ζ‖ ^ 2 ∂ν ≤ C ^ 2 * ‖x₁ - x₂‖ ^ 2
  hGEst_var : ∀ x : H₁, ∫ ζ, ‖gEst x ζ - g x‖ ^ 2 ∂ν ≤ σ ^ 2
  hDgEst_cont : ∀ ζ : Ζ, Continuous (fun x ↦ dgEst x ζ)
  hDgEst_meas : ∀ x : H₁, StronglyMeasurable (dgEst x)
  hDgEst_L2 : ∀ x : H₁, MemLp (dgEst x) 2 ν
  hDgEst_unbiased : ∀ x : H₁, ∫ ζ, dgEst x ζ ∂ν = dg x
  hDgEst_smooth : ∀ x₁ x₂ : H₁,
    ∫ ζ, ‖dgEst x₁ ζ - dgEst x₂ ζ‖ ^ 2 ∂ν ≤ L ^ 2 * ‖x₁ - x₂‖ ^ 2
  hDgEst_sq : ∀ x : H₁, ∫ ζ, ‖dgEst x ζ‖ ^ 2 ∂ν ≤ C ^ 2
  hDgEst_var : ∀ x : H₁, ∫ ζ, ‖dgEst x ζ - dg x‖ ^ 2 ∂ν ≤ σ ^ 2
  hF_lower : ∀ x : H₁, FStar ≤ f (g x)
  hInit_gap : f (g x₀) - FStar ≤ ΔF

/-- Exact compositional gradient `(dg x).adjoint (gradf (g x))` of `f ∘ g` at `x`. -/
def compositionalGrad {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (dg : H₁ → H₁ →L[ℝ] H₂) (gradf : H₂ → H₂) (g : H₁ → H₂) (x : H₁) : H₁ :=
  (dg x).adjoint (gradf (g x))

/-- Definitional unfolding of `compositionalGrad`. -/
theorem compositionalGrad_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (dg : H₁ → H₁ →L[ℝ] H₂) (gradf : H₂ → H₂) (g : H₁ → H₂) (x : H₁) :
    compositionalGrad dg gradf g x = (dg x).adjoint (gradf (g x)) := rfl

section DeterministicProps

variable {H₁ H₂ Ξ Ζ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [MeasurableSpace H₁] [BorelSpace H₁] [SecondCountableTopology H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [MeasurableSpace H₂] [BorelSpace H₂] [SecondCountableTopology H₂]
  [MeasurableSpace Ξ] [MeasurableSpace Ζ]
  {μ : Measure Ξ} {ν : Measure Ζ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma norm_integral_le_of_integral_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Ω → E} {v : E} {R : ℝ} (hF : MemLp F 2 P)
    (hmean : ∫ ω, F ω ∂P = v) (hR : 0 ≤ R) (hsq : ∫ ω, ‖F ω‖ ^ 2 ∂P ≤ R ^ 2) :
    ‖v‖ ≤ R := by
  have hnorm : ‖v‖ ≤ ∫ ω, ‖F ω‖ ∂P := hmean ▸ norm_integral_le_integral_norm _
  have hsq_int : Integrable (fun ω ↦ ‖F ω‖ ^ 2) P := hF.integrable_norm_pow (by norm_num)
  have hjen := (ProbabilityTheory.integrable_and_integral_sqrt_le_sqrt_integral
    (Eventually.of_forall fun ω ↦ sq_nonneg ‖F ω‖) hsq_int).2
  have hsqrt_eq : (fun ω ↦ Real.sqrt (‖F ω‖ ^ 2)) = fun ω ↦ ‖F ω‖ := by
    ext ω; exact Real.sqrt_sq (norm_nonneg _)
  rw [hsqrt_eq] at hjen
  have hsqrt_bd : Real.sqrt (∫ ω, ‖F ω‖ ^ 2 ∂P) ≤ R := by
    simpa [Real.sqrt_sq hR] using Real.sqrt_le_sqrt hsq
  exact hnorm.trans (hjen.trans hsqrt_bd)

/-- Nonnegativity of `prob.ΔF` from the global lower bound `prob.FStar ≤ f (g x₀)`. -/
theorem CompositionalStormProblem.ΔF_nonneg
    (prob : CompositionalStormProblem H₁ H₂ Ξ Ζ μ ν) : 0 ≤ prob.ΔF :=
  le_trans (sub_nonneg.2 (prob.hF_lower prob.x₀)) prob.hInit_gap

/-- Deterministic norm bound `‖prob.gradf y‖ ≤ prob.C` derived from `prob.hF_lip` and
`prob.hFDeriv_f`. -/
theorem CompositionalStormProblem.norm_gradf_le
    (prob : CompositionalStormProblem H₁ H₂ Ξ Ζ μ ν) (y : H₂) :
    ‖prob.gradf y‖ ≤ prob.C := by
  have hclm := (prob.hFDeriv_f y).le_of_lip' prob.hC_nonneg (Eventually.of_forall fun y' ↦ by
    simpa only [Real.norm_eq_abs] using prob.hF_lip y' y)
  simpa only [innerSL_apply_norm] using hclm

/-- Deterministic `C`-Lipschitz bound for `prob.g` derived from `hGEst_lip` and unbiasedness. -/
theorem CompositionalStormProblem.norm_g_sub_le
    (prob : CompositionalStormProblem H₁ H₂ Ξ Ζ μ ν) (x₁ x₂ : H₁) :
    ‖prob.g x₁ - prob.g x₂‖ ≤ prob.C * ‖x₁ - x₂‖ :=
  norm_integral_le_of_integral_sq_le
    (F := fun ζ ↦ prob.gEst x₁ ζ - prob.gEst x₂ ζ)
    ((prob.hGEst_L2 x₁).sub (prob.hGEst_L2 x₂))
    (by
      rw [integral_sub ((prob.hGEst_L2 x₁).integrable one_le_two)
        ((prob.hGEst_L2 x₂).integrable one_le_two),
        prob.hGEst_unbiased, prob.hGEst_unbiased])
    (mul_nonneg prob.hC_nonneg (norm_nonneg _))
    ((prob.hGEst_lip x₁ x₂).trans_eq (by ring))

/-- Deterministic operator norm bound `‖prob.dg x‖ ≤ prob.C` derived from `norm_g_sub_le` and
`prob.hFDeriv_g`. -/
theorem CompositionalStormProblem.norm_dg_le
    (prob : CompositionalStormProblem H₁ H₂ Ξ Ζ μ ν) (x : H₁) :
    ‖prob.dg x‖ ≤ prob.C :=
  (prob.hFDeriv_g x).le_of_lip' prob.hC_nonneg
    (Eventually.of_forall fun x' ↦ prob.norm_g_sub_le x' x)

/-- Deterministic `L`-Lipschitz bound for `prob.gradf`. -/
theorem CompositionalStormProblem.norm_gradf_sub_le
    (prob : CompositionalStormProblem H₁ H₂ Ξ Ζ μ ν) (y₁ y₂ : H₂) :
    ‖prob.gradf y₁ - prob.gradf y₂‖ ≤ prob.L * ‖y₁ - y₂‖ :=
  norm_integral_le_of_integral_sq_le
    (F := fun ξ ↦ prob.gradfEst y₁ ξ - prob.gradfEst y₂ ξ)
    ((prob.hGradfEst_L2 y₁).sub (prob.hGradfEst_L2 y₂))
    (by
      rw [integral_sub ((prob.hGradfEst_L2 y₁).integrable one_le_two)
        ((prob.hGradfEst_L2 y₂).integrable one_le_two),
        prob.hGradfEst_unbiased, prob.hGradfEst_unbiased])
    (mul_nonneg prob.hL_nonneg (norm_nonneg _))
    ((prob.hGradfEst_smooth y₁ y₂).trans_eq (by ring))

/-- Deterministic `L`-Lipschitz bound for `prob.dg`. -/
theorem CompositionalStormProblem.norm_dg_sub_le
    (prob : CompositionalStormProblem H₁ H₂ Ξ Ζ μ ν) (x₁ x₂ : H₁) :
    ‖prob.dg x₁ - prob.dg x₂‖ ≤ prob.L * ‖x₁ - x₂‖ :=
  norm_integral_le_of_integral_sq_le
    (F := fun ζ ↦ prob.dgEst x₁ ζ - prob.dgEst x₂ ζ)
    ((prob.hDgEst_L2 x₁).sub (prob.hDgEst_L2 x₂))
    (by
      rw [integral_sub ((prob.hDgEst_L2 x₁).integrable one_le_two)
        ((prob.hDgEst_L2 x₂).integrable one_le_two),
        prob.hDgEst_unbiased, prob.hDgEst_unbiased])
    (mul_nonneg prob.hL_nonneg (norm_nonneg _))
    ((prob.hDgEst_smooth x₁ x₂).trans_eq (by ring))

/-- Derived deterministic `(L * C ^ 2 + C * L)`-smoothness of `prob.f ∘ prob.g` with gradient
`compositionalGrad prob.dg prob.gradf prob.g`. -/
theorem CompositionalStormProblem.hasLipschitzGrad
    (prob : CompositionalStormProblem H₁ H₂ Ξ Ζ μ ν) :
    TauCeti.HasLipschitzGrad (prob.L * prob.C ^ 2 + prob.C * prob.L)
      (prob.f ∘ prob.g) (compositionalGrad prob.dg prob.gradf prob.g) := by
  refine ⟨by positivity [prob.hL_nonneg, prob.hC_nonneg], fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · have hcomp := HasFDerivAt.comp x (prob.hFDeriv_f (prob.g x)) (prob.hFDeriv_g x)
    have hclm : ((innerSL ℝ (prob.gradf (prob.g x))).comp (prob.dg x)) =
        innerSL ℝ (compositionalGrad prob.dg prob.gradf prob.g x) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, compositionalGrad_def]
      exact (ContinuousLinearMap.adjoint_inner_left (prob.dg x) v (prob.gradf (prob.g x))).symm
    exact hclm ▸ hcomp
  · have hsplit : compositionalGrad prob.dg prob.gradf prob.g x₁ -
        compositionalGrad prob.dg prob.gradf prob.g x₂ =
        (prob.dg x₁).adjoint (prob.gradf (prob.g x₁) - prob.gradf (prob.g x₂)) +
        (prob.dg x₁ - prob.dg x₂).adjoint (prob.gradf (prob.g x₂)) := by
      simp only [compositionalGrad_def, map_sub, sub_apply]
      abel
    rw [hsplit]
    have h1 : ‖(prob.dg x₁).adjoint (prob.gradf (prob.g x₁) - prob.gradf (prob.g x₂))‖ ≤
        prob.C * (prob.L * (prob.C * ‖x₁ - x₂‖)) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul (prob.norm_dg_le x₁) ((prob.norm_gradf_sub_le _ _).trans
        (mul_le_mul_of_nonneg_left (prob.norm_g_sub_le x₁ x₂) prob.hL_nonneg))
        (norm_nonneg _) prob.hC_nonneg
    have h2 : ‖(prob.dg x₁ - prob.dg x₂).adjoint (prob.gradf (prob.g x₂))‖ ≤
        (prob.L * ‖x₁ - x₂‖) * prob.C := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul (prob.norm_dg_sub_le x₁ x₂) (prob.norm_gradf_le _)
        (norm_nonneg _) (mul_nonneg prob.hL_nonneg (norm_nonneg _))
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma integral_est_sq_le_two_mul {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    {F : Ω → E} {v : E} {C σ : ℝ} (hF : MemLp F 2 P)
    (hvar : ∫ ω, ‖F ω - v‖ ^ 2 ∂P ≤ σ ^ 2) (hv : ‖v‖ ≤ C) :
    ∫ ω, ‖F ω‖ ^ 2 ∂P ≤ 2 * C ^ 2 + 2 * σ ^ 2 := by
  have hpt : ∀ ω, ‖F ω‖ ^ 2 ≤ 2 * ‖F ω - v‖ ^ 2 + 2 * C ^ 2 := fun ω ↦ by
    have htri : ‖F ω‖ ≤ ‖F ω - v‖ + ‖v‖ := by
      simpa only [sub_add_cancel] using norm_add_le (F ω - v) v
    have htriC : ‖F ω‖ ≤ ‖F ω - v‖ + C := by linarith
    have hsq1 : ‖F ω‖ ^ 2 ≤ (‖F ω - v‖ + C) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htriC 2
    nlinarith [sq_nonneg (‖F ω - v‖ - C)]
  have hv_int : Integrable (fun ω ↦ ‖F ω - v‖ ^ 2) P :=
    (hF.sub (memLp_const v)).integrable_norm_pow (by norm_num)
  have hint := integral_mono (hF.integrable_norm_pow (by norm_num))
    ((hv_int.const_mul 2).add (integrable_const (2 * C ^ 2))) hpt
  have hadd := integral_add (hv_int.const_mul 2) (integrable_const (2 * C ^ 2))
  dsimp only [Pi.add_apply] at hint hadd
  rw [hadd, integral_const_mul, integral_const, probReal_univ, one_smul] at hint
  linarith

/-- Derived second-moment bound `∫ ‖gradfEst y ξ‖² ≤ 2 C² + 2 σ²` from `hF_lip` and
`hGradfEst_var`. -/
theorem CompositionalStormProblem.integral_gradfEst_sq_le
    (prob : CompositionalStormProblem H₁ H₂ Ξ Ζ μ ν) (y : H₂) :
    ∫ ξ, ‖prob.gradfEst y ξ‖ ^ 2 ∂μ ≤ 2 * prob.C ^ 2 + 2 * prob.σ ^ 2 :=
  integral_est_sq_le_two_mul (prob.hGradfEst_L2 y) (prob.hGradfEst_var y)
    (prob.norm_gradf_le y)

/-- Derived second-moment bound `∫ ‖dgEst x ζ‖² ≤ 2 C² + 2 σ²` from `hGEst_lip` and
`hDgEst_var`. -/
theorem CompositionalStormProblem.integral_dgEst_sq_le
    (prob : CompositionalStormProblem H₁ H₂ Ξ Ζ μ ν) (x : H₁) :
    ∫ ζ, ‖prob.dgEst x ζ‖ ^ 2 ∂ν ≤ 2 * prob.C ^ 2 + 2 * prob.σ ^ 2 :=
  integral_est_sq_le_two_mul (prob.hDgEst_L2 x) (prob.hDgEst_var x)
    (prob.norm_dg_le x)

/-- Bridge from literal Assumptions 4–6 (`CompositionalStormProblem`) to
`CompositionalStormMomentProblem` with derived effective second-moment constant
`√(2 * C ^ 2 + 2 * σ ^ 2)`. -/
def CompositionalStormProblem.toMomentProblem
    (prob : CompositionalStormProblem H₁ H₂ Ξ Ζ μ ν) :
    CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν where
  f := prob.f
  gradf := prob.gradf
  gradfEst := prob.gradfEst
  g := prob.g
  dg := prob.dg
  gEst := prob.gEst
  dgEst := prob.dgEst
  x₀ := prob.x₀
  L := prob.L
  C := Real.sqrt (2 * prob.C ^ 2 + 2 * prob.σ ^ 2)
  σ := prob.σ
  FStar := prob.FStar
  ΔF := prob.ΔF
  hL_nonneg := prob.hL_nonneg
  hC_nonneg := Real.sqrt_nonneg _
  hσ_nonneg := prob.hσ_nonneg
  hFDeriv_f := prob.hFDeriv_f
  hFDeriv_g := prob.hFDeriv_g
  hGradfEst_cont := prob.hGradfEst_cont
  hGradfEst_meas := prob.hGradfEst_meas
  hGradfEst_L2 := prob.hGradfEst_L2
  hGradfEst_unbiased := prob.hGradfEst_unbiased
  hGradfEst_smooth := prob.hGradfEst_smooth
  hGradfEst_sq y := (prob.integral_gradfEst_sq_le y).trans_eq
    (Real.sq_sqrt (by positivity)).symm
  hGradfEst_var := prob.hGradfEst_var
  hGEst_cont := prob.hGEst_cont
  hGEst_meas := prob.hGEst_meas
  hGEst_L2 := prob.hGEst_L2
  hGEst_unbiased := prob.hGEst_unbiased
  hGEst_lip x₁ x₂ := (prob.hGEst_lip x₁ x₂).trans (mul_le_mul_of_nonneg_right
    (by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg prob.C, sq_nonneg prob.σ])
    (sq_nonneg _))
  hGEst_var := prob.hGEst_var
  hDgEst_cont := prob.hDgEst_cont
  hDgEst_meas := prob.hDgEst_meas
  hDgEst_L2 := prob.hDgEst_L2
  hDgEst_unbiased := prob.hDgEst_unbiased
  hDgEst_smooth := prob.hDgEst_smooth
  hDgEst_sq x := (prob.integral_dgEst_sq_le x).trans_eq
    (Real.sq_sqrt (by positivity)).symm
  hDgEst_var := prob.hDgEst_var
  hF_lower := prob.hF_lower
  hInit_gap := prob.hInit_gap

/-- Nonnegativity of `prob.ΔF` from the global lower bound `prob.FStar ≤ f (g x₀)`. -/
theorem CompositionalStormMomentProblem.ΔF_nonneg
    (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) : 0 ≤ prob.ΔF :=
  le_trans (sub_nonneg.2 (prob.hF_lower prob.x₀)) prob.hInit_gap

/-- Deterministic norm bound `‖prob.gradf y‖ ≤ prob.C` derived from unbiasedness and `L²`. -/
theorem CompositionalStormMomentProblem.norm_gradf_le
    (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) (y : H₂) :
    ‖prob.gradf y‖ ≤ prob.C :=
  norm_integral_le_of_integral_sq_le (prob.hGradfEst_L2 y) (prob.hGradfEst_unbiased y)
    prob.hC_nonneg (prob.hGradfEst_sq y)

/-- Deterministic operator norm bound `‖prob.dg x‖ ≤ prob.C`. -/
theorem CompositionalStormMomentProblem.norm_dg_le
    (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) (x : H₁) :
    ‖prob.dg x‖ ≤ prob.C :=
  norm_integral_le_of_integral_sq_le (prob.hDgEst_L2 x) (prob.hDgEst_unbiased x)
    prob.hC_nonneg (prob.hDgEst_sq x)

/-- Deterministic `L`-Lipschitz bound for `prob.gradf`. -/
theorem CompositionalStormMomentProblem.norm_gradf_sub_le
    (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) (y₁ y₂ : H₂) :
    ‖prob.gradf y₁ - prob.gradf y₂‖ ≤ prob.L * ‖y₁ - y₂‖ :=
  norm_integral_le_of_integral_sq_le
    (F := fun ξ ↦ prob.gradfEst y₁ ξ - prob.gradfEst y₂ ξ)
    ((prob.hGradfEst_L2 y₁).sub (prob.hGradfEst_L2 y₂))
    (by
      rw [integral_sub ((prob.hGradfEst_L2 y₁).integrable one_le_two)
        ((prob.hGradfEst_L2 y₂).integrable one_le_two),
        prob.hGradfEst_unbiased, prob.hGradfEst_unbiased])
    (mul_nonneg prob.hL_nonneg (norm_nonneg _))
    ((prob.hGradfEst_smooth y₁ y₂).trans_eq (by ring))

/-- Deterministic `L`-Lipschitz bound for `prob.dg`. -/
theorem CompositionalStormMomentProblem.norm_dg_sub_le
    (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) (x₁ x₂ : H₁) :
    ‖prob.dg x₁ - prob.dg x₂‖ ≤ prob.L * ‖x₁ - x₂‖ :=
  norm_integral_le_of_integral_sq_le
    (F := fun ζ ↦ prob.dgEst x₁ ζ - prob.dgEst x₂ ζ)
    ((prob.hDgEst_L2 x₁).sub (prob.hDgEst_L2 x₂))
    (by
      rw [integral_sub ((prob.hDgEst_L2 x₁).integrable one_le_two)
        ((prob.hDgEst_L2 x₂).integrable one_le_two),
        prob.hDgEst_unbiased, prob.hDgEst_unbiased])
    (mul_nonneg prob.hL_nonneg (norm_nonneg _))
    ((prob.hDgEst_smooth x₁ x₂).trans_eq (by ring))

/-- Deterministic `C`-Lipschitz bound for `prob.g`. -/
theorem CompositionalStormMomentProblem.norm_g_sub_le
    (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) (x₁ x₂ : H₁) :
    ‖prob.g x₁ - prob.g x₂‖ ≤ prob.C * ‖x₁ - x₂‖ :=
  norm_integral_le_of_integral_sq_le
    (F := fun ζ ↦ prob.gEst x₁ ζ - prob.gEst x₂ ζ)
    ((prob.hGEst_L2 x₁).sub (prob.hGEst_L2 x₂))
    (by
      rw [integral_sub ((prob.hGEst_L2 x₁).integrable one_le_two)
        ((prob.hGEst_L2 x₂).integrable one_le_two),
        prob.hGEst_unbiased, prob.hGEst_unbiased])
    (mul_nonneg prob.hC_nonneg (norm_nonneg _))
    ((prob.hGEst_lip x₁ x₂).trans_eq (by ring))

/-- Continuity of `prob.gradf`. -/
theorem CompositionalStormMomentProblem.continuous_gradf
    (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) : Continuous prob.gradf :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal prob.L) fun y₁ y₂ ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal prob.L prob.hL_nonneg] using
      prob.norm_gradf_sub_le y₁ y₂).continuous

/-- Continuity of `prob.dg`. -/
theorem CompositionalStormMomentProblem.continuous_dg
    (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) : Continuous prob.dg :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal prob.L) fun x₁ x₂ ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal prob.L prob.hL_nonneg] using
      prob.norm_dg_sub_le x₁ x₂).continuous

/-- Continuity of `prob.g`. -/
theorem CompositionalStormMomentProblem.continuous_g
    (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) : Continuous prob.g :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal prob.C) fun x₁ x₂ ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal prob.C prob.hC_nonneg] using
      prob.norm_g_sub_le x₁ x₂).continuous

/-- Derived deterministic `(L * C ^ 2 + C * L)`-smoothness of `prob.f ∘ prob.g` with gradient
`compositionalGrad prob.dg prob.gradf prob.g`. -/
theorem CompositionalStormMomentProblem.hasLipschitzGrad
    (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) :
    TauCeti.HasLipschitzGrad (prob.L * prob.C ^ 2 + prob.C * prob.L)
      (prob.f ∘ prob.g) (compositionalGrad prob.dg prob.gradf prob.g) := by
  refine ⟨by positivity [prob.hL_nonneg, prob.hC_nonneg], fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · have hcomp := HasFDerivAt.comp x (prob.hFDeriv_f (prob.g x)) (prob.hFDeriv_g x)
    have hclm : ((innerSL ℝ (prob.gradf (prob.g x))).comp (prob.dg x)) =
        innerSL ℝ (compositionalGrad prob.dg prob.gradf prob.g x) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, compositionalGrad_def]
      exact (ContinuousLinearMap.adjoint_inner_left (prob.dg x) v (prob.gradf (prob.g x))).symm
    exact hclm ▸ hcomp
  · have hsplit : compositionalGrad prob.dg prob.gradf prob.g x₁ -
        compositionalGrad prob.dg prob.gradf prob.g x₂ =
        (prob.dg x₁).adjoint (prob.gradf (prob.g x₁) - prob.gradf (prob.g x₂)) +
        (prob.dg x₁ - prob.dg x₂).adjoint (prob.gradf (prob.g x₂)) := by
      simp only [compositionalGrad_def, map_sub, sub_apply]
      abel
    rw [hsplit]
    have h1 : ‖(prob.dg x₁).adjoint (prob.gradf (prob.g x₁) - prob.gradf (prob.g x₂))‖ ≤
        prob.C * (prob.L * (prob.C * ‖x₁ - x₂‖)) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul (prob.norm_dg_le x₁) ((prob.norm_gradf_sub_le _ _).trans
        (mul_le_mul_of_nonneg_left (prob.norm_g_sub_le x₁ x₂) prob.hL_nonneg))
        (norm_nonneg _) prob.hC_nonneg
    have h2 : ‖(prob.dg x₁ - prob.dg x₂).adjoint (prob.gradf (prob.g x₂))‖ ≤
        (prob.L * ‖x₁ - x₂‖) * prob.C := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul (prob.norm_dg_sub_le x₁ x₂) (prob.norm_gradf_le _)
        (norm_nonneg _) (mul_nonneg prob.hL_nonneg (norm_nonneg _))
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Continuity of `compositionalGrad prob.dg prob.gradf prob.g`. -/
theorem CompositionalStormMomentProblem.continuous_compositionalGrad
    (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) :
    Continuous (compositionalGrad prob.dg prob.gradf prob.g) :=
  prob.hasLipschitzGrad.continuous_grad

end DeterministicProps

end ProblemFormulation

/-! ### 2. Repaired independent-`ζ` Compositional STORM (`alg:storm_cp`) -/

section AlgorithmDef

variable {H₁ H₂ Ξ Ζ Ω : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Recursive state tuple `(x_t, u_t, v_{0..t})` supporting structural recursion on `t : ℕ` for
repaired independent-`ζ` Compositional STORM (`alg:storm_cp`). -/
def compositionalStormState (x₀ : H₁) (gEst : H₁ → Ζ → H₂)
    (dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)) (gradfEst : H₂ → Ξ → H₂) (T : ℕ) (α : ℝ)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) : ℕ → Ω → H₁ × H₂ × (ℕ → H₁)
  | 0, ω =>
    let u₀ := (adaStormB₀ T : ℝ)⁻¹ • ∑ i : Fin (adaStormB₀ T), gEst x₀ (ζ_u0 i ω)
    let v₀ := (adaStormB₀ T : ℝ)⁻¹ •
      ∑ i : Fin (adaStormB₀ T), (dgEst x₀ (ζ_v0 i ω)).adjoint (gradfEst u₀ (ξ₀ i ω))
    (x₀, u₀, fun _ ↦ v₀)
  | k + 1, ω =>
    let st := compositionalStormState x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k ω
    let xk := st.1
    let uk := st.2.1
    let vh := st.2.2
    let vk := vh k
    let ηk := Optimization.adaptiveClippedStep (adaStormM T) α (fun i ↦ ‖vh i‖ ^ 2) k
    let xk1 := xk - ηk • vk
    let β := adaStormBeta T
    let u_next := (1 - β) • uk + gEst xk1 (ζ_u k ω) - (1 - β) • gEst xk (ζ_u k ω)
    let v_next := (1 - β) • vk + (dgEst xk1 (ζ_v k ω)).adjoint (gradfEst u_next (ξ k ω)) -
      (1 - β) • (dgEst xk (ζ_v k ω)).adjoint (gradfEst uk (ξ k ω))
    (xk1, u_next, fun i ↦ if i ≤ k then vh i else v_next)

/-- Compositional STORM iterate sequence `x_t`. -/
def compositionalStormX (x₀ : H₁) (gEst : H₁ → Ζ → H₂)
    (dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)) (gradfEst : H₂ → Ξ → H₂) (T : ℕ) (α : ℝ)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) (t : ℕ) (ω : Ω) : H₁ :=
  (compositionalStormState x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω).1

/-- Compositional STORM inner-function estimator sequence `u_t`. -/
def compositionalStormU (x₀ : H₁) (gEst : H₁ → Ζ → H₂)
    (dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)) (gradfEst : H₂ → Ξ → H₂) (T : ℕ) (α : ℝ)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) (t : ℕ) (ω : Ω) : H₂ :=
  (compositionalStormState x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω).2.1

/-- Compositional STORM gradient estimator sequence `v_t`. -/
def compositionalStormV (x₀ : H₁) (gEst : H₁ → Ζ → H₂)
    (dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)) (gradfEst : H₂ → Ξ → H₂) (T : ℕ) (α : ℝ)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) (t : ℕ) (ω : Ω) : H₁ :=
  (compositionalStormState x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω).2.2 t

/-- Compositional STORM adaptive clipped learning rate sequence `η_t`. -/
def compositionalStormEta (x₀ : H₁) (gEst : H₁ → Ζ → H₂)
    (dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)) (gradfEst : H₂ → Ξ → H₂) (T : ℕ) (α : ℝ)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) (t : ℕ) (ω : Ω) : ℝ :=
  Optimization.adaptiveClippedStep (adaStormM T) α
    (fun i ↦ ‖compositionalStormV x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v i ω‖ ^ 2) t

private lemma compositionalStormState_snd_eq_V (x₀ : H₁) (gEst : H₁ → Ζ → H₂)
    (dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)) (gradfEst : H₂ → Ξ → H₂) (T : ℕ) (α : ℝ)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) (ω : Ω) :
    ∀ t i : ℕ, i ≤ t →
      (compositionalStormState x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω).2.2 i =
        compositionalStormV x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v i ω := by
  intro t; induction t with
  | zero => intro i hi; obtain rfl := Nat.eq_zero_of_le_zero hi; rfl
  | succ k ih =>
    intro i hi; rcases eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have hk : i ≤ k := Nat.lt_succ_iff.1 hlt
      simp only [compositionalStormState, hk, ↓reduceIte]; exact ih i hk

private lemma compositionalStormState_eta_eq (x₀ : H₁) (gEst : H₁ → Ζ → H₂)
    (dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)) (gradfEst : H₂ → Ξ → H₂) (T : ℕ) (α : ℝ)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) (k : ℕ) (ω : Ω) :
    Optimization.adaptiveClippedStep (adaStormM T) α
        (fun i ↦ ‖(compositionalStormState x₀ gEst dgEst gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k ω).2.2 i‖ ^ 2) k =
      compositionalStormEta x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k ω := by
  rw [compositionalStormEta, Optimization.adaptiveClippedStep_def,
    Optimization.adaptiveClippedStep_def]
  have hsum : ∑ i ∈ Finset.range (k + 1),
        ‖(compositionalStormState x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v k ω).2.2
          i‖ ^ 2 =
      ∑ i ∈ Finset.range (k + 1),
        ‖compositionalStormV x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v i ω‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [compositionalStormState_snd_eq_V x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v ω
        k i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  rw [hsum]

/-- Definitional unfolding of `compositionalStormEta`. -/
theorem compositionalStormEta_def (x₀ : H₁) (gEst : H₁ → Ζ → H₂)
    (dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)) (gradfEst : H₂ → Ξ → H₂) (T : ℕ) (α : ℝ)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) (t : ℕ) (ω : Ω) :
    compositionalStormEta x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω =
      Optimization.adaptiveClippedStep (adaStormM T) α
        (fun i ↦ ‖compositionalStormV x₀ gEst dgEst gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v i ω‖ ^ 2) t := rfl

/-- Initial Compositional STORM iterate `x_0 = x₀`. -/
@[simp, grind =]
theorem compositionalStormX_zero (x₀ : H₁) (gEst : H₁ → Ζ → H₂)
    (dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)) (gradfEst : H₂ → Ξ → H₂) (T : ℕ) (α : ℝ)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) (ω : Ω) :
    compositionalStormX x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v 0 ω = x₀ := rfl

/-- One-step Compositional STORM iterate update `x_{t+1} = x_t - η_t • v_t`. -/
theorem compositionalStormX_succ (x₀ : H₁) (gEst : H₁ → Ζ → H₂)
    (dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)) (gradfEst : H₂ → Ξ → H₂) (T : ℕ) (α : ℝ)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) (t : ℕ) (ω : Ω) :
    compositionalStormX x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω =
      compositionalStormX x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω -
        compositionalStormEta x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω •
          compositionalStormV x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω := by
  change (compositionalStormState x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω).1 =
    _
  dsimp only [compositionalStormState]; rw [compositionalStormState_eta_eq]; rfl

/-- Initial Compositional STORM inner estimator `u_0`. -/
@[simp, grind =]
theorem compositionalStormU_zero (x₀ : H₁) (gEst : H₁ → Ζ → H₂)
    (dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)) (gradfEst : H₂ → Ξ → H₂) (T : ℕ) (α : ℝ)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) (ω : Ω) :
    compositionalStormU x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v 0 ω =
      (adaStormB₀ T : ℝ)⁻¹ • ∑ i : Fin (adaStormB₀ T), gEst x₀ (ζ_u0 i ω) := rfl

/-- One-step Compositional STORM inner estimator update `u_{t+1}` (eq. `CP-u`). -/
theorem compositionalStormU_succ (x₀ : H₁) (gEst : H₁ → Ζ → H₂)
    (dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)) (gradfEst : H₂ → Ξ → H₂) (T : ℕ) (α : ℝ)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) (t : ℕ) (ω : Ω) :
    compositionalStormU x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω =
      (1 - adaStormBeta T) •
          compositionalStormU x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω +
        gEst (compositionalStormX x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω)
          (ζ_u t ω) -
        (1 - adaStormBeta T) •
          gEst (compositionalStormX x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω)
            (ζ_u t ω) := by
  change (compositionalStormState x₀ gEst dgEst gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω).2.1 = _
  dsimp only [compositionalStormState]
  rw [compositionalStormX_succ, compositionalStormState_eta_eq]; rfl

/-- Initial Compositional STORM mini-batch gradient estimator `v_0`. -/
@[simp, grind =]
theorem compositionalStormV_zero (x₀ : H₁) (gEst : H₁ → Ζ → H₂)
    (dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)) (gradfEst : H₂ → Ξ → H₂) (T : ℕ) (α : ℝ)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) (ω : Ω) :
    compositionalStormV x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v 0 ω =
      (adaStormB₀ T : ℝ)⁻¹ • ∑ i : Fin (adaStormB₀ T), (dgEst x₀ (ζ_v0 i ω)).adjoint
        (gradfEst (compositionalStormU x₀ gEst dgEst gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v 0 ω) (ξ₀ i ω)) := rfl

/-- One-step Compositional STORM gradient estimator update `v_{t+1}` (eq. `CP-v`). -/
theorem compositionalStormV_succ (x₀ : H₁) (gEst : H₁ → Ζ → H₂)
    (dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)) (gradfEst : H₂ → Ξ → H₂) (T : ℕ) (α : ℝ)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) (t : ℕ) (ω : Ω) :
    compositionalStormV x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω =
      (1 - adaStormBeta T) •
          compositionalStormV x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω +
        (dgEst (compositionalStormX x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω)
          (ζ_v t ω)).adjoint
          (gradfEst (compositionalStormU x₀ gEst dgEst gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω) (ξ t ω)) -
        (1 - adaStormBeta T) •
          (dgEst (compositionalStormX x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω)
            (ζ_v t ω)).adjoint
            (gradfEst (compositionalStormU x₀ gEst dgEst gradfEst
              T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) (ξ t ω)) := by
  change (compositionalStormState x₀ gEst dgEst gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v (t + 1) ω).2.2 (t + 1) = _
  dsimp only [compositionalStormState]; simp only [Nat.not_succ_le_self, ↓reduceIte]
  rw [compositionalStormX_succ, compositionalStormU_succ, compositionalStormX_succ,
    compositionalStormState_eta_eq]; rfl

/-- Nonnegativity of `compositionalStormEta` for `1 ≤ T`. -/
theorem compositionalStormEta_nonneg {T : ℕ} (hT : 1 ≤ T) (x₀ : H₁) (gEst : H₁ → Ζ → H₂)
    (dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)) (gradfEst : H₂ → Ξ → H₂) (α : ℝ)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) (t : ℕ) (ω : Ω) :
    0 ≤ compositionalStormEta x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω :=
  Optimization.adaptiveClippedStep_nonneg (adaStormM_pos hT).le α (fun _ ↦ sq_nonneg _) t

/-- Uniform upper envelope `η_t ≤ M⁻¹` for `compositionalStormEta`. -/
theorem compositionalStormEta_le_inv {T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα : 0 ≤ α)
    (x₀ : H₁) (gEst : H₁ → Ζ → H₂) (dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)) (gradfEst : H₂ → Ξ → H₂)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) (t : ℕ) (ω : Ω) :
    compositionalStormEta x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω ≤
      (adaStormM T)⁻¹ :=
  Optimization.adaptiveClippedStep_le_inv (adaStormM_pos hT) hα _ t

/-- Pathwise antitonicity of `compositionalStormEta` in time `t`. -/
theorem compositionalStormEta_antitone {T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα : 0 ≤ α)
    (x₀ : H₁) (gEst : H₁ → Ζ → H₂) (dgEst : H₁ → Ζ → (H₁ →L[ℝ] H₂)) (gradfEst : H₂ → Ξ → H₂)
    (ζ_u0 : Fin (adaStormB₀ T) → Ω → Ζ) (ζ_u : ℕ → Ω → Ζ)
    (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ)
    (ξ : ℕ → Ω → Ξ) (ζ_v : ℕ → Ω → Ζ) (ω : Ω) :
    Antitone (fun t ↦
      compositionalStormEta x₀ gEst dgEst gradfEst T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω) :=
  fun _ _ ht ↦
    Optimization.adaptiveClippedStep_antitone (adaStormM_pos hT) hα (fun _ ↦ sq_nonneg _) ht

end AlgorithmDef

end Papers.arxiv_2406_01959

end
