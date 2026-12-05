module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Nonparametric
   estimation of linear multiplier for processes driven by a bifractional Brownian motion",
   arXiv:2406.07889, https://arxiv.org/abs/2406.07889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied. See
   Papers/arxiv-2406.07889/README.md.
-/

public import PaperLib.Probability.StochasticIntegration.BifractionalKernel.Basic
public import PaperLib.Probability.StochasticIntegration.BifractionalWiener
public import PaperLib.Probability.StochasticProcess.BifractionalBrownian
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Process.TimeMeasure

/-!
# Core Definitions for Nonparametric Linear Multiplier Estimation under Bifractional Noise

Shared mathematical definitions, parameter classes, kernel conditions, and estimators for
nonparametric estimation of the linear multiplier `θ` in the small-noise stochastic differential
equation driven by a bifractional Brownian motion `W`:
`dX_t = θ(t) X_t dt + ε dW_t`, `X_0 = x₀`, `0 ≤ t ≤ T`.

## Main declarations

* `Papers.«arxiv-2406.07889».limitingODE`: the deterministic limiting ODE trajectory
  `x_t = x₀ exp (∫ 0..t, θ)`.
* `Papers.«arxiv-2406.07889».IsLinearBifbmSDESolution` and
  `Papers.«arxiv-2406.07889».linearBifbmSDESolution`: pathwise continuous solution predicate and
  explicit Duhamel variation-of-constants formula.
* `Papers.«arxiv-2406.07889».IsInThetaClass`, `Papers.«arxiv-2406.07889».IsInHolderThetaClass`,
  and `Papers.«arxiv-2406.07889».multiplierFlux`: Lipschitz and Hölder multiplier smoothness
  classes and the multiplier flux `J(t) = θ(t) x_t`.
* `Papers.«arxiv-2406.07889».IsCompactKernel` and `Papers.«arxiv-2406.07889».IsOrderKernel`:
  compactly supported bounded measurable smoothing kernels satisfying normalization and vanishing
  moment conditions.
* `Papers.«arxiv-2406.07889».toTimeLp`, `Papers.«arxiv-2406.07889».linearSDEStochIntegral`,
  `Papers.«arxiv-2406.07889».kernelEstimatorProd`, and
  `Papers.«arxiv-2406.07889».singularKernelVar`: $L^2((0, T])$ embedding, stochastic integral
  decomposition along solutions of the linear SDE, kernel product estimator `θ̂_t X_t`, and the
  singular asymptotic variance `σ²_{H,K}`.
* `Papers.«arxiv-2406.07889».altGoodEvent` and `Papers.«arxiv-2406.07889».altKernelEstimator`:
  lower-barrier high-probability event `A_t` and the alternative estimator `θ̃_t` for known
  `x₀ > 0`.

## Source correspondence

* `main.tex` (arXiv:2406.07889v1), Sections 3, 4, and 6:
  * Section 3 (equations (3.1)–(3.2)): `limitingODE`, `IsLinearBifbmSDESolution`,
    `linearBifbmSDESolution`.
  * Section 4 (conditions `(A₂)`–`(A₃)`, equation (4.1)): `IsInThetaClass`, `IsCompactKernel`,
    `IsOrderKernel`, `kernelEstimatorProd`, `singularKernelVar`.
  * Section 6: `IsInHolderThetaClass`, `altGoodEvent`, `altKernelEstimator`.

## Formalization notes

* For `IsInThetaClass 0 L L₁`, condition `(A₁)` in Theorem 4.1 is formalized with the uniform
  Lipschitz bound implied by the `k = 0` convention of Section 4.
* For `singularKernelVar`, the asymptotic variance in Theorem 4.3 retains solely the singular
  Riesz component `β_{H,K} ∫∫ G(u) G(v) |u - v|^{2 H K - 2} du dv` with positive sign on
  `β_{H,K}`.
* For `altGoodEvent`, the nested path event `{ω | ∀ s ∈ [0, t], (1 / 2) x₀ exp (-L s) ≤ X_s(ω)}`
  ensures `A_T ⊆ A_s` for all `s ∈ [0, T]`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2406_07889

/-! ### Deterministic limiting ODE and linear SDE solution -/

/-- The deterministic limiting ODE trajectory `x_t = x₀ * exp (∫ 0..t, θ)` associated with
`dx_t = θ(t) x_t dt`, `x_0 = x₀`. -/
noncomputable def limitingODE (x₀ : ℝ) (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  x₀ * Real.exp (∫ s in (0 : ℝ)..t, θ s)

/-- Definitional unfolding of `limitingODE`. -/
theorem limitingODE_def (x₀ : ℝ) (θ : ℝ → ℝ) :
    limitingODE x₀ θ = fun t ↦ x₀ * Real.exp (∫ s in (0 : ℝ)..t, θ s) := by
  rfl

/-- Evaluation lemma for `limitingODE`. -/
@[simp, grind =]
theorem limitingODE_apply (x₀ : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    limitingODE x₀ θ t = x₀ * Real.exp (∫ s in (0 : ℝ)..t, θ s) := by
  rfl

/-- Initial value of `limitingODE` at `t = 0`. -/
theorem limitingODE_zero (x₀ : ℝ) (θ : ℝ → ℝ) : limitingODE x₀ θ 0 = x₀ := by
  simp [limitingODE_apply]

/-- Predicate characterizing pathwise continuous solutions `X : ℝ → Ω → ℝ` on `[0, T]` to the
linear stochastic integral equation `X_t = x₀ + ∫ 0..t, θ(s) X_s ds + ε W_t`. -/
structure IsLinearBifbmSDESolution {Ω : Type*} [MeasurableSpace Ω]
    (x₀ ε T : ℝ) (θ : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (X : ℝ → Ω → ℝ) : Prop where
  /-- Sample paths `t ↦ X t ω` are `P`-almost surely continuous on `[0, T]`. -/
  ae_continuousOn : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc 0 T)
  /-- Each coordinate `X t` (`t ∈ [0, T]`) is `P`-almost everywhere measurable. -/
  aemeasurable : ∀ t ∈ Icc 0 T, AEMeasurable (X t) P
  /-- `X` satisfies the linear integral equation driven by `W` `P`-almost surely on `[0, T]`. -/
  ae_eq_integral : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
    X t ω = x₀ + (∫ s in (0 : ℝ)..t, θ s * X s ω) + ε * W t.toNNReal ω

/-- Explicit variation-of-constants (Duhamel) formula for the linear SDE driven by `W`:
`X_t = x₀ exp (∫ 0..t, θ) + ε W_t + ε ∫ 0..t, θ(s) exp (∫ s..t, θ) W_s ds`. -/
noncomputable def linearBifbmSDESolution {Ω : Type*} (x₀ ε : ℝ) (θ : ℝ → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  limitingODE x₀ θ t + ε * W t.toNNReal ω +
    ε * ∫ s in (0 : ℝ)..t, θ s * Real.exp (∫ r in s..t, θ r) * W s.toNNReal ω

/-- Definitional unfolding of `linearBifbmSDESolution`. -/
theorem linearBifbmSDESolution_def {Ω : Type*} (x₀ ε : ℝ) (θ : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ) :
    linearBifbmSDESolution x₀ ε θ W = fun t ω ↦
      limitingODE x₀ θ t + ε * W t.toNNReal ω +
        ε * ∫ s in (0 : ℝ)..t, θ s * Real.exp (∫ r in s..t, θ r) * W s.toNNReal ω := by
  rfl

/-- Evaluation lemma for `linearBifbmSDESolution`. -/
@[simp, grind =]
theorem linearBifbmSDESolution_apply {Ω : Type*} (x₀ ε : ℝ) (θ : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ) (ω : Ω) :
    linearBifbmSDESolution x₀ ε θ W t ω =
      limitingODE x₀ θ t + ε * W t.toNNReal ω +
        ε * ∫ s in (0 : ℝ)..t, θ s * Real.exp (∫ r in s..t, θ r) * W s.toNNReal ω := by
  rfl

/-- Value of `linearBifbmSDESolution` at `t = 0`. -/
theorem linearBifbmSDESolution_zero {Ω : Type*} (x₀ ε : ℝ) (θ : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (ω : Ω) :
    linearBifbmSDESolution x₀ ε θ W 0 ω = x₀ + ε * W 0 ω := by
  simp [linearBifbmSDESolution_apply]

/-! ### Multiplier classes and multiplier flux -/

/-- The class `Θ_k(L, L₁)` of globally `L`-bounded, `k`-times differentiable functions
`θ : ℝ → ℝ` whose `k`-th derivative is globally `L₁`-Lipschitz. -/
def IsInThetaClass (k : ℕ) (L L₁ : ℝ) (θ : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, |θ t| ≤ L) ∧
    (∀ j < k, Differentiable ℝ (iteratedDeriv j θ)) ∧
    ∀ x y : ℝ, |iteratedDeriv k θ x - iteratedDeriv k θ y| ≤ L₁ * |x - y|

/-- Definitional unfolding of `IsInThetaClass`. -/
theorem isInThetaClass_def (k : ℕ) (L L₁ : ℝ) (θ : ℝ → ℝ) :
    IsInThetaClass k L L₁ θ =
      ((∀ t : ℝ, |θ t| ≤ L) ∧
        (∀ j < k, Differentiable ℝ (iteratedDeriv j θ)) ∧
        ∀ x y : ℝ, |iteratedDeriv k θ x - iteratedDeriv k θ y| ≤ L₁ * |x - y|) := by
  rfl

/-- Characterization of `IsInThetaClass`. -/
@[simp, grind =]
theorem isInThetaClass_iff (k : ℕ) (L L₁ : ℝ) (θ : ℝ → ℝ) :
    IsInThetaClass k L L₁ θ ↔
      (∀ t : ℝ, |θ t| ≤ L) ∧
        (∀ j < k, Differentiable ℝ (iteratedDeriv j θ)) ∧
        ∀ x y : ℝ, |iteratedDeriv k θ x - iteratedDeriv k θ y| ≤ L₁ * |x - y| := by
  rfl

/-- The Hölder class `Θ_{k+γ}(L, L_γ)` of globally `L`-bounded, `k`-times differentiable
functions `θ : ℝ → ℝ` whose `k`-th derivative satisfies the global `γ`-Hölder condition with
constant `Lγ`. -/
def IsInHolderThetaClass (k : ℕ) (γ L Lγ : ℝ) (θ : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, |θ t| ≤ L) ∧
    (∀ j < k, Differentiable ℝ (iteratedDeriv j θ)) ∧
    ∀ x y : ℝ, |iteratedDeriv k θ x - iteratedDeriv k θ y| ≤ Lγ * |x - y| ^ γ

/-- Definitional unfolding of `IsInHolderThetaClass`. -/
theorem isInHolderThetaClass_def (k : ℕ) (γ L Lγ : ℝ) (θ : ℝ → ℝ) :
    IsInHolderThetaClass k γ L Lγ θ =
      ((∀ t : ℝ, |θ t| ≤ L) ∧
        (∀ j < k, Differentiable ℝ (iteratedDeriv j θ)) ∧
        ∀ x y : ℝ, |iteratedDeriv k θ x - iteratedDeriv k θ y| ≤ Lγ * |x - y| ^ γ) := by
  rfl

/-- Characterization of `IsInHolderThetaClass`. -/
@[simp, grind =]
theorem isInHolderThetaClass_iff (k : ℕ) (γ L Lγ : ℝ) (θ : ℝ → ℝ) :
    IsInHolderThetaClass k γ L Lγ θ ↔
      (∀ t : ℝ, |θ t| ≤ L) ∧
        (∀ j < k, Differentiable ℝ (iteratedDeriv j θ)) ∧
        ∀ x y : ℝ, |iteratedDeriv k θ x - iteratedDeriv k θ y| ≤ Lγ * |x - y| ^ γ := by
  rfl

/-- The multiplier flux `J(t) = θ(t) x_t = θ(t) * limitingODE x₀ θ t`. -/
noncomputable def multiplierFlux (x₀ : ℝ) (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  θ t * limitingODE x₀ θ t

/-- Definitional unfolding of `multiplierFlux`. -/
theorem multiplierFlux_def (x₀ : ℝ) (θ : ℝ → ℝ) :
    multiplierFlux x₀ θ = fun t ↦ θ t * limitingODE x₀ θ t := by
  rfl

/-- Evaluation lemma for `multiplierFlux`. -/
@[simp, grind =]
theorem multiplierFlux_apply (x₀ : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    multiplierFlux x₀ θ t = θ t * limitingODE x₀ θ t := by
  rfl

/-! ### Kernel conditions and estimators -/

/-- Compactly supported, bounded, measurable smoothing kernel `G` supported in `[A, B]`
with `A < 0 < B` and satisfying condition `(A₂)`: `∫ A..B, G u = 1`. -/
def IsCompactKernel (A B : ℝ) (G : ℝ → ℝ) : Prop :=
  A < 0 ∧ 0 < B ∧ Measurable G ∧ (∃ M, ∀ u : ℝ, |G u| ≤ M) ∧
    Function.support G ⊆ Icc A B ∧ ∫ u in A..B, G u = 1

/-- Definitional unfolding of `IsCompactKernel`. -/
theorem isCompactKernel_def (A B : ℝ) (G : ℝ → ℝ) :
    IsCompactKernel A B G =
      (A < 0 ∧ 0 < B ∧ Measurable G ∧ (∃ M, ∀ u : ℝ, |G u| ≤ M) ∧
        Function.support G ⊆ Icc A B ∧ ∫ u in A..B, G u = 1) := by
  rfl

/-- Characterization of `IsCompactKernel`. -/
@[simp, grind =]
theorem isCompactKernel_iff (A B : ℝ) (G : ℝ → ℝ) :
    IsCompactKernel A B G ↔
      A < 0 ∧ 0 < B ∧ Measurable G ∧ (∃ M, ∀ u : ℝ, |G u| ≤ M) ∧
        Function.support G ⊆ Icc A B ∧ ∫ u in A..B, G u = 1 := by
  rfl

/-- Kernel of order `k` satisfying `(A₂)` and condition `(A₃)`: vanishing moments
`∫ u, u ^ j * G u = 0` for `j = 1, ..., k`. -/
def IsOrderKernel (k : ℕ) (A B : ℝ) (G : ℝ → ℝ) : Prop :=
  IsCompactKernel A B G ∧ ∀ j ∈ Finset.Icc 1 k, ∫ u : ℝ, u ^ j * G u = 0

/-- Definitional unfolding of `IsOrderKernel`. -/
theorem isOrderKernel_def (k : ℕ) (A B : ℝ) (G : ℝ → ℝ) :
    IsOrderKernel k A B G =
      (IsCompactKernel A B G ∧ ∀ j ∈ Finset.Icc 1 k, ∫ u : ℝ, u ^ j * G u = 0) := by
  rfl

/-- Characterization of `IsOrderKernel`. -/
@[simp, grind =]
theorem isOrderKernel_iff (k : ℕ) (A B : ℝ) (G : ℝ → ℝ) :
    IsOrderKernel k A B G ↔
      IsCompactKernel A B G ∧ ∀ j ∈ Finset.Icc 1 k, ∫ u : ℝ, u ^ j * G u = 0 := by
  rfl

/-- Canonical embedding of an `L²(timeMeasure T)` function `f : ℝ → ℝ` into
`Lp ℝ 2 (timeMeasure T)`, totalized to `0` if `f` fails `MemLp` membership. -/
noncomputable def toTimeLp (T : ℝ≥0) (f : ℝ → ℝ) :
    Lp ℝ 2 (timeMeasure T) := by
  classical
  exact if h : MemLp (fun s : ℝ≥0 ↦ f s) 2 (timeMeasure T) then
    h.toLp (fun s : ℝ≥0 ↦ f s)
  else 0

/-- Simplification of `toTimeLp` when `MemLp` holds. -/
theorem toTimeLp_eq_toLp {T : ℝ≥0} {f : ℝ → ℝ}
    (h : MemLp (fun s : ℝ≥0 ↦ f s) 2 (timeMeasure T)) :
    toTimeLp T f = h.toLp (fun s : ℝ≥0 ↦ f s) := by
  classical
  change (if h' : MemLp (fun s : ℝ≥0 ↦ f s) 2 (timeMeasure T) then
    h'.toLp (fun s : ℝ≥0 ↦ f s) else 0) = _
  split_ifs
  rfl

/-- Almost-everywhere evaluation of `toTimeLp` under `timeMeasure T` when `MemLp` holds. -/
theorem coeFn_toTimeLp_of_memLp {T : ℝ≥0} {f : ℝ → ℝ}
    (h : MemLp (fun s : ℝ≥0 ↦ f s) 2 (timeMeasure T)) :
    (⇑(toTimeLp T f) : ℝ≥0 → ℝ) =ᵐ[timeMeasure T] fun s : ℝ≥0 ↦ f s := by
  rw [toTimeLp_eq_toLp h]
  exact h.coeFn_toLp

/-- Stochastic integral `∫ 0..T, g(τ) dX_τ` along a solution `X` of the linear bifractional SDE
`dX_τ = θ(τ) X_τ dτ + ε dW_τ`, via the canonical drift-plus-Wiener decomposition
`∫ 0..T, g(τ) θ(τ) X_τ dτ + ε I_T(W)(g)`. -/
noncomputable def linearSDEStochIntegral {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsBifractionalBrownianMotion H K W P)
    (T ε : ℝ) (θ : ℝ → ℝ) (X : ℝ → Ω → ℝ) (g : ℝ → ℝ) (ω : Ω) : ℝ :=
  (∫ τ in (0 : ℝ)..T, g τ * (θ τ * X τ ω)) +
    ε * hW.wienerIntegralL2 T.toNNReal (toTimeLp T.toNNReal g) ω

/-- Definitional unfolding of `linearSDEStochIntegral`. -/
theorem linearSDEStochIntegral_def {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsBifractionalBrownianMotion H K W P)
    (T ε : ℝ) (θ : ℝ → ℝ) (X : ℝ → Ω → ℝ) (g : ℝ → ℝ) :
    linearSDEStochIntegral hW T ε θ X g = fun ω ↦
      (∫ τ in (0 : ℝ)..T, g τ * (θ τ * X τ ω)) +
        ε * hW.wienerIntegralL2 T.toNNReal (toTimeLp T.toNNReal g) ω := by
  rfl

/-- Evaluation lemma for `linearSDEStochIntegral`. -/
@[simp, grind =]
theorem linearSDEStochIntegral_apply {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsBifractionalBrownianMotion H K W P)
    (T ε : ℝ) (θ : ℝ → ℝ) (X : ℝ → Ω → ℝ) (g : ℝ → ℝ) (ω : Ω) :
    linearSDEStochIntegral hW T ε θ X g ω =
      (∫ τ in (0 : ℝ)..T, g τ * (θ τ * X τ ω)) +
        ε * hW.wienerIntegralL2 T.toNNReal (toTimeLp T.toNNReal g) ω := by
  rfl

/-- Kernel estimator product `θ̂_t X_t = φ⁻¹ ∫ 0..T, G ((τ - t) / φ) dX_τ` for `θ(t) x_t`. -/
noncomputable def kernelEstimatorProd {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsBifractionalBrownianMotion H K W P)
    (T : ℝ) (θ : ℝ → ℝ) (X : ℝ → Ω → ℝ) (G : ℝ → ℝ) (ε φ t : ℝ) (ω : Ω) : ℝ :=
  φ⁻¹ * linearSDEStochIntegral hW T ε θ X (fun τ ↦ G ((τ - t) / φ)) ω

/-- Definitional unfolding of `kernelEstimatorProd`. -/
theorem kernelEstimatorProd_def {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsBifractionalBrownianMotion H K W P)
    (T : ℝ) (θ : ℝ → ℝ) (X : ℝ → Ω → ℝ) (G : ℝ → ℝ) (ε φ t : ℝ) :
    kernelEstimatorProd hW T θ X G ε φ t = fun ω ↦
      φ⁻¹ * linearSDEStochIntegral hW T ε θ X (fun τ ↦ G ((τ - t) / φ)) ω := by
  rfl

/-- Evaluation lemma for `kernelEstimatorProd`. -/
@[simp, grind =]
theorem kernelEstimatorProd_apply {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsBifractionalBrownianMotion H K W P)
    (T : ℝ) (θ : ℝ → ℝ) (X : ℝ → Ω → ℝ) (G : ℝ → ℝ) (ε φ t : ℝ) (ω : Ω) :
    kernelEstimatorProd hW T θ X G ε φ t ω =
      φ⁻¹ * linearSDEStochIntegral hW T ε θ X (fun τ ↦ G ((τ - t) / φ)) ω := by
  rfl

/-- Asymptotic limiting variance `σ²_{H,K} = β_{H,K} ∫∫_{ℝ²} G(u) G(v) |u - v|^{2HK - 2} du dv`
for the scaled kernel estimator. -/
noncomputable def singularKernelVar (H K : ℝ) (G : ℝ → ℝ) : ℝ :=
  bifbmKernelBeta H K * ∫ p : ℝ × ℝ, G p.1 * G p.2 * |p.1 - p.2| ^ (2 * H * K - 2)

/-- Definitional unfolding of `singularKernelVar`. -/
theorem singularKernelVar_def (H K : ℝ) (G : ℝ → ℝ) :
    singularKernelVar H K G =
      bifbmKernelBeta H K * ∫ p : ℝ × ℝ, G p.1 * G p.2 * |p.1 - p.2| ^ (2 * H * K - 2) := by
  rfl

/-- Nested lower-barrier event `A_t = {ω | ∀ s ∈ [0, t], (1 / 2) x₀ exp (-L s) ≤ X_s(ω)}`
used in constructing the alternative estimator `θ̃_t` when `x₀ > 0`. -/
def altGoodEvent {Ω : Type*} (x₀ L t : ℝ) (X : ℝ → Ω → ℝ) : Set Ω :=
  {ω | ∀ s ∈ Icc (0 : ℝ) t, (1 / 2 : ℝ) * x₀ * Real.exp (-L * s) ≤ X s ω}

/-- Definitional unfolding of `altGoodEvent`. -/
theorem altGoodEvent_def {Ω : Type*} (x₀ L t : ℝ) (X : ℝ → Ω → ℝ) :
    altGoodEvent x₀ L t X =
      {ω | ∀ s ∈ Icc (0 : ℝ) t, (1 / 2 : ℝ) * x₀ * Real.exp (-L * s) ≤ X s ω} := by
  rfl

/-- Membership characterization for `altGoodEvent`. -/
@[simp, grind =]
theorem mem_altGoodEvent_iff {Ω : Type*} {x₀ L t : ℝ} {X : ℝ → Ω → ℝ} {ω : Ω} :
    ω ∈ altGoodEvent x₀ L t X ↔
      ∀ s ∈ Icc (0 : ℝ) t, (1 / 2 : ℝ) * x₀ * Real.exp (-L * s) ≤ X s ω := by
  rfl

/-- Alternative kernel estimator `θ̃_t` for `θ(t)` when `x₀ > 0`, defined on the event
`A = altGoodEvent x₀ L T X` by
`I(A) * φ⁻¹ * (∫ 0..T, G ((t - s) / φ) θ(s) ds + ε * 2 x₀⁻¹ exp(L T) I_T(W)(G((t - ·)/φ)))`. -/
noncomputable def altKernelEstimator {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsBifractionalBrownianMotion H K W P)
    (x₀ L T : ℝ) (θ : ℝ → ℝ) (X : ℝ → Ω → ℝ) (G : ℝ → ℝ)
    (ε φ t : ℝ) (ω : Ω) : ℝ :=
  (altGoodEvent x₀ L T X).indicator
    (fun ω' ↦
      φ⁻¹ * ((∫ s in (0 : ℝ)..T, G ((t - s) / φ) * θ s) +
        (ε * (2 * x₀⁻¹ * Real.exp (L * T))) *
          hW.wienerIntegralL2 T.toNNReal (toTimeLp T.toNNReal (fun s ↦ G ((t - s) / φ))) ω'))
    ω

/-- Definitional unfolding of `altKernelEstimator`. -/
theorem altKernelEstimator_def {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsBifractionalBrownianMotion H K W P)
    (x₀ L T : ℝ) (θ : ℝ → ℝ) (X : ℝ → Ω → ℝ) (G : ℝ → ℝ) (ε φ t : ℝ) :
    altKernelEstimator hW x₀ L T θ X G ε φ t =
      (altGoodEvent x₀ L T X).indicator
        (fun ω' ↦
          φ⁻¹ * ((∫ s in (0 : ℝ)..T, G ((t - s) / φ) * θ s) +
            (ε * (2 * x₀⁻¹ * Real.exp (L * T))) *
              hW.wienerIntegralL2 T.toNNReal (toTimeLp T.toNNReal (fun s ↦ G ((t - s) / φ)))
                ω')) := by
  rfl

/-- Evaluation lemma for `altKernelEstimator`. -/
@[simp, grind =]
theorem altKernelEstimator_apply {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsBifractionalBrownianMotion H K W P)
    (x₀ L T : ℝ) (θ : ℝ → ℝ) (X : ℝ → Ω → ℝ) (G : ℝ → ℝ)
    (ε φ t : ℝ) (ω : Ω) :
    altKernelEstimator hW x₀ L T θ X G ε φ t ω =
      (altGoodEvent x₀ L T X).indicator
        (fun ω' ↦
          φ⁻¹ * ((∫ s in (0 : ℝ)..T, G ((t - s) / φ) * θ s) +
            (ε * (2 * x₀⁻¹ * Real.exp (L * T))) *
              hW.wienerIntegralL2 T.toNNReal (toTimeLp T.toNNReal (fun s ↦ G ((t - s) / φ))) ω'))
        ω := by
  rfl

end Papers.arxiv_2406_07889
