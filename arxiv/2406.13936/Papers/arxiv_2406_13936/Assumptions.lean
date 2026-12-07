module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Tsz-Kit Lau, Weijian Li, Chenwei Xu,
   Han Liu, Mladen Kolar, "Communication-Efficient Adaptive Batch Size Strategies for
   Distributed Local Gradient Methods", arXiv:2406.13936 (v2), https://arxiv.org/abs/2406.13936v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2406_13936.Defs

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smoothness, Strong Convexity, Local Norm Tests, and Output Laws (`arXiv:2406.13936v2`)

This module formalizes the standing smoothness and strong-convexity assumptions, the exact-variance
filtered Local SGD conditions, and the discrete randomized output measures for $x_{\mathrm{out}}$
from Sections 4–5 of Tim Tsz-Kit Lau, Weijian Li, Chenwei Xu, Han Liu, and Mladen Kolar,
*Communication-Efficient Adaptive Batch Size Strategies for Distributed Local Gradient Methods*
(`arXiv:2406.13936v2`).

## Main declarations

* `Papers.arxiv_2406_13936.IsSmoothObjective`,
  `Papers.arxiv_2406_13936.isSmoothObjective_iff_hasLipschitzGrad`,
  `Papers.arxiv_2406_13936.strongConvexOn_univ_iff_first_order`:
  Assumption 1 and first-order characterization of Assumption 2.
* `Papers.arxiv_2406_13936.IsHeterogeneousLocalNormTest`,
  `Papers.arxiv_2406_13936.IsLocalSGDWithNormTest`:
  filtered exact-variance local norm tests.
* `Papers.arxiv_2406_13936.uniformOutputMeasure`,
  `Papers.arxiv_2406_13936.geometricOutputMeasure`,
  `Papers.arxiv_2406_13936.randomizedOutput`,
  `Papers.arxiv_2406_13936.integral_randomizedOutput_uniform`,
  `Papers.arxiv_2406_13936.integral_randomizedOutput_geometric`:
  genuine discrete probability measures and product-measure expectations for $x_{\mathrm{out}}$ in
  Theorems 1–3.

## Source correspondence

* Section 4.2–4.3 (`main_batch_local.tex:841-890`),
  `\label{eqn:exact_norm_actual}`: `IsHeterogeneousLocalNormTest`, `IsLocalSGDWithNormTest`.
* Section 5 (`main_batch_local.tex:912-955`), `\label{ass:strong_cvx}`:
  `IsSmoothObjective`, `isSmoothObjective_iff_hasLipschitzGrad`,
  `strongConvexOn_univ_iff_first_order`, `uniformOutputMeasure`, `geometricOutputMeasure`,
  `randomizedOutput`, `integral_randomizedOutput_uniform`,
  `integral_randomizedOutput_geometric`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for downstream convergence notes).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2406_13936

section ConvergenceDefinitions

variable {d M : ℕ}

/-- Assumption 1 (`\label{ass:smooth}`, `main_batch_local.tex:913-915`):
$F : \mathbb{R}^d \to \mathbb{R}$ is $C^1$, attains its global minimum $F^\star = F(x^\star)$, and
has $L$-Lipschitz continuous gradient with $L > 0$. -/
def IsSmoothObjective (L : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  ContDiff ℝ 1 F ∧ 0 < L ∧ IsMinOn F Set.univ xStar ∧
    ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖

theorem isSmoothObjective_def (L : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    IsSmoothObjective L F xStar =
      (ContDiff ℝ 1 F ∧ 0 < L ∧ IsMinOn F Set.univ xStar ∧
        ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖) := by rfl

@[simp]
theorem isSmoothObjective_iff {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} :
    IsSmoothObjective L F xStar ↔
      ContDiff ℝ 1 F ∧ 0 < L ∧ IsMinOn F Set.univ xStar ∧
        ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖ := by rfl

/-- Equivalence between `IsSmoothObjective` and upstream coordinate-free
smoothness `TauCeti.HasLipschitzGrad L F (gradient F)` with $L > 0$ and global minimizer
$x^\star$. -/
theorem isSmoothObjective_iff_hasLipschitzGrad {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} :
    IsSmoothObjective L F xStar ↔
      0 < L ∧ IsMinOn F Set.univ xStar ∧ TauCeti.HasLipschitzGrad L F (gradient F) := by
  constructor
  · rintro ⟨hcd, hL, hmin, hlip⟩
    refine ⟨hL, hmin, hL.le, fun x ↦ ?_, hlip⟩
    have hd : DifferentiableAt ℝ F x := (hcd.differentiable one_ne_zero) x
    have hg := hd.hasGradientAt.hasFDerivAt
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient F x) =
        innerSL ℝ (gradient F x) := by
      ext y; simp
    rwa [hdual] at hg
  · rintro ⟨hL, hmin, hsmooth⟩
    refine ⟨?_, hL, hmin, hsmooth.lipschitz⟩
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hsmooth.hasFDerivAt x).differentiableAt, ?_⟩
    have hfeq : fderiv ℝ F = fun x ↦ innerSL ℝ (gradient F x) := by
      ext x v
      exact DFunLike.congr_fun (hsmooth.hasFDerivAt x).fderiv v
    rw [hfeq]
    exact (innerSL ℝ).continuous.comp hsmooth.continuous_grad

theorem IsSmoothObjective.hasLipschitzGrad {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : IsSmoothObjective L F xStar) :
    TauCeti.HasLipschitzGrad L F (gradient F) :=
  (isSmoothObjective_iff_hasLipschitzGrad.mp h).2.2

theorem IsSmoothObjective.pos {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : IsSmoothObjective L F xStar) : 0 < L := h.2.1

theorem IsSmoothObjective.isMinOn {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : IsSmoothObjective L F xStar) :
    IsMinOn F Set.univ xStar := h.2.2.1

theorem IsSmoothObjective.fstar_le {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : IsSmoothObjective L F xStar)
    (x : EuclideanSpace ℝ (Fin d)) : F xStar ≤ F x :=
  h.isMinOn (mem_univ x)

theorem IsSmoothObjective.sInf_range_eq {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : IsSmoothObjective L F xStar) :
    sInf (Set.range F) = F xStar := by
  refine le_antisymm (csInf_le ⟨F xStar, by rintro _ ⟨x, rfl⟩; exact h.fstar_le x⟩ ⟨xStar, rfl⟩) ?_
  exact le_csInf ⟨F xStar, ⟨xStar, rfl⟩⟩ (by rintro _ ⟨x, rfl⟩; exact h.fstar_le x)

/-- First-order characterization of Assumption 2 (`\label{ass:strong_cvx}`,
`main_batch_local.tex:917-919`): for a differentiable function $F : \mathbb{R}^d \to \mathbb{R}$,
`StrongConvexOn Set.univ μ F` holds if and only if
$F(x) - F(y) + \frac{\mu}{2}\|x - y\|^2 \le \langle \nabla F(x), x - y \rangle$ for all $x, y$. -/
theorem strongConvexOn_univ_iff_first_order {μ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : Differentiable ℝ F) :
    StrongConvexOn Set.univ μ F ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        F x - F y + μ / 2 * ‖x - y‖ ^ 2 ≤ ⟪gradient F x, x - y⟫ := by
  constructor
  · intro hsc x y
    have hd : HasFDerivAt F (innerSL ℝ (gradient F x)) x := by
      have hg := (hdiff x).hasGradientAt.hasFDerivAt
      have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient F x) =
          innerSL ℝ (gradient F x) := by ext v; simp
      rwa [hdual] at hg
    have hle := hsc.add_inner_add_half_le_of_hasFDerivAt hd y
    have hnorm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
    have hinner : ⟪gradient F x, y - x⟫ = -⟪gradient F x, x - y⟫ := by
      rw [← inner_neg_right, neg_sub]
    rw [hnorm, hinner] at hle
    linarith
  · intro hineq
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    set z : EuclideanSpace ℝ (Fin d) := a • x + b • y
    have hzx : x - z = b • (x - y) := by
      have hb1 : 1 - a = b := by linarith
      calc x - (a • x + b • y)
          = (1 : ℝ) • x - a • x - b • y := by rw [one_smul, sub_add_eq_sub_sub]
        _ = (1 - a) • x - b • y := by rw [sub_smul]
        _ = b • (x - y) := by rw [hb1, smul_sub]
    have hzy : y - z = -(a • (x - y)) := by
      have ha1 : 1 - b = a := by linarith
      calc y - (a • x + b • y)
          = (1 : ℝ) • y - b • y - a • x := by rw [one_smul]; abel
        _ = (1 - b) • y - a • x := by rw [sub_smul]
        _ = a • y - a • x := by rw [ha1]
        _ = -(a • (x - y)) := by rw [smul_sub, neg_sub]
    have h1 := hineq z x
    have h2 := hineq z y
    have hnx : ‖z - x‖ ^ 2 = b ^ 2 * ‖x - y‖ ^ 2 := by
      rw [norm_sub_rev, hzx, norm_smul, Real.norm_of_nonneg hb, mul_pow]
    have hny : ‖z - y‖ ^ 2 = a ^ 2 * ‖x - y‖ ^ 2 := by
      rw [norm_sub_rev, hzy, norm_neg, norm_smul, Real.norm_of_nonneg ha, mul_pow]
    have hix : ⟪gradient F z, z - x⟫ = -b * ⟪gradient F z, x - y⟫ := by
      rw [← neg_sub x z, hzx, inner_neg_right, inner_smul_right]
      ring
    have hiy : ⟪gradient F z, z - y⟫ = a * ⟪gradient F z, x - y⟫ := by
      rw [← neg_sub y z, hzy, neg_neg, inner_smul_right]
    rw [hnx, hix] at h1
    rw [hny, hiy] at h2
    have hcomb : a * (F z - F x + μ / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) +
        b * (F z - F y + μ / 2 * (a ^ 2 * ‖x - y‖ ^ 2)) ≤
          a * (-b * ⟪gradient F z, x - y⟫) + b * (a * ⟪gradient F z, x - y⟫) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    have hsimp : a * F z + b * F z = F z := by linear_combination F z * hab
    have hquad : a * b ^ 2 + b * a ^ 2 = a * b := by
      calc a * b ^ 2 + b * a ^ 2 = a * b * (a + b) := by ring
        _ = a * b := by rw [hab, mul_one]
    have h0 : F z - (a * F x + b * F y) + a * b * (μ / 2 * ‖x - y‖ ^ 2) ≤ 0 := by
      calc F z - (a * F x + b * F y) + a * b * (μ / 2 * ‖x - y‖ ^ 2)
          = (a * F z + b * F z) - (a * F x + b * F y) +
              (a * b ^ 2 + b * a ^ 2) * (μ / 2 * ‖x - y‖ ^ 2) := by rw [hsimp, hquad]
        _ = a * (F z - F x + μ / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) +
              b * (F z - F y + μ / 2 * (a ^ 2 * ‖x - y‖ ^ 2)) := by ring
        _ ≤ a * (-b * ⟪gradient F z, x - y⟫) + b * (a * ⟪gradient F z, x - y⟫) := hcomb
        _ = 0 := by ring
    simp only [smul_eq_mul]
    linarith

/-- Heterogeneous exact-variance local norm test (`\label{eqn:exact_norm_local}`,
`main_batch_local.tex:842`) with per-worker objectives $F_m$ and parameters $\eta_m$. -/
def IsHeterogeneousLocalNormTest {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) (η : Fin M → ℝ)
    (Fm : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k m, μ[fun ω ↦ ‖g k m ω - gradient (Fm m) (localSGDProcess H x₀ α g k m ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
    fun ω ↦ (η m) ^ 2 * ‖gradient (Fm m) (localSGDProcess H x₀ α g k m ω)‖ ^ 2

theorem isHeterogeneousLocalNormTest_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) (η : Fin M → ℝ)
    (Fm : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)) :
    IsHeterogeneousLocalNormTest H x₀ α η Fm ℱ μ g =
      ∀ k m,
        μ[fun ω ↦ ‖g k m ω - gradient (Fm m) (localSGDProcess H x₀ α g k m ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
          fun ω ↦ (η m) ^ 2 * ‖gradient (Fm m) (localSGDProcess H x₀ α g k m ω)‖ ^ 2 := by rfl

@[simp]
theorem isHeterogeneousLocalNormTest_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {Fm : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)} :
    IsHeterogeneousLocalNormTest H x₀ α η Fm ℱ μ g ↔
      ∀ k m,
        μ[fun ω ↦ ‖g k m ω - gradient (Fm m) (localSGDProcess H x₀ α g k m ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
          fun ω ↦ (η m) ^ 2 * ‖gradient (Fm m) (localSGDProcess H x₀ α g k m ω)‖ ^ 2 := by rfl

/-- Filtered stochastic Local SGD with the exact-variance local norm test in the homogeneous
setting (`main_batch_local.tex:842, 889, 906, 1344`):
1. `g k m` is `ℱ (k + 1)`-strongly measurable and square-integrable (`MemLp (g k m) 2 μ`),
2. conditional unbiasedness $\mathbb{E}[g_k^m \mid \mathcal{F}_k] = \nabla F(x_k^m)$ a.e.,
3. conditional cross-worker uncorrelatedness for $m_1 \ne m_2$ given $\mathcal{F}_k$ (parallel
   independent worker batch draws), and
4. exact-variance local norm test
   $\mathbb{E}[\|g_k^m - \nabla F(x_k^m)\|^2 \mid \mathcal{F}_k] \le \eta_m^2 \|\nabla F(x_k^m)\|^2$
   a.e. -/
def IsLocalSGDWithNormTest {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) (η : Fin M → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ k m, StronglyMeasurable[ℱ (k + 1)] (g k m)) ∧
  (∀ k m, MemLp (g k m) 2 μ) ∧
  (∀ k m, μ[g k m | ℱ k] =ᵐ[μ]
    fun ω ↦ gradient F (localSGDProcess H x₀ α g k m ω)) ∧
  (∀ k m₁ m₂, m₁ ≠ m₂ →
    μ[fun ω ↦ ⟪g k m₁ ω - gradient F (localSGDProcess H x₀ α g k m₁ ω),
        g k m₂ ω - gradient F (localSGDProcess H x₀ α g k m₂ ω)⟫ | ℱ k] =ᵐ[μ] 0) ∧
  IsHeterogeneousLocalNormTest H x₀ α η (fun _ ↦ F) ℱ μ g

@[simp]
theorem isLocalSGDWithNormTest_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)} :
    IsLocalSGDWithNormTest H x₀ α η F ℱ μ g ↔
      (∀ k m, StronglyMeasurable[ℱ (k + 1)] (g k m)) ∧
      (∀ k m, MemLp (g k m) 2 μ) ∧
      (∀ k m, μ[g k m | ℱ k] =ᵐ[μ]
        fun ω ↦ gradient F (localSGDProcess H x₀ α g k m ω)) ∧
      (∀ k m₁ m₂, m₁ ≠ m₂ →
        μ[fun ω ↦ ⟪g k m₁ ω - gradient F (localSGDProcess H x₀ α g k m₁ ω),
            g k m₂ ω - gradient F (localSGDProcess H x₀ α g k m₂ ω)⟫ | ℱ k] =ᵐ[μ] 0) ∧
      IsHeterogeneousLocalNormTest H x₀ α η (fun _ ↦ F) ℱ μ g := by rfl

/-- Uniform discrete probability measure on `Fin K × Fin M` selecting $(k, m) \in
\{0, \dots, K-1\} \times \llbracket M \rrbracket$ with equal weight $\frac{1}{K M}$
(Theorems 2–3). -/
noncomputable def uniformOutputMeasure (K M : ℕ) : Measure (Fin K × Fin M) :=
  Measure.sum fun idx : Fin K × Fin M ↦ ENNReal.ofReal ((K * M : ℝ)⁻¹) • Measure.dirac idx

/-- Geometric-in-$k$, uniform-in-$m$ discrete probability measure on `Fin K × Fin M` selecting
$(k, m)$ with probability proportional to $r^k$ (where $r = (1 - \mu \alpha / 2)^{-1}$ in
Theorem 1, `main_batch_local.tex:933`). -/
noncomputable def geometricOutputMeasure (K M : ℕ) (r : ℝ) : Measure (Fin K × Fin M) :=
  let Z : ℝ := (M : ℝ) * ∑ k : Fin K, r ^ (k : ℕ)
  Measure.sum fun idx : Fin K × Fin M ↦ ENNReal.ofReal (r ^ (idx.1 : ℕ) / Z) • Measure.dirac idx

/-- Randomized output iterate $x_{\mathrm{out}}(\omega, (k, m)) = x_k^m(\omega)$ on the product
probability space $\Omega \times (\mathrm{Fin}\ K \times \mathrm{Fin}\ M)$
(`main_batch_local.tex:933, 945, 954`). -/
def randomizedOutput {Ω : Type*} {K M : ℕ}
    (x : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d))
    (p : Ω × (Fin K × Fin M)) : EuclideanSpace ℝ (Fin d) :=
  x (p.2.1 : ℕ) p.2.2 p.1

@[simp]
theorem randomizedOutput_apply {Ω : Type*} {K M : ℕ}
    (x : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (k : Fin K) (m : Fin M) :
    randomizedOutput x (ω, (k, m)) = x (k : ℕ) m ω := by rfl

theorem isProbabilityMeasure_uniformOutputMeasure {K M : ℕ} (hK : 0 < K) (hM : 0 < M) :
    IsProbabilityMeasure (uniformOutputMeasure K M) := by
  refine ⟨?_⟩
  rw [uniformOutputMeasure, Measure.sum_apply_of_countable, tsum_fintype]
  have hterm : ∀ idx : Fin K × Fin M,
      (ENNReal.ofReal ((K * M : ℝ)⁻¹) • Measure.dirac idx) Set.univ =
        ENNReal.ofReal ((K * M : ℝ)⁻¹) := fun _ ↦ by simp
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    ← ENNReal.ofReal_nsmul]
  have hpos : (0 : ℝ) < (K : ℝ) * (M : ℝ) := by positivity
  have hone : ((K * M : ℕ) : ℝ) * ((K : ℝ) * (M : ℝ))⁻¹ = 1 := by
    push_cast
    exact mul_inv_cancel₀ hpos.ne'
  rw [nsmul_eq_mul, hone, ENNReal.ofReal_one]

theorem isProbabilityMeasure_geometricOutputMeasure {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (geometricOutputMeasure K M r) := by
  refine ⟨?_⟩
  rw [geometricOutputMeasure, Measure.sum_apply_of_countable, tsum_fintype]
  have hZpos : 0 < (M : ℝ) * ∑ k : Fin K, r ^ (k : ℕ) := by
    refine mul_pos (Nat.cast_pos.mpr hM) (Finset.sum_pos (fun k _ ↦ pow_pos hr _) ?_)
    have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
    exact Finset.univ_nonempty
  have hterm : ∀ idx : Fin K × Fin M,
      (ENNReal.ofReal (r ^ (idx.1 : ℕ) / ((M : ℝ) * ∑ k : Fin K, r ^ (k : ℕ))) •
        Measure.dirac idx) Set.univ =
          ENNReal.ofReal (r ^ (idx.1 : ℕ) / ((M : ℝ) * ∑ k : Fin K, r ^ (k : ℕ))) :=
    fun _ ↦ by simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun idx _ ↦ div_nonneg (pow_nonneg hr.le _) hZpos.le)]
  have hsum :
      (∑ idx : Fin K × Fin M, r ^ (idx.1 : ℕ) / ((M : ℝ) * ∑ k : Fin K, r ^ (k : ℕ))) = 1 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Fintype.sum_prod_type]
    have hinner : (∑ k : Fin K, ∑ _m : Fin M, r ^ (k : ℕ)) =
        (M : ℝ) * ∑ k : Fin K, r ^ (k : ℕ) := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    rw [hinner, mul_inv_cancel₀ hZpos.ne']
  rw [hsum, ENNReal.ofReal_one]

private lemma integrable_randomizedOutput_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {K M : ℕ}
    {ν : Measure (Fin K × Fin M)} [IsFiniteMeasure ν]
    {x : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : ∀ (k : Fin K) (m : Fin M), Integrable (fun ω ↦ φ (x (k : ℕ) m ω)) μ) :
    Integrable (fun p ↦ φ (randomizedOutput x p)) (μ.prod ν) := by
  have heq : (fun p : Ω × (Fin K × Fin M) ↦ φ (randomizedOutput x p)) =
      fun p ↦ ∑ idx : Fin K × Fin M,
        φ (x (idx.1 : ℕ) idx.2 p.1) *
          ({idx} : Set (Fin K × Fin M)).indicator (fun _ ↦ (1 : ℝ)) p.2 := by
    ext ⟨ω, k, m⟩
    simp [Set.indicator_apply]
  rw [heq]
  exact integrable_finsetSum _ fun idx _ ↦
    (hint idx.1 idx.2).mul_prod ((integrable_const (1 : ℝ)).indicator (MeasurableSet.singleton idx))

/-- Expectation of $\varphi(x_{\mathrm{out}})$ under
$\mu \otimes \mathrm{Unif}(\mathrm{Fin}\ K \times \mathrm{Fin}\ M)$ equals
$\frac{1}{K M} \sum_{k=0}^{K-1} \sum_{m=1}^M \mathbb{E}[\varphi(x_k^m)]$. -/
theorem integral_randomizedOutput_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    {x : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : ∀ (k : Fin K) (m : Fin M), Integrable (fun ω ↦ φ (x (k : ℕ) m ω)) μ) :
    ∫ p, φ (randomizedOutput x p) ∂(μ.prod (uniformOutputMeasure K M)) =
      ((K * M : ℝ)⁻¹) * ∑ k ∈ Finset.range K, ∑ m : Fin M, ∫ ω, φ (x k m ω) ∂μ := by
  have : IsProbabilityMeasure (uniformOutputMeasure K M) :=
    isProbabilityMeasure_uniformOutputMeasure hK hM
  have hint_prod := integrable_randomizedOutput_prod (ν := uniformOutputMeasure K M) hint
  rw [integral_prod _ hint_prod]
  have hinner : ∀ ω : Ω,
      ∫ idx, φ (randomizedOutput x (ω, idx)) ∂(uniformOutputMeasure K M) =
        ((K * M : ℝ)⁻¹) * ∑ k : Fin K, ∑ m : Fin M, φ (x (k : ℕ) m ω) := by
    intro ω
    rw [uniformOutputMeasure, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype]
    have hpos : 0 ≤ ((K * M : ℝ)⁻¹) := by positivity
    simp only [ENNReal.toReal_ofReal hpos, smul_eq_mul]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    rfl
  simp_rw [hinner]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun m _ ↦ hint k m]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ∑ m : Fin M, ∫ ω, φ (x k m ω) ∂μ) K]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact integral_finsetSum _ fun m _ ↦ hint k m

/-- Expectation of $\varphi(x_{\mathrm{out}})$ under $\mu \otimes \nu_r$ equals the normalized
geometrically weighted average across $k \in \{0, \dots, K-1\}$ and
$m \in \llbracket M \rrbracket$. -/
theorem integral_randomizedOutput_geometric {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    {r : ℝ} (hr : 0 < r)
    {x : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : ∀ (k : Fin K) (m : Fin M), Integrable (fun ω ↦ φ (x (k : ℕ) m ω)) μ) :
    ∫ p, φ (randomizedOutput x p) ∂(μ.prod (geometricOutputMeasure K M r)) =
      ((M : ℝ) * ∑ k ∈ Finset.range K, r ^ k)⁻¹ *
        ∑ k ∈ Finset.range K, r ^ k * ∑ m : Fin M, ∫ ω, φ (x k m ω) ∂μ := by
  have : IsProbabilityMeasure (geometricOutputMeasure K M r) :=
    isProbabilityMeasure_geometricOutputMeasure hK hM hr
  let Z : ℝ := (M : ℝ) * ∑ k : Fin K, r ^ (k : ℕ)
  have hZpos : 0 < Z := by
    refine mul_pos (Nat.cast_pos.mpr hM) (Finset.sum_pos (fun k _ ↦ pow_pos hr _) ?_)
    have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
    exact Finset.univ_nonempty
  have hint_prod := integrable_randomizedOutput_prod (ν := geometricOutputMeasure K M r) hint
  rw [integral_prod _ hint_prod]
  have hinner : ∀ ω : Ω,
      ∫ idx, φ (randomizedOutput x (ω, idx)) ∂(geometricOutputMeasure K M r) =
        Z⁻¹ * ∑ k : Fin K, r ^ (k : ℕ) * ∑ m : Fin M, φ (x (k : ℕ) m ω) := by
    intro ω
    rw [geometricOutputMeasure, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype]
    have hnonneg : ∀ idx : Fin K × Fin M, 0 ≤ r ^ (idx.1 : ℕ) / Z :=
      fun idx ↦ div_nonneg (pow_nonneg hr.le _) hZpos.le
    have hrew : ∀ idx : Fin K × Fin M,
        (ENNReal.ofReal (r ^ (idx.1 : ℕ) / Z)).toReal • φ (randomizedOutput x (ω, idx)) =
          Z⁻¹ * (r ^ (idx.1 : ℕ) * φ (x (idx.1 : ℕ) idx.2 ω)) := by
      rintro ⟨k, m⟩
      rw [randomizedOutput_apply, smul_eq_mul, ENNReal.toReal_ofReal (hnonneg (k, m)),
        div_eq_mul_inv]
      ring
    rw [Finset.sum_congr rfl fun idx _ ↦ hrew idx, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  simp_rw [hinner]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
    (integrable_finsetSum _ fun m _ ↦ hint k m).const_mul _]
  have hZeq : Z = (M : ℝ) * ∑ k ∈ Finset.range K, r ^ k := by
    dsimp only [Z]
    rw [Fin.sum_univ_eq_sum_range]
  rw [hZeq]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ r ^ k * ∑ m : Fin M, ∫ ω, φ (x k m ω) ∂μ) K]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ hint k m]

end ConvergenceDefinitions

end Papers.arxiv_2406_13936
