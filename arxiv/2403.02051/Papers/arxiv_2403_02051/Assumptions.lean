/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Şimşekli, Mert Gürbüzbalaban, Sinan
   Yıldırım, Lingjiong Zhu, "Privacy of SGD under Gaussian or Heavy-Tailed Noise: Guarantees
   without Gradient Clipping", arXiv:2403.02051 (v2), https://arxiv.org/abs/2403.02051. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Papers.arxiv_2403_02051.Defs
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Main Assumptions, Examples, ERM Kernels, and Lyapunov Functions

This module defines the paper's regularity, dissipativity, and universal stable-point assumptions,
proves the neural-network and realizable-setting examples (`Example 1` and `Example 2`) together
with the structural bound $m \le K_1$, constructs the noisy GD and minibatch SGD Markov kernels
explicitly, and sets up the Lyapunov functions $V_p$.

## Main declarations

* `Papers.«arxiv-2403.02051».IsPseudoLipschitzGrad`,
  `Papers.«arxiv-2403.02051».IsDissipativeLoss`,
  `Papers.«arxiv-2403.02051».HasUniversalStablePoint`: formalizations of
  Assumptions 1, 2, and 3.
* `Papers.«arxiv-2403.02051».pseudoLipschitz_m_le_K1`,
  `Papers.«arxiv-2403.02051».one_sub_two_mul_add_sq_nonneg`: deduction of $m \le K_1$ when
  $1 \le d$ and nonnegativity of $1 - 2\eta m + \eta^2 K_1^2$.
* `Papers.«arxiv-2403.02051».example1_neuralNet_stablePoint`,
  `Papers.«arxiv-2403.02051».example2_realizable_stablePoint`: verification of
  Assumption 3 on one-hidden-layer neural networks with $h(0) = 0$ and realizable losses.
* `Papers.«arxiv-2403.02051».ermLoss`, `Papers.«arxiv-2403.02051».ermGrad`,
  `Papers.«arxiv-2403.02051».minibatchGrad`, `Papers.«arxiv-2403.02051».stepKernel`,
  `Papers.«arxiv-2403.02051».gdKernel`, `Papers.«arxiv-2403.02051».sgdKernel`,
  `Papers.«arxiv-2403.02051».iterLaw`, `Papers.«arxiv-2403.02051».lyapunovV`: ERM objective and
  gradients, GD and SGD Markov transition kernels, $k$-step marginals, and Lyapunov functions $V_p$.

## Source correspondence

`main.tex` (`arXiv:2403.02051v2`):
* Assumption 1 (Eq. (11)): `IsPseudoLipschitzGrad`.
* Assumption 2: `IsDissipativeLoss`.
* Assumption 3, Example 1, Example 2: `HasUniversalStablePoint`,
  `example1_neuralNet_stablePoint`, `example2_realizable_stablePoint`.
* Eqs. (1), (2), (12), and (15)–(16): `ermLoss`, `ermGrad`, `minibatchGrad`, `gdKernel`,
  `sgdKernel`, `iterLaw`, `lyapunovV`.

## Formalization notes

* In Assumption 2 (line 376 of `main.tex`), the prose writes "universal positive constants
  $B, m,$ and $K$", whereas lines 393, 720, and 771 explicitly use $K \ge 0$ (including strongly
  convex losses at $K = 0$). `IsDissipativeLoss` permits $0 \le B$, $0 < m$, and $0 \le K$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2403_02051

/-! ### 1. Regularity, Dissipativity, and Universal Stable-Point Assumptions -/

section Assumptions

/-- Pseudo-Lipschitz continuity of the per-sample loss gradient (Assumption 1, Eq. (11)):
for every $x \in \mathcal{X}$, $f(\cdot, x)$ is differentiable and
$\|\nabla f(\theta, x) - \nabla f(\hat{\theta}, \hat{x})\| \le
  K_1 \|\theta - \hat{\theta}\| + K_2 \, \mathrm{dist}(x, \hat{x})
  (\|\theta\| + \|\hat{\theta}\| + 1)$
with $K_1, K_2 > 0$. -/
def IsPseudoLipschitzGrad {X : Type*} [PseudoMetricSpace X] {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → X → ℝ) (K₁ K₂ : ℝ) : Prop :=
  0 < K₁ ∧ 0 < K₂ ∧ (∀ x : X, Differentiable ℝ (fun θ ↦ f θ x)) ∧
    ∀ (θ θ' : EuclideanSpace ℝ (Fin d)) (x x' : X),
      ‖gradient (fun w ↦ f w x) θ - gradient (fun w ↦ f w x') θ'‖ ≤
        K₁ * ‖θ - θ'‖ + K₂ * dist x x' * (‖θ‖ + ‖θ'‖ + 1)

/-- Characterization lemma for `IsPseudoLipschitzGrad`. -/
@[simp, grind =]
theorem isPseudoLipschitzGrad_iff {X : Type*} [PseudoMetricSpace X] {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → X → ℝ) (K₁ K₂ : ℝ) :
    IsPseudoLipschitzGrad f K₁ K₂ ↔
      0 < K₁ ∧ 0 < K₂ ∧ (∀ x : X, Differentiable ℝ (fun θ ↦ f θ x)) ∧
        ∀ (θ θ' : EuclideanSpace ℝ (Fin d)) (x x' : X),
          ‖gradient (fun w ↦ f w x) θ - gradient (fun w ↦ f w x') θ'‖ ≤
            K₁ * ‖θ - θ'‖ + K₂ * dist x x' * (‖θ‖ + ‖θ'‖ + 1) :=
  Iff.rfl

theorem IsPseudoLipschitzGrad.k1_pos {X : Type*} [PseudoMetricSpace X] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ : ℝ}
    (h : IsPseudoLipschitzGrad f K₁ K₂) : 0 < K₁ := h.1

theorem IsPseudoLipschitzGrad.k2_pos {X : Type*} [PseudoMetricSpace X] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ : ℝ}
    (h : IsPseudoLipschitzGrad f K₁ K₂) : 0 < K₂ := h.2.1

theorem IsPseudoLipschitzGrad.differentiable {X : Type*} [PseudoMetricSpace X] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ : ℝ}
    (h : IsPseudoLipschitzGrad f K₁ K₂) (x : X) : Differentiable ℝ (fun θ ↦ f θ x) :=
  h.2.2.1 x

theorem IsPseudoLipschitzGrad.norm_gradient_sub_le {X : Type*} [PseudoMetricSpace X] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ : ℝ}
    (h : IsPseudoLipschitzGrad f K₁ K₂) (θ θ' : EuclideanSpace ℝ (Fin d)) (x x' : X) :
    ‖gradient (fun w ↦ f w x) θ - gradient (fun w ↦ f w x') θ'‖ ≤
      K₁ * ‖θ - θ'‖ + K₂ * dist x x' * (‖θ‖ + ‖θ'‖ + 1) :=
  h.2.2.2 θ θ' x x'

/-- Uniform dissipativity condition on the per-sample loss (Assumption 2):
$0 \le B$, $0 < m$, $0 \le K$, $f(\cdot, x)$ is differentiable, $\|\nabla f(0, x)\| \le B$, and
$\langle \nabla f(\theta_1, x) - \nabla f(\theta_2, x), \theta_1 - \theta_2 \rangle
  \ge m \|\theta_1 - \theta_2\|^2 - K$. -/
def IsDissipativeLoss {X : Type*} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → X → ℝ) (B m K : ℝ) : Prop :=
  0 ≤ B ∧ 0 < m ∧ 0 ≤ K ∧ (∀ x : X, Differentiable ℝ (fun θ ↦ f θ x)) ∧
    (∀ x : X, ‖gradient (fun w ↦ f w x) 0‖ ≤ B) ∧
    ∀ (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (x : X),
      m * ‖θ₁ - θ₂‖ ^ 2 - K ≤
        ⟪gradient (fun w ↦ f w x) θ₁ - gradient (fun w ↦ f w x) θ₂, θ₁ - θ₂⟫

/-- Characterization lemma for `IsDissipativeLoss`. -/
@[simp, grind =]
theorem isDissipativeLoss_iff {X : Type*} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → X → ℝ) (B m K : ℝ) :
    IsDissipativeLoss f B m K ↔
      0 ≤ B ∧ 0 < m ∧ 0 ≤ K ∧ (∀ x : X, Differentiable ℝ (fun θ ↦ f θ x)) ∧
        (∀ x : X, ‖gradient (fun w ↦ f w x) 0‖ ≤ B) ∧
        ∀ (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (x : X),
          m * ‖θ₁ - θ₂‖ ^ 2 - K ≤
            ⟪gradient (fun w ↦ f w x) θ₁ - gradient (fun w ↦ f w x) θ₂, θ₁ - θ₂⟫ :=
  Iff.rfl

theorem IsDissipativeLoss.b_nonneg {X : Type*} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {B m K : ℝ}
    (h : IsDissipativeLoss f B m K) : 0 ≤ B := h.1

theorem IsDissipativeLoss.m_pos {X : Type*} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {B m K : ℝ}
    (h : IsDissipativeLoss f B m K) : 0 < m := h.2.1

theorem IsDissipativeLoss.k_nonneg {X : Type*} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {B m K : ℝ}
    (h : IsDissipativeLoss f B m K) : 0 ≤ K := h.2.2.1

theorem IsDissipativeLoss.differentiable {X : Type*} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {B m K : ℝ}
    (h : IsDissipativeLoss f B m K) (x : X) : Differentiable ℝ (fun θ ↦ f θ x) :=
  h.2.2.2.1 x

theorem IsDissipativeLoss.norm_gradient_zero_le {X : Type*} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {B m K : ℝ}
    (h : IsDissipativeLoss f B m K) (x : X) : ‖gradient (fun w ↦ f w x) 0‖ ≤ B :=
  h.2.2.2.2.1 x

theorem IsDissipativeLoss.dissipative {X : Type*} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {B m K : ℝ}
    (h : IsDissipativeLoss f B m K) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (x : X) :
    m * ‖θ₁ - θ₂‖ ^ 2 - K ≤
      ⟪gradient (fun w ↦ f w x) θ₁ - gradient (fun w ↦ f w x) θ₂, θ₁ - θ₂⟫ :=
  h.2.2.2.2.2 θ₁ θ₂ x

/-- Whenever $1 \le d$ and $\mathcal{X}$ is nonempty, `IsPseudoLipschitzGrad` and
`IsDissipativeLoss` together force $m \le K_1$. -/
theorem pseudoLipschitz_m_le_K1 {X : Type*} [PseudoMetricSpace X] [Nonempty X] {d : ℕ}
    (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ B m K : ℝ}
    (hf1 : IsPseudoLipschitzGrad f K₁ K₂) (hf2 : IsDissipativeLoss f B m K) :
    m ≤ K₁ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let t : ℝ := Real.sqrt ((K + 1) / ε)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos (by linarith [hf2.k_nonneg]) hε)
  have ht_sq : t ^ 2 = (K + 1) / ε :=
    Real.sq_sqrt (div_nonneg (by linarith [hf2.k_nonneg]) hε.le)
  have hdiss := hf2.dissipative (t • e) 0 x
  have hcs : ⟪gradient (fun w ↦ f w x) (t • e) - gradient (fun w ↦ f w x) 0, t • e - 0⟫ ≤
      ‖gradient (fun w ↦ f w x) (t • e) - gradient (fun w ↦ f w x) 0‖ * ‖t • e‖ := by
    rw [sub_zero]
    exact real_inner_le_norm _ _
  have hlip := hf1.norm_gradient_sub_le (t • e) 0 x x
  rw [dist_self, mul_zero, zero_mul, add_zero, sub_zero] at hlip
  have hnorm_te : ‖t • e‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he_norm, mul_one]
  rw [sub_zero] at hdiss
  rw [hnorm_te] at hdiss hlip hcs
  have hstep : m * t ^ 2 - K ≤ K₁ * t ^ 2 := by
    calc m * t ^ 2 - K
        ≤ ⟪gradient (fun w ↦ f w x) (t • e) - gradient (fun w ↦ f w x) 0, t • e - 0⟫ := by
            simpa only [sub_zero] using hdiss
      _ ≤ ‖gradient (fun w ↦ f w x) (t • e) - gradient (fun w ↦ f w x) 0‖ * t := hcs
      _ ≤ (K₁ * t) * t := mul_le_mul_of_nonneg_right hlip ht_pos.le
      _ = K₁ * t ^ 2 := by ring
  have hK : K / t ^ 2 < ε := by
    rw [ht_sq, div_div_eq_mul_div, div_lt_iff₀ (by linarith [hf2.k_nonneg])]
    nlinarith [hf2.k_nonneg]
  have hdiv : m - K / t ^ 2 ≤ K₁ := by
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have := div_le_div_of_nonneg_right hstep ht2.le
    rw [sub_div, mul_div_cancel_right₀ _ ht2.ne', mul_div_cancel_right₀ _ ht2.ne'] at this
    exact this
  linarith

/-- Since $m \le K_1$, the quadratic contraction coefficient $1 - 2\eta m + \eta^2 K_1^2$ is
always nonnegative. -/
theorem one_sub_two_mul_add_sq_nonneg {m K₁ η : ℝ} (hm : m ≤ K₁) (hm0 : 0 ≤ m) :
    0 ≤ 1 - 2 * η * m + η ^ 2 * K₁ ^ 2 := by
  have hsq : m ^ 2 ≤ K₁ ^ 2 := pow_le_pow_left₀ hm0 hm 2
  calc 0 ≤ (1 - η * m) ^ 2 + η ^ 2 * (K₁ ^ 2 - m ^ 2) := by
        positivity
    _ = 1 - 2 * η * m + η ^ 2 * K₁ ^ 2 := by ring

/-- Universal stable-point assumption (Assumption 3): $\vartheta_\star$ satisfies
$\nabla f(\vartheta_\star, x) = 0$ for every $x \in \mathcal{X}$. -/
def HasUniversalStablePoint {X : Type*} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → X → ℝ) (θstar : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x : X, gradient (fun w ↦ f w x) θstar = 0

/-- Characterization lemma for `HasUniversalStablePoint`. -/
@[simp, grind =]
theorem hasUniversalStablePoint_iff {X : Type*} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → X → ℝ) (θstar : EuclideanSpace ℝ (Fin d)) :
    HasUniversalStablePoint f θstar ↔ ∀ x : X, gradient (fun w ↦ f w x) θstar = 0 :=
  Iff.rfl

/-- **Example 1 (Neural networks)** from Section 3.2: for a one-hidden-layer network loss
$f(\theta, (a, y)) = \ell(\theta_2^\top h(\theta_1^\top a), y)$ with differentiable $\ell$ and $h$
satisfying $h(0) = 0$, the origin $\vartheta_\star = 0$ is a universal stable point. -/
theorem example1_neuralNet_stablePoint {p d₁ : ℕ} {X : Type*}
    (feat : X → EuclideanSpace ℝ (Fin p)) (label : X → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (hℓ : ∀ y : ℝ, DifferentiableAt ℝ (fun z ↦ ℓ z y) 0)
    (h : ℝ → ℝ) (hh : DifferentiableAt ℝ h 0) (hh0 : h 0 = 0) :
    let d : ℕ := p * d₁ + d₁
    let idx : Fin p → Fin d₁ → Fin d := fun i j ↦
      Fin.castAdd d₁ ⟨i.1 * d₁ + j.1, by
        calc i.1 * d₁ + j.1 < i.1 * d₁ + d₁ := Nat.add_lt_add_left j.isLt _
          _ = (i.1 + 1) * d₁ := by ring
          _ ≤ p * d₁ := Nat.mul_le_mul_right d₁ i.isLt⟩
    let f : EuclideanSpace ℝ (Fin d) → X → ℝ := fun θ x ↦
      ℓ (∑ j : Fin d₁,
          θ (Fin.natAdd (p * d₁) j) *
            h (∑ i : Fin p, θ (idx i j) * feat x i))
        (label x)
    HasUniversalStablePoint f 0 := by
  intro d idx f x
  let L : Fin d₁ → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun j ↦
    ∑ i : Fin p, (feat x i) •
      (EuclideanSpace.proj (𝕜 := ℝ) (idx i j) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  let c : Fin d₁ → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun j ↦
    EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd (p * d₁) j)
  have hsum_deriv : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin d₁, θ (Fin.natAdd (p * d₁) j) *
        h (∑ i : Fin p, θ (idx i j) * feat x i))
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0 := by
    have heq : (fun θ : EuclideanSpace ℝ (Fin d) ↦
        ∑ j : Fin d₁, θ (Fin.natAdd (p * d₁) j) *
          h (∑ i : Fin p, θ (idx i j) * feat x i)) =
        fun θ ↦ ∑ j : Fin d₁, c j θ * h (L j θ) := by
      ext θ
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcj : c j θ = θ (Fin.natAdd (p * d₁) j) := rfl
      have hLj : L j θ = ∑ i : Fin p, θ (idx i j) * feat x i := by
        simp only [L, sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcj, hLj]
    rw [heq]
    have h0_sum : (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) = ∑ j : Fin d₁, 0 := by simp
    rw [h0_sum]
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hc : HasFDerivAt (c j) (c j) 0 := (c j).hasFDerivAt
    have hL0_eq : L j 0 = 0 := map_zero _
    have hh_at : HasDerivAt h (deriv h (L j 0)) (L j 0) := by
      rw [hL0_eq]
      exact hh.hasDerivAt
    have hL : HasFDerivAt (fun θ ↦ h (L j θ)) (deriv h (L j 0) • L j) 0 :=
      hh_at.comp_hasFDerivAt 0 (L j).hasFDerivAt
    have hprod : HasFDerivAt (fun θ ↦ c j θ * h (L j θ))
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0 := by
      have hc0 : c j 0 = 0 := map_zero _
      simpa [hc0, hL0_eq, hh0, Pi.mul_def] using hc.mul hL
    exact hprod
  have hcomp : HasFDerivAt (fun θ ↦ f θ x) (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0 := by
    have hzero_val : (∑ j : Fin d₁, (0 : EuclideanSpace ℝ (Fin d)) (Fin.natAdd (p * d₁) j) *
        h (∑ i : Fin p, (0 : EuclideanSpace ℝ (Fin d)) (idx i j) * feat x i)) = 0 := by
      simp [hh0]
    have hl_at : HasDerivAt (fun z ↦ ℓ z (label x)) (deriv (fun z ↦ ℓ z (label x)) 0) 0 :=
      (hℓ (label x)).hasDerivAt
    have h_res : HasFDerivAt
        (fun θ ↦ ℓ (∑ j : Fin d₁, θ (Fin.natAdd (p * d₁) j) *
          h (∑ i : Fin p, θ (idx i j) * feat x i)) (label x))
        (deriv (fun z ↦ ℓ z (label x)) 0 • (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) 0 :=
      (by simpa [hzero_val] using hl_at :
        HasDerivAt (fun z ↦ ℓ z (label x)) (deriv (fun z ↦ ℓ z (label x)) 0) _).comp_hasFDerivAt
        0 hsum_deriv
    simpa [f, smul_zero] using h_res
  rw [gradient, hcomp.fderiv, map_zero]

/-- **Example 2 (Realizable settings)** from Section 3.2:
if $f(\theta, x) = \ell(g_\theta(a_x), y_x)$ for nonnegative $\ell$ with $\ell(y', y') = 0$ and
$y_x = g_{\vartheta_\star}(a_x)$ for every $x \in \mathcal{X}$, then $\vartheta_\star$ is a
universal stable point. -/
theorem example2_realizable_stablePoint {d : ℕ} {A X : Type*}
    (feat : X → A) (label : X → ℝ) (g : EuclideanSpace ℝ (Fin d) → A → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (hℓ_nonneg : ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂) (hℓ_diag : ∀ y', ℓ y' y' = 0)
    (θstar : EuclideanSpace ℝ (Fin d)) (hreal : ∀ x : X, label x = g θstar (feat x)) :
    HasUniversalStablePoint (fun θ x ↦ ℓ (g θ (feat x)) (label x)) θstar := by
  intro x
  have hmin : IsLocalMin (fun θ ↦ ℓ (g θ (feat x)) (label x)) θstar := by
    refine Eventually.of_forall fun θ ↦ ?_
    change ℓ (g θstar (feat x)) (label x) ≤ ℓ (g θ (feat x)) (label x)
    rw [← hreal x, hℓ_diag]
    exact hℓ_nonneg _ _
  rw [gradient, hmin.fderiv_eq_zero, map_zero]

end Assumptions

/-! ### 2. ERM Objective, GD/SGD Markov Kernels, and Lyapunov Functions -/

section KernelsAndLyapunov

/-- Empirical risk objective $F(\theta, X_n) = \frac{1}{n} \sum_{i=1}^n f(\theta, x_i)$
(Eq. (1)). -/
def ermLoss {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (X_n : Fin n → X) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f θ (X_n i)

/-- Definitional unfolding for `ermLoss`. -/
theorem ermLoss_def {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (X_n : Fin n → X) :
    ermLoss f θ X_n = (n : ℝ)⁻¹ * ∑ i : Fin n, f θ (X_n i) := by rfl

/-- Empirical risk gradient
$\nabla F(\theta, X_n) = \frac{1}{n} \sum_{i=1}^n \nabla f(\theta, x_i)$. -/
def ermGrad {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (X_n : Fin n → X) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (fun w ↦ f w (X_n i)) θ

/-- Definitional unfolding for `ermGrad`. -/
theorem ermGrad_def {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (X_n : Fin n → X) :
    ermGrad f θ X_n = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (fun w ↦ f w (X_n i)) θ := by rfl

/-- When each $f(\cdot, x_i)$ is differentiable,
`gradient (fun w ↦ ermLoss f w X_n) θ = ermGrad f θ X_n`. -/
theorem gradient_ermLoss {X : Type*} {n d : ℕ} {f : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hf : ∀ x : X, Differentiable ℝ (fun θ ↦ f θ x))
    (θ : EuclideanSpace ℝ (Fin d)) (X_n : Fin n → X) :
    gradient (fun w ↦ ermLoss f w X_n) θ = ermGrad f θ X_n := by
  have hfd : HasFDerivAt (fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f w (X_n i))
      ((n : ℝ)⁻¹ • ∑ i : Fin n, fderiv ℝ (fun w ↦ f w (X_n i)) θ) θ := by
    have hsum : HasFDerivAt (fun w ↦ ∑ i : Fin n, f w (X_n i))
        (∑ i : Fin n, fderiv ℝ (fun w ↦ f w (X_n i)) θ) θ :=
      HasFDerivAt.fun_sum fun i _ ↦ (hf (X_n i) θ).hasFDerivAt
    simpa [smul_eq_mul] using hsum.const_mul (n : ℝ)⁻¹
  rw [ermGrad_def, gradient]
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ (fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f w (X_n i)) θ) = _
  rw [hfd.fderiv, map_smul, map_sum]
  rfl

/-- Minibatch empirical gradient
$\nabla F_\Omega(\theta, X_n) = \frac{1}{|\Omega|} \sum_{i \in \Omega} \nabla f(\theta, x_i)$
(Eq. (2)). -/
def minibatchGrad {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (X_n : Fin n → X) (Ω : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin d) :=
  (Ω.card : ℝ)⁻¹ • ∑ i ∈ Ω, gradient (fun w ↦ f w (X_n i)) θ

/-- Definitional unfolding for `minibatchGrad`. -/
theorem minibatchGrad_def {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (X_n : Fin n → X) (Ω : Finset (Fin n)) :
    minibatchGrad f θ X_n Ω =
      (Ω.card : ℝ)⁻¹ • ∑ i ∈ Ω, gradient (fun w ↦ f w (X_n i)) θ := by rfl

/-- Full-batch `minibatchGrad` over `Finset.univ` equals `ermGrad`. -/
@[simp]
theorem minibatchGrad_univ {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (X_n : Fin n → X) :
    minibatchGrad f θ X_n Finset.univ = ermGrad f θ X_n := by
  simp [minibatchGrad_def, ermGrad_def]

/-- The gradient of any everywhere-differentiable scalar function on `EuclideanSpace ℝ (Fin d)`
is Borel measurable (as a pointwise limit of finite differences). -/
theorem measurable_gradient_of_differentiable {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Differentiable ℝ g) :
    Measurable (gradient g) := by
  have hcoord : ∀ i : Fin d, Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ gradient g θ i) := by
    intro i
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    let approx : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k θ ↦
      ((k : ℝ) + 1) * (g (θ + ((k : ℝ) + 1)⁻¹ • e) - g θ)
    have hm_approx : ∀ k : ℕ, Measurable (approx k) := fun k ↦
      (measurable_const.mul ((hg.continuous.measurable.comp
        (measurable_id.add measurable_const)).sub hg.continuous.measurable))
    refine measurable_of_tendsto_metrizable' atTop hm_approx (tendsto_pi_nhds.mpr fun θ ↦ ?_)
    have hline : HasDerivAt (fun t : ℝ ↦ g (θ + t • e)) (gradient g θ i) 0 := by
      have hid : HasDerivAt (fun t : ℝ ↦ θ + t • e) e 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add θ).congr_deriv (one_smul ℝ e)
      have hcomp := (hg (θ + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0 hid
      have hdir : fderiv ℝ g θ e = gradient g θ i := by
        simp [e, ← inner_gradient_left, EuclideanSpace.inner_single_right]
      simpa [Function.comp_def, hdir] using hcomp
    have htend := hline.tendsto_slope_zero
    have hseq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0)))
        (Eventually.of_forall fun k ↦ inv_ne_zero (by positivity))
    simpa [approx, slope, zero_add, sub_zero, vsub_eq_sub, smul_eq_mul, inv_inv,
      Function.comp_def] using htend.comp hseq
  have heq : gradient g =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ∘ fun θ i ↦ gradient g θ i := by
    ext θ i; rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr hcoord)

/-- Deterministic drift map $\theta \mapsto \theta - \eta \nabla F(\theta, X_n)$ of GD. -/
def gdDrift {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (X_n : Fin n → X) (η : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  θ - η • ermGrad f θ X_n

/-- Definitional unfolding for `gdDrift`. -/
theorem gdDrift_def {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (X_n : Fin n → X) (η : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    gdDrift f X_n η θ = θ - η • ermGrad f θ X_n := by rfl

/-- Minibatch deterministic drift map
$\theta \mapsto \theta - \eta \nabla F_\Omega(\theta, X_n)$. -/
def minibatchDrift {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (X_n : Fin n → X) (Ω : Finset (Fin n)) (η : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  θ - η • minibatchGrad f θ X_n Ω

/-- Definitional unfolding for `minibatchDrift`. -/
theorem minibatchDrift_def {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (X_n : Fin n → X) (Ω : Finset (Fin n)) (η : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    minibatchDrift f X_n Ω η θ = θ - η • minibatchGrad f θ X_n Ω := by rfl

@[simp]
theorem minibatchDrift_univ {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (X_n : Fin n → X) (η : ℝ) :
    minibatchDrift f X_n Finset.univ η = gdDrift f X_n η := by
  ext θ
  simp [minibatchDrift_def, gdDrift_def]

theorem measurable_minibatchDrift {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (hf : ∀ x : X, Differentiable ℝ (fun θ ↦ f θ x))
    (X_n : Fin n → X) (Ω : Finset (Fin n)) (η : ℝ) :
    Measurable (minibatchDrift f X_n Ω η) := by
  have heq : minibatchDrift f X_n Ω η = fun θ ↦
      θ - η • ((Ω.card : ℝ)⁻¹ • ∑ i ∈ Ω, gradient (fun w ↦ f w (X_n i)) θ) :=
    funext fun θ ↦ by rw [minibatchDrift_def, minibatchGrad_def]
  rw [heq]
  have hsum : Measurable (fun θ ↦ ∑ i ∈ Ω, gradient (fun w ↦ f w (X_n i)) θ) :=
    Finset.measurable_sum Ω fun i _ ↦ measurable_gradient_of_differentiable (hf (X_n i))
  exact measurable_id.sub ((hsum.const_smul (Ω.card : ℝ)⁻¹).const_smul η)

theorem measurable_gdDrift {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (hf : ∀ x : X, Differentiable ℝ (fun θ ↦ f θ x)) (X_n : Fin n → X) (η : ℝ) :
    Measurable (gdDrift f X_n η) := by
  rw [← minibatchDrift_univ]
  exact measurable_minibatchDrift f hf X_n Finset.univ η

/-- Additive-noise Markov kernel $\theta \mapsto \delta_{T(\theta)} * \nu$, representing one step
$\theta' = T(\theta) + \xi$ with $\xi \sim \nu$. -/
def stepKernel {d : ℕ} (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT : Measurable T) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  ((Kernel.deterministic T hT) ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d)) ν).map
    (fun p ↦ p.1 + p.2)

/-- `stepKernel` is a Markov kernel whenever $\nu$ is a probability measure. -/
instance instIsMarkovKernelStepKernel {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hT : Measurable T)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    IsMarkovKernel (stepKernel T hT ν) :=
  Kernel.IsMarkovKernel.map _ measurable_add

/-- Action of `stepKernel` on a point $\theta$ equals the shifted noise measure
$\nu.\mathrm{map}(T(\theta) + \cdot)$. -/
theorem stepKernel_apply {d : ℕ} (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT : Measurable T) (ν : Measure (EuclideanSpace ℝ (Fin d))) [SFinite ν]
    (θ : EuclideanSpace ℝ (Fin d)) :
    stepKernel T hT ν θ = ν.map (fun ξ ↦ T θ + ξ) := by
  rw [stepKernel, Kernel.map_apply _ measurable_add, Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.const_apply]
  ext A hA
  rw [Measure.map_apply measurable_add hA, Measure.map_apply (measurable_const_add _) hA,
    Measure.prod_apply (hA.preimage measurable_add), lintegral_dirac' _ ?_]
  · rfl
  · exact measurable_measure_prodMk_left (hA.preimage measurable_add)

theorem integrable_stepKernel_iff {d : ℕ} {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {hT : Measurable T} {ν : Measure (EuclideanSpace ℝ (Fin d))} [SFinite ν]
    {θ : EuclideanSpace ℝ (Fin d)} {E : Type*} [NormedAddCommGroup E]
    {g : EuclideanSpace ℝ (Fin d) → E} (hg : AEStronglyMeasurable g (stepKernel T hT ν θ)) :
    Integrable g (stepKernel T hT ν θ) ↔ Integrable (fun ξ ↦ g (T θ + ξ)) ν := by
  rw [stepKernel_apply] at hg ⊢
  exact integrable_map_measure hg (measurable_const_add _).aemeasurable

theorem integral_stepKernel {d : ℕ} {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {hT : Measurable T} {ν : Measure (EuclideanSpace ℝ (Fin d))} [SFinite ν]
    {θ : EuclideanSpace ℝ (Fin d)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin d) → E} (hg : AEStronglyMeasurable g (stepKernel T hT ν θ)) :
    ∫ y, g y ∂(stepKernel T hT ν θ) = ∫ ξ, g (T θ + ξ) ∂ν := by
  rw [stepKernel_apply] at hg ⊢
  exact integral_map (measurable_const_add _).aemeasurable hg

theorem lintegral_stepKernel {d : ℕ} {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {hT : Measurable T} {ν : Measure (EuclideanSpace ℝ (Fin d))} [SFinite ν]
    {θ : EuclideanSpace ℝ (Fin d)} {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(stepKernel T hT ν θ) = ∫⁻ ξ, g (T θ + ξ) ∂ν := by
  rw [stepKernel_apply, lintegral_map hg (measurable_const_add _)]

private lemma measure_finset_sum_apply {S ι : Type*} [MeasurableSpace S]
    (s : Finset ι) (μ : ι → Measure S) {A : Set S} :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma integrable_finset_sum_measure {S ι E : Type*} [MeasurableSpace S]
    [NormedAddCommGroup E] (s : Finset ι) (μ : ι → Measure S) (f : S → E) :
    Integrable f (∑ i ∈ s, μ i) ↔ ∀ i ∈ s, Integrable f (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
    simp [Finset.sum_insert ha, integrable_add_measure, ih, Finset.mem_insert]

private lemma integral_finset_sum_measure {S ι E : Type*} [MeasurableSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) (μ : ι → Measure S) (f : S → E)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable f (μ a) := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable f (∑ i ∈ s, μ i) :=
      (integrable_finset_sum_measure s μ f).mpr fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, integral_add_measure ha_int hs_int, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Uniform mixture kernel $\frac{1}{|s|} \sum_{i \in s} \kappa_i$ over a nonempty finset $s$. -/
def finsetAvgKernel {S ι : Type*} [MeasurableSpace S] (s : Finset ι)
    (κ : ι → Kernel S S) : Kernel S S where
  toFun x := (s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, κ i x
  measurable' := by
    rw [Measure.measurable_measure]
    intro A hA
    have hsum : ∀ x, ((s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, κ i x) A =
        (s.card : ℝ≥0∞)⁻¹ * ∑ i ∈ s, κ i x A := fun x ↦ by
      rw [smul_apply, smul_eq_mul, measure_finset_sum_apply]
    simp_rw [hsum]
    exact (Finset.measurable_sum s fun i _ ↦ (κ i).measurable_coe hA).const_mul _

theorem finsetAvgKernel_apply {S ι : Type*} [MeasurableSpace S] (s : Finset ι)
    (κ : ι → Kernel S S) (x : S) :
    finsetAvgKernel s κ x = (s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, κ i x := by rfl

lemma isMarkovKernel_finsetAvgKernel {S ι : Type*} [MeasurableSpace S] (s : Finset ι)
    (hs : s.Nonempty) (κ : ι → Kernel S S) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (finsetAvgKernel s κ) := ⟨fun x ↦ ⟨by
  rw [finsetAvgKernel_apply, smul_apply, smul_eq_mul, measure_finset_sum_apply]
  have h1 : ∑ i ∈ s, κ i x Set.univ = (s.card : ℝ≥0∞) := by
    simp [measure_univ]
  rw [h1, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
    (ENNReal.natCast_ne_top _)]⟩⟩

theorem integrable_finsetAvgKernel_iff {S ι E : Type*} [MeasurableSpace S]
    [NormedAddCommGroup E] (s : Finset ι) (hs : s.Nonempty) (κ : ι → Kernel S S)
    {x : S} {g : S → E} :
    Integrable g (finsetAvgKernel s κ x) ↔ ∀ i ∈ s, Integrable g (κ i x) := by
  rw [finsetAvgKernel_apply, integrable_smul_measure
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hs.card_pos.ne')),
    integrable_finset_sum_measure]

theorem integral_finsetAvgKernel {S ι E : Type*} [MeasurableSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) (κ : ι → Kernel S S)
    {x : S} {g : S → E} (hg : ∀ i ∈ s, Integrable g (κ i x)) :
    ∫ y, g y ∂(finsetAvgKernel s κ x) = (s.card : ℝ)⁻¹ • ∑ i ∈ s, ∫ y, g y ∂(κ i x) := by
  rw [finsetAvgKernel_apply, integral_smul_measure,
    integral_finset_sum_measure s (fun i ↦ κ i x) g hg]
  congr 1
  simp [ENNReal.toReal_inv]

/-- One-step Markov transition kernel of noisy Gradient Descent (Eq. (12)):
$\theta \mapsto \theta - \eta \nabla F(\theta, X_n) + \sigma \xi$ with
$\xi \sim \mathrm{isotropicStableLaw}(d, \alpha, 1)$. -/
def gdKernel {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (hf : ∀ x : X, Differentiable ℝ (fun θ ↦ f θ x))
    (X_n : Fin n → X) (η σ α : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  stepKernel (gdDrift f X_n η) (measurable_gdDrift f hf X_n η) (scaledNoiseLaw d α σ)

/-- `gdKernel` is always a Markov kernel. -/
instance instIsMarkovKernelGdKernel {X : Type*} {n d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → X → ℝ) (hf : ∀ x : X, Differentiable ℝ (fun θ ↦ f θ x))
    (X_n : Fin n → X) (η σ α : ℝ) :
    IsMarkovKernel (gdKernel f hf X_n η σ α) :=
  instIsMarkovKernelStepKernel _ _ _

/-- Action of `gdKernel` at $\theta$. -/
theorem gdKernel_apply {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (hf : ∀ x : X, Differentiable ℝ (fun θ ↦ f θ x)) (X_n : Fin n → X) (η σ α : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    gdKernel f hf X_n η σ α θ = (scaledNoiseLaw d α σ).map (fun ξ ↦ gdDrift f X_n η θ + ξ) :=
  stepKernel_apply _ _ _ θ

/-- One-step Markov transition kernel of noisy minibatch SGD (Eq. (2)):
uniformly samples a batch $\Omega \subseteq \{0, \dots, n - 1\}$ of size $b$ when
$1 \le b \le n$ and transitions via $\theta - \eta \nabla F_\Omega(\theta, X_n) + \sigma \xi$
(reducing to `gdKernel` when $b = n$ or outside $1 \le b \le n$). -/
def sgdKernel {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (hf : ∀ x : X, Differentiable ℝ (fun θ ↦ f θ x))
    (X_n : Fin n → X) (b : ℕ) (η σ α : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  if 1 ≤ b ∧ b ≤ n then
    finsetAvgKernel (Finset.powersetCard b Finset.univ) fun Ω ↦
      stepKernel (minibatchDrift f X_n Ω η)
        (measurable_minibatchDrift f hf X_n Ω η) (scaledNoiseLaw d α σ)
  else gdKernel f hf X_n η σ α

/-- `sgdKernel` is always a Markov kernel. -/
instance instIsMarkovKernelSgdKernel {X : Type*} {n d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → X → ℝ) (hf : ∀ x : X, Differentiable ℝ (fun θ ↦ f θ x))
    (X_n : Fin n → X) (b : ℕ) (η σ α : ℝ) :
    IsMarkovKernel (sgdKernel f hf X_n b η σ α) := by
  rw [sgdKernel]
  split_ifs with h
  · have hne : (Finset.powersetCard b (Finset.univ : Finset (Fin n))).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by simpa using h.2)
    exact isMarkovKernel_finsetAvgKernel _ hne _
  · exact instIsMarkovKernelGdKernel f hf X_n η σ α

/-- Full-batch SGD (`b = n`, `1 ≤ n`) coincides with `gdKernel`. -/
theorem sgdKernel_batch_eq_n {X : Type*} {n d : ℕ} (hn : 1 ≤ n)
    (f : EuclideanSpace ℝ (Fin d) → X → ℝ) (hf : ∀ x : X, Differentiable ℝ (fun θ ↦ f θ x))
    (X_n : Fin n → X) (η σ α : ℝ) :
    sgdKernel f hf X_n n η σ α = gdKernel f hf X_n η σ α := by
  rw [sgdKernel]
  split_ifs with h
  · have hps : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
      simpa [Fintype.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
    ext θ A hA
    rw [finsetAvgKernel_apply, hps, Finset.card_singleton, Nat.cast_one, inv_one, one_smul,
      Finset.sum_singleton]
    have hst : stepKernel (minibatchDrift f X_n Finset.univ η)
        (measurable_minibatchDrift f hf X_n Finset.univ η) (scaledNoiseLaw d α σ) =
        gdKernel f hf X_n η σ α := by
      rw [gdKernel]
      ext y B hB
      rw [stepKernel_apply, stepKernel_apply, minibatchDrift_univ]
    rw [hst]
  · exact absurd ⟨hn, le_rfl⟩ h

/-- $k$-step marginal distribution $p_k = P^k \circ p_0$ of a Markov chain with transition kernel
$\kappa$ and initial distribution $p_0$. -/
def iterLaw {S : Type*} [MeasurableSpace S] (κ : Kernel S S) (p₀ : Measure S) (k : ℕ) :
    Measure S :=
  (κ ^ k : Kernel S S) ∘ₘ p₀

/-- Definitional unfolding for `iterLaw`. -/
theorem iterLaw_def {S : Type*} [MeasurableSpace S] (κ : Kernel S S) (p₀ : Measure S) (k : ℕ) :
    iterLaw κ p₀ k = (κ ^ k : Kernel S S) ∘ₘ p₀ := by rfl

@[simp]
theorem iterLaw_zero {S : Type*} [MeasurableSpace S] (κ : Kernel S S) (p₀ : Measure S) :
    iterLaw κ p₀ 0 = p₀ := by
  rw [iterLaw_def, pow_zero, Kernel.one_def, Measure.id_comp]

theorem iterLaw_succ {S : Type*} [MeasurableSpace S] (κ : Kernel S S) (p₀ : Measure S) (k : ℕ) :
    iterLaw κ p₀ (k + 1) = κ ∘ₘ iterLaw κ p₀ k := by
  rw [iterLaw_def, iterLaw_def, Nat.add_comm k 1, pow_add, pow_one]
  exact Measure.comp_assoc.symm

instance instIsProbabilityMeasureIterLaw {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (p₀ : Measure S) [IsProbabilityMeasure p₀] (k : ℕ) :
    IsProbabilityMeasure (iterLaw κ p₀ k) := by
  rw [iterLaw_def]
  infer_instance

/-- Polynomial-growth Lyapunov function $V_p(\theta) = (1 + \|\theta - \vartheta_\star\|^2)^{p / 2}$
centered at $\vartheta_\star$ (Eqs. (15)–(16)). -/
def lyapunovV {d : ℕ} (θstar : EuclideanSpace ℝ (Fin d)) (p : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖θ - θstar‖ ^ 2) ^ (p / 2)

/-- Definitional unfolding for `lyapunovV`. -/
theorem lyapunovV_def {d : ℕ} (θstar : EuclideanSpace ℝ (Fin d)) (p : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    lyapunovV θstar p θ = (1 + ‖θ - θstar‖ ^ 2) ^ (p / 2) := by rfl

theorem lyapunovV_pos {d : ℕ} (θstar : EuclideanSpace ℝ (Fin d)) (p : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : 0 < lyapunovV θstar p θ := by
  rw [lyapunovV_def]
  exact Real.rpow_pos_of_pos (by positivity) _

theorem lyapunovV_nonneg {d : ℕ} (θstar : EuclideanSpace ℝ (Fin d)) (p : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : 0 ≤ lyapunovV θstar p θ :=
  (lyapunovV_pos θstar p θ).le

theorem one_le_lyapunovV {d : ℕ} (θstar : EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp : 0 ≤ p)
    (θ : EuclideanSpace ℝ (Fin d)) : 1 ≤ lyapunovV θstar p θ := by
  rw [lyapunovV_def]
  exact Real.one_le_rpow (by linarith [sq_nonneg ‖θ - θstar‖]) (by positivity)

theorem continuous_lyapunovV {d : ℕ} (θstar : EuclideanSpace ℝ (Fin d)) (p : ℝ) :
    Continuous (lyapunovV θstar p) := by
  have heq : lyapunovV θstar p = fun θ ↦ (1 + ‖θ - θstar‖ ^ 2) ^ (p / 2) := by
    ext θ; rw [lyapunovV_def]
  rw [heq]
  exact Continuous.rpow_const
    (continuous_const.add ((continuous_id.sub continuous_const).norm.pow 2))
    fun θ ↦ Or.inl (by positivity)

theorem measurable_lyapunovV {d : ℕ} (θstar : EuclideanSpace ℝ (Fin d)) (p : ℝ) :
    Measurable (lyapunovV θstar p) :=
  (continuous_lyapunovV θstar p).measurable

end KernelsAndLyapunov

end Papers.arxiv_2403_02051

end
