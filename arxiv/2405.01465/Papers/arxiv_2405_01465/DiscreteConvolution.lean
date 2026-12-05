module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadhir Ben Rached, Håkon Hoel, and Johannes Vincent Meo, "A Fast and Accurate Numerical Method for
the Left Tail of Sums of Independent Random Variables", arXiv:2405.01465 (v1),
https://arxiv.org/abs/2405.01465. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Independence.ConvolutionPower
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Linear Convolution and Quadrature for Left-Tail Failure Probabilities

This module formalizes the continuous and discrete linear convolution operators, the
measure-theoretic probability bridge to sums of i.i.d. non-negative random variables, the
efficient binary-doubling convolution scheme, and the closed Newton--Cotes quadrature rules for
approximating the left-tail failure probability of sums of independent non-negative random
variables from Section 2, Remark 3, and Section 4.3 (Table 4) of Ben Rached, Hoel, and Meo
(arXiv:2405.01465v1).

## Main declarations

- `Papers.arxiv_2405_01465.causalConv`: Continuous-space causal linear convolution
  $(f * g)(x) = \int_0^x f(y) g(x - y) \, dy$.
- `Papers.arxiv_2405_01465.iteratedCausalConv`: $n$-fold continuous causal convolution
  $f^{*n}$ with $f^{*1} = f$ and $f^{*(n+1)} = f^{*n} * f$.
- `Papers.arxiv_2405_01465.failureProb`: Left-tail failure probability
  $\alpha = \int_0^\gamma f^{*n}(x) \, dx$.
- `Papers.arxiv_2405_01465.withDensity_conv_withDensity_causal`,
  `Papers.arxiv_2405_01465.convolutionPower_withDensity_eq_iteratedCausalConv`,
  `Papers.arxiv_2405_01465.hasLaw_sum_iteratedCausalConv`,
  `Papers.arxiv_2405_01465.measure_sum_lt_eq_failureProb`: Measure-theoretic convolution bridge
  establishing $f_{S_n} = f^{*n}$ and $\mathbb{P}(\sum_{i=1}^n X_i < \gamma) =
  \int_0^\gamma f^{*n}(x) \, dx$ for i.i.d. non-negative continuous random variables.
- `Papers.arxiv_2405_01465.convIntegrand`: Parametric convolution integrand
  $g(y; x) = f^{*k}(y) f^{*l}(x - y)$ and its endpoint vanishing / periodicity when $f(0) = 0$.
- `Papers.arxiv_2405_01465.meshStep`,
  `Papers.arxiv_2405_01465.meshNode`,
  `Papers.arxiv_2405_01465.sampleOnMesh`: Uniform mesh $x_j = j h$ with
  $h = \gamma / N$ and mesh sampling $\bar{f}(x_j) = f(x_j)$.
- `Papers.arxiv_2405_01465.discreteConv`,
  `Papers.arxiv_2405_01465.iteratedDiscreteConv`: Step-scaled discrete linear
  convolution $(\bar{g}_1 \circledast \bar{g}_2)(x_k) = h \sum_{j=0}^k \bar{g}_1(x_j)
  \bar{g}_2(x_{k-j})$, commutativity, associativity, addition law, and multi-index expansion.
- `Papers.arxiv_2405_01465.binaryDoublingConv`,
  `Papers.arxiv_2405_01465.fastDiscreteConvPow`,
  `Papers.arxiv_2405_01465.listDiscreteConv`: Binary-doubling and recursive
  logarithmic-step evaluation of $\bar{f}^{\circledast n}$, together with non-identically
  distributed list convolution.
- `Papers.arxiv_2405_01465.approxFailureProb`,
  `Papers.arxiv_2405_01465.trapezoidWeight`,
  `Papers.arxiv_2405_01465.simpsonWeight`,
  `Papers.arxiv_2405_01465.booleWeight`,
  `Papers.arxiv_2405_01465.trapezoidalDiscreteConv`: Closed Newton--Cotes failure
  probability approximations (Table 4) and the altered trapezoidal discrete convolution (Remark 3).

## Source correspondence

- `\label{sec:numericalMethod}`, `\eqref{eq:nConv}`:
  `causalConv`, `iteratedCausalConv`, `failureProb`, `withDensity_conv_withDensity_causal`,
  `convolutionPower_withDensity_eq_iteratedCausalConv`, `hasLaw_sum_iteratedCausalConv`,
  `measure_sum_lt_eq_failureProb`, `convIntegrand`, `convIntegrand_periodicity`.
- `\eqref{eq:fBar2}`, `\eqref{eq:associativeDiscreteConvProp}`:
  `meshStep`, `meshNode`, `sampleOnMesh`, `discreteConv`, `discreteConv_assoc`,
  `iteratedDiscreteConv`, `iteratedDiscreteConv_add`, `iteratedDiscreteConv_eq_multiIndex_sum`.
- `\label{sec:effComp}`, `\eqref{eq:discLinConv}`:
  `binaryDoublingConv`, `binaryDoublingConv_eq_iteratedDiscreteConv`, `fastDiscreteConvPow`,
  `fastDiscreteConvPow_eq_iteratedDiscreteConv`, `listDiscreteConv`, `listDiscreteConv_replicate`.
- `\eqref{eq:newtonCotesAlpha}`, `\label{tab:newton_cotes_formulas}`:
  `approxFailureProb`, `trapezoidWeight`, `trapezoidRuleSum`, `simpsonWeight`, `simpsonRuleSum`,
  `booleWeight`, `booleRuleSum`.
- `\label{rem:f_not_zero_at_zero}`, `\eqref{eq:discLinConv2}`:
  `trapezoidalDiscreteConv`, `trapezoidalDiscreteConv_eq_discreteConv_of_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01465

open scoped BigOperators

/-! ### 1. Continuous-space causal linear convolution and failure probability -/

/-- Continuous-space causal linear convolution $(f * g)(x) = \int_0^x f(y) g(x - y) \, dy$ of two
functions on $[0, \infty)$. -/
noncomputable def causalConv (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, f y * g (x - y)

/-- Definitional expansion of `causalConv`. -/
theorem causalConv_def (f g : ℝ → ℝ) (x : ℝ) :
    causalConv f g x = ∫ y in (0 : ℝ)..x, f y * g (x - y) := rfl

@[simp, grind =]
theorem causalConv_apply (f g : ℝ → ℝ) (x : ℝ) :
    causalConv f g x = ∫ y in (0 : ℝ)..x, f y * g (x - y) := rfl

/-- The causal linear convolution vanishes at $x = 0$. -/
theorem causalConv_zero_right (f g : ℝ → ℝ) : causalConv f g 0 = 0 := by simp [causalConv]

/-- Continuous-space causal linear convolution is commutative: $(f * g)(x) = (g * f)(x)$. -/
theorem causalConv_comm (f g : ℝ → ℝ) (x : ℝ) : causalConv f g x = causalConv g f x := by
  unfold causalConv
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := x)
    (fun y ↦ f (x - y) * g y) x
  simp only [sub_sub_cancel, sub_self, sub_zero] at hsub
  rw [hsub]; congr 1; ext y; ring

/-- If $f$ and $g$ are non-negative on $[0, x]$ with $0 \le x$, then their causal convolution
$(f * g)(x)$ is non-negative. -/
theorem causalConv_nonneg {f g : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf : ∀ y ∈ Set.Icc 0 x, 0 ≤ f y) (hg : ∀ y ∈ Set.Icc 0 x, 0 ≤ g y) :
    0 ≤ causalConv f g x := by
  refine intervalIntegral.integral_nonneg hx fun y ⟨hy0, hyx⟩ ↦ ?_
  exact mul_nonneg (hf y ⟨hy0, hyx⟩) (hg (x - y) ⟨sub_nonneg.mpr hyx, sub_le_self x hy0⟩)

/-- The $n$-fold continuous causal convolution $f^{*n}$, defined so that $f^{*0} = f$, $f^{*1} = f$,
and $f^{*(n+1)} = f^{*n} * f$ for $n \ge 1$. -/
noncomputable def iteratedCausalConv (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | 1 => f
  | n + 2 => causalConv (iteratedCausalConv f (n + 1)) f

@[simp, grind =]
theorem iteratedCausalConv_zero (f : ℝ → ℝ) : iteratedCausalConv f 0 = f := rfl

@[simp, grind =]
theorem iteratedCausalConv_one (f : ℝ → ℝ) : iteratedCausalConv f 1 = f := rfl

/-- Recurrence $f^{*(n+1)} = f^{*n} * f$ for all $n \ge 1$. -/
theorem iteratedCausalConv_succ (f : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    iteratedCausalConv f (n + 1) = causalConv (iteratedCausalConv f n) f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_comm 1 k]; rfl

@[simp, grind =]
theorem iteratedCausalConv_two (f : ℝ → ℝ) : iteratedCausalConv f 2 = causalConv f f := rfl

/-- For every $n \ge 2$, the $n$-fold continuous causal convolution vanishes at $0$. -/
theorem iteratedCausalConv_zero_apply_of_two_le (f : ℝ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    iteratedCausalConv f n 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_comm 2 k]; simp [iteratedCausalConv]

/-- If $f(0) = 0$, then $f^{*n}(0) = 0$ for all $n \in \mathbb{N}$. -/
theorem iteratedCausalConv_zero_apply_of_eq_zero {f : ℝ → ℝ} (hf0 : f 0 = 0) (n : ℕ) :
    iteratedCausalConv f n 0 = 0 := by
  match n with
  | 0 | 1 => exact hf0
  | k + 2 => exact causalConv_zero_right _ _

/-- If $f$ is non-negative on $[0, \gamma]$, then $f^{*n}(x) \ge 0$ for all $n \in \mathbb{N}$ and
$x \in [0, \gamma]$. -/
theorem iteratedCausalConv_nonneg {f : ℝ → ℝ} {γ : ℝ}
    (hf : ∀ y ∈ Set.Icc 0 γ, 0 ≤ f y) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 γ) :
    0 ≤ iteratedCausalConv f n x := by
  induction n generalizing x with
  | zero => exact hf x hx
  | succ m ih =>
    cases m with
    | zero => exact hf x hx
    | succ k =>
      exact causalConv_nonneg hx.1 (fun y hy ↦ ih ⟨hy.1, le_trans hy.2 hx.2⟩)
        (fun y hy ↦ hf y ⟨hy.1, le_trans hy.2 hx.2⟩)

/-- The left-tail failure probability $\alpha = \int_0^\gamma f^{*n}(x) \, dx$ for the sum of $n$
independent and identically distributed random variables with density $f$. -/
noncomputable def failureProb (f : ℝ → ℝ) (n : ℕ) (γ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..γ, iteratedCausalConv f n x

/-- Definitional expansion of `failureProb`. -/
theorem failureProb_def (f : ℝ → ℝ) (n : ℕ) (γ : ℝ) :
    failureProb f n γ = ∫ x in (0 : ℝ)..γ, iteratedCausalConv f n x := rfl

@[simp, grind =]
theorem failureProb_apply (f : ℝ → ℝ) (n : ℕ) (γ : ℝ) :
    failureProb f n γ = ∫ x in (0 : ℝ)..γ, iteratedCausalConv f n x := rfl

/-- The failure probability at threshold $\gamma = 0$ is $0$. -/
theorem failureProb_zero (f : ℝ → ℝ) (n : ℕ) : failureProb f n 0 = 0 := by simp [failureProb]

/-- If $f$ is non-negative on $[0, \gamma]$ with $\gamma \ge 0$, then the failure probability
$\alpha = \int_0^\gamma f^{*n}(x) \, dx$ is non-negative. -/
theorem failureProb_nonneg {f : ℝ → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hf : ∀ y ∈ Set.Icc 0 γ, 0 ≤ f y) (n : ℕ) : 0 ≤ failureProb f n γ :=
  intervalIntegral.integral_nonneg hγ fun _ hx ↦ iteratedCausalConv_nonneg hf n hx

/-- The parametric convolution integrand $g(y; x) = f^{*k}(y) f^{*l}(x - y)$ appearing in the
decomposition $f^{*(k+l)}(x) = \int_0^x f^{*k}(y) f^{*l}(x - y) \, dy$. -/
noncomputable def convIntegrand (f : ℝ → ℝ) (k l : ℕ) (x y : ℝ) : ℝ :=
  iteratedCausalConv f k y * iteratedCausalConv f l (x - y)

/-- Definitional expansion of `convIntegrand`. -/
theorem convIntegrand_def (f : ℝ → ℝ) (k l : ℕ) (x y : ℝ) :
    convIntegrand f k l x y = iteratedCausalConv f k y * iteratedCausalConv f l (x - y) := rfl

@[simp, grind =]
theorem convIntegrand_apply (f : ℝ → ℝ) (k l : ℕ) (x y : ℝ) :
    convIntegrand f k l x y = iteratedCausalConv f k y * iteratedCausalConv f l (x - y) := rfl

/-- When $f(0) = 0$, the convolution integrand $g(y; x) = f^{*k}(y) f^{*l}(x - y)$ vanishes at the
left endpoint $y = 0$. -/
theorem convIntegrand_zero_right {f : ℝ → ℝ} (hf0 : f 0 = 0) (k l : ℕ) (x : ℝ) :
    convIntegrand f k l x 0 = 0 := by
  simp [convIntegrand, iteratedCausalConv_zero_apply_of_eq_zero hf0 k]

/-- When $f(0) = 0$, the convolution integrand $g(y; x) = f^{*k}(y) f^{*l}(x - y)$ vanishes at the
right endpoint $y = x$. -/
theorem convIntegrand_self {f : ℝ → ℝ} (hf0 : f 0 = 0) (k l : ℕ) (x : ℝ) :
    convIntegrand f k l x x = 0 := by
  simp [convIntegrand, iteratedCausalConv_zero_apply_of_eq_zero hf0 l]

/-- Periodicity of the convolution integrand on $[0, x]$ when $f(0) = 0$:
$g(0; x) = g(x; x) = 0$. -/
theorem convIntegrand_periodicity {f : ℝ → ℝ} (hf0 : f 0 = 0) (k l : ℕ) (x : ℝ) :
    convIntegrand f k l x 0 = convIntegrand f k l x x := by
  rw [convIntegrand_zero_right hf0, convIntegrand_self hf0]

/-- Integrating the convolution integrand $g(y; x) = f^{*n}(y) f^{*1}(x - y)$ over $[0, x]$ produces
$f^{*(n+1)}(x)$ for all $n \ge 1$. -/
theorem integral_convIntegrand_eq_iteratedCausalConv_succ (f : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (x : ℝ) :
    (∫ y in (0 : ℝ)..x, convIntegrand f n 1 x y) = iteratedCausalConv f (n + 1) x := by
  rw [iteratedCausalConv_succ f hn]
  rfl

/-! ### 2. Uniform mesh and discrete linear convolution -/

/-- Step size $h = \gamma / N$ of the uniform mesh on $[0, \gamma]$ with $N$ subintervals. -/
noncomputable def meshStep (γ : ℝ) (N : ℕ) : ℝ :=
  γ / (N : ℝ)

/-- Definitional expansion of `meshStep`. -/
theorem meshStep_def (γ : ℝ) (N : ℕ) : meshStep γ N = γ / (N : ℝ) := rfl

/-- The $j$-th node $x_j = j h$ of the uniform mesh on $[0, \gamma]$ with step size
$h = \gamma / N$. -/
noncomputable def meshNode (γ : ℝ) (N j : ℕ) : ℝ :=
  (j : ℝ) * meshStep γ N

/-- Definitional expansion of `meshNode`. -/
theorem meshNode_def (γ : ℝ) (N j : ℕ) : meshNode γ N j = (j : ℝ) * meshStep γ N := rfl

@[simp, grind =]
theorem meshNode_zero (γ : ℝ) (N : ℕ) : meshNode γ N 0 = 0 := by simp [meshNode]

/-- For $N > 0$, the $N$-th node of the uniform mesh is $x_N = \gamma$. -/
theorem meshNode_self {γ : ℝ} {N : ℕ} (hN : 0 < N) : meshNode γ N N = γ := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp [meshNode, meshStep, mul_div_cancel₀ _ hN']

/-- Additivity of mesh nodes in the index: $x_{j + k} = x_j + x_k$. -/
theorem meshNode_add (γ : ℝ) (N j k : ℕ) :
    meshNode γ N (j + k) = meshNode γ N j + meshNode γ N k := by
  simp [meshNode, Nat.cast_add, add_mul]

/-- Shift invariance of uniform mesh nodes: $x_{k - j} = x_k - x_j$ for $j \le k$. -/
theorem meshNode_sub {γ : ℝ} {N j k : ℕ} (hjk : j ≤ k) :
    meshNode γ N (k - j) = meshNode γ N k - meshNode γ N j := by
  simp [meshNode, Nat.cast_sub hjk, sub_mul]

/-- The mesh step $h = \gamma / N$ is non-negative when $\gamma \ge 0$. -/
theorem meshStep_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ) : 0 ≤ meshStep γ N :=
  div_nonneg hγ (Nat.cast_nonneg N)

/-- The mesh step $h = \gamma / N$ is strictly positive when $\gamma > 0$ and $N > 0$. -/
theorem meshStep_pos {γ : ℝ} {N : ℕ} (hγ : 0 < γ) (hN : 0 < N) : 0 < meshStep γ N :=
  div_pos hγ (Nat.cast_pos.mpr hN)

/-- Every mesh node $x_j$ is non-negative when $\gamma \ge 0$. -/
theorem meshNode_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (N j : ℕ) : 0 ≤ meshNode γ N j :=
  mul_nonneg (Nat.cast_nonneg j) (meshStep_nonneg hγ N)

/-- Monotonicity of mesh nodes $x_j \le x_k$ for $j \le k$ when $\gamma \ge 0$. -/
theorem meshNode_le_of_le {γ : ℝ} (hγ : 0 ≤ γ) {N j k : ℕ} (hjk : j ≤ k) :
    meshNode γ N j ≤ meshNode γ N k :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) (meshStep_nonneg hγ N)

/-- For $\gamma \ge 0$ and $j \le N$, the mesh node $x_j$ lies in $[0, \gamma]$. -/
theorem meshNode_mem_Icc {γ : ℝ} (hγ : 0 ≤ γ) {N j : ℕ} (hj : j ≤ N) :
    meshNode γ N j ∈ Set.Icc 0 γ := by
  refine ⟨meshNode_nonneg hγ N j, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [meshNode, meshStep, hγ]
  · exact (meshNode_le_of_le hγ hj).trans_eq (meshNode_self hN)

/-- Discrete sampling $\bar{f}(x_j) = f(x_j)$ of a continuous function $f : \mathbb{R} \to
\mathbb{R}$ on the uniform mesh $x_j = j \gamma / N$. -/
noncomputable def sampleOnMesh (f : ℝ → ℝ) (γ : ℝ) (N j : ℕ) : ℝ :=
  f (meshNode γ N j)

/-- Definitional expansion of `sampleOnMesh`. -/
theorem sampleOnMesh_def (f : ℝ → ℝ) (γ : ℝ) (N j : ℕ) :
    sampleOnMesh f γ N j = f (meshNode γ N j) := rfl

@[simp, grind =]
theorem sampleOnMesh_apply (f : ℝ → ℝ) (γ : ℝ) (N j : ℕ) :
    sampleOnMesh f γ N j = f (meshNode γ N j) := rfl

/-- Sampling at the first mesh node $j = 0$ evaluates $f(0)$. -/
theorem sampleOnMesh_zero (f : ℝ → ℝ) (γ : ℝ) (N : ℕ) :
    sampleOnMesh f γ N 0 = f 0 := by simp [sampleOnMesh]

/-- Step-scaled discrete linear convolution
$(\bar{g}_1 \circledast \bar{g}_2)(x_k) = h \sum_{j=0}^k \bar{g}_1(x_j) \bar{g}_2(x_{k - j})$. -/
noncomputable def discreteConv (h : ℝ) (g₁ g₂ : ℕ → ℝ) (k : ℕ) : ℝ :=
  h * ∑ j ∈ Finset.range (k + 1), g₁ j * g₂ (k - j)

/-- Definitional expansion of `discreteConv`. -/
theorem discreteConv_def (h : ℝ) (g₁ g₂ : ℕ → ℝ) (k : ℕ) :
    discreteConv h g₁ g₂ k = h * ∑ j ∈ Finset.range (k + 1), g₁ j * g₂ (k - j) := rfl

@[simp, grind =]
theorem discreteConv_apply (h : ℝ) (g₁ g₂ : ℕ → ℝ) (k : ℕ) :
    discreteConv h g₁ g₂ k = h * ∑ j ∈ Finset.range (k + 1), g₁ j * g₂ (k - j) := rfl

/-- Evaluation of the discrete linear convolution at index $k = 0$. -/
theorem discreteConv_zero_apply (h : ℝ) (g₁ g₂ : ℕ → ℝ) :
    discreteConv h g₁ g₂ 0 = h * (g₁ 0 * g₂ 0) := by simp [discreteConv]

/-- If $\bar{g}_1(0) = 0$, then $(\bar{g}_1 \circledast \bar{g}_2)(0) = 0$. -/
theorem discreteConv_zero_of_left_zero {h : ℝ} {g₁ g₂ : ℕ → ℝ} (hg₁ : g₁ 0 = 0) :
    discreteConv h g₁ g₂ 0 = 0 := by simp [hg₁]

/-- Commutativity of discrete linear convolution:
$\bar{g}_1 \circledast \bar{g}_2 = \bar{g}_2 \circledast \bar{g}_1$. -/
theorem discreteConv_comm (h : ℝ) (g₁ g₂ : ℕ → ℝ) :
    discreteConv h g₁ g₂ = discreteConv h g₂ g₁ := by
  ext k; unfold discreteConv; congr 1
  rw [← Finset.sum_range_reflect (fun j ↦ g₁ j * g₂ (k - j)) (k + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp [Nat.sub_sub_self hjk, mul_comm]

private lemma sum_range_sum_range_sub (F : ℕ → ℕ → ℝ) (k : ℕ) :
    (∑ m ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (m + 1), F j (m - j)) =
      ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1), F j l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k + 1), ih,
      Finset.sum_range_succ (fun j ↦ F j (k + 1 - j)) (k + 1),
      Finset.sum_range_succ (fun j ↦ ∑ l ∈ Finset.range (k + 1 - j + 1), F j l) (k + 1)]
    simp only [Nat.sub_self, zero_add, Finset.sum_range_one]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.succ_sub hjk, Finset.sum_range_succ _ (k - j + 1)]

/-- Associativity of discrete linear convolution:
$(\bar{g}_1 \circledast \bar{g}_2) \circledast \bar{g}_3 =
\bar{g}_1 \circledast (\bar{g}_2 \circledast \bar{g}_3)$. -/
theorem discreteConv_assoc (h : ℝ) (g₁ g₂ g₃ : ℕ → ℝ) :
    discreteConv h (discreteConv h g₁ g₂) g₃ = discreteConv h g₁ (discreteConv h g₂ g₃) := by
  ext k; simp only [discreteConv_apply]
  have hL :
      (∑ m ∈ Finset.range (k + 1),
          (h * ∑ j ∈ Finset.range (m + 1), g₁ j * g₂ (m - j)) * g₃ (k - m)) =
        h * ∑ m ∈ Finset.range (k + 1),
          ∑ j ∈ Finset.range (m + 1), g₁ j * g₂ (m - j) * g₃ (k - (j + (m - j))) := by
    symm; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have hR :
      (∑ j ∈ Finset.range (k + 1),
          g₁ j * (h * ∑ l ∈ Finset.range (k - j + 1), g₂ l * g₃ (k - j - l))) =
        h * ∑ j ∈ Finset.range (k + 1),
          ∑ l ∈ Finset.range (k - j + 1), g₁ j * g₂ l * g₃ (k - (j + l)) := by
    symm; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Nat.sub_sub]; ring
  rw [hL, hR, sum_range_sum_range_sub (fun j l ↦ g₁ j * g₂ l * g₃ (k - (j + l))) k]

/-- Non-negativity of discrete linear convolution for non-negative step size $h \ge 0$ and
non-negative sequences on $\{0, \ldots, k\}$. -/
theorem discreteConv_nonneg {h : ℝ} (hh : 0 ≤ h) {g₁ g₂ : ℕ → ℝ} {k : ℕ}
    (hg₁ : ∀ j ≤ k, 0 ≤ g₁ j) (hg₂ : ∀ j ≤ k, 0 ≤ g₂ j) :
    0 ≤ discreteConv h g₁ g₂ k := by
  refine mul_nonneg hh (Finset.sum_nonneg fun j hj ↦ ?_)
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact mul_nonneg (hg₁ j hjk) (hg₂ (k - j) (Nat.sub_le k j))

/-- The $n$-fold discrete linear convolution $\bar{g}^{\circledast n}$ scaled by step size $h$,
defined so that $\bar{g}^{\circledast 0} = \bar{g}$, $\bar{g}^{\circledast 1} = \bar{g}$, and
$\bar{g}^{\circledast (n+1)} = \bar{g}^{\circledast n} \circledast \bar{g}$ for $n \ge 1$. -/
noncomputable def iteratedDiscreteConv (h : ℝ) (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => g
  | 1 => g
  | n + 2 => discreteConv h (iteratedDiscreteConv h g (n + 1)) g

@[simp, grind =]
theorem iteratedDiscreteConv_zero (h : ℝ) (g : ℕ → ℝ) : iteratedDiscreteConv h g 0 = g := rfl

@[simp, grind =]
theorem iteratedDiscreteConv_one (h : ℝ) (g : ℕ → ℝ) : iteratedDiscreteConv h g 1 = g := rfl

/-- Recurrence $\bar{g}^{\circledast (n+1)} = \bar{g}^{\circledast n} \circledast \bar{g}$ for all
$n \ge 1$. -/
theorem iteratedDiscreteConv_succ (h : ℝ) (g : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDiscreteConv h g (n + 1) = discreteConv h (iteratedDiscreteConv h g n) g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_comm 1 k]; rfl

@[simp, grind =]
theorem iteratedDiscreteConv_two (h : ℝ) (g : ℕ → ℝ) :
    iteratedDiscreteConv h g 2 = discreteConv h g g := rfl

/-- Semigroup addition law for iterated discrete linear convolution:
$\bar{g}^{\circledast (a + b)} = \bar{g}^{\circledast a} \circledast \bar{g}^{\circledast b}$ for
all $a, b \ge 1$. -/
theorem iteratedDiscreteConv_add (h : ℝ) (g : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    iteratedDiscreteConv h g (a + b) =
      discreteConv h (iteratedDiscreteConv h g a) (iteratedDiscreteConv h g b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  induction d with
  | zero => simp [iteratedDiscreteConv_succ h g ha]
  | succ d ih =>
    have h1d : 1 ≤ 1 + d := Nat.le_add_right 1 d
    have had : 1 ≤ a + (1 + d) := le_trans ha (Nat.le_add_right a (1 + d))
    have hadd1 : a + (1 + (d + 1)) = (a + (1 + d)) + 1 := by omega
    have hadd2 : 1 + (d + 1) = (1 + d) + 1 := by omega
    rw [hadd1, hadd2, iteratedDiscreteConv_succ h g had, ih h1d,
      discreteConv_assoc, ← iteratedDiscreteConv_succ h g h1d]

private lemma multiIndex_sum_one (g : ℕ → ℝ) (k : ℕ) :
    (∑ idx ∈ Finset.univ.filter (fun idx : Fin 1 → Fin (k + 1) ↦ ∑ i : Fin 1, (idx i : ℕ) = k),
        ∏ i : Fin 1, g (idx i : ℕ)) = g k := by
  let idx₀ : Fin 1 → Fin (k + 1) := fun _ ↦ ⟨k, Nat.lt_succ_self k⟩
  have hfilter :
      Finset.univ.filter (fun idx : Fin 1 → Fin (k + 1) ↦ ∑ i : Fin 1, (idx i : ℕ) = k) =
        {idx₀} := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one, Finset.mem_singleton]
    refine ⟨fun h ↦ funext fun i ↦ ?_, by rintro rfl; rfl⟩
    rw [Fin.eq_zero i]; exact Fin.ext h
  rw [hfilter, Finset.sum_singleton, Fin.prod_univ_one]

private lemma multiIndex_sum_castLE (g : ℕ → ℝ) (n : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    (∑ idx ∈ Finset.univ.filter (fun idx : Fin n → Fin (j + 1) ↦ ∑ i : Fin n, (idx i : ℕ) = j),
        ∏ i : Fin n, g (idx i : ℕ)) =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin n → Fin (k + 1) ↦ ∑ i : Fin n, (idx i : ℕ) = j),
        ∏ i : Fin n, g (idx i : ℕ) := by
  refine Finset.sum_bij
    (fun (idx : Fin n → Fin (j + 1)) _ i ↦ Fin.castLE (Nat.succ_le_succ hjk) (idx i))
    ?_ ?_ ?_ ?_
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
    exact hidx
  · intro idx₁ _ idx₂ _ h
    funext i
    have hi : (Fin.castLE (Nat.succ_le_succ hjk) (idx₁ i) : ℕ) =
        (Fin.castLE (Nat.succ_le_succ hjk) (idx₂ i) : ℕ) :=
      congr_arg Fin.val (congr_fun h i)
    exact Fin.ext hi
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    have hlt : ∀ i : Fin n, (idx i : ℕ) < j + 1 := by
      intro i
      have hle : (idx i : ℕ) ≤ ∑ i' : Fin n, (idx i' : ℕ) :=
        Finset.single_le_sum (fun i' _ ↦ Nat.zero_le (idx i' : ℕ)) (Finset.mem_univ i)
      omega
    refine ⟨fun i ↦ ⟨(idx i : ℕ), hlt i⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hidx
    · funext i
      rfl
  · intro idx _
    rfl

private lemma multiIndex_sum_succ (g : ℕ → ℝ) (n k : ℕ) :
    (∑ idx ∈ Finset.univ.filter
        (fun idx : Fin (n + 1) → Fin (k + 1) ↦ ∑ i : Fin (n + 1), (idx i : ℕ) = k),
        ∏ i : Fin (n + 1), g (idx i : ℕ)) =
      ∑ j ∈ Finset.range (k + 1),
        (∑ idx ∈ Finset.univ.filter
            (fun idx : Fin n → Fin (k + 1) ↦ ∑ i : Fin n, (idx i : ℕ) = j),
            ∏ i : Fin n, g (idx i : ℕ)) * g (k - j) := by
  have hfibre :
      (∑ j ∈ Finset.range (k + 1),
          (∑ idx ∈ Finset.univ.filter
              (fun idx : Fin n → Fin (k + 1) ↦ ∑ i : Fin n, (idx i : ℕ) = j),
              ∏ i : Fin n, g (idx i : ℕ)) * g (k - j)) =
        ∑ p ∈ (Finset.range (k + 1)).sigma (fun j ↦
            Finset.univ.filter
              (fun idx : Fin n → Fin (k + 1) ↦ ∑ i : Fin n, (idx i : ℕ) = j)),
          (∏ i : Fin n, g (p.2 i : ℕ)) * g (k - p.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hfibre]
  refine Finset.sum_bij
    (fun (idx : Fin (n + 1) → Fin (k + 1)) _ ↦
      ⟨∑ i : Fin n, (idx (Fin.castSucc i) : ℕ), fun i ↦ idx (Fin.castSucc i)⟩)
    ?_ ?_ ?_ ?_
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_castSucc] at hidx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, and_true]
    omega
  · intro idx₁ hidx₁ idx₂ hidx₂ h
    simp only [Sigma.mk.inj_iff] at h
    rcases h with ⟨hsum, hfun⟩
    have hfun' : (fun i : Fin n ↦ idx₁ (Fin.castSucc i)) =
        (fun i : Fin n ↦ idx₂ (Fin.castSucc i)) := eq_of_heq hfun
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_castSucc] at hidx₁ hidx₂
    funext i
    refine Fin.lastCases ?_ (fun i₀ ↦ congr_fun hfun' i₀) i
    exact Fin.ext (by omega)
  · rintro ⟨j, idx₀⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    rcases hp with ⟨hj, hsum⟩
    have hkj : k - j < k + 1 := by omega
    let lastVal : Fin (k + 1) := ⟨k - j, hkj⟩
    let idx : Fin (n + 1) → Fin (k + 1) := Fin.snoc idx₀ lastVal
    refine ⟨idx, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_castSucc]
      simp only [idx, Fin.snoc_castSucc, Fin.snoc_last, lastVal]
      omega
    · ext
      · simp [idx, hsum]
      · exact heq_of_eq (funext fun i ↦ by simp [idx])
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_castSucc] at hidx
    rw [Fin.prod_univ_castSucc]
    have hlast : (idx (Fin.last n) : ℕ) = k - ∑ i : Fin n, (idx (Fin.castSucc i) : ℕ) := by
      omega
    rw [hlast]

/-- Multinomial / multi-index expansion of the $n$-fold discrete linear convolution (Equation (3)):
$\bar{g}^{\circledast n}(x_k) =
h^{n-1} \sum_{j_1 + \cdots + j_n = k} \prod_{i=1}^n \bar{g}(x_{j_i})$
for all $n \ge 1$. -/
theorem iteratedDiscreteConv_eq_multiIndex_sum (h : ℝ) (g : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    iteratedDiscreteConv h g n k =
      h ^ (n - 1) *
        ∑ idx ∈ Finset.univ.filter
            (fun idx : Fin n → Fin (k + 1) ↦ ∑ i : Fin n, (idx i : ℕ) = k),
          ∏ i : Fin n, g (idx i : ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m generalizing k with
  | zero =>
    rw [Nat.add_zero, iteratedDiscreteConv_one, Nat.sub_self, pow_zero, one_mul,
      multiIndex_sum_one]
  | succ m ih =>
    have h1m : 1 ≤ 1 + m := Nat.le_add_right 1 m
    have hadd : 1 + (m + 1) = (1 + m) + 1 := by omega
    have hsub : (1 + m) + 1 - 1 = (1 + m - 1) + 1 := by omega
    rw [hadd, iteratedDiscreteConv_succ h g h1m, discreteConv_apply, hsub,
      multiIndex_sum_succ g (1 + m) k, pow_succ', mul_assoc]
    congr 1
    symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [ih j h1m, multiIndex_sum_castLE g (1 + m) hjk, mul_assoc]

/-- If $\bar{g}(0) = 0$, then $\bar{g}^{\circledast n}(0) = 0$ for all $n \in \mathbb{N}$. -/
theorem iteratedDiscreteConv_zero_of_zero {h : ℝ} {g : ℕ → ℝ} (hg0 : g 0 = 0) (n : ℕ) :
    iteratedDiscreteConv h g n 0 = 0 := by
  induction n with
  | zero => exact hg0
  | succ m ih =>
    cases m with
    | zero => exact hg0
    | succ k =>
      change discreteConv h (iteratedDiscreteConv h g (k + 1)) g 0 = 0
      exact discreteConv_zero_of_left_zero ih

/-- If $h \ge 0$ and $\bar{g}(j) \ge 0$ for all $j \le k$, then
$\bar{g}^{\circledast n}(k) \ge 0$ for all $n \in \mathbb{N}$. -/
theorem iteratedDiscreteConv_nonneg {h : ℝ} (hh : 0 ≤ h) {g : ℕ → ℝ} {k : ℕ}
    (hg : ∀ j ≤ k, 0 ≤ g j) (n : ℕ) :
    0 ≤ iteratedDiscreteConv h g n k := by
  induction n generalizing k with
  | zero => exact hg k le_rfl
  | succ m ih =>
    cases m with
    | zero => exact hg k le_rfl
    | succ l =>
      change 0 ≤ discreteConv h (iteratedDiscreteConv h g (l + 1)) g k
      exact discreteConv_nonneg hh (fun j hj ↦ ih fun i hi ↦ hg i (le_trans hi hj)) hg

/-! ### 3. Efficient binary-doubling computation and non-i.i.d. list convolution -/

/-- Binary-doubling discrete convolution sequence $\bar{g}^{\circledast 2^\ell}$, defined by
$\bar{g}^{\circledast 2^0} = \bar{g}$ and
$\bar{g}^{\circledast 2^{\ell+1}} = \bar{g}^{\circledast 2^\ell} \circledast
\bar{g}^{\circledast 2^\ell}$. -/
noncomputable def binaryDoublingConv (h : ℝ) (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => g
  | ℓ + 1 => discreteConv h (binaryDoublingConv h g ℓ) (binaryDoublingConv h g ℓ)

@[simp, grind =]
theorem binaryDoublingConv_zero (h : ℝ) (g : ℕ → ℝ) : binaryDoublingConv h g 0 = g := rfl

@[simp, grind =]
theorem binaryDoublingConv_succ (h : ℝ) (g : ℕ → ℝ) (ℓ : ℕ) :
    binaryDoublingConv h g (ℓ + 1) =
      discreteConv h (binaryDoublingConv h g ℓ) (binaryDoublingConv h g ℓ) := rfl

/-- The $\ell$-th binary-doubling iterate equals the $2^\ell$-fold discrete linear convolution
$\bar{g}^{\circledast 2^\ell}$. -/
theorem binaryDoublingConv_eq_iteratedDiscreteConv (h : ℝ) (g : ℕ → ℝ) (ℓ : ℕ) :
    binaryDoublingConv h g ℓ = iteratedDiscreteConv h g (2 ^ ℓ) := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    have hpos : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    rw [binaryDoublingConv_succ, ih, pow_succ, Nat.mul_two, iteratedDiscreteConv_add h g hpos hpos]

/-- Fast logarithmic-depth evaluation of $\bar{g}^{\circledast n}$ using binary doubling
$m = \lfloor \log_2 n \rfloor$ and remainder convolution $\bar{g}^{\circledast 2^m} \circledast
\bar{g}^{\circledast (n - 2^m)}$. -/
noncomputable def fastDiscreteConvPow (h : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℕ → ℝ :=
  if hle : n ≤ 1 then g
  else
    let m := Nat.log 2 n
    if 2 ^ m = n then binaryDoublingConv h g m
    else
      have : n - 2 ^ m < n := Nat.sub_lt (by omega) (Nat.two_pow_pos m)
      discreteConv h (binaryDoublingConv h g m) (fastDiscreteConvPow h g (n - 2 ^ m))
termination_by n

/-- Definitional unfolding of `fastDiscreteConvPow`. -/
theorem fastDiscreteConvPow_def (h : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    fastDiscreteConvPow h g n =
      if _hle : n ≤ 1 then g
      else
        let m := Nat.log 2 n
        if 2 ^ m = n then binaryDoublingConv h g m
        else
          discreteConv h (binaryDoublingConv h g m) (fastDiscreteConvPow h g (n - 2 ^ m)) := by
  rw [fastDiscreteConvPow]

/-- The fast binary-doubling algorithm `fastDiscreteConvPow` computes the exact $n$-fold discrete
linear convolution $\bar{g}^{\circledast n}$ for every $n \in \mathbb{N}$. -/
theorem fastDiscreteConvPow_eq_iteratedDiscreteConv (h : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    fastDiscreteConvPow h g n = iteratedDiscreteConv h g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [fastDiscreteConvPow]
    split_ifs with hle
    · interval_cases n <;> rfl
    · dsimp only
      split_ifs with hpow
      · rw [binaryDoublingConv_eq_iteratedDiscreteConv, hpow]
      · set m := Nat.log 2 n
        have hpow_le : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
        have hsub_lt : n - 2 ^ m < n := Nat.sub_lt (by omega) (Nat.two_pow_pos m)
        rw [binaryDoublingConv_eq_iteratedDiscreteConv, ih (n - 2 ^ m) hsub_lt,
          ← iteratedDiscreteConv_add h g Nat.one_le_two_pow (by omega), Nat.add_sub_of_le hpow_le]

/-- Discrete linear convolution of a list of density samples $[\bar{g}_1, \ldots, \bar{g}_n]$ for
sums of independent (not necessarily identically distributed) random variables. -/
noncomputable def listDiscreteConv (h : ℝ) : List (ℕ → ℝ) → ℕ → ℝ
  | [] => fun _ ↦ 0
  | [g] => g
  | g₁ :: g₂ :: gs => discreteConv h g₁ (listDiscreteConv h (g₂ :: gs))

@[simp, grind =]
theorem listDiscreteConv_nil (h : ℝ) : listDiscreteConv h [] = fun _ ↦ 0 := rfl

@[simp, grind =]
theorem listDiscreteConv_singleton (h : ℝ) (g : ℕ → ℝ) : listDiscreteConv h [g] = g := rfl

@[simp, grind =]
theorem listDiscreteConv_cons_cons (h : ℝ) (g₁ g₂ : ℕ → ℝ) (gs : List (ℕ → ℝ)) :
    listDiscreteConv h (g₁ :: g₂ :: gs) =
      discreteConv h g₁ (listDiscreteConv h (g₂ :: gs)) := rfl

/-- For an i.i.d. family of length $n \ge 1$, the list discrete convolution of $n$ copies of
$\bar{g}$ coincides with the $n$-fold discrete convolution $\bar{g}^{\circledast n}$. -/
theorem listDiscreteConv_replicate (h : ℝ) (g : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    listDiscreteConv h (List.replicate n g) = iteratedDiscreteConv h g n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1m : 1 ≤ 1 + m := Nat.le_add_right 1 m
    have hrep : List.replicate (1 + (m + 1)) g = g :: g :: List.replicate m g := by
      rw [Nat.add_comm 1 (m + 1), List.replicate_succ, List.replicate_succ]
    have hrep' : g :: List.replicate m g = List.replicate (1 + m) g := by
      rw [Nat.add_comm 1 m, List.replicate_succ]
    have hadd : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [hrep, listDiscreteConv_cons_cons, hrep', ih h1m, hadd,
      iteratedDiscreteConv_succ h g h1m, discreteConv_comm]

/-! ### 4. Closed Newton--Cotes failure probability approximation and Remark 3 -/

/-- Closed Newton--Cotes approximation
$\bar{\alpha}_N = \sum_{j=0}^N w_j \bar{g}^{\circledast n}(x_j)$ of the failure probability
$\alpha$. -/
noncomputable def approxFailureProb (w : ℕ → ℝ) (h : ℝ) (g : ℕ → ℝ) (n N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), w j * iteratedDiscreteConv h g n j

/-- Definitional expansion of `approxFailureProb`. -/
theorem approxFailureProb_def (w : ℕ → ℝ) (h : ℝ) (g : ℕ → ℝ) (n N : ℕ) :
    approxFailureProb w h g n N =
      ∑ j ∈ Finset.range (N + 1), w j * iteratedDiscreteConv h g n j := rfl

@[simp, grind =]
theorem approxFailureProb_apply (w : ℕ → ℝ) (h : ℝ) (g : ℕ → ℝ) (n N : ℕ) :
    approxFailureProb w h g n N =
      ∑ j ∈ Finset.range (N + 1), w j * iteratedDiscreteConv h g n j := rfl

/-- If the quadrature weights $w_j$, step size $h$, and sampled values $\bar{g}(j)$ are
non-negative on $\{0, \ldots, N\}$, then the approximated failure probability $\bar{\alpha}_N$ is
non-negative. -/
theorem approxFailureProb_nonneg {w : ℕ → ℝ} {h : ℝ} {g : ℕ → ℝ} {N : ℕ}
    (hw : ∀ j ≤ N, 0 ≤ w j) (hh : 0 ≤ h) (hg : ∀ j ≤ N, 0 ≤ g j) (n : ℕ) :
    0 ≤ approxFailureProb w h g n N := by
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact mul_nonneg (hw j hjN)
    (iteratedDiscreteConv_nonneg hh (fun i hi ↦ hg i (le_trans hi hjN)) n)

/-- Composite trapezoidal rule weights on $\{0, \ldots, N\}$ with step size $h$. -/
noncomputable def trapezoidWeight (h : ℝ) (N j : ℕ) : ℝ :=
  if j = 0 ∨ j = N then h / 2 else if j < N then h else 0

/-- Explicit composite trapezoidal rule quadrature formula from Table 4 (Row 1). -/
noncomputable def trapezoidRuleSum (h : ℝ) (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  h * ((u 0 + u N) / 2 + ∑ j ∈ Finset.Ico 1 N, u j)

/-- The composite trapezoidal rule weights are non-negative when $h \ge 0$. -/
theorem trapezoidWeight_nonneg {h : ℝ} (hh : 0 ≤ h) (N j : ℕ) :
    0 ≤ trapezoidWeight h N j := by
  unfold trapezoidWeight; split_ifs <;> linarith

/-- Weighted sum with `trapezoidWeight` equals the explicit Table 4 composite trapezoidal formula
`trapezoidRuleSum` for $N \ge 1$. -/
theorem sum_trapezoidWeight_eq_trapezoidRuleSum (h : ℝ) {N : ℕ} (hN : 1 ≤ N) (u : ℕ → ℝ) :
    (∑ j ∈ Finset.range (N + 1), trapezoidWeight h N j * u j) =
      trapezoidRuleSum h N u := by
  rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]
  have h0 : trapezoidWeight h N 0 = h / 2 := by simp [trapezoidWeight]
  have hlast : trapezoidWeight h N N = h / 2 := by simp [trapezoidWeight]
  have hmid : (∑ j ∈ Finset.Ico 1 N, trapezoidWeight h N j * u j) =
      h * ∑ j ∈ Finset.Ico 1 N, u j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Ico] at hj
    dsimp only [trapezoidWeight]; split_ifs <;> first | rfl | omega
  rw [h0, hlast, hmid, trapezoidRuleSum]; ring

/-- The failure probability approximation with `trapezoidWeight` matches Row 1 of Table 4. -/
theorem sum_trapezoidWeight_eq_approxFailureProb (h : ℝ) (g : ℕ → ℝ) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    approxFailureProb (trapezoidWeight h N) h g n N =
      trapezoidRuleSum h N (iteratedDiscreteConv h g n) := by
  simpa [approxFailureProb] using
    sum_trapezoidWeight_eq_trapezoidRuleSum h hN (iteratedDiscreteConv h g n)

/-- The composite trapezoidal weights on $\{0, \ldots, N\}$ sum to $N h = \gamma$ for $N \ge 1$. -/
theorem sum_trapezoidWeight {h : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    (∑ j ∈ Finset.range (N + 1), trapezoidWeight h N j) = (N : ℝ) * h := by
  have h1 := sum_trapezoidWeight_eq_trapezoidRuleSum h hN (fun _ ↦ 1)
  simp only [mul_one, trapezoidRuleSum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    Nat.cast_sub hN, Nat.cast_one] at h1
  rw [h1]; ring

/-- Composite Simpson's rule weights on $\{0, \ldots, N\}$ with step size $h$. -/
noncomputable def simpsonWeight (h : ℝ) (N j : ℕ) : ℝ :=
  if j = 0 ∨ j = N then h / 3
  else if j < N then (if j % 2 = 1 then 4 * h / 3 else 2 * h / 3)
  else 0

/-- Explicit composite Simpson's rule quadrature formula from Table 4 (Row 2). -/
noncomputable def simpsonRuleSum (h : ℝ) (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  (h / 3) *
    (u 0 + u N +
      4 * (∑ j ∈ (Finset.Ico 1 N).filter (fun j ↦ j % 2 = 1), u j) +
      2 * (∑ j ∈ (Finset.Ico 1 N).filter (fun j ↦ j % 2 = 0), u j))

/-- The composite Simpson's rule weights are non-negative when $h \ge 0$. -/
theorem simpsonWeight_nonneg {h : ℝ} (hh : 0 ≤ h) (N j : ℕ) :
    0 ≤ simpsonWeight h N j := by
  unfold simpsonWeight; split_ifs <;> linarith

/-- Weighted sum with `simpsonWeight` equals the explicit Table 4 composite Simpson formula
`simpsonRuleSum` for $N \ge 1$. -/
theorem sum_simpsonWeight_eq_simpsonRuleSum (h : ℝ) {N : ℕ} (hN : 1 ≤ N) (u : ℕ → ℝ) :
    (∑ j ∈ Finset.range (N + 1), simpsonWeight h N j * u j) =
      simpsonRuleSum h N u := by
  rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]
  have h0 : simpsonWeight h N 0 = h / 3 := by simp [simpsonWeight]
  have hlast : simpsonWeight h N N = h / 3 := by simp [simpsonWeight]
  have hmid :
      (∑ j ∈ Finset.Ico 1 N, simpsonWeight h N j * u j) =
        (4 * h / 3) * (∑ j ∈ (Finset.Ico 1 N).filter (fun j ↦ j % 2 = 1), u j) +
          (2 * h / 3) * (∑ j ∈ (Finset.Ico 1 N).filter (fun j ↦ j % 2 = 0), u j) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 N) (fun j ↦ j % 2 = 1)]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj
      dsimp only [simpsonWeight]; split_ifs <;> first | rfl | omega
    · have hfilter : (Finset.Ico 1 N).filter (fun j ↦ ¬j % 2 = 1) =
          (Finset.Ico 1 N).filter (fun j ↦ j % 2 = 0) :=
        Finset.filter_congr fun j _ ↦ by omega
      rw [hfilter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj
      dsimp only [simpsonWeight]; split_ifs <;> first | rfl | omega
  rw [h0, hlast, hmid, simpsonRuleSum]; ring

/-- The failure probability approximation with `simpsonWeight` matches Row 2 of Table 4. -/
theorem sum_simpsonWeight_eq_approxFailureProb (h : ℝ) (g : ℕ → ℝ) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    approxFailureProb (simpsonWeight h N) h g n N =
      simpsonRuleSum h N (iteratedDiscreteConv h g n) := by
  simpa [approxFailureProb] using
    sum_simpsonWeight_eq_simpsonRuleSum h hN (iteratedDiscreteConv h g n)

/-- On an even mesh $N = 2 L$ with $L \ge 1$, the composite Simpson weights sum to
$2 L h = \gamma$. -/
theorem sum_simpsonWeight {h : ℝ} {L : ℕ} (hL : 1 ≤ L) :
    (∑ j ∈ Finset.range (2 * L + 1), simpsonWeight h (2 * L) j) = ((2 * L : ℕ) : ℝ) * h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction k with
  | zero =>
    simp only [Nat.add_zero, Nat.mul_one, Finset.sum_range_succ, Finset.sum_range_zero,
      simpsonWeight]
    norm_num; ring
  | succ k ih =>
    have h1k : 1 ≤ 1 + k := Nat.le_add_right 1 k
    set M := 2 * (1 + k)
    have hM_def : M = 2 * (1 + k) := rfl
    have hstep : 2 * (1 + (k + 1)) = M + 2 := by omega
    rw [hstep]
    have hcongr :
        (∑ j ∈ Finset.range M, simpsonWeight h (M + 2) j) =
          ∑ j ∈ Finset.range M, simpsonWeight h M j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjM : j < M := Finset.mem_range.mp hj
      have hj1 : j ≠ M := ne_of_lt hjM
      have hj2 : j ≠ M + 2 := by omega
      have hj3 : j < M + 2 := by omega
      simp [simpsonWeight, hj1, hj2, hjM, hj3]
    have hprev := ih h1k
    rw [Finset.sum_range_succ _ (M + 2), Finset.sum_range_succ _ (M + 1),
      Finset.sum_range_succ _ M, hcongr]
    rw [Finset.sum_range_succ _ M] at hprev
    have h_at_M_old : simpsonWeight h M M = h / 3 := by simp [simpsonWeight]
    have h_at_M_new : simpsonWeight h (M + 2) M = 2 * h / 3 := by
      unfold simpsonWeight; rw [ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega)]
    have h_at_M1 : simpsonWeight h (M + 2) (M + 1) = 4 * h / 3 := by
      unfold simpsonWeight; rw [ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_left (by omega)]
    have h_at_M2 : simpsonWeight h (M + 2) (M + 2) = h / 3 := by simp [simpsonWeight]
    rw [h_at_M_old] at hprev
    rw [h_at_M_new, h_at_M1, h_at_M2]; push_cast; linarith

/-- Composite Boole's rule weights on $\{0, \ldots, N\}$ with step size $h$. -/
noncomputable def booleWeight (h : ℝ) (N j : ℕ) : ℝ :=
  if j = 0 ∨ j = N then 14 * h / 45
  else if j < N then
    (if j % 2 = 1 then 64 * h / 45 else if j % 4 = 2 then 24 * h / 45 else 28 * h / 45)
  else 0

/-- Explicit composite Boole's rule quadrature formula from Table 4 (Row 3). -/
noncomputable def booleRuleSum (h : ℝ) (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  (2 * h / 45) *
    (7 * (u 0 + u N) +
      32 * (∑ j ∈ (Finset.Ico 1 N).filter (fun j ↦ j % 2 = 1), u j) +
      12 * (∑ j ∈ (Finset.Ico 1 N).filter (fun j ↦ j % 4 = 2), u j) +
      14 * (∑ j ∈ (Finset.Ico 1 N).filter (fun j ↦ j % 4 = 0), u j))

/-- The composite Boole's rule weights are non-negative when $h \ge 0$. -/
theorem booleWeight_nonneg {h : ℝ} (hh : 0 ≤ h) (N j : ℕ) :
    0 ≤ booleWeight h N j := by
  unfold booleWeight; split_ifs <;> linarith

/-- Weighted sum with `booleWeight` equals the explicit Table 4 composite Boole formula
`booleRuleSum` for $N \ge 1$. -/
theorem sum_booleWeight_eq_booleRuleSum (h : ℝ) {N : ℕ} (hN : 1 ≤ N) (u : ℕ → ℝ) :
    (∑ j ∈ Finset.range (N + 1), booleWeight h N j * u j) =
      booleRuleSum h N u := by
  rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]
  have h0 : booleWeight h N 0 = 14 * h / 45 := by simp [booleWeight]
  have hlast : booleWeight h N N = 14 * h / 45 := by simp [booleWeight]
  have hmid :
      (∑ j ∈ Finset.Ico 1 N, booleWeight h N j * u j) =
        (64 * h / 45) * (∑ j ∈ (Finset.Ico 1 N).filter (fun j ↦ j % 2 = 1), u j) +
          ((24 * h / 45) * (∑ j ∈ (Finset.Ico 1 N).filter (fun j ↦ j % 4 = 2), u j) +
            (28 * h / 45) * (∑ j ∈ (Finset.Ico 1 N).filter (fun j ↦ j % 4 = 0), u j)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 N) (fun j ↦ j % 2 = 1)]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj
      have hj0 : j ≠ 0 := by omega
      have hjN : j ≠ N := by omega
      simp [booleWeight, hj0, hjN, hj.1.2, hj.2]
    · set S := (Finset.Ico 1 N).filter (fun j ↦ ¬j % 2 = 1)
      rw [← Finset.sum_filter_add_sum_filter_not S (fun j ↦ j % 4 = 2)]
      have hS2 : S.filter (fun j ↦ j % 4 = 2) = (Finset.Ico 1 N).filter (fun j ↦ j % 4 = 2) := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_Ico]; omega
      have hS0 : S.filter (fun j ↦ ¬j % 4 = 2) = (Finset.Ico 1 N).filter (fun j ↦ j % 4 = 0) := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_Ico]; omega
      rw [hS2, hS0]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_Ico] at hj
        dsimp only [booleWeight]; split_ifs <;> first | rfl | omega
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_Ico] at hj
        dsimp only [booleWeight]; split_ifs <;> first | rfl | omega
  rw [h0, hlast, hmid, booleRuleSum]; ring

/-- The failure probability approximation with `booleWeight` matches Row 3 of Table 4. -/
theorem sum_booleWeight_eq_approxFailureProb (h : ℝ) (g : ℕ → ℝ) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    approxFailureProb (booleWeight h N) h g n N =
      booleRuleSum h N (iteratedDiscreteConv h g n) := by
  simpa [approxFailureProb] using
    sum_booleWeight_eq_booleRuleSum h hN (iteratedDiscreteConv h g n)

/-- On a mesh of size $N = 4 L$ with $L \ge 1$, the composite Boole weights sum to
$4 L h = \gamma$. -/
theorem sum_booleWeight {h : ℝ} {L : ℕ} (hL : 1 ≤ L) :
    (∑ j ∈ Finset.range (4 * L + 1), booleWeight h (4 * L) j) = ((4 * L : ℕ) : ℝ) * h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction k with
  | zero =>
    simp only [Nat.add_zero, Nat.mul_one, Finset.sum_range_succ, Finset.sum_range_zero, booleWeight]
    norm_num; ring
  | succ k ih =>
    have h1k : 1 ≤ 1 + k := Nat.le_add_right 1 k
    set M := 4 * (1 + k)
    have hM_def : M = 4 * (1 + k) := rfl
    have hstep : 4 * (1 + (k + 1)) = M + 4 := by omega
    rw [hstep]
    have hcongr :
        (∑ j ∈ Finset.range M, booleWeight h (M + 4) j) =
          ∑ j ∈ Finset.range M, booleWeight h M j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjM : j < M := Finset.mem_range.mp hj
      have hj1 : j ≠ M := ne_of_lt hjM
      have hj2 : j ≠ M + 4 := by omega
      have hj3 : j < M + 4 := by omega
      simp [booleWeight, hj1, hj2, hjM, hj3]
    have hprev := ih h1k
    rw [Finset.sum_range_succ _ (M + 4), Finset.sum_range_succ _ (M + 3),
      Finset.sum_range_succ _ (M + 2), Finset.sum_range_succ _ (M + 1),
      Finset.sum_range_succ _ M, hcongr]
    rw [Finset.sum_range_succ _ M] at hprev
    have h_at_M_old : booleWeight h M M = 14 * h / 45 := by simp [booleWeight]
    have h_at_M_new : booleWeight h (M + 4) M = 28 * h / 45 := by
      unfold booleWeight
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    have h_at_M1 : booleWeight h (M + 4) (M + 1) = 64 * h / 45 := by
      unfold booleWeight
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    have h_at_M2 : booleWeight h (M + 4) (M + 2) = 24 * h / 45 := by
      unfold booleWeight
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
    have h_at_M3 : booleWeight h (M + 4) (M + 3) = 64 * h / 45 := by
      unfold booleWeight
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    have h_at_M4 : booleWeight h (M + 4) (M + 4) = 14 * h / 45 := by simp [booleWeight]
    rw [h_at_M_old] at hprev
    rw [h_at_M_new, h_at_M1, h_at_M2, h_at_M3, h_at_M4]; push_cast; linarith

/-- Altered trapezoidal discrete linear convolution (Equation (9), Remark 3) for functions not
necessarily vanishing at $0$:
$(\bar{g}_1 \circledast_{\mathrm{trap}} \bar{g}_2)(x_k) = h \sum_{j=1}^{k-1} \bar{g}_1(x_j)
\bar{g}_2(x_{k-j}) + \frac{h}{2} (\bar{g}_1(x_0) \bar{g}_2(x_k) + \bar{g}_1(x_k) \bar{g}_2(x_0))$
for $k \ge 1$, and $0$ at $k = 0$. -/
noncomputable def trapezoidalDiscreteConv (h : ℝ) (g₁ g₂ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else
    h * (∑ j ∈ Finset.Ico 1 k, g₁ j * g₂ (k - j)) +
      h * (g₁ 0 * g₂ k + g₁ k * g₂ 0) / 2

/-- Definitional expansion of `trapezoidalDiscreteConv`. -/
theorem trapezoidalDiscreteConv_def (h : ℝ) (g₁ g₂ : ℕ → ℝ) (k : ℕ) :
    trapezoidalDiscreteConv h g₁ g₂ k =
      if k = 0 then 0
      else
        h * (∑ j ∈ Finset.Ico 1 k, g₁ j * g₂ (k - j)) +
          h * (g₁ 0 * g₂ k + g₁ k * g₂ 0) / 2 := rfl

@[simp, grind =]
theorem trapezoidalDiscreteConv_zero (h : ℝ) (g₁ g₂ : ℕ → ℝ) :
    trapezoidalDiscreteConv h g₁ g₂ 0 = 0 := rfl

/-- When both sequences vanish at $0$ ($\bar{g}_1(0) = 0$ and $\bar{g}_2(0) = 0$), the composite
trapezoidal discrete convolution coincides identically with the standard discrete linear convolution
`discreteConv`. -/
theorem trapezoidalDiscreteConv_eq_discreteConv_of_zero {h : ℝ} {g₁ g₂ : ℕ → ℝ}
    (hg₁ : g₁ 0 = 0) (hg₂ : g₂ 0 = 0) (k : ℕ) :
    trapezoidalDiscreteConv h g₁ g₂ k = discreteConv h g₁ g₂ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [trapezoidalDiscreteConv, discreteConv, hg₁]
  · have hk0 : k ≠ 0 := Nat.ne_of_gt hk
    simp only [trapezoidalDiscreteConv, hk0, ↓reduceIte, discreteConv]
    rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk]
    simp [hg₁, hg₂]

/-! ### 5. Measure-theoretic convolution and Equation (1) probability bridge -/

section ProbabilityBridge

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Auxiliary lemma: `causalConv` preserves measurability when truncated to `[0, ∞)`. -/
theorem measurable_causalConv_nonneg {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x : ℝ ↦ if 0 ≤ x then causalConv f g x else 0) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hF : StronglyMeasurable
      (S.indicator (fun p : ℝ × ℝ ↦ f p.2 * g (p.1 - p.2))) :=
    ((hf.comp measurable_snd).mul
      (hg.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.indicator hS
  have hint : Measurable (fun x : ℝ ↦
      ∫ y : ℝ, S.indicator (fun p : ℝ × ℝ ↦ f p.2 * g (p.1 - p.2)) (x, y)) :=
    hF.integral_prod_right'.measurable
  have heq : (fun x : ℝ ↦
      ∫ y : ℝ, S.indicator (fun p : ℝ × ℝ ↦ f p.2 * g (p.1 - p.2)) (x, y)) =
      (fun x : ℝ ↦ if 0 ≤ x then causalConv f g x else 0) := by
    ext x
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, causalConv_apply, intervalIntegral.integral_of_le hx,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [S, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioc]
    · rw [ite_eq_right hx]
      have hempty : ∀ y : ℝ, ¬ (0 < y ∧ y ≤ x) := fun y ⟨h1, h2⟩ ↦ hx (h1.le.trans h2)
      simp [S, Set.indicator, hempty]
  exact heq ▸ hint

/-- Non-negativity of the causal convolution truncated to `[0, ∞)`. -/
theorem causalConv_trunc_nonneg {f g : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : ℝ) :
    0 ≤ (if 0 ≤ x then causalConv f g x else 0) := by
  split_ifs with hx
  · exact causalConv_nonneg hx (fun y _ ↦ hf y) (fun y _ ↦ hg y)
  · exact le_rfl

/-- Support vanishing on `(-∞, 0)` of the truncated causal convolution. -/
theorem causalConv_trunc_of_neg {f g : ℝ → ℝ} {x : ℝ} (hx : x < 0) :
    (if 0 ≤ x then causalConv f g x else 0) = 0 :=
  ite_eq_right (not_le.mpr hx)

/-- Truncating the left factor of `causalConv` to `[0, ∞)` does not change values on `[0, ∞)`. -/
private lemma causalConv_trunc_left {f g : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    causalConv (fun y ↦ if 0 ≤ y then f y else 0) g x = causalConv f g x := by
  rw [causalConv_apply, causalConv_apply, intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_of_le hx]
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
  rw [ite_eq_left hy.1.le]

/-- Tonelli kernel identity: for measurable, non-negative, integrable densities `f, g` supported on
`[0, ∞)`, the extended-real convolution kernel `z ↦ ∫⁻ y, ofReal (f y * g (z - y))` equals
`ofReal (if 0 ≤ z then causalConv f g z else 0)` almost everywhere and has finite total mass. -/
private lemma causalConv_lintegral_ae_eq {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf_supp : ∀ x < 0, f x = 0) (hg_supp : ∀ x < 0, g x = 0)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume) :
    (fun z : ℝ ↦ ∫⁻ y : ℝ, ENNReal.ofReal (f y * g (z - y))) =ᵐ[volume]
      (fun z : ℝ ↦ ENNReal.ofReal (if 0 ≤ z then causalConv f g z else 0)) ∧
      (∫⁻ z : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (f y * g (z - y))) =
        (∫⁻ y : ℝ, ENNReal.ofReal (f y)) * (∫⁻ u : ℝ, ENNReal.ofReal (g u)) := by
  let K : ℝ → ℝ≥0∞ := fun z ↦ ∫⁻ y : ℝ, ENNReal.ofReal (f y * g (z - y))
  have hF_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.2 * g (p.1 - p.2))) :=
    ENNReal.measurable_ofReal.comp
      ((hf_meas.comp measurable_snd).mul (hg_meas.comp (measurable_fst.sub measurable_snd)))
  have hK_meas : Measurable K := hF_meas.lintegral_prod_right'
  have hK_total : (∫⁻ z : ℝ, K z) =
      (∫⁻ y : ℝ, ENNReal.ofReal (f y)) * (∫⁻ u : ℝ, ENNReal.ofReal (g u)) := by
    dsimp only [K]
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    have hinner : ∀ y : ℝ,
        (∫⁻ z : ℝ, ENNReal.ofReal (f y * g (z - y))) =
          ENNReal.ofReal (f y) * (∫⁻ u : ℝ, ENNReal.ofReal (g u)) := by
      intro y
      have heq : (fun z : ℝ ↦ ENNReal.ofReal (f y * g (z - y))) =
          fun z : ℝ ↦ ENNReal.ofReal (f y) * ENNReal.ofReal (g (z - y)) := by
        ext z
        exact ENNReal.ofReal_mul (hf_nonneg y)
      have hmg : Measurable (fun z : ℝ ↦ ENNReal.ofReal (g (z - y))) :=
        ENNReal.measurable_ofReal.comp (hg_meas.comp (measurable_id.sub measurable_const))
      rw [heq, lintegral_const_mul _ hmg,
        lintegral_sub_right_eq_self (fun u ↦ ENNReal.ofReal (g u)) y]
    simp_rw [hinner]
    exact lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hf_meas)
  have hf_fin : (∫⁻ y : ℝ, ENNReal.ofReal (f y)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nonneg)).mp hf_int.2
  have hg_fin : (∫⁻ u : ℝ, ENNReal.ofReal (g u)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hg_nonneg)).mp hg_int.2
  have hK_fin : (∫⁻ z : ℝ, K z) ≠ ⊤ := by
    rw [hK_total]
    exact (ENNReal.mul_lt_top hf_fin hg_fin).ne
  have hae_lt : ∀ᵐ z ∂(volume : Measure ℝ), K z < ⊤ := ae_lt_top hK_meas hK_fin
  refine ⟨?_, hK_total⟩
  filter_upwards [hae_lt] with z hz_fin
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left hz, causalConv_apply, intervalIntegral.integral_of_le hz]
    have h_ae_ind : (fun y : ℝ ↦ ENNReal.ofReal (f y * g (z - y))) =ᵐ[volume]
        (Set.Ioc 0 z).indicator (fun y : ℝ ↦ ENNReal.ofReal (f y * g (z - y))) := by
      have hzero : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
        rw [mem_ae_iff, compl_compl]
        exact measure_singleton 0
      filter_upwards [hzero] with y hy0
      have hy_ne : y ≠ 0 := hy0
      by_cases hy : y ∈ Set.Ioc 0 z
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
        rcases hy with hle | hgt
        · have hlt : y < 0 := lt_of_le_of_ne hle hy_ne
          simp [hf_supp y hlt]
        · have hsub : z - y < 0 := sub_neg.mpr hgt
          simp [hg_supp (z - y) hsub]
    have hK_eq_Ioc : K z = ∫⁻ y in Set.Ioc 0 z, ENNReal.ofReal (f y * g (z - y)) := by
      dsimp only [K]
      rw [lintegral_congr_ae h_ae_ind, lintegral_indicator measurableSet_Ioc]
    have hprod_meas : Measurable (fun y : ℝ ↦ f y * g (z - y)) :=
      hf_meas.mul (hg_meas.comp (measurable_const.sub measurable_id))
    have hprod_nonneg : ∀ y : ℝ, 0 ≤ f y * g (z - y) := fun y ↦
      mul_nonneg (hf_nonneg y) (hg_nonneg (z - y))
    have hprod_int : IntegrableOn (fun y : ℝ ↦ f y * g (z - y)) (Set.Ioc 0 z) volume := by
      refine ⟨hprod_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hprod_nonneg), ← hK_eq_Ioc]
      exact hz_fin
    change K z = _
    rw [hK_eq_Ioc, ofReal_integral_eq_lintegral_ofReal hprod_int
      (Filter.Eventually.of_forall hprod_nonneg)]
  · rw [ite_eq_right hz, ENNReal.ofReal_zero]
    have hz_neg : z < 0 := not_le.mp hz
    have hzero : ∀ y : ℝ, f y * g (z - y) = 0 := by
      intro y
      rcases lt_or_ge y 0 with hy | hy
      · rw [hf_supp y hy, zero_mul]
      · rw [hg_supp (z - y) (by linarith), mul_zero]
    simp [hzero]

/-- Integrability of the causal convolution truncated to `[0, ∞)` for integrable non-negative
densities supported on `[0, ∞)`. -/
theorem integrable_causalConv_nonneg {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf_supp : ∀ x < 0, f x = 0) (hg_supp : ∀ x < 0, g x = 0)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume) :
    Integrable (fun x : ℝ ↦ if 0 ≤ x then causalConv f g x else 0) volume := by
  obtain ⟨hae, htot⟩ := causalConv_lintegral_ae_eq hf_meas hg_meas hf_nonneg hg_nonneg
    hf_supp hg_supp hf_int hg_int
  have hf_fin : (∫⁻ y : ℝ, ENNReal.ofReal (f y)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nonneg)).mp hf_int.2
  have hg_fin : (∫⁻ u : ℝ, ENNReal.ofReal (g u)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hg_nonneg)).mp hg_int.2
  refine ⟨(measurable_causalConv_nonneg hf_meas hg_meas).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
    (causalConv_trunc_nonneg hf_nonneg hg_nonneg)), ← lintegral_congr_ae hae, htot]
  exact ENNReal.mul_lt_top hf_fin hg_fin

/-- Measure convolution of two non-negative densities supported on `[0, ∞)` has density given by
the causal linear convolution `causalConv f g` on `[0, ∞)` (Section 2.1). -/
theorem withDensity_conv_withDensity_causal {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf_supp : ∀ x < 0, f x = 0) (hg_supp : ∀ x < 0, g x = 0)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).conv
        (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (if 0 ≤ x then causalConv f g x else 0)) := by
  let μf : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let μg : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hf_fin : (∫⁻ x : ℝ, ENNReal.ofReal (f x)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nonneg)).mp hf_int.2
  have hg_fin : (∫⁻ x : ℝ, ENNReal.ofReal (g x)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hg_nonneg)).mp hg_int.2
  have hμg_fin : IsFiniteMeasure μg := by
    refine ⟨?_⟩
    simp [μg, withDensity_apply _ MeasurableSet.univ, hg_fin]
  let K : ℝ → ℝ≥0∞ := fun z ↦ ∫⁻ y : ℝ, ENNReal.ofReal (f y * g (z - y))
  obtain ⟨hae, _⟩ := causalConv_lintegral_ae_eq hf_meas hg_meas hf_nonneg hg_nonneg
    hf_supp hg_supp hf_int hg_int
  have hconv_eq : μf.conv μg = volume.withDensity K := by
    ext s hs
    rw [withDensity_apply _ hs]
    have h1 : (μf.conv μg) s = ∫⁻ z : ℝ, s.indicator (1 : ℝ → ℝ≥0∞) z ∂(μf.conv μg) := by
      rw [lintegral_indicator_one hs]
    have hind_meas : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) :=
      measurable_const.indicator hs
    rw [h1, Measure.lintegral_conv hind_meas]
    have hinner : ∀ x : ℝ,
        (∫⁻ y : ℝ, s.indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂μg) =
          ∫⁻ z : ℝ, ENNReal.ofReal (g (z - x)) * s.indicator 1 z := by
      intro x
      dsimp only [μg]
      have hmg : Measurable (fun y : ℝ ↦ ENNReal.ofReal (g y)) :=
        ENNReal.measurable_ofReal.comp hg_meas
      have hindx : Measurable (fun y : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (x + y)) :=
        hind_meas.comp (measurable_const.add measurable_id)
      rw [lintegral_withDensity_eq_lintegral_mul _ hmg hindx]
      have hshift := lintegral_sub_right_eq_self (μ := (volume : Measure ℝ))
        (fun z : ℝ ↦ ENNReal.ofReal (g (z - x)) * s.indicator (1 : ℝ → ℝ≥0∞) z) (-x)
      simpa [Pi.mul_apply, sub_neg_eq_add, add_sub_cancel_right, add_comm] using hshift
    simp_rw [hinner]
    have hF_meas : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (f p.1 * g (p.2 - p.1)) * s.indicator (1 : ℝ → ℝ≥0∞) p.2) :=
      (ENNReal.measurable_ofReal.comp
        ((hf_meas.comp measurable_fst).mul
          (hg_meas.comp (measurable_snd.sub measurable_fst)))).mul
        (hind_meas.comp measurable_snd)
    have houter_meas : Measurable (fun x : ℝ ↦
        ∫⁻ z : ℝ, ENNReal.ofReal (g (z - x)) * s.indicator (1 : ℝ → ℝ≥0∞) z) :=
      ((ENNReal.measurable_ofReal.comp
        (hg_meas.comp (measurable_snd.sub measurable_fst))).mul
        (hind_meas.comp measurable_snd)).lintegral_prod_right'
    have hmf : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f x)) :=
      ENNReal.measurable_ofReal.comp hf_meas
    dsimp only [μf]
    rw [lintegral_withDensity_eq_lintegral_mul _ hmf houter_meas]
    have hmul_in : ∀ x : ℝ,
        ENNReal.ofReal (f x) *
            (∫⁻ z : ℝ, ENNReal.ofReal (g (z - x)) * s.indicator (1 : ℝ → ℝ≥0∞) z) =
          ∫⁻ z : ℝ, ENNReal.ofReal (f x * g (z - x)) * s.indicator (1 : ℝ → ℝ≥0∞) z := by
      intro x
      have hm : Measurable (fun z : ℝ ↦
          ENNReal.ofReal (g (z - x)) * s.indicator (1 : ℝ → ℝ≥0∞) z) :=
        (ENNReal.measurable_ofReal.comp (hg_meas.comp (measurable_id.sub measurable_const))).mul
          hind_meas
      rw [← lintegral_const_mul _ hm]
      refine lintegral_congr fun z ↦ ?_
      rw [← mul_assoc, ENNReal.ofReal_mul (hf_nonneg x)]
    simp only [Pi.mul_apply]
    rw [lintegral_congr hmul_in, lintegral_lintegral_swap hF_meas.aemeasurable]
    have hmul_out : ∀ z : ℝ,
        (∫⁻ x : ℝ, ENNReal.ofReal (f x * g (z - x)) * s.indicator (1 : ℝ → ℝ≥0∞) z) =
          K z * s.indicator (1 : ℝ → ℝ≥0∞) z := by
      intro z
      have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f x * g (z - x))) :=
        ENNReal.measurable_ofReal.comp
          (hf_meas.mul (hg_meas.comp (measurable_const.sub measurable_id)))
      exact lintegral_mul_const _ hm
    simp_rw [hmul_out]
    have hind : (fun z : ℝ ↦ K z * s.indicator (1 : ℝ → ℝ≥0∞) z) = s.indicator K := by
      ext z
      by_cases hz : z ∈ s
      · simp [hz]
      · simp [hz]
    rw [hind, lintegral_indicator hs]
  exact hconv_eq.trans (withDensity_congr_ae hae)

/-- Regularity preservation for iterated causal convolution truncated to `[0, ∞)`: measurability,
non-negativity, support on `[0, ∞)`, and integrability are preserved for all `n ≥ 1`. -/
private lemma iteratedCausalConv_regularity {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x < 0, f x = 0) (hf_int : Integrable f volume) (n : ℕ) :
    Measurable (fun x : ℝ ↦ if 0 ≤ x then iteratedCausalConv f (n + 1) x else 0) ∧
      (∀ x : ℝ, 0 ≤ (if 0 ≤ x then iteratedCausalConv f (n + 1) x else 0)) ∧
      (∀ x < 0, (if 0 ≤ x then iteratedCausalConv f (n + 1) x else 0) = 0) ∧
      Integrable (fun x : ℝ ↦ if 0 ≤ x then iteratedCausalConv f (n + 1) x else 0) volume := by
  induction n with
  | zero =>
    have heq : (fun x : ℝ ↦ if 0 ≤ x then iteratedCausalConv f 1 x else 0) = f := by
      ext x
      rw [iteratedCausalConv_one]
      split_ifs with hx
      · rfl
      · exact (hf_supp x (not_le.mp hx)).symm
    have heqx : ∀ x : ℝ, (if 0 ≤ x then iteratedCausalConv f 1 x else 0) = f x :=
      congrFun heq
    refine ⟨heq.symm ▸ hf_meas, fun x ↦ ?_, fun x hx ↦ ?_, heq.symm ▸ hf_int⟩
    · rw [heqx x]; exact hf_nonneg x
    · rw [heqx x]; exact hf_supp x hx
  | succ m ih =>
    obtain ⟨hm_meas, hm_nonneg, hm_supp, hm_int⟩ := ih
    let g := fun y : ℝ ↦ if 0 ≤ y then iteratedCausalConv f (m + 1) y else 0
    have heq : (fun x : ℝ ↦ if 0 ≤ x then iteratedCausalConv f (m + 2) x else 0) =
        fun x : ℝ ↦ if 0 ≤ x then causalConv g f x else 0 := by
      ext x
      split_ifs with hx
      · exact (causalConv_trunc_left hx).symm
      · rfl
    have heqx : ∀ x : ℝ, (if 0 ≤ x then iteratedCausalConv f (m + 2) x else 0) =
        if 0 ≤ x then causalConv g f x else 0 := congrFun heq
    refine ⟨heq.symm ▸ measurable_causalConv_nonneg hm_meas hf_meas,
      fun x ↦ ?_, fun x hx ↦ ?_,
      heq.symm ▸ integrable_causalConv_nonneg hm_meas hf_meas hm_nonneg hf_nonneg
        hm_supp hf_supp hm_int hf_int⟩
    · rw [heqx x]; exact causalConv_trunc_nonneg hm_nonneg hf_nonneg x
    · rw [heqx x]; exact causalConv_trunc_of_neg hx

/-- The `(n + 1)`-fold convolution power of a measure with non-negative density `f` supported on
`[0, ∞)` has density `iteratedCausalConv f (n + 1)` on `[0, ∞)` (Section 2.1). -/
theorem convolutionPower_withDensity_eq_iteratedCausalConv {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x < 0, f x = 0) (hf_int : Integrable f volume) (n : ℕ) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).convolutionPower (n + 1) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (if 0 ≤ x then iteratedCausalConv f (n + 1) x else 0)) := by
  let μ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hf_fin : (∫⁻ x : ℝ, ENNReal.ofReal (f x)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nonneg)).mp hf_int.2
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, withDensity_apply _ MeasurableSet.univ, hf_fin]
  induction n with
  | zero =>
    rw [Measure.convolutionPower_one]
    congr 1
    ext x
    rw [iteratedCausalConv_one]
    split_ifs with hx
    · rfl
    · rw [hf_supp x (not_le.mp hx)]
  | succ m ih =>
    obtain ⟨hm_meas, hm_nonneg, hm_supp, hm_int⟩ :=
      iteratedCausalConv_regularity hf_meas hf_nonneg hf_supp hf_int m
    rw [Measure.convolutionPower_succ, ih,
      withDensity_conv_withDensity_causal hm_meas hf_meas hm_nonneg hf_nonneg
        hm_supp hf_supp hm_int hf_int]
    congr 1
    ext x
    split_ifs with hx
    · rw [causalConv_trunc_left hx]
      rfl
    · rfl

/-- Law of the sum of `n ≥ 1` i.i.d. non-negative continuous random variables with density `f`:
`∑ i : Fin n, X i` has density `iteratedCausalConv f n` on `[0, ∞)` (Section 2.1, Equation (1)). -/
theorem hasLaw_sum_iteratedCausalConv {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x < 0, f x = 0) (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) P) :
    HasLaw (fun ω ↦ ∑ i : Fin n, X i ω)
      (volume.withDensity
        (fun x ↦ ENNReal.ofReal (if 0 ≤ x then iteratedCausalConv f n x else 0))) P := by
  cases n with
  | zero => omega
  | succ m =>
    let μ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
    have hμ_prob : IsProbabilityMeasure μ := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nonneg),
        hf_one, ENNReal.ofReal_one]
    have hsum_law : HasLaw (∑ i : Fin (m + 1), X i) (μ.convolutionPower (m + 1)) P := by
      simpa [Fintype.card_fin] using hindep.hasLaw_sum_convolutionPower hlaw
    rw [convolutionPower_withDensity_eq_iteratedCausalConv hf_meas hf_nonneg hf_supp hf_int m]
      at hsum_law
    have hfn : (fun ω ↦ ∑ i : Fin (m + 1), X i ω) = ∑ i : Fin (m + 1), X i := by
      ext ω
      exact (Finset.sum_apply ω Finset.univ X).symm
    rwa [hfn]

/-- Equation (1): for `n ≥ 1` i.i.d. non-negative continuous random variables with density `f`
supported on `[0, ∞)` and threshold `γ ≥ 0`, the left-tail failure probability equals the integral
of the `n`-fold causal convolution:
`P {ω | ∑ i : Fin n, X i ω < γ} = ENNReal.ofReal (failureProb f n γ)`. -/
theorem measure_sum_lt_eq_failureProb {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} {f : ℝ → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x < 0, f x = 0) (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) P) :
    P {ω | ∑ i : Fin n, X i ω < γ} = ENNReal.ofReal (failureProb f n γ) := by
  cases n with
  | zero => omega
  | succ m =>
    have hsum := hasLaw_sum_iteratedCausalConv hn hf_meas hf_nonneg hf_supp hf_int hf_one
      hindep hlaw
    obtain ⟨_, hm_nonneg, _, hm_int⟩ :=
      iteratedCausalConv_regularity hf_meas hf_nonneg hf_supp hf_int m
    let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then iteratedCausalConv f (m + 1) x else 0
    have hset : {ω | ∑ i : Fin (m + 1), X i ω < γ} =
        (fun ω ↦ ∑ i : Fin (m + 1), X i ω) ⁻¹' Set.Iio γ := rfl
    rw [hset, ← Measure.map_apply_of_aemeasurable hsum.aemeasurable measurableSet_Iio,
      hsum.map_eq, withDensity_apply _ measurableSet_Iio]
    have h_ae_eq : (Set.Iio γ).indicator (fun x : ℝ ↦ ENNReal.ofReal (g x)) =ᵐ[volume]
        (Set.Ioc 0 γ).indicator (fun x : ℝ ↦ ENNReal.ofReal (g x)) := by
      have hnull : ({(0 : ℝ), γ} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
        rw [mem_ae_iff, compl_compl]
        exact (Set.toFinite {(0 : ℝ), γ}).measure_zero volume
      filter_upwards [hnull] with x hx
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
      rcases hx with ⟨hx0, hxγ⟩
      by_cases h1 : x < γ
      · by_cases h2 : 0 < x
        · simp [Set.indicator, h1, h2, h1.le]
        · have hx_neg : x < 0 := lt_of_le_of_ne (not_lt.mp h2) hx0
          simp [Set.indicator, g, not_le.mpr hx_neg, h1, h2]
      · have hnot : ¬ (0 < x ∧ x ≤ γ) := fun ⟨_, hle⟩ ↦ h1 (lt_of_le_of_ne hle hxγ)
        simp [Set.indicator, h1, hnot]
    rw [← lintegral_indicator measurableSet_Iio, lintegral_congr_ae h_ae_eq,
      lintegral_indicator measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hm_int.integrableOn
        (Filter.Eventually.of_forall hm_nonneg)]
    congr 1
    rw [failureProb_apply, intervalIntegral.integral_of_le hγ]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    exact ite_eq_left hx.1.le

end ProbabilityBridge

end Papers.arxiv_2405_01465
