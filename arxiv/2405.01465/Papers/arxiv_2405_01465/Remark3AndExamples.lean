module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadhir Ben Rached, Håkon Hoel, and Johannes Vincent Meo, "A Fast and Accurate Numerical Method for
the Left Tail of Sums of Independent Random Variables", arXiv:2405.01465 (v1),
https://arxiv.org/abs/2405.01465. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Papers.arxiv_2405_01465.NumericalExperiments
public import Papers.arxiv_2405_01465.QuadratureConvergence
public import Papers.arxiv_2405_01465.SmoothDistributions
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TangentCone.DimOne
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Remark 3 ($C^2$ Trapezoidal Convolution) and Canonical Distribution Instantiations

This module formalizes Remark 3 (`\label{rem:f_not_zero_at_zero}`, Equation (9)
`\eqref{eq:discLinConv2}`, `main.tex` lines 438–447) and the explicit Remark 3 convergence
instantiations on the canonical $C^2([0, \gamma])$ probability densities with $f'(0^+) \neq 0$
or $f(0) \neq 0$ studied in Sections 4.2 and 4.4 (`main.tex` lines 897–898, 978–980) of
Ben Rached, Hoel, and Meo (arXiv:2405.01465v1), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01465.iteratedTrapezoidalDiscreteConv`,
  `Papers.arxiv_2405_01465.binaryDoublingTrapezoidalConv`,
  `Papers.arxiv_2405_01465.approxFailureProbTrapezoidal`,
  `Papers.arxiv_2405_01465.approxFailureProbBinaryDoublingTrapezoidal`:
  Altered trapezoidal iterated and binary-doubling discrete convolution schemes (Equation (9))
  and their associated composite quadrature failure-probability estimators.
- `Papers.arxiv_2405_01465.hasDerivAt_causalConv_general`,
  `Papers.arxiv_2405_01465.deriv_causalConv_general`,
  `Papers.arxiv_2405_01465.contDiff_one_causalConv`,
  `Papers.arxiv_2405_01465.contDiff_two_causalConv`,
  `Papers.arxiv_2405_01465.contDiffOn_two_causalConv`,
  `Papers.arxiv_2405_01465.contDiffOn_two_iteratedCausalConv`,
  `Papers.arxiv_2405_01465.iteratedCausalConv_add_of_contDiffOn_two`:
  Preservation of $C^2$ regularity and semigroup convolution identity under causal linear
  convolution without requiring $f(0) = 0$.
- `Papers.arxiv_2405_01465.abs_trapezoidalDiscreteConv_sub_causalConv_le`,
  `Papers.arxiv_2405_01465.fNumConvErr_trapezoidal_explicit`,
  `Papers.arxiv_2405_01465.fNumConvErr_trapezoidal`,
  `Papers.arxiv_2405_01465.errorEstimate_trapezoidalDiscreteConv_explicit`,
  `Papers.arxiv_2405_01465.errorEstimate_trapezoidalDiscreteConv`,
  `Papers.arxiv_2405_01465.binaryDoublingTrapezoidalConv_err`,
  `Papers.arxiv_2405_01465.approxFailureProbBinaryDoublingTrapezoidal_err`:
  Remark 3 $O(N^{-2})$ ($p = 1, r = 2$) pointwise and failure-probability convergence bounds for
  both sequential and binary-doubling trapezoidal discrete convolutions on $C^2([0, \gamma])$.
- `Papers.arxiv_2405_01465.exists_errorEstimate_trapezoidal_witness`,
  `Papers.arxiv_2405_01465.chiSquaredPDFReal_two_contDiffOn_two`,
  `Papers.arxiv_2405_01465.chiSquaredPDFReal_two_errorEstimate_trapezoidal`,
  `Papers.arxiv_2405_01465.chiSquaredPDFReal_two_binaryDoubling_err`,
  `Papers.arxiv_2405_01465.nakagamiSmoothPDF_one_errorEstimate_trapezoidal`,
  `Papers.arxiv_2405_01465.nakagamiSmoothPDF_one_binaryDoubling_err`,
  `Papers.arxiv_2405_01465.ricePDFReal_contDiffOn_two`,
  `Papers.arxiv_2405_01465.ricePDFReal_errorEstimate_trapezoidal`,
  `Papers.arxiv_2405_01465.ricePDFReal_binaryDoubling_err`:
  Joint-hypothesis non-vacuity witness and explicit Remark 3 instantiations across $\chi^2(2)$,
  Nakagami-$m$ ($m = 1$), and Rice densities.

## Source correspondence

- Remark 3 (`\label{rem:f_not_zero_at_zero}`, `\eqref{eq:discLinConv2}`, lines 438–447):
  `iteratedTrapezoidalDiscreteConv`, `binaryDoublingTrapezoidalConv`, `contDiffOn_two_causalConv`,
  `contDiffOn_two_iteratedCausalConv`, `fNumConvErr_trapezoidal_explicit`,
  `fNumConvErr_trapezoidal`, `errorEstimate_trapezoidalDiscreteConv_explicit`,
  `errorEstimate_trapezoidalDiscreteConv`, `binaryDoublingTrapezoidalConv_err`,
  `approxFailureProbBinaryDoublingTrapezoidal_err`, `exists_errorEstimate_trapezoidal_witness`.
- Section 4.2 (`\label{sec:estKnownDistr}`, lines 897–898):
  `chiSquaredPDFReal_two_contDiffOn_two`, `chiSquaredPDFReal_two_errorEstimate_trapezoidal`,
  `chiSquaredPDFReal_two_binaryDoubling_err`.
- Section 4.4 (`\label{sec:estUnknownDistr}`, lines 978–980):
  `nakagamiSmoothPDF_one_errorEstimate_trapezoidal`,
  `nakagamiSmoothPDF_one_binaryDoubling_err`, `ricePDFReal_contDiffOn_two`,
  `ricePDFReal_errorEstimate_trapezoidal`, `ricePDFReal_binaryDoubling_err`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_01465

open Filter intervalIntegral MeasureTheory Real Set
open scoped BigOperators NNReal Topology Interval

/-! ### 1. Altered Trapezoidal Discrete Convolution Schemes (Remark 3, Eq. (9)) -/

/-- Non-negativity of the altered trapezoidal discrete convolution `trapezoidalDiscreteConv` when
$h \ge 0$ and both input sequences are non-negative on $\{0, \ldots, k\}$. -/
theorem trapezoidalDiscreteConv_nonneg {h : ℝ} (hh : 0 ≤ h) {g₁ g₂ : ℕ → ℝ} {k : ℕ}
    (hg₁ : ∀ j ≤ k, 0 ≤ g₁ j) (hg₂ : ∀ j ≤ k, 0 ≤ g₂ j) :
    0 ≤ trapezoidalDiscreteConv h g₁ g₂ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [trapezoidalDiscreteConv_zero]
  · rw [trapezoidalDiscreteConv_def, ite_eq_right hk.ne']
    have hsum : 0 ≤ ∑ j ∈ Finset.Ico 1 k, g₁ j * g₂ (k - j) := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hj_le : j ≤ k := (Finset.mem_Ico.mp hj).2.le
      exact mul_nonneg (hg₁ j hj_le) (hg₂ (k - j) (Nat.sub_le k j))
    have hend : 0 ≤ g₁ 0 * g₂ k + g₁ k * g₂ 0 :=
      add_nonneg (mul_nonneg (hg₁ 0 (Nat.zero_le k)) (hg₂ k le_rfl))
        (mul_nonneg (hg₁ k le_rfl) (hg₂ 0 (Nat.zero_le k)))
    positivity

/-- Sequential $n$-fold altered trapezoidal discrete convolution, defined so that the $0$-th and
$1$-st iterates equal `g` and $(n + 2)$-th iterate applies `trapezoidalDiscreteConv`. -/
noncomputable def iteratedTrapezoidalDiscreteConv (h : ℝ) (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => g
  | 1 => g
  | n + 2 => trapezoidalDiscreteConv h (iteratedTrapezoidalDiscreteConv h g (n + 1)) g

/-- Definitional expansion of `iteratedTrapezoidalDiscreteConv`. -/
theorem iteratedTrapezoidalDiscreteConv_def (h : ℝ) (g : ℕ → ℝ) :
    iteratedTrapezoidalDiscreteConv h g = fun n ↦
      match n with
      | 0 => g
      | 1 => g
      | m + 2 => trapezoidalDiscreteConv h (iteratedTrapezoidalDiscreteConv h g (m + 1)) g := by
  ext n k
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

@[simp, grind =]
theorem iteratedTrapezoidalDiscreteConv_zero (h : ℝ) (g : ℕ → ℝ) :
    iteratedTrapezoidalDiscreteConv h g 0 = g := by
  dsimp [iteratedTrapezoidalDiscreteConv]

@[simp, grind =]
theorem iteratedTrapezoidalDiscreteConv_one (h : ℝ) (g : ℕ → ℝ) :
    iteratedTrapezoidalDiscreteConv h g 1 = g := by
  dsimp [iteratedTrapezoidalDiscreteConv]

/-- Recurrence for `iteratedTrapezoidalDiscreteConv` at step $n + 1$ with $n \ge 1$. -/
theorem iteratedTrapezoidalDiscreteConv_succ (h : ℝ) (g : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    iteratedTrapezoidalDiscreteConv h g (n + 1) =
      trapezoidalDiscreteConv h (iteratedTrapezoidalDiscreteConv h g n) g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 k]
  rfl

@[simp, grind =]
theorem iteratedTrapezoidalDiscreteConv_two (h : ℝ) (g : ℕ → ℝ) :
    iteratedTrapezoidalDiscreteConv h g 2 = trapezoidalDiscreteConv h g g := by
  dsimp [iteratedTrapezoidalDiscreteConv]

/-- Non-negativity of `iteratedTrapezoidalDiscreteConv` when $h \ge 0$ and `g` is non-negative on
$\{0, \ldots, k\}$. -/
theorem iteratedTrapezoidalDiscreteConv_nonneg {h : ℝ} (hh : 0 ≤ h) {g : ℕ → ℝ} {k : ℕ}
    (hg : ∀ j ≤ k, 0 ≤ g j) (n : ℕ) :
    0 ≤ iteratedTrapezoidalDiscreteConv h g n k := by
  induction n generalizing k with
  | zero => exact hg k le_rfl
  | succ m ih =>
    cases m with
    | zero => exact hg k le_rfl
    | succ l =>
      rw [iteratedTrapezoidalDiscreteConv_succ h g (Nat.succ_pos l)]
      exact trapezoidalDiscreteConv_nonneg hh
        (fun j hj ↦ ih fun i hi ↦ hg i (le_trans hi hj)) hg

/-- Binary-doubling altered trapezoidal discrete convolution scheme (Remark 3, Equation (9)):
$\bar{g}^{\circledast_{\mathrm{trap}} 2^0} = \bar{g}$ and
$\bar{g}^{\circledast_{\mathrm{trap}} 2^{\ell+1}} =
\bar{g}^{\circledast_{\mathrm{trap}} 2^\ell} \circledast_{\mathrm{trap}}
\bar{g}^{\circledast_{\mathrm{trap}} 2^\ell}$. -/
noncomputable def binaryDoublingTrapezoidalConv (h : ℝ) (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => g
  | ℓ + 1 =>
    trapezoidalDiscreteConv h
      (binaryDoublingTrapezoidalConv h g ℓ) (binaryDoublingTrapezoidalConv h g ℓ)

/-- Definitional expansion of `binaryDoublingTrapezoidalConv`. -/
theorem binaryDoublingTrapezoidalConv_def (h : ℝ) (g : ℕ → ℝ) :
    binaryDoublingTrapezoidalConv h g = fun ℓ ↦
      match ℓ with
      | 0 => g
      | m + 1 =>
        trapezoidalDiscreteConv h
          (binaryDoublingTrapezoidalConv h g m) (binaryDoublingTrapezoidalConv h g m) := by
  ext ℓ k
  cases ℓ <;> rfl

@[simp, grind =]
theorem binaryDoublingTrapezoidalConv_zero (h : ℝ) (g : ℕ → ℝ) :
    binaryDoublingTrapezoidalConv h g 0 = g := by
  dsimp [binaryDoublingTrapezoidalConv]

@[simp, grind =]
theorem binaryDoublingTrapezoidalConv_succ (h : ℝ) (g : ℕ → ℝ) (ℓ : ℕ) :
    binaryDoublingTrapezoidalConv h g (ℓ + 1) =
      trapezoidalDiscreteConv h
        (binaryDoublingTrapezoidalConv h g ℓ) (binaryDoublingTrapezoidalConv h g ℓ) := by
  dsimp [binaryDoublingTrapezoidalConv]

/-- Non-negativity of `binaryDoublingTrapezoidalConv` when $h \ge 0$ and `g` is non-negative on
$\{0, \ldots, k\}$. -/
theorem binaryDoublingTrapezoidalConv_nonneg {h : ℝ} (hh : 0 ≤ h) {g : ℕ → ℝ} {k : ℕ}
    (hg : ∀ j ≤ k, 0 ≤ g j) (ℓ : ℕ) :
    0 ≤ binaryDoublingTrapezoidalConv h g ℓ k := by
  induction ℓ generalizing k with
  | zero => exact hg k le_rfl
  | succ ℓ ih =>
    rw [binaryDoublingTrapezoidalConv_succ]
    have hle : ∀ j ≤ k, 0 ≤ binaryDoublingTrapezoidalConv h g ℓ j :=
      fun j hj ↦ ih fun i hi ↦ hg i (le_trans hi hj)
    exact trapezoidalDiscreteConv_nonneg hh hle hle

/-- Quadrature failure-probability estimator using `iteratedTrapezoidalDiscreteConv`. -/
noncomputable def approxFailureProbTrapezoidal (w : ℕ → ℝ) (h : ℝ) (g : ℕ → ℝ) (n N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), w j * iteratedTrapezoidalDiscreteConv h g n j

/-- Definitional expansion of `approxFailureProbTrapezoidal`. -/
theorem approxFailureProbTrapezoidal_def (w : ℕ → ℝ) (h : ℝ) (g : ℕ → ℝ) (n N : ℕ) :
    approxFailureProbTrapezoidal w h g n N =
      ∑ j ∈ Finset.range (N + 1), w j * iteratedTrapezoidalDiscreteConv h g n j := by
  dsimp [approxFailureProbTrapezoidal]

@[simp, grind =]
theorem approxFailureProbTrapezoidal_apply (w : ℕ → ℝ) (h : ℝ) (g : ℕ → ℝ) (n N : ℕ) :
    approxFailureProbTrapezoidal w h g n N =
      ∑ j ∈ Finset.range (N + 1), w j * iteratedTrapezoidalDiscreteConv h g n j := by
  dsimp [approxFailureProbTrapezoidal]

/-- Non-negativity of `approxFailureProbTrapezoidal` under non-negative weights, step size, and
mesh values. -/
theorem approxFailureProbTrapezoidal_nonneg {w : ℕ → ℝ} {h : ℝ} {g : ℕ → ℝ} {N : ℕ}
    (hw : ∀ j ≤ N, 0 ≤ w j) (hh : 0 ≤ h) (hg : ∀ j ≤ N, 0 ≤ g j) (n : ℕ) :
    0 ≤ approxFailureProbTrapezoidal w h g n N := by
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact mul_nonneg (hw j hjN)
    (iteratedTrapezoidalDiscreteConv_nonneg hh (fun i hi ↦ hg i (le_trans hi hjN)) n)

/-- Quadrature failure-probability estimator using `binaryDoublingTrapezoidalConv` (Eq. (9)). -/
noncomputable def approxFailureProbBinaryDoublingTrapezoidal
    (w : ℕ → ℝ) (h : ℝ) (g : ℕ → ℝ) (ℓ N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), w j * binaryDoublingTrapezoidalConv h g ℓ j

/-- Definitional expansion of `approxFailureProbBinaryDoublingTrapezoidal`. -/
theorem approxFailureProbBinaryDoublingTrapezoidal_def
    (w : ℕ → ℝ) (h : ℝ) (g : ℕ → ℝ) (ℓ N : ℕ) :
    approxFailureProbBinaryDoublingTrapezoidal w h g ℓ N =
      ∑ j ∈ Finset.range (N + 1), w j * binaryDoublingTrapezoidalConv h g ℓ j := by
  dsimp [approxFailureProbBinaryDoublingTrapezoidal]

@[simp, grind =]
theorem approxFailureProbBinaryDoublingTrapezoidal_apply
    (w : ℕ → ℝ) (h : ℝ) (g : ℕ → ℝ) (ℓ N : ℕ) :
    approxFailureProbBinaryDoublingTrapezoidal w h g ℓ N =
      ∑ j ∈ Finset.range (N + 1), w j * binaryDoublingTrapezoidalConv h g ℓ j := by
  dsimp [approxFailureProbBinaryDoublingTrapezoidal]

/-- Non-negativity of `approxFailureProbBinaryDoublingTrapezoidal` under non-negative weights, step
size, and mesh values. -/
theorem approxFailureProbBinaryDoublingTrapezoidal_nonneg
    {w : ℕ → ℝ} {h : ℝ} {g : ℕ → ℝ} {N : ℕ}
    (hw : ∀ j ≤ N, 0 ≤ w j) (hh : 0 ≤ h) (hg : ∀ j ≤ N, 0 ≤ g j) (ℓ : ℕ) :
    0 ≤ approxFailureProbBinaryDoublingTrapezoidal w h g ℓ N := by
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact mul_nonneg (hw j hjN)
    (binaryDoublingTrapezoidalConv_nonneg hh (fun i hi ↦ hg i (le_trans hi hjN)) ℓ)

/-! ### 2. General $C^2$ Regularity Preservation Under Causal Convolution -/

/-- Leibniz differentiation formula for causal convolution without assuming $u(0) = 0$:
$(u * v)'(x) = u(0) v(x) + (u' * v)(x)$. -/
theorem hasDerivAt_causalConv_general {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hv : Continuous v) (x : ℝ) :
    HasDerivAt (causalConv u v) (u 0 * v x + causalConv (deriv u) v x) x := by
  let u₀ : ℝ → ℝ := fun y ↦ u y - u 0
  have hu₀ : ContDiff ℝ 1 u₀ := hu.sub contDiff_const
  have hu₀_zero : u₀ 0 = 0 := sub_self (u 0)
  have hderiv_u₀ : deriv u₀ = deriv u := by
    ext y
    exact deriv_sub_const (u 0)
  have hsplit : causalConv u v = fun t ↦ causalConv u₀ v t + u 0 * ∫ z in (0 : ℝ)..t, v z := by
    ext t
    rw [causalConv_apply, causalConv_apply]
    have h1 : IntervalIntegrable (fun y ↦ u₀ y * v (t - y)) volume 0 t :=
      (hu₀.continuous.mul (hv.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 t
    have h2 : IntervalIntegrable (fun y ↦ u 0 * v (t - y)) volume 0 t :=
      (continuous_const.mul (hv.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 t
    have heq : (fun y ↦ u y * v (t - y)) =
        fun y ↦ u₀ y * v (t - y) + u 0 * v (t - y) := by
      ext y
      dsimp [u₀]
      ring
    rw [heq, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
    congr 2
    have hsub := intervalIntegral.integral_comp_sub_left (fun z ↦ v z) (a := (0 : ℝ)) (b := t) t
    simpa only [sub_self, sub_zero] using hsub
  have hd1 : HasDerivAt (causalConv u₀ v) (causalConv (deriv u) v x) x := by
    rw [← hderiv_u₀]
    exact hasDerivAt_causalConv hu₀ hu₀_zero hv x
  have hd2 : HasDerivAt (fun t ↦ u 0 * ∫ z in (0 : ℝ)..t, v z) (u 0 * v x) x := by
    have hint := intervalIntegral.integral_hasDerivAt_right
      (hv.intervalIntegrable 0 x) (hv.stronglyMeasurableAtFilter volume (𝓝 x)) hv.continuousAt
    exact hint.const_mul (u 0)
  rw [hsplit, add_comm]
  exact hd1.fun_add hd2

/-- Derivative of causal convolution without assuming $u(0) = 0$. -/
theorem deriv_causalConv_general {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : Continuous v) :
    deriv (causalConv u v) = fun x ↦ u 0 * v x + causalConv (deriv u) v x :=
  funext fun x ↦ (hasDerivAt_causalConv_general hu hv x).deriv

/-- Global $C^1$ regularity of $u * v$ when $u \in C^1(\mathbb{R})$ and $v \in C^0(\mathbb{R})$. -/
theorem contDiff_one_causalConv {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : Continuous v) :
    ContDiff ℝ 1 (causalConv u v) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_causalConv_general hu hv x).differentiableAt, ?_⟩
  rw [deriv_causalConv_general hu hv]
  exact (continuous_const.mul hv).add
    (continuous_causalConv (hu.continuous_deriv le_rfl) hv)

/-- Global $C^2$ regularity of $u * v$ when $u, v \in C^2(\mathbb{R})$, without assuming
vanishing at $0$. -/
theorem contDiff_two_causalConv {u v : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 2 (causalConv u v) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hdu1 : ContDiff ℝ 1 (deriv u) := by
    have h2 : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) u := hu
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at h2
    exact h2.2.2
  change ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (causalConv u v)
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_causalConv_general hu1 hv.continuous x).differentiableAt,
    by simp, ?_⟩
  rw [deriv_causalConv_general hu1 hv.continuous]
  exact (contDiff_const.mul hv1).add (contDiff_one_causalConv hdu1 hv.continuous)

/-- Interval $C^2$ regularity of $u * v$ on $[0, \gamma]$ ($\gamma > 0$) when
$u, v \in C^2([0, \gamma])$, without assuming $u(0) = 0$ or $v(0) = 0$. -/
theorem contDiffOn_two_causalConv {γ : ℝ} (hγ : 0 < γ) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 γ)) (hv : ContDiffOn ℝ 2 v (Set.Icc 0 γ)) :
    ContDiffOn ℝ 2 (causalConv u v) (Set.Icc 0 γ) := by
  obtain ⟨u₀, hu₀_cd, hu₀_eq⟩ := exists_contDiff_eqOn_Icc hγ hu
  obtain ⟨v₀, hv₀_cd, hv₀_eq⟩ := exists_contDiff_eqOn_Icc hγ hv
  have huv_cd : ContDiff ℝ 2 (causalConv u₀ v₀) := contDiff_two_causalConv hu₀_cd hv₀_cd
  have huv_eq : Set.EqOn (causalConv u₀ v₀) (causalConv u v) (Set.Icc 0 γ) :=
    causalConv_eqOn_Icc_of_eqOn hu₀_eq hv₀_eq
  exact huv_cd.contDiffOn.congr huv_eq.symm

/-- Interval $C^2$ regularity of the $n$-fold causal convolution $f^{*n}$ on $[0, \gamma]$
($\gamma > 0$) for any $f \in C^2([0, \gamma])$, without requiring $f(0) = 0$ (Remark 3). -/
theorem contDiffOn_two_iteratedCausalConv {γ : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 γ)) (n : ℕ) :
    ContDiffOn ℝ 2 (iteratedCausalConv f n) (Set.Icc 0 γ) := by
  induction n with
  | zero => simpa using hf
  | succ m ih =>
    cases m with
    | zero => simpa using hf
    | succ k =>
      rw [iteratedCausalConv_succ f (Nat.succ_pos k)]
      exact contDiffOn_two_causalConv hγ ih hf

/-- Semigroup addition law $f^{*(k+l)}(x) = (f^{*k} * f^{*l})(x)$ on $[0, \gamma]$ for general
$f \in C^2([0, \gamma])$ without assuming $f(0) = 0$. -/
theorem iteratedCausalConv_add_of_contDiffOn_two {γ : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 γ)) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {x : ℝ} (hx : x ∈ Set.Icc 0 γ) :
    iteratedCausalConv f (k + l) x =
      causalConv (iteratedCausalConv f k) (iteratedCausalConv f l) x := by
  obtain ⟨g, hg_cd, hg_eq⟩ := exists_contDiff_eqOn_Icc hγ hf
  calc
    iteratedCausalConv f (k + l) x
        = iteratedCausalConv g (k + l) x :=
          (iteratedCausalConv_eqOn_Icc_of_eqOn hg_eq (k + l) hx).symm
    _ = causalConv (iteratedCausalConv g k) (iteratedCausalConv g l) x :=
          iteratedCausalConv_add hg_cd.continuous hk hl x
    _ = causalConv (iteratedCausalConv f k) (iteratedCausalConv f l) x :=
          causalConv_eqOn_Icc_of_eqOn (iteratedCausalConv_eqOn_Icc_of_eqOn hg_eq k)
            (iteratedCausalConv_eqOn_Icc_of_eqOn hg_eq l) hx

/-! ### 3. Remark 3 Quadrature and Convolution Convergence Bounds ($p = 1, r = 2$) -/

/-- Exact identification of `trapezoidalDiscreteConv` on mesh samples with `compositeTrapezoidal`
applied to $t \mapsto u(t) v(x_k - t)$ on $[0, x_k]$ for $k \ge 1$. -/
private theorem compositeTrapezoidal_convIntegrand_eq {γ : ℝ} {u v : ℝ → ℝ} {N k : ℕ}
    (hk : 1 ≤ k) :
    compositeTrapezoidal (fun t ↦ u t * v (meshNode γ N k - t)) 0 (meshNode γ N k) k =
      trapezoidalDiscreteConv (meshStep γ N) (sampleOnMesh u γ N) (sampleOnMesh v γ N) k := by
  let xk : ℝ := meshNode γ N k
  let H : ℝ → ℝ := fun t ↦ u t * v (xk - t)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep_eq : trapezoidalStep 0 xk k = meshStep γ N := by
    rw [trapezoidalStep_def, sub_zero, show xk = (k : ℝ) * meshStep γ N from rfl,
      mul_div_cancel_left₀ _ hk0]
  have hnode_eq : ∀ j : ℕ, trapezoidalNode 0 xk k j = meshNode γ N j := fun j ↦ by
    rw [trapezoidalNode_def, zero_add, hstep_eq, meshNode_def]
  rw [compositeTrapezoidal_eq_step_mul_sum_Ico H 0 xk (by omega), hstep_eq,
    trapezoidalDiscreteConv_def, ite_eq_right (by omega)]
  have h0 : H 0 = sampleOnMesh u γ N 0 * sampleOnMesh v γ N k := by
    simp [H, xk, sampleOnMesh_apply]
  have hxk : H xk = sampleOnMesh u γ N k * sampleOnMesh v γ N 0 := by
    simp [H, xk, sampleOnMesh_apply]
  have hmid : (∑ j ∈ Finset.Ico 1 k, H (trapezoidalNode 0 xk k j)) =
      ∑ j ∈ Finset.Ico 1 k, sampleOnMesh u γ N j * sampleOnMesh v γ N (k - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := (Finset.mem_Ico.mp hj).2.le
    rw [hnode_eq j]
    dsimp [H, xk]
    rw [← meshNode_sub hj_le]
  rw [h0, hxk, hmid]
  ring

/-- Non-negativity of the second-derivative supremum on $[0, x_1]$ when $0 \le x_1$. -/
private theorem sSup_abs_iteratedDerivWithin_nonneg (H : ℝ → ℝ) {x₁ : ℝ} (hx₁ : 0 ≤ x₁) :
    0 ≤ sSup ((fun y ↦ |iteratedDerivWithin 2 H (Set.Icc 0 x₁) y|) '' Set.Icc 0 x₁) := by
  let s := (fun y ↦ |iteratedDerivWithin 2 H (Set.Icc 0 x₁) y|) '' Set.Icc 0 x₁
  change 0 ≤ sSup s
  by_cases hbdd : BddAbove s
  · exact (abs_nonneg _).trans
      (le_csSup hbdd (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hx₁)))
  · rw [Real.sSup_def]
    simp [hbdd]

/-- Single-step composite trapezoidal convolution quadrature bound on $[0, x_k]$ for general
$u, v \in C^2([0, \gamma])$ without assuming $u(0) = 0$ or $v(0) = 0$. -/
theorem abs_trapezoidalDiscreteConv_sub_causalConv_le {γ : ℝ} (hγ : 0 < γ)
    {u v : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc 0 γ))
    (hv : ContDiffOn ℝ 2 v (Set.Icc 0 γ)) {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    |trapezoidalDiscreteConv (meshStep γ N) (sampleOnMesh u γ N)
        (sampleOnMesh v γ N) k -
      causalConv u v (meshNode γ N k)| ≤
      (γ ^ 3 / 12) *
        sSup ((fun y ↦ |iteratedDerivWithin 2
          (fun t ↦ u t * v (meshNode γ N k - t))
          (Set.Icc 0 (meshNode γ N k)) y|) '' Set.Icc 0 (meshNode γ N k)) *
        (N : ℝ) ^ (-2 : ℤ) := by
  have hxk_mem : meshNode γ N k ∈ Set.Icc 0 γ := meshNode_mem_Icc hγ.le hk
  have hNpow_nonneg : 0 ≤ (N : ℝ) ^ (-2 : ℤ) := zpow_nonneg (Nat.cast_nonneg N) _
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [trapezoidalDiscreteConv_zero, meshNode_zero, causalConv_zero_right, sub_self, abs_zero]
    exact mul_nonneg
      (mul_nonneg (by positivity) (sSup_abs_iteratedDerivWithin_nonneg _ le_rfl))
      hNpow_nonneg
  · let xk : ℝ := meshNode γ N k
    have hxk_pos : 0 < xk := by
      have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hh_pos : 0 < meshStep γ N := meshStep_pos hγ (by omega)
      simpa [xk, meshNode_def] using mul_pos hk_posR hh_pos
    let H : ℝ → ℝ := fun t ↦ u t * v (xk - t)
    have hH_cd : ContDiffOn ℝ 2 H (Set.Icc 0 xk) := by
      have hu_sub : ContDiffOn ℝ 2 u (Set.Icc 0 xk) :=
        hu.mono (Set.Icc_subset_Icc_right hxk_mem.2)
      have hv_sub : ContDiffOn ℝ 2 (fun t ↦ v (xk - t)) (Set.Icc 0 xk) :=
        (hv.mono (Set.Icc_subset_Icc_right hxk_mem.2)).comp
          (contDiff_const.sub contDiff_id).contDiffOn
          fun t ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self xk ht.1⟩
      exact hu_sub.mul hv_sub
    obtain ⟨G, hG_cd, hG_eq⟩ := exists_contDiff_eqOn_Icc hxk_pos hH_cd
    let M : ℝ :=
      sSup ((fun y ↦ |iteratedDerivWithin 2 H (Set.Icc 0 xk) y|) '' Set.Icc 0 xk)
    have hG_diff : Differentiable ℝ G := hG_cd.differentiable (by decide)
    have hG'_cd : ContDiff ℝ 1 (deriv G) := by
      have h2 : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) G := hG_cd
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at h2
      exact h2.2.2
    have hG'_diff : Differentiable ℝ (deriv G) := hG'_cd.differentiable one_ne_zero
    have hG''_cont : Continuous (iteratedDeriv 2 G) := hG_cd.continuous_iteratedDeriv 2 le_rfl
    have hG''_int : IntervalIntegrable (iteratedDeriv 2 G) volume 0 xk :=
      hG''_cont.intervalIntegrable 0 xk
    have hM_bound : ∀ y ∈ Set.Icc 0 xk, |iteratedDeriv 2 G y| ≤ M := by
      intro y hy
      have hcont : ContinuousOn
          (fun z ↦ |iteratedDerivWithin 2 H (Set.Icc 0 xk) z|) (Set.Icc 0 xk) := by
        refine hG''_cont.abs.continuousOn.congr fun z hz ↦ ?_
        dsimp only
        rw [iteratedDeriv_eq_iteratedDerivWithin_Icc hxk_pos hG_cd hG_eq le_rfl hz]
      rw [iteratedDeriv_eq_iteratedDerivWithin_Icc hxk_pos hG_cd hG_eq le_rfl hy]
      exact le_csSup (isCompact_Icc.bddAbove_image hcont) (Set.mem_image_of_mem _ hy)
    have htrap := intervalIntegral.abs_integral_sub_compositeTrapezoidal_le
      (f := G) (f' := deriv G) (f'' := iteratedDeriv 2 G) (a := 0) (b := xk) (M := M)
      (n := k) hxk_pos.le hk_pos
      (fun y _ ↦ (hG_diff y).hasDerivAt)
      (fun y _ ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hG'_diff y).hasDerivAt)
      hG''_int hM_bound
    have hint_eq : (∫ y in (0 : ℝ)..xk, G y) = causalConv u v xk := by
      rw [causalConv_apply]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hxk_pos.le] at hy
      exact hG_eq hy
    have hcomp_eq : compositeTrapezoidal G 0 xk k =
        trapezoidalDiscreteConv (meshStep γ N) (sampleOnMesh u γ N)
          (sampleOnMesh v γ N) k := by
      rw [← compositeTrapezoidal_convIntegrand_eq hk_pos,
        compositeTrapezoidal_eq_step_mul_sum_Ico G 0 xk hk_pos.ne',
        compositeTrapezoidal_eq_step_mul_sum_Ico H 0 xk hk_pos.ne']
      have h0 : G 0 = H 0 := hG_eq (Set.left_mem_Icc.mpr hxk_pos.le)
      have hxk : G xk = H xk := hG_eq (Set.right_mem_Icc.mpr hxk_pos.le)
      have hstep_eq : trapezoidalStep 0 xk k = meshStep γ N := by
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
        rw [trapezoidalStep_def, sub_zero, show xk = (k : ℝ) * meshStep γ N from rfl,
          mul_div_cancel_left₀ _ hk0]
      have hmid : (∑ j ∈ Finset.Ico 1 k, G (trapezoidalNode 0 xk k j)) =
          ∑ j ∈ Finset.Ico 1 k, H (trapezoidalNode 0 xk k j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < k := (Finset.mem_Ico.mp hj).2
        have hj_mem : trapezoidalNode 0 xk k j ∈ Set.Icc 0 xk := by
          rw [trapezoidalNode_def, zero_add, hstep_eq]
          refine ⟨mul_nonneg (Nat.cast_nonneg j) (meshStep_nonneg hγ.le N), ?_⟩
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj_lt.le) (meshStep_nonneg hγ.le N)
        exact hG_eq hj_mem
      rw [h0, hxk, hmid]
    rw [hint_eq, hcomp_eq, abs_sub_comm] at htrap
    refine htrap.trans ?_
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_le_N : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN)).mpr
      (Nat.cast_le.mpr hk)
    have hM_nonneg : 0 ≤ M := sSup_abs_iteratedDerivWithin_nonneg H hxk_pos.le
    have hzpow : (N : ℝ) ^ (-2 : ℤ) = ((N : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have halg : M * (xk - 0) ^ 3 / (12 * (k : ℝ) ^ 2) =
        ((k : ℝ) / (N : ℝ)) * ((γ ^ 3 / 12) * M * (N : ℝ) ^ (-2 : ℤ)) := by
      have hxk_def : xk = (k : ℝ) * (γ / (N : ℝ)) := rfl
      rw [hxk_def, hzpow]
      field_simp
      ring
    rw [halg]
    exact mul_le_of_le_one_left (by positivity) hk_le_N

/-- Explicit-constant Remark 3 Lemma 1 ($p = 1$, $O(N^{-2})$) pointwise error bound for
`iteratedTrapezoidalDiscreteConv` on general non-negative $f \in C^2([0, \gamma])$ without
assuming $f(0) = 0$. -/
theorem fNumConvErr_trapezoidal_explicit {γ : ℝ} (hγ : 0 < γ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 γ))
    (hf_nonneg : ∀ x ∈ Set.Icc 0 γ, 0 ≤ f x)
    {n N k : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) (hk : k ≤ N) :
    |iteratedTrapezoidalDiscreteConv (meshStep γ N) (sampleOnMesh f γ N) n k -
      iteratedCausalConv f n (meshNode γ N k)| ≤
      (1 + meshNode γ N k) ^ (n - 2) * (γ ^ 3 / 12) *
        convErrorC2 f 1 γ N n k * (N : ℝ) ^ (-2 : ℤ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d generalizing k with
  | zero =>
    simp only [Nat.add_zero, Nat.sub_self, pow_zero, one_mul,
      iteratedTrapezoidalDiscreteConv_two, iteratedCausalConv_two]
    have hstep := abs_trapezoidalDiscreteConv_sub_causalConv_le hγ hf hf hN hk
    have hC2 : convDerivMax f 1 1 (meshNode γ N k) ≤ convErrorC2 f 1 γ N 2 k :=
      convDerivMax_le_convErrorC2 f 1 γ N le_rfl k
    have hsSup_eq :
        sSup ((fun y ↦ |iteratedDerivWithin 2 (fun t ↦ f t * f (meshNode γ N k - t))
          (Set.Icc 0 (meshNode γ N k)) y|) '' Set.Icc 0 (meshNode γ N k)) =
        convDerivMax f 1 1 (meshNode γ N k) := by
      rw [convDerivMax_def]
      simp only [mul_one, iteratedCausalConv_one]
    rw [hsSup_eq] at hstep
    refine hstep.trans ?_
    have hNpow : 0 ≤ (N : ℝ) ^ (-2 : ℤ) := zpow_nonneg (Nat.cast_nonneg N) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC2 (by positivity)) hNpow
  | succ d ih =>
    set nBar := 2 + d
    have hnBar1 : 1 ≤ nBar := by omega
    have hadd : 2 + (d + 1) = nBar + 1 := by omega
    rw [hadd, iteratedTrapezoidalDiscreteConv_succ _ _ hnBar1,
      iteratedCausalConv_succ _ hnBar1]
    set h := meshStep γ N
    set fBar := sampleOnMesh f γ N
    set fBar_n := iteratedTrapezoidalDiscreteConv h fBar nBar
    set f_n := iteratedCausalConv f nBar
    set uBar := sampleOnMesh f_n γ N
    have hsplit : trapezoidalDiscreteConv h fBar_n fBar k - causalConv f_n f (meshNode γ N k) =
        (trapezoidalDiscreteConv h fBar_n fBar k - trapezoidalDiscreteConv h uBar fBar k) +
        (trapezoidalDiscreteConv h uBar fBar k - causalConv f_n f (meshNode γ N k)) := by ring
    have htri : |trapezoidalDiscreteConv h fBar_n fBar k - causalConv f_n f (meshNode γ N k)| ≤
        |trapezoidalDiscreteConv h fBar_n fBar k - trapezoidalDiscreteConv h uBar fBar k| +
        |trapezoidalDiscreteConv h uBar fBar k - causalConv f_n f (meshNode γ N k)| := by
      rw [hsplit]
      exact abs_add_le _ _
    have hh_nonneg : 0 ≤ h := meshStep_nonneg hγ.le N
    have hC1_nonneg : 0 ≤ γ ^ 3 / 12 := by positivity
    have hNpow_nonneg : 0 ≤ (N : ℝ) ^ (-2 : ℤ) := zpow_nonneg (Nat.cast_nonneg N) _
    have hxk_nonneg : 0 ≤ meshNode γ N k := meshNode_nonneg hγ.le N k
    set M_err : ℝ := (1 + meshNode γ N k) ^ (nBar - 2) * (γ ^ 3 / 12) *
      convErrorC2 f 1 γ N (nBar + 1) k * (N : ℝ) ^ (-2 : ℤ)
    have hM_err_nonneg : 0 ≤ M_err :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC1_nonneg)
        (convErrorC2_nonneg f 1 γ N (nBar + 1) k)) hNpow_nonneg
    have hI :
        |trapezoidalDiscreteConv h fBar_n fBar k - trapezoidalDiscreteConv h uBar fBar k| ≤
          meshNode γ N k * M_err := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp [trapezoidalDiscreteConv_zero]
      · have hterm_le : ∀ j ≤ k, |(fBar_n j - uBar j) * fBar (k - j)| ≤ M_err := by
          intro j hjk
          have hjN : j ≤ N := le_trans hjk hk
          have hfkj : 0 ≤ fBar (k - j) :=
            hf_nonneg _ (meshNode_mem_Icc hγ.le (le_trans (Nat.sub_le k j) hk))
          have hih_j := ih hjN (by omega)
          have hpow_mono : (1 + meshNode γ N j) ^ (nBar - 2) ≤
              (1 + meshNode γ N k) ^ (nBar - 2) :=
            pow_le_pow_left₀ (by linarith [meshNode_nonneg hγ.le N j])
              (add_le_add_right (meshNode_le_of_le hγ.le hjk) 1) (nBar - 2)
          have hC2_step := convErrorC2_mul_le_succ f 1 γ N nBar hjk
          rw [abs_mul, abs_of_nonneg hfkj]
          calc
            |fBar_n j - uBar j| * fBar (k - j)
                ≤ ((1 + meshNode γ N j) ^ (nBar - 2) * (γ ^ 3 / 12) *
                    convErrorC2 f 1 γ N nBar j * (N : ℝ) ^ (-2 : ℤ)) *
                  f (meshNode γ N (k - j)) := mul_le_mul_of_nonneg_right hih_j hfkj
            _ = (1 + meshNode γ N j) ^ (nBar - 2) * (γ ^ 3 / 12) *
                  (convErrorC2 f 1 γ N nBar j * f (meshNode γ N (k - j))) *
                  (N : ℝ) ^ (-2 : ℤ) := by ring
            _ ≤ M_err := by
                  refine mul_le_mul_of_nonneg_right ?_ hNpow_nonneg
                  refine mul_le_mul (mul_le_mul_of_nonneg_right hpow_mono hC1_nonneg) hC2_step
                    (mul_nonneg (convErrorC2_nonneg f 1 γ N nBar j) hfkj) (by positivity)
        have hdiff_eq :
            trapezoidalDiscreteConv h fBar_n fBar k - trapezoidalDiscreteConv h uBar fBar k =
              h * ∑ j ∈ Finset.Ico 1 k, (fBar_n j - uBar j) * fBar (k - j) +
              (h / 2) * ((fBar_n 0 - uBar 0) * fBar (k - 0)) +
              (h / 2) * ((fBar_n k - uBar k) * fBar (k - k)) := by
          rw [trapezoidalDiscreteConv_def, ite_eq_right hk_pos.ne',
            trapezoidalDiscreteConv_def, ite_eq_right hk_pos.ne', Nat.sub_zero, Nat.sub_self]
          have hsum_sub :
              (∑ j ∈ Finset.Ico 1 k, fBar_n j * fBar (k - j)) -
                ∑ j ∈ Finset.Ico 1 k, uBar j * fBar (k - j) =
                ∑ j ∈ Finset.Ico 1 k, (fBar_n j - uBar j) * fBar (k - j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          calc
            h * (∑ j ∈ Finset.Ico 1 k, fBar_n j * fBar (k - j)) +
                h * (fBar_n 0 * fBar k + fBar_n k * fBar 0) / 2 -
              (h * (∑ j ∈ Finset.Ico 1 k, uBar j * fBar (k - j)) +
                h * (uBar 0 * fBar k + uBar k * fBar 0) / 2)
                = h * ((∑ j ∈ Finset.Ico 1 k, fBar_n j * fBar (k - j)) -
                    ∑ j ∈ Finset.Ico 1 k, uBar j * fBar (k - j)) +
                  (h / 2) * ((fBar_n 0 - uBar 0) * fBar k) +
                  (h / 2) * ((fBar_n k - uBar k) * fBar 0) := by ring
            _ = _ := by rw [hsum_sub]
        have hmid_abs :
            |h * ∑ j ∈ Finset.Ico 1 k, (fBar_n j - uBar j) * fBar (k - j)| ≤
              h * (((k - 1 : ℕ) : ℝ) * M_err) := by
          rw [abs_mul, abs_of_nonneg hh_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ hh_nonneg
          calc
            |∑ j ∈ Finset.Ico 1 k, (fBar_n j - uBar j) * fBar (k - j)|
                ≤ ∑ j ∈ Finset.Ico 1 k, |(fBar_n j - uBar j) * fBar (k - j)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.Ico 1 k, M_err :=
                  Finset.sum_le_sum fun j hj ↦ hterm_le j (Finset.mem_Ico.mp hj).2.le
            _ = ((k - 1 : ℕ) : ℝ) * M_err := by simp [Nat.card_Ico]
        have h0_abs : |(h / 2) * ((fBar_n 0 - uBar 0) * fBar (k - 0))| ≤ (h / 2) * M_err := by
          rw [abs_mul, abs_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left (hterm_le 0 (Nat.zero_le k)) (by linarith)
        have hk_abs : |(h / 2) * ((fBar_n k - uBar k) * fBar (k - k))| ≤ (h / 2) * M_err := by
          rw [abs_mul, abs_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left (hterm_le k le_rfl) (by linarith)
        have hcast_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk_pos, Nat.cast_one]
        calc
          |trapezoidalDiscreteConv h fBar_n fBar k - trapezoidalDiscreteConv h uBar fBar k|
              ≤ |h * ∑ j ∈ Finset.Ico 1 k, (fBar_n j - uBar j) * fBar (k - j) +
                  (h / 2) * ((fBar_n 0 - uBar 0) * fBar (k - 0))| +
                |(h / 2) * ((fBar_n k - uBar k) * fBar (k - k))| := by
                rw [hdiff_eq]
                exact abs_add_le _ _
          _ ≤ |h * ∑ j ∈ Finset.Ico 1 k, (fBar_n j - uBar j) * fBar (k - j)| +
                |(h / 2) * ((fBar_n 0 - uBar 0) * fBar (k - 0))| +
                |(h / 2) * ((fBar_n k - uBar k) * fBar (k - k))| := by
                gcongr
                exact abs_add_le _ _
          _ ≤ h * (((k - 1 : ℕ) : ℝ) * M_err) + (h / 2) * M_err + (h / 2) * M_err :=
                add_le_add (add_le_add hmid_abs h0_abs) hk_abs
          _ = meshNode γ N k * M_err := by
                rw [hcast_sub, show h = meshStep γ N from rfl, meshNode_def]
                ring
    have hII :
        |trapezoidalDiscreteConv h uBar fBar k - causalConv f_n f (meshNode γ N k)| ≤
          1 * M_err := by
      have hfn_cd : ContDiffOn ℝ 2 f_n (Set.Icc 0 γ) :=
        contDiffOn_two_iteratedCausalConv hγ hf nBar
      have hstep := abs_trapezoidalDiscreteConv_sub_causalConv_le hγ hfn_cd hf hN hk
      have hsSup_eq :
          sSup ((fun y ↦ |iteratedDerivWithin 2 (fun t ↦ f_n t * f (meshNode γ N k - t))
            (Set.Icc 0 (meshNode γ N k)) y|) '' Set.Icc 0 (meshNode γ N k)) =
          convDerivMax f 1 nBar (meshNode γ N k) := by rw [convDerivMax_def]
      rw [hsSup_eq] at hstep
      have hC2 : convDerivMax f 1 nBar (meshNode γ N k) ≤ convErrorC2 f 1 γ N (nBar + 1) k :=
        convDerivMax_le_convErrorC2 f 1 γ N hnBar1 k
      have h1_le_pow : (1 : ℝ) ≤ (1 + meshNode γ N k) ^ (nBar - 2) :=
        one_le_pow₀ (by linarith)
      calc
        |trapezoidalDiscreteConv h uBar fBar k - causalConv f_n f (meshNode γ N k)|
            ≤ (γ ^ 3 / 12) * convDerivMax f 1 nBar (meshNode γ N k) * (N : ℝ) ^ (-2 : ℤ) := hstep
        _ ≤ (γ ^ 3 / 12) * convErrorC2 f 1 γ N (nBar + 1) k * (N : ℝ) ^ (-2 : ℤ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC2 hC1_nonneg) hNpow_nonneg
        _ = 1 * ((γ ^ 3 / 12) * convErrorC2 f 1 γ N (nBar + 1) k * (N : ℝ) ^ (-2 : ℤ)) :=
              (one_mul _).symm
        _ ≤ (1 + meshNode γ N k) ^ (nBar - 2) *
              ((γ ^ 3 / 12) * convErrorC2 f 1 γ N (nBar + 1) k * (N : ℝ) ^ (-2 : ℤ)) :=
              mul_le_mul_of_nonneg_right h1_le_pow
                (mul_nonneg (mul_nonneg hC1_nonneg (convErrorC2_nonneg _ _ _ _ _ _))
                  hNpow_nonneg)
        _ = 1 * M_err := by simp [M_err]; ring
    have hpow_succ : (1 + meshNode γ N k) ^ (nBar + 1 - 2) =
        (meshNode γ N k + 1) * (1 + meshNode γ N k) ^ (nBar - 2) := by
      have hsub : nBar + 1 - 2 = (nBar - 2) + 1 := by omega
      rw [hsub, pow_succ', add_comm 1 (meshNode γ N k)]
    refine htri.trans ((add_le_add hI hII).trans_eq ?_)
    simp only [M_err]
    rw [hpow_succ]
    ring

/-- Existential-constant Remark 3 Lemma 1 ($p = 1$, $O(N^{-2})$) pointwise error bound for
`iteratedTrapezoidalDiscreteConv` on general non-negative $f \in C^2([0, \gamma])$. -/
theorem fNumConvErr_trapezoidal {γ : ℝ} (hγ : 0 < γ) :
    ∃ C₁ > 0, ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 2 f (Set.Icc 0 γ) →
      (∀ x ∈ Set.Icc 0 γ, 0 ≤ f x) →
      ∀ {n N k : ℕ}, 2 ≤ n → 1 ≤ N → k ≤ N →
        |iteratedTrapezoidalDiscreteConv (meshStep γ N) (sampleOnMesh f γ N) n k -
          iteratedCausalConv f n (meshNode γ N k)| ≤
          (1 + meshNode γ N k) ^ (n - 2) * C₁ *
            convErrorC2 f 1 γ N n k * (N : ℝ) ^ (-2 : ℤ) :=
  ⟨γ ^ 3 / 12, by positivity,
    fun hf hf_nonneg _ _ _ hn hN hk ↦
      fNumConvErr_trapezoidal_explicit hγ hf hf_nonneg hn hN hk⟩

/-- Pointwise upper bound on the $2$-nd within-interval derivative of $f^{*n}$ on $[0, \gamma]$
when $f \in C^2([0, \gamma])$ without assuming $f(0) = 0$. -/
private theorem abs_iteratedDerivWithin_two_le_maxIteratedCausalConvDeriv {n : ℕ} {γ : ℝ}
    (hγ : 0 < γ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 γ))
    {x : ℝ} (hx : x ∈ Set.Icc 0 γ) :
    |iteratedDerivWithin 2 (iteratedCausalConv f n) (Set.Icc 0 γ) x| ≤
      maxIteratedCausalConvDeriv f 2 n γ := by
  have hfn_cd : ContDiffOn ℝ 2 (iteratedCausalConv f n) (Set.Icc 0 γ) :=
    contDiffOn_two_iteratedCausalConv hγ hf n
  obtain ⟨g, hg_cd, hg_eq⟩ := exists_contDiff_eqOn_Icc hγ hfn_cd
  have hcont : ContinuousOn
      (fun y ↦ |iteratedDerivWithin 2 (iteratedCausalConv f n) (Set.Icc 0 γ) y|)
      (Set.Icc 0 γ) := by
    refine (hg_cd.continuous_iteratedDeriv 2 le_rfl).abs.continuousOn.congr fun y hy ↦ ?_
    dsimp only
    rw [iteratedDeriv_eq_iteratedDerivWithin_Icc hγ hg_cd hg_eq le_rfl hy]
  rw [maxIteratedCausalConvDeriv_def]
  exact le_csSup (isCompact_Icc.bddAbove_image hcont) (Set.mem_image_of_mem _ hx)

/-- Explicit-constant Remark 3 Theorem 1 ($p = 1, r = 2$) convergence bound for
`approxFailureProbTrapezoidal` with `trapezoidWeight` on general non-negative
$f \in C^2([0, \gamma])$ without assuming $f(0) = 0$. -/
theorem errorEstimate_trapezoidalDiscreteConv_explicit {γ : ℝ} (hγ : 0 < γ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 γ))
    (hf_nonneg : ∀ x ∈ Set.Icc 0 γ, 0 ≤ f x)
    {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) :
    |approxFailureProbTrapezoidal (trapezoidWeight (meshStep γ N) N)
        (meshStep γ N) (sampleOnMesh f γ N) n N -
      failureProb f n γ| ≤
      γ * (γ ^ 3 / 12) * convErrorC2Bar f 1 γ N n * (N : ℝ) ^ (-2 : ℤ) +
      closedNewtonCotesErrorConst 1 γ *
        maxIteratedCausalConvDeriv f 2 n γ * (N : ℝ) ^ (-2 : ℤ) := by
  set h := meshStep γ N
  set w := trapezoidWeight h N
  set fBar := sampleOnMesh f γ N
  set f_n := iteratedCausalConv f n
  have hh_nonneg : 0 ≤ h := meshStep_nonneg hγ.le N
  have hw_nonneg : ∀ j : ℕ, 0 ≤ w j := trapezoidWeight_nonneg hh_nonneg N
  have hw_sum : ∑ j ∈ Finset.range (N + 1), w j = γ := by
    rw [sum_trapezoidWeight hN]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [h, meshStep_def, mul_div_cancel₀ _ hN0]
  have hfn_cd : ContDiffOn ℝ 2 f_n (Set.Icc 0 γ) := contDiffOn_two_iteratedCausalConv hγ hf n
  rw [approxFailureProbTrapezoidal_apply, failureProb_apply]
  have hsplit :
      (∑ j ∈ Finset.range (N + 1), w j * iteratedTrapezoidalDiscreteConv h fBar n j) -
        (∫ x in (0 : ℝ)..γ, f_n x) =
        (∑ j ∈ Finset.range (N + 1),
          w j * (iteratedTrapezoidalDiscreteConv h fBar n j - f_n (meshNode γ N j))) -
        ((∫ x in (0 : ℝ)..γ, f_n x) -
          ∑ j ∈ Finset.range (N + 1), w j * f_n (meshNode γ N j)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  have htri :
      |(∑ j ∈ Finset.range (N + 1), w j * iteratedTrapezoidalDiscreteConv h fBar n j) -
        (∫ x in (0 : ℝ)..γ, f_n x)| ≤
        |∑ j ∈ Finset.range (N + 1),
          w j * (iteratedTrapezoidalDiscreteConv h fBar n j - f_n (meshNode γ N j))| +
        |(∫ x in (0 : ℝ)..γ, f_n x) -
          ∑ j ∈ Finset.range (N + 1), w j * f_n (meshNode γ N j)| := by
    rw [hsplit]
    exact abs_sub _ _
  have hC1_nonneg : 0 ≤ γ ^ 3 / 12 := by positivity
  have hNpow_nonneg : 0 ≤ (N : ℝ) ^ (-2 : ℤ) := zpow_nonneg (Nat.cast_nonneg N) _
  have hconv_err :
      |∑ j ∈ Finset.range (N + 1),
        w j * (iteratedTrapezoidalDiscreteConv h fBar n j - f_n (meshNode γ N j))| ≤
        γ * (γ ^ 3 / 12) * convErrorC2Bar f 1 γ N n * (N : ℝ) ^ (-2 : ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le : ∀ j ∈ Finset.range (N + 1),
        |w j * (iteratedTrapezoidalDiscreteConv h fBar n j - f_n (meshNode γ N j))| ≤
          w j * ((γ ^ 3 / 12) * convErrorC2Bar f 1 γ N n * (N : ℝ) ^ (-2 : ℤ)) := by
      intro j hj
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hwj : 0 ≤ w j := hw_nonneg j
      rw [abs_mul, abs_of_nonneg hwj]
      refine mul_le_mul_of_nonneg_left ?_ hwj
      have hlem1 := fNumConvErr_trapezoidal_explicit hγ hf hf_nonneg hn hN hjN
      have hbar := le_convErrorC2Bar f 1 γ hjN (n := n)
      calc
        |iteratedTrapezoidalDiscreteConv h fBar n j - f_n (meshNode γ N j)|
            ≤ (1 + meshNode γ N j) ^ (n - 2) * (γ ^ 3 / 12) *
                convErrorC2 f 1 γ N n j * (N : ℝ) ^ (-2 : ℤ) := hlem1
        _ = (γ ^ 3 / 12) *
              ((1 + meshNode γ N j) ^ (n - 2) * convErrorC2 f 1 γ N n j) *
              (N : ℝ) ^ (-2 : ℤ) := by ring
        _ ≤ (γ ^ 3 / 12) * convErrorC2Bar f 1 γ N n * (N : ℝ) ^ (-2 : ℤ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbar hC1_nonneg) hNpow_nonneg
    calc
      ∑ j ∈ Finset.range (N + 1),
          |w j * (iteratedTrapezoidalDiscreteConv h fBar n j - f_n (meshNode γ N j))|
          ≤ ∑ j ∈ Finset.range (N + 1),
              w j * ((γ ^ 3 / 12) * convErrorC2Bar f 1 γ N n * (N : ℝ) ^ (-2 : ℤ)) :=
            Finset.sum_le_sum hterm_le
      _ = γ * (γ ^ 3 / 12) * convErrorC2Bar f 1 γ N n * (N : ℝ) ^ (-2 : ℤ) := by
            rw [← Finset.sum_mul, hw_sum]
            ring
  have hquad_err :
      |(∫ x in (0 : ℝ)..γ, f_n x) -
          ∑ j ∈ Finset.range (N + 1), w j * f_n (meshNode γ N j)| ≤
        closedNewtonCotesErrorConst 1 γ *
          maxIteratedCausalConvDeriv f 2 n γ * (N : ℝ) ^ (-2 : ℤ) := by
    have heval :
        (∑ j ∈ Finset.range (N + 1), w j * f_n (meshNode γ N j)) =
          trapezoidRuleSum h N (sampleOnMesh f_n γ N) := by
      simpa [w, sampleOnMesh_apply] using
        sum_trapezoidWeight_eq_trapezoidRuleSum h hN (sampleOnMesh f_n γ N)
    rw [heval]
    have hbound := abs_integral_sub_trapezoidRuleSum_le hN hγ hfn_cd
      (M := maxIteratedCausalConvDeriv f 2 n γ)
      (fun x hx ↦ abs_iteratedDerivWithin_two_le_maxIteratedCausalConvDeriv hγ hf hx)
    refine hbound.trans_eq ?_
    have hzpow : ((N : ℝ) ^ 2)⁻¹ = (N : ℝ) ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    rw [div_eq_mul_inv, hzpow]
  exact htri.trans (add_le_add hconv_err hquad_err)

/-- Existential-constant Remark 3 Theorem 1 ($p = 1, r = 2$) convergence bound for
`approxFailureProbTrapezoidal` with `trapezoidWeight` on general non-negative
$f \in C^2([0, \gamma])$. -/
theorem errorEstimate_trapezoidalDiscreteConv {γ : ℝ} (hγ : 0 < γ) :
    ∃ C₁ > 0, ∃ C₃ > 0, ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 2 f (Set.Icc 0 γ) →
      (∀ x ∈ Set.Icc 0 γ, 0 ≤ f x) →
      ∀ {n N : ℕ}, 2 ≤ n → 1 ≤ N →
        |approxFailureProbTrapezoidal (trapezoidWeight (meshStep γ N) N)
            (meshStep γ N) (sampleOnMesh f γ N) n N -
          failureProb f n γ| ≤
          γ * C₁ * convErrorC2Bar f 1 γ N n * (N : ℝ) ^ (-2 : ℤ) +
          C₃ * maxIteratedCausalConvDeriv f 2 n γ * (N : ℝ) ^ (-2 : ℤ) :=
  ⟨γ ^ 3 / 12, by positivity,
    closedNewtonCotesErrorConst 1 γ, closedNewtonCotesErrorConst_pos le_rfl hγ,
    fun hf hf_nonneg _ _ hn hN ↦
      errorEstimate_trapezoidalDiscreteConv_explicit hγ hf hf_nonneg hn hN⟩

/-- Uniform second-derivative bound for $t \mapsto u(t) u(x_k - t)$ across all nodes
$x_k \in [0, \gamma]$ when $u \in C^2([0, \gamma])$. -/
private theorem exists_uniform_convDeriv_bound {γ : ℝ} (hγ : 0 < γ)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc 0 γ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {N k : ℕ}, 1 ≤ N → k ≤ N →
      sSup ((fun y ↦ |iteratedDerivWithin 2 (fun t ↦ u t * u (meshNode γ N k - t))
        (Set.Icc 0 (meshNode γ N k)) y|) '' Set.Icc 0 (meshNode γ N k)) ≤ D := by
  obtain ⟨U, hU_cd, hU_eq⟩ := exists_contDiff_eqOn_Icc hγ hu
  have hne : (Set.Icc 0 γ).Nonempty := nonempty_Icc.mpr hγ.le
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne
    (hU_cd.continuous_iteratedDeriv 0 (by decide)).abs.continuousOn
  obtain ⟨x₁, _, hx₁⟩ := isCompact_Icc.exists_isMaxOn hne
    (hU_cd.continuous_iteratedDeriv 1 (by decide)).abs.continuousOn
  obtain ⟨x₂, _, hx₂⟩ := isCompact_Icc.exists_isMaxOn hne
    (hU_cd.continuous_iteratedDeriv 2 le_rfl).abs.continuousOn
  let M₀ : ℝ := |iteratedDeriv 0 U x₀|
  let M₁ : ℝ := |iteratedDeriv 1 U x₁|
  let M₂ : ℝ := |iteratedDeriv 2 U x₂|
  have hM₀ : ∀ z ∈ Set.Icc 0 γ, |iteratedDeriv 0 U z| ≤ M₀ := fun z hz ↦ hx₀ hz
  have hM₁ : ∀ z ∈ Set.Icc 0 γ, |iteratedDeriv 1 U z| ≤ M₁ := fun z hz ↦ hx₁ hz
  have hM₂ : ∀ z ∈ Set.Icc 0 γ, |iteratedDeriv 2 U z| ≤ M₂ := fun z hz ↦ hx₂ hz
  let D : ℝ := M₂ * M₀ + 2 * M₁ * M₁ + M₀ * M₂
  refine ⟨D, by positivity, fun {N k} hN hk ↦ ?_⟩
  have hxk_mem : meshNode γ N k ∈ Set.Icc 0 γ := meshNode_mem_Icc hγ.le hk
  let xk : ℝ := meshNode γ N k
  refine csSup_le (Set.Nonempty.image _ (nonempty_Icc.mpr hxk_mem.1)) ?_
  rintro _ ⟨y, hy, rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hy0 : y = 0 := by
      have hy' : y ∈ Set.Icc (0 : ℝ) 0 := by simpa [xk] using hy
      linarith [hy'.1, hy'.2]
    subst hy0
    have hsub0 : Set.Icc (0 : ℝ) (meshNode γ N 0) = {0} := by simp
    have hnot : ¬UniqueDiffWithinAt ℝ ({0} : Set ℝ) 0 := by
      rw [uniqueDiffWithinAt_iff_accPt, accPt_iff_nhds]
      push Not
      exact ⟨Set.univ, Filter.univ_mem, fun _ hy ↦ hy.2⟩
    dsimp only
    rw [hsub0, iteratedDerivWithin_succ, derivWithin_zero_of_not_uniqueDiffWithinAt hnot]
    simp only [abs_zero]
    positivity
  · have hxk_pos : 0 < xk :=
      mul_pos (Nat.cast_pos.mpr hk_pos) (meshStep_pos hγ (by omega))
    let H : ℝ → ℝ := fun t ↦ u t * u (xk - t)
    let W : ℝ → ℝ := fun t ↦ U t * U (xk - t)
    have hW_cd : ContDiff ℝ 2 W :=
      hU_cd.mul (hU_cd.comp (contDiff_const.sub contDiff_id))
    have hW_eq : Set.EqOn W H (Set.Icc 0 xk) := by
      intro t ht
      have htγ : t ∈ Set.Icc 0 γ := ⟨ht.1, ht.2.trans hxk_mem.2⟩
      have hxtγ : xk - t ∈ Set.Icc 0 γ :=
        ⟨sub_nonneg.mpr ht.2, (sub_le_self xk ht.1).trans hxk_mem.2⟩
      dsimp [W, H]
      rw [hU_eq htγ, hU_eq hxtγ]
    change |iteratedDerivWithin 2 H (Set.Icc 0 xk) y| ≤ D
    rw [← iteratedDeriv_eq_iteratedDerivWithin_Icc hxk_pos hW_cd hW_eq le_rfl hy]
    have hU_sub_cd : ContDiff ℝ 2 (fun t ↦ U (xk - t)) :=
      hU_cd.comp (contDiff_const.sub contDiff_id)
    rw [show W = fun t ↦ U t * (fun s ↦ U (xk - s)) t from rfl,
      iteratedDeriv_fun_mul (hU_cd.of_le le_rfl).contDiffAt (hU_sub_cd.of_le le_rfl).contDiffAt]
    have hsub0 : iteratedDeriv (2 - 0) (fun s ↦ U (xk - s)) y =
        (-1 : ℝ) ^ 2 * iteratedDeriv 2 U (xk - y) :=
      congr_fun (iteratedDeriv_comp_const_sub 2 U xk) y
    have hsub1 : iteratedDeriv (2 - 1) (fun s ↦ U (xk - s)) y =
        (-1 : ℝ) ^ 1 * iteratedDeriv 1 U (xk - y) :=
      congr_fun (iteratedDeriv_comp_const_sub 1 U xk) y
    have hsub2 : iteratedDeriv (2 - 2) (fun s ↦ U (xk - s)) y =
        (-1 : ℝ) ^ 0 * iteratedDeriv 0 U (xk - y) :=
      congr_fun (iteratedDeriv_comp_const_sub 0 U xk) y
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_ofNat, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.choose_one_right, Nat.choose_self, hsub0, hsub1, hsub2]
    have hyγ : y ∈ Set.Icc 0 γ := ⟨hy.1, hy.2.trans hxk_mem.2⟩
    have hxyγ : xk - y ∈ Set.Icc 0 γ :=
      ⟨sub_nonneg.mpr hy.2, (sub_le_self xk hy.1).trans hxk_mem.2⟩
    have b0 : |iteratedDeriv 0 U y| ≤ M₀ := hM₀ y hyγ
    have b1 : |iteratedDeriv 1 U y| ≤ M₁ := hM₁ y hyγ
    have b2 : |iteratedDeriv 2 U y| ≤ M₂ := hM₂ y hyγ
    have c0 : |iteratedDeriv 0 U (xk - y)| ≤ M₀ := hM₀ (xk - y) hxyγ
    have c1 : |iteratedDeriv 1 U (xk - y)| ≤ M₁ := hM₁ (xk - y) hxyγ
    have c2 : |iteratedDeriv 2 U (xk - y)| ≤ M₂ := hM₂ (xk - y) hxyγ
    calc
      |iteratedDeriv 0 U y * ((-1 : ℝ) ^ 2 * iteratedDeriv 2 U (xk - y)) +
          2 * iteratedDeriv 1 U y * ((-1 : ℝ) ^ 1 * iteratedDeriv 1 U (xk - y)) +
          iteratedDeriv 2 U y * ((-1 : ℝ) ^ 0 * iteratedDeriv 0 U (xk - y))|
          ≤ |iteratedDeriv 0 U y * ((-1 : ℝ) ^ 2 * iteratedDeriv 2 U (xk - y)) +
              2 * iteratedDeriv 1 U y * ((-1 : ℝ) ^ 1 * iteratedDeriv 1 U (xk - y))| +
            |iteratedDeriv 2 U y * ((-1 : ℝ) ^ 0 * iteratedDeriv 0 U (xk - y))| :=
            abs_add_le _ _
      _ ≤ |iteratedDeriv 0 U y * ((-1 : ℝ) ^ 2 * iteratedDeriv 2 U (xk - y))| +
            |2 * iteratedDeriv 1 U y * ((-1 : ℝ) ^ 1 * iteratedDeriv 1 U (xk - y))| +
            |iteratedDeriv 2 U y * ((-1 : ℝ) ^ 0 * iteratedDeriv 0 U (xk - y))| := by
            gcongr
            exact abs_add_le _ _
      _ = |iteratedDeriv 0 U y| * |iteratedDeriv 2 U (xk - y)| +
            2 * |iteratedDeriv 1 U y| * |iteratedDeriv 1 U (xk - y)| +
            |iteratedDeriv 2 U y| * |iteratedDeriv 0 U (xk - y)| := by
            simp [abs_mul]
      _ ≤ M₀ * M₂ + 2 * M₁ * M₁ + M₂ * M₀ := by gcongr
      _ = D := by dsimp [D]; ring

/-- Auxiliary induction for all $\ell \in \mathbb{N}$ establishing $O(N^{-2})$ convergence of
`binaryDoublingTrapezoidalConv` on $C^2([0, \gamma])$. -/
private theorem binaryDoublingTrapezoidalConv_err_aux {γ : ℝ} (hγ : 0 < γ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 γ)) (ℓ : ℕ) :
    ∃ C > 0, ∀ {N k : ℕ}, 1 ≤ N → k ≤ N →
      |binaryDoublingTrapezoidalConv (meshStep γ N) (sampleOnMesh f γ N) ℓ k -
        iteratedCausalConv f (2 ^ ℓ) (meshNode γ N k)| ≤
        C * (N : ℝ) ^ (-2 : ℤ) := by
  induction ℓ with
  | zero =>
    refine ⟨1, zero_lt_one, fun {N k} hN _ ↦ ?_⟩
    simp only [pow_zero, binaryDoublingTrapezoidalConv_zero, iteratedCausalConv_one,
      sampleOnMesh_apply, sub_self, abs_zero, one_mul]
    exact zpow_nonneg (Nat.cast_nonneg N) _
  | succ ℓ ih =>
    obtain ⟨C, hC_pos, hC⟩ := ih
    let u : ℝ → ℝ := iteratedCausalConv f (2 ^ ℓ)
    have hu_cd : ContDiffOn ℝ 2 u (Set.Icc 0 γ) :=
      contDiffOn_two_iteratedCausalConv hγ hf (2 ^ ℓ)
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hγ.le)
      hu_cd.continuousOn.abs
    let M : ℝ := |u x₀|
    have hM_nonneg : 0 ≤ M := abs_nonneg _
    have hM_bound : ∀ x ∈ Set.Icc 0 γ, |u x| ≤ M := fun x hx ↦ hx₀ hx
    obtain ⟨D, hD_nonneg, hD⟩ := exists_uniform_convDeriv_bound hγ hu_cd
    let B : ℝ := M + C
    let C' : ℝ := γ * (B + M) * C + (γ ^ 3 / 12) * D + 1
    have hC'_pos : 0 < C' := by positivity
    refine ⟨C', hC'_pos, fun {N k} hN hk ↦ ?_⟩
    set h := meshStep γ N
    set fBar := sampleOnMesh f γ N
    set g := binaryDoublingTrapezoidalConv h fBar ℓ
    set uBar := sampleOnMesh u γ N
    have hNpow_nonneg : 0 ≤ (N : ℝ) ^ (-2 : ℤ) := zpow_nonneg (Nat.cast_nonneg N) _
    have hNpow_le_one : (N : ℝ) ^ (-2 : ℤ) ≤ 1 := by
      have hzpow : (N : ℝ) ^ (-2 : ℤ) = ((N : ℝ) ^ 2)⁻¹ := by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
      rw [hzpow]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hN))
    have hg_bound : ∀ j ≤ N, |g j| ≤ B := fun j hj ↦ by
      calc
        |g j| = |(g j - u (meshNode γ N j)) + u (meshNode γ N j)| := by ring_nf
        _ ≤ |g j - u (meshNode γ N j)| + |u (meshNode γ N j)| := abs_add_le _ _
        _ ≤ C * (N : ℝ) ^ (-2 : ℤ) + M :=
              add_le_add (hC hN hj) (hM_bound _ (meshNode_mem_Icc hγ.le hj))
        _ ≤ C * 1 + M := by gcongr
        _ = B := by dsimp [B]; ring
    have hu_eq : iteratedCausalConv f (2 ^ (ℓ + 1)) (meshNode γ N k) =
        causalConv u u (meshNode γ N k) := by
      rw [pow_succ, Nat.mul_two]
      exact iteratedCausalConv_add_of_contDiffOn_two hγ hf
        Nat.one_le_two_pow Nat.one_le_two_pow (meshNode_mem_Icc hγ.le hk)
    rw [binaryDoublingTrapezoidalConv_succ, hu_eq]
    have hsplit : trapezoidalDiscreteConv h g g k - causalConv u u (meshNode γ N k) =
        (trapezoidalDiscreteConv h g g k - trapezoidalDiscreteConv h uBar uBar k) +
        (trapezoidalDiscreteConv h uBar uBar k - causalConv u u (meshNode γ N k)) := by ring
    have htri : |trapezoidalDiscreteConv h g g k - causalConv u u (meshNode γ N k)| ≤
        |trapezoidalDiscreteConv h g g k - trapezoidalDiscreteConv h uBar uBar k| +
        |trapezoidalDiscreteConv h uBar uBar k - causalConv u u (meshNode γ N k)| := by
      rw [hsplit]
      exact abs_add_le _ _
    have hI :
        |trapezoidalDiscreteConv h g g k - trapezoidalDiscreteConv h uBar uBar k| ≤
          γ * (B + M) * C * (N : ℝ) ^ (-2 : ℤ) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [trapezoidalDiscreteConv_zero, trapezoidalDiscreteConv_zero, sub_self, abs_zero]
        positivity
      · set E : ℝ := (B + M) * C * (N : ℝ) ^ (-2 : ℤ)
        have hE_nonneg : 0 ≤ E := by positivity
        have hpair : ∀ j ≤ k, |g j * g (k - j) - uBar j * uBar (k - j)| ≤ E := by
          intro j hjk
          have hjN : j ≤ N := le_trans hjk hk
          have hkjN : k - j ≤ N := le_trans (Nat.sub_le k j) hk
          have hrew : g j * g (k - j) - uBar j * uBar (k - j) =
              (g j - uBar j) * g (k - j) + uBar j * (g (k - j) - uBar (k - j)) := by ring
          rw [hrew]
          calc
            |(g j - uBar j) * g (k - j) + uBar j * (g (k - j) - uBar (k - j))|
                ≤ |(g j - uBar j) * g (k - j)| + |uBar j * (g (k - j) - uBar (k - j))| :=
                  abs_add_le _ _
            _ = |g j - u (meshNode γ N j)| * |g (k - j)| +
                  |u (meshNode γ N j)| * |g (k - j) - u (meshNode γ N (k - j))| := by
                  simp [uBar, sampleOnMesh_apply, abs_mul]
            _ ≤ (C * (N : ℝ) ^ (-2 : ℤ)) * B + M * (C * (N : ℝ) ^ (-2 : ℤ)) :=
                  add_le_add
                    (mul_le_mul (hC hN hjN) (hg_bound (k - j) hkjN) (abs_nonneg _)
                      (mul_nonneg hC_pos.le hNpow_nonneg))
                    (mul_le_mul (hM_bound _ (meshNode_mem_Icc hγ.le hjN)) (hC hN hkjN)
                      (abs_nonneg _) hM_nonneg)
            _ = E := by dsimp [E]; ring
        have hdiff_eq :
            trapezoidalDiscreteConv h g g k - trapezoidalDiscreteConv h uBar uBar k =
              h * ∑ j ∈ Finset.Ico 1 k, (g j * g (k - j) - uBar j * uBar (k - j)) +
              (h / 2) * (g 0 * g (k - 0) - uBar 0 * uBar (k - 0)) +
              (h / 2) * (g k * g (k - k) - uBar k * uBar (k - k)) := by
          rw [trapezoidalDiscreteConv_def, ite_eq_right hk_pos.ne',
            trapezoidalDiscreteConv_def, ite_eq_right hk_pos.ne', Nat.sub_zero, Nat.sub_self]
          have hsum_sub :
              (∑ j ∈ Finset.Ico 1 k, g j * g (k - j)) -
                ∑ j ∈ Finset.Ico 1 k, uBar j * uBar (k - j) =
                ∑ j ∈ Finset.Ico 1 k, (g j * g (k - j) - uBar j * uBar (k - j)) := by
            rw [← Finset.sum_sub_distrib]
          calc
            h * (∑ j ∈ Finset.Ico 1 k, g j * g (k - j)) +
                h * (g 0 * g k + g k * g 0) / 2 -
              (h * (∑ j ∈ Finset.Ico 1 k, uBar j * uBar (k - j)) +
                h * (uBar 0 * uBar k + uBar k * uBar 0) / 2)
                = h * ((∑ j ∈ Finset.Ico 1 k, g j * g (k - j)) -
                    ∑ j ∈ Finset.Ico 1 k, uBar j * uBar (k - j)) +
                  (h / 2) * (g 0 * g k - uBar 0 * uBar k) +
                  (h / 2) * (g k * g 0 - uBar k * uBar 0) := by ring
            _ = _ := by rw [hsum_sub]
        have hh_nonneg : 0 ≤ h := meshStep_nonneg hγ.le N
        have hmid_abs :
            |h * ∑ j ∈ Finset.Ico 1 k, (g j * g (k - j) - uBar j * uBar (k - j))| ≤
              h * (((k - 1 : ℕ) : ℝ) * E) := by
          rw [abs_mul, abs_of_nonneg hh_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ hh_nonneg
          calc
            |∑ j ∈ Finset.Ico 1 k, (g j * g (k - j) - uBar j * uBar (k - j))|
                ≤ ∑ j ∈ Finset.Ico 1 k, |g j * g (k - j) - uBar j * uBar (k - j)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.Ico 1 k, E :=
                  Finset.sum_le_sum fun j hj ↦ hpair j (Finset.mem_Ico.mp hj).2.le
            _ = ((k - 1 : ℕ) : ℝ) * E := by simp [Nat.card_Ico]
        have h0_abs : |(h / 2) * (g 0 * g (k - 0) - uBar 0 * uBar (k - 0))| ≤ (h / 2) * E := by
          rw [abs_mul, abs_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left (hpair 0 (Nat.zero_le k)) (by linarith)
        have hk_abs : |(h / 2) * (g k * g (k - k) - uBar k * uBar (k - k))| ≤ (h / 2) * E := by
          rw [abs_mul, abs_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left (hpair k le_rfl) (by linarith)
        have hcast_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk_pos, Nat.cast_one]
        calc
          |trapezoidalDiscreteConv h g g k - trapezoidalDiscreteConv h uBar uBar k|
              ≤ |h * ∑ j ∈ Finset.Ico 1 k, (g j * g (k - j) - uBar j * uBar (k - j)) +
                  (h / 2) * (g 0 * g (k - 0) - uBar 0 * uBar (k - 0))| +
                |(h / 2) * (g k * g (k - k) - uBar k * uBar (k - k))| := by
                rw [hdiff_eq]
                exact abs_add_le _ _
          _ ≤ |h * ∑ j ∈ Finset.Ico 1 k, (g j * g (k - j) - uBar j * uBar (k - j))| +
                |(h / 2) * (g 0 * g (k - 0) - uBar 0 * uBar (k - 0))| +
                |(h / 2) * (g k * g (k - k) - uBar k * uBar (k - k))| := by
                gcongr
                exact abs_add_le _ _
          _ ≤ h * (((k - 1 : ℕ) : ℝ) * E) + (h / 2) * E + (h / 2) * E :=
                add_le_add (add_le_add hmid_abs h0_abs) hk_abs
          _ = meshNode γ N k * E := by
                rw [hcast_sub, show h = meshStep γ N from rfl, meshNode_def]
                ring
          _ ≤ γ * E := mul_le_mul_of_nonneg_right (meshNode_mem_Icc hγ.le hk).2 hE_nonneg
          _ = γ * (B + M) * C * (N : ℝ) ^ (-2 : ℤ) := by dsimp [E]; ring
    have hII :
        |trapezoidalDiscreteConv h uBar uBar k - causalConv u u (meshNode γ N k)| ≤
          (γ ^ 3 / 12) * D * (N : ℝ) ^ (-2 : ℤ) := by
      have hstep := abs_trapezoidalDiscreteConv_sub_causalConv_le hγ hu_cd hu_cd hN hk
      refine hstep.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hD hN hk) (by positivity)) hNpow_nonneg
    calc
      |trapezoidalDiscreteConv h g g k - causalConv u u (meshNode γ N k)|
          ≤ γ * (B + M) * C * (N : ℝ) ^ (-2 : ℤ) +
            (γ ^ 3 / 12) * D * (N : ℝ) ^ (-2 : ℤ) := htri.trans (add_le_add hI hII)
      _ ≤ γ * (B + M) * C * (N : ℝ) ^ (-2 : ℤ) +
            (γ ^ 3 / 12) * D * (N : ℝ) ^ (-2 : ℤ) + 1 * (N : ℝ) ^ (-2 : ℤ) :=
            le_add_of_nonneg_right (by positivity)
      _ = C' * (N : ℝ) ^ (-2 : ℤ) := by dsimp [C']; ring

/-- Remark 3 Equation (9) pointwise $O(N^{-2})$ convergence bound for
`binaryDoublingTrapezoidalConv` on general $f \in C^2([0, \gamma])$ without assuming $f(0) = 0$. -/
theorem binaryDoublingTrapezoidalConv_err {γ : ℝ} (hγ : 0 < γ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 γ))
    {ℓ : ℕ} (_ : 1 ≤ ℓ) :
    ∃ C > 0, ∀ {N k : ℕ}, 1 ≤ N → k ≤ N →
      |binaryDoublingTrapezoidalConv (meshStep γ N) (sampleOnMesh f γ N) ℓ k -
        iteratedCausalConv f (2 ^ ℓ) (meshNode γ N k)| ≤
        C * (N : ℝ) ^ (-2 : ℤ) :=
  binaryDoublingTrapezoidalConv_err_aux hγ hf ℓ

/-- Remark 3 Equation (9) $O(N^{-2})$ convergence bound for the failure-probability estimator
`approxFailureProbBinaryDoublingTrapezoidal` with `trapezoidWeight` on $C^2([0, \gamma])$. -/
theorem approxFailureProbBinaryDoublingTrapezoidal_err {γ : ℝ} (hγ : 0 < γ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 γ))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N →
      |approxFailureProbBinaryDoublingTrapezoidal (trapezoidWeight (meshStep γ N) N)
          (meshStep γ N) (sampleOnMesh f γ N) ℓ N -
        failureProb f (2 ^ ℓ) γ| ≤
        C * (N : ℝ) ^ (-2 : ℤ) := by
  obtain ⟨C_conv, hC_conv_pos, hC_conv⟩ := binaryDoublingTrapezoidalConv_err hγ hf hℓ
  set n := 2 ^ ℓ
  set f_n := iteratedCausalConv f n
  have hfn_cd : ContDiffOn ℝ 2 f_n (Set.Icc 0 γ) := contDiffOn_two_iteratedCausalConv hγ hf n
  let M : ℝ := maxIteratedCausalConvDeriv f 2 n γ
  have hM_nonneg : 0 ≤ M := maxIteratedCausalConvDeriv_nonneg 2 n hγ.le
  have hC3_pos : 0 < closedNewtonCotesErrorConst 1 γ := closedNewtonCotesErrorConst_pos le_rfl hγ
  let C' : ℝ := γ * C_conv + closedNewtonCotesErrorConst 1 γ * M
  have hC'_pos : 0 < C' := by dsimp [C']; positivity
  refine ⟨C', hC'_pos, fun {N} hN ↦ ?_⟩
  set h := meshStep γ N
  set w := trapezoidWeight h N
  set fBar := sampleOnMesh f γ N
  have hh_nonneg : 0 ≤ h := meshStep_nonneg hγ.le N
  have hw_nonneg : ∀ j : ℕ, 0 ≤ w j := trapezoidWeight_nonneg hh_nonneg N
  have hw_sum : ∑ j ∈ Finset.range (N + 1), w j = γ := by
    rw [sum_trapezoidWeight hN]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [h, meshStep_def, mul_div_cancel₀ _ hN0]
  rw [approxFailureProbBinaryDoublingTrapezoidal_apply, failureProb_apply]
  have hsplit :
      (∑ j ∈ Finset.range (N + 1), w j * binaryDoublingTrapezoidalConv h fBar ℓ j) -
        (∫ x in (0 : ℝ)..γ, f_n x) =
        (∑ j ∈ Finset.range (N + 1),
          w j * (binaryDoublingTrapezoidalConv h fBar ℓ j - f_n (meshNode γ N j))) -
        ((∫ x in (0 : ℝ)..γ, f_n x) -
          ∑ j ∈ Finset.range (N + 1), w j * f_n (meshNode γ N j)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  have htri :
      |(∑ j ∈ Finset.range (N + 1), w j * binaryDoublingTrapezoidalConv h fBar ℓ j) -
        (∫ x in (0 : ℝ)..γ, f_n x)| ≤
        |∑ j ∈ Finset.range (N + 1),
          w j * (binaryDoublingTrapezoidalConv h fBar ℓ j - f_n (meshNode γ N j))| +
        |(∫ x in (0 : ℝ)..γ, f_n x) -
          ∑ j ∈ Finset.range (N + 1), w j * f_n (meshNode γ N j)| := by
    rw [hsplit]
    exact abs_sub _ _
  have hconv_err :
      |∑ j ∈ Finset.range (N + 1),
        w j * (binaryDoublingTrapezoidalConv h fBar ℓ j - f_n (meshNode γ N j))| ≤
        γ * C_conv * (N : ℝ) ^ (-2 : ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ j ∈ Finset.range (N + 1),
          |w j * (binaryDoublingTrapezoidalConv h fBar ℓ j - f_n (meshNode γ N j))|
          ≤ ∑ j ∈ Finset.range (N + 1), w j * (C_conv * (N : ℝ) ^ (-2 : ℤ)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [abs_mul, abs_of_nonneg (hw_nonneg j)]
            exact mul_le_mul_of_nonneg_left (hC_conv hN hjN) (hw_nonneg j)
      _ = γ * C_conv * (N : ℝ) ^ (-2 : ℤ) := by rw [← Finset.sum_mul, hw_sum]; ring
  have hquad_err :
      |(∫ x in (0 : ℝ)..γ, f_n x) -
          ∑ j ∈ Finset.range (N + 1), w j * f_n (meshNode γ N j)| ≤
        closedNewtonCotesErrorConst 1 γ * M * (N : ℝ) ^ (-2 : ℤ) := by
    have heval :
        (∑ j ∈ Finset.range (N + 1), w j * f_n (meshNode γ N j)) =
          trapezoidRuleSum h N (sampleOnMesh f_n γ N) := by
      simpa [w, sampleOnMesh_apply] using
        sum_trapezoidWeight_eq_trapezoidRuleSum h hN (sampleOnMesh f_n γ N)
    rw [heval]
    have hbound := abs_integral_sub_trapezoidRuleSum_le hN hγ hfn_cd
      (M := M)
      (fun x hx ↦ abs_iteratedDerivWithin_two_le_maxIteratedCausalConvDeriv hγ hf hx)
    refine hbound.trans_eq ?_
    have hzpow : ((N : ℝ) ^ 2)⁻¹ = (N : ℝ) ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    rw [div_eq_mul_inv, hzpow]
  calc
    |(∑ j ∈ Finset.range (N + 1), w j * binaryDoublingTrapezoidalConv h fBar ℓ j) -
        (∫ x in (0 : ℝ)..γ, f_n x)|
        ≤ γ * C_conv * (N : ℝ) ^ (-2 : ℤ) +
          closedNewtonCotesErrorConst 1 γ * M * (N : ℝ) ^ (-2 : ℤ) :=
          htri.trans (add_le_add hconv_err hquad_err)
    _ = C' * (N : ℝ) ^ (-2 : ℤ) := by dsimp [C']; ring

/-! ### 4. Joint Non-Vacuity Witness and Remark 3 Distribution Instantiations -/

/-- Unconditional joint-hypothesis non-vacuity witness for Remark 3
(`errorEstimate_trapezoidalDiscreteConv_explicit`) with $f(x) = x + 1$ ($f(0) = 1 \neq 0$),
$\gamma = 1$, $n = 2$, and $N = 4$, ensuring $0 < \alpha = \int_0^1 (f * f)(x)\,dx$. -/
theorem exists_errorEstimate_trapezoidal_witness :
    ∃ (γ : ℝ) (f : ℝ → ℝ) (n N : ℕ),
      0 < γ ∧ ContDiffOn ℝ 2 f (Set.Icc 0 γ) ∧ (∀ x ∈ Set.Icc 0 γ, 0 ≤ f x) ∧
      2 ≤ n ∧ 1 ≤ N ∧ 0 < failureProb f n γ ∧
      |approxFailureProbTrapezoidal (trapezoidWeight (meshStep γ N) N)
          (meshStep γ N) (sampleOnMesh f γ N) n N -
        failureProb f n γ| ≤
        γ * (γ ^ 3 / 12) * convErrorC2Bar f 1 γ N n * (N : ℝ) ^ (-2 : ℤ) +
        closedNewtonCotesErrorConst 1 γ *
          maxIteratedCausalConvDeriv f 2 n γ * (N : ℝ) ^ (-2 : ℤ) := by
  let f : ℝ → ℝ := fun x ↦ x + 1
  have hf_cd : ContDiffOn ℝ 2 f (Set.Icc 0 1) := (contDiff_id.add contDiff_const).contDiffOn
  have hf_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x := fun x hx ↦ by dsimp [f]; linarith [hx.1]
  have hconv_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≤ iteratedCausalConv f 2 x := by
    intro x hx
    rw [iteratedCausalConv_two, causalConv_apply]
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 x := intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun y : ℝ ↦ f y * f (x - y)) volume 0 x :=
      ((hf_cd.continuousOn.mono (Set.Icc_subset_Icc_right hx.2)).mul
        ((hf_cd.continuousOn.mono (Set.Icc_subset_Icc_right hx.2)).comp
          (continuous_const.sub continuous_id).continuousOn
          fun y hy ↦ ⟨sub_nonneg.mpr hy.2, sub_le_self x hy.1⟩)).intervalIntegrable_of_Icc hx.1
    calc
      x = ∫ _y in (0 : ℝ)..x, (1 : ℝ) := by simp
      _ ≤ ∫ y in (0 : ℝ)..x, f y * f (x - y) := by
            refine intervalIntegral.integral_mono_on hx.1 hint1 hint2 fun y hy ↦ ?_
            dsimp [f]
            nlinarith [hy.1, hy.2]
  have hf2_cont : ContinuousOn (iteratedCausalConv f 2) (Set.Icc 0 1) :=
    (contDiffOn_two_iteratedCausalConv zero_lt_one hf_cd 2).continuousOn
  have hfp_pos : 0 < failureProb f 2 1 := by
    rw [failureProb_apply]
    have hlow : (1 / 2 : ℝ) = ∫ x in (0 : ℝ)..1, x := by
      rw [integral_id]
      norm_num
    have hle : (∫ x in (0 : ℝ)..1, x) ≤ ∫ x in (0 : ℝ)..1, iteratedCausalConv f 2 x :=
      intervalIntegral.integral_mono_on zero_le_one
        (continuous_id.intervalIntegrable 0 1) (hf2_cont.intervalIntegrable_of_Icc zero_le_one)
        hconv_ge
    linarith
  exact ⟨1, f, 2, 4, zero_lt_one, hf_cd, hf_nonneg, le_rfl, by decide, hfp_pos,
    errorEstimate_trapezoidalDiscreteConv_explicit zero_lt_one hf_cd hf_nonneg le_rfl (by decide)⟩

/-- Section 4.2 (`df = 2`, line 898): the $\chi^2(2)$ density satisfies $f_2(0) = 1/2 \neq 0$
and belongs to $C^2([0, \gamma])$ for every $\gamma \in \mathbb{R}$. -/
theorem chiSquaredPDFReal_two_contDiffOn_two (γ : ℝ) :
    ContDiffOn ℝ 2 (TauCeti.Probability.chiSquaredPDFReal 2) (Set.Icc 0 γ) := by
  have hcd : ContDiff ℝ 2 (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-x / 2)) := by fun_prop
  exact hcd.contDiffOn.congr fun _ hx ↦ chiSquaredPDFReal_two_of_nonneg hx.1

/-- Section 4.2 (`df = 2`, line 898): explicit Remark 3 $O(N^{-2})$ convergence bound for the
altered trapezoidal scheme on $\chi^2(2)$ variables ($f_2(0) = 1/2 \neq 0$). -/
theorem chiSquaredPDFReal_two_errorEstimate_trapezoidal {γ : ℝ} (hγ : 0 < γ)
    {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) :
    |approxFailureProbTrapezoidal (trapezoidWeight (meshStep γ N) N)
        (meshStep γ N) (sampleOnMesh (TauCeti.Probability.chiSquaredPDFReal 2) γ N) n N -
      failureProb (TauCeti.Probability.chiSquaredPDFReal 2) n γ| ≤
      γ * (γ ^ 3 / 12) *
        convErrorC2Bar (TauCeti.Probability.chiSquaredPDFReal 2) 1 γ N n * (N : ℝ) ^ (-2 : ℤ) +
      closedNewtonCotesErrorConst 1 γ *
        maxIteratedCausalConvDeriv (TauCeti.Probability.chiSquaredPDFReal 2) 2 n γ *
        (N : ℝ) ^ (-2 : ℤ) :=
  errorEstimate_trapezoidalDiscreteConv_explicit hγ (chiSquaredPDFReal_two_contDiffOn_two γ)
    (fun _ hx ↦ by rw [chiSquaredPDFReal_two_of_nonneg hx.1]; positivity) hn hN

/-- Section 4.2 (`df = 2`, line 898): Remark 3 Equation (9) $O(N^{-2})$ binary-doubling
trapezoidal convergence bound on $\chi^2(2)$ variables. -/
theorem chiSquaredPDFReal_two_binaryDoubling_err {γ : ℝ} (hγ : 0 < γ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N →
      |approxFailureProbBinaryDoublingTrapezoidal (trapezoidWeight (meshStep γ N) N)
          (meshStep γ N) (sampleOnMesh (TauCeti.Probability.chiSquaredPDFReal 2) γ N) ℓ N -
        failureProb (TauCeti.Probability.chiSquaredPDFReal 2) (2 ^ ℓ) γ| ≤
        C * (N : ℝ) ^ (-2 : ℤ) :=
  approxFailureProbBinaryDoublingTrapezoidal_err hγ (chiSquaredPDFReal_two_contDiffOn_two γ) hℓ

/-- Section 4.4 (`m = 1`, line 979): explicit Remark 3 $O(N^{-2})$ convergence bound for the
altered trapezoidal scheme on Nakagami-$m$ ($m = 1$) variables ($f'(0^+) = 2 / \Omega \neq 0$). -/
theorem nakagamiSmoothPDF_one_errorEstimate_trapezoidal {Ω γ : ℝ} (hΩ : 0 < Ω) (hγ : 0 < γ)
    {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) :
    |approxFailureProbTrapezoidal (trapezoidWeight (meshStep γ N) N)
        (meshStep γ N) (sampleOnMesh (nakagamiSmoothPDF 1 Ω) γ N) n N -
      failureProb (nakagamiSmoothPDF 1 Ω) n γ| ≤
      γ * (γ ^ 3 / 12) * convErrorC2Bar (nakagamiSmoothPDF 1 Ω) 1 γ N n * (N : ℝ) ^ (-2 : ℤ) +
      closedNewtonCotesErrorConst 1 γ *
        maxIteratedCausalConvDeriv (nakagamiSmoothPDF 1 Ω) 2 n γ * (N : ℝ) ^ (-2 : ℤ) :=
  errorEstimate_trapezoidalDiscreteConv_explicit hγ
    ((contDiff_nakagamiSmoothPDF 1 Ω).of_le le_top).contDiffOn
    (fun x hx ↦ by
      have hx0 : 0 ≤ x := hx.1
      rw [nakagamiSmoothPDF_def]
      positivity)
    hn hN

/-- Section 4.4 (`m = 1`, line 979): Remark 3 Equation (9) $O(N^{-2})$ binary-doubling
trapezoidal convergence bound on Nakagami-$m$ ($m = 1$) variables. -/
theorem nakagamiSmoothPDF_one_binaryDoubling_err {Ω γ : ℝ} (_hΩ : 0 < Ω) (hγ : 0 < γ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N →
      |approxFailureProbBinaryDoublingTrapezoidal (trapezoidWeight (meshStep γ N) N)
          (meshStep γ N) (sampleOnMesh (nakagamiSmoothPDF 1 Ω) γ N) ℓ N -
        failureProb (nakagamiSmoothPDF 1 Ω) (2 ^ ℓ) γ| ≤
        C * (N : ℝ) ^ (-2 : ℤ) :=
  approxFailureProbBinaryDoublingTrapezoidal_err hγ
    ((contDiff_nakagamiSmoothPDF 1 Ω).of_le le_top).contDiffOn hℓ

/-- Section 4.4 (line 980): for $K \ge 0$ and $\Omega > 0$, the Rice density `ricePDFReal K Ω`
belongs to $C^2([0, \gamma])$ for every $\gamma \in \mathbb{R}$. -/
theorem ricePDFReal_contDiffOn_two {K Ω : ℝ} (hK : 0 ≤ K) (hΩ : 0 < Ω) (γ : ℝ) :
    ContDiffOn ℝ 2 (ricePDFReal K Ω) (Set.Icc 0 γ) := by
  let c : ℝ := 2 * Real.sqrt (K * (K + 1) / Ω)
  have hI0 : ContDiff ℝ 2 (Real.besselI (0 : ℤ)) := (Real.contDiff_besselI_int 0).of_le (by decide)
  have hpref : ContDiff ℝ 2 (fun x : ℝ ↦ (2 * (K + 1) * x / Ω) *
      Real.exp (-K - (K + 1) / Ω * x ^ 2)) := by
    fun_prop
  have hcomp : ContDiff ℝ 2 (fun x : ℝ ↦ Real.besselI (0 : ℤ) (c * x)) :=
    hI0.comp (contDiff_const.mul contDiff_id)
  refine (hpref.mul hcomp).contDiffOn.congr fun x hx ↦ ?_
  rw [ricePDFReal_of_nonneg hK hΩ hx.1, Int.cast_zero]

/-- Section 4.4 (line 980): explicit Remark 3 $O(N^{-2})$ convergence bound for the altered
trapezoidal scheme on Rice fading variables ($f'(0^+) = \frac{2(K+1)}{\Omega} e^{-K} \neq 0$). -/
theorem ricePDFReal_errorEstimate_trapezoidal {K Ω γ : ℝ} (hK : 0 ≤ K) (hΩ : 0 < Ω)
    (hγ : 0 < γ) {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) :
    |approxFailureProbTrapezoidal (trapezoidWeight (meshStep γ N) N)
        (meshStep γ N) (sampleOnMesh (ricePDFReal K Ω) γ N) n N -
      failureProb (ricePDFReal K Ω) n γ| ≤
      γ * (γ ^ 3 / 12) * convErrorC2Bar (ricePDFReal K Ω) 1 γ N n * (N : ℝ) ^ (-2 : ℤ) +
      closedNewtonCotesErrorConst 1 γ *
        maxIteratedCausalConvDeriv (ricePDFReal K Ω) 2 n γ * (N : ℝ) ^ (-2 : ℤ) :=
  errorEstimate_trapezoidalDiscreteConv_explicit hγ (ricePDFReal_contDiffOn_two hK hΩ γ)
    (fun x _ ↦ ricePDFReal_nonneg K Ω x) hn hN

/-- Section 4.4 (line 980): Remark 3 Equation (9) $O(N^{-2})$ binary-doubling trapezoidal
convergence bound on Rice fading variables. -/
theorem ricePDFReal_binaryDoubling_err {K Ω γ : ℝ} (hK : 0 ≤ K) (hΩ : 0 < Ω)
    (hγ : 0 < γ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N →
      |approxFailureProbBinaryDoublingTrapezoidal (trapezoidWeight (meshStep γ N) N)
          (meshStep γ N) (sampleOnMesh (ricePDFReal K Ω) γ N) ℓ N -
        failureProb (ricePDFReal K Ω) (2 ^ ℓ) γ| ≤
        C * (N : ℝ) ^ (-2 : ℤ) :=
  approxFailureProbBinaryDoublingTrapezoidal_err hγ (ricePDFReal_contDiffOn_two hK hΩ γ) hℓ

end Papers.arxiv_2405_01465
