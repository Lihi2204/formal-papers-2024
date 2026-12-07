

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios G. Patsatzis, Mario di Bernardo,
   Lucia Russo, Constantinos Siettos, "GoRINNs: Godunov-Riemann Informed Neural Networks for
   Learning Hyperbolic Conservation Laws", arXiv:2410.22193v3, https://arxiv.org/abs/2410.22193v3,
   DOI: https://doi.org/10.1016/j.jcp.2025.114002. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# GoRINNs Logistic Sigmoid Shallow Neural Network and Discrete Error Metrics

Formalization of the single-hidden-layer feedforward neural network architecture, logistic sigmoid
activation calculus, parameter counting, output-bias invariance, and discrete convergence/error
metrics used in Patsatzis, di Bernardo, Russo, and Siettos, *GoRINNs: Godunov-Riemann Informed
Neural Networks for Learning Hyperbolic Conservation Laws* (`arXiv:2410.22193`).

1. **Logistic sigmoid activation**: `logisticSigmoid (x : ℝ) = (1 + Real.exp (-x))⁻¹`, its
   exact relation `(1 + Real.tanh (x / 2)) / 2` to the hyperbolic tangent, positivity and range
   bounds in `(0, 1)`, value `1 / 2` at `0`, symmetry `1 - σ(x) = σ(-x)`, strict monotonicity,
   closed-form derivative `σ(x) * (1 - σ(x))`, and `C^n` smoothness for arbitrary
   `n : WithTop ℕ∞`.
2. **GoRINNs single-layer feedforward neural network**: directly parameterizes the `D`-input,
   `L`-hidden-neuron network `gorinnNet P u` via `ShallowNetwork.Params D L` (`P.weights` for
   output weights `w^o ∈ ℝ^L`, `P.dirs` for input-to-hidden rows `W ∈ ℝ^{L × D}`, and `P.biases`
   for hidden biases `b ∈ ℝ^L`), proves the matrix-vector expansion (`eq:SFLNNsumf`), `C^n`
   smoothness, exact Fréchet derivative and coordinate partial derivatives, parameter count
   `L * (D + 2)` (with `5 * (D + 2)` at `L = 5`) via `ShallowNetwork.flattenEquiv D L`,
   output-bias invariance of both derivatives and pairwise output differences, and an explicit
   heterogeneous 5-neuron non-vacuity witness on `ℝ^2` with strictly positive gradient at `0`.
3. **Discrete convergence and error metrics**: `maxL1Error`, `meanL1Error`, and `mseError` over
   finite space-time sample indices `ι` and state dimension `D`, their nonnegativity, zero-error
   characterizations, comparison `meanL1Error ≤ maxL1Error`, exact quadratic bridge
   `mseError = overallRootMeanSquareError ^ 2`, and `Fin 2 → Fin 2 → ℝ` non-vacuity witnesses.

## Main declarations

- **Logistic sigmoid activation**: `Papers.«arxiv-2410.22193».logisticSigmoid`,
  `Papers.«arxiv-2410.22193».logisticSigmoid_def`,
  `Papers.«arxiv-2410.22193».logisticSigmoid_eq_sigmoid`,
  `Papers.«arxiv-2410.22193».logisticSigmoid_eq_tanh`,
  `Papers.«arxiv-2410.22193».logisticSigmoid_pos`,
  `Papers.«arxiv-2410.22193».logisticSigmoid_nonneg`,
  `Papers.«arxiv-2410.22193».logisticSigmoid_lt_one`,
  `Papers.«arxiv-2410.22193».logisticSigmoid_le_one`,
  `Papers.«arxiv-2410.22193».logisticSigmoid_zero`,
  `Papers.«arxiv-2410.22193».one_sub_logisticSigmoid`,
  `Papers.«arxiv-2410.22193».logisticSigmoid_strictMono`,
  `Papers.«arxiv-2410.22193».hasDerivAt_logisticSigmoid`,
  `Papers.«arxiv-2410.22193».deriv_logisticSigmoid`,
  `Papers.«arxiv-2410.22193».contDiff_logisticSigmoid`.
- **GoRINNs shallow network, calculus, and invariance**:
  `Papers.«arxiv-2410.22193».gorinnNet`, `Papers.«arxiv-2410.22193».gorinnNet_def`,
  `Papers.«arxiv-2410.22193».gorinnNet_eq_sum`,
  `Papers.«arxiv-2410.22193».contDiff_gorinnNet`,
  `Papers.«arxiv-2410.22193».differentiable_gorinnNet`,
  `Papers.«arxiv-2410.22193».continuous_gorinnNet`,
  `Papers.«arxiv-2410.22193».hasFDerivAt_gorinnNet`,
  `Papers.«arxiv-2410.22193».fderiv_gorinnNet_apply`,
  `Papers.«arxiv-2410.22193».partial_gorinnNet`,
  `Papers.«arxiv-2410.22193».fderiv_gorinnNet_single`,
  `Papers.«arxiv-2410.22193».gorinnParamCount`, `Papers.«arxiv-2410.22193».gorinnParamCount_def`,
  `Papers.«arxiv-2410.22193».gorinnParamCount_eq_card_flatten`,
  `Papers.«arxiv-2410.22193».gorinnFlattenEquiv`,
  `Papers.«arxiv-2410.22193».gorinnParamCount_five`,
  `Papers.«arxiv-2410.22193».gorinnNetWithBias`, `Papers.«arxiv-2410.22193».gorinnNetWithBias_def`,
  `Papers.«arxiv-2410.22193».fderiv_gorinnNetWithBias`,
  `Papers.«arxiv-2410.22193».gorinnNetWithBias_sub`,
  `Papers.«arxiv-2410.22193».output_bias_invariance`,
  `Papers.«arxiv-2410.22193».witnessParams`, `Papers.«arxiv-2410.22193».witnessParams_nonzero`,
  `Papers.«arxiv-2410.22193».witness_gorinnNet_nonzero_grad_at_zero`.
- **Discrete error metrics**:
  `Papers.«arxiv-2410.22193».maxL1Error`, `Papers.«arxiv-2410.22193».maxL1Error_def`,
  `Papers.«arxiv-2410.22193».meanL1Error`, `Papers.«arxiv-2410.22193».meanL1Error_def`,
  `Papers.«arxiv-2410.22193».mseError`, `Papers.«arxiv-2410.22193».mseError_def`,
  `Papers.«arxiv-2410.22193».maxL1Error_nonneg`, `Papers.«arxiv-2410.22193».meanL1Error_nonneg`,
  `Papers.«arxiv-2410.22193».mseError_nonneg`,
  `Papers.«arxiv-2410.22193».maxL1Error_eq_zero_iff`,
  `Papers.«arxiv-2410.22193».meanL1Error_eq_zero_iff`,
  `Papers.«arxiv-2410.22193».mseError_eq_zero_iff`,
  `Papers.«arxiv-2410.22193».meanL1Error_le_maxL1Error`,
  `Papers.«arxiv-2410.22193».mseError_eq_overallRootMeanSquareError_sq`,
  `Papers.«arxiv-2410.22193».meanL1Error_sq_le_dim_sq_mul_mseError`,
  `Papers.«arxiv-2410.22193».exists_strict_error_metrics_finTwo`.

## Source correspondence

`template2.tex`:
- Section 3.2 (`\label{sb:InvGNN}`), paragraph *GoRINNs implementation* (lines 326–333) &
  `\label{eq:SFLNNsumf}` (lines 327–331): `logisticSigmoid`, `gorinnNet`, `gorinnNet_eq_sum`,
  `contDiff_gorinnNet`, `hasFDerivAt_gorinnNet`, `fderiv_gorinnNet_apply`, `partial_gorinnNet`,
  `gorinnParamCount`, `gorinnFlattenEquiv`, `gorinnNetWithBias`, `output_bias_invariance`.
- Section 3.3 (`\label{sb:imp}`, lines 344, 346, 383) & Section 4 (`\label{sec:NR}`,
  `\label{tb:Errors}`, lines 413, 415–432, 457): `gorinnParamCount_five`, `witnessParams`,
  `maxL1Error`, `meanL1Error`, `mseError`, `meanL1Error_le_maxL1Error`,
  `mseError_eq_overallRootMeanSquareError_sq`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2410_22193

/-! ### 1. Logistic Sigmoid Activation -/

section LogisticSigmoid

/-- Logistic sigmoid activation function $\phi(x) = (1 + e^{-x})^{-1}$. -/
def logisticSigmoid (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹

/-- Definitional equation for `Papers.«arxiv-2410.22193».logisticSigmoid`. -/
theorem logisticSigmoid_def (x : ℝ) :
    logisticSigmoid x = (1 + Real.exp (-x))⁻¹ := rfl

/-- `logisticSigmoid` coincides pointwise with Mathlib's `Real.sigmoid`. -/
theorem logisticSigmoid_eq_sigmoid (x : ℝ) :
    logisticSigmoid x = Real.sigmoid x := rfl

/-- Hyperbolic-tangent representation of the logistic sigmoid:
`logisticSigmoid x = (1 + Real.tanh (x / 2)) / 2`. -/
theorem logisticSigmoid_eq_tanh (x : ℝ) :
    logisticSigmoid x = (1 + Real.tanh (x / 2)) / 2 := by
  have hexp_pos : 0 < Real.exp (x / 2) := Real.exp_pos (x / 2)
  have hexp_neg_pos : 0 < Real.exp (-(x / 2)) := Real.exp_pos (-(x / 2))
  have hden_pos : 0 < Real.exp (x / 2) + Real.exp (-(x / 2)) := add_pos hexp_pos hexp_neg_pos
  have hsum_pos : 0 < 1 + Real.exp (-x) := add_pos one_pos (Real.exp_pos (-x))
  have hprod : Real.exp (x / 2) * Real.exp (-x) = Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [logisticSigmoid_def, Real.tanh_eq (x / 2)]
  field_simp [hden_pos.ne', hsum_pos.ne']
  linear_combination -2 * hprod

/-- Positivity of the logistic sigmoid on `ℝ`. -/
theorem logisticSigmoid_pos (x : ℝ) : 0 < logisticSigmoid x :=
  Real.sigmoid_pos x

/-- Nonnegativity of the logistic sigmoid on `ℝ`. -/
theorem logisticSigmoid_nonneg (x : ℝ) : 0 ≤ logisticSigmoid x :=
  Real.sigmoid_nonneg x

/-- Strict upper bound `logisticSigmoid x < 1` on `ℝ`. -/
theorem logisticSigmoid_lt_one (x : ℝ) : logisticSigmoid x < 1 :=
  Real.sigmoid_lt_one x

/-- Upper bound `logisticSigmoid x ≤ 1` on `ℝ`. -/
theorem logisticSigmoid_le_one (x : ℝ) : logisticSigmoid x ≤ 1 :=
  Real.sigmoid_le_one x

/-- Value of the logistic sigmoid at the origin. -/
@[simp, grind =]
theorem logisticSigmoid_zero : logisticSigmoid 0 = 1 / 2 := by
  rw [logisticSigmoid_eq_sigmoid, Real.sigmoid_zero, one_div]

/-- Reflection identity `1 - logisticSigmoid x = logisticSigmoid (-x)`. -/
theorem one_sub_logisticSigmoid (x : ℝ) :
    1 - logisticSigmoid x = logisticSigmoid (-x) :=
  (Real.sigmoid_neg x).symm

/-- The logistic sigmoid is strictly increasing on `ℝ`. -/
theorem logisticSigmoid_strictMono : StrictMono logisticSigmoid :=
  Real.sigmoid_strictMono

@[simp, grind =]
theorem logisticSigmoid_lt_iff {a b : ℝ} :
    logisticSigmoid a < logisticSigmoid b ↔ a < b :=
  logisticSigmoid_strictMono.lt_iff_lt

@[simp, grind =]
theorem logisticSigmoid_le_iff {a b : ℝ} :
    logisticSigmoid a ≤ logisticSigmoid b ↔ a ≤ b :=
  logisticSigmoid_strictMono.le_iff_le

@[simp, grind =]
theorem logisticSigmoid_inj {a b : ℝ} :
    logisticSigmoid a = logisticSigmoid b ↔ a = b :=
  logisticSigmoid_strictMono.injective.eq_iff

/-- Exact derivative of the logistic sigmoid: `σ'(x) = σ(x) * (1 - σ(x))`. -/
theorem hasDerivAt_logisticSigmoid (x : ℝ) :
    HasDerivAt logisticSigmoid (logisticSigmoid x * (1 - logisticSigmoid x)) x :=
  Real.hasDerivAt_sigmoid x

/-- Closed-form derivative: `deriv logisticSigmoid x = logisticSigmoid x * (1 - logisticSigmoid x)`.
-/
@[simp, grind =]
theorem deriv_logisticSigmoid (x : ℝ) :
    deriv logisticSigmoid x = logisticSigmoid x * (1 - logisticSigmoid x) :=
  (hasDerivAt_logisticSigmoid x).deriv

/-- `logisticSigmoid` is `C^n` for every regularity order `n : WithTop ℕ∞`. -/
theorem contDiff_logisticSigmoid {n : WithTop ℕ∞} : ContDiff ℝ n logisticSigmoid :=
  contDiff_sigmoid.of_le le_top

end LogisticSigmoid

/-! ### 2. GoRINNs Single-Layer Feedforward Neural Network -/

section Network

variable {D L : ℕ}

/-- GoRINNs single-hidden-layer feedforward neural network with `D`-dimensional input, `L` hidden
neurons, logistic sigmoid activation, and omitted output bias, parameterized by
`ShallowNetwork.Params D L`. -/
def gorinnNet (P : ShallowNetwork.Params D L) (u : Fin D → ℝ) : ℝ :=
  ShallowNetwork.eval logisticSigmoid P (WithLp.toLp 2 u)

/-- Definitional equation for `Papers.«arxiv-2410.22193».gorinnNet`. -/
theorem gorinnNet_def (P : ShallowNetwork.Params D L) (u : Fin D → ℝ) :
    gorinnNet P u = ShallowNetwork.eval logisticSigmoid P (WithLp.toLp 2 u) := rfl

@[simp, grind =]
theorem gorinnNet_zero_width (P : ShallowNetwork.Params D 0) (u : Fin D → ℝ) :
    gorinnNet P u = 0 := by
  simp [gorinnNet_def]

@[simp, grind =]
theorem gorinnNet_zero (u : Fin D → ℝ) :
    gorinnNet (ShallowNetwork.Params.zero D L) u = 0 := by
  simp [gorinnNet_def]

@[simp, grind =]
theorem gorinnNet_withWeights_zero (P : ShallowNetwork.Params D L) (u : Fin D → ℝ) :
    gorinnNet (P.withWeights 0) u = 0 := by
  simp [gorinnNet_def]

@[simp, grind =]
theorem gorinnNet_withWeights_smul (P : ShallowNetwork.Params D L) (c : ℝ)
    (w : Fin L → ℝ) (u : Fin D → ℝ) :
    gorinnNet (P.withWeights (c • w)) u = c * gorinnNet (P.withWeights w) u := by
  simp [gorinnNet_def]

@[simp, grind =]
theorem gorinnNet_withWeights_add (P : ShallowNetwork.Params D L) (w₁ w₂ : Fin L → ℝ)
    (u : Fin D → ℝ) :
    gorinnNet (P.withWeights (w₁ + w₂)) u =
      gorinnNet (P.withWeights w₁) u + gorinnNet (P.withWeights w₂) u := by
  simp [gorinnNet_def]

@[simp, grind =]
theorem gorinnNet_single (c : ℝ) (w : EuclideanSpace ℝ (Fin D)) (b : ℝ) (u : Fin D → ℝ) :
    gorinnNet (ShallowNetwork.Params.single c w b) u =
      c * logisticSigmoid ((∑ d : Fin D, w.ofLp d * u d) + b) := by
  rw [gorinnNet_def, ShallowNetwork.eval_single, ShallowNetwork.ridgeAtom_def]
  congr 2
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

@[simp, grind =]
theorem gorinnNet_append {M : ℕ} (P : ShallowNetwork.Params D L)
    (Q : ShallowNetwork.Params D M) (u : Fin D → ℝ) :
    gorinnNet (P.append Q) u = gorinnNet P u + gorinnNet Q u := by
  simp [gorinnNet_def]

/-- Componentwise sum expansion of the GoRINNs shallow network (`w^{o\top} \phi(W u + b)`):
`gorinnNet P u = ∑ l, P.weights l * logisticSigmoid ((∑ d, (P.dirs l).ofLp d * u d) + P.biases l)`.
-/
theorem gorinnNet_eq_sum (P : ShallowNetwork.Params D L) (u : Fin D → ℝ) :
    gorinnNet P u =
      ∑ l : Fin L,
        P.weights l * logisticSigmoid ((∑ d : Fin D, (P.dirs l).ofLp d * u d) + P.biases l) := by
  rw [gorinnNet_def, ShallowNetwork.eval_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ShallowNetwork.ridgeAtom_def]
  congr 2
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Smoothness (`C^n` for arbitrary `n : WithTop ℕ∞`) of the GoRINNs shallow network on
`Fin D → ℝ`. -/
theorem contDiff_gorinnNet {n : WithTop ℕ∞} (P : ShallowNetwork.Params D L) :
    ContDiff ℝ n (gorinnNet P) := by
  have heq : gorinnNet P =
      (ShallowNetwork.eval logisticSigmoid P) ∘
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D ↦ ℝ)).symm :=
    funext fun u ↦ gorinnNet_def P u
  rw [heq]
  exact (ShallowNetwork.contDiff_eval contDiff_logisticSigmoid P).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D ↦ ℝ)).symm.contDiff

/-- Global differentiability of `gorinnNet P` on `Fin D → ℝ`. -/
theorem differentiable_gorinnNet (P : ShallowNetwork.Params D L) :
    Differentiable ℝ (gorinnNet P) :=
  (contDiff_gorinnNet (n := 1) P).differentiable one_ne_zero

/-- Continuity of `gorinnNet P` on `Fin D → ℝ`. -/
theorem continuous_gorinnNet (P : ShallowNetwork.Params D L) :
    Continuous (gorinnNet P) :=
  (contDiff_gorinnNet (n := 0) P).continuous

/-- Exact Fréchet derivative of `gorinnNet P` at `u : Fin D → ℝ`. -/
theorem hasFDerivAt_gorinnNet (P : ShallowNetwork.Params D L) (u : Fin D → ℝ) :
    HasFDerivAt (gorinnNet P)
      (∑ l : Fin L,
        (P.weights l *
          (logisticSigmoid ((∑ d : Fin D, (P.dirs l).ofLp d * u d) + P.biases l) *
            (1 - logisticSigmoid ((∑ d : Fin D, (P.dirs l).ofLp d * u d) + P.biases l)))) •
          ∑ d : Fin D, (P.dirs l).ofLp d •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) d)
      u := by
  have heq : gorinnNet P = fun x ↦ ∑ l : Fin L, P.weights l *
      logisticSigmoid ((∑ d : Fin D, (P.dirs l).ofLp d * x d) + P.biases l) :=
    funext (gorinnNet_eq_sum P)
  rw [heq]
  refine HasFDerivAt.fun_sum fun l _ ↦ ?_
  have hlin : HasFDerivAt (fun x : Fin D → ℝ ↦ (∑ d : Fin D, (P.dirs l).ofLp d * x d) + P.biases l)
      (∑ d : Fin D, (P.dirs l).ofLp d •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) d) u :=
    (HasFDerivAt.fun_sum fun d _ ↦
      (hasFDerivAt_apply d u).const_mul ((P.dirs l).ofLp d)).add_const (P.biases l)
  have hcomp := ((hasDerivAt_logisticSigmoid _).comp_hasFDerivAt u hlin).const_mul (P.weights l)
  rw [smul_smul] at hcomp
  exact hcomp

/-- Explicit evaluation of the Fréchet derivative `fderiv ℝ (gorinnNet P) u v` on a tangent vector
`v : Fin D → ℝ`. -/
theorem fderiv_gorinnNet_apply (P : ShallowNetwork.Params D L) (u v : Fin D → ℝ) :
    fderiv ℝ (gorinnNet P) u v =
      ∑ l : Fin L,
        P.weights l *
          (logisticSigmoid ((∑ d : Fin D, (P.dirs l).ofLp d * u d) + P.biases l) *
            (1 - logisticSigmoid ((∑ d : Fin D, (P.dirs l).ofLp d * u d) + P.biases l))) *
          (∑ d : Fin D, (P.dirs l).ofLp d * v d) := by
  rw [(hasFDerivAt_gorinnNet P u).fderiv]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]

private lemma hasDerivAt_update (u : Fin D → ℝ) (d : Fin D) :
    HasDerivAt (fun t : ℝ ↦ Function.update u d t) (Pi.single d (1 : ℝ)) (u d) := by
  have heq : (fun t : ℝ ↦ Function.update u d t) =
      fun t ↦ u + (t - u d) • Pi.single d (1 : ℝ) := by
    ext t k
    by_cases hk : k = d
    · subst hk; simp
    · simp [hk]
  rw [heq]
  simpa using (((hasDerivAt_id (u d)).sub_const (u d)).smul_const
    (Pi.single d (1 : ℝ))).const_add u

/-- Relation between the coordinate partial derivative of `gorinnNet P` along coordinate `d` and
evaluating `fderiv ℝ (gorinnNet P) u` on the standard basis vector `Pi.single d 1`. -/
theorem fderiv_gorinnNet_single (P : ShallowNetwork.Params D L) (d : Fin D) (u : Fin D → ℝ) :
    fderiv ℝ (gorinnNet P) u (Pi.single d 1) =
      deriv (fun t : ℝ ↦ gorinnNet P (Function.update u d t)) (u d) := by
  have hfd : HasFDerivAt (gorinnNet P) (fderiv ℝ (gorinnNet P) u)
      (Function.update u d (u d)) := by
    rw [Function.update_eq_self]
    exact (differentiable_gorinnNet P u).hasFDerivAt
  exact (hfd.comp_hasDerivAt (u d) (hasDerivAt_update u d)).deriv.symm

/-- Closed-form coordinate partial derivative of `gorinnNet P` in input coordinate `d`. -/
theorem partial_gorinnNet (P : ShallowNetwork.Params D L) (d : Fin D) (u : Fin D → ℝ) :
    deriv (fun t : ℝ ↦ gorinnNet P (Function.update u d t)) (u d) =
      ∑ l : Fin L,
        P.weights l *
          (logisticSigmoid ((∑ k : Fin D, (P.dirs l).ofLp k * u k) + P.biases l) *
            (1 - logisticSigmoid ((∑ k : Fin D, (P.dirs l).ofLp k * u k) + P.biases l))) *
          (P.dirs l).ofLp d := by
  rw [← fderiv_gorinnNet_single P d u, fderiv_gorinnNet_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single d]
  · simp [Pi.single_eq_same]
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · intro hd
    exact absurd (Finset.mem_univ d) hd

/-! #### Parameter Count and Flattening Equivalence -/

/-- Trainable scalar parameter count `L * (D + 2)` of a `D`-input, `L`-hidden-neuron GoRINNs
shallow network (`w^o ∈ ℝ^L`, `W ∈ ℝ^{L × D}`, `b ∈ ℝ^L`, with output bias omitted). -/
def gorinnParamCount (D L : ℕ) : ℕ := L * (D + 2)

/-- Definitional equation for `Papers.«arxiv-2410.22193».gorinnParamCount`. -/
theorem gorinnParamCount_def (D L : ℕ) :
    gorinnParamCount D L = L * (D + 2) := rfl

@[simp, grind =]
theorem gorinnParamCount_zero_width (D : ℕ) : gorinnParamCount D 0 = 0 := by
  simp [gorinnParamCount_def]

/-- Exact arithmetic identification between `gorinnParamCount D L = L * (D + 2)` and the flattened
dimension `L * D + (L + L)` of `ShallowNetwork.Params D L`. -/
theorem gorinnParamCount_eq_flatten_dim (D L : ℕ) :
    gorinnParamCount D L = L * D + (L + L) := by
  rw [gorinnParamCount_def]
  ring

/-- Cardinality matching between `Fin (L * D + (L + L))` and `gorinnParamCount D L`. -/
theorem gorinnParamCount_eq_card_flatten (D L : ℕ) :
    Fintype.card (Fin (L * D + (L + L))) = gorinnParamCount D L := by
  rw [Fintype.card_fin, gorinnParamCount_eq_flatten_dim]

/-- Parameter count specialization to `L = 5` hidden neurons: `5 * (D + 2)`. -/
theorem gorinnParamCount_five (D : ℕ) :
    gorinnParamCount D 5 = 5 * (D + 2) := rfl

/-- Explicit flattening equivalence `ShallowNetwork.Params D L ≃ (Fin (gorinnParamCount D L) → ℝ)`
obtained by transporting `ShallowNetwork.flattenEquiv D L` along `L * D + (L + L) = L * (D + 2)`. -/
def gorinnFlattenEquiv (D L : ℕ) :
    ShallowNetwork.Params D L ≃ (Fin (gorinnParamCount D L) → ℝ) :=
  (ShallowNetwork.flattenEquiv D L).trans
    { toFun := fun θ k ↦ θ (k.cast (gorinnParamCount_eq_flatten_dim D L))
      invFun := fun θ k ↦ θ (k.cast (gorinnParamCount_eq_flatten_dim D L).symm)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Definitional equation for `Papers.«arxiv-2410.22193».gorinnFlattenEquiv`. -/
theorem gorinnFlattenEquiv_def (D L : ℕ) :
    gorinnFlattenEquiv D L =
      (ShallowNetwork.flattenEquiv D L).trans
        { toFun := fun θ k ↦ θ (k.cast (gorinnParamCount_eq_flatten_dim D L))
          invFun := fun θ k ↦ θ (k.cast (gorinnParamCount_eq_flatten_dim D L).symm)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } := rfl

@[simp, grind =]
theorem gorinnFlattenEquiv_apply (P : ShallowNetwork.Params D L) (k : Fin (gorinnParamCount D L)) :
    gorinnFlattenEquiv D L P k =
      ShallowNetwork.flatten P (k.cast (gorinnParamCount_eq_flatten_dim D L)) := by
  simp [gorinnFlattenEquiv_def]

@[simp, grind =]
theorem gorinnFlattenEquiv_symm_apply (θ : Fin (gorinnParamCount D L) → ℝ) :
    (gorinnFlattenEquiv D L).symm θ =
      ShallowNetwork.unflatten (fun k ↦ θ (k.cast (gorinnParamCount_eq_flatten_dim D L).symm)) := by
  simp [gorinnFlattenEquiv_def]

/-! #### Output-Bias Invariance -/

/-- Shallow network augmented by a constant output bias `bOut : ℝ`. -/
def gorinnNetWithBias (P : ShallowNetwork.Params D L) (bOut : ℝ) (u : Fin D → ℝ) : ℝ :=
  gorinnNet P u + bOut

/-- Definitional equation for `Papers.«arxiv-2410.22193».gorinnNetWithBias`. -/
theorem gorinnNetWithBias_def (P : ShallowNetwork.Params D L) (bOut : ℝ) (u : Fin D → ℝ) :
    gorinnNetWithBias P bOut u = gorinnNet P u + bOut := rfl

@[simp, grind =]
theorem gorinnNetWithBias_zero_bias (P : ShallowNetwork.Params D L) (u : Fin D → ℝ) :
    gorinnNetWithBias P 0 u = gorinnNet P u := by
  simp [gorinnNetWithBias_def]

/-- Adding an arbitrary constant output bias `bOut` leaves the Fréchet derivative of the GoRINNs
network unchanged everywhere. -/
theorem fderiv_gorinnNetWithBias (P : ShallowNetwork.Params D L) (bOut : ℝ) (u : Fin D → ℝ) :
    fderiv ℝ (gorinnNetWithBias P bOut) u = fderiv ℝ (gorinnNet P) u := by
  have heq : gorinnNetWithBias P bOut = fun x ↦ gorinnNet P x + bOut :=
    funext (gorinnNetWithBias_def P bOut)
  rw [heq]
  exact (((differentiable_gorinnNet P u).hasFDerivAt.add_const bOut).fderiv).trans
    (differentiable_gorinnNet P u).hasFDerivAt.fderiv.symm

/-- Adding an arbitrary constant output bias `bOut` cancels identically in pairwise differences
between two network evaluations. -/
theorem gorinnNetWithBias_sub (P : ShallowNetwork.Params D L) (bOut : ℝ) (qr ql : Fin D → ℝ) :
    gorinnNetWithBias P bOut qr - gorinnNetWithBias P bOut ql =
      gorinnNet P qr - gorinnNet P ql := by
  simp only [gorinnNetWithBias_def]
  ring

/-- Combined output-bias invariance theorem: for any `bOut : ℝ`, augmenting `gorinnNet P` with
output bias `bOut` preserves both the Fréchet derivative at every state `u` and all pairwise
output differences `netWithBias qr - netWithBias ql`. -/
theorem output_bias_invariance (P : ShallowNetwork.Params D L) (bOut : ℝ) :
    let netWithBias : (Fin D → ℝ) → ℝ := fun u ↦ gorinnNet P u + bOut
    (∀ u : Fin D → ℝ, fderiv ℝ netWithBias u = fderiv ℝ (gorinnNet P) u) ∧
      (∀ qr ql : Fin D → ℝ, netWithBias qr - netWithBias ql = gorinnNet P qr - gorinnNet P ql) :=
  ⟨fun u ↦ fderiv_gorinnNetWithBias P bOut u, fun qr ql ↦ gorinnNetWithBias_sub P bOut qr ql⟩

/-! #### Non-Vacuity Witness (`D = 2`, `L = 5`) -/

/-- Explicit heterogeneous 5-neuron GoRINNs parameter tuple on `ℝ^2` (`D = 2`, `L = 5`) with
strictly positive output weights, input directions, and hidden biases. -/
def witnessParams : ShallowNetwork.Params 2 5 where
  weights l := (l : ℝ) + 1
  dirs l := WithLp.toLp 2 fun d : Fin 2 ↦ if d = 0 then (1 : ℝ) else (l : ℝ) + 1
  biases l := (l : ℝ) + 1

@[simp, grind =]
theorem witnessParams_weights (l : Fin 5) :
    witnessParams.weights l = (l : ℝ) + 1 := rfl

@[simp, grind =]
theorem witnessParams_dirs (l : Fin 5) (d : Fin 2) :
    (witnessParams.dirs l).ofLp d = if d = 0 then (1 : ℝ) else (l : ℝ) + 1 := rfl

@[simp, grind =]
theorem witnessParams_biases (l : Fin 5) :
    witnessParams.biases l = (l : ℝ) + 1 := rfl

/-- Every output weight, hidden direction vector, and hidden bias in `witnessParams` is nonzero. -/
theorem witnessParams_nonzero :
    (∀ l : Fin 5, witnessParams.weights l ≠ 0) ∧
      (∀ l : Fin 5, witnessParams.dirs l ≠ 0) ∧
      (∀ l : Fin 5, witnessParams.biases l ≠ 0) := by
  refine ⟨fun l ↦ by rw [witnessParams_weights]; positivity, fun l h ↦ ?_,
    fun l ↦ by rw [witnessParams_biases]; positivity⟩
  have h0 : (witnessParams.dirs l).ofLp 0 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 := by
    rw [h]
  norm_num [witnessParams_dirs] at h0

/-- Non-vacuity witness for `gorinnNet`: on `D = 2`, `L = 5`, `gorinnNet witnessParams` has
strictly positive directional derivative in each coordinate at `0`, hence `fderiv ≠ 0`. -/
theorem witness_gorinnNet_nonzero_grad_at_zero :
    (∀ d : Fin 2, 0 < fderiv ℝ (gorinnNet witnessParams) 0 (Pi.single d 1)) ∧
      fderiv ℝ (gorinnNet witnessParams) 0 ≠ 0 := by
  have hpos : ∀ d : Fin 2, 0 < fderiv ℝ (gorinnNet witnessParams) 0 (Pi.single d 1) := by
    intro d
    rw [fderiv_gorinnNet_single, partial_gorinnNet]
    refine Finset.sum_pos (fun l _ ↦ ?_) Finset.univ_nonempty
    have hz : 0 < logisticSigmoid ((∑ k : Fin 2, (witnessParams.dirs l).ofLp k * 0) +
        witnessParams.biases l) := logisticSigmoid_pos _
    have hz1 : logisticSigmoid ((∑ k : Fin 2, (witnessParams.dirs l).ofLp k * 0) +
        witnessParams.biases l) < 1 := logisticSigmoid_lt_one _
    have hw : 0 < witnessParams.weights l := by
      rw [witnessParams_weights]
      positivity
    have hd : 0 < (witnessParams.dirs l).ofLp d := by
      rw [witnessParams_dirs]
      split_ifs <;> positivity
    exact mul_pos (mul_pos hw (mul_pos hz (sub_pos.mpr hz1))) hd
  refine ⟨hpos, fun hzero ↦ ?_⟩
  have h0 := hpos 0
  rw [hzero] at h0
  simp at h0

end Network

/-! ### 3. Convergence & Discrete Error Metrics -/

section ErrorMetrics

section MaxL1Error

variable {ι : Type*} [Fintype ι] [Nonempty ι] {D : ℕ}

/-- Maximum `l^1` vector error `max_{idx ∈ ι} ∑ d, |qHat idx d - q idx d|` across a nonempty
finite space-time grid `ι` and state dimension `D`. -/
def maxL1Error (qHat q : ι → Fin D → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun idx ↦ ∑ d : Fin D, |qHat idx d - q idx d|

/-- Definitional equation for `NumericalAnalysis.GoRINNs.maxL1Error`. -/
theorem maxL1Error_def (qHat q : ι → Fin D → ℝ) :
    maxL1Error qHat q =
      Finset.univ.sup' Finset.univ_nonempty fun idx ↦ ∑ d : Fin D, |qHat idx d - q idx d| := rfl

private lemma l1Vec_le_maxL1Error (qHat q : ι → Fin D → ℝ) (idx : ι) :
    ∑ d : Fin D, |qHat idx d - q idx d| ≤ maxL1Error qHat q :=
  Finset.le_sup' (fun j ↦ ∑ d : Fin D, |qHat j d - q j d|) (Finset.mem_univ idx)

/-- `maxL1Error` is always nonnegative. -/
theorem maxL1Error_nonneg (qHat q : ι → Fin D → ℝ) : 0 ≤ maxL1Error qHat q := by
  obtain ⟨idx₀⟩ := ‹Nonempty ι›
  exact (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (l1Vec_le_maxL1Error qHat q idx₀)

@[simp, grind =]
theorem maxL1Error_self (q : ι → Fin D → ℝ) : maxL1Error q q = 0 := by
  simp [maxL1Error_def]

/-- Symmetry of `maxL1Error`. -/
theorem maxL1Error_comm (qHat q : ι → Fin D → ℝ) : maxL1Error qHat q = maxL1Error q qHat := by
  rw [maxL1Error_def, maxL1Error_def]
  congr 1
  ext idx
  exact Finset.sum_congr rfl fun d _ ↦ abs_sub_comm (qHat idx d) (q idx d)

/-- Upper-bound characterization of `maxL1Error`. -/
theorem maxL1Error_le_iff (qHat q : ι → Fin D → ℝ) {c : ℝ} :
    maxL1Error qHat q ≤ c ↔ ∀ idx : ι, ∑ d : Fin D, |qHat idx d - q idx d| ≤ c := by
  rw [maxL1Error_def, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_const]

/-- Triangle inequality for `maxL1Error`. -/
theorem maxL1Error_triangle (q₁ q₂ q₃ : ι → Fin D → ℝ) :
    maxL1Error q₁ q₃ ≤ maxL1Error q₁ q₂ + maxL1Error q₂ q₃ :=
  (maxL1Error_le_iff q₁ q₃).mpr fun idx ↦ by
    calc ∑ d : Fin D, |q₁ idx d - q₃ idx d|
        ≤ ∑ d : Fin D, (|q₁ idx d - q₂ idx d| + |q₂ idx d - q₃ idx d|) :=
          Finset.sum_le_sum fun d _ ↦ abs_sub_le _ _ _
      _ = (∑ d : Fin D, |q₁ idx d - q₂ idx d|) + ∑ d : Fin D, |q₂ idx d - q₃ idx d| :=
          Finset.sum_add_distrib
      _ ≤ maxL1Error q₁ q₂ + maxL1Error q₂ q₃ :=
          add_le_add (l1Vec_le_maxL1Error q₁ q₂ idx) (l1Vec_le_maxL1Error q₂ q₃ idx)

/-- Definiteness of `maxL1Error`: it vanishes if and only if `qHat = q`. -/
theorem maxL1Error_eq_zero_iff (qHat q : ι → Fin D → ℝ) :
    maxL1Error qHat q = 0 ↔ qHat = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, maxL1Error_self]⟩
  ext idx d
  have hsum : ∑ k : Fin D, |qHat idx k - q idx k| = 0 :=
    le_antisymm (h ▸ l1Vec_le_maxL1Error qHat q idx) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hd : |qHat idx d - q idx d| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum d (Finset.mem_univ d)
  exact sub_eq_zero.mp (abs_eq_zero.mp hd)

/-- Scalar (`D = 1`) specialization: `maxL1Error` coincides with `NeuralNetwork.maxAbsError`. -/
theorem maxL1Error_finOne (qHat q : ι → Fin 1 → ℝ) :
    maxL1Error qHat q = NeuralNetwork.maxAbsError (fun idx ↦ qHat idx 0) (fun idx ↦ q idx 0) := by
  rw [maxL1Error_def, NeuralNetwork.maxAbsError_def]
  simp only [Fin.sum_univ_one]

end MaxL1Error

section MeanL1AndMseError

variable {ι : Type*} [Fintype ι] {D : ℕ}

/-- Mean `l^1` vector error `(∑ idx, ∑ d, |qHat idx d - q idx d|) / |ι|` across a finite
space-time grid `ι` and state dimension `D`. On an empty grid (`IsEmpty ι`), real division
totalizes to `0`. -/
def meanL1Error (qHat q : ι → Fin D → ℝ) : ℝ :=
  (∑ idx : ι, ∑ d : Fin D, |qHat idx d - q idx d|) / (Fintype.card ι : ℝ)

/-- Definitional equation for `NumericalAnalysis.GoRINNs.meanL1Error`. -/
theorem meanL1Error_def (qHat q : ι → Fin D → ℝ) :
    meanL1Error qHat q =
      (∑ idx : ι, ∑ d : Fin D, |qHat idx d - q idx d|) / (Fintype.card ι : ℝ) := rfl

/-- `meanL1Error` is always nonnegative. -/
theorem meanL1Error_nonneg (qHat q : ι → Fin D → ℝ) : 0 ≤ meanL1Error qHat q :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Nat.cast_nonneg _)

@[simp, grind =]
theorem meanL1Error_self (q : ι → Fin D → ℝ) : meanL1Error q q = 0 := by
  simp [meanL1Error_def]

/-- Symmetry of `meanL1Error`. -/
theorem meanL1Error_comm (qHat q : ι → Fin D → ℝ) : meanL1Error qHat q = meanL1Error q qHat := by
  rw [meanL1Error_def, meanL1Error_def]
  congr 1
  exact Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun d _ ↦
    abs_sub_comm (qHat idx d) (q idx d)

/-- Triangle inequality for `meanL1Error`. -/
theorem meanL1Error_triangle (q₁ q₂ q₃ : ι → Fin D → ℝ) :
    meanL1Error q₁ q₃ ≤ meanL1Error q₁ q₂ + meanL1Error q₂ q₃ := by
  rw [meanL1Error_def, meanL1Error_def, meanL1Error_def, ← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun idx _ ↦ ?_) (Nat.cast_nonneg _)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun d _ ↦ abs_sub_le _ _ _

/-- Totalized empty-grid behavior: on an empty index set (`IsEmpty ι`), `meanL1Error` is `0`. -/
theorem meanL1Error_eq_zero_of_isEmpty [IsEmpty ι] (qHat q : ι → Fin D → ℝ) :
    meanL1Error qHat q = 0 := by
  simp [meanL1Error_def]

/-- Definiteness of `meanL1Error`: it vanishes if and only if `qHat = q`. -/
theorem meanL1Error_eq_zero_iff (qHat q : ι → Fin D → ℝ) :
    meanL1Error qHat q = 0 ↔ qHat = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, meanL1Error_self]⟩
  ext idx d
  have : Nonempty ι := ⟨idx⟩
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [meanL1Error_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _] at h
  have hidx := h idx (Finset.mem_univ idx)
  have hd := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hidx d
    (Finset.mem_univ d)
  exact sub_eq_zero.mp (abs_eq_zero.mp hd)

/-- Scalar (`D = 1`) specialization: `meanL1Error` coincides with `NeuralNetwork.meanAbsError`. -/
theorem meanL1Error_finOne (qHat q : ι → Fin 1 → ℝ) :
    meanL1Error qHat q =
      NeuralNetwork.meanAbsError (fun idx ↦ qHat idx 0) (fun idx ↦ q idx 0) := by
  rw [meanL1Error_def, NeuralNetwork.meanAbsError_def]
  simp only [Fin.sum_univ_one]

/-- Comparison between mean and maximum `l^1` vector errors on any nonempty finite grid. -/
theorem meanL1Error_le_maxL1Error [Nonempty ι] (qHat q : ι → Fin D → ℝ) :
    meanL1Error qHat q ≤ maxL1Error qHat q := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [meanL1Error_def, div_le_iff₀ hcard]
  calc ∑ idx : ι, ∑ d : Fin D, |qHat idx d - q idx d|
      ≤ ∑ _idx : ι, maxL1Error qHat q :=
        Finset.sum_le_sum fun idx _ ↦ l1Vec_le_maxL1Error qHat q idx
    _ = maxL1Error qHat q * (Fintype.card ι : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Mean squared error `(∑ idx, ∑ d, (qHat idx d - q idx d) ^ 2) / (|ι| * D)` over all space-time
sample points `ι` and state-variable components `Fin D`. When `IsEmpty ι` or `D = 0`, real
division totalizes to `0`. -/
def mseError (qHat q : ι → Fin D → ℝ) : ℝ :=
  (∑ idx : ι, ∑ d : Fin D, (qHat idx d - q idx d) ^ 2) / ((Fintype.card ι : ℝ) * (D : ℝ))

/-- Definitional equation for `NumericalAnalysis.GoRINNs.mseError`. -/
theorem mseError_def (qHat q : ι → Fin D → ℝ) :
    mseError qHat q =
      (∑ idx : ι, ∑ d : Fin D, (qHat idx d - q idx d) ^ 2) /
        ((Fintype.card ι : ℝ) * (D : ℝ)) := rfl

/-- `mseError` is always nonnegative. -/
theorem mseError_nonneg (qHat q : ι → Fin D → ℝ) : 0 ≤ mseError qHat q :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

@[simp, grind =]
theorem mseError_self (q : ι → Fin D → ℝ) : mseError q q = 0 := by
  simp [mseError_def]

/-- Symmetry of `mseError`. -/
theorem mseError_comm (qHat q : ι → Fin D → ℝ) : mseError qHat q = mseError q qHat := by
  rw [mseError_def, mseError_def]
  congr 1
  exact Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring

/-- Totalized empty-grid behavior: on an empty index set (`IsEmpty ι`), `mseError` is `0`. -/
theorem mseError_eq_zero_of_isEmpty [IsEmpty ι] (qHat q : ι → Fin D → ℝ) :
    mseError qHat q = 0 := by
  simp [mseError_def]

/-- Totalized zero-dimension behavior: when `D = 0`, `mseError` is `0`. -/
theorem mseError_eq_zero_of_zero_dim (qHat q : ι → Fin 0 → ℝ) :
    mseError qHat q = 0 := by
  simp [mseError_def]

/-- Exact bridge between `mseError` and `NeuralNetwork.overallRootMeanSquareError`:
`mseError qHat q = (NeuralNetwork.overallRootMeanSquareError qHat q) ^ 2`. -/
theorem mseError_eq_overallRootMeanSquareError_sq (qHat q : ι → Fin D → ℝ) :
    mseError qHat q = (NeuralNetwork.overallRootMeanSquareError qHat q) ^ 2 := by
  rw [NeuralNetwork.overallRootMeanSquareError_eq_sqrt_double_sum, Real.sq_sqrt]
  · simp only [Fintype.card_fin, mseError_def]
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Definiteness of `mseError`: it vanishes if and only if `qHat = q`. -/
theorem mseError_eq_zero_iff (qHat q : ι → Fin D → ℝ) :
    mseError qHat q = 0 ↔ qHat = q := by
  rw [mseError_eq_overallRootMeanSquareError_sq, sq_eq_zero_iff,
    NeuralNetwork.overallRootMeanSquareError_eq_zero_iff]

/-- Cauchy–Schwarz bridge comparing `meanL1Error` and `mseError`:
`meanL1Error qHat q ^ 2 ≤ (D : ℝ) ^ 2 * mseError qHat q`. -/
theorem meanL1Error_sq_le_dim_sq_mul_mseError (qHat q : ι → Fin D → ℝ) :
    meanL1Error qHat q ^ 2 ≤ (D : ℝ) ^ 2 * mseError qHat q := by
  by_cases hne : Nonempty ι
  · rcases Nat.eq_zero_or_pos D with rfl | hD
    · simp [meanL1Error_def, mseError_def]
    · have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
      have hcs := NeuralNetwork.meanAbsError_le_rootMeanSquareError
        (Function.uncurry qHat) (Function.uncurry q)
      have hmae : NeuralNetwork.meanAbsError (Function.uncurry qHat) (Function.uncurry q) =
          meanL1Error qHat q / (D : ℝ) := by
        rw [NeuralNetwork.meanAbsError_def, meanL1Error_def, Fintype.card_prod, Nat.cast_mul,
          Fintype.card_fin, Fintype.sum_prod_type, div_div]
        rfl
      have hrmse : NeuralNetwork.overallRootMeanSquareError qHat q =
          NumericalAnalysis.rootMeanSquareError (Function.uncurry qHat) (Function.uncurry q) :=
        NeuralNetwork.overallRootMeanSquareError_def qHat q
      rw [hmae] at hcs
      have hsq : (meanL1Error qHat q / (D : ℝ)) ^ 2 ≤
          (NeuralNetwork.overallRootMeanSquareError qHat q) ^ 2 := by
        rw [hrmse]
        exact pow_le_pow_left₀ (div_nonneg (meanL1Error_nonneg qHat q) (Nat.cast_nonneg D)) hcs 2
      rw [div_pow, ← mseError_eq_overallRootMeanSquareError_sq] at hsq
      have hDpos : (0 : ℝ) < (D : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hD) 2
      exact (div_le_iff₀ hDpos).mp hsq |>.trans_eq (mul_comm _ _)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp [meanL1Error_eq_zero_of_isEmpty, mseError_eq_zero_of_isEmpty]

/-- Non-vacuity and strict separation witness for `maxL1Error`, `meanL1Error`, and `mseError` on
`ι = Fin 2` and `D = 2` (matching the 2-component Shallow Water / Payne–Whitham dimension): for a
non-uniform error profile with `(1, 1)` at sample `0` and `(0, 0)` at sample `1`,
`0 < meanL1Error = 1 < maxL1Error = 2` and `0 < mseError = 1 / 2`. -/
theorem exists_strict_error_metrics_finTwo :
    ∃ qHat q : Fin 2 → Fin 2 → ℝ,
      meanL1Error qHat q = 1 ∧
      maxL1Error qHat q = 2 ∧
      mseError qHat q = 1 / 2 ∧
      0 < meanL1Error qHat q ∧
      meanL1Error qHat q < maxL1Error qHat q ∧
      0 < mseError qHat q := by
  let qHat : Fin 2 → Fin 2 → ℝ := fun idx _ ↦ if idx = 0 then 1 else 0
  let q : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  have hmean : meanL1Error qHat q = 1 := by
    rw [meanL1Error_def, Fin.sum_univ_two]
    norm_num [qHat, q, Fin.sum_univ_two]
  have hmax : maxL1Error qHat q = 2 := by
    refine le_antisymm ((maxL1Error_le_iff qHat q).mpr fun idx ↦ ?_) ?_
    · fin_cases idx <;> norm_num [qHat, q, Fin.sum_univ_two]
    · calc (2 : ℝ) = ∑ d : Fin 2, |qHat 0 d - q 0 d| := by norm_num [qHat, q, Fin.sum_univ_two]
        _ ≤ maxL1Error qHat q := l1Vec_le_maxL1Error qHat q 0
  have hmse : mseError qHat q = 1 / 2 := by
    rw [mseError_def, Fin.sum_univ_two]
    norm_num [qHat, q, Fin.sum_univ_two]
  refine ⟨qHat, q, hmean, hmax, hmse, ?_, ?_, ?_⟩ <;> linarith

end MeanL1AndMseError

end ErrorMetrics

end Papers.arxiv_2410_22193
