/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Yi Meng, Antonio Orvieto, Daniel Yiming
   Cao, Christopher De Sa, "Gradient Descent on Logistic Regression with Non-Separable Data and
   Large Step Sizes", arXiv:2406.05033 (v3), https://arxiv.org/abs/2406.05033v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.Calculus.Gradient

/-!
# Technical Setup and General Loss Assumptions

Formalizes the linear classification objective, non-separability, gradient descent iteration,
cycle convergence predicate, largest Hessian eigenvalue, and the structural assumptions on
individual losses, together with basic analytic consequences and the ReLU rescaling limit.

## Main declarations

* `Papers.arxiv_2406_05033.IndividualLossAssumption`: regularity, strict convexity, boundary
  limits, unimodality, and rapid tail decay of `ℓ''` for an individual loss `ℓ : ℝ → ℝ`.
* `Papers.arxiv_2406_05033.classificationLoss`, `Papers.arxiv_2406_05033.classificationLoss1D`:
  empirical binary linear classification objectives in `ℝ^d` and `ℝ`.
* `Papers.arxiv_2406_05033.IsBinaryLabels`, `Papers.arxiv_2406_05033.IsNonSeparable`,
  `Papers.arxiv_2406_05033.IsNonSeparable1D`, `Papers.arxiv_2406_05033.IsFullRankFeatures`:
  dataset predicates.
* `Papers.arxiv_2406_05033.gdStep`, `Papers.arxiv_2406_05033.gdIterate`,
  `Papers.arxiv_2406_05033.gdStep1D`, `Papers.arxiv_2406_05033.gdIterate1D`,
  `Papers.arxiv_2406_05033.ConvergesToCycle`,
  `Papers.arxiv_2406_05033.convergesToCycle_of_contracting_iterate`: gradient descent maps and
  periodic-orbit asymptotic stability.
* `Papers.arxiv_2406_05033.symmHessianMatrix`, `Papers.arxiv_2406_05033.maxHessianEig`:
  symmetrized Hessian matrix and largest eigenvalue `λ_max(∇² f(w))`.
* `Papers.arxiv_2406_05033.IndividualLossAssumption.tendsto_relu_limit`: rescaled loss limit
  `lim_{ε → 0} ε² ℓ(z / ε²) = max z 0`.

## Source correspondence

Read against `sections/setup.tex` (`arXiv:2406.05033v3`):
* `\label{eq:classification-obj}` (lines 7–18): `classificationLoss`, `classificationLoss1D`,
  `IsBinaryLabels`, `IsNonSeparable`, `IsNonSeparable1D`, `maxHessianEig`.
* `\label{assmpt:individual-loss}` (lines 27–39): `IndividualLossAssumption`.
* `\label{cor:limit-is-relu}` (`setup.tex:55–59`, `app-misc.tex:52–65`):
  `IndividualLossAssumption.tendsto_relu_limit`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2406_05033

/-! ### 1. Loss Assumptions and Classification Problem Definitions -/

/-- Structural assumption on an individual binary classification loss `ℓ : ℝ → ℝ`:
nonnegative, `C^3`, strictly convex, `ℓ(z) → 0` and `ℓ'(z) → 0` as `z → -∞`,
`ℓ'(z) → 1` as `z → +∞`, `ℓ''` unimodal around `0`, and `ε⁻² ℓ''(ε⁻¹) → 0` as `ε → 0`. -/
structure IndividualLossAssumption (ℓ : ℝ → ℝ) : Prop where
  nonneg : ∀ z : ℝ, 0 ≤ ℓ z
  contDiff : ContDiff ℝ 3 ℓ
  strictConvex : StrictConvexOn ℝ Set.univ ℓ
  tendsto_atBot : Tendsto ℓ atBot (𝓝 0)
  tendsto_deriv_atBot : Tendsto (deriv ℓ) atBot (𝓝 0)
  tendsto_deriv_atTop : Tendsto (deriv ℓ) atTop (𝓝 1)
  deriv2_monoOn_Iic : MonotoneOn (deriv (deriv ℓ)) (Set.Iic 0)
  deriv2_antitoneOn_Ici : AntitoneOn (deriv (deriv ℓ)) (Set.Ici 0)
  tendsto_inv_sq_mul_deriv2 :
    Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹ * deriv (deriv ℓ) ε⁻¹) (𝓝[≠] 0) (𝓝 0)

/-- Labels `y : Fin n → ℝ` are binary in `{-1, 1}`. -/
def IsBinaryLabels {n : ℕ} (y : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, y i = 1 ∨ y i = -1

theorem isBinaryLabels_def {n : ℕ} (y : Fin n → ℝ) :
    IsBinaryLabels y = ∀ i : Fin n, y i = 1 ∨ y i = -1 := rfl

@[simp] theorem isBinaryLabels_iff {n : ℕ} (y : Fin n → ℝ) :
    IsBinaryLabels y ↔ ∀ i : Fin n, y i = 1 ∨ y i = -1 := Iff.rfl

/-- Non-separability of features `x : Fin n → EuclideanSpace ℝ (Fin d)` with labels `y`:
no hyperplane `w` achieves strictly positive margin `y_i ⟪w, x_i⟫_ℝ > 0` on all samples. -/
def IsNonSeparable {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) : Prop :=
  ∀ w : EuclideanSpace ℝ (Fin d), ∃ i : Fin n, y i * ⟪w, x i⟫_ℝ ≤ 0

theorem isNonSeparable_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    IsNonSeparable x y = ∀ w : EuclideanSpace ℝ (Fin d), ∃ i : Fin n, y i * ⟪w, x i⟫_ℝ ≤ 0 :=
  rfl

@[simp] theorem isNonSeparable_iff {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) :
    IsNonSeparable x y ↔ ∀ w : EuclideanSpace ℝ (Fin d), ∃ i : Fin n, y i * ⟪w, x i⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- One-dimensional non-separability for features `x : Fin n → ℝ` and labels `y : Fin n → ℝ`. -/
def IsNonSeparable1D {n : ℕ} (x : Fin n → ℝ) (y : Fin n → ℝ) : Prop :=
  ∀ w : ℝ, ∃ i : Fin n, y i * (w * x i) ≤ 0

theorem isNonSeparable1D_def {n : ℕ} (x : Fin n → ℝ) (y : Fin n → ℝ) :
    IsNonSeparable1D x y = ∀ w : ℝ, ∃ i : Fin n, y i * (w * x i) ≤ 0 := rfl

@[simp] theorem isNonSeparable1D_iff {n : ℕ} (x : Fin n → ℝ) (y : Fin n → ℝ) :
    IsNonSeparable1D x y ↔ ∀ w : ℝ, ∃ i : Fin n, y i * (w * x i) ≤ 0 := Iff.rfl

/-- Feature vectors `x : Fin n → EuclideanSpace ℝ (Fin d)` have full rank in `ℝ^d`. -/
def IsFullRankFeatures {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  Submodule.span ℝ (Set.range x) = ⊤

theorem isFullRankFeatures_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsFullRankFeatures x = (Submodule.span ℝ (Set.range x) = ⊤) := rfl

@[simp] theorem isFullRankFeatures_iff {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsFullRankFeatures x ↔ Submodule.span ℝ (Set.range x) = ⊤ := Iff.rfl

/-- Empirical binary linear classification objective
`L(w) = (1 / n) * ∑ i, ℓ (-y_i * ⟪w, x_i⟫_ℝ)`. -/
def classificationLoss (ℓ : ℝ → ℝ) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (-y i * ⟪w, x i⟫_ℝ)

theorem classificationLoss_def (ℓ : ℝ → ℝ) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    classificationLoss ℓ x y w = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (-y i * ⟪w, x i⟫_ℝ) := rfl

@[simp] theorem classificationLoss_apply (ℓ : ℝ → ℝ) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    classificationLoss ℓ x y w = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (-y i * ⟪w, x i⟫_ℝ) := rfl

/-- One-dimensional empirical binary linear classification objective
`L(w) = (1 / n) * ∑ i, ℓ (-y_i * w * x_i)`. -/
def classificationLoss1D (ℓ : ℝ → ℝ) {n : ℕ}
    (x : Fin n → ℝ) (y : Fin n → ℝ) (w : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (-y i * (w * x i))

theorem classificationLoss1D_def (ℓ : ℝ → ℝ) {n : ℕ}
    (x : Fin n → ℝ) (y : Fin n → ℝ) (w : ℝ) :
    classificationLoss1D ℓ x y w = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (-y i * (w * x i)) := rfl

@[simp] theorem classificationLoss1D_apply (ℓ : ℝ → ℝ) {n : ℕ}
    (x : Fin n → ℝ) (y : Fin n → ℝ) (w : ℝ) :
    classificationLoss1D ℓ x y w = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (-y i * (w * x i)) := rfl

/-! ### 2. Symmetrized Hessian, Largest Eigenvalue, and Gradient Descent Maps -/

/-- Symmetrized Euclidean Hessian matrix `(1 / 2) • (H + Hᵀ)` of `f` at `w`, which is always
real Hermitian and coincides with `Optimization.hessianMatrix f w` whenever `f` is `C^2` at `w`. -/
def symmHessianMatrix {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (Optimization.hessianMatrix f w + (Optimization.hessianMatrix f w)ᵀ)

theorem symmHessianMatrix_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    symmHessianMatrix f w =
      (1 / 2 : ℝ) • (Optimization.hessianMatrix f w + (Optimization.hessianMatrix f w)ᵀ) :=
  rfl

/-- `symmHessianMatrix f w` is always Hermitian (`IsSymm`). -/
theorem symmHessianMatrix_isHermitian {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : (symmHessianMatrix f w).IsHermitian := by
  rw [symmHessianMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_smul]
  congr 1
  ext i j
  simp [Matrix.conjTranspose_apply, add_comm]

/-- When `f` is `C^2` at `w`, `symmHessianMatrix f w` equals `Optimization.hessianMatrix f w`. -/
theorem symmHessianMatrix_eq_hessianMatrix {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f w) :
    symmHessianMatrix f w = Optimization.hessianMatrix f w := by
  have hsym : (Optimization.hessianMatrix f w)ᵀ = Optimization.hessianMatrix f w :=
    Optimization.hessianMatrix_isSymm hf
  rw [symmHessianMatrix_def, hsym, ← two_smul ℝ, smul_smul]
  norm_num

/-- Largest eigenvalue `λ_max(∇² f(w))` of the symmetrized Hessian matrix of `f` at `w`, for
dimension `0 < d`. -/
def maxHessianEig {d : ℕ} (hd : 0 < d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (symmHessianMatrix_isHermitian f w).eigenvalues₀ ⟨0, by simpa using hd⟩

theorem maxHessianEig_def {d : ℕ} (hd : 0 < d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    maxHessianEig hd f w =
      (symmHessianMatrix_isHermitian f w).eigenvalues₀ ⟨0, by simpa using hd⟩ := rfl

/-- Constant-step gradient descent update `w - η • ∇f(w)` in a real inner product space. -/
def gdStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (η : ℝ) (w : E) : E :=
  w - η • gradient f w

theorem gdStep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (η : ℝ) (w : E) : gdStep f η w = w - η • gradient f w := rfl

@[simp] theorem gdStep_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (η : ℝ) (w : E) : gdStep f η w = w - η • gradient f w := rfl

/-- `t`-th gradient descent iterate starting at `w₀`. -/
def gdIterate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (η : ℝ) (t : ℕ) (w₀ : E) : E :=
  (gdStep f η)^[t] w₀

theorem gdIterate_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (η : ℝ) (t : ℕ) (w₀ : E) :
    gdIterate f η t w₀ = (gdStep f η)^[t] w₀ := rfl

@[simp] theorem gdIterate_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (η : ℝ) (w₀ : E) : gdIterate f η 0 w₀ = w₀ := rfl

@[simp] theorem gdIterate_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (η : ℝ) (t : ℕ) (w₀ : E) :
    gdIterate f η (t + 1) w₀ = gdStep f η (gdIterate f η t w₀) := by
  rw [gdIterate_def, Function.iterate_succ_apply', ← gdIterate_def]

/-- One-dimensional gradient descent step `w - η * f'(w)`. -/
def gdStep1D (f : ℝ → ℝ) (η : ℝ) (w : ℝ) : ℝ :=
  w - η * deriv f w

theorem gdStep1D_def (f : ℝ → ℝ) (η : ℝ) (w : ℝ) : gdStep1D f η w = w - η * deriv f w := rfl

@[simp] theorem gdStep1D_apply (f : ℝ → ℝ) (η : ℝ) (w : ℝ) :
    gdStep1D f η w = w - η * deriv f w := rfl

theorem gdStep_real_eq_gdStep1D (f : ℝ → ℝ) (η w : ℝ) :
    gdStep f η w = gdStep1D f η w := by
  simp [gdStep_apply, gdStep1D_apply, gradient_eq_deriv', smul_eq_mul]

/-- One-dimensional `t`-th gradient descent iterate starting at `w₀`. -/
def gdIterate1D (f : ℝ → ℝ) (η : ℝ) (t : ℕ) (w₀ : ℝ) : ℝ :=
  (gdStep1D f η)^[t] w₀

theorem gdIterate1D_def (f : ℝ → ℝ) (η : ℝ) (t : ℕ) (w₀ : ℝ) :
    gdIterate1D f η t w₀ = (gdStep1D f η)^[t] w₀ := rfl

@[simp] theorem gdIterate1D_zero (f : ℝ → ℝ) (η w₀ : ℝ) : gdIterate1D f η 0 w₀ = w₀ := rfl

@[simp] theorem gdIterate1D_succ (f : ℝ → ℝ) (η : ℝ) (t : ℕ) (w₀ : ℝ) :
    gdIterate1D f η (t + 1) w₀ = gdStep1D f η (gdIterate1D f η t w₀) := by
  rw [gdIterate1D_def, Function.iterate_succ_apply', ← gdIterate1D_def]

/-- Convergence of the `T`-orbit starting at `w₀` to a genuine `k`-periodic cycle `c` of
minimal period `k > 1` (`c` injective and cyclic under `T`). -/
def ConvergesToCycle {E : Type*} [PseudoMetricSpace E]
    (T : E → E) (w₀ : E) {k : ℕ} (c : Fin k → E) : Prop :=
  ∃ hk : 1 < k, Function.Injective c ∧
    (∀ i : Fin k, T (c i) = c ⟨(i.1 + 1) % k, Nat.mod_lt _ i.pos⟩) ∧
    Tendsto
      (fun t : ℕ ↦ dist (T^[t] w₀) (c ⟨t % k, Nat.mod_lt _ (Nat.zero_lt_of_lt hk)⟩))
      atTop (𝓝 0)

theorem convergesToCycle_def {E : Type*} [PseudoMetricSpace E]
    (T : E → E) (w₀ : E) {k : ℕ} (c : Fin k → E) :
    ConvergesToCycle T w₀ c =
      (∃ hk : 1 < k, Function.Injective c ∧
        (∀ i : Fin k, T (c i) = c ⟨(i.1 + 1) % k, Nat.mod_lt _ i.pos⟩) ∧
        Tendsto
          (fun t : ℕ ↦ dist (T^[t] w₀) (c ⟨t % k, Nat.mod_lt _ (Nat.zero_lt_of_lt hk)⟩))
          atTop (𝓝 0)) :=
  rfl

/-- Local asymptotic stability criterion for periodic orbits: if `w_cyc` is a fixed point of
`T^[k]` (`1 < k`) whose orbit `c i = T^[i.1] w_cyc` is injective, each iterate `T^[r]` (`r < k`) is
continuous at `w_cyc`, and `T^[k]` contracts distances to `w_cyc` by `ρ ∈ [0, 1)` on
`closedBall w_cyc δ` (`0 < δ`), then every initialization `w_init ∈ closedBall w_cyc δ` satisfies
`ConvergesToCycle T w_init c`. -/
theorem convergesToCycle_of_contracting_iterate {E : Type*} [PseudoMetricSpace E]
    {T : E → E} {k : ℕ} (hk : 1 < k) {w_cyc : E}
    (hfp : T^[k] w_cyc = w_cyc)
    (hinj : Function.Injective (fun i : Fin k ↦ T^[i.1] w_cyc))
    (hcont : ∀ i : Fin k, ContinuousAt (T^[i.1]) w_cyc)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ w ∈ Metric.closedBall w_cyc δ, dist (T^[k] w) w_cyc ≤ ρ * dist w w_cyc)
    {w_init : E} (hw_init : w_init ∈ Metric.closedBall w_cyc δ) :
    ConvergesToCycle T w_init (fun i : Fin k ↦ T^[i.1] w_cyc) := by
  have hk_pos : 0 < k := Nat.zero_lt_of_lt hk
  refine ⟨hk, hinj, fun i ↦ ?_, ?_⟩
  · dsimp only
    by_cases hi : i.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hi, Function.iterate_succ_apply' T i.1 w_cyc]
    · have hik : i.1 + 1 = k := by omega
      rw [hik, Nat.mod_self, ← Function.iterate_succ_apply' T i.1 w_cyc, Nat.succ_eq_add_one,
        hik, hfp]
      rfl
  · have hq_ball : ∀ q : ℕ, (T^[k])^[q] w_init ∈ Metric.closedBall w_cyc δ ∧
        dist ((T^[k])^[q] w_init) w_cyc ≤ ρ ^ q * δ := fun q ↦ by
      induction q with
      | zero =>
        refine ⟨hw_init, ?_⟩
        rw [pow_zero, one_mul]
        exact Metric.mem_closedBall.1 hw_init
      | succ q ih =>
        rw [Function.iterate_succ_apply' (T^[k]) q w_init]
        have hd : dist (T^[k] ((T^[k])^[q] w_init)) w_cyc ≤ ρ ^ (q + 1) * δ := by
          calc dist (T^[k] ((T^[k])^[q] w_init)) w_cyc
              ≤ ρ * dist ((T^[k])^[q] w_init) w_cyc := hcontr _ ih.1
            _ ≤ ρ * (ρ ^ q * δ) := mul_le_mul_of_nonneg_left ih.2 hρ0
            _ = ρ ^ (q + 1) * δ := by rw [pow_succ']; ring
        refine ⟨Metric.mem_closedBall.2 (hd.trans ?_), hd⟩
        calc ρ ^ (q + 1) * δ ≤ 1 * δ :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hρ0 hρ1.le) hδ.le
          _ = δ := one_mul δ
    have hq_lim : Tendsto (fun q : ℕ ↦ (T^[k])^[q] w_init) atTop (𝓝 w_cyc) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun q ↦ (hq_ball q).2) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const δ
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hrem : ∀ i : Fin k, ∃ N : ℕ, ∀ q ≥ N,
        dist (T^[i.1] ((T^[k])^[q] w_init)) (T^[i.1] w_cyc) < ε := fun i ↦
      Metric.tendsto_atTop.1 ((hcont i).tendsto.comp hq_lim) ε hε
    choose N_fn hN_fn using hrem
    let N_max : ℕ := Finset.univ.sup N_fn
    refine ⟨k * N_max, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    let i_t : Fin k := ⟨t % k, Nat.mod_lt t hk_pos⟩
    have hq_ge : N_fn i_t ≤ t / k :=
      le_trans (Finset.le_sup (f := N_fn) (Finset.mem_univ i_t))
        ((Nat.le_div_iff_mul_le hk_pos).2 (by simpa [mul_comm] using ht))
    have hsplit : T^[t] w_init = T^[i_t.1] ((T^[k])^[t / k] w_init) := by
      conv_lhs => rw [← Nat.div_add_mod t k, add_comm]
      rw [Function.iterate_add_apply, Function.iterate_mul]
    rw [hsplit]
    exact hN_fn i_t (t / k) hq_ge

/-! ### 2b. First-Order Convex Calculus Helpers -/

/-- `HasGradientAt f v x` is equivalent to `HasFDerivAt f (innerSL ℝ v) x`. -/
theorem hasGradientAt_iff_hasFDerivAt_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {v x : H} :
    HasGradientAt f v x ↔ HasFDerivAt f (innerSL ℝ v) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by ext y; simp
  rw [h]

/-- A differentiable function `f : ℝ → ℝ` with derivative `g` is strictly convex on `ℝ` if and
only if `g` is strictly increasing. -/
theorem strictConvexOn_iff_strictMono_deriv {f g : ℝ → ℝ} (hg : ∀ x, HasDerivAt f (g x) x) :
    StrictConvexOn ℝ Set.univ f ↔ StrictMono g := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hg x).continuousAt
  constructor
  · intro hf a b hab
    let m : ℝ := (a + b) / 2
    have ham : a < m := by dsimp only [m]; linarith
    have hmb : m < b := by dsimp only [m]; linarith
    have h1 : g a ≤ (f m - f a) / (m - a) := by
      have hslope := hasDerivAt_iff_tendsto_slope_zero.1 (hg a)
      have hpos : Tendsto (fun t : ℝ ↦ t * (m - a)) (𝓝[>] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have hc : Continuous (fun t : ℝ ↦ t * (m - a)) := continuous_id.mul continuous_const
          simpa using hc.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact mul_ne_zero (ne_of_gt ht) (sub_ne_zero.2 ham.ne')
      refine le_of_tendsto (hslope.comp hpos) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hconv :=
        hf.convexOn.2 (mem_univ a) (mem_univ m) (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
      have hpt : (1 - t) • a + t • m = a + t * (m - a) := by simp [smul_eq_mul]; ring
      rw [hpt] at hconv
      have hden : 0 < t * (m - a) := mul_pos ht.1 (sub_pos.2 ham)
      change (t * (m - a))⁻¹ * (f (a + t * (m - a)) - f a) ≤ (f m - f a) / (m - a)
      rw [← div_eq_inv_mul, div_le_div_iff₀ hden (sub_pos.2 ham)]
      have hlin : f (a + t * (m - a)) - f a ≤ t * (f m - f a) := by
        simp only [smul_eq_mul] at hconv; linarith
      nlinarith [sub_pos.2 ham]
    have h2 : (f b - f m) / (b - m) ≤ g b := by
      have hslope := hasDerivAt_iff_tendsto_slope_zero.1 (hg b)
      have hneg : Tendsto (fun t : ℝ ↦ -(t * (b - m))) (𝓝[>] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have hc : Continuous (fun t : ℝ ↦ -(t * (b - m))) :=
            (continuous_id.mul continuous_const).neg
          simpa using hc.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact neg_ne_zero.2 (mul_ne_zero (ne_of_gt ht) (sub_ne_zero.2 hmb.ne'))
      refine ge_of_tendsto (hslope.comp hneg) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hconv :=
        hf.convexOn.2 (mem_univ m) (mem_univ b) ht.1.le (sub_nonneg.2 ht.2.le) (by ring)
      have hpt : t • m + (1 - t) • b = b + -(t * (b - m)) := by simp [smul_eq_mul]; ring
      rw [hpt] at hconv
      have hden : 0 < t * (b - m) := mul_pos ht.1 (sub_pos.2 hmb)
      change (f b - f m) / (b - m) ≤ (-(t * (b - m)))⁻¹ * (f (b + -(t * (b - m))) - f b)
      have hrhs : (-(t * (b - m)))⁻¹ * (f (b + -(t * (b - m))) - f b) =
          (f b - f (b + -(t * (b - m)))) / (t * (b - m)) := by
        field_simp [hden.ne']; ring
      rw [hrhs, div_le_div_iff₀ (sub_pos.2 hmb) hden]
      have hlin : f (b + -(t * (b - m))) - f b ≤ t * (f m - f b) := by
        simp only [smul_eq_mul] at hconv; linarith
      nlinarith [sub_pos.2 hmb]
    have hmid : (f m - f a) / (m - a) < (f b - f m) / (b - m) := by
      have hstrict := hf.2 (mem_univ a) (mem_univ b) hab.ne (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have hm_eq : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = m := by
        simp only [smul_eq_mul, m]; ring
      rw [hm_eq] at hstrict
      simp only [smul_eq_mul] at hstrict
      have hd : m - a = b - m := by dsimp only [m]; ring
      rw [hd, div_lt_div_iff_of_pos_right (sub_pos.2 hmb)]
      linarith
    linarith
  · intro hmono
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    wlog hlt : x < y generalizing x y a b
    · have hgt : y < x := lt_of_le_of_ne (not_lt.1 hlt) hxy.symm
      simpa [add_comm] using
        this y (mem_univ y) x (mem_univ x) hxy.symm b a hb ha (by linarith) hgt
    let z : ℝ := a * x + b * y
    have hzx : z - x = b * (y - x) := by dsimp only [z]; linear_combination x * hab
    have hyz : y - z = a * (y - x) := by dsimp only [z]; linear_combination -y * hab
    have hxz : x < z := by linarith [mul_pos hb (sub_pos.2 hlt)]
    have hzy : z < y := by linarith [mul_pos ha (sub_pos.2 hlt)]
    obtain ⟨c₁, hc₁, hce₁⟩ := exists_hasDerivAt_eq_slope f g hxz hcont.continuousOn
      (fun t _ ↦ hg t)
    obtain ⟨c₂, hc₂, hce₂⟩ := exists_hasDerivAt_eq_slope f g hzy hcont.continuousOn
      (fun t _ ↦ hg t)
    have hgc : g c₁ < g c₂ := hmono (lt_trans hc₁.2 hc₂.1)
    have h1 : f z - f x = g c₁ * (z - x) := by
      rw [hce₁, div_mul_cancel₀ _ (sub_ne_zero.2 hxz.ne')]
    have h2 : f y - f z = g c₂ * (y - z) := by
      rw [hce₂, div_mul_cancel₀ _ (sub_ne_zero.2 hzy.ne')]
    have hpos : 0 < a * b * (y - x) := mul_pos (mul_pos ha hb) (sub_pos.2 hlt)
    have hstrict : a * (f z - f x) < b * (f y - f z) := by
      rw [h1, h2, hzx, hyz]
      nlinarith
    have hcomb : a * (f z - f x) - b * (f y - f z) = f z - (a * f x + b * f y) := by
      linear_combination (f z) * hab
    simp only [smul_eq_mul]
    change f z < a * f x + b * f y
    linarith

/-- First-order optimality condition for differentiable convex functions on a real Hilbert space:
`x` is a global minimizer if and only if `g x = 0`. -/
theorem isMinOn_iff_gradient_eq_zero_of_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x) (x : H) :
    IsMinOn f Set.univ x ↔ g x = 0 := by
  constructor
  · intro hmin
    have hloc : IsLocalMin f x := Filter.Eventually.of_forall fun y ↦ hmin (mem_univ y)
    have hf0 : InnerProductSpace.toDual ℝ H (g x) = 0 :=
      hloc.hasFDerivAt_eq_zero (hasGradientAt_iff_hasFDerivAt.1 (hg x))
    exact (InnerProductSpace.toDual ℝ H).map_eq_zero_iff.1 hf0
  · intro hgx y _
    let φ : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
    have hφ_deriv : HasDerivAt φ 0 (0 : ℝ) := by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
      have hf_at : HasFDerivAt f (innerSL ℝ (g x)) (x + (0 : ℝ) • (y - x)) := by
        simpa using hasGradientAt_iff_hasFDerivAt_innerSL.1 (hg x)
      have hcomp := hf_at.comp (0 : ℝ) hline.hasFDerivAt
      simpa [φ, hgx, Function.comp_def] using hcomp.hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hφ_deriv
    have hpos : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
      nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht
    have hle : (0 : ℝ) ≤ f y - f x := by
      refine le_of_tendsto (hslope.comp hpos) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hconv :=
        hf.2 (mem_univ x) (mem_univ y) (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
      have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
      rw [hpt] at hconv
      change t⁻¹ * (f (x + (0 + t) • (y - x)) - f (x + (0 : ℝ) • (y - x))) ≤ f y - f x
      simp only [zero_add, zero_smul, add_zero]
      rw [← div_eq_inv_mul, div_le_iff₀ ht.1]
      simp only [smul_eq_mul] at hconv
      linarith
    change f x ≤ f y
    linarith

/-! ### 3. Analytic Consequences of `IndividualLossAssumption` -/

namespace IndividualLossAssumption

variable {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)

include hℓ

theorem contDiff_two : ContDiff ℝ 2 ℓ :=
  hℓ.contDiff.of_le (by norm_num)

theorem contDiff_one : ContDiff ℝ 1 ℓ :=
  hℓ.contDiff.of_le (by norm_num)

theorem differentiable : Differentiable ℝ ℓ :=
  hℓ.contDiff.differentiable (by norm_num)

theorem continuous : Continuous ℓ :=
  hℓ.differentiable.continuous

theorem contDiff_deriv_two : ContDiff ℝ 2 (deriv ℓ) := by
  have h1 : deriv ℓ = deriv^[1] ℓ := by funext z; simp
  rw [h1]
  exact ContDiff.iterate_deriv' 2 1 (by simpa using hℓ.contDiff)

theorem differentiable_deriv : Differentiable ℝ (deriv ℓ) :=
  hℓ.contDiff_deriv_two.differentiable (by norm_num)

theorem continuous_deriv : Continuous (deriv ℓ) :=
  hℓ.differentiable_deriv.continuous

theorem contDiff_deriv2 : ContDiff ℝ 1 (deriv (deriv ℓ)) := by
  have h2 : deriv (deriv ℓ) = deriv^[2] ℓ := by funext z; simp
  rw [h2]
  exact ContDiff.iterate_deriv' 1 2 (by simpa using hℓ.contDiff)

theorem differentiable_deriv2 : Differentiable ℝ (deriv (deriv ℓ)) :=
  hℓ.contDiff_deriv2.differentiable (by norm_num)

theorem continuous_deriv2 : Continuous (deriv (deriv ℓ)) :=
  hℓ.differentiable_deriv2.continuous

theorem hasDerivAt (z : ℝ) : HasDerivAt ℓ (deriv ℓ z) z :=
  (hℓ.differentiable z).hasDerivAt

theorem hasDerivAt_deriv (z : ℝ) : HasDerivAt (deriv ℓ) (deriv (deriv ℓ) z) z :=
  (hℓ.differentiable_deriv z).hasDerivAt

theorem hasDerivAt_deriv2 (z : ℝ) :
    HasDerivAt (deriv (deriv ℓ)) (deriv (deriv (deriv ℓ)) z) z :=
  (hℓ.differentiable_deriv2 z).hasDerivAt

/-- Strict monotonicity of `ℓ'` follows from strict convexity of `ℓ`. -/
theorem deriv_strictMono : StrictMono (deriv ℓ) :=
  (strictConvexOn_iff_strictMono_deriv (fun z ↦ hℓ.hasDerivAt z)).1 hℓ.strictConvex

/-- Nonnegativity of `ℓ''` everywhere. -/
theorem deriv2_nonneg (z : ℝ) : 0 ≤ deriv (deriv ℓ) z :=
  (hℓ.deriv_strictMono.monotone).deriv_nonneg

/-- Strict positivity of `ℓ''` everywhere (combining strict convexity with unimodality). -/
theorem deriv2_pos (z : ℝ) : 0 < deriv (deriv ℓ) z := by
  by_contra hle
  push Not at hle
  have hzero : deriv (deriv ℓ) z = 0 := le_antisymm hle (hℓ.deriv2_nonneg z)
  rcases le_total z 0 with hz | hz
  · have hconst : ∀ t ∈ Set.Iic z, deriv (deriv ℓ) t = 0 := fun t ht ↦ by
      have ht0 : t ≤ 0 := ht.trans hz
      exact le_antisymm ((hℓ.deriv2_monoOn_Iic ht0 hz ht).trans hzero.le) (hℓ.deriv2_nonneg t)
    have hflat : deriv ℓ (z - 1) = deriv ℓ z := by
      have hsub : Set.Icc (z - 1) z ⊆ Set.Iic z := fun t ht ↦ ht.2
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (z - 1) z)
        hℓ.continuous_deriv.continuousOn (fun x _ ↦ (hℓ.hasDerivAt_deriv x).hasDerivWithinAt)
        (fun x hx ↦ (hconst x (hsub (interior_subset hx))).ge)
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (z - 1) z)
        hℓ.continuous_deriv.continuousOn (fun x _ ↦ (hℓ.hasDerivAt_deriv x).hasDerivWithinAt)
        (fun x hx ↦ (hconst x (hsub (interior_subset hx))).le)
      exact le_antisymm (hmono (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
        (by linarith)) (hanti (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
        (by linarith))
    exact (hℓ.deriv_strictMono (by linarith : z - 1 < z)).ne hflat
  · have hconst : ∀ t ∈ Set.Ici z, deriv (deriv ℓ) t = 0 := fun t ht ↦ by
      have ht0 : 0 ≤ t := hz.trans ht
      exact le_antisymm ((hℓ.deriv2_antitoneOn_Ici hz ht0 ht).trans hzero.le) (hℓ.deriv2_nonneg t)
    have hflat : deriv ℓ z = deriv ℓ (z + 1) := by
      have hsub : Set.Icc z (z + 1) ⊆ Set.Ici z := fun t ht ↦ ht.1
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc z (z + 1))
        hℓ.continuous_deriv.continuousOn (fun x _ ↦ (hℓ.hasDerivAt_deriv x).hasDerivWithinAt)
        (fun x hx ↦ (hconst x (hsub (interior_subset hx))).ge)
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc z (z + 1))
        hℓ.continuous_deriv.continuousOn (fun x _ ↦ (hℓ.hasDerivAt_deriv x).hasDerivWithinAt)
        (fun x hx ↦ (hconst x (hsub (interior_subset hx))).le)
      exact le_antisymm (hmono (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
        (by linarith)) (hanti (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
        (by linarith))
    exact (hℓ.deriv_strictMono (by linarith : z < z + 1)).ne hflat

/-- `0 < ℓ'(z)` everywhere since `ℓ'` is strictly increasing with limit `0` at `-∞`. -/
theorem deriv_pos (z : ℝ) : 0 < deriv ℓ z := by
  have hnonneg : 0 ≤ deriv ℓ (z - 1) := by
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ x in atBot, deriv ℓ x ≤ deriv ℓ (z - 1) :=
      eventually_atBot.2 ⟨z - 1, fun x hx ↦ hℓ.deriv_strictMono.monotone hx⟩
    have hlim_le : (0 : ℝ) ≤ deriv ℓ (z - 1) := le_of_tendsto hℓ.tendsto_deriv_atBot hev
    linarith
  exact lt_of_le_of_lt hnonneg (hℓ.deriv_strictMono (by linarith))

/-- `ℓ'(z) < 1` everywhere since `ℓ'` is strictly increasing with limit `1` at `+∞`. -/
theorem deriv_lt_one (z : ℝ) : deriv ℓ z < 1 := by
  have hle : deriv ℓ (z + 1) ≤ 1 := by
    have hev : ∀ᶠ x in atTop, deriv ℓ (z + 1) ≤ deriv ℓ x :=
      eventually_atTop.2 ⟨z + 1, fun x hx ↦ hℓ.deriv_strictMono.monotone hx⟩
    exact ge_of_tendsto hℓ.tendsto_deriv_atTop hev
  exact lt_of_lt_of_le (hℓ.deriv_strictMono (by linarith)) hle

/-- `ℓ` is strictly increasing on `ℝ`. -/
theorem strictMono : StrictMono ℓ :=
  strictMono_of_deriv_pos (fun z ↦ hℓ.deriv_pos z)

/-- `ℓ(z) > 0` everywhere. -/
theorem pos (z : ℝ) : 0 < ℓ z := by
  have hnonneg : 0 ≤ ℓ (z - 1) := hℓ.nonneg (z - 1)
  exact lt_of_le_of_lt hnonneg (hℓ.strictMono (by linarith))

/-- Global upper bound `ℓ''(z) ≤ ℓ''(0)`. -/
theorem deriv2_le_zero (z : ℝ) : deriv (deriv ℓ) z ≤ deriv (deriv ℓ) 0 := by
  rcases le_total z 0 with hz | hz
  · exact hℓ.deriv2_monoOn_Iic hz (mem_Iic.2 le_rfl) hz
  · exact hℓ.deriv2_antitoneOn_Ici (mem_Ici.2 le_rfl) hz hz

/-- `ℓ'` is concave on `[0, ∞)`. -/
theorem deriv_concaveOn_Ici : ConcaveOn ℝ (Set.Ici 0) (deriv ℓ) :=
  AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hℓ.continuous_deriv.continuousOn
    hℓ.differentiable_deriv.differentiableOn
    ((hℓ.deriv2_antitoneOn_Ici).mono interior_subset)

/-- `ℓ'` is convex on `(-∞, 0]`. -/
theorem deriv_convexOn_Iic : ConvexOn ℝ (Set.Iic 0) (deriv ℓ) :=
  MonotoneOn.convexOn_of_deriv (convex_Iic 0) hℓ.continuous_deriv.continuousOn
    hℓ.differentiable_deriv.differentiableOn
    ((hℓ.deriv2_monoOn_Iic).mono interior_subset)

/-- Rescaled ReLU limit (`cor:limit-is-relu`): `ε² ℓ(z / ε²) → max z 0` as `ε → 0`, `ε ≠ 0`. -/
theorem tendsto_relu_limit (z : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε ^ 2 * ℓ (z / ε ^ 2)) (𝓝[≠] 0) (𝓝 (max z 0)) := by
  have hsq : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[≠] 0) (𝓝 0) :=
    (continuous_pow 2).continuousWithinAt.tendsto.trans_eq (by norm_num)
  have hinv : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨hsq, eventually_nhdsWithin_iff.2 (Eventually.of_forall fun _ hε ↦ sq_pos_of_ne_zero hε)⟩
  have hinv_top : Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹) (𝓝[≠] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hinv
  rcases le_total z 0 with hz | hz
  · rw [max_eq_right hz]
    rcases eq_or_lt_of_le hz with rfl | hz_neg
    · have hc : Tendsto (fun ε : ℝ ↦ ε ^ 2 * ℓ 0) (𝓝[≠] 0) (𝓝 (0 * ℓ 0)) :=
        hsq.mul tendsto_const_nhds
      simpa using hc
    · have harg : Tendsto (fun ε : ℝ ↦ z / ε ^ 2) (𝓝[≠] 0) atBot := by
        simpa [div_eq_mul_inv] using
          (Filter.Tendsto.const_mul_atTop_of_neg hz_neg hinv_top)
      have hℓ0 : Tendsto (fun ε : ℝ ↦ ℓ (z / ε ^ 2)) (𝓝[≠] 0) (𝓝 0) :=
        hℓ.tendsto_atBot.comp harg
      simpa using hsq.mul hℓ0
  · rw [max_eq_left hz]
    rcases eq_or_lt_of_le hz with rfl | hz_pos
    · simpa using hsq.mul (tendsto_const_nhds (x := ℓ 0))
    · have hℓ_div : Tendsto (fun t : ℝ ↦ ℓ t / t) atTop (𝓝 1) := by
        have hderiv1 : Tendsto (deriv ℓ) atTop (𝓝 1) := hℓ.tendsto_deriv_atTop
        rw [Metric.tendsto_atTop] at hderiv1 ⊢
        intro δ hδ
        obtain ⟨M, hM⟩ := hderiv1 (δ / 2) (half_pos hδ)
        let M' := max M 1
        have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
        let B := (|ℓ M' - M'| + 1) * (4 / δ)
        refine ⟨max M' B + 1, fun t ht ↦ ?_⟩
        have hM't : M' < t := by linarith [le_max_left M' B]
        have ht_pos : 0 < t := lt_trans hM'_pos hM't
        have hB : B < t := by linarith [le_max_right M' B]
        obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope ℓ hM't
          hℓ.continuous.continuousOn hℓ.differentiable.differentiableOn
        have hcd : |deriv ℓ c - 1| < δ / 2 := by
          rw [← Real.dist_eq]
          exact hM c ((le_max_left M 1).trans hc.1.le)
        have hsub : ℓ t - t = (deriv ℓ c - 1) * (t - M') + (ℓ M' - M') := by
          have hmul : ℓ t - ℓ M' = deriv ℓ c * (t - M') := by
            rw [hce, div_mul_cancel₀ _ (sub_ne_zero.2 hM't.ne')]
          linarith
        have hterm1 : |deriv ℓ c - 1| * |t - M'| < (δ / 2) * t := by
          have htM_le : |t - M'| < t := by
            rw [abs_of_pos (sub_pos.2 hM't)]
            linarith
          have h1 : |deriv ℓ c - 1| * |t - M'| ≤ (δ / 2) * |t - M'| :=
            mul_le_mul_of_nonneg_right hcd.le (abs_nonneg _)
          have h2 : (δ / 2) * |t - M'| < (δ / 2) * t :=
            mul_lt_mul_of_pos_left htM_le (half_pos hδ)
          exact lt_of_le_of_lt h1 h2
        have hterm2 : |ℓ M' - M'| / t < δ / 4 := by
          rw [div_lt_iff₀ ht_pos]
          have hB' : |ℓ M' - M'| + 1 = B * (δ / 4) := by
            simp only [B]
            field_simp [hδ.ne']
          have hB_lt : B * (δ / 4) < t * (δ / 4) :=
            mul_lt_mul_of_pos_right hB (by positivity)
          linarith
        rw [Real.dist_eq, div_sub_one ht_pos.ne', abs_div, abs_of_pos ht_pos, div_lt_iff₀ ht_pos]
        calc |ℓ t - t| ≤ |(deriv ℓ c - 1) * (t - M')| + |ℓ M' - M'| := by
              rw [hsub]; exact abs_add_le _ _
          _ = |deriv ℓ c - 1| * |t - M'| + |ℓ M' - M'| := by rw [abs_mul]
          _ < (δ / 2) * t + (δ / 4) * t := by
              have hlt' : |ℓ M' - M'| < (δ / 4) * t := by
                have := (div_lt_iff₀ ht_pos).1 hterm2
                linarith
              linarith [hterm1, hlt']
          _ < δ * t := by nlinarith [ht_pos, hδ]
      have harg_top : Tendsto (fun ε : ℝ ↦ z / ε ^ 2) (𝓝[≠] 0) atTop := by
        simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hz_pos hinv_top
      have hquot : Tendsto (fun ε : ℝ ↦ ℓ (z / ε ^ 2) / (z / ε ^ 2)) (𝓝[≠] 0) (𝓝 1) :=
        hℓ_div.comp harg_top
      have hmul := (tendsto_const_nhds (x := z)).mul hquot
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
      field_simp [hε, hz_pos.ne']

end IndividualLossAssumption

end Papers.arxiv_2406_05033
