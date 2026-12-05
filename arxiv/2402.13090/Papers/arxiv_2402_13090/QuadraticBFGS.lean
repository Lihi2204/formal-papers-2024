module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Manuel Schaller, Matthias
   Voigt, Karl Worthmann, "Fast and memory-efficient optimization for large-scale data-driven
   predictive control", arXiv:2402.13090 (v1), https://arxiv.org/abs/2402.13090. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Positive Semidefinite Quadratic Subproblems, Exact Line Search, and BFGS Iteration

This module formalizes the unconstrained quadratic subproblem model, genuine Euclidean Fréchet
gradient, exact directional line search, and inverse-Hessian Broyden–Fletcher–Goldfarb–Shanno
(BFGS) iteration (`\label{alg:bfgs}`) from Section 4.2 (`main.tex`, lines 332–368) of Philipp
Schmitz, Manuel Schaller, Matthias Voigt, and Karl Worthmann, *"Fast and memory-efficient
optimization for large-scale data-driven predictive control"* (`arXiv:2402.13090v1`):

1. **Quadratic subproblem model, Euclidean gradient, and exact line search**: `quadModel`,
   `quadGrad`, and `quadExactLineSearch`, establishing the genuine Euclidean Fréchet gradient
   `hasGradientAt_quadModel`, convexity `convexOn_quadModel`, global first-order optimality
   `isMinOn_quadModel_univ_iff_quadGrad_eq_zero`, strict line-search optimality
   `quadModel_strict_min_along_line` (`isMinOn_quadExactLineSearch`), and post-step gradient
   orthogonality `quadGrad_add_quadExactLineSearch_smul_dotProduct`.
2. **Inverse-Hessian BFGS algorithm on positive semidefinite quadratic models**: `BFGSQuadState`,
   `bfgsQuadInit`, `bfgsSearchDir`, `bfgsQuadStep`, stopping trajectory `bfgsQuadRun`, and exact
   trajectory `bfgsQuadSeq`, proving strict directional curvature
   `bfgsSearchDir_dotProduct_mulVec_pos`, positive step sizes
   `quadExactLineSearch_bfgsSearchDir_pos`, positive secant curvature
   `quadGrad_bfgsQuadStep_sub_dotProduct_pos`, hereditary positive definiteness
   `posDef_bfgsQuadStep_H` (`posDef_bfgsQuadSeq_H`), and strict objective decrease
   `quadModel_bfgsQuadStep_lt` under only `A.PosSemidef` and `b ∈ LinearMap.range A.mulVecLin`
   (without requiring `A.PosDef`).

## Main declarations

- `Papers.«arxiv-2402.13090».quadModel`, `Papers.«arxiv-2402.13090».quadGrad`,
  `Papers.«arxiv-2402.13090».quadExactLineSearch`,
  `Papers.«arxiv-2402.13090».hasGradientAt_quadModel`,
  `Papers.«arxiv-2402.13090».convexOn_quadModel`,
  `Papers.«arxiv-2402.13090».isMinOn_quadModel_univ_iff_quadGrad_eq_zero`,
  `Papers.«arxiv-2402.13090».quadModel_strict_min_along_line`,
  `Papers.«arxiv-2402.13090».isMinOn_quadExactLineSearch`.
- `Papers.«arxiv-2402.13090».BFGSQuadState`, `Papers.«arxiv-2402.13090».bfgsQuadInit`,
  `Papers.«arxiv-2402.13090».bfgsSearchDir`, `Papers.«arxiv-2402.13090».bfgsQuadStep`,
  `Papers.«arxiv-2402.13090».bfgsQuadRun`, `Papers.«arxiv-2402.13090».bfgsQuadSeq`,
  `Papers.«arxiv-2402.13090».bfgsSearchDir_dotProduct_mulVec_pos`,
  `Papers.«arxiv-2402.13090».posDef_bfgsQuadStep_H`,
  `Papers.«arxiv-2402.13090».quadModel_bfgsQuadStep_lt`,
  `Papers.«arxiv-2402.13090».posDef_bfgsQuadSeq_H`.

## Source correspondence

In `main.tex` (`arXiv:2402.13090v1`), Section 4.2:
- Quadratic objective, gradient, and exact line search (`main.tex:333–346`): `quadModel`,
  `quadGrad`, `quadExactLineSearch`, `hasGradientAt_quadModel`, `quadModel_strict_min_along_line`,
  `isMinOn_quadExactLineSearch`.
- Algorithm 2 (`\label{alg:bfgs}`, `main.tex:349–367`): `BFGSQuadState`, `bfgsQuadInit`,
  `bfgsSearchDir`, `bfgsQuadStep`, `bfgsQuadRun`, `bfgsQuadSeq`, `posDef_bfgsQuadStep_H`,
  `quadModel_bfgsQuadStep_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13090

open Filter Matrix Optimization Set Topology
open scoped InnerProductSpace

/-! ### 1. Quadratic subproblem model, Euclidean gradient, and exact line search -/

section QuadModel

/-- Quadratic objective model `f(z) = (1 / 2) zᵀ A z - bᵀ z + c` on `ℝ^q`. -/
noncomputable def quadModel {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ) (c : ℝ)
    (z : Fin q → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z ⬝ᵥ (A *ᵥ z)) - b ⬝ᵥ z + c

/-- Definitional unfolding of `quadModel`. -/
theorem quadModel_def {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ) (c : ℝ)
    (z : Fin q → ℝ) :
    quadModel A b c z = (1 / 2 : ℝ) * (z ⬝ᵥ (A *ᵥ z)) - b ⬝ᵥ z + c := rfl

@[simp, grind =]
theorem quadModel_zero_right {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ) (c : ℝ) :
    quadModel A b c 0 = c := by
  simp [quadModel_def]

/-- Gradient vector `∇f(z) = A z - b` of the symmetric quadratic model `quadModel A b c`. -/
def quadGrad {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ) (z : Fin q → ℝ) :
    Fin q → ℝ :=
  A *ᵥ z - b

/-- Definitional unfolding of `quadGrad`. -/
theorem quadGrad_def {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ) (z : Fin q → ℝ) :
    quadGrad A b z = A *ᵥ z - b := rfl

@[simp, grind =]
theorem quadGrad_apply {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ) (z : Fin q → ℝ)
    (i : Fin q) :
    quadGrad A b z i = (A *ᵥ z) i - b i := rfl

@[simp, grind =]
theorem quadGrad_zero_right {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ) :
    quadGrad A b 0 = -b := by
  simp [quadGrad_def]

/-- Gradient difference identity `quadGrad A b w - quadGrad A b z = A *ᵥ (w - z)`. -/
@[simp, grind =]
theorem quadGrad_sub_quadGrad {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (w z : Fin q → ℝ) :
    quadGrad A b w - quadGrad A b z = A *ᵥ (w - z) := by
  rw [quadGrad_def, quadGrad_def, sub_sub_sub_cancel_right, ← mulVec_sub]

/-- Affine directional expansion of `quadGrad`. -/
theorem quadGrad_add_smul {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (z p : Fin q → ℝ) (α : ℝ) :
    quadGrad A b (z + α • p) = quadGrad A b z + α • (A *ᵥ p) := by
  rw [quadGrad_def, quadGrad_def, mulVec_add, mulVec_smul]
  abel

/-- Exact one-dimensional line-search step size `α = -(∇f(z)ᵀ p) / (pᵀ A p)` for `quadModel`. -/
noncomputable def quadExactLineSearch {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (z p : Fin q → ℝ) : ℝ :=
  -(quadGrad A b z ⬝ᵥ p) / (p ⬝ᵥ (A *ᵥ p))

/-- Definitional unfolding of `quadExactLineSearch`. -/
theorem quadExactLineSearch_def {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (z p : Fin q → ℝ) :
    quadExactLineSearch A b z p = -(quadGrad A b z ⬝ᵥ p) / (p ⬝ᵥ (A *ᵥ p)) := rfl

/-- Exact second-order Taylor expansion of `quadModel A b c` for symmetric `A`. -/
theorem quadModel_add {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} (hA : A.IsSymm)
    (b : Fin q → ℝ) (c : ℝ) (z d : Fin q → ℝ) :
    quadModel A b c (z + d) =
      quadModel A b c z + quadGrad A b z ⬝ᵥ d + (1 / 2 : ℝ) * (d ⬝ᵥ (A *ᵥ d)) := by
  have hsym : z ⬝ᵥ (A *ᵥ d) = d ⬝ᵥ (A *ᵥ z) := hA.dotProduct_mulVec_comm
  rw [quadModel_def, quadModel_def, quadGrad_def, mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_add, dotProduct_add, sub_dotProduct, hsym, dotProduct_comm (A *ᵥ z) d]
  ring

/-- Directional quadratic expansion of `quadModel A b c (z + α • p)` for symmetric `A`. -/
theorem quadModel_add_smul {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} (hA : A.IsSymm)
    (b : Fin q → ℝ) (c : ℝ) (z p : Fin q → ℝ) (α : ℝ) :
    quadModel A b c (z + α • p) =
      quadModel A b c z + α * (quadGrad A b z ⬝ᵥ p) +
        (1 / 2 : ℝ) * α ^ 2 * (p ⬝ᵥ (A *ᵥ p)) := by
  rw [quadModel_add hA, dotProduct_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Euclidean Fréchet gradient of `quadModel A b c` on `EuclideanSpace ℝ (Fin q)` for symmetric
`A`: at every `z`, the gradient of `w ↦ quadModel A b c w.ofLp` is
`WithLp.toLp 2 (quadGrad A b z.ofLp)`. -/
theorem hasGradientAt_quadModel {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} (hA : A.IsSymm)
    (b : Fin q → ℝ) (c : ℝ) (z : EuclideanSpace ℝ (Fin q)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin q) ↦ quadModel A b c w.ofLp)
      (WithLp.toLp 2 (quadGrad A b z.ofLp)) z := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let T : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
  set M : ℝ := ‖T‖ + 1
  have hM_pos : 0 < M := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin q)) (div_pos hε hM_pos)]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hinner : ⟪WithLp.toLp 2 (quadGrad A b z.ofLp), h⟫_ℝ = quadGrad A b z.ofLp ⬝ᵥ h.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hrem : quadModel A b c (z + h).ofLp - quadModel A b c z.ofLp -
      ⟪WithLp.toLp 2 (quadGrad A b z.ofLp), h⟫_ℝ =
      (1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (A *ᵥ h.ofLp)) := by
    change quadModel A b c (z.ofLp + h.ofLp) - quadModel A b c z.ofLp - _ = _
    rw [quadModel_add hA, hinner]
    ring
  rw [hrem, Real.norm_eq_abs]
  have hquad_inner : h.ofLp ⬝ᵥ (A *ᵥ h.ofLp) = ⟪h, T h⟫_ℝ := by
    have hTh : (T h).ofLp = A *ᵥ h.ofLp := rfl
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hTh, dotProduct_comm]
  have habs_quad : |h.ofLp ⬝ᵥ (A *ᵥ h.ofLp)| ≤ ‖T‖ * ‖h‖ ^ 2 := by
    rw [hquad_inner]
    calc
      |⟪h, T h⟫_ℝ| ≤ ‖h‖ * ‖T h‖ := abs_real_inner_le_norm h (T h)
      _ ≤ ‖h‖ * (‖T‖ * ‖h‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm h) (norm_nonneg h)
      _ = ‖T‖ * ‖h‖ ^ 2 := by ring
  have habs : |(1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (A *ᵥ h.ofLp))| ≤ M * ‖h‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hT_le : ‖T‖ ≤ M := by dsimp only [M]; linarith
    nlinarith [abs_nonneg (h.ofLp ⬝ᵥ (A *ᵥ h.ofLp)), sq_nonneg ‖h‖]
  have hMh : M * ‖h‖ ≤ ε := by
    have hlt := (lt_div_iff₀ hM_pos).mp hh
    linarith [mul_comm ‖h‖ M]
  calc |(1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (A *ᵥ h.ofLp))|
      ≤ (M * ‖h‖) * ‖h‖ := by linarith [habs, sq ‖h‖]
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hMh (norm_nonneg h)

/-- When `A` is positive semidefinite, `quadModel A b c` is convex on `Set.univ`. -/
theorem convexOn_quadModel {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosSemidef)
    (b : Fin q → ℝ) (c : ℝ) :
    ConvexOn ℝ Set.univ (quadModel A b c) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  have hxy : u • x + v • y = x + v • (y - x) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (x i) * huv
  have hy : y = x + (y - x) := by abel
  have hsym := hA.isHermitian.isSymm
  have hnn : 0 ≤ (y - x) ⬝ᵥ (A *ᵥ (y - x)) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (y - x)
  have h1 := quadModel_add_smul hsym b c x (y - x) v
  have h2 := quadModel_add hsym b c x (y - x)
  rw [hxy, h1]
  simp only [smul_eq_mul]
  have huv_eq : u = 1 - v := by linarith
  have hy2 : quadModel A b c y =
      quadModel A b c x + quadGrad A b x ⬝ᵥ (y - x) +
        (1 / 2 : ℝ) * ((y - x) ⬝ᵥ (A *ᵥ (y - x))) := by
    conv_lhs => rw [hy]
    exact h2
  rw [huv_eq, hy2]
  have hv_le : v * (1 - v) * ((1 / 2 : ℝ) * ((y - x) ⬝ᵥ (A *ᵥ (y - x)))) ≥ 0 :=
    mul_nonneg (mul_nonneg hv (by linarith)) (by positivity)
  nlinarith

/-- First-order global optimality characterization for positive semidefinite quadratic models:
`z` minimizes `quadModel A b c` over `ℝ^q` if and only if `quadGrad A b z = 0`. -/
theorem isMinOn_quadModel_univ_iff_quadGrad_eq_zero {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.PosSemidef) (b : Fin q → ℝ) (c : ℝ) (z : Fin q → ℝ) :
    IsMinOn (quadModel A b c) Set.univ z ↔ quadGrad A b z = 0 := by
  have hsym := hA.isHermitian.isSymm
  constructor
  · intro hmin
    by_contra hg
    set g := quadGrad A b z
    have hgg : 0 < g ⬝ᵥ g := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := g)).mpr hg
    have hgAg : 0 ≤ g ⬝ᵥ (A *ᵥ g) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg g
    set t : ℝ := (g ⬝ᵥ g) / (g ⬝ᵥ (A *ᵥ g) + 1)
    have hden : 0 < g ⬝ᵥ (A *ᵥ g) + 1 := by linarith
    have ht : 0 < t := div_pos hgg hden
    have hle : quadModel A b c z ≤ quadModel A b c (z + (-t) • g) := hmin (mem_univ _)
    rw [quadModel_add_smul hsym b c z g (-t)] at hle
    have hstep : (-t) * (g ⬝ᵥ g) + (1 / 2 : ℝ) * (-t) ^ 2 * (g ⬝ᵥ (A *ᵥ g)) =
        -(t * (g ⬝ᵥ g) * ((1 / 2 : ℝ) * (g ⬝ᵥ (A *ᵥ g)) + 1) / (g ⬝ᵥ (A *ᵥ g) + 1)) := by
      dsimp only [t]
      field_simp [hden.ne']
      ring
    have hneg : (-t) * (g ⬝ᵥ g) + (1 / 2 : ℝ) * (-t) ^ 2 * (g ⬝ᵥ (A *ᵥ g)) < 0 := by
      rw [hstep, neg_lt_zero]
      exact div_pos (mul_pos (mul_pos ht hgg) (by linarith)) hden
    linarith
  · intro hg w _
    change quadModel A b c z ≤ quadModel A b c w
    have hw : w = z + (w - z) := by abel
    have hnn : 0 ≤ (w - z) ⬝ᵥ (A *ᵥ (w - z)) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (w - z)
    conv_rhs => rw [hw]
    rw [quadModel_add hsym b c z (w - z), hg, zero_dotProduct, add_zero]
    linarith

private lemma quadModel_complete_square_along_line {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.IsSymm) (b : Fin q → ℝ) (c : ℝ) (z p : Fin q → ℝ)
    (hp : p ⬝ᵥ (A *ᵥ p) ≠ 0) (α : ℝ) :
    quadModel A b c (z + α • p) =
      quadModel A b c z - (quadGrad A b z ⬝ᵥ p) ^ 2 / (2 * (p ⬝ᵥ (A *ᵥ p))) +
        (1 / 2 : ℝ) * (p ⬝ᵥ (A *ᵥ p)) * (α - quadExactLineSearch A b z p) ^ 2 := by
  rw [quadModel_add_smul hA, quadExactLineSearch_def]
  field_simp [hp]
  ring

/-- Exact objective value after an exact line search along `p` when `0 < p ⬝ᵥ (A *ᵥ p)`. -/
theorem quadModel_add_quadExactLineSearch_smul {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.IsSymm) (b : Fin q → ℝ) (c : ℝ) (z p : Fin q → ℝ)
    (hp : 0 < p ⬝ᵥ (A *ᵥ p)) :
    quadModel A b c (z + quadExactLineSearch A b z p • p) =
      quadModel A b c z - (quadGrad A b z ⬝ᵥ p) ^ 2 / (2 * (p ⬝ᵥ (A *ᵥ p))) := by
  rw [quadModel_complete_square_along_line hA b c z p hp.ne', sub_self]
  ring

/-- Strict global optimality of `quadExactLineSearch A b z p` along the line `α ↦ z + α • p`
whenever `A` is symmetric and `0 < p ⬝ᵥ (A *ᵥ p)`. -/
theorem quadModel_strict_min_along_line {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.IsSymm) (b : Fin q → ℝ) (c : ℝ) (z p : Fin q → ℝ)
    (hp : 0 < p ⬝ᵥ (A *ᵥ p)) {α : ℝ} (hα : α ≠ quadExactLineSearch A b z p) :
    quadModel A b c (z + quadExactLineSearch A b z p • p) <
      quadModel A b c (z + α • p) := by
  rw [quadModel_add_quadExactLineSearch_smul hA b c z p hp,
    quadModel_complete_square_along_line hA b c z p hp.ne' α]
  have hpos : 0 < (1 / 2 : ℝ) * (p ⬝ᵥ (A *ᵥ p)) * (α - quadExactLineSearch A b z p) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hα))
  linarith

/-- Global minimization property `IsMinOn` of `quadExactLineSearch A b z p` over `α ∈ ℝ`. -/
theorem isMinOn_quadExactLineSearch {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.IsSymm) (b : Fin q → ℝ) (c : ℝ) (z p : Fin q → ℝ)
    (hp : 0 < p ⬝ᵥ (A *ᵥ p)) :
    IsMinOn (fun α : ℝ ↦ quadModel A b c (z + α • p)) Set.univ (quadExactLineSearch A b z p) := by
  intro α _
  rcases eq_or_ne α (quadExactLineSearch A b z p) with rfl | hne
  · exact le_rfl
  · exact (quadModel_strict_min_along_line hA b c z p hp hne).le

/-- Exact line-search orthogonality: the updated gradient at
`z + quadExactLineSearch A b z p • p` is orthogonal to the search direction `p` whenever
`0 < p ⬝ᵥ (A *ᵥ p)`. -/
theorem quadGrad_add_quadExactLineSearch_smul_dotProduct {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℝ} (b : Fin q → ℝ) (z p : Fin q → ℝ)
    (hp : 0 < p ⬝ᵥ (A *ᵥ p)) :
    quadGrad A b (z + quadExactLineSearch A b z p • p) ⬝ᵥ p = 0 := by
  rw [quadGrad_add_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
    dotProduct_comm (A *ᵥ p) p, quadExactLineSearch_def, div_mul_cancel₀ _ hp.ne']
  ring

end QuadModel

/-! ### 2. Inverse-Hessian BFGS method on quadratic models -/

section BFGSQuadAlgorithm

/-- State `(z, H)` of the inverse-Hessian BFGS method on `ℝ^q`, storing the primal iterate `z` and
the inverse-Hessian approximation `H`. -/
@[ext]
structure BFGSQuadState (q : ℕ) where
  /-- Current primal iterate `z_j ∈ ℝ^q`. -/
  z : Fin q → ℝ
  /-- Current inverse-Hessian approximation `H_j ∈ ℝ^{q × q}`. -/
  H : Matrix (Fin q) (Fin q) ℝ

/-- Canonical identity-preconditioned initial BFGS state `(z₀, I_q)`. -/
def bfgsQuadInit {q : ℕ} (z₀ : Fin q → ℝ) : BFGSQuadState q :=
  ⟨z₀, 1⟩

/-- Definitional unfolding of `bfgsQuadInit`. -/
theorem bfgsQuadInit_def {q : ℕ} (z₀ : Fin q → ℝ) :
    bfgsQuadInit z₀ = ⟨z₀, 1⟩ := rfl

@[simp, grind =]
theorem bfgsQuadInit_z {q : ℕ} (z₀ : Fin q → ℝ) :
    (bfgsQuadInit z₀).z = z₀ := rfl

@[simp, grind =]
theorem bfgsQuadInit_H {q : ℕ} (z₀ : Fin q → ℝ) :
    (bfgsQuadInit z₀).H = 1 := rfl

/-- The initial inverse-Hessian approximation `(bfgsQuadInit z₀).H = 1` is positive definite. -/
theorem posDef_bfgsQuadInit_H {q : ℕ} (z₀ : Fin q → ℝ) :
    (bfgsQuadInit z₀).H.PosDef :=
  Matrix.PosDef.one

/-- Quasi-Newton search direction `p_j = -H_j ∇f(z_j)` at state `st`. -/
def bfgsSearchDir {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (st : BFGSQuadState q) : Fin q → ℝ :=
  -(st.H *ᵥ quadGrad A b st.z)

/-- Definitional unfolding of `bfgsSearchDir`. -/
theorem bfgsSearchDir_def {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (st : BFGSQuadState q) :
    bfgsSearchDir A b st = -(st.H *ᵥ quadGrad A b st.z) := rfl

@[simp, grind =]
theorem bfgsSearchDir_apply {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (st : BFGSQuadState q) (i : Fin q) :
    bfgsSearchDir A b st i = -(st.H *ᵥ quadGrad A b st.z) i := rfl

/-- One iteration of the inverse-Hessian BFGS method with exact line search on `quadModel A b c`:
computes `p = bfgsSearchDir A b st`, `α = quadExactLineSearch A b st.z p`, `zNext = st.z + α • p`,
`s = zNext - st.z`, `y = quadGrad A b zNext - quadGrad A b st.z`, and updates the inverse Hessian
via `Optimization.bfgsInvUpdate st.H s y`. -/
noncomputable def bfgsQuadStep {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (st : BFGSQuadState q) : BFGSQuadState q :=
  let p := bfgsSearchDir A b st
  let α := quadExactLineSearch A b st.z p
  let zNext := st.z + α • p
  let s := zNext - st.z
  let y := quadGrad A b zNext - quadGrad A b st.z
  { z := zNext
    H := bfgsInvUpdate st.H s y }

/-- Definitional unfolding of `bfgsQuadStep`. -/
theorem bfgsQuadStep_def {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (st : BFGSQuadState q) :
    bfgsQuadStep A b st =
      let p := bfgsSearchDir A b st
      let α := quadExactLineSearch A b st.z p
      let zNext := st.z + α • p
      let s := zNext - st.z
      let y := quadGrad A b zNext - quadGrad A b st.z
      { z := zNext, H := bfgsInvUpdate st.H s y } := rfl

@[simp, grind =]
theorem bfgsQuadStep_z {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (st : BFGSQuadState q) :
    (bfgsQuadStep A b st).z =
      st.z + quadExactLineSearch A b st.z (bfgsSearchDir A b st) • bfgsSearchDir A b st := rfl

@[simp, grind =]
theorem bfgsQuadStep_H {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (st : BFGSQuadState q) :
    (bfgsQuadStep A b st).H =
      bfgsInvUpdate st.H ((bfgsQuadStep A b st).z - st.z)
        (quadGrad A b (bfgsQuadStep A b st).z - quadGrad A b st.z) := rfl

/-- Primal displacement `s_j = z_{j+1} - z_j = α_j • p_j` of `bfgsQuadStep`. -/
theorem sub_z_bfgsQuadStep {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (st : BFGSQuadState q) :
    (bfgsQuadStep A b st).z - st.z =
      quadExactLineSearch A b st.z (bfgsSearchDir A b st) • bfgsSearchDir A b st :=
  add_sub_cancel_left st.z _

/-- Stopping trajectory of the quadratic BFGS solver with Euclidean gradient tolerance `ε`,
stepping while `ε ≤ ‖WithLp.toLp 2 (quadGrad A b st.z)‖` and remaining stationary once the
Euclidean gradient norm drops strictly below `ε`. -/
noncomputable def bfgsQuadRun {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (ε : ℝ) (st₀ : BFGSQuadState q) : ℕ → BFGSQuadState q
  | 0 => st₀
  | j + 1 =>
    let st := bfgsQuadRun A b ε st₀ j
    if ε ≤ ‖WithLp.toLp 2 (quadGrad A b st.z)‖ then bfgsQuadStep A b st else st

@[simp, grind =]
theorem bfgsQuadRun_zero {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (ε : ℝ) (st₀ : BFGSQuadState q) :
    bfgsQuadRun A b ε st₀ 0 = st₀ := rfl

/-- One-step recurrence of `bfgsQuadRun`. -/
theorem bfgsQuadRun_succ {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (ε : ℝ) (st₀ : BFGSQuadState q) (j : ℕ) :
    bfgsQuadRun A b ε st₀ (j + 1) =
      if ε ≤ ‖WithLp.toLp 2 (quadGrad A b (bfgsQuadRun A b ε st₀ j).z)‖ then
        bfgsQuadStep A b (bfgsQuadRun A b ε st₀ j)
      else bfgsQuadRun A b ε st₀ j := rfl

/-- Active branch of `bfgsQuadRun`. -/
theorem bfgsQuadRun_succ_of_le {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} {b : Fin q → ℝ}
    {ε : ℝ} {st₀ : BFGSQuadState q} {j : ℕ}
    (h : ε ≤ ‖WithLp.toLp 2 (quadGrad A b (bfgsQuadRun A b ε st₀ j).z)‖) :
    bfgsQuadRun A b ε st₀ (j + 1) = bfgsQuadStep A b (bfgsQuadRun A b ε st₀ j) := by
  simp only [bfgsQuadRun_succ, h, ↓reduceIte]

/-- Converged stationary branch of `bfgsQuadRun`. -/
theorem bfgsQuadRun_succ_of_lt {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} {b : Fin q → ℝ}
    {ε : ℝ} {st₀ : BFGSQuadState q} {j : ℕ}
    (h : ‖WithLp.toLp 2 (quadGrad A b (bfgsQuadRun A b ε st₀ j).z)‖ < ε) :
    bfgsQuadRun A b ε st₀ (j + 1) = bfgsQuadRun A b ε st₀ j := by
  simp only [bfgsQuadRun_succ, not_le.mpr h, ↓reduceIte]

/-- Once `bfgsQuadRun` satisfies `‖∇f(z_j)‖₂ < ε`, all subsequent states `n ≥ j` stay fixed. -/
theorem bfgsQuadRun_eq_of_lt_of_le {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} {b : Fin q → ℝ}
    {ε : ℝ} {st₀ : BFGSQuadState q} {j n : ℕ}
    (h : ‖WithLp.toLp 2 (quadGrad A b (bfgsQuadRun A b ε st₀ j).z)‖ < ε) (hjn : j ≤ n) :
    bfgsQuadRun A b ε st₀ n = bfgsQuadRun A b ε st₀ j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjn
  subst hd
  clear hjn
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, bfgsQuadRun_succ_of_lt (ih.symm ▸ h), ih]

/-- Exact tolerance-free BFGS trajectory on `quadModel A b c`, stepping while
`quadGrad A b st.z ≠ 0` and remaining stationary once an exact critical point is reached. -/
noncomputable def bfgsQuadSeq {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (st₀ : BFGSQuadState q) : ℕ → BFGSQuadState q
  | 0 => st₀
  | j + 1 =>
    let st := bfgsQuadSeq A b st₀ j
    if quadGrad A b st.z ≠ 0 then bfgsQuadStep A b st else st

@[simp, grind =]
theorem bfgsQuadSeq_zero {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (st₀ : BFGSQuadState q) :
    bfgsQuadSeq A b st₀ 0 = st₀ := rfl

/-- One-step recurrence of `bfgsQuadSeq`. -/
theorem bfgsQuadSeq_succ {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ)
    (st₀ : BFGSQuadState q) (j : ℕ) :
    bfgsQuadSeq A b st₀ (j + 1) =
      if quadGrad A b (bfgsQuadSeq A b st₀ j).z ≠ 0 then
        bfgsQuadStep A b (bfgsQuadSeq A b st₀ j)
      else bfgsQuadSeq A b st₀ j := rfl

/-- Active branch of `bfgsQuadSeq` when `quadGrad A b (bfgsQuadSeq A b st₀ j).z ≠ 0`. -/
theorem bfgsQuadSeq_succ_of_ne_zero {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} {b : Fin q → ℝ}
    {st₀ : BFGSQuadState q} {j : ℕ}
    (h : quadGrad A b (bfgsQuadSeq A b st₀ j).z ≠ 0) :
    bfgsQuadSeq A b st₀ (j + 1) = bfgsQuadStep A b (bfgsQuadSeq A b st₀ j) := by
  simp only [bfgsQuadSeq_succ, ne_eq, h, not_false_eq_true, ↓reduceIte]

/-- Stationary branch of `bfgsQuadSeq` once `quadGrad A b ... = 0`. -/
theorem bfgsQuadSeq_succ_of_eq_zero {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} {b : Fin q → ℝ}
    {st₀ : BFGSQuadState q} {j : ℕ}
    (h : quadGrad A b (bfgsQuadSeq A b st₀ j).z = 0) :
    bfgsQuadSeq A b st₀ (j + 1) = bfgsQuadSeq A b st₀ j := by
  simp only [bfgsQuadSeq_succ, ne_eq, h, not_true_eq_false, ↓reduceIte]

/-- Once `bfgsQuadSeq` reaches `quadGrad = 0` at index `j`, it remains fixed for all `n ≥ j`. -/
theorem bfgsQuadSeq_eq_of_eq_zero_of_le {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} {b : Fin q → ℝ}
    {st₀ : BFGSQuadState q} {j n : ℕ}
    (h : quadGrad A b (bfgsQuadSeq A b st₀ j).z = 0) (hjn : j ≤ n) :
    bfgsQuadSeq A b st₀ n = bfgsQuadSeq A b st₀ j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjn
  subst hd
  clear hjn
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, bfgsQuadSeq_succ_of_eq_zero (ih.symm ▸ h), ih]

/-! #### Active-step well-posedness and hereditary positive definiteness -/

/-- Whenever `b ∈ LinearMap.range A.mulVecLin`, the gradient `quadGrad A b z = A *ᵥ z - b` lies in
`LinearMap.range A.mulVecLin` for every `z : Fin q → ℝ`. -/
theorem quadGrad_mem_range_mulVecLin {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} {b : Fin q → ℝ}
    (hb : b ∈ LinearMap.range A.mulVecLin) (z : Fin q → ℝ) :
    quadGrad A b z ∈ LinearMap.range A.mulVecLin :=
  Submodule.sub_mem _ ⟨z, rfl⟩ hb

/-- Strict descent of `bfgsSearchDir`: if `st.H.PosDef` and `quadGrad A b st.z ≠ 0`, then
`quadGrad A b st.z ⬝ᵥ bfgsSearchDir A b st < 0`. -/
theorem quadGrad_dotProduct_bfgsSearchDir_lt_zero {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {b : Fin q → ℝ} {st : BFGSQuadState q}
    (hH : st.H.PosDef) (hg : quadGrad A b st.z ≠ 0) :
    quadGrad A b st.z ⬝ᵥ bfgsSearchDir A b st < 0 := by
  rw [bfgsSearchDir_def, dotProduct_neg, neg_lt_zero]
  simpa only [star_trivial] using hH.dotProduct_mulVec_pos hg

/-- Strict directional curvature `0 < p ⬝ᵥ (A *ᵥ p)` along `p = bfgsSearchDir A b st` under only
`A.PosSemidef` and `b ∈ LinearMap.range A.mulVecLin` (without requiring `A.PosDef`): if
`pᵀ A p = 0`, positive semidefiniteness forces `A *ᵥ p = 0`, making `g ⬝ᵥ p = w ⬝ᵥ (A *ᵥ p) = 0`
for `A *ᵥ w = g`, which contradicts strict descent `g ⬝ᵥ p < 0`. -/
theorem bfgsSearchDir_dotProduct_mulVec_pos {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {b : Fin q → ℝ} {st : BFGSQuadState q}
    (hA : A.PosSemidef) (hb : b ∈ LinearMap.range A.mulVecLin)
    (hH : st.H.PosDef) (hg : quadGrad A b st.z ≠ 0) :
    0 < bfgsSearchDir A b st ⬝ᵥ (A *ᵥ bfgsSearchDir A b st) := by
  set p := bfgsSearchDir A b st
  have hnn : 0 ≤ p ⬝ᵥ (A *ᵥ p) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg p
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hp0 : star p ⬝ᵥ (A *ᵥ p) = 0 := by simpa only [star_trivial] using hzero.symm
  have hAp : A *ᵥ p = 0 := hA.dotProduct_mulVec_zero_iff.mp hp0
  obtain ⟨w, hw⟩ := quadGrad_mem_range_mulVecLin hb st.z
  have hAw : A *ᵥ w = quadGrad A b st.z := hw
  have hgp : quadGrad A b st.z ⬝ᵥ p = 0 := by
    rw [← hAw, dotProduct_comm, ← hA.isHermitian.isSymm.dotProduct_mulVec_comm, hAp,
      dotProduct_zero]
  exact (quadGrad_dotProduct_bfgsSearchDir_lt_zero hH hg).ne hgp

/-- Strict positivity of the exact line-search step size `α_j > 0` on every active BFGS step. -/
theorem quadExactLineSearch_bfgsSearchDir_pos {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {b : Fin q → ℝ} {st : BFGSQuadState q}
    (hA : A.PosSemidef) (hb : b ∈ LinearMap.range A.mulVecLin)
    (hH : st.H.PosDef) (hg : quadGrad A b st.z ≠ 0) :
    0 < quadExactLineSearch A b st.z (bfgsSearchDir A b st) := by
  rw [quadExactLineSearch_def]
  exact div_pos (neg_pos.mpr (quadGrad_dotProduct_bfgsSearchDir_lt_zero hH hg))
    (bfgsSearchDir_dotProduct_mulVec_pos hA hb hH hg)

/-- Strict positivity of the secant curvature `0 < y_j ⬝ᵥ s_j` on every active BFGS step, ensuring
that `ρ_j = (s_j ⬝ᵥ y_j)⁻¹ = 1 / (y_j ⬝ᵥ s_j)` never divides by zero. -/
theorem quadGrad_bfgsQuadStep_sub_dotProduct_pos {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {b : Fin q → ℝ} {st : BFGSQuadState q}
    (hA : A.PosSemidef) (hb : b ∈ LinearMap.range A.mulVecLin)
    (hH : st.H.PosDef) (hg : quadGrad A b st.z ≠ 0) :
    0 < (quadGrad A b (bfgsQuadStep A b st).z - quadGrad A b st.z) ⬝ᵥ
      ((bfgsQuadStep A b st).z - st.z) := by
  rw [quadGrad_sub_quadGrad, sub_z_bfgsQuadStep, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_comm (A *ᵥ bfgsSearchDir A b st)]
  have hα := quadExactLineSearch_bfgsSearchDir_pos hA hb hH hg
  have hp := bfgsSearchDir_dotProduct_mulVec_pos hA hb hH hg
  positivity

/-- Symmetric form `0 < s_j ⬝ᵥ y_j` of the active-step secant curvature condition. -/
theorem sub_z_bfgsQuadStep_dotProduct_pos {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {b : Fin q → ℝ} {st : BFGSQuadState q}
    (hA : A.PosSemidef) (hb : b ∈ LinearMap.range A.mulVecLin)
    (hH : st.H.PosDef) (hg : quadGrad A b st.z ≠ 0) :
    0 < ((bfgsQuadStep A b st).z - st.z) ⬝ᵥ
      (quadGrad A b (bfgsQuadStep A b st).z - quadGrad A b st.z) := by
  rw [dotProduct_comm]
  exact quadGrad_bfgsQuadStep_sub_dotProduct_pos hA hb hH hg

/-- Hereditary positive definiteness of `(bfgsQuadStep A b st).H` on every active BFGS step. -/
theorem posDef_bfgsQuadStep_H {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {b : Fin q → ℝ} {st : BFGSQuadState q}
    (hA : A.PosSemidef) (hb : b ∈ LinearMap.range A.mulVecLin)
    (hH : st.H.PosDef) (hg : quadGrad A b st.z ≠ 0) :
    (bfgsQuadStep A b st).H.PosDef :=
  posDef_bfgsInvUpdate hH (quadGrad_bfgsQuadStep_sub_dotProduct_pos hA hb hH hg)

/-- Symmetry preservation of `(bfgsQuadStep A b st).H`. -/
theorem isSymm_bfgsQuadStep_H {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {b : Fin q → ℝ} {st : BFGSQuadState q} (hH : st.H.IsSymm) :
    (bfgsQuadStep A b st).H.IsSymm :=
  isSymm_bfgsInvUpdate hH _ _

/-- Inverse secant equation `(bfgsQuadStep A b st).H *ᵥ y_j = s_j` on every active BFGS step. -/
theorem bfgsQuadStep_H_mulVec {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {b : Fin q → ℝ} {st : BFGSQuadState q}
    (hA : A.PosSemidef) (hb : b ∈ LinearMap.range A.mulVecLin)
    (hH : st.H.PosDef) (hg : quadGrad A b st.z ≠ 0) :
    (bfgsQuadStep A b st).H *ᵥ (quadGrad A b (bfgsQuadStep A b st).z - quadGrad A b st.z) =
      (bfgsQuadStep A b st).z - st.z :=
  bfgsInvUpdate_mulVec st.H (quadGrad_bfgsQuadStep_sub_dotProduct_pos hA hb hH hg).ne'

/-- Strict decrease of `quadModel A b c` on every active BFGS step. -/
theorem quadModel_bfgsQuadStep_lt {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {b : Fin q → ℝ} (c : ℝ) {st : BFGSQuadState q}
    (hA : A.PosSemidef) (hb : b ∈ LinearMap.range A.mulVecLin)
    (hH : st.H.PosDef) (hg : quadGrad A b st.z ≠ 0) :
    quadModel A b c (bfgsQuadStep A b st).z < quadModel A b c st.z := by
  have hp := bfgsSearchDir_dotProduct_mulVec_pos hA hb hH hg
  have hgp := quadGrad_dotProduct_bfgsSearchDir_lt_zero hH hg
  rw [bfgsQuadStep_z, quadModel_add_quadExactLineSearch_smul hA.isHermitian.isSymm b c st.z _ hp]
  have hdec : 0 < (quadGrad A b st.z ⬝ᵥ bfgsSearchDir A b st) ^ 2 /
      (2 * (bfgsSearchDir A b st ⬝ᵥ (A *ᵥ bfgsSearchDir A b st))) :=
    div_pos (sq_pos_of_ne_zero hgp.ne) (by positivity)
  linarith

/-- Every state in `bfgsQuadSeq A b st₀` has positive definite inverse-Hessian approximation `H`
whenever `A.PosSemidef`, `b ∈ LinearMap.range A.mulVecLin`, and `st₀.H.PosDef`. -/
theorem posDef_bfgsQuadSeq_H {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {b : Fin q → ℝ} {st₀ : BFGSQuadState q}
    (hA : A.PosSemidef) (hb : b ∈ LinearMap.range A.mulVecLin) (hH₀ : st₀.H.PosDef) (j : ℕ) :
    (bfgsQuadSeq A b st₀ j).H.PosDef := by
  induction j with
  | zero => exact hH₀
  | succ j ih =>
    by_cases hg : quadGrad A b (bfgsQuadSeq A b st₀ j).z = 0
    · rw [bfgsQuadSeq_succ_of_eq_zero hg]
      exact ih
    · rw [bfgsQuadSeq_succ_of_ne_zero hg]
      exact posDef_bfgsQuadStep_H hA hb ih hg

end BFGSQuadAlgorithm

end Papers.arxiv_2402_13090
