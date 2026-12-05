module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Z. Kiss, Christian Bick, Péter L.
   Simon, "Decoding how higher-order network interactions shape complex contagion dynamics",
   arXiv:2410.15330 (v1), https://arxiv.org/abs/2410.15330, DOI:
   https://doi.org/10.1007/s00285-025-02247-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2410_15330.ODEStability
public import Papers.arxiv_2410_15330.OnePopCubic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Two Symmetrically Coupled Populations: Diagonal Dynamics and Bifurcations

Formalization in Lean under standard Lean axioms of Sections 4.1.1–4.1.2 ("Two symmetrically
coupled populations: Dynamics and bifurcations in symmetric systems / Equilibria and bifurcations
of symmetric states") of Kiss, Bick, and Simon (`arXiv:2410.15330v1`), covering:
1. The two-population SIS vector field with pairwise and three-body interactions, its exact
   Jacobian matrix, the $\mathbb{Z}_2$-symmetric specialization, diagonal positive invariance,
   reduction to the single-population cubic ODE on the synchrony diagonal $\Delta = \{y_0 = y_1\}$,
   and parallel/transverse linearized eigenvalues $\lambda^\parallel(y)$ and $\lambda^\perp(y)$.
2. Theorem `theo_symm_diagonal_bifurcation`: transcritical bifurcation of the disease-free state
   along $\Delta$ at $\tau = \gamma / (d_1 + d_2)$, forward supercritical branch
   ($\beta h_1 < \gamma$), and backward bistable branch ($\gamma < \beta h_1$) with full 2D
   Lyapunov instability along the entire lower branch $(0, y_*)$, full 2D local asymptotic
   stability along the upper branch $(y_*, 1)$ for physical rates $\tau \ge 0$, and bistability on
   $(\max(0, \tau_*), \gamma / (d_1 + d_2))$.

## Main declarations

- `twoPopField`, `twoPopField_eq_fn`, `twoPopJacobian`, `hasFDerivAt_twoPopField`,
  `symmTwoPopField`, `symmTwoPopField_eq_twoPopField`, `symmTwoPopField_poly_eq`,
  `symmTwoPopField_swap`, `symmTwoPopField_diag_invariant`, `symmTwoPopField_diag`,
  `symmParEigenval`, `symmTransEigenval`, `hasFDerivAt_symmTwoPopField_diag`,
  `symmParEigenval_sub_symmTransEigenval`, `symmTransEigenval_le_symmParEigenval`.
- `symmBranchTau`, `theo_symm_diagonal_bifurcation`.

## Source correspondence

Formalizes `main_final_arxiv.tex` lines 852–990 (`arXiv:2410.15330v1`):
- Equations `\eqref{individual based _2groups}` and `\eqref{eq:SymmetricPop}`: `twoPopField`,
  `symmTwoPopField`, `symmTwoPopField_poly_eq`.
- Equations `\eqref{eq:DynDelta}`, `\eqref{eq:ParEV}`, `\eqref{eq:TransEV}`: `symmParEigenval`,
  `symmTransEigenval`, `hasFDerivAt_symmTwoPopField_diag`, `symmTransEigenval_le_symmParEigenval`.
- Section 4.1.2, Equation `\eqref{tau_y_curve}` and Theorem 4.1: `symmBranchTau`,
  `theo_symm_diagonal_bifurcation`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set Topology
open scoped ContDiff

namespace Papers.arxiv_2410_15330

/-! ### 1. Two-Population Vector Field, Jacobian, and Symmetric Reduction -/

section TwoPopFieldAndSymmetry

/-- General two-population SIS mean-field vector field with within-population degrees `d₁, d₄`,
cross-population degrees `d₂, d₃`, within-population triangle counts `h₁, h₂`, recovery rate `γ`,
three-body rate `β`, and pairwise rate `τ`. -/
@[expose] def twoPopField (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ := fun i ↦
  if i = 0 then τ * (1 - y 0) * (d₁ * y 0 + d₂ * y 1) + β * h₁ * (1 - y 0) * y 0 ^ 2 - γ * y 0
  else τ * (1 - y 1) * (d₃ * y 0 + d₄ * y 1) + β * h₂ * (1 - y 1) * y 1 ^ 2 - γ * y 1

/-- Definitional unfolding of `twoPopField`. -/
theorem twoPopField_def (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ) :
    twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y = fun i ↦
      if i = 0 then τ * (1 - y 0) * (d₁ * y 0 + d₂ * y 1) + β * h₁ * (1 - y 0) * y 0 ^ 2 - γ * y 0
      else τ * (1 - y 1) * (d₃ * y 0 + d₄ * y 1) + β * h₂ * (1 - y 1) * y 1 ^ 2 - γ * y 1 := rfl

/-- Function-level unfolding of `twoPopField` for rewriting without unfolding. -/
theorem twoPopField_eq_fn (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) :
    twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ = fun y i ↦
      if i = 0 then τ * (1 - y 0) * (d₁ * y 0 + d₂ * y 1) + β * h₁ * (1 - y 0) * y 0 ^ 2 - γ * y 0
      else τ * (1 - y 1) * (d₃ * y 0 + d₄ * y 1) + β * h₂ * (1 - y 1) * y 1 ^ 2 - γ * y 1 := rfl

/-- First coordinate (`i = 0`) of `twoPopField`. -/
@[simp, grind =]
theorem twoPopField_zero (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ) :
    twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y 0 =
      τ * (1 - y 0) * (d₁ * y 0 + d₂ * y 1) + β * h₁ * (1 - y 0) * y 0 ^ 2 - γ * y 0 := rfl

/-- Second coordinate (`i = 1`) of `twoPopField`. -/
@[simp, grind =]
theorem twoPopField_one (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ) :
    twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y 1 =
      τ * (1 - y 1) * (d₃ * y 0 + d₄ * y 1) + β * h₂ * (1 - y 1) * y 1 ^ 2 - γ * y 1 := rfl

/-- The disease-free state `(0, 0)` is always an equilibrium of `twoPopField`. -/
theorem twoPopField_origin (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) :
    twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ 0 = 0 := by ext i; fin_cases i <;> simp

/-- Smoothness (`C^n`) of `twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ` for every order `n`. -/
theorem contDiff_twoPopField (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ) := by
  have h0 : ContDiff ℝ n (fun y : Fin 2 → ℝ ↦ y 0) := contDiff_finTwo_coord_zero
  have h1 : ContDiff ℝ n (fun y : Fin 2 → ℝ ↦ y 1) := contDiff_finTwo_coord_one
  refine contDiff_finTwo_of_coords ?_ ?_
  · rw [show (fun y : Fin 2 → ℝ ↦ twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y 0) = fun y ↦
        τ * (1 - y 0) * (d₁ * y 0 + d₂ * y 1) + β * h₁ * (1 - y 0) * y 0 ^ 2 - γ * y 0 from
      funext (twoPopField_zero d₁ d₂ d₃ d₄ h₁ h₂ γ β τ)]; fun_prop
  · rw [show (fun y : Fin 2 → ℝ ↦ twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y 1) = fun y ↦
        τ * (1 - y 1) * (d₃ * y 0 + d₄ * y 1) + β * h₂ * (1 - y 1) * y 1 ^ 2 - γ * y 1 from
      funext (twoPopField_one d₁ d₂ d₃ d₄ h₁ h₂ γ β τ)]; fun_prop

/-- Joint smoothness (`C^n`) of `(τ, y) ↦ twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y`. -/
theorem contDiff_twoPopField_prod (d₁ d₂ d₃ d₄ h₁ h₂ γ β : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : ℝ × (Fin 2 → ℝ) ↦ twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β p.1 p.2) := by
  have hτ : ContDiff ℝ n (fun p : ℝ × (Fin 2 → ℝ) ↦ p.1) := contDiff_fst
  have h0 : ContDiff ℝ n (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0) :=
    contDiff_finTwo_coord_zero.comp contDiff_snd
  have h1 : ContDiff ℝ n (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 1) :=
    contDiff_finTwo_coord_one.comp contDiff_snd
  refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i
  · change ContDiff ℝ n
      (fun p : ℝ × (Fin 2 → ℝ) ↦ twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β p.1 p.2 0)
    simp only [twoPopField_zero]; fun_prop
  · change ContDiff ℝ n
      (fun p : ℝ × (Fin 2 → ℝ) ↦ twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β p.1 p.2 1)
    simp only [twoPopField_one]; fun_prop

/-- Exact `2 × 2` Jacobian matrix of `twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ` at `y`. -/
@[expose] def twoPopJacobian (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then
        τ * (1 - y 0) * d₁ - τ * (d₁ * y 0 + d₂ * y 1) + β * h₁ * (2 * y 0 - 3 * y 0 ^ 2) - γ
      else τ * (1 - y 0) * d₂
    else
      if j = 0 then τ * (1 - y 1) * d₃
      else τ * (1 - y 1) * d₄ - τ * (d₃ * y 0 + d₄ * y 1) + β * h₂ * (2 * y 1 - 3 * y 1 ^ 2) - γ

/-- Definitional unfolding of `twoPopJacobian`. -/
theorem twoPopJacobian_def (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ) :
    twoPopJacobian d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then
        if j = 0 then
          τ * (1 - y 0) * d₁ - τ * (d₁ * y 0 + d₂ * y 1) + β * h₁ * (2 * y 0 - 3 * y 0 ^ 2) - γ
        else τ * (1 - y 0) * d₂
      else
        if j = 0 then τ * (1 - y 1) * d₃
        else
          τ * (1 - y 1) * d₄ - τ * (d₃ * y 0 + d₄ * y 1) + β * h₂ * (2 * y 1 - 3 * y 1 ^ 2) - γ :=
  rfl

/-- Entrywise evaluation of `twoPopJacobian`. -/
@[simp, grind =]
theorem twoPopJacobian_apply (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ) (i j : Fin 2) :
    twoPopJacobian d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y i j =
      if i = 0 then
        if j = 0 then
          τ * (1 - y 0) * d₁ - τ * (d₁ * y 0 + d₂ * y 1) + β * h₁ * (2 * y 0 - 3 * y 0 ^ 2) - γ
        else τ * (1 - y 0) * d₂
      else
        if j = 0 then τ * (1 - y 1) * d₃
        else
          τ * (1 - y 1) * d₄ - τ * (d₃ * y 0 + d₄ * y 1) + β * h₂ * (2 * y 1 - 3 * y 1 ^ 2) - γ :=
  rfl

private lemma hasFDerivAt_twoPop_component {uFn vFn : (Fin 2 → ℝ) → ℝ}
    {u' v' : (Fin 2 → ℝ) →L[ℝ] ℝ} {y : Fin 2 → ℝ}
    (hu : HasFDerivAt uFn u' y) (hv : HasFDerivAt vFn v' y) (α₁ α₂ η γ β τ : ℝ) :
    HasFDerivAt
      (fun z ↦ τ * (1 - uFn z) * (α₁ * uFn z + α₂ * vFn z) +
        β * η * (1 - uFn z) * uFn z ^ 2 - γ * uFn z)
      ((τ * (1 - uFn y) * α₁ - τ * (α₁ * uFn y + α₂ * vFn y) +
        β * η * (2 * uFn y - 3 * uFn y ^ 2) - γ) • u' +
       (τ * (1 - uFn y) * α₂) • v') y := by
  have h1u : HasFDerivAt (fun z ↦ 1 - uFn z) (-u') y := hu.const_sub 1
  have hlin : HasFDerivAt (fun z ↦ α₁ * uFn z + α₂ * vFn z) (α₁ • u' + α₂ • v') y :=
    (hu.const_mul α₁).fun_add (hv.const_mul α₂)
  have husq : HasFDerivAt (fun z ↦ uFn z ^ 2) (uFn y • u' + uFn y • u') y := by
    simpa only [sq] using hu.fun_mul hu
  refine ((((h1u.const_mul τ).fun_mul hlin).fun_add ((h1u.const_mul (β * η)).fun_mul husq)).fun_sub
    (hu.const_mul γ)).congr_fderiv ?_
  ext w; simp only [add_apply, sub_apply, smul_apply, neg_apply, smul_eq_mul]; ring

/-- Exact Fréchet derivative of `twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ` at any `y : Fin 2 → ℝ`. -/
theorem hasFDerivAt_twoPopField (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ) :
    HasFDerivAt (twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ)
      (twoPopJacobian d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y).mulVecLin.toContinuousLinearMap y := by
  have p₀ := hasFDerivAt_finTwo_coord_zero y; have p₁ := hasFDerivAt_finTwo_coord_one y
  refine hasFDerivAt_finTwo_matrix (twoPopJacobian d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y) ?_ ?_
  · refine (hasFDerivAt_twoPop_component p₀ p₁ d₁ d₂ h₁ γ β τ).congr_fderiv ?_
    ext w; simp only [twoPopJacobian_apply, ↓reduceIte, one_ne_zero, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
  · rw [show (fun z : Fin 2 → ℝ ↦ twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ z 1) =
        fun z ↦ τ * (1 - z 1) * (d₄ * z 1 + d₃ * z 0) + β * h₂ * (1 - z 1) * z 1 ^ 2 -
          γ * z 1 by ext z; simp only [twoPopField_one]; ring]
    refine (hasFDerivAt_twoPop_component p₁ p₀ d₄ d₃ h₂ γ β τ).congr_fderiv ?_
    ext w; simp only [twoPopJacobian_apply, one_ne_zero, ↓reduceIte, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]; ring

/-- Symmetrically coupled two-population SIS vector field (`d₄ = d₁`, `d₃ = d₂`, `h₂ = h₁`). -/
@[expose] def symmTwoPopField (d₁ d₂ h₁ γ β τ : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  twoPopField d₁ d₂ d₂ d₁ h₁ h₁ γ β τ y

/-- Definitional unfolding of `symmTwoPopField`. -/
theorem symmTwoPopField_def (d₁ d₂ h₁ γ β τ : ℝ) (y : Fin 2 → ℝ) :
    symmTwoPopField d₁ d₂ h₁ γ β τ y = twoPopField d₁ d₂ d₂ d₁ h₁ h₁ γ β τ y := rfl

/-- Function-level identity relating `symmTwoPopField` and `twoPopField`. -/
theorem symmTwoPopField_eq_twoPopField (d₁ d₂ h₁ γ β τ : ℝ) :
    symmTwoPopField d₁ d₂ h₁ γ β τ = twoPopField d₁ d₂ d₂ d₁ h₁ h₁ γ β τ := rfl

/-- Evaluation of `symmTwoPopField`. -/
@[simp, grind =]
theorem symmTwoPopField_apply (d₁ d₂ h₁ γ β τ : ℝ) (y : Fin 2 → ℝ) :
    symmTwoPopField d₁ d₂ h₁ γ β τ y = twoPopField d₁ d₂ d₂ d₁ h₁ h₁ γ β τ y := rfl

/-- Polynomial normal form of `symmTwoPopField` with coefficients
`C₁ = τ d₁ - γ`, `C₁' = τ d₂`, `C₂ = -τ d₁ + β h₁`, `C₂' = -τ d₂`, `C₃ = -β h₁`. -/
theorem symmTwoPopField_poly_eq (d₁ d₂ h₁ γ β τ : ℝ) (y : Fin 2 → ℝ) :
    let C₁ := τ * d₁ - γ; let C₁' := τ * d₂
    let C₂ := -τ * d₁ + β * h₁; let C₂' := -τ * d₂; let C₃ := -β * h₁
    symmTwoPopField d₁ d₂ h₁ γ β τ y = fun i ↦
      if i = 0 then C₁ * y 0 + C₁' * y 1 + C₂ * y 0 ^ 2 + C₂' * y 0 * y 1 + C₃ * y 0 ^ 3
      else C₁ * y 1 + C₁' * y 0 + C₂ * y 1 ^ 2 + C₂' * y 1 * y 0 + C₃ * y 1 ^ 3 := by
  ext i; fin_cases i
  · change symmTwoPopField d₁ d₂ h₁ γ β τ y 0 = (τ * d₁ - γ) * y 0 + τ * d₂ * y 1 +
      (-τ * d₁ + β * h₁) * y 0 ^ 2 + -τ * d₂ * y 0 * y 1 + -β * h₁ * y 0 ^ 3
    simp only [symmTwoPopField_apply, twoPopField_zero]; ring
  · change symmTwoPopField d₁ d₂ h₁ γ β τ y 1 = (τ * d₁ - γ) * y 1 + τ * d₂ * y 0 +
      (-τ * d₁ + β * h₁) * y 1 ^ 2 + -τ * d₂ * y 1 * y 0 + -β * h₁ * y 1 ^ 3
    simp only [symmTwoPopField_apply, twoPopField_one]; ring

/-- `ℤ₂`-equivariance of `symmTwoPopField` under swapping the two population coordinates. -/
theorem symmTwoPopField_swap (d₁ d₂ h₁ γ β τ : ℝ) (y : Fin 2 → ℝ) :
    symmTwoPopField d₁ d₂ h₁ γ β τ (fun i ↦ if i = 0 then y 1 else y 0) =
      fun i ↦ if i = 0 then symmTwoPopField d₁ d₂ h₁ γ β τ y 1 else
        symmTwoPopField d₁ d₂ h₁ γ β τ y 0 := by
  ext i; fin_cases i
  · change twoPopField d₁ d₂ d₂ d₁ h₁ h₁ γ β τ (fun i ↦ if i = 0 then y 1 else y 0) 0 =
      twoPopField d₁ d₂ d₂ d₁ h₁ h₁ γ β τ y 1
    simp only [twoPopField_zero, twoPopField_one, ↓reduceIte, one_ne_zero]; ring
  · change twoPopField d₁ d₂ d₂ d₁ h₁ h₁ γ β τ (fun i ↦ if i = 0 then y 1 else y 0) 1 =
      twoPopField d₁ d₂ d₂ d₁ h₁ h₁ γ β τ y 0
    simp only [twoPopField_zero, twoPopField_one, ↓reduceIte, one_ne_zero]; ring

/-- Positive invariance of the synchrony diagonal `{y : Fin 2 → ℝ | y 0 = y 1}` under
`symmTwoPopField`. -/
theorem symmTwoPopField_diag_invariant (d₁ d₂ h₁ γ β τ : ℝ) :
    ODE.IsPositivelyInvariant (symmTwoPopField d₁ d₂ h₁ γ β τ) {y : Fin 2 → ℝ | y 0 = y 1} :=
  isPositivelyInvariant_finTwo_diag
    ((contDiff_twoPopField d₁ d₂ d₂ d₁ h₁ h₁ γ β τ 1).contDiffOn.locallyLipschitzOn convex_univ)
    (symmTwoPopField_swap d₁ d₂ h₁ γ β τ)

/-- Restriction of `symmTwoPopField` to the synchrony diagonal `fun _ ↦ y` reduces coordinatewise
to the single-population cubic vector field `cubicField (τ * (d₁ + d₂)) (β * h₁) γ y`. -/
theorem symmTwoPopField_diag (d₁ d₂ h₁ γ β τ y : ℝ) (i : Fin 2) :
    symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ y) i =
      cubicField (τ * (d₁ + d₂)) (β * h₁) γ y := by
  fin_cases i <;> simp [cubicField_apply] <;> ring

/-- Characterization of symmetric equilibria `(y, y)` via the reduced scalar cubic field. -/
theorem symmTwoPopField_diag_eq_zero_iff (d₁ d₂ h₁ γ β τ y : ℝ) :
    symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ y) = 0 ↔
      cubicField (τ * (d₁ + d₂)) (β * h₁) γ y = 0 := by
  refine ⟨fun h ↦ by simpa [symmTwoPopField_diag] using congrFun h 0, fun h ↦ ?_⟩
  ext i; rw [symmTwoPopField_diag, h]; rfl

/-- Parallel eigenvalue `λ^∥(y)` of the linearization of `symmTwoPopField` at `(y, y) ∈ Δ`
associated with eigenvector `(1, 1)^T`. -/
@[expose] def symmParEigenval (d₁ d₂ h₁ γ β τ y : ℝ) : ℝ :=
  (τ * (d₁ + d₂) - γ) + 2 * (β * h₁ - τ * (d₁ + d₂)) * y - 3 * β * h₁ * y ^ 2

/-- Definitional unfolding of `symmParEigenval`. -/
theorem symmParEigenval_def (d₁ d₂ h₁ γ β τ y : ℝ) : symmParEigenval d₁ d₂ h₁ γ β τ y =
    (τ * (d₁ + d₂) - γ) + 2 * (β * h₁ - τ * (d₁ + d₂)) * y - 3 * β * h₁ * y ^ 2 := rfl

/-- Evaluation of `symmParEigenval`. -/
@[simp, grind =]
theorem symmParEigenval_apply (d₁ d₂ h₁ γ β τ y : ℝ) : symmParEigenval d₁ d₂ h₁ γ β τ y =
    (τ * (d₁ + d₂) - γ) + 2 * (β * h₁ - τ * (d₁ + d₂)) * y - 3 * β * h₁ * y ^ 2 := rfl

/-- Transverse eigenvalue `λ^⊥(y)` of the linearization of `symmTwoPopField` at `(y, y) ∈ Δ`
associated with eigenvector `(1, -1)^T`. -/
@[expose] def symmTransEigenval (d₁ d₂ h₁ γ β τ y : ℝ) : ℝ :=
  τ * (d₁ - d₂) - γ + 2 * (β * h₁ - τ * d₁) * y - 3 * β * h₁ * y ^ 2

/-- Definitional unfolding of `symmTransEigenval`. -/
theorem symmTransEigenval_def (d₁ d₂ h₁ γ β τ y : ℝ) : symmTransEigenval d₁ d₂ h₁ γ β τ y =
    τ * (d₁ - d₂) - γ + 2 * (β * h₁ - τ * d₁) * y - 3 * β * h₁ * y ^ 2 := rfl

/-- Evaluation of `symmTransEigenval`. -/
@[simp, grind =]
theorem symmTransEigenval_apply (d₁ d₂ h₁ γ β τ y : ℝ) : symmTransEigenval d₁ d₂ h₁ γ β τ y =
    τ * (d₁ - d₂) - γ + 2 * (β * h₁ - τ * d₁) * y - 3 * β * h₁ * y ^ 2 := rfl

/-- The parallel eigenvalue `symmParEigenval` equals the spatial derivative of the reduced
diagonal cubic field. -/
theorem symmParEigenval_eq_deriv_cubicField (d₁ d₂ h₁ γ β τ y : ℝ) :
    symmParEigenval d₁ d₂ h₁ γ β τ y = deriv (cubicField (τ * (d₁ + d₂)) (β * h₁) γ) y := by
  rw [deriv_cubicField, symmParEigenval_apply]; ring

/-- Symmetric `2 × 2` Jacobian `[[a, b], [b, a]]` of `symmTwoPopField` along the diagonal
`(y, y)`, together with `a + b = symmParEigenval` and `a - b = symmTransEigenval`. -/
theorem hasFDerivAt_symmTwoPopField_diag (d₁ d₂ h₁ γ β τ y : ℝ) :
    let a := τ * (1 - y) * d₁ - τ * (d₁ + d₂) * y + β * h₁ * (2 * y - 3 * y ^ 2) - γ
    let b := τ * (1 - y) * d₂
    HasFDerivAt (symmTwoPopField d₁ d₂ h₁ γ β τ)
      (Matrix.of fun i j : Fin 2 ↦ if i = j then a else b).mulVecLin.toContinuousLinearMap
      (fun _ ↦ y) ∧
    a + b = symmParEigenval d₁ d₂ h₁ γ β τ y ∧ a - b = symmTransEigenval d₁ d₂ h₁ γ β τ y := by
  intro a b
  have hjac : twoPopJacobian d₁ d₂ d₂ d₁ h₁ h₁ γ β τ (fun _ ↦ y) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then a else b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b] <;> ring
  refine ⟨hjac ▸ hasFDerivAt_twoPopField d₁ d₂ d₂ d₁ h₁ h₁ γ β τ (fun _ ↦ y), ?_, ?_⟩
  · simp only [a, b, symmParEigenval_apply]; ring
  · simp only [a, b, symmTransEigenval_apply]; ring

/-- Exact difference `λ^∥(y) - λ^⊥(y) = 2 τ d₂ (1 - y)` along the synchrony diagonal. -/
theorem symmParEigenval_sub_symmTransEigenval (d₁ d₂ h₁ γ β τ y : ℝ) :
    symmParEigenval d₁ d₂ h₁ γ β τ y - symmTransEigenval d₁ d₂ h₁ γ β τ y =
      2 * τ * d₂ * (1 - y) := by
  simp only [symmParEigenval_apply, symmTransEigenval_apply]; ring

/-- For `0 ≤ τ`, `0 ≤ d₂`, and `y ≤ 1`, the transverse eigenvalue is dominated by the parallel
eigenvalue: `λ^⊥(y) ≤ λ^∥(y)`. -/
theorem symmTransEigenval_le_symmParEigenval (d₁ d₂ h₁ γ β τ y : ℝ)
    (hτ : 0 ≤ τ) (hd₂ : 0 ≤ d₂) (hy : y ≤ 1) :
    symmTransEigenval d₁ d₂ h₁ γ β τ y ≤ symmParEigenval d₁ d₂ h₁ γ β τ y := by
  have hsub := symmParEigenval_sub_symmTransEigenval d₁ d₂ h₁ γ β τ y
  have hnonneg : 0 ≤ 2 * τ * d₂ * (1 - y) := by positivity
  linarith

/-- Any symmetric equilibrium `(y, y)` with `y ≤ 1`, `0 ≤ τ`, `0 ≤ d₂`, and strictly negative
parallel eigenvalue `λ^∥(y) < 0` is locally asymptotically stable in 2D. -/
theorem symmTwoPopField_diag_isLocallyAsymptoticallyStable_of_par_neg
    (d₁ d₂ h₁ γ β τ y : ℝ) (heq : symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ y) = 0)
    (hτ : 0 ≤ τ) (hd₂ : 0 ≤ d₂) (hy : y ≤ 1)
    (hPar : symmParEigenval d₁ d₂ h₁ γ β τ y < 0) :
    ODE.IsLocallyAsymptoticallyStable (symmTwoPopField d₁ d₂ h₁ γ β τ) (fun _ ↦ y) := by
  obtain ⟨hf', hab, hsub⟩ := hasFDerivAt_symmTwoPopField_diag d₁ d₂ h₁ γ β τ y
  have hTrans :=
    lt_of_le_of_lt (symmTransEigenval_le_symmParEigenval d₁ d₂ h₁ γ β τ y hτ hd₂ hy) hPar
  exact planar_symm_isLocallyAsymptoticallyStable heq hf' (hab ▸ hPar) (hsub ▸ hTrans)

/-- Any symmetric equilibrium `(y, y)` with strictly positive parallel eigenvalue `0 < λ^∥(y)` is
not Lyapunov stable in 2D. -/
theorem symmTwoPopField_diag_not_isLyapunovStable_of_par_pos
    (d₁ d₂ h₁ γ β τ y : ℝ) (heq : symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ y) = 0)
    (hPar : 0 < symmParEigenval d₁ d₂ h₁ γ β τ y) :
    ¬ ODE.IsLyapunovStable (symmTwoPopField d₁ d₂ h₁ γ β τ) (fun _ ↦ y) := by
  obtain ⟨hf', hab, _⟩ := hasFDerivAt_symmTwoPopField_diag d₁ d₂ h₁ γ β τ y
  exact planar_symm_not_isLyapunovStable heq
    (contDiff_twoPopField d₁ d₂ d₂ d₁ h₁ h₁ γ β τ 1).contDiffAt hf' (Or.inl (hab ▸ hPar))

/-- Any symmetric equilibrium `(y, y)` with strictly positive parallel eigenvalue `0 < λ^∥(y)` is
not locally asymptotically stable in 2D. -/
theorem symmTwoPopField_diag_not_isLocallyAsymptoticallyStable_of_par_pos
    (d₁ d₂ h₁ γ β τ y : ℝ) (heq : symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ y) = 0)
    (hPar : 0 < symmParEigenval d₁ d₂ h₁ γ β τ y) :
    ¬ ODE.IsLocallyAsymptoticallyStable (symmTwoPopField d₁ d₂ h₁ γ β τ) (fun _ ↦ y) :=
  fun h ↦ symmTwoPopField_diag_not_isLyapunovStable_of_par_pos d₁ d₂ h₁ γ β τ y heq hPar
    h.isLyapunovStable

end TwoPopFieldAndSymmetry

/-! ### 2. Symmetric Diagonal Bifurcations -/

section SymmetricDiagonalBifurcation

/-- Parameterization `τ(y) = γ / ((d₁ + d₂) * (1 - y)) - (β * h₁ / (d₁ + d₂)) * y` of the
nontrivial symmetric steady-state branch in `Δ`. -/
@[expose] noncomputable def symmBranchTau (d₁ d₂ h₁ γ β y : ℝ) : ℝ :=
  γ / ((d₁ + d₂) * (1 - y)) - β * h₁ / (d₁ + d₂) * y

/-- Definitional unfolding of `symmBranchTau`. -/
theorem symmBranchTau_def (d₁ d₂ h₁ γ β y : ℝ) :
    symmBranchTau d₁ d₂ h₁ γ β y = γ / ((d₁ + d₂) * (1 - y)) - β * h₁ / (d₁ + d₂) * y := rfl

/-- Evaluation of `symmBranchTau`. -/
@[simp, grind =]
theorem symmBranchTau_apply (d₁ d₂ h₁ γ β y : ℝ) :
    symmBranchTau d₁ d₂ h₁ γ β y = γ / ((d₁ + d₂) * (1 - y)) - β * h₁ / (d₁ + d₂) * y := rfl

/-- Relation `symmBranchTau d₁ d₂ h₁ γ β y = cubicBranchParam (β * h₁) γ y / (d₁ + d₂)` to the
one-population cubic branch parameterization. -/
theorem symmBranchTau_eq_cubicBranchParam_div (d₁ d₂ h₁ γ β y : ℝ) :
    symmBranchTau d₁ d₂ h₁ γ β y = cubicBranchParam (β * h₁) γ y / (d₁ + d₂) := by
  simp only [symmBranchTau_apply, cubicBranchParam_apply, sub_div, div_div,
    mul_comm (1 - y) (d₁ + d₂), mul_div_right_comm]

/-- Value of `symmBranchTau` at the disease-free state `y = 0`. -/
theorem symmBranchTau_zero (d₁ d₂ h₁ γ β : ℝ) :
    symmBranchTau d₁ d₂ h₁ γ β 0 = γ / (d₁ + d₂) := by simp

/-- Characterization of symmetric equilibria `(y, y)` away from `y = 1` when `d₁ + d₂ ≠ 0`. -/
theorem symmTwoPopField_diag_eq_zero_iff_of_ne_one (d₁ d₂ h₁ γ β τ y : ℝ)
    (hd : d₁ + d₂ ≠ 0) (hy : y ≠ 1) :
    symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ y) = 0 ↔
      y = 0 ∨ τ = symmBranchTau d₁ d₂ h₁ γ β y := by
  rw [symmTwoPopField_diag_eq_zero_iff, cubicField_eq_zero_iff_of_ne_one _ _ _ y hy,
    symmBranchTau_eq_cubicBranchParam_div, eq_div_iff hd]

private lemma transcritical_diag_branch (d₁ d₂ h₁ γ β : ℝ)
    (hd : d₁ + d₂ ≠ 0) (hβh : β * h₁ ≠ γ) :
    let τ₀ := γ / (d₁ + d₂)
    Bifurcation.IsBifurcationPoint
      (fun p : ℝ × (Fin 2 → ℝ) ↦ symmTwoPopField d₁ d₂ h₁ γ β p.1 p.2) τ₀ ∧
    Bifurcation.IsBifurcationPoint
      (fun p : ℝ × ℝ ↦ symmTwoPopField d₁ d₂ h₁ γ β p.1 (fun _ ↦ p.2) 0) τ₀ ∧
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ yBranch : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) yBranch (Ioo (τ₀ - η) (τ₀ + η)) ∧ yBranch τ₀ = 0 ∧
      (∀ τ ∈ Ioo (τ₀ - η) (τ₀ + η), yBranch τ ∈ Ioo (-ε) ε) ∧
      (∀ τ ∈ Ioo (τ₀ - η) (τ₀ + η), τ ≠ τ₀ → yBranch τ ≠ 0) ∧
      (∀ τ ∈ Ioo (τ₀ - η) (τ₀ + η), symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ yBranch τ) = 0) ∧
      (∀ τ ∈ Ioo (τ₀ - η) (τ₀ + η), ∀ y ∈ Ioo (-ε) ε,
        symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ y) = 0 ↔ y = 0 ∨ y = yBranch τ) ∧
      deriv yBranch τ₀ = (d₁ + d₂) / (γ - β * h₁) ∧
      (∀ τ ∈ Ioo (τ₀ - η) (τ₀ + η), τ ≠ τ₀ →
        symmParEigenval d₁ d₂ h₁ γ β τ 0 *
          symmParEigenval d₁ d₂ h₁ γ β τ (yBranch τ) < 0) := by
  intro τ₀
  obtain ⟨_, ε, hε, ηC, hηC, yC, hyC, hyC0, hyC_mem, hyC_ne, hyC_zero, hyC_iff, hdyC, hstab⟩ :=
    prop_two_simplices_transcritical (β * h₁) γ hβh
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = d₁ + d₂ := ⟨_, rfl⟩
  have hd' : d ≠ 0 := hd_def ▸ hd; have hd_abs_pos : 0 < |d| := abs_pos.mpr hd'
  set η : ℝ := ηC / |d|; have hη : 0 < η := div_pos hηC hd_abs_pos
  set yBranch : ℝ → ℝ := fun τ ↦ yC (τ * d)
  have hτ₀d : τ₀ * d = γ := hd_def ▸ div_mul_cancel₀ γ hd
  have hmap : ∀ τ ∈ Ioo (τ₀ - η) (τ₀ + η), τ * d ∈ Ioo (γ - ηC) (γ + ηC) := fun τ hτ ↦ by
    have habs : |τ - τ₀| < η := abs_lt.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hmul_abs : |τ * d - γ| < ηC := by
      calc |τ * d - γ| = |(τ - τ₀) * d| := by rw [← hτ₀d]; ring_nf
        _ = |τ - τ₀| * |d| := abs_mul _ _
        _ < η * |d| := mul_lt_mul_of_pos_right habs hd_abs_pos
        _ = ηC := div_mul_cancel₀ ηC hd_abs_pos.ne'
    exact ⟨by linarith [(abs_lt.mp hmul_abs).1], by linarith [(abs_lt.mp hmul_abs).2]⟩
  have hyB_cont : ContDiffOn ℝ (⊤ : ℕ∞) yBranch (Ioo (τ₀ - η) (τ₀ + η)) :=
    hyC.comp (contDiff_id.mul contDiff_const).contDiffOn hmap
  have hyB0 : yBranch τ₀ = 0 := by change yC (τ₀ * d) = 0; rw [hτ₀d, hyC0]
  have hyB_zero : ∀ τ ∈ Ioo (τ₀ - η) (τ₀ + η),
      symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ yBranch τ) = 0 := fun τ hτ ↦ by
    rw [symmTwoPopField_diag_eq_zero_iff, ← hd_def]; exact hyC_zero (τ * d) (hmap τ hτ)
  have hyB_ne : ∀ τ ∈ Ioo (τ₀ - η) (τ₀ + η), τ ≠ τ₀ → yBranch τ ≠ 0 := fun τ hτ hne ↦
    hyC_ne (τ * d) (hmap τ hτ) fun h ↦ hne (mul_right_cancel₀ hd' (h.trans hτ₀d.symm))
  have hdyB : deriv yBranch τ₀ = (d₁ + d₂) / (γ - β * h₁) := by
    have hyC_diff : HasDerivAt yC (deriv yC γ) (τ₀ * d) := by
      rw [hτ₀d]
      exact ((hyC.contDiffAt (isOpen_Ioo.mem_nhds
        ⟨by linarith, by linarith⟩)).differentiableAt (by simp)).hasDerivAt
    have hcomp := hyC_diff.comp τ₀ ((hasDerivAt_id τ₀).mul_const d)
    change HasDerivAt yBranch (deriv yC γ * (1 * d)) τ₀ at hcomp
    rw [hcomp.deriv, hdyC, ← hd_def]; ring
  have hIoo_nhds : Ioo (τ₀ - η) (τ₀ + η) ∈ 𝓝 τ₀ :=
    Ioo_mem_nhds (sub_lt_self τ₀ hη) (lt_add_of_pos_right τ₀ hη)
  have hadd_cont : ContinuousAt (fun s : ℝ ↦ τ₀ + s) 0 := continuousAt_const.add continuousAt_id
  have hshift_cont : ContinuousAt (fun s : ℝ ↦ yBranch (τ₀ + s)) 0 :=
    (by simpa only [add_zero] using hyB_cont.continuousOn.continuousAt hIoo_nhds :
      ContinuousAt yBranch (τ₀ + 0)).comp hadd_cont
  have hpre : (fun s : ℝ ↦ τ₀ + s) ⁻¹' Ioo (τ₀ - η) (τ₀ + η) ∈ 𝓝 (0 : ℝ) :=
    hadd_cont.preimage_mem_nhds (by simpa only [add_zero] using hIoo_nhds)
  have hshift_mem : ∀ᶠ s in 𝓝[≠] (0 : ℝ), τ₀ + s ∈ Ioo (τ₀ - η) (τ₀ + η) ∧ τ₀ + s ≠ τ₀ := by
    filter_upwards [nhdsWithin_le_nhds hpre, self_mem_nhdsWithin] with s hs hs0
    exact ⟨hs, fun h ↦ hs0 (add_left_cancel (h.trans (add_zero τ₀).symm))⟩
  refine ⟨Bifurcation.IsBifurcationPoint.of_real_curve
      (twoPopField_origin d₁ d₂ d₂ d₁ h₁ h₁ γ β τ₀) hadd_cont
      (continuousAt_pi.mpr fun _ ↦ hshift_cont) (add_zero τ₀) (by simp [hyB0]; rfl) ?_,
    Bifurcation.IsBifurcationPoint.of_real_curve
      (by rw [symmTwoPopField_diag, cubicField_zero]) hadd_cont hshift_cont (add_zero τ₀)
      (by simp [hyB0]) ?_,
    ε, hε, η, hη, yBranch, hyB_cont, hyB0, fun τ hτ ↦ hyC_mem (τ * d) (hmap τ hτ), hyB_ne,
    hyB_zero, fun τ hτ y hy ↦ ?_, hdyB, fun τ hτ hne ↦ ?_⟩
  · filter_upwards [hshift_mem] with s ⟨hs, hs_ne⟩
    exact ⟨hyB_zero (τ₀ + s) hs, fun h0 ↦ hyB_ne (τ₀ + s) hs hs_ne (congrFun h0 0)⟩
  · filter_upwards [hshift_mem] with s ⟨hs, hs_ne⟩
    exact ⟨congrFun (hyB_zero (τ₀ + s) hs) 0, hyB_ne (τ₀ + s) hs hs_ne⟩
  · rw [symmTwoPopField_diag_eq_zero_iff, ← hd_def]; exact hyC_iff (τ * d) (hmap τ hτ) y hy
  · rw [symmParEigenval_eq_deriv_cubicField, symmParEigenval_eq_deriv_cubicField, ← hd_def]
    exact hstab (τ * d) (hmap τ hτ) fun h ↦ hne (mul_right_cancel₀ hd' (h.trans hτ₀d.symm))

/-- Classification of the symmetric diagonal dynamics and bifurcations in two symmetrically
coupled populations:
1. Transcritical bifurcation of the disease-free equilibrium `(0, 0)` along `Δ` at
   `τ = γ / (d₁ + d₂)` whenever `d₁ + d₂ ≠ 0` and `β * h₁ ≠ γ`.
2. Forward regime (`β * h₁ < γ`): `(0, 0)` is locally asymptotically stable in 2D for
   `0 ≤ τ < γ / (d₁ + d₂)` with no positive symmetric steady states in `[0, 1)`, and unstable for
   `τ > γ / (d₁ + d₂)` with a unique endemic symmetric steady state `(y_*, y_*)` in `(0, 1)`, which
   is locally asymptotically stable in 2D.
3. Backward bistable regime (`0 < γ < β * h₁`): fold point `y_* = 1 - sqrt(γ / (β * h₁))` at
   `τ_* = (2 * sqrt(γ * (β * h₁)) - β * h₁) / (d₁ + d₂) < γ / (d₁ + d₂)`, 2D instability along
   the entire lower branch `y ∈ (0, y_*)`, 2D local asymptotic stability along the upper branch
   `y ∈ (y_*, 1)` for `symmBranchTau ... y ≥ 0`, and coexistence of locally asymptotically stable
   `(0, 0)`, unstable `(y_low, y_low)`, and locally asymptotically stable `(y_high, y_high)` in 2D
   for `τ ∈ (max 0 τ_*, γ / (d₁ + d₂))`. -/
theorem theo_symm_diagonal_bifurcation (d₁ d₂ h₁ γ β : ℝ) :
    (d₁ + d₂ ≠ 0 → β * h₁ ≠ γ →
      let τ₀ := γ / (d₁ + d₂)
      Bifurcation.IsBifurcationPoint
        (fun p : ℝ × (Fin 2 → ℝ) ↦ symmTwoPopField d₁ d₂ h₁ γ β p.1 p.2) τ₀ ∧
      Bifurcation.IsBifurcationPoint
        (fun p : ℝ × ℝ ↦ symmTwoPopField d₁ d₂ h₁ γ β p.1 (fun _ ↦ p.2) 0) τ₀ ∧
      ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ yBranch : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) yBranch (Ioo (τ₀ - η) (τ₀ + η)) ∧ yBranch τ₀ = 0 ∧
        (∀ τ ∈ Ioo (τ₀ - η) (τ₀ + η), yBranch τ ∈ Ioo (-ε) ε) ∧
        (∀ τ ∈ Ioo (τ₀ - η) (τ₀ + η), τ ≠ τ₀ → yBranch τ ≠ 0) ∧
        (∀ τ ∈ Ioo (τ₀ - η) (τ₀ + η), symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ yBranch τ) = 0) ∧
        (∀ τ ∈ Ioo (τ₀ - η) (τ₀ + η), ∀ y ∈ Ioo (-ε) ε,
          symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ y) = 0 ↔ y = 0 ∨ y = yBranch τ) ∧
        deriv yBranch τ₀ = (d₁ + d₂) / (γ - β * h₁) ∧
        (∀ τ ∈ Ioo (τ₀ - η) (τ₀ + η), τ ≠ τ₀ →
          symmParEigenval d₁ d₂ h₁ γ β τ 0 * symmParEigenval d₁ d₂ h₁ γ β τ (yBranch τ) < 0)) ∧
    (0 < γ → 0 < d₁ + d₂ → 0 ≤ d₂ → β * h₁ < γ →
      (∀ τ ∈ Ico (0 : ℝ) (γ / (d₁ + d₂)),
        ODE.IsLocallyAsymptoticallyStable (symmTwoPopField d₁ d₂ h₁ γ β τ) 0 ∧
        ∀ y ∈ Ico (0 : ℝ) 1, symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ y) = 0 → y = 0) ∧
      (∀ τ > γ / (d₁ + d₂),
        ¬ ODE.IsLyapunovStable (symmTwoPopField d₁ d₂ h₁ γ β τ) 0 ∧
        ∃! yStar ∈ Ioo (0 : ℝ) 1, symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ yStar) = 0 ∧
          ODE.IsLocallyAsymptoticallyStable (symmTwoPopField d₁ d₂ h₁ γ β τ) (fun _ ↦ yStar))) ∧
    (0 < γ → γ < β * h₁ → 0 < d₁ + d₂ → 0 ≤ d₂ →
      let yStar := 1 - Real.sqrt (γ / (β * h₁))
      let τStar := (2 * Real.sqrt (γ * (β * h₁)) - β * h₁) / (d₁ + d₂)
      yStar ∈ Ioo (0 : ℝ) 1 ∧ τStar < γ / (d₁ + d₂) ∧
      symmTwoPopField d₁ d₂ h₁ γ β τStar (fun _ ↦ yStar) = 0 ∧
      (∀ y ∈ Ioo (0 : ℝ) yStar,
        symmTwoPopField d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y) (fun _ ↦ y) = 0 ∧
        ¬ ODE.IsLyapunovStable (symmTwoPopField d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y))
          (fun _ ↦ y)) ∧
      (∀ y ∈ Ioo yStar 1,
        symmTwoPopField d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y) (fun _ ↦ y) = 0 ∧
        (0 ≤ symmBranchTau d₁ d₂ h₁ γ β y →
          ODE.IsLocallyAsymptoticallyStable
            (symmTwoPopField d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y)) (fun _ ↦ y))) ∧
      ∀ τ ∈ Ioo (max 0 τStar) (γ / (d₁ + d₂)),
        ∃ yLow ∈ Ioo (0 : ℝ) yStar, ∃ yHigh ∈ Ioo yStar 1,
          {y ∈ Ico (0 : ℝ) 1 | symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ y) = 0} =
            {0, yLow, yHigh} ∧
          ODE.IsLocallyAsymptoticallyStable (symmTwoPopField d₁ d₂ h₁ γ β τ) 0 ∧
          ¬ ODE.IsLyapunovStable (symmTwoPopField d₁ d₂ h₁ γ β τ) (fun _ ↦ yLow) ∧
          ODE.IsLocallyAsymptoticallyStable (symmTwoPopField d₁ d₂ h₁ γ β τ) (fun _ ↦ yHigh)) := by
  refine ⟨transcritical_diag_branch d₁ d₂ h₁ γ β, ?_, ?_⟩
  · intro hγ hd hd₂ hβh
    obtain ⟨hd_pos, hlt, hgt⟩ := prop_two_simplices_forward (β * h₁) γ hγ hβh
    refine ⟨?_, ?_⟩
    · intro τ hτ
      obtain ⟨hno, hd0⟩ := hlt (τ * (d₁ + d₂)) ((lt_div_iff₀ hd).mp hτ.2)
      rw [← symmParEigenval_eq_deriv_cubicField] at hd0
      refine ⟨symmTwoPopField_diag_isLocallyAsymptoticallyStable_of_par_neg d₁ d₂ h₁ γ β τ 0
          (twoPopField_origin d₁ d₂ d₂ d₁ h₁ h₁ γ β τ) hτ.1 hd₂ zero_le_one hd0, fun y hy heq ↦ ?_⟩
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · rfl
      · exact absurd ((symmTwoPopField_diag_eq_zero_iff d₁ d₂ h₁ γ β τ y).mp heq)
          (hno y ⟨hy_pos, hy.2⟩)
    · intro τ hτ
      have hτ_pos : 0 < τ := lt_trans (div_pos hγ hd) hτ
      obtain ⟨hd0, yStar, ⟨hyStar_Ioo, hyStar_eq, hyStar_stab⟩, hyStar_uniq⟩ :=
        hgt (τ * (d₁ + d₂)) ((div_lt_iff₀ hd).mp hτ)
      rw [← symmParEigenval_eq_deriv_cubicField] at hd0 hyStar_stab
      have hdiagStar := (symmTwoPopField_diag_eq_zero_iff d₁ d₂ h₁ γ β τ yStar).mpr hyStar_eq
      refine ⟨symmTwoPopField_diag_not_isLyapunovStable_of_par_pos d₁ d₂ h₁ γ β τ 0
          (twoPopField_origin d₁ d₂ d₂ d₁ h₁ h₁ γ β τ) hd0, yStar,
        ⟨hyStar_Ioo, hdiagStar, symmTwoPopField_diag_isLocallyAsymptoticallyStable_of_par_neg
          d₁ d₂ h₁ γ β τ yStar hdiagStar hτ_pos.le hd₂ hyStar_Ioo.2.le hyStar_stab⟩,
        fun y' ⟨hy'_Ioo, hy'_eq, _⟩ ↦ ?_⟩
      have hy'_cubic := (symmTwoPopField_diag_eq_zero_iff d₁ d₂ h₁ γ β τ y').mp hy'_eq
      refine hyStar_uniq y' ⟨hy'_Ioo, hy'_cubic, ?_⟩
      rcases (cubicField_eq_zero_iff_of_ne_one _ _ _ y' hy'_Ioo.2.ne).mp hy'_cubic with
        rfl | hbranch
      · exact absurd rfl hy'_Ioo.1.ne'
      · rw [hbranch, deriv_cubicField_along_branch _ _ y' hy'_Ioo.2.ne]
        linarith [mul_pos (mul_pos hy'_Ioo.1 (sub_pos.mpr hy'_Ioo.2))
          (hd_pos y' ⟨hy'_Ioo.1.le, hy'_Ioo.2⟩)]
  · intro hγ hβh hd hd₂
    obtain ⟨hyStar_Ioo, hd_fold, -, hval, hcStar_lt, hbi⟩ :=
      prop_two_simplices_backward_bistability (β * h₁) γ hγ hβh
    change cubicFoldPoint (β * h₁) γ ∈ Ioo 0 1 at hyStar_Ioo
    have hβh_eq : β * h₁ = γ / (1 - cubicFoldPoint (β * h₁) γ) ^ 2 := by
      have h := deriv_cubicBranchParam (β * h₁) γ (cubicFoldPoint (β * h₁) γ) hyStar_Ioo.2.ne
      linarith
    have hτStar_eq : symmTwoPopField d₁ d₂ h₁ γ β
        (cubicFoldParam (β * h₁) γ / (d₁ + d₂)) (fun _ ↦ cubicFoldPoint (β * h₁) γ) = 0 := by
      rw [symmTwoPopField_diag_eq_zero_iff_of_ne_one _ _ _ _ _ _ _ hd.ne' hyStar_Ioo.2.ne]
      exact Or.inr (by rw [symmBranchTau_eq_cubicBranchParam_div, hval])
    refine ⟨hyStar_Ioo, div_lt_div_of_pos_right hcStar_lt hd, hτStar_eq,
      fun y hy ↦ ?_, fun y hy ↦ ?_, fun τ hτ ↦ ?_⟩
    · change y ∈ Ioo 0 (cubicFoldPoint (β * h₁) γ) at hy
      have hy_lt1 : y < 1 := hy.2.trans hyStar_Ioo.2
      have heq : symmTwoPopField d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y) (fun _ ↦ y) = 0 :=
        (symmTwoPopField_diag_eq_zero_iff_of_ne_one d₁ d₂ h₁ γ β _ y hd.ne' hy_lt1.ne).mpr
          (Or.inr rfl)
      have hd_neg : deriv (cubicBranchParam (β * h₁) γ) y < 0 := by
        rw [deriv_cubicBranchParam (β * h₁) γ y hy_lt1.ne, hβh_eq]
        exact sub_neg.mpr (div_lt_div_of_pos_left hγ
          (sq_pos_of_pos (sub_pos.mpr hyStar_Ioo.2)) (by nlinarith [hy.2, hyStar_Ioo.2]))
      have hpar_pos : 0 < symmParEigenval d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y) y := by
        rw [symmParEigenval_eq_deriv_cubicField, symmBranchTau_eq_cubicBranchParam_div,
          div_mul_cancel₀ _ hd.ne', deriv_cubicField_along_branch (β * h₁) γ y hy_lt1.ne]
        linarith [mul_pos (mul_pos hy.1 (sub_pos.mpr hy_lt1)) (neg_pos.mpr hd_neg)]
      exact ⟨heq, symmTwoPopField_diag_not_isLyapunovStable_of_par_pos d₁ d₂ h₁ γ β _ y heq
        hpar_pos⟩
    · change y ∈ Ioo (cubicFoldPoint (β * h₁) γ) 1 at hy
      have hy_pos : 0 < y := hyStar_Ioo.1.trans hy.1
      have heq : symmTwoPopField d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y) (fun _ ↦ y) = 0 :=
        (symmTwoPopField_diag_eq_zero_iff_of_ne_one d₁ d₂ h₁ γ β _ y hd.ne' hy.2.ne).mpr
          (Or.inr rfl)
      have hd_pos : 0 < deriv (cubicBranchParam (β * h₁) γ) y := by
        rw [deriv_cubicBranchParam (β * h₁) γ y hy.2.ne, hβh_eq]
        exact sub_pos.mpr (div_lt_div_of_pos_left hγ
          (sq_pos_of_pos (sub_pos.mpr hy.2)) (by nlinarith [hy.1, hy.2]))
      have hpar_neg : symmParEigenval d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y) y < 0 := by
        rw [symmParEigenval_eq_deriv_cubicField, symmBranchTau_eq_cubicBranchParam_div,
          div_mul_cancel₀ _ hd.ne', deriv_cubicField_along_branch (β * h₁) γ y hy.2.ne]
        linarith [mul_pos (mul_pos hy_pos (sub_pos.mpr hy.2)) hd_pos]
      exact ⟨heq, fun hτ_nn ↦
        symmTwoPopField_diag_isLocallyAsymptoticallyStable_of_par_neg d₁ d₂ h₁ γ β _ y heq
          hτ_nn hd₂ hy.2.le hpar_neg⟩
    · have hτ_pos : 0 < τ := lt_of_le_of_lt (le_max_left 0 _) hτ.1
      obtain ⟨yLow, hyLow_Ioo, yHigh, hyHigh_Ioo, hroots, hd0, hdLow, hdHigh⟩ :=
        hbi (τ * (d₁ + d₂)) ⟨(div_lt_iff₀ hd).mp (lt_of_le_of_lt (le_max_right 0 _) hτ.1),
          (lt_div_iff₀ hd).mp hτ.2⟩
      rw [← symmParEigenval_eq_deriv_cubicField] at hd0 hdLow hdHigh
      have hroots' : {y ∈ Ico (0 : ℝ) 1 | symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ y) = 0} =
          {0, yLow, yHigh} := by
        convert hroots using 2; ext y; simp only [symmTwoPopField_diag_eq_zero_iff]
      refine ⟨yLow, hyLow_Ioo, yHigh, hyHigh_Ioo, hroots',
        symmTwoPopField_diag_isLocallyAsymptoticallyStable_of_par_neg d₁ d₂ h₁ γ β τ 0
          (twoPopField_origin d₁ d₂ d₂ d₁ h₁ h₁ γ β τ) hτ_pos.le hd₂ zero_le_one hd0,
        symmTwoPopField_diag_not_isLyapunovStable_of_par_pos d₁ d₂ h₁ γ β τ yLow
          ((Set.ext_iff.mp hroots' yLow).mpr (Or.inr (Or.inl rfl))).2 hdLow,
        symmTwoPopField_diag_isLocallyAsymptoticallyStable_of_par_neg d₁ d₂ h₁ γ β τ yHigh
          ((Set.ext_iff.mp hroots' yHigh).mpr (Or.inr (Or.inr rfl))).2
          hτ_pos.le hd₂ hyHigh_Ioo.2.le hdHigh⟩

end SymmetricDiagonalBifurcation

end Papers.arxiv_2410_15330

end
