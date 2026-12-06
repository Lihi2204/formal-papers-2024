module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. S. Boxonov, U. A. Rozikov, "Stability
   analysis of a three-dimensional system of Topp model with diabetes", arXiv:2405.00323,
   https://arxiv.org/abs/2405.00323v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00323.FixedPoints
public import Papers.arxiv_2405_00323.QuadraticRoots
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Stability Analysis and Classification of Fixed Points for the Topp Model

This module formalizes Definitions 1 and 2, the Jacobian matrix
$J_W(u)$ of the discrete-time Topp operator $W$ together with its Fréchet differentiability,
the characteristic polynomials and eigenvalues at the boundary diabetes equilibrium $u_1^*$ and
interior physiological equilibrium $u_2^*$, and Theorem 1 classifying the local
stability types of $u_1^*$ and $u_2^*$.

## Main declarations

- `IsHyperbolicMatrix`, `IsAttractingMatrix`, `IsRepellingMatrix`, `IsSaddleMatrix`,
  `IsSemiAttractingMatrix₃`: spectral classifications of Jacobian matrices of fixed points
  (Definitions 1 and 2 and footnote 2).
- `toppJacobian`, `hasFDerivAt_toppOp`: explicit $3 \times 3$ Jacobian matrix $J_W(u)$ of the
  discrete-time Topp operator and proof that it represents the Fréchet derivative of $W$ at every
  $u \in \mathbb{R}^3$.
- `fixedPt₁Eig₁`, `fixedPt₁Eig₂`, `fixedPt₁Eig₃`, `charpoly_toppJacobian_fixedPt₁`: exact
  eigenvalues $\lambda_1, \lambda_2, \lambda_3$ and factored characteristic polynomial of
  $J_W(u_1^*)$.
- `isHyperbolicMatrix_toppJacobian_fixedPt₁`, `isAttractingMatrix_toppJacobian_fixedPt₁`:
  hyperbolicity and local asymptotic attraction of $u_1^*$ under admissible parameters.
- `interiorQuadB`, `interiorQuadC`, `charpoly_toppJacobian_fixedPt₂`: coefficients $B^*, C^*$ and
  factored characteristic polynomial $(\lambda - 1)(\lambda^2 + B^* \lambda + C^*)$ of
  $J_W(u_2^*)$ when $r_1^2 = 4 r_2 d_0$.
- `not_isHyperbolicMatrix_toppJacobian_fixedPt₂`, `isSemiAttractingMatrix₃_toppJacobian_fixedPt₂`:
  non-hyperbolicity and semi-attracting property of $u_2^*$.
- `fixedPt_type_of_lt`, `fixedPt_type_of_eq`: Theorem 1, items `(i)` and `(ii)`.

## Source correspondence

- Source file: `RB-GIB.tex`.
- Hyperbolic fixed point: Definition 1.
- Attracting, repelling, and saddle fixed points: Definition 2.
- Jacobian matrix $J(u) = J_W$ and eigenvalues at $u_1^*$: Section 2, subsection
  "Types of the fixed points".
- Characteristic polynomial $(\lambda - 1) F(\lambda)$ at $u_2^*$ and sign bounds for $F(1)$,
  $F(-1)$, and $C^* - 1$: Section 2, Eq. (2.5).
- Classification of fixed-point types: Theorem 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00323

open Polynomial Matrix

/-! ### Spectral classification of Jacobian matrices at fixed points -/

/-- A real $n \times n$ Jacobian matrix $J$ is *hyperbolic* if none of its complex eigenvalues
(roots $\lambda \in \mathbb{C}$ of its characteristic polynomial) lies on the unit circle
$|\lambda| = 1$. -/
def IsHyperbolicMatrix {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ lam : ℂ, Polynomial.aeval lam J.charpoly = 0 → ‖lam‖ ≠ 1

/-- A real $n \times n$ Jacobian matrix $J$ corresponds to an *attracting* fixed point if it is
hyperbolic and every complex eigenvalue $\lambda$ satisfies $|\lambda| < 1$. -/
def IsAttractingMatrix {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsHyperbolicMatrix J ∧ ∀ lam : ℂ, Polynomial.aeval lam J.charpoly = 0 → ‖lam‖ < 1

/-- A real $n \times n$ Jacobian matrix $J$ corresponds to a *repelling* fixed point if it is
hyperbolic and every complex eigenvalue $\lambda$ satisfies $|\lambda| > 1$. -/
def IsRepellingMatrix {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsHyperbolicMatrix J ∧ ∀ lam : ℂ, Polynomial.aeval lam J.charpoly = 0 → 1 < ‖lam‖

/-- A real $n \times n$ Jacobian matrix $J$ corresponds to a *saddle* fixed point if it is
hyperbolic and is neither attracting nor repelling. -/
def IsSaddleMatrix {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsHyperbolicMatrix J ∧ ¬ IsAttractingMatrix J ∧ ¬ IsRepellingMatrix J

/-- A $3 \times 3$ Jacobian matrix $J$ corresponds to a *semi-attracting* fixed point when its
complex characteristic polynomial splits into three linear factors with one root on the unit
circle ($|\lambda_1| = 1$) and two roots strictly inside the unit disk
($|\lambda_2| < 1$ and $|\lambda_3| < 1$). -/
def IsSemiAttractingMatrix₃ (J : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ lam₁ lam₂ lam₃ : ℂ,
    J.charpoly.map (algebraMap ℝ ℂ) =
      (X - C lam₁) * (X - C lam₂) * (X - C lam₃) ∧
      ‖lam₁‖ = 1 ∧ ‖lam₂‖ < 1 ∧ ‖lam₃‖ < 1

/-- Any matrix whose complex eigenvalues all have norm strictly less than $1$ is both hyperbolic
and attracting. -/
theorem isAttractingMatrix_of_norm_lt_one {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ lam : ℂ, Polynomial.aeval lam J.charpoly = 0 → ‖lam‖ < 1) :
    IsAttractingMatrix J :=
  ⟨fun lam hroot => ne_of_lt (h lam hroot), h⟩

/-! ### Explicit Jacobian matrix and differentiability of $W$ -/

/-- The $3 \times 3$ Jacobian matrix $J_W(u)$ of the discrete-time Topp operator $W$ at
$u = (x, y, z) \in \mathbb{R}^3$. -/
noncomputable def toppJacobian (p : ToppParams) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 - p.g₁ - p.c * u 1, -p.c * u 0, 0],
    ![2 * p.s₁ * p.s₂ * u 0 / (p.s₂ + (u 0) ^ 2) ^ 2 * u 2, 1 - p.k,
      p.s₁ * (u 0) ^ 2 / (p.s₂ + (u 0) ^ 2)],
    ![(p.r₁ - 2 * p.r₂ * u 0) * u 2, 0, 1 - p.d₀ + p.r₁ * u 0 - p.r₂ * (u 0) ^ 2]]

private lemma hasFDerivAt_coord (i : Fin 3) (u : Fin 3 → ℝ) :
    HasFDerivAt (fun v : Fin 3 → ℝ => v i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) u :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt

/-- At every point $u \in \mathbb{R}^3$, the Fréchet derivative of the discrete-time Topp
operator `toppOp p` is the linear map represented by `toppJacobian p u`. -/
theorem hasFDerivAt_toppOp (p : ToppParams) (u : Fin 3 → ℝ) :
    HasFDerivAt (toppOp p)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (toppJacobian p u))) u := by
  rw [hasFDerivAt_pi']
  have hs₂ : 0 < p.s₂ := p.s₂_pos
  have hden_ne : p.s₂ + (u 0) ^ 2 ≠ 0 := by positivity
  have hx := hasFDerivAt_coord 0 u
  have hy := hasFDerivAt_coord 1 u
  have hz := hasFDerivAt_coord 2 u
  intro i
  fin_cases i
  · have hf0 :=
      (((hasFDerivAt_const p.g₀ u).sub (hx.const_mul p.g₁)).sub
        ((hx.const_mul p.c).mul hy)).add hx
    convert hf0 using 1
    · ext h
      rfl
    · ext h
      rw [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply]
      simp [toppJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
  · have hx2 := hx.pow 2
    have hnum := hx2.const_mul p.s₁
    have hden := (hasFDerivAt_const p.s₂ u).add hx2
    have hinv := (hasDerivAt_inv hden_ne).comp_hasFDerivAt u hden
    have hquot := hnum.mul hinv
    have hf1 := ((hquot.mul hz).sub (hy.const_mul p.k)).add hy
    convert hf1 using 1
    · ext h
      rfl
    · ext h
      rw [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply]
      simp [toppJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp
      ring
  · have hx2 := hx.pow 2
    have hfac :=
      (((hasFDerivAt_const (-p.d₀) u).add (hx.const_mul p.r₁)).sub (hx2.const_mul p.r₂))
    have hf2 := (hfac.mul hz).add hz
    convert hf2 using 1
    · ext h
      rfl
    · ext h
      rw [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply]
      simp [toppJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring

/-! ### Eigenvalues and local stability of $u_1^* = (g_0 / g_1, 0, 0)$ -/

/-- First eigenvalue $\lambda_1 = 1 - g_1$ of $J_W(u_1^*)$. -/
def fixedPt₁Eig₁ (p : ToppParams) : ℝ := 1 - p.g₁

/-- Second eigenvalue $\lambda_2 = 1 - k$ of $J_W(u_1^*)$. -/
def fixedPt₁Eig₂ (p : ToppParams) : ℝ := 1 - p.k

/-- Third eigenvalue $\lambda_3 = 1 - d_0 + r_1 (g_0 / g_1) - r_2 (g_0 / g_1)^2$ of $J_W(u_1^*)$. -/
noncomputable def fixedPt₁Eig₃ (p : ToppParams) : ℝ :=
  1 - p.d₀ + p.r₁ * (p.g₀ / p.g₁) - p.r₂ * (p.g₀ / p.g₁) ^ 2

/-- Characteristic polynomial of $J_W(u_1^*)$ factors into the three linear terms
$(\lambda - \lambda_1)(\lambda - \lambda_2)(\lambda - \lambda_3)$. -/
theorem charpoly_toppJacobian_fixedPt₁ (p : ToppParams) :
    (toppJacobian p (fixedPt₁ p)).charpoly =
      (X - C (fixedPt₁Eig₁ p)) * (X - C (fixedPt₁Eig₂ p)) * (X - C (fixedPt₁Eig₃ p)) := by
  have hC0 : (C (0 : ℝ) : ℝ[X]) = 0 := map_zero C
  dsimp [Matrix.charpoly]
  rw [Matrix.det_fin_three]
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, Matrix.diagonal_apply, reduceIte, zero_ne_one, one_ne_zero, Fin.isValue,
    Fin.reduceEq, zero_sub]
  dsimp [toppJacobian, fixedPt₁Eig₁, fixedPt₁Eig₂, fixedPt₁Eig₃]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, sub_zero, neg_zero, hC0]
  ring

/-- Every complex eigenvalue of $J_W(u_1^*)$ is one of $\lambda_1, \lambda_2, \lambda_3$. -/
theorem aeval_charpoly_fixedPt₁_iff (p : ToppParams) (lam : ℂ) :
    Polynomial.aeval lam (toppJacobian p (fixedPt₁ p)).charpoly = 0 ↔
      lam = (fixedPt₁Eig₁ p : ℂ) ∨ lam = (fixedPt₁Eig₂ p : ℂ) ∨ lam = (fixedPt₁Eig₃ p : ℂ) := by
  rw [charpoly_toppJacobian_fixedPt₁, map_mul, map_mul, mul_eq_zero, mul_eq_zero]
  simp only [map_sub, aeval_X, aeval_C, sub_eq_zero]
  tauto

/-- Under admissible parameters, $0 < \lambda_1 < 1$. -/
theorem fixedPt₁Eig₁_mem_Ioo (p : ToppParams) (hp : IsAdmissibleParams p) :
    fixedPt₁Eig₁ p ∈ Set.Ioo 0 1 := by
  dsimp [fixedPt₁Eig₁]
  exact ⟨sub_pos.mpr hp.1, sub_lt_self 1 p.g₁_pos⟩

/-- Under admissible parameters, $0 \le \lambda_2 < 1$. -/
theorem fixedPt₁Eig₂_mem_Ico (p : ToppParams) (hp : IsAdmissibleParams p) :
    fixedPt₁Eig₂ p ∈ Set.Ico 0 1 := by
  dsimp [fixedPt₁Eig₂]
  exact ⟨sub_nonneg.mpr hp.2.1, sub_lt_self 1 p.k_pos⟩

/-- Under admissible parameters, $\lambda_3 \ge 0$. -/
theorem fixedPt₁Eig₃_nonneg (p : ToppParams) (hp : IsAdmissibleParams p) :
    0 ≤ fixedPt₁Eig₃ p := by
  have hg₀ : 0 < p.g₀ := p.g₀_pos
  have hg₁ : 0 < p.g₁ := p.g₁_pos
  exact quadFactor_nonneg_of_mem_Icc p hp.2.2.1 ⟨by positivity, hp.2.2.2.1⟩

/-- Under admissible parameters with $r_1^2 < 4 r_2 d_0$, we have $\lambda_3 < 1$. -/
theorem fixedPt₁Eig₃_lt_one_of_lt (p : ToppParams) (hlt : p.r₁ ^ 2 < 4 * p.r₂ * p.d₀) :
    fixedPt₁Eig₃ p < 1 := by
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  have hsq : 0 ≤ p.r₂ * (p.g₀ / p.g₁ - p.r₁ / (2 * p.r₂)) ^ 2 :=
    mul_nonneg (le_of_lt hr₂) (sq_nonneg _)
  have hid :
      4 * p.r₂ * (1 - fixedPt₁Eig₃ p) =
        4 * p.r₂ * (p.r₂ * (p.g₀ / p.g₁ - p.r₁ / (2 * p.r₂)) ^ 2) +
          (4 * p.r₂ * p.d₀ - p.r₁ ^ 2) := by
    dsimp [fixedPt₁Eig₃]
    field_simp
    ring
  nlinarith

/-- Under admissible parameters and the two-fixed-point regime ($r_1^2 = 4 r_2 d_0$ and
$g_1 r_1 / (2 r_2) < g_0$), we also have $\lambda_3 < 1$. -/
theorem fixedPt₁Eig₃_lt_one_of_twoFixed (p : ToppParams) (h2 : HasTwoFixedPointsParams p) :
    fixedPt₁Eig₃ p < 1 := by
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  have hg₁ : 0 < p.g₁ := p.g₁_pos
  have hgt : p.r₁ / (2 * p.r₂) < p.g₀ / p.g₁ := by
    rw [lt_div_iff₀ hg₁]
    have h := h2.2.1
    rw [mul_div_assoc] at h
    linarith
  have hpos : 0 < p.g₀ / p.g₁ - p.r₁ / (2 * p.r₂) := sub_pos.mpr hgt
  have hsq : 0 < p.r₂ * (p.g₀ / p.g₁ - p.r₁ / (2 * p.r₂)) ^ 2 := by positivity
  have hid :
      4 * p.r₂ * (1 - fixedPt₁Eig₃ p) =
        4 * p.r₂ * (p.r₂ * (p.g₀ / p.g₁ - p.r₁ / (2 * p.r₂)) ^ 2) +
          (4 * p.r₂ * p.d₀ - p.r₁ ^ 2) := by
    dsimp [fixedPt₁Eig₃]
    field_simp
    ring
  have heq : p.r₁ ^ 2 = 4 * p.r₂ * p.d₀ := h2.1
  nlinarith

/-- Under admissible parameters, whenever $\lambda_3 < 1$, the boundary fixed point $u_1^*$ is
hyperbolic and attracting. -/
theorem isAttractingMatrix_toppJacobian_fixedPt₁_of_eig₃_lt_one (p : ToppParams)
    (hp : IsAdmissibleParams p) (h3 : fixedPt₁Eig₃ p < 1) :
    IsAttractingMatrix (toppJacobian p (fixedPt₁ p)) := by
  apply isAttractingMatrix_of_norm_lt_one
  intro lam hroot
  rcases (aeval_charpoly_fixedPt₁_iff p lam).mp hroot with rfl | rfl | rfl
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have h1 := fixedPt₁Eig₁_mem_Ioo p hp
    exact ⟨by linarith [h1.1], h1.2⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have h2 := fixedPt₁Eig₂_mem_Ico p hp
    exact ⟨by linarith [h2.1], h2.2⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have h3_nonneg := fixedPt₁Eig₃_nonneg p hp
    exact ⟨by linarith, h3⟩

/-- In the unique-fixed-point regime $r_1^2 < 4 r_2 d_0$, $u_1^*$ is hyperbolic and attracting. -/
theorem isAttractingMatrix_toppJacobian_fixedPt₁_of_lt (p : ToppParams)
    (hp : IsAdmissibleParams p) (hlt : p.r₁ ^ 2 < 4 * p.r₂ * p.d₀) :
    IsAttractingMatrix (toppJacobian p (fixedPt₁ p)) :=
  isAttractingMatrix_toppJacobian_fixedPt₁_of_eig₃_lt_one p hp
    (fixedPt₁Eig₃_lt_one_of_lt p hlt)

/-- In the two-fixed-point regime, $u_1^*$ is hyperbolic and attracting. -/
theorem isAttractingMatrix_toppJacobian_fixedPt₁_of_twoFixed (p : ToppParams)
    (hp : IsAdmissibleParams p) (h2 : HasTwoFixedPointsParams p) :
    IsAttractingMatrix (toppJacobian p (fixedPt₁ p)) :=
  isAttractingMatrix_toppJacobian_fixedPt₁_of_eig₃_lt_one p hp
    (fixedPt₁Eig₃_lt_one_of_twoFixed p h2)

/-! ### Characteristic polynomial and semi-attracting type of $u_2^* = (x^*, y^*, z^*)$ -/

/-- Linear coefficient $B^* = k + g_0 / x^* - 2$ of the quadratic factor $F(\lambda)$ at
$u_2^*$. -/
noncomputable def interiorQuadB (p : ToppParams) : ℝ :=
  p.k + p.g₀ / p.xStar - 2

/-- Constant coefficient $C^* = (1 - g_0 / x^*)(1 - k) + \frac{2 s_2 k c y^*}{s_2 + (x^*)^2}$
of the quadratic factor $F(\lambda)$ at $u_2^*$. -/
noncomputable def interiorQuadC (p : ToppParams) : ℝ :=
  (1 - p.g₀ / p.xStar) * (1 - p.k) + 2 * p.s₂ * p.k * p.c * p.yStar / (p.s₂ + p.xStar ^ 2)

/-- When $r_1^2 = 4 r_2 d_0$, the characteristic polynomial of $J_W(u_2^*)$ factors as
$(\lambda - 1)(\lambda^2 + B^* \lambda + C^*)$. -/
theorem charpoly_toppJacobian_fixedPt₂ (p : ToppParams) (heq : p.r₁ ^ 2 = 4 * p.r₂ * p.d₀) :
    (toppJacobian p (fixedPt₂ p)).charpoly =
      (X - 1) * (X ^ 2 + C (interiorQuadB p) * X + C (interiorQuadC p)) := by
  have hr₁ : 0 < p.r₁ := p.r₁_pos
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  have hc : 0 < p.c := p.c_pos
  have hs₁ : 0 < p.s₁ := p.s₁_pos
  have hs₂ : 0 < p.s₂ := p.s₂_pos
  have hx : 0 < p.xStar := p.xStar_pos
  have h1g : 1 - p.g₁ - p.c * p.yStar = 1 - p.g₀ / p.xStar := by
    rw [ToppParams.yStar_def]
    field_simp
    ring
  have h21 :
      2 * p.s₁ * p.s₂ * p.xStar / (p.s₂ + p.xStar ^ 2) ^ 2 * p.zStar =
        2 * p.s₂ * p.k * p.c * p.yStar / (p.c * p.xStar * (p.s₂ + p.xStar ^ 2)) := by
    rw [ToppParams.zStar_def]
    field_simp
  have h31 : (p.r₁ - 2 * p.r₂ * p.xStar) * p.zStar = 0 := by
    rw [ToppParams.xStar_def]
    have h4r₂ : 2 * p.r₂ ≠ 0 := by positivity
    have hzero : p.r₁ - 2 * p.r₂ * (p.r₁ / (2 * p.r₂)) = 0 := by
      field_simp
      ring
    rw [hzero, zero_mul]
  have h33 : 1 - p.d₀ + p.r₁ * p.xStar - p.r₂ * p.xStar ^ 2 = 1 := by
    rw [ToppParams.xStar_def]
    have h4r₂ : 4 * p.r₂ ≠ 0 := by positivity
    apply mul_left_cancel₀ h4r₂
    calc
      4 * p.r₂ * (1 - p.d₀ + p.r₁ * (p.r₁ / (2 * p.r₂)) - p.r₂ * (p.r₁ / (2 * p.r₂)) ^ 2)
          = 4 * p.r₂ + (p.r₁ ^ 2 - 4 * p.r₂ * p.d₀) := by field_simp; ring
      _ = 4 * p.r₂ * 1 := by rw [heq]; ring
  have hJ :
      toppJacobian p (fixedPt₂ p) =
        ![![1 - p.g₀ / p.xStar, -p.c * p.xStar, 0],
          ![2 * p.s₂ * p.k * p.c * p.yStar / (p.c * p.xStar * (p.s₂ + p.xStar ^ 2)), 1 - p.k,
            p.s₁ * p.xStar ^ 2 / (p.s₂ + p.xStar ^ 2)],
          ![0, 0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toppJacobian, h1g, h21, h31, h33]
  have hcancel :
      p.c * p.xStar * (2 * p.s₂ * p.k * p.c * p.yStar / (p.c * p.xStar * (p.s₂ + p.xStar ^ 2))) =
        2 * p.s₂ * p.k * p.c * p.yStar / (p.s₂ + p.xStar ^ 2) := by
    field_simp
  dsimp [Matrix.charpoly]
  rw [Matrix.det_fin_three]
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, Matrix.diagonal_apply, reduceIte, zero_ne_one, one_ne_zero, Fin.isValue,
    Fin.reduceEq, zero_sub]
  rw [hJ]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, C.map_zero]
  dsimp [interiorQuadB, interiorQuadC]
  simp only [map_one, map_neg, map_mul, map_add, map_sub, map_ofNat]
  have hcancelC :
      C p.c * C p.xStar *
        C (2 * p.s₂ * p.k * p.c * p.yStar / (p.c * p.xStar * (p.s₂ + p.xStar ^ 2))) =
      C (2 * p.s₂ * p.k * p.c * p.yStar / (p.s₂ + p.xStar ^ 2)) := by
    rw [← map_mul, ← map_mul, hcancel]
  trans
    ((X - 1) *
      (X ^ 2 + (C p.k + C (p.g₀ / p.xStar) - 2) * X +
        ((1 - C (p.g₀ / p.xStar)) * (1 - C p.k) +
          C p.c * C p.xStar *
            C (2 * p.s₂ * p.k * p.c * p.yStar / (p.c * p.xStar * (p.s₂ + p.xStar ^ 2))))))
  · ring
  · rw [hcancelC]

/-- Sign bound $F(1) = 1 + B^* + C^* > 0$ at $u_2^*$. -/
theorem interiorQuad_eval_one_pos (p : ToppParams) (h2 : HasTwoFixedPointsParams p) :
    0 < realQuadEval (interiorQuadB p) (interiorQuadC p) 1 := by
  have hg₀ : 0 < p.g₀ := p.g₀_pos
  have hk : 0 < p.k := p.k_pos
  have hs₂ : 0 < p.s₂ := p.s₂_pos
  have hc : 0 < p.c := p.c_pos
  have hx : 0 < p.xStar := p.xStar_pos
  have hy : 0 < p.yStar := p.yStar_pos h2
  rw [realQuadEval_one, interiorQuadB, interiorQuadC]
  have hid :
      1 + (p.k + p.g₀ / p.xStar - 2) +
        ((1 - p.g₀ / p.xStar) * (1 - p.k) +
          2 * p.s₂ * p.k * p.c * p.yStar / (p.s₂ + p.xStar ^ 2)) =
        p.g₀ * p.k / p.xStar + 2 * p.s₂ * p.k * p.c * p.yStar / (p.s₂ + p.xStar ^ 2) := by
    field_simp
    ring
  rw [hid]
  positivity

/-- Sign bound $F(-1) = 1 - B^* + C^* > 0$ at $u_2^*$. -/
theorem interiorQuad_eval_neg_one_pos (p : ToppParams) (hp : IsAdmissibleParams p)
    (h2 : HasTwoFixedPointsParams p) :
    0 < realQuadEval (interiorQuadB p) (interiorQuadC p) (-1) := by
  have hg₀ : 0 < p.g₀ := p.g₀_pos
  have hk : 0 < p.k := p.k_pos
  have hs₂ : 0 < p.s₂ := p.s₂_pos
  have hc : 0 < p.c := p.c_pos
  have hx : 0 < p.xStar := p.xStar_pos
  have hy : 0 < p.yStar := p.yStar_pos h2
  have hx_gt : p.g₀ < p.xStar := h2.2.2.1
  have hratio : p.g₀ / p.xStar < 1 := (div_lt_one hx).mpr hx_gt
  have hfac1 : 0 < 2 - p.g₀ / p.xStar := by linarith
  have hfac2 : 0 < 2 - p.k := by linarith [hp.2.1]
  rw [realQuadEval_neg_one, interiorQuadB, interiorQuadC]
  have hid :
      1 - (p.k + p.g₀ / p.xStar - 2) +
        ((1 - p.g₀ / p.xStar) * (1 - p.k) +
          2 * p.s₂ * p.k * p.c * p.yStar / (p.s₂ + p.xStar ^ 2)) =
        (2 - p.g₀ / p.xStar) * (2 - p.k) +
          2 * p.s₂ * p.k * p.c * p.yStar / (p.s₂ + p.xStar ^ 2) := by
    field_simp
    ring
  rw [hid]
  positivity

/-- Schur-Cohn constant bound $C^* < 1$ at $u_2^*$. -/
theorem interiorQuadC_lt_one (p : ToppParams) (hp : IsAdmissibleParams p)
    (h2 : HasTwoFixedPointsParams p) :
    interiorQuadC p < 1 := by
  have hg₀ : 0 < p.g₀ := p.g₀_pos
  have hg₁ : 0 < p.g₁ := p.g₁_pos
  have hk : 0 < p.k := p.k_pos
  have hs₂ : 0 < p.s₂ := p.s₂_pos
  have hc : 0 < p.c := p.c_pos
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  have hx : 0 < p.xStar := p.xStar_pos
  have hg₁_lt : p.g₁ < 1 := hp.1
  have hnum_pos : 0 < p.g₀ - p.g₁ * p.xStar := by
    rw [ToppParams.xStar_def]
    have h := h2.2.1
    rw [mul_div_assoc] at h
    linarith
  have hmain : p.s₂ * (2 * (p.g₀ - p.g₁ * p.xStar) - p.xStar) < p.xStar ^ 3 := by
    by_cases hsign : 2 * (p.g₀ - p.g₁ * p.xStar) - p.xStar ≤ 0
    · have hle : p.s₂ * (2 * (p.g₀ - p.g₁ * p.xStar) - p.xStar) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs₂) hsign
      have hx3 : 0 < p.xStar ^ 3 := by positivity
      linarith
    · push Not at hsign
      have hxsq : p.xStar ^ 2 = p.d₀ / p.r₂ := by
        rw [ToppParams.xStar_def]
        calc
          (p.r₁ / (2 * p.r₂)) ^ 2 = p.r₁ ^ 2 / (4 * p.r₂ ^ 2) := by ring
          _ = (4 * p.r₂ * p.d₀) / (4 * p.r₂ ^ 2) := by rw [h2.1]
          _ = p.d₀ / p.r₂ := by field_simp
      have hs₂_bound : p.s₂ * (p.g₀ - p.g₁ * p.xStar) ≤ p.xStar ^ 2 * (p.xStar - p.g₀) := by
        rw [hxsq, ToppParams.xStar_def]
        have hscale :
            2 * p.r₂ ^ 2 * (p.s₂ * (p.g₀ - p.g₁ * (p.r₁ / (2 * p.r₂)))) ≤
              2 * p.r₂ ^ 2 * ((p.d₀ / p.r₂) * (p.r₁ / (2 * p.r₂) - p.g₀)) := by
          have hlhs :
              2 * p.r₂ ^ 2 * (p.s₂ * (p.g₀ - p.g₁ * (p.r₁ / (2 * p.r₂)))) =
                p.s₂ * p.r₂ * (2 * p.r₂ * p.g₀ - p.g₁ * p.r₁) := by
            field_simp
          have hrhs :
              2 * p.r₂ ^ 2 * ((p.d₀ / p.r₂) * (p.r₁ / (2 * p.r₂) - p.g₀)) =
                p.d₀ * (p.r₁ - 2 * p.r₂ * p.g₀) := by
            field_simp
          rw [hlhs, hrhs]
          exact h2.2.2.2
        exact le_of_mul_le_mul_left hscale (by positivity)
      have hmul1 :
          p.s₂ * (2 * (p.g₀ - p.g₁ * p.xStar) - p.xStar) * (p.g₀ - p.g₁ * p.xStar) ≤
            p.xStar ^ 2 * (p.xStar - p.g₀) * (2 * (p.g₀ - p.g₁ * p.xStar) - p.xStar) := by
        calc
          p.s₂ * (2 * (p.g₀ - p.g₁ * p.xStar) - p.xStar) * (p.g₀ - p.g₁ * p.xStar)
              = (p.s₂ * (p.g₀ - p.g₁ * p.xStar)) * (2 * (p.g₀ - p.g₁ * p.xStar) - p.xStar) := by
                ring
          _ ≤ (p.xStar ^ 2 * (p.xStar - p.g₀)) * (2 * (p.g₀ - p.g₁ * p.xStar) - p.xStar) :=
                mul_le_mul_of_nonneg_right hs₂_bound (le_of_lt hsign)
          _ = p.xStar ^ 2 * (p.xStar - p.g₀) * (2 * (p.g₀ - p.g₁ * p.xStar) - p.xStar) := by
                ring
      have hneg_quad :
          (p.xStar - p.g₀) * (2 * (p.g₀ - p.g₁ * p.xStar) - p.xStar) -
            p.xStar * (p.g₀ - p.g₁ * p.xStar) < 0 := by
        have hsq1 : 0 ≤ (1 + p.g₁) * (p.xStar - p.g₀) ^ 2 := by positivity
        have hsq2 : 0 < (1 - p.g₁) * p.g₀ ^ 2 := by
          have : 0 < 1 - p.g₁ := sub_pos.mpr hg₁_lt
          positivity
        linarith [show
            (p.xStar - p.g₀) * (2 * (p.g₀ - p.g₁ * p.xStar) - p.xStar) -
              p.xStar * (p.g₀ - p.g₁ * p.xStar) =
            -((1 + p.g₁) * (p.xStar - p.g₀) ^ 2 + (1 - p.g₁) * p.g₀ ^ 2) by ring]
      have hmul2 :
          p.xStar ^ 2 * (p.xStar - p.g₀) * (2 * (p.g₀ - p.g₁ * p.xStar) - p.xStar) <
            p.xStar ^ 3 * (p.g₀ - p.g₁ * p.xStar) := by
        have hx2_pos : 0 < p.xStar ^ 2 := by positivity
        have hdiff := mul_lt_mul_of_pos_left hneg_quad hx2_pos
        linarith [show
            p.xStar ^ 2 * ((p.xStar - p.g₀) * (2 * (p.g₀ - p.g₁ * p.xStar) - p.xStar) -
              p.xStar * (p.g₀ - p.g₁ * p.xStar)) =
            p.xStar ^ 2 * (p.xStar - p.g₀) * (2 * (p.g₀ - p.g₁ * p.xStar) - p.xStar) -
              p.xStar ^ 3 * (p.g₀ - p.g₁ * p.xStar) by ring]
      exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hmul1 hmul2) (le_of_lt hnum_pos)
  rw [interiorQuadC, ToppParams.yStar_def]
  have hden_pos : 0 < p.xStar * (p.s₂ + p.xStar ^ 2) := by positivity
  have hdiff_id :
      1 - ((1 - p.g₀ / p.xStar) * (1 - p.k) +
        2 * p.s₂ * p.k * p.c * ((p.g₀ - p.g₁ * p.xStar) / (p.c * p.xStar)) /
          (p.s₂ + p.xStar ^ 2)) =
      (p.g₀ * (1 - p.k) * (p.s₂ + p.xStar ^ 2) +
        p.k * (p.xStar ^ 3 - p.s₂ * (2 * (p.g₀ - p.g₁ * p.xStar) - p.xStar))) /
        (p.xStar * (p.s₂ + p.xStar ^ 2)) := by
    field_simp
    ring
  have hnum_gt :
      0 < p.g₀ * (1 - p.k) * (p.s₂ + p.xStar ^ 2) +
        p.k * (p.xStar ^ 3 - p.s₂ * (2 * (p.g₀ - p.g₁ * p.xStar) - p.xStar)) := by
    have h1 : 0 ≤ p.g₀ * (1 - p.k) * (p.s₂ + p.xStar ^ 2) :=
      mul_nonneg (mul_nonneg (le_of_lt hg₀) (sub_nonneg.mpr hp.2.1)) (by positivity)
    have h2' : 0 < p.k * (p.xStar ^ 3 - p.s₂ * (2 * (p.g₀ - p.g₁ * p.xStar) - p.xStar)) :=
      mul_pos hk (sub_pos.mpr hmain)
    linarith
  have hpos_diff :
      0 < 1 - ((1 - p.g₀ / p.xStar) * (1 - p.k) +
        2 * p.s₂ * p.k * p.c * ((p.g₀ - p.g₁ * p.xStar) / (p.c * p.xStar)) /
          (p.s₂ + p.xStar ^ 2)) := by
    rw [hdiff_id]
    exact div_pos hnum_gt hden_pos
  linarith

private lemma exists_complexQuadRoots (B C : ℝ) :
    ∃ lam₁ lam₂ : ℂ, IsComplexQuadRoots B C lam₁ lam₂ := by
  let disc : ℝ := B ^ 2 - 4 * C
  by_cases hdisc : 0 ≤ disc
  · let s : ℝ := Real.sqrt disc
    refine ⟨((-B + s) / 2 : ℝ), ((-B - s) / 2 : ℝ), isComplexQuadRoots_iff_vieta.mpr ⟨?_, ?_⟩⟩
    · apply Complex.ext <;> simp
      ring
    · have hs : s ^ 2 = disc := Real.sq_sqrt hdisc
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        calc
          (-B + s) / 2 * ((-B - s) / 2) = (B ^ 2 - s ^ 2) / 4 := by ring
          _ = (B ^ 2 - disc) / 4 := by rw [hs]
          _ = C := by dsimp [disc]; ring
      · simp
  · push Not at hdisc
    let s : ℝ := Real.sqrt (-disc)
    refine ⟨⟨-B / 2, s / 2⟩, ⟨-B / 2, -s / 2⟩, isComplexQuadRoots_iff_vieta.mpr ⟨?_, ?_⟩⟩
    · apply Complex.ext <;> simp
      ring
    · have hs : s ^ 2 = -disc := Real.sq_sqrt (by linarith)
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re]
        calc
          -B / 2 * (-B / 2) - s / 2 * (-s / 2) = (B ^ 2 + s ^ 2) / 4 := by ring
          _ = (B ^ 2 + -disc) / 4 := by rw [hs]
          _ = C := by dsimp [disc]; ring
      · simp only [Complex.mul_im, Complex.ofReal_im]
        ring

/-- In the two-fixed-point regime, $1$ is an eigenvalue of $J_W(u_2^*)$, so $u_2^*$ is not
hyperbolic. -/
theorem not_isHyperbolicMatrix_toppJacobian_fixedPt₂ (p : ToppParams)
    (h2 : HasTwoFixedPointsParams p) :
    ¬ IsHyperbolicMatrix (toppJacobian p (fixedPt₂ p)) := by
  intro hhyp
  have hroot : Polynomial.aeval (1 : ℂ) (toppJacobian p (fixedPt₂ p)).charpoly = 0 := by
    rw [charpoly_toppJacobian_fixedPt₂ p h2.1, map_mul, map_sub, map_one, aeval_X, sub_self,
      zero_mul]
  exact hhyp 1 hroot (by simp)

/-- In the two-fixed-point regime, $J_W(u_2^*)$ has eigenvalue $\lambda_1 = 1$ and two complex
eigenvalues $\lambda_2, \lambda_3$ with $|\lambda_2| < 1$ and $|\lambda_3| < 1$, so $u_2^*$ is
semi-attracting. -/
theorem isSemiAttractingMatrix₃_toppJacobian_fixedPt₂ (p : ToppParams)
    (hp : IsAdmissibleParams p) (h2 : HasTwoFixedPointsParams p) :
    IsSemiAttractingMatrix₃ (toppJacobian p (fixedPt₂ p)) := by
  obtain ⟨lam₂, lam₃, hroots⟩ := exists_complexQuadRoots (interiorQuadB p) (interiorQuadC p)
  have hnorms : ‖lam₂‖ < 1 ∧ ‖lam₃‖ < 1 :=
    (quadRoots_norm_lt_one_iff hroots (interiorQuad_eval_one_pos p h2)).mpr
      ⟨interiorQuad_eval_neg_one_pos p hp h2, interiorQuadC_lt_one p hp h2⟩
  refine ⟨1, lam₂, lam₃, ?_, by simp, hnorms.1, hnorms.2⟩
  rw [charpoly_toppJacobian_fixedPt₂ p h2.1, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_one, map_one, mul_assoc]
  congr 1
  rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
  exact hroots

/-! ### Theorem 1: classification of fixed-point types -/

/-- **Theorem 1, part (i)**: under admissible parameters with $r_1^2 < 4 r_2 d_0$,
the unique fixed point $u^* = u_1^* = (g_0 / g_1, 0, 0)$ of $W$ in $\Omega$ is hyperbolic and
attracting. -/
theorem fixedPt_type_of_lt (p : ToppParams) (hp : IsAdmissibleParams p)
    (hlt : p.r₁ ^ 2 < 4 * p.r₂ * p.d₀) :
    {u ∈ invariantBox p | Function.IsFixedPt (toppOp p) u} = {fixedPt₁ p} ∧
      IsHyperbolicMatrix (toppJacobian p (fixedPt₁ p)) ∧
      IsAttractingMatrix (toppJacobian p (fixedPt₁ p)) := by
  have hatt := isAttractingMatrix_toppJacobian_fixedPt₁_of_lt p hp hlt
  exact ⟨fixedPts_invariantBox_eq_singleton_of_lt p hp hlt, hatt.1, hatt⟩

/-- **Theorem 1, part (ii)**: under admissible parameters in the two-fixed-point
regime ($r_1^2 = 4 r_2 d_0$, $g_1 r_1 / (2 r_2) < g_0 < r_1 / (2 r_2)$, and
$s_2 r_2 (2 r_2 g_0 - g_1 r_1) \le d_0 (r_1 - 2 r_2 g_0)$), $W$ has two distinct fixed points
$u_1^*, u_2^* \in \Omega$, $u_1^*$ is hyperbolic and attracting, and $u_2^*$ is non-hyperbolic
and semi-attracting. -/
theorem fixedPt_type_of_eq (p : ToppParams) (hp : IsAdmissibleParams p)
    (h2 : HasTwoFixedPointsParams p) :
    {u ∈ invariantBox p | Function.IsFixedPt (toppOp p) u} = {fixedPt₁ p, fixedPt₂ p} ∧
      fixedPt₁ p ≠ fixedPt₂ p ∧
      IsHyperbolicMatrix (toppJacobian p (fixedPt₁ p)) ∧
      IsAttractingMatrix (toppJacobian p (fixedPt₁ p)) ∧
      ¬ IsHyperbolicMatrix (toppJacobian p (fixedPt₂ p)) ∧
      IsSemiAttractingMatrix₃ (toppJacobian p (fixedPt₂ p)) := by
  have hatt := isAttractingMatrix_toppJacobian_fixedPt₁_of_twoFixed p hp h2
  exact ⟨fixedPts_invariantBox_eq_pair_of_eq p hp h2,
    fixedPt₁_ne_fixedPt₂ p h2,
    hatt.1,
    hatt,
    not_isHyperbolicMatrix_toppJacobian_fixedPt₂ p h2,
    isSemiAttractingMatrix₃_toppJacobian_fixedPt₂ p hp h2⟩

end Papers.arxiv_2405_00323

end
