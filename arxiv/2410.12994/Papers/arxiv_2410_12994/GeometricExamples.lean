module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Grey, Nicholas Fisher, Andrew
   Glaws, "Explainable Binary Classification of Separable Shape Ensembles", arXiv:2410.12994
   (v1), https://arxiv.org/abs/2410.12994v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_12994/README.md.
-/

public import Papers.arxiv_2410_12994.FredholmEigensolutions

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Geometric Examples: Circle, Ellipse, and Rotated Ellipse

Formalizes Section 2.2 (`Geometric Interpretation`, lines 483–520) of
Zachary Grey, Nicholas Fisher, and Andrew Glaws, *Explainable Binary Classification of Separable
Shape Ensembles* (`arXiv:2410.12994v1`).

## Main declarations

* `circleCurve`, `ellipseCurve`, `planarRotationMatrix`, `rotatedEllipseCurve`,
  `unitIntervalProbMeasure`: planar unit circle, axis-aligned ellipse, $SO(2)$ rotation matrix,
  rotated ellipse, and uniform probability measure on $\mathcal{I} = [0, 1]$.
* `intervalGramMatrix`, `intervalGramMatrix_circleCurve`, `intervalGramMatrix_ellipseCurve`,
  `intervalGramMatrix_rotatedEllipseCurve`: closed-form $[0, 1]$ covariance matrices and $SO(2)$
  eigendecompositions.
* `normalizedEigenfunc_ellipseCurve_fst`, `normalizedEigenfunc_ellipseCurve_snd`,
  `normalizedEigenfunc_rotatedEllipseCurve_fst`, `normalizedEigenfunc_rotatedEllipseCurve_snd`,
  `cloIntegralOp_rotatedEllipseCurve_fst`, `cloIntegralOp_rotatedEllipseCurve_snd`: exact
  $\theta$-invariant orthonormal CLO eigenfunctions on $[0, 1]$.
* `cloIntegralOp_phaseShifted_rotatedEllipse_counterexample`,
  `not_cloEigenfunc_phaseShifted_rotatedEllipse`,
  `not_ae_cloEigenfunc_phaseShifted_rotatedEllipse`: counterexamples for $(a, b, \theta) =
  (2, 1, \pi / 4)$ showing phase-shifted modes are not anisotropic CLO eigenfunctions.
* `cloIntegralOp_rotatedEllipseCurve_isotropic_cos`,
  `cloIntegralOp_rotatedEllipseCurve_isotropic_sin`, `rotatedEllipseScaleMatrix`,
  `rotatedEllipseScaleMatrix_mem_spdCone`,
  `rotatedEllipseCurve_eq_scaleMatrix_mulVec_phaseShifted`: isotropic ($a = b$) phase-shifted
  eigenfunctions and general polar $S^2_{++}$ continuous separable shape tensor factorization.

## Formalization notes

See `Papers/arxiv_2410_12994/README.md` (`## Formalization Notes`, Section 2.2 rotated-ellipse
phase-shift note).
-/

public noncomputable section

namespace Papers.arxiv_2410_12994

open Matrix MeasureTheory
open scoped RealInnerProductSpace

/-! ### Section 2.2: Geometric Interpretation — Circle, Ellipse, and Rotated Ellipse -/

/-- Unit circle boundary curve $\boldsymbol{c}(s) = (\cos(2\pi s), \sin(2\pi s))^{\top}$ on
$[0, 1]$. -/
@[expose] def circleCurve (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)]

/-- Axis-aligned ellipse curve $\boldsymbol{c}(s) = (a \cos(2\pi s), b \sin(2\pi s))^{\top}$ on
$[0, 1]$. -/
@[expose] def ellipseCurve (a b : ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a * Real.cos (2 * Real.pi * s), b * Real.sin (2 * Real.pi * s)]

/-- Planar rotation matrix $R(\theta) = \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta &
\cos\theta \end{pmatrix} \in SO(2)$. -/
@[expose] def planarRotationMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
    else (if j = 0 then Real.sin θ else Real.cos θ)

/-- Rotated ellipse curve $\boldsymbol{c}(s) = R(\theta)(a \cos(2\pi s), b \sin(2\pi s))^{\top}$
on $[0, 1]$. -/
@[expose] def rotatedEllipseCurve (a b θ : ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    (planarRotationMatrix θ *ᵥ ![a * Real.cos (2 * Real.pi * s), b * Real.sin (2 * Real.pi * s)])

theorem ellipseCurve_one_one : ellipseCurve 1 1 = circleCurve := by
  funext s; ext i; fin_cases i <;> simp [ellipseCurve, circleCurve]

theorem planarRotationMatrix_zero : planarRotationMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarRotationMatrix]

theorem rotatedEllipseCurve_zero (a b : ℝ) : rotatedEllipseCurve a b 0 = ellipseCurve a b := by
  funext s; ext i
  fin_cases i <;> simp [rotatedEllipseCurve, planarRotationMatrix_zero, ellipseCurve]

theorem planarRotationMatrix_mem_specialOrthogonalGroup (θ : ℝ) :
    planarRotationMatrix θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [mem_specialOrthogonalGroup_fin_two_iff]
  simp [planarRotationMatrix, Real.cos_sq_add_sin_sq θ]

theorem planarRotationMatrix_mem_orthogonalGroup (θ : ℝ) :
    planarRotationMatrix θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
  (mem_specialOrthogonalGroup_iff.mp (planarRotationMatrix_mem_specialOrthogonalGroup θ)).1

private theorem hasDerivAt_two_pi_mul (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) s := by
  simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)

/-- Exact zero-mean integral $\int_0^1 \cos(2\pi s) \, ds = 0$. -/
theorem integral_cos_two_pi : (∫ s in (0 : ℝ)..1, Real.cos (2 * Real.pi * s)) = 0 := by
  let F : ℝ → ℝ := fun s ↦ Real.sin (2 * Real.pi * s) / (2 * Real.pi)
  have hne : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.cos (2 * Real.pi * s)) s := by
    intro s _
    have h1 := ((hasDerivAt_two_pi_mul s).sin).div_const (2 * Real.pi)
    have h2 : (Real.cos (2 * Real.pi * s) * (2 * Real.pi)) / (2 * Real.pi) =
        Real.cos (2 * Real.pi * s) := by field_simp [hne]
    rwa [h2] at h1
  have hint : IntervalIntegrable (fun s ↦ Real.cos (2 * Real.pi * s)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, Real.sin_two_pi]

/-- Exact zero-mean integral $\int_0^1 \sin(2\pi s) \, ds = 0$. -/
theorem integral_sin_two_pi : (∫ s in (0 : ℝ)..1, Real.sin (2 * Real.pi * s)) = 0 := by
  let F : ℝ → ℝ := fun s ↦ -Real.cos (2 * Real.pi * s) / (2 * Real.pi)
  have hne : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.sin (2 * Real.pi * s)) s := by
    intro s _
    have h1 := (((hasDerivAt_two_pi_mul s).cos).neg).div_const (2 * Real.pi)
    have h2 : -(-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) / (2 * Real.pi) =
        Real.sin (2 * Real.pi * s) := by field_simp [hne]
    rwa [h2] at h1
  have hint : IntervalIntegrable (fun s ↦ Real.sin (2 * Real.pi * s)) volume 0 1 :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, Real.cos_two_pi]

/-- Exact orthogonality integral $\int_0^1 \cos(2\pi s)\sin(2\pi s) \, ds = 0$. -/
theorem integral_cos_mul_sin_two_pi :
    (∫ s in (0 : ℝ)..1, Real.cos (2 * Real.pi * s) * Real.sin (2 * Real.pi * s)) = 0 := by
  let F : ℝ → ℝ := fun s ↦
    (Real.sin (2 * Real.pi * s) * Real.sin (2 * Real.pi * s)) / (4 * Real.pi)
  have hne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.cos (2 * Real.pi * s) * Real.sin (2 * Real.pi * s)) s := by
    intro s _
    have h1 := (((hasDerivAt_two_pi_mul s).sin).mul
      ((hasDerivAt_two_pi_mul s).sin)).div_const (4 * Real.pi)
    have h2 : (Real.cos (2 * Real.pi * s) * (2 * Real.pi) * Real.sin (2 * Real.pi * s) +
        Real.sin (2 * Real.pi * s) * (Real.cos (2 * Real.pi * s) * (2 * Real.pi))) /
          (4 * Real.pi) = Real.cos (2 * Real.pi * s) * Real.sin (2 * Real.pi * s) := by
      field_simp [hne]; ring
    rwa [h2] at h1
  have hint : IntervalIntegrable
      (fun s ↦ Real.cos (2 * Real.pi * s) * Real.sin (2 * Real.pi * s)) volume 0 1 :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, Real.sin_two_pi]

/-- Exact second-moment integral $\int_0^1 \cos^2(2\pi s) \, ds = 1 / 2$. -/
theorem integral_cos_sq_two_pi :
    (∫ s in (0 : ℝ)..1, Real.cos (2 * Real.pi * s) ^ 2) = 1 / 2 := by
  let F : ℝ → ℝ := fun s ↦
    s / 2 + (Real.sin (2 * Real.pi * s) * Real.cos (2 * Real.pi * s)) / (4 * Real.pi)
  have hne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.cos (2 * Real.pi * s) ^ 2) s := by
    intro s _
    have h1 := ((hasDerivAt_id s).div_const 2).add
      ((((hasDerivAt_two_pi_mul s).sin).mul ((hasDerivAt_two_pi_mul s).cos)).div_const
        (4 * Real.pi))
    have h2 : 1 / 2 + (Real.cos (2 * Real.pi * s) * (2 * Real.pi) * Real.cos (2 * Real.pi * s) +
        Real.sin (2 * Real.pi * s) * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi))) /
          (4 * Real.pi) = Real.cos (2 * Real.pi * s) ^ 2 := by
      rw [← Real.cos_sq_add_sin_sq (2 * Real.pi * s)]; field_simp [hne]; ring
    rwa [h2] at h1
  have hint : IntervalIntegrable (fun s ↦ Real.cos (2 * Real.pi * s) ^ 2) volume 0 1 :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, Real.sin_two_pi]

/-- Exact second-moment integral $\int_0^1 \sin^2(2\pi s) \, ds = 1 / 2$. -/
theorem integral_sin_sq_two_pi :
    (∫ s in (0 : ℝ)..1, Real.sin (2 * Real.pi * s) ^ 2) = 1 / 2 := by
  let F : ℝ → ℝ := fun s ↦
    s / 2 - (Real.sin (2 * Real.pi * s) * Real.cos (2 * Real.pi * s)) / (4 * Real.pi)
  have hne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.sin (2 * Real.pi * s) ^ 2) s := by
    intro s _
    have h1 := ((hasDerivAt_id s).div_const 2).sub
      ((((hasDerivAt_two_pi_mul s).sin).mul ((hasDerivAt_two_pi_mul s).cos)).div_const
        (4 * Real.pi))
    have h2 : 1 / 2 - (Real.cos (2 * Real.pi * s) * (2 * Real.pi) * Real.cos (2 * Real.pi * s) +
        Real.sin (2 * Real.pi * s) * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi))) /
          (4 * Real.pi) = Real.sin (2 * Real.pi * s) ^ 2 := by
      rw [← Real.cos_sq_add_sin_sq (2 * Real.pi * s)]; field_simp [hne]; ring
    rwa [h2] at h1
  have hint : IntervalIntegrable (fun s ↦ Real.sin (2 * Real.pi * s) ^ 2) volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, Real.sin_two_pi]

/-- The interval Gram / covariance matrix $\langle \boldsymbol{\tau} \otimes \boldsymbol{\tau}
\rangle_{ij} = \int_0^1 \tau_i(s) \tau_j(s) \, ds$ on $\mathcal{I} = [0, 1]$. -/
@[expose] def intervalGramMatrix {d : ℕ} (τ : ℝ → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..1, τ s i * τ s j

theorem intervalGramMatrix_def {d : ℕ} (τ : ℝ → EuclideanSpace ℝ (Fin d)) :
    intervalGramMatrix τ = Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..1, τ s i * τ s j := rfl

@[grind =]
theorem intervalGramMatrix_apply {d : ℕ} (τ : ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    intervalGramMatrix τ i j = ∫ s in (0 : ℝ)..1, τ s i * τ s j := rfl

theorem intervalGramMatrix_eq_curveGramMatrix {d : ℕ} (τ : ℝ → EuclideanSpace ℝ (Fin d)) :
    intervalGramMatrix τ = curveGramMatrix (volume.restrict (Set.Ioc (0 : ℝ) 1)) τ := by
  ext i j
  simp [intervalGramMatrix_apply, curveGramMatrix_apply,
    intervalIntegral.integral_of_le zero_le_one]

/-- Both components of `ellipseCurve a b` have zero mean on $[0, 1]$, so the curve is already
centered. -/
theorem interval_mean_ellipseCurve (a b : ℝ) (i : Fin 2) :
    (∫ s in (0 : ℝ)..1, ellipseCurve a b s i) = 0 := by
  fin_cases i
  · change (∫ s in (0 : ℝ)..1, a * Real.cos (2 * Real.pi * s)) = 0
    rw [intervalIntegral.integral_const_mul, integral_cos_two_pi, mul_zero]
  · change (∫ s in (0 : ℝ)..1, b * Real.sin (2 * Real.pi * s)) = 0
    rw [intervalIntegral.integral_const_mul, integral_sin_two_pi, mul_zero]

/-- The $[0, 1]$ covariance matrix of the axis-aligned ellipse $(a\cos(2\pi s), b\sin(2\pi s))$ is
$\mathrm{diag}(a^2 / 2, b^2 / 2)$. -/
theorem intervalGramMatrix_ellipseCurve (a b : ℝ) :
    intervalGramMatrix (ellipseCurve a b) = Matrix.diagonal ![a ^ 2 / 2, b ^ 2 / 2] := by
  ext i j; fin_cases i <;> fin_cases j
  · change (∫ s in (0 : ℝ)..1,
        (a * Real.cos (2 * Real.pi * s)) * (a * Real.cos (2 * Real.pi * s))) = a ^ 2 / 2
    simp_rw [show ∀ s : ℝ, (a * Real.cos (2 * Real.pi * s)) * (a * Real.cos (2 * Real.pi * s)) =
      a ^ 2 * Real.cos (2 * Real.pi * s) ^ 2 by intro; ring]
    rw [intervalIntegral.integral_const_mul, integral_cos_sq_two_pi]; ring
  · change (∫ s in (0 : ℝ)..1,
        (a * Real.cos (2 * Real.pi * s)) * (b * Real.sin (2 * Real.pi * s))) = 0
    simp_rw [show ∀ s : ℝ, (a * Real.cos (2 * Real.pi * s)) * (b * Real.sin (2 * Real.pi * s)) =
      (a * b) * (Real.cos (2 * Real.pi * s) * Real.sin (2 * Real.pi * s)) by intro; ring]
    rw [intervalIntegral.integral_const_mul, integral_cos_mul_sin_two_pi, mul_zero]
  · change (∫ s in (0 : ℝ)..1,
        (b * Real.sin (2 * Real.pi * s)) * (a * Real.cos (2 * Real.pi * s))) = 0
    simp_rw [show ∀ s : ℝ, (b * Real.sin (2 * Real.pi * s)) * (a * Real.cos (2 * Real.pi * s)) =
      (a * b) * (Real.cos (2 * Real.pi * s) * Real.sin (2 * Real.pi * s)) by intro; ring]
    rw [intervalIntegral.integral_const_mul, integral_cos_mul_sin_two_pi, mul_zero]
  · change (∫ s in (0 : ℝ)..1,
        (b * Real.sin (2 * Real.pi * s)) * (b * Real.sin (2 * Real.pi * s))) = b ^ 2 / 2
    simp_rw [show ∀ s : ℝ, (b * Real.sin (2 * Real.pi * s)) * (b * Real.sin (2 * Real.pi * s)) =
      b ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 by intro; ring]
    rw [intervalIntegral.integral_const_mul, integral_sin_sq_two_pi]; ring

/-- The $[0, 1]$ covariance matrix of the unit circle is $\mathrm{diag}(1/2, 1/2)$. -/
theorem intervalGramMatrix_circleCurve :
    intervalGramMatrix circleCurve = Matrix.diagonal ![1 / 2, 1 / 2] := by
  rw [← ellipseCurve_one_one, intervalGramMatrix_ellipseCurve]; norm_num

/-- Linear transformation equivariance of the outer-product Gram matrix:
$\langle (M\boldsymbol{\tau}) \otimes (M\boldsymbol{\tau}) \rangle =
M \langle \boldsymbol{\tau} \otimes \boldsymbol{\tau} \rangle M^{\top}$. -/
theorem curveGramMatrix_mulVec {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (τ : α → EuclideanSpace ℝ (Fin d))
    (h_int : ∀ i j : Fin d, Integrable (fun u ↦ τ u i * τ u j) μ) :
    curveGramMatrix μ (fun u ↦ WithLp.toLp 2 (M *ᵥ (τ u).ofLp)) =
      M * curveGramMatrix μ τ * Mᵀ := by
  ext i j
  simp only [curveGramMatrix_apply, Matrix.mul_apply, transpose_apply]
  have h_expand (u : α) :
      (WithLp.toLp 2 (M *ᵥ (τ u).ofLp)) i * (WithLp.toLp 2 (M *ᵥ (τ u).ofLp)) j =
        ∑ k : Fin d, ∑ l : Fin d, (M i k * M j l) * (τ u k * τ u l) := by
    simp only [mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [h_expand]
  rw [integral_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun l _ ↦ (h_int k l).const_mul (M i k * M j l)]
  have h_lhs : (∑ k : Fin d, ∫ u, ∑ l : Fin d, (M i k * M j l) * (τ u k * τ u l) ∂μ) =
      ∑ k : Fin d, ∑ l : Fin d, (M i k * M j l) * ∫ u, τ u k * τ u l ∂μ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ (h_int k l).const_mul (M i k * M j l)]
    exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
  rw [h_lhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem continuous_ellipseCurve_coord (a b : ℝ) (i : Fin 2) :
    Continuous fun s : ℝ ↦ ellipseCurve a b s i := by
  have hcos : Continuous fun s : ℝ ↦ Real.cos (2 * Real.pi * s) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin : Continuous fun s : ℝ ↦ Real.sin (2 * Real.pi * s) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  fin_cases i
  · exact continuous_const.mul hcos
  · exact continuous_const.mul hsin

private theorem integrable_ellipseCurve_prod (a b : ℝ) (i j : Fin 2) :
    Integrable (fun s ↦ ellipseCurve a b s i * ellipseCurve a b s j)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  ((continuous_ellipseCurve_coord a b i).mul
    (continuous_ellipseCurve_coord a b j)).integrableOn_Ioc

/-- The $[0, 1]$ covariance matrix of the rotated ellipse
$\boldsymbol{c}(s) = R(\theta)(a\cos(2\pi s), b\sin(2\pi s))^{\top}$ has orthogonal
eigendecomposition $R(\theta)\,\mathrm{diag}(a^2/2, b^2/2)\,R(\theta)^{\top}$. -/
theorem intervalGramMatrix_rotatedEllipseCurve (a b θ : ℝ) :
    intervalGramMatrix (rotatedEllipseCurve a b θ) =
      planarRotationMatrix θ * Matrix.diagonal ![a ^ 2 / 2, b ^ 2 / 2] *
        (planarRotationMatrix θ)ᵀ := by
  rw [← intervalGramMatrix_ellipseCurve a b,
    intervalGramMatrix_eq_curveGramMatrix (rotatedEllipseCurve a b θ),
    intervalGramMatrix_eq_curveGramMatrix (ellipseCurve a b)]
  exact curveGramMatrix_mulVec (volume.restrict (Set.Ioc (0 : ℝ) 1))
    (planarRotationMatrix θ) (ellipseCurve a b) (integrable_ellipseCurve_prod a b)

/-- First normalized evaluation eigenfunction of `ellipseCurve a b` for $a > 0$. -/
theorem normalizedEigenfunc_ellipseCurve_fst {a : ℝ} (ha : 0 < a) (b s : ℝ) :
    normalizedEigenfunc (a / Real.sqrt 2)
        (orthoEigenvectorCol (1 : Matrix.orthogonalGroup (Fin 2) ℝ) 0) (ellipseCurve a b) s =
      Real.sqrt 2 * Real.cos (2 * Real.pi * s) := by
  rw [normalizedEigenfunc_apply, Fin.sum_univ_two]
  change (1 / (a / Real.sqrt 2)) *
      (1 * (a * Real.cos (2 * Real.pi * s)) + 0 * (b * Real.sin (2 * Real.pi * s))) =
    Real.sqrt 2 * Real.cos (2 * Real.pi * s)
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [ha.ne', hsqrt]; ring

/-- Second normalized evaluation eigenfunction of `ellipseCurve a b` for $b > 0$. -/
theorem normalizedEigenfunc_ellipseCurve_snd (a : ℝ) {b : ℝ} (hb : 0 < b) (s : ℝ) :
    normalizedEigenfunc (b / Real.sqrt 2)
        (orthoEigenvectorCol (1 : Matrix.orthogonalGroup (Fin 2) ℝ) 1) (ellipseCurve a b) s =
      Real.sqrt 2 * Real.sin (2 * Real.pi * s) := by
  rw [normalizedEigenfunc_apply, Fin.sum_univ_two]
  change (1 / (b / Real.sqrt 2)) *
      (0 * (a * Real.cos (2 * Real.pi * s)) + 1 * (b * Real.sin (2 * Real.pi * s))) =
    Real.sqrt 2 * Real.sin (2 * Real.pi * s)
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hb.ne', hsqrt]; ring

/-- First normalized evaluation eigenfunction of `rotatedEllipseCurve a b θ` for $a > 0$. -/
theorem normalizedEigenfunc_rotatedEllipseCurve_fst {a : ℝ} (ha : 0 < a) (b θ s : ℝ) :
    normalizedEigenfunc (a / Real.sqrt 2)
        (orthoEigenvectorCol ⟨planarRotationMatrix θ, planarRotationMatrix_mem_orthogonalGroup θ⟩ 0)
        (rotatedEllipseCurve a b θ) s = Real.sqrt 2 * Real.cos (2 * Real.pi * s) := by
  rw [normalizedEigenfunc_apply, Fin.sum_univ_two]
  simp only [orthoEigenvectorCol_apply, rotatedEllipseCurve, planarRotationMatrix,
    mulVec, dotProduct, Fin.sum_univ_two]
  change (1 / (a / Real.sqrt 2)) * (Real.cos θ * (Real.cos θ * (a * Real.cos (2 * Real.pi * s)) +
      -Real.sin θ * (b * Real.sin (2 * Real.pi * s))) + Real.sin θ *
      (Real.sin θ * (a * Real.cos (2 * Real.pi * s)) +
        Real.cos θ * (b * Real.sin (2 * Real.pi * s)))) = Real.sqrt 2 * Real.cos (2 * Real.pi * s)
  have h_inner : Real.cos θ * (Real.cos θ * (a * Real.cos (2 * Real.pi * s)) +
      -Real.sin θ * (b * Real.sin (2 * Real.pi * s))) + Real.sin θ *
      (Real.sin θ * (a * Real.cos (2 * Real.pi * s)) +
        Real.cos θ * (b * Real.sin (2 * Real.pi * s))) =
      (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (a * Real.cos (2 * Real.pi * s)) := by ring
  rw [h_inner, Real.cos_sq_add_sin_sq, one_mul]
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [ha.ne', hsqrt]

/-- Second normalized evaluation eigenfunction of `rotatedEllipseCurve a b θ` for $b > 0$. -/
theorem normalizedEigenfunc_rotatedEllipseCurve_snd (a : ℝ) {b : ℝ} (hb : 0 < b) (θ s : ℝ) :
    normalizedEigenfunc (b / Real.sqrt 2)
        (orthoEigenvectorCol ⟨planarRotationMatrix θ, planarRotationMatrix_mem_orthogonalGroup θ⟩ 1)
        (rotatedEllipseCurve a b θ) s = Real.sqrt 2 * Real.sin (2 * Real.pi * s) := by
  rw [normalizedEigenfunc_apply, Fin.sum_univ_two]
  simp only [orthoEigenvectorCol_apply, rotatedEllipseCurve, planarRotationMatrix,
    mulVec, dotProduct, Fin.sum_univ_two]
  change (1 / (b / Real.sqrt 2)) * (-Real.sin θ * (Real.cos θ * (a * Real.cos (2 * Real.pi * s)) +
      -Real.sin θ * (b * Real.sin (2 * Real.pi * s))) + Real.cos θ *
      (Real.sin θ * (a * Real.cos (2 * Real.pi * s)) +
        Real.cos θ * (b * Real.sin (2 * Real.pi * s)))) = Real.sqrt 2 * Real.sin (2 * Real.pi * s)
  have h_inner : -Real.sin θ * (Real.cos θ * (a * Real.cos (2 * Real.pi * s)) +
      -Real.sin θ * (b * Real.sin (2 * Real.pi * s))) + Real.cos θ *
      (Real.sin θ * (a * Real.cos (2 * Real.pi * s)) +
        Real.cos θ * (b * Real.sin (2 * Real.pi * s))) =
      (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (b * Real.sin (2 * Real.pi * s)) := by ring
  rw [h_inner, Real.cos_sq_add_sin_sq, one_mul]
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hb.ne', hsqrt]

/-- Rotating $(\sqrt{2}\cos(2\pi s), \sqrt{2}\sin(2\pi s))^{\top}$ by $R(\theta)$ yields the
phase-shifted pair $(\sqrt{2}\cos(2\pi s + \theta), \sqrt{2}\sin(2\pi s + \theta))^{\top}$. -/
theorem planarRotationMatrix_mulVec_eigenfunc_pair (θ s : ℝ) :
    planarRotationMatrix θ *ᵥ
        ![Real.sqrt 2 * Real.cos (2 * Real.pi * s), Real.sqrt 2 * Real.sin (2 * Real.pi * s)] =
      ![Real.sqrt 2 * Real.cos (2 * Real.pi * s + θ),
        Real.sqrt 2 * Real.sin (2 * Real.pi * s + θ)] := by
  ext i; fin_cases i
  · simp only [planarRotationMatrix, mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
      Fin.isValue, of_apply, ↓reduceIte, one_ne_zero, cons_val_zero, cons_val_one, Real.cos_add]
    ring
  · simp only [planarRotationMatrix, mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one,
      Fin.isValue, of_apply, one_ne_zero, ↓reduceIte, cons_val_zero, cons_val_one, Real.sin_add]
    ring

/-- Unit $L^2([0, 1])$ norm of $\sqrt{2}\cos(2\pi s)$. -/
theorem integral_sqrt_two_cos_sq :
    (∫ s in (0 : ℝ)..1, (Real.sqrt 2 * Real.cos (2 * Real.pi * s)) ^ 2) = 1 := by
  simp_rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [intervalIntegral.integral_const_mul, integral_cos_sq_two_pi]; norm_num

/-- Unit $L^2([0, 1])$ norm of $\sqrt{2}\sin(2\pi s)$. -/
theorem integral_sqrt_two_sin_sq :
    (∫ s in (0 : ℝ)..1, (Real.sqrt 2 * Real.sin (2 * Real.pi * s)) ^ 2) = 1 := by
  simp_rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [intervalIntegral.integral_const_mul, integral_sin_sq_two_pi]; norm_num

/-- Orthogonality of $\sqrt{2}\cos(2\pi s)$ and $\sqrt{2}\sin(2\pi s)$ on $[0, 1]$. -/
theorem integral_sqrt_two_cos_mul_sin :
    (∫ s in (0 : ℝ)..1, (Real.sqrt 2 * Real.cos (2 * Real.pi * s)) *
        (Real.sqrt 2 * Real.sin (2 * Real.pi * s))) = 0 := by
  simp_rw [show ∀ s : ℝ, (Real.sqrt 2 * Real.cos (2 * Real.pi * s)) *
      (Real.sqrt 2 * Real.sin (2 * Real.pi * s)) =
    (Real.sqrt 2 ^ 2) * (Real.cos (2 * Real.pi * s) * Real.sin (2 * Real.pi * s)) by intro; ring]
  rw [intervalIntegral.integral_const_mul, integral_cos_mul_sin_two_pi, mul_zero]

/-! ### Uniform Probability Measure on $[0, 1]$, CLO Eigenfunctions, and Phase-Shift Analysis -/

/-- Canonical uniform probability measure $\mu = \mathrm{Leb}|_{[0, 1]}$ on $[0, 1]$. -/
@[expose] def unitIntervalProbMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

theorem unitIntervalProbMeasure_def :
    unitIntervalProbMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

instance instIsProbabilityMeasureUnitIntervalProbMeasure :
    IsProbabilityMeasure unitIntervalProbMeasure where
  measure_univ := by simp [unitIntervalProbMeasure, Real.volume_Icc]

private theorem unitIntervalProbMeasure_eq_restrict_Ioc :
    unitIntervalProbMeasure = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

/-- Integration against `unitIntervalProbMeasure` coincides with `∫ s in (0 : ℝ)..1`. -/
theorem integral_unitIntervalProbMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∫ s, f s ∂unitIntervalProbMeasure = ∫ s in (0 : ℝ)..1, f s := by
  rw [unitIntervalProbMeasure_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

private theorem continuous_ellipseCurve (a b : ℝ) : Continuous (ellipseCurve a b) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <|
    continuous_pi fun i ↦ continuous_ellipseCurve_coord a b i

/-- Zero-mean centering invariance of `ellipseCurve` under `unitIntervalProbMeasure`. -/
theorem translateCurve_ellipseCurve (a b : ℝ) :
    translateCurve unitIntervalProbMeasure (ellipseCurve a b) = ellipseCurve a b := by
  have hc : Integrable (ellipseCurve a b) unitIntervalProbMeasure :=
    (continuous_ellipseCurve a b).continuousOn.integrableOn_Icc
  have hmean : (∫ u, ellipseCurve a b u ∂unitIntervalProbMeasure) = 0 := by
    ext i
    have hproj := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).integral_comp_comm hc
    change (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (∫ u, ellipseCurve a b u ∂unitIntervalProbMeasure) = 0
    rw [← hproj, integral_unitIntervalProbMeasure]; exact interval_mean_ellipseCurve a b i
  funext s; rw [translateCurve_def, hmean, sub_zero]

/-- `rotatedEllipseCurve a b θ` is the rigid rotation of `ellipseCurve a b` by $R(\theta)$. -/
theorem rotatedEllipseCurve_eq_rigidTransformCurve (a b θ : ℝ) :
    rotatedEllipseCurve a b θ =
      rigidTransformCurve ⟨planarRotationMatrix θ, planarRotationMatrix_mem_orthogonalGroup θ⟩
        0 (ellipseCurve a b) := by
  funext s; ext i; simp [rotatedEllipseCurve, rigidTransformCurve_def, ellipseCurve]

/-- By $O(2)$-invariance of the CLO operator, rotating an ellipse by $R(\theta)$ leaves
`cloIntegralOp` unchanged for every test function $v$. -/
theorem cloIntegralOp_rotatedEllipseCurve_eq_ellipseCurve (a b θ : ℝ) (v : ℝ → ℝ) (s : ℝ) :
    cloIntegralOp unitIntervalProbMeasure (rotatedEllipseCurve a b θ) v s =
      cloIntegralOp unitIntervalProbMeasure (ellipseCurve a b) v s := by
  rw [rotatedEllipseCurve_eq_rigidTransformCurve]
  exact cloIntegralOp_rigidTransformCurve unitIntervalProbMeasure
    ⟨planarRotationMatrix θ, planarRotationMatrix_mem_orthogonalGroup θ⟩ 0 (ellipseCurve a b)
    (continuous_ellipseCurve a b).continuousOn.integrableOn_Icc v s

/-- Closed-form CLO kernel of `ellipseCurve a b` on $[0, 1]$. -/
theorem cloKernel_ellipseCurve (a b s u : ℝ) :
    cloKernel unitIntervalProbMeasure (ellipseCurve a b) s u =
      a ^ 2 * Real.cos (2 * Real.pi * s) * Real.cos (2 * Real.pi * u) +
        b ^ 2 * Real.sin (2 * Real.pi * s) * Real.sin (2 * Real.pi * u) := by
  rw [cloKernel_eq_sum, translateCurve_ellipseCurve, Fin.sum_univ_two]
  change (a * Real.cos (2 * Real.pi * s)) * (a * Real.cos (2 * Real.pi * u)) +
    (b * Real.sin (2 * Real.pi * s)) * (b * Real.sin (2 * Real.pi * u)) = _
  ring

/-- Closed-form evaluation of `cloIntegralOp` for `ellipseCurve a b` on any continuous function. -/
theorem cloIntegralOp_ellipseCurve_of_continuous (a b : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (s : ℝ) :
    cloIntegralOp unitIntervalProbMeasure (ellipseCurve a b) v s =
      a ^ 2 * (∫ u in (0 : ℝ)..1, Real.cos (2 * Real.pi * u) * v u) * Real.cos (2 * Real.pi * s) +
        b ^ 2 * (∫ u in (0 : ℝ)..1, Real.sin (2 * Real.pi * u) * v u) *
          Real.sin (2 * Real.pi * s) := by
  rw [cloIntegralOp_def, integral_unitIntervalProbMeasure]; simp_rw [cloKernel_ellipseCurve]
  let f1 : ℝ → ℝ := fun u ↦
    (a ^ 2 * Real.cos (2 * Real.pi * s)) * (Real.cos (2 * Real.pi * u) * v u)
  let f2 : ℝ → ℝ := fun u ↦
    (b ^ 2 * Real.sin (2 * Real.pi * s)) * (Real.sin (2 * Real.pi * u) * v u)
  have hf1 : IntervalIntegrable f1 volume 0 1 :=
    (continuous_const.mul ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).mul hv)).intervalIntegrable 0 1
  have hf2 : IntervalIntegrable f2 volume 0 1 :=
    (continuous_const.mul ((Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).mul hv)).intervalIntegrable 0 1
  have h_eq : (fun u : ℝ ↦ (a ^ 2 * Real.cos (2 * Real.pi * s) * Real.cos (2 * Real.pi * u) +
        b ^ 2 * Real.sin (2 * Real.pi * s) * Real.sin (2 * Real.pi * u)) * v u) =
      fun u : ℝ ↦ f1 u + f2 u := by funext u; dsimp [f1, f2]; ring
  rw [h_eq, intervalIntegral.integral_add hf1 hf2]; dsimp only [f1, f2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

private theorem intervalIntegral_linComb_mul_cos (α β : ℝ) :
    (∫ u in (0 : ℝ)..1, Real.cos (2 * Real.pi * u) *
        (α * Real.cos (2 * Real.pi * u) + β * Real.sin (2 * Real.pi * u))) = α / 2 := by
  let g1 : ℝ → ℝ := fun u ↦ α * Real.cos (2 * Real.pi * u) ^ 2
  let g2 : ℝ → ℝ := fun u ↦ β * (Real.cos (2 * Real.pi * u) * Real.sin (2 * Real.pi * u))
  have hg1 : IntervalIntegrable g1 volume 0 1 :=
    (continuous_const.mul ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable 0 1
  have hg2 : IntervalIntegrable g2 volume 0 1 :=
    (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  have h_eq : (fun u : ℝ ↦ Real.cos (2 * Real.pi * u) *
      (α * Real.cos (2 * Real.pi * u) + β * Real.sin (2 * Real.pi * u))) =
      fun u : ℝ ↦ g1 u + g2 u := by funext u; dsimp [g1, g2]; ring
  rw [h_eq, intervalIntegral.integral_add hg1 hg2]; dsimp only [g1, g2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq_two_pi, integral_cos_mul_sin_two_pi]; ring

private theorem intervalIntegral_linComb_mul_sin (α β : ℝ) :
    (∫ u in (0 : ℝ)..1, Real.sin (2 * Real.pi * u) *
        (α * Real.cos (2 * Real.pi * u) + β * Real.sin (2 * Real.pi * u))) = β / 2 := by
  let g1 : ℝ → ℝ := fun u ↦ α * (Real.cos (2 * Real.pi * u) * Real.sin (2 * Real.pi * u))
  let g2 : ℝ → ℝ := fun u ↦ β * Real.sin (2 * Real.pi * u) ^ 2
  have hg1 : IntervalIntegrable g1 volume 0 1 :=
    (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  have hg2 : IntervalIntegrable g2 volume 0 1 :=
    (continuous_const.mul ((Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable 0 1
  have h_eq : (fun u : ℝ ↦ Real.sin (2 * Real.pi * u) *
      (α * Real.cos (2 * Real.pi * u) + β * Real.sin (2 * Real.pi * u))) =
      fun u : ℝ ↦ g1 u + g2 u := by funext u; dsimp [g1, g2]; ring
  rw [h_eq, intervalIntegral.integral_add hg1 hg2]; dsimp only [g1, g2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_mul_sin_two_pi, integral_sin_sq_two_pi]; ring

/-- Exact first CLO eigenfunction of `rotatedEllipseCurve a b θ` on $[0, 1]$:
$\sqrt{2}\cos(2\pi s)$ has eigenvalue $a^2 / 2$ for every rotation angle $\theta$. -/
theorem cloIntegralOp_rotatedEllipseCurve_fst (a b θ s : ℝ) :
    cloIntegralOp unitIntervalProbMeasure (rotatedEllipseCurve a b θ)
        (fun u ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * u)) s =
      (a ^ 2 / 2) * (Real.sqrt 2 * Real.cos (2 * Real.pi * s)) := by
  have hv : Continuous fun u : ℝ ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * u) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [cloIntegralOp_rotatedEllipseCurve_eq_ellipseCurve,
    cloIntegralOp_ellipseCurve_of_continuous a b hv]
  have h1 := intervalIntegral_linComb_mul_cos (Real.sqrt 2) 0
  have h2 := intervalIntegral_linComb_mul_sin (Real.sqrt 2) 0
  simp only [zero_mul, add_zero, zero_div] at h1 h2; rw [h1, h2]; ring

/-- Exact second CLO eigenfunction of `rotatedEllipseCurve a b θ` on $[0, 1]$:
$\sqrt{2}\sin(2\pi s)$ has eigenvalue $b^2 / 2$ for every rotation angle $\theta$. -/
theorem cloIntegralOp_rotatedEllipseCurve_snd (a b θ s : ℝ) :
    cloIntegralOp unitIntervalProbMeasure (rotatedEllipseCurve a b θ)
        (fun u ↦ Real.sqrt 2 * Real.sin (2 * Real.pi * u)) s =
      (b ^ 2 / 2) * (Real.sqrt 2 * Real.sin (2 * Real.pi * s)) := by
  have hv : Continuous fun u : ℝ ↦ Real.sqrt 2 * Real.sin (2 * Real.pi * u) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [cloIntegralOp_rotatedEllipseCurve_eq_ellipseCurve,
    cloIntegralOp_ellipseCurve_of_continuous a b hv]
  have h1 := intervalIntegral_linComb_mul_cos 0 (Real.sqrt 2)
  have h2 := intervalIntegral_linComb_mul_sin 0 (Real.sqrt 2)
  simp only [zero_mul, zero_add, zero_div] at h1 h2; rw [h1, h2]; ring

/-- Closed-form action of `cloIntegralOp` on the phase-shifted cosine mode
$w_1(u) = \sqrt{2}\cos(2\pi u + \theta)$. -/
theorem cloIntegralOp_rotatedEllipseCurve_phaseShifted_cos (a b θ s : ℝ) :
    cloIntegralOp unitIntervalProbMeasure (rotatedEllipseCurve a b θ)
        (fun u ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * u + θ)) s =
      (a ^ 2 / 2) * Real.sqrt 2 * Real.cos θ * Real.cos (2 * Real.pi * s) -
        (b ^ 2 / 2) * Real.sqrt 2 * Real.sin θ * Real.sin (2 * Real.pi * s) := by
  have hv : Continuous fun u : ℝ ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * u + θ) :=
    continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))
  rw [cloIntegralOp_rotatedEllipseCurve_eq_ellipseCurve,
    cloIntegralOp_ellipseCurve_of_continuous a b hv]
  have h_eq (u : ℝ) : Real.sqrt 2 * Real.cos (2 * Real.pi * u + θ) =
      (Real.sqrt 2 * Real.cos θ) * Real.cos (2 * Real.pi * u) +
        (-(Real.sqrt 2 * Real.sin θ)) * Real.sin (2 * Real.pi * u) := by
    rw [Real.cos_add]; ring
  simp_rw [h_eq]; rw [intervalIntegral_linComb_mul_cos, intervalIntegral_linComb_mul_sin]; ring

/-- Closed-form action of `cloIntegralOp` on the phase-shifted sine mode
$w_2(u) = \sqrt{2}\sin(2\pi u + \theta)$. -/
theorem cloIntegralOp_rotatedEllipseCurve_phaseShifted_sin (a b θ s : ℝ) :
    cloIntegralOp unitIntervalProbMeasure (rotatedEllipseCurve a b θ)
        (fun u ↦ Real.sqrt 2 * Real.sin (2 * Real.pi * u + θ)) s =
      (a ^ 2 / 2) * Real.sqrt 2 * Real.sin θ * Real.cos (2 * Real.pi * s) +
        (b ^ 2 / 2) * Real.sqrt 2 * Real.cos θ * Real.sin (2 * Real.pi * s) := by
  have h := cloIntegralOp_rotatedEllipseCurve_phaseShifted_cos a b (θ - Real.pi / 2) s
  rw [cloIntegralOp_rotatedEllipseCurve_eq_ellipseCurve] at h ⊢
  have hcos_shift (u : ℝ) :
      Real.cos (2 * Real.pi * u + (θ - Real.pi / 2)) = Real.sin (2 * Real.pi * u + θ) := by
    have heq : 2 * Real.pi * u + (θ - Real.pi / 2) = (2 * Real.pi * u + θ) - Real.pi / 2 := by
      ring
    rw [heq, Real.cos_sub_pi_div_two]
  simp_rw [hcos_shift, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two] at h
  linarith

/-- Isotropic circle case ($a = b$): $\sqrt{2}\cos(2\pi s + \theta)$ is an exact CLO eigenfunction
with eigenvalue $a^2 / 2$ for every $\theta$. -/
theorem cloIntegralOp_rotatedEllipseCurve_isotropic_cos (a θ s : ℝ) :
    cloIntegralOp unitIntervalProbMeasure (rotatedEllipseCurve a a θ)
        (fun u ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * u + θ)) s =
      (a ^ 2 / 2) * (Real.sqrt 2 * Real.cos (2 * Real.pi * s + θ)) := by
  rw [cloIntegralOp_rotatedEllipseCurve_phaseShifted_cos, Real.cos_add]; ring

/-- Isotropic circle case ($a = b$): $\sqrt{2}\sin(2\pi s + \theta)$ is an exact CLO eigenfunction
with eigenvalue $a^2 / 2$ for every $\theta$. -/
theorem cloIntegralOp_rotatedEllipseCurve_isotropic_sin (a θ s : ℝ) :
    cloIntegralOp unitIntervalProbMeasure (rotatedEllipseCurve a a θ)
        (fun u ↦ Real.sqrt 2 * Real.sin (2 * Real.pi * u + θ)) s =
      (a ^ 2 / 2) * (Real.sqrt 2 * Real.sin (2 * Real.pi * s + θ)) := by
  rw [cloIntegralOp_rotatedEllipseCurve_phaseShifted_sin, Real.sin_add]; ring

private theorem phaseShifted_cos_pi_div_four (s : ℝ) :
    Real.sqrt 2 * Real.cos (2 * Real.pi * s + Real.pi / 4) =
      Real.cos (2 * Real.pi * s) - Real.sin (2 * Real.pi * s) := by
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num), div_self two_ne_zero]
  linear_combination (Real.cos (2 * Real.pi * s) - Real.sin (2 * Real.pi * s)) * h2

/-- Closed-form anisotropic rotated-ellipse evaluation at $(a, b, \theta) = (2, 1, \pi / 4)$:
$(\mathcal{K}_{\mathcal{T}} w_1)[\boldsymbol{c}](s) = 2\cos(2\pi s) - \frac{1}{2}\sin(2\pi s)$,
whereas $w_1(s) = \cos(2\pi s) - \sin(2\pi s)$. -/
theorem cloIntegralOp_phaseShifted_rotatedEllipse_counterexample (s : ℝ) :
    cloIntegralOp unitIntervalProbMeasure (rotatedEllipseCurve 2 1 (Real.pi / 4))
        (fun u ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * u + Real.pi / 4)) s =
      2 * Real.cos (2 * Real.pi * s) - (1 / 2) * Real.sin (2 * Real.pi * s) := by
  rw [cloIntegralOp_rotatedEllipseCurve_phaseShifted_cos, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have h2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num), div_self two_ne_zero]
  linear_combination
    (2 * Real.cos (2 * Real.pi * s) - (1 / 2) * Real.sin (2 * Real.pi * s)) * h2

/-- Pointwise disproof on $[0, 1]$: for $(a, b, \theta) = (2, 1, \pi / 4)$, the
phase-shifted function $\sqrt{2}\cos(2\pi s + \pi / 4)$ is not an eigenfunction of
`cloIntegralOp` on $[0, 1]$. -/
theorem not_cloEigenfunc_phaseShifted_rotatedEllipse :
    ¬ ∃ lam : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      cloIntegralOp unitIntervalProbMeasure (rotatedEllipseCurve 2 1 (Real.pi / 4))
        (fun u ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * u + Real.pi / 4)) s =
        lam * (Real.sqrt 2 * Real.cos (2 * Real.pi * s + Real.pi / 4)) := by
  rintro ⟨lam, hlam⟩
  have h0 := hlam 0 ⟨le_rfl, zero_le_one⟩
  rw [cloIntegralOp_phaseShifted_rotatedEllipse_counterexample, phaseShifted_cos_pi_div_four] at h0
  simp only [mul_zero, Real.cos_zero, Real.sin_zero] at h0
  have hq := hlam (1 / 4) ⟨by norm_num, by norm_num⟩
  rw [cloIntegralOp_phaseShifted_rotatedEllipse_counterexample, phaseShifted_cos_pi_div_four] at hq
  have hpi2 : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  rw [hpi2, Real.cos_pi_div_two, Real.sin_pi_div_two] at hq
  linarith

/-- $L^2([0, 1])$-almost-everywhere disproof: for $(a, b, \theta) =
(2, 1, \pi / 4)$, $\sqrt{2}\cos(2\pi s + \pi / 4)$ is not an almost-everywhere eigenfunction of
`cloIntegralOp` under `unitIntervalProbMeasure`. -/
theorem not_ae_cloEigenfunc_phaseShifted_rotatedEllipse :
    ¬ ∃ lam : ℝ,
      cloIntegralOp unitIntervalProbMeasure (rotatedEllipseCurve 2 1 (Real.pi / 4))
          (fun u ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * u + Real.pi / 4)) =ᵐ[
        unitIntervalProbMeasure]
        fun s ↦ lam * (Real.sqrt 2 * Real.cos (2 * Real.pi * s + Real.pi / 4)) := by
  rintro ⟨lam, hae⟩
  have hcos_int : (∫ s in (0 : ℝ)..1, Real.cos (2 * Real.pi * s) *
        (2 * Real.cos (2 * Real.pi * s) + (-(1 / 2)) * Real.sin (2 * Real.pi * s))) =
      ∫ s in (0 : ℝ)..1, Real.cos (2 * Real.pi * s) *
        (lam * Real.cos (2 * Real.pi * s) + (-lam) * Real.sin (2 * Real.pi * s)) := by
    rw [← integral_unitIntervalProbMeasure, ← integral_unitIntervalProbMeasure]
    refine integral_congr_ae ?_; filter_upwards [hae] with s hs
    rw [cloIntegralOp_phaseShifted_rotatedEllipse_counterexample,
      phaseShifted_cos_pi_div_four] at hs
    linear_combination Real.cos (2 * Real.pi * s) * hs
  have hsin_int : (∫ s in (0 : ℝ)..1, Real.sin (2 * Real.pi * s) *
        (2 * Real.cos (2 * Real.pi * s) + (-(1 / 2)) * Real.sin (2 * Real.pi * s))) =
      ∫ s in (0 : ℝ)..1, Real.sin (2 * Real.pi * s) *
        (lam * Real.cos (2 * Real.pi * s) + (-lam) * Real.sin (2 * Real.pi * s)) := by
    rw [← integral_unitIntervalProbMeasure, ← integral_unitIntervalProbMeasure]
    refine integral_congr_ae ?_; filter_upwards [hae] with s hs
    rw [cloIntegralOp_phaseShifted_rotatedEllipse_counterexample,
      phaseShifted_cos_pi_div_four] at hs
    linear_combination Real.sin (2 * Real.pi * s) * hs
  rw [intervalIntegral_linComb_mul_cos, intervalIntegral_linComb_mul_cos] at hcos_int
  rw [intervalIntegral_linComb_mul_sin, intervalIntegral_linComb_mul_sin] at hsin_int
  linarith

/-- Symmetric positive-definite polar scale matrix
$P(a, b, \theta) = R(\theta)\,\mathrm{diag}(a / \sqrt{2}, b / \sqrt{2})\,R(\theta)^{\top}$. -/
@[expose] def rotatedEllipseScaleMatrix (a b θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  planarRotationMatrix θ * Matrix.diagonal ![a / Real.sqrt 2, b / Real.sqrt 2] *
    (planarRotationMatrix θ)ᵀ

theorem rotatedEllipseScaleMatrix_def (a b θ : ℝ) :
    rotatedEllipseScaleMatrix a b θ =
      planarRotationMatrix θ * Matrix.diagonal ![a / Real.sqrt 2, b / Real.sqrt 2] *
        (planarRotationMatrix θ)ᵀ := rfl

/-- For positive semi-axes $a > 0$ and $b > 0$, `rotatedEllipseScaleMatrix a b θ ∈ spdCone 2`. -/
theorem rotatedEllipseScaleMatrix_mem_spdCone {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    rotatedEllipseScaleMatrix a b θ ∈ spdCone 2 := by
  rw [mem_spdCone_iff, posDef_iff_dotProduct_mulVec]
  let R := planarRotationMatrix θ
  let D := Matrix.diagonal ![a / Real.sqrt 2, b / Real.sqrt 2]
  have hRRt : R * Rᵀ = 1 := by
    simpa [R, star_eq_conjTranspose] using (planarRotationMatrix_mem_orthogonalGroup θ).2
  have hsymm : (rotatedEllipseScaleMatrix a b θ).IsHermitian := by
    rw [isHermitian_iff_isSymm]; change (R * D * Rᵀ)ᵀ = R * D * Rᵀ
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  refine ⟨hsymm, fun x hx ↦ ?_⟩
  change 0 < x ⬝ᵥ ((R * D * Rᵀ) *ᵥ x)
  let y : Fin 2 → ℝ := Rᵀ *ᵥ x
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx (by
    have h1 : R *ᵥ y = x := by dsimp [y]; rw [mulVec_mulVec, hRRt, one_mulVec]
    rw [← h1, hy0, mulVec_zero])
  have hquad : x ⬝ᵥ ((R * D * Rᵀ) *ᵥ x) =
      (a / Real.sqrt 2) * (y 0) ^ 2 + (b / Real.sqrt 2) * (y 1) ^ 2 := by
    have hstep : x ⬝ᵥ ((R * D * Rᵀ) *ᵥ x) = y ⬝ᵥ (D *ᵥ y) := by
      dsimp [y]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose]
    rw [hstep]
    simp only [D, dotProduct, mulVec, diagonal_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero, zero_ne_one, cons_val_zero, cons_val_one]
    ring
  rw [hquad]
  have ha' : 0 < a / Real.sqrt 2 := div_pos ha (Real.sqrt_pos.mpr (by norm_num))
  have hb' : 0 < b / Real.sqrt 2 := div_pos hb (Real.sqrt_pos.mpr (by norm_num))
  have hy_cases : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
    by_contra h; exact hy_ne (funext fun i ↦ by fin_cases i <;> tauto)
  rcases hy_cases with hy0 | hy1
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (sq_pos_of_ne_zero hy0))
      (mul_nonneg hb'.le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha'.le (sq_nonneg _))
      (mul_pos hb' (sq_pos_of_ne_zero hy1))

/-- Polar continuous separable shape tensor factorization of `rotatedEllipseCurve`: the rotated
ellipse equals $P(a, b, \theta) \widetilde{\boldsymbol{w}}(s; \theta)$ where
$P(a, b, \theta) \in S^2_{++}$ and $\widetilde{\boldsymbol{w}}(s; \theta) =
(\sqrt{2}\cos(2\pi s + \theta), \sqrt{2}\sin(2\pi s + \theta))^{\top}$. -/
theorem rotatedEllipseCurve_eq_scaleMatrix_mulVec_phaseShifted (a b θ s : ℝ) :
    rotatedEllipseCurve a b θ s =
      WithLp.toLp 2 (rotatedEllipseScaleMatrix a b θ *ᵥ
        ![Real.sqrt 2 * Real.cos (2 * Real.pi * s + θ),
          Real.sqrt 2 * Real.sin (2 * Real.pi * s + θ)]) := by
  rw [← planarRotationMatrix_mulVec_eigenfunc_pair θ s, rotatedEllipseScaleMatrix_def]
  have hRtR : (planarRotationMatrix θ)ᵀ * planarRotationMatrix θ = 1 := by
    simpa [star_eq_conjTranspose] using (planarRotationMatrix_mem_orthogonalGroup θ).1
  have hvec : (planarRotationMatrix θ * Matrix.diagonal ![a / Real.sqrt 2, b / Real.sqrt 2] *
        (planarRotationMatrix θ)ᵀ) *ᵥ
      (planarRotationMatrix θ *ᵥ
        ![Real.sqrt 2 * Real.cos (2 * Real.pi * s), Real.sqrt 2 * Real.sin (2 * Real.pi * s)]) =
      planarRotationMatrix θ *ᵥ
        ![a * Real.cos (2 * Real.pi * s), b * Real.sin (2 * Real.pi * s)] := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hRtR, Matrix.mul_one, ← mulVec_mulVec]
    congr 1; ext i
    have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    fin_cases i <;> · simp [mulVec_diagonal]; field_simp [hsqrt]
  rw [rotatedEllipseCurve, hvec]

end Papers.arxiv_2410_12994

end
