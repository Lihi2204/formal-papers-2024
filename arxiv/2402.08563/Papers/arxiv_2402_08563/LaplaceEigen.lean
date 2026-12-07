module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Mukherjee, Melissa M. Stadt, Lena
   Podina, Mohammad Kohandel, Jun Liu, "Denoising Diffusion Restoration Tackles Forward and
   Inverse Problems for the Laplace Operator", arXiv:2402.08563 (v2),
   https://arxiv.org/abs/2402.08563v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_08563.LaplaceDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Eigenvalues, Eigenfunctions, and Continuous 2D DST of the Laplace Operator on $[0, 1]^2$

This module formalizes the Dirichlet eigenfunctions and eigenvalues of the two-dimensional Laplace
operator $\Delta = \partial_x^2 + \partial_y^2$ on $\Omega = [0, 1]^2$, both directions of the
separation-of-variables classification (Proposition 1 and Appendix A), $L^2(\Omega)$ orthogonality
and normalization, the boundary gradient bound, the continuous 2D discrete sine transform (DST)
projection with Green's second identity $\langle \Delta u, u_{n,m} \rangle_\Omega =
\lambda_{n,m} \langle u, u_{n,m} \rangle_\Omega$, and the spectral variance coefficient
$\overline{\mathbf{K}}^{(n,m)}$.

## Main declarations

* `Papers.arxiv_2402_08563.eigenfunction1D`, `eigenvalue1D`, `eigenfunction2D`, `eigenvalue2D`:
  the 1D and 2D Dirichlet eigenfunctions $u_{n,m}(x, y) = \sin(n\pi x)\sin(m\pi y)$ and
  eigenvalues $\lambda_{n,m} = -(n\pi)^2 - (m\pi)^2$.
* `Papers.arxiv_2402_08563.isPoissonSolution_eigenfunction2D`: forward direction of
  Proposition 1 (smooth $C^\infty$ eigenfunctions solve $\Delta u_{n,m} = \lambda_{n,m} u_{n,m}$
  with $u_{n,m} = 0$ on $\partial\Omega$).
* `Papers.arxiv_2402_08563.eigenfunction1D_classification`,
  `Papers.arxiv_2402_08563.prop_eigenpow_separable_classification`,
  `Papers.arxiv_2402_08563.prop_eigenpow_separable_nonvacuity`,
  `Papers.arxiv_2402_08563.prop_eigenpow_nonseparable_counterexample`: converse direction of
  Proposition 1 (Appendix A) classifying nontrivial $C([0, 1]^2) \cap C^2((0, 1)^2)$ separable
  Dirichlet eigenfunctions, its joint non-vacuity witness, and a non-separable superposition
  eigenfunction counterexample.
* `Papers.arxiv_2402_08563.gradNorm_eigenfunction2D_le_on_boundary`: on $\partial\Omega$,
  $\|\nabla u_{n,m}(x, y)\| \le \pi \max(n, m)$.
* `Papers.arxiv_2402_08563.integral_eigenfunction2D_sq`, `integral_eigenfunction2D_mul_of_ne`:
  $L^2([0, 1]^2)$ normalization ($1/4$) and orthogonality of $u_{n,m}$.
* `Papers.arxiv_2402_08563.dst2D`, `dst2D_laplacian2D`,
  `dst2D_eq_eigenvalue2D_mul_of_isPoissonSolution`,
  `prop_eigenpow_eigenvalue_of_dst2D_ne_zero`: continuous 2D DST projection, Green's second
  identity on $[0, 1]^2$, and spectral discreteness for arbitrary $C^2([0, 1]^2)$ eigenfunctions.
* `Papers.arxiv_2402_08563.dstVarianceFactor`, `dstVarianceCoeff`,
  `dstVarianceCoeff_le_one_sixtyFour`: spectral variance coefficient and its maximum at $(1, 64)$
  over $\{1, \dots, 64\}^2$.

## Source correspondence

* `thm:eigenpow` (`colt2024-sample.tex:135`): `eigenfunction2D`, `eigenvalue2D`,
  `eigenfunction2D_isDirichletZero`, `laplacian2D_eigenfunction2D`,
  `isPoissonSolution_eigenfunction2D`, `prop_eigenpow_separable_classification`,
  `prop_eigenpow_separable_nonvacuity`, `prop_eigenpow_nonseparable_counterexample`,
  `prop_eigenpow_eigenvalue_of_dst2D_ne_zero`
* `app:pf_eigenpow` (`colt2024-sample.tex:464`): `eigenfunction1D_classification`,
  `prop_eigenpow_separable_classification`
* `eq:forward_dst_u`, `eq:forward_dst_f` (`colt2024-sample.tex:219`): `dst2D`, `dst2D_laplacian2D`,
  `dst2D_eq_eigenvalue2D_mul_of_isPoissonSolution`
* Section 3 variance coefficient (`colt2024-sample.tex:225–228`): `dstVarianceFactor`,
  `dstVarianceCoeff`, `dstVarianceCoeff_le_one_sixtyFour`

## Formalization notes

None in this module. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_08563

open Filter MeasureTheory Set Topology
open scoped Real Interval

/-! ### 1. 1D and 2D Dirichlet eigenfunctions and eigenvalues -/

/-- One-dimensional Dirichlet eigenfunction $X_n(x) = \sin(n\pi x)$ on $[0, 1]$. -/
noncomputable def eigenfunction1D (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((n : ℝ) * Real.pi * x)

theorem eigenfunction1D_def (n : ℕ) (x : ℝ) :
    eigenfunction1D n x = Real.sin ((n : ℝ) * Real.pi * x) := by rfl

/-- One-dimensional Dirichlet eigenvalue $\lambda_{1,n} = -(n\pi)^2$. -/
noncomputable def eigenvalue1D (n : ℕ) : ℝ :=
  -((n : ℝ) * Real.pi) ^ 2

theorem eigenvalue1D_def (n : ℕ) : eigenvalue1D n = -((n : ℝ) * Real.pi) ^ 2 := by rfl

/-- $X_n(0) = \sin(0) = 0$. -/
@[simp]
theorem eigenfunction1D_zero (n : ℕ) : eigenfunction1D n 0 = 0 := by
  simp [eigenfunction1D_def]

/-- $X_n(1) = \sin(n\pi) = 0$. -/
@[simp]
theorem eigenfunction1D_one (n : ℕ) : eigenfunction1D n 1 = 0 := by
  simp [eigenfunction1D_def, Real.sin_nat_mul_pi]

/-- Each 1D eigenfunction $X_n(x) = \sin(n\pi x)$ is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_eigenfunction1D (n : ℕ) : ContDiff ℝ ⊤ (eigenfunction1D n) := by
  have hfun : eigenfunction1D n = fun x : ℝ ↦ Real.sin ((n : ℝ) * Real.pi * x) := by
    ext x
    exact eigenfunction1D_def n x
  rw [hfun]
  exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- First derivative $X_n'(x) = n\pi \cos(n\pi x)$. -/
theorem hasDerivAt_eigenfunction1D (n : ℕ) (x : ℝ) :
    HasDerivAt (eigenfunction1D n) ((n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * x)) x := by
  have hfun : eigenfunction1D n = fun t : ℝ ↦ Real.sin ((n : ℝ) * Real.pi * t) := by
    ext t
    exact eigenfunction1D_def n t
  rw [hfun]
  have hinner : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * Real.pi * t) ((n : ℝ) * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi)
  convert hinner.sin using 1
  ring

theorem deriv_eigenfunction1D (n : ℕ) (x : ℝ) :
    deriv (eigenfunction1D n) x = (n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * x) :=
  (hasDerivAt_eigenfunction1D n x).deriv

/-- Second derivative $X_n''(x) = -(n\pi)^2 \sin(n\pi x) = \lambda_{1,n} X_n(x)$. -/
theorem deriv2_eigenfunction1D (n : ℕ) (x : ℝ) :
    deriv (deriv (eigenfunction1D n)) x = eigenvalue1D n * eigenfunction1D n x := by
  have h1 : deriv (eigenfunction1D n) =
      fun t ↦ (n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * t) := by
    ext t
    exact deriv_eigenfunction1D n t
  rw [h1]
  have hinner : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * Real.pi * t) ((n : ℝ) * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi)
  have hmul := (hinner.cos).const_mul ((n : ℝ) * Real.pi)
  rw [hmul.deriv, eigenvalue1D_def, eigenfunction1D_def]
  ring

/-- Two-dimensional Dirichlet eigenfunctions of the Laplace operator on $\Omega = [0, 1]^2$:
$u_{n,m}(x, y) = \sin(n\pi x)\sin(m\pi y)$. -/
noncomputable def eigenfunction2D (n m : ℕ) (p : ℝ × ℝ) : ℝ :=
  Real.sin ((n : ℝ) * Real.pi * p.1) * Real.sin ((m : ℝ) * Real.pi * p.2)

theorem eigenfunction2D_def (n m : ℕ) (p : ℝ × ℝ) :
    eigenfunction2D n m p =
      Real.sin ((n : ℝ) * Real.pi * p.1) * Real.sin ((m : ℝ) * Real.pi * p.2) := by rfl

theorem eigenfunction2D_eq_mul_eigenfunction1D (n m : ℕ) (p : ℝ × ℝ) :
    eigenfunction2D n m p = eigenfunction1D n p.1 * eigenfunction1D m p.2 := by rfl

/-- Each 2D eigenfunction $u_{n,m}(x, y) = \sin(n\pi x)\sin(m\pi y)$ is smooth ($C^\infty$) on
$\mathbb{R}^2$. -/
theorem contDiff_eigenfunction2D (n m : ℕ) : ContDiff ℝ ⊤ (eigenfunction2D n m) := by
  have hfun : eigenfunction2D n m = fun p : ℝ × ℝ ↦
      eigenfunction1D n p.1 * eigenfunction1D m p.2 := by
    ext p
    exact eigenfunction2D_eq_mul_eigenfunction1D n m p
  rw [hfun]
  exact ((contDiff_eigenfunction1D n).comp contDiff_fst).mul
    ((contDiff_eigenfunction1D m).comp contDiff_snd)

/-- Two-dimensional Dirichlet eigenvalues of the Laplace operator on $\Omega = [0, 1]^2$:
$\lambda_{n,m} = -(n\pi)^2 - (m\pi)^2$. -/
noncomputable def eigenvalue2D (n m : ℕ) : ℝ :=
  -((n : ℝ) * Real.pi) ^ 2 - ((m : ℝ) * Real.pi) ^ 2

theorem eigenvalue2D_def (n m : ℕ) :
    eigenvalue2D n m = -((n : ℝ) * Real.pi) ^ 2 - ((m : ℝ) * Real.pi) ^ 2 := by rfl

theorem eigenvalue2D_eq_add_eigenvalue1D (n m : ℕ) :
    eigenvalue2D n m = eigenvalue1D n + eigenvalue1D m := by
  simp [eigenvalue2D_def, eigenvalue1D_def, sub_eq_add_neg]

theorem eigenvalue2D_eq_neg_pi_sq_mul (n m : ℕ) :
    eigenvalue2D n m = -(Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) := by
  rw [eigenvalue2D_def]
  ring

theorem eigenvalue2D_comm (n m : ℕ) : eigenvalue2D n m = eigenvalue2D m n := by
  rw [eigenvalue2D_def, eigenvalue2D_def]
  ring

/-- All Dirichlet eigenvalues satisfy $\lambda_{n,m} \le 0$. -/
theorem eigenvalue2D_nonpos (n m : ℕ) : eigenvalue2D n m ≤ 0 := by
  rw [eigenvalue2D_eq_neg_pi_sq_mul]
  have : 0 ≤ Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) := by positivity
  linarith

/-- For any positive mode index ($n \ge 1$ or $m \ge 1$), $\lambda_{n,m} < 0$. -/
theorem eigenvalue2D_neg {n m : ℕ} (h : 0 < n ∨ 0 < m) : eigenvalue2D n m < 0 := by
  rw [eigenvalue2D_eq_neg_pi_sq_mul]
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hnm : 0 < (n : ℝ) ^ 2 + (m : ℝ) ^ 2 := by
    rcases h with hn | hm
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      positivity
    · have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      positivity
  linarith [mul_pos hpi hnm]

/-- For positive mode indices $n \ge 1$ (or $m \ge 1$), the eigenvalue $\lambda_{n,m}$ is
nonzero. -/
theorem eigenvalue2D_ne_zero {n m : ℕ} (h : 0 < n ∨ 0 < m) : eigenvalue2D n m ≠ 0 :=
  (eigenvalue2D_neg h).ne

/-- Magnitude of the 2D Dirichlet eigenvalue: $|\lambda_{n,m}| = \pi^2 (n^2 + m^2)$. -/
theorem abs_eigenvalue2D (n m : ℕ) :
    |eigenvalue2D n m| = Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) := by
  rw [abs_of_nonpos (eigenvalue2D_nonpos n m), eigenvalue2D_eq_neg_pi_sq_mul, neg_neg]

theorem abs_eigenvalue2D_pos {n m : ℕ} (h : 0 < n ∨ 0 < m) :
    0 < |eigenvalue2D n m| :=
  abs_pos.mpr (eigenvalue2D_ne_zero h)

/-- Each eigenfunction $u_{n,m}(x, y) = \sin(n\pi x)\sin(m\pi y)$ satisfies the homogeneous
Dirichlet boundary condition $u_{n,m} = 0$ on $\partial\Omega$. -/
theorem eigenfunction2D_isDirichletZero (n m : ℕ) :
    IsDirichletZero (eigenfunction2D n m) := by
  rw [isDirichletZero_iff]
  intro p hp
  rcases (mem_unitSquareBoundary_iff.mp hp).2 with hx0 | hx1 | hy0 | hy1
  · simp [eigenfunction2D_eq_mul_eigenfunction1D, hx0]
  · simp [eigenfunction2D_eq_mul_eigenfunction1D, hx1]
  · simp [eigenfunction2D_eq_mul_eigenfunction1D, hy0]
  · simp [eigenfunction2D_eq_mul_eigenfunction1D, hy1]

/-- First partial derivative $\partial_x u_{n,m}(x, y) = n\pi \cos(n\pi x)\sin(m\pi y)$. -/
theorem partialX_eigenfunction2D (n m : ℕ) (p : ℝ × ℝ) :
    partialX (eigenfunction2D n m) p =
      (n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * p.1) *
        Real.sin ((m : ℝ) * Real.pi * p.2) := by
  have hfun : eigenfunction2D n m = fun q ↦ eigenfunction1D n q.1 * eigenfunction1D m q.2 := by
    ext q
    exact eigenfunction2D_eq_mul_eigenfunction1D n m q
  rw [hfun, partialX_mul_separable, deriv_eigenfunction1D, eigenfunction1D_def]

/-- First partial derivative $\partial_y u_{n,m}(x, y) = m\pi \sin(n\pi x)\cos(m\pi y)$. -/
theorem partialY_eigenfunction2D (n m : ℕ) (p : ℝ × ℝ) :
    partialY (eigenfunction2D n m) p =
      (m : ℝ) * Real.pi * Real.sin ((n : ℝ) * Real.pi * p.1) *
        Real.cos ((m : ℝ) * Real.pi * p.2) := by
  have hfun : eigenfunction2D n m = fun q ↦ eigenfunction1D n q.1 * eigenfunction1D m q.2 := by
    ext q
    exact eigenfunction2D_eq_mul_eigenfunction1D n m q
  rw [hfun, partialY_mul_separable, deriv_eigenfunction1D, eigenfunction1D_def]
  ring

/-- Gradient vector of $u_{n,m}$:
$\nabla u_{n,m}(x, y) = (n\pi \cos(n\pi x)\sin(m\pi y), m\pi \sin(n\pi x)\cos(m\pi y))$. -/
theorem grad2D_eigenfunction2D (n m : ℕ) (p : ℝ × ℝ) :
    grad2D (eigenfunction2D n m) p =
      ((n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * p.1) *
        Real.sin ((m : ℝ) * Real.pi * p.2),
       (m : ℝ) * Real.pi * Real.sin ((n : ℝ) * Real.pi * p.1) *
        Real.cos ((m : ℝ) * Real.pi * p.2)) := by
  rw [grad2D_def, partialX_eigenfunction2D, partialY_eigenfunction2D]

/-- On the boundary $\partial\Omega$ of the unit square $[0, 1]^2$, the Euclidean norm of the
gradient $\nabla u_{n,m}$ is bounded above by $\pi \max(n, m)$. -/
theorem gradNorm_eigenfunction2D_le_on_boundary (n m : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ unitSquareBoundary) :
    gradNorm (eigenfunction2D n m) p ≤ Real.pi * (max n m : ℝ) := by
  rw [gradNorm_def, gradNormSq_def, partialX_eigenfunction2D, partialY_eigenfunction2D]
  have hmax_n : (n : ℝ) ≤ (max n m : ℝ) := by exact_mod_cast le_max_left n m
  have hmax_m : (m : ℝ) ≤ (max n m : ℝ) := by exact_mod_cast le_max_right n m
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hsq_le : ∀ {k : ℕ} {a b : ℝ}, (k : ℝ) ≤ (max n m : ℝ) → a ^ 2 ≤ 1 → b ^ 2 ≤ 1 →
      ((k : ℝ) * Real.pi * a * b) ^ 2 ≤ (Real.pi * (max n m : ℝ)) ^ 2 := by
    intro k a b hk ha hb
    have hab : a ^ 2 * b ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
    calc
      ((k : ℝ) * Real.pi * a * b) ^ 2 = (Real.pi * k) ^ 2 * (a ^ 2 * b ^ 2) := by ring
      _ ≤ (Real.pi * k) ^ 2 * 1 := by gcongr
      _ = (Real.pi * k) ^ 2 := mul_one _
      _ ≤ (Real.pi * (max n m : ℝ)) ^ 2 := by gcongr
  have hx_case : Real.sin ((n : ℝ) * Real.pi * p.1) = 0 →
      Real.sqrt (((n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * p.1) *
        Real.sin ((m : ℝ) * Real.pi * p.2)) ^ 2 +
        ((m : ℝ) * Real.pi * Real.sin ((n : ℝ) * Real.pi * p.1) *
          Real.cos ((m : ℝ) * Real.pi * p.2)) ^ 2) ≤ Real.pi * (max n m : ℝ) := by
    intro hsin
    rw [hsin, mul_zero, zero_mul, zero_pow two_ne_zero, add_zero]
    exact Real.sqrt_le_iff.mpr
      ⟨by positivity, hsq_le hmax_n (Real.cos_sq_le_one _) (Real.sin_sq_le_one _)⟩
  have hy_case : Real.sin ((m : ℝ) * Real.pi * p.2) = 0 →
      Real.sqrt (((n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * p.1) *
        Real.sin ((m : ℝ) * Real.pi * p.2)) ^ 2 +
        ((m : ℝ) * Real.pi * Real.sin ((n : ℝ) * Real.pi * p.1) *
          Real.cos ((m : ℝ) * Real.pi * p.2)) ^ 2) ≤ Real.pi * (max n m : ℝ) := by
    intro hsin
    rw [hsin, mul_zero, zero_pow two_ne_zero, zero_add]
    exact Real.sqrt_le_iff.mpr
      ⟨by positivity, hsq_le hmax_m (Real.sin_sq_le_one _) (Real.cos_sq_le_one _)⟩
  rcases (mem_unitSquareBoundary_iff.mp hp).2 with hx0 | hx1 | hy0 | hy1
  · exact hx_case (by simp [hx0])
  · exact hx_case (by simp [hx1, Real.sin_nat_mul_pi])
  · exact hy_case (by simp [hy0])
  · exact hy_case (by simp [hy1, Real.sin_nat_mul_pi])

/-- Second partial derivative $\partial_x^2 u_{n,m}(x, y) = -(n\pi)^2 u_{n,m}(x, y)$. -/
theorem partialXX_eigenfunction2D (n m : ℕ) (p : ℝ × ℝ) :
    partialXX (eigenfunction2D n m) p = -((n : ℝ) * Real.pi) ^ 2 * eigenfunction2D n m p := by
  have hfun : eigenfunction2D n m = fun q ↦ eigenfunction1D n q.1 * eigenfunction1D m q.2 := by
    ext q
    exact eigenfunction2D_eq_mul_eigenfunction1D n m q
  rw [hfun, partialXX_mul_separable, deriv2_eigenfunction1D, eigenvalue1D_def]
  ring

/-- Second partial derivative $\partial_y^2 u_{n,m}(x, y) = -(m\pi)^2 u_{n,m}(x, y)$. -/
theorem partialYY_eigenfunction2D (n m : ℕ) (p : ℝ × ℝ) :
    partialYY (eigenfunction2D n m) p = -((m : ℝ) * Real.pi) ^ 2 * eigenfunction2D n m p := by
  have hfun : eigenfunction2D n m = fun q ↦ eigenfunction1D n q.1 * eigenfunction1D m q.2 := by
    ext q
    exact eigenfunction2D_eq_mul_eigenfunction1D n m q
  rw [hfun, partialYY_mul_separable, deriv2_eigenfunction1D, eigenvalue1D_def]
  ring

/-- The functions $u_{n,m}(x, y) = \sin(n\pi x)\sin(m\pi y)$ are eigenfunctions of the 2D Laplace
operator $\Delta$ with eigenvalues $\lambda_{n,m} = -(n\pi)^2 - (m\pi)^2$:
$\Delta u_{n,m}(x, y) = \lambda_{n,m} u_{n,m}(x, y)$. -/
theorem laplacian2D_eigenfunction2D (n m : ℕ) (p : ℝ × ℝ) :
    laplacian2D (eigenfunction2D n m) p = eigenvalue2D n m * eigenfunction2D n m p := by
  have hfun : eigenfunction2D n m = fun q ↦ eigenfunction1D n q.1 * eigenfunction1D m q.2 := by
    ext q
    exact eigenfunction2D_eq_mul_eigenfunction1D n m q
  rw [hfun, laplacian2D_separable_eigenfunction (deriv2_eigenfunction1D n p.1)
    (deriv2_eigenfunction1D m p.2), ← eigenvalue2D_eq_add_eigenvalue1D]

/-- Each eigenfunction pair $(u_{n,m}, \lambda_{n,m} u_{n,m})$ solves the classical
homogeneous Dirichlet Poisson problem on $\Omega = [0, 1]^2$. -/
theorem isPoissonSolution_eigenfunction2D (n m : ℕ) :
    IsPoissonSolution (eigenfunction2D n m)
      (fun p ↦ eigenvalue2D n m * eigenfunction2D n m p) :=
  isPoissonSolution_of_contDiffOn ((contDiff_eigenfunction2D n m).of_le le_top).contDiffOn
    (eigenfunction2D_isDirichletZero n m) fun p _ ↦ laplacian2D_eigenfunction2D n m p

/-! ### 2. Converse classification by separation of variables -/

private theorem hasDerivAt_of_contDiffOn_Icc {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt f (derivWithin f (Icc (0 : ℝ) 1) x) x := by
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self
  have hdiff : DifferentiableAt ℝ f x :=
    (hf.contDiffAt hnhds).differentiableAt (by decide)
  rw [derivWithin_of_mem_nhds hnhds]
  exact hdiff.hasDerivAt

private theorem hasDerivAt_derivWithin_of_contDiffOn_Icc {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (derivWithin f (Icc (0 : ℝ) 1)) (deriv (deriv f) x) x := by
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self
  have hf_at : ContDiffAt ℝ 2 f x := hf.contDiffAt hnhds
  have hdiff' : DifferentiableAt ℝ (deriv f) x :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x
      ((hf_at.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
  have heq : derivWithin f (Icc (0 : ℝ) 1) =ᶠ[𝓝 x] deriv f := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact derivWithin_of_mem_nhds
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
  exact hdiff'.hasDerivAt.congr_of_eventuallyEq heq

private theorem const_on_Ioo_of_hasDerivAt_zero {E : ℝ → ℝ}
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt E 0 x)
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) : E a = E b := by
  wlog hab : a ≤ b
  · exact (this hderiv hb ha (le_of_not_ge hab)).symm
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · have hcont : ContinuousOn E (Icc a b) := fun t ht ↦
      (hderiv t ⟨lt_of_lt_of_le ha.1 ht.1,
        lt_of_le_of_lt ht.2 hb.2⟩).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope E (fun _ ↦ 0) hlt hcont
        (fun t ht ↦ hderiv t ⟨lt_trans ha.1 ht.1, lt_trans ht.2 hb.2⟩) with ⟨c, _, hc⟩
    have hsub : (E b - E a) / (b - a) = 0 := hc.symm
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hsub).resolve_right (sub_pos.mpr hlt).ne')).symm

/-- One-dimensional Sturm-Liouville classification on $[0, 1]$: any nontrivial function
$X \in C([0, 1]) \cap C^2((0, 1))$ satisfying $X'' = \mu X$ on $(0, 1)$ and $X(0) = X(1) = 0$ is
a nonzero scalar multiple of $X_n(x) = \sin(n\pi x)$ with $\mu = \lambda_{1,n} = -(n\pi)^2$ for
some $n \ge 1$. -/
theorem eigenfunction1D_classification {X : ℝ → ℝ} {μ : ℝ}
    (hX_cont : ContinuousOn X (Icc (0 : ℝ) 1))
    (hX_cd : ContDiffOn ℝ 2 X (Ioo (0 : ℝ) 1))
    (hX0 : X 0 = 0) (hX1 : X 1 = 0)
    (hX_ne : ∃ x ∈ Icc (0 : ℝ) 1, X x ≠ 0)
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv X) x = μ * X x) :
    ∃ n : ℕ, 0 < n ∧ μ = eigenvalue1D n ∧
      ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, X x = c * eigenfunction1D n x := by
  have hX_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt X (deriv X x) x := fun x hx ↦
    ((hX_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by decide)).hasDerivAt
  have hX'_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv X) (μ * X x) x := fun x hx ↦ by
    have hf_at := hX_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)
    have hdiff : DifferentiableAt ℝ (deriv X) x :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x
        ((hf_at.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
    simpa [hode x hx] using hdiff.hasDerivAt
  have hμ_neg : μ < 0 := by
    by_contra hμ_ge
    push Not at hμ_ge
    rcases lt_or_eq_of_le hμ_ge with hμ_pos | hμ_zero
    · have hno_pos : ∀ {Y : ℝ → ℝ}, ContinuousOn Y (Icc (0 : ℝ) 1) →
          ContDiffOn ℝ 2 Y (Ioo (0 : ℝ) 1) → Y 0 = 0 → Y 1 = 0 →
          (∃ x ∈ Icc (0 : ℝ) 1, 0 < Y x) →
          (∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv Y) x = μ * Y x) → False := by
        intro Y hYc hYcd hY0 hY1 ⟨x₀, hx₀, hx₀_pos⟩ hYode
        rcases isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hYc with ⟨xₘ, hxₘ, hxₘ_max⟩
        have hY_pos : 0 < Y xₘ := lt_of_lt_of_le hx₀_pos (hxₘ_max hx₀)
        have hxₘ_oo : xₘ ∈ Ioo (0 : ℝ) 1 := by
          refine ⟨lt_of_le_of_ne hxₘ.1 ?_, lt_of_le_of_ne hxₘ.2 ?_⟩
          · intro h0; subst h0; linarith
          · intro h1; subst h1; linarith
        have hnhds := isOpen_Ioo.mem_nhds hxₘ_oo
        have hmax : IsLocalMax Y xₘ := by
          filter_upwards [hnhds] with t ht
          exact hxₘ_max (Ioo_subset_Icc_self ht)
        have hd2_le := deriv2_nonpos_of_isLocalMax hmax (hYcd.contDiffAt hnhds)
        have hd2_pos : 0 < deriv (deriv Y) xₘ := by
          rw [hYode xₘ hxₘ_oo]
          exact mul_pos hμ_pos hY_pos
        linarith
      rcases hX_ne with ⟨x₀, hx₀, hx₀_ne⟩
      rcases lt_or_gt_of_ne hx₀_ne with hx₀_neg | hx₀_pos
      · refine hno_pos hX_cont.neg hX_cd.neg (by simp [hX0]) (by simp [hX1])
          ⟨x₀, hx₀, by simp; linarith⟩ fun x hx ↦ ?_
        have h1 : deriv (-X) = -deriv X := funext fun _ ↦ deriv.neg
        rw [h1, deriv.neg]
        change -deriv (deriv X) x = μ * -X x
        rw [hode x hx]
        ring
      · exact hno_pos hX_cont hX_cd hX0 hX1 ⟨x₀, hx₀, hx₀_pos⟩ hode
    · subst hμ_zero
      have ha : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
      set c : ℝ := deriv X (1 / 2)
      have hX'_const : ∀ x ∈ Ioo (0 : ℝ) 1, deriv X x = c := fun x hx ↦
        const_on_Ioo_of_hasDerivAt_zero (fun t ht ↦ by simpa using hX'_deriv t ht) hx ha
      set d : ℝ := X (1 / 2) - c * (1 / 2)
      have hg_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ X t - c * t) 0 x :=
        fun x hx ↦ by
          have hc_d : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
            simpa using (hasDerivAt_id x).const_mul c
          simpa [hX'_const x hx] using (hX_deriv x hx).fun_sub hc_d
      have hX_oo : EqOn X (fun t ↦ c * t + d) (Ioo (0 : ℝ) 1) := fun x hx ↦ by
        have heq := const_on_Ioo_of_hasDerivAt_zero hg_deriv hx ha
        dsimp only [d] at heq ⊢
        linarith
      have hlin_cont : ContinuousOn (fun t ↦ c * t + d) (Icc (0 : ℝ) 1) := by fun_prop
      have hX_cc : EqOn X (fun t ↦ c * t + d) (Icc (0 : ℝ) 1) :=
        hX_oo.of_subset_closure hX_cont hlin_cont Ioo_subset_Icc_self
          (by rw [closure_Ioo zero_ne_one])
      have hd0 : d = 0 := by have := hX_cc ⟨le_rfl, by norm_num⟩; linarith
      have hc0 : c = 0 := by have := hX_cc ⟨by norm_num, le_rfl⟩; linarith
      rcases hX_ne with ⟨x₀, hx₀, hx₀_ne⟩
      have hx₀_eq := hX_cc hx₀
      rw [hc0, hd0] at hx₀_eq
      simp only [zero_mul, add_zero] at hx₀_eq
      exact hx₀_ne hx₀_eq
  set ω : ℝ := Real.sqrt (-μ)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by linarith)
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  have hω_sq : ω ^ 2 = -μ := Real.sq_sqrt (by linarith)
  have hμ_eq : μ = -(ω ^ 2) := by linarith
  set a : ℝ := (1 / 2 : ℝ)
  have ha : a ∈ Ioo (0 : ℝ) 1 := by norm_num [a]
  set A : ℝ := X a
  set B : ℝ := deriv X a / ω
  let Y₀ : ℝ → ℝ := fun x ↦ A * Real.cos (ω * (x - a)) + B * Real.sin (ω * (x - a))
  let Y₁ : ℝ → ℝ := fun x ↦ -A * Real.sin (ω * (x - a)) + B * Real.cos (ω * (x - a))
  let E : ℝ → ℝ := fun x ↦ (X x - Y₀ x) ^ 2 + (deriv X x / ω - Y₁ x) ^ 2
  have hE_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt E 0 x := by
    intro x hx
    have hin : HasDerivAt (fun t : ℝ ↦ ω * (t - a)) ω x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul ω
    have hY₀ : HasDerivAt Y₀ (ω * Y₁ x) x := by
      convert (hin.cos.const_mul A).fun_add (hin.sin.const_mul B) using 1
      dsimp only [Y₁]
      ring
    have hY₁ : HasDerivAt Y₁ (-ω * Y₀ x) x := by
      convert (hin.sin.const_mul (-A)).fun_add (hin.cos.const_mul B) using 1
      dsimp only [Y₀]
      ring
    have h1 := ((hX_deriv x hx).fun_sub hY₀).fun_pow 2
    have h2 := (((hX'_deriv x hx).div_const ω).fun_sub hY₁).fun_pow 2
    convert h1.fun_add h2 using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, hμ_eq]
    field_simp [hω_ne]
    ring
  have hEa : E a = 0 := by simp [E, Y₀, Y₁, A, B]
  have hX_oo : EqOn X Y₀ (Ioo (0 : ℝ) 1) := fun x hx ↦ by
    have hEx : E x = 0 := (const_on_Ioo_of_hasDerivAt_zero hE_deriv hx ha).trans hEa
    have hsq : (X x - Y₀ x) ^ 2 = 0 := by
      have h1 : 0 ≤ (X x - Y₀ x) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (deriv X x / ω - Y₁ x) ^ 2 := sq_nonneg _
      dsimp only [E] at hEx
      linarith
    linarith [sq_eq_zero_iff.mp hsq]
  have hY₀_cont : ContinuousOn Y₀ (Icc (0 : ℝ) 1) := by fun_prop
  have hX_cc : EqOn X Y₀ (Icc (0 : ℝ) 1) :=
    hX_oo.of_subset_closure hX_cont hY₀_cont Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
  set c₁ : ℝ := A * Real.cos (ω * a) - B * Real.sin (ω * a)
  set c₂ : ℝ := A * Real.sin (ω * a) + B * Real.cos (ω * a)
  have hY₀_trig : ∀ x : ℝ, Y₀ x = c₁ * Real.cos (ω * x) + c₂ * Real.sin (ω * x) := by
    intro x
    dsimp only [Y₀, c₁, c₂]
    rw [show ω * (x - a) = ω * x - ω * a by ring, Real.cos_sub, Real.sin_sub]
    ring
  have hc₁ : c₁ = 0 := by
    have h0 := hX_cc ⟨le_rfl, by norm_num⟩
    rw [hX0, hY₀_trig] at h0
    simpa using h0.symm
  have hX_eq : ∀ x ∈ Icc (0 : ℝ) 1, X x = c₂ * Real.sin (ω * x) := fun x hx ↦ by
    rw [hX_cc hx, hY₀_trig, hc₁, zero_mul, zero_add]
  have hc_ne : c₂ ≠ 0 := by
    intro hc0
    rcases hX_ne with ⟨x₀, hx₀_mem, hx₀_ne⟩
    have h0 := hX_eq x₀ hx₀_mem
    rw [hc0, zero_mul] at h0
    exact hx₀_ne h0
  have hsin_ω : Real.sin ω = 0 := by
    have h1 := hX_eq 1 ⟨by norm_num, le_rfl⟩
    rw [hX1, mul_one] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hc_ne
  rcases Real.sin_eq_zero_iff.mp hsin_ω with ⟨k, hk⟩
  have hk_pos : (0 : ℤ) < k := by
    have hcast : (0 : ℝ) < (k : ℝ) :=
      pos_of_mul_pos_left (by linarith : (0 : ℝ) < (k : ℝ) * Real.pi) Real.pi_pos.le
    exact_mod_cast hcast
  lift k to ℕ using hk_pos.le
  have hk_nat_pos : 0 < k := by exact_mod_cast hk_pos
  refine ⟨k, hk_nat_pos, ?_, c₂, hc_ne, ?_⟩
  · rw [eigenvalue1D_def, hμ_eq, ← hk]; push_cast; rfl
  · intro x hx; rw [hX_eq x hx, eigenfunction1D_def, ← hk]; push_cast; rfl

/-- Separation-of-variables classification: any nontrivial $C([0, 1]^2) \cap C^2((0, 1)^2)$
separable Dirichlet eigenfunction $u(x, y) = X(x) Y(y)$ of $\Delta$ on $[0, 1]^2$ with eigenvalue
$\mu$ satisfies $\mu = \lambda_{n,m} = -(n\pi)^2 - (m\pi)^2$ and $u = c\, u_{n,m}$ on $[0, 1]^2$
for some integers $n, m \ge 1$ and nonzero scalar $c \ne 0$. -/
theorem prop_eigenpow_separable_classification {X Y : ℝ → ℝ} {μ : ℝ}
    (hsol : IsPoissonSolution (fun p ↦ X p.1 * Y p.2) (fun p ↦ μ * (X p.1 * Y p.2)))
    (hne : ∃ p ∈ unitSquare, X p.1 * Y p.2 ≠ 0) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ μ = eigenvalue2D n m ∧
      ∃ c : ℝ, c ≠ 0 ∧ ∀ p ∈ unitSquare, X p.1 * Y p.2 = c * eigenfunction2D n m p := by
  rw [isPoissonSolution_iff] at hsol
  rcases hsol with ⟨hcont, hcd, hbd, hlap⟩
  rw [isDirichletZero_iff] at hbd
  rcases hne with ⟨p₀, hp₀_sq, hp₀_ne⟩
  have hp₀_int : p₀ ∈ unitSquareInterior := by
    rcases mem_unitSquareInterior_or_mem_unitSquareBoundary hp₀_sq with hint | hbd_mem
    · exact hint
    · exact absurd (hbd p₀ hbd_mem) hp₀_ne
  have hX_p₀_ne : X p₀.1 ≠ 0 := left_ne_zero_of_mul hp₀_ne
  have hY_p₀_ne : Y p₀.2 ≠ 0 := right_ne_zero_of_mul hp₀_ne
  have hp₀_x_mem : p₀.1 ∈ Ioo (0 : ℝ) 1 := (mem_unitSquareInterior_iff.mp hp₀_int).1
  have hp₀_y_mem : p₀.2 ∈ Ioo (0 : ℝ) 1 := (mem_unitSquareInterior_iff.mp hp₀_int).2
  have hX_cont : ContinuousOn X (Icc (0 : ℝ) 1) := by
    have hs : ContinuousOn (fun x ↦ X x * Y p₀.2) (Icc (0 : ℝ) 1) :=
      hcont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx ↦ mem_unitSquare_iff.mpr ⟨hx, Ioo_subset_Icc_self hp₀_y_mem⟩)
    have hsc : ContinuousOn (fun x ↦ (Y p₀.2)⁻¹ * (X x * Y p₀.2)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul hs
    have heq : (fun x ↦ (Y p₀.2)⁻¹ * (X x * Y p₀.2)) = X := by ext x; field_simp [hY_p₀_ne]
    rwa [heq] at hsc
  have hX_cd : ContDiffOn ℝ 2 X (Ioo (0 : ℝ) 1) := by
    have hs : ContDiffOn ℝ 2 (fun x ↦ X x * Y p₀.2) (Ioo (0 : ℝ) 1) :=
      hcd.comp (contDiffOn_id.prodMk contDiffOn_const)
        (fun x hx ↦ mem_unitSquareInterior_iff.mpr ⟨hx, hp₀_y_mem⟩)
    have hsc : ContDiffOn ℝ 2 (fun x ↦ (Y p₀.2)⁻¹ * (X x * Y p₀.2)) (Ioo (0 : ℝ) 1) :=
      contDiffOn_const.mul hs
    have heq : (fun x ↦ (Y p₀.2)⁻¹ * (X x * Y p₀.2)) = X := by ext x; field_simp [hY_p₀_ne]
    rwa [heq] at hsc
  have hY_cont : ContinuousOn Y (Icc (0 : ℝ) 1) := by
    have hs : ContinuousOn (fun y ↦ X p₀.1 * Y y) (Icc (0 : ℝ) 1) :=
      hcont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hy ↦ mem_unitSquare_iff.mpr ⟨Ioo_subset_Icc_self hp₀_x_mem, hy⟩)
    have hsc : ContinuousOn (fun y ↦ (X p₀.1)⁻¹ * (X p₀.1 * Y y)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul hs
    have heq : (fun y ↦ (X p₀.1)⁻¹ * (X p₀.1 * Y y)) = Y := by ext y; field_simp [hX_p₀_ne]
    rwa [heq] at hsc
  have hY_cd : ContDiffOn ℝ 2 Y (Ioo (0 : ℝ) 1) := by
    have hs : ContDiffOn ℝ 2 (fun y ↦ X p₀.1 * Y y) (Ioo (0 : ℝ) 1) :=
      hcd.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun y hy ↦ mem_unitSquareInterior_iff.mpr ⟨hp₀_x_mem, hy⟩)
    have hsc : ContDiffOn ℝ 2 (fun y ↦ (X p₀.1)⁻¹ * (X p₀.1 * Y y)) (Ioo (0 : ℝ) 1) :=
      contDiffOn_const.mul hs
    have heq : (fun y ↦ (X p₀.1)⁻¹ * (X p₀.1 * Y y)) = Y := by ext y; field_simp [hX_p₀_ne]
    rwa [heq] at hsc
  have hX0 : X 0 = 0 :=
    (mul_eq_zero.mp (hbd (0, p₀.2)
      (by simp [hp₀_y_mem.1.le, hp₀_y_mem.2.le]))).resolve_right hY_p₀_ne
  have hX1 : X 1 = 0 :=
    (mul_eq_zero.mp (hbd (1, p₀.2)
      (by simp [hp₀_y_mem.1.le, hp₀_y_mem.2.le]))).resolve_right hY_p₀_ne
  have hY0 : Y 0 = 0 :=
    (mul_eq_zero.mp (hbd (p₀.1, 0)
      (by simp [hp₀_x_mem.1.le, hp₀_x_mem.2.le]))).resolve_left hX_p₀_ne
  have hY1 : Y 1 = 0 :=
    (mul_eq_zero.mp (hbd (p₀.1, 1)
      (by simp [hp₀_x_mem.1.le, hp₀_x_mem.2.le]))).resolve_left hX_p₀_ne
  set μ₁ : ℝ := deriv (deriv X) p₀.1 / X p₀.1
  set μ₂ : ℝ := deriv (deriv Y) p₀.2 / Y p₀.2
  have hμ_sum : μ₁ + μ₂ = μ := by
    have hp₀_eq := hlap p₀ hp₀_int
    rw [laplacian2D_mul_separable] at hp₀_eq
    dsimp only [μ₁, μ₂]; field_simp [hX_p₀_ne, hY_p₀_ne]; linarith
  have hX_ode : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv X) x = μ₁ * X x := by
    intro x hx
    have heq := hlap (x, p₀.2) (mem_unitSquareInterior_iff.mpr ⟨hx, hp₀_y_mem⟩)
    rw [laplacian2D_mul_separable] at heq
    have hY2 : deriv (deriv Y) p₀.2 = μ₂ * Y p₀.2 := by dsimp only [μ₂]; field_simp [hY_p₀_ne]
    have hmul : deriv (deriv X) x * Y p₀.2 = (μ₁ * X x) * Y p₀.2 := by
      rw [hY2, ← hμ_sum] at heq; linarith
    exact mul_right_cancel₀ hY_p₀_ne hmul
  have hY_ode : ∀ y ∈ Ioo (0 : ℝ) 1, deriv (deriv Y) y = μ₂ * Y y := by
    intro y hy
    have heq := hlap (p₀.1, y) (mem_unitSquareInterior_iff.mpr ⟨hp₀_x_mem, hy⟩)
    rw [laplacian2D_mul_separable] at heq
    have hX2 : deriv (deriv X) p₀.1 = μ₁ * X p₀.1 := by dsimp only [μ₁]; field_simp [hX_p₀_ne]
    have hmul : X p₀.1 * deriv (deriv Y) y = X p₀.1 * (μ₂ * Y y) := by
      rw [hX2, ← hμ_sum] at heq; linarith
    exact mul_left_cancel₀ hX_p₀_ne hmul
  rcases eigenfunction1D_classification hX_cont hX_cd hX0 hX1
      ⟨p₀.1, Ioo_subset_Icc_self hp₀_x_mem, hX_p₀_ne⟩ hX_ode with
    ⟨n, hn_pos, hμ₁_eq, c₁, hc₁_ne, hX_form⟩
  rcases eigenfunction1D_classification hY_cont hY_cd hY0 hY1
      ⟨p₀.2, Ioo_subset_Icc_self hp₀_y_mem, hY_p₀_ne⟩ hY_ode with
    ⟨m, hm_pos, hμ₂_eq, c₂, hc₂_ne, hY_form⟩
  refine ⟨n, m, hn_pos, hm_pos, ?_, c₁ * c₂, mul_ne_zero hc₁_ne hc₂_ne, ?_⟩
  · rw [eigenvalue2D_eq_add_eigenvalue1D, ← hμ₁_eq, ← hμ₂_eq, hμ_sum]
  · intro p hp
    have hp' := mem_unitSquare_iff.mp hp
    rw [hX_form p.1 hp'.1, hY_form p.2 hp'.2, eigenfunction2D_eq_mul_eigenfunction1D]; ring

/-- Joint non-vacuity witness for `prop_eigenpow_separable_classification` using the fundamental
eigenfunction $X_1(x) X_1(y) = \sin(\pi x)\sin(\pi y)$ with $\mu = \lambda_{1,1}$ at $(1/2, 1/2)$.
-/
theorem prop_eigenpow_separable_nonvacuity :
    ∃ (X Y : ℝ → ℝ) (μ : ℝ),
      IsPoissonSolution (fun p ↦ X p.1 * Y p.2) (fun p ↦ μ * (X p.1 * Y p.2)) ∧
        ∃ p ∈ unitSquare, X p.1 * Y p.2 ≠ 0 := by
  refine ⟨eigenfunction1D 1, eigenfunction1D 1, eigenvalue2D 1 1, ?_,
    ((1 / 2 : ℝ), (1 / 2 : ℝ)), center_mem_unitSquare, ?_⟩
  · have heq : eigenfunction2D 1 1 = fun p ↦ eigenfunction1D 1 p.1 * eigenfunction1D 1 p.2 :=
      funext (eigenfunction2D_eq_mul_eigenfunction1D 1 1)
    have hsol := isPoissonSolution_eigenfunction2D 1 1
    rw [heq] at hsol
    simpa [heq] using hsol
  · dsimp only
    rw [eigenfunction1D_def]
    push_cast
    rw [show (1 : ℝ) * Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num

/-- Non-separable Dirichlet eigenfunction counterexample: the degenerate eigenspace superposition
$u(x, y) = u_{1,2}(x, y) + u_{2,1}(x, y)$ is smooth, solves $\Delta u = -5\pi^2 u$ with
homogeneous Dirichlet boundary conditions, and is nonzero on $[0, 1]^2$, yet is not a scalar
multiple of any single separable mode $u_{n,m}$. -/
theorem prop_eigenpow_nonseparable_counterexample :
    let u : ℝ × ℝ → ℝ := fun p ↦ eigenfunction2D 1 2 p + eigenfunction2D 2 1 p
    ContDiff ℝ ⊤ u ∧
      IsPoissonSolution u (fun p ↦ (-5 * Real.pi ^ 2) * u p) ∧
      (∃ p ∈ unitSquare, u p ≠ 0) ∧
      ∀ (n m : ℕ) (c : ℝ), ¬ ∀ p ∈ unitSquare, u p = c * eigenfunction2D n m p := by
  intro u
  have hu_cd : ContDiff ℝ ⊤ u :=
    (contDiff_eigenfunction2D 1 2).add (contDiff_eigenfunction2D 2 1)
  have hu_sol : IsPoissonSolution u (fun p ↦ (-5 * Real.pi ^ 2) * u p) := by
    refine isPoissonSolution_of_contDiffOn (hu_cd.of_le le_top).contDiffOn
      ((eigenfunction2D_isDirichletZero 1 2).add (eigenfunction2D_isDirichletZero 2 1)) ?_
    intro p _
    have h1 := ((contDiff_eigenfunction2D 1 2).of_le (m := 2) le_top).contDiffAt (x := p)
    have h2 := ((contDiff_eigenfunction2D 2 1).of_le (m := 2) le_top).contDiffAt (x := p)
    change laplacian2D (fun q ↦ eigenfunction2D 1 2 q + eigenfunction2D 2 1 q) p =
      (-5 * Real.pi ^ 2) * u p
    rw [laplacian2D_add h1 h2, laplacian2D_eigenfunction2D, laplacian2D_eigenfunction2D,
      eigenvalue2D_def, eigenvalue2D_def]
    dsimp only [u]; push_cast; ring
  have hp1 : ((1 / 2 : ℝ), (1 / 4 : ℝ)) ∈ unitSquare := by rw [mem_unitSquare_iff]; norm_num
  have hp2 : ((1 / 4 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare := by rw [mem_unitSquare_iff]; norm_num
  have hsin_pi : Real.sin ((2 : ℝ) * Real.pi * (1 / 2 : ℝ)) = 0 := by
    rw [show (2 : ℝ) * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]
  have hsin_half1 : Real.sin ((1 : ℝ) * Real.pi * (1 / 2 : ℝ)) = 1 := by
    rw [show (1 : ℝ) * Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hsin_half2 : Real.sin ((2 : ℝ) * Real.pi * (1 / 4 : ℝ)) = 1 := by
    rw [show (2 : ℝ) * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hu1 : u ((1 / 2 : ℝ), (1 / 4 : ℝ)) = 1 := by
    dsimp only [u]; rw [eigenfunction2D_def, eigenfunction2D_def]
    push_cast; rw [hsin_half1, hsin_half2, hsin_pi]; norm_num
  have hu2 : u ((1 / 4 : ℝ), (1 / 2 : ℝ)) = 1 := by
    dsimp only [u]; rw [eigenfunction2D_def, eigenfunction2D_def]
    push_cast; rw [hsin_half2, hsin_half1, hsin_pi]; norm_num
  have hu0 : u ((1 / 2 : ℝ), (1 / 2 : ℝ)) = 0 := by
    dsimp only [u]; rw [eigenfunction2D_def, eigenfunction2D_def]
    push_cast; rw [hsin_pi]; norm_num
  refine ⟨hu_cd, hu_sol, ⟨((1 / 2 : ℝ), (1 / 4 : ℝ)), hp1, by rw [hu1]; norm_num⟩, ?_⟩
  intro n m c hc
  have heq1 := hc ((1 / 2 : ℝ), (1 / 4 : ℝ)) hp1
  have heq2 := hc ((1 / 4 : ℝ), (1 / 2 : ℝ)) hp2
  have heq0 := hc ((1 / 2 : ℝ), (1 / 2 : ℝ)) center_mem_unitSquare
  rw [hu1, eigenfunction2D_def] at heq1
  rw [hu2, eigenfunction2D_def] at heq2
  rw [hu0, eigenfunction2D_def] at heq0
  dsimp only at heq1 heq2 heq0
  have hc_ne : c ≠ 0 := by intro hc0; subst hc0; norm_num at heq1
  have hsn : Real.sin ((n : ℝ) * Real.pi * (1 / 2 : ℝ)) ≠ 0 := by
    intro h0; rw [h0] at heq1; norm_num at heq1
  have hsm : Real.sin ((m : ℝ) * Real.pi * (1 / 2 : ℝ)) ≠ 0 := by
    intro h0; rw [h0] at heq2; norm_num at heq2
  exact mul_ne_zero hc_ne (mul_ne_zero hsn hsm) heq0.symm

/-! ### 3. $L^2(\Omega)$ orthogonality, 2D DST, and Green's second identity -/

/-- The 1D Dirichlet eigenfunction $X_n(x) = \sin(n\pi x)$ has $L^2([0, 1])$ squared norm $1/2$
for every positive integer $n \ge 1$. -/
theorem integral_eigenfunction1D_sq {n : ℕ} (hn : 0 < n) :
    (∫ x in (0 : ℝ)..1, (eigenfunction1D n x) ^ 2) = 1 / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h1 : (fun x : ℝ ↦ (eigenfunction1D n x) ^ 2) =
      fun x : ℝ ↦ (1 : ℝ) / 2 - (1 / 2) * Real.cos (2 * (n : ℝ) * Real.pi * x) := by
    ext x
    rw [eigenfunction1D_def]
    have hcos := Real.cos_two_mul ((n : ℝ) * Real.pi * x)
    have hsin := Real.sin_sq_add_cos_sq ((n : ℝ) * Real.pi * x)
    have hmul : 2 * ((n : ℝ) * Real.pi * x) = 2 * (n : ℝ) * Real.pi * x := by ring
    rw [hmul] at hcos
    linarith
  rw [h1]
  let F : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * t - (1 / (4 * (n : ℝ) * Real.pi)) * Real.sin (2 * (n : ℝ) * Real.pi * t)
  have hderiv : ∀ x : ℝ, HasDerivAt F
      ((1 : ℝ) / 2 - (1 / 2) * Real.cos (2 * (n : ℝ) * Real.pi * x)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) (1 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
    have hinner : HasDerivAt (fun t : ℝ ↦ 2 * (n : ℝ) * Real.pi * t)
        (2 * (n : ℝ) * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * (n : ℝ) * Real.pi)
    have hsin := (hinner.sin).const_mul (1 / (4 * (n : ℝ) * Real.pi))
    have hsub := hlin.sub hsin
    convert hsub using 1
    field_simp [hn_ne, hpi_ne]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)]
  · have hsin1 : Real.sin (2 * (n : ℝ) * Real.pi * 1) = 0 := by
      have : 2 * (n : ℝ) * Real.pi * 1 = ((2 * n : ℕ) : ℝ) * Real.pi := by
        push_cast
        ring
      rw [this, Real.sin_nat_mul_pi]
    dsimp [F]
    rw [hsin1]
    simp
  · apply Continuous.intervalIntegrable
    fun_prop

/-- Distinct 1D Dirichlet eigenfunctions $X_n(x) = \sin(n\pi x)$ and $X_m(x) = \sin(m\pi x)$ are
orthogonal in $L^2([0, 1])$ for $n \ne m$. -/
theorem integral_eigenfunction1D_mul_of_ne {n m : ℕ} (hnm : n ≠ m) :
    (∫ x in (0 : ℝ)..1, eigenfunction1D n x * eigenfunction1D m x) = 0 := by
  have hsub_ne : ((n : ℝ) - (m : ℝ)) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hnm)
  have hadd_ne : ((n : ℝ) + (m : ℝ)) ≠ 0 := by
    have : 0 < n ∨ 0 < m := by omega
    rcases this with hn | hm
    · have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      positivity
    · have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h1 : (fun x : ℝ ↦ eigenfunction1D n x * eigenfunction1D m x) =
      fun x : ℝ ↦
        (1 / 2 : ℝ) * Real.cos (((n : ℝ) - (m : ℝ)) * Real.pi * x) -
          (1 / 2 : ℝ) * Real.cos (((n : ℝ) + (m : ℝ)) * Real.pi * x) := by
    ext x
    rw [eigenfunction1D_def, eigenfunction1D_def]
    have hcos_sub := Real.cos_sub ((n : ℝ) * Real.pi * x) ((m : ℝ) * Real.pi * x)
    have hcos_add := Real.cos_add ((n : ℝ) * Real.pi * x) ((m : ℝ) * Real.pi * x)
    have harg_sub :
        (n : ℝ) * Real.pi * x - (m : ℝ) * Real.pi * x =
          ((n : ℝ) - (m : ℝ)) * Real.pi * x := by ring
    have harg_add :
        (n : ℝ) * Real.pi * x + (m : ℝ) * Real.pi * x =
          ((n : ℝ) + (m : ℝ)) * Real.pi * x := by ring
    rw [harg_sub] at hcos_sub
    rw [harg_add] at hcos_add
    linarith
  rw [h1]
  let F : ℝ → ℝ := fun t ↦
    (1 / (2 * ((n : ℝ) - (m : ℝ)) * Real.pi)) *
        Real.sin (((n : ℝ) - (m : ℝ)) * Real.pi * t) -
      (1 / (2 * ((n : ℝ) + (m : ℝ)) * Real.pi)) *
        Real.sin (((n : ℝ) + (m : ℝ)) * Real.pi * t)
  have hderiv : ∀ x : ℝ, HasDerivAt F
      ((1 / 2 : ℝ) * Real.cos (((n : ℝ) - (m : ℝ)) * Real.pi * x) -
        (1 / 2 : ℝ) * Real.cos (((n : ℝ) + (m : ℝ)) * Real.pi * x)) x := by
    intro x
    have hinner1 : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) - (m : ℝ)) * Real.pi * t)
        (((n : ℝ) - (m : ℝ)) * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (((n : ℝ) - (m : ℝ)) * Real.pi)
    have hinner2 : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) + (m : ℝ)) * Real.pi * t)
        (((n : ℝ) + (m : ℝ)) * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (((n : ℝ) + (m : ℝ)) * Real.pi)
    have hsin1 := (hinner1.sin).const_mul (1 / (2 * ((n : ℝ) - (m : ℝ)) * Real.pi))
    have hsin2 := (hinner2.sin).const_mul (1 / (2 * ((n : ℝ) + (m : ℝ)) * Real.pi))
    convert hsin1.sub hsin2 using 1
    field_simp [hsub_ne, hadd_ne, hpi_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)]
  · have hsin_sub : Real.sin (((n : ℝ) - (m : ℝ)) * Real.pi * 1) = 0 := by
      have : ((n : ℝ) - (m : ℝ)) * Real.pi * 1 = (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * Real.pi := by
        push_cast
        ring
      rw [this, Real.sin_int_mul_pi]
    have hsin_add : Real.sin (((n : ℝ) + (m : ℝ)) * Real.pi * 1) = 0 := by
      have : ((n : ℝ) + (m : ℝ)) * Real.pi * 1 = (((n + m : ℕ) : ℝ) * Real.pi) := by
        push_cast
        ring
      rw [this, Real.sin_nat_mul_pi]
    dsimp [F]
    rw [hsin_sub, hsin_add]
    simp
  · apply Continuous.intervalIntegrable
    fun_prop

/-- The 2D Dirichlet eigenfunction $u_{n,m}(x, y) = \sin(n\pi x)\sin(m\pi y)$ has $L^2([0, 1]^2)$
squared norm $1/4$ for all positive integers $n, m \ge 1$. -/
theorem integral_eigenfunction2D_sq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (eigenfunction2D n m (x, y)) ^ 2) = 1 / 4 := by
  have h1 : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, (eigenfunction2D n m (x, y)) ^ 2) =
        (eigenfunction1D n x) ^ 2 * (1 / 2) := by
    intro x
    have hfun : (fun y : ℝ ↦ (eigenfunction2D n m (x, y)) ^ 2) =
        fun y : ℝ ↦ (eigenfunction1D n x) ^ 2 * (eigenfunction1D m y) ^ 2 := by
      ext y
      simp only [eigenfunction2D_eq_mul_eigenfunction1D]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_eigenfunction1D_sq hm]
  simp_rw [h1, intervalIntegral.integral_mul_const, integral_eigenfunction1D_sq hn]
  norm_num

/-- Distinct 2D Dirichlet eigenfunctions $u_{n,m}$ and $u_{n',m'}$ are orthogonal in
$L^2([0, 1]^2)$ whenever $(n, m) \ne (n', m')$. -/
theorem integral_eigenfunction2D_mul_of_ne {n m n' m' : ℕ} (h : (n, m) ≠ (n', m')) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      eigenfunction2D n m (x, y) * eigenfunction2D n' m' (x, y)) = 0 := by
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, eigenfunction2D n m (x, y) * eigenfunction2D n' m' (x, y)) =
        (eigenfunction1D n x * eigenfunction1D n' x) *
          (∫ y in (0 : ℝ)..1, eigenfunction1D m y * eigenfunction1D m' y) := by
    intro x
    have hfun :
        (fun y : ℝ ↦ eigenfunction2D n m (x, y) * eigenfunction2D n' m' (x, y)) =
          fun y : ℝ ↦
            (eigenfunction1D n x * eigenfunction1D n' x) *
              (eigenfunction1D m y * eigenfunction1D m' y) := by
      ext y
      simp only [eigenfunction2D_eq_mul_eigenfunction1D]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
  simp_rw [hinner, intervalIntegral.integral_mul_const]
  by_cases hmm' : m = m'
  · have hnn' : n ≠ n' := fun hnn' ↦ h (Prod.ext hnn' hmm')
    rw [integral_eigenfunction1D_mul_of_ne hnn', zero_mul]
  · rw [integral_eigenfunction1D_mul_of_ne hmm', mul_zero]

/-- Continuous two-dimensional Discrete Sine Transform (DST) coefficient of a function
$u : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ on $\Omega = [0, 1]^2$:
$\overline{\mathbf{u}}^{(n,m)} = \langle u, \sin(n\pi x)\sin(m\pi y) \rangle_\Omega$. -/
noncomputable def dst2D (u : ℝ × ℝ → ℝ) (n m : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, u (x, y) * eigenfunction2D n m (x, y)

theorem dst2D_def (u : ℝ × ℝ → ℝ) (n m : ℕ) :
    dst2D u n m =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, u (x, y) * eigenfunction2D n m (x, y) := by rfl

@[simp]
theorem dst2D_zero (n m : ℕ) : dst2D (fun _ ↦ 0) n m = 0 := by
  simp [dst2D_def]

@[simp]
theorem dst2D_const_mul (c : ℝ) (u : ℝ × ℝ → ℝ) (n m : ℕ) :
    dst2D (fun p ↦ c * u p) n m = c * dst2D u n m := by
  rw [dst2D_def, dst2D_def]
  simp_rw [mul_assoc c, intervalIntegral.integral_const_mul]

private theorem integrableOn_unitSquare_of_continuousOn {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g unitSquare) :
    Integrable g ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  have hint_sq : IntegrableOn g unitSquare volume :=
    hg.integrableOn_compact isCompact_unitSquare
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hint_sq.mono_set (by
    rw [unitSquare_def]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem integral_swap_unitSquare {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g unitSquare) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g (x, y)) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, g (x, y) := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  simp_rw [intervalIntegral.integral_of_le h01]
  exact MeasureTheory.integral_integral_swap (integrableOn_unitSquare_of_continuousOn hg)

private theorem intervalIntegrable_inner_of_continuousOn {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g unitSquare) :
    IntervalIntegrable (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, g (x, y)) volume 0 1 := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h01]
  have hint := (integrableOn_unitSquare_of_continuousOn hg).integral_prod_left
  have heq : (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, g (x, y)) =
      fun x : ℝ ↦ ∫ y, g (x, y) ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
    ext x
    exact intervalIntegral.integral_of_le h01
  rwa [heq]

/-- Additivity of the continuous 2D DST on continuous functions over $\Omega = [0, 1]^2$. -/
theorem dst2D_add {u v : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u unitSquare) (hv : ContinuousOn v unitSquare) (n m : ℕ) :
    dst2D (fun p ↦ u p + v p) n m = dst2D u n m + dst2D v n m := by
  have hφ : ContinuousOn (eigenfunction2D n m) unitSquare :=
    (contDiff_eigenfunction2D n m).continuous.continuousOn
  have huφ : ContinuousOn (fun p ↦ u p * eigenfunction2D n m p) unitSquare := hu.mul hφ
  have hvφ : ContinuousOn (fun p ↦ v p * eigenfunction2D n m p) unitSquare := hv.mul hφ
  rw [dst2D_def, dst2D_def, dst2D_def]
  have hinner : ∀ x ∈ Icc (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..1, (u (x, y) + v (x, y)) * eigenfunction2D n m (x, y)) =
        (∫ y in (0 : ℝ)..1, u (x, y) * eigenfunction2D n m (x, y)) +
          ∫ y in (0 : ℝ)..1, v (x, y) * eigenfunction2D n m (x, y) := by
    intro x hx
    simp_rw [add_mul]
    have hiu : IntervalIntegrable (fun y ↦ u (x, y) * eigenfunction2D n m (x, y)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact huφ.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hy ↦ mem_unitSquare_iff.mpr ⟨hx, hy⟩)
    have hiv : IntervalIntegrable (fun y ↦ v (x, y) * eigenfunction2D n m (x, y)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hvφ.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hy ↦ mem_unitSquare_iff.mpr ⟨hx, hy⟩)
    exact intervalIntegral.integral_add hiu hiv
  have hrew :
      (∫ x in (0 : ℝ)..1,
          ∫ y in (0 : ℝ)..1, (u (x, y) + v (x, y)) * eigenfunction2D n m (x, y)) =
        ∫ x in (0 : ℝ)..1,
          ((∫ y in (0 : ℝ)..1, u (x, y) * eigenfunction2D n m (x, y)) +
            ∫ y in (0 : ℝ)..1, v (x, y) * eigenfunction2D n m (x, y)) :=
    intervalIntegral.integral_congr (fun x hx ↦ by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      exact hinner x hx)
  rw [hrew]
  exact intervalIntegral.integral_add
    (intervalIntegrable_inner_of_continuousOn huφ)
    (intervalIntegrable_inner_of_continuousOn hvφ)

/-- Linearity of the continuous 2D DST under subtraction on continuous functions over $[0, 1]^2$. -/
theorem dst2D_sub {u v : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u unitSquare) (hv : ContinuousOn v unitSquare) (n m : ℕ) :
    dst2D (fun p ↦ u p - v p) n m = dst2D u n m - dst2D v n m := by
  have hfun : (fun p ↦ u p - v p) = fun p ↦ u p + (-1 : ℝ) * v p := by
    ext p
    ring
  have hv' : ContinuousOn (fun p ↦ (-1 : ℝ) * v p) unitSquare :=
    continuousOn_const.mul hv
  rw [hfun, dst2D_add hu hv', dst2D_const_mul]
  ring

/-- The DST projection of an eigenfunction $u_{n,m}$ onto itself is $1/4$ for $n, m \ge 1$. -/
theorem dst2D_eigenfunction2D_self {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    dst2D (eigenfunction2D n m) n m = 1 / 4 := by
  rw [dst2D_def]
  simp_rw [← sq]
  exact integral_eigenfunction2D_sq hn hm

/-- The DST projection of an eigenfunction $u_{n,m}$ onto a distinct mode $(n', m') \ne (n, m)$ is
$0$. -/
theorem dst2D_eigenfunction2D_of_ne {n m n' m' : ℕ} (h : (n, m) ≠ (n', m')) :
    dst2D (eigenfunction2D n m) n' m' = 0 :=
  integral_eigenfunction2D_mul_of_ne h

private theorem integral_deriv2_mul_eigenfunction1D {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc (0 : ℝ) 1)) (hg0 : g 0 = 0) (hg1 : g 1 = 0) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, deriv (deriv g) x * eigenfunction1D n x) =
      eigenvalue1D n * ∫ x in (0 : ℝ)..1, g x * eigenfunction1D n x := by
  let g₁ : ℝ → ℝ := derivWithin g (Icc (0 : ℝ) 1)
  let g₂ : ℝ → ℝ := derivWithin g₁ (Icc (0 : ℝ) 1)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := hg.continuousOn
  have hg₁_cd : ContDiffOn ℝ 1 g₁ (Icc (0 : ℝ) 1) :=
    hg.derivWithin uniqueDiffOn_Icc_zero_one (by decide)
  have hg₁_cont : ContinuousOn g₁ (Icc (0 : ℝ) 1) := hg₁_cd.continuousOn
  have hg₂_cont : ContinuousOn g₂ (Icc (0 : ℝ) 1) :=
    hg₁_cd.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one (by decide)
  have hφ_cont : Continuous (eigenfunction1D n) := (contDiff_eigenfunction1D n).continuous
  have hφ'_cont : Continuous (deriv (eigenfunction1D n)) := by
    have hfun : deriv (eigenfunction1D n) =
        fun x ↦ (n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * x) := by
      ext x
      exact deriv_eigenfunction1D n x
    rw [hfun]
    fun_prop
  have hg₂_eq : ∀ x ∈ Ioo (0 : ℝ) 1, g₂ x = deriv (deriv g) x := by
    intro x hx
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self
    have heq : g₁ =ᶠ[𝓝 x] deriv g := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact derivWithin_of_mem_nhds
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
    rw [show g₂ x = deriv g₁ x from derivWithin_of_mem_nhds hnhds, heq.deriv_eq]
  have hstep_ae :
      (∫ x in (0 : ℝ)..1, deriv (deriv g) x * eigenfunction1D n x) =
        ∫ x in (0 : ℝ)..1, g₂ x * eigenfunction1D n x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hx1 hx_mem
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx_mem
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hx1⟩
    rw [hg₂_eq x hx_oo]
  rw [hstep_ae]
  have hpart1 :
      (∫ x in (0 : ℝ)..1,
        (g₂ x * eigenfunction1D n x + g₁ x * deriv (eigenfunction1D n) x)) = 0 := by
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun t ↦ g₁ t * eigenfunction1D n t)
          (g₂ x * eigenfunction1D n x + g₁ x * deriv (eigenfunction1D n) x) x := by
      intro x hx
      have hg₁_hd : HasDerivAt g₁ (g₂ x) x := by
        rw [hg₂_eq x hx]
        exact hasDerivAt_derivWithin_of_contDiffOn_Icc hg hx
      have hφ_hd : HasDerivAt (eigenfunction1D n) (deriv (eigenfunction1D n) x) x := by
        rw [deriv_eigenfunction1D]
        exact hasDerivAt_eigenfunction1D n x
      exact hg₁_hd.mul hφ_hd
    have hcont : ContinuousOn (fun t ↦ g₁ t * eigenfunction1D n t) (Icc (0 : ℝ) 1) :=
      hg₁_cont.mul hφ_cont.continuousOn
    have hint : IntervalIntegrable
        (fun t ↦ g₂ t * eigenfunction1D n t + g₁ t * deriv (eigenfunction1D n) t) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (hg₂_cont.mul hφ_cont.continuousOn).add (hg₁_cont.mul hφ'_cont.continuousOn)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (0 : ℝ) ≤ 1) hcont hderiv hint
    simpa [eigenfunction1D_zero, eigenfunction1D_one] using hftc
  have hpart2 :
      (∫ x in (0 : ℝ)..1,
        (g₁ x * deriv (eigenfunction1D n) x +
          g x * (eigenvalue1D n * eigenfunction1D n x))) = 0 := by
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun t ↦ g t * deriv (eigenfunction1D n) t)
          (g₁ x * deriv (eigenfunction1D n) x +
            g x * (eigenvalue1D n * eigenfunction1D n x)) x := by
      intro x hx
      have hg_hd : HasDerivAt g (g₁ x) x := hasDerivAt_of_contDiffOn_Icc hg hx
      have hφ'_hd : HasDerivAt (deriv (eigenfunction1D n))
          (eigenvalue1D n * eigenfunction1D n x) x := by
        have hdiff : DifferentiableAt ℝ (deriv (eigenfunction1D n)) x := by
          have hfun : deriv (eigenfunction1D n) =
              fun t ↦ (n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * t) := by
            ext t
            exact deriv_eigenfunction1D n t
          rw [hfun]
          have hinner : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * Real.pi * t) ((n : ℝ) * Real.pi) x := by
            simpa using (hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi)
          exact ((hinner.cos).const_mul ((n : ℝ) * Real.pi)).differentiableAt
        rw [← deriv2_eigenfunction1D n x]
        exact hdiff.hasDerivAt
      exact hg_hd.mul hφ'_hd
    have hcont : ContinuousOn (fun t ↦ g t * deriv (eigenfunction1D n) t) (Icc (0 : ℝ) 1) :=
      hg_cont.mul hφ'_cont.continuousOn
    have hint : IntervalIntegrable
        (fun t ↦ g₁ t * deriv (eigenfunction1D n) t +
          g t * (eigenvalue1D n * eigenfunction1D n t)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (hg₁_cont.mul hφ'_cont.continuousOn).add
        (hg_cont.mul (continuousOn_const.mul hφ_cont.continuousOn))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (0 : ℝ) ≤ 1) hcont hderiv hint
    simpa [hg0, hg1] using hftc
  have hi1 : IntervalIntegrable (fun t ↦ g₂ t * eigenfunction1D n t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hg₂_cont.mul hφ_cont.continuousOn
  have hi2 : IntervalIntegrable (fun t ↦ g₁ t * deriv (eigenfunction1D n) t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hg₁_cont.mul hφ'_cont.continuousOn
  have hi3 : IntervalIntegrable
      (fun t ↦ g t * (eigenvalue1D n * eigenfunction1D n t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hg_cont.mul (continuousOn_const.mul hφ_cont.continuousOn)
  rw [intervalIntegral.integral_add hi1 hi2] at hpart1
  rw [intervalIntegral.integral_add hi2 hi3] at hpart2
  have hmul : (∫ x in (0 : ℝ)..1, g x * (eigenvalue1D n * eigenfunction1D n x)) =
      eigenvalue1D n * ∫ x in (0 : ℝ)..1, g x * eigenfunction1D n x := by
    have hfun : (fun x ↦ g x * (eigenvalue1D n * eigenfunction1D n x)) =
        fun x ↦ eigenvalue1D n * (g x * eigenfunction1D n x) := by
      ext x
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
  linarith

private theorem partialXX_eq_iteratedFDerivWithin {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u unitSquare) {p : ℝ × ℝ} (hp : p ∈ unitSquareInterior) :
    partialXX u p =
      iteratedFDerivWithin ℝ 2 u unitSquare p ![((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))] := by
  have huniq : UniqueDiffOn ℝ unitSquare := by
    rw [unitSquare_def]
    exact uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
  have hnhds : unitSquare ∈ 𝓝 p :=
    Filter.mem_of_superset (isOpen_unitSquareInterior.mem_nhds hp)
      unitSquareInterior_subset_unitSquare
  have hu_at : ContDiffAt ℝ 2 u p := hu.contDiffAt hnhds
  rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq hu_at (unitSquareInterior_subset_unitSquare hp),
    iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  set v : ℝ × ℝ := ((1 : ℝ), (0 : ℝ))
  have hline_at : Tendsto (fun t : ℝ ↦ (t, p.2)) (𝓝 p.1) (𝓝 p) := by
    simpa using ((continuous_id.prodMk continuous_const).continuousAt (x := p.1)).tendsto
  have huev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ u q :=
    (hu_at.eventually (by decide)).mono fun q hq ↦ hq.differentiableAt (by decide)
  have hderiv_ev :
      deriv (fun x' : ℝ ↦ u (x', p.2)) =ᶠ[𝓝 p.1] fun x' : ℝ ↦ fderiv ℝ u (x', p.2) v := by
    filter_upwards [hline_at.eventually huev] with t ht
    have hfl : HasDerivAt (fun s : ℝ ↦ (s, p.2)) v t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t p.2)
    exact (ht.hasFDerivAt.comp_hasDerivAt t hfl).deriv
  rw [partialXX_def, hderiv_ev.deriv_eq]
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu_at.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hcomp : HasDerivAt (fun x' : ℝ ↦ fderiv ℝ u (x', p.2)) (fderiv ℝ (fderiv ℝ u) p v) p.1 :=
    hfd.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt p.1 hcomp).deriv

private theorem partialYY_eq_iteratedFDerivWithin {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u unitSquare) {p : ℝ × ℝ} (hp : p ∈ unitSquareInterior) :
    partialYY u p =
      iteratedFDerivWithin ℝ 2 u unitSquare p ![((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ))] := by
  have huniq : UniqueDiffOn ℝ unitSquare := by
    rw [unitSquare_def]; exact uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
  have hnhds : unitSquare ∈ 𝓝 p :=
    Filter.mem_of_superset (isOpen_unitSquareInterior.mem_nhds hp)
      unitSquareInterior_subset_unitSquare
  have hu_at : ContDiffAt ℝ 2 u p := hu.contDiffAt hnhds
  rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq hu_at (unitSquareInterior_subset_unitSquare hp),
    iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  set v : ℝ × ℝ := ((0 : ℝ), (1 : ℝ))
  have hline_at : Tendsto (fun t : ℝ ↦ (p.1, t)) (𝓝 p.2) (𝓝 p) := by
    simpa using ((continuous_const.prodMk continuous_id).continuousAt (x := p.2)).tendsto
  have huev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ u q :=
    (hu_at.eventually (by decide)).mono fun q hq ↦ hq.differentiableAt (by decide)
  have hderiv_ev :
      deriv (fun y' : ℝ ↦ u (p.1, y')) =ᶠ[𝓝 p.2] fun y' : ℝ ↦ fderiv ℝ u (p.1, y') v := by
    filter_upwards [hline_at.eventually huev] with t ht
    have hfl : HasDerivAt (fun s : ℝ ↦ (p.1, s)) v t :=
      (hasDerivAt_const t p.1).prodMk (hasDerivAt_id t)
    exact (ht.hasFDerivAt.comp_hasDerivAt t hfl).deriv
  rw [partialYY_def, hderiv_ev.deriv_eq]
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu_at.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hcomp : HasDerivAt (fun y' : ℝ ↦ fderiv ℝ u (p.1, y')) (fderiv ℝ (fderiv ℝ u) p v) p.2 :=
    hfd.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt p.2 hcomp).deriv

private theorem dst2D_congr_interior {g₁ g₂ : ℝ × ℝ → ℝ}
    (h : ∀ p ∈ unitSquareInterior, g₁ p = g₂ p) (n m : ℕ) :
    dst2D g₁ n m = dst2D g₂ n m := by
  rw [dst2D_def, dst2D_def]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hx1 hx_mem
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx_mem
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with y hy1 hy_mem
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy_mem
  rw [h (x, y) (mem_unitSquareInterior_iff.mpr
    ⟨⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hx1⟩, ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hy1⟩⟩)]

/-- Green's second identity in DST coordinates on $\Omega = [0, 1]^2$: for any $u \in C^2([0, 1]^2)$
vanishing on $\partial\Omega$,
$\langle \Delta u, u_{n,m} \rangle_\Omega = \lambda_{n,m} \langle u, u_{n,m} \rangle_\Omega$. -/
theorem dst2D_laplacian2D {u : ℝ × ℝ → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u unitSquare) (hu_bd : IsDirichletZero u) (n m : ℕ) :
    dst2D (laplacian2D u) n m = eigenvalue2D n m * dst2D u n m := by
  have huniq : UniqueDiffOn ℝ unitSquare := by
    rw [unitSquare_def]; exact uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
  let u_xx : ℝ × ℝ → ℝ := fun p ↦
    iteratedFDerivWithin ℝ 2 u unitSquare p ![((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))]
  let u_yy : ℝ × ℝ → ℝ := fun p ↦
    iteratedFDerivWithin ℝ 2 u unitSquare p ![((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ))]
  have h2_cont : ContinuousOn (iteratedFDerivWithin ℝ 2 u unitSquare) unitSquare :=
    hu_cd.continuousOn_iteratedFDerivWithin (m := 2) (by decide) huniq
  have hxx_cont : ContinuousOn u_xx unitSquare :=
    (ContinuousMultilinearMap.uniformContinuous_eval_const
      ![((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))]).continuous.comp_continuousOn h2_cont
  have hyy_cont : ContinuousOn u_yy unitSquare :=
    (ContinuousMultilinearMap.uniformContinuous_eval_const
      ![((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ))]).continuous.comp_continuousOn h2_cont
  have hφ_cont : ContinuousOn (eigenfunction2D n m) unitSquare :=
    (contDiff_eigenfunction2D n m).continuous.continuousOn
  have hdst_eq : dst2D (laplacian2D u) n m = dst2D (fun p ↦ u_xx p + u_yy p) n m :=
    dst2D_congr_interior (fun p hp ↦ by
      rw [laplacian2D_def, partialXX_eq_iteratedFDerivWithin hu_cd hp,
        partialYY_eq_iteratedFDerivWithin hu_cd hp]) n m
  rw [hdst_eq, dst2D_add hxx_cont hyy_cont]
  have hxx_term : dst2D u_xx n m = eigenvalue1D n * dst2D u n m := by
    have hxxφ : ContinuousOn (fun p ↦ u_xx p * eigenfunction2D n m p) unitSquare :=
      hxx_cont.mul hφ_cont
    have huφ : ContinuousOn (fun p ↦ u p * eigenfunction2D n m p) unitSquare :=
      hu_cd.continuousOn.mul hφ_cont
    rw [dst2D_def, integral_swap_unitSquare hxxφ]
    have hinner : ∀ y ∈ Ioo (0 : ℝ) 1,
        (∫ x in (0 : ℝ)..1, u_xx (x, y) * eigenfunction2D n m (x, y)) =
          eigenvalue1D n * ∫ x in (0 : ℝ)..1, u (x, y) * eigenfunction2D n m (x, y) := by
      intro y hy
      have hslice_cd : ContDiffOn ℝ 2 (fun x ↦ u (x, y)) (Icc (0 : ℝ) 1) :=
        hu_cd.comp (contDiffOn_id.prodMk contDiffOn_const)
          (fun x hx ↦ mem_unitSquare_iff.mpr ⟨hx, Ioo_subset_Icc_self hy⟩)
      have hu0 : u ((0 : ℝ), y) = 0 :=
        (isDirichletZero_iff.mp hu_bd) _ (by simp [hy.1.le, hy.2.le])
      have hu1 : u ((1 : ℝ), y) = 0 :=
        (isDirichletZero_iff.mp hu_bd) _ (by simp [hy.1.le, hy.2.le])
      have hstep_ae :
          (∫ x in (0 : ℝ)..1, u_xx (x, y) * eigenfunction2D n m (x, y)) =
            (∫ x in (0 : ℝ)..1,
              deriv (deriv (fun t ↦ u (t, y))) x * eigenfunction1D n x) *
              eigenfunction1D m y := by
        rw [← intervalIntegral.integral_mul_const]
        apply intervalIntegral.integral_congr_ae
        filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hx1 hx_mem
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx_mem
        have hp_int : (x, y) ∈ unitSquareInterior :=
          mem_unitSquareInterior_iff.mpr ⟨⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hx1⟩, hy⟩
        dsimp only [u_xx]
        rw [← partialXX_eq_iteratedFDerivWithin hu_cd hp_int, partialXX_def,
          eigenfunction2D_eq_mul_eigenfunction1D]; ring
      rw [hstep_ae, integral_deriv2_mul_eigenfunction1D hslice_cd hu0 hu1 n]
      have hrhs :
          (∫ x in (0 : ℝ)..1, u (x, y) * eigenfunction2D n m (x, y)) =
            (∫ x in (0 : ℝ)..1, u (x, y) * eigenfunction1D n x) * eigenfunction1D m y := by
        rw [← intervalIntegral.integral_mul_const]
        congr 1; ext x; rw [eigenfunction2D_eq_mul_eigenfunction1D]; ring
      rw [hrhs]; ring
    have houter :
        (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, u_xx (x, y) * eigenfunction2D n m (x, y)) =
          ∫ y in (0 : ℝ)..1,
            eigenvalue1D n * ∫ x in (0 : ℝ)..1, u (x, y) * eigenfunction2D n m (x, y) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with y hy1 hy_mem
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy_mem
      exact hinner y ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hy1⟩
    rw [houter, intervalIntegral.integral_const_mul,
      ← integral_swap_unitSquare huφ, dst2D_def]
  have hyy_term : dst2D u_yy n m = eigenvalue1D m * dst2D u n m := by
    rw [dst2D_def]
    have hinner : ∀ x ∈ Ioo (0 : ℝ) 1,
        (∫ y in (0 : ℝ)..1, u_yy (x, y) * eigenfunction2D n m (x, y)) =
          eigenvalue1D m * ∫ y in (0 : ℝ)..1, u (x, y) * eigenfunction2D n m (x, y) := by
      intro x hx
      have hslice_cd : ContDiffOn ℝ 2 (fun y ↦ u (x, y)) (Icc (0 : ℝ) 1) :=
        hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
          (fun y hy ↦ mem_unitSquare_iff.mpr ⟨Ioo_subset_Icc_self hx, hy⟩)
      have hu0 : u (x, (0 : ℝ)) = 0 :=
        (isDirichletZero_iff.mp hu_bd) _ (by simp [hx.1.le, hx.2.le])
      have hu1 : u (x, (1 : ℝ)) = 0 :=
        (isDirichletZero_iff.mp hu_bd) _ (by simp [hx.1.le, hx.2.le])
      have hstep_ae :
          (∫ y in (0 : ℝ)..1, u_yy (x, y) * eigenfunction2D n m (x, y)) =
            eigenfunction1D n x *
              ∫ y in (0 : ℝ)..1,
                deriv (deriv (fun t ↦ u (x, t))) y * eigenfunction1D m y := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr_ae
        filter_upwards [Measure.ae_ne volume (1 : ℝ)] with y hy1 hy_mem
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy_mem
        have hp_int : (x, y) ∈ unitSquareInterior :=
          mem_unitSquareInterior_iff.mpr ⟨hx, ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hy1⟩⟩
        dsimp only [u_yy]
        rw [← partialYY_eq_iteratedFDerivWithin hu_cd hp_int, partialYY_def,
          eigenfunction2D_eq_mul_eigenfunction1D]; ring
      rw [hstep_ae, integral_deriv2_mul_eigenfunction1D hslice_cd hu0 hu1 m]
      have hrhs :
          (∫ y in (0 : ℝ)..1, u (x, y) * eigenfunction2D n m (x, y)) =
            eigenfunction1D n x * ∫ y in (0 : ℝ)..1, u (x, y) * eigenfunction1D m y := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext y; rw [eigenfunction2D_eq_mul_eigenfunction1D]; ring
      rw [hrhs]; ring
    have houter :
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, u_yy (x, y) * eigenfunction2D n m (x, y)) =
          ∫ x in (0 : ℝ)..1,
            eigenvalue1D m * ∫ y in (0 : ℝ)..1, u (x, y) * eigenfunction2D n m (x, y) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hx1 hx_mem
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx_mem
      exact hinner x ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hx1⟩
    rw [houter, intervalIntegral.integral_const_mul, dst2D_def]
  rw [hxx_term, hyy_term, eigenvalue2D_eq_add_eigenvalue1D]
  ring

/-- Spectral diagonalization of the Dirichlet Poisson equation: if $(u, f)$ satisfies
$\Delta u = f$ on $(0, 1)^2$ with $u \in C^2([0, 1]^2)$ and $u|_{\partial\Omega} = 0$, then
$\langle f, u_{n,m} \rangle_\Omega = \lambda_{n,m} \langle u, u_{n,m} \rangle_\Omega$. -/
theorem dst2D_eq_eigenvalue2D_mul_of_isPoissonSolution {u f : ℝ × ℝ → ℝ}
    (h : IsPoissonSolution u f) (hu_cd : ContDiffOn ℝ 2 u unitSquare) (n m : ℕ) :
    dst2D f n m = eigenvalue2D n m * dst2D u n m := by
  rw [isPoissonSolution_iff] at h
  rcases h with ⟨_, _, hu_bd, hlap⟩
  rw [dst2D_congr_interior (fun p hp ↦ (hlap p hp).symm) n m]
  exact dst2D_laplacian2D hu_cd hu_bd n m

/-- Spectral discreteness for general (possibly non-separable) Dirichlet eigenfunctions: if
$u \in C^2([0, 1]^2)$ vanishes on $\partial\Omega$, satisfies $\Delta u = \mu u$ on $(0, 1)^2$,
and has nonzero continuous 2D DST mode $\overline{\mathbf{u}}^{(n,m)} \ne 0$, then
$\mu = \lambda_{n,m}$. -/
theorem prop_eigenpow_eigenvalue_of_dst2D_ne_zero {u : ℝ × ℝ → ℝ} {μ : ℝ}
    (hu_cd : ContDiffOn ℝ 2 u unitSquare) (hu_bd : IsDirichletZero u)
    (hlap : ∀ p ∈ unitSquareInterior, laplacian2D u p = μ * u p)
    {n m : ℕ} (hdst : dst2D u n m ≠ 0) :
    μ = eigenvalue2D n m := by
  have h1 := dst2D_eq_eigenvalue2D_mul_of_isPoissonSolution
    (isPoissonSolution_of_contDiffOn hu_cd hu_bd hlap) hu_cd n m
  rw [dst2D_const_mul] at h1
  exact mul_right_cancel₀ hdst h1

/-! ### 4. Spectral variance coefficient $\overline{\mathbf{K}}^{(n,m)}$ -/

/-- The amplitude factor $\frac{1}{\pi^2(n^2 + m^2)} + \ln 2 \max(n, m)$ in the upper bound for the
standard deviation of the discrete sine transform of $u$. -/
noncomputable def dstVarianceFactor (n m : ℕ) : ℝ :=
  1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) + Real.log 2 * ((max n m : ℕ) : ℝ)

theorem dstVarianceFactor_def (n m : ℕ) :
    dstVarianceFactor n m =
      1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) +
        Real.log 2 * ((max n m : ℕ) : ℝ) := by rfl

/-- The spectral variance coefficient
$\overline{\mathbf{K}}^{(n,m)} = \left(\frac{1}{|\lambda_{n,m}|} + \ln 2 \max(n, m)\right)^2$
used in the forward DDRM variational distribution and spectral variance upper bound. -/
noncomputable def dstVarianceCoeff (n m : ℕ) : ℝ :=
  (1 / |eigenvalue2D n m| + Real.log 2 * ((max n m : ℕ) : ℝ)) ^ 2

theorem dstVarianceCoeff_def (n m : ℕ) :
    dstVarianceCoeff n m =
      (1 / |eigenvalue2D n m| + Real.log 2 * ((max n m : ℕ) : ℝ)) ^ 2 := by rfl

/-- $\overline{\mathbf{K}}^{(n,m)}$ coincides with the square of `dstVarianceFactor n m`. -/
theorem dstVarianceCoeff_eq_sq_dstVarianceFactor (n m : ℕ) :
    dstVarianceCoeff n m = (dstVarianceFactor n m) ^ 2 := by
  rw [dstVarianceCoeff_def, dstVarianceFactor_def, abs_eigenvalue2D]

theorem dstVarianceFactor_nonneg (n m : ℕ) : 0 ≤ dstVarianceFactor n m := by
  rw [dstVarianceFactor_def]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  positivity

theorem dstVarianceFactor_pos {n m : ℕ} (h : 0 < n ∨ 0 < m) :
    0 < dstVarianceFactor n m := by
  rw [dstVarianceFactor_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmax : (0 : ℝ) < ((max n m : ℕ) : ℝ) := by
    rcases h with hn | hm
    · exact Nat.cast_pos.mpr (lt_of_lt_of_le hn (le_max_left n m))
    · exact Nat.cast_pos.mpr (lt_of_lt_of_le hm (le_max_right n m))
  have h1 : 0 ≤ 1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) := by positivity
  linarith [mul_pos hlog2 hmax]

theorem dstVarianceCoeff_nonneg (n m : ℕ) : 0 ≤ dstVarianceCoeff n m := by
  rw [dstVarianceCoeff_eq_sq_dstVarianceFactor]
  positivity

theorem dstVarianceCoeff_pos {n m : ℕ} (h : 0 < n ∨ 0 < m) :
    0 < dstVarianceCoeff n m := by
  rw [dstVarianceCoeff_eq_sq_dstVarianceFactor]
  exact sq_pos_of_pos (dstVarianceFactor_pos h)

theorem sqrt_dstVarianceCoeff (n m : ℕ) :
    Real.sqrt (dstVarianceCoeff n m) = dstVarianceFactor n m := by
  rw [dstVarianceCoeff_eq_sq_dstVarianceFactor,
    Real.sqrt_sq (dstVarianceFactor_nonneg n m)]

theorem dstVarianceCoeff_comm (n m : ℕ) :
    dstVarianceCoeff n m = dstVarianceCoeff m n := by
  rw [dstVarianceCoeff_def, dstVarianceCoeff_def, eigenvalue2D_comm, max_comm]

/-- On the $64 \times 64$ mode grid $\{1, \dots, 64\}^2$, the spectral variance coefficient
$\overline{\mathbf{K}}^{(n,m)}$ achieves its maximum at $(n, m) = (1, 64)$ (and symmetrically at
$(64, 1)$). -/
theorem dstVarianceCoeff_le_one_sixtyFour {n m : ℕ}
    (hn1 : 1 ≤ n) (hn64 : n ≤ 64) (hm1 : 1 ≤ m) (hm64 : m ≤ 64) :
    dstVarianceCoeff n m ≤ dstVarianceCoeff 1 64 := by
  rw [dstVarianceCoeff_eq_sq_dstVarianceFactor, dstVarianceCoeff_eq_sq_dstVarianceFactor]
  have hfac_le : dstVarianceFactor n m ≤ dstVarianceFactor 1 64 := by
    rw [dstVarianceFactor_def, dstVarianceFactor_def]
    have hmax_le : max n m ≤ 64 := max_le hn64 hm64
    by_cases hmax_eq : max n m = 64
    · have hmax1 : max 1 64 = 64 := by decide
      rw [hmax_eq, hmax1]
      have hsq_ge : ((1 : ℝ) ^ 2 + (64 : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 + (m : ℝ) ^ 2 := by
        have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        rcases max_choice n m with hmax_n | hmax_m
        · have hn64' : (n : ℝ) = 64 := by exact_mod_cast (hmax_n.symm.trans hmax_eq)
          nlinarith
        · have hm64' : (m : ℝ) = 64 := by exact_mod_cast (hmax_m.symm.trans hmax_eq)
          nlinarith
      have hden_pos : 0 < Real.pi ^ 2 * ((1 : ℝ) ^ 2 + (64 : ℝ) ^ 2) := by positivity
      have hdiv_le :
          1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) ≤
            1 / (Real.pi ^ 2 * ((1 : ℝ) ^ 2 + (64 : ℝ) ^ 2)) := by
        apply one_div_le_one_div_of_le hden_pos
        exact mul_le_mul_of_nonneg_left hsq_ge (sq_nonneg Real.pi)
      have hcast : ((1 : ℕ) : ℝ) ^ 2 + ((64 : ℕ) : ℝ) ^ 2 = (1 : ℝ) ^ 2 + (64 : ℝ) ^ 2 := by
        norm_num
      rw [hcast]
      linarith
    · have hmax_lt : max n m ≤ 63 := by omega
      have hmax_real : ((max n m : ℕ) : ℝ) ≤ 63 := by exact_mod_cast hmax_lt
      have hmax1 : ((max 1 64 : ℕ) : ℝ) = 64 := by norm_num
      have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hnm_ge : (2 : ℝ) ≤ (n : ℝ) ^ 2 + (m : ℝ) ^ 2 := by
        have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        nlinarith
      have hden_ge : (18 : ℝ) ≤ Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) := by nlinarith
      have hterm1 : 1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) ≤ 1 / 18 :=
        one_div_le_one_div_of_le (by norm_num) hden_ge
      have hterm2 : 0 ≤ 1 / (Real.pi ^ 2 * (((1 : ℕ) : ℝ) ^ 2 + ((64 : ℕ) : ℝ) ^ 2)) := by
        positivity
      rw [hmax1]
      nlinarith
  exact pow_le_pow_left₀ (dstVarianceFactor_nonneg n m) hfac_le 2

end Papers.arxiv_2402_08563
