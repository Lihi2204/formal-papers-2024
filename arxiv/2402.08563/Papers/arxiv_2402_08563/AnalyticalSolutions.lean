module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Mukherjee, Melissa M. Stadt, Lena
   Podina, Mohammad Kohandel, Jun Liu, "Denoising Diffusion Restoration Tackles Forward and
   Inverse Problems for the Laplace Operator", arXiv:2402.08563 (v1),
   https://arxiv.org/abs/2402.08563v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2402_08563.LaplaceEigen
public import Papers.arxiv_2402_08563.NeuralAnsatz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Dataset Solution Families (Types 1–6) for the 2D Dirichlet Poisson Problem

This module formalizes all six families of analytical solution pairs $[f, u]$ (Types 1–6) for
the 2D Dirichlet Poisson problem $\Delta u = f$ on $\Omega = [0, 1]^2$ with $u = 0$ on
$\partial\Omega$, proving $C^\infty$ smoothness on $\mathbb{R}^2$, Dirichlet boundary vanishing,
exact Laplacian identities $\Delta u = f$, genuine $C^2$ `IsPoissonSolution` membership, and
non-degenerate benchmark parameterizations from Figures 4–9 (`colt2024-sample.tex:691–790`).

## Main declarations

* Types 1–2: `analyticalType1U`, `analyticalType1F`, `contDiff_analyticalType1U`,
  `isPoissonSolution_analyticalType1`, `analyticalType2U`, `analyticalType2F`,
  `contDiff_analyticalType2U`, `isPoissonSolution_analyticalType2` (Figures 4–5).
* Types 3–4: `analyticalType3U`, `analyticalType3F`, `contDiff_analyticalType3U`,
  `isPoissonSolution_analyticalType3`, `analyticalType4U`, `analyticalType4F`,
  `contDiff_analyticalType4U`, `isPoissonSolution_analyticalType4` (Figures 6–7).
* Types 5–6: `analyticalType5U`, `analyticalType5F`, `contDiff_analyticalType5U`,
  `isPoissonSolution_analyticalType5`, `analyticalType6U`, `analyticalType6F`,
  `contDiff_analyticalType6U`, `isPoissonSolution_analyticalType6` (Figures 8–9).

## Formalization notes

None in this module; all six analytical Laplacian formulas are exact identities on $\mathbb{R}^2$.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_08563

open Set
open scoped Real

private theorem isPoissonSolution_of_contDiff {u f : ℝ × ℝ → ℝ}
    (hcd : ContDiff ℝ ⊤ u) (hbd : IsDirichletZero u)
    (hlap : ∀ p : ℝ × ℝ, laplacian2D u p = f p) : IsPoissonSolution u f :=
  isPoissonSolution_of_contDiffOn (hcd.of_le le_top).contDiffOn hbd fun p _ ↦ hlap p

private theorem isDirichletZero_mul_right {u g : ℝ × ℝ → ℝ} (hu : IsDirichletZero u) :
    IsDirichletZero (fun p ↦ u p * g p) := by
  rw [isDirichletZero_iff]; intro p hp; simp [isDirichletZero_iff.mp hu p hp]

private theorem hasDerivAt_var (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x

private theorem mul_pi_div (a b : ℝ) (h : 2 * a = b) (ha : a ≠ 0 := by norm_num) :
    a * Real.pi * (1 / b) = Real.pi / 2 := by rw [← h]; field_simp

/-! ### 1. Type 1 Analytical Solution Pairs -/

/-- Type 1 analytical solution $u(x, y) = \sin(n\pi x)\sin(k\pi y)$. -/
noncomputable def analyticalType1U (n k : ℕ) (p : ℝ × ℝ) : ℝ :=
  Real.sin ((n : ℝ) * Real.pi * p.1) * Real.sin ((k : ℝ) * Real.pi * p.2)

theorem analyticalType1U_def (n k : ℕ) (p : ℝ × ℝ) : analyticalType1U n k p =
    Real.sin ((n : ℝ) * Real.pi * p.1) * Real.sin ((k : ℝ) * Real.pi * p.2) := by rfl

/-- Type 1 analytical forcing $f(x, y) = -\pi^2 (n^2 + k^2) \sin(n\pi x)\sin(k\pi y)$. -/
noncomputable def analyticalType1F (n k : ℕ) (p : ℝ × ℝ) : ℝ :=
  -Real.pi ^ 2 * ((n : ℝ) ^ 2 + (k : ℝ) ^ 2) *
    Real.sin ((n : ℝ) * Real.pi * p.1) * Real.sin ((k : ℝ) * Real.pi * p.2)

theorem analyticalType1F_def (n k : ℕ) (p : ℝ × ℝ) : analyticalType1F n k p =
    -Real.pi ^ 2 * ((n : ℝ) ^ 2 + (k : ℝ) ^ 2) *
      Real.sin ((n : ℝ) * Real.pi * p.1) * Real.sin ((k : ℝ) * Real.pi * p.2) := by rfl

/-- Type 1 solution $u$ coincides with the 2D Dirichlet eigenfunction $u_{n,k}$. -/
theorem analyticalType1U_eq_eigenfunction2D (n k : ℕ) (p : ℝ × ℝ) :
    analyticalType1U n k p = eigenfunction2D n k p := by
  rw [analyticalType1U_def, eigenfunction2D_def]

private theorem type1U_fun (n k : ℕ) : analyticalType1U n k = eigenfunction2D n k :=
  funext (analyticalType1U_eq_eigenfunction2D n k)

/-- Type 1 forcing $f$ coincides with $\lambda_{n,k} u_{n,k}$. -/
theorem analyticalType1F_eq_eigenvalue2D_mul (n k : ℕ) (p : ℝ × ℝ) :
    analyticalType1F n k p = eigenvalue2D n k * eigenfunction2D n k p := by
  rw [analyticalType1F_def, eigenvalue2D_def, eigenfunction2D_def]; ring

/-- Type 1 solution $u(x, y) = \sin(n\pi x)\sin(k\pi y)$ is $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_analyticalType1U (n k : ℕ) : ContDiff ℝ ⊤ (analyticalType1U n k) :=
  type1U_fun n k ▸ contDiff_eigenfunction2D n k

/-- Type 1 solution $u(x, y) = \sin(n\pi x)\sin(k\pi y)$ vanishes on $\partial\Omega$. -/
theorem analyticalType1U_isDirichletZero (n k : ℕ) : IsDirichletZero (analyticalType1U n k) :=
  type1U_fun n k ▸ eigenfunction2D_isDirichletZero n k

/-- Second partial derivative $\partial_x^2 u$ for Type 1 analytical solution. -/
theorem partialXX_analyticalType1U (n k : ℕ) (p : ℝ × ℝ) :
    partialXX (analyticalType1U n k) p = -((n : ℝ) * Real.pi) ^ 2 * analyticalType1U n k p :=
  type1U_fun n k ▸ partialXX_eigenfunction2D n k p

/-- Second partial derivative $\partial_y^2 u$ for Type 1 analytical solution. -/
theorem partialYY_analyticalType1U (n k : ℕ) (p : ℝ × ℝ) :
    partialYY (analyticalType1U n k) p = -((k : ℝ) * Real.pi) ^ 2 * analyticalType1U n k p :=
  type1U_fun n k ▸ partialYY_eigenfunction2D n k p

/-- Exact 2D Laplacian identity $\Delta u = f$ for Type 1 analytical pairs. -/
theorem laplacian2D_analyticalType1U (n k : ℕ) (p : ℝ × ℝ) :
    laplacian2D (analyticalType1U n k) p = analyticalType1F n k p := by
  rw [type1U_fun, laplacian2D_eigenfunction2D, analyticalType1F_eq_eigenvalue2D_mul]

/-- Every Type 1 analytical pair $(u, f)$ solves the $C^2$ Dirichlet Poisson problem. -/
theorem isPoissonSolution_analyticalType1 (n k : ℕ) : IsPoissonSolution (analyticalType1U n k)
    (analyticalType1F n k) := isPoissonSolution_of_contDiff (contDiff_analyticalType1U n k)
    (analyticalType1U_isDirichletZero n k) (laplacian2D_analyticalType1U n k)

/-- Concrete Type 1 benchmark solution with $n = 3$ and $k = 4$ (Figure 4, `fig:ana_type1`). -/
theorem isPoissonSolution_analyticalType1_fig4 : IsPoissonSolution (analyticalType1U 3 4)
    (analyticalType1F 3 4) := isPoissonSolution_analyticalType1 3 4

/-- Non-degeneracy of the $n = 3, k = 4$ Type 1 benchmark solution at $(1/6, 1/8) \in (0, 1)^2$. -/
theorem analyticalType1U_fig4_eval : analyticalType1U 3 4 (1 / 6, 1 / 8) = 1 := by
  rw [analyticalType1U_def]; push_cast
  rw [mul_pi_div 3 6 (by norm_num), mul_pi_div 4 8 (by norm_num), Real.sin_pi_div_two, mul_one]

theorem analyticalType1U_fig4_ne_zero : analyticalType1U 3 4 (1 / 6, 1 / 8) ≠ 0 := by
  rw [analyticalType1U_fig4_eval]; exact one_ne_zero

/-- Exact forcing value $f(1/6, 1/8) = -25\pi^2$ for the $n = 3, k = 4$ Type 1 benchmark pair. -/
theorem analyticalType1F_fig4_eval : analyticalType1F 3 4 (1 / 6, 1 / 8) = -25 * Real.pi ^ 2 := by
  rw [analyticalType1F_def]; push_cast
  rw [mul_pi_div 3 6 (by norm_num), mul_pi_div 4 8 (by norm_num), Real.sin_pi_div_two]; ring

/-! ### 2. Type 2 Analytical Solution Pairs -/

private noncomputable def cosMode1D (n : ℕ) (x : ℝ) : ℝ :=
  Real.cos ((n : ℝ) * Real.pi * x)

private theorem contDiff_cosMode1D (n : ℕ) : ContDiff ℝ ⊤ (cosMode1D n) :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private theorem hasDerivAt_cosMode1D (n : ℕ) (x : ℝ) :
    HasDerivAt (cosMode1D n) (-(n : ℝ) * Real.pi * eigenfunction1D n x) x := by
  rw [show cosMode1D n = fun t : ℝ ↦ Real.cos ((n : ℝ) * Real.pi * t) from rfl,
    eigenfunction1D_def]
  convert ((hasDerivAt_var x).const_mul ((n : ℝ) * Real.pi)).cos using 1; ring

private noncomputable def type2FactorX (n j : ℕ) (x : ℝ) : ℝ :=
  eigenfunction1D n x * eigenfunction1D j x

private theorem deriv_type2FactorX (n j : ℕ) (x : ℝ) :
    deriv (type2FactorX n j) x =
      (n : ℝ) * Real.pi * cosMode1D n x * eigenfunction1D j x +
        (j : ℝ) * Real.pi * eigenfunction1D n x * cosMode1D j x := by
  rw [show type2FactorX n j = fun t ↦ eigenfunction1D n t * eigenfunction1D j t from rfl,
    ((hasDerivAt_eigenfunction1D n x).fun_mul (hasDerivAt_eigenfunction1D j x)).deriv]
  simp only [cosMode1D]; ring

private theorem deriv2_type2FactorX (n j : ℕ) (x : ℝ) :
    deriv (deriv (type2FactorX n j)) x = -Real.pi ^ 2 *
      (-2 * (j : ℝ) * (n : ℝ) * cosMode1D j x * cosMode1D n x +
        ((j : ℝ) ^ 2 + (n : ℝ) ^ 2) * eigenfunction1D j x * eigenfunction1D n x) := by
  rw [show deriv (type2FactorX n j) = fun t ↦ (n : ℝ) * Real.pi * (cosMode1D n t *
      eigenfunction1D j t) + (j : ℝ) * Real.pi * (eigenfunction1D n t * cosMode1D j t) from
    funext fun t ↦ by rw [deriv_type2FactorX]; ring,
    ((((hasDerivAt_cosMode1D n x).fun_mul (hasDerivAt_eigenfunction1D j x)).const_mul
      ((n : ℝ) * Real.pi)).fun_add (((hasDerivAt_eigenfunction1D n x).fun_mul
      (hasDerivAt_cosMode1D j x)).const_mul ((j : ℝ) * Real.pi))).deriv]
  simp only [cosMode1D]; ring

/-- Type 2 analytical solution $u(x, y) = \sin(n\pi x)\sin(k\pi y)\sin(j\pi x)$. -/
noncomputable def analyticalType2U (n k j : ℕ) (p : ℝ × ℝ) : ℝ :=
  Real.sin ((n : ℝ) * Real.pi * p.1) * Real.sin ((k : ℝ) * Real.pi * p.2) *
    Real.sin ((j : ℝ) * Real.pi * p.1)

theorem analyticalType2U_def (n k j : ℕ) (p : ℝ × ℝ) : analyticalType2U n k j p =
    Real.sin ((n : ℝ) * Real.pi * p.1) * Real.sin ((k : ℝ) * Real.pi * p.2) *
      Real.sin ((j : ℝ) * Real.pi * p.1) := by rfl

/-- Type 2 analytical forcing $f(x, y) = \Delta[\sin(n\pi x)\sin(k\pi y)\sin(j\pi x)]$. -/
noncomputable def analyticalType2F (n k j : ℕ) (p : ℝ × ℝ) : ℝ :=
  -Real.pi ^ 2 * (-2 * (j : ℝ) * (n : ℝ) * Real.cos ((j : ℝ) * Real.pi * p.1) *
    Real.cos ((n : ℝ) * Real.pi * p.1) + ((j : ℝ) ^ 2 + (k : ℝ) ^ 2 + (n : ℝ) ^ 2) *
    Real.sin ((j : ℝ) * Real.pi * p.1) * Real.sin ((n : ℝ) * Real.pi * p.1)) *
    Real.sin ((k : ℝ) * Real.pi * p.2)

theorem analyticalType2F_def (n k j : ℕ) (p : ℝ × ℝ) : analyticalType2F n k j p =
    -Real.pi ^ 2 * (-2 * (j : ℝ) * (n : ℝ) * Real.cos ((j : ℝ) * Real.pi * p.1) *
      Real.cos ((n : ℝ) * Real.pi * p.1) + ((j : ℝ) ^ 2 + (k : ℝ) ^ 2 + (n : ℝ) ^ 2) *
      Real.sin ((j : ℝ) * Real.pi * p.1) * Real.sin ((n : ℝ) * Real.pi * p.1)) *
      Real.sin ((k : ℝ) * Real.pi * p.2) := by rfl

private theorem analyticalType2U_eq_separable (n k j : ℕ) :
    analyticalType2U n k j = fun p ↦ type2FactorX n j p.1 * eigenfunction1D k p.2 := by
  ext p; rw [analyticalType2U_def, type2FactorX]; simp only [eigenfunction1D_def]; ring

/-- Type 2 solution $\sin(n\pi x)\sin(k\pi y)\sin(j\pi x)$ is $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_analyticalType2U (n k j : ℕ) : ContDiff ℝ ⊤ (analyticalType2U n k j) := by
  rw [show analyticalType2U n k j = fun p : ℝ × ℝ ↦ eigenfunction1D n p.1 *
      eigenfunction1D k p.2 * eigenfunction1D j p.1 from
    funext fun p ↦ by rw [analyticalType2U_def]; simp only [eigenfunction1D_def]]
  exact (((contDiff_eigenfunction1D n).comp contDiff_fst).mul ((contDiff_eigenfunction1D k).comp
    contDiff_snd)).mul ((contDiff_eigenfunction1D j).comp contDiff_fst)

/-- Type 2 solution $\sin(n\pi x)\sin(k\pi y)\sin(j\pi x)$ vanishes on $\partial\Omega$. -/
theorem analyticalType2U_isDirichletZero (n k j : ℕ) :
    IsDirichletZero (analyticalType2U n k j) := by
  rw [show analyticalType2U n k j = fun p ↦ eigenfunction2D n k p *
      Real.sin ((j : ℝ) * Real.pi * p.1) from
    funext fun p ↦ by rw [analyticalType2U_def, eigenfunction2D_def]]
  exact isDirichletZero_mul_right (eigenfunction2D_isDirichletZero n k)

/-- First partial derivative $\partial_x u$ for Type 2 analytical solution. -/
theorem partialX_analyticalType2U (n k j : ℕ) (p : ℝ × ℝ) : partialX (analyticalType2U n k j) p =
    ((n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * p.1) * Real.sin ((j : ℝ) * Real.pi * p.1) +
      (j : ℝ) * Real.pi * Real.sin ((n : ℝ) * Real.pi * p.1) *
        Real.cos ((j : ℝ) * Real.pi * p.1)) * Real.sin ((k : ℝ) * Real.pi * p.2) := by
  rw [analyticalType2U_eq_separable, partialX_mul_separable, deriv_type2FactorX]
  simp only [cosMode1D, eigenfunction1D_def]

/-- First partial derivative $\partial_y u$ for Type 2 analytical solution. -/
theorem partialY_analyticalType2U (n k j : ℕ) (p : ℝ × ℝ) : partialY (analyticalType2U n k j) p =
    (k : ℝ) * Real.pi * Real.sin ((n : ℝ) * Real.pi * p.1) *
      Real.cos ((k : ℝ) * Real.pi * p.2) * Real.sin ((j : ℝ) * Real.pi * p.1) := by
  rw [analyticalType2U_eq_separable, partialY_mul_separable, deriv_eigenfunction1D, type2FactorX]
  simp only [eigenfunction1D_def]; ring

/-- Second partial derivative $\partial_x^2 u$ for Type 2 analytical solution. -/
theorem partialXX_analyticalType2U (n k j : ℕ) (p : ℝ × ℝ) :
    partialXX (analyticalType2U n k j) p =
      -Real.pi ^ 2 * (-2 * (j : ℝ) * (n : ℝ) * Real.cos ((j : ℝ) * Real.pi * p.1) *
        Real.cos ((n : ℝ) * Real.pi * p.1) + ((j : ℝ) ^ 2 + (n : ℝ) ^ 2) *
        Real.sin ((j : ℝ) * Real.pi * p.1) * Real.sin ((n : ℝ) * Real.pi * p.1)) *
        Real.sin ((k : ℝ) * Real.pi * p.2) := by
  rw [analyticalType2U_eq_separable, partialXX_mul_separable, deriv2_type2FactorX]
  simp only [cosMode1D, eigenfunction1D_def]

/-- Second partial derivative $\partial_y^2 u$ for Type 2 analytical solution. -/
theorem partialYY_analyticalType2U (n k j : ℕ) (p : ℝ × ℝ) :
    partialYY (analyticalType2U n k j) p =
      -((k : ℝ) * Real.pi) ^ 2 * analyticalType2U n k j p := by
  conv_lhs => rw [analyticalType2U_eq_separable, partialYY_mul_separable, deriv2_eigenfunction1D,
    type2FactorX, eigenvalue1D_def]; simp only [eigenfunction1D_def]
  rw [analyticalType2U_def]; ring

/-- Exact 2D Laplacian identity $\Delta u = f$ for Type 2 analytical pairs. -/
theorem laplacian2D_analyticalType2U (n k j : ℕ) (p : ℝ × ℝ) :
    laplacian2D (analyticalType2U n k j) p = analyticalType2F n k j p := by
  rw [laplacian2D_def, partialXX_analyticalType2U, partialYY_analyticalType2U,
    analyticalType2U_def, analyticalType2F_def]; ring

/-- Every Type 2 analytical pair $(u, f)$ solves the $C^2$ Dirichlet Poisson problem. -/
theorem isPoissonSolution_analyticalType2 (n k j : ℕ) : IsPoissonSolution (analyticalType2U n k j)
    (analyticalType2F n k j) := isPoissonSolution_of_contDiff (contDiff_analyticalType2U n k j)
  (analyticalType2U_isDirichletZero n k j) (laplacian2D_analyticalType2U n k j)

/-- Concrete Type 2 benchmark solution with $n = 5$, $k = 3$, and $j = 8$ (Figure 5,
`fig:ana_type2`). -/
theorem isPoissonSolution_analyticalType2_fig5 : IsPoissonSolution (analyticalType2U 5 3 8)
    (analyticalType2F 5 3 8) := isPoissonSolution_analyticalType2 5 3 8

/-- Strict positivity of the $n = 5, k = 3, j = 8$ Type 2 benchmark at $(1/16, 1/6)$. -/
theorem analyticalType2U_fig5_pos : 0 < analyticalType2U 5 3 8 (1 / 16, 1 / 6) := by
  rw [analyticalType2U_def]; push_cast
  rw [mul_pi_div 3 6 (by norm_num), mul_pi_div 8 16 (by norm_num), Real.sin_pi_div_two]; norm_num
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by have := Real.pi_pos; linarith)

theorem analyticalType2U_fig5_ne_zero : analyticalType2U 5 3 8 (1 / 16, 1 / 6) ≠ 0 :=
  analyticalType2U_fig5_pos.ne'

/-! ### 3. Type 3 Analytical Solution Pairs -/

private theorem two_nat_mul_pi (n : ℕ) (x : ℝ) :
    ((2 * n : ℕ) : ℝ) * Real.pi * x = 2 * (n : ℝ) * Real.pi * x := by push_cast; ring

/-- Type 3 analytical solution $u(x, y) = \sin(n\pi x)\sin(k\pi y)\cos(n\pi x)$. -/
noncomputable def analyticalType3U (n k : ℕ) (p : ℝ × ℝ) : ℝ :=
  Real.sin ((n : ℝ) * Real.pi * p.1) * Real.sin ((k : ℝ) * Real.pi * p.2) *
    Real.cos ((n : ℝ) * Real.pi * p.1)

theorem analyticalType3U_def (n k : ℕ) (p : ℝ × ℝ) : analyticalType3U n k p =
    Real.sin ((n : ℝ) * Real.pi * p.1) * Real.sin ((k : ℝ) * Real.pi * p.2) *
      Real.cos ((n : ℝ) * Real.pi * p.1) := by rfl

/-- Type 3 analytical forcing
$f(x, y) = -\frac{1}{2}(k^2 + 4n^2)\pi^2 \sin(2n\pi x)\sin(k\pi y)$. -/
noncomputable def analyticalType3F (n k : ℕ) (p : ℝ × ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ((k : ℝ) ^ 2 + 4 * (n : ℝ) ^ 2) * Real.pi ^ 2 *
    Real.sin (2 * (n : ℝ) * Real.pi * p.1) * Real.sin ((k : ℝ) * Real.pi * p.2)

theorem analyticalType3F_def (n k : ℕ) (p : ℝ × ℝ) : analyticalType3F n k p =
    -(1 / 2 : ℝ) * ((k : ℝ) ^ 2 + 4 * (n : ℝ) ^ 2) * Real.pi ^ 2 *
      Real.sin (2 * (n : ℝ) * Real.pi * p.1) * Real.sin ((k : ℝ) * Real.pi * p.2) := by rfl

/-- By $\sin(2\theta) = 2\sin\theta\cos\theta$, Type 3 equals $\frac{1}{2} u_{2n, k}$. -/
theorem analyticalType3U_eq_half_eigenfunction2D (n k : ℕ) (p : ℝ × ℝ) :
    analyticalType3U n k p = (1 / 2 : ℝ) * eigenfunction2D (2 * n) k p := by
  rw [analyticalType3U_def, eigenfunction2D_def, two_nat_mul_pi,
    show 2 * (n : ℝ) * Real.pi * p.1 = 2 * ((n : ℝ) * Real.pi * p.1) from by ring,
    Real.sin_two_mul]; ring

private theorem type3U_fun (n k : ℕ) :
    analyticalType3U n k = fun p ↦ (1 / 2 : ℝ) * eigenfunction2D (2 * n) k p :=
  funext (analyticalType3U_eq_half_eigenfunction2D n k)

/-- The Type 3 forcing function is $\frac{1}{2} \lambda_{2n, k} u_{2n, k}(x, y)$. -/
theorem analyticalType3F_eq_half_eigenvalue2D_mul (n k : ℕ) (p : ℝ × ℝ) :
    analyticalType3F n k p =
      (1 / 2 : ℝ) * (eigenvalue2D (2 * n) k * eigenfunction2D (2 * n) k p) := by
  rw [analyticalType3F_def, eigenvalue2D_def, eigenfunction2D_def, two_nat_mul_pi]; push_cast; ring

/-- Type 3 solution $\sin(n\pi x)\sin(k\pi y)\cos(n\pi x)$ is $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_analyticalType3U (n k : ℕ) : ContDiff ℝ ⊤ (analyticalType3U n k) := by
  rw [type3U_fun]; exact contDiff_const.mul (contDiff_eigenfunction2D (2 * n) k)

/-- Type 3 solution $\sin(n\pi x)\sin(k\pi y)\cos(n\pi x)$ vanishes on $\partial\Omega$. -/
theorem analyticalType3U_isDirichletZero (n k : ℕ) : IsDirichletZero (analyticalType3U n k) := by
  rw [type3U_fun]; exact (eigenfunction2D_isDirichletZero (2 * n) k).const_mul (1 / 2)

/-- Second partial derivative $\partial_x^2 u$ for Type 3 analytical solution. -/
theorem partialXX_analyticalType3U (n k : ℕ) (p : ℝ × ℝ) : partialXX (analyticalType3U n k) p =
    -2 * (n : ℝ) ^ 2 * Real.pi ^ 2 *
      Real.sin (2 * (n : ℝ) * Real.pi * p.1) * Real.sin ((k : ℝ) * Real.pi * p.2) := by
  rw [type3U_fun, partialXX_const_mul, partialXX_eigenfunction2D, eigenfunction2D_def,
    two_nat_mul_pi]; push_cast; ring

/-- Second partial derivative $\partial_y^2 u$ for Type 3 analytical solution. -/
theorem partialYY_analyticalType3U (n k : ℕ) (p : ℝ × ℝ) : partialYY (analyticalType3U n k) p =
    -(1 / 2 : ℝ) * (k : ℝ) ^ 2 * Real.pi ^ 2 *
      Real.sin (2 * (n : ℝ) * Real.pi * p.1) * Real.sin ((k : ℝ) * Real.pi * p.2) := by
  rw [type3U_fun, partialYY_const_mul, partialYY_eigenfunction2D, eigenfunction2D_def,
    two_nat_mul_pi]; ring

/-- Exact 2D Laplacian identity $\Delta u = f$ for Type 3 analytical pairs. -/
theorem laplacian2D_analyticalType3U (n k : ℕ) (p : ℝ × ℝ) :
    laplacian2D (analyticalType3U n k) p = analyticalType3F n k p := by
  rw [type3U_fun, laplacian2D_const_mul, laplacian2D_eigenfunction2D,
    ← analyticalType3F_eq_half_eigenvalue2D_mul]

/-- Every Type 3 analytical pair $(u, f)$ solves the $C^2$ Dirichlet Poisson problem. -/
theorem isPoissonSolution_analyticalType3 (n k : ℕ) : IsPoissonSolution (analyticalType3U n k)
    (analyticalType3F n k) := isPoissonSolution_of_contDiff (contDiff_analyticalType3U n k)
    (analyticalType3U_isDirichletZero n k) (laplacian2D_analyticalType3U n k)

/-- Concrete Type 3 benchmark solution with $n = 1$ and $k = 3$ (Figure 6, `fig:ana_type3`). -/
theorem isPoissonSolution_analyticalType3_fig6 : IsPoissonSolution (analyticalType3U 1 3)
    (analyticalType3F 1 3) := isPoissonSolution_analyticalType3 1 3

/-- Non-degeneracy of the $n = 1, k = 3$ Type 3 benchmark solution at $(1/4, 1/6) \in (0, 1)^2$. -/
theorem analyticalType3U_fig6_eval : analyticalType3U 1 3 (1 / 4, 1 / 6) = 1 / 2 := by
  rw [analyticalType3U_eq_half_eigenfunction2D, eigenfunction2D_def]; push_cast
  rw [mul_pi_div 2 4 (by norm_num), mul_pi_div 3 6 (by norm_num), Real.sin_pi_div_two]; ring

theorem analyticalType3U_fig6_ne_zero : analyticalType3U 1 3 (1 / 4, 1 / 6) ≠ 0 := by
  rw [analyticalType3U_fig6_eval]; norm_num

/-- Exact forcing value $f(1/4, 1/6) = -\frac{13}{2}\pi^2$ for the $n = 1, k = 3$ Type 3 pair. -/
theorem analyticalType3F_fig6_eval :
    analyticalType3F 1 3 (1 / 4, 1 / 6) = -(13 / 2 : ℝ) * Real.pi ^ 2 := by
  rw [analyticalType3F_def]; push_cast
  rw [mul_one, mul_pi_div 2 4 (by norm_num), mul_pi_div 3 6 (by norm_num), Real.sin_pi_div_two]
  ring

/-! ### 4. Type 4 Analytical Solution Pairs -/

private noncomputable def type4FactorX (n j : ℕ) (x : ℝ) : ℝ :=
  eigenfunction1D n x * cosMode1D j x

private theorem deriv_type4FactorX (n j : ℕ) (x : ℝ) :
    deriv (type4FactorX n j) x =
      (n : ℝ) * Real.pi * cosMode1D n x * cosMode1D j x -
        (j : ℝ) * Real.pi * eigenfunction1D n x * eigenfunction1D j x := by
  rw [show type4FactorX n j = fun t ↦ eigenfunction1D n t * cosMode1D j t from rfl,
    ((hasDerivAt_eigenfunction1D n x).fun_mul (hasDerivAt_cosMode1D j x)).deriv]
  simp only [cosMode1D]; ring

private theorem deriv2_type4FactorX (n j : ℕ) (x : ℝ) :
    deriv (deriv (type4FactorX n j)) x = -Real.pi ^ 2 *
      (2 * (j : ℝ) * (n : ℝ) * cosMode1D n x * eigenfunction1D j x +
        ((j : ℝ) ^ 2 + (n : ℝ) ^ 2) * cosMode1D j x * eigenfunction1D n x) := by
  rw [show deriv (type4FactorX n j) = fun t ↦ (n : ℝ) * Real.pi * (cosMode1D n t *
      cosMode1D j t) - (j : ℝ) * Real.pi * (eigenfunction1D n t * eigenfunction1D j t) from
    funext fun t ↦ by rw [deriv_type4FactorX]; ring,
    ((((hasDerivAt_cosMode1D n x).fun_mul (hasDerivAt_cosMode1D j x)).const_mul
      ((n : ℝ) * Real.pi)).fun_sub (((hasDerivAt_eigenfunction1D n x).fun_mul
      (hasDerivAt_eigenfunction1D j x)).const_mul ((j : ℝ) * Real.pi))).deriv]
  simp only [cosMode1D]; ring

/-- Type 4 analytical solution $u(x, y) = \sin(n\pi x)\sin(k\pi y)\cos(j\pi x)$. -/
noncomputable def analyticalType4U (n k j : ℕ) (p : ℝ × ℝ) : ℝ :=
  Real.sin ((n : ℝ) * Real.pi * p.1) * Real.sin ((k : ℝ) * Real.pi * p.2) *
    Real.cos ((j : ℝ) * Real.pi * p.1)

theorem analyticalType4U_def (n k j : ℕ) (p : ℝ × ℝ) : analyticalType4U n k j p =
    Real.sin ((n : ℝ) * Real.pi * p.1) * Real.sin ((k : ℝ) * Real.pi * p.2) *
      Real.cos ((j : ℝ) * Real.pi * p.1) := by rfl

/-- Type 4 analytical forcing $f(x, y) = \Delta[\sin(n\pi x)\sin(k\pi y)\cos(j\pi x)]$. -/
noncomputable def analyticalType4F (n k j : ℕ) (p : ℝ × ℝ) : ℝ :=
  -Real.pi ^ 2 * (2 * (j : ℝ) * (n : ℝ) * Real.cos ((n : ℝ) * Real.pi * p.1) *
    Real.sin ((j : ℝ) * Real.pi * p.1) + ((j : ℝ) ^ 2 + (k : ℝ) ^ 2 + (n : ℝ) ^ 2) *
    (Real.cos ((j : ℝ) * Real.pi * p.1) * Real.sin ((n : ℝ) * Real.pi * p.1))) *
    Real.sin ((k : ℝ) * Real.pi * p.2)

theorem analyticalType4F_def (n k j : ℕ) (p : ℝ × ℝ) : analyticalType4F n k j p =
    -Real.pi ^ 2 * (2 * (j : ℝ) * (n : ℝ) * Real.cos ((n : ℝ) * Real.pi * p.1) *
      Real.sin ((j : ℝ) * Real.pi * p.1) + ((j : ℝ) ^ 2 + (k : ℝ) ^ 2 + (n : ℝ) ^ 2) *
      (Real.cos ((j : ℝ) * Real.pi * p.1) * Real.sin ((n : ℝ) * Real.pi * p.1))) *
      Real.sin ((k : ℝ) * Real.pi * p.2) := by rfl

private theorem analyticalType4U_eq_separable (n k j : ℕ) :
    analyticalType4U n k j = fun p ↦ type4FactorX n j p.1 * eigenfunction1D k p.2 := by
  ext p; rw [analyticalType4U_def, type4FactorX, cosMode1D]
  simp only [eigenfunction1D_def]; ring

/-- When $j = n$, the Type 4 solution reduces to the Type 3 solution. -/
theorem analyticalType4U_eq_analyticalType3U (n k : ℕ) (p : ℝ × ℝ) :
    analyticalType4U n k n p = analyticalType3U n k p := by
  rw [analyticalType4U_def, analyticalType3U_def]

/-- When $j = n$, the Type 4 forcing function reduces to the Type 3 forcing function. -/
theorem analyticalType4F_eq_analyticalType3F (n k : ℕ) (p : ℝ × ℝ) :
    analyticalType4F n k n p = analyticalType3F n k p := by
  rw [analyticalType4F_def, analyticalType3F_def,
    show 2 * (n : ℝ) * Real.pi * p.1 = 2 * ((n : ℝ) * Real.pi * p.1) from by ring,
    Real.sin_two_mul]; ring

/-- Type 4 solution $\sin(n\pi x)\sin(k\pi y)\cos(j\pi x)$ is $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_analyticalType4U (n k j : ℕ) : ContDiff ℝ ⊤ (analyticalType4U n k j) := by
  rw [show analyticalType4U n k j = fun p : ℝ × ℝ ↦ eigenfunction1D n p.1 *
      eigenfunction1D k p.2 * cosMode1D j p.1 from
    funext fun p ↦ by rw [analyticalType4U_def, cosMode1D]; simp only [eigenfunction1D_def]]
  exact (((contDiff_eigenfunction1D n).comp contDiff_fst).mul ((contDiff_eigenfunction1D k).comp
    contDiff_snd)).mul ((contDiff_cosMode1D j).comp contDiff_fst)

/-- Type 4 solution $\sin(n\pi x)\sin(k\pi y)\cos(j\pi x)$ vanishes on $\partial\Omega$. -/
theorem analyticalType4U_isDirichletZero (n k j : ℕ) :
    IsDirichletZero (analyticalType4U n k j) := by
  rw [show analyticalType4U n k j = fun p ↦ eigenfunction2D n k p *
      Real.cos ((j : ℝ) * Real.pi * p.1) from
    funext fun p ↦ by rw [analyticalType4U_def, eigenfunction2D_def]]
  exact isDirichletZero_mul_right (eigenfunction2D_isDirichletZero n k)

/-- First partial derivative $\partial_x u$ for Type 4 analytical solution. -/
theorem partialX_analyticalType4U (n k j : ℕ) (p : ℝ × ℝ) : partialX (analyticalType4U n k j) p =
    ((n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * p.1) * Real.cos ((j : ℝ) * Real.pi * p.1) -
      (j : ℝ) * Real.pi * Real.sin ((n : ℝ) * Real.pi * p.1) *
        Real.sin ((j : ℝ) * Real.pi * p.1)) * Real.sin ((k : ℝ) * Real.pi * p.2) := by
  rw [analyticalType4U_eq_separable, partialX_mul_separable, deriv_type4FactorX]
  simp only [cosMode1D, eigenfunction1D_def]

/-- First partial derivative $\partial_y u$ for Type 4 analytical solution. -/
theorem partialY_analyticalType4U (n k j : ℕ) (p : ℝ × ℝ) : partialY (analyticalType4U n k j) p =
    (k : ℝ) * Real.pi * Real.sin ((n : ℝ) * Real.pi * p.1) *
      Real.cos ((k : ℝ) * Real.pi * p.2) * Real.cos ((j : ℝ) * Real.pi * p.1) := by
  rw [analyticalType4U_eq_separable, partialY_mul_separable, deriv_eigenfunction1D, type4FactorX]
  simp only [cosMode1D, eigenfunction1D_def]; ring

/-- Second partial derivative $\partial_x^2 u$ for Type 4 analytical solution. -/
theorem partialXX_analyticalType4U (n k j : ℕ) (p : ℝ × ℝ) :
    partialXX (analyticalType4U n k j) p =
      -Real.pi ^ 2 * (2 * (j : ℝ) * (n : ℝ) * Real.cos ((n : ℝ) * Real.pi * p.1) *
        Real.sin ((j : ℝ) * Real.pi * p.1) + ((j : ℝ) ^ 2 + (n : ℝ) ^ 2) *
        (Real.cos ((j : ℝ) * Real.pi * p.1) * Real.sin ((n : ℝ) * Real.pi * p.1))) *
        Real.sin ((k : ℝ) * Real.pi * p.2) := by
  rw [analyticalType4U_eq_separable, partialXX_mul_separable, deriv2_type4FactorX]
  simp only [cosMode1D, eigenfunction1D_def]; ring

/-- Second partial derivative $\partial_y^2 u$ for Type 4 analytical solution. -/
theorem partialYY_analyticalType4U (n k j : ℕ) (p : ℝ × ℝ) :
    partialYY (analyticalType4U n k j) p =
      -((k : ℝ) * Real.pi) ^ 2 * analyticalType4U n k j p := by
  conv_lhs => rw [analyticalType4U_eq_separable, partialYY_mul_separable, deriv2_eigenfunction1D,
    type4FactorX, eigenvalue1D_def]; simp only [cosMode1D, eigenfunction1D_def]
  rw [analyticalType4U_def]; ring

/-- Exact 2D Laplacian identity $\Delta u = f$ for Type 4 analytical pairs. -/
theorem laplacian2D_analyticalType4U (n k j : ℕ) (p : ℝ × ℝ) :
    laplacian2D (analyticalType4U n k j) p = analyticalType4F n k j p := by
  rw [laplacian2D_def, partialXX_analyticalType4U, partialYY_analyticalType4U,
    analyticalType4U_def, analyticalType4F_def]; ring

/-- Every Type 4 analytical pair $(u, f)$ solves the $C^2$ Dirichlet Poisson problem. -/
theorem isPoissonSolution_analyticalType4 (n k j : ℕ) : IsPoissonSolution (analyticalType4U n k j)
    (analyticalType4F n k j) := isPoissonSolution_of_contDiff (contDiff_analyticalType4U n k j)
  (analyticalType4U_isDirichletZero n k j) (laplacian2D_analyticalType4U n k j)

/-- Concrete Type 4 benchmark solution family with $n = 2$ and $k = 2$ (Figure 7,
`fig:ana_type4`). -/
theorem isPoissonSolution_analyticalType4_fig7 (j : ℕ) :
    IsPoissonSolution (analyticalType4U 2 2 j) (analyticalType4F 2 2 j) :=
  isPoissonSolution_analyticalType4 2 2 j

/-- Non-degeneracy of the $n = 2, k = 2, j = 1$ Type 4 solution at $(1/4, 1/4) \in (0, 1)^2$. -/
theorem analyticalType4U_fig7_eval : analyticalType4U 2 2 1 (1 / 4, 1 / 4) = Real.sqrt 2 / 2 := by
  rw [analyticalType4U_def]; push_cast
  rw [mul_pi_div 2 4 (by norm_num), one_mul,
    show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 from by ring,
    Real.sin_pi_div_two, Real.cos_pi_div_four]; ring

theorem analyticalType4U_fig7_ne_zero : analyticalType4U 2 2 1 (1 / 4, 1 / 4) ≠ 0 := by
  rw [analyticalType4U_fig7_eval]; positivity

/-- Concrete Type 4 Figure 7 specialization with $n = 2$, $k = 2$, and high-frequency modulation
$j = 10$. -/
theorem isPoissonSolution_analyticalType4_fig7_j10 :
    IsPoissonSolution (analyticalType4U 2 2 10) (analyticalType4F 2 2 10) :=
  isPoissonSolution_analyticalType4_fig7 10

/-- Non-degeneracy of the $n = 2, k = 2, j = 10$ Type 4 Figure 7 solution at
$(1/5, 1/4) \in (0, 1)^2$. -/
theorem analyticalType4U_fig7_j10_pos : 0 < analyticalType4U 2 2 10 (1 / 5, 1 / 4) := by
  rw [analyticalType4U_def]
  push_cast
  have hx : (2 : ℝ) * Real.pi * (1 / 5 : ℝ) = 2 * Real.pi / 5 := by ring
  have hy : (2 : ℝ) * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  have hj : (10 : ℝ) * Real.pi * (1 / 5 : ℝ) = 2 * Real.pi := by ring
  rw [hx, hy, hj, Real.sin_pi_div_two, Real.cos_two_pi, mul_one, mul_one]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by have := Real.pi_pos; linarith)

theorem analyticalType4U_fig7_j10_ne_zero : analyticalType4U 2 2 10 (1 / 5, 1 / 4) ≠ 0 :=
  analyticalType4U_fig7_j10_pos.ne'

/-! ### 5. Type 5 Analytical Solution Pairs -/

private noncomputable def polyExpPos (x : ℝ) : ℝ :=
  (x - 1) * x * Real.exp x

private theorem deriv_polyExpPos (x : ℝ) :
    deriv polyExpPos x = (x ^ 2 + x - 1) * Real.exp x := by
  rw [show polyExpPos = fun t : ℝ ↦ (t - 1) * t * Real.exp t from rfl,
    (((hasDerivAt_var x).sub_const 1).fun_mul (hasDerivAt_var x)).fun_mul
      (Real.hasDerivAt_exp x) |>.deriv]; ring

private theorem deriv2_polyExpPos (x : ℝ) :
    deriv (deriv polyExpPos) x = x * (x + 3) * Real.exp x := by
  rw [show deriv polyExpPos = fun t : ℝ ↦ (t ^ 2 + t - 1) * Real.exp t from
    funext deriv_polyExpPos,
    ((((hasDerivAt_pow 2 x).fun_add (hasDerivAt_var x)).sub_const 1).fun_mul
      (Real.hasDerivAt_exp x)).deriv]; ring

private noncomputable def polyExpNeg (y : ℝ) : ℝ :=
  (y - 1) * y * Real.exp (-y)

private theorem deriv_polyExpNeg (y : ℝ) :
    deriv polyExpNeg y = (-y ^ 2 + 3 * y - 1) * Real.exp (-y) := by
  rw [show polyExpNeg = fun t : ℝ ↦ (t - 1) * t * Real.exp (-t) from rfl,
    (((hasDerivAt_var y).sub_const 1).fun_mul (hasDerivAt_var y)).fun_mul
      (hasDerivAt_var y).fun_neg.exp |>.deriv]; ring

private theorem deriv2_polyExpNeg (y : ℝ) :
    deriv (deriv polyExpNeg) y = (y - 1) * (y - 4) * Real.exp (-y) := by
  rw [show deriv polyExpNeg = fun t : ℝ ↦ (-t ^ 2 + 3 * t - 1) * Real.exp (-t) from
    funext deriv_polyExpNeg,
    ((((hasDerivAt_pow 2 y).fun_neg.fun_add ((hasDerivAt_var y).const_mul 3)).sub_const
      1).fun_mul (hasDerivAt_var y).fun_neg.exp).deriv]; ring

/-- Type 5 analytical solution $u(x, y) = n(x - 1)x(y - 1)y \exp(x - y)$. -/
noncomputable def analyticalType5U (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  (n : ℝ) * (p.1 - 1) * p.1 * (p.2 - 1) * p.2 * Real.exp (p.1 - p.2)

theorem analyticalType5U_def (n : ℕ) (p : ℝ × ℝ) : analyticalType5U n p =
    (n : ℝ) * (p.1 - 1) * p.1 * (p.2 - 1) * p.2 * Real.exp (p.1 - p.2) := by rfl

/-- Type 5 analytical forcing $f(x, y) = 2\exp(x - y) n x(y - 1)(2 + x(y - 2) + y)$. -/
noncomputable def analyticalType5F (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  2 * Real.exp (p.1 - p.2) * (n : ℝ) * p.1 * (p.2 - 1) * (2 + p.1 * (p.2 - 2) + p.2)

theorem analyticalType5F_def (n : ℕ) (p : ℝ × ℝ) : analyticalType5F n p = 2 * Real.exp (p.1 - p.2) *
    (n : ℝ) * p.1 * (p.2 - 1) * (2 + p.1 * (p.2 - 2) + p.2) := by rfl

/-- Type 5 solution factors as $u(x, y) = n E(x, y) \exp(x - y)$. -/
theorem analyticalType5U_eq_dirichletEnvelope (n : ℕ) (p : ℝ × ℝ) :
    analyticalType5U n p = (n : ℝ) * dirichletEnvelope p * Real.exp (p.1 - p.2) := by
  rw [analyticalType5U_def, dirichletEnvelope_def]; ring

private theorem analyticalType5U_eq_separable (n : ℕ) :
    analyticalType5U n = fun p ↦ (n : ℝ) * (polyExpPos p.1 * polyExpNeg p.2) := by
  ext p
  rw [analyticalType5U_def, polyExpPos, polyExpNeg, sub_eq_add_neg p.1 p.2, Real.exp_add]; ring

/-- Type 5 solution $u(x, y) = n(x - 1)x(y - 1)y \exp(x - y)$ is $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_analyticalType5U (n : ℕ) : ContDiff ℝ ⊤ (analyticalType5U n) := by
  rw [show analyticalType5U n = fun p : ℝ × ℝ ↦ (n : ℝ) * dirichletEnvelope p *
      Real.exp (p.1 - p.2) from funext (analyticalType5U_eq_dirichletEnvelope n)]
  exact (contDiff_const.mul contDiff_dirichletEnvelope).mul
    (Real.contDiff_exp.comp (contDiff_fst.sub contDiff_snd))

/-- Type 5 solution $u(x, y) = n(x - 1)x(y - 1)y \exp(x - y)$ vanishes on $\partial\Omega$. -/
theorem analyticalType5U_isDirichletZero (n : ℕ) : IsDirichletZero (analyticalType5U n) := by
  rw [show analyticalType5U n = fun p ↦ dirichletEnvelope p * ((n : ℝ) *
      Real.exp (p.1 - p.2)) from funext fun p ↦ by rw [analyticalType5U_eq_dirichletEnvelope]; ring]
  exact isDirichletZero_mul_right dirichletEnvelope_isDirichletZero

/-- First partial derivative $\partial_x u$ for Type 5 analytical solution. -/
theorem partialX_analyticalType5U (n : ℕ) (p : ℝ × ℝ) : partialX (analyticalType5U n) p =
    (n : ℝ) * (p.1 ^ 2 + p.1 - 1) * (p.2 - 1) * p.2 * Real.exp (p.1 - p.2) := by
  rw [analyticalType5U_eq_separable, partialX_const_mul, partialX_mul_separable,
    deriv_polyExpPos, polyExpNeg, sub_eq_add_neg p.1 p.2, Real.exp_add]; ring

/-- First partial derivative $\partial_y u$ for Type 5 analytical solution. -/
theorem partialY_analyticalType5U (n : ℕ) (p : ℝ × ℝ) : partialY (analyticalType5U n) p =
    (n : ℝ) * (p.1 - 1) * p.1 * (-p.2 ^ 2 + 3 * p.2 - 1) * Real.exp (p.1 - p.2) := by
  rw [analyticalType5U_eq_separable, partialY_const_mul, partialY_mul_separable,
    deriv_polyExpNeg, polyExpPos, sub_eq_add_neg p.1 p.2, Real.exp_add]; ring

/-- Second partial derivative $\partial_x^2 u$ for Type 5 analytical solution. -/
theorem partialXX_analyticalType5U (n : ℕ) (p : ℝ × ℝ) : partialXX (analyticalType5U n) p =
    (n : ℝ) * p.1 * (p.1 + 3) * (p.2 - 1) * p.2 * Real.exp (p.1 - p.2) := by
  rw [analyticalType5U_eq_separable, partialXX_const_mul, partialXX_mul_separable,
    deriv2_polyExpPos, polyExpNeg, sub_eq_add_neg p.1 p.2, Real.exp_add]; ring

/-- Second partial derivative $\partial_y^2 u$ for Type 5 analytical solution. -/
theorem partialYY_analyticalType5U (n : ℕ) (p : ℝ × ℝ) : partialYY (analyticalType5U n) p =
    (n : ℝ) * (p.1 - 1) * p.1 * (p.2 - 1) * (p.2 - 4) * Real.exp (p.1 - p.2) := by
  rw [analyticalType5U_eq_separable, partialYY_const_mul, partialYY_mul_separable,
    deriv2_polyExpNeg, polyExpPos, sub_eq_add_neg p.1 p.2, Real.exp_add]; ring

/-- Exact 2D Laplacian identity $\Delta u = f$ for Type 5 analytical pairs. -/
theorem laplacian2D_analyticalType5U (n : ℕ) (p : ℝ × ℝ) :
    laplacian2D (analyticalType5U n) p = analyticalType5F n p := by
  rw [laplacian2D_def, partialXX_analyticalType5U, partialYY_analyticalType5U,
    analyticalType5F_def]; ring

/-- Every Type 5 analytical pair $(u, f)$ solves the $C^2$ Dirichlet Poisson problem. -/
theorem isPoissonSolution_analyticalType5 (n : ℕ) : IsPoissonSolution (analyticalType5U n)
    (analyticalType5F n) := isPoissonSolution_of_contDiff (contDiff_analyticalType5U n)
    (analyticalType5U_isDirichletZero n) (laplacian2D_analyticalType5U n)

/-- Concrete Type 5 benchmark solution with $n = 2$ (Figure 8, `fig:ana_type5`). -/
theorem isPoissonSolution_analyticalType5_fig8 : IsPoissonSolution (analyticalType5U 2)
    (analyticalType5F 2) := isPoissonSolution_analyticalType5 2

/-- Non-degeneracy of the $n = 2$ Type 5 benchmark solution at the center $(1/2, 1/2)$. -/
theorem analyticalType5U_fig8_center : analyticalType5U 2 (1 / 2, 1 / 2) = 1 / 8 := by
  rw [analyticalType5U_def]; simp only [sub_self, Real.exp_zero]; norm_num

theorem analyticalType5U_fig8_center_ne_zero : analyticalType5U 2 (1 / 2, 1 / 2) ≠ 0 := by
  rw [analyticalType5U_fig8_center]; norm_num

/-- Exact forcing value $f(1/2, 1/2) = -7/4$ for the $n = 2$ Type 5 benchmark pair. -/
theorem analyticalType5F_fig8_center : analyticalType5F 2 (1 / 2, 1 / 2) = -(7 / 4 : ℝ) := by
  rw [analyticalType5F_def]; simp only [sub_self, Real.exp_zero]; norm_num

/-! ### 6. Type 6 Analytical Solution Pairs -/

private theorem partialX_swap (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ u q.swap) p = partialY u p.swap := by rw [partialX_def, partialY_def]; rfl

private theorem partialY_swap (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY (fun q ↦ u q.swap) p = partialX u p.swap := by rw [partialY_def, partialX_def]; rfl

private theorem partialXX_swap (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXX (fun q ↦ u q.swap) p = partialYY u p.swap := by rw [partialXX_def, partialYY_def]; rfl

private theorem partialYY_swap (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialYY (fun q ↦ u q.swap) p = partialXX u p.swap := by rw [partialYY_def, partialXX_def]; rfl

/-- Type 6 analytical solution $u(x, y) = n(x - 1)x(y - 1)y \exp(y - x)$. -/
noncomputable def analyticalType6U (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  (n : ℝ) * (p.1 - 1) * p.1 * (p.2 - 1) * p.2 * Real.exp (p.2 - p.1)

theorem analyticalType6U_def (n : ℕ) (p : ℝ × ℝ) : analyticalType6U n p =
    (n : ℝ) * (p.1 - 1) * p.1 * (p.2 - 1) * p.2 * Real.exp (p.2 - p.1) := by rfl

/-- Type 6 analytical forcing $f(x, y) = 2n\exp(y - x) y(x - 1)(2 + x - 2y + xy)$. -/
noncomputable def analyticalType6F (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  2 * (n : ℝ) * Real.exp (p.2 - p.1) * p.2 * (p.1 - 1) * (2 + p.1 - 2 * p.2 + p.1 * p.2)

theorem analyticalType6F_def (n : ℕ) (p : ℝ × ℝ) : analyticalType6F n p = 2 * (n : ℝ) *
    Real.exp (p.2 - p.1) * p.2 * (p.1 - 1) * (2 + p.1 - 2 * p.2 + p.1 * p.2) := by rfl

/-- Type 6 solution factors as $u(x, y) = n E(x, y) \exp(y - x)$. -/
theorem analyticalType6U_eq_dirichletEnvelope (n : ℕ) (p : ℝ × ℝ) :
    analyticalType6U n p = (n : ℝ) * dirichletEnvelope p * Real.exp (p.2 - p.1) := by
  rw [analyticalType6U_def, dirichletEnvelope_def]; ring

/-- Coordinate-swap duality between Type 6 and Type 5 solutions: $u_6(x, y) = u_5(y, x)$. -/
theorem analyticalType6U_eq_swap_analyticalType5U (n : ℕ) (p : ℝ × ℝ) :
    analyticalType6U n p = analyticalType5U n p.swap := by
  rw [analyticalType6U_def, analyticalType5U_def]; dsimp [Prod.swap]; ring

private theorem type6U_swap (n : ℕ) : analyticalType6U n = fun q ↦ analyticalType5U n q.swap :=
  funext (analyticalType6U_eq_swap_analyticalType5U n)

/-- Coordinate-swap duality between Type 6 and Type 5 forcing: $f_6(x, y) = f_5(y, x)$. -/
theorem analyticalType6F_eq_swap_analyticalType5F (n : ℕ) (p : ℝ × ℝ) :
    analyticalType6F n p = analyticalType5F n p.swap := by
  rw [analyticalType6F_def, analyticalType5F_def]; dsimp [Prod.swap]; ring

/-- Type 6 solution $u(x, y) = n(x - 1)x(y - 1)y \exp(y - x)$ is $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_analyticalType6U (n : ℕ) : ContDiff ℝ ⊤ (analyticalType6U n) := by
  rw [type6U_swap]; exact (contDiff_analyticalType5U n).comp (contDiff_snd.prodMk contDiff_fst)

/-- Type 6 solution $u(x, y) = n(x - 1)x(y - 1)y \exp(y - x)$ vanishes on $\partial\Omega$. -/
theorem analyticalType6U_isDirichletZero (n : ℕ) : IsDirichletZero (analyticalType6U n) := by
  rw [show analyticalType6U n = fun p ↦ dirichletEnvelope p * ((n : ℝ) *
      Real.exp (p.2 - p.1)) from funext fun p ↦ by rw [analyticalType6U_eq_dirichletEnvelope]; ring]
  exact isDirichletZero_mul_right dirichletEnvelope_isDirichletZero

/-- First partial derivative $\partial_x u$ for Type 6 analytical solution. -/
theorem partialX_analyticalType6U (n : ℕ) (p : ℝ × ℝ) : partialX (analyticalType6U n) p =
    (n : ℝ) * (-p.1 ^ 2 + 3 * p.1 - 1) * (p.2 - 1) * p.2 * Real.exp (p.2 - p.1) := by
  rw [type6U_swap, partialX_swap, partialY_analyticalType5U]; dsimp [Prod.swap]; ring

/-- First partial derivative $\partial_y u$ for Type 6 analytical solution. -/
theorem partialY_analyticalType6U (n : ℕ) (p : ℝ × ℝ) : partialY (analyticalType6U n) p =
    (n : ℝ) * (p.1 - 1) * p.1 * (p.2 ^ 2 + p.2 - 1) * Real.exp (p.2 - p.1) := by
  rw [type6U_swap, partialY_swap, partialX_analyticalType5U]; dsimp [Prod.swap]; ring

/-- Second partial derivative $\partial_x^2 u$ for Type 6 analytical solution. -/
theorem partialXX_analyticalType6U (n : ℕ) (p : ℝ × ℝ) : partialXX (analyticalType6U n) p =
    (n : ℝ) * (p.1 - 1) * (p.1 - 4) * (p.2 - 1) * p.2 * Real.exp (p.2 - p.1) := by
  rw [type6U_swap, partialXX_swap, partialYY_analyticalType5U]; dsimp [Prod.swap]; ring

/-- Second partial derivative $\partial_y^2 u$ for Type 6 analytical solution. -/
theorem partialYY_analyticalType6U (n : ℕ) (p : ℝ × ℝ) : partialYY (analyticalType6U n) p =
    (n : ℝ) * (p.1 - 1) * p.1 * p.2 * (p.2 + 3) * Real.exp (p.2 - p.1) := by
  rw [type6U_swap, partialYY_swap, partialXX_analyticalType5U]; dsimp [Prod.swap]; ring

/-- Exact 2D Laplacian identity $\Delta u = f$ for Type 6 analytical pairs. -/
theorem laplacian2D_analyticalType6U (n : ℕ) (p : ℝ × ℝ) :
    laplacian2D (analyticalType6U n) p = analyticalType6F n p := by
  rw [laplacian2D_def, partialXX_analyticalType6U, partialYY_analyticalType6U,
    analyticalType6F_def]; ring

/-- Every Type 6 analytical pair $(u, f)$ solves the $C^2$ Dirichlet Poisson problem. -/
theorem isPoissonSolution_analyticalType6 (n : ℕ) : IsPoissonSolution (analyticalType6U n)
    (analyticalType6F n) := isPoissonSolution_of_contDiff (contDiff_analyticalType6U n)
    (analyticalType6U_isDirichletZero n) (laplacian2D_analyticalType6U n)

/-- Concrete Type 6 benchmark solution with $n = 8$ (Figure 9, `fig:ana_type6`). -/
theorem isPoissonSolution_analyticalType6_fig9 : IsPoissonSolution (analyticalType6U 8)
    (analyticalType6F 8) := isPoissonSolution_analyticalType6 8

/-- Non-degeneracy of the $n = 8$ Type 6 benchmark solution at the center $(1/2, 1/2)$. -/
theorem analyticalType6U_fig9_center : analyticalType6U 8 (1 / 2, 1 / 2) = 1 / 2 := by
  rw [analyticalType6U_def]; simp only [sub_self, Real.exp_zero]; norm_num

theorem analyticalType6U_fig9_center_ne_zero : analyticalType6U 8 (1 / 2, 1 / 2) ≠ 0 := by
  rw [analyticalType6U_fig9_center]; norm_num

/-- Exact forcing value $f(1/2, 1/2) = -7$ for the $n = 8$ Type 6 benchmark pair. -/
theorem analyticalType6F_fig9_center : analyticalType6F 8 (1 / 2, 1 / 2) = -7 := by
  rw [analyticalType6F_def]; simp only [sub_self, Real.exp_zero]; norm_num

end Papers.arxiv_2402_08563
