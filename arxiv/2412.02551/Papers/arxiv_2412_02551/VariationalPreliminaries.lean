module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Williams, Mathijs Wintraecken,
   "Quasi-optimal interpolation of gradients and vector-fields on protected Delaunay meshes in
   $\mathbb{R}^d$", arXiv:2412.02551, https://arxiv.org/abs/2412.02551. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Sobolev.Poincare.W1p0

import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.PDE.ClassicalSolution

/-!
# Variational Preliminaries, Elliptic Galerkin Theory, and Roughness in $\mathbb{R}^d$

This module formalizes the Sobolev norm identities, strong-to-weak Poisson integration by parts,
elliptic variational formulation, Ritz energy minimization, two-mesh Galerkin error identity, and
$d$-dimensional gradient roughness functional on open subsets $\Omega \subseteq \mathbb{R}^d$ under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2412.02551».norm_sq_scalarL2_eq_setIntegral`,
  `Papers.«arxiv-2412.02551».norm_sq_vectorL2_eq_setIntegral`,
  `Papers.«arxiv-2412.02551».norm_sq_w12_eq_setIntegral`,
  `Papers.«arxiv-2412.02551».h10GradNorm`,
  `Papers.«arxiv-2412.02551».h10GradNorm_sq_eq_setIntegral`: Lebesgue integral formulas for scalar
  $L^2(\Omega)$, vector $L^2(\Omega)$, $H^1(\Omega)$, and the $H^1_0(\Omega)$ gradient seminorm.
* `Papers.«arxiv-2412.02551».dirichletForm`, `Papers.«arxiv-2412.02551».dirichletFormBilin`,
  `Papers.«arxiv-2412.02551».dirichletForm_eq_setIntegral`,
  `Papers.«arxiv-2412.02551».dirichletForm_eq_setIntegral_sum_coord`,
  `Papers.«arxiv-2412.02551».dirichletForm_fin_four_eq_setIntegral`: symmetric Dirichlet bilinear
  form $a_h(u, v) = \langle \nabla u, \nabla v \rangle_{L^2(\Omega)}$ and its coordinate integral
  expansions in $\mathbb{R}^d$ and $\mathbb{R}^4$.
* `Papers.«arxiv-2412.02551».loadFunctional`, `Papers.«arxiv-2412.02551».loadFunctionalCLM`,
  `Papers.«arxiv-2412.02551».loadFunctional_eq_setIntegral`: continuous linear load functional
  $L_h(v) = \int_\Omega f v$.
* `Papers.«arxiv-2412.02551».abs_dirichletForm_le`,
  `Papers.«arxiv-2412.02551».exists_coercive_dirichletForm_w1p0`,
  `Papers.«arxiv-2412.02551».IsGalerkinSolution`,
  `Papers.«arxiv-2412.02551».existsUnique_isGalerkinSolution`,
  `Papers.«arxiv-2412.02551».exists_isGalerkinSolution_of_classical_poisson`,
  `Papers.«arxiv-2412.02551».forall_dirichletForm_eq_loadFunctional_of_classical_poisson`,
  `Papers.«arxiv-2412.02551».galerkin_orthogonality`: continuity, Poincaré coercivity, Lax–Milgram
  unique existence on closed subspaces $V_h \subseteq H^1_0(\Omega)$, strong-to-weak Poisson
  integration by parts, and Galerkin orthogonality.
* `Papers.«arxiv-2412.02551».energyNorm`, `Papers.«arxiv-2412.02551».lagrangianFunctional`,
  `Papers.«arxiv-2412.02551».lagrangianFunctional_sub_eq_energyNorm_sq`,
  `Papers.«arxiv-2412.02551».lagrangianFunctional_le_of_isGalerkinSolution`,
  `Papers.«arxiv-2412.02551».isMinOn_lagrangianFunctional`,
  `Papers.«arxiv-2412.02551».energyNorm_sub_sq_eq_lagrangianFunctional_sub_add`,
  `Papers.«arxiv-2412.02551».energyNorm_sub_le_of_lagrangianFunctional_le`: energy seminorm,
  Lagrangian functional, Ritz minimization, and two-mesh Galerkin error identity and monotonicity.
* `Papers.«arxiv-2412.02551».roughnessRd`,
  `Papers.«arxiv-2412.02551».roughnessRd_eq_setIntegral_sum_sq`,
  `Papers.«arxiv-2412.02551».roughnessRd_eq_h10GradNorm_sq`,
  `Papers.«arxiv-2412.02551».unitBall4D`,
  `Papers.«arxiv-2412.02551».exists_galerkin_witness_unitBall4D`: $d$-dimensional roughness
  functional and 4D non-vacuity witness on the open unit ball in $\mathbb{R}^4$.

## Source correspondence

* `lipics-v2021-sample-article.tex` (`arXiv:2412.02551v1`):
  * `\label{prelim_section}` (Subsection 2.1): `norm_sq_scalarL2_eq_setIntegral`,
    `norm_sq_vectorL2_eq_setIntegral`, `norm_sq_w12_eq_setIntegral`, `h10GradNorm`,
    `h10GradNorm_sq_eq_setIntegral`.
  * `\label{elliptic_example}`, `\label{elliptic_strong}`, `\label{elliptic_fem}`
    (Subsection 2.2): `dirichletForm`, `dirichletFormBilin`, `dirichletForm_eq_setIntegral`,
    `dirichletForm_eq_setIntegral_sum_coord`, `dirichletForm_fin_four_eq_setIntegral`,
    `norm_sq_w12_fin_four_eq_setIntegral`, `loadFunctional`, `loadFunctionalCLM`,
    `loadFunctional_eq_setIntegral`, `abs_dirichletForm_le`, `exists_coercive_dirichletForm_w1p0`,
    `IsGalerkinSolution`, `existsUnique_isGalerkinSolution`,
    `exists_isGalerkinSolution_of_classical_poisson`,
    `forall_dirichletForm_eq_loadFunctional_of_classical_poisson`, `galerkin_orthogonality`,
    `energyNorm`, `energyNorm_eq_zero_iff_mem_w1p0`.
  * `\label{jdef}` and Ritz / two-mesh identities (Subsection 2.2): `lagrangianFunctional`,
    `lagrangianFunctional_sub_eq_energyNorm_sq`, `lagrangianFunctional_le_of_isGalerkinSolution`,
    `isMinOn_lagrangianFunctional`, `energyNorm_sub_sq_eq_lagrangianFunctional_sub_add`,
    `energyNorm_sub_le_of_lagrangianFunctional_le`.
  * Subsection 2.3 and 4D witness: `roughnessRd`, `roughnessRd_eq_setIntegral_sum_sq`,
    `roughnessRd_eq_h10GradNorm_sq`, `unitBall4D`, `exists_galerkin_witness_unitBall4D`.

## Formalization notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2412_02551

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Laplacian

/-! ### Sobolev and $L^2$ Norm Integral Representations -/

section SobolevNorms

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))

/-- Pointwise inner product expansion on $\mathbb{R}^d$ in standard coordinates. -/
private lemma euclidean_inner_eq_sum_coord (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ = ∑ m : Fin d, x m * y m := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [star_trivial, mul_comm]

/-- Four-dimensional inner product expansion on $\mathbb{R}^4$ in coordinates
$(x, y, z, w) = (0, 1, 2, 3)$. -/
private lemma euclidean_inner_fin_four_eq (a b : EuclideanSpace ℝ (Fin 4)) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 := by
  rw [euclidean_inner_eq_sum_coord, Fin.sum_univ_four]

/-- Squared $L^2(\Omega)$ norm of a scalar function as the Lebesgue integral of its square over
$\Omega \subseteq \mathbb{R}^d$. -/
theorem norm_sq_scalarL2_eq_setIntegral
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖f‖ ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])

/-- Squared $L^2(\Omega)$ norm of a vector field $F : \Omega \to \mathbb{R}^d$ as the Lebesgue
integral of the pointwise Euclidean inner product $\langle F(x), F(x) \rangle_{\mathbb{R}}$. -/
theorem norm_sq_vectorL2_eq_setIntegral
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖F‖ ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪F x, F x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]

/-- Squared $H^1(\Omega)$ norm of $u \in W^{1,2}(\Omega)$ as the integral over $\Omega$ of
$u(x)^2 + \langle \nabla u(x), \nabla u(x) \rangle_{\mathbb{R}}$. -/
theorem norm_sq_w12_eq_setIntegral (u : TauCeti.W1p volume Ω 2) :
    ‖u‖ ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ((TauCeti.W1p.valueL u x) ^ 2 +
        ⟪TauCeti.W1p.gradientL u x, TauCeti.W1p.gradientL u x⟫_ℝ) := by
  have hval_int : Integrable (fun x ↦ (TauCeti.W1p.valueL u x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine (Lp.memLp (TauCeti.W1p.valueL u)).norm.integrable_sq.congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs]
  have hgrad_int : Integrable (fun x ↦ ⟪TauCeti.W1p.gradientL u x, TauCeti.W1p.gradientL u x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine (Lp.memLp (TauCeti.W1p.gradientL u)).norm.integrable_sq.congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [real_inner_self_eq_norm_sq]
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u,
    ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.gradientL_apply,
    norm_sq_scalarL2_eq_setIntegral Ω (TauCeti.W1p.valueL u),
    norm_sq_vectorL2_eq_setIntegral Ω (TauCeti.W1p.gradientL u), ← integral_add hval_int hgrad_int]

/-- Four-dimensional $H^1(\Omega)$ squared norm coordinate expansion on
$\Omega_4 \subseteq \mathbb{R}^4$:
$\|v\|^2 = \int_{\Omega_4} (v^2 + (\partial_x v)^2 + (\partial_y v)^2 + (\partial_z v)^2
  + (\partial_w v)^2)\, dV$. -/
theorem norm_sq_w12_fin_four_eq_setIntegral
    (Ω₄ : Opens (EuclideanSpace ℝ (Fin 4))) (v : TauCeti.W1p volume Ω₄ 2) :
    ‖v‖ ^ 2 = ∫ x in (Ω₄ : Set (EuclideanSpace ℝ (Fin 4))),
      ((TauCeti.W1p.valueL v x) ^ 2 + (TauCeti.W1p.gradientL v x 0) ^ 2 +
        (TauCeti.W1p.gradientL v x 1) ^ 2 + (TauCeti.W1p.gradientL v x 2) ^ 2 +
        (TauCeti.W1p.gradientL v x 3) ^ 2) := by
  rw [norm_sq_w12_eq_setIntegral Ω₄ v]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [euclidean_inner_fin_four_eq]; ring

/-- The $H^1_0(\Omega)$ gradient seminorm $\|u\|_{H^1_0(\Omega)} := \|\nabla u\|_{L^2(\Omega)}$ of a
Sobolev function $u \in H^1(\Omega)$. -/
def h10GradNorm (u : TauCeti.W1p volume Ω 2) : ℝ :=
  ‖TauCeti.W1p.gradientL u‖

/-- Definitional formula for `h10GradNorm`. -/
theorem h10GradNorm_def (u : TauCeti.W1p volume Ω 2) :
    h10GradNorm Ω u = ‖TauCeti.W1p.gradientL u‖ := rfl

/-- Nonnegativity of `h10GradNorm`. -/
theorem h10GradNorm_nonneg (u : TauCeti.W1p volume Ω 2) :
    0 ≤ h10GradNorm Ω u :=
  norm_nonneg _

@[simp, grind =]
theorem h10GradNorm_zero : h10GradNorm Ω 0 = 0 := by
  rw [h10GradNorm_def, map_zero, norm_zero]

@[simp, grind =]
theorem h10GradNorm_neg (u : TauCeti.W1p volume Ω 2) :
    h10GradNorm Ω (-u) = h10GradNorm Ω u := by
  rw [h10GradNorm_def, h10GradNorm_def, map_neg, norm_neg]

/-- Squared $H^1_0(\Omega)$ gradient seminorm as the integral over $\Omega$ of
$\langle \nabla u(x), \nabla u(x) \rangle_{\mathbb{R}}$. -/
theorem h10GradNorm_sq_eq_setIntegral (u : TauCeti.W1p volume Ω 2) :
    (h10GradNorm Ω u) ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪TauCeti.W1p.gradientL u x, TauCeti.W1p.gradientL u x⟫_ℝ := by
  rw [h10GradNorm_def, norm_sq_vectorL2_eq_setIntegral Ω (TauCeti.W1p.gradientL u)]

end SobolevNorms

/-! ### Elliptic Variational Formulation, Continuity, and Coercivity -/

section VariationalFormulation

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))

/-- The symmetric Dirichlet bilinear form
$a_h(u, v) := \langle \nabla u, \nabla v \rangle_{L^2(\Omega)}$ on $H^1(\Omega)$. -/
def dirichletForm (u v : TauCeti.W1p volume Ω 2) : ℝ :=
  ⟪TauCeti.W1p.gradientL u, TauCeti.W1p.gradientL v⟫_ℝ

/-- Definitional formula for `dirichletForm`. -/
theorem dirichletForm_def (u v : TauCeti.W1p volume Ω 2) :
    dirichletForm Ω u v = ⟪TauCeti.W1p.gradientL u, TauCeti.W1p.gradientL v⟫_ℝ := rfl

/-- Symmetry of the Dirichlet bilinear form: $a_h(u, v) = a_h(v, u)$. -/
theorem dirichletForm_symm (u v : TauCeti.W1p volume Ω 2) :
    dirichletForm Ω u v = dirichletForm Ω v u :=
  real_inner_comm _ _

@[simp, grind =]
theorem dirichletForm_zero_left (v : TauCeti.W1p volume Ω 2) :
    dirichletForm Ω 0 v = 0 := by
  rw [dirichletForm_def, map_zero, inner_zero_left]

@[simp, grind =]
theorem dirichletForm_zero_right (u : TauCeti.W1p volume Ω 2) :
    dirichletForm Ω u 0 = 0 := by
  rw [dirichletForm_def, map_zero, inner_zero_right]

/-- Diagonal nonnegativity $0 \le a_h(v, v)$ of the Dirichlet bilinear form. -/
theorem dirichletForm_self_nonneg (v : TauCeti.W1p volume Ω 2) :
    0 ≤ dirichletForm Ω v v :=
  real_inner_self_nonneg

/-- Diagonal identity $a_h(v, v) = \|\nabla v\|_{L^2(\Omega)}^2$. -/
theorem dirichletForm_self_eq_norm_gradientL_sq (v : TauCeti.W1p volume Ω 2) :
    dirichletForm Ω v v = ‖TauCeti.W1p.gradientL v‖ ^ 2 :=
  real_inner_self_eq_norm_sq _

/-- Bundled continuous bilinear Dirichlet form
$a_h : H^1(\Omega) \to_L H^1(\Omega) \to_L \mathbb{R}$. -/
def dirichletFormBilin :
    TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp TauCeti.W1p.gradientL TauCeti.W1p.gradientL

/-- Definitional formula for `dirichletFormBilin`. -/
theorem dirichletFormBilin_def :
    dirichletFormBilin Ω =
      (innerSL ℝ).bilinearComp TauCeti.W1p.gradientL TauCeti.W1p.gradientL := rfl

@[simp, grind =]
theorem dirichletFormBilin_apply (u v : TauCeti.W1p volume Ω 2) :
    dirichletFormBilin Ω u v = dirichletForm Ω u v := by
  simp [dirichletFormBilin_def, dirichletForm_def]

/-- Symmetry of the bundled bilinear Dirichlet form. -/
theorem dirichletFormBilin_symm (u v : TauCeti.W1p volume Ω 2) :
    dirichletFormBilin Ω u v = dirichletFormBilin Ω v u := by
  simp [dirichletForm_symm]

/-- Integral representation of the Dirichlet form:
$a_h(u, v) = \int_\Omega \langle \nabla u(x), \nabla v(x) \rangle_{\mathbb{R}}\, dx$. -/
theorem dirichletForm_eq_setIntegral (u v : TauCeti.W1p volume Ω 2) :
    dirichletForm Ω u v = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪TauCeti.W1p.gradientL u x, TauCeti.W1p.gradientL v x⟫_ℝ := by
  rw [dirichletForm_def, L2.inner_def]

/-- Coordinate-sum integral representation of the Dirichlet form on $\Omega \subseteq \mathbb{R}^d$:
$a_h(u, v) = \int_\Omega \sum_{m=0}^{d-1} (\partial_{x_m} u)(x) (\partial_{x_m} v)(x)\, dx$. -/
theorem dirichletForm_eq_setIntegral_sum_coord (u v : TauCeti.W1p volume Ω 2) :
    dirichletForm Ω u v = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∑ m : Fin d, (TauCeti.W1p.gradientL u x m) * (TauCeti.W1p.gradientL v x m) := by
  rw [dirichletForm_eq_setIntegral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ euclidean_inner_eq_sum_coord _ _)

/-- Four-dimensional coordinate integral expansion of the Dirichlet form on
$\Omega_4 \subseteq \mathbb{R}^4$ with coordinates $(x, y, z, w) = (0, 1, 2, 3)$:
$a_h(u, v) = \int_{\Omega_4} (\partial_x u \partial_x v + \partial_y u \partial_y v
  + \partial_z u \partial_z v + \partial_w u \partial_w v)\, dV$. -/
theorem dirichletForm_fin_four_eq_setIntegral
    (Ω₄ : Opens (EuclideanSpace ℝ (Fin 4))) (u v : TauCeti.W1p volume Ω₄ 2) :
    dirichletForm Ω₄ u v = ∫ x in (Ω₄ : Set (EuclideanSpace ℝ (Fin 4))),
      (TauCeti.W1p.gradientL u x 0 * TauCeti.W1p.gradientL v x 0 +
        TauCeti.W1p.gradientL u x 1 * TauCeti.W1p.gradientL v x 1 +
        TauCeti.W1p.gradientL u x 2 * TauCeti.W1p.gradientL v x 2 +
        TauCeti.W1p.gradientL u x 3 * TauCeti.W1p.gradientL v x 3) := by
  rw [dirichletForm_eq_setIntegral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ euclidean_inner_fin_four_eq _ _)

/-- The linear load functional $L_h(v) := \langle f, v \rangle_{L^2(\Omega)}$ associated with a
forcing function $f \in L^2(\Omega)$. -/
def loadFunctional
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) : ℝ :=
  ⟪f, TauCeti.W1p.valueL v⟫_ℝ

/-- Definitional formula for `loadFunctional`. -/
theorem loadFunctional_def
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    loadFunctional Ω f v = ⟪f, TauCeti.W1p.valueL v⟫_ℝ := rfl

@[simp, grind =]
theorem loadFunctional_zero_right
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    loadFunctional Ω f 0 = 0 := by
  rw [loadFunctional_def, map_zero, inner_zero_right]

@[simp, grind =]
theorem loadFunctional_zero_left (v : TauCeti.W1p volume Ω 2) :
    loadFunctional Ω 0 v = 0 := by
  rw [loadFunctional_def, inner_zero_left]

/-- Bundled continuous linear load functional $L_h : H^1(\Omega) \to_L \mathbb{R}$. -/
def loadFunctionalCLM
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
  (innerSL ℝ f).comp TauCeti.W1p.valueL

/-- Definitional formula for `loadFunctionalCLM`. -/
theorem loadFunctionalCLM_def
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    loadFunctionalCLM Ω f = (innerSL ℝ f).comp TauCeti.W1p.valueL := rfl

@[simp, grind =]
theorem loadFunctionalCLM_apply
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    loadFunctionalCLM Ω f v = loadFunctional Ω f v := rfl

/-- Integral representation of the load functional: $L_h(v) = \int_\Omega f(x) v(x)\, dx$. -/
theorem loadFunctional_eq_setIntegral
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    loadFunctional Ω f v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * TauCeti.W1p.valueL v x := by
  rw [loadFunctional_def, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])

/-- Continuity bound $|L_h(v)| \le \|f\|_{L^2(\Omega)} \|v\|_{H^1(\Omega)}$ for `loadFunctional`. -/
theorem abs_loadFunctional_le
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    |loadFunctional Ω f v| ≤ ‖f‖ * ‖v‖ := by
  rw [loadFunctional_def]
  refine (abs_real_inner_le_norm f (TauCeti.W1p.valueL v)).trans ?_
  rw [TauCeti.W1p.valueL_apply]
  exact mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le v) (norm_nonneg f)

/-- Continuity bound $|a_h(u, v)| \le 1 \cdot \|u\|_{H^1(\Omega)} \|v\|_{H^1(\Omega)}$ for the
Dirichlet bilinear form with explicit continuity constant $\sigma = 1 > 0$. -/
theorem abs_dirichletForm_le (u v : TauCeti.W1p volume Ω 2) :
    |dirichletForm Ω u v| ≤ 1 * ‖u‖ * ‖v‖ := by
  rw [dirichletForm_def, one_mul]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
  exact mul_le_mul (TauCeti.W1p.norm_gradient_le u) (TauCeti.W1p.norm_gradient_le v)
    (norm_nonneg _) (norm_nonneg _)

end VariationalFormulation

/-! ### Coercivity, Galerkin Unique Existence, Energy Norm, and Ritz Minimization -/

section GalerkinAndRitz

/-- Coercivity of the Dirichlet bilinear form on $H^1_0(\Omega)$ for a bounded open domain
$\Omega \subseteq \mathbb{R}^d$ in positive ambient dimension $d \ge 1$: there exists $\tau > 0$
such that $\tau \|v\|_{H^1(\Omega)}^2 \le a_h(v, v)$ for all $v \in H^1_0(\Omega)$. -/
theorem exists_coercive_dirichletForm_w1p0 {d : ℕ} [NeZero d]
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ τ > 0, ∀ v ∈ TauCeti.w1p0Submodule volume Ω 2,
      τ * ‖v‖ ^ 2 ≤ dirichletForm Ω v v := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  obtain ⟨R, hRpos, hball⟩ := hΩ.subset_ball_lt 0 (0 : EuclideanSpace ℝ (Fin (n + 1)))
  refine ⟨1 / (1 + (2 * R) ^ 2), by positivity, fun v hv ↦ ?_⟩
  have hpoinc : ‖TauCeti.W1p.value v‖ ≤ 2 * R * ‖TauCeti.W1p.gradient v‖ :=
    TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball hv
  have hval_sq : ‖TauCeti.W1p.value v‖ ^ 2 ≤ (2 * R) ^ 2 * ‖TauCeti.W1p.gradient v‖ ^ 2 := by
    have hrhs : 0 ≤ 2 * R * ‖TauCeti.W1p.gradient v‖ := by positivity
    exact (sq_le_sq₀ (norm_nonneg _) hrhs |>.mpr hpoinc).trans_eq (by ring)
  have hnorm_sq : ‖v‖ ^ 2 ≤ (1 + (2 * R) ^ 2) * dirichletForm Ω v v := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v,
      dirichletForm_self_eq_norm_gradientL_sq Ω v, TauCeti.W1p.gradientL_apply]
    linarith
  have hden : 0 < 1 + (2 * R) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hden, mul_comm]
  exact hnorm_sq

/-- Variational Galerkin solution predicate on a trial and test subspace
$V_h \subseteq H^1(\Omega)$: $u_h \in V_h$ and $a_h(u_h, v_h) = L_h(v_h)$ for every $v_h \in V_h$.
-/
def IsGalerkinSolution {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (V_h : Submodule ℝ (TauCeti.W1p volume Ω 2))
    (u_h : TauCeti.W1p volume Ω 2) : Prop :=
  u_h ∈ V_h ∧ ∀ v_h ∈ V_h, dirichletForm Ω u_h v_h = loadFunctional Ω f v_h

/-- Definitional unfolding of `IsGalerkinSolution`. -/
theorem isGalerkinSolution_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (V_h : Submodule ℝ (TauCeti.W1p volume Ω 2))
    (u_h : TauCeti.W1p volume Ω 2) :
    IsGalerkinSolution Ω f V_h u_h ↔
      u_h ∈ V_h ∧ ∀ v_h ∈ V_h, dirichletForm Ω u_h v_h = loadFunctional Ω f v_h :=
  Iff.rfl

/-- **Lax–Milgram existence and uniqueness for the discrete and continuous Galerkin problems**:
for any bounded open domain $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$), any forcing
$f \in L^2(\Omega)$, and any closed subspace $V_h \subseteq H^1_0(\Omega)$, there exists a unique
$u_h \in H^1(\Omega)$ solving `IsGalerkinSolution Ω f V_h u_h`. -/
theorem existsUnique_isGalerkinSolution {d : ℕ} [NeZero d]
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (V_h : Submodule ℝ (TauCeti.W1p volume Ω 2))
    (hV_closed : IsClosed (V_h : Set (TauCeti.W1p volume Ω 2)))
    (hV_sub : V_h ≤ (TauCeti.w1p0Submodule volume Ω 2).toSubmodule) :
    ∃! u_h : TauCeti.W1p volume Ω 2, IsGalerkinSolution Ω f V_h u_h := by
  let _ : NormedAddCommGroup V_h := Submodule.normedAddCommGroup V_h
  let _ : InnerProductSpace ℝ V_h := V_h.innerProductSpace
  let _ : CompleteSpace V_h := hV_closed.completeSpace_coe
  obtain ⟨τ, hτ, hcoer_w1p0⟩ := exists_coercive_dirichletForm_w1p0 Ω hΩ
  have hcoer : IsCoercive ((dirichletFormBilin Ω).bilinearComp V_h.subtypeL V_h.subtypeL) := by
    refine ⟨τ, hτ, fun w ↦ ?_⟩
    change τ * ‖(w : TauCeti.W1p volume Ω 2)‖ * ‖(w : TauCeti.W1p volume Ω 2)‖ ≤
      ((dirichletFormBilin Ω).bilinearComp V_h.subtypeL V_h.subtypeL) w w
    simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
      dirichletFormBilin_apply, mul_assoc, ← sq] using hcoer_w1p0 w.1 (hV_sub w.2)
  let ℓ_h : StrongDual ℝ V_h := (loadFunctionalCLM Ω f).comp V_h.subtypeL
  obtain ⟨w_h, hw_h, huniq⟩ := hcoer.existsUnique_forall_eq ℓ_h
  refine ⟨w_h.1, ⟨w_h.2, fun v_h hv_h ↦ ?_⟩, ?_⟩
  · simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
      dirichletFormBilin_apply, ℓ_h, ContinuousLinearMap.comp_apply,
      loadFunctionalCLM_apply] using hw_h ⟨v_h, hv_h⟩
  · rintro y ⟨hy_mem, hy_eq⟩
    have hy_sub : (⟨y, hy_mem⟩ : V_h) = w_h := huniq ⟨y, hy_mem⟩ fun z ↦ by
      simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
        dirichletFormBilin_apply, ℓ_h, ContinuousLinearMap.comp_apply,
        loadFunctionalCLM_apply] using hy_eq z.1 z.2
    exact congrArg Subtype.val hy_sub

/-- Unique existence of the continuous weak solution in $H^1_0(\Omega)$ on a bounded open domain
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$). -/
theorem existsUnique_isGalerkinSolution_w1p0 {d : ℕ} [NeZero d]
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u : TauCeti.W1p volume Ω 2,
      IsGalerkinSolution Ω f (TauCeti.w1p0Submodule volume Ω 2).toSubmodule u :=
  existsUnique_isGalerkinSolution Ω hΩ f (TauCeti.w1p0Submodule volume Ω 2).toSubmodule
    (TauCeti.w1p0Submodule volume Ω 2).isClosed le_rfl

/-- **Strong-to-weak Poisson integration by parts**: if $w \in C^2(\Omega)$ is continuous on
$\overline{\Omega}$, vanishes on $\partial \Omega$, and satisfies $-\Delta w = f$ a.e. on
$\Omega$ for $f \in L^2(\Omega)$ on a bounded open domain $\Omega \subseteq \mathbb{R}^d$, then
$w$ represents the continuous weak Galerkin solution $u \in H^1_0(\Omega)$ of
$a_h(u, v) = L_h(v)$ for all $v \in H^1_0(\Omega)$. -/
theorem exists_isGalerkinSolution_of_classical_poisson {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiffOn ℝ 2 w Ω)
    (hwc : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw0 : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : (f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin d)))] -Δ w) :
    ∃ u : TauCeti.W1p volume Ω 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] w ∧
      IsGalerkinSolution Ω f (TauCeti.w1p0Submodule volume Ω 2).toSubmodule u := by
  have hΔ : MemLp (Δ w) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    simpa using ((Lp.memLp f).ae_eq hf).neg
  obtain ⟨u₀, hu₀_val, hu₀_weak⟩ :=
    TauCeti.PDE.exists_isWeakSolutionDirichlet_laplacian_of_contDiffOn hΩ hw hwc hw0 hΔ
  refine ⟨u₀.1, hu₀_val, u₀.2, fun v hv ↦ ?_⟩
  have hweak := (TauCeti.PDE.isWeakSolutionDirichlet_iff _ u₀).mp hu₀_weak ⟨v, hv⟩
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner] at hweak
  rw [dirichletForm_def, TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply, hweak,
    loadFunctional_eq_setIntegral, TauCeti.W1p.valueL_apply]
  refine integral_congr_ae ?_
  filter_upwards [hΔ.neg.coeFn_toLp, hf] with x hx1 hx2
  rw [hx1, hx2]

/-- **Discrete Galerkin testing of a classical Poisson solution**: on any subspace
$V_h \subseteq H^1_0(\Omega)$, the Sobolev representative $u$ of a classical Dirichlet Poisson
solution $-\Delta w = f$ satisfies $a_h(u, v_h) = L_h(v_h)$ for every $v_h \in V_h$. -/
theorem forall_dirichletForm_eq_loadFunctional_of_classical_poisson {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiffOn ℝ 2 w Ω)
    (hwc : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw0 : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : (f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin d)))] -Δ w)
    (V_h : Submodule ℝ (TauCeti.W1p volume Ω 2))
    (hV_sub : V_h ≤ (TauCeti.w1p0Submodule volume Ω 2).toSubmodule) :
    ∃ u : TauCeti.W1p volume Ω 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] w ∧
      u ∈ TauCeti.w1p0Submodule volume Ω 2 ∧
      ∀ v_h ∈ V_h, dirichletForm Ω u v_h = loadFunctional Ω f v_h := by
  obtain ⟨u, hu_val, hu_mem, hu_eq⟩ :=
    exists_isGalerkinSolution_of_classical_poisson Ω hΩ hw hwc hw0 hf
  exact ⟨u, hu_val, hu_mem, fun v_h hv_h ↦ hu_eq v_h (hV_sub hv_h)⟩

/-- **Galerkin orthogonality**: for $V_h \subseteq H^1_0(\Omega)$, the difference $u - u_h$
between the continuous weak solution $u \in H^1_0(\Omega)$ and the discrete Galerkin solution
$u_h \in V_h$ is $a_h$-orthogonal to $V_h$: $a_h(u - u_h, v_h) = 0$ for all $v_h \in V_h$. -/
theorem galerkin_orthogonality {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {V_h : Submodule ℝ (TauCeti.W1p volume Ω 2)}
    (hV_sub : V_h ≤ (TauCeti.w1p0Submodule volume Ω 2).toSubmodule)
    {u u_h : TauCeti.W1p volume Ω 2}
    (hu : IsGalerkinSolution Ω f (TauCeti.w1p0Submodule volume Ω 2).toSubmodule u)
    (hu_h : IsGalerkinSolution Ω f V_h u_h)
    {v_h : TauCeti.W1p volume Ω 2} (hv_h : v_h ∈ V_h) :
    dirichletForm Ω (u - u_h) v_h = 0 := by
  rw [← dirichletFormBilin_apply, map_sub, sub_apply,
    dirichletFormBilin_apply, dirichletFormBilin_apply, hu.2 v_h (hV_sub hv_h),
    hu_h.2 v_h hv_h, sub_self]

end GalerkinAndRitz

section EnergyAndRitz

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))

/-- The energy seminorm $\|v\|_a := \sqrt{a_h(v, v)}$ induced by the Dirichlet bilinear form on
$H^1(\Omega)$. -/
def energyNorm (v : TauCeti.W1p volume Ω 2) : ℝ :=
  Real.sqrt (dirichletForm Ω v v)

/-- Definitional formula for `energyNorm`. -/
theorem energyNorm_def (v : TauCeti.W1p volume Ω 2) :
    energyNorm Ω v = Real.sqrt (dirichletForm Ω v v) := rfl

/-- Identification of the energy seminorm with the $L^2(\Omega)$ norm of the weak gradient:
$\|v\|_a = \|\nabla v\|_{L^2(\Omega)}$. -/
theorem energyNorm_eq_norm_gradientL (v : TauCeti.W1p volume Ω 2) :
    energyNorm Ω v = ‖TauCeti.W1p.gradientL v‖ := by
  rw [energyNorm_def, dirichletForm_self_eq_norm_gradientL_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Identification of `energyNorm` with `h10GradNorm`. -/
theorem energyNorm_eq_h10GradNorm (v : TauCeti.W1p volume Ω 2) :
    energyNorm Ω v = h10GradNorm Ω v :=
  energyNorm_eq_norm_gradientL Ω v

/-- Nonnegativity $0 \le \|v\|_a$ of the energy seminorm. -/
theorem energyNorm_nonneg (v : TauCeti.W1p volume Ω 2) :
    0 ≤ energyNorm Ω v :=
  Real.sqrt_nonneg _

/-- Squared energy norm identity $\|v\|_a^2 = a_h(v, v)$. -/
@[simp, grind =]
theorem energyNorm_sq (v : TauCeti.W1p volume Ω 2) :
    (energyNorm Ω v) ^ 2 = dirichletForm Ω v v :=
  Real.sq_sqrt (dirichletForm_self_nonneg Ω v)

@[simp, grind =]
theorem energyNorm_zero : energyNorm Ω 0 = 0 := by
  rw [energyNorm_def, dirichletForm_zero_left, Real.sqrt_zero]

@[simp, grind =]
theorem energyNorm_neg (v : TauCeti.W1p volume Ω 2) :
    energyNorm Ω (-v) = energyNorm Ω v := by
  rw [energyNorm_eq_norm_gradientL, energyNorm_eq_norm_gradientL, map_neg, norm_neg]

/-- Symmetry $\|u - v\|_a = \|v - u\|_a$ of the energy-norm distance. -/
theorem energyNorm_sub_comm (u v : TauCeti.W1p volume Ω 2) :
    energyNorm Ω (u - v) = energyNorm Ω (v - u) := by
  rw [← neg_sub v u, energyNorm_neg]

/-- Definite vanishing of the energy norm on $H^1_0(\Omega)$ for a bounded open domain
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$): for $v \in H^1_0(\Omega)$, $\|v\|_a = 0$ if and only
if $v = 0$. -/
theorem energyNorm_eq_zero_iff_mem_w1p0 [NeZero d]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {v : TauCeti.W1p volume Ω 2} (hv : v ∈ TauCeti.w1p0Submodule volume Ω 2) :
    energyNorm Ω v = 0 ↔ v = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hv0 ↦ hv0 ▸ energyNorm_zero Ω⟩
  obtain ⟨τ, hτ, hcoer⟩ := exists_coercive_dirichletForm_w1p0 Ω hΩ
  have hdir : dirichletForm Ω v v = 0 := by rw [← energyNorm_sq Ω v, hzero, zero_pow two_ne_zero]
  have hv_sq : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by simpa [hdir] using hcoer v hv) hτ
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv_sq (sq_nonneg ‖v‖)))

/-- The Lagrangian energy functional $J(v) := a_h(v, v) - 2 L_h(v)$ on $H^1(\Omega)$. -/
def lagrangianFunctional
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) : ℝ :=
  dirichletForm Ω v v - 2 * loadFunctional Ω f v

/-- Definitional formula for `lagrangianFunctional`. -/
theorem lagrangianFunctional_def
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    lagrangianFunctional Ω f v = dirichletForm Ω v v - 2 * loadFunctional Ω f v := rfl

@[simp, grind =]
theorem lagrangianFunctional_zero_right
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    lagrangianFunctional Ω f 0 = 0 := by
  simp [lagrangianFunctional_def]

/-- Value of the Lagrangian functional at any Galerkin solution $u_h$:
$J(u_h) = -a_h(u_h, u_h) = -\|u_h\|_a^2$. -/
theorem lagrangianFunctional_of_isGalerkinSolution
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {V_h : Submodule ℝ (TauCeti.W1p volume Ω 2)} {u_h : TauCeti.W1p volume Ω 2}
    (hu_h : IsGalerkinSolution Ω f V_h u_h) :
    lagrangianFunctional Ω f u_h = -dirichletForm Ω u_h u_h := by
  rw [lagrangianFunctional_def, ← hu_h.2 u_h hu_h.1]; ring

/-- **Ritz quadratic increment identity**: if $u_h$ solves the Galerkin problem on $V_h$, then for
every $v_h \in V_h$, $J(v_h) - J(u_h) = \|v_h - u_h\|_a^2$. -/
theorem lagrangianFunctional_sub_eq_energyNorm_sq
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {V_h : Submodule ℝ (TauCeti.W1p volume Ω 2)} {u_h : TauCeti.W1p volume Ω 2}
    (hu_h : IsGalerkinSolution Ω f V_h u_h)
    {v_h : TauCeti.W1p volume Ω 2} (hv_h : v_h ∈ V_h) :
    lagrangianFunctional Ω f v_h - lagrangianFunctional Ω f u_h =
      (energyNorm Ω (v_h - u_h)) ^ 2 := by
  let z := v_h - u_h
  have hv_decomp : v_h = u_h + z := (add_sub_cancel u_h v_h).symm
  have hgal : (dirichletFormBilin Ω) u_h z = (loadFunctionalCLM Ω f) z := by
    simpa only [dirichletFormBilin_apply, loadFunctionalCLM_apply] using
      hu_h.2 z (V_h.sub_mem hv_h hu_h.1)
  have hsymm := dirichletFormBilin_symm Ω z u_h
  rw [energyNorm_sq Ω (v_h - u_h), ← dirichletFormBilin_apply Ω (v_h - u_h) (v_h - u_h)]
  change lagrangianFunctional Ω f v_h - lagrangianFunctional Ω f u_h = (dirichletFormBilin Ω) z z
  have hJ : ∀ w, lagrangianFunctional Ω f w =
      2 * (dirichletFormBilin Ω).dirichletEnergy (loadFunctionalCLM Ω f) w := fun w ↦ by
    rw [lagrangianFunctional_def, ContinuousLinearMap.dirichletEnergy_def,
      dirichletFormBilin_apply, loadFunctionalCLM_apply]; ring
  rw [hJ v_h, hJ u_h, ContinuousLinearMap.dirichletEnergy_def,
    ContinuousLinearMap.dirichletEnergy_def, hv_decomp]
  simp only [map_add, add_apply]; linarith

/-- **Ritz variational minimization inequality**: if $u_h$ solves the Galerkin problem on $V_h$,
then $J(u_h) \le J(v_h)$ for every $v_h \in V_h$. -/
theorem lagrangianFunctional_le_of_isGalerkinSolution
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {V_h : Submodule ℝ (TauCeti.W1p volume Ω 2)} {u_h : TauCeti.W1p volume Ω 2}
    (hu_h : IsGalerkinSolution Ω f V_h u_h)
    {v_h : TauCeti.W1p volume Ω 2} (hv_h : v_h ∈ V_h) :
    lagrangianFunctional Ω f u_h ≤ lagrangianFunctional Ω f v_h := by
  linarith [lagrangianFunctional_sub_eq_energyNorm_sq Ω f hu_h hv_h,
    sq_nonneg (energyNorm Ω (v_h - u_h))]

/-- Bundled `IsMinOn` formulation of Ritz variational minimization: any Galerkin solution $u_h$ on
$V_h$ minimizes `lagrangianFunctional Ω f` over $(V_h : \mathrm{Set}\; H^1(\Omega))$. -/
theorem isMinOn_lagrangianFunctional
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {V_h : Submodule ℝ (TauCeti.W1p volume Ω 2)} {u_h : TauCeti.W1p volume Ω 2}
    (hu_h : IsGalerkinSolution Ω f V_h u_h) :
    IsMinOn (lagrangianFunctional Ω f) (V_h : Set (TauCeti.W1p volume Ω 2)) u_h :=
  fun _ hv_h ↦ lagrangianFunctional_le_of_isGalerkinSolution Ω f hu_h hv_h

/-! ### Two-Mesh Galerkin Error Identity and Monotonicity -/

/-- Exact relation between the squared energy error $\|u - v_h\|_a^2$ against the continuous weak
solution $u \in H^1_0(\Omega)$ and the Lagrangian energy $J(v_h)$ for any $v_h \in H^1_0(\Omega)$:
$\|u - v_h\|_a^2 = J(v_h) - J(u)$. -/
theorem energyNorm_sub_sq_eq_lagrangianFunctional_sub
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {u : TauCeti.W1p volume Ω 2}
    (hu : IsGalerkinSolution Ω f (TauCeti.w1p0Submodule volume Ω 2).toSubmodule u)
    {v_h : TauCeti.W1p volume Ω 2}
    (hv_h : v_h ∈ TauCeti.w1p0Submodule volume Ω 2) :
    (energyNorm Ω (u - v_h)) ^ 2 =
      lagrangianFunctional Ω f v_h - lagrangianFunctional Ω f u := by
  rw [energyNorm_sub_comm Ω u v_h, lagrangianFunctional_sub_eq_energyNorm_sq Ω f hu hv_h]

/-- **Two-mesh Galerkin error identity**: if $u \in H^1_0(\Omega)$ solves the continuous weak
problem and $u_{h,1} \in V_1$, $u_{h,2} \in V_2$ solve the discrete Galerkin problems on two
subspaces $V_1, V_2 \subseteq H^1_0(\Omega)$, then
$\|u - u_{h,1}\|_a^2 = J(u_{h,1}) - J(u_{h,2}) + \|u - u_{h,2}\|_a^2$. -/
theorem energyNorm_sub_sq_eq_lagrangianFunctional_sub_add
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {u u_h1 u_h2 : TauCeti.W1p volume Ω 2}
    {V_1 V_2 : Submodule ℝ (TauCeti.W1p volume Ω 2)}
    (hV_1 : V_1 ≤ (TauCeti.w1p0Submodule volume Ω 2).toSubmodule)
    (hV_2 : V_2 ≤ (TauCeti.w1p0Submodule volume Ω 2).toSubmodule)
    (hu : IsGalerkinSolution Ω f (TauCeti.w1p0Submodule volume Ω 2).toSubmodule u)
    (hu_1 : IsGalerkinSolution Ω f V_1 u_h1)
    (hu_2 : IsGalerkinSolution Ω f V_2 u_h2) :
    (energyNorm Ω (u - u_h1)) ^ 2 =
      lagrangianFunctional Ω f u_h1 - lagrangianFunctional Ω f u_h2 +
        (energyNorm Ω (u - u_h2)) ^ 2 := by
  linarith [energyNorm_sub_sq_eq_lagrangianFunctional_sub Ω f hu (hV_1 hu_1.1),
    energyNorm_sub_sq_eq_lagrangianFunctional_sub Ω f hu (hV_2 hu_2.1)]

/-- **Two-mesh Galerkin energy-error monotonicity**: for Galerkin solutions $u_{h,1} \in V_1$ and
$u_{h,2} \in V_2$ on subspaces $V_1, V_2 \subseteq H^1_0(\Omega)$, if $J(u_{h,1}) \le J(u_{h,2})$,
then $\|u - u_{h,1}\|_a \le \|u - u_{h,2}\|_a$. -/
theorem energyNorm_sub_le_of_lagrangianFunctional_le
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {u u_h1 u_h2 : TauCeti.W1p volume Ω 2}
    {V_1 V_2 : Submodule ℝ (TauCeti.W1p volume Ω 2)}
    (hV_1 : V_1 ≤ (TauCeti.w1p0Submodule volume Ω 2).toSubmodule)
    (hV_2 : V_2 ≤ (TauCeti.w1p0Submodule volume Ω 2).toSubmodule)
    (hu : IsGalerkinSolution Ω f (TauCeti.w1p0Submodule volume Ω 2).toSubmodule u)
    (hu_1 : IsGalerkinSolution Ω f V_1 u_h1)
    (hu_2 : IsGalerkinSolution Ω f V_2 u_h2)
    (hJ : lagrangianFunctional Ω f u_h1 ≤ lagrangianFunctional Ω f u_h2) :
    energyNorm Ω (u - u_h1) ≤ energyNorm Ω (u - u_h2) := by
  have hid := energyNorm_sub_sq_eq_lagrangianFunctional_sub_add Ω f hV_1 hV_2 hu hu_1 hu_2
  exact (sq_le_sq₀ (energyNorm_nonneg Ω _) (energyNorm_nonneg Ω _)).mp (by linarith)

/-- Comparing the Lagrangian energies of two discrete Galerkin solutions reduces to comparing their
diagonal Dirichlet energies:
$J(u_{h,1}) - J(u_{h,2}) = a_h(u_{h,2}, u_{h,2}) - a_h(u_{h,1}, u_{h,1})$. -/
theorem lagrangianFunctional_sub_of_isGalerkinSolutions
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {u_h1 u_h2 : TauCeti.W1p volume Ω 2}
    {V_1 V_2 : Submodule ℝ (TauCeti.W1p volume Ω 2)}
    (hu_1 : IsGalerkinSolution Ω f V_1 u_h1)
    (hu_2 : IsGalerkinSolution Ω f V_2 u_h2) :
    lagrangianFunctional Ω f u_h1 - lagrangianFunctional Ω f u_h2 =
      dirichletForm Ω u_h2 u_h2 - dirichletForm Ω u_h1 u_h1 := by
  rw [lagrangianFunctional_of_isGalerkinSolution Ω f hu_1,
    lagrangianFunctional_of_isGalerkinSolution Ω f hu_2]; ring

end EnergyAndRitz

/-! ### Gradient Roughness in $\mathbb{R}^d$ and Four-Dimensional Non-Vacuity Witness -/

section RoughnessRd

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))

/-- The $d$-dimensional gradient roughness functional $a(v, v) := a_h(v, v)$ of a Sobolev function
$v \in H^1(\Omega)$ on $\Omega \subseteq \mathbb{R}^d$. -/
def roughnessRd (v : TauCeti.W1p volume Ω 2) : ℝ :=
  dirichletForm Ω v v

/-- Definitional formula for `roughnessRd`. -/
theorem roughnessRd_def (v : TauCeti.W1p volume Ω 2) :
    roughnessRd Ω v = dirichletForm Ω v v := rfl

/-- Nonnegativity $0 \le a(v, v)$ of the $d$-dimensional roughness functional. -/
theorem roughnessRd_nonneg (v : TauCeti.W1p volume Ω 2) :
    0 ≤ roughnessRd Ω v :=
  dirichletForm_self_nonneg Ω v

@[simp, grind =]
theorem roughnessRd_zero : roughnessRd Ω 0 = 0 := by
  simp [roughnessRd_def]

@[simp, grind =]
theorem roughnessRd_neg (v : TauCeti.W1p volume Ω 2) :
    roughnessRd Ω (-v) = roughnessRd Ω v := by
  rw [roughnessRd_def, roughnessRd_def, dirichletForm_self_eq_norm_gradientL_sq,
    dirichletForm_self_eq_norm_gradientL_sq, map_neg, norm_neg]

/-- Coordinate-sum integral representation of the $d$-dimensional roughness functional:
$a(v, v) = \int_\Omega \sum_{m=0}^{d-1} ((\partial_{x_m} v)(x))^2\, dx$. -/
theorem roughnessRd_eq_setIntegral_sum_sq (v : TauCeti.W1p volume Ω 2) :
    roughnessRd Ω v = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∑ m : Fin d, (TauCeti.W1p.gradientL v x m) ^ 2 := by
  rw [roughnessRd_def, dirichletForm_eq_setIntegral_sum_coord Ω v v]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- The roughness functional equals the square of the $H^1_0(\Omega)$ gradient seminorm:
$a(v, v) = \|v\|_{H^1_0(\Omega)}^2$. -/
theorem roughnessRd_eq_h10GradNorm_sq (v : TauCeti.W1p volume Ω 2) :
    roughnessRd Ω v = (h10GradNorm Ω v) ^ 2 := by
  rw [roughnessRd_def, h10GradNorm_def, dirichletForm_self_eq_norm_gradientL_sq]

/-- The roughness functional equals the square of the energy seminorm:
$a(v, v) = \|v\|_a^2$. -/
theorem roughnessRd_eq_energyNorm_sq (v : TauCeti.W1p volume Ω 2) :
    roughnessRd Ω v = (energyNorm Ω v) ^ 2 :=
  (energyNorm_sq Ω v).symm

end RoughnessRd

section Witness4D

/-- The open unit ball $B(0, 1) \subset \mathbb{R}^4$ as a bounded four-dimensional open domain. -/
def unitBall4D : Opens (EuclideanSpace ℝ (Fin 4)) :=
  ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1, Metric.isOpen_ball⟩

/-- Definitional carrier identity for `unitBall4D`. -/
@[simp, grind =]
theorem coe_unitBall4D :
    (unitBall4D : Set (EuclideanSpace ℝ (Fin 4))) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := rfl

/-- Boundedness of the four-dimensional open unit ball `unitBall4D`. -/
theorem isBounded_unitBall4D :
    Bornology.IsBounded (unitBall4D : Set (EuclideanSpace ℝ (Fin 4))) :=
  Metric.isBounded_ball

/-- Constant unit forcing function $f \equiv 1$ in $L^2(B(0, 1))$ on the four-dimensional open unit
ball. -/
def unitForcing4D :
    Lp ℝ 2 (volume.restrict (unitBall4D : Set (EuclideanSpace ℝ (Fin 4)))) :=
  have _ : IsFiniteMeasure (volume.restrict (unitBall4D : Set (EuclideanSpace ℝ (Fin 4)))) :=
    ⟨by rw [Measure.restrict_apply_univ, coe_unitBall4D]; exact measure_ball_lt_top⟩
  Lp.const 2 (volume.restrict (unitBall4D : Set (EuclideanSpace ℝ (Fin 4)))) 1

/-- Existence of a smooth compactly supported test function in $H^1_0(B(0, 1))$ on $\mathbb{R}^4$
with strictly positive unit-forcing load integral. -/
private lemma exists_testFunction_pos_loadFunctional_unitBall4D :
    ∃ w ∈ TauCeti.w1p0Submodule volume unitBall4D 2,
      0 < loadFunctional unitBall4D unitForcing4D w := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have htsupp : tsupport (χ : EuclideanSpace ℝ (Fin 4) → ℝ) ⊆
      (unitBall4D : Set (EuclideanSpace ℝ (Fin 4))) := by
    rw [χ.tsupport_eq, coe_unitBall4D]
    exact Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)
  let φ : 𝓓(unitBall4D, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, htsupp⟩
  let w : TauCeti.W1p volume unitBall4D 2 := TauCeti.W1p.ofTestFunctionₗ volume unitBall4D 2 φ
  refine ⟨w, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ, ?_⟩
  have _ : IsFiniteMeasure (volume.restrict (unitBall4D : Set (EuclideanSpace ℝ (Fin 4)))) :=
    ⟨by rw [Measure.restrict_apply_univ, coe_unitBall4D]; exact measure_ball_lt_top⟩
  have hload : loadFunctional unitBall4D unitForcing4D w =
      ∫ x in (unitBall4D : Set (EuclideanSpace ℝ (Fin 4))), χ x := by
    rw [loadFunctional_eq_setIntegral, unitForcing4D]
    have hf_ae := Lp.coeFn_const 2 (volume.restrict (unitBall4D : Set (EuclideanSpace ℝ (Fin 4))))
      (1 : ℝ)
    have hw_ae : TauCeti.W1p.valueL w =ᵐ[volume.restrict
        (unitBall4D : Set (EuclideanSpace ℝ (Fin 4)))] (χ : EuclideanSpace ℝ (Fin 4) → ℝ) := by
      rw [TauCeti.W1p.valueL_apply]
      exact TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := unitBall4D) (p := 2) φ
    refine integral_congr_ae ?_
    filter_upwards [hf_ae, hw_ae] with x hfx hwx
    rw [hfx, hwx, Function.const_apply, one_mul]
  rw [hload]
  have hint_ball : IntegrableOn (χ : EuclideanSpace ℝ (Fin 4) → ℝ)
      (unitBall4D : Set (EuclideanSpace ℝ (Fin 4))) volume :=
    (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport).integrableOn
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 4) ⊆
      (unitBall4D : Set (EuclideanSpace ℝ (Fin 4))) := by
    rw [coe_unitBall4D]; exact Metric.ball_subset_ball (by norm_num)
  have hmono := setIntegral_mono_set hint_ball
    (Filter.Eventually.of_forall fun x ↦ χ.nonneg' x) (Filter.Eventually.of_forall hsub)
  have heq_one : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 4), χ x =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 4)) := by
    have hcongr := setIntegral_congr_fun (μ := volume) Metric.isOpen_ball.measurableSet fun _ hx ↦
      χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 4)) :=
    ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 4)) (by norm_num)).ne'
      measure_ball_lt_top.ne
  linarith

/-- **Four-dimensional joint non-vacuity witness** on the open unit ball
$\Omega_4 = B(0, 1) \subset \mathbb{R}^4$ with constant unit forcing $f \equiv 1$: there exist a
nonzero closed finite-dimensional subspace $V_h \subseteq H^1_0(\Omega_4)$, its unique discrete
Galerkin solution $u_h \in V_h$, and the unique continuous weak solution $u \in H^1_0(\Omega_4)$
such that both $u_h$ and $u$ have strictly negative minimum Lagrangian energy and strictly positive
energy norm and gradient roughness. -/
theorem exists_galerkin_witness_unitBall4D :
    ∃ (V_h : Submodule ℝ (TauCeti.W1p volume unitBall4D 2))
      (u_h u : TauCeti.W1p volume unitBall4D 2),
      IsClosed (V_h : Set (TauCeti.W1p volume unitBall4D 2)) ∧
      V_h ≤ (TauCeti.w1p0Submodule volume unitBall4D 2).toSubmodule ∧
      IsGalerkinSolution unitBall4D unitForcing4D V_h u_h ∧
      IsGalerkinSolution unitBall4D unitForcing4D
        (TauCeti.w1p0Submodule volume unitBall4D 2).toSubmodule u ∧
      lagrangianFunctional unitBall4D unitForcing4D u_h < 0 ∧
      lagrangianFunctional unitBall4D unitForcing4D u ≤
        lagrangianFunctional unitBall4D unitForcing4D u_h ∧
      0 < energyNorm unitBall4D u_h ∧
      0 < energyNorm unitBall4D u ∧
      0 < roughnessRd unitBall4D u := by
  obtain ⟨w, hw_mem, hw_load_pos⟩ := exists_testFunction_pos_loadFunctional_unitBall4D
  let V_h : Submodule ℝ (TauCeti.W1p volume unitBall4D 2) := Submodule.span ℝ {w}
  have _ : FiniteDimensional ℝ V_h := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton w)
  have hV_closed : IsClosed (V_h : Set (TauCeti.W1p volume unitBall4D 2)) :=
    V_h.isClosed_of_finiteDimensional
  have hV_sub : V_h ≤ (TauCeti.w1p0Submodule volume unitBall4D 2).toSubmodule :=
    Submodule.span_singleton_le_iff_mem w _ |>.mpr hw_mem
  obtain ⟨u_h, hu_h, -⟩ := existsUnique_isGalerkinSolution unitBall4D isBounded_unitBall4D
    unitForcing4D V_h hV_closed hV_sub
  obtain ⟨u, hu, -⟩ := existsUnique_isGalerkinSolution_w1p0 unitBall4D isBounded_unitBall4D
    unitForcing4D
  have hw_rough_nonneg : 0 ≤ dirichletForm unitBall4D w w := dirichletForm_self_nonneg _ w
  let t : ℝ := loadFunctional unitBall4D unitForcing4D w / (dirichletForm unitBall4D w w + 1)
  have ht_pos : 0 < t := div_pos hw_load_pos (by linarith)
  have htw_Vh : t • w ∈ V_h := V_h.smul_mem t (Submodule.mem_span_singleton_self w)
  have hJ_tw_neg : lagrangianFunctional unitBall4D unitForcing4D (t • w) < 0 := by
    rw [lagrangianFunctional_def, ← dirichletFormBilin_apply, ← loadFunctionalCLM_apply]
    simp only [map_smul, smul_apply, smul_eq_mul, dirichletFormBilin_apply, loadFunctionalCLM_apply]
    have hprod : t * (dirichletForm unitBall4D w w + 1) =
        loadFunctional unitBall4D unitForcing4D w := div_mul_cancel₀ _ (by linarith)
    nlinarith [mul_self_nonneg t, mul_pos ht_pos hw_load_pos]
  have hJ_uh_neg : lagrangianFunctional unitBall4D unitForcing4D u_h < 0 :=
    (lagrangianFunctional_le_of_isGalerkinSolution unitBall4D unitForcing4D hu_h htw_Vh).trans_lt
      hJ_tw_neg
  have hJ_u_le_uh : lagrangianFunctional unitBall4D unitForcing4D u ≤
      lagrangianFunctional unitBall4D unitForcing4D u_h :=
    lagrangianFunctional_le_of_isGalerkinSolution unitBall4D unitForcing4D hu (hV_sub hu_h.1)
  have henergy_uh_pos : 0 < energyNorm unitBall4D u_h := by
    have hsq_pos : 0 < (energyNorm unitBall4D u_h) ^ 2 := by
      rw [energyNorm_sq]
      linarith [lagrangianFunctional_of_isGalerkinSolution unitBall4D unitForcing4D hu_h]
    exact lt_of_le_of_ne (energyNorm_nonneg unitBall4D u_h) fun hzero ↦ by
      rw [← hzero] at hsq_pos; norm_num at hsq_pos
  have hrough_u_pos : 0 < roughnessRd unitBall4D u := by
    rw [roughnessRd_def]
    linarith [lagrangianFunctional_of_isGalerkinSolution unitBall4D unitForcing4D hu,
      hJ_u_le_uh.trans_lt hJ_uh_neg]
  exact ⟨V_h, u_h, u, hV_closed, hV_sub, hu_h, hu, hJ_uh_neg, hJ_u_le_uh,
    henergy_uh_pos, Real.sqrt_pos.mpr hrough_u_pos, hrough_u_pos⟩

end Witness4D

end Papers.arxiv_2412_02551
