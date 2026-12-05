module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Kucherova, Gbocho M. Terasaki, Selma
   Strango, Maxime Theillard, "Least SQuares Discretizations (LSQD): a robust and versatile
   meshless paradigm for solving elliptic PDEs", arXiv:2406.13872,
   https://arxiv.org/abs/2406.13872. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BhatiaDavis
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2406_13872.EllipticProblem
public import Papers.arxiv_2406_13872.LocalBasis
public import Papers.arxiv_2406_13872.Neighborhoods
public import Papers.arxiv_2406_13872.Stabilization
public import Papers.arxiv_2406_13872.SystemAssembly

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.MetricSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate 1D and 2D Octofoil LSQD Discretization Witnesses

Constructs concrete, full-column-rank Least Squares Discretization (`LsqdDiscretization`)
instances in 1D and on the 2D octofoil domain (`octofoilDomain`) from Sections 2.3, 3.1, 4.1, and
4.2 of Kucherova, Terasaki, Strango, and Theillard (*Least SQuares Discretizations (LSQD): a
robust and versatile meshless paradigm for solving elliptic PDEs*, `arXiv:2406.13872`), and verifies
all geometric, algebraic, spectral, and exact polynomial recovery properties.

## Main declarations

* `lsqd1DStencil`, `hasVicinityCollocation_lsqd1DStencil`, `card_lsqdRow_lsqd1DStencil`,
  `card_cols_le_card_lsqdRow_lsqd1DStencil`, `mulVec_injective_lsqd1DStencil`,
  `posDef_normalMatrix_lsqd1DStencil`, `existsUnique_lsqdSolution_lsqd1DStencil`,
  `exact_quadratic_recovery_lsqd1DStencil`: concrete 3-node degree-2 1D Dirichlet Poisson stencil
  with centered rescaled monomial basis, `9 ≤ 23` overdetermined row count, full column rank,
  symmetric positive definite normal equations, unique least-squares solvability, and exact
  recovery of arbitrary quadratic polynomials (`globalErrorLInf = 0`).
* `octofoilBoundary`, `lsqd2DOctofoilStencil`,
  `vicinity_subset_octofoilDomain_lsqd2DOctofoilStencil`,
  `nodes_mem_octofoilDomain_lsqd2DOctofoilStencil`,
  `xBC_mem_octofoilBoundary_lsqd2DOctofoilStencil`, `hasVicinityCollocation_lsqd2DOctofoilStencil`,
  `card_lsqdRow_lsqd2DOctofoilStencil`, `card_cols_le_card_lsqdRow_lsqd2DOctofoilStencil`,
  `mulVec_injective_lsqd2DOctofoilStencil`, `posDef_normalMatrix_lsqd2DOctofoilStencil`,
  `minEigenvalue_pos_normalMatrix_lsqd2DOctofoilStencil`,
  `isSymm_minEigenvalue_pos_normalMatrix_lsqd2DOctofoilStencil`,
  `one_le_spectralCond_normalMatrix_lsqd2DOctofoilStencil`,
  `existsUnique_lsqdSolution_lsqd2DOctofoilStencil`,
  `gershgorinLower_normalMatrix_lsqd2DOctofoilStencil`,
  `gershgorinUpper_normalMatrix_lsqd2DOctofoilStencil_pos`,
  `tikhonov_conditioning_lsqd2DOctofoilStencil`,
  `isClassicalEllipticSolution_lsqd2DOctofoilStencil`:
  concrete 3-node degree-1 2D elliptic stencil on `octofoilDomain`, convex-hull vicinity containment
  in `octofoilDomain`, polar boundary verification on `octofoilBoundary`, `9 ≤ 30` overdetermined
  row count, full column rank, positive definite normal matrix with `0 < λ_min` and `1 ≤ κ₂`,
  unique least-squares solvability, and Gershgorin-based Tikhonov conditioning bound.

## Source correspondence

* Section 2.3, eqs. (11)--(12): `lsqd1DStencil`, `hasVicinityCollocation_lsqd1DStencil`,
  `mulVec_injective_lsqd1DStencil`, `posDef_normalMatrix_lsqd1DStencil`,
  `existsUnique_lsqdSolution_lsqd1DStencil`, `exact_quadratic_recovery_lsqd1DStencil`.
* Sections 3.1, 4.1, 4.2, eqs. (13)--(17), (21): `octofoilBoundary`, `lsqd2DOctofoilStencil`,
  `vicinity_subset_octofoilDomain_lsqd2DOctofoilStencil`,
  `xBC_mem_octofoilBoundary_lsqd2DOctofoilStencil`, `hasVicinityCollocation_lsqd2DOctofoilStencil`,
  `card_cols_le_card_lsqdRow_lsqd2DOctofoilStencil`, `mulVec_injective_lsqd2DOctofoilStencil`,
  `posDef_normalMatrix_lsqd2DOctofoilStencil`,
  `minEigenvalue_pos_normalMatrix_lsqd2DOctofoilStencil`,
  `one_le_spectralCond_normalMatrix_lsqd2DOctofoilStencil`,
  `existsUnique_lsqdSolution_lsqd2DOctofoilStencil`, `tikhonov_conditioning_lsqd2DOctofoilStencil`.
-/

@[expose] public section

namespace Papers.arxiv_2406_13872

open InnerProductSpace Laplacian
open scoped Matrix RealInnerProductSpace

/-! ### 1. Non-Degenerate 1D LSQD Stencil (Section 2.3) -/

section Stencil1D

private noncomputable def coordProj1D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0)

private lemma coordProj1D_apply (x : EuclideanSpace ℝ (Fin 1)) :
    coordProj1D x = x 0 :=
  EuclideanSpace.basisFun_inner (Fin 1) ℝ x 0

private lemma contDiff_comp_coord0 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) := by
  have hfn : (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) = φ ∘ coordProj1D := by
    ext y
    rw [Function.comp_apply, coordProj1D_apply]
  rw [hfn]
  exact hφ.comp coordProj1D.contDiff

private lemma fderiv_comp_coord0_single {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x
      (EuclideanSpace.single 0 (1 : ℝ)) = deriv φ (x 0) := by
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by decide
  have hfn : (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) = φ ∘ coordProj1D := by
    ext y
    rw [Function.comp_apply, coordProj1D_apply]
  have hd : HasDerivAt φ (deriv φ (coordProj1D x)) (coordProj1D x) :=
    (hφ.differentiable htop (coordProj1D x)).hasDerivAt
  have hf : HasFDerivAt (φ ∘ coordProj1D)
      ((deriv φ (coordProj1D x)) • coordProj1D) x :=
    hd.comp_hasFDerivAt x coordProj1D.hasFDerivAt
  rw [hfn, hf.fderiv]
  simp [coordProj1D_apply]

private lemma laplacian_comp_coord0 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x = deriv (deriv φ) (x 0) := by
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by decide
  have hfn : (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) = φ ∘ coordProj1D := by
    ext y
    rw [Function.comp_apply, coordProj1D_apply]
  have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) =
      fun y ↦ (deriv φ (coordProj1D y)) • coordProj1D := by
    ext y v
    have hd : HasDerivAt φ (deriv φ (coordProj1D y)) (coordProj1D y) :=
      (hφ.differentiable htop (coordProj1D y)).hasDerivAt
    have hf : HasFDerivAt (φ ∘ coordProj1D)
        ((deriv φ (coordProj1D y)) • coordProj1D) y :=
      hd.comp_hasFDerivAt y coordProj1D.hasFDerivAt
    rw [hfn, hf.fderiv]
  have hf1 : ContDiff ℝ ⊤ (fderiv ℝ φ) := hφ.fderiv_right le_rfl
  have hd1 : Differentiable ℝ (deriv φ) := by
    have hderiv_eq : deriv φ = fun t ↦ fderiv ℝ φ t 1 := by
      ext t
      rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]
    rw [hderiv_eq]
    exact (hf1.differentiable htop).clm_apply (differentiable_const (1 : ℝ))
  have h2f : HasFDerivAt (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)))
      (((deriv (deriv φ) (coordProj1D x)) • coordProj1D).smulRight coordProj1D) x := by
    rw [hfderiv]
    exact ((hd1 (coordProj1D x)).hasDerivAt.comp_hasFDerivAt x
      coordProj1D.hasFDerivAt).smul_const coordProj1D
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 1) ℝ)]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo, h2f.fderiv]
  simp [coordProj1D_apply]

/-- Non-degenerate 3-node degree-2 1D Dirichlet Poisson LSQD stencil on `[0, 1]` with nodes
`x₀ = 0, x₁ = 1/2, x₂ = 1`, centered rescaled monomial basis (`Q = 3`), all-to-all neighborhood
`Finset.univ` (`η = 3 = minNeighbors1D 2`), and boundary collocation at `x₀ = 0` and `x₂ = 1`. -/
noncomputable def lsqd1DStencil (f g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    LsqdDiscretization 1 3 3 :=
  let nodes : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1 / 2], WithLp.toLp 2 ![1]]
  let radius : Fin 3 → ℝ := fun i ↦
    patchRadius1D (nodes i 0) (Finset.image (fun j ↦ nodes j 0) Finset.univ)
  { a := 0
    μ := 1
    β := 1
    γ := 0
    f := f
    g := g
    normal := fun y ↦ if y 0 = 0 then WithLp.toLp 2 ![-1] else WithLp.toLp 2 ![1]
    nodes := nodes
    basis := fun i q y ↦ basis1D (nodes i 0) (radius i) q.1 (y 0)
    neighbors := fun _ ↦ Finset.univ
    xPDE := fun _ j ↦ nodes j
    xC := fun _ j ↦ nodes j
    bcCount := 2
    bcNode := ![0, 2]
    xBC := ![nodes 0, nodes 2] }

private noncomputable def radius1D (i : Fin 3) : ℝ :=
  patchRadius1D ((lsqd1DStencil (fun _ ↦ 0) (fun _ ↦ 0)).nodes i 0)
    (Finset.image (fun j ↦ (lsqd1DStencil (fun _ ↦ 0) (fun _ ↦ 0)).nodes j 0) Finset.univ)

private lemma radius1D_pos (i : Fin 3) : 0 < radius1D i := by
  refine patchRadius1D_pos ?_
  fin_cases i
  · refine ⟨(lsqd1DStencil (fun _ ↦ 0) (fun _ ↦ 0)).nodes 1 0,
      Finset.mem_image_of_mem _ (Finset.mem_univ 1), ?_⟩
    simp [lsqd1DStencil]
  · refine ⟨(lsqd1DStencil (fun _ ↦ 0) (fun _ ↦ 0)).nodes 0 0,
      Finset.mem_image_of_mem _ (Finset.mem_univ 0), ?_⟩
    simp [lsqd1DStencil]
  · refine ⟨(lsqd1DStencil (fun _ ↦ 0) (fun _ ↦ 0)).nodes 0 0,
      Finset.mem_image_of_mem _ (Finset.mem_univ 0), ?_⟩
    simp [lsqd1DStencil]

private lemma radius1D_ne_zero (i : Fin 3) : radius1D i ≠ 0 :=
  (radius1D_pos i).ne'

private lemma lsqd1DStencil_basis_eq (f g : EuclideanSpace ℝ (Fin 1) → ℝ) (i q : Fin 3)
    (y : EuclideanSpace ℝ (Fin 1)) :
    (lsqd1DStencil f g).basis i q y =
      basis1D ((lsqd1DStencil f g).nodes i 0) (radius1D i) q.1 (y 0) :=
  rfl

private lemma fderiv_lsqd1DStencil_basis (f g : EuclideanSpace ℝ (Fin 1) → ℝ) (i q : Fin 3)
    (y : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ ((lsqd1DStencil f g).basis i q) y (EuclideanSpace.single 0 (1 : ℝ)) =
      ((q.1 : ℝ) / radius1D i) *
        basis1D ((lsqd1DStencil f g).nodes i 0) (radius1D i) (q.1 - 1) (y 0) := by
  have hfn : (lsqd1DStencil f g).basis i q =
      fun z : EuclideanSpace ℝ (Fin 1) ↦
        basis1D ((lsqd1DStencil f g).nodes i 0) (radius1D i) q.1 (z 0) :=
    funext (lsqd1DStencil_basis_eq f g i q)
  rw [hfn, fderiv_comp_coord0_single (contDiff_basis1D _ _ _), deriv_basis1D]

private lemma laplacian_lsqd1DStencil_basis (f g : EuclideanSpace ℝ (Fin 1) → ℝ) (i q : Fin 3)
    (y : EuclideanSpace ℝ (Fin 1)) :
    Δ ((lsqd1DStencil f g).basis i q) y =
      ((q.1 : ℝ) * ((q.1 - 1 : ℕ) : ℝ) / radius1D i ^ 2) *
        basis1D ((lsqd1DStencil f g).nodes i 0) (radius1D i) (q.1 - 2) (y 0) := by
  have hfn : (lsqd1DStencil f g).basis i q =
      fun z : EuclideanSpace ℝ (Fin 1) ↦
        basis1D ((lsqd1DStencil f g).nodes i 0) (radius1D i) q.1 (z 0) :=
    funext (lsqd1DStencil_basis_eq f g i q)
  rw [hfn, laplacian_comp_coord0 (contDiff_basis1D _ _ _), deriv2_basis1D]

/-- The 1D LSQD stencil `lsqd1DStencil f g` satisfies `HasVicinityCollocation` relative to the
boundary `∂Ω = {y | y 0 = 0 ∨ y 0 = 1}` of `[0, 1]`. -/
theorem hasVicinityCollocation_lsqd1DStencil (f g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    HasVicinityCollocation (lsqd1DStencil f g)
      ({y : EuclideanSpace ℝ (Fin 1) | y 0 = 0 ∨ y 0 = 1}) := by
  rw [hasVicinityCollocation_iff]
  refine ⟨fun i ↦ Finset.mem_univ i, ?_, ?_, ?_, ?_⟩
  · intro i j hj
    exact mem_vicinity_of_mem (Finset.mem_image_of_mem _ hj)
  · intro i j hj
    exact mem_vicinity_of_mem (Finset.mem_image_of_mem _ hj)
  · intro m
    fin_cases m
    · left
      simp [lsqd1DStencil]
    · right
      simp [lsqd1DStencil]
  · intro i q
    have hfn : (lsqd1DStencil f g).basis i q =
        fun z : EuclideanSpace ℝ (Fin 1) ↦
          basis1D ((lsqd1DStencil f g).nodes i 0) (radius1D i) q.1 (z 0) :=
      funext (lsqd1DStencil_basis_eq f g i q)
    rw [hfn]
    exact (contDiff_comp_coord0 (contDiff_basis1D _ _ _)).of_le (by decide)

/-- The assembled 1D LSQD matrix for `lsqd1DStencil f g` has exactly `23` rows (`21` interior
equations plus `2` boundary conditions). -/
theorem card_lsqdRow_lsqd1DStencil (f g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    Fintype.card (LsqdRow (lsqd1DStencil f g)) = 23 := by
  rw [card_lsqdRow_eq_sum_neighborhoodEqCount (lsqd1DStencil f g) (fun i ↦ Finset.mem_univ i)]
  have hcard : ∀ i : Fin 3, ((lsqd1DStencil f g).neighbors i).card = 3 := fun _ ↦ by
    simp [lsqd1DStencil]
  simp_rw [hcard, neighborhoodEqCount_def]
  simp [lsqd1DStencil]

/-- The 1D LSQD stencil `lsqd1DStencil f g` is overdetermined: `9 ≤ 23`. -/
theorem card_cols_le_card_lsqdRow_lsqd1DStencil (f g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    Fintype.card (Fin 3 × Fin 3) ≤ Fintype.card (LsqdRow (lsqd1DStencil f g)) := by
  refine card_cols_le_card_lsqdRow (lsqd1DStencil f g) fun i ↦ ?_
  have hcard : ((lsqd1DStencil f g).neighbors i).card = minNeighbors1D 2 := by
    simp [lsqd1DStencil, minNeighbors1D_def]
  rw [hcard]
  exact minNeighbors1D_eqCount 2

private lemma lsqd1DStencil_pde_diag (f g : EuclideanSpace ℝ (Fin 1) → ℝ)
    (β : Fin 3 × Fin 3 → ℝ) (i : Fin 3) :
    (lsqdMatrix (lsqd1DStencil f g) *ᵥ β)
      (LsqdRow.pde ⟨(i, i), (mem_neighborPairs _ _).mpr (Finset.mem_univ i)⟩) =
      -(2 / radius1D i ^ 2) * β (i, 2) := by
  rw [mulVec_lsqdMatrix_pde, Fin.sum_univ_three]
  have ha : (lsqd1DStencil f g).a = 0 := rfl
  have hμ : (lsqd1DStencil f g).μ = 1 := rfl
  rw [ha, hμ]
  simp only [zero_mul, one_mul, zero_sub, laplacian_lsqd1DStencil_basis]
  norm_num [basis1D_zero]
  ring

private lemma lsqd1DStencil_contDeriv_eq (f g : EuclideanSpace ℝ (Fin 1) → ℝ)
    (β : Fin 3 × Fin 3 → ℝ) (i j : Fin 3) (hij : i ≠ j) :
    (lsqdMatrix (lsqd1DStencil f g) *ᵥ β)
      (LsqdRow.contDeriv ⟨(i, j), (mem_offDiagNeighborPairs _ _).mpr
        ⟨Finset.mem_univ _, hij⟩⟩ 0) =
      (β (i, 1) / radius1D i +
        2 * β (i, 2) * (((lsqd1DStencil f g).xC i j 0 - (lsqd1DStencil f g).nodes i 0) /
          radius1D i ^ 2)) -
      (β (j, 1) / radius1D j +
        2 * β (j, 2) * (((lsqd1DStencil f g).xC i j 0 - (lsqd1DStencil f g).nodes j 0) /
          radius1D j ^ 2)) := by
  rw [mulVec_lsqdMatrix_contDeriv, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [fderiv_lsqd1DStencil_basis]
  norm_num [basis1D_zero, basis1D_def]
  ring

/-- The rectangular LSQD matrix `lsqdMatrix (lsqd1DStencil f g)` has full column rank
(`Function.Injective (lsqdMatrix (lsqd1DStencil f g)).mulVec`). -/
theorem mulVec_injective_lsqd1DStencil (f g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    Function.Injective (lsqdMatrix (lsqd1DStencil f g)).mulVec := by
  intro α₁ α₂ hα
  let β : Fin 3 × Fin 3 → ℝ := α₁ - α₂
  have hβ : lsqdMatrix (lsqd1DStencil f g) *ᵥ β = 0 := by
    change (lsqdMatrix (lsqd1DStencil f g)).mulVec (α₁ - α₂) = 0
    rw [Matrix.mulVec_sub, hα, sub_self]
  have hpde2 : ∀ i : Fin 3, β (i, 2) = 0 := by
    intro i
    have hr := congrFun hβ
      (LsqdRow.pde ⟨(i, i), (mem_neighborPairs _ _).mpr (Finset.mem_univ i)⟩)
    rw [Pi.zero_apply, lsqd1DStencil_pde_diag] at hr
    have hcoeff : -(2 / radius1D i ^ 2) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero two_ne_zero (pow_ne_zero 2 (radius1D_ne_zero i)))
    exact (mul_eq_zero.mp hr).resolve_left hcoeff
  have hder01 : β (0, 1) / radius1D 0 = β (1, 1) / radius1D 1 := by
    have hr := congrFun hβ
      (LsqdRow.contDeriv ⟨(0, 1), (mem_offDiagNeighborPairs _ _).mpr
        ⟨Finset.mem_univ _, by decide⟩⟩ 0)
    rw [Pi.zero_apply, lsqd1DStencil_contDeriv_eq f g β 0 1 (by decide),
      hpde2 0, hpde2 1] at hr
    linarith
  have hder12 : β (1, 1) / radius1D 1 = β (2, 1) / radius1D 2 := by
    have hr := congrFun hβ
      (LsqdRow.contDeriv ⟨(1, 2), (mem_offDiagNeighborPairs _ _).mpr
        ⟨Finset.mem_univ _, by decide⟩⟩ 0)
    rw [Pi.zero_apply, lsqd1DStencil_contDeriv_eq f g β 1 2 (by decide),
      hpde2 1, hpde2 2] at hr
    linarith
  have hcval01 : β (0, 0) + (1 / 2) * (β (0, 1) / radius1D 0) = β (1, 0) := by
    have hr := congrFun hβ
      (LsqdRow.contVal ⟨(0, 1), (mem_offDiagNeighborPairs _ _).mpr
        ⟨Finset.mem_univ _, by decide⟩⟩)
    rw [Pi.zero_apply, mulVec_lsqdMatrix_contVal, localApprox_def, localApprox_def,
      Fin.sum_univ_three, Fin.sum_univ_three] at hr
    simp only [lsqd1DStencil_basis_eq, hpde2, Fin.val_zero, Fin.val_one, Fin.val_two,
      basis1D_zero] at hr
    simp only [basis1D_def, pow_one, zero_mul, add_zero, mul_one] at hr
    have hx0 : (lsqd1DStencil f g).nodes 0 0 = 0 := by simp [lsqd1DStencil]
    have hx1 : (lsqd1DStencil f g).nodes 1 0 = 1 / 2 := by simp [lsqd1DStencil]
    have hxc : (lsqd1DStencil f g).xC 0 1 0 = 1 / 2 := by simp [lsqd1DStencil]
    rw [hx0, hx1, hxc] at hr
    have hzero : (1 / 2 - 1 / 2 : ℝ) / radius1D 1 = 0 := by simp
    rw [hzero, mul_zero, add_zero] at hr
    linarith [show β (0, 1) * ((1 / 2 - 0) / radius1D 0) =
      (1 / 2) * (β (0, 1) / radius1D 0) by ring]
  have hcval12 : β (1, 0) + (1 / 2) * (β (1, 1) / radius1D 1) = β (2, 0) := by
    have hr := congrFun hβ
      (LsqdRow.contVal ⟨(1, 2), (mem_offDiagNeighborPairs _ _).mpr
        ⟨Finset.mem_univ _, by decide⟩⟩)
    rw [Pi.zero_apply, mulVec_lsqdMatrix_contVal, localApprox_def, localApprox_def,
      Fin.sum_univ_three, Fin.sum_univ_three] at hr
    simp only [lsqd1DStencil_basis_eq, hpde2, Fin.val_zero, Fin.val_one, Fin.val_two,
      basis1D_zero] at hr
    simp only [basis1D_def, pow_one, zero_mul, add_zero, mul_one] at hr
    have hx1 : (lsqd1DStencil f g).nodes 1 0 = 1 / 2 := by simp [lsqd1DStencil]
    have hx2 : (lsqd1DStencil f g).nodes 2 0 = 1 := by simp [lsqd1DStencil]
    have hxc : (lsqd1DStencil f g).xC 1 2 0 = 1 := by simp [lsqd1DStencil]
    rw [hx1, hx2, hxc] at hr
    have hzero : (1 - 1 : ℝ) / radius1D 2 = 0 := by simp
    rw [hzero, mul_zero, add_zero] at hr
    linarith [show β (1, 1) * ((1 - 1 / 2) / radius1D 1) =
      (1 / 2) * (β (1, 1) / radius1D 1) by ring]
  have hbc0 : β (0, 0) = 0 := by
    have hr := congrFun hβ (LsqdRow.bc ⟨0, Nat.zero_lt_succ 1⟩)
    rw [Pi.zero_apply, mulVec_lsqdMatrix_bc, Fin.sum_univ_three] at hr
    have hβbc : (lsqd1DStencil f g).β = 1 := rfl
    have hγbc : (lsqd1DStencil f g).γ = 0 := rfl
    have hnode0 : (lsqd1DStencil f g).bcNode ⟨0, Nat.zero_lt_succ 1⟩ = 0 := rfl
    rw [hβbc, hγbc, hnode0] at hr
    simp only [one_mul, zero_mul, add_zero, lsqd1DStencil_basis_eq, hpde2,
      Fin.val_zero, Fin.val_one, Fin.val_two, basis1D_zero] at hr
    simp only [basis1D_def, pow_one, mul_one] at hr
    have hx0 : (lsqd1DStencil f g).nodes 0 0 = 0 := by simp [lsqd1DStencil]
    have hxbc0 : (lsqd1DStencil f g).xBC ⟨0, Nat.zero_lt_succ 1⟩ 0 = 0 := by simp [lsqd1DStencil]
    rw [hx0, hxbc0] at hr
    simpa using hr
  have hbc1 : β (2, 0) = 0 := by
    have hr := congrFun hβ (LsqdRow.bc ⟨1, Nat.one_lt_two⟩)
    rw [Pi.zero_apply, mulVec_lsqdMatrix_bc, Fin.sum_univ_three] at hr
    have hβbc : (lsqd1DStencil f g).β = 1 := rfl
    have hγbc : (lsqd1DStencil f g).γ = 0 := rfl
    have hnode1 : (lsqd1DStencil f g).bcNode ⟨1, Nat.one_lt_two⟩ = 2 := rfl
    rw [hβbc, hγbc, hnode1] at hr
    simp only [one_mul, zero_mul, add_zero, lsqd1DStencil_basis_eq, hpde2,
      Fin.val_zero, Fin.val_one, Fin.val_two, basis1D_zero] at hr
    simp only [basis1D_def, pow_one, mul_one] at hr
    have hx2 : (lsqd1DStencil f g).nodes 2 0 = 1 := by simp [lsqd1DStencil]
    have hxbc1 : (lsqd1DStencil f g).xBC ⟨1, Nat.one_lt_two⟩ 0 = 1 := by simp [lsqd1DStencil]
    rw [hx2, hxbc1] at hr
    simpa using hr
  have hslope0 : β (0, 1) / radius1D 0 = 0 := by linarith
  have hslope1 : β (1, 1) / radius1D 1 = 0 := by linarith
  have hslope2 : β (2, 1) / radius1D 2 = 0 := by linarith
  have h01 : β (0, 1) = 0 := (div_eq_zero_iff.mp hslope0).resolve_right (radius1D_ne_zero 0)
  have h11 : β (1, 1) = 0 := (div_eq_zero_iff.mp hslope1).resolve_right (radius1D_ne_zero 1)
  have h21 : β (2, 1) = 0 := (div_eq_zero_iff.mp hslope2).resolve_right (radius1D_ne_zero 2)
  have h10 : β (1, 0) = 0 := by linarith
  have hdiff0 : β = 0 := by
    ext ⟨i, q⟩
    fin_cases i <;> fin_cases q <;> simp [hbc0, h01, h10, h11, hbc1, h21, hpde2]
  exact sub_eq_zero.mp hdiff0

/-- The normal matrix `normalMatrix (lsqd1DStencil f g)` is symmetric positive definite. -/
theorem posDef_normalMatrix_lsqd1DStencil (f g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    (normalMatrix (lsqd1DStencil f g)).PosDef :=
  posDef_normalMatrix_of_mulVec_injective (lsqd1DStencil f g)
    (mulVec_injective_lsqd1DStencil f g)

/-- For arbitrary interior forcing `f` and boundary data `g`, the 1D LSQD system for
`lsqd1DStencil f g` admits a unique Euclidean least-squares solution. -/
theorem existsUnique_lsqdSolution_lsqd1DStencil (f g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∃! α : EuclideanSpace ℝ (Fin 3 × Fin 3),
      (lsqdMatrix (lsqd1DStencil f g)).IsLeastSquaresSol
        (WithLp.toLp 2 (lsqdRhs (lsqd1DStencil f g))) α := by
  obtain ⟨α₀, hα₀, huniq⟩ :=
    existsUnique_lsqdSolution_of_mulVec_injective (lsqd1DStencil f g)
      (mulVec_injective_lsqd1DStencil f g)
  refine ⟨WithLp.toLp 2 α₀, hα₀, fun α hα ↦ ?_⟩
  have hof : α.ofLp = α₀ := huniq α.ofLp (by simpa using hα)
  exact WithLp.ofLp_injective 2 hof

/-- Exact quadratic polynomial recovery on `lsqd1DStencil`: for any quadratic polynomial
`p(t) = c₀ + c₁ * t + c₂ * t ^ 2` with `f y = -2 * c₂` and `g y = c₀ + c₁ * y 0 + c₂ * y 0 ^ 2`,
the unique least-squares solution `α` reproduces `p` identically on every local patch and achieves
`globalErrorLInf = 0`. -/
theorem exact_quadratic_recovery_lsqd1DStencil (c₀ c₁ c₂ : ℝ)
    {α : EuclideanSpace ℝ (Fin 3 × Fin 3)}
    (hα : (lsqdMatrix (lsqd1DStencil (fun _ ↦ -2 * c₂)
        (fun y ↦ c₀ + c₁ * y 0 + c₂ * y 0 ^ 2))).IsLeastSquaresSol
      (WithLp.toLp 2 (lsqdRhs (lsqd1DStencil (fun _ ↦ -2 * c₂)
        (fun y ↦ c₀ + c₁ * y 0 + c₂ * y 0 ^ 2)))) α) :
    (∀ i y, localApprox (lsqd1DStencil (fun _ ↦ -2 * c₂)
        (fun y ↦ c₀ + c₁ * y 0 + c₂ * y 0 ^ 2)) α i y =
      c₀ + c₁ * y 0 + c₂ * y 0 ^ 2) ∧
    globalErrorLInf (lsqd1DStencil (fun _ ↦ -2 * c₂)
        (fun y ↦ c₀ + c₁ * y 0 + c₂ * y 0 ^ 2))
      (fun y ↦ c₀ + c₁ * y 0 + c₂ * y 0 ^ 2) α.ofLp = 0 := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ -2 * c₂
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ c₀ + c₁ * y 0 + c₂ * y 0 ^ 2
  let D := lsqd1DStencil f g
  let uExact : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ c₀ + c₁ * y 0 + c₂ * y 0 ^ 2
  let p : Polynomial ℝ :=
    Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2
  have hp : p.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  have hpeval : ∀ t : ℝ, p.eval t = c₀ + c₁ * t + c₂ * t ^ 2 := by
    intro t
    simp [p]
  obtain ⟨c0, hc0⟩ := exists_coeffs_eq_poly_1D hp (D.nodes 0 0) (radius1D_ne_zero 0)
  obtain ⟨c1, hc1⟩ := exists_coeffs_eq_poly_1D hp (D.nodes 1 0) (radius1D_ne_zero 1)
  obtain ⟨c2, hc2⟩ := exists_coeffs_eq_poly_1D hp (D.nodes 2 0) (radius1D_ne_zero 2)
  let α_exact : Fin 3 × Fin 3 → ℝ := fun iq ↦
    match iq.1 with
    | ⟨0, _⟩ => c0 iq.2
    | ⟨1, _⟩ => c1 iq.2
    | ⟨2, _⟩ => c2 iq.2
  have hglobal : ∀ i y, localApprox D α_exact i y = uExact y := by
    intro i y
    rw [localApprox_def]
    fin_cases i
    · simpa [D, α_exact, uExact, hpeval (y 0), lsqd1DStencil_basis_eq] using (hc0 (y 0)).symm
    · simpa [D, α_exact, uExact, hpeval (y 0), lsqd1DStencil_basis_eq] using (hc1 (y 0)).symm
    · simpa [D, α_exact, uExact, hpeval (y 0), lsqd1DStencil_basis_eq] using (hc2 (y 0)).symm
  have hbasis_smooth : ∀ i q, ContDiff ℝ 2 (D.basis i q) :=
    (hasVicinityCollocation_iff D {y | y 0 = 0 ∨ y 0 = 1}).mp
      (hasVicinityCollocation_lsqd1DStencil f g) |>.2.2.2.2
  have hu : IsClassicalEllipticSolution D.a D.μ D.β D.γ
      Set.univ {y : EuclideanSpace ℝ (Fin 1) | y 0 = 0 ∨ y 0 = 1} D.normal D.f D.g uExact := by
    have hcont : ContDiff ℝ 2 uExact := by
      have hu_eq : uExact = fun y ↦ c₀ + c₁ * coordProj1D y + c₂ * coordProj1D y ^ 2 := by
        ext y
        simp [uExact, coordProj1D_apply]
      rw [hu_eq]
      exact ((contDiff_const.add (contDiff_const.mul coordProj1D.contDiff)).add
        (contDiff_const.mul (coordProj1D.contDiff.pow 2)) : ContDiff ℝ ⊤ _).of_le (by decide)
    refine ⟨hcont.contDiffOn, ?_, ?_⟩
    · intro x _hx
      have hφ : ContDiff ℝ ⊤ (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) :=
        (contDiff_const.add (contDiff_const.mul contDiff_id)).add
          (contDiff_const.mul (contDiff_id.pow 2))
      have hd1 : deriv (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) = fun t ↦ c₁ + 2 * c₂ * t := by
        ext t
        have hd := ((hasDerivAt_const t c₀).add
          ((hasDerivAt_const t c₁).mul (hasDerivAt_id t))).add
            ((hasDerivAt_const t c₂).mul ((hasDerivAt_id t).pow 2))
        have hval : 0 + (0 * t + c₁ * 1) + (0 * t ^ 2 + c₂ * (↑2 * t ^ (2 - 1) * 1)) =
            c₁ + 2 * c₂ * t := by ring
        exact (hval ▸ hd).deriv
      have hd2 : deriv (fun t : ℝ ↦ c₁ + 2 * c₂ * t) (x 0) = 2 * c₂ := by
        have hd := (hasDerivAt_const (x 0) c₁).add
          ((hasDerivAt_const (x 0) (2 * c₂)).mul (hasDerivAt_id (x 0)))
        have hval : 0 + (0 * x 0 + 2 * c₂ * 1) = 2 * c₂ := by ring
        exact (hval ▸ hd).deriv
      have hlap : Δ uExact x = 2 * c₂ := by
        change Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ c₀ + c₁ * y 0 + c₂ * y 0 ^ 2) x = 2 * c₂
        rw [laplacian_comp_coord0 hφ x, hd1, hd2]
      have ha : D.a = 0 := rfl
      have hμ : D.μ = 1 := rfl
      rw [ellipticOperator_def, ha, hμ, hlap]
      change 0 * uExact x - 1 * (2 * c₂) = -2 * c₂
      ring
    · intro x _hx
      have hβbc : D.β = 1 := rfl
      have hγbc : D.γ = 0 := rfl
      rw [robinBoundaryOperator_def, hβbc, hγbc]
      change 1 * uExact x + 0 * _ = g x
      simp [uExact, g]
  have hexact : lsqdMatrix D *ᵥ α_exact = lsqdRhs D :=
    mulVec_lsqdMatrix_eq_lsqdRhs_of_classicalSolution_eq D
      Set.univ {y : EuclideanSpace ℝ (Fin 1) | y 0 = 0 ∨ y 0 = 1} uExact α_exact
      hbasis_smooth (fun _i _j _hy ↦ Set.mem_univ _)
      ((hasVicinityCollocation_iff D {y | y 0 = 0 ∨ y 0 = 1}).mp
        (hasVicinityCollocation_lsqd1DStencil f g) |>.2.2.2.1)
      hu hglobal
  have hof : α.ofLp = α_exact :=
    eq_of_isLeastSquaresSol_of_exact_of_mulVec_injective D (by simpa using hα) hexact
      (mulVec_injective_lsqd1DStencil f g)
  have hloc : ∀ i y, localApprox D α i y = c₀ + c₁ * y 0 + c₂ * y 0 ^ 2 := by
    intro i y
    change localApprox D α.ofLp i y = uExact y
    rw [hof]
    exact hglobal i y
  refine ⟨hloc, ?_⟩
  refine le_antisymm ?_ (globalErrorLInf_nonneg D uExact α.ofLp)
  refine globalErrorLInf_le D uExact α.ofLp (by decide) fun i ↦ ?_
  rw [localErrorL1_def]
  have hi : localApprox D α.ofLp i (D.nodes i) = uExact (D.nodes i) := hloc i (D.nodes i)
  rw [hi, sub_self, abs_zero]

end Stencil1D

/-! ### 2. Non-Degenerate 2D Octofoil LSQD Stencil (Sections 3.1, 4.1, 4.2) -/

section Stencil2DOctofoil

/-- Zero-level boundary `∂Ω = {x | octofoilLevelSet x = 0}` of the 2D octofoil domain. -/
def octofoilBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | octofoilLevelSet x = 0}

/-- Definitional unfolding of `octofoilBoundary`. -/
theorem octofoilBoundary_def :
    octofoilBoundary = {x : EuclideanSpace ℝ (Fin 2) | octofoilLevelSet x = 0} :=
  rfl

/-- Membership characterization for `octofoilBoundary`. -/
@[simp, grind =]
theorem mem_octofoilBoundary (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ octofoilBoundary ↔ octofoilLevelSet x = 0 :=
  Iff.rfl

/-- Non-degenerate 3-node degree-1 2D elliptic LSQD stencil on `octofoilDomain` for
`a = 1, μ = 1, β = 1, γ = 0`, `f x = -exactSol2D x`, `g = exactSol2D`, interior nodes
`x₀ = (0, 0)`, `x₁ = (1/4, 0)`, `x₂ = (0, 1/4)`, rescaled degree-1 tensor-product basis
(`hx = 1/4, hy = 1/4`), all-to-all neighborhood `Finset.univ`, and three non-collinear octofoil
boundary collocation points `(4/5, 0)`, `(0, 4/5)`, and `(-4/5, 0)`. -/
noncomputable def lsqd2DOctofoilStencil : LsqdDiscretization 2 3 3 :=
  let nodes : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1 / 4, 0], WithLp.toLp 2 ![0, 1 / 4]]
  let exps : Fin 3 → ℕ × ℕ := ![(0, 0), (1, 0), (0, 1)]
  { a := 1
    μ := 1
    β := 1
    γ := 0
    f := fun x ↦ -exactSol2D x
    g := exactSol2D
    normal := fun x ↦ if x = 0 then WithLp.toLp 2 ![1, 0] else (‖x‖⁻¹) • x
    nodes := nodes
    basis := fun i q x ↦ basis2D (nodes i) (1 / 4) (1 / 4) (exps q) x
    neighbors := fun _ ↦ Finset.univ
    xPDE := fun _ j ↦ nodes j
    xC := fun _ j ↦ nodes j
    bcCount := 3
    bcNode := ![0, 1, 2]
    xBC :=
      ![WithLp.toLp 2 ![4 / 5, 0],
        WithLp.toLp 2 ![0, 4 / 5],
        WithLp.toLp 2 ![-(4 / 5), 0]] }

private lemma nodes_mem_ball_lsqd2DOctofoilStencil (j : Fin 3) :
    lsqd2DOctofoilStencil.nodes j ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (16 / 25) := by
  rw [Metric.mem_ball, dist_zero_right]
  refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  fin_cases j <;> simp [lsqd2DOctofoilStencil] <;> norm_num

/-- Every convex-hull vicinity `vicinity (Finset.image lsqd2DOctofoilStencil.nodes
(lsqd2DOctofoilStencil.neighbors i))` is contained in `octofoilDomain`. -/
theorem vicinity_subset_octofoilDomain_lsqd2DOctofoilStencil (i : Fin 3) :
    vicinity (Finset.image lsqd2DOctofoilStencil.nodes
      (lsqd2DOctofoilStencil.neighbors i)) ⊆ octofoilDomain := by
  refine Set.Subset.trans ?_ ball_subset_octofoilDomain
  rw [vicinity_def]
  refine convexHull_min ?_ (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) (16 / 25))
  intro y hy
  obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp hy
  exact nodes_mem_ball_lsqd2DOctofoilStencil j

/-- Every discretization node `lsqd2DOctofoilStencil.nodes i` lies strictly inside
`octofoilDomain`. -/
theorem nodes_mem_octofoilDomain_lsqd2DOctofoilStencil (i : Fin 3) :
    lsqd2DOctofoilStencil.nodes i ∈ octofoilDomain :=
  vicinity_subset_octofoilDomain_lsqd2DOctofoilStencil i
    (mem_vicinity_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- All three boundary collocation points of `lsqd2DOctofoilStencil` lie on `octofoilBoundary`. -/
theorem xBC_mem_octofoilBoundary_lsqd2DOctofoilStencil (m : Fin 3) :
    lsqd2DOctofoilStencil.xBC m ∈ octofoilBoundary := by
  rw [mem_octofoilBoundary]
  fin_cases m
  · have hpt : lsqd2DOctofoilStencil.xBC (0 : Fin 3) =
        WithLp.toLp 2 ![(4 / 5 : ℝ) * Real.cos 0, (4 / 5 : ℝ) * Real.sin 0] := by
      ext k
      fin_cases k <;> simp [lsqd2DOctofoilStencil]
    change octofoilLevelSet (lsqd2DOctofoilStencil.xBC (0 : Fin 3)) = 0
    rw [hpt, octofoilLevelSet_polar_eq_zero_iff (4 / 5) 0 (by norm_num)]
    norm_num
  · have hpt : lsqd2DOctofoilStencil.xBC (1 : Fin 3) =
        WithLp.toLp 2
          ![(4 / 5 : ℝ) * Real.cos (Real.pi / 2), (4 / 5 : ℝ) * Real.sin (Real.pi / 2)] := by
      ext k
      fin_cases k <;> simp [lsqd2DOctofoilStencil]
    change octofoilLevelSet (lsqd2DOctofoilStencil.xBC (1 : Fin 3)) = 0
    rw [hpt, octofoilLevelSet_polar_eq_zero_iff (4 / 5) (Real.pi / 2) (by norm_num)]
    have hsin : Real.sin (8 * (Real.pi / 2)) = 0 := by
      rw [show 8 * (Real.pi / 2) = ↑(4 : ℤ) * Real.pi by ring, Real.sin_int_mul_pi]
    rw [hsin]
    norm_num
  · have hpt : lsqd2DOctofoilStencil.xBC (2 : Fin 3) =
        WithLp.toLp 2 ![(4 / 5 : ℝ) * Real.cos Real.pi, (4 / 5 : ℝ) * Real.sin Real.pi] := by
      ext k
      fin_cases k <;> simp [lsqd2DOctofoilStencil]
    change octofoilLevelSet (lsqd2DOctofoilStencil.xBC (2 : Fin 3)) = 0
    rw [hpt, octofoilLevelSet_polar_eq_zero_iff (4 / 5) Real.pi (by norm_num)]
    have hsin : Real.sin (8 * Real.pi) = 0 := by
      rw [show 8 * Real.pi = ↑(8 : ℤ) * Real.pi by ring, Real.sin_int_mul_pi]
    rw [hsin]
    norm_num

/-- The 2D octofoil LSQD stencil `lsqd2DOctofoilStencil` satisfies `HasVicinityCollocation`
relative to `octofoilBoundary`. -/
theorem hasVicinityCollocation_lsqd2DOctofoilStencil :
    HasVicinityCollocation lsqd2DOctofoilStencil octofoilBoundary := by
  rw [hasVicinityCollocation_iff]
  refine ⟨fun i ↦ Finset.mem_univ i, ?_, ?_, xBC_mem_octofoilBoundary_lsqd2DOctofoilStencil, ?_⟩
  · intro i j hj
    exact mem_vicinity_of_mem (Finset.mem_image_of_mem _ hj)
  · intro i j hj
    exact mem_vicinity_of_mem (Finset.mem_image_of_mem _ hj)
  · intro i q
    exact (contDiff_basis2D _ _ _ _).of_le (by decide)

/-- The assembled 2D octofoil LSQD matrix has exactly `30` rows (`27` interior equations plus `3`
boundary conditions). -/
theorem card_lsqdRow_lsqd2DOctofoilStencil :
    Fintype.card (LsqdRow lsqd2DOctofoilStencil) = 30 := by
  rw [card_lsqdRow_eq_sum_neighborhoodEqCount lsqd2DOctofoilStencil (fun i ↦ Finset.mem_univ i)]
  have hcard : ∀ i : Fin 3, (lsqd2DOctofoilStencil.neighbors i).card = 3 := fun _ ↦ by
    simp [lsqd2DOctofoilStencil]
  simp_rw [hcard, neighborhoodEqCount_def]
  simp [lsqd2DOctofoilStencil]

/-- The 2D octofoil LSQD stencil `lsqd2DOctofoilStencil` is overdetermined: `9 ≤ 30`. -/
theorem card_cols_le_card_lsqdRow_lsqd2DOctofoilStencil :
    Fintype.card (Fin 3 × Fin 3) ≤ Fintype.card (LsqdRow lsqd2DOctofoilStencil) := by
  refine card_cols_le_card_lsqdRow lsqd2DOctofoilStencil fun i ↦ ?_
  have hcard : (lsqd2DOctofoilStencil.neighbors i).card = 3 := by
    simp [lsqd2DOctofoilStencil]
  have hq : quadBasisCount 1 ≤ neighborhoodEqCount 2 3 :=
    (quadBasisCount_le_neighborhoodEqCount_iff 1 3 (by decide)).mpr (by decide)
  rw [hcard]
  simp

private lemma laplacian_octofoil_basis (i q : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (lsqd2DOctofoilStencil.basis i q) x = 0 := by
  fin_cases q <;> simp [lsqd2DOctofoilStencil, laplacian_basis2D]

private lemma fderiv_octofoil_basis_zero (i q : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (lsqd2DOctofoilStencil.basis i q) x (EuclideanSpace.single 0 (1 : ℝ)) =
      if q = 1 then 4 else 0 := by
  fin_cases q
  · simp [lsqd2DOctofoilStencil, fderiv_basis2D_single_zero]
  · have h : fderiv ℝ (lsqd2DOctofoilStencil.basis i 1) x (EuclideanSpace.single 0 (1 : ℝ)) =
        (1 / (1 / 4 : ℝ)) *
          basis2D (lsqd2DOctofoilStencil.nodes i) (1 / 4) (1 / 4) (0, 0) x := by
      simpa [lsqd2DOctofoilStencil] using
        fderiv_basis2D_single_zero (lsqd2DOctofoilStencil.nodes i) (1 / 4) (1 / 4) (1, 0) x
    have h0 : basis2D (lsqd2DOctofoilStencil.nodes i) (1 / 4) (1 / 4) (0, 0) x = 1 :=
      basis2D_zero _ _ _ _
    change fderiv ℝ (lsqd2DOctofoilStencil.basis i 1) x (EuclideanSpace.single 0 (1 : ℝ)) = 4
    rw [h, h0]
    norm_num
  · simp [lsqd2DOctofoilStencil, fderiv_basis2D_single_zero]

private lemma fderiv_octofoil_basis_one (i q : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (lsqd2DOctofoilStencil.basis i q) x (EuclideanSpace.single 1 (1 : ℝ)) =
      if q = 2 then 4 else 0 := by
  fin_cases q
  · simp [lsqd2DOctofoilStencil, fderiv_basis2D_single_one]
  · simp [lsqd2DOctofoilStencil, fderiv_basis2D_single_one]
  · have h : fderiv ℝ (lsqd2DOctofoilStencil.basis i 2) x (EuclideanSpace.single 1 (1 : ℝ)) =
        (1 / (1 / 4 : ℝ)) *
          basis2D (lsqd2DOctofoilStencil.nodes i) (1 / 4) (1 / 4) (0, 0) x := by
      simpa [lsqd2DOctofoilStencil] using
        fderiv_basis2D_single_one (lsqd2DOctofoilStencil.nodes i) (1 / 4) (1 / 4) (0, 1) x
    have h0 : basis2D (lsqd2DOctofoilStencil.nodes i) (1 / 4) (1 / 4) (0, 0) x = 1 :=
      basis2D_zero _ _ _ _
    change fderiv ℝ (lsqd2DOctofoilStencil.basis i 2) x (EuclideanSpace.single 1 (1 : ℝ)) = 4
    rw [h, h0]
    norm_num

/-- The rectangular LSQD matrix `lsqdMatrix lsqd2DOctofoilStencil` has full column rank
(`Function.Injective (lsqdMatrix lsqd2DOctofoilStencil).mulVec`). -/
theorem mulVec_injective_lsqd2DOctofoilStencil :
    Function.Injective (lsqdMatrix lsqd2DOctofoilStencil).mulVec := by
  intro α₁ α₂ hα
  let β : Fin 3 × Fin 3 → ℝ := α₁ - α₂
  have hβ : lsqdMatrix lsqd2DOctofoilStencil *ᵥ β = 0 := by
    change (lsqdMatrix lsqd2DOctofoilStencil).mulVec (α₁ - α₂) = 0
    rw [Matrix.mulVec_sub, hα, sub_self]
  have hd01_0 : β (0, 1) = β (1, 1) := by
    have hr := congrFun hβ
      (LsqdRow.contDeriv ⟨(0, 1), (mem_offDiagNeighborPairs _ _).mpr
        ⟨Finset.mem_univ _, by decide⟩⟩ 0)
    rw [Pi.zero_apply, mulVec_lsqdMatrix_contDeriv, Fin.sum_univ_three, Fin.sum_univ_three] at hr
    simp [fderiv_octofoil_basis_zero] at hr
    linarith
  have hd01_1 : β (0, 2) = β (1, 2) := by
    have hr := congrFun hβ
      (LsqdRow.contDeriv ⟨(0, 1), (mem_offDiagNeighborPairs _ _).mpr
        ⟨Finset.mem_univ _, by decide⟩⟩ 1)
    rw [Pi.zero_apply, mulVec_lsqdMatrix_contDeriv, Fin.sum_univ_three, Fin.sum_univ_three] at hr
    simp [fderiv_octofoil_basis_one] at hr
    linarith
  have hd02_0 : β (0, 1) = β (2, 1) := by
    have hr := congrFun hβ
      (LsqdRow.contDeriv ⟨(0, 2), (mem_offDiagNeighborPairs _ _).mpr
        ⟨Finset.mem_univ _, by decide⟩⟩ 0)
    rw [Pi.zero_apply, mulVec_lsqdMatrix_contDeriv, Fin.sum_univ_three, Fin.sum_univ_three] at hr
    simp [fderiv_octofoil_basis_zero] at hr
    linarith
  have hd02_1 : β (0, 2) = β (2, 2) := by
    have hr := congrFun hβ
      (LsqdRow.contDeriv ⟨(0, 2), (mem_offDiagNeighborPairs _ _).mpr
        ⟨Finset.mem_univ _, by decide⟩⟩ 1)
    rw [Pi.zero_apply, mulVec_lsqdMatrix_contDeriv, Fin.sum_univ_three, Fin.sum_univ_three] at hr
    simp [fderiv_octofoil_basis_one] at hr
    linarith
  have hc01 : β (0, 0) + β (0, 1) = β (1, 0) := by
    have hr := congrFun hβ
      (LsqdRow.contVal ⟨(0, 1), (mem_offDiagNeighborPairs _ _).mpr
        ⟨Finset.mem_univ _, by decide⟩⟩)
    rw [Pi.zero_apply, mulVec_lsqdMatrix_contVal, localApprox_def, localApprox_def,
      Fin.sum_univ_three, Fin.sum_univ_three] at hr
    simp only [lsqd2DOctofoilStencil, basis2D_def] at hr
    norm_num at hr
    linarith
  have hc02 : β (0, 0) + β (0, 2) = β (2, 0) := by
    have hr := congrFun hβ
      (LsqdRow.contVal ⟨(0, 2), (mem_offDiagNeighborPairs _ _).mpr
        ⟨Finset.mem_univ _, by decide⟩⟩)
    rw [Pi.zero_apply, mulVec_lsqdMatrix_contVal, localApprox_def, localApprox_def,
      Fin.sum_univ_three, Fin.sum_univ_three] at hr
    simp only [lsqd2DOctofoilStencil, basis2D_def] at hr
    norm_num at hr
    linarith
  have hpde00 : β (0, 0) = 0 := by
    have hr := congrFun hβ
      (LsqdRow.pde ⟨(0, 0), (mem_neighborPairs _ _).mpr (Finset.mem_univ 0)⟩)
    rw [Pi.zero_apply, mulVec_lsqdMatrix_pde, Fin.sum_univ_three] at hr
    simp only [laplacian_octofoil_basis, mul_zero, sub_zero] at hr
    simp only [lsqd2DOctofoilStencil, basis2D_def] at hr
    norm_num at hr
    exact hr
  have hpde01 : β (0, 0) + β (0, 1) = 0 := by
    have hr := congrFun hβ
      (LsqdRow.pde ⟨(0, 1), (mem_neighborPairs _ _).mpr (Finset.mem_univ 1)⟩)
    rw [Pi.zero_apply, mulVec_lsqdMatrix_pde, Fin.sum_univ_three] at hr
    simp only [laplacian_octofoil_basis, mul_zero, sub_zero] at hr
    simp only [lsqd2DOctofoilStencil, basis2D_def] at hr
    norm_num at hr
    linarith
  have hpde02 : β (0, 0) + β (0, 2) = 0 := by
    have hr := congrFun hβ
      (LsqdRow.pde ⟨(0, 2), (mem_neighborPairs _ _).mpr (Finset.mem_univ 2)⟩)
    rw [Pi.zero_apply, mulVec_lsqdMatrix_pde, Fin.sum_univ_three] at hr
    simp only [laplacian_octofoil_basis, mul_zero, sub_zero] at hr
    simp only [lsqd2DOctofoilStencil, basis2D_def] at hr
    norm_num at hr
    linarith
  have h01 : β (0, 1) = 0 := by linarith
  have h02 : β (0, 2) = 0 := by linarith
  have h10 : β (1, 0) = 0 := by linarith
  have h11 : β (1, 1) = 0 := by linarith
  have h12 : β (1, 2) = 0 := by linarith
  have h20 : β (2, 0) = 0 := by linarith
  have h21 : β (2, 1) = 0 := by linarith
  have h22 : β (2, 2) = 0 := by linarith
  have hdiff0 : β = 0 := by
    ext ⟨i, q⟩
    fin_cases i <;> fin_cases q <;>
      simp [hpde00, h01, h02, h10, h11, h12, h20, h21, h22]
  exact sub_eq_zero.mp hdiff0

/-- The normal matrix `normalMatrix lsqd2DOctofoilStencil` is symmetric positive definite. -/
theorem posDef_normalMatrix_lsqd2DOctofoilStencil :
    (normalMatrix lsqd2DOctofoilStencil).PosDef :=
  posDef_normalMatrix_of_mulVec_injective lsqd2DOctofoilStencil
    mulVec_injective_lsqd2DOctofoilStencil

/-- The smallest eigenvalue of `normalMatrix lsqd2DOctofoilStencil` is strictly positive. -/
theorem minEigenvalue_pos_normalMatrix_lsqd2DOctofoilStencil :
    0 < posDef_normalMatrix_lsqd2DOctofoilStencil.isHermitian.minEigenvalue :=
  posDef_normalMatrix_lsqd2DOctofoilStencil.minEigenvalue_pos

/-- The symmetric minimum eigenvalue of `normalMatrix lsqd2DOctofoilStencil` is strictly
positive. -/
theorem isSymm_minEigenvalue_pos_normalMatrix_lsqd2DOctofoilStencil :
    0 < posDef_normalMatrix_lsqd2DOctofoilStencil.isHermitian.isSymm.minEigenvalue :=
  posDef_normalMatrix_lsqd2DOctofoilStencil.isSymm_minEigenvalue_pos

/-- The Euclidean spectral condition number of `normalMatrix lsqd2DOctofoilStencil` is at least
`1`. -/
theorem one_le_spectralCond_normalMatrix_lsqd2DOctofoilStencil :
    1 ≤ posDef_normalMatrix_lsqd2DOctofoilStencil.spectralCond :=
  posDef_normalMatrix_lsqd2DOctofoilStencil.one_le_spectralCond

/-- The 2D octofoil LSQD system admits a unique Euclidean least-squares solution. -/
theorem existsUnique_lsqdSolution_lsqd2DOctofoilStencil :
    ∃! α : EuclideanSpace ℝ (Fin 3 × Fin 3),
      (lsqdMatrix lsqd2DOctofoilStencil).IsLeastSquaresSol
        (WithLp.toLp 2 (lsqdRhs lsqd2DOctofoilStencil)) α := by
  obtain ⟨α₀, hα₀, huniq⟩ :=
    existsUnique_lsqdSolution_of_mulVec_injective lsqd2DOctofoilStencil
      mulVec_injective_lsqd2DOctofoilStencil
  refine ⟨WithLp.toLp 2 α₀, hα₀, fun α hα ↦ ?_⟩
  have hof : α.ofLp = α₀ := huniq α.ofLp (by simpa using hα)
  exact WithLp.ofLp_injective 2 hof

private lemma lsqdRowEquiv_symm_inl {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (p : neighborPairs D) : (lsqdRowEquiv D).symm (Sum.inl p) = .pde p := rfl

private lemma lsqdRowEquiv_symm_inr_inl {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (p : offDiagNeighborPairs D) :
    (lsqdRowEquiv D).symm (Sum.inr (Sum.inl p)) = .contVal p := rfl

private lemma lsqdRowEquiv_symm_inr_inr_inl {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (p : offDiagNeighborPairs D) (k : Fin d) :
    (lsqdRowEquiv D).symm (Sum.inr (Sum.inr (Sum.inl (p, k)))) = .contDeriv p k := rfl

private lemma lsqdRowEquiv_symm_inr_inr_inr {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (m : Fin D.bcCount) :
    (lsqdRowEquiv D).symm (Sum.inr (Sum.inr (Sum.inr m))) = .bc m := rfl

private lemma sum_lsqdRow {d N Q : ℕ} (D : LsqdDiscretization d N Q) (f : LsqdRow D → ℝ) :
    ∑ r : LsqdRow D, f r =
      (∑ p : neighborPairs D, f (.pde p)) +
      (∑ p : offDiagNeighborPairs D, f (.contVal p)) +
      (∑ p : offDiagNeighborPairs D, ∑ k : Fin d, f (.contDeriv p k)) +
      (∑ m : Fin D.bcCount, f (.bc m)) := by
  rw [Fintype.sum_equiv (lsqdRowEquiv D) f (fun s ↦ f ((lsqdRowEquiv D).symm s))
    (fun r ↦ congrArg f ((lsqdRowEquiv D).left_inv r).symm)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, lsqdRowEquiv_symm_inl,
    lsqdRowEquiv_symm_inr_inl, lsqdRowEquiv_symm_inr_inr_inl, lsqdRowEquiv_symm_inr_inr_inr]
  ring

private lemma octofoil_basis_node (i q j : Fin 3) :
    lsqd2DOctofoilStencil.basis i q (lsqd2DOctofoilStencil.nodes j) =
      match i, q, j with
      | 0, 0, _ => 1
      | 0, 1, 1 => 1
      | 0, 2, 2 => 1
      | 1, 0, _ => 1
      | 1, 1, 0 => -1
      | 1, 1, 2 => -1
      | 1, 2, 2 => 1
      | 2, 0, _ => 1
      | 2, 1, 1 => 1
      | 2, 2, 0 => -1
      | 2, 2, 1 => -1
      | _, _, _ => 0 := by
  fin_cases i <;> fin_cases q <;> fin_cases j <;>
    simp [lsqd2DOctofoilStencil, basis2D_def]

private lemma octofoil_basis_xBC0 (q : Fin 3) :
    lsqd2DOctofoilStencil.basis 0 q (lsqd2DOctofoilStencil.xBC (0 : Fin 3)) =
      match q with
      | 0 => 1
      | 1 => 16 / 5
      | 2 => 0 := by
  fin_cases q <;> simp [lsqd2DOctofoilStencil, basis2D_def]; norm_num

private lemma normalMatrix_octofoil_zero_zero_formula (i q : Fin 3) :
    normalMatrix lsqd2DOctofoilStencil (0, 0) (i, q) =
      (if i = 0 then
        lsqd2DOctofoilStencil.basis 0 q (lsqd2DOctofoilStencil.nodes 0) +
        lsqd2DOctofoilStencil.basis 0 q (lsqd2DOctofoilStencil.nodes 1) +
        lsqd2DOctofoilStencil.basis 0 q (lsqd2DOctofoilStencil.nodes 2)
      else 0) +
      ((if i = 0 then lsqd2DOctofoilStencil.basis 0 q (lsqd2DOctofoilStencil.nodes 1) else 0) -
       (if i = 1 then lsqd2DOctofoilStencil.basis 1 q (lsqd2DOctofoilStencil.nodes 1) else 0)) +
      ((if i = 0 then lsqd2DOctofoilStencil.basis 0 q (lsqd2DOctofoilStencil.nodes 2) else 0) -
       (if i = 2 then lsqd2DOctofoilStencil.basis 2 q (lsqd2DOctofoilStencil.nodes 2) else 0)) -
      ((if i = 1 then lsqd2DOctofoilStencil.basis 1 q (lsqd2DOctofoilStencil.nodes 0) else 0) -
       (if i = 0 then lsqd2DOctofoilStencil.basis 0 q (lsqd2DOctofoilStencil.nodes 0) else 0)) -
      ((if i = 2 then lsqd2DOctofoilStencil.basis 2 q (lsqd2DOctofoilStencil.nodes 0) else 0) -
       (if i = 0 then lsqd2DOctofoilStencil.basis 0 q (lsqd2DOctofoilStencil.nodes 0) else 0)) +
      (if i = 0 then lsqd2DOctofoilStencil.basis 0 q (lsqd2DOctofoilStencil.xBC (0 : Fin 3))
      else 0) := by
  rw [normalMatrix_def, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [sum_lsqdRow lsqd2DOctofoilStencil]
  let pdeTerm : Fin 3 × Fin 3 → ℝ := fun p ↦
    (if p.1 = 0 then 1 else 0) *
      (if i = p.1 then lsqd2DOctofoilStencil.basis p.1 q (lsqd2DOctofoilStencil.nodes p.2)
      else 0)
  let cvalTerm : Fin 3 × Fin 3 → ℝ := fun p ↦
    ((if p.1 = 0 then (1 : ℝ) else 0) - (if p.2 = 0 then 1 else 0)) *
      ((if i = p.1 then lsqd2DOctofoilStencil.basis p.1 q (lsqd2DOctofoilStencil.nodes p.2)
      else 0) -
      (if i = p.2 then lsqd2DOctofoilStencil.basis p.2 q (lsqd2DOctofoilStencil.nodes p.2)
      else 0))
  have hpde_eq : ∀ p : neighborPairs lsqd2DOctofoilStencil,
      lsqdMatrix lsqd2DOctofoilStencil (LsqdRow.pde p) (0, 0) *
        lsqdMatrix lsqd2DOctofoilStencil (LsqdRow.pde p) (i, q) = pdeTerm p.1 := by
    intro p
    simp only [pdeTerm, lsqdMatrix_pde, laplacian_octofoil_basis, mul_zero, sub_zero]
    have ha : lsqd2DOctofoilStencil.a = 1 := rfl
    have hx : lsqd2DOctofoilStencil.xPDE p.1.1 p.1.2 = lsqd2DOctofoilStencil.nodes p.1.2 := rfl
    rw [ha, one_mul, hx]
    by_cases h : p.1.1 = 0
    · simp [h, octofoil_basis_node]
    · simp [h, Ne.symm h]
  have hcval_eq : ∀ p : offDiagNeighborPairs lsqd2DOctofoilStencil,
      lsqdMatrix lsqd2DOctofoilStencil (LsqdRow.contVal p) (0, 0) *
        lsqdMatrix lsqd2DOctofoilStencil (LsqdRow.contVal p) (i, q) = cvalTerm p.1 := by
    intro p
    have hx : lsqd2DOctofoilStencil.xC p.1.1 p.1.2 = lsqd2DOctofoilStencil.nodes p.1.2 := rfl
    simp only [cvalTerm, lsqdMatrix_contVal, hx]
    congr 1
    congr 1
    · by_cases h : p.1.1 = 0
      · simp [h, octofoil_basis_node]
      · simp [h, Ne.symm h]
    · by_cases h : p.1.2 = 0
      · simp [h, octofoil_basis_node]
      · simp [h, Ne.symm h]
  have hcder_eq : ∀ (p : offDiagNeighborPairs lsqd2DOctofoilStencil) (k : Fin 2),
      lsqdMatrix lsqd2DOctofoilStencil (LsqdRow.contDeriv p k) (0, 0) *
        lsqdMatrix lsqd2DOctofoilStencil (LsqdRow.contDeriv p k) (i, q) = 0 := by
    intro p k
    fin_cases k
    · simp [lsqdMatrix_contDeriv, fderiv_octofoil_basis_zero]
    · simp [lsqdMatrix_contDeriv, fderiv_octofoil_basis_one]
  have hbc_sum :
      (∑ m : Fin lsqd2DOctofoilStencil.bcCount,
        lsqdMatrix lsqd2DOctofoilStencil (LsqdRow.bc m) (0, 0) *
          lsqdMatrix lsqd2DOctofoilStencil (LsqdRow.bc m) (i, q)) =
        if i = 0 then
          lsqd2DOctofoilStencil.basis 0 q (lsqd2DOctofoilStencil.xBC (0 : Fin 3))
        else 0 := by
    have heq :
        (∑ m : Fin lsqd2DOctofoilStencil.bcCount,
          lsqdMatrix lsqd2DOctofoilStencil (LsqdRow.bc m) (0, 0) *
            lsqdMatrix lsqd2DOctofoilStencil (LsqdRow.bc m) (i, q)) =
          ∑ m : Fin 3,
            lsqdMatrix lsqd2DOctofoilStencil (LsqdRow.bc ⟨m.1, m.2⟩) (0, 0) *
              lsqdMatrix lsqd2DOctofoilStencil (LsqdRow.bc ⟨m.1, m.2⟩) (i, q) :=
      Fintype.sum_equiv (Equiv.refl _ : Fin lsqd2DOctofoilStencil.bcCount ≃ Fin 3) _ _
        (fun _ ↦ rfl)
    rw [heq, Fin.sum_univ_three]
    simp [lsqdMatrix_bc, lsqd2DOctofoilStencil, basis2D_def]
  simp_rw [hpde_eq, hcval_eq, hcder_eq]
  rw [Finset.sum_coe_sort (neighborPairs lsqd2DOctofoilStencil) pdeTerm,
    Finset.sum_coe_sort (offDiagNeighborPairs lsqd2DOctofoilStencil) cvalTerm, hbc_sum]
  have hnp : neighborPairs lsqd2DOctofoilStencil =
      (Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3)) := by
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [mem_neighborPairs, lsqd2DOctofoilStencil]
  have hod : offDiagNeighborPairs lsqd2DOctofoilStencil =
      ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3))).filter
        (fun p ↦ p.1 ≠ p.2) := by
    ext ⟨a, b⟩
    simp [mem_offDiagNeighborPairs, lsqd2DOctofoilStencil]
  rw [hod, Finset.sum_filter, hnp, Finset.sum_product, Finset.sum_product]
  simp only [Fin.sum_univ_three, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_zero, add_zero]
  simp only [pdeTerm, cvalTerm]
  fin_cases i <;> simp <;> ring

private lemma normalMatrix_octofoil_zero_zero (c : Fin 3 × Fin 3) :
    normalMatrix lsqd2DOctofoilStencil (0, 0) c =
      match c with
      | (0, 0) => 8
      | (0, 1) => 26 / 5
      | (0, 2) => 2
      | (1, 0) => -2
      | (1, 1) => 1
      | (1, 2) => 0
      | (2, 0) => -2
      | (2, 1) => 0
      | (2, 2) => 1 := by
  rcases c with ⟨i, q⟩
  rw [normalMatrix_octofoil_zero_zero_formula]
  fin_cases i <;> fin_cases q <;>
    simp only [octofoil_basis_node, octofoil_basis_xBC0] <;> norm_num

private lemma offDiagRowSum_octofoil_zero_zero :
    (normalMatrix lsqd2DOctofoilStencil).offDiagRowSum (0, 0) = 66 / 5 := by
  rw [Matrix.offDiagRowSum_def]
  have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun l ↦ ‖normalMatrix lsqd2DOctofoilStencil (0, 0) l‖) (Finset.mem_univ (0, 0))
  have htotal : (∑ l : Fin 3 × Fin 3, ‖normalMatrix lsqd2DOctofoilStencil (0, 0) l‖) =
      106 / 5 := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, normalMatrix_octofoil_zero_zero, Real.norm_eq_abs]
    norm_num
  have hdiag : ‖normalMatrix lsqd2DOctofoilStencil (0, 0) (0, 0)‖ = 8 := by
    rw [normalMatrix_octofoil_zero_zero]
    norm_num
  linarith

/-- The nonnegative signed Gershgorin lower bound of `normalMatrix lsqd2DOctofoilStencil` vanishes
because the diagonal entry `8` at row `(0, 0)` is strictly exceeded by its off-diagonal row sum
`66 / 5`. -/
theorem gershgorinLower_normalMatrix_lsqd2DOctofoilStencil :
    gershgorinLower (normalMatrix lsqd2DOctofoilStencil) = 0 := by
  rw [gershgorinLower_def, max_eq_left_iff]
  refine (Finset.inf'_le (fun k ↦
      normalMatrix lsqd2DOctofoilStencil k k - (normalMatrix lsqd2DOctofoilStencil).offDiagRowSum k)
    (Finset.mem_univ (0, 0))).trans ?_
  rw [normalMatrix_octofoil_zero_zero, offDiagRowSum_octofoil_zero_zero]
  norm_num

/-- The signed Gershgorin upper bound of `normalMatrix lsqd2DOctofoilStencil` is strictly positive
(at least `106 / 5`). -/
theorem gershgorinUpper_normalMatrix_lsqd2DOctofoilStencil_pos :
    0 < gershgorinUpper (normalMatrix lsqd2DOctofoilStencil) := by
  rw [gershgorinUpper_def]
  have hle : 106 / 5 ≤
      normalMatrix lsqd2DOctofoilStencil (0, 0) (0, 0) +
        (normalMatrix lsqd2DOctofoilStencil).offDiagRowSum (0, 0) := by
    rw [normalMatrix_octofoil_zero_zero, offDiagRowSum_octofoil_zero_zero]
    norm_num
  exact lt_of_lt_of_le (by norm_num)
    (hle.trans (Finset.le_sup' (fun k ↦
      normalMatrix lsqd2DOctofoilStencil k k + (normalMatrix lsqd2DOctofoilStencil).offDiagRowSum k)
      (Finset.mem_univ (0, 0))))

/-- Tikhonov conditioning bound for `lsqd2DOctofoilStencil` via signed Gershgorin spectral
estimates (`spectralCond_tikhonov_le_of_gershgorin`): for any target condition number `1 < kmax`
and any damping `ε` at least the signed Gershgorin damping parameter, `0 < ε` and the stabilized
normal matrix `(lsqdMatrix lsqd2DOctofoilStencil)ᵀ * lsqdMatrix lsqd2DOctofoilStencil + ε • 1` has
Euclidean spectral condition number at most `kmax`. -/
theorem tikhonov_conditioning_lsqd2DOctofoilStencil {kmax ε : ℝ} (hk : 1 < kmax)
    (hdamp : tikhonovDampingParam
      (gershgorinLower (normalMatrix lsqd2DOctofoilStencil))
      (gershgorinUpper (normalMatrix lsqd2DOctofoilStencil)) kmax ≤ ε) :
    ∃ hε : 0 < ε,
      (posDef_tikhonovMatrixGram (lsqdMatrix lsqd2DOctofoilStencil) hε).spectralCond ≤ kmax := by
  have hdamp_pos :
      0 < tikhonovDampingParam
        (gershgorinLower (normalMatrix lsqd2DOctofoilStencil))
        (gershgorinUpper (normalMatrix lsqd2DOctofoilStencil)) kmax := by
    refine tikhonovDampingParam_pos hk ?_
    rw [gershgorinLower_normalMatrix_lsqd2DOctofoilStencil, mul_zero]
    exact gershgorinUpper_normalMatrix_lsqd2DOctofoilStencil_pos
  have hε : 0 < ε := lt_of_lt_of_le hdamp_pos hdamp
  refine ⟨hε, ?_⟩
  exact spectralCond_tikhonov_le_of_gershgorin (lsqdMatrix lsqd2DOctofoilStencil) hk hε hdamp

/-- The manufactured 2D benchmark solution `exactSol2D` is a classical elliptic solution on
`octofoilDomain` with boundary `octofoilBoundary` for the PDE data of `lsqd2DOctofoilStencil`. -/
theorem isClassicalEllipticSolution_lsqd2DOctofoilStencil :
    IsClassicalEllipticSolution lsqd2DOctofoilStencil.a lsqd2DOctofoilStencil.μ
      lsqd2DOctofoilStencil.β lsqd2DOctofoilStencil.γ octofoilDomain octofoilBoundary
      lsqd2DOctofoilStencil.normal lsqd2DOctofoilStencil.f lsqd2DOctofoilStencil.g
      exactSol2D := by
  have ha : lsqd2DOctofoilStencil.a = 1 := rfl
  have hμ : lsqd2DOctofoilStencil.μ = 1 := rfl
  have hβ : lsqd2DOctofoilStencil.β = 1 := rfl
  have hγ : lsqd2DOctofoilStencil.γ = 0 := rfl
  have hf : lsqd2DOctofoilStencil.f = fun x ↦ -exactSol2D x := rfl
  have hg : lsqd2DOctofoilStencil.g = exactSol2D := rfl
  have hfeq : (fun x ↦ ((1 : ℝ) - 2) * exactSol2D x) = fun x ↦ -exactSol2D x := by
    ext x
    ring
  have hgeq :
      (fun x ↦ (1 + 0 * (lsqd2DOctofoilStencil.normal x 0 + lsqd2DOctofoilStencil.normal x 1)) *
        exactSol2D x) = exactSol2D := by
    ext x
    ring
  rw [ha, hμ, hβ, hγ, hf, hg]
  simpa [hfeq, hgeq] using isClassicalEllipticSolution_exactSol2D 1 1 1 0
    octofoilDomain octofoilBoundary lsqd2DOctofoilStencil.normal

end Stencil2DOctofoil

end Papers.arxiv_2406_13872
