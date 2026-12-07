module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rudikov, Vladimir Fanaskov,
   Ekaterina Muravleva, Yuri M. Laevsky, Ivan Oseledets, "Neural operators meet conjugate
   gradients: The FCG-NO method for efficient PDE solving", arXiv:2402.05598,
   https://arxiv.org/abs/2402.05598. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Kantorovich
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.LocalMultigrid
public import TauCeti.Analysis.PDE.DirichletProblem
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Elliptic PDE Weak Solvability, Discretization, Preconditioning, and Smoothers

Formalizes Section 2.1, Section 2.2 (including Footnote 1), and the classical stationary
preconditioner baselines in Section 3.3.1 of *Neural operators meet conjugate gradients: The
FCG-NO method for efficient PDE solving* (`arXiv:2402.05598`, `main_parts/preconditioner.tex`
and `main_parts/experiments.tex`) under standard Lean axioms.

## Source convention for Eq. (1) (`eq:general_elliptic_equation`)

Literal line 9 of `main_parts/preconditioner.tex` writes the cross-index expression
`-\sum_{ij=1}^2 \partial_{x_i} (a(x) \partial_{x_j} u(x)) = f(x)`, whose diffusion matrix
`a(x) * [[1, 1], [1, 1]]` is singular of rank at most `1` (proved non-elliptic in
`not_uniformlyEllipticOn_rankOne`). Consistent with the homogeneous Dirichlet problem on
$\Gamma = (0, 1)^2$ and the 5-point Poisson/Diffusion discretizations in Section 3, we formalize
the intended diagonal isotropic divergence operator $-\nabla \cdot (a(x) \nabla u) = f(x)$,
represented on `TauCeti.unitSquare` and `TauCeti.W1p0 volume TauCeti.unitSquare 2` by
`fun x ↦ a x • (1 : Matrix (Fin 2) (Fin 2) ℝ)`.

## Main declarations

* **Elliptic PDE on `TauCeti.unitSquare` (`eq:general_elliptic_equation`)**:
  * `not_uniformlyEllipticOn_rankOne`, `unitSquare_eq_unitSquareOpen`, `unitSquare_opens_eq`.
  * `uniformlyEllipticOn_unitSquare_smul_one`, `memLp_energyIntegrand_unitSquare`,
    `poincare_unitSquare_w1p0`, `energyFormH1_unitSquare_coercive`,
    `isCoercive_energyFormH1L0_unitSquare`, `energyFormH1L0_unitSquare_comm`,
    `existsUnique_isWeakSolutionDirichlet_unitSquare`.
* **Galerkin FEM and 5-point FDM discretizations (`eq:linear_system`)**:
  * `posDef_galerkinStiffness_unitSquare`, `courantHatW1p0`, `unitSquareBubbleW1p0`,
    `linearIndependent_courantHatW1p0_unitSquareBubbleW1p0`,
    `exists_conformingP1_galerkin_witness`, `posDef_dirichletLaplacian2D_unitSquare`,
    `posDef_and_spectralCond_poissonP1Stiffness`.
* **Left preconditioning and $B$-inner product equivalence (`eq:def_of_preconditioner`,
  Footnote 1)**:
  * `spectrum_inv_mul_eq_precondSymm`, `charpoly_inv_mul_eq_precondSymm`, `innerB`,
    `innerB_inv_mul_selfAdjoint`, `innerB_eq_inner_sqrt`, `sqrt_toEuclideanLin_inv_mul`,
    `innerB_inv_mul_eq_inner_precondSymm`.
* **Classical stationary preconditioners (`experiments.tex` §3.3.1, `eq:Jacobi` & SGS)**:
  * `stationaryPrecond`, `jacobiPrecond` (requiring only `[Fintype I] [DecidableEq I]`),
    `forwardGSPrecond`, `sgsStep`, `sgsPrecond`, `posDef_symmGaussSeidelPrecond_of_posDef`,
    and the joint `Fin 2` witness `exists_preconditioning_fin_two_witness`.
-/

public section

namespace Papers.arxiv_2402_05598

open MeasureTheory
open scoped Matrix InnerProductSpace MatrixOrder

/-! ### 1. Canonical 2D Elliptic PDE on `TauCeti.unitSquare` (`eq:general_elliptic_equation`) -/

section CanonicalUnitSquarePDE

/-- Set-theoretic equality between `TauCeti.unitSquare` and
`FiniteElement.TaylorHood.unitSquareOpen`. -/
theorem unitSquare_eq_unitSquareOpen :
    (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))) =
      FiniteElement.TaylorHood.unitSquareOpen := by
  ext x
  simp [TauCeti.mem_unitSquare_iff, FiniteElement.TaylorHood.mem_unitSquareOpen_iff,
    Fin.forall_fin_two]

/-- `Opens` equality identifying `TauCeti.unitSquare` with
`FiniteElement.TaylorHood.unitSquareOpen`. -/
theorem unitSquare_opens_eq :
    TauCeti.unitSquare =
      ⟨FiniteElement.TaylorHood.unitSquareOpen, FiniteElement.TaylorHood.isOpen_unitSquareOpen⟩ :=
  TopologicalSpace.Opens.ext unitSquare_eq_unitSquareOpen

/-- The literal rank-1 cross-derivative matrix `Matrix.of (fun _ _ : Fin 2 ↦ a x)` from the
printing typo `-\sum_{ij=1}^2 \partial_{x_i}(a \partial_{x_j} u)` in `preconditioner.tex:9` fails
`UniformlyEllipticOn` on `TauCeti.unitSquare` for every `lam > 0`. -/
theorem not_uniformlyEllipticOn_rankOne (a : EuclideanSpace ℝ (Fin 2) → ℝ)
    {lam Lam : ℝ} (hlam : 0 < lam) :
    ¬ TauCeti.PDE.UniformlyEllipticOn (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ Matrix.of fun _ _ : Fin 2 ↦ a x) lam Lam := by
  intro hell
  obtain ⟨x₀, hx₀⟩ := TauCeti.nonempty_unitSquare
  let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hlb := hell.lower_bound hx₀ ξ
  have hdot : dotProduct ξ ((Matrix.of fun _ _ : Fin 2 ↦ a x₀) *ᵥ ξ) = 0 := by
    simp [ξ, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hnorm : ‖ξ‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [ξ]
    norm_num
  rw [Matrix.toQuadraticForm'_apply, hdot, hnorm] at hlb
  linarith

/-- Uniform ellipticity of the isotropic scalar diffusion matrix `fun x ↦ a x • 1` on
`TauCeti.unitSquare` whenever `0 < ε ≤ a x ≤ C_a`. -/
theorem uniformlyEllipticOn_unitSquare_smul_one {a : EuclideanSpace ℝ (Fin 2) → ℝ} {ε C_a : ℝ}
    (hε : 0 < ε) (ha_lo : ∀ x ∈ (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))), ε ≤ a x)
    (ha_hi : ∀ x ∈ (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))), a x ≤ C_a) :
    TauCeti.PDE.UniformlyEllipticOn (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ a x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ε C_a := by
  obtain ⟨x₀, hx₀⟩ := TauCeti.nonempty_unitSquare
  exact TauCeti.PDE.uniformlyEllipticOn_smul_one _ a hε
    ((ha_lo x₀ hx₀).trans (ha_hi x₀ hx₀)) (fun _ hx ↦ ⟨ha_lo _ hx, ha_hi _ hx⟩)

/-- Essential boundedness of the isotropic elliptic energy integrand on `TauCeti.unitSquare`. -/
theorem memLp_energyIntegrand_unitSquare {a : EuclideanSpace ℝ (Fin 2) → ℝ} {ε C_a : ℝ}
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hε : 0 < ε) (ha_lo : ∀ x ∈ (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))), ε ≤ a x)
    (ha_hi : ∀ x ∈ (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))), a x ≤ C_a) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
        (a x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0) ⊤
      (volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hell := uniformlyEllipticOn_unitSquare_smul_one hε ha_lo ha_hi
  have ha_mat : AEStronglyMeasurable (fun x ↦ a x • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ha_meas.smul aestronglyMeasurable_const
  exact TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := (0 : ℝ)) (gamma := (0 : ℝ))
    hell.upper_nonneg ha_mat aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ ↦ hell.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Poincaré inequality on `TauCeti.unitSquare`: every `u ∈ H¹₀((0, 1)²)` satisfies
`‖W1p.value u‖_{L²} ≤ ‖W1p.gradient u‖_{L²}`. -/
theorem poincare_unitSquare_w1p0 (u : TauCeti.W1p0 volume TauCeti.unitSquare 2) :
    ‖TauCeti.W1p.value (u : TauCeti.W1p volume TauCeti.unitSquare 2)‖ ≤
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume TauCeti.unitSquare 2)‖ := by
  have hslab : ∀ x ∈ (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
      x (0 : Fin 2) ∈ Set.Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨(TauCeti.mem_unitSquare_iff.mp hx 0).1.le, (TauCeti.mem_unitSquare_iff.mp hx 0).2.le⟩
  have hp := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab hslab u.2
  simpa only [sub_zero, one_mul] using hp

/-- Explicit `H¹₀((0, 1)²)` coercivity `(ε / 2) * ‖u‖² ≤ energyFormH1 (a • 1) 0 0 u u` for
uniformly elliptic isotropic diffusion on `TauCeti.unitSquare`. -/
theorem energyFormH1_unitSquare_coercive {a : EuclideanSpace ℝ (Fin 2) → ℝ} {ε C_a : ℝ}
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hε : 0 < ε) (ha_lo : ∀ x ∈ (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))), ε ≤ a x)
    (ha_hi : ∀ x ∈ (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))), a x ≤ C_a)
    (u : TauCeti.W1p0 volume TauCeti.unitSquare 2) :
    (ε / 2) * ‖u‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 (fun x ↦ a x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        (u : TauCeti.W1p volume TauCeti.unitSquare 2)
        (u : TauCeti.W1p volume TauCeti.unitSquare 2) := by
  have hell := uniformlyEllipticOn_unitSquare_smul_one hε ha_lo ha_hi
  have ha_mat : AEStronglyMeasurable (fun x ↦ a x • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ha_meas.smul aestronglyMeasurable_const
  have hdiv := hell.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift
    (gamma := (0 : ℝ)) (P := (1 : ℝ))
    ha_mat aestronglyMeasurable_const (fun _ _ ↦ rfl)
    (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
    (by simpa only [one_mul] using poincare_unitSquare_w1p0 u)
  norm_num at hdiv
  exact hdiv

/-- Bundled `IsCoercive` instance for `TauCeti.PDE.energyFormH1L0` on `TauCeti.unitSquare`. -/
theorem isCoercive_energyFormH1L0_unitSquare {a : EuclideanSpace ℝ (Fin 2) → ℝ} {ε C_a : ℝ}
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hε : 0 < ε) (ha_lo : ∀ x ∈ (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))), ε ≤ a x)
    (ha_hi : ∀ x ∈ (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))), a x ≤ C_a)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
        (a x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0) ⊤
        (volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) :=
      memLp_energyIntegrand_unitSquare ha_meas hε ha_lo ha_hi) :
    IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff) :=
  TauCeti.PDE.isCoercive_energyFormH1L0 hcoeff (half_pos hε)
    (energyFormH1_unitSquare_coercive ha_meas hε ha_lo ha_hi)

/-- Symmetry of the isotropic elliptic energy form on `TauCeti.W1p0 volume TauCeti.unitSquare 2`.
-/
theorem energyFormH1L0_unitSquare_comm (a : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
        (a x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0) ⊤
      (volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (u v : TauCeti.W1p0 volume TauCeti.unitSquare 2) :
    TauCeti.PDE.energyFormH1L0 hcoeff u v = TauCeti.PDE.energyFormH1L0 hcoeff v u := by
  refine TauCeti.PDE.energyFormH1L0_comm hcoeff (fun u' v' ↦ ?_) u v
  refine TauCeti.PDE.energyFormH1_comm_of_isSymm_ae ?_
    (u' : TauCeti.W1p volume TauCeti.unitSquare 2) (v' : TauCeti.W1p volume TauCeti.unitSquare 2)
  refine Filter.Eventually.of_forall fun x ↦ ?_
  ext i j
  simp [Matrix.smul_apply, Matrix.one_apply, eq_comm]

/-- **Existence and uniqueness of weak solution (`eq:general_elliptic_equation`)**: for any
uniformly elliptic isotropic diffusion `0 < ε ≤ a(x) ≤ C_a` on $\Gamma = (0, 1)^2$ and any
forcing `f ∈ L²(Γ)`, the homogeneous Dirichlet problem `-∇ · (a ∇u) = f` has a unique weak
solution `u ∈ H¹₀((0, 1)²)`. -/
theorem existsUnique_isWeakSolutionDirichlet_unitSquare {a : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ε C_a : ℝ}
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hε : 0 < ε) (ha_lo : ∀ x ∈ (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))), ε ≤ a x)
    (ha_hi : ∀ x ∈ (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))), a x ≤ C_a)
    (f : Lp ℝ 2 (volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃! u : TauCeti.W1p0 volume TauCeti.unitSquare 2,
      TauCeti.PDE.IsWeakSolutionDirichlet
        (fun x ↦ a x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 f u := by
  have hell := uniformlyEllipticOn_unitSquare_smul_one hε ha_lo ha_hi
  have ha_mat : AEStronglyMeasurable (fun x ↦ a x • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ha_meas.smul aestronglyMeasurable_const
  have hslab : ∀ x ∈ (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
      x (0 : Fin 2) ∈ Set.Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨(TauCeti.mem_unitSquare_iff.mp hx 0).1.le, (TauCeti.mem_unitSquare_iff.mp hx 0).2.le⟩
  exact hell.existsUnique_isWeakSolutionDirichlet_of_subset_slab (beta := (0 : ℝ))
    (gamma := (0 : ℝ)) ha_mat aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hslab (by simpa using hε) f

end CanonicalUnitSquarePDE

/-! ### 2. Galerkin FEM (`W¹'²₀` + $P_1$ Triangulation) and 2D FDM Systems (`eq:linear_system`) -/

section GalerkinAndDiscreteSystems

/-- **Galerkin SPD discretization (`eq:linear_system`)**: for any uniformly elliptic isotropic
diffusion `0 < ε ≤ a(x) ≤ C_a` on `TauCeti.unitSquare` and any finite linearly independent family
`Φ : I → TauCeti.W1p0 volume TauCeti.unitSquare 2`, the Galerkin stiffness matrix of
`TauCeti.PDE.energyFormH1L0` is symmetric positive definite. -/
theorem posDef_galerkinStiffness_unitSquare {I : Type*} [Finite I]
    {a : EuclideanSpace ℝ (Fin 2) → ℝ} {ε C_a : ℝ}
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hε : 0 < ε) (ha_lo : ∀ x ∈ (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))), ε ≤ a x)
    (ha_hi : ∀ x ∈ (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))), a x ≤ C_a)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
        (a x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0) ⊤
        (volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) :=
      memLp_energyIntegrand_unitSquare ha_meas hε ha_lo ha_hi)
    {Φ : I → TauCeti.W1p0 volume TauCeti.unitSquare 2} (hli : LinearIndependent ℝ Φ) :
    (Matrix.galerkinStiffness (TauCeti.PDE.energyFormH1L0 hcoeff).toLinearMap₁₂ Φ).PosDef :=
  Matrix.posDef_galerkinStiffness hli
    (fun u _ v _ ↦ by
      simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
      exact energyFormH1L0_unitSquare_comm a hcoeff u v)
    (half_pos hε)
    (fun w _ ↦ by
      simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
        TauCeti.PDE.energyFormH1L0_apply]
      exact energyFormH1_unitSquare_coercive ha_meas hε ha_lo ha_hi w)

private noncomputable def transportW1p0 {Ω₁ Ω₂ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω₁ = Ω₂) (u : TauCeti.W1p0 volume Ω₁ 2) : TauCeti.W1p0 volume Ω₂ 2 :=
  hΩ ▸ u

private lemma value_transportW1p0_ae {Ω₁ Ω₂ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω₁ = Ω₂) (u : TauCeti.W1p0 volume Ω₁ 2) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hg : (TauCeti.W1p.value (u : TauCeti.W1p volume Ω₁ 2) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))] g) :
    (TauCeti.W1p.value ((transportW1p0 hΩ u : TauCeti.W1p0 volume Ω₂ 2) :
        TauCeti.W1p volume Ω₂ 2) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))] g := by
  subst hΩ
  exact hg

/-- The canonical $P_1$ Courant nodal hat function on the uniform `2 × 2` conforming triangulation
of `(0, 1)²`, embedded in `TauCeti.W1p0 volume TauCeti.unitSquare 2`. -/
noncomputable def courantHatW1p0 : TauCeti.W1p0 volume TauCeti.unitSquare 2 :=
  transportW1p0 unitSquare_opens_eq.symm
    ⟨FiniteElement.scalarFEToW1p (FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num))
        (FiniteElement.courantHatScalarFE 1 le_rfl),
      FiniteElement.scalarFEToW1p_mem_w1p0Submodule _
        (fun _ hx ↦ FiniteElement.courantHatScalarFE_eq_zero_on_frontier 1 le_rfl hx)⟩

/-- The smooth polynomial bubble function $b(x) = x_0 (1 - x_0) x_1 (1 - x_1)$ in
`TauCeti.W1p0 volume TauCeti.unitSquare 2`. -/
noncomputable def unitSquareBubbleW1p0 : TauCeti.W1p0 volume TauCeti.unitSquare 2 :=
  ⟨TauCeti.unitSquareBubbleVec 0, TauCeti.unitSquareBubbleVec_mem_w1p0Submodule 0⟩

private lemma value_courantHatW1p0_ae :
    (TauCeti.W1p.value (courantHatW1p0 : TauCeti.W1p volume TauCeti.unitSquare 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))]
        FiniteElement.courantHatUnitSquare2Fun := by
  refine value_transportW1p0_ae unitSquare_opens_eq.symm _ _ ?_
  have hae := FiniteElement.value_scalarFEToW1p_ae
    (FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num))
    (FiniteElement.courantHatScalarFE 1 le_rfl)
  have hmem : ∀ᵐ x ∂volume.restrict FiniteElement.TaylorHood.unitSquareOpen,
      x ∈ closure FiniteElement.TaylorHood.unitSquareOpen :=
    MeasureTheory.ae_restrict_of_forall_mem FiniteElement.TaylorHood.measurableSet_unitSquareOpen
      fun _ hx ↦ subset_closure hx
  filter_upwards [hae, hmem] with x hx hmx
  exact hx.trans (FiniteElement.courantHatScalarFE_apply_of_mem_closure 1 le_rfl hmx)

private lemma value_unitSquareBubbleW1p0_ae :
    (TauCeti.W1p.value (unitSquareBubbleW1p0 : TauCeti.W1p volume TauCeti.unitSquare 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))]
        TauCeti.unitSquareBubbleFun := by
  have hinf := (TauCeti.memLp_top_of_continuousOn_closure volume TauCeti.isBounded_unitSquare
    TauCeti.continuous_unitSquareBubbleVecFun.continuousOn).coeFn_toLp
  have hinf' : (TauCeti.unitSquareBubbleInf :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))]
        TauCeti.unitSquareBubbleVecFun := by
    simpa only [← TauCeti.unitSquareBubbleInf_def] using hinf
  filter_upwards [hinf', TauCeti.unitSquareBubbleInf_ae_eq_value] with x hx_inf hx_val
  have h0 : TauCeti.W1p.value (unitSquareBubbleW1p0 : TauCeti.W1p volume TauCeti.unitSquare 2) x =
      (TauCeti.unitSquareBubbleVecFun x).ofLp 0 :=
    (hx_val 0).symm.trans (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hx_inf)
  have h1 : (TauCeti.unitSquareBubbleVecFun x).ofLp 0 = TauCeti.unitSquareBubbleFun x := by
    change (TauCeti.unitSquareBubbleFun x • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0 = _
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue, ↓reduceIte, mul_one]
  exact h0.trans h1

private lemma eq_zero_of_open_ae_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f)
    (hae : f =ᵐ[volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ TauCeti.unitSquare) : f x = 0 := by
  by_contra hne
  have hopen : IsOpen ((TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ∩ {y | f y ≠ 0}) :=
    TauCeti.unitSquare.isOpen.inter (isOpen_ne_fun hf continuous_const)
  have hmeas0 : volume ((TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ∩
      {y | f y ≠ 0}) = 0 := by
    have h1 : volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))
        {y | f y ≠ 0} = 0 := ae_iff.1 hae
    rwa [Measure.restrict_apply' TauCeti.unitSquare.isOpen.measurableSet, Set.inter_comm] at h1
  have hempty := (hopen.measure_eq_zero_iff volume).1 hmeas0
  exact Set.eq_empty_iff_forall_notMem.1 hempty x ⟨hx, hne⟩

private lemma value_linearComb_ae (c₀ c₁ : ℝ) (u v : TauCeti.W1p0 volume TauCeti.unitSquare 2)
    (fu fv : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hu : (TauCeti.W1p.value (u : TauCeti.W1p volume TauCeti.unitSquare 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] fu)
    (hv : (TauCeti.W1p.value (v : TauCeti.W1p volume TauCeti.unitSquare 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] fv)
    (h0 : c₀ • u + c₁ • v = 0) :
    (fun x ↦ c₀ * fu x + c₁ * fv x)
      =ᵐ[volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
  have hsum_w1p : c₀ • (u : TauCeti.W1p volume TauCeti.unitSquare 2) +
      c₁ • (v : TauCeti.W1p volume TauCeti.unitSquare 2) = 0 := by
    have h1 := congrArg (fun w : TauCeti.W1p0 volume TauCeti.unitSquare 2 ↦
      (w : TauCeti.W1p volume TauCeti.unitSquare 2)) h0
    simpa only [Submodule.coe_add, Submodule.coe_smul, ZeroMemClass.coe_zero] using h1
  have hv0 : TauCeti.W1p.value (c₀ • (u : TauCeti.W1p volume TauCeti.unitSquare 2) +
      c₁ • (v : TauCeti.W1p volume TauCeti.unitSquare 2)) = 0 := by
    rw [hsum_w1p, ← TauCeti.W1p.valueL_apply, ContinuousLinearMap.map_zero]
  have hzero : (TauCeti.W1p.value (c₀ • (u : TauCeti.W1p volume TauCeti.unitSquare 2) +
      c₁ • (v : TauCeti.W1p volume TauCeti.unitSquare 2)) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
    rw [hv0]
    exact Lp.coeFn_zero ℝ 2 _
  have hadd := TauCeti.W1p.value_add_ae
    (c₀ • (u : TauCeti.W1p volume TauCeti.unitSquare 2))
    (c₁ • (v : TauCeti.W1p volume TauCeti.unitSquare 2))
  have hsm0 := TauCeti.W1p.value_smul_ae c₀ (u : TauCeti.W1p volume TauCeti.unitSquare 2)
  have hsm1 := TauCeti.W1p.value_smul_ae c₁ (v : TauCeti.W1p volume TauCeti.unitSquare 2)
  filter_upwards [hzero, hadd, hsm0, hsm1, hu, hv] with x hx0 hxadd hxsm0 hxsm1 hxu hxv
  change _ = 0 at hx0
  rw [hxadd, Pi.add_apply, hxsm0, hxsm1, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, hxu, hxv] at hx0
  exact hx0

/-- Linear independence of `{courantHatW1p0, unitSquareBubbleW1p0}` inside
`TauCeti.W1p0 volume TauCeti.unitSquare 2`. -/
theorem linearIndependent_courantHatW1p0_unitSquareBubbleW1p0 :
    LinearIndependent ℝ ![courantHatW1p0, unitSquareBubbleW1p0] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • courantHatW1p0 + c 1 • unitSquareBubbleW1p0 = 0 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hc
  have hae := value_linearComb_ae (c 0) (c 1) courantHatW1p0 unitSquareBubbleW1p0
    FiniteElement.courantHatUnitSquare2Fun TauCeti.unitSquareBubbleFun
    value_courantHatW1p0_ae value_unitSquareBubbleW1p0_ae hsum
  have hcont : Continuous (fun x ↦ c 0 * FiniteElement.courantHatUnitSquare2Fun x +
      c 1 * TauCeti.unitSquareBubbleFun x) :=
    (continuous_const.mul FiniteElement.continuous_courantHatUnitSquare2Fun).add
      (continuous_const.mul TauCeti.contDiff_unitSquareBubbleFun.continuous)
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 2]
  have hp0 : p0 ∈ TauCeti.unitSquare := fun i ↦ by fin_cases i <;> norm_num [p0]
  have hp1 : p1 ∈ TauCeti.unitSquare := fun i ↦ by fin_cases i <;> norm_num [p1]
  have heq0 := eq_zero_of_open_ae_zero hcont hae hp0
  have heq1 := eq_zero_of_open_ae_zero hcont hae hp1
  have hhat0 : FiniteElement.courantHatUnitSquare2Fun p0 = 1 := by
    rw [FiniteElement.courantHatUnitSquare2Fun_def]
    simp only [p0, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hbub0 : TauCeti.unitSquareBubbleFun p0 = 1 / 16 := by
    rw [TauCeti.unitSquareBubbleFun_def]
    simp only [p0, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hhat1 : FiniteElement.courantHatUnitSquare2Fun p1 = 1 / 2 := by
    rw [FiniteElement.courantHatUnitSquare2Fun_def]
    simp only [p1, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hbub1 : TauCeti.unitSquareBubbleFun p1 = 3 / 64 := by
    rw [TauCeti.unitSquareBubbleFun_def]
    simp only [p1, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [hhat0, hbub0] at heq0
  rw [hhat1, hbub1] at heq1
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- **Concrete conforming $P_1$ + bubble Galerkin witness on `TauCeti.unitSquare`**: for any
uniformly elliptic isotropic diffusion `0 < ε ≤ a(x) ≤ C_a`, the 2×2 Galerkin stiffness matrix
built on `{courantHatW1p0, unitSquareBubbleW1p0}` inside `H¹₀((0, 1)²)` is symmetric positive
definite. -/
theorem exists_conformingP1_galerkin_witness {a : EuclideanSpace ℝ (Fin 2) → ℝ} {ε C_a : ℝ}
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hε : 0 < ε) (ha_lo : ∀ x ∈ (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))), ε ≤ a x)
    (ha_hi : ∀ x ∈ (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2))), a x ≤ C_a)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
        (a x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0) ⊤
        (volume.restrict (TauCeti.unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) :=
      memLp_energyIntegrand_unitSquare ha_meas hε ha_lo ha_hi) :
    ∃ Φ : Fin 2 → TauCeti.W1p0 volume TauCeti.unitSquare 2,
      LinearIndependent ℝ Φ ∧
      (Matrix.galerkinStiffness
        (TauCeti.PDE.energyFormH1L0 hcoeff).toLinearMap₁₂ Φ).PosDef :=
  ⟨![courantHatW1p0, unitSquareBubbleW1p0],
    linearIndependent_courantHatW1p0_unitSquareBubbleW1p0,
    posDef_galerkinStiffness_unitSquare ha_meas hε ha_lo ha_hi hcoeff
      linearIndependent_courantHatW1p0_unitSquareBubbleW1p0⟩

/-- **2D 5-point FDM Dirichlet Laplacian SPD witness (`eq:linear_system`)**: on a uniform
interior `m₁ × m₂` grid of `(0, 1)²` (`h₁ = 1 / (m₁ + 1)`, `h₂ = 1 / (m₂ + 1)`), the five-point
Kronecker-sum Laplacian `NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂` is symmetric
positive definite. -/
theorem posDef_dirichletLaplacian2D_unitSquare (m₁ m₂ : ℕ) :
    (NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂
      (1 / ((m₁ : ℝ) + 1)) (1 / ((m₂ : ℝ) + 1))).PosDef :=
  NumericalAnalysis.posDef_dirichletLaplacian2DMatrix m₁ m₂ (by positivity) (by positivity)

/-- **1D $P_1$ Poisson stiffness SPD and $\Theta(h^{-2})$ conditioning (`eq:linear_system`)**:
`Matrix.poissonP1Stiffness m` is symmetric positive definite for every `m` and satisfies
`κ₂(K_{m,h}) ≤ (m + 1)^2` for `[NeZero m]`. -/
theorem posDef_and_spectralCond_poissonP1Stiffness (m : ℕ) [NeZero m] :
    (Matrix.posDef_poissonP1Stiffness m).spectralCond ≤ ((m : ℝ) + 1) ^ 2 := by
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have h := Matrix.spectralCond_poissonP1Stiffness_le_one_div_sq m
  dsimp only at h
  have heq : 1 / (1 / ((m : ℝ) + 1)) ^ 2 = ((m : ℝ) + 1) ^ 2 := by field_simp
  rwa [heq] at h

end GalerkinAndDiscreteSystems

/-! ### 3. Left Preconditioning and `B`-Inner Product Spectral Equivalence (Footnote 1) -/

section PreconditioningAndBInnerProduct

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma isUnit_sqrt_of_posDef {B : Matrix I I ℝ} (hB : B.PosDef) : IsUnit (CFC.sqrt B) := by
  have hdet : (CFC.sqrt B).det ≠ 0 := by
    rw [hB.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hB.posSemidef.det_nonneg]
    exact (Real.sqrt_pos.mpr hB.det_pos).ne'
  exact (CFC.sqrt B).isUnit_iff_isUnit_det.mpr hdet.isUnit

private lemma toEuclideanLin_mul_apply (X Y : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) :=
  WithLp.ofLp_injective 2
    (by change (X * Y) *ᵥ v.ofLp = X *ᵥ (Y *ᵥ v.ofLp); rw [Matrix.mulVec_mulVec])

private lemma toEuclideanLin_inv_cancel {M : Matrix I I ℝ} (hM : IsUnit M)
    (v : EuclideanSpace ℝ I) : M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)]
  exact WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)

/-- Spectral equivalence (Footnote 1): `B⁻¹ * A` and `Matrix.precondSymm A B` have the exact same
real spectrum. -/
theorem spectrum_inv_mul_eq_precondSymm (A : Matrix I I ℝ) {B : Matrix I I ℝ} (hB : B.PosDef) :
    spectrum ℝ (B⁻¹ * A) = spectrum ℝ (Matrix.precondSymm A B) := by
  let S := CFC.sqrt B
  have hS : IsUnit S := isUnit_sqrt_of_posDef hB
  have hdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
  let e : Matrix I I ℝ ≃ₐ[ℝ] Matrix I I ℝ :=
    { toFun := fun X ↦ S * X * S⁻¹
      invFun := fun X ↦ S⁻¹ * X * S
      left_inv := fun X ↦ by
        simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul S hdet, Matrix.mul_one]
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hdet, Matrix.one_mul]
      right_inv := fun X ↦ by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv S hdet, Matrix.mul_one]
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hdet, Matrix.one_mul]
      map_mul' := fun X Y ↦ by
        rw [show S * (X * Y) * S⁻¹ = S * X * (S⁻¹ * S) * Y * S⁻¹ by
          rw [Matrix.nonsing_inv_mul S hdet, Matrix.mul_one, Matrix.mul_assoc S X Y]]
        simp only [Matrix.mul_assoc]
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.mul_nonsing_inv S hdet] }
  have heq : e (B⁻¹ * A) = Matrix.precondSymm A B := by
    rw [hB.inv_mul_eq_conj_precondSymm A]
    simp only [e, AlgEquiv.coe_mk, Equiv.coe_fn_mk, S, Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv (CFC.sqrt B) hdet, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (CFC.sqrt B) hdet, Matrix.one_mul]
  rw [← heq]
  exact (AlgEquiv.spectrum_eq e (B⁻¹ * A)).symm

/-- Characteristic polynomial equality (Footnote 1):
`(B⁻¹ * A).charpoly = (Matrix.precondSymm A B).charpoly`. -/
theorem charpoly_inv_mul_eq_precondSymm (A : Matrix I I ℝ) {B : Matrix I I ℝ} (hB : B.PosDef) :
    (B⁻¹ * A).charpoly = (Matrix.precondSymm A B).charpoly := by
  have hS : IsUnit (CFC.sqrt B) := isUnit_sqrt_of_posDef hB
  have hdet : IsUnit (CFC.sqrt B).det := (CFC.sqrt B).isUnit_iff_isUnit_det.mp hS
  rw [hB.inv_mul_eq_conj_precondSymm A, Matrix.mul_assoc (CFC.sqrt B)⁻¹,
    Matrix.charpoly_mul_comm, Matrix.mul_assoc (Matrix.precondSymm A B),
    Matrix.mul_nonsing_inv (CFC.sqrt B) hdet, Matrix.mul_one]

/-- The $B$-inner product $\langle x, y \rangle_B = \langle x, B y \rangle$ on
`EuclideanSpace ℝ I`. -/
noncomputable def innerB (B : Matrix I I ℝ) (x y : EuclideanSpace ℝ I) : ℝ :=
  ⟪x, B.toEuclideanLin y⟫_ℝ

/-- Definitional expansion of `innerB`. -/
theorem innerB_def (B : Matrix I I ℝ) (x y : EuclideanSpace ℝ I) :
    innerB B x y = ⟪x, B.toEuclideanLin y⟫_ℝ := by
  rfl

/-- Symmetry of `innerB` for any symmetric matrix `B`. -/
theorem innerB_comm {B : Matrix I I ℝ} (hB : B.IsSymm) (x y : EuclideanSpace ℝ I) :
    innerB B x y = innerB B y x := by
  have hHerm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  rw [innerB_def, innerB_def, ← LinearMap.adjoint_inner_left,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hHerm.eq, real_inner_comm]

/-- Left additivity of `innerB`. -/
theorem innerB_add_left (B : Matrix I I ℝ) (x₁ x₂ y : EuclideanSpace ℝ I) :
    innerB B (x₁ + x₂) y = innerB B x₁ y + innerB B x₂ y :=
  inner_add_left x₁ x₂ (B.toEuclideanLin y)

/-- Right additivity of `innerB`. -/
theorem innerB_add_right (B : Matrix I I ℝ) (x y₁ y₂ : EuclideanSpace ℝ I) :
    innerB B x (y₁ + y₂) = innerB B x y₁ + innerB B x y₂ := by
  rw [innerB_def, map_add, inner_add_right, innerB_def, innerB_def]

/-- Left homogeneity of `innerB`. -/
theorem innerB_smul_left (B : Matrix I I ℝ) (r : ℝ) (x y : EuclideanSpace ℝ I) :
    innerB B (r • x) y = r * innerB B x y := by
  rw [innerB_def, real_inner_smul_left, innerB_def]

/-- Right homogeneity of `innerB`. -/
theorem innerB_smul_right (B : Matrix I I ℝ) (r : ℝ) (x y : EuclideanSpace ℝ I) :
    innerB B x (r • y) = r * innerB B x y := by
  rw [innerB_def, map_smul, inner_smul_right, innerB_def]

/-- Nonnegativity of `innerB` when `B.PosDef`. -/
theorem innerB_nonneg {B : Matrix I I ℝ} (hB : B.PosDef) (x : EuclideanSpace ℝ I) :
    0 ≤ innerB B x x := by
  rw [innerB_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact hB.posSemidef.dotProduct_mulVec_nonneg x.ofLp

/-- Strict positivity of `innerB` on nonzero vectors when `B.PosDef`. -/
theorem innerB_pos {B : Matrix I I ℝ} (hB : B.PosDef) {x : EuclideanSpace ℝ I} (hx : x ≠ 0) :
    0 < innerB B x x := by
  rw [innerB_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact hB.dotProduct_mulVec_pos fun h0 ↦ hx (WithLp.ofLp_injective 2 h0)

/-- Definiteness of `innerB` when `B.PosDef`. -/
theorem innerB_eq_zero_iff {B : Matrix I I ℝ} (hB : B.PosDef) {x : EuclideanSpace ℝ I} :
    innerB B x x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (ne_of_gt (innerB_pos hB hx)) h, fun h ↦ by simp [innerB_def, h]⟩

/-- Identification $\langle x, B^{-1} A y \rangle_B = \langle x, A y \rangle$. -/
theorem innerB_inv_mul_eq_inner (A : Matrix I I ℝ) {B : Matrix I I ℝ} (hB : B.PosDef)
    (x y : EuclideanSpace ℝ I) :
    innerB B x ((B⁻¹ * A).toEuclideanLin y) = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  have hdet : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB.isUnit
  rw [innerB_def, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv B hdet, Matrix.one_mul]

/-- Self-adjointness of $B^{-1} A$ with respect to the $B$-inner product (Footnote 1):
$\langle B^{-1} A x, y \rangle_B = \langle x, B^{-1} A y \rangle_B$. -/
theorem innerB_inv_mul_selfAdjoint {A B : Matrix I I ℝ} (hA : A.IsSymm) (hB : B.PosDef)
    (x y : EuclideanSpace ℝ I) :
    innerB B ((B⁻¹ * A).toEuclideanLin x) y = innerB B x ((B⁻¹ * A).toEuclideanLin y) := by
  have hHermA : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [innerB_comm hB.isHermitian.isSymm, innerB_inv_mul_eq_inner A hB,
    innerB_inv_mul_eq_inner A hB, ← LinearMap.adjoint_inner_left,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hHermA.eq, real_inner_comm]

/-- Isometric identification of the $B$-inner product with the Euclidean inner product via
$B^{1/2} = \mathrm{CFC.sqrt}\, B$ (Footnote 1):
$\langle x, y \rangle_B = \langle B^{1/2} x, B^{1/2} y \rangle$. -/
theorem innerB_eq_inner_sqrt {B : Matrix I I ℝ} (hB : B.PosDef) (x y : EuclideanSpace ℝ I) :
    innerB B x y = ⟪(CFC.sqrt B).toEuclideanLin x, (CFC.sqrt B).toEuclideanLin y⟫_ℝ := by
  have hSq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq,
    ← toEuclideanLin_mul_apply, hSq, innerB_def]

/-- Operator intertwining under $B^{1/2}$:
$B^{1/2} (B^{-1} A x) = (B^{-1/2} A B^{-1/2}) (B^{1/2} x)$. -/
theorem sqrt_toEuclideanLin_inv_mul (A : Matrix I I ℝ) {B : Matrix I I ℝ} (hB : B.PosDef)
    (x : EuclideanSpace ℝ I) :
    (CFC.sqrt B).toEuclideanLin ((B⁻¹ * A).toEuclideanLin x) =
      (Matrix.precondSymm A B).toEuclideanLin ((CFC.sqrt B).toEuclideanLin x) := by
  have hS : IsUnit (CFC.sqrt B) := isUnit_sqrt_of_posDef hB
  rw [hB.inv_mul_eq_conj_precondSymm A, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    toEuclideanLin_inv_cancel hS]

/-- Footnote 1 quadratic/bilinear equivalence:
$\langle x, B^{-1} A y \rangle_B =
\langle B^{1/2} x, (B^{-1/2} A B^{-1/2}) (B^{1/2} y) \rangle$. -/
theorem innerB_inv_mul_eq_inner_precondSymm (A : Matrix I I ℝ) {B : Matrix I I ℝ} (hB : B.PosDef)
    (x y : EuclideanSpace ℝ I) :
    innerB B x ((B⁻¹ * A).toEuclideanLin y) =
      ⟪(CFC.sqrt B).toEuclideanLin x,
        (Matrix.precondSymm A B).toEuclideanLin ((CFC.sqrt B).toEuclideanLin y)⟫_ℝ := by
  rw [innerB_eq_inner_sqrt hB, sqrt_toEuclideanLin_inv_mul A hB]

end PreconditioningAndBInnerProduct

/-! ### 4. Classical Stationary Preconditioners (`experiments.tex` §3.3.1) -/

section StationaryJacobi

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- $k$-step stationary splitting preconditioner map approximating $A^{-1} z$ from $x^0 = 0$
with right-hand side $z$ (`experiments.tex` §3.3.1). -/
noncomputable def stationaryPrecond (M N : Matrix I I ℝ) (k : ℕ) (z : I → ℝ) : I → ℝ :=
  (Matrix.splittingStep M N z)^[k] 0

theorem stationaryPrecond_def (M N : Matrix I I ℝ) (k : ℕ) (z : I → ℝ) :
    stationaryPrecond M N k z = (Matrix.splittingStep M N z)^[k] 0 := by
  rfl

@[simp]
theorem stationaryPrecond_zero (M N : Matrix I I ℝ) (z : I → ℝ) :
    stationaryPrecond M N 0 z = 0 := by
  rfl

theorem stationaryPrecond_one (M N : Matrix I I ℝ) (z : I → ℝ) :
    stationaryPrecond M N 1 z = M⁻¹ *ᵥ z := by
  simp [stationaryPrecond_def, Matrix.splittingStep_zero_vec]

theorem stationaryPrecond_succ (M N : Matrix I I ℝ) (k : ℕ) (z : I → ℝ) :
    stationaryPrecond M N (k + 1) z = Matrix.splittingStep M N z (stationaryPrecond M N k z) :=
  Function.iterate_succ_apply' (Matrix.splittingStep M N z) k 0

/-- $k$-step error propagation for any stationary splitting preconditioner. -/
theorem stationaryPrecond_sub_inv_mulVec {A M N : Matrix I I ℝ}
    (hsplit : A.IsMatrixSplitting M N) (hA : IsUnit A) (k : ℕ) (z : I → ℝ) :
    stationaryPrecond M N k z - A⁻¹ *ᵥ z =
      (Matrix.splittingIterMatrix M N) ^ k *ᵥ (-(A⁻¹ *ᵥ z)) := by
  rw [stationaryPrecond_def]
  simpa only [zero_sub] using Matrix.splittingStep_iterate_sub_inv_mulVec hsplit hA z 0 k

/-- $k$-step Jacobi preconditioner (`eq:Jacobi`). -/
noncomputable def jacobiPrecond (A : Matrix I I ℝ) (k : ℕ) (z : I → ℝ) : I → ℝ :=
  stationaryPrecond A.diagPart (A.diagPart - A) k z

theorem jacobiPrecond_def (A : Matrix I I ℝ) (k : ℕ) (z : I → ℝ) :
    jacobiPrecond A k z = stationaryPrecond A.diagPart (A.diagPart - A) k z := by
  rfl

@[simp]
theorem jacobiPrecond_zero (A : Matrix I I ℝ) (z : I → ℝ) :
    jacobiPrecond A 0 z = 0 := by
  rfl

theorem jacobiPrecond_one (A : Matrix I I ℝ) (z : I → ℝ) :
    jacobiPrecond A 1 z = A.diagPart⁻¹ *ᵥ z :=
  stationaryPrecond_one A.diagPart (A.diagPart - A) z

/-- Recurrence form of the $k$-step Jacobi preconditioner matching `eq:Jacobi`. -/
theorem jacobiPrecond_succ_eq_add_inv_mulVec_sub {A : Matrix I I ℝ} (hdiag : ∀ i : I, A i i ≠ 0)
    (k : ℕ) (z : I → ℝ) :
    jacobiPrecond A (k + 1) z =
      jacobiPrecond A k z + A.diagPart⁻¹ *ᵥ (z - A *ᵥ jacobiPrecond A k z) := by
  rw [jacobiPrecond_def, stationaryPrecond_succ,
    Matrix.splittingStep_eq_add_inv_mulVec_sub (Matrix.isMatrixSplitting_jacobi hdiag)]
  rfl

end StationaryJacobi

section StationaryTriangular

variable {I : Type*} [LinearOrder I] [Fintype I]

/-- $k$-step forward Gauss–Seidel preconditioner (`GS(k)`). -/
noncomputable def forwardGSPrecond (A : Matrix I I ℝ) (k : ℕ) (z : I → ℝ) : I → ℝ :=
  stationaryPrecond (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart k z

theorem forwardGSPrecond_def (A : Matrix I I ℝ) (k : ℕ) (z : I → ℝ) :
    forwardGSPrecond A k z =
      stationaryPrecond (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart k z := by
  rfl

@[simp]
theorem forwardGSPrecond_zero (A : Matrix I I ℝ) (z : I → ℝ) :
    forwardGSPrecond A 0 z = 0 := by
  rfl

theorem forwardGSPrecond_one (A : Matrix I I ℝ) (z : I → ℝ) :
    forwardGSPrecond A 1 z = (A.diagPart - A.strictLowerNegPart)⁻¹ *ᵥ z :=
  stationaryPrecond_one _ _ z

/-- Recurrence form of the $k$-step forward Gauss–Seidel preconditioner. -/
theorem forwardGSPrecond_succ_eq_add_inv_mulVec_sub {A : Matrix I I ℝ}
    (hdiag : ∀ i : I, A i i ≠ 0) (k : ℕ) (z : I → ℝ) :
    forwardGSPrecond A (k + 1) z =
      forwardGSPrecond A k z +
        (A.diagPart - A.strictLowerNegPart)⁻¹ *ᵥ (z - A *ᵥ forwardGSPrecond A k z) := by
  rw [forwardGSPrecond_def, stationaryPrecond_succ, Matrix.splittingStep_gaussSeidel hdiag]
  rfl

/-- Two-half-step Symmetric Gauss–Seidel iteration (`experiments.tex` §3.3.1):
$x^{n+1/2} = x^n + (D - L)^{-1}(b - A x^n)$,
$x^{n+1} = x^{n+1/2} + (D - U)^{-1}(b - A x^{n+1/2})$. -/
noncomputable def sgsStep (A : Matrix I I ℝ) (b x : I → ℝ) : I → ℝ :=
  let xHalf := x + (A.diagPart - A.strictLowerNegPart)⁻¹ *ᵥ (b - A *ᵥ x)
  xHalf + (A.diagPart - A.strictUpperNegPart)⁻¹ *ᵥ (b - A *ᵥ xHalf)

theorem sgsStep_def (A : Matrix I I ℝ) (b x : I → ℝ) :
    sgsStep A b x =
      let xHalf := x + (A.diagPart - A.strictLowerNegPart)⁻¹ *ᵥ (b - A *ᵥ x)
      xHalf + (A.diagPart - A.strictUpperNegPart)⁻¹ *ᵥ (b - A *ᵥ xHalf) := by
  rfl

private lemma isUnit_diagPart_sub_strictUpperNegPart {A : Matrix I I ℝ}
    (hdiag : ∀ i : I, A i i ≠ 0) : IsUnit (A.diagPart - A.strictUpperNegPart) := by
  have hLT : IsUnit (Aᵀ.diagPart - Aᵀ.strictLowerNegPart) :=
    (Matrix.isMatrixSplitting_gaussSeidel (A := Aᵀ) (fun i ↦ by simpa using hdiag i)).isUnit
  have hUeq : A.diagPart - A.strictUpperNegPart = (Aᵀ.diagPart - Aᵀ.strictLowerNegPart)ᵀ := by
    ext i j
    by_cases hij : i = j <;>
      simp [hij, eq_comm, Matrix.diagPart_def, Matrix.strictLowerNegPart_apply,
        Matrix.strictUpperNegPart_apply]
  rw [hUeq, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Aᵀ.diagPart - Aᵀ.strictLowerNegPart).isUnit_iff_isUnit_det.mp hLT

/-- Residual-preconditioning identity for the two-half-step SGS iteration:
`sgsStep A b x = x + A.symmGaussSeidelPrecond *ᵥ (b - A *ᵥ x)`. -/
theorem sgsStep_eq_add_symmGaussSeidelPrecond_mulVec_sub {A : Matrix I I ℝ}
    (hdiag : ∀ i : I, A i i ≠ 0) (b x : I → ℝ) :
    sgsStep A b x = x + A.symmGaussSeidelPrecond *ᵥ (b - A *ᵥ x) := by
  set D := A.diagPart
  set L := A.strictLowerNegPart
  set U := A.strictUpperNegPart
  have hA : A = D - L - U := Matrix.eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A
  have hdL := (D - L).isUnit_iff_isUnit_det.mp (Matrix.isMatrixSplitting_gaussSeidel hdiag).isUnit
  have hdU := (D - U).isUnit_iff_isUnit_det.mp (isUnit_diagPart_sub_strictUpperNegPart hdiag)
  have hG : A.symmGaussSeidelPrecond = (D - L)⁻¹ + (D - U)⁻¹ - (D - U)⁻¹ * A * (D - L)⁻¹ := by
    rw [Matrix.symmGaussSeidelPrecond_def]
    calc (D - U)⁻¹ * D * (D - L)⁻¹
      _ = (D - U)⁻¹ * ((D - U) + (D - L) - A) * (D - L)⁻¹ := by rw [hA]; congr 2; abel
      _ = ((D - U)⁻¹ * (D - U)) * (D - L)⁻¹ + (D - U)⁻¹ * ((D - L) * (D - L)⁻¹) -
            (D - U)⁻¹ * A * (D - L)⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
            Matrix.mul_assoc]
      _ = (D - L)⁻¹ + (D - U)⁻¹ - (D - U)⁻¹ * A * (D - L)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hdU, Matrix.mul_nonsing_inv _ hdL, Matrix.one_mul,
            Matrix.mul_one]
  set r := b - A *ᵥ x
  have hrHalf : b - A *ᵥ (x + (D - L)⁻¹ *ᵥ r) = r - A *ᵥ ((D - L)⁻¹ *ᵥ r) := by
    rw [Matrix.mulVec_add]; ext i; simp only [r, Pi.sub_apply, Pi.add_apply]; ring
  rw [sgsStep_def]
  dsimp only
  rw [show b - A *ᵥ x = r from rfl, hrHalf, hG]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Single-step SGS error propagation via `Matrix.symmGaussSeidelErrorMatrix`. -/
theorem sgsStep_sub_inv_mulVec {A : Matrix I I ℝ} (hA : IsUnit A) (hdiag : ∀ i : I, A i i ≠ 0)
    (b x : I → ℝ) :
    sgsStep A b x - A⁻¹ *ᵥ b = A.symmGaussSeidelErrorMatrix *ᵥ (x - A⁻¹ *ᵥ b) := by
  have hAb : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA),
      Matrix.one_mulVec]
  have hres : b - A *ᵥ x = -(A *ᵥ (x - A⁻¹ *ᵥ b)) := by
    rw [Matrix.mulVec_sub, hAb]; ext i; simp
  rw [sgsStep_eq_add_symmGaussSeidelPrecond_mulVec_sub hdiag, hres, Matrix.mulVec_neg,
    Matrix.symmGaussSeidelErrorMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  abel

/-- $k$-step Symmetric Gauss–Seidel preconditioner (`SGS(k)`). -/
noncomputable def sgsPrecond (A : Matrix I I ℝ) (k : ℕ) (z : I → ℝ) : I → ℝ :=
  (sgsStep A z)^[k] 0

theorem sgsPrecond_def (A : Matrix I I ℝ) (k : ℕ) (z : I → ℝ) :
    sgsPrecond A k z = (sgsStep A z)^[k] 0 := by
  rfl

@[simp]
theorem sgsPrecond_zero (A : Matrix I I ℝ) (z : I → ℝ) :
    sgsPrecond A 0 z = 0 := by
  rfl

theorem sgsPrecond_one_eq_mulVec {A : Matrix I I ℝ} (hdiag : ∀ i : I, A i i ≠ 0) (z : I → ℝ) :
    sgsPrecond A 1 z = A.symmGaussSeidelPrecond *ᵥ z := by
  rw [sgsPrecond_def, Function.iterate_one,
    sgsStep_eq_add_symmGaussSeidelPrecond_mulVec_sub hdiag]
  simp

theorem sgsPrecond_sub_inv_mulVec {A : Matrix I I ℝ} (hA : IsUnit A)
    (hdiag : ∀ i : I, A i i ≠ 0) (k : ℕ) (z : I → ℝ) :
    sgsPrecond A k z - A⁻¹ *ᵥ z = A.symmGaussSeidelErrorMatrix ^ k *ᵥ (-(A⁻¹ *ᵥ z)) := by
  induction k with
  | zero => simp [sgsPrecond_zero]
  | succ k ih =>
    rw [sgsPrecond_def, Function.iterate_succ_apply', ← sgsPrecond_def,
      sgsStep_sub_inv_mulVec hA hdiag, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Positive definiteness of the Symmetric Gauss–Seidel preconditioner for `A.PosDef`. -/
theorem posDef_symmGaussSeidelPrecond_of_posDef {A : Matrix I I ℝ} (hA : A.PosDef) :
    A.symmGaussSeidelPrecond.PosDef :=
  Matrix.posDef_symmGaussSeidelPrecond hA

/-- Positive definiteness of the inverse preconditioner `B = (A.symmGaussSeidelPrecond)⁻¹`
for `A.PosDef`, showing 1-step SGS defines an admissible PCG preconditioner. -/
theorem posDef_symmGaussSeidelPrecond_inv_of_posDef {A : Matrix I I ℝ} (hA : A.PosDef) :
    (A.symmGaussSeidelPrecond)⁻¹.PosDef :=
  (posDef_symmGaussSeidelPrecond_of_posDef hA).inv

end StationaryTriangular

/-! ### 5. Non-Vacuity Witness on `Matrix.of ![![4, -1], ![-1, 4]]` -/

section FinTwoWitness

/-- Concrete `Fin 2` non-vacuity witness jointly exercising Galerkin SPD discretization,
left preconditioning, Footnote 1 `innerB` / `CFC.sqrt` / `spectrum` / `charpoly` equivalence,
and Jacobi / forward Gauss–Seidel / Symmetric Gauss–Seidel preconditioners on
`A = Matrix.of ![![4, -1], ![-1, 4]]` and `B = Matrix.diagonal ![2, 2]`. -/
theorem exists_preconditioning_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, -1], ![-1, 4]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
    A.PosDef ∧ B.PosDef ∧ (Matrix.precondSymm A B).PosDef ∧ A.symmGaussSeidelPrecond.PosDef ∧
      (∃ a : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ,
        Matrix.galerkinStiffness a (fun i ↦ EuclideanSpace.single i 1) = A) ∧
      (∀ f u : EuclideanSpace ℝ (Fin 2),
        (B⁻¹ * A).toEuclideanLin u = B⁻¹.toEuclideanLin f ↔ A.toEuclideanLin u = f) ∧
      spectrum ℝ (B⁻¹ * A) = spectrum ℝ (Matrix.precondSymm A B) ∧
      (B⁻¹ * A).charpoly = (Matrix.precondSymm A B).charpoly ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2),
        innerB B ((B⁻¹ * A).toEuclideanLin x) y = innerB B x ((B⁻¹ * A).toEuclideanLin y) ∧
        innerB B x ((B⁻¹ * A).toEuclideanLin y) =
          ⟪(CFC.sqrt B).toEuclideanLin x,
            (Matrix.precondSymm A B).toEuclideanLin ((CFC.sqrt B).toEuclideanLin y)⟫_ℝ) ∧
      (0 < innerB B (WithLp.toLp 2 ![1, 1]) (WithLp.toLp 2 ![1, 1])) ∧
      jacobiPrecond A 1 ![1, 0] = ![1 / 4, 0] ∧
      forwardGSPrecond A 1 ![1, 0] = ![1 / 4, 1 / 16] ∧
      sgsStep A ![1, 0] 0 = ![17 / 64, 1 / 16] ∧
      A.symmGaussSeidelErrorMatrix = A.backwardGaussSeidelMatrix * A.gaussSeidelMatrix := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, -1], ![-1, 4]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
  have hA_symm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hA : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hA_symm)
      fun x hx ↦ ?_
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    have hq : star x ⬝ᵥ (A *ᵥ x) = 3 * (x 0 ^ 2 + x 1 ^ 2) + (x 0 - x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, A,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hq]
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 - x 1)]
  have hB : B.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  let a : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y ↦ 4 * x 0 * y 0 - x 0 * y 1 - x 1 * y 0 + 4 * x 1 * y 1)
      (fun x₁ x₂ y ↦ by simp only [PiLp.add_apply]; ring)
      (fun r x y ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
      (fun x y₁ y₂ ↦ by simp only [PiLp.add_apply]; ring)
      (fun r x y ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
  have hgal : Matrix.galerkinStiffness a (fun i ↦ EuclideanSpace.single i 1) = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.galerkinStiffness_apply, a, A]
  have hinnerB_pos : 0 < innerB B (WithLp.toLp 2 ![1, 1]) (WithLp.toLp 2 ![1, 1]) :=
    innerB_pos hB (fun h0 ↦ by simpa using congr_fun (congr_arg WithLp.ofLp h0) 0)
  have hD_inv : A.diagPart⁻¹ = Matrix.diagonal ![1 / 4, 1 / 4] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagPart_def, A, Matrix.mul_apply,
      Fin.sum_univ_two]
  have hJ : jacobiPrecond A 1 ![1, 0] = ![1 / 4, 0] := by
    rw [jacobiPrecond_one, hD_inv]
    ext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have hDL_inv : (A.diagPart - A.strictLowerNegPart)⁻¹ =
      Matrix.of ![![1 / 4, 0], ![1 / 16, 1 / 4]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagPart_def, Matrix.strictLowerNegPart_apply, A, Matrix.mul_apply,
        Fin.sum_univ_two]; norm_num
  have hGS : forwardGSPrecond A 1 ![1, 0] = ![1 / 4, 1 / 16] := by
    rw [forwardGSPrecond_one, hDL_inv]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hDU_inv : (A.diagPart - A.strictUpperNegPart)⁻¹ =
      Matrix.of ![![1 / 4, 1 / 16], ![0, 1 / 4]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagPart_def, Matrix.strictUpperNegPart_apply, A, Matrix.mul_apply,
        Fin.sum_univ_two]; norm_num
  have hSGS : sgsStep A ![1, 0] 0 = ![17 / 64, 1 / 16] := by
    rw [sgsStep_def]
    simp only [Matrix.mulVec_zero, sub_zero, zero_add, hDL_inv, hDU_inv]
    ext i
    fin_cases i <;> simp [A, dotProduct, Fin.sum_univ_two] <;> norm_num
  exact ⟨hA, hB, hA.precondSymm hB, posDef_symmGaussSeidelPrecond_of_posDef hA, ⟨a, hgal⟩,
    fun f u ↦ Matrix.leftPrecond_toEuclideanLin_eq_iff hB.isUnit f u,
    spectrum_inv_mul_eq_precondSymm A hB, charpoly_inv_mul_eq_precondSymm A hB,
    fun x y ↦ ⟨innerB_inv_mul_selfAdjoint hA_symm hB x y,
      innerB_inv_mul_eq_inner_precondSymm A hB x y⟩,
    hinnerB_pos, hJ, hGS, hSGS,
    Matrix.symmGaussSeidelErrorMatrix_eq_mul (fun i ↦ by fin_cases i <;> norm_num [A])⟩

end FinTwoWitness

end Papers.arxiv_2402_05598
