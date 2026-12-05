module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marien Chenaud, Frédéric Magoulès, José
   Alves, "Physics-Informed Graph-Mesh Networks for PDEs: A hybrid approach for complex
   problems", arXiv:2410.02819v1, https://arxiv.org/abs/2410.02819v1, DOI:
   https://doi.org/10.1016/j.advengsoft.2024.103758. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen

/-!
# Variational Lagrangian Formulation and Hybrid Cost Functional for Physics-Informed PDEs

This module formalizes the constrained variational energy, boundary-multiplier Lagrangian,
saddle-point optimality characterization, and hybrid physics-plus-data training cost introduced in
Section 3.3 of Chenaud, Magoulès, and Alves, *Physics-Informed Graph-Mesh Networks for PDEs:
A hybrid approach for complex problems* (`arXiv:2410.02819v1`).

1. **General Saddle-Point Predicates & Constrained Minimization**:
   `IsLagrangianSaddlePointOn`, `IsLagrangianSaddlePoint`, `obj_le_of_isLagrangianSaddlePointOn`.
2. **Classical Smooth-Domain Dirichlet Energy, Boundary Lagrangian & $L^1$ Data Error**:
   `dirichletEnergyIntegral`, `dirichletBoundaryLagrangian`, `pureDirichletLagrangian`, and
   `maeDataIntegral` (bridged to `MeasureTheory.eLpNorm` at exponent $1$), exact directional
   derivatives via `TauCeti.PDE.greenFirstIdentity`, the quadratic excess identity
   `dirichletBoundaryLagrangian_sub_eq_energy_diff` at
   $\lambda^*(x) = 2\langle \nabla u^*(x), \nabla\rho(x)\rangle$, global saddle-point optimality
   `isLagrangianSaddlePointOn_dirichletBoundaryLagrangian`, and Thomson--Dirichlet minimization
   `dirichletEnergyIntegral_le_of_eqOn_boundary`.
3. **Polyhedral & Box Boundary Lagrangian Companion**:
   `polyhedronBoundaryLagrangian` on `TauCeti.openPolyhedron`, proving the facet-indexed quadratic
   excess identity `polyhedronBoundaryLagrangian_sub_eq_energy_diff`
   ($\lambda^*_i(x) = -2\langle \nabla u^*(x), \nu_i\rangle$), saddle-point optimality
   `isLagrangianSaddlePointOn_polyhedronBoundaryLagrangian`, and polyhedral Thomson--Dirichlet
   minimization `dirichletEnergyIntegral_openPolyhedron_le_of_eqOn_facets`.
4. **Hilbert--Sobolev Operator-Norm Formulation & Hybrid Cost**:
   `abstractBoundaryLagrangian`, exact Fréchet derivatives `lagrangianPrimalDeriv` and
   `lagrangianDualDeriv` (`HasFDerivAt`, Riesz norm isometry `norm_lagrangianDualDeriv`, and
   saddle-point equivalence `isLagrangianSaddlePoint_abstractBoundaryLagrangian_iff`), concrete
   $W^{1,2}(\Omega)$ specializations `sobolevMAEDataLoss` and `sobolevHybridCost` with exact
   zero-cost characterization `sobolevHybridCost_eq_zero_iff`, and unique weak mixed-Dirichlet
   solvability (`existsUnique_weakMixedDirichlet_quot` and
   `existsUnique_weakMixedDirichlet_of_trace_eq`).
5. **Non-Vacuity Witnesses**:
   2D/3D mixed-boundary electrostatic witnesses on `(0, 1)^d` and the 2D unit disk.

## Main declarations

* `IsLagrangianSaddlePointOn`, `IsLagrangianSaddlePoint`,
  `Papers.arxiv_2410_02819.obj_le_of_isLagrangianSaddlePointOn`.
* `dirichletEnergyIntegral`, `dirichletBoundaryLagrangian`,
  `Papers.arxiv_2410_02819.pureDirichletLagrangian`, `Papers.arxiv_2410_02819.maeDataIntegral`,
  `Papers.arxiv_2410_02819.maeDataIntegral_eq_toReal_eLpNorm`.
* `Papers.arxiv_2410_02819.hasDerivAt_dirichletBoundaryLagrangian_left`,
  `Papers.arxiv_2410_02819.hasDerivAt_dirichletBoundaryLagrangian_right`,
  `Papers.arxiv_2410_02819.dirichletBoundaryLagrangian_sub_eq_energy_diff`,
  `Papers.arxiv_2410_02819.isLagrangianSaddlePointOn_dirichletBoundaryLagrangian`,
  `Papers.arxiv_2410_02819.dirichletEnergyIntegral_le_of_eqOn_boundary`.
* `Papers.arxiv_2410_02819.polyhedronBoundaryLagrangian`,
  `Papers.arxiv_2410_02819.polyhedronBoundaryLagrangian_sub_eq_energy_diff`,
  `Papers.arxiv_2410_02819.isLagrangianSaddlePointOn_polyhedronBoundaryLagrangian`,
  `Papers.arxiv_2410_02819.dirichletEnergyIntegral_openPolyhedron_le_of_eqOn_facets`.
* `abstractBoundaryLagrangian`, `lagrangianPrimalDeriv`,
  `lagrangianDualDeriv`, `hasFDerivAt_abstractBoundaryLagrangian_left`,
  `Papers.arxiv_2410_02819.hasFDerivAt_abstractBoundaryLagrangian_right`,
  `Papers.arxiv_2410_02819.norm_lagrangianDualDeriv`,
  `Papers.arxiv_2410_02819.isLagrangianSaddlePoint_abstractBoundaryLagrangian_iff`.
* `sobolevMAEDataLoss`, `sobolevMAEDataLoss_eq_zero_iff`,
  `Papers.arxiv_2410_02819.sobolevHybridCost`, `Papers.arxiv_2410_02819.sobolevHybridCost_nonneg`,
  `Papers.arxiv_2410_02819.sobolevHybridCost_eq_zero_iff`,
  `Papers.arxiv_2410_02819.existsUnique_weakMixedDirichlet_quot`,
  `Papers.arxiv_2410_02819.existsUnique_weakMixedDirichlet_of_trace_eq`.

## Source correspondence

In `paper.tex`, Section 3.3 (`\label{subsec:loss}`, lines 333--363):

* Eq. (8) (lines 340--343, boundary-constrained Lagrangian):
  `dirichletBoundaryLagrangian`, `pureDirichletLagrangian`,
  `pureDirichletLagrangian_eq`, `polyhedronBoundaryLagrangian`,
  `Papers.arxiv_2410_02819.abstractBoundaryLagrangian`.
* Eq. (9) (lines 347--349, electrostatic Dirichlet energy functional):
  `Papers.arxiv_2410_02819.dirichletEnergyIntegral`, `TauCeti.PDE.dirichletEnergyForm`.
* Saddle-point optimality condition (line 351) and mixed electrostatic PDE (`\label{eq:staticPb2d}`,
  `\label{eq:staticPb}`):
  `IsLagrangianSaddlePointOn`, `IsLagrangianSaddlePoint`,
  `Papers.arxiv_2410_02819.dirichletBoundaryLagrangian_sub_eq_energy_diff`,
  `Papers.arxiv_2410_02819.isLagrangianSaddlePointOn_dirichletBoundaryLagrangian`,
  `Papers.arxiv_2410_02819.polyhedronBoundaryLagrangian_sub_eq_energy_diff`,
  `Papers.arxiv_2410_02819.isLagrangianSaddlePointOn_polyhedronBoundaryLagrangian`,
  `Papers.arxiv_2410_02819.isLagrangianSaddlePoint_abstractBoundaryLagrangian_iff`,
  `Papers.arxiv_2410_02819.existsUnique_weakMixedDirichlet_quot`,
  `Papers.arxiv_2410_02819.existsUnique_weakMixedDirichlet_of_trace_eq`.
* Eqs. (10)--(11) (lines 353--360, hybrid derivative-norm plus $L^1$ data cost):
  `maeDataIntegral`, `maeDataIntegral_eq_toReal_eLpNorm`,
  `Papers.arxiv_2410_02819.lagrangianPrimalDeriv`, `Papers.arxiv_2410_02819.lagrangianDualDeriv`,
  `Papers.arxiv_2410_02819.sobolevMAEDataLoss`, `Papers.arxiv_2410_02819.sobolevHybridCost`,
  `sobolevHybridCost_nonneg`, `sobolevHybridCost_eq_zero_iff`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2410_02819

/-! ### Section 1: General Saddle-Point Predicates and Constrained Optimality -/

section SaddlePoint

variable {U Λ : Type*}

/-- `(uStar, lamStar)` is a Lagrangian saddle point of `L : U → Λ → ℝ` on `AU × AΛ` when `lamStar`
maximizes `lam ↦ L uStar lam` over `AΛ` and `uStar` minimizes `u ↦ L u lamStar` over `AU`. -/
def IsLagrangianSaddlePointOn (AU : Set U) (AΛ : Set Λ) (L : U → Λ → ℝ)
    (uStar : U) (lamStar : Λ) : Prop :=
  (∀ lam ∈ AΛ, L uStar lam ≤ L uStar lamStar) ∧ (∀ u ∈ AU, L uStar lamStar ≤ L u lamStar)

/-- Definitional unfolding of `IsLagrangianSaddlePointOn`. -/
theorem isLagrangianSaddlePointOn_def (AU : Set U) (AΛ : Set Λ) (L : U → Λ → ℝ)
    (uStar : U) (lamStar : Λ) :
    IsLagrangianSaddlePointOn AU AΛ L uStar lamStar =
      ((∀ lam ∈ AΛ, L uStar lam ≤ L uStar lamStar) ∧
        (∀ u ∈ AU, L uStar lamStar ≤ L u lamStar)) := rfl

@[simp, grind =]
theorem isLagrangianSaddlePointOn_iff {AU : Set U} {AΛ : Set Λ} {L : U → Λ → ℝ}
    {uStar : U} {lamStar : Λ} :
    IsLagrangianSaddlePointOn AU AΛ L uStar lamStar ↔
      (∀ lam ∈ AΛ, L uStar lam ≤ L uStar lamStar) ∧
        (∀ u ∈ AU, L uStar lamStar ≤ L u lamStar) := Iff.rfl

/-- Global Lagrangian saddle point of `L : U → Λ → ℝ` over all `(u, lam) : U × Λ`. -/
def IsLagrangianSaddlePoint (L : U → Λ → ℝ) (uStar : U) (lamStar : Λ) : Prop :=
  (∀ lam : Λ, L uStar lam ≤ L uStar lamStar) ∧ (∀ u : U, L uStar lamStar ≤ L u lamStar)

/-- Definitional unfolding of `IsLagrangianSaddlePoint`. -/
theorem isLagrangianSaddlePoint_def (L : U → Λ → ℝ) (uStar : U) (lamStar : Λ) :
    IsLagrangianSaddlePoint L uStar lamStar =
      ((∀ lam : Λ, L uStar lam ≤ L uStar lamStar) ∧
        (∀ u : U, L uStar lamStar ≤ L u lamStar)) := rfl

@[simp, grind =]
theorem isLagrangianSaddlePoint_iff {L : U → Λ → ℝ} {uStar : U} {lamStar : Λ} :
    IsLagrangianSaddlePoint L uStar lamStar ↔
      (∀ lam : Λ, L uStar lam ≤ L uStar lamStar) ∧
        (∀ u : U, L uStar lamStar ≤ L u lamStar) := Iff.rfl

/-- `IsLagrangianSaddlePointOn` on `univ × univ` coincides with `IsLagrangianSaddlePoint`. -/
theorem isLagrangianSaddlePointOn_univ_iff {L : U → Λ → ℝ} {uStar : U} {lamStar : Λ} :
    IsLagrangianSaddlePointOn univ univ L uStar lamStar ↔
      IsLagrangianSaddlePoint L uStar lamStar := by simp

/-- Restricting the primal and dual subsets preserves `IsLagrangianSaddlePointOn`. -/
theorem IsLagrangianSaddlePointOn.mono {AU AU' : Set U} {AΛ AΛ' : Set Λ} {L : U → Λ → ℝ}
    {uStar : U} {lamStar : Λ} (h : IsLagrangianSaddlePointOn AU AΛ L uStar lamStar)
    (hU : AU' ⊆ AU) (hΛ : AΛ' ⊆ AΛ) :
    IsLagrangianSaddlePointOn AU' AΛ' L uStar lamStar :=
  ⟨fun lam hlam ↦ h.1 lam (hΛ hlam), fun u hu ↦ h.2 u (hU hu)⟩

/-- Sufficiency of a Lagrangian saddle point for constrained minimization: if `(uStar, lamStar)` is
a saddle point of `fun u lam ↦ E u + B u lam` on `AU × AΛ`, `0 ≤ B uStar lamStar`, and a feasible
candidate `u ∈ AU` satisfies `B u lamStar ≤ 0`, then `E uStar ≤ E u`. -/
theorem obj_le_of_isLagrangianSaddlePointOn {AU : Set U} {AΛ : Set Λ}
    {E : U → ℝ} {B : U → Λ → ℝ} {uStar u : U} {lamStar : Λ}
    (hs : IsLagrangianSaddlePointOn AU AΛ (fun w lam ↦ E w + B w lam) uStar lamStar)
    (hB_star : 0 ≤ B uStar lamStar) (hu : u ∈ AU) (hB_u : B u lamStar ≤ 0) :
    E uStar ≤ E u := by
  have hmin := hs.2 u hu
  dsimp only at hmin
  linarith

end SaddlePoint

/-! ### Section 2: Classical Euclidean Dirichlet Energy, Boundary Lagrangian & `L¹` MAE Loss -/

section ClassicalDefs

variable {n : ℕ}

/-- Electrostatic Dirichlet energy integral `∫ x in Ω, ‖gradient u x‖ ^ 2` on `Ω ⊆ ℝⁿ`. -/
def dirichletEnergyIntegral (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x in Ω, ‖gradient u x‖ ^ 2

/-- Definitional unfolding of `dirichletEnergyIntegral`. -/
theorem dirichletEnergyIntegral_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    dirichletEnergyIntegral Ω u = ∫ x in Ω, ‖gradient u x‖ ^ 2 := rfl

/-- Nonnegativity of the Dirichlet energy integral `0 ≤ dirichletEnergyIntegral Ω u`. -/
theorem dirichletEnergyIntegral_nonneg (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ dirichletEnergyIntegral Ω u :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[simp, grind =]
theorem dirichletEnergyIntegral_zero (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    dirichletEnergyIntegral Ω 0 = 0 := by
  rw [dirichletEnergyIntegral_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
  have hg : gradient (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun _ ↦ (0 : ℝ)) x) = 0; simp
  rw [hg, norm_zero, sq, mul_zero]

/-- Constant scalar fields have zero Dirichlet energy integral on any `Ω ⊆ ℝⁿ`. -/
theorem dirichletEnergyIntegral_const (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ) :
    dirichletEnergyIntegral Ω (fun _ ↦ c) = 0 := by
  rw [dirichletEnergyIntegral_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
  rw [HasGradientAt.gradient (hasGradientAt_const x c), norm_zero, sq, mul_zero]

/-- Symmetry of `dirichletEnergyIntegral` under negation. -/
theorem dirichletEnergyIntegral_neg (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    dirichletEnergyIntegral Ω (-u) = dirichletEnergyIntegral Ω u := by
  rw [dirichletEnergyIntegral_def, dirichletEnergyIntegral_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hg : gradient (-u) x = -gradient u x := by
    by_cases hd : DifferentiableAt ℝ u x
    · have hf : HasFDerivAt (-u) (InnerProductSpace.toDual ℝ _ (-gradient u x)) x := by
        simpa [map_neg] using (hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt).neg
      exact HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr hf)
    · have hd' : ¬ DifferentiableAt ℝ (-u) x := fun h ↦ hd (by simpa using h.neg)
      simp [gradient, fderiv_zero_of_not_differentiableAt hd,
        fderiv_zero_of_not_differentiableAt hd']
  rw [hg, norm_neg]

/-- Boundary-constrained Dirichlet Lagrangian on `Ω ⊆ ℝⁿ` with Dirichlet boundary portion `Γ_D`:
`dirichletEnergyIntegral Ω u + ∫ x in Γ_D, lam x * (u x - u_D x) ∂(surfaceMeasure Ω)`. -/
def dirichletBoundaryLagrangian (Ω Γ_D : Set (EuclideanSpace ℝ (Fin n)))
    (u_D u lam : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  dirichletEnergyIntegral Ω u +
    ∫ x in Γ_D, lam x * (u x - u_D x) ∂(TauCeti.PDE.surfaceMeasure Ω)

/-- Definitional unfolding of `dirichletBoundaryLagrangian`. -/
theorem dirichletBoundaryLagrangian_def (Ω Γ_D : Set (EuclideanSpace ℝ (Fin n)))
    (u_D u lam : EuclideanSpace ℝ (Fin n) → ℝ) :
    dirichletBoundaryLagrangian Ω Γ_D u_D u lam =
      dirichletEnergyIntegral Ω u +
        ∫ x in Γ_D, lam x * (u x - u_D x) ∂(TauCeti.PDE.surfaceMeasure Ω) := rfl

/-- When `u` matches `u_D` on `Γ_D`, the boundary integral vanishes for every multiplier `lam`. -/
theorem dirichletBoundaryLagrangian_eq_energy_of_eqOn_boundary
    {Ω Γ_D : Set (EuclideanSpace ℝ (Fin n))} {u_D u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbc : ∀ x ∈ Γ_D, u x = u_D x) (lam : EuclideanSpace ℝ (Fin n) → ℝ) :
    dirichletBoundaryLagrangian Ω Γ_D u_D u lam = dirichletEnergyIntegral Ω u := by
  rw [dirichletBoundaryLagrangian_def,
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hbc x hx, sub_self, mul_zero],
    add_zero]

/-- Pure-Dirichlet boundary Lagrangian `dirichletBoundaryLagrangian Ω (frontier Ω) u_D u lam`. -/
def pureDirichletLagrangian (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u_D u lam : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  dirichletBoundaryLagrangian Ω (frontier Ω) u_D u lam

/-- Definitional unfolding of `pureDirichletLagrangian`. -/
theorem pureDirichletLagrangian_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u_D u lam : EuclideanSpace ℝ (Fin n) → ℝ) :
    pureDirichletLagrangian Ω u_D u lam =
      dirichletBoundaryLagrangian Ω (frontier Ω) u_D u lam := rfl

/-- Full-boundary integral representation of `pureDirichletLagrangian` over
`TauCeti.PDE.surfaceMeasure Ω`. -/
theorem pureDirichletLagrangian_eq (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u_D u lam : EuclideanSpace ℝ (Fin n) → ℝ) :
    pureDirichletLagrangian Ω u_D u lam =
      dirichletEnergyIntegral Ω u +
        ∫ x, lam x * (u x - u_D x) ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  rw [pureDirichletLagrangian_def, dirichletBoundaryLagrangian_def,
    Measure.restrict_eq_self_of_ae_mem (TauCeti.PDE.ae_surfaceMeasure_frontier Ω)]

/-- Mean absolute error (`L¹`) data loss integral `∫ x in Ω, ‖u x - uTheta x‖` on `Ω ⊆ ℝⁿ`. -/
def maeDataIntegral (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u uTheta : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x in Ω, ‖u x - uTheta x‖

/-- Definitional unfolding of `maeDataIntegral`. -/
theorem maeDataIntegral_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u uTheta : EuclideanSpace ℝ (Fin n) → ℝ) :
    maeDataIntegral Ω u uTheta = ∫ x in Ω, ‖u x - uTheta x‖ := rfl

/-- Nonnegativity of `maeDataIntegral`. -/
theorem maeDataIntegral_nonneg (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u uTheta : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ maeDataIntegral Ω u uTheta :=
  integral_nonneg fun _ ↦ norm_nonneg _

@[simp, grind =]
theorem maeDataIntegral_self (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    maeDataIntegral Ω u u = 0 := by simp [maeDataIntegral_def]

/-- Symmetry of `maeDataIntegral` in its two field arguments. -/
theorem maeDataIntegral_comm (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u uTheta : EuclideanSpace ℝ (Fin n) → ℝ) :
    maeDataIntegral Ω u uTheta = maeDataIntegral Ω uTheta u := by
  simp_rw [maeDataIntegral_def, norm_sub_rev]

/-- When `u - uTheta` is integrable on `Ω`, `maeDataIntegral Ω u uTheta` equals
`(MeasureTheory.eLpNorm (u - uTheta) 1 (MeasureTheory.volume.restrict Ω)).toReal`. -/
theorem maeDataIntegral_eq_toReal_eLpNorm {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u uTheta : EuclideanSpace ℝ (Fin n) → ℝ} (hint : IntegrableOn (u - uTheta) Ω) :
    maeDataIntegral Ω u uTheta =
      (MeasureTheory.eLpNorm (u - uTheta) 1 (MeasureTheory.volume.restrict Ω)).toReal := by
  rw [maeDataIntegral_def]
  change (∫ x, ‖(u - uTheta) x‖ ∂(volume.restrict Ω)) = _
  rw [integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]

/-- Under `IntegrableOn (u - uTheta) Ω`, `maeDataIntegral Ω u uTheta = 0` holds iff `u =ᵐ uTheta`
on `Ω`. -/
theorem maeDataIntegral_eq_zero_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u uTheta : EuclideanSpace ℝ (Fin n) → ℝ} (hint : IntegrableOn (u - uTheta) Ω) :
    maeDataIntegral Ω u uTheta = 0 ↔ u =ᵐ[volume.restrict Ω] uTheta := by
  have hint' : IntegrableOn (fun x ↦ ‖u x - uTheta x‖) Ω := hint.norm
  rw [maeDataIntegral_def, integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hint']
  refine ⟨fun h ↦ h.mono fun x hx ↦ sub_eq_zero.mp (norm_eq_zero.mp hx),
    fun h ↦ h.mono fun x hx ↦ ?_⟩
  dsimp only [Pi.zero_apply]
  rw [hx, sub_self, norm_zero]

end ClassicalDefs

/-! ### Section 3: Smooth Bounded Domain Green Variations and Saddle-Point Theorems -/

section SmoothDomainSaddlePoint

variable {n : ℕ}

private theorem continuous_gradient_of_contDiff {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) : Continuous (gradient u) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    (hu.continuous_fderiv one_ne_zero)

private theorem integrable_surfaceMeasure_of_continuous (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    Integrable f (TauCeti.PDE.surfaceMeasure Ω) := by
  have := TauCeti.PDE.isFiniteMeasure_surfaceMeasure hn hΩ
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨C, hC⟩ := hfr_cpt.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
  exact hC x hx

private theorem gradient_add_smul {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (u + t • v) x = gradient u x + t • gradient v x := by
  have hfu := hasGradientAt_iff_hasFDerivAt.mp (hu.differentiable one_ne_zero x).hasGradientAt
  have hfv := hasGradientAt_iff_hasFDerivAt.mp (hv.differentiable one_ne_zero x).hasGradientAt
  have hf : HasFDerivAt (u + t • v)
      (InnerProductSpace.toDual ℝ _ (gradient u x + t • gradient v x)) x := by
    refine (hfu.add (hfv.const_smul t)).congr_fderiv ?_
    ext w; simp [map_add, map_smul]
  exact HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr hf)

private theorem dirichletEnergyIntegral_add_smul_of_isBounded
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hbdd : IsBounded Ω)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (t : ℝ) :
    dirichletEnergyIntegral Ω (u + t • v) =
      dirichletEnergyIntegral Ω u +
        t * (2 * ∫ x in Ω, ⟪gradient u x, gradient v x⟫_ℝ) +
        t ^ 2 * dirichletEnergyIntegral Ω v := by
  have hgu : Continuous (gradient u) := continuous_gradient_of_contDiff hu
  have hgv : Continuous (gradient v) := continuous_gradient_of_contDiff hv
  have hint_on : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, Continuous f → IntegrableOn f Ω :=
    fun hf ↦ (hf.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hi1 : IntegrableOn (fun x ↦ ‖gradient u x‖ ^ 2) Ω := hint_on (hgu.norm.pow 2)
  have hi2 : IntegrableOn (fun x ↦ t * (2 * ⟪gradient u x, gradient v x⟫_ℝ)) Ω :=
    hint_on (continuous_const.mul (continuous_const.mul (hgu.inner hgv)))
  have hi12 : IntegrableOn
      (fun x ↦ ‖gradient u x‖ ^ 2 + t * (2 * ⟪gradient u x, gradient v x⟫_ℝ)) Ω :=
    hi1.add hi2
  have hi3 : IntegrableOn (fun x ↦ t ^ 2 * ‖gradient v x‖ ^ 2) Ω :=
    hint_on (continuous_const.mul (hgv.norm.pow 2))
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖gradient (u + t • v) x‖ ^ 2 =
        (‖gradient u x‖ ^ 2 + t * (2 * ⟪gradient u x, gradient v x⟫_ℝ)) +
          t ^ 2 * ‖gradient v x‖ ^ 2 := fun x ↦ by
    rw [gradient_add_smul hu hv t x, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      real_inner_smul_right]
    nlinarith [sq_abs t]
  rw [dirichletEnergyIntegral_def, dirichletEnergyIntegral_def, dirichletEnergyIntegral_def]
  simp_rw [hpt]
  rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
    integral_const_mul, integral_const_mul]

private theorem integral_surfaceMeasure_split_frontier_sdiff (hn : 2 ≤ n)
    {Ω Γ_D : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΓ : MeasurableSet Γ_D) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(TauCeti.PDE.surfaceMeasure Ω) =
      (∫ x in Γ_D, f x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        ∫ x in frontier Ω \ Γ_D, f x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  have hint := integrable_surfaceMeasure_of_continuous hn hΩ hf
  rw [← integral_add_compl hΓ hint]
  congr 1
  have hres : (TauCeti.PDE.surfaceMeasure Ω).restrict Γ_Dᶜ =
      (TauCeti.PDE.surfaceMeasure Ω).restrict (frontier Ω \ Γ_D) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
    refine measure_congr ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxfr
    exact ⟨fun ⟨hxs, hxnot⟩ ↦ ⟨hxs, hxfr, hxnot⟩, fun ⟨hxs, _, hxnot⟩ ↦ ⟨hxs, hxnot⟩⟩
  rw [hres]

private theorem hasDerivAt_quad_zero (A B C : ℝ) :
    HasDerivAt (fun t : ℝ ↦ A + t * B + t ^ 2 * C) B 0 := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ A + t * B) (0 + 1 * B) 0 :=
    (hasDerivAt_const (0 : ℝ) A).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const B)
  have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * C) (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * C) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const C
  refine (hd1.fun_add hd2).congr_deriv ?_
  ring

/-- Weak directional derivative of `dirichletBoundaryLagrangian` with respect to the primal field
`u` in direction `v` at `t = 0` on a smooth bounded domain (`2 ≤ n`). -/
theorem hasDerivAt_dirichletBoundaryLagrangian_weak_left (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (Γ_D : Set (EuclideanSpace ℝ (Fin n))) {u_D u v lam : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_D : Continuous u_D) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hlam : Continuous lam) :
    HasDerivAt (fun t : ℝ ↦ dirichletBoundaryLagrangian Ω Γ_D u_D (u + t • v) lam)
      (2 * (∫ x in Ω, ⟪gradient u x, gradient v x⟫_ℝ) +
        ∫ x in Γ_D, lam x * v x ∂(TauCeti.PDE.surfaceMeasure Ω)) 0 := by
  have hb0 : IntegrableOn (fun x ↦ lam x * (u x - u_D x)) Γ_D (TauCeti.PDE.surfaceMeasure Ω) :=
    (integrable_surfaceMeasure_of_continuous hn hΩ
      (hlam.mul (hu.continuous.sub hu_D))).integrableOn
  have hb1 : IntegrableOn (fun x ↦ lam x * v x) Γ_D (TauCeti.PDE.surfaceMeasure Ω) :=
    (integrable_surfaceMeasure_of_continuous hn hΩ (hlam.mul hv.continuous)).integrableOn
  have hfun : (fun t : ℝ ↦ dirichletBoundaryLagrangian Ω Γ_D u_D (u + t • v) lam) =
      fun t : ℝ ↦
        dirichletBoundaryLagrangian Ω Γ_D u_D u lam +
          t * (2 * (∫ x in Ω, ⟪gradient u x, gradient v x⟫_ℝ) +
            ∫ x in Γ_D, lam x * v x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
          t ^ 2 * dirichletEnergyIntegral Ω v := by
    ext t
    have hbd_pt : (fun x ↦ lam x * ((u + t • v) x - u_D x)) =
        fun x ↦ lam x * (u x - u_D x) + t * (lam x * v x) := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [dirichletBoundaryLagrangian_def, dirichletBoundaryLagrangian_def,
      dirichletEnergyIntegral_add_smul_of_isBounded hΩ.isBounded hu hv t, hbd_pt,
      integral_add hb0 (hb1.const_mul t), integral_const_mul]
    ring
  rw [hfun]
  exact hasDerivAt_quad_zero _ _ _

/-- Exact Green directional derivative of `dirichletBoundaryLagrangian` with respect to `u` in
direction `v` on a smooth bounded domain (`2 ≤ n`) with global defining function `ρ` (`∇ρ` is the
inward unit normal on `frontier Ω`): decomposes into interior Laplacian, Dirichlet multiplier
mismatch on `Γ_D`, and Neumann flux on `frontier Ω \ Γ_D`. -/
theorem hasDerivAt_dirichletBoundaryLagrangian_left (hn : 2 ≤ n)
    {Ω Γ_D : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (hΓ : MeasurableSet Γ_D) {u_D u v lam : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_D : Continuous u_D) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hlam : Continuous lam) :
    HasDerivAt (fun t : ℝ ↦ dirichletBoundaryLagrangian Ω Γ_D u_D (u + t • v) lam)
      (-2 * (∫ x in Ω, Laplacian.laplacian u x * v x) +
        (∫ x in Γ_D, (lam x - 2 * ⟪gradient u x, gradient ρ x⟫_ℝ) * v x
          ∂(TauCeti.PDE.surfaceMeasure Ω)) -
        2 * ∫ x in frontier Ω \ Γ_D, ⟪gradient u x, gradient ρ x⟫_ℝ * v x
          ∂(TauCeti.PDE.surfaceMeasure Ω)) 0 := by
  have hwk := hasDerivAt_dirichletBoundaryLagrangian_weak_left hn hΩ Γ_D hu_D
    (hu.of_le one_le_two) hv hlam
  have hgreen := TauCeti.PDE.greenFirstIdentity hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu hv
  have hgu_cont : Continuous (gradient u) := continuous_gradient_of_contDiff (hu.of_le one_le_two)
  have hgρ_cont : Continuous (gradient ρ) :=
    continuous_gradient_of_contDiff (hρ_cd.of_le (by simp))
  have hflux_cont : Continuous (fun x ↦ v x * ⟪gradient u x, gradient ρ x⟫_ℝ) :=
    hv.continuous.mul (hgu_cont.inner hgρ_cont)
  have hsplit := integral_surfaceMeasure_split_frontier_sdiff hn hΩ hΓ hflux_cont
  have hD_int1 : IntegrableOn (fun x ↦ lam x * v x) Γ_D (TauCeti.PDE.surfaceMeasure Ω) :=
    (integrable_surfaceMeasure_of_continuous hn hΩ (hlam.mul hv.continuous)).integrableOn
  have hD_int2 : IntegrableOn (fun x ↦ 2 * (v x * ⟪gradient u x, gradient ρ x⟫_ℝ)) Γ_D
      (TauCeti.PDE.surfaceMeasure Ω) :=
    (integrable_surfaceMeasure_of_continuous hn hΩ
      (continuous_const.mul hflux_cont)).integrableOn
  have hD_comb : (∫ x in Γ_D, lam x * v x ∂(TauCeti.PDE.surfaceMeasure Ω)) -
      2 * (∫ x in Γ_D, v x * ⟪gradient u x, gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      ∫ x in Γ_D, (lam x - 2 * ⟪gradient u x, gradient ρ x⟫_ℝ) * v x
        ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    rw [← integral_const_mul, ← integral_sub hD_int1 hD_int2]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)
  have hN_comm : (∫ x in frontier Ω \ Γ_D, v x * ⟪gradient u x, gradient ρ x⟫_ℝ
      ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      ∫ x in frontier Ω \ Γ_D, ⟪gradient u x, gradient ρ x⟫_ℝ * v x
        ∂(TauCeti.PDE.surfaceMeasure Ω) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  refine hwk.congr_deriv ?_
  linarith [hgreen, hsplit, hD_comb, hN_comm]

/-- Exact directional derivative of `dirichletBoundaryLagrangian` with respect to the boundary
multiplier `lam` in direction `μ` at `t = 0` on a smooth bounded domain (`2 ≤ n`). -/
theorem hasDerivAt_dirichletBoundaryLagrangian_right (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (Γ_D : Set (EuclideanSpace ℝ (Fin n))) {u_D u lam μ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_D : Continuous u_D) (hu : Continuous u) (hlam : Continuous lam) (hμ : Continuous μ) :
    HasDerivAt (fun t : ℝ ↦ dirichletBoundaryLagrangian Ω Γ_D u_D u (lam + t • μ))
      (∫ x in Γ_D, μ x * (u x - u_D x) ∂(TauCeti.PDE.surfaceMeasure Ω)) 0 := by
  have hb0 : IntegrableOn (fun x ↦ lam x * (u x - u_D x)) Γ_D (TauCeti.PDE.surfaceMeasure Ω) :=
    (integrable_surfaceMeasure_of_continuous hn hΩ (hlam.mul (hu.sub hu_D))).integrableOn
  have hb1 : IntegrableOn (fun x ↦ μ x * (u x - u_D x)) Γ_D (TauCeti.PDE.surfaceMeasure Ω) :=
    (integrable_surfaceMeasure_of_continuous hn hΩ (hμ.mul (hu.sub hu_D))).integrableOn
  have hfun : (fun t : ℝ ↦ dirichletBoundaryLagrangian Ω Γ_D u_D u (lam + t • μ)) =
      fun t : ℝ ↦ dirichletBoundaryLagrangian Ω Γ_D u_D u lam +
        t * (∫ x in Γ_D, μ x * (u x - u_D x) ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        t ^ 2 * 0 := by
    ext t
    have hpt : (fun x ↦ (lam + t • μ) x * (u x - u_D x)) =
        fun x ↦ lam x * (u x - u_D x) + t * (μ x * (u x - u_D x)) := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [dirichletBoundaryLagrangian_def, dirichletBoundaryLagrangian_def, hpt,
      integral_add hb0 (hb1.const_mul t), integral_const_mul]
    ring
  rw [hfun]
  exact hasDerivAt_quad_zero _ _ _

/-- **Quadratic Excess Identity on Smooth Bounded Domains**: if `uStar ∈ C²(ℝⁿ)` is harmonic on
`Ω`, equals `u_D` on `Γ_D`, and has vanishing normal derivative on `frontier Ω \ Γ_D`, then with
exact multiplier `lamStar x := 2 * ⟪gradient uStar x, gradient ρ x⟫_ℝ`, EVERY `u ∈ C¹(ℝⁿ)`
(without assuming any boundary condition on `u`) satisfies
`L(u, lamStar) - L(uStar, lamStar) = dirichletEnergyIntegral Ω (u - uStar)`. -/
theorem dirichletBoundaryLagrangian_sub_eq_energy_diff (hn : 2 ≤ n)
    {Ω Γ_D : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (hΓ : MeasurableSet Γ_D) {u_D uStar u : EuclideanSpace ℝ (Fin n) → ℝ}
    (huStar : ContDiff ℝ 2 uStar)
    (hlap : ∀ x ∈ Ω, Laplacian.laplacian uStar x = 0)
    (hbc_D : ∀ x ∈ Γ_D, uStar x = u_D x)
    (hbc_N : ∀ x ∈ frontier Ω \ Γ_D, ⟪gradient uStar x, gradient ρ x⟫_ℝ = 0)
    (hu : ContDiff ℝ 1 u) :
    let lamStar : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ 2 * ⟪gradient uStar x, gradient ρ x⟫_ℝ
    dirichletBoundaryLagrangian Ω Γ_D u_D u lamStar -
        dirichletBoundaryLagrangian Ω Γ_D u_D uStar lamStar =
      dirichletEnergyIntegral Ω (u - uStar) := by
  intro lamStar
  set w : EuclideanSpace ℝ (Fin n) → ℝ := u - uStar
  have hw : ContDiff ℝ 1 w := hu.sub (huStar.of_le one_le_two)
  have hu_eq : u = uStar + (1 : ℝ) • w := by ext x; simp [w]
  have henergy : dirichletEnergyIntegral Ω u =
      dirichletEnergyIntegral Ω uStar +
        2 * (∫ x in Ω, ⟪gradient uStar x, gradient w x⟫_ℝ) +
        dirichletEnergyIntegral Ω w := by
    have hexp := dirichletEnergyIntegral_add_smul_of_isBounded hΩ.isBounded
      (huStar.of_le one_le_two) hw 1
    rw [← hu_eq] at hexp; linarith
  have hgreen := TauCeti.PDE.greenFirstIdentity hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm huStar hw
  have hlap0 : ∫ x in Ω, Laplacian.laplacian uStar x * w x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hlap x hx, zero_mul]
  have hgu_cont : Continuous (gradient uStar) :=
    continuous_gradient_of_contDiff (huStar.of_le one_le_two)
  have hgρ_cont : Continuous (gradient ρ) :=
    continuous_gradient_of_contDiff (hρ_cd.of_le (by simp))
  have hflux_cont : Continuous (fun x ↦ w x * ⟪gradient uStar x, gradient ρ x⟫_ℝ) :=
    hw.continuous.mul (hgu_cont.inner hgρ_cont)
  have hsplit := integral_surfaceMeasure_split_frontier_sdiff hn hΩ hΓ hflux_cont
  have hN0 : ∫ x in frontier Ω \ Γ_D, w x * ⟪gradient uStar x, gradient ρ x⟫_ℝ
      ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hbc_N x hx, mul_zero]
  have hD_eq : ∫ x in Γ_D, lamStar x * (u x - u_D x) ∂(TauCeti.PDE.surfaceMeasure Ω) =
      2 * ∫ x in Γ_D, w x * ⟪gradient uStar x, gradient ρ x⟫_ℝ
        ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΓ fun x hx ↦ ?_
    dsimp only [lamStar, w, Pi.sub_apply]
    rw [← hbc_D x hx]; ring
  rw [dirichletBoundaryLagrangian_eq_energy_of_eqOn_boundary hbc_D lamStar,
    dirichletBoundaryLagrangian_def, henergy, hD_eq]
  linarith [hgreen, hlap0, hsplit, hN0]

/-- **Global Saddle-Point Theorem on Smooth Bounded Domains**: for a `C²` mixed-boundary harmonic
solution `uStar` with exact boundary multiplier
`lamStar x := 2 * ⟪gradient uStar x, gradient ρ x⟫_ℝ`, `(uStar, lamStar)` is a saddle point of
`dirichletBoundaryLagrangian Ω Γ_D u_D` over `{u | ContDiff ℝ 1 u} × {lam | Continuous lam}`. -/
theorem isLagrangianSaddlePointOn_dirichletBoundaryLagrangian (hn : 2 ≤ n)
    {Ω Γ_D : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (hΓ : MeasurableSet Γ_D) {u_D uStar : EuclideanSpace ℝ (Fin n) → ℝ}
    (huStar : ContDiff ℝ 2 uStar)
    (hlap : ∀ x ∈ Ω, Laplacian.laplacian uStar x = 0)
    (hbc_D : ∀ x ∈ Γ_D, uStar x = u_D x)
    (hbc_N : ∀ x ∈ frontier Ω \ Γ_D, ⟪gradient uStar x, gradient ρ x⟫_ℝ = 0) :
    IsLagrangianSaddlePointOn {u | ContDiff ℝ 1 u} {lam | Continuous lam}
      (dirichletBoundaryLagrangian Ω Γ_D u_D) uStar
      (fun x ↦ 2 * ⟪gradient uStar x, gradient ρ x⟫_ℝ) := by
  refine ⟨fun lam _ ↦ ?_, fun u hu ↦ ?_⟩
  · rw [dirichletBoundaryLagrangian_eq_energy_of_eqOn_boundary hbc_D lam,
      dirichletBoundaryLagrangian_eq_energy_of_eqOn_boundary hbc_D]
  · have hex := dirichletBoundaryLagrangian_sub_eq_energy_diff hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm
      hΓ huStar hlap hbc_D hbc_N hu
    linarith [dirichletEnergyIntegral_nonneg Ω (u - uStar)]

/-- Pure-Dirichlet specialization of the smooth-domain global saddle-point theorem
(`Γ_D = frontier Ω`). -/
theorem isLagrangianSaddlePointOn_pureDirichletLagrangian (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {u_D uStar : EuclideanSpace ℝ (Fin n) → ℝ} (huStar : ContDiff ℝ 2 uStar)
    (hlap : ∀ x ∈ Ω, Laplacian.laplacian uStar x = 0)
    (hbc_D : ∀ x ∈ frontier Ω, uStar x = u_D x) :
    IsLagrangianSaddlePointOn {u | ContDiff ℝ 1 u} {lam | Continuous lam}
      (pureDirichletLagrangian Ω u_D) uStar
      (fun x ↦ 2 * ⟪gradient uStar x, gradient ρ x⟫_ℝ) :=
  isLagrangianSaddlePointOn_dirichletBoundaryLagrangian hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    isClosed_frontier.measurableSet huStar hlap hbc_D (fun _ hx ↦ (hx.2 hx.1).elim)

/-- **Thomson--Dirichlet Pythagorean Energy Identity on Smooth Bounded Domains**: for any feasible
`u ∈ C¹(ℝⁿ)` matching `u_D` on `Γ_D`,
`dirichletEnergyIntegral Ω u = dirichletEnergyIntegral Ω uStar +
dirichletEnergyIntegral Ω (u - uStar)`. -/
theorem dirichletEnergyIntegral_eq_add_energy_diff_of_eqOn_boundary (hn : 2 ≤ n)
    {Ω Γ_D : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (hΓ : MeasurableSet Γ_D) {u_D uStar u : EuclideanSpace ℝ (Fin n) → ℝ}
    (huStar : ContDiff ℝ 2 uStar)
    (hlap : ∀ x ∈ Ω, Laplacian.laplacian uStar x = 0)
    (hbc_D : ∀ x ∈ Γ_D, uStar x = u_D x)
    (hbc_N : ∀ x ∈ frontier Ω \ Γ_D, ⟪gradient uStar x, gradient ρ x⟫_ℝ = 0)
    (hu : ContDiff ℝ 1 u) (hu_bc : ∀ x ∈ Γ_D, u x = u_D x) :
    dirichletEnergyIntegral Ω u =
      dirichletEnergyIntegral Ω uStar + dirichletEnergyIntegral Ω (u - uStar) := by
  have hex := dirichletBoundaryLagrangian_sub_eq_energy_diff hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    hΓ huStar hlap hbc_D hbc_N hu
  dsimp only at hex
  rw [dirichletBoundaryLagrangian_eq_energy_of_eqOn_boundary hu_bc,
    dirichletBoundaryLagrangian_eq_energy_of_eqOn_boundary hbc_D] at hex
  linarith

/-- **Thomson--Dirichlet Constrained Energy Minimization on Smooth Bounded Domains**: `uStar`
minimizes `dirichletEnergyIntegral Ω` over all `u ∈ C¹(ℝⁿ)` satisfying `∀ x ∈ Γ_D, u x = u_D x`. -/
theorem dirichletEnergyIntegral_le_of_eqOn_boundary (hn : 2 ≤ n)
    {Ω Γ_D : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (hΓ : MeasurableSet Γ_D) {u_D uStar u : EuclideanSpace ℝ (Fin n) → ℝ}
    (huStar : ContDiff ℝ 2 uStar)
    (hlap : ∀ x ∈ Ω, Laplacian.laplacian uStar x = 0)
    (hbc_D : ∀ x ∈ Γ_D, uStar x = u_D x)
    (hbc_N : ∀ x ∈ frontier Ω \ Γ_D, ⟪gradient uStar x, gradient ρ x⟫_ℝ = 0)
    (hu : ContDiff ℝ 1 u) (hu_bc : ∀ x ∈ Γ_D, u x = u_D x) :
    dirichletEnergyIntegral Ω uStar ≤ dirichletEnergyIntegral Ω u := by
  rw [dirichletEnergyIntegral_eq_add_energy_diff_of_eqOn_boundary hn hΩ hρ_cd hρ_pos hρ_zero
    hρ_norm hΓ huStar hlap hbc_D hbc_N hu hu_bc]
  linarith [dirichletEnergyIntegral_nonneg Ω (u - uStar)]

end SmoothDomainSaddlePoint

/-! ### Section 4: Polyhedral & Box Boundary Lagrangian and Saddle-Point Companion -/

section PolyhedronSaddlePoint

variable {n : ℕ} {ι : Type*}

/-- Facet-indexed boundary-constrained Dirichlet Lagrangian on an open convex polyhedron
`TauCeti.openPolyhedron ν c ⊆ ℝⁿ` with Dirichlet facet subset `D : Finset ι` and facet multipliers
`lam : ι → ℝⁿ → ℝ`. -/
def polyhedronBoundaryLagrangian (ν : ι → EuclideanSpace ℝ (Fin n)) (c : ι → ℝ) (D : Finset ι)
    (u_D u : EuclideanSpace ℝ (Fin n) → ℝ)
    (lam : ι → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  dirichletEnergyIntegral (TauCeti.openPolyhedron ν c) u +
    ∑ i ∈ D, ∫ x in TauCeti.polyhedronFacet ν c i,
      lam i x * (u x - u_D x) ∂(μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `polyhedronBoundaryLagrangian`. -/
theorem polyhedronBoundaryLagrangian_def (ν : ι → EuclideanSpace ℝ (Fin n)) (c : ι → ℝ)
    (D : Finset ι) (u_D u : EuclideanSpace ℝ (Fin n) → ℝ)
    (lam : ι → EuclideanSpace ℝ (Fin n) → ℝ) :
    polyhedronBoundaryLagrangian ν c D u_D u lam =
      dirichletEnergyIntegral (TauCeti.openPolyhedron ν c) u +
        ∑ i ∈ D, ∫ x in TauCeti.polyhedronFacet ν c i,
          lam i x * (u x - u_D x) ∂(μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))) := rfl

/-- When `u` matches `u_D` on every Dirichlet facet `i ∈ D`, all facet boundary integrals vanish
for every facet multiplier family `lam`. -/
theorem polyhedronBoundaryLagrangian_eq_energy_of_eqOn_facets
    {ν : ι → EuclideanSpace ℝ (Fin n)} {c : ι → ℝ} {D : Finset ι}
    {u_D u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbc : ∀ i ∈ D, ∀ x ∈ TauCeti.polyhedronFacet ν c i, u x = u_D x)
    (lam : ι → EuclideanSpace ℝ (Fin n) → ℝ) :
    polyhedronBoundaryLagrangian ν c D u_D u lam =
      dirichletEnergyIntegral (TauCeti.openPolyhedron ν c) u := by
  rw [polyhedronBoundaryLagrangian_def, Finset.sum_eq_zero fun i hi ↦
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hbc i hi x hx, sub_self, mul_zero],
    add_zero]

/-- **Polyhedral Quadratic Excess Identity**: on a bounded open convex polyhedron
`TauCeti.openPolyhedron ν c` with pairwise distinct outer unit normals `ν i` (`[Finite ι]`), if
`uStar ∈ C²(ℝⁿ)` is harmonic on `openPolyhedron ν c`, equals `u_D` on each Dirichlet facet
`i ∈ D`, and has vanishing outer normal derivative `⟪gradient uStar x, ν i⟫_ℝ = 0` on each
complementary facet `i ∉ D`, then with `lamStar i x := -2 * ⟪gradient uStar x, ν i⟫_ℝ`, EVERY
`u ∈ C¹(ℝⁿ)` satisfies
`L(u, lamStar) - L(uStar, lamStar) = dirichletEnergyIntegral (openPolyhedron ν c) (u - uStar)`. -/
theorem polyhedronBoundaryLagrangian_sub_eq_energy_diff [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin n)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (D : Finset ι)
    {u_D uStar u : EuclideanSpace ℝ (Fin n) → ℝ}
    (huStar : ContDiff ℝ 2 uStar)
    (hlap : ∀ x ∈ TauCeti.openPolyhedron ν c, Laplacian.laplacian uStar x = 0)
    (hbc_D : ∀ i ∈ D, ∀ x ∈ TauCeti.polyhedronFacet ν c i, uStar x = u_D x)
    (hbc_N : ∀ i, i ∉ D → ∀ x ∈ TauCeti.polyhedronFacet ν c i, ⟪gradient uStar x, ν i⟫_ℝ = 0)
    (hu : ContDiff ℝ 1 u) :
    let lamStar : ι → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun i x ↦ -2 * ⟪gradient uStar x, ν i⟫_ℝ
    polyhedronBoundaryLagrangian ν c D u_D u lamStar -
        polyhedronBoundaryLagrangian ν c D u_D uStar lamStar =
      dirichletEnergyIntegral (TauCeti.openPolyhedron ν c) (u - uStar) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro lamStar
  set Ω := TauCeti.openPolyhedron ν c
  set w : EuclideanSpace ℝ (Fin n) → ℝ := u - uStar
  have hw : ContDiff ℝ 1 w := hu.sub (huStar.of_le one_le_two)
  have hu_eq : u = uStar + (1 : ℝ) • w := by ext x; simp [w]
  have henergy : dirichletEnergyIntegral Ω u =
      dirichletEnergyIntegral Ω uStar +
        2 * (∫ x in Ω, ⟪gradient uStar x, gradient w x⟫_ℝ) +
        dirichletEnergyIntegral Ω w := by
    have hexp := dirichletEnergyIntegral_add_smul_of_isBounded hbdd
      (huStar.of_le one_le_two) hw 1
    rw [← hu_eq] at hexp; linarith
  have hgreen := TauCeti.setIntegral_openPolyhedron_green_first hν hdist c hbdd huStar hw
  rw [finrank_euclideanSpace_fin] at hgreen
  have hlhs : ∫ x in Ω, (w x * Laplacian.laplacian uStar x + ⟪gradient uStar x, gradient w x⟫_ℝ) =
      ∫ x in Ω, ⟪gradient uStar x, gradient w x⟫_ℝ :=
    setIntegral_congr_fun (TauCeti.isOpen_openPolyhedron ν c).measurableSet fun x hx ↦ by
      rw [hlap x hx, mul_zero, zero_add]
  rw [hlhs] at hgreen
  have hsum_split : (∑ i : ι, ∫ x in TauCeti.polyhedronFacet ν c i,
        w x * ⟪gradient uStar x, ν i⟫_ℝ ∂(μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n)))) =
      ∑ i ∈ D, ∫ x in TauCeti.polyhedronFacet ν c i,
        w x * ⟪gradient uStar x, ν i⟫_ℝ ∂(μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ D)]
    have hrest0 : ∑ i ∈ Finset.univ \ D, ∫ x in TauCeti.polyhedronFacet ν c i,
        w x * ⟪gradient uStar x, ν i⟫_ℝ ∂(μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [hbc_N i (Finset.mem_sdiff.mp hi).2 x hx, mul_zero]
    rw [hrest0, zero_add]
  have hD_eq : (∑ i ∈ D, ∫ x in TauCeti.polyhedronFacet ν c i,
        lamStar i x * (u x - u_D x) ∂(μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n)))) =
      -(2 * ∑ i ∈ D, ∫ x in TauCeti.polyhedronFacet ν c i,
        w x * ⟪gradient uStar x, ν i⟫_ℝ ∂(μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun (TauCeti.measurableSet_polyhedronFacet ν c i) fun x hx ↦ ?_
    dsimp only [lamStar, w, Pi.sub_apply]
    rw [← hbc_D i hi x hx]; ring
  rw [polyhedronBoundaryLagrangian_eq_energy_of_eqOn_facets hbc_D lamStar,
    polyhedronBoundaryLagrangian_def, henergy, hD_eq]
  linarith [hgreen, hsum_split]

/-- **Polyhedral & Box Saddle-Point Theorem**: under the mixed-boundary polyhedral harmonicity
hypotheses, `(uStar, fun i x ↦ -2 * ⟪gradient uStar x, ν i⟫_ℝ)` is a saddle point of
`polyhedronBoundaryLagrangian ν c D u_D` over `{u | ContDiff ℝ 1 u} × univ`. -/
theorem isLagrangianSaddlePointOn_polyhedronBoundaryLagrangian [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin n)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (D : Finset ι)
    {u_D uStar : EuclideanSpace ℝ (Fin n) → ℝ}
    (huStar : ContDiff ℝ 2 uStar)
    (hlap : ∀ x ∈ TauCeti.openPolyhedron ν c, Laplacian.laplacian uStar x = 0)
    (hbc_D : ∀ i ∈ D, ∀ x ∈ TauCeti.polyhedronFacet ν c i, uStar x = u_D x)
    (hbc_N : ∀ i, i ∉ D → ∀ x ∈ TauCeti.polyhedronFacet ν c i, ⟪gradient uStar x, ν i⟫_ℝ = 0) :
    IsLagrangianSaddlePointOn {u | ContDiff ℝ 1 u} univ
      (polyhedronBoundaryLagrangian ν c D u_D) uStar
      (fun i x ↦ -2 * ⟪gradient uStar x, ν i⟫_ℝ) := by
  refine ⟨fun lam _ ↦ ?_, fun u hu ↦ ?_⟩
  · rw [polyhedronBoundaryLagrangian_eq_energy_of_eqOn_facets hbc_D lam,
      polyhedronBoundaryLagrangian_eq_energy_of_eqOn_facets hbc_D]
  · have hex := polyhedronBoundaryLagrangian_sub_eq_energy_diff hν hdist c hbdd D huStar hlap
      hbc_D hbc_N hu
    linarith [dirichletEnergyIntegral_nonneg (TauCeti.openPolyhedron ν c) (u - uStar)]

/-- **Polyhedral Thomson--Dirichlet Constrained Minimization**: `uStar` minimizes
`dirichletEnergyIntegral (TauCeti.openPolyhedron ν c)` over all `u ∈ C¹(ℝⁿ)` matching `u_D` on
each Dirichlet facet `i ∈ D`. -/
theorem dirichletEnergyIntegral_openPolyhedron_le_of_eqOn_facets [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin n)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (D : Finset ι)
    {u_D uStar u : EuclideanSpace ℝ (Fin n) → ℝ}
    (huStar : ContDiff ℝ 2 uStar)
    (hlap : ∀ x ∈ TauCeti.openPolyhedron ν c, Laplacian.laplacian uStar x = 0)
    (hbc_D : ∀ i ∈ D, ∀ x ∈ TauCeti.polyhedronFacet ν c i, uStar x = u_D x)
    (hbc_N : ∀ i, i ∉ D → ∀ x ∈ TauCeti.polyhedronFacet ν c i, ⟪gradient uStar x, ν i⟫_ℝ = 0)
    (hu : ContDiff ℝ 1 u)
    (hu_bc : ∀ i ∈ D, ∀ x ∈ TauCeti.polyhedronFacet ν c i, u x = u_D x) :
    dirichletEnergyIntegral (TauCeti.openPolyhedron ν c) uStar ≤
      dirichletEnergyIntegral (TauCeti.openPolyhedron ν c) u := by
  have hex := polyhedronBoundaryLagrangian_sub_eq_energy_diff hν hdist c hbdd D huStar hlap
    hbc_D hbc_N hu
  dsimp only at hex
  rw [polyhedronBoundaryLagrangian_eq_energy_of_eqOn_facets hu_bc,
    polyhedronBoundaryLagrangian_eq_energy_of_eqOn_facets hbc_D] at hex
  linarith [dirichletEnergyIntegral_nonneg (TauCeti.openPolyhedron ν c) (u - uStar)]

end PolyhedronSaddlePoint

/-! ### Section 5: Abstract Banach/Hilbert Boundary Lagrangian and Fréchet Derivatives -/

section AbstractHilbertLagrangian

private theorem clm_zero_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : (0 : StrongDual ℝ E) v = 0 := rfl

private theorem clm_add_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : StrongDual ℝ E) (v : E) : (f + g) v = f v + g v := rfl

private theorem clm_sub_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : StrongDual ℝ E) (v : E) : (f - g) v = f v - g v := rfl

private theorem clm_smul_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : StrongDual ℝ E) (v : E) : (c • f) v = c * f v := rfl

variable {U Λ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]

/-- Abstract boundary-constrained variational Lagrangian `L(u, lam) = a(u, u) + ⟪lam, γ_D u - g_D⟫`
for a continuous bilinear energy form `a` on a real normed space `U` and a continuous linear
trace operator `γ_D : U →L[ℝ] Λ` into a real inner-product space `Λ`. -/
def abstractBoundaryLagrangian (a : U →L[ℝ] U →L[ℝ] ℝ) (γ_D : U →L[ℝ] Λ) (g_D : Λ)
    (u : U) (lam : Λ) : ℝ :=
  a u u + ⟪lam, γ_D u - g_D⟫_ℝ

/-- Definitional unfolding of `abstractBoundaryLagrangian`. -/
theorem abstractBoundaryLagrangian_def (a : U →L[ℝ] U →L[ℝ] ℝ) (γ_D : U →L[ℝ] Λ) (g_D : Λ)
    (u : U) (lam : Λ) :
    abstractBoundaryLagrangian a γ_D g_D u lam = a u u + ⟪lam, γ_D u - g_D⟫_ℝ := rfl

/-- Partial Fréchet derivative `∂L/∂u(u, lam) : StrongDual ℝ U` of `abstractBoundaryLagrangian`
for symmetric `a`, mapping `v ↦ 2 * a u v + ⟪lam, γ_D v⟫_ℝ`. -/
def lagrangianPrimalDeriv (a : U →L[ℝ] U →L[ℝ] ℝ) (γ_D : U →L[ℝ] Λ)
    (u : U) (lam : Λ) : StrongDual ℝ U :=
  (2 : ℝ) • a u + (innerSL ℝ lam).comp γ_D

/-- Definitional unfolding of `lagrangianPrimalDeriv`. -/
theorem lagrangianPrimalDeriv_def (a : U →L[ℝ] U →L[ℝ] ℝ) (γ_D : U →L[ℝ] Λ)
    (u : U) (lam : Λ) :
    lagrangianPrimalDeriv a γ_D u lam = (2 : ℝ) • a u + (innerSL ℝ lam).comp γ_D := rfl

@[simp, grind =]
theorem lagrangianPrimalDeriv_apply (a : U →L[ℝ] U →L[ℝ] ℝ) (γ_D : U →L[ℝ] Λ)
    (u : U) (lam : Λ) (v : U) :
    lagrangianPrimalDeriv a γ_D u lam v = 2 * a u v + ⟪lam, γ_D v⟫_ℝ := by
  simp [lagrangianPrimalDeriv_def]

/-- Exact Fréchet derivative of `w ↦ abstractBoundaryLagrangian a γ_D g_D w lam` at `u` when `a`
is symmetric. -/
theorem hasFDerivAt_abstractBoundaryLagrangian_left {a : U →L[ℝ] U →L[ℝ] ℝ}
    (hsym : ∀ u v : U, a u v = a v u) (γ_D : U →L[ℝ] Λ) (g_D : Λ) (u : U) (lam : Λ) :
    HasFDerivAt (fun w ↦ abstractBoundaryLagrangian a γ_D g_D w lam)
      (lagrangianPrimalDeriv a γ_D u lam) u := by
  have hdiag : HasFDerivAt (fun w : U ↦ a w w) ((2 : ℝ) • a u) u := by
    have hbil := a.hasFDerivAt_of_bilinear (hasFDerivAt_id u) (hasFDerivAt_id u)
    refine hbil.congr_fderiv ?_
    ext v; change a u v + a v u = 2 * a u v; rw [hsym v u]; ring
  have hbd : HasFDerivAt (fun w : U ↦ ⟪lam, γ_D w - g_D⟫_ℝ) ((innerSL ℝ lam).comp γ_D) u := by
    have h1 := (innerSL ℝ lam).hasFDerivAt.comp u (γ_D.hasFDerivAt.sub_const g_D)
    exact h1.congr_fderiv (by ext v; simp)
  exact hdiag.fun_add hbd

/-- Partial Fréchet derivative `∂L/∂λ(u, lam) : StrongDual ℝ Λ` of `abstractBoundaryLagrangian`,
given by the Riesz functional `innerSL ℝ (γ_D u - g_D)`. -/
def lagrangianDualDeriv (γ_D : U →L[ℝ] Λ) (g_D : Λ) (u : U) : StrongDual ℝ Λ :=
  innerSL ℝ (γ_D u - g_D)

/-- Definitional unfolding of `lagrangianDualDeriv`. -/
theorem lagrangianDualDeriv_def (γ_D : U →L[ℝ] Λ) (g_D : Λ) (u : U) :
    lagrangianDualDeriv γ_D g_D u = innerSL ℝ (γ_D u - g_D) := rfl

@[simp, grind =]
theorem lagrangianDualDeriv_apply (γ_D : U →L[ℝ] Λ) (g_D : Λ) (u : U) (μ : Λ) :
    lagrangianDualDeriv γ_D g_D u μ = ⟪γ_D u - g_D, μ⟫_ℝ := rfl

/-- Exact Fréchet derivative of `μ ↦ abstractBoundaryLagrangian a γ_D g_D u μ` at `lam`. -/
theorem hasFDerivAt_abstractBoundaryLagrangian_right (a : U →L[ℝ] U →L[ℝ] ℝ)
    (γ_D : U →L[ℝ] Λ) (g_D : Λ) (u : U) (lam : Λ) :
    HasFDerivAt (fun μ ↦ abstractBoundaryLagrangian a γ_D g_D u μ)
      (lagrangianDualDeriv γ_D g_D u) lam := by
  have heq : (fun μ : Λ ↦ abstractBoundaryLagrangian a γ_D g_D u μ) =
      fun μ : Λ ↦ a u u + lagrangianDualDeriv γ_D g_D u μ := by
    ext μ; rw [abstractBoundaryLagrangian_def, lagrangianDualDeriv_apply, real_inner_comm]
  rw [heq]
  exact ((hasFDerivAt_const (a u u) lam).fun_add
    (lagrangianDualDeriv γ_D g_D u).hasFDerivAt).congr_fderiv (zero_add _)

/-- Riesz isometric norm equality: the dual operator norm of `∂L/∂λ` equals the trace-space
residual norm `‖γ_D u - g_D‖`. -/
@[simp, grind =]
theorem norm_lagrangianDualDeriv (γ_D : U →L[ℝ] Λ) (g_D : Λ) (u : U) :
    ‖lagrangianDualDeriv γ_D g_D u‖ = ‖γ_D u - g_D‖ :=
  innerSL_apply_norm ℝ (γ_D u - g_D)

@[simp, grind =]
theorem lagrangianDualDeriv_eq_zero_iff (γ_D : U →L[ℝ] Λ) (g_D : Λ) (u : U) :
    lagrangianDualDeriv γ_D g_D u = 0 ↔ γ_D u = g_D := by
  rw [← norm_eq_zero, norm_lagrangianDualDeriv, norm_eq_zero, sub_eq_zero]

private theorem abstractBoundaryLagrangian_add_sub {a : U →L[ℝ] U →L[ℝ] ℝ}
    (hsym : ∀ u v : U, a u v = a v u) (γ_D : U →L[ℝ] Λ) (g_D : Λ)
    (u w : U) (lam : Λ) :
    abstractBoundaryLagrangian a γ_D g_D (u + w) lam -
        abstractBoundaryLagrangian a γ_D g_D u lam =
      lagrangianPrimalDeriv a γ_D u lam w + a w w := by
  have hquad : a (u + w) (u + w) = a u u + 2 * a u w + a w w := by
    rw [map_add, map_add, clm_add_apply, clm_add_apply, hsym w u]; ring
  have hlin : γ_D (u + w) - g_D = (γ_D u - g_D) + γ_D w := by rw [map_add]; abel
  rw [abstractBoundaryLagrangian_def, abstractBoundaryLagrangian_def, hquad, hlin,
    inner_add_right, lagrangianPrimalDeriv_apply]
  ring

/-- **Abstract Convex-Linear Saddle-Point Equivalence**: when `a` is symmetric and positive
semidefinite (`∀ w, 0 ≤ a w w`), `(uStar, lamStar)` is a global saddle point of
`abstractBoundaryLagrangian a γ_D g_D` if and only if both first-order stationarity conditions
`lagrangianPrimalDeriv a γ_D uStar lamStar = 0` and `γ_D uStar = g_D` hold. -/
theorem isLagrangianSaddlePoint_abstractBoundaryLagrangian_iff {a : U →L[ℝ] U →L[ℝ] ℝ}
    (hsym : ∀ u v : U, a u v = a v u) (hpsd : ∀ w : U, 0 ≤ a w w)
    (γ_D : U →L[ℝ] Λ) (g_D : Λ) (uStar : U) (lamStar : Λ) :
    IsLagrangianSaddlePoint (abstractBoundaryLagrangian a γ_D g_D) uStar lamStar ↔
      lagrangianPrimalDeriv a γ_D uStar lamStar = 0 ∧ γ_D uStar = g_D := by
  constructor
  · rintro ⟨hmax, hmin⟩
    have htr : γ_D uStar = g_D := by
      set r : Λ := γ_D uStar - g_D
      have htest := hmax (lamStar + r)
      rw [abstractBoundaryLagrangian_def, abstractBoundaryLagrangian_def, inner_add_left,
        real_inner_self_eq_norm_sq] at htest
      have hr0 : ‖r‖ ^ 2 ≤ 0 := by linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hr0 (sq_nonneg ‖r‖))))
    refine ⟨?_, htr⟩
    ext v
    rw [clm_zero_apply]
    set φ : ℝ := lagrangianPrimalDeriv a γ_D uStar lamStar v
    set M : ℝ := a v v + 1
    have hM_pos : 0 < M := by linarith [hpsd v]
    set t : ℝ := -φ / (2 * M)
    have hstep : 0 ≤ t * φ + t ^ 2 * a v v := by
      have hex := abstractBoundaryLagrangian_add_sub hsym γ_D g_D uStar (t • v) lamStar
      have hge := sub_nonneg.mpr (hmin (uStar + t • v))
      have hsmul1 : lagrangianPrimalDeriv a γ_D uStar lamStar (t • v) = t * φ := by
        rw [map_smul, smul_eq_mul]
      have hsmul2 : a (t • v) (t • v) = t ^ 2 * a v v := by
        rw [map_smul, smul_eq_mul, map_smul, clm_smul_apply]; ring
      rw [hsmul1, hsmul2] at hex; linarith
    have hle_M : t * φ + t ^ 2 * a v v ≤ t * φ + t ^ 2 * M := by
      nlinarith [sq_nonneg t, show a v v ≤ M by linarith]
    have hval : t * φ + t ^ 2 * M = -(φ ^ 2 / (4 * M)) := by
      dsimp only [t]; field_simp [hM_pos.ne']; ring
    have hdiv_le : φ ^ 2 / (4 * M) ≤ 0 := by linarith [(hstep.trans hle_M).trans_eq hval]
    have h4M : 0 < 4 * M := by positivity
    have hsq_le : φ ^ 2 ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact absurd (div_pos hpos h4M) (not_lt.mpr hdiv_le)
    exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg φ))
  · rintro ⟨hprim, hdual⟩
    refine ⟨fun lam ↦ by simp [abstractBoundaryLagrangian_def, hdual], fun u ↦ ?_⟩
    have hu_eq : u = uStar + (u - uStar) := (add_sub_cancel uStar u).symm
    have hex := abstractBoundaryLagrangian_add_sub hsym γ_D g_D uStar (u - uStar) lamStar
    rw [← hu_eq, hprim, clm_zero_apply, zero_add] at hex
    linarith [hpsd (u - uStar)]

/-- Vanishing of the combined squared dual norms `‖∂L/∂u‖² + ‖∂L/∂λ‖² = 0` is equivalent to
`(uTheta, lamTheta)` being a global saddle point of `abstractBoundaryLagrangian a γ_D g_D`. -/
theorem primal_add_dual_deriv_norm_sq_eq_zero_iff {a : U →L[ℝ] U →L[ℝ] ℝ}
    (hsym : ∀ u v : U, a u v = a v u) (hpsd : ∀ w : U, 0 ≤ a w w)
    (γ_D : U →L[ℝ] Λ) (g_D : Λ) (uTheta : U) (lamTheta : Λ) :
    ‖lagrangianPrimalDeriv a γ_D uTheta lamTheta‖ ^ 2 +
        ‖lagrangianDualDeriv γ_D g_D uTheta‖ ^ 2 = 0 ↔
      IsLagrangianSaddlePoint (abstractBoundaryLagrangian a γ_D g_D) uTheta lamTheta := by
  rw [isLagrangianSaddlePoint_abstractBoundaryLagrangian_iff hsym hpsd,
    ← lagrangianDualDeriv_eq_zero_iff]
  refine ⟨fun h0 ↦ ?_, fun ⟨hp, hd⟩ ↦ by simp [hp, hd]⟩
  have h1 : ‖lagrangianPrimalDeriv a γ_D uTheta lamTheta‖ ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg ‖lagrangianDualDeriv γ_D g_D uTheta‖]) (sq_nonneg _)
  have h2 : ‖lagrangianDualDeriv γ_D g_D uTheta‖ ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg ‖lagrangianPrimalDeriv a γ_D uTheta lamTheta‖])
      (sq_nonneg _)
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩

private theorem abstractWeakDirichlet_of_isLagrangianSaddlePoint {a : U →L[ℝ] U →L[ℝ] ℝ}
    (hsym : ∀ u v : U, a u v = a v u) (hpsd : ∀ w : U, 0 ≤ a w w)
    {γ_D : U →L[ℝ] Λ} {g_D : Λ} {uStar : U} {lamStar : Λ}
    (hs : IsLagrangianSaddlePoint (abstractBoundaryLagrangian a γ_D g_D) uStar lamStar) :
    γ_D uStar = g_D ∧ ∀ v₀ ∈ γ_D.ker, a uStar v₀ = 0 := by
  obtain ⟨hprim, htr⟩ := (isLagrangianSaddlePoint_abstractBoundaryLagrangian_iff hsym hpsd
    γ_D g_D uStar lamStar).mp hs
  refine ⟨htr, fun v₀ hv₀ ↦ ?_⟩
  have hv0 : γ_D v₀ = 0 := LinearMap.mem_ker.mp hv₀
  have happ := DFunLike.congr_fun hprim v₀
  rw [lagrangianPrimalDeriv_apply, hv0, inner_zero_right, add_zero, clm_zero_apply] at happ
  linarith

private theorem isLagrangianSaddlePoint_zero_multiplier {a : U →L[ℝ] U →L[ℝ] ℝ}
    (hsym : ∀ u v : U, a u v = a v u) (hpsd : ∀ w : U, 0 ≤ a w w)
    (γ_D : U →L[ℝ] Λ) {g_D : Λ} {uStar : U}
    (ha0 : ∀ v : U, a uStar v = 0) (htr : γ_D uStar = g_D) :
    IsLagrangianSaddlePoint (abstractBoundaryLagrangian a γ_D g_D) uStar 0 := by
  rw [isLagrangianSaddlePoint_abstractBoundaryLagrangian_iff hsym hpsd]
  refine ⟨?_, htr⟩
  ext v
  rw [lagrangianPrimalDeriv_apply, ha0 v, mul_zero, inner_zero_left, add_zero, clm_zero_apply]

end AbstractHilbertLagrangian

section AbstractTraceLiftUniqueness

private theorem existsUnique_harmonic_of_factor_quot {E T Q : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SeminormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    {a : E →L[ℝ] E →L[ℝ] ℝ} (hsym : ∀ u v : E, a u v = a v u)
    {γ : E →L[ℝ] T} {γQ : E →L[ℝ] Q}
    (ha₀_ker : IsCoercive (ContinuousLinearMap.zeroTraceForm a γ))
    (ha₀_quot : IsCoercive (ContinuousLinearMap.zeroTraceForm a γQ))
    (hsurj : Function.Surjective γQ)
    (hker_iff : ∀ z : E, γQ z = 0 ↔ γ z = 0)
    {g : T} {w : E} (hw : γ w = g) :
    ∃! uStar : E, γ uStar = g ∧ (∀ v₀ ∈ γ.ker, a uStar v₀ = 0) ∧
      ∀ v : E, γ v = g → a uStar uStar ≤ a v v := by
  set φ : Q := γQ w
  let uStar : E := IsCoercive.harmonicLift ha₀_quot hsurj φ
  have htr_equiv : ∀ u : E, γ u = g ↔ γQ u = φ := fun u ↦ by
    rw [← sub_eq_zero (a := γ u), ← hw, ← map_sub, ← hker_iff (u - w), map_sub, sub_eq_zero]
  have huStar_q : γQ uStar = φ := IsCoercive.trace_harmonicLift ha₀_quot hsurj φ
  have huStar_harm : ∀ v₀ ∈ γ.ker, a uStar v₀ = 0 := fun v₀ hv₀ ↦ by
    have hv₀' : v₀ ∈ γQ.ker := LinearMap.mem_ker.mpr ((hker_iff v₀).mpr (LinearMap.mem_ker.mp hv₀))
    exact IsCoercive.apply_harmonicLift_zeroTrace ha₀_quot hsurj φ ⟨v₀, hv₀'⟩
  refine ⟨uStar, ⟨(htr_equiv uStar).mpr huStar_q, huStar_harm, fun v hv ↦ ?_⟩,
    fun u ⟨hu_tr, hu_harm, _⟩ ↦ ?_⟩
  · have hle := IsCoercive.dirichletToNeumann_self_le_of_trace_eq ha₀_quot hsurj hsym
      ((htr_equiv v).mp hv)
    rwa [IsCoercive.dirichletToNeumann_apply] at hle
  · have hdiff_ker : u - uStar ∈ γ.ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hu_tr,
        (htr_equiv uStar).mpr huStar_q, sub_self]
    let z₀ : γ.ker := ⟨u - uStar, hdiff_ker⟩
    have ha_zero : ContinuousLinearMap.zeroTraceForm a γ z₀ z₀ = 0 := by
      rw [ContinuousLinearMap.zeroTraceForm_apply]
      change a (u - uStar) (u - uStar) = 0
      rw [a.map_sub u uStar, clm_sub_apply, hu_harm _ hdiff_ker, huStar_harm _ hdiff_ker, sub_self]
    rcases ha₀_ker with ⟨c₀, hc₀, hcoer⟩
    have hle0 : c₀ * ‖z₀‖ * ‖z₀‖ ≤ 0 := ha_zero ▸ hcoer z₀
    have hz0 : ‖z₀‖ = 0 := by
      by_contra hne
      have hp : 0 < ‖z₀‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hne)
      linarith [mul_pos (mul_pos hc₀ hp) hp]
    exact sub_eq_zero.mp (congrArg Subtype.val (norm_eq_zero.mp hz0))

end AbstractTraceLiftUniqueness

/-! ### Section 6: Sobolev `W^{1,2}(Ω)` Hybrid Cost and Weak Mixed-Dirichlet Solvability -/

section SobolevHybridCost

/-- Mean absolute error (`L¹`) data loss on `W^{1,2}(Ω)` between a ground-truth Sobolev field
`uTrue` and a predicted field `uTheta`. -/
def sobolevMAEDataLoss {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (uTrue uTheta : TauCeti.W1p volume Ω 2) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    ‖TauCeti.W1p.value uTrue x - TauCeti.W1p.value uTheta x‖

/-- Definitional unfolding of `sobolevMAEDataLoss`. -/
theorem sobolevMAEDataLoss_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (uTrue uTheta : TauCeti.W1p volume Ω 2) :
    sobolevMAEDataLoss Ω uTrue uTheta =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖TauCeti.W1p.value uTrue x - TauCeti.W1p.value uTheta x‖ := rfl

/-- `sobolevMAEDataLoss` agrees with `maeDataIntegral` on `TauCeti.W1p.value`. -/
theorem sobolevMAEDataLoss_eq_maeDataIntegral {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (uTrue uTheta : TauCeti.W1p volume Ω 2) :
    sobolevMAEDataLoss Ω uTrue uTheta =
      maeDataIntegral (Ω : Set (EuclideanSpace ℝ (Fin d)))
        (TauCeti.W1p.value uTrue) (TauCeti.W1p.value uTheta) := rfl

/-- Nonnegativity of `sobolevMAEDataLoss`. -/
theorem sobolevMAEDataLoss_nonneg {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (uTrue uTheta : TauCeti.W1p volume Ω 2) :
    0 ≤ sobolevMAEDataLoss Ω uTrue uTheta :=
  integral_nonneg fun _ ↦ norm_nonneg _

@[simp, grind =]
theorem sobolevMAEDataLoss_self {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : TauCeti.W1p volume Ω 2) :
    sobolevMAEDataLoss Ω u u = 0 := by simp [sobolevMAEDataLoss_def]

/-- On any bounded open domain `Ω ⊆ ℝ^d` (`L²(Ω) ⊆ L¹(Ω)` by finite Lebesgue measure), the
pointwise difference `TauCeti.W1p.value uTrue - TauCeti.W1p.value uTheta` is `L¹`-integrable on
`Ω`. -/
theorem integrableOn_sub_w1p_value_of_isBounded {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (uTrue uTheta : TauCeti.W1p volume Ω 2) :
    IntegrableOn (fun x ↦ TauCeti.W1p.value uTrue x - TauCeti.W1p.value uTheta x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  exact (MemLp.integrable one_le_two (Lp.memLp (TauCeti.W1p.value uTrue))).sub
    (MemLp.integrable one_le_two (Lp.memLp (TauCeti.W1p.value uTheta)))

/-- On a bounded open domain `Ω ⊆ ℝ^d`, `sobolevMAEDataLoss Ω uTrue uTheta = 0` holds iff
`TauCeti.W1p.value uTheta = TauCeti.W1p.value uTrue` in `L²(Ω)`. -/
theorem sobolevMAEDataLoss_eq_zero_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (uTrue uTheta : TauCeti.W1p volume Ω 2) :
    sobolevMAEDataLoss Ω uTrue uTheta = 0 ↔
      TauCeti.W1p.value uTheta = TauCeti.W1p.value uTrue := by
  rw [sobolevMAEDataLoss_eq_maeDataIntegral,
    maeDataIntegral_eq_zero_iff (integrableOn_sub_w1p_value_of_isBounded hbdd uTrue uTheta)]
  exact ⟨fun h ↦ Lp.ext h.symm, fun h ↦ by rw [h]⟩

/-- Hybrid PiGMeN training cost on `W^{1,2}(Ω) × L²(Γ_D, σ_∂ ⌞ Γ_D)` combining the squared dual
operator norms of the primal and dual Lagrangian derivatives with the `L¹` MAE data loss. -/
def sobolevHybridCost {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ_D : Set (EuclideanSpace ℝ (Fin d)))
    (g_D : Lp ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ_D))
    (uTrue uTheta : TauCeti.W1p volume Ω 2)
    (lamTheta : Lp ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ_D)) :
    ℝ :=
  ‖lagrangianPrimalDeriv (TauCeti.PDE.dirichletEnergyForm Ω)
      (TauCeti.PDE.partialBoundaryTraceL hd hΩ Γ_D) uTheta lamTheta‖ ^ 2 +
    ‖lagrangianDualDeriv (TauCeti.PDE.partialBoundaryTraceL hd hΩ Γ_D) g_D uTheta‖ ^ 2 +
    sobolevMAEDataLoss Ω uTrue uTheta

/-- Definitional unfolding of `sobolevHybridCost`. -/
theorem sobolevHybridCost_def {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ_D : Set (EuclideanSpace ℝ (Fin d)))
    (g_D : Lp ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ_D))
    (uTrue uTheta : TauCeti.W1p volume Ω 2)
    (lamTheta : Lp ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ_D)) :
    sobolevHybridCost hd hΩ Γ_D g_D uTrue uTheta lamTheta =
      ‖lagrangianPrimalDeriv (TauCeti.PDE.dirichletEnergyForm Ω)
          (TauCeti.PDE.partialBoundaryTraceL hd hΩ Γ_D) uTheta lamTheta‖ ^ 2 +
        ‖lagrangianDualDeriv (TauCeti.PDE.partialBoundaryTraceL hd hΩ Γ_D) g_D uTheta‖ ^ 2 +
        sobolevMAEDataLoss Ω uTrue uTheta := rfl

/-- Nonnegativity of `sobolevHybridCost`. -/
theorem sobolevHybridCost_nonneg {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ_D : Set (EuclideanSpace ℝ (Fin d)))
    (g_D : Lp ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ_D))
    (uTrue uTheta : TauCeti.W1p volume Ω 2)
    (lamTheta : Lp ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ_D)) :
    0 ≤ sobolevHybridCost hd hΩ Γ_D g_D uTrue uTheta lamTheta :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sobolevMAEDataLoss_nonneg Ω uTrue uTheta)

/-- **Exact Zero-Cost Characterization of `sobolevHybridCost`**: on any bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`0 < d`), the hybrid cost vanishes at `(uTheta, lamTheta)` if and only if
`(uTheta, lamTheta)` is a global saddle point of the Sobolev boundary Lagrangian and
`TauCeti.W1p.value uTheta = TauCeti.W1p.value uTrue`. -/
theorem sobolevHybridCost_eq_zero_iff {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ_D : Set (EuclideanSpace ℝ (Fin d)))
    (g_D : Lp ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ_D))
    (uTrue uTheta : TauCeti.W1p volume Ω 2)
    (lamTheta : Lp ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ_D)) :
    sobolevHybridCost hd hΩ Γ_D g_D uTrue uTheta lamTheta = 0 ↔
      IsLagrangianSaddlePoint
          (abstractBoundaryLagrangian (TauCeti.PDE.dirichletEnergyForm Ω)
            (TauCeti.PDE.partialBoundaryTraceL hd hΩ Γ_D) g_D)
          uTheta lamTheta ∧
        TauCeti.W1p.value uTheta = TauCeti.W1p.value uTrue := by
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hpsd : ∀ w : TauCeti.W1p volume Ω 2, 0 ≤ TauCeti.PDE.dirichletEnergyForm Ω w w := fun w ↦ by
    rw [TauCeti.PDE.dirichletEnergyForm_self]; exact sq_nonneg _
  rw [sobolevHybridCost_def,
    ← primal_add_dual_deriv_norm_sq_eq_zero_iff (TauCeti.PDE.dirichletEnergyForm_symm Ω) hpsd,
    ← sobolevMAEDataLoss_eq_zero_iff hbdd uTrue uTheta]
  have hnn1 : 0 ≤ ‖lagrangianPrimalDeriv (TauCeti.PDE.dirichletEnergyForm Ω)
      (TauCeti.PDE.partialBoundaryTraceL hd hΩ Γ_D) uTheta lamTheta‖ ^ 2 +
      ‖lagrangianDualDeriv (TauCeti.PDE.partialBoundaryTraceL hd hΩ Γ_D) g_D uTheta‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnn2 : 0 ≤ sobolevMAEDataLoss Ω uTrue uTheta := sobolevMAEDataLoss_nonneg Ω uTrue uTheta
  exact ⟨fun h ↦ ⟨le_antisymm (by linarith) hnn1, le_antisymm (by linarith) hnn2⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2, add_zero]⟩

/-- Upgraded zero-cost characterization in `W^{1,2}(Ω)`: zero hybrid cost implies `uTheta = uTrue`
in `W^{1,2}(Ω)` and saddle-point optimality of `(uTrue, lamTheta)`. -/
theorem sobolevHybridCost_eq_zero_iff_eq_uTrue {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ_D : Set (EuclideanSpace ℝ (Fin d)))
    (g_D : Lp ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ_D))
    (uTrue uTheta : TauCeti.W1p volume Ω 2)
    (lamTheta : Lp ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ_D)) :
    sobolevHybridCost hd hΩ Γ_D g_D uTrue uTheta lamTheta = 0 ↔
      IsLagrangianSaddlePoint
          (abstractBoundaryLagrangian (TauCeti.PDE.dirichletEnergyForm Ω)
            (TauCeti.PDE.partialBoundaryTraceL hd hΩ Γ_D) g_D)
          uTrue lamTheta ∧
        uTheta = uTrue := by
  rw [sobolevHybridCost_eq_zero_iff]
  refine ⟨fun ⟨hs, hval⟩ ↦ ?_, fun ⟨hs, heq⟩ ↦ ⟨heq ▸ hs, congrArg TauCeti.W1p.value heq⟩⟩
  have heq : uTheta = uTrue := TauCeti.W1p.ext_value hval
  exact ⟨heq ▸ hs, heq⟩

/-- Every primal component `uStar` of a saddle point `(uStar, lamStar)` of the Sobolev boundary
Lagrangian satisfies the weak mixed-Dirichlet PDE (`partialBoundaryTraceL uStar = g_D` and
`dirichletEnergyForm Ω uStar v₀ = 0` for all `v₀ ∈ H¹(Ω, Γ_D)`). -/
theorem weakMixedDirichlet_of_isLagrangianSaddlePoint {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ_D : Set (EuclideanSpace ℝ (Fin d))}
    {g_D : Lp ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ_D)}
    {uStar : TauCeti.W1p volume Ω 2}
    {lamStar : Lp ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ_D)}
    (hs : IsLagrangianSaddlePoint
      (abstractBoundaryLagrangian (TauCeti.PDE.dirichletEnergyForm Ω)
        (TauCeti.PDE.partialBoundaryTraceL hd hΩ Γ_D) g_D)
      uStar lamStar) :
    TauCeti.PDE.partialBoundaryTraceL hd hΩ Γ_D uStar = g_D ∧
      ∀ v₀ ∈ TauCeti.PDE.scalarMixedDirichletSubmodule hd hΩ Γ_D,
        TauCeti.PDE.dirichletEnergyForm Ω uStar v₀ = 0 := by
  have hpsd : ∀ w : TauCeti.W1p volume Ω 2, 0 ≤ TauCeti.PDE.dirichletEnergyForm Ω w w := fun w ↦ by
    rw [TauCeti.PDE.dirichletEnergyForm_self]; exact sq_nonneg _
  rw [TauCeti.PDE.scalarMixedDirichletSubmodule_def]
  exact abstractWeakDirichlet_of_isLagrangianSaddlePoint (TauCeti.PDE.dirichletEnergyForm_symm Ω)
    hpsd hs

/-- **Unique Weak Mixed-Dirichlet Variational Solvability on `PartialTraceSpace`**: on a
preconnected bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) with
`0 < euclideanSurfaceMeasure Ω Γ_D`, for every quotient trace datum
`φ : TauCeti.PDE.PartialTraceSpace hd hΩ Γ_D` and interior forcing
`ℓ : StrongDual ℝ (TauCeti.PDE.partialTraceQuotL hd hΩ Γ_D).ker`, there exists a unique
`u ∈ W^{1,2}(Ω)` with `partialTraceQuotL hd hΩ Γ_D u = φ` and
`dirichletEnergyForm Ω u v₀ = ℓ v₀` for all `v₀ ∈ H¹(Ω, Γ_D)`. -/
theorem existsUnique_weakMixedDirichlet_quot {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ_D : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ_D)
    (φ : TauCeti.PDE.PartialTraceSpace hd hΩ Γ_D)
    (ℓ : StrongDual ℝ (TauCeti.PDE.partialTraceQuotL hd hΩ Γ_D).ker) :
    ∃! u : TauCeti.W1p volume Ω 2,
      TauCeti.PDE.partialTraceQuotL hd hΩ Γ_D u = φ ∧
        ∀ v₀ : (TauCeti.PDE.partialTraceQuotL hd hΩ Γ_D).ker,
          TauCeti.PDE.dirichletEnergyForm Ω u v₀ = ℓ v₀ :=
  IsCoercive.existsUnique_dirichlet
    (TauCeti.PDE.isCoercive_zeroTraceForm_partialTraceQuot hd hΩ Γ_D hconn hΓ)
    (TauCeti.PDE.partialTraceQuotL_surjective hd hΩ Γ_D) φ ℓ

/-- **Unique Weak Mixed-Dirichlet Solvability and Constrained Energy Minimization on
`W^{1,2}(Ω)`**: on a preconnected bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) with
`0 < euclideanSurfaceMeasure Ω Γ_D`, for every trace-compatible boundary datum `g_D = γ_{Γ_D} w_D`
there exists a unique weak mixed-Dirichlet harmonic solution `uStar ∈ W^{1,2}(Ω)` satisfying
`partialBoundaryTraceL hd hΩ Γ_D uStar = g_D` and `dirichletEnergyForm Ω uStar v₀ = 0` for all
`v₀ ∈ scalarMixedDirichletSubmodule hd hΩ Γ_D`; moreover, `uStar` minimizes
`v ↦ dirichletEnergyForm Ω v v` among all `v ∈ W^{1,2}(Ω)` with trace `g_D` on `Γ_D`. -/
theorem existsUnique_weakMixedDirichlet_of_trace_eq {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ_D : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ_D)
    {g_D : Lp ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ_D)}
    {w_D : TauCeti.W1p volume Ω 2}
    (hw_D : TauCeti.PDE.partialBoundaryTraceL hd hΩ Γ_D w_D = g_D) :
    ∃! uStar : TauCeti.W1p volume Ω 2,
      TauCeti.PDE.partialBoundaryTraceL hd hΩ Γ_D uStar = g_D ∧
        (∀ v₀ ∈ TauCeti.PDE.scalarMixedDirichletSubmodule hd hΩ Γ_D,
          TauCeti.PDE.dirichletEnergyForm Ω uStar v₀ = 0) ∧
        ∀ v : TauCeti.W1p volume Ω 2,
          TauCeti.PDE.partialBoundaryTraceL hd hΩ Γ_D v = g_D →
            TauCeti.PDE.dirichletEnergyForm Ω uStar uStar ≤
              TauCeti.PDE.dirichletEnergyForm Ω v v := by
  rw [TauCeti.PDE.scalarMixedDirichletSubmodule_def]
  exact existsUnique_harmonic_of_factor_quot (TauCeti.PDE.dirichletEnergyForm_symm Ω)
    (TauCeti.PDE.isCoercive_zeroTraceForm_partialBoundaryTrace hd hΩ hconn hΓ)
    (TauCeti.PDE.isCoercive_zeroTraceForm_partialTraceQuot hd hΩ Γ_D hconn hΓ)
    (TauCeti.PDE.partialTraceQuotL_surjective hd hΩ Γ_D)
    (TauCeti.PDE.partialTraceQuotL_eq_zero_iff hd hΩ Γ_D) hw_D

end SobolevHybridCost

/-! ### Section 7: Non-Vacuity Witnesses on 2D/3D Mixed-Boundary Electrostatic Domains -/

section NonVacuity

private theorem coord_proj_contDiff_grad_laplacian {d : ℕ} (k : Fin d) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ y k) x = EuclideanSpace.single k 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin d) ↦ y k) x = 0) := by
  let L0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hcd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) := L0.contDiff
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin d),
      gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ y k) x = EuclideanSpace.single k 1 := fun x ↦ by
    have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y k)
        (InnerProductSpace.toDual ℝ _ (EuclideanSpace.single k 1)) x :=
      L0.hasFDerivAt.congr_fderiv (by ext v; simp [L0, EuclideanSpace.inner_single_left])
    exact HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr hf)
  refine ⟨hcd, hgrad, fun x ↦ ?_⟩
  rw [← TauCeti.PDE.divVec_gradient_eq_laplacian hcd.contDiffAt, funext hgrad]
  have h0 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦
      (EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin d))) x = 0 := by simp
  rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ), h0]
  simp

/-- **Non-vacuity witness 1 (Smooth 2D Disk Saddle Point)**: on the smooth bounded domain
`Metric.ball 0 1 ⊆ ℝ²`, there exist a global smooth defining function `ρ` and a non-constant
harmonic potential `uStar(x) = x₀` with strictly positive Dirichlet energy such that
`(uStar, fun x ↦ 2 * ⟪gradient uStar x, gradient ρ x⟫_ℝ)` is a saddle point of
`pureDirichletLagrangian (Metric.ball 0 1) uStar`. -/
theorem exists_smoothDisk_saddlePoint_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let uStar : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    ∃ ρ : EuclideanSpace ℝ (Fin 2) → ℝ,
      0 < dirichletEnergyIntegral Ω uStar ∧
      IsLagrangianSaddlePointOn {u | ContDiff ℝ 1 u} {lam | Continuous lam}
        (pureDirichletLagrangian Ω uStar) uStar
        (fun x ↦ 2 * ⟪gradient uStar x, gradient ρ x⟫_ℝ) := by
  intro Ω uStar
  have hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω :=
    TauCeti.PDE.isSmoothBoundedDomain_ball 0 zero_lt_one
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, -, hρ_grad⟩ :=
    TauCeti.PDE.exists_globalSmoothDefiningFunction (le_rfl : 2 ≤ 2) hΩ
  obtain ⟨hu_cd, hgrad_u, hlap_u⟩ := coord_proj_contDiff_grad_laplacian (0 : Fin 2)
  have henergy_pos : 0 < dirichletEnergyIntegral Ω uStar := by
    rw [dirichletEnergyIntegral_def]
    have h1 : ∀ x : EuclideanSpace ℝ (Fin 2), ‖gradient uStar x‖ ^ 2 = 1 := fun x ↦ by
      rw [hgrad_u x, PiLp.norm_single, norm_one, one_pow]
    simp_rw [h1]
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      measure_ball_lt_top.ne
  exact ⟨ρ, henergy_pos,
    isLagrangianSaddlePointOn_pureDirichletLagrangian (le_rfl : 2 ≤ 2) hΩ hρ_cd hρ_pos hρ_zero
      (fun x hx ↦ (hρ_grad x hx).1) hu_cd (fun x _ ↦ hlap_u x) (fun _ _ ↦ rfl)⟩

/-- **Non-vacuity witness 2 (Mixed-Boundary Unit Cube `(0, 1)^d` Electrostatic Potential)**:
on `(0, 1)^d` (`2 ≤ d`, covering both 2D and 3D boxes), the linear electrostatic potential
`uStar(x) = x₀` with Dirichlet conditions on the two `x₀`-faces `D = {inl 0, inr 0}` and
homogeneous Neumann conditions on all remaining `2(d - 1)` faces satisfies the polyhedral
saddle-point theorem with `0 < dirichletEnergyIntegral`. -/
theorem exists_unitCube_mixedBoundary_saddlePoint_witness {d : ℕ} (hd : 2 ≤ d) :
    let ν := TauCeti.unitCubeNormal d
    let c := TauCeti.unitCubeThreshold d
    let k₀ : Fin d := ⟨0, by omega⟩
    let D : Finset (Fin d ⊕ Fin d) := {Sum.inl k₀, Sum.inr k₀}
    let uStar : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x k₀
    D.card = 2 ∧
      (Finset.univ \ D).Nonempty ∧
      0 < dirichletEnergyIntegral (TauCeti.openPolyhedron ν c) uStar ∧
      IsLagrangianSaddlePointOn {u | ContDiff ℝ 1 u} univ
        (polyhedronBoundaryLagrangian ν c D uStar) uStar
        (fun i x ↦ -2 * ⟪gradient uStar x, ν i⟫_ℝ) := by
  intro ν c k₀ D uStar
  have hk₁ : (⟨1, by omega⟩ : Fin d) ≠ k₀ := fun h ↦ by
    have := congrArg Fin.val h; norm_num [k₀] at this
  have hcard : D.card = 2 := Finset.card_pair (by simp)
  have hcomp_ne : (Finset.univ \ D).Nonempty :=
    ⟨Sum.inl ⟨1, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [D, hk₁]⟩⟩
  obtain ⟨hu_cd, hgrad_u, hlap_u⟩ := coord_proj_contDiff_grad_laplacian k₀
  have hbc_N : ∀ i, i ∉ D → ∀ x ∈ TauCeti.polyhedronFacet ν c i,
      ⟪gradient uStar x, ν i⟫_ℝ = 0 := by
    intro i hi x _
    rw [hgrad_u x]
    rcases i with m | m
    · have hm : m ≠ k₀ := fun h ↦ hi (by simp [D, h])
      change ⟪EuclideanSpace.single k₀ (1 : ℝ), EuclideanSpace.single m (1 : ℝ)⟫_ℝ = 0
      simp [EuclideanSpace.inner_single_left, hm.symm]
    · have hm : m ≠ k₀ := fun h ↦ hi (by simp [D, h])
      change ⟪EuclideanSpace.single k₀ (1 : ℝ), -EuclideanSpace.single m (1 : ℝ)⟫_ℝ = 0
      simp [EuclideanSpace.inner_single_left, hm.symm]
  obtain ⟨⟨x₀, hx₀⟩, hbdd⟩ := TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube d
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (TauCeti.isOpen_openPolyhedron ν c) x₀ hx₀
  have henergy_pos : 0 < dirichletEnergyIntegral (TauCeti.openPolyhedron ν c) uStar := by
    rw [dirichletEnergyIntegral_def]
    have h1 : ∀ x : EuclideanSpace ℝ (Fin d), ‖gradient uStar x‖ ^ 2 = 1 := fun x ↦ by
      rw [hgrad_u x, PiLp.norm_single, norm_one, one_pow]
    simp_rw [h1]
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    have hpos_m : 0 < volume (TauCeti.openPolyhedron ν c) :=
      (Metric.measure_ball_pos volume x₀ hr).trans_le (measure_mono hball)
    exact ENNReal.toReal_pos hpos_m.ne' hbdd.measure_lt_top.ne
  exact ⟨hcard, hcomp_ne, henergy_pos,
    isLagrangianSaddlePointOn_polyhedronBoundaryLagrangian (TauCeti.norm_unitCubeNormal d)
      (TauCeti.pairwise_ne_unitCubeNormal d) c hbdd D hu_cd (fun x _ ↦ hlap_u x)
      (fun _ _ _ _ ↦ rfl) hbc_N⟩

/-- **Non-vacuity witness 3 (Sobolev `W^{1,2}(Ω)` Hybrid Cost on the 2D Unit Disk)**:
on `Ω = B(0, 1) ⊆ ℝ²`, `sobolevHybridCost` vanishes at the exact constant potential `uTrue = 1`
with `lamTheta = 0` and is strictly positive at `uTheta = 0`. -/
theorem sobolevHybridCost_unitBall_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let Γ_D := frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    let uTrue : TauCeti.W1p volume Ω 2 := TauCeti.PDE.constW1p measure_ball_lt_top 1
    ∃ hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      let g_D := TauCeti.PDE.partialBoundaryTraceL zero_lt_two hLip Γ_D uTrue
      sobolevHybridCost zero_lt_two hLip Γ_D g_D uTrue uTrue 0 = 0 ∧
        0 < sobolevHybridCost zero_lt_two hLip Γ_D g_D uTrue 0 0 := by
  intro Ω Γ_D uTrue
  have hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (TauCeti.PDE.isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one one_pos
      0).isBoundedLipschitzDomain
  have hpsd : ∀ w : TauCeti.W1p volume Ω 2, 0 ≤ TauCeti.PDE.dirichletEnergyForm Ω w w :=
    fun w ↦ by rw [TauCeti.PDE.dirichletEnergyForm_self]; exact sq_nonneg _
  have ha0 : ∀ v : TauCeti.W1p volume Ω 2, TauCeti.PDE.dirichletEnergyForm Ω uTrue v = 0 :=
    fun v ↦ by
      rw [TauCeti.PDE.dirichletEnergyForm_apply,
        TauCeti.PDE.gradient_constW1p measure_ball_lt_top 1, inner_zero_left]
  refine ⟨hLip, ?_, ?_⟩
  · rw [sobolevHybridCost_eq_zero_iff_eq_uTrue]
    exact ⟨isLagrangianSaddlePoint_zero_multiplier (TauCeti.PDE.dirichletEnergyForm_symm Ω) hpsd _
      ha0 rfl, rfl⟩
  · refine lt_of_le_of_ne (sobolevHybridCost_nonneg zero_lt_two hLip Γ_D _ uTrue 0 0) ?_
    intro hzero
    obtain ⟨-, heq⟩ := (sobolevHybridCost_eq_zero_iff_eq_uTrue zero_lt_two hLip Γ_D _
      uTrue 0 0).mp hzero.symm
    have hnorm0 : ‖uTrue‖ ^ 2 = 0 := by
      rw [← heq, norm_zero, zero_pow two_ne_zero]
    have hnorm_pos : 0 < ‖uTrue‖ ^ 2 := by
      rw [TauCeti.PDE.norm_constW1p_sq, one_pow, one_mul]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
        measure_ball_lt_top.ne
    linarith

end NonVacuity

end Papers.arxiv_2410_02819

end
