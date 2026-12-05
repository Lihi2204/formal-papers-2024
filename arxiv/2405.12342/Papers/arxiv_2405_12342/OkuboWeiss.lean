module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Covington, Nan Chen, Stephen
   Wiggins, Evelyn Lunasin, "Probabilistic Eddy Identification with Uncertainty Quantification",
   arXiv:2405.12342, https://arxiv.org/abs/2405.12342. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import PaperLib.Analysis.PDE.PlanarBiotSavart

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Connected.LocallyConnected

/-!
# The Okubo–Weiss Eddy Diagnostic, Frame Invariance, Basin Topology, and Vortex Benchmarks

This module formalizes the deterministic Eulerian eddy diagnostic theory based on the planar
Okubo–Weiss (OW) parameter on `EuclideanSpace ℝ (Fin 2)` inside `Papers.arxiv_2405_12342`,
building directly on `TauCeti.PDE.pointwiseDiv`, `TauCeti.PDE.IsClassicalDivergenceFreeOn`, and
`TauCeti.PDE.scalarCurl2D`:

1. **Planar basis and velocity partial derivatives**: `planarBasisX`, `planarBasisY`, `planarVec`,
   `velPartialUX`, `velPartialUY`, `velPartialVX`, and `velPartialVY`.
2. **Strains and Okubo–Weiss identities**: `normalStrain`, `shearStrain`, `okuboWeiss` (defined
   via `TauCeti.PDE.scalarCurl2D`), `okuboWeiss_lt_zero_iff`, expanded and solenoidal forms,
   `okuboWeiss_eq_pointwiseDiv_sq_sub_four_det`, `okuboWeiss_galilean`, and
   `okuboWeiss_conj_linearIsometryEquiv`.
3. **Spatial threshold, eddy cores, connected basins, and eddy area**:
   `spatialNormalizedMeasure`, `spatialOWStdDev`, `standardOWThreshold`, `eddySublevelSet`,
   `eddyContour`, `IsEddyCore`, `IsStrictEddyCore`, `eddyBasin`, `eddySize`,
   `frontier_eddyBasin_subset_eddyContour`, and `eddySize_pos_of_okuboWeiss_lt`.
4. **Analytical non-vacuity benchmarks**: `rigidRotationVel`, `hyperbolicStrainVel`, and
   `gaussianEddyVel`.

## Main declarations

* `Papers.arxiv_2405_12342.planarBasisX`, `Papers.arxiv_2405_12342.planarBasisY`,
  `Papers.arxiv_2405_12342.planarVec`
* `Papers.arxiv_2405_12342.velPartialUX`, `Papers.arxiv_2405_12342.velPartialUY`,
  `Papers.arxiv_2405_12342.velPartialVX`, `Papers.arxiv_2405_12342.velPartialVY`
* `Papers.arxiv_2405_12342.normalStrain`, `Papers.arxiv_2405_12342.shearStrain`,
  `Papers.arxiv_2405_12342.okuboWeiss`, `Papers.arxiv_2405_12342.okuboWeiss_lt_zero_iff`
* `Papers.arxiv_2405_12342.okuboWeiss_eq_normalStrain_sq_add`,
  `Papers.arxiv_2405_12342.okuboWeiss_eq_expanded`,
  `Papers.arxiv_2405_12342.okuboWeiss_of_pointwiseDiv_eq_zero`,
  `Papers.arxiv_2405_12342.okuboWeiss_eq_pointwiseDiv_sq_sub_four_det`,
  `Papers.arxiv_2405_12342.okuboWeiss_galilean`,
  `Papers.arxiv_2405_12342.okuboWeiss_conj_linearIsometryEquiv`
* `Papers.arxiv_2405_12342.spatialNormalizedMeasure`,
  `Papers.arxiv_2405_12342.spatialOWStdDev`,
  `Papers.arxiv_2405_12342.standardOWThreshold`,
  `Papers.arxiv_2405_12342.eddySublevelSet`, `Papers.arxiv_2405_12342.eddyContour`,
  `Papers.arxiv_2405_12342.IsEddyCore`, `Papers.arxiv_2405_12342.IsStrictLocalMin`,
  `Papers.arxiv_2405_12342.IsStrictEddyCore`, `Papers.arxiv_2405_12342.eddyBasin`,
  `Papers.arxiv_2405_12342.eddySize`,
  `Papers.arxiv_2405_12342.frontier_eddyBasin_subset_eddyContour`,
  `Papers.arxiv_2405_12342.eddySize_pos_of_okuboWeiss_lt`
* `Papers.arxiv_2405_12342.rigidRotationVel`, `Papers.arxiv_2405_12342.hyperbolicStrainVel`,
  `Papers.arxiv_2405_12342.gaussianEddyVel`,
  `Papers.arxiv_2405_12342.okuboWeiss_gaussianEddyVel`,
  `Papers.arxiv_2405_12342.isStrictEddyCore_gaussianEddyVel_zero`,
  `Papers.arxiv_2405_12342.eddySize_gaussianEddyVel_zero_pos`

## Source correspondence

* Source file: `draft_PhysicaD.tex` (`arXiv:2405.12342`).
* Section 2.4 (, `\eqref{eqn:OW1}`, `\eqref{eqn:OW2}`, lines 164–181):
  `normalStrain`, `shearStrain`, `TauCeti.PDE.scalarCurl2D`, `okuboWeiss`,
  `okuboWeiss_lt_zero_iff`, `spatialOWStdDev`, `standardOWThreshold`, `eddySublevelSet`,
  `eddyContour`, `IsEddyCore`.
* Section 4.1 (, line 236): `okuboWeiss_galilean`,
  `okuboWeiss_conj_linearIsometryEquiv`.
* Sections 4.5–4.6 (, lines 304 and 323): `IsEddyCore`,
  `IsStrictEddyCore`, `eddyBasin`, `eddySize`, `frontier_eddyBasin_subset_eddyContour`,
  `eddySize_pos_of_okuboWeiss_lt`.
* Appendix E (, lines 608–614 and 636–639):
  `okuboWeiss_eq_normalStrain_sq_add`, `okuboWeiss_eq_expanded`,
  `okuboWeiss_of_pointwiseDiv_eq_zero`, `okuboWeiss_eq_pointwiseDiv_sq_sub_four_det`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_12342

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Topology

/-! ### 1. Planar Basis, Two-Component Vectors, and Velocity Partial Derivatives -/

/-- First standard orthonormal basis vector $e_0 = (1, 0)$ of $\mathbb{R}^2$. -/
def planarBasisX : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
theorem planarBasisX_def : planarBasisX = EuclideanSpace.single 0 1 := by rfl
@[simp, grind =] theorem planarBasisX_apply_zero : planarBasisX 0 = 1 := by simp [planarBasisX_def]
@[simp, grind =] theorem planarBasisX_apply_one : planarBasisX 1 = 0 := by simp [planarBasisX_def]

/-- Second standard orthonormal basis vector $e_1 = (0, 1)$ of $\mathbb{R}^2$. -/
def planarBasisY : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
theorem planarBasisY_def : planarBasisY = EuclideanSpace.single 1 1 := by rfl
@[simp, grind =] theorem planarBasisY_apply_zero : planarBasisY 0 = 0 := by simp [planarBasisY_def]
@[simp, grind =] theorem planarBasisY_apply_one : planarBasisY 1 = 1 := by simp [planarBasisY_def]

/-- Two-component Euclidean vector $(u_1, u_2) \in \mathbb{R}^2$ equipped with the $L^2$ norm. -/
def planarVec (u₁ u₂ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u₁, u₂]
theorem planarVec_def (u₁ u₂ : ℝ) : planarVec u₁ u₂ = WithLp.toLp 2 ![u₁, u₂] := by rfl
@[simp, grind =] theorem planarVec_apply_zero (u₁ u₂ : ℝ) : planarVec u₁ u₂ 0 = u₁ := by rfl
@[simp, grind =] theorem planarVec_apply_one (u₁ u₂ : ℝ) : planarVec u₁ u₂ 1 = u₂ := by rfl

/-- Coordinate reconstruction of any vector in `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarVec_coords (x : EuclideanSpace ℝ (Fin 2)) : planarVec (x 0) (x 1) = x := by
  ext i; fin_cases i <;> rfl

/-- Expansion of `planarVec u₁ u₂` along `planarBasisX` and `planarBasisY`. -/
theorem planarVec_eq_smul_add_smul (u₁ u₂ : ℝ) :
    planarVec u₁ u₂ = u₁ • planarBasisX + u₂ • planarBasisY := by ext i; fin_cases i <;> simp

private lemma norm_sq_eq_coord_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp

/-- Squared Euclidean norm of `planarVec u₁ u₂`. -/
@[simp, grind =] theorem norm_planarVec_sq (u₁ u₂ : ℝ) :
    ‖planarVec u₁ u₂‖ ^ 2 = u₁ ^ 2 + u₂ ^ 2 := by rw [norm_sq_eq_coord_sq]; simp

@[simp, grind =] theorem planarVec_zero_zero : planarVec 0 0 = 0 := by ext i; fin_cases i <;> simp
@[simp, grind =] theorem planarVec_add (a b c d : ℝ) :
    planarVec (a + c) (b + d) = planarVec a b + planarVec c d := by ext i; fin_cases i <;> simp
@[simp, grind =] theorem smul_planarVec (c a b : ℝ) :
    c • planarVec a b = planarVec (c * a) (c * b) := by ext i; fin_cases i <;> simp
@[simp, grind =] theorem neg_planarVec (a b : ℝ) :
    -planarVec a b = planarVec (-a) (-b) := by ext i; fin_cases i <;> simp

/-- Fréchet derivative of $y \mapsto (f(y), g(y))$ from scalar `HasFDerivAt` witnesses. -/
theorem hasFDerivAt_planarVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ planarVec (f y) (g y))
      (f'.smulRight planarBasisX + g'.smulRight planarBasisY) x := by
  simp_rw [planarVec_eq_smul_add_smul]; exact (hf.smul_const planarBasisX).add (hg.smul_const _)

/-- $C^n$-smoothness of $y \mapsto (f(y), g(y))$ from $C^n$-smoothness of its components. -/
theorem contDiff_planarVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun y ↦ planarVec (f y) (g y)) := by
  simp_rw [planarVec_eq_smul_add_smul]; exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

section VelocityPartials

variable (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))

/-- Partial derivative $\partial u_0 / \partial x_0$ of the first velocity component at $x$. -/
def velPartialUX : ℝ := (fderiv ℝ u x planarBasisX) 0
/-- Partial derivative $\partial u_0 / \partial x_1$ of the first velocity component at $x$. -/
def velPartialUY : ℝ := (fderiv ℝ u x planarBasisY) 0
/-- Partial derivative $\partial u_1 / \partial x_0$ of the second velocity component at $x$. -/
def velPartialVX : ℝ := (fderiv ℝ u x planarBasisX) 1
/-- Partial derivative $\partial u_1 / \partial x_1$ of the second velocity component at $x$. -/
def velPartialVY : ℝ := (fderiv ℝ u x planarBasisY) 1

theorem velPartialUX_def : velPartialUX u x = (fderiv ℝ u x planarBasisX) 0 := by rfl
theorem velPartialUY_def : velPartialUY u x = (fderiv ℝ u x planarBasisY) 0 := by rfl
theorem velPartialVX_def : velPartialVX u x = (fderiv ℝ u x planarBasisX) 1 := by rfl
theorem velPartialVY_def : velPartialVY u x = (fderiv ℝ u x planarBasisY) 1 := by rfl

@[simp, grind =] theorem velPartialUX_zero : velPartialUX 0 x = 0 := by simp [velPartialUX_def]
@[simp, grind =] theorem velPartialUY_zero : velPartialUY 0 x = 0 := by simp [velPartialUY_def]
@[simp, grind =] theorem velPartialVX_zero : velPartialVX 0 x = 0 := by simp [velPartialVX_def]
@[simp, grind =] theorem velPartialVY_zero : velPartialVY 0 x = 0 := by simp [velPartialVY_def]

@[simp, grind =] theorem velPartialUX_neg : velPartialUX (-u) x = -velPartialUX u x := by
  simp [velPartialUX_def, fderiv_neg]
@[simp, grind =] theorem velPartialUY_neg : velPartialUY (-u) x = -velPartialUY u x := by
  simp [velPartialUY_def, fderiv_neg]
@[simp, grind =] theorem velPartialVX_neg : velPartialVX (-u) x = -velPartialVX u x := by
  simp [velPartialVX_def, fderiv_neg]
@[simp, grind =] theorem velPartialVY_neg : velPartialVY (-u) x = -velPartialVY u x := by
  simp [velPartialVY_def, fderiv_neg]

end VelocityPartials

@[simp] theorem velPartialUX_const (c x : EuclideanSpace ℝ (Fin 2)) :
    velPartialUX (fun _ ↦ c) x = 0 := by simp [velPartialUX_def]
@[simp] theorem velPartialUY_const (c x : EuclideanSpace ℝ (Fin 2)) :
    velPartialUY (fun _ ↦ c) x = 0 := by simp [velPartialUY_def]
@[simp] theorem velPartialVX_const (c x : EuclideanSpace ℝ (Fin 2)) :
    velPartialVX (fun _ ↦ c) x = 0 := by simp [velPartialVX_def]
@[simp] theorem velPartialVY_const (c x : EuclideanSpace ℝ (Fin 2)) :
    velPartialVY (fun _ ↦ c) x = 0 := by simp [velPartialVY_def]

section VelocityPartialsSmul
variable (c : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
  (x : EuclideanSpace ℝ (Fin 2))
@[simp, grind =] theorem velPartialUX_const_smul :
    velPartialUX (c • u) x = c * velPartialUX u x := by
  simp [velPartialUX_def, fderiv_const_smul_field]
@[simp, grind =] theorem velPartialUY_const_smul :
    velPartialUY (c • u) x = c * velPartialUY u x := by
  simp [velPartialUY_def, fderiv_const_smul_field]
@[simp, grind =] theorem velPartialVX_const_smul :
    velPartialVX (c • u) x = c * velPartialVX u x := by
  simp [velPartialVX_def, fderiv_const_smul_field]
@[simp, grind =] theorem velPartialVY_const_smul :
    velPartialVY (c • u) x = c * velPartialVY u x := by
  simp [velPartialVY_def, fderiv_const_smul_field]
end VelocityPartialsSmul

section VelocityPartialsAdd
variable {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
@[simp, grind =] theorem velPartialUX_add
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    velPartialUX (u + v) x = velPartialUX u x + velPartialUX v x := by
  simp [velPartialUX_def, fderiv_add hu hv]
@[simp, grind =] theorem velPartialUY_add
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    velPartialUY (u + v) x = velPartialUY u x + velPartialUY v x := by
  simp [velPartialUY_def, fderiv_add hu hv]
@[simp, grind =] theorem velPartialVX_add
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    velPartialVX (u + v) x = velPartialVX u x + velPartialVX v x := by
  simp [velPartialVX_def, fderiv_add hu hv]
@[simp, grind =] theorem velPartialVY_add
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    velPartialVY (u + v) x = velPartialVY u x + velPartialVY v x := by
  simp [velPartialVY_def, fderiv_add hu hv]
end VelocityPartialsAdd

/-- Evaluation of all four velocity partial derivatives from component `HasFDerivAt` witnesses. -/
theorem velPartials_of_hasFDerivAt_planarVec {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f' g' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    velPartialUX (fun y ↦ planarVec (f y) (g y)) x = f' planarBasisX ∧
    velPartialUY (fun y ↦ planarVec (f y) (g y)) x = f' planarBasisY ∧
    velPartialVX (fun y ↦ planarVec (f y) (g y)) x = g' planarBasisX ∧
    velPartialVY (fun y ↦ planarVec (f y) (g y)) x = g' planarBasisY := by
  have hd := (hasFDerivAt_planarVec hf hg).fderiv
  simp [velPartialUX_def, velPartialUY_def, velPartialVX_def, velPartialVY_def, hd]

/-! ### 2. Strains, Okubo–Weiss Parameter, and Frame Invariance -/

section OWDefs

variable (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))

/-- Normal strain $s_{\mathrm{n}}(x) = u_x(x) - v_y(x)$ of a planar velocity field. -/
def normalStrain : ℝ := velPartialUX u x - velPartialVY u x
/-- Shear strain $s_{\mathrm{s}}(x) = v_x(x) + u_y(x)$ of a planar velocity field. -/
def shearStrain : ℝ := velPartialVX u x + velPartialUY u x
/-- The Okubo–Weiss parameter
$\mathrm{OW}(u)(x) = s_{\mathrm{n}}(x)^2 + s_{\mathrm{s}}(x)^2 -
(\mathrm{curl}_{2\mathrm{D}}\,u(x))^2$. -/
def okuboWeiss : ℝ :=
  normalStrain u x ^ 2 + shearStrain u x ^ 2 - TauCeti.PDE.scalarCurl2D u x ^ 2

theorem normalStrain_def : normalStrain u x = velPartialUX u x - velPartialVY u x := by rfl
theorem shearStrain_def : shearStrain u x = velPartialVX u x + velPartialUY u x := by rfl
theorem okuboWeiss_def :
    okuboWeiss u x =
      normalStrain u x ^ 2 + shearStrain u x ^ 2 - TauCeti.PDE.scalarCurl2D u x ^ 2 := by rfl

@[simp, grind =] theorem normalStrain_zero : normalStrain 0 x = 0 := by simp [normalStrain_def]
@[simp, grind =] theorem shearStrain_zero : shearStrain 0 x = 0 := by simp [shearStrain_def]
@[simp, grind =] theorem okuboWeiss_zero : okuboWeiss 0 x = 0 := by simp [okuboWeiss_def]

@[simp, grind =] theorem normalStrain_neg : normalStrain (-u) x = -normalStrain u x := by
  simp only [normalStrain_def, velPartialUX_neg, velPartialVY_neg]; ring
@[simp, grind =] theorem shearStrain_neg : shearStrain (-u) x = -shearStrain u x := by
  simp only [shearStrain_def, velPartialVX_neg, velPartialUY_neg]; ring
@[simp, grind =] theorem okuboWeiss_neg : okuboWeiss (-u) x = okuboWeiss u x := by
  simp [okuboWeiss_def, TauCeti.PDE.scalarCurl2D_neg]

end OWDefs

@[simp] theorem normalStrain_const (c x : EuclideanSpace ℝ (Fin 2)) :
    normalStrain (fun _ ↦ c) x = 0 := by simp [normalStrain_def]
@[simp] theorem shearStrain_const (c x : EuclideanSpace ℝ (Fin 2)) :
    shearStrain (fun _ ↦ c) x = 0 := by simp [shearStrain_def]
@[simp] theorem okuboWeiss_const (c x : EuclideanSpace ℝ (Fin 2)) :
    okuboWeiss (fun _ ↦ c) x = 0 := by simp [okuboWeiss_def]

section OWSmul
variable (c : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
  (x : EuclideanSpace ℝ (Fin 2))
@[simp, grind =] theorem normalStrain_const_smul :
    normalStrain (c • u) x = c * normalStrain u x := by
  simp only [normalStrain_def, velPartialUX_const_smul, velPartialVY_const_smul]; ring
@[simp, grind =] theorem shearStrain_const_smul :
    shearStrain (c • u) x = c * shearStrain u x := by
  simp only [shearStrain_def, velPartialVX_const_smul, velPartialUY_const_smul]; ring
@[simp, grind =] theorem okuboWeiss_const_smul :
    okuboWeiss (c • u) x = c ^ 2 * okuboWeiss u x := by
  simp only [okuboWeiss_def, normalStrain_const_smul, shearStrain_const_smul,
    TauCeti.PDE.scalarCurl2D_const_smul]; ring
end OWSmul

section OWAdd
variable {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
@[simp, grind =] theorem normalStrain_add
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    normalStrain (u + v) x = normalStrain u x + normalStrain v x := by
  simp only [normalStrain_def, velPartialUX_add hu hv, velPartialVY_add hu hv]; ring
@[simp, grind =] theorem shearStrain_add
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    shearStrain (u + v) x = shearStrain u x + shearStrain v x := by
  simp only [shearStrain_def, velPartialVX_add hu hv, velPartialUY_add hu hv]; ring
end OWAdd

/-- **Vortical flow criterion.** $\mathrm{OW}(u)(x) < 0$ iff relative vorticity squared strictly
dominates total strain squared: $s_{\mathrm{n}}(x)^2 + s_{\mathrm{s}}(x)^2 <
(\mathrm{curl}_{2\mathrm{D}}\,u(x))^2$. -/
@[grind =] theorem okuboWeiss_lt_zero_iff
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} :
    okuboWeiss u x < 0 ↔
      normalStrain u x ^ 2 + shearStrain u x ^ 2 < TauCeti.PDE.scalarCurl2D u x ^ 2 := by
  rw [okuboWeiss_def, sub_lt_zero]

/-- Algebraic form $\mathrm{OW}(u)(x) = (u_x(x) - v_y(x))^2 + 4\,v_x(x)\,u_y(x)$. -/
theorem okuboWeiss_eq_normalStrain_sq_add
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    okuboWeiss u x =
      (velPartialUX u x - velPartialVY u x) ^ 2 + 4 * velPartialVX u x * velPartialUY u x := by
  rw [okuboWeiss_def, normalStrain_def, shearStrain_def, TauCeti.PDE.scalarCurl2D_def,
    ← planarBasisX_def, ← planarBasisY_def, ← velPartialVX_def, ← velPartialUY_def]; ring

/-- Expanded polynomial form $\mathrm{OW}(u) = u_x^2 - 2 u_x v_y + v_y^2 + 4 v_x u_y$. -/
theorem okuboWeiss_eq_expanded
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    okuboWeiss u x =
      velPartialUX u x ^ 2 - 2 * velPartialUX u x * velPartialVY u x +
        velPartialVY u x ^ 2 + 4 * velPartialVX u x * velPartialUY u x := by
  rw [okuboWeiss_eq_normalStrain_sq_add]; ring

/-- **Incompressible Okubo–Weiss simplification.** When $\mathrm{div}\,u(x) = 0$,
$\mathrm{OW}(u)(x) = 4\,u_x(x)^2 + 4\,v_x(x)\,u_y(x)$. -/
theorem okuboWeiss_of_pointwiseDiv_eq_zero
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hdiv : TauCeti.PDE.pointwiseDiv u x = 0) :
    okuboWeiss u x = 4 * velPartialUX u x ^ 2 + 4 * velPartialVX u x * velPartialUY u x := by
  rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, ← planarBasisX_def, ← planarBasisY_def,
    ← velPartialUX_def, ← velPartialVY_def] at hdiv
  have hvy : velPartialVY u x = -velPartialUX u x := by linarith
  rw [okuboWeiss_eq_normalStrain_sq_add, hvy]; ring

/-- Jacobian determinant $\det(D u(x)) = u_x(x)\,v_y(x) - u_y(x)\,v_x(x)$ on $\mathbb{R}^2$. -/
theorem det_fderiv_eq_velPartials
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (fderiv ℝ u x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      velPartialUX u x * velPartialVY u x - velPartialUY u x * velPartialVX u x := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, b,
    velPartialUX_def, velPartialUY_def, velPartialVX_def, velPartialVY_def,
    planarBasisX_def, planarBasisY_def]

/-- **Coordinate-free trace-determinant representation**:
$\mathrm{OW}(u)(x) = (\mathrm{div}\,u(x))^2 - 4 \det(D u(x))$. -/
theorem okuboWeiss_eq_pointwiseDiv_sq_sub_four_det
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    okuboWeiss u x =
      TauCeti.PDE.pointwiseDiv u x ^ 2 -
        4 * LinearMap.det
          (fderiv ℝ u x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rw [okuboWeiss_eq_expanded, TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, ← planarBasisX_def,
    ← planarBasisY_def, ← velPartialUX_def, ← velPartialVY_def, det_fderiv_eq_velPartials]; ring

private lemma fderiv_galilean (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x₀ v₀ x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ u (y - x₀) + v₀) x = fderiv ℝ u (x - x₀) := by
  let shiftAdd : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ z + x₀
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ u (y - x₀) + v₀
  change fderiv ℝ g x = fderiv ℝ u (x - x₀)
  by_cases hu : DifferentiableAt ℝ u (x - x₀)
  · have hg : HasFDerivAt g ((fderiv ℝ u (x - x₀)).comp (ContinuousLinearMap.id ℝ _)) x :=
      (hu.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)).add_const v₀
    rw [hg.fderiv, ContinuousLinearMap.comp_id]
  · have hnot : ¬ DifferentiableAt ℝ g x := fun hg ↦ by
      have hx : shiftAdd (x - x₀) = x := sub_add_cancel x x₀
      have hga : DifferentiableAt ℝ g (shiftAdd (x - x₀)) := hx.symm ▸ hg
      have h1 : DifferentiableAt ℝ (fun z ↦ g (shiftAdd z) - v₀) (x - x₀) :=
        (hga.comp (x - x₀) (differentiableAt_id.add_const x₀)).sub_const v₀
      have heq : (fun z ↦ g (shiftAdd z) - v₀) = u := by ext z; simp [g, shiftAdd]
      exact hu (heq ▸ h1)
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hu]

/-- **Galilean invariance of the Okubo–Weiss parameter**:
$\mathrm{OW}(y \mapsto u(y - x_0) + v_0)(x) = \mathrm{OW}(u)(x - x_0)$. -/
theorem okuboWeiss_galilean (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x₀ v₀ x : EuclideanSpace ℝ (Fin 2)) :
    okuboWeiss (fun y ↦ u (y - x₀) + v₀) x = okuboWeiss u (x - x₀) := by
  simp only [okuboWeiss_def, normalStrain_def, shearStrain_def, TauCeti.PDE.scalarCurl2D_def,
    velPartialUX_def, velPartialUY_def, velPartialVX_def, velPartialVY_def,
    fderiv_galilean u x₀ v₀ x]

private lemma fderiv_conj_linearIsometryEquiv
    (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ R (u (R.symm y))) x =
      R.toContinuousLinearMap.comp
        ((fderiv ℝ u (R.symm x)).comp R.symm.toContinuousLinearMap) := by
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ R (u (R.symm y))
  change fderiv ℝ g x = _
  by_cases hu : DifferentiableAt ℝ u (R.symm x)
  · exact (R.hasFDerivAt.comp x (hu.hasFDerivAt.comp x R.symm.hasFDerivAt)).fderiv
  · have hnot : ¬ DifferentiableAt ℝ g x := fun hg ↦ by
      have hx : R (R.symm x) = x := R.apply_symm_apply x
      have hga : DifferentiableAt ℝ g (R (R.symm x)) := hx.symm ▸ hg
      have h1 : DifferentiableAt ℝ (fun z ↦ R.symm (g (R z))) (R.symm x) :=
        R.symm.differentiableAt.comp (R.symm x) (hga.comp (R.symm x) R.differentiableAt)
      have heq : (fun z ↦ R.symm (g (R z))) = u := by ext z; simp [g]
      exact hu (heq ▸ h1)
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hu]; simp

/-- **Orthogonal frame-change invariance**: for any $R \in \mathrm{O}(2)$,
$\mathrm{OW}(R \circ u \circ R^{-1})(x) = \mathrm{OW}(u)(R^{-1} x)$. -/
theorem okuboWeiss_conj_linearIsometryEquiv
    (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    okuboWeiss (fun y ↦ R (u (R.symm y))) x = okuboWeiss u (R.symm x) := by
  rw [okuboWeiss_eq_pointwiseDiv_sq_sub_four_det, okuboWeiss_eq_pointwiseDiv_sq_sub_four_det,
    TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply,
    fderiv_conj_linearIsometryEquiv]
  let E := EuclideanSpace ℝ (Fin 2)
  set L : E →ₗ[ℝ] E := (fderiv ℝ u (R.symm x) : E →ₗ[ℝ] E)
  have hlin : ((R.toContinuousLinearMap.comp
      ((fderiv ℝ u (R.symm x)).comp R.symm.toContinuousLinearMap) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (R.toLinearEquiv : E →ₗ[ℝ] E) ∘ₗ L ∘ₗ (R.toLinearEquiv.symm : E →ₗ[ℝ] E) := rfl
  have hconj : (R.toLinearEquiv : E →ₗ[ℝ] E) ∘ₗ L ∘ₗ (R.toLinearEquiv.symm : E →ₗ[ℝ] E) =
      R.toLinearEquiv.conj L := by ext v; simp [LinearEquiv.conj_apply]
  rw [hlin, LinearMap.det_conj L R.toLinearEquiv, hconj, LinearMap.trace_conj' L R.toLinearEquiv]

/-! ### 3. Spatial OW Standard Deviation, Threshold, Eddy Core, Basin, and Size -/

/-- Normalized spatial Lebesgue measure $|D|^{-1}\,\mathrm{vol}|_D$ on planar $D$. -/
def spatialNormalizedMeasure (D : Set (EuclideanSpace ℝ (Fin 2))) :
    Measure (EuclideanSpace ℝ (Fin 2)) := (volume D)⁻¹ • volume.restrict D
theorem spatialNormalizedMeasure_def (D : Set (EuclideanSpace ℝ (Fin 2))) :
    spatialNormalizedMeasure D = (volume D)⁻¹ • volume.restrict D := by rfl

/-- When $D \subseteq \mathbb{R}^2$ has positive finite area, `spatialNormalizedMeasure D` is a
probability measure. -/
theorem isProbabilityMeasure_spatialNormalizedMeasure
    {D : Set (EuclideanSpace ℝ (Fin 2))} (h₀ : volume D ≠ 0) (htop : volume D ≠ ⊤) :
    IsProbabilityMeasure (spatialNormalizedMeasure D) := by
  rw [isProbabilityMeasure_iff, spatialNormalizedMeasure_def]; simp [ENNReal.inv_mul_cancel h₀ htop]

section SpatialStats

variable (D : Set (EuclideanSpace ℝ (Fin 2)))
  (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))

/-- Spatial standard deviation $\sigma_{\mathrm{OW}}$ of `okuboWeiss u` on $D$. -/
def spatialOWStdDev : ℝ :=
  Real.sqrt (ProbabilityTheory.variance (okuboWeiss u) (spatialNormalizedMeasure D))
theorem spatialOWStdDev_def :
    spatialOWStdDev D u =
      Real.sqrt (ProbabilityTheory.variance (okuboWeiss u) (spatialNormalizedMeasure D)) := by rfl

/-- The spatial OW standard deviation $\sigma_{\mathrm{OW}}$ is always nonnegative. -/
@[simp] theorem spatialOWStdDev_nonneg : 0 ≤ spatialOWStdDev D u := by
  rw [spatialOWStdDev_def]; exact Real.sqrt_nonneg _

/-- Standard Okubo–Weiss eddy-identification cutoff threshold $-0.2\,\sigma_{\mathrm{OW}}$. -/
def standardOWThreshold : ℝ := -(1 / 5 : ℝ) * spatialOWStdDev D u
theorem standardOWThreshold_def : standardOWThreshold D u = -(1 / 5 : ℝ) * spatialOWStdDev D u := by
  rfl

/-- The standard OW threshold $-0.2\,\sigma_{\mathrm{OW}}$ is always nonpositive. -/
theorem standardOWThreshold_nonpos : standardOWThreshold D u ≤ 0 := by
  rw [standardOWThreshold_def]; linarith [spatialOWStdDev_nonneg D u]

end SpatialStats

/-- A point $a \in \alpha$ is a **strict local minimum** of $f$ if $f(a) < f(x)$ for all $x \ne a$
near $a$. -/
def IsStrictLocalMin {α β : Type*} [TopologicalSpace α] [Preorder β] (f : α → β) (a : α) : Prop :=
  ∀ᶠ x in 𝓝 a, x ≠ a → f a < f x
theorem isStrictLocalMin_def {α β : Type*} [TopologicalSpace α] [Preorder β] (f : α → β) (a : α) :
    IsStrictLocalMin f a = (∀ᶠ x in 𝓝 a, x ≠ a → f a < f x) := by rfl
@[simp, grind =] theorem isStrictLocalMin_iff {α β : Type*} [TopologicalSpace α] [Preorder β]
    {f : α → β} {a : α} : IsStrictLocalMin f a ↔ ∀ᶠ x in 𝓝 a, x ≠ a → f a < f x := by rfl

/-- Every strict local minimum is a local minimum. -/
theorem IsStrictLocalMin.isLocalMin {α β : Type*} [TopologicalSpace α] [Preorder β]
    {f : α → β} {a : α} (h : IsStrictLocalMin f a) : IsLocalMin f a := by
  rw [IsLocalMin, IsMinFilter]; filter_upwards [h] with x hx
  by_cases hxa : x = a; · rw [hxa]
  · exact (hx hxa).le

section EddySets
variable (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (τ : ℝ)
  (x x₀ : EuclideanSpace ℝ (Fin 2))

/-- Sublevel set $\{x \in \mathbb{R}^2 \mid \mathrm{OW}(u)(x) < \tau\}$ below threshold $\tau$. -/
def eddySublevelSet : Set (EuclideanSpace ℝ (Fin 2)) := {y | okuboWeiss u y < τ}
theorem eddySublevelSet_def : eddySublevelSet u τ = {y | okuboWeiss u y < τ} := by rfl

/-- Level contour $\{x \in \mathbb{R}^2 \mid \mathrm{OW}(u)(x) = \tau\}$ at threshold $\tau$. -/
def eddyContour : Set (EuclideanSpace ℝ (Fin 2)) := {y | okuboWeiss u y = τ}
theorem eddyContour_def : eddyContour u τ = {y | okuboWeiss u y = τ} := by rfl

/-- An **eddy core** at threshold $\tau$ is a local minimum of `okuboWeiss u` below $\tau$. -/
def IsEddyCore : Prop := IsLocalMin (okuboWeiss u) x ∧ okuboWeiss u x < τ
theorem isEddyCore_def :
    IsEddyCore u τ x = (IsLocalMin (okuboWeiss u) x ∧ okuboWeiss u x < τ) := by rfl

/-- A **strict eddy core** at $\tau$ is a strict local minimum of `okuboWeiss u` below $\tau$. -/
def IsStrictEddyCore : Prop := IsStrictLocalMin (okuboWeiss u) x ∧ okuboWeiss u x < τ
theorem isStrictEddyCore_def :
    IsStrictEddyCore u τ x = (IsStrictLocalMin (okuboWeiss u) x ∧ okuboWeiss u x < τ) := by rfl

/-- Connected **eddy basin** around $x_0$: the connected component of $x_0$ in
`eddySublevelSet u τ`. -/
def eddyBasin : Set (EuclideanSpace ℝ (Fin 2)) := connectedComponentIn (eddySublevelSet u τ) x₀
theorem eddyBasin_def : eddyBasin u τ x₀ = connectedComponentIn (eddySublevelSet u τ) x₀ := by rfl

/-- Every point of `eddyBasin u τ x₀` lies in `eddySublevelSet u τ`. -/
theorem eddyBasin_subset_eddySublevelSet : eddyBasin u τ x₀ ⊆ eddySublevelSet u τ :=
  connectedComponentIn_subset _ _

/-- **Eddy size**: two-dimensional Lebesgue area of `eddyBasin u τ x₀`. -/
def eddySize : ℝ := volume.real (eddyBasin u τ x₀)
theorem eddySize_def : eddySize u τ x₀ = volume.real (eddyBasin u τ x₀) := by rfl
/-- Eddy size is always nonnegative. -/
@[simp] theorem eddySize_nonneg : 0 ≤ eddySize u τ x₀ := by
  rw [eddySize_def]; exact measureReal_nonneg
end EddySets

section EddyPreds
variable {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {τ : ℝ}
  {x : EuclideanSpace ℝ (Fin 2)}
@[simp, grind =] theorem mem_eddySublevelSet_iff :
    x ∈ eddySublevelSet u τ ↔ okuboWeiss u x < τ := by rfl
@[simp, grind =] theorem mem_eddyContour_iff : x ∈ eddyContour u τ ↔ okuboWeiss u x = τ := by rfl
@[simp, grind =] theorem isEddyCore_iff :
    IsEddyCore u τ x ↔ IsLocalMin (okuboWeiss u) x ∧ okuboWeiss u x < τ := by rfl
@[simp, grind =] theorem isStrictEddyCore_iff :
    IsStrictEddyCore u τ x ↔ IsStrictLocalMin (okuboWeiss u) x ∧ okuboWeiss u x < τ := by rfl

/-- At every eddy core $x$, $D(\mathrm{OW}(u))(x) = 0$. -/
theorem IsEddyCore.fderiv_okuboWeiss_eq_zero (h : IsEddyCore u τ x) :
    fderiv ℝ (okuboWeiss u) x = 0 := h.1.fderiv_eq_zero
/-- Every strict eddy core is an eddy core. -/
theorem IsStrictEddyCore.isEddyCore (h : IsStrictEddyCore u τ x) : IsEddyCore u τ x :=
  ⟨h.1.isLocalMin, h.2⟩
end EddyPreds

private lemma locallyConnectedSpace_euclideanFinTwo :
    LocallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) :=
  locallyConnectedSpace_of_connected_bases (fun x r ↦ Metric.ball x r) (fun _ r ↦ 0 < r)
    (fun _ ↦ Metric.nhds_basis_ball) (fun x r _ ↦ (convex_ball x r).isPreconnected)

/-- Continuity of `okuboWeiss u` implies openness of `eddySublevelSet u τ`. -/
theorem isOpen_eddySublevelSet {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hcont : Continuous (okuboWeiss u)) (τ : ℝ) : IsOpen (eddySublevelSet u τ) := by
  rw [eddySublevelSet_def]; exact isOpen_Iio.preimage hcont

/-- Continuity of `okuboWeiss u` implies openness of `eddyBasin u τ x₀`. -/
theorem isOpen_eddyBasin {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hcont : Continuous (okuboWeiss u)) (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsOpen (eddyBasin u τ x₀) := by
  have hloc := locallyConnectedSpace_euclideanFinTwo
  rw [eddyBasin_def]; exact (isOpen_eddySublevelSet hcont τ).connectedComponentIn

/-- Whenever $\mathrm{OW}(u)(x_0) < \tau$, `eddyBasin u τ x₀` is connected. -/
theorem isConnected_eddyBasin {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : okuboWeiss u x₀ < τ) :
    IsConnected (eddyBasin u τ x₀) := by
  rw [eddyBasin_def, isConnected_connectedComponentIn_iff, mem_eddySublevelSet_iff]; exact hx₀

/-- **Eddy boundary contour theorem.** When `okuboWeiss u` is continuous, the frontier of
`eddyBasin u τ x₀` lies on the level contour `eddyContour u τ`. -/
theorem frontier_eddyBasin_subset_eddyContour
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hcont : Continuous (okuboWeiss u)) (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    frontier (eddyBasin u τ x₀) ⊆ eddyContour u τ := by
  have hloc := locallyConnectedSpace_euclideanFinTwo
  have hopen : IsOpen (eddyBasin u τ x₀) := isOpen_eddyBasin hcont τ x₀
  intro y hy
  rw [hopen.frontier_eq] at hy
  rcases hy with ⟨hy_cl, hy_notB⟩
  have hle : okuboWeiss u y ≤ τ :=
    closure_minimal
      (fun z hz ↦ le_of_lt (mem_eddySublevelSet_iff.mp
        (eddyBasin_subset_eddySublevelSet u τ x₀ hz)))
      (isClosed_le hcont continuous_const) hy_cl
  rw [mem_eddyContour_iff]
  by_contra hne
  have hyS : y ∈ eddySublevelSet u τ := mem_eddySublevelSet_iff.mpr (lt_of_le_of_ne hle hne)
  have hnhds : connectedComponentIn (eddySublevelSet u τ) y ∈ 𝓝 y :=
    connectedComponentIn_mem_nhds ((isOpen_eddySublevelSet hcont τ).mem_nhds hyS)
  obtain ⟨z, hzy, hzB⟩ := mem_closure_iff_nhds.mp hy_cl _ hnhds
  rw [eddyBasin_def] at hzB hy_notB
  have heq := (connectedComponentIn_eq hzB).trans (connectedComponentIn_eq hzy).symm
  exact hy_notB (heq ▸ mem_connectedComponentIn hyS)

/-- **Strict positivity of enclosed eddy area** for a bounded eddy basin around $x_0$ with
$\mathrm{OW}(u)(x_0) < \tau$. -/
theorem eddySize_pos_of_okuboWeiss_lt
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hcont : Continuous (okuboWeiss u)) {τ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : okuboWeiss u x₀ < τ) (hbdd : Bornology.IsBounded (eddyBasin u τ x₀)) :
    0 < eddySize u τ x₀ := by
  rw [eddySize_def, Measure.real]
  have hopen : IsOpen (eddyBasin u τ x₀) := isOpen_eddyBasin hcont τ x₀
  have hne : (eddyBasin u τ x₀).Nonempty := by
    rw [eddyBasin_def]; exact ⟨x₀, mem_connectedComponentIn (mem_eddySublevelSet_iff.mpr hx₀)⟩
  exact ENNReal.toReal_pos (hopen.measure_ne_zero volume hne) hbdd.measure_lt_top.ne

/-! ### 4. Canonical Benchmark Flows and Smooth Gaussian Vortex Witness -/

/-- Planar rigid-body rotation velocity field
$u_{\mathrm{rot}}(\Omega_0)(x_0, x_1) = \bigl(-(\Omega_0 / 2) x_1,\, (\Omega_0 / 2) x_0\bigr)$. -/
def rigidRotationVel (Ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarVec (-(Ω₀ / 2) * x 1) ((Ω₀ / 2) * x 0)
theorem rigidRotationVel_def (Ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rigidRotationVel Ω₀ x = planarVec (-(Ω₀ / 2) * x 1) ((Ω₀ / 2) * x 0) := by rfl
@[simp, grind =] theorem rigidRotationVel_apply_zero (Ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rigidRotationVel Ω₀ x 0 = -(Ω₀ / 2) * x 1 := by simp [rigidRotationVel_def]
@[simp, grind =] theorem rigidRotationVel_apply_one (Ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rigidRotationVel Ω₀ x 1 = (Ω₀ / 2) * x 0 := by simp [rigidRotationVel_def]

/-- Rigid-body rotation is smooth and real-analytic on $\mathbb{R}^2$. -/
theorem contDiff_rigidRotationVel (Ω₀ : ℝ) : ContDiff ℝ ⊤ (rigidRotationVel Ω₀) := by
  rw [funext (rigidRotationVel_def Ω₀)]
  exact contDiff_planarVec
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)

private lemma velPartials_rigidRotationVel (Ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    velPartialUX (rigidRotationVel Ω₀) x = 0 ∧
    velPartialUY (rigidRotationVel Ω₀) x = -(Ω₀ / 2) ∧
    velPartialVX (rigidRotationVel Ω₀) x = Ω₀ / 2 ∧
    velPartialVY (rigidRotationVel Ω₀) x = 0 := by
  have hf := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)).const_mul (-(Ω₀ / 2))
  have hg := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).const_mul (Ω₀ / 2)
  obtain ⟨hux, huy, hvx, hvy⟩ := velPartials_of_hasFDerivAt_planarVec hf hg
  rw [funext (rigidRotationVel_def Ω₀)]
  exact ⟨by simpa using hux, by simpa using huy, by simpa using hvx, by simpa using hvy⟩

/-- Rigid-body rotation is classically divergence-free on $\mathbb{R}^2$. -/
theorem isClassicalDivergenceFreeOn_rigidRotationVel (Ω₀ : ℝ) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn univ (rigidRotationVel Ω₀) := by
  rw [TauCeti.PDE.isClassicalDivergenceFreeOn_iff]
  refine ⟨((contDiff_rigidRotationVel Ω₀).differentiable (by simp)).differentiableOn, fun x _ ↦ ?_⟩
  obtain ⟨hux, _, _, hvy⟩ := velPartials_rigidRotationVel Ω₀ x
  rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, ← planarBasisX_def, ← planarBasisY_def,
    ← velPartialUX_def, ← velPartialVY_def, hux, hvy, add_zero]

@[simp, grind =] theorem normalStrain_rigidRotationVel (Ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    normalStrain (rigidRotationVel Ω₀) x = 0 := by
  obtain ⟨hux, _, _, hvy⟩ := velPartials_rigidRotationVel Ω₀ x; simp [normalStrain_def, hux, hvy]
@[simp, grind =] theorem shearStrain_rigidRotationVel (Ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearStrain (rigidRotationVel Ω₀) x = 0 := by
  obtain ⟨_, huy, hvx, _⟩ := velPartials_rigidRotationVel Ω₀ x; rw [shearStrain_def, hvx, huy]; ring
@[simp, grind =] theorem scalarCurl2D_rigidRotationVel (Ω₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : TauCeti.PDE.scalarCurl2D (rigidRotationVel Ω₀) x = Ω₀ := by
  obtain ⟨_, huy, hvx, _⟩ := velPartials_rigidRotationVel Ω₀ x
  rw [TauCeti.PDE.scalarCurl2D_def, ← planarBasisX_def, ← planarBasisY_def, ← velPartialVX_def,
    ← velPartialUY_def, hvx, huy]; ring
@[simp, grind =] theorem okuboWeiss_rigidRotationVel (Ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    okuboWeiss (rigidRotationVel Ω₀) x = -Ω₀ ^ 2 := by simp [okuboWeiss_def]

/-- Rigid-body rotation is strictly vortical ($\mathrm{OW} < 0$) iff $\Omega_0 \ne 0$. -/
theorem okuboWeiss_rigidRotationVel_lt_zero_iff {Ω₀ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    okuboWeiss (rigidRotationVel Ω₀) x < 0 ↔ Ω₀ ≠ 0 := by simp [sq_pos_iff]

/-- Pure hyperbolic strain velocity field $u_{\mathrm{hyp}}(\alpha)(x_0, x_1) = (\alpha x_0,
-\alpha x_1)$. -/
def hyperbolicStrainVel (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarVec (α * x 0) (-α * x 1)
theorem hyperbolicStrainVel_def (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hyperbolicStrainVel α x = planarVec (α * x 0) (-α * x 1) := by rfl
@[simp, grind =] theorem hyperbolicStrainVel_apply_zero (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hyperbolicStrainVel α x 0 = α * x 0 := by simp [hyperbolicStrainVel_def]
@[simp, grind =] theorem hyperbolicStrainVel_apply_one (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hyperbolicStrainVel α x 1 = -α * x 1 := by simp [hyperbolicStrainVel_def]

/-- Pure hyperbolic strain is smooth and real-analytic on $\mathbb{R}^2$. -/
theorem contDiff_hyperbolicStrainVel (α : ℝ) : ContDiff ℝ ⊤ (hyperbolicStrainVel α) := by
  rw [funext (hyperbolicStrainVel_def α)]
  exact contDiff_planarVec
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private lemma velPartials_hyperbolicStrainVel (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    velPartialUX (hyperbolicStrainVel α) x = α ∧
    velPartialUY (hyperbolicStrainVel α) x = 0 ∧
    velPartialVX (hyperbolicStrainVel α) x = 0 ∧
    velPartialVY (hyperbolicStrainVel α) x = -α := by
  have hf := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).const_mul α
  have hg := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)).const_mul (-α)
  obtain ⟨hux, huy, hvx, hvy⟩ := velPartials_of_hasFDerivAt_planarVec hf hg
  rw [funext (hyperbolicStrainVel_def α)]
  exact ⟨by simpa using hux, by simpa using huy, by simpa using hvx, by simpa using hvy⟩

/-- Pure hyperbolic strain is classically divergence-free on $\mathbb{R}^2$. -/
theorem isClassicalDivergenceFreeOn_hyperbolicStrainVel (α : ℝ) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn univ (hyperbolicStrainVel α) := by
  rw [TauCeti.PDE.isClassicalDivergenceFreeOn_iff]
  refine ⟨((contDiff_hyperbolicStrainVel α).differentiable (by simp)).differentiableOn,
    fun x _ ↦ ?_⟩
  obtain ⟨hux, _, _, hvy⟩ := velPartials_hyperbolicStrainVel α x
  rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, ← planarBasisX_def, ← planarBasisY_def,
    ← velPartialUX_def, ← velPartialVY_def, hux, hvy, add_neg_cancel]

@[simp, grind =] theorem scalarCurl2D_hyperbolicStrainVel (α : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : TauCeti.PDE.scalarCurl2D (hyperbolicStrainVel α) x = 0 := by
  obtain ⟨_, huy, hvx, _⟩ := velPartials_hyperbolicStrainVel α x
  simp [TauCeti.PDE.scalarCurl2D_def, ← planarBasisX_def, ← planarBasisY_def, ← velPartialVX_def,
    ← velPartialUY_def, hvx, huy]
@[simp, grind =] theorem normalStrain_hyperbolicStrainVel (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    normalStrain (hyperbolicStrainVel α) x = 2 * α := by
  obtain ⟨hux, _, _, hvy⟩ := velPartials_hyperbolicStrainVel α x
  rw [normalStrain_def, hux, hvy]; ring
@[simp, grind =] theorem shearStrain_hyperbolicStrainVel (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearStrain (hyperbolicStrainVel α) x = 0 := by
  obtain ⟨_, huy, hvx, _⟩ := velPartials_hyperbolicStrainVel α x; simp [shearStrain_def, hvx, huy]
@[simp, grind =] theorem okuboWeiss_hyperbolicStrainVel (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    okuboWeiss (hyperbolicStrainVel α) x = 4 * α ^ 2 := by
  rw [okuboWeiss_def, normalStrain_hyperbolicStrainVel, shearStrain_hyperbolicStrainVel,
    scalarCurl2D_hyperbolicStrainVel]; ring

/-- Pure hyperbolic strain satisfies $\mathrm{OW} > 0$ iff $\alpha \ne 0$. -/
theorem okuboWeiss_hyperbolicStrainVel_pos_iff {α : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    0 < okuboWeiss (hyperbolicStrainVel α) x ↔ α ≠ 0 := by
  rw [okuboWeiss_hyperbolicStrainVel]
  exact ⟨fun h hα ↦ by simp [hα] at h, fun hα ↦ by positivity⟩

/-- Smooth axisymmetric Gaussian vortex velocity field
$u_{\mathrm{Gauss}}(A)(x) = e^{-\|x\|^2 / 2} (-A x_1,\, A x_0)$. -/
def gaussianEddyVel (A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Real.exp (-‖x‖ ^ 2 / 2) • planarVec (-A * x 1) (A * x 0)
theorem gaussianEddyVel_def (A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianEddyVel A x = Real.exp (-‖x‖ ^ 2 / 2) • planarVec (-A * x 1) (A * x 0) := by rfl
@[simp, grind =] theorem gaussianEddyVel_apply_zero (A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianEddyVel A x 0 = Real.exp (-‖x‖ ^ 2 / 2) * (-A * x 1) := by simp [gaussianEddyVel_def]
@[simp, grind =] theorem gaussianEddyVel_apply_one (A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianEddyVel A x 1 = Real.exp (-‖x‖ ^ 2 / 2) * (A * x 0) := by simp [gaussianEddyVel_def]

/-- The Gaussian vortex velocity field `gaussianEddyVel A` is smooth and real-analytic on
$\mathbb{R}^2$. -/
theorem contDiff_gaussianEddyVel (A : ℝ) : ContDiff ℝ ⊤ (gaussianEddyVel A) := by
  rw [funext (gaussianEddyVel_def A)]
  have hexp : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖x‖ ^ 2 / 2)) := by
    simp_rw [norm_sq_eq_coord_sq]
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ⊤)
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := ⊤)
    exact (((hp0.pow 2).add (hp1.pow 2)).neg.div_const 2).exp
  exact hexp.smul (contDiff_planarVec
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff))

private lemma hasFDerivAt_exp_neg_norm_sq_div_two (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖y‖ ^ 2 / 2))
      (Real.exp (-‖x‖ ^ 2 / 2) • (-(x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
        (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsq0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2)
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    simp_rw [sq]; convert hp0.mul hp0 using 1; ext v; simp; ring
  have hsq1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2)
      ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    simp_rw [sq]; convert hp1.mul hp1 using 1; ext v; simp; ring
  have hphi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -‖y‖ ^ 2 / 2)
      (-(x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
        (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -‖y‖ ^ 2 / 2) =
        fun y ↦ -(1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) := by ext y; rw [norm_sq_eq_coord_sq]; ring
    rw [heq]; convert (hsq0.add hsq1).const_mul (-(1 / 2 : ℝ)) using 1; ext v; simp; ring
  exact hphi.exp

private lemma velPartials_gaussianEddyVel_all (A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    velPartialUX (gaussianEddyVel A) x = A * x 0 * x 1 * Real.exp (-‖x‖ ^ 2 / 2) ∧
    velPartialUY (gaussianEddyVel A) x = -A * (1 - x 1 ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) ∧
    velPartialVX (gaussianEddyVel A) x = A * (1 - x 0 ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) ∧
    velPartialVY (gaussianEddyVel A) x = -A * x 0 * x 1 * Real.exp (-‖x‖ ^ 2 / 2) := by
  have hexp := hasFDerivAt_exp_neg_norm_sq_div_two x
  have hlin0 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)).const_mul (-A)
  have hlin1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).const_mul A
  have hf : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖y‖ ^ 2 / 2) * (-A * y 1)) _ x :=
    hexp.mul hlin0
  have hg : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖y‖ ^ 2 / 2) * (A * y 0)) _ x :=
    hexp.mul hlin1
  have hrew : gaussianEddyVel A =
      fun y ↦ planarVec (Real.exp (-‖y‖ ^ 2 / 2) * (-A * y 1))
        (Real.exp (-‖y‖ ^ 2 / 2) * (A * y 0)) := by
    ext y i; fin_cases i <;> simp [gaussianEddyVel_def]
  obtain ⟨hux, huy, hvx, hvy⟩ := velPartials_of_hasFDerivAt_planarVec hf hg
  rw [← hrew] at hux huy hvx hvy
  exact ⟨by rw [hux]; simp; ring, by rw [huy]; simp; ring,
    by rw [hvx]; simp; ring, by rw [hvy]; simp; ring⟩

/-- Exact partial derivative $u_x(x) = A x_0 x_1 e^{-\|x\|^2 / 2}$ of `gaussianEddyVel A`. -/
theorem velPartialUX_gaussianEddyVel (A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    velPartialUX (gaussianEddyVel A) x = A * x 0 * x 1 * Real.exp (-‖x‖ ^ 2 / 2) :=
  (velPartials_gaussianEddyVel_all A x).1
/-- Exact partial derivative $u_y(x) = -A (1 - x_1^2) e^{-\|x\|^2 / 2}$ of `gaussianEddyVel A`. -/
theorem velPartialUY_gaussianEddyVel (A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    velPartialUY (gaussianEddyVel A) x = -A * (1 - x 1 ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) :=
  (velPartials_gaussianEddyVel_all A x).2.1
/-- Exact partial derivative $v_x(x) = A (1 - x_0^2) e^{-\|x\|^2 / 2}$ of `gaussianEddyVel A`. -/
theorem velPartialVX_gaussianEddyVel (A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    velPartialVX (gaussianEddyVel A) x = A * (1 - x 0 ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) :=
  (velPartials_gaussianEddyVel_all A x).2.2.1
/-- Exact partial derivative $v_y(x) = -A x_0 x_1 e^{-\|x\|^2 / 2}$ of `gaussianEddyVel A`. -/
theorem velPartialVY_gaussianEddyVel (A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    velPartialVY (gaussianEddyVel A) x = -A * x 0 * x 1 * Real.exp (-‖x‖ ^ 2 / 2) :=
  (velPartials_gaussianEddyVel_all A x).2.2.2

/-- Pointwise divergence of `gaussianEddyVel A` vanishes identically on $\mathbb{R}^2$. -/
@[grind =] theorem pointwiseDiv_gaussianEddyVel (A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pointwiseDiv (gaussianEddyVel A) x = 0 := by
  rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, ← planarBasisX_def, ← planarBasisY_def,
    ← velPartialUX_def, ← velPartialVY_def, velPartialUX_gaussianEddyVel,
    velPartialVY_gaussianEddyVel]; ring

/-- The Gaussian vortex velocity field `gaussianEddyVel A` is classically divergence-free on
$\mathbb{R}^2$. -/
theorem isClassicalDivergenceFreeOn_gaussianEddyVel (A : ℝ) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn univ (gaussianEddyVel A) :=
  TauCeti.PDE.isClassicalDivergenceFreeOn_iff.mpr
    ⟨((contDiff_gaussianEddyVel A).differentiable (by simp)).differentiableOn,
      fun x _ ↦ pointwiseDiv_gaussianEddyVel A x⟩

/-- **Exact Okubo–Weiss profile of the Gaussian vortex**:
$\mathrm{OW}(u_{\mathrm{Gauss}}(A))(x) = -4 A^2 (1 - \|x\|^2) e^{-\|x\|^2}$. -/
theorem okuboWeiss_gaussianEddyVel (A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    okuboWeiss (gaussianEddyVel A) x =
      -4 * A ^ 2 * (1 - ‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2) := by
  rw [okuboWeiss_of_pointwiseDiv_eq_zero (pointwiseDiv_gaussianEddyVel A x),
    velPartialUX_gaussianEddyVel, velPartialUY_gaussianEddyVel, velPartialVX_gaussianEddyVel]
  have hexp_sq : Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2 / 2) = Real.exp (-‖x‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc 4 * (A * x 0 * x 1 * Real.exp (-‖x‖ ^ 2 / 2)) ^ 2 +
        4 * (A * (1 - x 0 ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) *
          (-A * (1 - x 1 ^ 2) * Real.exp (-‖x‖ ^ 2 / 2))
      = (-4 * A ^ 2 * (1 - (x 0 ^ 2 + x 1 ^ 2))) *
          (Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2 / 2)) := by ring
    _ = -4 * A ^ 2 * (1 - ‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2) := by
        rw [← norm_sq_eq_coord_sq, hexp_sq]

@[simp, grind =] theorem okuboWeiss_gaussianEddyVel_zero (A : ℝ) :
    okuboWeiss (gaussianEddyVel A) 0 = -4 * A ^ 2 := by simp [okuboWeiss_gaussianEddyVel]

/-- Continuity of `okuboWeiss (gaussianEddyVel A)` on $\mathbb{R}^2$. -/
theorem continuous_okuboWeiss_gaussianEddyVel (A : ℝ) :
    Continuous (okuboWeiss (gaussianEddyVel A)) := by
  rw [funext (okuboWeiss_gaussianEddyVel A)]; fun_prop

private lemma one_sub_mul_exp_neg_lt_one {s : ℝ} (hs : 0 < s) :
    (1 - s) * Real.exp (-s) < 1 := by
  have hlt : 1 - s < Real.exp s := (sub_lt_self 1 hs).trans (Real.one_lt_exp_iff.mpr hs)
  calc (1 - s) * Real.exp (-s)
      < Real.exp s * Real.exp (-s) := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-s))
    _ = Real.exp (s + -s) := (Real.exp_add s (-s)).symm
    _ = 1 := by simp

/-- For $A \ne 0$, `okuboWeiss (gaussianEddyVel A)` attains its strict global minimum at $0$. -/
theorem okuboWeiss_gaussianEddyVel_zero_lt {A : ℝ} (hA : A ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    okuboWeiss (gaussianEddyVel A) 0 < okuboWeiss (gaussianEddyVel A) x := by
  rw [okuboWeiss_gaussianEddyVel_zero, okuboWeiss_gaussianEddyVel]
  have h1 := one_sub_mul_exp_neg_lt_one (sq_pos_of_pos (norm_pos_iff.mpr hx))
  have hA2 : 0 < 4 * A ^ 2 := by positivity
  nlinarith

/-- For $A \ne 0$ and $\tau > -4 A^2$, $0$ is a strict eddy core of `gaussianEddyVel A`. -/
theorem isStrictEddyCore_gaussianEddyVel_zero {A τ : ℝ} (hA : A ≠ 0) (hτ : -4 * A ^ 2 < τ) :
    IsStrictEddyCore (gaussianEddyVel A) τ 0 := by
  rw [isStrictEddyCore_iff, isStrictLocalMin_iff]
  exact ⟨Filter.Eventually.of_forall fun x hx ↦ okuboWeiss_gaussianEddyVel_zero_lt hA hx,
    by simpa using hτ⟩

/-- For $\tau < 0$, `eddySublevelSet (gaussianEddyVel A) τ` lies inside $B(0, 1)$. -/
theorem eddySublevelSet_gaussianEddyVel_subset_ball (A : ℝ) {τ : ℝ} (hτ : τ < 0) :
    eddySublevelSet (gaussianEddyVel A) τ ⊆ Metric.ball 0 1 := by
  intro x hx
  rw [mem_eddySublevelSet_iff, okuboWeiss_gaussianEddyVel] at hx
  rw [Metric.mem_ball, dist_zero_right]
  by_contra hge
  push Not at hge
  have hsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith
  have hA_nonpos : -4 * A ^ 2 ≤ 0 := by nlinarith [sq_nonneg A]
  have hnonneg : 0 ≤ -4 * A ^ 2 * (1 - ‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2) :=
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hA_nonpos (by linarith)) (Real.exp_pos _).le
  linarith

/-- For $\tau < 0$, `eddyBasin (gaussianEddyVel A) τ 0` is bounded. -/
theorem isBounded_eddyBasin_gaussianEddyVel_zero (A : ℝ) {τ : ℝ} (hτ : τ < 0) :
    Bornology.IsBounded (eddyBasin (gaussianEddyVel A) τ 0) :=
  Metric.isBounded_ball.subset
    ((eddyBasin_subset_eddySublevelSet _ _ _).trans
      (eddySublevelSet_gaussianEddyVel_subset_ball A hτ))

/-- **Gaussian vortex positive eddy area.** For every $\tau \in (-4 A^2, 0)$, the connected eddy
basin of `gaussianEddyVel A` around $0$ has strictly positive area. -/
theorem eddySize_gaussianEddyVel_zero_pos {A τ : ℝ} (hτ_gt : -4 * A ^ 2 < τ) (hτ_lt : τ < 0) :
    0 < eddySize (gaussianEddyVel A) τ 0 :=
  eddySize_pos_of_okuboWeiss_lt (continuous_okuboWeiss_gaussianEddyVel A)
    (by simpa using hτ_gt) (isBounded_eddyBasin_gaussianEddyVel_zero A hτ_lt)

end Papers.arxiv_2405_12342

end
