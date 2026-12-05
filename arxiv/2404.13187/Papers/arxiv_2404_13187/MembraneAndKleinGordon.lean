module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byron Droguett, Claudio Bórquez, "Casimir
   effect of a rough membrane in an Aether-like Lorentz-violating scenario", arXiv:2404.13187
   (v1), https://arxiv.org/abs/2404.13187v1, DOI: https://doi.org/10.1142/S0217751X24500982.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.RectangleSpectrum
public import PaperLib.Geometry.PseudoRiemannian.ParametricLaplacian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Modified Klein--Gordon Theory and Rough Membrane Flattening

Formalization of Section 2, Eqs. (2.1)--(2.9) of Droguett and Bórquez, *"Casimir effect of a
rough membrane in an Aether-like Lorentz-violating scenario"*.

We formalize:
1. The $(+,-,-)$ three-dimensional Minkowski signature `minkowskiSig`, the three mutually
   orthogonal unit aether vectors (`timelikeAether`, `parallelAether`, `perpAether`), the
   aether-modified Klein--Gordon Lagrangian `modifiedKGLagrangian` and operator `modifiedKGOp`,
   and harmonic time separation into the spatial parallel and perpendicular operators.
2. The rough membrane domain `roughMembraneDomain`, its open interior `roughMembraneOpen`, the
   flattening coordinate map `membraneFlatten` and inverse `membraneFlattenInv`, the bijection
   with `[0, L] × [0, a]` and `TauCeti.PDE.openBox` / `TauCeti.PDE.unitSquareDomain`.
3. The induced metric `PseudoEuclidean.firstFundForm (fun _ ↦ 1) (membraneFlatten a h)`, its
   determinant `(1 + h x / a)^2`, and its inverse matrix.
4. The exact coordinate Laplace--Beltrami operator `coordLaplaceBeltrami_membraneFlatten` via
   `PseudoEuclidean.coordLaplaceBeltrami_eq_adjugate_of_hasDerivAt`, dimensionless reduction
   `u = x / L, v = ρ / a`, the second-order perturbative operator `spatialRoughNegOp` with
   potential `roughPerturbationPotential`, the Taylor remainder bound
   `abs_inv_one_add_sq_sub_taylor`, and a sinusoidal rough membrane non-vacuity witness.

## Main declarations

- `minkowskiSig`, `timelikeAether`, `parallelAether`, `perpAether`
- `directionalDeriv`, `directionalDeriv2`, `modifiedKGLagrangian`, `modifiedKGOp`
- `modifiedKGOp_harmonicTime_par`, `modifiedKGOp_harmonicTime_perp`
- `roughMembraneDomain`, `roughMembraneOpen`, `flatMembraneDomain`, `flatMembraneOpen`
- `membraneFlatten`, `membraneFlattenInv`, `bijOn_membraneFlatten`
- `firstFundForm_membraneFlatten`, `det_firstFundForm_membraneFlatten`,
  `inv_firstFundForm_membraneFlatten`
- `coordLaplaceBeltrami_membraneFlatten`, `coordLaplaceBeltrami_membraneFlatten_dimless`
- `roughPerturbationPotential`, `spatialRoughNegOp`, `abs_inv_one_add_sq_sub_taylor`
- `roughMembrane_sinusoidal_witness`

## Source correspondence

- `main.tex` (Section 2, Eqs. (2.1)--(2.9)):
  - Eq. (2.1): `modifiedKGLagrangian`
  - Eq. (2.2): `modifiedKGOp`, `modifiedKGOp_harmonicTime_par`,
    `modifiedKGOp_harmonicTime_perp`
  - Eqs. (2.3)--(2.5): `roughMembraneDomain`, `membraneFlatten`, `membraneFlattenInv`,
    `bijOn_membraneFlatten`
  - Eq. (2.6): `firstFundForm_membraneFlatten`, `det_firstFundForm_membraneFlatten`
  - Eqs. (2.7)--(2.9): `coordLaplaceBeltrami_membraneFlatten`,
    `coordLaplaceBeltrami_membraneFlatten_dimless`, `roughPerturbationPotential`,
    `spatialRoughNegOp`, `abs_inv_one_add_sq_sub_taylor`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_13187

open PaperLib

section AetherKleinGordon

/-- Three-dimensional Minkowski metric signature `(+, -, -)`. -/
def minkowskiSig : Fin 3 → ℝ := ![1, -1, -1]
theorem minkowskiSig_def : minkowskiSig = ![1, -1, -1] := by rfl
@[simp, grind =] theorem minkowskiSig_zero : minkowskiSig 0 = 1 := by rfl
@[simp, grind =] theorem minkowskiSig_one : minkowskiSig 1 = -1 := by rfl
@[simp, grind =] theorem minkowskiSig_two : minkowskiSig 2 = -1 := by rfl

/-- `minkowskiSig` is a causal sign vector. -/
theorem isCausalSignVec_minkowskiSig : PseudoEuclidean.IsCausalSignVec minkowskiSig :=
  fun i ↦ by fin_cases i <;> simp

/-- Explicit formula for the `(+, -, -)` Minkowski inner product on `Fin 3 → ℝ`. -/
theorem signedInner_minkowskiSig_apply (u v : Fin 3 → ℝ) :
    PseudoEuclidean.signedInner minkowskiSig u v = u 0 * v 0 - u 1 * v 1 - u 2 * v 2 := by
  rw [PseudoEuclidean.signedInner_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, minkowskiSig_zero, minkowskiSig_one, minkowskiSig_two]
  ring

/-- Constant timelike unit aether vector `u₁ = (1, 0, 0)`. -/
def timelikeAether : Fin 3 → ℝ := ![1, 0, 0]
theorem timelikeAether_def : timelikeAether = ![1, 0, 0] := by rfl
@[simp, grind =] theorem timelikeAether_zero : timelikeAether 0 = 1 := by rfl
@[simp, grind =] theorem timelikeAether_one : timelikeAether 1 = 0 := by rfl
@[simp, grind =] theorem timelikeAether_two : timelikeAether 2 = 0 := by rfl

/-- Constant spacelike unit aether vector `u₂ = (0, 1, 0)` parallel to membrane length. -/
def parallelAether : Fin 3 → ℝ := ![0, 1, 0]
theorem parallelAether_def : parallelAether = ![0, 1, 0] := by rfl
@[simp, grind =] theorem parallelAether_zero : parallelAether 0 = 0 := by rfl
@[simp, grind =] theorem parallelAether_one : parallelAether 1 = 1 := by rfl
@[simp, grind =] theorem parallelAether_two : parallelAether 2 = 0 := by rfl

/-- Constant spacelike unit aether vector `u₂ = (0, 0, 1)` perpendicular to membrane length. -/
def perpAether : Fin 3 → ℝ := ![0, 0, 1]
theorem perpAether_def : perpAether = ![0, 0, 1] := by rfl
@[simp, grind =] theorem perpAether_zero : perpAether 0 = 0 := by rfl
@[simp, grind =] theorem perpAether_one : perpAether 1 = 0 := by rfl
@[simp, grind =] theorem perpAether_two : perpAether 2 = 1 := by rfl

/-- `timelikeAether` has Minkowski norm squared `+1`. -/
theorem signedInner_minkowskiSig_timelikeAether :
    PseudoEuclidean.signedInner minkowskiSig timelikeAether timelikeAether = 1 := by
  rw [signedInner_minkowskiSig_apply]; norm_num

/-- `parallelAether` has Minkowski norm squared `-1`. -/
theorem signedInner_minkowskiSig_parallelAether :
    PseudoEuclidean.signedInner minkowskiSig parallelAether parallelAether = -1 := by
  rw [signedInner_minkowskiSig_apply]; norm_num

/-- `perpAether` has Minkowski norm squared `-1`. -/
theorem signedInner_minkowskiSig_perpAether :
    PseudoEuclidean.signedInner minkowskiSig perpAether perpAether = -1 := by
  rw [signedInner_minkowskiSig_apply]; norm_num

/-- `timelikeAether` and `parallelAether` are Minkowski-orthogonal. -/
theorem signedInner_minkowskiSig_timelike_parallel :
    PseudoEuclidean.signedInner minkowskiSig timelikeAether parallelAether = 0 := by
  rw [signedInner_minkowskiSig_apply]; norm_num

/-- `timelikeAether` and `perpAether` are Minkowski-orthogonal. -/
theorem signedInner_minkowskiSig_timelike_perp :
    PseudoEuclidean.signedInner minkowskiSig timelikeAether perpAether = 0 := by
  rw [signedInner_minkowskiSig_apply]; norm_num

/-- `parallelAether` and `perpAether` are Minkowski-orthogonal. -/
theorem signedInner_minkowskiSig_parallel_perp :
    PseudoEuclidean.signedInner minkowskiSig parallelAether perpAether = 0 := by
  rw [signedInner_minkowskiSig_apply]; norm_num

/-- First-order directional coordinate derivative `∑ μ, u μ * ∂_μ φ(x)`. -/
def directionalDeriv (u : Fin 3 → ℝ) (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ μ : Fin 3, u μ * PseudoEuclidean.coordPartialScalar μ φ x
theorem directionalDeriv_def (u : Fin 3 → ℝ) (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    directionalDeriv u φ x =
      ∑ μ : Fin 3, u μ * PseudoEuclidean.coordPartialScalar μ φ x := by rfl
@[simp, grind =] theorem directionalDeriv_apply (u : Fin 3 → ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) :
    directionalDeriv u φ x =
      ∑ μ : Fin 3, u μ * PseudoEuclidean.coordPartialScalar μ φ x := by rfl

/-- Second-order directional coordinate derivative `(u^μ ∂_μ)^2 φ(x)` for constant `u`. -/
def directionalDeriv2 (u : Fin 3 → ℝ) (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  directionalDeriv u (directionalDeriv u φ) x
theorem directionalDeriv2_def (u : Fin 3 → ℝ) (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    directionalDeriv2 u φ x = directionalDeriv u (directionalDeriv u φ) x := by rfl
@[simp, grind =] theorem directionalDeriv2_apply (u : Fin 3 → ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) :
    directionalDeriv2 u φ x = directionalDeriv u (directionalDeriv u φ) x := by rfl

private lemma directionalDeriv_timelikeAether_eq (φ : (Fin 3 → ℝ) → ℝ) :
    directionalDeriv timelikeAether φ = PseudoEuclidean.coordPartialScalar 0 φ := by
  ext x; rw [directionalDeriv_apply, Fin.sum_univ_three]; simp

private lemma directionalDeriv_parallelAether_eq (φ : (Fin 3 → ℝ) → ℝ) :
    directionalDeriv parallelAether φ = PseudoEuclidean.coordPartialScalar 1 φ := by
  ext x; rw [directionalDeriv_apply, Fin.sum_univ_three]; simp

private lemma directionalDeriv_perpAether_eq (φ : (Fin 3 → ℝ) → ℝ) :
    directionalDeriv perpAether φ = PseudoEuclidean.coordPartialScalar 2 φ := by
  ext x; rw [directionalDeriv_apply, Fin.sum_univ_three]; simp

/-- Second directional derivative along `timelikeAether` equals `∂_0^2 φ(x)`. -/
theorem directionalDeriv2_timelikeAether (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    directionalDeriv2 timelikeAether φ x =
      PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 0 φ) x := by
  rw [directionalDeriv2_apply, directionalDeriv_timelikeAether_eq,
    directionalDeriv_timelikeAether_eq]

/-- Second directional derivative along `parallelAether` equals `∂_1^2 φ(x)`. -/
theorem directionalDeriv2_parallelAether (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    directionalDeriv2 parallelAether φ x =
      PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 1 φ) x := by
  rw [directionalDeriv2_apply, directionalDeriv_parallelAether_eq,
    directionalDeriv_parallelAether_eq]

/-- Second directional derivative along `perpAether` equals `∂_2^2 φ(x)`. -/
theorem directionalDeriv2_perpAether (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    directionalDeriv2 perpAether φ x =
      PseudoEuclidean.coordPartialScalar 2 (PseudoEuclidean.coordPartialScalar 2 φ) x := by
  rw [directionalDeriv2_apply, directionalDeriv_perpAether_eq,
    directionalDeriv_perpAether_eq]

/-- Aether-modified Klein--Gordon Lagrangian density (Eq. (2.1)). -/
def modifiedKGLagrangian (σ₁ σ₂ : ℝ) (u₁ u₂ : Fin 3 → ℝ)
    (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (PseudoEuclidean.signedInner minkowskiSig
        (fun μ ↦ PseudoEuclidean.coordPartialScalar μ φ x)
        (fun μ ↦ PseudoEuclidean.coordPartialScalar μ φ x) +
      σ₁ * directionalDeriv u₁ φ x ^ 2 + σ₂ * directionalDeriv u₂ φ x ^ 2)
theorem modifiedKGLagrangian_def (σ₁ σ₂ : ℝ) (u₁ u₂ : Fin 3 → ℝ)
    (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    modifiedKGLagrangian σ₁ σ₂ u₁ u₂ φ x =
      (1 / 2 : ℝ) *
        (PseudoEuclidean.signedInner minkowskiSig
            (fun μ ↦ PseudoEuclidean.coordPartialScalar μ φ x)
            (fun μ ↦ PseudoEuclidean.coordPartialScalar μ φ x) +
          σ₁ * directionalDeriv u₁ φ x ^ 2 + σ₂ * directionalDeriv u₂ φ x ^ 2) := by rfl
@[simp, grind =] theorem modifiedKGLagrangian_apply (σ₁ σ₂ : ℝ) (u₁ u₂ : Fin 3 → ℝ)
    (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    modifiedKGLagrangian σ₁ σ₂ u₁ u₂ φ x =
      (1 / 2 : ℝ) *
        (PseudoEuclidean.signedInner minkowskiSig
            (fun μ ↦ PseudoEuclidean.coordPartialScalar μ φ x)
            (fun μ ↦ PseudoEuclidean.coordPartialScalar μ φ x) +
          σ₁ * directionalDeriv u₁ φ x ^ 2 + σ₂ * directionalDeriv u₂ φ x ^ 2) := by rfl

/-- Aether-modified Klein--Gordon wave operator (Eq. (2.2)). -/
def modifiedKGOp (σ₁ σ₂ : ℝ) (u₁ u₂ : Fin 3 → ℝ)
    (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 0 φ) x -
    PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 1 φ) x -
    PseudoEuclidean.coordPartialScalar 2 (PseudoEuclidean.coordPartialScalar 2 φ) x +
    σ₁ * directionalDeriv2 u₁ φ x + σ₂ * directionalDeriv2 u₂ φ x
theorem modifiedKGOp_def (σ₁ σ₂ : ℝ) (u₁ u₂ : Fin 3 → ℝ)
    (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    modifiedKGOp σ₁ σ₂ u₁ u₂ φ x =
      PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 0 φ) x -
        PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 1 φ) x -
        PseudoEuclidean.coordPartialScalar 2 (PseudoEuclidean.coordPartialScalar 2 φ) x +
        σ₁ * directionalDeriv2 u₁ φ x + σ₂ * directionalDeriv2 u₂ φ x := by rfl
@[simp, grind =] theorem modifiedKGOp_apply (σ₁ σ₂ : ℝ) (u₁ u₂ : Fin 3 → ℝ)
    (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    modifiedKGOp σ₁ σ₂ u₁ u₂ φ x =
      PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 0 φ) x -
        PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 1 φ) x -
        PseudoEuclidean.coordPartialScalar 2 (PseudoEuclidean.coordPartialScalar 2 φ) x +
        σ₁ * directionalDeriv2 u₁ φ x + σ₂ * directionalDeriv2 u₂ φ x := by rfl

private lemma update_fin3_zero (p : Fin 3 → ℝ) (s : ℝ) :
    Function.update p 0 s = ![s, p 1, p 2] := by ext i; fin_cases i <;> simp

private lemma update_fin3_one (p : Fin 3 → ℝ) (s : ℝ) :
    Function.update p 1 s = ![p 0, s, p 2] := by ext i; fin_cases i <;> simp

private lemma update_fin3_two (p : Fin 3 → ℝ) (s : ℝ) :
    Function.update p 2 s = ![p 0, p 1, s] := by ext i; fin_cases i <;> simp

private lemma update_fin2_zero (p : Fin 2 → ℝ) (s : ℝ) :
    Function.update p 0 s = ![s, p 1] := by ext i; fin_cases i <;> simp

private lemma update_fin2_one (p : Fin 2 → ℝ) (s : ℝ) :
    Function.update p 1 s = ![p 0, s] := by ext i; fin_cases i <;> simp

private lemma coordPartialScalar_zero_harmonicTime (ω t x y : ℝ) (ψ : (Fin 2 → ℝ) → ℝ) :
    PseudoEuclidean.coordPartialScalar 0
        (fun z : Fin 3 → ℝ ↦ Real.cos (ω * z 0) * ψ ![z 1, z 2]) ![t, x, y] =
      -ω * Real.sin (ω * t) * ψ ![x, y] := by
  refine HasDerivAt.coordPartialScalar_eq ?_
  have h0 : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul ω)
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s) * ψ ![x, y])
      (-ω * Real.sin (ω * t) * ψ ![x, y]) t := by
    convert h0.mul_const (ψ ![x, y]) using 1; ring
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [update_fin3_zero]; rfl

private lemma coordPartialScalar2_zero_harmonicTime (ω t x y : ℝ) (ψ : (Fin 2 → ℝ) → ℝ) :
    PseudoEuclidean.coordPartialScalar 0
        (PseudoEuclidean.coordPartialScalar 0
          (fun z : Fin 3 → ℝ ↦ Real.cos (ω * z 0) * ψ ![z 1, z 2])) ![t, x, y] =
      -(ω ^ 2 * Real.cos (ω * t) * ψ ![x, y]) := by
  have heq :
      PseudoEuclidean.coordPartialScalar 0
          (fun z : Fin 3 → ℝ ↦ Real.cos (ω * z 0) * ψ ![z 1, z 2]) =
        fun z : Fin 3 → ℝ ↦ -ω * Real.sin (ω * z 0) * ψ ![z 1, z 2] := by
    ext z
    rw [show z = ![z 0, z 1, z 2] by ext i; fin_cases i <;> rfl]
    exact coordPartialScalar_zero_harmonicTime ω (z 0) (z 1) (z 2) ψ
  rw [heq]
  refine HasDerivAt.coordPartialScalar_eq ?_
  have h0 : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul ω)
  have h1 : HasDerivAt (fun s : ℝ ↦ -ω * Real.sin (ω * s) * ψ ![x, y])
      (-(ω ^ 2 * Real.cos (ω * t) * ψ ![x, y])) t := by
    convert (h0.const_mul (-ω)).mul_const (ψ ![x, y]) using 1; ring
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [update_fin3_zero]; rfl

private lemma coordPartialScalar2_one_harmonicTime (ω t x y : ℝ) (ψ : (Fin 2 → ℝ) → ℝ) :
    PseudoEuclidean.coordPartialScalar 1
        (PseudoEuclidean.coordPartialScalar 1
          (fun z : Fin 3 → ℝ ↦ Real.cos (ω * z 0) * ψ ![z 1, z 2])) ![t, x, y] =
      Real.cos (ω * t) *
        PseudoEuclidean.coordPartialScalar 0
          (PseudoEuclidean.coordPartialScalar 0 ψ) ![x, y] := by
  have heq :
      PseudoEuclidean.coordPartialScalar 1
          (fun z : Fin 3 → ℝ ↦ Real.cos (ω * z 0) * ψ ![z 1, z 2]) =
        fun z : Fin 3 → ℝ ↦
          Real.cos (ω * z 0) * PseudoEuclidean.coordPartialScalar 0 ψ ![z 1, z 2] := by
    ext z; rw [PseudoEuclidean.coordPartialScalar_def, PseudoEuclidean.coordPartialScalar_def]
    have hf : (fun s : ℝ ↦ Real.cos (ω * (Function.update z 1 s) 0) *
          ψ ![(Function.update z 1 s) 1, (Function.update z 1 s) 2]) =
        fun s : ℝ ↦ Real.cos (ω * z 0) * ψ (Function.update ![z 1, z 2] 0 s) := by
      ext s; rw [update_fin3_one, update_fin2_zero]; rfl
    rw [hf, deriv_const_mul_field]; rfl
  rw [heq, PseudoEuclidean.coordPartialScalar_def, PseudoEuclidean.coordPartialScalar_def]
  have hf2 : (fun s : ℝ ↦ Real.cos (ω * (Function.update ![t, x, y] 1 s) 0) *
        PseudoEuclidean.coordPartialScalar 0 ψ
          ![(Function.update ![t, x, y] 1 s) 1, (Function.update ![t, x, y] 1 s) 2]) =
      fun s : ℝ ↦ Real.cos (ω * t) *
        PseudoEuclidean.coordPartialScalar 0 ψ (Function.update ![x, y] 0 s) := by
    ext s; rw [update_fin3_one, update_fin2_zero]; rfl
  rw [hf2, deriv_const_mul_field]; rfl

private lemma coordPartialScalar2_two_harmonicTime (ω t x y : ℝ) (ψ : (Fin 2 → ℝ) → ℝ) :
    PseudoEuclidean.coordPartialScalar 2
        (PseudoEuclidean.coordPartialScalar 2
          (fun z : Fin 3 → ℝ ↦ Real.cos (ω * z 0) * ψ ![z 1, z 2])) ![t, x, y] =
      Real.cos (ω * t) *
        PseudoEuclidean.coordPartialScalar 1
          (PseudoEuclidean.coordPartialScalar 1 ψ) ![x, y] := by
  have heq :
      PseudoEuclidean.coordPartialScalar 2
          (fun z : Fin 3 → ℝ ↦ Real.cos (ω * z 0) * ψ ![z 1, z 2]) =
        fun z : Fin 3 → ℝ ↦
          Real.cos (ω * z 0) * PseudoEuclidean.coordPartialScalar 1 ψ ![z 1, z 2] := by
    ext z; rw [PseudoEuclidean.coordPartialScalar_def, PseudoEuclidean.coordPartialScalar_def]
    have hf : (fun s : ℝ ↦ Real.cos (ω * (Function.update z 2 s) 0) *
          ψ ![(Function.update z 2 s) 1, (Function.update z 2 s) 2]) =
        fun s : ℝ ↦ Real.cos (ω * z 0) * ψ (Function.update ![z 1, z 2] 1 s) := by
      ext s; rw [update_fin3_two, update_fin2_one]; rfl
    rw [hf, deriv_const_mul_field]; rfl
  rw [heq, PseudoEuclidean.coordPartialScalar_def, PseudoEuclidean.coordPartialScalar_def]
  have hf2 : (fun s : ℝ ↦ Real.cos (ω * (Function.update ![t, x, y] 2 s) 0) *
        PseudoEuclidean.coordPartialScalar 1 ψ
          ![(Function.update ![t, x, y] 2 s) 1, (Function.update ![t, x, y] 2 s) 2]) =
      fun s : ℝ ↦ Real.cos (ω * t) *
        PseudoEuclidean.coordPartialScalar 1 ψ (Function.update ![x, y] 1 s) := by
    ext s; rw [update_fin3_two, update_fin2_one]; rfl
  rw [hf2, deriv_const_mul_field]; rfl

/-- Harmonic time separation of `modifiedKGOp` for the parallel aether vector `(0, 1, 0)`. -/
theorem modifiedKGOp_harmonicTime_par (σ₁ σ₂ ω t x y : ℝ) (ψ : (Fin 2 → ℝ) → ℝ) :
    modifiedKGOp σ₁ σ₂ timelikeAether parallelAether
        (fun z : Fin 3 → ℝ ↦ Real.cos (ω * z 0) * ψ ![z 1, z 2]) ![t, x, y] =
      Real.cos (ω * t) *
        (-(1 + σ₁) * ω ^ 2 * ψ ![x, y] -
          (1 - σ₂) * PseudoEuclidean.coordPartialScalar 0
            (PseudoEuclidean.coordPartialScalar 0 ψ) ![x, y] -
          PseudoEuclidean.coordPartialScalar 1
            (PseudoEuclidean.coordPartialScalar 1 ψ) ![x, y]) := by
  rw [modifiedKGOp_apply, directionalDeriv2_timelikeAether, directionalDeriv2_parallelAether,
    coordPartialScalar2_zero_harmonicTime, coordPartialScalar2_one_harmonicTime,
    coordPartialScalar2_two_harmonicTime]
  ring

/-- Harmonic time separation of `modifiedKGOp` for the perpendicular aether vector `(0, 0, 1)`. -/
theorem modifiedKGOp_harmonicTime_perp (σ₁ σ₂ ω t x y : ℝ) (ψ : (Fin 2 → ℝ) → ℝ) :
    modifiedKGOp σ₁ σ₂ timelikeAether perpAether
        (fun z : Fin 3 → ℝ ↦ Real.cos (ω * z 0) * ψ ![z 1, z 2]) ![t, x, y] =
      Real.cos (ω * t) *
        (-(1 + σ₁) * ω ^ 2 * ψ ![x, y] -
          PseudoEuclidean.coordPartialScalar 0
            (PseudoEuclidean.coordPartialScalar 0 ψ) ![x, y] -
          (1 - σ₂) * PseudoEuclidean.coordPartialScalar 1
            (PseudoEuclidean.coordPartialScalar 1 ψ) ![x, y]) := by
  rw [modifiedKGOp_apply, directionalDeriv2_timelikeAether, directionalDeriv2_perpAether,
    coordPartialScalar2_zero_harmonicTime, coordPartialScalar2_one_harmonicTime,
    coordPartialScalar2_two_harmonicTime]
  ring

end AetherKleinGordon

section RoughMembraneGeometry

/-- Closed rough membrane coordinate domain `{(x, y) | 0 ≤ x ≤ L ∧ 0 ≤ y ≤ a + h x}`
(Eq. (2.3)). -/
def roughMembraneDomain (L a : ℝ) (h : ℝ → ℝ) : Set (Fin 2 → ℝ) :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ a + h (p 0)}
theorem roughMembraneDomain_def (L a : ℝ) (h : ℝ → ℝ) :
    roughMembraneDomain L a h =
      {p | 0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ a + h (p 0)} := by rfl
@[simp, grind =] theorem mem_roughMembraneDomain_iff (L a : ℝ) (h : ℝ → ℝ) (p : Fin 2 → ℝ) :
    p ∈ roughMembraneDomain L a h ↔ 0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ a + h (p 0) := Iff.rfl

/-- Open interior of the rough membrane domain `{(x, y) | 0 < x < L ∧ 0 < y < a + h x}`. -/
def roughMembraneOpen (L a : ℝ) (h : ℝ → ℝ) : Set (Fin 2 → ℝ) :=
  {p | 0 < p 0 ∧ p 0 < L ∧ 0 < p 1 ∧ p 1 < a + h (p 0)}
theorem roughMembraneOpen_def (L a : ℝ) (h : ℝ → ℝ) :
    roughMembraneOpen L a h =
      {p | 0 < p 0 ∧ p 0 < L ∧ 0 < p 1 ∧ p 1 < a + h (p 0)} := by rfl
@[simp, grind =] theorem mem_roughMembraneOpen_iff (L a : ℝ) (h : ℝ → ℝ) (p : Fin 2 → ℝ) :
    p ∈ roughMembraneOpen L a h ↔ 0 < p 0 ∧ p 0 < L ∧ 0 < p 1 ∧ p 1 < a + h (p 0) := Iff.rfl

/-- `roughMembraneOpen L a h` is open whenever `h` is continuous. -/
theorem isOpen_roughMembraneOpen (L a : ℝ) {h : ℝ → ℝ} (hh : Continuous h) :
    IsOpen (roughMembraneOpen L a h) := by
  have h0 : IsOpen {p : Fin 2 → ℝ | 0 < p 0} := isOpen_lt continuous_const (continuous_apply 0)
  have h1 : IsOpen {p : Fin 2 → ℝ | p 0 < L} := isOpen_lt (continuous_apply 0) continuous_const
  have h2 : IsOpen {p : Fin 2 → ℝ | 0 < p 1} := isOpen_lt continuous_const (continuous_apply 1)
  have h3 : IsOpen {p : Fin 2 → ℝ | p 1 < a + h (p 0)} :=
    isOpen_lt (continuous_apply 1) (continuous_const.add (hh.comp (continuous_apply 0)))
  simpa [roughMembraneOpen_def, Set.ofPred_and] using h0.inter (h1.inter (h2.inter h3))

/-- Closed flattened rectangle `[0, L] × [0, a]` in `(x, ρ)` coordinates (Eq. (2.5)). -/
def flatMembraneDomain (L a : ℝ) : Set (Fin 2 → ℝ) :=
  {q | 0 ≤ q 0 ∧ q 0 ≤ L ∧ 0 ≤ q 1 ∧ q 1 ≤ a}
theorem flatMembraneDomain_def (L a : ℝ) :
    flatMembraneDomain L a = {q | 0 ≤ q 0 ∧ q 0 ≤ L ∧ 0 ≤ q 1 ∧ q 1 ≤ a} := by rfl
@[simp, grind =] theorem mem_flatMembraneDomain_iff (L a : ℝ) (q : Fin 2 → ℝ) :
    q ∈ flatMembraneDomain L a ↔ 0 ≤ q 0 ∧ q 0 ≤ L ∧ 0 ≤ q 1 ∧ q 1 ≤ a := Iff.rfl

/-- Open flattened rectangle `(0, L) × (0, a)` in `(x, ρ)` coordinates. -/
def flatMembraneOpen (L a : ℝ) : Set (Fin 2 → ℝ) :=
  {q | 0 < q 0 ∧ q 0 < L ∧ 0 < q 1 ∧ q 1 < a}
theorem flatMembraneOpen_def (L a : ℝ) :
    flatMembraneOpen L a = {q | 0 < q 0 ∧ q 0 < L ∧ 0 < q 1 ∧ q 1 < a} := by rfl
@[simp, grind =] theorem mem_flatMembraneOpen_iff (L a : ℝ) (q : Fin 2 → ℝ) :
    q ∈ flatMembraneOpen L a ↔ 0 < q 0 ∧ q 0 < L ∧ 0 < q 1 ∧ q 1 < a := Iff.rfl

/-- Correspondence between `flatMembraneOpen L a` and `TauCeti.PDE.openBox ![0, 0] ![L, a]`. -/
theorem mem_openBox_iff_mem_flatMembraneOpen (L a : ℝ) (q : Fin 2 → ℝ) :
    WithLp.toLp 2 q ∈ TauCeti.PDE.openBox ![0, 0] ![L, a] ↔ q ∈ flatMembraneOpen L a := by
  rw [TauCeti.PDE.mem_openBox_iff, mem_flatMembraneOpen_iff, Fin.forall_fin_two]
  simp [and_assoc]

/-- Parametric flattening map `(x, ρ) ↦ (x, (1 + h x / a) * ρ)` from flat to rough coordinates. -/
def membraneFlatten (a : ℝ) (h : ℝ → ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p 0, (1 + h (p 0) / a) * p 1]
theorem membraneFlatten_def (a : ℝ) (h : ℝ → ℝ) (p : Fin 2 → ℝ) :
    membraneFlatten a h p = ![p 0, (1 + h (p 0) / a) * p 1] := by rfl
@[simp, grind =] theorem membraneFlatten_zero (a : ℝ) (h : ℝ → ℝ) (p : Fin 2 → ℝ) :
    membraneFlatten a h p 0 = p 0 := by rfl
@[simp, grind =] theorem membraneFlatten_one (a : ℝ) (h : ℝ → ℝ) (p : Fin 2 → ℝ) :
    membraneFlatten a h p 1 = (1 + h (p 0) / a) * p 1 := by rfl

/-- Inverse flattening map `(x, y) ↦ (x, (a / (a + h x)) * y)` (Eq. (2.4)). -/
def membraneFlattenInv (a : ℝ) (h : ℝ → ℝ) (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![q 0, (a / (a + h (q 0))) * q 1]
theorem membraneFlattenInv_def (a : ℝ) (h : ℝ → ℝ) (q : Fin 2 → ℝ) :
    membraneFlattenInv a h q = ![q 0, (a / (a + h (q 0))) * q 1] := by rfl
@[simp, grind =] theorem membraneFlattenInv_zero (a : ℝ) (h : ℝ → ℝ) (q : Fin 2 → ℝ) :
    membraneFlattenInv a h q 0 = q 0 := by rfl
@[simp, grind =] theorem membraneFlattenInv_one (a : ℝ) (h : ℝ → ℝ) (q : Fin 2 → ℝ) :
    membraneFlattenInv a h q 1 = (a / (a + h (q 0))) * q 1 := by rfl

/-- Left inverse identity `membraneFlattenInv a h (membraneFlatten a h p) = p`. -/
theorem membraneFlatten_leftInverse {a : ℝ} {h : ℝ → ℝ} (ha : a ≠ 0)
    (p : Fin 2 → ℝ) (hha : a + h (p 0) ≠ 0) :
    membraneFlattenInv a h (membraneFlatten a h p) = p := by
  rw [funext_iff, Fin.forall_fin_two]
  refine ⟨rfl, ?_⟩
  rw [membraneFlattenInv_one, membraneFlatten_zero, membraneFlatten_one]
  field_simp [ha, hha]

/-- Right inverse identity `membraneFlatten a h (membraneFlattenInv a h q) = q`. -/
theorem membraneFlatten_rightInverse {a : ℝ} {h : ℝ → ℝ} (ha : a ≠ 0)
    (q : Fin 2 → ℝ) (hha : a + h (q 0) ≠ 0) :
    membraneFlatten a h (membraneFlattenInv a h q) = q := by
  rw [funext_iff, Fin.forall_fin_two]
  refine ⟨rfl, ?_⟩
  rw [membraneFlatten_one, membraneFlattenInv_zero, membraneFlattenInv_one]
  field_simp [ha, hha]

/-- `membraneFlatten` maps `[0, L] × [0, a]` into `roughMembraneDomain L a h`. -/
theorem mapsTo_membraneFlatten {L a : ℝ} {h : ℝ → ℝ} (ha : 0 < a) (hpos : ∀ x, 0 < a + h x) :
    Set.MapsTo (membraneFlatten a h) (flatMembraneDomain L a) (roughMembraneDomain L a h) := by
  intro p ⟨hp0, hpL, hp1, hpa⟩
  have hfac : 0 ≤ 1 + h (p 0) / a := by
    rw [show 1 + h (p 0) / a = (a + h (p 0)) / a by field_simp [ha.ne']]
    exact div_nonneg (hpos (p 0)).le ha.le
  refine ⟨hp0, hpL, mul_nonneg hfac hp1, ?_⟩
  calc (1 + h (p 0) / a) * p 1 ≤ (1 + h (p 0) / a) * a := mul_le_mul_of_nonneg_left hpa hfac
    _ = a + h (p 0) := by field_simp [ha.ne']

/-- `membraneFlattenInv` maps `roughMembraneDomain L a h` into `[0, L] × [0, a]`. -/
theorem mapsTo_membraneFlattenInv {L a : ℝ} {h : ℝ → ℝ} (ha : 0 < a) (hpos : ∀ x, 0 < a + h x) :
    Set.MapsTo (membraneFlattenInv a h) (roughMembraneDomain L a h) (flatMembraneDomain L a) := by
  intro q ⟨hq0, hqL, hq1, hqah⟩
  have hden := hpos (q 0)
  have hfac : 0 ≤ a / (a + h (q 0)) := div_nonneg ha.le hden.le
  refine ⟨hq0, hqL, mul_nonneg hfac hq1, ?_⟩
  calc (a / (a + h (q 0))) * q 1 ≤ (a / (a + h (q 0))) * (a + h (q 0)) :=
      mul_le_mul_of_nonneg_left hqah hfac
    _ = a := by field_simp [hden.ne']

/-- Bijection `Set.BijOn (membraneFlatten a h)` from `[0, L] × [0, a]` onto
`roughMembraneDomain L a h` (Eqs. (2.3)--(2.5)). -/
theorem bijOn_membraneFlatten {L a : ℝ} {h : ℝ → ℝ} (ha : 0 < a) (hpos : ∀ x, 0 < a + h x) :
    Set.BijOn (membraneFlatten a h) (flatMembraneDomain L a) (roughMembraneDomain L a h) :=
  Set.BijOn.mk (mapsTo_membraneFlatten ha hpos)
    (fun p₁ _ p₂ _ h12 ↦ by
      have hL := congr_arg (membraneFlattenInv a h) h12
      rwa [membraneFlatten_leftInverse ha.ne' p₁ (hpos (p₁ 0)).ne',
        membraneFlatten_leftInverse ha.ne' p₂ (hpos (p₂ 0)).ne'] at hL)
    (fun q hq ↦ ⟨membraneFlattenInv a h q, mapsTo_membraneFlattenInv ha hpos hq,
      membraneFlatten_rightInverse ha.ne' q (hpos (q 0)).ne'⟩)

/-- Bijection `Set.BijOn (membraneFlatten a h)` from `(0, L) × (0, a)` onto
`roughMembraneOpen L a h`. -/
theorem bijOn_membraneFlatten_open {L a : ℝ} {h : ℝ → ℝ}
    (ha : 0 < a) (hpos : ∀ x, 0 < a + h x) :
    Set.BijOn (membraneFlatten a h) (flatMembraneOpen L a) (roughMembraneOpen L a h) := by
  refine ⟨fun p ⟨hp0, hpL, hp1, hpa⟩ ↦ ?_, fun p₁ _ p₂ _ h12 ↦ ?_,
    fun q ⟨hq0, hqL, hq1, hqah⟩ ↦ ?_⟩
  · have hfac : 0 < 1 + h (p 0) / a := by
      rw [show 1 + h (p 0) / a = (a + h (p 0)) / a by field_simp [ha.ne']]
      exact div_pos (hpos (p 0)) ha
    refine ⟨hp0, hpL, mul_pos hfac hp1, ?_⟩
    calc (1 + h (p 0) / a) * p 1 < (1 + h (p 0) / a) * a := mul_lt_mul_of_pos_left hpa hfac
      _ = a + h (p 0) := by field_simp [ha.ne']
  · have hL := congr_arg (membraneFlattenInv a h) h12
    rwa [membraneFlatten_leftInverse ha.ne' p₁ (hpos (p₁ 0)).ne',
      membraneFlatten_leftInverse ha.ne' p₂ (hpos (p₂ 0)).ne'] at hL
  · have hden := hpos (q 0)
    have hfac : 0 < a / (a + h (q 0)) := div_pos ha hden
    refine ⟨membraneFlattenInv a h q, ⟨hq0, hqL, mul_pos hfac hq1, ?_⟩,
      membraneFlatten_rightInverse ha.ne' q hden.ne'⟩
    calc (a / (a + h (q 0))) * q 1 < (a / (a + h (q 0))) * (a + h (q 0)) :=
        mul_lt_mul_of_pos_left hqah hfac
      _ = a := by field_simp [hden.ne']

/-- Dimensionless rescaling map `(u, v) ↦ (u * L, v * a)` (Eq. (2.7)). -/
def dimlessCoordMap (L a : ℝ) (uv : Fin 2 → ℝ) : Fin 2 → ℝ := ![uv 0 * L, uv 1 * a]
theorem dimlessCoordMap_def (L a : ℝ) (uv : Fin 2 → ℝ) :
    dimlessCoordMap L a uv = ![uv 0 * L, uv 1 * a] := by rfl
@[simp, grind =] theorem dimlessCoordMap_zero (L a : ℝ) (uv : Fin 2 → ℝ) :
    dimlessCoordMap L a uv 0 = uv 0 * L := by rfl
@[simp, grind =] theorem dimlessCoordMap_one (L a : ℝ) (uv : Fin 2 → ℝ) :
    dimlessCoordMap L a uv 1 = uv 1 * a := by rfl

/-- Membership in `TauCeti.PDE.unitSquareDomain` corresponds under `dimlessCoordMap L a` to
`flatMembraneOpen L a` when `0 < L`, `0 < a`. -/
theorem mem_unitSquareDomain_iff_dimless {L a : ℝ} (hL : 0 < L) (ha : 0 < a) (uv : Fin 2 → ℝ) :
    WithLp.toLp 2 uv ∈ TauCeti.PDE.unitSquareDomain ↔
      dimlessCoordMap L a uv ∈ flatMembraneOpen L a := by
  rw [TauCeti.PDE.unitSquareDomain_def, TauCeti.PDE.mem_openBox_iff, mem_flatMembraneOpen_iff,
    Fin.forall_fin_two]
  simp only [Fin.isValue, dimlessCoordMap_zero, dimlessCoordMap_one]
  constructor
  · rintro ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
    exact ⟨mul_pos hu0 hL, (mul_lt_iff_lt_one_left hL).mpr hu1,
      mul_pos hv0 ha, (mul_lt_iff_lt_one_left ha).mpr hv1⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨⟨(mul_pos_iff_of_pos_right hL).mp h0, (mul_lt_iff_lt_one_left hL).mp h1⟩,
      ⟨(mul_pos_iff_of_pos_right ha).mp h2, (mul_lt_iff_lt_one_left ha).mp h3⟩⟩

end RoughMembraneGeometry

section FlattenedMetric

private lemma coordPartial_zero_membraneFlatten {a : ℝ} {h : ℝ → ℝ} {h' x ρ : ℝ}
    (hh : HasDerivAt h h' x) :
    PseudoEuclidean.coordPartial 0 (membraneFlatten a h) ![x, ρ] = ![1, h' * ρ / a] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun k ↦ ?_)
  fin_cases k
  · refine (hasDerivAt_id x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [update_fin2_zero]; rfl
  · have h1 : HasDerivAt (fun t : ℝ ↦ (1 + h t / a) * ρ) (h' * ρ / a) x := by
      convert ((hasDerivAt_const x (1 : ℝ)).add (hh.div_const a)).mul_const ρ using 1; ring
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [update_fin2_zero]; rfl

private lemma coordPartial_one_membraneFlatten (a : ℝ) (h : ℝ → ℝ) (x ρ : ℝ) :
    PseudoEuclidean.coordPartial 1 (membraneFlatten a h) ![x, ρ] = ![0, 1 + h x / a] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun k ↦ ?_)
  fin_cases k
  · refine (hasDerivAt_const ρ x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [update_fin2_one]; rfl
  · have h1 : HasDerivAt (fun s : ℝ ↦ (1 + h x / a) * s) (1 + h x / a) ρ := by
      simpa using (hasDerivAt_id' ρ).const_mul (1 + h x / a)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [update_fin2_one]; rfl

/-- Exact spatial metric matrix `g_{ij}` in flattened coordinates `(x, ρ)` (Eq. (2.6)). -/
theorem firstFundForm_membraneFlatten {a : ℝ} {h : ℝ → ℝ} {h' x ρ : ℝ}
    (hh : HasDerivAt h h' x) :
    PseudoEuclidean.firstFundForm (fun _ : Fin 2 ↦ (1 : ℝ)) (membraneFlatten a h) ![x, ρ] =
      Matrix.of
        ![![1 + (h' * ρ / a) ^ 2, (1 + h x / a) * (h' * ρ / a)],
          ![(1 + h x / a) * (h' * ρ / a), (1 + h x / a) ^ 2]] := by
  ext i j
  rw [PseudoEuclidean.firstFundForm_apply]
  fin_cases i <;> fin_cases j <;>
    simp [coordPartial_zero_membraneFlatten hh, coordPartial_one_membraneFlatten,
      PseudoEuclidean.signedInner_apply, Fin.sum_univ_two, sq, mul_comm]

/-- Exact determinant `det g(x, ρ) = (1 + h x / a)^2` of the flattened membrane metric. -/
theorem det_firstFundForm_membraneFlatten {a : ℝ} {h : ℝ → ℝ} {h' x ρ : ℝ}
    (hh : HasDerivAt h h' x) :
    (PseudoEuclidean.firstFundForm (fun _ : Fin 2 ↦ (1 : ℝ)) (membraneFlatten a h) ![x, ρ]).det =
      (1 + h x / a) ^ 2 := by
  rw [firstFundForm_membraneFlatten hh, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Non-degeneracy of the flattened membrane metric whenever `a ≠ 0` and `a + h x ≠ 0`. -/
theorem det_firstFundForm_membraneFlatten_ne_zero {a : ℝ} {h : ℝ → ℝ} {h' x ρ : ℝ}
    (hh : HasDerivAt h h' x) (ha : a ≠ 0) (hha : a + h x ≠ 0) :
    (PseudoEuclidean.firstFundForm (fun _ : Fin 2 ↦ (1 : ℝ)) (membraneFlatten a h) ![x, ρ]).det ≠
      0 := by
  rw [det_firstFundForm_membraneFlatten hh, show 1 + h x / a = (a + h x) / a by field_simp [ha]]
  exact pow_ne_zero 2 (div_ne_zero hha ha)

/-- Exact inverse `g(x, ρ)⁻¹` of the flattened membrane metric when `a ≠ 0` and `a + h x ≠ 0`. -/
theorem inv_firstFundForm_membraneFlatten {a : ℝ} {h : ℝ → ℝ} {h' x ρ : ℝ}
    (hh : HasDerivAt h h' x) (ha : a ≠ 0) (hha : a + h x ≠ 0) :
    (PseudoEuclidean.firstFundForm (fun _ : Fin 2 ↦ (1 : ℝ)) (membraneFlatten a h) ![x, ρ])⁻¹ =
      Matrix.of
        ![![1, -(h' * ρ / (a + h x))],
          ![-(h' * ρ / (a + h x)), (1 + (h' * ρ / a) ^ 2) / (1 + h x / a) ^ 2]] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [firstFundForm_membraneFlatten hh]
  have hw : 1 + h x / a ≠ 0 := by
    rw [show 1 + h x / a = (a + h x) / a by field_simp [ha]]
    exact div_ne_zero hha ha
  refine Matrix.ext ?_
  rw [Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · field_simp [ha, hha]; ring
  · field_simp [ha, hha, hw]; ring
  · field_simp [ha, hha]; ring
  · field_simp [ha, hha, hw]; ring

end FlattenedMetric

section LaplaceBeltramiAndPerturbation

private lemma deriv_comp_div_const (g : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    deriv (fun t ↦ g (t / c)) x = deriv g (x / c) / c := by
  by_cases hd : DifferentiableAt ℝ g (x / c)
  · simpa [Function.comp_def, div_eq_mul_inv] using
      (hd.hasDerivAt.comp x ((hasDerivAt_id' x).div_const c)).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun t ↦ g (t / c)) x := by
      intro hcomp; apply hd
      have hcomp' : DifferentiableAt ℝ (fun t ↦ g (t / c)) (x / c * c) := by
        simpa [div_mul_cancel₀ x hc] using hcomp
      have h2 := hcomp'.comp (x / c) ((hasDerivAt_id' (x / c)).mul_const c).differentiableAt
      have heq : (fun u : ℝ ↦ g (u * c / c)) = g := by ext u; simp [hc]
      simpa [Function.comp_def, heq] using h2
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, zero_div]

private lemma coordPartialScalar_dimless_zero {L a : ℝ} (hL : L ≠ 0)
    (ψ : (Fin 2 → ℝ) → ℝ) (x ρ : ℝ) :
    PseudoEuclidean.coordPartialScalar 0 (fun p : Fin 2 → ℝ ↦ ψ ![p 0 / L, p 1 / a]) ![x, ρ] =
      PseudoEuclidean.coordPartialScalar 0 ψ ![x / L, ρ / a] / L := by
  rw [PseudoEuclidean.coordPartialScalar_def, PseudoEuclidean.coordPartialScalar_def]
  let g : ℝ → ℝ := fun u ↦ ψ (Function.update ![x / L, ρ / a] 0 u)
  have hf1 : (fun t : ℝ ↦ ψ ![(Function.update ![x, ρ] 0 t) 0 / L,
        (Function.update ![x, ρ] 0 t) 1 / a]) = fun t : ℝ ↦ g (t / L) := by
    ext t; simp [g, update_fin2_zero]
  change deriv (fun t ↦ ψ ![(Function.update ![x, ρ] 0 t) 0 / L,
      (Function.update ![x, ρ] 0 t) 1 / a]) x = deriv g (x / L) / L
  rw [hf1]
  exact deriv_comp_div_const g hL x

private lemma coordPartialScalar_dimless_one {L a : ℝ} (ha : a ≠ 0)
    (ψ : (Fin 2 → ℝ) → ℝ) (x ρ : ℝ) :
    PseudoEuclidean.coordPartialScalar 1 (fun p : Fin 2 → ℝ ↦ ψ ![p 0 / L, p 1 / a]) ![x, ρ] =
      PseudoEuclidean.coordPartialScalar 1 ψ ![x / L, ρ / a] / a := by
  rw [PseudoEuclidean.coordPartialScalar_def, PseudoEuclidean.coordPartialScalar_def]
  let g : ℝ → ℝ := fun v ↦ ψ (Function.update ![x / L, ρ / a] 1 v)
  have hf1 : (fun s : ℝ ↦ ψ ![(Function.update ![x, ρ] 1 s) 0 / L,
        (Function.update ![x, ρ] 1 s) 1 / a]) = fun s : ℝ ↦ g (s / a) := by
    ext s; simp [g, update_fin2_one]
  change deriv (fun s ↦ ψ ![(Function.update ![x, ρ] 1 s) 0 / L,
      (Function.update ![x, ρ] 1 s) 1 / a]) ρ = deriv g (ρ / a) / a
  rw [hf1]
  exact deriv_comp_div_const g ha ρ

/-- Exact coordinate Laplace--Beltrami operator of the flattened rough membrane metric in `(x, ρ)`
coordinates, derived via `PseudoEuclidean.coordLaplaceBeltrami_eq_adjugate_of_hasDerivAt`. -/
theorem coordLaplaceBeltrami_membraneFlatten
    {a : ℝ} {h h' : ℝ → ℝ} {h'' x ρ fxx fxy fyx fyy : ℝ} {f : (Fin 2 → ℝ) → ℝ}
    (ha : a ≠ 0) (hha : a + h x ≠ 0)
    (hh : ∀ᶠ t in nhds x, HasDerivAt h (h' t) t)
    (hh' : HasDerivAt h' h'' x)
    (hfx : HasDerivAt (fun t ↦ PseudoEuclidean.coordPartialScalar 0 f ![t, ρ]) fxx x)
    (hfxy : HasDerivAt (fun t ↦ PseudoEuclidean.coordPartialScalar 1 f ![t, ρ]) fxy x)
    (hfyx : HasDerivAt (fun s ↦ PseudoEuclidean.coordPartialScalar 0 f ![x, s]) fyx ρ)
    (hfy : HasDerivAt (fun s ↦ PseudoEuclidean.coordPartialScalar 1 f ![x, s]) fyy ρ) :
    PseudoEuclidean.coordLaplaceBeltrami
        (fun _ : Fin 2 ↦ (1 : ℝ)) (membraneFlatten a h) f ![x, ρ] =
      fxx - (h' x * ρ / (a + h x)) * (fxy + fyx) +
        ((2 * h' x ^ 2 - (a + h x) * h'') / (a + h x) ^ 2) * ρ *
          PseudoEuclidean.coordPartialScalar 1 f ![x, ρ] +
        ((1 + (h' x * ρ / a) ^ 2) / (1 + h x / a) ^ 2) * fyy := by
  let ε : Fin 2 → ℝ := fun _ ↦ 1
  let Ψ := membraneFlatten a h
  let p : Fin 2 → ℝ := ![x, ρ]
  have hhx : HasDerivAt h (h' x) x := hh.self_of_nhds
  have hdet_ne : (PseudoEuclidean.firstFundForm ε Ψ p).det ≠ 0 :=
    det_firstFundForm_membraneFlatten_ne_zero hhx ha hha
  let d0 : ℝ := 2 * (1 + h x / a) * (h' x / a)
  have hd : ∀ i : Fin 2,
      HasDerivAt (fun t ↦ (PseudoEuclidean.firstFundForm ε Ψ (Function.update p i t)).det)
        (if i = 0 then d0 else 0) (p i) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> dsimp only [p]
    · have h1 : HasDerivAt (fun t ↦ 1 + h t / a) (0 + h' x / a) x :=
        (hasDerivAt_const x (1 : ℝ)).add (hhx.div_const a)
      rw [zero_add] at h1
      have hbase : HasDerivAt (fun t ↦ (1 + h t / a) ^ 2) d0 x := by
        convert h1.pow 2 using 1; dsimp [d0]; ring
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards [hh] with t ht
      rw [update_fin2_zero]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [det_firstFundForm_membraneFlatten ht]
    · refine (hasDerivAt_const ρ ((1 + h x / a) ^ 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only; rw [update_fin2_one]; simp only [Matrix.cons_val_zero]
      rw [det_firstFundForm_membraneFlatten hhx]
  have hadj_eval : ∀ {x₀ ρ₀ h'₀ : ℝ}, HasDerivAt h h'₀ x₀ →
      (PseudoEuclidean.adjFlux (PseudoEuclidean.firstFundForm ε Ψ) f ![x₀, ρ₀] 0 =
        (1 + h x₀ / a) ^ 2 * PseudoEuclidean.coordPartialScalar 0 f ![x₀, ρ₀] -
          (1 + h x₀ / a) * (h'₀ * ρ₀ / a) *
            PseudoEuclidean.coordPartialScalar 1 f ![x₀, ρ₀]) ∧
      (PseudoEuclidean.adjFlux (PseudoEuclidean.firstFundForm ε Ψ) f ![x₀, ρ₀] 1 =
        -((1 + h x₀ / a) * (h'₀ * ρ₀ / a)) *
            PseudoEuclidean.coordPartialScalar 0 f ![x₀, ρ₀] +
          (1 + (h'₀ * ρ₀ / a) ^ 2) *
            PseudoEuclidean.coordPartialScalar 1 f ![x₀, ρ₀]) := fun {x₀ ρ₀ h'₀} hh₀ ↦ by
    constructor
    · rw [PseudoEuclidean.adjFlux_def, firstFundForm_membraneFlatten hh₀, Fin.sum_univ_two,
        Matrix.adjugate_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    · rw [PseudoEuclidean.adjFlux_def, firstFundForm_membraneFlatten hh₀, Fin.sum_univ_two,
        Matrix.adjugate_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
  have hadj_at_p := hadj_eval (ρ₀ := ρ) hhx
  let w0 : ℝ := 1 + h x / a
  let w0' : ℝ := h' x / a
  have hw0_deriv : HasDerivAt (fun t ↦ 1 + h t / a) w0' x := by
    have h1 := (hasDerivAt_const x (1 : ℝ)).add (hhx.div_const a)
    rwa [zero_add] at h1
  have hw0sq_deriv : HasDerivAt (fun t ↦ (1 + h t / a) ^ 2) (2 * w0 * w0') x := by
    convert hw0_deriv.pow 2 using 1; ring
  have hprod_deriv : HasDerivAt (fun t ↦ (1 + h t / a) * (h' t * ρ / a))
      (w0' * (h' x * ρ / a) + w0 * (h'' * ρ / a)) x :=
    hw0_deriv.mul ((hh'.mul_const ρ).div_const a)
  let u0 : ℝ :=
    (2 * w0 * w0' * PseudoEuclidean.coordPartialScalar 0 f p + w0 ^ 2 * fxx) -
      ((w0' * (h' x * ρ / a) + w0 * (h'' * ρ / a)) *
          PseudoEuclidean.coordPartialScalar 1 f p +
        w0 * (h' x * ρ / a) * fxy)
  let u1 : ℝ :=
    -((w0 * (h' x / a)) * PseudoEuclidean.coordPartialScalar 0 f p +
        (w0 * (h' x * ρ / a)) * fyx) +
      (2 * (h' x / a) ^ 2 * ρ * PseudoEuclidean.coordPartialScalar 1 f p +
        (1 + (h' x * ρ / a) ^ 2) * fyy)
  have hu : ∀ i : Fin 2,
      HasDerivAt (fun t ↦ PseudoEuclidean.adjFlux (PseudoEuclidean.firstFundForm ε Ψ) f
        (Function.update p i t) i) (if i = 0 then u0 else u1) (p i) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> dsimp only [p]
    · have hcomb : HasDerivAt
          (fun t ↦ (1 + h t / a) ^ 2 * PseudoEuclidean.coordPartialScalar 0 f ![t, ρ] -
            (1 + h t / a) * (h' t * ρ / a) * PseudoEuclidean.coordPartialScalar 1 f ![t, ρ])
          u0 x := by
        convert (hw0sq_deriv.mul hfx).sub (hprod_deriv.mul hfxy) using 1
      refine hcomb.congr_of_eventuallyEq ?_
      filter_upwards [hh] with t ht
      rw [update_fin2_zero]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [(hadj_eval ht).1]
    · have hlin : HasDerivAt (fun s : ℝ ↦ (1 + h x / a) * (h' x * s / a))
          (w0 * (h' x / a)) ρ := by
        have h1 : HasDerivAt (fun s : ℝ ↦ h' x * s / a) (h' x / a) ρ := by
          simpa using ((hasDerivAt_id' ρ).const_mul (h' x)).div_const a
        simpa [w0] using h1.const_mul w0
      have hquad : HasDerivAt (fun s : ℝ ↦ 1 + (h' x * s / a) ^ 2)
          (2 * (h' x / a) ^ 2 * ρ) ρ := by
        have h1 : HasDerivAt (fun s : ℝ ↦ h' x * s / a) (h' x / a) ρ := by
          simpa using ((hasDerivAt_id' ρ).const_mul (h' x)).div_const a
        convert (hasDerivAt_const ρ (1 : ℝ)).add (h1.pow 2) using 1; ring
      have hcomb : HasDerivAt
          (fun s ↦ -((1 + h x / a) * (h' x * s / a)) *
              PseudoEuclidean.coordPartialScalar 0 f ![x, s] +
            (1 + (h' x * s / a) ^ 2) * PseudoEuclidean.coordPartialScalar 1 f ![x, s])
          u1 ρ := by
        convert (hlin.neg.mul hfyx).add (hquad.mul hfy) using 1
        dsimp [u1, w0, p]; ring
      refine hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only; rw [update_fin2_one]; simp only [Matrix.cons_val_zero]
      rw [(hadj_eval hhx).2]
  rw [PseudoEuclidean.coordLaplaceBeltrami_eq_adjugate_of_hasDerivAt hdet_ne hd hu,
    Fin.sum_univ_two, det_firstFundForm_membraneFlatten hhx, hadj_at_p.1, hadj_at_p.2]
  simp only [↓reduceIte, Fin.reduceEq]
  have hw0_ne : w0 ≠ 0 := by
    rw [show w0 = (a + h x) / a by dsimp [w0]; field_simp [ha]]
    exact div_ne_zero hha ha
  have hterm1 : h' x * ρ / (a + h x) = w0' * ρ / w0 := by
    dsimp [w0, w0']; field_simp [ha, hha]
  have hterm2 : (2 * h' x ^ 2 - (a + h x) * h'') / (a + h x) ^ 2 =
      (2 * w0' ^ 2 - w0 * (h'' / a)) / w0 ^ 2 := by
    dsimp [w0, w0']; field_simp [ha, hha]
  rw [hterm1, hterm2]
  have hnum : (u0 * w0 ^ 2 - 1 / 2 * d0 *
        (w0 ^ 2 * PseudoEuclidean.coordPartialScalar 0 f p -
          w0 * (h' x * ρ / a) * PseudoEuclidean.coordPartialScalar 1 f p)) +
      (u1 * w0 ^ 2 - 1 / 2 * 0 *
        (-(w0 * (h' x * ρ / a)) * PseudoEuclidean.coordPartialScalar 0 f p +
          (1 + (h' x * ρ / a) ^ 2) * PseudoEuclidean.coordPartialScalar 1 f p)) =
      w0 ^ 4 * fxx - w0 ^ 3 * (w0' * ρ) * (fxy + fyx) +
        w0 ^ 2 * (2 * w0' ^ 2 - w0 * (h'' / a)) * ρ * PseudoEuclidean.coordPartialScalar 1 f p +
        w0 ^ 2 * (1 + (h' x * ρ / a) ^ 2) * fyy := by
    dsimp [u0, u1, d0, w0']
    ring
  rw [hnum, show ((1 + h x / a) ^ 2) ^ 2 = w0 ^ 4 by dsimp [w0]; ring]
  dsimp [p]
  field_simp [hw0_ne]
  dsimp [w0]
  field_simp [ha]

private lemma hasDerivAt_dimless_div_left (F : ℝ → ℝ → ℝ) {c d fval u v : ℝ} (hc : c ≠ 0)
    (hF : HasDerivAt (fun s ↦ F s v) fval u) :
    HasDerivAt (fun t ↦ F (t / c) v / d) (fval / (c * d)) (u * c) := by
  have houter : HasDerivAt (fun s ↦ F s v) fval (u * c / c) := by
    simpa [mul_div_cancel_right₀ u hc] using hF
  have hcomp := (houter.comp (u * c) ((hasDerivAt_id' (u * c)).div_const c)).div_const d
  simpa [Function.comp_def, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hcomp

/-- Exact coordinate Laplace--Beltrami operator in dimensionless coordinates `u = x / L`,
`v = ρ / a` (Eq. (2.7)). -/
theorem coordLaplaceBeltrami_membraneFlatten_dimless
    {L a : ℝ} {h h' : ℝ → ℝ} {h'' u v ψuu ψuv ψvu ψvv : ℝ} {ψ : (Fin 2 → ℝ) → ℝ}
    (hL : L ≠ 0) (ha : a ≠ 0) (hha : a + h (u * L) ≠ 0)
    (hh : ∀ᶠ t in nhds (u * L), HasDerivAt h (h' t) t)
    (hh' : HasDerivAt h' h'' (u * L))
    (hψuu : HasDerivAt (fun s ↦ PseudoEuclidean.coordPartialScalar 0 ψ ![s, v]) ψuu u)
    (hψuv : HasDerivAt (fun s ↦ PseudoEuclidean.coordPartialScalar 1 ψ ![s, v]) ψuv u)
    (hψvu : HasDerivAt (fun s ↦ PseudoEuclidean.coordPartialScalar 0 ψ ![u, s]) ψvu v)
    (hψvv : HasDerivAt (fun s ↦ PseudoEuclidean.coordPartialScalar 1 ψ ![u, s]) ψvv v) :
    PseudoEuclidean.coordLaplaceBeltrami (fun _ : Fin 2 ↦ (1 : ℝ)) (membraneFlatten a h)
        (fun p : Fin 2 → ℝ ↦ ψ ![p 0 / L, p 1 / a]) ![u * L, v * a] =
      (1 / L ^ 2) * ψuu - (h' (u * L) * v / (a + h (u * L)) / L) * (ψuv + ψvu) +
        ((2 * h' (u * L) ^ 2 - (a + h (u * L)) * h'') / (a + h (u * L)) ^ 2) * v *
          PseudoEuclidean.coordPartialScalar 1 ψ ![u, v] +
        ((1 + (h' (u * L) * v) ^ 2) / a ^ 2) * (1 + h (u * L) / a) ^ (-2 : ℝ) * ψvv := by
  have hfx : HasDerivAt
      (fun t ↦ PseudoEuclidean.coordPartialScalar 0
        (fun p : Fin 2 → ℝ ↦ ψ ![p 0 / L, p 1 / a]) ![t, v * a]) (ψuu / L ^ 2) (u * L) := by
    have hcomp := hasDerivAt_dimless_div_left
      (fun s r ↦ PseudoEuclidean.coordPartialScalar 0 ψ ![s, r]) (d := L) hL hψuu
    rw [show ψuu / (L * L) = ψuu / L ^ 2 by ring] at hcomp
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [coordPartialScalar_dimless_zero hL, mul_div_cancel_right₀ v ha]
  have hfxy : HasDerivAt
      (fun t ↦ PseudoEuclidean.coordPartialScalar 1
        (fun p : Fin 2 → ℝ ↦ ψ ![p 0 / L, p 1 / a]) ![t, v * a]) (ψuv / (L * a)) (u * L) := by
    have hcomp := hasDerivAt_dimless_div_left
      (fun s r ↦ PseudoEuclidean.coordPartialScalar 1 ψ ![s, r]) (d := a) hL hψuv
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [coordPartialScalar_dimless_one ha, mul_div_cancel_right₀ v ha]
  have hfyx : HasDerivAt
      (fun s ↦ PseudoEuclidean.coordPartialScalar 0
        (fun p : Fin 2 → ℝ ↦ ψ ![p 0 / L, p 1 / a]) ![u * L, s]) (ψvu / (L * a)) (v * a) := by
    have hcomp := hasDerivAt_dimless_div_left
      (fun r s ↦ PseudoEuclidean.coordPartialScalar 0 ψ ![s, r]) (d := L) ha hψvu
    rw [show ψvu / (a * L) = ψvu / (L * a) by ring] at hcomp
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [coordPartialScalar_dimless_zero hL, mul_div_cancel_right₀ u hL]
  have hfy : HasDerivAt
      (fun s ↦ PseudoEuclidean.coordPartialScalar 1
        (fun p : Fin 2 → ℝ ↦ ψ ![p 0 / L, p 1 / a]) ![u * L, s]) (ψvv / a ^ 2) (v * a) := by
    have hcomp := hasDerivAt_dimless_div_left
      (fun r s ↦ PseudoEuclidean.coordPartialScalar 1 ψ ![s, r]) (d := a) ha hψvv
    rw [show ψvv / (a * a) = ψvv / a ^ 2 by ring] at hcomp
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [coordPartialScalar_dimless_one ha, mul_div_cancel_right₀ u hL]
  rw [coordLaplaceBeltrami_membraneFlatten ha hha hh hh' hfx hfxy hfyx hfy,
    coordPartialScalar_dimless_one ha, mul_div_cancel_right₀ u hL, mul_div_cancel_right₀ v ha]
  have h_inv : ((1 + h (u * L) / a) ^ 2)⁻¹ = (1 + h (u * L) / a) ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = ((-(2 : ℕ) : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast, zpow_neg, zpow_natCast]
  have h1 : h' (u * L) * (v * a) / (a + h (u * L)) * (ψuv / (L * a) + ψvu / (L * a)) =
      h' (u * L) * v / (a + h (u * L)) / L * (ψuv + ψvu) := by
    field_simp [hL, ha, hha]
  have h2 : (2 * h' (u * L) ^ 2 - (a + h (u * L)) * h'') / (a + h (u * L)) ^ 2 * (v * a) *
      (PseudoEuclidean.coordPartialScalar 1 ψ ![u, v] / a) =
      (2 * h' (u * L) ^ 2 - (a + h (u * L)) * h'') / (a + h (u * L)) ^ 2 * v *
        PseudoEuclidean.coordPartialScalar 1 ψ ![u, v] := by
    field_simp [ha]
  have h3 : (1 + (h' (u * L) * (v * a) / a) ^ 2) / (1 + h (u * L) / a) ^ 2 * (ψvv / a ^ 2) =
      (1 + (h' (u * L) * v) ^ 2) / a ^ 2 * (1 + h (u * L) / a) ^ (-2 : ℝ) * ψvv := by
    rw [← h_inv]; field_simp [ha]
  rw [h1, h2, h3]
  ring

/-- Zeroth-gradient dimensionless Laplace--Beltrami specialization: when `h' (u * L) = 0` and
`h'' = 0`, `coordLaplaceBeltrami` reduces exactly to
`(1 / L^2) ∂_u^2 ψ + (1 / a^2) (1 + h (u * L) / a)^(-2) ∂_v^2 ψ`. -/
theorem coordLaplaceBeltrami_membraneFlatten_dimless_zeroGrad
    {L a : ℝ} {h h' : ℝ → ℝ} {h'' u v ψuu ψuv ψvu ψvv : ℝ} {ψ : (Fin 2 → ℝ) → ℝ}
    (hL : L ≠ 0) (ha : a ≠ 0) (hha : a + h (u * L) ≠ 0)
    (hh : ∀ᶠ t in nhds (u * L), HasDerivAt h (h' t) t)
    (hh' : HasDerivAt h' h'' (u * L))
    (hh'0 : h' (u * L) = 0) (hh''0 : h'' = 0)
    (hψuu : HasDerivAt (fun s ↦ PseudoEuclidean.coordPartialScalar 0 ψ ![s, v]) ψuu u)
    (hψuv : HasDerivAt (fun s ↦ PseudoEuclidean.coordPartialScalar 1 ψ ![s, v]) ψuv u)
    (hψvu : HasDerivAt (fun s ↦ PseudoEuclidean.coordPartialScalar 0 ψ ![u, s]) ψvu v)
    (hψvv : HasDerivAt (fun s ↦ PseudoEuclidean.coordPartialScalar 1 ψ ![u, s]) ψvv v) :
    PseudoEuclidean.coordLaplaceBeltrami (fun _ : Fin 2 ↦ (1 : ℝ)) (membraneFlatten a h)
        (fun p : Fin 2 → ℝ ↦ ψ ![p 0 / L, p 1 / a]) ![u * L, v * a] =
      (1 / L ^ 2) * ψuu + (1 / a ^ 2) * (1 + h (u * L) / a) ^ (-2 : ℝ) * ψvv := by
  rw [coordLaplaceBeltrami_membraneFlatten_dimless hL ha hha hh hh' hψuu hψuv hψvu hψvv,
    hh'0, hh''0]
  ring

/-- Second-order roughness perturbation potential `M(u) = 2 h(uL)/a^3 - 3 h(uL)^2/a^4`
(Eq. (2.9)). -/
def roughPerturbationPotential (L a : ℝ) (h : ℝ → ℝ) (u : ℝ) : ℝ :=
  2 * h (u * L) / a ^ 3 - 3 * h (u * L) ^ 2 / a ^ 4
theorem roughPerturbationPotential_def (L a : ℝ) (h : ℝ → ℝ) (u : ℝ) :
    roughPerturbationPotential L a h u =
      2 * h (u * L) / a ^ 3 - 3 * h (u * L) ^ 2 / a ^ 4 := by rfl
@[simp, grind =] theorem roughPerturbationPotential_apply (L a : ℝ) (h : ℝ → ℝ) (u : ℝ) :
    roughPerturbationPotential L a h u =
      2 * h (u * L) / a ^ 3 - 3 * h (u * L) ^ 2 / a ^ 4 := by rfl

/-- Second-order perturbative spatial operator `-P` in dimensionless coordinates `(u, v)`
(Eq. (2.8)). -/
def spatialRoughNegOp (L a : ℝ) (h : ℝ → ℝ) (ψ : (Fin 2 → ℝ) → ℝ) (uv : Fin 2 → ℝ) : ℝ :=
  (1 / L ^ 2) *
      PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 0 ψ) uv +
    (1 / a ^ 2) *
      PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 1 ψ) uv -
    roughPerturbationPotential L a h (uv 0) *
      PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 1 ψ) uv
theorem spatialRoughNegOp_def (L a : ℝ) (h : ℝ → ℝ) (ψ : (Fin 2 → ℝ) → ℝ) (uv : Fin 2 → ℝ) :
    spatialRoughNegOp L a h ψ uv =
      (1 / L ^ 2) *
          PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 0 ψ) uv +
        (1 / a ^ 2) *
          PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 1 ψ) uv -
        roughPerturbationPotential L a h (uv 0) *
          PseudoEuclidean.coordPartialScalar 1
            (PseudoEuclidean.coordPartialScalar 1 ψ) uv := by rfl
@[simp, grind =] theorem spatialRoughNegOp_apply (L a : ℝ) (h : ℝ → ℝ) (ψ : (Fin 2 → ℝ) → ℝ)
    (uv : Fin 2 → ℝ) :
    spatialRoughNegOp L a h ψ uv =
      (1 / L ^ 2) *
          PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 0 ψ) uv +
        (1 / a ^ 2) *
          PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 1 ψ) uv -
        roughPerturbationPotential L a h (uv 0) *
          PseudoEuclidean.coordPartialScalar 1
            (PseudoEuclidean.coordPartialScalar 1 ψ) uv := by rfl

/-- Factorization of `spatialRoughNegOp` showing the second-order Taylor polynomial
`1 - 2 δ + 3 δ^2` of `(1 + δ)^(-2)` with `δ = h(u L) / a`. -/
theorem spatialRoughNegOp_eq_taylor {L a : ℝ} (ha : a ≠ 0) (h : ℝ → ℝ)
    (ψ : (Fin 2 → ℝ) → ℝ) (uv : Fin 2 → ℝ) :
    spatialRoughNegOp L a h ψ uv =
      (1 / L ^ 2) *
          PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 0 ψ) uv +
        (1 / a ^ 2) *
          (1 - 2 * (h (uv 0 * L) / a) + 3 * (h (uv 0 * L) / a) ^ 2) *
          PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 1 ψ) uv := by
  rw [spatialRoughNegOp_apply, roughPerturbationPotential_apply]
  field_simp [ha]
  ring

/-- Exact remainder formula for the second-order Taylor expansion of `(1 + δ)^(-2)` when
`|δ| < 1`. -/
theorem abs_inv_one_add_sq_sub_taylor_eq {δ : ℝ} (hδ : |δ| < 1) :
    |(1 + δ) ^ (-2 : ℝ) - (1 - 2 * δ + 3 * δ ^ 2)| =
      |δ ^ 3 * (4 + 3 * δ) / (1 + δ) ^ 2| := by
  have h1d_ne : 1 + δ ≠ 0 := by linarith [(abs_lt.mp hδ).1]
  rw [show (-2 : ℝ) = ((-(2 : ℕ) : ℤ) : ℝ) by norm_num,
    Real.rpow_intCast, zpow_neg, zpow_natCast]
  have halg : ((1 + δ) ^ 2)⁻¹ - (1 - 2 * δ + 3 * δ ^ 2) =
      -(δ ^ 3 * (4 + 3 * δ) / (1 + δ) ^ 2) := by
    field_simp [h1d_ne]; ring
  rw [halg, abs_neg]

/-- Rigorous truncation bound justifying the second-order expansion `(1 + δ)^(-2) ≈ 1 - 2δ + 3δ^2`
in Eqs. (2.8)--(2.9) whenever `|δ| < 1`. -/
theorem abs_inv_one_add_sq_sub_taylor {δ : ℝ} (hδ : |δ| < 1) :
    |(1 + δ) ^ (-2 : ℝ) - (1 - 2 * δ + 3 * δ ^ 2)| ≤
      (4 + 3 * |δ|) * |δ| ^ 3 / (1 - |δ|) ^ 2 := by
  rw [abs_inv_one_add_sq_sub_taylor_eq hδ, abs_div, abs_mul, abs_pow, abs_pow]
  have h1_sub_pos : 0 < 1 - |δ| := sub_pos.mpr hδ
  have h1_sub_le : 1 - |δ| ≤ |1 + δ| :=
    (by linarith [neg_abs_le δ] : 1 - |δ| ≤ 1 + δ).trans (le_abs_self _)
  have hden_pos : 0 < (1 - |δ|) ^ 2 := sq_pos_of_pos h1_sub_pos
  have hden_le : (1 - |δ|) ^ 2 ≤ |1 + δ| ^ 2 := pow_le_pow_left₀ h1_sub_pos.le h1_sub_le 2
  have hnum_le : |δ| ^ 3 * |4 + 3 * δ| ≤ (4 + 3 * |δ|) * |δ| ^ 3 := by
    have htri : |4 + 3 * δ| ≤ 4 + 3 * |δ| := by
      calc |4 + 3 * δ| ≤ |(4 : ℝ)| + |3 * δ| := abs_add_le _ _
        _ = 4 + 3 * |δ| := by norm_num [abs_mul]
    nlinarith [pow_nonneg (abs_nonneg δ) 3]
  calc
    |δ| ^ 3 * |4 + 3 * δ| / |1 + δ| ^ 2
        ≤ ((4 + 3 * |δ|) * |δ| ^ 3) / |1 + δ| ^ 2 :=
      div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
    _ ≤ ((4 + 3 * |δ|) * |δ| ^ 3) / (1 - |δ|) ^ 2 :=
      div_le_div_of_nonneg_left
        (mul_nonneg (by linarith [abs_nonneg δ]) (pow_nonneg (abs_nonneg δ) 3))
        hden_pos hden_le

/-- Pointwise truncation bound between the zeroth-gradient dimensionless Laplace--Beltrami
operator and `spatialRoughNegOp` when `|h(uL) / a| < 1`. -/
theorem abs_zeroGradOp_sub_spatialRoughNegOp {L a : ℝ} (ha : a ≠ 0)
    (h : ℝ → ℝ) (ψ : (Fin 2 → ℝ) → ℝ) (uv : Fin 2 → ℝ)
    (hδ : |h (uv 0 * L) / a| < 1) :
    |((1 / L ^ 2) *
          PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 0 ψ) uv +
        (1 / a ^ 2) * (1 + h (uv 0 * L) / a) ^ (-2 : ℝ) *
          PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 1 ψ) uv) -
      spatialRoughNegOp L a h ψ uv| ≤
      ((4 + 3 * |h (uv 0 * L) / a|) * |h (uv 0 * L) / a| ^ 3 /
          (1 - |h (uv 0 * L) / a|) ^ 2 / a ^ 2) *
        |PseudoEuclidean.coordPartialScalar 1
          (PseudoEuclidean.coordPartialScalar 1 ψ) uv| := by
  rw [spatialRoughNegOp_eq_taylor ha]
  set δ := h (uv 0 * L) / a
  set ψvv := PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 1 ψ) uv
  have hdiff : ((1 / L ^ 2) *
          PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 0 ψ) uv +
        (1 / a ^ 2) * (1 + δ) ^ (-2 : ℝ) * ψvv) -
      ((1 / L ^ 2) *
          PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 0 ψ) uv +
        (1 / a ^ 2) * (1 - 2 * δ + 3 * δ ^ 2) * ψvv) =
      (((1 + δ) ^ (-2 : ℝ) - (1 - 2 * δ + 3 * δ ^ 2)) / a ^ 2) * ψvv := by ring
  rw [hdiff, abs_mul, abs_div, abs_sq]
  have hbd := div_le_div_of_nonneg_right (abs_inv_one_add_sq_sub_taylor hδ) (sq_nonneg a)
  exact mul_le_mul_of_nonneg_right hbd (abs_nonneg ψvv)

/-- Non-vacuity witness for a periodic sinusoidal rough membrane `h(x) = ε * cos(2π x / L)` with
`|ε| < a`: all geometric flattening and perturbative Taylor truncation hypotheses hold jointly. -/
theorem roughMembrane_sinusoidal_witness {L a ε : ℝ} (hL : 0 < L) (ha : 0 < a) (hε : |ε| < a)
    (u : ℝ) :
    let h : ℝ → ℝ := fun x ↦ ε * Real.cos (2 * Real.pi * x / L)
    (∀ x, 0 < a + h x) ∧
      Set.BijOn (membraneFlatten a h) (flatMembraneDomain L a) (roughMembraneDomain L a h) ∧
      membraneFlatten a h (dimlessCoordMap L a ![1 / 2, 1 / 2]) ∈ roughMembraneOpen L a h ∧
      |h (u * L) / a| < 1 := by
  intro h
  have hbound : ∀ x, |h x| ≤ |ε| := fun x ↦ by
    dsimp only [h]
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_cos_le_one _)
  have hpos : ∀ x, 0 < a + h x := fun x ↦ by
    have hx : -|ε| ≤ h x := (neg_le_neg (hbound x)).trans (neg_abs_le (h x))
    linarith
  have hmid : dimlessCoordMap L a ![1 / 2, 1 / 2] ∈ flatMembraneOpen L a := by
    rw [← mem_unitSquareDomain_iff_dimless hL ha, TauCeti.PDE.unitSquareDomain_def,
      TauCeti.PDE.mem_openBox_iff, Fin.forall_fin_two]
    constructor <;> constructor <;> norm_num
  have hrough : membraneFlatten a h (dimlessCoordMap L a ![1 / 2, 1 / 2]) ∈
      roughMembraneOpen L a h :=
    (bijOn_membraneFlatten_open ha hpos).mapsTo hmid
  have hδ : |h (u * L) / a| < 1 := by
    rw [abs_div, abs_of_pos ha]
    exact (div_lt_one ha).mpr ((hbound (u * L)).trans_lt hε)
  exact ⟨hpos, bijOn_membraneFlatten ha hpos, hrough, hδ⟩

end LaplaceBeltramiAndPerturbation

end Papers.arxiv_2404_13187
