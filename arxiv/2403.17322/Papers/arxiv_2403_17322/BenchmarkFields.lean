module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yexin Li, Ping Jiang, Haochen Li, "A novel
   directly energy-preserving method for charged particle dynamics", arXiv:2403.17322 (v1),
   https://arxiv.org/abs/2403.17322, DOI: https://doi.org/10.1016/j.cam.2024.115869. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2403_17322.LorentzSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Electromagnetic Benchmark Systems for Charged Particle Dynamics

Continuous electromagnetic potentials, fields, cylindrical and toroidal coordinate frames,
$C^\infty$ regularity off the symmetry axis, vector-calculus identities ($-\nabla U = \mathbf{E}$,
$\nabla \times \mathbf{A} = \mathbf{B}$, $\nabla \cdot \mathbf{B} = 0$), initial data, and exact
Hamiltonian and canonical momentum invariants for the Section 4 test systems of Li, Jiang, and Li.

## Main declarations

- **Cylindrical geometry**: `offZAxis`, `isOpen_offZAxis`, `cylRadius`, `cylRadius_sq`, `cylBasisR`,
  `cylBasisXi`, `basisZ`, `cylRadius_pos_of_mem_offZAxis`, `contDiffOn_cylRadius`,
  `partialDeriv_cylRadius`, `grad_cylRadius`, `dotProduct_cylBasisR_cylBasisXi`,
  `dotProduct_cylBasisR_self`, `dotProduct_cylBasisXi_self`, `dotProduct_basisZ_self`.
- **Subsection 4.1**: `staticPotential`, `staticElectricField`, `staticMagField`, `staticInitPos`,
  `staticInitVel`, `staticStep`, `staticVecPotential`, `staticVecPotentialLiteral`,
  `staticCanonicalAngMom`, `staticMagMoment`, `contDiffOn_staticPotential`,
  `contDiffOn_staticMagField`, `neg_grad_staticPotential`, `curl3D_staticVecPotential`,
  `divergence_staticMagField`, `lorentzHamiltonian_staticPotential`,
  `staticCanonicalAngMom_cylindrical_deriv`, `staticCanonicalAngMom_eq_cylindrical`,
  `staticField_conserves_energy_and_angMom`.
- **Subsection 4.2**: `quarticPotential`, `quarticMagField`, `quarticInitPos`, `quarticInitVel`,
  `quarticStep`, `contDiff_quarticPotential`, `grad_quarticPotential`, `quarticPotential_eq_sep`.
- **Subsection 4.3**: `toroidalPoloidalRadius`, `toroidalBasisTheta`,
  `tokamakMagFieldToroidalParam`, `tokamakMagFieldToroidal`, `tokamakMagField`,
  `tokamakVecPotential`, `tokamakVecPotentialLiteral`, `tokamakInitPos`, `tokamakTransitVel`,
  `tokamakBananaVel`, `tokamakStep`, `tokamakCanonicalMom`, `contDiffOn_tokamakMagField`,
  `tokamakMagFieldToroidal_eq_tokamakMagField`, `curl3D_tokamakVecPotential`,
  `divergence_tokamakMagField`, `tokamakField_conserves_energy_and_mom`.

## Source correspondence

From `arXiv:2403.17322v1`, `DG-20240228.tex`, Section 4:
- `\label{sec:5s1}`, `\eqref{eq:5s1}`–`\eqref{eq:5s2}`: `staticPotential`, `staticElectricField`,
  `staticMagField`, `staticVecPotential`, `staticCanonicalAngMom`, `staticMagMoment`,
  `neg_grad_staticPotential`, `curl3D_staticVecPotential`,
  `staticField_conserves_energy_and_angMom`.
- `\label{sec:5s2}`, `\eqref{eq:6s1}`–`\eqref{eq:6s3}`: `quarticPotential`, `quarticMagField`,
  `quarticInitPos`, `quarticInitVel`, `quarticStep`, `grad_quarticPotential`.
- `\label{sec:5s3}`, `\eqref{eq:5s3}`–`\eqref{eq:5s5}`: `tokamakMagFieldToroidal`,
  `tokamakMagField`, `tokamakVecPotential`, `tokamakCanonicalMom`, `curl3D_tokamakVecPotential`,
  `tokamakMagFieldToroidal_eq_tokamakMagField`, `tokamakField_conserves_energy_and_mom`.

## Formalization Notes

Both literal and repaired vector potentials are defined here for comparison in `Errata.lean`:
- Subsection 4.1 (`\label{sec:5s1}`, L379) prints $\mathbf{A} = \frac{R^2}{3}R\mathbf{e}_\xi$
  (`staticVecPotentialLiteral`); omitting the extra factor $R$ gives `staticVecPotential` with
  $\nabla \times \mathbf{A} = R\mathbf{e}_z$ (`curl3D_staticVecPotential`).
- Subsection 4.3 (`\label{sec:5s3}`, `\eqref{eq:5s4}`) prints $+\frac{\ln R}{2}\mathbf{e}_z$
  (`tokamakVecPotentialLiteral`); flipping that sign to $-\frac{\ln R}{2}\mathbf{e}_z$ gives
  `tokamakVecPotential` with $\nabla \times \mathbf{A} = \mathbf{B}$ (`curl3D_tokamakVecPotential`).
-/

public section

namespace Papers.arxiv_2403_17322

open PaperLib
open Dynamics
open scoped ContDiff Matrix Topology

/-! ### Cylindrical geometry away from the $z$-axis -/

section CylindricalGeometry

/-- The open complement $\mathbb{R}^3 \setminus \{x_0 = x_1 = 0\}$ of the $z$-axis. -/
def offZAxis : Set (Fin 3 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 ≠ 0}
theorem offZAxis_def : offZAxis = {x | x 0 ^ 2 + x 1 ^ 2 ≠ 0} := by rfl
@[simp, grind =] theorem mem_offZAxis_iff {x : Fin 3 → ℝ} :
    x ∈ offZAxis ↔ x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by rfl

/-- `offZAxis` is an open subset of `Fin 3 → ℝ`. -/
theorem isOpen_offZAxis : IsOpen offZAxis :=
  isOpen_ne_fun (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const

/-- Cylindrical radial coordinate $R(\mathbf{x}) = \sqrt{x_0^2 + x_1^2}$ on `Fin 3 → ℝ`. -/
noncomputable def cylRadius (x : Fin 3 → ℝ) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
theorem cylRadius_def (x : Fin 3 → ℝ) : cylRadius x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by rfl
@[simp, grind =] theorem cylRadius_apply (x : Fin 3 → ℝ) :
    cylRadius x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by rfl

/-- Squaring `cylRadius x` recovers $x_0^2 + x_1^2$. -/
theorem cylRadius_sq (x : Fin 3 → ℝ) : cylRadius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Away from the $z$-axis, `cylRadius x` is strictly positive. -/
theorem cylRadius_pos_of_mem_offZAxis {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) : 0 < cylRadius x :=
  Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm (mem_offZAxis_iff.mp hx)))

private lemma cylRadius_ne_zero {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) : cylRadius x ≠ 0 :=
  (cylRadius_pos_of_mem_offZAxis hx).ne'

/-- `cylRadius` is $C^\infty$ on `offZAxis`. -/
theorem contDiffOn_cylRadius : ContDiffOn ℝ ⊤ cylRadius offZAxis :=
  ContDiffOn.sqrt ((((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).pow 2).add
    ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).pow 2)).contDiffOn) fun _ hx ↦ mem_offZAxis_iff.mp hx

private lemma differentiableAt_cylRadius {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) :
    DifferentiableAt ℝ cylRadius x :=
  (contDiffOn_cylRadius.contDiffAt (isOpen_offZAxis.mem_nhds hx)).differentiableAt (by simp)

private lemma partialDeriv_coord_pow {m : ℕ} (i j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv i (fun y : Fin 3 → ℝ ↦ y j ^ m) x =
      if i = j then (m : ℝ) * x j ^ (m - 1) else 0 := by
  have hg : HasDerivAt (fun t : ℝ ↦ t ^ m) ((m : ℝ) * x j ^ (m - 1)) (x j) := hasDerivAt_pow m (x j)
  have hcomp := partialDeriv_comp_real (g := fun t : ℝ ↦ t ^ m) (f := fun y : Fin 3 → ℝ ↦ y j)
    i hg.differentiableAt (differentiableAt_apply j x)
  rw [Function.comp_def] at hcomp; rw [hcomp, hg.deriv]
  by_cases hij : i = j
  · subst hij; rw [partialDeriv_coord_self, mul_one]; simp
  · rw [partialDeriv_coord_of_ne hij, mul_zero]; simp [hij]

private lemma partialDeriv_radSq (i : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv i (fun y : Fin 3 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2) x =
      match i with | 0 => 2 * x 0 | 1 => 2 * x 1 | 2 => 0 := by
  rw [partialDeriv_add i ((differentiableAt_apply 0 x).fun_pow 2)
      ((differentiableAt_apply 1 x).fun_pow 2),
    partialDeriv_coord_pow i 0 x, partialDeriv_coord_pow i 1 x]
  match i with | 0 => simp | 1 => simp | 2 => simp

/-- Coordinate partial derivatives of `cylRadius` at any `x ∈ offZAxis`. -/
theorem partialDeriv_cylRadius {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) (i : Fin 3) :
    partialDeriv i cylRadius x =
      match i with | 0 => x 0 / cylRadius x | 1 => x 1 / cylRadius x | 2 => 0 := by
  have hf := ((differentiableAt_apply (𝕜 := ℝ) 0 x).fun_pow 2).fun_add
    ((differentiableAt_apply (𝕜 := ℝ) 1 x).fun_pow 2)
  have hsqrt := Real.hasDerivAt_sqrt (mem_offZAxis_iff.mp hx)
  change partialDeriv i (Real.sqrt ∘ fun y : Fin 3 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2) x = _
  rw [partialDeriv_comp_real i hsqrt.differentiableAt hf, hsqrt.deriv, partialDeriv_radSq,
    ← cylRadius_def]
  match i with | 0 => dsimp only; ring | 1 => dsimp only; ring | 2 => dsimp only; ring

/-- Cylindrical radial unit vector $\mathbf{e}_R(\mathbf{x}) = (x_0 / R, x_1 / R, 0)^\top$. -/
noncomputable def cylBasisR (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 / cylRadius x, x 1 / cylRadius x, 0]
theorem cylBasisR_def (x : Fin 3 → ℝ) :
    cylBasisR x = ![x 0 / cylRadius x, x 1 / cylRadius x, 0] := by rfl
theorem cylBasisR_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    cylBasisR x i = (![x 0 / cylRadius x, x 1 / cylRadius x, 0] : Fin 3 → ℝ) i := by rfl

/-- Cylindrical azimuthal unit vector $\mathbf{e}_\xi(\mathbf{x}) = (-x_1 / R, x_0 / R, 0)^\top$. -/
noncomputable def cylBasisXi (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 1 / cylRadius x, x 0 / cylRadius x, 0]
theorem cylBasisXi_def (x : Fin 3 → ℝ) :
    cylBasisXi x = ![-x 1 / cylRadius x, x 0 / cylRadius x, 0] := by rfl
theorem cylBasisXi_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    cylBasisXi x i = (![-x 1 / cylRadius x, x 0 / cylRadius x, 0] : Fin 3 → ℝ) i := by rfl

/-- Vertical Cartesian unit vector $\mathbf{e}_z = (0, 0, 1)^\top$. -/
def basisZ : Fin 3 → ℝ := ![0, 0, (1 : ℝ)]
theorem basisZ_def : basisZ = ![0, 0, (1 : ℝ)] := by rfl
theorem basisZ_apply (i : Fin 3) : basisZ i = (![0, 0, (1 : ℝ)] : Fin 3 → ℝ) i := by rfl
@[simp, grind =] theorem basisZ_zero : basisZ 0 = 0 := by rfl
@[simp, grind =] theorem basisZ_one : basisZ 1 = 0 := by rfl
@[simp, grind =] theorem basisZ_two : basisZ 2 = 1 := by rfl

/-- Away from the $z$-axis, the gradient of `cylRadius` equals `cylBasisR`. -/
theorem grad_cylRadius {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) : grad cylRadius x = cylBasisR x := by
  funext i; rw [grad_apply, partialDeriv_cylRadius hx, cylBasisR_def]
  match i with | 0 => rfl | 1 => rfl | 2 => rfl

/-- `cylBasisR x` and `cylBasisXi x` are pointwise orthogonal. -/
theorem dotProduct_cylBasisR_cylBasisXi (x : Fin 3 → ℝ) :
    dotProduct (cylBasisR x) (cylBasisXi x) = 0 := by
  rw [cylBasisR_def, cylBasisXi_def, dotProduct, Fin.sum_univ_three]; dsimp; ring

/-- On `offZAxis`, `cylBasisR x` has unit Euclidean norm squared. -/
theorem dotProduct_cylBasisR_self {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) :
    dotProduct (cylBasisR x) (cylBasisR x) = 1 := by
  have hR := cylRadius_ne_zero hx
  rw [cylBasisR_def, dotProduct, Fin.sum_univ_three]; dsimp; field_simp; linarith [cylRadius_sq x]

/-- On `offZAxis`, `cylBasisXi x` has unit Euclidean norm squared. -/
theorem dotProduct_cylBasisXi_self {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) :
    dotProduct (cylBasisXi x) (cylBasisXi x) = 1 := by
  have hR := cylRadius_ne_zero hx
  rw [cylBasisXi_def, dotProduct, Fin.sum_univ_three]; dsimp; field_simp; linarith [cylRadius_sq x]

/-- `basisZ` has unit Euclidean norm squared. -/
theorem dotProduct_basisZ_self : dotProduct basisZ basisZ = 1 := by
  simp [basisZ_def, dotProduct, Fin.sum_univ_three]

end CylindricalGeometry

/-! ### Private trajectory calculus helpers -/

section TrajectoryHelpers

private noncomputable def phaseEquivCLM : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] (Fin 6 → ℝ) :=
  IsBoundedLinearMap.toContinuousLinearMap phaseEquiv.toLinearMap
    (phaseEquiv.toLinearMap.isLinear.with_bound 1 fun p ↦ by
      rw [one_mul]; exact (norm_phaseEquiv_eq p).le)

private lemma hasDerivWithinAt_cylRadius_comp {x v : ℝ → Fin 3 → ℝ} {s : Set ℝ} {t : ℝ}
    (hx_mem : x t ∈ offZAxis) (hx : HasDerivWithinAt x (v t) s t) :
    HasDerivWithinAt (fun τ ↦ cylRadius (x τ))
      ((x t 0 * v t 0 + x t 1 * v t 1) / cylRadius (x t)) s t := by
  refine ((differentiableAt_cylRadius hx_mem).hasFDerivAt.comp_hasDerivWithinAt t hx).congr_deriv ?_
  rw [fderiv_apply_eq_dotProduct_grad, grad_cylRadius hx_mem, cylBasisR_def, dotProduct,
    Fin.sum_univ_three]; dsimp; ring

private lemma hasDerivWithinAt_planarAngMom {x v : ℝ → Fin 3 → ℝ} {w : Fin 3 → ℝ}
    {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x (v t) s t) (hv : HasDerivWithinAt v w s t) :
    HasDerivWithinAt (fun τ ↦ x τ 0 * v τ 1 - x τ 1 * v τ 0) (x t 0 * w 1 - x t 1 * w 0) s t := by
  have hx' (i : Fin 3) : HasDerivWithinAt (fun τ ↦ x τ i) (v t i) s t :=
    (hasFDerivAt_apply (𝕜 := ℝ) i (x t)).comp_hasDerivWithinAt t hx
  have hv' (i : Fin 3) : HasDerivWithinAt (fun τ ↦ v τ i) (w i) s t :=
    (hasFDerivAt_apply (𝕜 := ℝ) i (v t)).comp_hasDerivWithinAt t hv
  exact (((hx' 0).mul (hv' 1)).sub ((hx' 1).mul (hv' 0))).congr_deriv (by ring)

private lemma eq_of_isPreconnected_hasDerivWithinAt_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hf : ∀ τ ∈ s, HasDerivWithinAt f 0 s τ)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) : f t = f t₀ := by
  have hbound := hs.convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun _ _ ↦ by rw [norm_zero]) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound; exact hbound

end TrajectoryHelpers

/-! ### Subsection 4.1: 2D dynamics in a static non-uniform electromagnetic field -/

section StaticElectromagneticField

/-- Coulombic scalar potential $U(\mathbf{x}) = \frac{10^{-2}}{R(\mathbf{x})}$. -/
noncomputable def staticPotential (x : Fin 3 → ℝ) : ℝ := (1 / 100 : ℝ) / cylRadius x
theorem staticPotential_def (x : Fin 3 → ℝ) :
    staticPotential x = (1 / 100 : ℝ) / cylRadius x := by rfl

/-- Electric field $\mathbf{E} = \frac{10^{-2}}{R^3}(x_0, x_1, 0)^\top$. -/
noncomputable def staticElectricField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ((1 / 100 : ℝ) / cylRadius x ^ 3) • ![x 0, x 1, 0]
theorem staticElectricField_def (x : Fin 3 → ℝ) :
    staticElectricField x = ((1 / 100 : ℝ) / cylRadius x ^ 3) • ![x 0, x 1, 0] := by rfl

/-- Axial magnetic field $\mathbf{B}(\mathbf{x}) = R(\mathbf{x})\mathbf{e}_z$. -/
noncomputable def staticMagField (x : Fin 3 → ℝ) : Fin 3 → ℝ := cylRadius x • basisZ
theorem staticMagField_def (x : Fin 3 → ℝ) : staticMagField x = cylRadius x • basisZ := by rfl
theorem staticMagField_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    staticMagField x i = cylRadius x * basisZ i := by rfl

/-- Repaired cylindrical vector potential $\mathbf{A} = \frac{R^2}{3}\mathbf{e}_\xi$. -/
noncomputable def staticVecPotential (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (cylRadius x ^ 2 / 3) • cylBasisXi x
theorem staticVecPotential_def (x : Fin 3 → ℝ) :
    staticVecPotential x = (cylRadius x ^ 2 / 3) • cylBasisXi x := by rfl

/-- Literal cylindrical vector potential
$\mathbf{A}_{\mathrm{lit}} = \frac{R^2}{3}R\mathbf{e}_\xi$. -/
noncomputable def staticVecPotentialLiteral (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ((cylRadius x ^ 2 / 3) * cylRadius x) • cylBasisXi x
theorem staticVecPotentialLiteral_def (x : Fin 3 → ℝ) :
    staticVecPotentialLiteral x = ((cylRadius x ^ 2 / 3) * cylRadius x) • cylBasisXi x := by rfl

/-- Static-field benchmark initial position $\mathbf{x}_0 = (0, 1, 0)^\top$. -/
def staticInitPos : Fin 3 → ℝ := ![0, 1, 0]
theorem staticInitPos_def : staticInitPos = ![0, 1, 0] := by rfl

/-- Static-field benchmark initial velocity $\mathbf{v}_0 = (0.1, 0.01, 0)^\top$. -/
noncomputable def staticInitVel : Fin 3 → ℝ := ![1 / 10, 1 / 100, 0]
theorem staticInitVel_def : staticInitVel = ![1 / 10, 1 / 100, 0] := by rfl

/-- Static-field benchmark time step $h = \pi / 10$. -/
noncomputable def staticStep : ℝ := Real.pi / 10
theorem staticStep_def : staticStep = Real.pi / 10 := by rfl

/-- `staticInitPos` lies in `offZAxis`. -/
theorem staticInitPos_mem_offZAxis : staticInitPos ∈ offZAxis := by simp [staticInitPos_def]

/-- `cylRadius staticInitPos` equals `1`. -/
theorem cylRadius_staticInitPos : cylRadius staticInitPos = 1 := by simp [staticInitPos_def]

/-- `staticPotential` is $C^\infty$ on `offZAxis`. -/
theorem contDiffOn_staticPotential : ContDiffOn ℝ ⊤ staticPotential offZAxis :=
  contDiffOn_const.div contDiffOn_cylRadius fun _ hx ↦ cylRadius_ne_zero hx

/-- `staticMagField` is $C^\infty$ on `offZAxis`. -/
theorem contDiffOn_staticMagField : ContDiffOn ℝ ⊤ staticMagField offZAxis :=
  contDiffOn_cylRadius.smul contDiffOn_const

/-- Gradient of `staticPotential` on `offZAxis`: $\nabla U = -\mathbf{E}$. -/
theorem grad_staticPotential {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) :
    grad staticPotential x = -staticElectricField x := by
  have hR := cylRadius_ne_zero hx; funext i
  rw [grad_apply, funext staticPotential_def,
    partialDeriv_div i (differentiableAt_const _) (differentiableAt_cylRadius hx) hR,
    partialDeriv_const, partialDeriv_cylRadius hx, Pi.neg_apply, staticElectricField_def,
    Pi.smul_apply, smul_eq_mul]
  match i with
  | 0 => dsimp; field_simp [hR]; ring | 1 => dsimp; field_simp [hR]; ring | 2 => dsimp; ring

/-- Electric potential identity $-\nabla U = \mathbf{E}$ for `staticPotential` on `offZAxis`. -/
theorem neg_grad_staticPotential {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) :
    -grad staticPotential x = staticElectricField x := by rw [grad_staticPotential hx, neg_neg]

/-- Vector-potential curl identity $\nabla \times \mathbf{A} = \mathbf{B}$ for
`staticVecPotential` and `staticMagField` on `offZAxis`. -/
theorem curl3D_staticVecPotential {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) :
    curl3D staticVecPotential x = staticMagField x := by
  have hR := cylRadius_ne_zero hx; have hdR := differentiableAt_cylRadius hx
  have hev : staticVecPotential =ᶠ[𝓝 x]
      fun y ↦ ![-((1 / 3 : ℝ) * (cylRadius y * y 1)), (1 / 3 : ℝ) * (cylRadius y * y 0), 0] := by
    refine Filter.eventually_of_mem (isOpen_offZAxis.mem_nhds hx) fun y hy ↦ ?_
    have hRy := cylRadius_ne_zero hy
    funext i; rw [staticVecPotential_def, cylBasisXi_def, Pi.smul_apply, smul_eq_mul]
    match i with | 0 => dsimp; field_simp [hRy] | 1 => dsimp; field_simp [hRy] | 2 => dsimp; ring
  rw [curl3D_congr_eventuallyEq hev]; funext i; match i with
  | 0 =>
    simp only [curl3D_apply_zero, staticMagField_def, basisZ_zero, Pi.smul_apply, smul_eq_mul,
      mul_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [partialDeriv_const, partialDeriv_const_mul,
      partialDeriv_mul 2 hdR (differentiableAt_apply 0 x), partialDeriv_cylRadius hx,
      partialDeriv_coord_of_ne (by decide : (2 : Fin 3) ≠ 0)]; ring
  | 1 =>
    simp only [curl3D_apply_one, staticMagField_def, basisZ_one, Pi.smul_apply, smul_eq_mul,
      mul_zero, Matrix.cons_val_zero, Matrix.cons_val]
    rw [partialDeriv_const, partialDeriv_neg, partialDeriv_const_mul,
      partialDeriv_mul 2 hdR (differentiableAt_apply 1 x), partialDeriv_cylRadius hx,
      partialDeriv_coord_of_ne (by decide : (2 : Fin 3) ≠ 1)]; ring
  | 2 =>
    simp only [curl3D_apply_two, staticMagField_def, basisZ_two, Pi.smul_apply, smul_eq_mul,
      mul_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [partialDeriv_const_mul, partialDeriv_mul 0 hdR (differentiableAt_apply 0 x),
      partialDeriv_neg, partialDeriv_const_mul,
      partialDeriv_mul 1 hdR (differentiableAt_apply 1 x), partialDeriv_cylRadius hx,
      partialDeriv_cylRadius hx, partialDeriv_coord_self, partialDeriv_coord_self]
    field_simp [hR]; linarith [cylRadius_sq x]

/-- `staticMagField` is divergence-free on `offZAxis`: $\nabla \cdot \mathbf{B}(\mathbf{x}) = 0$. -/
theorem divergence_staticMagField {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) :
    divergence staticMagField x = 0 := by
  rw [divergence_def, Fin.sum_univ_three]
  simp only [staticMagField_apply, basisZ_zero, basisZ_one, basisZ_two, mul_zero, mul_one]
  rw [partialDeriv_const, partialDeriv_const, partialDeriv_cylRadius hx]; ring

/-- Explicit Hamiltonian formula for the static Coulombic electromagnetic system. -/
theorem lorentzHamiltonian_staticPotential (x v : Fin 3 → ℝ) :
    lorentzHamiltonian staticPotential (phaseEquiv (x, v)) =
      (1 / 2 : ℝ) * dotProduct v v + (1 / 100 : ℝ) / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  simp [lorentzHamiltonian_apply, staticPotential_def]

/-- Canonical angular momentum $p = (x_0 v_1 - x_1 v_0) + \frac{1}{3} R^3$ for the static field. -/
noncomputable def staticCanonicalAngMom (x v : Fin 3 → ℝ) : ℝ :=
  (x 0 * v 1 - x 1 * v 0) + (1 / 3 : ℝ) * cylRadius x ^ 3
theorem staticCanonicalAngMom_def (x v : Fin 3 → ℝ) :
    staticCanonicalAngMom x v = (x 0 * v 1 - x 1 * v 0) + (1 / 3 : ℝ) * cylRadius x ^ 3 := by rfl

/-- Cylindrical coordinate bridge: when $x_0(s) = R(s)\cos\xi(s)$ and $x_1(s) = R(s)\sin\xi(s)$,
$R(t)^2 \xi'(t) + \frac{1}{3} R(t)^3$ equals
$(x_0(t) x_1'(t) - x_1(t) x_0'(t)) + \frac{1}{3} R(t)^3$. -/
theorem staticCanonicalAngMom_cylindrical_deriv {x : ℝ → Fin 3 → ℝ} {R ξ : ℝ → ℝ}
    {R' ξ' t : ℝ} (hx0 : ∀ s, x s 0 = R s * Real.cos (ξ s))
    (hx1 : ∀ s, x s 1 = R s * Real.sin (ξ s))
    (hR : HasDerivAt R R' t) (hξ : HasDerivAt ξ ξ' t) :
    (R t) ^ 2 * ξ' + (1 / 3 : ℝ) * (R t) ^ 3 =
      (x t 0 * deriv (fun s ↦ x s 1) t - x t 1 * deriv (fun s ↦ x s 0) t) +
        (1 / 3 : ℝ) * (R t) ^ 3 := by
  have hd0 : HasDerivAt (fun s ↦ x s 0) (R' * Real.cos (ξ t) + R t * (-Real.sin (ξ t) * ξ')) t :=
    (funext hx0) ▸ (hR.fun_mul ((Real.hasDerivAt_cos (ξ t)).comp t hξ))
  have hd1 : HasDerivAt (fun s ↦ x s 1) (R' * Real.sin (ξ t) + R t * (Real.cos (ξ t) * ξ')) t :=
    (funext hx1) ▸ (hR.fun_mul ((Real.hasDerivAt_sin (ξ t)).comp t hξ))
  rw [hd0.deriv, hd1.deriv, hx0 t, hx1 t]
  linear_combination -(R t) ^ 2 * ξ' * Real.cos_sq_add_sin_sq (ξ t)

/-- Direct evaluation of `staticCanonicalAngMom (x t) (v t)` in cylindrical coordinates when
$0 \le R(t)$ and $\dot{\mathbf{x}}(t) = \mathbf{v}(t)$. -/
theorem staticCanonicalAngMom_eq_cylindrical {x v : ℝ → Fin 3 → ℝ} {R ξ : ℝ → ℝ}
    {R' ξ' t : ℝ} (hx0 : ∀ s, x s 0 = R s * Real.cos (ξ s))
    (hx1 : ∀ s, x s 1 = R s * Real.sin (ξ s)) (hR_nonneg : 0 ≤ R t)
    (hR : HasDerivAt R R' t) (hξ : HasDerivAt ξ ξ' t) (hx : HasDerivAt x (v t) t) :
    staticCanonicalAngMom (x t) (v t) = (R t) ^ 2 * ξ' + (1 / 3 : ℝ) * (R t) ^ 3 := by
  have hv' (i : Fin 3) : deriv (fun s ↦ x s i) t = v t i :=
    ((hasFDerivAt_apply (𝕜 := ℝ) i (x t)).comp_hasDerivAt t hx).deriv
  have hcyl : cylRadius (x t) = R t := by
    rw [cylRadius_def, hx0 t, hx1 t, show (R t * Real.cos (ξ t)) ^ 2 +
        (R t * Real.sin (ξ t)) ^ 2 = (R t) ^ 2 * (Real.cos (ξ t) ^ 2 + Real.sin (ξ t) ^ 2) by ring,
      Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hR_nonneg]
  rw [staticCanonicalAngMom_def, hcyl,
    staticCanonicalAngMom_cylindrical_deriv hx0 hx1 hR hξ, hv' 0, hv' 1]

/-- Vanishing time derivative of `staticCanonicalAngMom` along a static-field Lorentz trajectory. -/
theorem hasDerivWithinAt_staticCanonicalAngMom_eq_zero {x v : ℝ → Fin 3 → ℝ} {s : Set ℝ} {t : ℝ}
    (hmem : x t ∈ offZAxis) (hx : HasDerivWithinAt x (v t) s t)
    (hv : HasDerivWithinAt v
      ((lorentzMagMatrix staticMagField (x t)).mulVec (v t) - grad staticPotential (x t)) s t) :
    HasDerivWithinAt (fun τ ↦ staticCanonicalAngMom (x τ) (v τ)) 0 s t := by
  have hd1 := hasDerivWithinAt_planarAngMom hx hv
  have hd2 := ((hasDerivWithinAt_cylRadius_comp hmem hx).pow 3).const_mul (1 / 3 : ℝ)
  rw [funext fun τ ↦ staticCanonicalAngMom_def (x τ) (v τ)]
  refine (hd1.add hd2).congr_deriv ?_
  rw [lorentzMagMatrix_mulVec, grad_staticPotential hmem, sub_neg_eq_add]
  simp only [Pi.add_apply, crossProduct_apply_zero, crossProduct_apply_one, staticMagField_def,
    staticElectricField_def, basisZ_zero, basisZ_one, basisZ_two, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  field_simp [cylRadius_ne_zero hmem]; ring

/-- Exact conservation of BOTH the Hamiltonian energy `lorentzHamiltonian staticPotential` AND
canonical angular momentum `staticCanonicalAngMom` along any smooth static-field Lorentz
trajectory in `offZAxis` on a preconnected time set `s`. -/
theorem staticField_conserves_energy_and_angMom {x v : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hdom : ∀ τ ∈ s, x τ ∈ offZAxis)
    (hx : ∀ τ ∈ s, HasDerivWithinAt x (v τ) s τ)
    (hv : ∀ τ ∈ s, HasDerivWithinAt v
      ((lorentzMagMatrix staticMagField (x τ)).mulVec (v τ) - grad staticPotential (x τ)) s τ)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    lorentzHamiltonian staticPotential (phaseEquiv (x t, v t)) =
        lorentzHamiltonian staticPotential (phaseEquiv (x t₀, v t₀)) ∧
      staticCanonicalAngMom (x t) (v t) = staticCanonicalAngMom (x t₀) (v t₀) := by
  have hUdiff (τ : ℝ) (hτ : τ ∈ s) : DifferentiableAt ℝ staticPotential (x τ) :=
    (contDiffOn_staticPotential.contDiffAt (isOpen_offZAxis.mem_nhds (hdom τ hτ))).differentiableAt
      (by simp)
  have hz (τ : ℝ) (hτ : τ ∈ s) : HasDerivWithinAt (fun σ ↦ phaseEquiv (x σ, v σ))
      (noncanonicalHamiltonianVec (lorentzSkewMatrix staticMagField)
        (lorentzHamiltonian staticPotential) (phaseEquiv (x τ, v τ))) s τ := by
    have hUτ : DifferentiableAt ℝ staticPotential (phasePos (phaseEquiv (x τ, v τ))) := by
      simpa only [phasePos_phaseEquiv] using hUdiff τ hτ
    rw [noncanonicalHamiltonianVec_lorentzSkewMatrix staticMagField hUτ, phasePos_phaseEquiv,
      phaseVel_phaseEquiv]
    exact phaseEquivCLM.hasFDerivAt.comp_hasDerivWithinAt τ ((hx τ hτ).prodMk (hv τ hτ))
  refine ⟨lorentzHamiltonian_eq_of_isPreconnected staticMagField staticPotential hs hz
    (fun τ hτ ↦ by simpa only [phasePos_phaseEquiv] using hUdiff τ hτ) ht ht₀,
    eq_of_isPreconnected_hasDerivWithinAt_zero hs
      (fun τ hτ ↦ hasDerivWithinAt_staticCanonicalAngMom_eq_zero (hdom τ hτ) (hx τ hτ) (hv τ hτ))
      ht ht₀⟩

/-- Adiabatic magnetic moment $\mu(\mathbf{x}, \mathbf{v}) = \frac{v_0^2 + v_1^2}{2 R(\mathbf{x})}$,
with $\mathbf{v}_\perp = (v_0, v_1, 0)^\top \perp \mathbf{B}(\mathbf{x})$. -/
noncomputable def staticMagMoment (x v : Fin 3 → ℝ) : ℝ := (v 0 ^ 2 + v 1 ^ 2) / (2 * cylRadius x)
theorem staticMagMoment_def (x v : Fin 3 → ℝ) :
    staticMagMoment x v = (v 0 ^ 2 + v 1 ^ 2) / (2 * cylRadius x) := by rfl

end StaticElectromagneticField

/-! ### Subsection 4.2: Energy behavior test in a non-quadratic polynomial potential -/

section QuarticEnergyTest

/-- Separable quartic electric potential
$U(\mathbf{x}) = x_0^3 - x_1^3 + \frac{1}{5}x_0^4 + x_1^4 + x_2^4$. -/
noncomputable def quarticPotential (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ 3 - x 1 ^ 3 + (1 / 5 : ℝ) * x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4
theorem quarticPotential_def (x : Fin 3 → ℝ) :
    quarticPotential x = x 0 ^ 3 - x 1 ^ 3 + (1 / 5 : ℝ) * x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 := by rfl

/-- Axial magnetic field $\mathbf{B} = (0, 0, \sqrt{x_0^2 + x_1^2})^\top$ for the quartic test. -/
noncomputable def quarticMagField (x : Fin 3 → ℝ) : Fin 3 → ℝ := staticMagField x
theorem quarticMagField_def (x : Fin 3 → ℝ) : quarticMagField x = staticMagField x := by rfl
theorem quarticMagField_apply (x : Fin 3 → ℝ) :
    quarticMagField x = ![0, 0, Real.sqrt (x 0 ^ 2 + x 1 ^ 2)] := by
  funext i; rw [quarticMagField_def, staticMagField_def]
  match i with | 0 => simp | 1 => simp | 2 => simp

/-- Initial position $\mathbf{x}(0) = (0, 1, 0.1)^\top$ for the quartic-potential test. -/
noncomputable def quarticInitPos : Fin 3 → ℝ := ![0, 1, 1 / 10]
theorem quarticInitPos_def : quarticInitPos = ![0, 1, 1 / 10] := by rfl

/-- Initial velocity $\mathbf{v}(0) = (0.09, 0.55, 0.3)^\top$ for the quartic-potential test. -/
noncomputable def quarticInitVel : Fin 3 → ℝ := ![9 / 100, 55 / 100, 3 / 10]
theorem quarticInitVel_def : quarticInitVel = ![9 / 100, 55 / 100, 3 / 10] := by rfl

/-- Time step $h = 10^{-2}$ for the quartic-potential energy test. -/
noncomputable def quarticStep : ℝ := 1 / 100
theorem quarticStep_def : quarticStep = 1 / 100 := by rfl

/-- `quarticPotential` is $C^\infty$ on all of `Fin 3 → ℝ`. -/
theorem contDiff_quarticPotential : ContDiff ℝ ⊤ quarticPotential := by
  have hc (i : Fin 3) : ContDiff ℝ ⊤ (fun x : Fin 3 → ℝ ↦ x i) :=
    contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i
  rw [funext quarticPotential_def]
  exact (((((hc 0).pow 3).sub ((hc 1).pow 3)).add (contDiff_const.mul ((hc 0).pow 4))).add
    ((hc 1).pow 4)).add ((hc 2).pow 4)

/-- Explicit gradient of `quarticPotential`:
$\nabla U(\mathbf{x}) = (3x_0^2 + \frac{4}{5}x_0^3,\; -3x_1^2 + 4x_1^3,\; 4x_2^3)^\top$. -/
theorem grad_quarticPotential (x : Fin 3 → ℝ) :
    grad quarticPotential x =
      ![3 * x 0 ^ 2 + (4 / 5 : ℝ) * x 0 ^ 3, -3 * x 1 ^ 2 + 4 * x 1 ^ 3, 4 * x 2 ^ 3] := by
  have hd (j : Fin 3) (m : ℕ) := (differentiableAt_apply (𝕜 := ℝ) j x).fun_pow m; funext i
  rw [grad_apply, funext quarticPotential_def,
    partialDeriv_add i
      ((((hd 0 3).fun_sub (hd 1 3)).fun_add ((hd 0 4).const_mul _)).fun_add (hd 1 4)) (hd 2 4),
    partialDeriv_add i (((hd 0 3).fun_sub (hd 1 3)).fun_add ((hd 0 4).const_mul _)) (hd 1 4),
    partialDeriv_add i ((hd 0 3).fun_sub (hd 1 3)) ((hd 0 4).const_mul _),
    partialDeriv_sub i (hd 0 3) (hd 1 3), partialDeriv_const_mul,
    partialDeriv_coord_pow i 0 x, partialDeriv_coord_pow i 1 x,
    partialDeriv_coord_pow i 0 x, partialDeriv_coord_pow i 1 x,
    partialDeriv_coord_pow i 2 x]
  match i with | 0 => simp; ring | 1 => simp | 2 => simp

/-- Coordinate-separable decomposition of `quarticPotential`. -/
theorem quarticPotential_eq_sep (x : Fin 3 → ℝ) :
    quarticPotential x = (x 0 ^ 3 + (1 / 5 : ℝ) * x 0 ^ 4) + (-x 1 ^ 3 + x 1 ^ 4) + x 2 ^ 4 := by
  rw [quarticPotential_def]; ring

/-- `quarticInitPos` lies in `offZAxis`. -/
theorem quarticInitPos_mem_offZAxis : quarticInitPos ∈ offZAxis := by simp [quarticInitPos_def]

end QuarticEnergyTest

/-! ### Subsection 4.3: 2D dynamics in an axisymmetric tokamak geometry -/

section TokamakGeometry

/-- Toroidal poloidal minor radius $r(\mathbf{x}) = \sqrt{(R(\mathbf{x}) - R_0)^2 + x_2^2}$. -/
noncomputable def toroidalPoloidalRadius (R₀ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((cylRadius x - R₀) ^ 2 + x 2 ^ 2)
theorem toroidalPoloidalRadius_def (R₀ : ℝ) (x : Fin 3 → ℝ) :
    toroidalPoloidalRadius R₀ x = Real.sqrt ((cylRadius x - R₀) ^ 2 + x 2 ^ 2) := by rfl

/-- Poloidal unit tangent $\mathbf{e}_\theta = -\frac{x_2}{r}\mathbf{e}_R +
\frac{R - R_0}{r}\mathbf{e}_z$. -/
noncomputable def toroidalBasisTheta (R₀ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(x 2 / toroidalPoloidalRadius R₀ x) • cylBasisR x +
    ((cylRadius x - R₀) / toroidalPoloidalRadius R₀ x) • basisZ
theorem toroidalBasisTheta_def (R₀ : ℝ) (x : Fin 3 → ℝ) :
    toroidalBasisTheta R₀ x = -(x 2 / toroidalPoloidalRadius R₀ x) • cylBasisR x +
      ((cylRadius x - R₀) / toroidalPoloidalRadius R₀ x) • basisZ := by rfl

/-- Parameterized toroidal magnetic field
$\mathbf{B} = \frac{B_0 r}{q R}\mathbf{e}_\theta + \frac{B_0 R_0}{R}\mathbf{e}_\xi$. -/
noncomputable def tokamakMagFieldToroidalParam (B₀ R₀ q : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ((B₀ * toroidalPoloidalRadius R₀ x) / (q * cylRadius x)) • toroidalBasisTheta R₀ x +
    ((B₀ * R₀) / cylRadius x) • cylBasisXi x
theorem tokamakMagFieldToroidalParam_def (B₀ R₀ q : ℝ) (x : Fin 3 → ℝ) :
    tokamakMagFieldToroidalParam B₀ R₀ q x =
      ((B₀ * toroidalPoloidalRadius R₀ x) / (q * cylRadius x)) • toroidalBasisTheta R₀ x +
        ((B₀ * R₀) / cylRadius x) • cylBasisXi x := by rfl

/-- Specialized toroidal tokamak magnetic field for $B_0 = 1$, $R_0 = 1$, $q = 2$. -/
noncomputable def tokamakMagFieldToroidal (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  tokamakMagFieldToroidalParam 1 1 2 x
theorem tokamakMagFieldToroidal_def (x : Fin 3 → ℝ) :
    tokamakMagFieldToroidal x = tokamakMagFieldToroidalParam 1 1 2 x := by rfl

/-- Cartesian tokamak magnetic field, which extends smoothly across the magnetic axis
$R = 1, x_2 = 0$ on all of `offZAxis`. -/
noncomputable def tokamakMagField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(2 * x 1 + x 0 * x 2) / (2 * cylRadius x ^ 2),
    (2 * x 0 - x 1 * x 2) / (2 * cylRadius x ^ 2), (cylRadius x - 1) / (2 * cylRadius x)]
theorem tokamakMagField_def (x : Fin 3 → ℝ) :
    tokamakMagField x = ![-(2 * x 1 + x 0 * x 2) / (2 * cylRadius x ^ 2),
      (2 * x 0 - x 1 * x 2) / (2 * cylRadius x ^ 2), (cylRadius x - 1) / (2 * cylRadius x)] := by
  rfl
theorem tokamakMagField_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    tokamakMagField x i = (![-(2 * x 1 + x 0 * x 2) / (2 * cylRadius x ^ 2),
      (2 * x 0 - x 1 * x 2) / (2 * cylRadius x ^ 2),
      (cylRadius x - 1) / (2 * cylRadius x)] : Fin 3 → ℝ) i := by rfl

/-- Exact equality between toroidal `tokamakMagFieldToroidal` and Cartesian `tokamakMagField` away
from the $z$-axis and the magnetic axis $r = 0$. -/
theorem tokamakMagFieldToroidal_eq_tokamakMagField {x : Fin 3 → ℝ} (hx : x ∈ offZAxis)
    (hr : toroidalPoloidalRadius 1 x ≠ 0) :
    tokamakMagFieldToroidal x = tokamakMagField x := by
  have hR := cylRadius_ne_zero hx; funext i
  rw [tokamakMagFieldToroidal_def, tokamakMagFieldToroidalParam_def, toroidalBasisTheta_def,
    cylBasisR_def, cylBasisXi_def, basisZ_def, tokamakMagField_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; match i with
  | 0 => dsimp; field_simp [hR, hr]; ring
  | 1 => dsimp; field_simp [hR, hr]; ring | 2 => dsimp; field_simp [hR, hr]; ring

/-- Literal tokamak vector potential with $+\frac{\ln R}{2}\mathbf{e}_z$. -/
noncomputable def tokamakVecPotentialLiteral (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (x 2 / (2 * cylRadius x)) • cylBasisR x +
    (((1 - cylRadius x) ^ 2 + x 2 ^ 2) / (4 * cylRadius x)) • cylBasisXi x +
    (Real.log (cylRadius x) / 2) • basisZ
theorem tokamakVecPotentialLiteral_def (x : Fin 3 → ℝ) :
    tokamakVecPotentialLiteral x = (x 2 / (2 * cylRadius x)) • cylBasisR x +
      (((1 - cylRadius x) ^ 2 + x 2 ^ 2) / (4 * cylRadius x)) • cylBasisXi x +
      (Real.log (cylRadius x) / 2) • basisZ := by rfl

/-- Repaired tokamak vector potential with $-\frac{\ln R}{2}\mathbf{e}_z$ whose curl equals
`tokamakMagField` on `offZAxis`. -/
noncomputable def tokamakVecPotential (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (x 2 / (2 * cylRadius x)) • cylBasisR x +
    (((1 - cylRadius x) ^ 2 + x 2 ^ 2) / (4 * cylRadius x)) • cylBasisXi x -
    (Real.log (cylRadius x) / 2) • basisZ
theorem tokamakVecPotential_def (x : Fin 3 → ℝ) :
    tokamakVecPotential x = (x 2 / (2 * cylRadius x)) • cylBasisR x +
      (((1 - cylRadius x) ^ 2 + x 2 ^ 2) / (4 * cylRadius x)) • cylBasisXi x -
      (Real.log (cylRadius x) / 2) • basisZ := by rfl

/-- Tokamak benchmark initial position $\mathbf{x}_0 = (1.05, 0, 0)^\top$. -/
noncomputable def tokamakInitPos : Fin 3 → ℝ := ![21 / 20, 0, 0]
theorem tokamakInitPos_def : tokamakInitPos = ![21 / 20, 0, 0] := by rfl

/-- Tokamak transit-orbit initial velocity
$(0, 2 \cdot 4.816 \cdot 10^{-4}, 2.059 \cdot 10^{-3})^\top$. -/
noncomputable def tokamakTransitVel : Fin 3 → ℝ := ![0, 2 * 4816 / 10000000, 2059 / 1000000]
theorem tokamakTransitVel_def :
    tokamakTransitVel = ![0, 2 * 4816 / 10000000, 2059 / 1000000] := by rfl

/-- Tokamak banana-orbit initial velocity $(0, 4.816 \times 10^{-4}, 2.059 \times 10^{-3})^\top$. -/
noncomputable def tokamakBananaVel : Fin 3 → ℝ := ![0, 4816 / 10000000, 2059 / 1000000]
theorem tokamakBananaVel_def : tokamakBananaVel = ![0, 4816 / 10000000, 2059 / 1000000] := by rfl

/-- Tokamak benchmark time step $h = \pi / 10$. -/
noncomputable def tokamakStep : ℝ := Real.pi / 10
theorem tokamakStep_def : tokamakStep = Real.pi / 10 := by rfl

/-- `tokamakInitPos` lies in `offZAxis`. -/
theorem tokamakInitPos_mem_offZAxis : tokamakInitPos ∈ offZAxis := by simp [tokamakInitPos_def]

/-- `cylRadius tokamakInitPos` equals `21 / 20`. -/
theorem cylRadius_tokamakInitPos : cylRadius tokamakInitPos = 21 / 20 := by
  rw [cylRadius_def, tokamakInitPos_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (21 / 20 : ℝ) ^ 2 + 0 ^ 2 = (21 / 20 : ℝ) ^ 2 by ring, Real.sqrt_sq (by norm_num)]

/-- `toroidalPoloidalRadius 1 tokamakInitPos` equals `1 / 20`. -/
theorem toroidalPoloidalRadius_tokamakInitPos :
    toroidalPoloidalRadius 1 tokamakInitPos = 1 / 20 := by
  rw [toroidalPoloidalRadius_def, cylRadius_tokamakInitPos, tokamakInitPos_def]
  simp only [Matrix.cons_val]
  rw [show (21 / 20 - 1 : ℝ) ^ 2 + 0 ^ 2 = (1 / 20 : ℝ) ^ 2 by ring, Real.sqrt_sq (by norm_num)]

/-- `tokamakInitPos` lies strictly off the magnetic axis ($r = 1 / 20 \neq 0$). -/
theorem toroidalPoloidalRadius_tokamakInitPos_ne_zero :
    toroidalPoloidalRadius 1 tokamakInitPos ≠ 0 := by
  rw [toroidalPoloidalRadius_tokamakInitPos]; norm_num

/-- `tokamakMagField` is $C^\infty$ on `offZAxis`. -/
theorem contDiffOn_tokamakMagField : ContDiffOn ℝ ⊤ tokamakMagField offZAxis := by
  rw [contDiffOn_pi]; intro i
  have hc (j : Fin 3) : ContDiffOn ℝ ⊤ (fun x : Fin 3 → ℝ ↦ x j) offZAxis :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).contDiffOn
  have hden2 := contDiffOn_const (c := (2 : ℝ)).mul (contDiffOn_cylRadius.pow 2)
  have hden1 := contDiffOn_const (c := (2 : ℝ)).mul contDiffOn_cylRadius
  have hne2 (x : Fin 3 → ℝ) (hx : x ∈ offZAxis) :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (cylRadius_ne_zero hx))
  have hne1 (x : Fin 3 → ℝ) (hx : x ∈ offZAxis) := mul_ne_zero two_ne_zero (cylRadius_ne_zero hx)
  rw [funext fun x ↦ tokamakMagField_apply x i]; match i with
  | 0 => exact (((contDiffOn_const.mul (hc 1)).add ((hc 0).mul (hc 2))).neg).div hden2 hne2
  | 1 => exact ((contDiffOn_const.mul (hc 0)).sub ((hc 1).mul (hc 2))).div hden2 hne2
  | 2 => exact (contDiffOn_cylRadius.sub contDiffOn_const).div hden1 hne1

private lemma partialDeriv_log_cylRadius {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) (i : Fin 3) :
    partialDeriv i (fun y ↦ Real.log (cylRadius y)) x =
      (cylRadius x)⁻¹ * partialDeriv i cylRadius x := by
  have hlog := Real.hasDerivAt_log (cylRadius_ne_zero hx)
  simpa only [Function.comp_def, hlog.deriv] using partialDeriv_comp_real (g := Real.log)
    (f := cylRadius) i hlog.differentiableAt (differentiableAt_cylRadius hx)

private lemma partialDeriv_tokamakPsi {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) (i : Fin 3) :
    partialDeriv i (fun y ↦ (1 - cylRadius y) ^ 2 + y 2 ^ 2) x = match i with
      | 0 => 2 * (cylRadius x - 1) * (x 0 / cylRadius x)
      | 1 => 2 * (cylRadius x - 1) * (x 1 / cylRadius x) | 2 => 2 * x 2 := by
  have hdR := differentiableAt_cylRadius hx
  have hd1R := (differentiableAt_const (𝕜 := ℝ) (1 : ℝ)).fun_sub hdR
  rw [partialDeriv_add i (hd1R.fun_pow 2) ((differentiableAt_apply 2 x).fun_pow 2),
    show (fun y ↦ (1 - cylRadius y) ^ 2) = fun y ↦ (1 - cylRadius y) * (1 - cylRadius y) from
      funext fun _ ↦ sq _, partialDeriv_mul i hd1R hd1R,
    partialDeriv_sub i (differentiableAt_const 1) hdR, partialDeriv_const,
    partialDeriv_cylRadius hx, partialDeriv_coord_pow i 2 x]
  match i with | 0 => simp; ring | 1 => simp; ring | 2 => simp

/-- Repaired tokamak vector-potential curl identity on `offZAxis`:
$\nabla \times \mathbf{A}(\mathbf{x}) = \mathbf{B}(\mathbf{x})$. -/
theorem curl3D_tokamakVecPotential {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) :
    curl3D tokamakVecPotential x = tokamakMagField x := by
  have hR := cylRadius_ne_zero hx; have hdR := differentiableAt_cylRadius hx
  have hc (j : Fin 3) := differentiableAt_apply (𝕜 := ℝ) j x
  have hdPsi :=
    (((differentiableAt_const (1 : ℝ)).fun_sub hdR).fun_pow 2).fun_add ((hc 2).fun_pow 2)
  have hdDen := (((hc 0).fun_pow 2).fun_add ((hc 1).fun_pow 2)).const_mul (4 : ℝ)
  have hDenNe : 4 * (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := mul_ne_zero (by norm_num) (mem_offZAxis_iff.mp hx)
  let F : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y ↦
    ![(2 * y 0 * y 2 - ((1 - cylRadius y) ^ 2 + y 2 ^ 2) * y 1) / (4 * (y 0 ^ 2 + y 1 ^ 2)),
      (2 * y 1 * y 2 + ((1 - cylRadius y) ^ 2 + y 2 ^ 2) * y 0) / (4 * (y 0 ^ 2 + y 1 ^ 2)),
      -(1 / 2 : ℝ) * Real.log (cylRadius y)]
  have hev : tokamakVecPotential =ᶠ[𝓝 x] F := by
    refine Filter.eventually_of_mem (isOpen_offZAxis.mem_nhds hx) fun y hy ↦ ?_
    have hRy := cylRadius_ne_zero hy
    funext i; rw [tokamakVecPotential_def, cylBasisR_def, cylBasisXi_def, basisZ_def]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; match i with
    | 0 => dsimp [F]; rw [← cylRadius_sq y]; field_simp [hRy]; ring
    | 1 => dsimp [F]; rw [← cylRadius_sq y]; field_simp [hRy]; ring | 2 => dsimp [F]; ring
  rw [curl3D_congr_eventuallyEq hev]
  have hdNum0 := ((((hc 0).const_mul 2).fun_mul (hc 2)).fun_sub (hdPsi.fun_mul (hc 1)))
  have hdNum1 := ((((hc 1).const_mul 2).fun_mul (hc 2)).fun_add (hdPsi.fun_mul (hc 0)))
  funext i; match i with
  | 0 =>
    simp only [curl3D_apply_zero, F, tokamakMagField_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [partialDeriv_const_mul, partialDeriv_log_cylRadius hx 1, partialDeriv_cylRadius hx,
      partialDeriv_div 2 hdNum1 hdDen hDenNe,
      partialDeriv_add 2 (((hc 1).const_mul 2).fun_mul (hc 2)) (hdPsi.fun_mul (hc 0)),
      partialDeriv_mul 2 ((hc 1).const_mul 2) (hc 2), partialDeriv_const_mul,
      partialDeriv_coord_of_ne (by decide : (2 : Fin 3) ≠ 1), partialDeriv_coord_self,
      partialDeriv_mul 2 hdPsi (hc 0), partialDeriv_tokamakPsi hx 2,
      partialDeriv_coord_of_ne (by decide : (2 : Fin 3) ≠ 0), partialDeriv_const_mul,
      partialDeriv_radSq 2 x]; dsimp only; rw [← cylRadius_sq x]; field_simp [hR]; ring
  | 1 =>
    simp only [curl3D_apply_one, F, tokamakMagField_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [partialDeriv_div 2 hdNum0 hdDen hDenNe,
      partialDeriv_sub 2 (((hc 0).const_mul 2).fun_mul (hc 2)) (hdPsi.fun_mul (hc 1)),
      partialDeriv_mul 2 ((hc 0).const_mul 2) (hc 2), partialDeriv_const_mul,
      partialDeriv_coord_of_ne (by decide : (2 : Fin 3) ≠ 0), partialDeriv_coord_self,
      partialDeriv_mul 2 hdPsi (hc 1), partialDeriv_tokamakPsi hx 2,
      partialDeriv_coord_of_ne (by decide : (2 : Fin 3) ≠ 1), partialDeriv_const_mul,
      partialDeriv_radSq 2 x, partialDeriv_const_mul, partialDeriv_log_cylRadius hx 0,
      partialDeriv_cylRadius hx]; dsimp only; rw [← cylRadius_sq x]; field_simp [hR]; ring
  | 2 =>
    simp only [curl3D_apply_two, F, tokamakMagField_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [partialDeriv_div 0 hdNum1 hdDen hDenNe, partialDeriv_div 1 hdNum0 hdDen hDenNe,
      partialDeriv_add 0 (((hc 1).const_mul 2).fun_mul (hc 2)) (hdPsi.fun_mul (hc 0)),
      partialDeriv_mul 0 ((hc 1).const_mul 2) (hc 2), partialDeriv_const_mul,
      partialDeriv_coord_of_ne (by decide : (0 : Fin 3) ≠ 1),
      partialDeriv_coord_of_ne (by decide : (0 : Fin 3) ≠ 2),
      partialDeriv_mul 0 hdPsi (hc 0), partialDeriv_tokamakPsi hx 0, partialDeriv_coord_self,
      partialDeriv_const_mul, partialDeriv_radSq 0 x,
      partialDeriv_sub 1 (((hc 0).const_mul 2).fun_mul (hc 2)) (hdPsi.fun_mul (hc 1)),
      partialDeriv_mul 1 ((hc 0).const_mul 2) (hc 2), partialDeriv_const_mul,
      partialDeriv_coord_of_ne (by decide : (1 : Fin 3) ≠ 0),
      partialDeriv_coord_of_ne (by decide : (1 : Fin 3) ≠ 2),
      partialDeriv_mul 1 hdPsi (hc 1), partialDeriv_tokamakPsi hx 1, partialDeriv_coord_self,
      partialDeriv_const_mul, partialDeriv_radSq 1 x]
    dsimp only; rw [show x 0 ^ 2 + x 1 ^ 2 = cylRadius x ^ 2 from (cylRadius_sq x).symm]
    field_simp [hR]; linear_combination (4 * x 2 ^ 2 + 4 - 4 * cylRadius x) * cylRadius_sq x

/-- `tokamakMagField` is divergence-free on `offZAxis`: $\nabla \cdot \mathbf{B} = 0$. -/
theorem divergence_tokamakMagField {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) :
    divergence tokamakMagField x = 0 := by
  have hR := cylRadius_ne_zero hx; have hdR := differentiableAt_cylRadius hx
  have hc (j : Fin 3) := differentiableAt_apply (𝕜 := ℝ) j x
  have hdDen2 := (((hc 0).fun_pow 2).fun_add ((hc 1).fun_pow 2)).const_mul (2 : ℝ)
  have hDen2Ne : 2 * (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := mul_ne_zero two_ne_zero (mem_offZAxis_iff.mp hx)
  have hDen1Ne : 2 * cylRadius x ≠ 0 := mul_ne_zero two_ne_zero hR
  rw [divergence_def, Fin.sum_univ_three]
  simp only [tokamakMagField_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    cylRadius_sq]
  rw [partialDeriv_div 0 ((((hc 1).const_mul 2).fun_add ((hc 0).fun_mul (hc 2))).fun_neg)
      hdDen2 hDen2Ne, partialDeriv_neg,
    partialDeriv_add 0 ((hc 1).const_mul 2) ((hc 0).fun_mul (hc 2)), partialDeriv_const_mul,
    partialDeriv_coord_of_ne (by decide : (0 : Fin 3) ≠ 1), partialDeriv_mul 0 (hc 0) (hc 2),
    partialDeriv_coord_self, partialDeriv_coord_of_ne (by decide : (0 : Fin 3) ≠ 2),
    partialDeriv_const_mul, partialDeriv_radSq 0 x,
    partialDeriv_div 1 (((hc 0).const_mul 2).fun_sub ((hc 1).fun_mul (hc 2))) hdDen2 hDen2Ne,
    partialDeriv_sub 1 ((hc 0).const_mul 2) ((hc 1).fun_mul (hc 2)), partialDeriv_const_mul,
    partialDeriv_coord_of_ne (by decide : (1 : Fin 3) ≠ 0), partialDeriv_mul 1 (hc 1) (hc 2),
    partialDeriv_coord_self, partialDeriv_coord_of_ne (by decide : (1 : Fin 3) ≠ 2),
    partialDeriv_const_mul, partialDeriv_radSq 1 x,
    partialDeriv_div 2 (hdR.fun_sub (differentiableAt_const 1)) (hdR.const_mul 2) hDen1Ne,
    partialDeriv_sub 2 hdR (differentiableAt_const 1), partialDeriv_const, partialDeriv_const_mul,
    partialDeriv_cylRadius hx]; dsimp only; field_simp [hDen2Ne, hR]; ring

/-- Toroidal canonical momentum $p_\xi(\mathbf{x}, \mathbf{v}) = (x_0 v_1 - x_1 v_0) +
\frac{(1 - R(\mathbf{x}))^2 + x_2^2}{4}$ for the tokamak field. -/
noncomputable def tokamakCanonicalMom (x v : Fin 3 → ℝ) : ℝ :=
  (x 0 * v 1 - x 1 * v 0) + ((1 - cylRadius x) ^ 2 + x 2 ^ 2) / 4
theorem tokamakCanonicalMom_def (x v : Fin 3 → ℝ) :
    tokamakCanonicalMom x v =
      (x 0 * v 1 - x 1 * v 0) + ((1 - cylRadius x) ^ 2 + x 2 ^ 2) / 4 := by rfl

/-- Kinetic-only Hamiltonian formula $H(\mathbf{z}) = \frac{1}{2}\mathbf{v}^\top \mathbf{v}$ when
$U = 0$. -/
theorem lorentzHamiltonian_zero (x v : Fin 3 → ℝ) :
    lorentzHamiltonian 0 (phaseEquiv (x, v)) = (1 / 2 : ℝ) * dotProduct v v := by
  simp [lorentzHamiltonian_apply]

/-- Vanishing time derivative of `tokamakCanonicalMom` along a pure-magnetic tokamak trajectory. -/
theorem hasDerivWithinAt_tokamakCanonicalMom_eq_zero {x v : ℝ → Fin 3 → ℝ} {s : Set ℝ} {t : ℝ}
    (hmem : x t ∈ offZAxis) (hx : HasDerivWithinAt x (v t) s t)
    (hv : HasDerivWithinAt v ((lorentzMagMatrix tokamakMagField (x t)).mulVec (v t)) s t) :
    HasDerivWithinAt (fun τ ↦ tokamakCanonicalMom (x τ) (v τ)) 0 s t := by
  have hR := cylRadius_ne_zero hmem; have hd1 := hasDerivWithinAt_planarAngMom hx hv
  have hdR := hasDerivWithinAt_cylRadius_comp hmem hx
  have hx2 : HasDerivWithinAt (fun τ ↦ x τ 2) (v t 2) s t :=
    (hasFDerivAt_apply (𝕜 := ℝ) 2 (x t)).comp_hasDerivWithinAt t hx
  have hdPsi := ((((hasDerivWithinAt_const t s (1 : ℝ)).sub hdR).pow 2).add
    (hx2.pow 2)).mul_const (4 : ℝ)⁻¹
  rw [show (fun τ ↦ tokamakCanonicalMom (x τ) (v τ)) =
      fun τ ↦ (x τ 0 * v τ 1 - x τ 1 * v τ 0) +
        (((1 - cylRadius (x τ)) ^ 2 + x τ 2 ^ 2) * (4 : ℝ)⁻¹) from
    funext fun _ ↦ by rw [tokamakCanonicalMom_def, div_eq_mul_inv]]
  refine (hd1.add hdPsi).congr_deriv ?_
  rw [lorentzMagMatrix_mulVec]
  simp only [crossProduct_apply_zero, crossProduct_apply_one, tokamakMagField_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Nat.cast_ofNat]
  field_simp [hR]; linear_combination 4 * x t 2 * v t 2 * cylRadius_sq (x t)

/-- Exact conservation of BOTH the kinetic Hamiltonian `lorentzHamiltonian 0` AND the toroidal
canonical momentum `tokamakCanonicalMom` along any smooth tokamak Lorentz trajectory in `offZAxis`
on a preconnected time set `s`. -/
theorem tokamakField_conserves_energy_and_mom {x v : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hdom : ∀ τ ∈ s, x τ ∈ offZAxis)
    (hx : ∀ τ ∈ s, HasDerivWithinAt x (v τ) s τ)
    (hv : ∀ τ ∈ s, HasDerivWithinAt v
      ((lorentzMagMatrix tokamakMagField (x τ)).mulVec (v τ) -
        grad (0 : (Fin 3 → ℝ) → ℝ) (x τ)) s τ)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    lorentzHamiltonian 0 (phaseEquiv (x t, v t)) =
        lorentzHamiltonian 0 (phaseEquiv (x t₀, v t₀)) ∧
      tokamakCanonicalMom (x t) (v t) = tokamakCanonicalMom (x t₀) (v t₀) := by
  have h0diff (y : Fin 3 → ℝ) : DifferentiableAt ℝ (0 : (Fin 3 → ℝ) → ℝ) y :=
    differentiableAt_const 0
  have hz (τ : ℝ) (hτ : τ ∈ s) : HasDerivWithinAt (fun σ ↦ phaseEquiv (x σ, v σ))
      (noncanonicalHamiltonianVec (lorentzSkewMatrix tokamakMagField)
        (lorentzHamiltonian 0) (phaseEquiv (x τ, v τ))) s τ := by
    rw [noncanonicalHamiltonianVec_lorentzSkewMatrix tokamakMagField (h0diff _),
      phasePos_phaseEquiv, phaseVel_phaseEquiv]
    exact phaseEquivCLM.hasFDerivAt.comp_hasDerivWithinAt τ ((hx τ hτ).prodMk (hv τ hτ))
  have hv_pure (τ : ℝ) (hτ : τ ∈ s) :
      HasDerivWithinAt v ((lorentzMagMatrix tokamakMagField (x τ)).mulVec (v τ)) s τ := by
    have h0 : grad (0 : (Fin 3 → ℝ) → ℝ) (x τ) = 0 := grad_const 0 (x τ)
    simpa only [h0, sub_zero] using hv τ hτ
  refine ⟨lorentzHamiltonian_eq_of_isPreconnected tokamakMagField 0 hs hz
    (fun _ _ ↦ h0diff _) ht ht₀,
    eq_of_isPreconnected_hasDerivWithinAt_zero hs
      (fun τ hτ ↦ hasDerivWithinAt_tokamakCanonicalMom_eq_zero (hdom τ hτ) (hx τ hτ)
        (hv_pure τ hτ)) ht ht₀⟩

end TokamakGeometry

end Papers.arxiv_2403_17322
