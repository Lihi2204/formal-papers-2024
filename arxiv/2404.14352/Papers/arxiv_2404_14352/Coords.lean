module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. Pan-Collantes, J. A. Alvarez-Garcia,
   "Integration of first-order ODEs by Jacobi fields", arXiv:2404.14352,
   https://arxiv.org/abs/2404.14352. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne

/-!
# Coordinate Vector Fields, Derivatives, and Lie Symmetries on $U \subseteq \mathbb{R}^2$

This module develops the smooth coordinate calculus on open subsets $U \subseteq \mathbb{R}^2$
underlying Sections 1 and 2 of A. J. Pan-Collantes and J. A. Alvarez-Garcia, *Integration of
first-order ODEs by Jacobi fields* (`arXiv:2404.14352`):

* Coordinate functions `coordX`, `coordU`, Cartesian tangent coordinates `tangentCoords`,
  coordinate vector fields $\partial_x, \partial_u$, and directional derivatives `dirDeriv`,
  `partialX`, `partialU`.
* Manifold Lie brackets in Cartesian coordinates and symmetry of mixed partial derivatives
  $\partial_x (\partial_u f) = \partial_u (\partial_x f)$.
* The associated vector field $A = \partial_x + \phi \partial_u$ (`assocVecField`), directional
  derivative $A(f) = \partial_x f + \phi\,\partial_u f$ (`dirDerivA`), Lie bracket formulas in the
  frame $(A, \partial_u)$, and the classical Lie point symmetry condition $[X, A] = \rho A$
  (`IsLieSymmetry`).

## Main declarations

* `Papers.arxiv_2404_14352.coordX`, `Papers.arxiv_2404_14352.coordU`: Cartesian coordinates on
  $U \subseteq \mathbb{R}^2$.
* `Papers.arxiv_2404_14352.partialXVec`, `Papers.arxiv_2404_14352.partialUVec`: coordinate
  vector fields $\partial_x$ and $\partial_u$ on $U$.
* `Papers.arxiv_2404_14352.dirDeriv`, `Papers.arxiv_2404_14352.partialX`,
  `Papers.arxiv_2404_14352.partialU`: directional and partial derivatives on $U$.
* `Papers.arxiv_2404_14352.assocVecField`, `Papers.arxiv_2404_14352.dirDerivA`: associated
  vector field $A = \partial_x + \phi \partial_u$ and directional derivative $A(f)$.
* `Papers.arxiv_2404_14352.mlieBracket_frame_assocVecField`: Lie bracket
  $[\sigma A + \delta \partial_u, A] = -A(\sigma) A - (A(\delta) - \phi_u \delta) \partial_u$.
* `Papers.arxiv_2404_14352.IsLieSymmetry`: classical Lie symmetry condition $[X, A] = \rho A$.

## Source correspondence

* `01_original.tex`, lines 140–145: Lie point symmetry condition
  $[X, A] = \rho A$.
* `01_original.tex`, lines 156–184: open domain $U \subseteq \mathbb{R}^2$, associated vector field
  $A = \partial_x + \phi \partial_u$, and frame decomposition in $(A, \partial_u)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_14352

open Bundle Set TopologicalSpace Manifold
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### Coordinates, tangent vectors, and directional derivatives on $U \subseteq \mathbb{R}^2$ -/

/-- First coordinate function $(x, u) \mapsto x$ on an open subset $U \subseteq \mathbb{R}^2$. -/
def coordX (U : Opens (ℝ × ℝ)) (p : U) : ℝ := p.1.1

/-- Second coordinate function $(x, u) \mapsto u$ on an open subset $U \subseteq \mathbb{R}^2$. -/
def coordU (U : Opens (ℝ × ℝ)) (p : U) : ℝ := p.1.2

@[simp]
theorem coordX_apply (U : Opens (ℝ × ℝ)) (p : U) : coordX U p = p.1.1 := by rfl

@[simp]
theorem coordU_apply (U : Opens (ℝ × ℝ)) (p : U) : coordU U p = p.1.2 := by rfl

theorem contMDiff_coordX (U : Opens (ℝ × ℝ)) {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) n (coordX U) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.comp contMDiff_subtype_val

theorem contMDiff_coordU (U : Opens (ℝ × ℝ)) {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) n (coordU U) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff.comp contMDiff_subtype_val

/-- Cartesian coordinate pair $(X_1(p), X_2(p)) \in \mathbb{R} \times \mathbb{R}$ of a tangent
vector $v \in T_p U$. -/
def tangentCoords {U : Opens (ℝ × ℝ)} (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) : ℝ × ℝ :=
  TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p v

@[simp]
theorem tangentCoords_symm_apply {U : Opens (ℝ × ℝ)} (p : U) (w : ℝ × ℝ) :
    tangentCoords p ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p).symm w) =
      w :=
  ContinuousLinearEquiv.apply_symm_apply _ w

theorem tangentSpace_ext {U : Opens (ℝ × ℝ)} {p : U} {v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p}
    (h1 : (tangentCoords p v).1 = (tangentCoords p w).1)
    (h2 : (tangentCoords p v).2 = (tangentCoords p w).2) : v = w := by
  apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p).injective
  exact Prod.ext h1 h2

@[simp]
theorem tangentCoords_zero {U : Opens (ℝ × ℝ)} (p : U) :
    tangentCoords p (0 : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) = 0 :=
  map_zero (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p)

@[simp]
theorem tangentCoords_add {U : Opens (ℝ × ℝ)} (p : U) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    tangentCoords p (v + w) = tangentCoords p v + tangentCoords p w :=
  map_add (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p) v w

@[simp]
theorem tangentCoords_sub {U : Opens (ℝ × ℝ)} (p : U) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    tangentCoords p (v - w) = tangentCoords p v - tangentCoords p w :=
  map_sub (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p) v w

@[simp]
theorem tangentCoords_neg {U : Opens (ℝ × ℝ)} (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    tangentCoords p (-v) = -tangentCoords p v :=
  map_neg (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p) v

@[simp]
theorem tangentCoords_smul {U : Opens (ℝ × ℝ)} (p : U) (c : ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    tangentCoords p (c • v) = c • tangentCoords p v :=
  map_smul (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p) c v

/-- Vector field $\xi \partial_x + \eta \partial_u$ on $U \subseteq \mathbb{R}^2$ from its
Cartesian component functions $\xi, \eta : U \to \mathbb{R}$. -/
def vecFieldOfCoords {U : Opens (ℝ × ℝ)} (ξ η : U → ℝ) (p : U) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p).symm (ξ p, η p)

@[simp]
theorem tangentCoords_vecFieldOfCoords {U : Opens (ℝ × ℝ)} (ξ η : U → ℝ) (p : U) :
    tangentCoords p (vecFieldOfCoords ξ η p) = (ξ p, η p) := by
  simp [vecFieldOfCoords]

/-- Coordinate vector field $\partial_x$ on $U \subseteq \mathbb{R}^2$. -/
def partialXVec (U : Opens (ℝ × ℝ)) : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  vecFieldOfCoords (fun _ ↦ 1) (fun _ ↦ 0)

/-- Coordinate vector field $\partial_u$ on $U \subseteq \mathbb{R}^2$. -/
def partialUVec (U : Opens (ℝ × ℝ)) : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  vecFieldOfCoords (fun _ ↦ 0) (fun _ ↦ 1)

@[simp]
theorem tangentCoords_partialXVec (U : Opens (ℝ × ℝ)) (p : U) :
    tangentCoords p (partialXVec U p) = (1, 0) := by
  simp [partialXVec]

@[simp]
theorem tangentCoords_partialUVec (U : Opens (ℝ × ℝ)) (p : U) :
    tangentCoords p (partialUVec U p) = (0, 1) := by
  simp [partialUVec]

theorem vecFieldOfCoords_eq_smul_add {U : Opens (ℝ × ℝ)} (ξ η : U → ℝ) (p : U) :
    vecFieldOfCoords ξ η p = ξ p • partialXVec U p + η p • partialUVec U p := by
  apply tangentSpace_ext <;> simp

theorem tangent_eq_coords_smul {U : Opens (ℝ × ℝ)} (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    v = (tangentCoords p v).1 • partialXVec U p + (tangentCoords p v).2 • partialUVec U p := by
  apply tangentSpace_ext <;> simp

private theorem section_triv_eventuallyEq_tangentCoords {U : Opens (ℝ × ℝ)}
    (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p) (p₀ : U) :
    (fun p : U ↦ ((trivializationAt (ℝ × ℝ)
        (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) p₀) ⟨p, X p⟩).2) =ᶠ[𝓝 p₀]
      fun p : U ↦ tangentCoords p (X p) := by
  have hev := TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
    (I := 𝓘(ℝ, ℝ × ℝ)) p₀
  have hmem := (trivializationAt (ℝ × ℝ)
    (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) p₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) p₀)
  filter_upwards [hev, hmem] with p hp hp_mem
  let e := trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) p₀
  set z : ℝ × ℝ := (e ⟨p, X p⟩).2
  have hz2 : e.symmL ℝ p z = X p := by
    have hlin : e.continuousLinearEquivAt ℝ p hp_mem (X p) = z :=
      e.continuousLinearEquivAt_apply' ⟨p, X p⟩ (e.mem_source.mpr hp_mem)
    have hsymm : (e.continuousLinearEquivAt ℝ p hp_mem).symm z = X p := by
      rw [← hlin, ContinuousLinearEquiv.symm_apply_apply]
    simpa [e.symm_continuousLinearEquivAt_eq hp_mem] using hsymm
  have hpz := hp z
  rw [hz2] at hpz
  have hmod : (trivializationAt (ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : (ℝ × ℝ) → Type _) (p₀ : ℝ × ℝ)).symmL ℝ (p : ℝ × ℝ) z = z := by
    simp; rfl
  rw [hmod] at hpz
  exact hpz.symm

/-- Smoothness characterization of a vector field on $U \subseteq \mathbb{R}^2$ in Cartesian
coordinates. -/
theorem contMDiffAt_tangentSection_iff {U : Opens (ℝ × ℝ)} {n : ℕ∞ω}
    {X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p} {p₀ : U} :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent n
        (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ) p (X p)) p₀ ↔
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n (fun p : U ↦ tangentCoords p (X p)) p₀ := by
  rw [Bundle.contMDiffAt_section_iff]
  exact (section_triv_eventuallyEq_tangentCoords X p₀).contMDiffAt_iff

theorem contMDiff_tangentSection_iff {U : Opens (ℝ × ℝ)} {n : ℕ∞ω}
    {X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent n
        (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ) p (X p)) ↔
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n (fun p : U ↦ tangentCoords p (X p)) :=
  ⟨fun h p ↦ contMDiffAt_tangentSection_iff.mp (h p),
   fun h p ↦ contMDiffAt_tangentSection_iff.mpr (h p)⟩

theorem mdifferentiableAt_tangentSection_iff {U : Opens (ℝ × ℝ)}
    {X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p} {p₀ : U} :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
        (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ) p (X p)) p₀ ↔
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : U ↦ tangentCoords p (X p)) p₀ := by
  rw [mdifferentiableAt_section]
  exact (section_triv_eventuallyEq_tangentCoords X p₀).mdifferentiableAt_iff

theorem contMDiff_vecFieldOfCoords {U : Opens (ℝ × ℝ)} {n : ℕ∞ω} {ξ η : U → ℝ}
    (hξ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) n ξ) (hη : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) n η) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent n
      (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ) p (vecFieldOfCoords ξ η p)) := by
  rw [contMDiff_tangentSection_iff]
  simpa only [tangentCoords_vecFieldOfCoords] using hξ.prodMk_space hη

theorem contMDiff_partialXVec (U : Opens (ℝ × ℝ)) {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent n
      (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ) p (partialXVec U p)) :=
  contMDiff_vecFieldOfCoords contMDiff_const contMDiff_const

theorem contMDiff_partialUVec (U : Opens (ℝ × ℝ)) {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent n
      (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ) p (partialUVec U p)) :=
  contMDiff_vecFieldOfCoords contMDiff_const contMDiff_const

/-- Directional derivative $X(f)$ of a function $f : U \to \mathbb{R}$ along a vector field $X$
on $U \subseteq \mathbb{R}^2$. -/
def dirDeriv {U : Opens (ℝ × ℝ)} (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p)
    (f : U → ℝ) (p : U) : ℝ :=
  mvfderiv 𝓘(ℝ, ℝ × ℝ) f p (X p)

theorem dirDeriv_def {U : Opens (ℝ × ℝ)} (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p)
    (f : U → ℝ) (p : U) :
    dirDeriv X f p = mvfderiv 𝓘(ℝ, ℝ × ℝ) f p (X p) := by rfl

/-- Partial derivative $\partial_x f$ on $U \subseteq \mathbb{R}^2$. -/
def partialX {U : Opens (ℝ × ℝ)} (f : U → ℝ) : U → ℝ :=
  dirDeriv (partialXVec U) f

/-- Partial derivative $\partial_u f$ on $U \subseteq \mathbb{R}^2$. -/
def partialU {U : Opens (ℝ × ℝ)} (f : U → ℝ) : U → ℝ :=
  dirDeriv (partialUVec U) f

theorem partialX_def {U : Opens (ℝ × ℝ)} (f : U → ℝ) (p : U) :
    partialX f p = dirDeriv (partialXVec U) f p := by rfl

theorem partialU_def {U : Opens (ℝ × ℝ)} (f : U → ℝ) (p : U) :
    partialU f p = dirDeriv (partialUVec U) f p := by rfl

theorem mvfderiv_coordX_apply (U : Opens (ℝ × ℝ)) (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (coordX U) p v = (tangentCoords p v).1 := by
  rw [mvfderiv_apply_eq_mfderiv_apply]
  have hcomp : coordX U = (ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ (Subtype.val : U → ℝ × ℝ) := rfl
  rw [hcomp, mfderiv_comp p ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasMFDerivAt.mdifferentiableAt)
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasMFDerivAt.mfderiv, TauCeti.Manifold.mfderiv_subtype_val]
  rfl

theorem mvfderiv_coordU_apply (U : Opens (ℝ × ℝ)) (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (coordU U) p v = (tangentCoords p v).2 := by
  rw [mvfderiv_apply_eq_mfderiv_apply]
  have hcomp : coordU U = (ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ (Subtype.val : U → ℝ × ℝ) := rfl
  rw [hcomp, mfderiv_comp p ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasMFDerivAt.mdifferentiableAt)
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasMFDerivAt.mfderiv, TauCeti.Manifold.mfderiv_subtype_val]
  rfl

@[simp]
theorem dirDeriv_coordX {U : Opens (ℝ × ℝ)} (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p) (p : U) :
    dirDeriv X (coordX U) p = (tangentCoords p (X p)).1 :=
  mvfderiv_coordX_apply U p (X p)

@[simp]
theorem dirDeriv_coordU {U : Opens (ℝ × ℝ)} (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p) (p : U) :
    dirDeriv X (coordU U) p = (tangentCoords p (X p)).2 :=
  mvfderiv_coordU_apply U p (X p)

@[simp]
theorem partialX_coordX (U : Opens (ℝ × ℝ)) (p : U) : partialX (coordX U) p = 1 := by
  simp [partialX]

@[simp]
theorem partialX_coordU (U : Opens (ℝ × ℝ)) (p : U) : partialX (coordU U) p = 0 := by
  simp [partialX]

@[simp]
theorem partialU_coordX (U : Opens (ℝ × ℝ)) (p : U) : partialU (coordX U) p = 0 := by
  simp [partialU]

@[simp]
theorem partialU_coordU (U : Opens (ℝ × ℝ)) (p : U) : partialU (coordU U) p = 1 := by
  simp [partialU]

theorem dirDeriv_eq_coords {U : Opens (ℝ × ℝ)} (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p)
    (f : U → ℝ) (p : U) :
    dirDeriv X f p =
      (tangentCoords p (X p)).1 * partialX f p + (tangentCoords p (X p)).2 * partialU f p := by
  simp only [dirDeriv, partialX, partialU]
  conv_lhs => rw [tangent_eq_coords_smul p (X p)]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

@[simp]
theorem dirDeriv_const {U : Opens (ℝ × ℝ)} (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p)
    (c : ℝ) (p : U) : dirDeriv X (fun _ ↦ c) p = 0 := by
  simp [dirDeriv, mvfderiv_const]

@[simp]
theorem partialX_const {U : Opens (ℝ × ℝ)} (c : ℝ) (p : U) :
    partialX (fun _ : U ↦ c) p = 0 := by
  simp [partialX]

@[simp]
theorem partialU_const {U : Opens (ℝ × ℝ)} (c : ℝ) (p : U) :
    partialU (fun _ : U ↦ c) p = 0 := by
  simp [partialU]

theorem dirDeriv_add {U : Opens (ℝ × ℝ)} (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p)
    {f g : U → ℝ} {p : U} (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f p)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) g p) :
    dirDeriv X (f + g) p = dirDeriv X f p + dirDeriv X g p := by
  simp [dirDeriv, mvfderiv_add hf hg]

theorem dirDeriv_sub {U : Opens (ℝ × ℝ)} (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p)
    {f g : U → ℝ} {p : U} (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f p)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) g p) :
    dirDeriv X (f - g) p = dirDeriv X f p - dirDeriv X g p := by
  simp [dirDeriv, mvfderiv_sub hf hg]

theorem dirDeriv_neg {U : Opens (ℝ × ℝ)} (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p)
    (f : U → ℝ) (p : U) :
    dirDeriv X (-f) p = -dirDeriv X f p := by
  simp [dirDeriv, mvfderiv_neg]

theorem dirDeriv_mul {U : Opens (ℝ × ℝ)} (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p)
    {f g : U → ℝ} {p : U} (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f p)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) g p) :
    dirDeriv X (f * g) p = f p * dirDeriv X g p + g p * dirDeriv X f p := by
  simp only [dirDeriv, mvfderiv_mul hf hg, add_apply, smul_apply, smul_eq_mul]

theorem dirDeriv_const_mul {U : Opens (ℝ × ℝ)} (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p)
    (c : ℝ) {f : U → ℝ} {p : U} (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f p) :
    dirDeriv X (fun q ↦ c * f q) p = c * dirDeriv X f p := by
  change dirDeriv X ((fun _ ↦ c) * f) p = c * dirDeriv X f p
  rw [dirDeriv_mul X mdifferentiableAt_const hf, dirDeriv_const, mul_zero, add_zero]

theorem contMDiff_dirDeriv {U : Opens (ℝ × ℝ)} {X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p}
    {f : U → ℝ} (hX : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ) p (X p)))
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ f) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (dirDeriv X f) := by
  have hdf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ →L[ℝ] ℝ)) ∞
      (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ →L[ℝ] ℝ) p (mvfderiv 𝓘(ℝ, ℝ × ℝ) f p)) :=
    hf.contMDiff_totalSpaceMk_mvfderiv
  have happ := hdf.clm_bundle_apply (E₂ := fun _ : U ↦ ℝ) hX
  intro p₀
  have hp₀ := happ p₀
  rwa [Bundle.contMDiffAt_section_iff] at hp₀

theorem contMDiff_partialX {U : Opens (ℝ × ℝ)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ f) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (partialX f) :=
  contMDiff_dirDeriv (contMDiff_partialXVec U) hf

theorem contMDiff_partialU {U : Opens (ℝ × ℝ)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ f) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (partialU f) :=
  contMDiff_dirDeriv (contMDiff_partialUVec U) hf

/-! ### Lie brackets and symmetry of mixed partial derivatives -/

private theorem mvfderiv_extChartAt_open_apply {U : Opens (ℝ × ℝ)} (p y : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) y) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (extChartAt 𝓘(ℝ, ℝ × ℝ) p) y v = tangentCoords y v := by
  have hchart : (extChartAt 𝓘(ℝ, ℝ × ℝ) p : U → ℝ × ℝ) = Subtype.val := by
    ext q <;> rfl
  rw [hchart, TauCeti.Manifold.mvfderiv_subtype_val_apply]
  exact (TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, ℝ × ℝ)) y v).symm

/-- Cartesian coordinates of the manifold Lie bracket $[X, Y]$ on $U \subseteq \mathbb{R}^2$. -/
theorem tangentCoords_mlieBracket {U : Opens (ℝ × ℝ)}
    {X Y : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p} {p : U}
    (hX : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
      (fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (X q)) p)
    (hY : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
      (fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (Y q)) p) :
    tangentCoords p (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) X Y p) =
      (dirDeriv X (fun q ↦ (tangentCoords q (Y q)).1) p -
        dirDeriv Y (fun q ↦ (tangentCoords q (X q)).1) p,
       dirDeriv X (fun q ↦ (tangentCoords q (Y q)).2) p -
        dirDeriv Y (fun q ↦ (tangentCoords q (X q)).2) p) := by
  set w : ℝ × ℝ :=
    (dirDeriv X (fun q ↦ (tangentCoords q (Y q)).1) p -
      dirDeriv Y (fun q ↦ (tangentCoords q (X q)).1) p,
     dirDeriv X (fun q ↦ (tangentCoords q (Y q)).2) p -
      dirDeriv Y (fun q ↦ (tangentCoords q (X q)).2) p)
  have heq : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p).symm w =
      VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) X Y p := by
    apply TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt hX hY
    rw [mvfderiv_extChartAt_open_apply, tangentCoords_symm_apply]
    simp only [mvfderiv_extChartAt_open_apply]
    have hYdiff := mdifferentiableAt_tangentSection_iff.mp hY
    have hXdiff := mdifferentiableAt_tangentSection_iff.mp hX
    have hprod (G : U → ℝ × ℝ) (hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) G p)
        (Z : ∀ q : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
        mvfderiv 𝓘(ℝ, ℝ × ℝ) G p (Z p) =
          (dirDeriv Z (fun q ↦ (G q).1) p, dirDeriv Z (fun q ↦ (G q).2) p) := by
      have hfst : (fun q ↦ (G q).1) = (ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ G := rfl
      have hsnd : (fun q ↦ (G q).2) = (ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ G := rfl
      ext
      · simp only [dirDeriv, hfst, mvfderiv_apply_eq_mfderiv_apply]
        rw [mfderiv_comp p ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasMFDerivAt.mdifferentiableAt) hG,
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasMFDerivAt.mfderiv]
        rfl
      · simp only [dirDeriv, hsnd, mvfderiv_apply_eq_mfderiv_apply]
        rw [mfderiv_comp p ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasMFDerivAt.mdifferentiableAt) hG,
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasMFDerivAt.mfderiv]
        rfl
    rw [hprod _ hYdiff X, hprod _ hXdiff Y]
    ext <;> rfl
  rw [← heq, tangentCoords_symm_apply]

@[simp]
theorem mlieBracket_partialXVec_partialUVec (U : Opens (ℝ × ℝ)) (p : U) :
    VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) (partialXVec U) (partialUVec U) p = 0 := by
  apply tangentSpace_ext
  · have h := congrArg Prod.fst (tangentCoords_mlieBracket
      ((contMDiff_partialXVec U (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_partialUVec U (n := ∞)).mdifferentiableAt (by simp)) (p := p))
    simpa using h
  · have h := congrArg Prod.snd (tangentCoords_mlieBracket
      ((contMDiff_partialXVec U (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_partialUVec U (n := ∞)).mdifferentiableAt (by simp)) (p := p))
    simpa using h

/-- Symmetry of mixed partial derivatives $\partial_x (\partial_u f) = \partial_u (\partial_x f)$
for smooth functions $f \in C^\infty(U)$. -/
theorem partialX_partialU_eq_partialU_partialX {U : Opens (ℝ × ℝ)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ f) (p : U) :
    partialX (partialU f) p = partialU (partialX f) p := by
  have hbr := mvfderiv_mlieBracket (I := 𝓘(ℝ, ℝ × ℝ)) (V := partialXVec U) (W := partialUVec U)
    (x := p) hf.contMDiffAt (by simp)
    ((contMDiff_partialXVec U (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_partialUVec U (n := ∞)).mdifferentiableAt (by simp))
  rw [mlieBracket_partialXVec_partialUVec, map_zero] at hbr
  exact sub_eq_zero.mp hbr.symm

/-! ### Associated vector field $A = \partial_x + \phi \partial_u$ and Lie symmetries -/

/-- The vector field $A = \partial_x + \phi \partial_u$ on $U \subseteq \mathbb{R}^2$ associated
to the first-order ODE $u'(x) = \phi(x, u)$. -/
def assocVecField (U : Opens (ℝ × ℝ)) (φ : U → ℝ) : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  vecFieldOfCoords (fun _ ↦ 1) φ

@[simp]
theorem tangentCoords_assocVecField (U : Opens (ℝ × ℝ)) (φ : U → ℝ) (p : U) :
    tangentCoords p (assocVecField U φ p) = (1, φ p) := by
  simp [assocVecField]

theorem assocVecField_eq (U : Opens (ℝ × ℝ)) (φ : U → ℝ) (p : U) :
    assocVecField U φ p = partialXVec U p + φ p • partialUVec U p := by
  apply tangentSpace_ext <;> simp

theorem contMDiff_assocVecField {U : Opens (ℝ × ℝ)} {φ : U → ℝ} {n : ℕ∞ω}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) n φ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent n
      (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ) p (assocVecField U φ p)) :=
  contMDiff_vecFieldOfCoords contMDiff_const hφ

/-- Decomposition of any tangent vector $v \in T_p U$ in the frame $(A(p), \partial_u(p))$:
$v = v_1 A(p) + (v_2 - \phi(p) v_1) \partial_u(p)$. -/
theorem tangent_eq_frame {U : Opens (ℝ × ℝ)} (φ : U → ℝ) (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    v = (tangentCoords p v).1 • assocVecField U φ p +
      ((tangentCoords p v).2 - φ p * (tangentCoords p v).1) • partialUVec U p := by
  apply tangentSpace_ext
  · simp
  · simp; ring

/-- Directional derivative $A(f) = \partial_x f + \phi\,\partial_u f$ along the associated vector
field $A = \partial_x + \phi \partial_u$. -/
def dirDerivA {U : Opens (ℝ × ℝ)} (φ : U → ℝ) (f : U → ℝ) : U → ℝ :=
  dirDeriv (assocVecField U φ) f

theorem dirDerivA_def {U : Opens (ℝ × ℝ)} (φ : U → ℝ) (f : U → ℝ) (p : U) :
    dirDerivA φ f p = dirDeriv (assocVecField U φ) f p := by rfl

theorem dirDerivA_eq {U : Opens (ℝ × ℝ)} (φ : U → ℝ) (f : U → ℝ) (p : U) :
    dirDerivA φ f p = partialX f p + φ p * partialU f p := by
  rw [dirDerivA_def, dirDeriv_eq_coords]
  simp

@[simp]
theorem dirDerivA_coordX {U : Opens (ℝ × ℝ)} (φ : U → ℝ) (p : U) :
    dirDerivA φ (coordX U) p = 1 := by
  simp [dirDerivA_eq]

@[simp]
theorem dirDerivA_coordU {U : Opens (ℝ × ℝ)} (φ : U → ℝ) (p : U) :
    dirDerivA φ (coordU U) p = φ p := by
  simp [dirDerivA_eq]

@[simp]
theorem dirDerivA_const {U : Opens (ℝ × ℝ)} (φ : U → ℝ) (c : ℝ) (p : U) :
    dirDerivA φ (fun _ ↦ c) p = 0 := by
  simp [dirDerivA]

theorem contMDiff_dirDerivA {U : Opens (ℝ × ℝ)} {φ f : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ f) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (dirDerivA φ f) :=
  contMDiff_dirDeriv (contMDiff_assocVecField hφ) hf

/-- Lie bracket $[A, \partial_u] = -\phi_u \partial_u$ on $U \subseteq \mathbb{R}^2$. -/
theorem mlieBracket_assocVecField_partialUVec {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (p : U) :
    VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) (assocVecField U φ) (partialUVec U) p =
      (-partialU φ p) • partialUVec U p := by
  have h := tangentCoords_mlieBracket
    ((contMDiff_assocVecField hφ).mdifferentiableAt (by simp))
    ((contMDiff_partialUVec U (n := ∞)).mdifferentiableAt (by simp)) (p := p)
  apply tangentSpace_ext
  · have h1 := congrArg Prod.fst h
    simpa using h1
  · have h2 := congrArg Prod.snd h
    simpa [partialU] using h2

/-- Lie bracket $[\sigma A + \delta \partial_u, A] =
-A(\sigma) A - (A(\delta) - \phi_u \delta) \partial_u$ in the frame $(A, \partial_u)$. -/
theorem mlieBracket_frame_assocVecField {U : Opens (ℝ × ℝ)} {φ σ δ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ σ)
    (hδ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ δ) (p : U) :
    VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ)
      (fun q ↦ σ q • assocVecField U φ q + δ q • partialUVec U q) (assocVecField U φ) p =
      (-dirDerivA φ σ p) • assocVecField U φ p -
        (dirDerivA φ δ p - partialU φ p * δ p) • partialUVec U p := by
  set X : ∀ q : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) q :=
    fun q ↦ σ q • assocVecField U φ q + δ q • partialUVec U q
  have hXeq : X = vecFieldOfCoords σ (fun q ↦ σ q * φ q + δ q) := by
    funext q; apply tangentSpace_ext <;> simp [X, mul_comm]
  have hX : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (X q)) := by
    rw [hXeq]; exact contMDiff_vecFieldOfCoords hσ ((hσ.mul hφ).add hδ)
  have h := tangentCoords_mlieBracket (hX.mdifferentiableAt (by simp))
    ((contMDiff_assocVecField hφ).mdifferentiableAt (by simp)) (p := p)
  apply tangentSpace_ext
  · have h1 := congrArg Prod.fst h
    rw [h1]
    simp [hXeq, dirDerivA]
  · have h2 := congrArg Prod.snd h
    rw [h2]
    simp only [hXeq, tangentCoords_vecFieldOfCoords, tangentCoords_assocVecField]
    have hmul : dirDeriv (assocVecField U φ) (fun q ↦ σ q * φ q + δ q) p =
        (σ p * dirDerivA φ φ p + φ p * dirDerivA φ σ p) + dirDerivA φ δ p := by
      change dirDeriv (assocVecField U φ) (σ * φ + δ) p = _
      rw [dirDeriv_add (assocVecField U φ)
        ((hσ.mul hφ).mdifferentiableAt (by simp)) (hδ.mdifferentiableAt (by simp)),
        dirDeriv_mul (assocVecField U φ)
        (hσ.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))]
      rfl
    have hXφ : dirDeriv (vecFieldOfCoords σ (fun q ↦ σ q * φ q + δ q)) φ p =
        σ p * dirDerivA φ φ p + δ p * partialU φ p := by
      rw [dirDeriv_eq_coords, tangentCoords_vecFieldOfCoords, dirDerivA_eq]
      ring
    rw [hmul, hXφ]
    simp only [tangentCoords_sub, tangentCoords_smul, tangentCoords_assocVecField,
      tangentCoords_partialUVec, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    ring

/-- Classical Lie symmetry condition $[X, A] = \rho A$ (Equation `\eqref{Liesyme}`) for a vector
field $X$ relative to the ODE $u'(x) = \phi(x, u)$ on $U \subseteq \mathbb{R}^2$. -/
def IsLieSymmetry (U : Opens (ℝ × ℝ)) (φ : U → ℝ)
    (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p) : Prop :=
  ∃ ρ : U → ℝ, ∀ p : U,
    VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) X (assocVecField U φ) p =
      ρ p • assocVecField U φ p

theorem isLieSymmetry_def (U : Opens (ℝ × ℝ)) (φ : U → ℝ)
    (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    IsLieSymmetry U φ X ↔ ∃ ρ : U → ℝ, ∀ p : U,
      VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) X (assocVecField U φ) p =
        ρ p • assocVecField U φ p := by rfl

end
end Papers.arxiv_2404_14352
