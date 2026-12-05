module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Quiriny, Václav Kučera, Jonathan
   Lambrechts, Nicolas Moës, Jean-François Remacle, "The Tempered Finite Element Method",
   arXiv:2411.17564 (v1), https://arxiv.org/abs/2411.17564. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Reference-to-Physical Triangle Mapping, Tempered Stiffness Matrix, and Advection/SUPG Scaling

This module formalizes the element-level finite element reference mapping, Jacobian determinant
tempering, and advection vs. SUPG stabilization scaling of `arXiv:2411.17564v1` under standard
Lean axioms:

1. **Reference-to-physical mapping, Jacobian `J`, and local `P^1` Laplace stiffness**:
   `refToPhysMap`, `jacMatrix`, `jacDet` (`|jacDet E| = 2 * volume.real E.closedInterior`,
   `jacDet E ≠ 0`), `localLaplaceStiffness`, its inverse-Jacobian adjugate integral over
   `FiniteElement.refTriangle2D.closedInterior`, and `localDirichletEnergy` with kernel
   `Submodule.span ℝ {![1, 1, 1]}`.
2. **Tempered local stiffness matrix and effective diffusion**: `temperedVertexStiffness`
   (well-defined and positive semidefinite on collinear zero-area vertex triples when `0 < Jmin`),
   `temperedLocalStiffness`, `effectiveDiffusion`, and `(J / max J Jmin) • K`.
3. **Advection Jacobian cancellation vs. SUPG tempering**: `localAdvectionMatrix`,
   `vertexAdvectionMatrix`, cancellation of `1 / J` and `J` on `refTriangle2D`, and
   `localSUPGMatrix` / `temperedLocalSUPGMatrix`.

## Main declarations

* `Papers.«arxiv-2411.17564».refToPhysMap`, `jacMatrix`, `jacDet`, `localLaplaceStiffness`,
  `localDirichletEnergy`, `localLaplaceStiffness_eq_refIntegral_of_pos`,
  `localDirichletEnergy_and_stiffness_ker_iff`.
* `Papers.«arxiv-2411.17564».temperedVertexStiffness`, `temperedLocalStiffness`,
  `effectiveDiffusion`, `posSemidef_temperedVertexStiffness_of_pos`,
  `temperedLocalStiffness_eq_smul_localLaplaceStiffness`.
* `Papers.«arxiv-2411.17564».localAdvectionMatrix`, `vertexAdvectionMatrix`,
  `localAdvectionMatrix_apply_eq_sixth_of_pos`, `localSUPGMatrix`, `temperedLocalSUPGMatrix`,
  `localSUPGMatrix_refIntegral_and_tempering`.

## Source correspondence

* `main.tex` and `mapping.tex` (`arXiv:2411.17564v1`):
  Section 2.1–2.2 (`\eqref{eq:quadf}`, `\eqref{eq:local_matrix}`, `\eqref{eq:quadf_bis}`,
  `\eqref{eq:local_matrix_mod}`, `\eqref{eq:Ktilde_K}`, `\eqref{eq:def_D}`) and Section 4.4
  (`\eqref{eq:sup}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_17564

open Filter Function MeasureTheory Metric Set
open scoped Matrix RealInnerProductSpace Topology

/-! ### 1. Reference-to-Physical Mapping, Jacobian `J`, and Local `P^1` Stiffness Matrix -/

/-- Exact Lebesgue area `1 / 2` of `FiniteElement.refTriangle2D`. -/
theorem volume_real_refTriangle2D :
    volume.real FiniteElement.refTriangle2D.closedInterior = 1 / 2 := by
  have h := FiniteElement.setIntegral_closedInterior_thinTriangle2D_const_one zero_lt_one
  rw [FiniteElement.thinTriangle2D_one_eq_refTriangle2D] at h
  simpa [one_pow, smul_eq_mul] using h

/-- Reference `P^1` shape-function gradients `![-1, -1]`, `![1, 0]`, `![0, 1]` on `(ξ, η)`. -/
def refShapeGrad : Fin 3 → Fin 2 → ℝ := ![![-1, -1], ![1, 0], ![0, 1]]

theorem refShapeGrad_def : refShapeGrad = ![![-1, -1], ![1, 0], ![0, 1]] := rfl

/-- The affine gradients of `barycentricCoord refTriangle2D` match `refShapeGrad`. -/
theorem affineGrad_barycentricCoord_refTriangle2D (i : Fin 3) :
    FiniteElement.affineGrad (FiniteElement.barycentricCoord FiniteElement.refTriangle2D i) =
      WithLp.toLp 2 (refShapeGrad i) := by
  have he (k : Fin 3) (c : Fin 2) :
      (FiniteElement.affineGrad
        (FiniteElement.barycentricCoord FiniteElement.refTriangle2D k)).ofLp c =
      FiniteElement.barycentricCoord FiniteElement.refTriangle2D k
        (EuclideanSpace.single c (1 : ℝ)) -
        FiniteElement.barycentricCoord FiniteElement.refTriangle2D k 0 := by
    have h := FiniteElement.inner_affineGrad_sub
      (FiniteElement.barycentricCoord FiniteElement.refTriangle2D k) 0
      (EuclideanSpace.single c (1 : ℝ))
    rw [sub_zero, EuclideanSpace.inner_single_right] at h
    simpa only [one_mul, RCLike.conj_to_real] using h
  have hb := FiniteElement.barycentricCoord_refTriangle2D
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · ext c; rw [he 0 c, (hb _).1, (hb _).1]; fin_cases c <;> simp [refShapeGrad_def]
  · ext c; rw [he 1 c, (hb _).2.1, (hb _).2.1]; fin_cases c <;> simp [refShapeGrad_def]
  · ext c; rw [he 2 c, (hb _).2.2, (hb _).2.2]; fin_cases c <;> simp [refShapeGrad_def]

private lemma affineMap_ext_on_triangle {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {f g : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] E} (h : ∀ j : Fin 3, f (T.points j) = g (T.points j)) :
    f = g := by
  ext x
  have hx := (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x
  have hw := (FiniteElement.simplexAffineBasis T).sum_coord_apply_eq_one x
  have hf := Finset.univ.map_affineCombination (FiniteElement.simplexAffineBasis T)
    (fun i ↦ (FiniteElement.simplexAffineBasis T).coord i x) hw f
  have hg := Finset.univ.map_affineCombination (FiniteElement.simplexAffineBasis T)
    (fun i ↦ (FiniteElement.simplexAffineBasis T).coord i x) hw g
  rw [hx] at hf hg
  rw [hf, hg, Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [h j]

/-- Affine equivalence mapping `FiniteElement.refTriangle2D` onto a physical triangle `E`. -/
noncomputable def refToPhysMap (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  FiniteElement.simplexChart E

theorem refToPhysMap_def (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    refToPhysMap E = FiniteElement.simplexChart E := rfl

@[simp, grind =]
theorem refToPhysMap_apply_vertex (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : refToPhysMap E (FiniteElement.refTriangle2D.points i) = E.points i := by
  rw [refToPhysMap_def, ← FiniteElement.refSimplex_two_eq_refTriangle2D,
    FiniteElement.simplexChart_apply_vertex]

private lemma refToPhysMap_linear_single (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : Fin 2) :
    (refToPhysMap E).linear (EuclideanSpace.single c (1 : ℝ)) = E.points c.succ - E.points 0 := by
  have hv : EuclideanSpace.single c (1 : ℝ) +ᵥ FiniteElement.refTriangle2D.points 0 =
      FiniteElement.refTriangle2D.points c.succ := by
    ext m; fin_cases c <;> fin_cases m <;> simp [vadd_eq_add]
  have hm := (refToPhysMap E).map_vadd (FiniteElement.refTriangle2D.points 0)
    (EuclideanSpace.single c (1 : ℝ))
  rw [hv, vadd_eq_add, refToPhysMap_apply_vertex, refToPhysMap_apply_vertex] at hm
  exact eq_sub_of_add_eq hm.symm

/-- Explicit coordinate formula `x_0 + ξ • (x_1 - x_0) + η • (x_2 - x_0)` for `refToPhysMap E`. -/
theorem refToPhysMap_apply (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    refToPhysMap E ξ = E.points 0 + ξ.ofLp 0 • (E.points 1 - E.points 0) +
      ξ.ofLp 1 • (E.points 2 - E.points 0) := by
  let v : EuclideanSpace ℝ (Fin 2) :=
    ξ.ofLp 0 • EuclideanSpace.single 0 1 + ξ.ofLp 1 • EuclideanSpace.single 1 1
  have hξ : ξ = v +ᵥ FiniteElement.refTriangle2D.points 0 := by
    ext c; fin_cases c <;> simp [v, vadd_eq_add]
  have hm := (refToPhysMap E).map_vadd (FiniteElement.refTriangle2D.points 0) v
  rw [← hξ] at hm
  rw [hm, vadd_eq_add, refToPhysMap_apply_vertex]
  simp only [v, map_add, map_smul, refToPhysMap_linear_single, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  abel

/-- `refToPhysMap E` maps `refTriangle2D.closedInterior` onto `E.closedInterior`. -/
theorem image_closedInterior_refToPhysMap (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    refToPhysMap E '' FiniteElement.refTriangle2D.closedInterior = E.closedInterior := by
  rw [refToPhysMap_def, ← FiniteElement.refSimplex_two_eq_refTriangle2D,
    FiniteElement.image_closedInterior_simplexChart]

/-- `2 × 2` Jacobian matrix with columns `P 1 - P 0` and `P 2 - P 0` for any vertex triple `P`. -/
def vertexJacMatrix (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ (P c.succ - P 0).ofLp r

theorem vertexJacMatrix_def (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    vertexJacMatrix P = Matrix.of fun r c ↦ (P c.succ - P 0).ofLp r := rfl

@[simp, grind =]
theorem vertexJacMatrix_apply (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) (r c : Fin 2) :
    vertexJacMatrix P r c = (P c.succ - P 0).ofLp r := rfl

/-- Signed Jacobian determinant `det (vertexJacMatrix P)` for any planar vertex triple `P`. -/
def vertexJacDet (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ := (vertexJacMatrix P).det

theorem vertexJacDet_def (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    vertexJacDet P = (vertexJacMatrix P).det := rfl

/-- `2 × 2` Jacobian matrix of `refToPhysMap E` with columns `E.points 1 - E.points 0` and
`E.points 2 - E.points 0`. -/
def jacMatrix (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Matrix (Fin 2) (Fin 2) ℝ :=
  vertexJacMatrix E.points

theorem jacMatrix_def (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    jacMatrix E = vertexJacMatrix E.points := rfl

@[simp, grind =]
theorem jacMatrix_apply (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (r c : Fin 2) :
    jacMatrix E r c = (E.points c.succ - E.points 0).ofLp r := rfl

/-- Signed Jacobian determinant `J = det (jacMatrix E)` of a physical triangle `E`. -/
def jacDet (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ := (jacMatrix E).det

theorem jacDet_def (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    jacDet E = (jacMatrix E).det := rfl

/-- `jacDet E` equals `LinearMap.det (refToPhysMap E).linear.toLinearMap`. -/
theorem jacDet_eq_det_refToPhysMap (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    jacDet E = LinearMap.det (refToPhysMap E).linear.toLinearMap := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, jacDet_def]; congr 1; ext r c; symm
  simp only [b, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply]
  change ((refToPhysMap E).linear (EuclideanSpace.single c (1 : ℝ))).ofLp r = _
  rw [refToPhysMap_linear_single, jacMatrix_apply]

/-- Every nondegenerate triangle `E` has nonzero Jacobian determinant `jacDet E ≠ 0`. -/
theorem jacDet_ne_zero (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : jacDet E ≠ 0 := by
  rw [jacDet_eq_det_refToPhysMap, refToPhysMap_def]
  exact abs_pos.mp (FiniteElement.abs_det_simplexChart_pos E)

/-- Exact area relation `|jacDet E| = 2 * volume.real E.closedInterior`. -/
theorem abs_jacDet_eq_two_mul_area (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    |jacDet E| = 2 * volume.real E.closedInterior := by
  have hcov :=
    FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul E (fun _ ↦ (1 : ℝ))
  rw [FiniteElement.refSimplex_two_eq_refTriangle2D, ← refToPhysMap_def,
    ← jacDet_eq_det_refToPhysMap] at hcov
  simp only [setIntegral_const, smul_eq_mul, mul_one, volume_real_refTriangle2D] at hcov; linarith

/-- For positively oriented `E` (`0 < jacDet E`), `jacDet E = 2 * volume.real E.closedInterior`.
-/
theorem jacDet_eq_two_mul_area_of_pos {E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hJ : 0 < jacDet E) : jacDet E = 2 * volume.real E.closedInterior := by
  rw [← abs_of_pos hJ, abs_jacDet_eq_two_mul_area]

/-- Every planar triangle `E` has strictly positive Lebesgue area. -/
theorem volume_real_closedInterior_pos (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < volume.real E.closedInterior := by
  have h := abs_pos.mpr (jacDet_ne_zero E); rw [abs_jacDet_eq_two_mul_area] at h; linarith

/-- Pullback of `barycentricCoord E i` along `refToPhysMap E` equals `barycentricCoord` on
`refTriangle2D`. -/
theorem barycentricCoord_comp_refToPhysMap (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) :
    (FiniteElement.barycentricCoord E i).comp (refToPhysMap E).toAffineMap =
      FiniteElement.barycentricCoord FiniteElement.refTriangle2D i :=
  affineMap_ext_on_triangle FiniteElement.refTriangle2D fun j ↦ by simp [AffineMap.comp_apply]

/-- Exact chain-rule identity `(jacMatrix E).adjugateᵀ *ᵥ refShapeGrad i = jacDet E • ∇φ_i`. -/
theorem adjugate_transpose_jacMatrix_mulVec_refShapeGrad
    (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    (jacMatrix E).adjugateᵀ *ᵥ refShapeGrad i =
      jacDet E • (FiniteElement.affineGrad (FiniteElement.barycentricCoord E i)).ofLp := by
  have hjt : (jacMatrix E)ᵀ *ᵥ
      (FiniteElement.affineGrad (FiniteElement.barycentricCoord E i)).ofLp = refShapeGrad i := by
    ext c
    have hcomp := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ ↦
      f.linear (EuclideanSpace.single c (1 : ℝ))) (barycentricCoord_comp_refToPhysMap E i)
    change (FiniteElement.barycentricCoord E i).linear
      ((refToPhysMap E).linear (EuclideanSpace.single c (1 : ℝ))) = _ at hcomp
    rw [refToPhysMap_linear_single, ← FiniteElement.inner_affineGrad,
      ← FiniteElement.affineGrad_ofLp, affineGrad_barycentricCoord_refTriangle2D] at hcomp
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.inner_apply, jacMatrix_apply,
      mul_comm] using hcomp
  have hadj : (jacMatrix E).adjugateᵀ * (jacMatrix E)ᵀ =
      jacDet E • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← Matrix.transpose_mul, Matrix.mul_adjugate, Matrix.transpose_smul, Matrix.transpose_one,
      jacDet_def]
  rw [← hjt, Matrix.mulVec_mulVec, hadj, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Physical local `P^1` Laplace stiffness matrix on `E` with entries `∫_E ⟪∇φ_i, ∇φ_j⟫`. -/
noncomputable def localLaplaceStiffness (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ∫ _x in E.closedInterior,
    ⟪FiniteElement.affineGrad (FiniteElement.barycentricCoord E i),
      FiniteElement.affineGrad (FiniteElement.barycentricCoord E j)⟫

theorem localLaplaceStiffness_def (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    localLaplaceStiffness E = Matrix.of fun i j ↦ ∫ _x in E.closedInterior,
      ⟪FiniteElement.affineGrad (FiniteElement.barycentricCoord E i),
        FiniteElement.affineGrad (FiniteElement.barycentricCoord E j)⟫ := rfl

@[simp, grind =]
theorem localLaplaceStiffness_apply (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j : Fin 3) :
    localLaplaceStiffness E i j = ∫ _x in E.closedInterior,
      ⟪FiniteElement.affineGrad (FiniteElement.barycentricCoord E i),
        FiniteElement.affineGrad (FiniteElement.barycentricCoord E j)⟫ := rfl

/-- Constant-gradient evaluation `K_{ij} = |E| * ⟪∇φ_i, ∇φ_j⟫`. -/
theorem localLaplaceStiffness_apply_eq_area_mul_inner
    (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j : Fin 3) :
    localLaplaceStiffness E i j = volume.real E.closedInterior *
      ⟪FiniteElement.affineGrad (FiniteElement.barycentricCoord E i),
        FiniteElement.affineGrad (FiniteElement.barycentricCoord E j)⟫ := by
  simp [localLaplaceStiffness_apply, smul_eq_mul]

/-- Exact inverse-Jacobian reference-triangle integral formula for `localLaplaceStiffness E` when
`0 < jacDet E`. -/
theorem localLaplaceStiffness_eq_refIntegral_of_pos
    {E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hJ : 0 < jacDet E) (i j : Fin 3) :
    localLaplaceStiffness E i j = ∫ _ξ in FiniteElement.refTriangle2D.closedInterior,
      (1 / jacDet E) * dotProduct (refShapeGrad i)
        (((jacMatrix E).adjugate * (jacMatrix E).adjugateᵀ) *ᵥ refShapeGrad j) := by
  have hdot : dotProduct (refShapeGrad i)
      (((jacMatrix E).adjugate * (jacMatrix E).adjugateᵀ) *ᵥ refShapeGrad j) =
      (jacDet E) ^ 2 * ⟪FiniteElement.affineGrad (FiniteElement.barycentricCoord E i),
        FiniteElement.affineGrad (FiniteElement.barycentricCoord E j)⟫ := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      adjugate_transpose_jacMatrix_mulVec_refShapeGrad,
      adjugate_transpose_jacMatrix_mulVec_refShapeGrad, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm]
    ring
  rw [localLaplaceStiffness_apply_eq_area_mul_inner, setIntegral_const, smul_eq_mul,
    volume_real_refTriangle2D, hdot]
  have harea : volume.real E.closedInterior = jacDet E / 2 := by
    linarith [jacDet_eq_two_mul_area_of_pos hJ]
  rw [harea]; field_simp [hJ.ne']

/-- Symmetry of the local `P^1` Laplace stiffness matrix. -/
theorem isSymm_localLaplaceStiffness (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (localLaplaceStiffness E).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, real_inner_comm]

/-- Quadratic identity `u ⬝ᵥ (K *ᵥ u) = |E| * ‖∇(∑ i, u i • φ_i)‖ ^ 2`. -/
theorem dotProduct_localLaplaceStiffness_mulVec
    (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (u : Fin 3 → ℝ) :
    u ⬝ᵥ (localLaplaceStiffness E *ᵥ u) = volume.real E.closedInterior *
      ‖FiniteElement.affineGrad (∑ i : Fin 3, u i • FiniteElement.barycentricCoord E i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (FiniteElement.affineGrad _), FiniteElement.affineGrad_sum,
    sum_inner, Finset.mul_sum]
  simp only [dotProduct, Matrix.mulVec, localLaplaceStiffness_apply_eq_area_mul_inner,
    FiniteElement.affineGrad_smul, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive semidefiniteness of `localLaplaceStiffness E`. -/
theorem posSemidef_localLaplaceStiffness (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (localLaplaceStiffness E).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_localLaplaceStiffness E)) fun u ↦ ?_
  rw [star_trivial, dotProduct_localLaplaceStiffness_mulVec]
  exact mul_nonneg (volume_real_closedInterior_pos E).le (sq_nonneg _)

/-- Local quadratic Dirichlet energy `(1 / 2) * ∑ i, ∑ j, K_{ij} * u_i * u_j` on `E`. -/
noncomputable def localDirichletEnergy (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * ∑ i : Fin 3, ∑ j : Fin 3, localLaplaceStiffness E i j * u i * u j

theorem localDirichletEnergy_def (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Fin 3 → ℝ) : localDirichletEnergy E u =
      (1 / 2) * ∑ i : Fin 3, ∑ j : Fin 3, localLaplaceStiffness E i j * u i * u j := rfl

/-- Vector-matrix quadratic expression `(1 / 2) * (u ⬝ᵥ (K *ᵥ u))` for `localDirichletEnergy`. -/
theorem localDirichletEnergy_eq_half_dotProduct
    (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (u : Fin 3 → ℝ) :
    localDirichletEnergy E u = (1 / 2) * (u ⬝ᵥ (localLaplaceStiffness E *ᵥ u)) := by
  rw [localDirichletEnergy_def]; congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma gradient_affineMap_eq_affineGrad (p : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : gradient p x = FiniteElement.affineGrad p := by
  refine HasGradientAt.gradient (hasGradientAt_iff_tendsto.mpr ?_)
  have hzero : (fun x' ↦ ‖x' - x‖⁻¹ * ‖p x' - p x - ⟪FiniteElement.affineGrad p, x' - x⟫‖) =
      fun _ ↦ (0 : ℝ) := by
    ext x'; rw [FiniteElement.inner_affineGrad_sub, sub_self, norm_zero, mul_zero]
  rw [hzero]; exact tendsto_const_nhds

/-- Continuum gradient integral identity `(1 / 2) * ∫_E ‖∇u_h‖^2` for `localDirichletEnergy`. -/
theorem localDirichletEnergy_eq_setIntegral_norm_gradient_sq
    (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (u : Fin 3 → ℝ) :
    localDirichletEnergy E u = (1 / 2) * ∫ x in E.closedInterior,
      ‖gradient (⇑(∑ i : Fin 3, u i • FiniteElement.barycentricCoord E i)) x‖ ^ 2 := by
  rw [localDirichletEnergy_eq_half_dotProduct, dotProduct_localLaplaceStiffness_mulVec]
  simp_rw [gradient_affineMap_eq_affineGrad]; simp [smul_eq_mul]

/-- `localDirichletEnergy E` and `localLaplaceStiffness E` have kernel `span {![1, 1, 1]}`. -/
theorem localDirichletEnergy_and_stiffness_ker_iff
    (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (u : Fin 3 → ℝ) :
    (localDirichletEnergy E u = 0 ↔ u ∈ Submodule.span ℝ ({![1, 1, 1]} : Set (Fin 3 → ℝ))) ∧
    (localLaplaceStiffness E *ᵥ u = 0 ↔
      u ∈ Submodule.span ℝ ({![1, 1, 1]} : Set (Fin 3 → ℝ))) := by
  have heval (j : Fin 3) :
      (∑ i : Fin 3, u i • FiniteElement.barycentricCoord E i) (E.points j) = u j := by
    rw [Fin.sum_univ_three]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      FiniteElement.barycentricCoord_apply_vertex]
    fin_cases j <;> simp
  have henergy : localDirichletEnergy E u = 0 ↔
      u ∈ Submodule.span ℝ ({![1, 1, 1]} : Set (Fin 3 → ℝ)) := by
    rw [localDirichletEnergy_eq_half_dotProduct, dotProduct_localLaplaceStiffness_mulVec,
      mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_eq_zero,
      or_iff_right (volume_real_closedInterior_pos E).ne', sq_eq_zero_iff, norm_eq_zero,
      Submodule.mem_span_singleton]
    refine ⟨fun hg ↦ ⟨u 0, ?_⟩, ?_⟩
    · have hj (j : Fin 3) : u j = u 0 := by
        have hsub := FiniteElement.inner_affineGrad_sub
          (∑ i : Fin 3, u i • FiniteElement.barycentricCoord E i) (E.points 0) (E.points j)
        rw [hg, inner_zero_left, heval, heval] at hsub; linarith
      ext j; rw [hj j]; fin_cases j <;> simp
    · rintro ⟨c, rfl⟩
      have hconst : ∑ i : Fin 3, (c • (![1, 1, 1] : Fin 3 → ℝ)) i •
          FiniteElement.barycentricCoord E i =
          c • ∑ i : Fin 3, FiniteElement.barycentricCoord E i := by
        ext x; simp [Fin.sum_univ_three]
      rw [hconst, FiniteElement.affineGrad_smul, FiniteElement.affineGrad_sum,
        FiniteElement.sum_affineGrad_barycentricCoord, smul_zero]
  refine ⟨henergy, ?_⟩; rw [← henergy]
  refine ⟨fun h ↦ by rw [localDirichletEnergy_eq_half_dotProduct, h, dotProduct_zero, mul_zero],
    fun h ↦ ?_⟩
  rw [localDirichletEnergy_eq_half_dotProduct, mul_eq_zero,
    or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0), dotProduct_localLaplaceStiffness_mulVec,
    mul_eq_zero, or_iff_right (volume_real_closedInterior_pos E).ne', sq_eq_zero_iff,
    norm_eq_zero] at h
  ext i
  simp only [Matrix.mulVec, dotProduct, localLaplaceStiffness_apply_eq_area_mul_inner,
    Pi.zero_apply]
  have hrow : ∑ x : Fin 3, volume.real E.closedInterior *
      ⟪FiniteElement.affineGrad (FiniteElement.barycentricCoord E i),
        FiniteElement.affineGrad (FiniteElement.barycentricCoord E x)⟫ * u x =
      volume.real E.closedInterior *
        ⟪FiniteElement.affineGrad (FiniteElement.barycentricCoord E i),
          FiniteElement.affineGrad (∑ x : Fin 3, u x • FiniteElement.barycentricCoord E x)⟫ := by
    rw [FiniteElement.affineGrad_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [FiniteElement.affineGrad_smul, real_inner_smul_right]; ring
  rw [hrow, h, inner_zero_right, mul_zero]

/-! ### 2. Tempered Local Stiffness Matrix and Effective Diffusion -/

/-- Tempered `P^1` stiffness matrix defined for any planar vertex triple `P` (including collinear
zero-area triples when `0 < Jmin`) via the reference-element adjugate integral. -/
noncomputable def temperedVertexStiffness (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) (Jmin : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ∫ _ξ in FiniteElement.refTriangle2D.closedInterior,
    (1 / max (vertexJacDet P) Jmin) * dotProduct (refShapeGrad i)
      (((vertexJacMatrix P).adjugate * (vertexJacMatrix P).adjugateᵀ) *ᵥ refShapeGrad j)

theorem temperedVertexStiffness_def (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) (Jmin : ℝ) :
    temperedVertexStiffness P Jmin = Matrix.of fun i j ↦
      ∫ _ξ in FiniteElement.refTriangle2D.closedInterior,
        (1 / max (vertexJacDet P) Jmin) * dotProduct (refShapeGrad i)
          (((vertexJacMatrix P).adjugate * (vertexJacMatrix P).adjugateᵀ) *ᵥ
            refShapeGrad j) := rfl

/-- Closed-form evaluation of `temperedVertexStiffness P Jmin i j` using `|Ê| = 1 / 2`. -/
theorem temperedVertexStiffness_apply_eq_half_div_max (P : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (Jmin : ℝ) (i j : Fin 3) :
    temperedVertexStiffness P Jmin i j = (1 / (2 * max (vertexJacDet P) Jmin)) *
      dotProduct ((vertexJacMatrix P).adjugateᵀ *ᵥ refShapeGrad i)
        ((vertexJacMatrix P).adjugateᵀ *ᵥ refShapeGrad j) := by
  rw [temperedVertexStiffness_def, Matrix.of_apply, setIntegral_const, smul_eq_mul,
    volume_real_refTriangle2D, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  ring

/-- Symmetry and positive semidefiniteness of `temperedVertexStiffness P Jmin` for any vertex
triple `P` (including zero-area `J = 0` triples) whenever `0 < Jmin`. -/
theorem posSemidef_temperedVertexStiffness_of_pos (P : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {Jmin : ℝ} (hJmin : 0 < Jmin) :
    (temperedVertexStiffness P Jmin).IsSymm ∧ (temperedVertexStiffness P Jmin).PosSemidef := by
  have hsym : (temperedVertexStiffness P Jmin).IsSymm := by
    ext i j; simp [Matrix.transpose_apply, temperedVertexStiffness_apply_eq_half_div_max,
      dotProduct_comm]
  refine ⟨hsym, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun u ↦ ?_⟩
  rw [star_trivial]
  have hmax : 0 < max (vertexJacDet P) Jmin := lt_of_lt_of_le hJmin (le_max_right _ _)
  let w : Fin 2 → ℝ := ∑ i : Fin 3, u i • ((vertexJacMatrix P).adjugateᵀ *ᵥ refShapeGrad i)
  have hq : u ⬝ᵥ (temperedVertexStiffness P Jmin *ᵥ u) =
      (1 / (2 * max (vertexJacDet P) Jmin)) * dotProduct w w := by
    simp only [w, dotProduct, Matrix.mulVec, temperedVertexStiffness_apply_eq_half_div_max,
      Fin.sum_univ_three, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hw : 0 ≤ dotProduct w w := by
    simp only [dotProduct, Fin.sum_univ_two]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  rw [hq]; exact mul_nonneg (by positivity) hw

/-- Tempered local `P^1` stiffness matrix on `E` with Jacobian floor `Jmin`. -/
noncomputable def temperedLocalStiffness (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (Jmin : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ∫ _ξ in FiniteElement.refTriangle2D.closedInterior,
    (1 / max (jacDet E) Jmin) * dotProduct (refShapeGrad i)
      (((jacMatrix E).adjugate * (jacMatrix E).adjugateᵀ) *ᵥ refShapeGrad j)

theorem temperedLocalStiffness_def (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (Jmin : ℝ) :
    temperedLocalStiffness E Jmin = Matrix.of fun i j ↦
      ∫ _ξ in FiniteElement.refTriangle2D.closedInterior,
        (1 / max (jacDet E) Jmin) * dotProduct (refShapeGrad i)
          (((jacMatrix E).adjugate * (jacMatrix E).adjugateᵀ) *ᵥ refShapeGrad j) := rfl

/-- Exact agreement between `temperedLocalStiffness E` and `temperedVertexStiffness E.points`. -/
theorem temperedLocalStiffness_eq_temperedVertexStiffness
    (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (Jmin : ℝ) :
    temperedLocalStiffness E Jmin = temperedVertexStiffness E.points Jmin := rfl

/-- Elementwise effective diffusion factor `d = J / max J Jmin`. -/
noncomputable def effectiveDiffusion (J Jmin : ℝ) : ℝ := J / max J Jmin

theorem effectiveDiffusion_def (J Jmin : ℝ) : effectiveDiffusion J Jmin = J / max J Jmin := rfl

/-- Exact scaling relation `(J / max J Jmin) • K`, bounds `0 < d ≤ 1`, and tempered regime
`J ≤ Jmin` vs. untempered regime `Jmin ≤ J`. -/
theorem temperedLocalStiffness_eq_smul_localLaplaceStiffness
    {E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hJ : 0 < jacDet E) (Jmin : ℝ) :
    temperedLocalStiffness E Jmin = (jacDet E / max (jacDet E) Jmin) • localLaplaceStiffness E ∧
    0 < effectiveDiffusion (jacDet E) Jmin ∧
    effectiveDiffusion (jacDet E) Jmin ≤ 1 ∧
    (jacDet E ≤ Jmin →
      temperedLocalStiffness E Jmin = (jacDet E / Jmin) • localLaplaceStiffness E) ∧
    (Jmin ≤ jacDet E → temperedLocalStiffness E Jmin = localLaplaceStiffness E) := by
  have hmax : 0 < max (jacDet E) Jmin := lt_of_lt_of_le hJ (le_max_left _ _)
  have hscale : temperedLocalStiffness E Jmin =
      (jacDet E / max (jacDet E) Jmin) • localLaplaceStiffness E := by
    ext i j
    rw [temperedLocalStiffness_def, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      localLaplaceStiffness_eq_refIntegral_of_pos hJ, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul]
    field_simp [hJ.ne', hmax.ne']
  refine ⟨hscale, div_pos hJ hmax, (div_le_one hmax).mpr (le_max_left _ _),
    fun hle ↦ by rw [hscale, max_eq_right hle],
    fun hge ↦ by rw [hscale, max_eq_left hge, div_self hJ.ne', one_smul]⟩

/-! ### 3. Advection Jacobian Cancellation vs. SUPG Stabilization Tempering -/

/-- Exact integral `(1 / 3) * |E|` of each barycentric coordinate over `E`, and `1 / 6` over
`refTriangle2D`. -/
theorem setIntegral_barycentricCoord_closedInterior
    (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    ∫ x in E.closedInterior, FiniteElement.barycentricCoord E i x =
      (1 / 3) * volume.real E.closedInterior ∧
    ∫ ξ in FiniteElement.refTriangle2D.closedInterior,
      FiniteElement.barycentricCoord FiniteElement.refTriangle2D i ξ = 1 / 6 := by
  have hgen (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
      ∫ x in T.closedInterior, FiniteElement.barycentricCoord T i x =
        (1 / 3) * volume.real T.closedInterior := by
    let bary := FiniteElement.barycentricCoord T i
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := bary.linear.toContinuousLinearMap
    have hbary_eq : (bary : EuclideanSpace ℝ (Fin 2) → ℝ) = fun y ↦ L y + bary 0 := by
      ext y; simpa [L, vadd_eq_add] using bary.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) y
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ bary x • (x - T.points i)
    have hcd : ContDiff ℝ 1 bary := by rw [hbary_eq]; exact L.contDiff.add contDiff_const
    have hΦ : ContDiff ℝ 1 Φ := hcd.smul (contDiff_id.sub contDiff_const)
    have hgg := FiniteElement.setIntegral_simplex_closedInterior_trace_fderiv T hΦ
    have htr (x : EuclideanSpace ℝ (Fin 2)) :
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
          (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
          3 * bary x - 1 := by
      let b := EuclideanSpace.basisFun (Fin 2) ℝ
      have hd_bary : HasFDerivAt bary L x := by
        rw [hbary_eq]; exact L.hasFDerivAt.add_const (bary 0)
      have hdΦ : HasFDerivAt Φ
          (bary x • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
            L.smulRight (x - T.points i)) x :=
        hd_bary.smul ((hasFDerivAt_id x).sub_const (T.points i))
      rw [hdΦ.fderiv, ContinuousLinearMap.toLinearMap_add, map_add]
      have htr1 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
          ((bary x • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap) =
          2 * bary x := by
        change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (bary x • LinearMap.id) = 2 * bary x
        rw [map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul]; ring
      have htr2 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
          ((L.smulRight (x - T.points i)).toLinearMap) = bary x - 1 := by
        rw [LinearMap.trace_eq_sum_inner _ b]
        simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
          inner_smul_right]
        have hsum : ∑ k : Fin 2, L (b k) * ⟪b k, x - T.points i⟫ = L (x - T.points i) := by
          conv_rhs => rw [← b.sum_repr' (x - T.points i), map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [real_inner_comm (x - T.points i), map_smul, smul_eq_mul, mul_comm]
        rw [hsum]
        have hsub := FiniteElement.inner_affineGrad_sub bary (T.points i) x
        rw [FiniteElement.inner_affineGrad, FiniteElement.barycentricCoord_apply_vertex] at hsub
        simpa [L] using hsub
      rw [htr1, htr2]; ring
    simp_rw [htr] at hgg
    have hrhs : ∑ j : Fin 3, ∫ x in FiniteElement.simplexFace T j,
        ⟪Φ x, FiniteElement.simplexOutwardNormal T j⟫ ∂μHE[2 - 1] = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hz : ∫ x in FiniteElement.simplexFace T j,
          ⟪Φ x, FiniteElement.simplexOutwardNormal T j⟫ ∂μHE[2 - 1] =
          ∫ _x in FiniteElement.simplexFace T j, (0 : ℝ) ∂μHE[2 - 1] := by
        refine setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace T j) fun x hx ↦ ?_
        dsimp only [Φ]
        rw [real_inner_smul_left,
          FiniteElement.inner_sub_vertex_simplexOutwardNormal_of_mem_simplexFace T i j hx]
        by_cases hij : i = j
        · subst hij; rw [hx.2, zero_mul]
        · simp [hij]
      rw [hz, integral_zero]
    rw [hrhs] at hgg
    have hint_bary : IntegrableOn bary T.closedInterior volume :=
      hcd.continuous.continuousOn.integrableOn_compact (FiniteElement.isCompact_closedInterior T)
    have hint_1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))
        T.closedInterior volume :=
      continuousOn_const.integrableOn_compact (FiniteElement.isCompact_closedInterior T)
    rw [integral_sub (hint_bary.const_mul 3) hint_1, integral_const_mul, setIntegral_const,
      smul_eq_mul, mul_one] at hgg
    linarith
  exact ⟨hgen E, by rw [hgen FiniteElement.refTriangle2D, volume_real_refTriangle2D]; norm_num⟩

/-- Local pure-advection matrix with `(i, j)`-entry `∫_E (v · ∇φ_j) * φ_i(x) dx`. -/
noncomputable def localAdvectionMatrix (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ∫ x in E.closedInterior,
    ⟪v, FiniteElement.affineGrad (FiniteElement.barycentricCoord E j)⟫ *
      FiniteElement.barycentricCoord E i x

theorem localAdvectionMatrix_def (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : localAdvectionMatrix E v = Matrix.of fun i j ↦
      ∫ x in E.closedInterior,
        ⟪v, FiniteElement.affineGrad (FiniteElement.barycentricCoord E j)⟫ *
          FiniteElement.barycentricCoord E i x := rfl

/-- Polynomial pure-advection matrix defined for any planar vertex triple `P` (including `J = 0`),
free of any `1 / J` division. -/
noncomputable def vertexAdvectionMatrix (P : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun _i j ↦
    (1 / 6) * dotProduct v.ofLp ((vertexJacMatrix P).adjugateᵀ *ᵥ refShapeGrad j)

theorem vertexAdvectionMatrix_def (P : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) : vertexAdvectionMatrix P v = Matrix.of fun _i j ↦
      (1 / 6) * dotProduct v.ofLp ((vertexJacMatrix P).adjugateᵀ *ᵥ refShapeGrad j) := rfl

/-- Exact advection Jacobian cancellation: `(1 / jacDet E)` in `∇φ_j` and `jacDet E` in `dx`
cancel on `refTriangle2D`, yielding `(1 / 6) * v ⬝ᵥ (adj(J)ᵀ *ᵥ ∇̂φ_j)` with no `1 / J`. -/
theorem localAdvectionMatrix_apply_eq_sixth_of_pos
    {E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hJ : 0 < jacDet E)
    (v : EuclideanSpace ℝ (Fin 2)) (i j : Fin 3) :
    localAdvectionMatrix E v i j =
      ∫ ξ in FiniteElement.refTriangle2D.closedInterior,
        dotProduct v.ofLp ((jacMatrix E).adjugateᵀ *ᵥ refShapeGrad j) *
          FiniteElement.barycentricCoord FiniteElement.refTriangle2D i ξ ∧
    localAdvectionMatrix E v i j =
      (1 / 6) * dotProduct v.ofLp ((jacMatrix E).adjugateᵀ *ᵥ refShapeGrad j) ∧
    localAdvectionMatrix E v = vertexAdvectionMatrix E.points v := by
  have hvgrad (k : Fin 3) :
      jacDet E * ⟪v, FiniteElement.affineGrad (FiniteElement.barycentricCoord E k)⟫ =
      dotProduct v.ofLp ((jacMatrix E).adjugateᵀ *ᵥ refShapeGrad k) := by
    rw [adjugate_transpose_jacMatrix_mulVec_refShapeGrad, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hval (i' j' : Fin 3) : localAdvectionMatrix E v i' j' =
      (1 / 6) * dotProduct v.ofLp ((jacMatrix E).adjugateᵀ *ᵥ refShapeGrad j') := by
    rw [localAdvectionMatrix_def, Matrix.of_apply, integral_const_mul,
      (setIntegral_barycentricCoord_closedInterior E i').1]
    have harea : volume.real E.closedInterior = jacDet E / 2 := by
      linarith [jacDet_eq_two_mul_area_of_pos hJ]
    rw [harea, ← hvgrad j']; ring
  refine ⟨?_, hval i j, Matrix.ext fun i' j' ↦ by rw [hval i' j', vertexAdvectionMatrix_def]; rfl⟩
  rw [hval i j, integral_const_mul, (setIntegral_barycentricCoord_closedInterior E i).2]; ring

/-- Local SUPG stabilization matrix `τ * ∫_E (v · ∇φ_j) * (v · ∇φ_i) dx`. -/
noncomputable def localSUPGMatrix (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ τ * ∫ _x in E.closedInterior,
    ⟪v, FiniteElement.affineGrad (FiniteElement.barycentricCoord E j)⟫ *
      ⟪v, FiniteElement.affineGrad (FiniteElement.barycentricCoord E i)⟫

theorem localSUPGMatrix_def (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : localSUPGMatrix E v τ = Matrix.of fun i j ↦
      τ * ∫ _x in E.closedInterior,
        ⟪v, FiniteElement.affineGrad (FiniteElement.barycentricCoord E j)⟫ *
          ⟪v, FiniteElement.affineGrad (FiniteElement.barycentricCoord E i)⟫ := rfl

/-- Tempered local SUPG matrix on `E`, replacing `1 / J` by `1 / max J Jmin`. -/
noncomputable def temperedLocalSUPGMatrix (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) (τ Jmin : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ τ * ∫ _ξ in FiniteElement.refTriangle2D.closedInterior,
    (1 / max (jacDet E) Jmin) * dotProduct v.ofLp ((jacMatrix E).adjugateᵀ *ᵥ refShapeGrad j) *
      dotProduct v.ofLp ((jacMatrix E).adjugateᵀ *ᵥ refShapeGrad i)

theorem temperedLocalSUPGMatrix_def (E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) (τ Jmin : ℝ) : temperedLocalSUPGMatrix E v τ Jmin =
      Matrix.of fun i j ↦ τ * ∫ _ξ in FiniteElement.refTriangle2D.closedInterior,
        (1 / max (jacDet E) Jmin) *
          dotProduct v.ofLp ((jacMatrix E).adjugateᵀ *ᵥ refShapeGrad j) *
            dotProduct v.ofLp ((jacMatrix E).adjugateᵀ *ᵥ refShapeGrad i) := rfl

/-- Unlike advection, `localSUPGMatrix` carries `1 / jacDet E` on `refTriangle2D` and scales by
`jacDet E / max (jacDet E) Jmin` under tempering. -/
theorem localSUPGMatrix_refIntegral_and_tempering
    {E : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hJ : 0 < jacDet E)
    (v : EuclideanSpace ℝ (Fin 2)) (τ Jmin : ℝ) (i j : Fin 3) :
    localSUPGMatrix E v τ i j = τ * ∫ _ξ in FiniteElement.refTriangle2D.closedInterior,
      (1 / jacDet E) * dotProduct v.ofLp ((jacMatrix E).adjugateᵀ *ᵥ refShapeGrad j) *
        dotProduct v.ofLp ((jacMatrix E).adjugateᵀ *ᵥ refShapeGrad i) ∧
    temperedLocalSUPGMatrix E v τ Jmin =
      (jacDet E / max (jacDet E) Jmin) • localSUPGMatrix E v τ := by
  have hv (k : Fin 3) : dotProduct v.ofLp ((jacMatrix E).adjugateᵀ *ᵥ refShapeGrad k) =
      jacDet E * ⟪v, FiniteElement.affineGrad (FiniteElement.barycentricCoord E k)⟫ := by
    rw [adjugate_transpose_jacMatrix_mulVec_refShapeGrad, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have href (i' j' : Fin 3) :
      localSUPGMatrix E v τ i' j' = τ * ∫ _ξ in FiniteElement.refTriangle2D.closedInterior,
        (1 / jacDet E) * dotProduct v.ofLp ((jacMatrix E).adjugateᵀ *ᵥ refShapeGrad j') *
          dotProduct v.ofLp ((jacMatrix E).adjugateᵀ *ᵥ refShapeGrad i') := by
    rw [localSUPGMatrix_def, Matrix.of_apply, setIntegral_const, setIntegral_const, smul_eq_mul,
      smul_eq_mul, volume_real_refTriangle2D, hv i', hv j']
    have harea : volume.real E.closedInterior = jacDet E / 2 := by
      linarith [jacDet_eq_two_mul_area_of_pos hJ]
    rw [harea]; field_simp [hJ.ne']
  have hmax : max (jacDet E) Jmin ≠ 0 := (lt_of_lt_of_le hJ (le_max_left _ _)).ne'
  refine ⟨href i j, Matrix.ext fun i' j' ↦ ?_⟩
  rw [temperedLocalSUPGMatrix_def, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, href i' j',
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  field_simp [hJ.ne', hmax]

end Papers.arxiv_2411_17564
