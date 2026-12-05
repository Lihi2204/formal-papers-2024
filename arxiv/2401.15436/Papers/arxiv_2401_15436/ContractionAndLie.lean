/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Ptackova, Luiz Velho, "A simple and
   complete discrete exterior calculus on general polygonal meshes", arXiv:2401.15436,
   https://arxiv.org/abs/2401.15436, DOI: https://doi.org/10.1016/j.cagd.2021.102002. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15436.HodgeStar

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Contraction Operator, Discrete Lie Derivative, and Leibniz Rules

Primal-to-primal discrete flat operator `discreteFlat` (`eq:flatOperator`), discrete contraction
operators `contract1`, `contract2` (`eq:contraction`) and `1`-form variants `contract1ByForm`,
`contract2ByForm`, discrete Lie derivatives `lieDeriv0`, `lieDeriv1`, `lieDeriv2`
(`eq:discreteLie`), planar exactness, conditional Leibniz rules for closed $0$-forms, and concrete
Leibniz counterexamples on `unitSquareMesh`, inside `namespace Papers.arxiv_2401_15436`.

## Main declarations

* `discreteFlat`, `discreteFlat_eq_discretize1`, `discreteFlat_planarLift_const`.
* `contract1ByForm`, `contract2ByForm`, `contract1`, `contract2`,
  `contract1_discretize1_planarCovector`, `contract2_faceArea_const`.
* `lieDeriv0ByForm`, `lieDeriv1ByForm`, `lieDeriv2ByForm`, `lieDeriv0`, `lieDeriv1`, `lieDeriv2`,
  `lieDeriv0_planarAffine`, `lieDeriv1_discretize1_planarCovector`, `lieDeriv2_faceArea_const`.
* Conditional Leibniz rules (`*_of_d0_eq_zero`) and `unitSquareMesh` counterexamples
  (`not_leibniz_*_unitSquareMesh`).

## Source correspondence

* Sections `subsec:ContractionOperator` (`eq:contraction`, `eq:flatOperator`) and
  `subsec:LieDerivative` (`eq:discreteLie`) of Ptáčková--Velho, `arXiv:2401.15436v1`.
-/

public section

noncomputable section

open scoped EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2401_15436

/-! ### 1. Discrete flat operator (`eq:flatOperator`) -/

section DiscreteFlat

variable (M : PolygonalMesh)

/-- Discrete musical flat operator `X ↦ X♭` integrating `⟨e', X⟩` along each oriented geometric
edge `e` of `M` (`eq:flatOperator`). -/
def discreteFlat (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Cochain1 M :=
  fun e ↦ ∫ t in (0 : ℝ)..1,
    ⟪M.edgeVec e, X (M.pos (M.surface.graph.src (M.edgeDart e)) + t • M.edgeVec e)⟫

theorem discreteFlat_def (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    discreteFlat M X = fun e ↦ ∫ t in (0 : ℝ)..1,
      ⟪M.edgeVec e, X (M.pos (M.surface.graph.src (M.edgeDart e)) + t • M.edgeVec e)⟫ := (rfl)

@[simp] theorem discreteFlat_apply (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (e : M.E) :
    discreteFlat M X e = ∫ t in (0 : ℝ)..1,
      ⟪M.edgeVec e, X (M.pos (M.surface.graph.src (M.edgeDart e)) + t • M.edgeVec e)⟫ := (rfl)

/-- `discreteFlat M X` agrees with continuous `1`-form discretization of `p ↦ innerSL ℝ (X p)`. -/
theorem discreteFlat_eq_discretize1
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    discreteFlat M X = discretize1 M (fun p ↦ innerSL ℝ (X p)) := by
  ext e; rw [discreteFlat_apply, discretize1_apply]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [innerSL_apply_apply, real_inner_comm]

@[simp] theorem discreteFlat_zero : discreteFlat M 0 = 0 := by
  ext e
  simp only [discreteFlat_apply, Pi.zero_apply, inner_zero_right, intervalIntegral.integral_zero]

theorem discreteFlat_add {X Y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hX : Continuous X) (hY : Continuous Y) :
    discreteFlat M (X + Y) = discreteFlat M X + discreteFlat M Y := by
  ext e; simp only [discreteFlat_apply, Pi.add_apply, inner_add_right]
  refine intervalIntegral.integral_add ?_ ?_
  · exact (continuous_const.inner (hX.comp
      (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable 0 1
  · exact (continuous_const.inner (hY.comp
      (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable 0 1

@[simp] theorem discreteFlat_smul (c : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    discreteFlat M (c • X) = c • discreteFlat M X := by
  ext e; simp only [discreteFlat_apply, Pi.smul_apply, inner_smul_right, smul_eq_mul]
  exact intervalIntegral.integral_smul c _

@[simp] theorem discreteFlat_const (v : EuclideanSpace ℝ (Fin 3)) :
    discreteFlat M (fun _ ↦ v) = fun e ↦ ⟪M.edgeVec e, v⟫ := by
  ext e; simp only [discreteFlat_apply, intervalIntegral.integral_const, sub_zero, one_smul]

theorem discreteFlat_planarLift_const (x : EuclideanSpace ℝ (Fin 2)) :
    discreteFlat M (fun _ ↦ planarLift x) = discretize1 M (fun _ ↦ planarCovector x) := by
  ext e; rw [discreteFlat_const, discretize1_const, planarCovector_apply, real_inner_comm]

end DiscreteFlat

/-! ### 2. Discrete contraction operator (`eq:contraction`) -/

section Contraction

variable (M : PolygonalMesh)

/-- Discrete contraction on `1`-forms parameterized by `η : Cochain1 M`,
`i_η α = -⋆₂(⋆₁ α ∧ η)` (`eq:contraction`, `k = 1`). -/
def contract1ByForm (η : Cochain1 M) : Cochain1 M →ₗ[ℝ] Cochain0 M where
  toFun α := -hodgeStar2 M (wedge11 M (hodgeStar1 M α) η)
  map_add' α₁ α₂ := by simp only [map_add, LinearMap.add_apply, neg_add]
  map_smul' c α := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_neg]

@[simp] theorem contract1ByForm_apply (η α : Cochain1 M) :
    contract1ByForm M η α = -hodgeStar2 M (wedge11 M (hodgeStar1 M α) η) := (rfl)

/-- Discrete contraction on `2`-forms parameterized by `η : Cochain1 M`,
`i_η ω = ⋆₁(⋆₂ ω ∧ η)` (`eq:contraction`, `k = 2`). -/
def contract2ByForm (η : Cochain1 M) : Cochain2 M →ₗ[ℝ] Cochain1 M where
  toFun ω := hodgeStar1 M (wedge01 M (hodgeStar2 M ω) η)
  map_add' ω₁ ω₂ := by simp only [map_add, LinearMap.add_apply]
  map_smul' c ω := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

@[simp] theorem contract2ByForm_apply (η : Cochain1 M) (ω : Cochain2 M) :
    contract2ByForm M η ω = hodgeStar1 M (wedge01 M (hodgeStar2 M ω) η) := (rfl)

@[simp] theorem contract1ByForm_zero : contract1ByForm M 0 = 0 := by
  ext α v; rw [contract1ByForm_apply, map_zero, map_zero, neg_zero]; rfl

theorem contract1ByForm_add (η₁ η₂ : Cochain1 M) :
    contract1ByForm M (η₁ + η₂) = contract1ByForm M η₁ + contract1ByForm M η₂ := by
  ext α v; simp only [contract1ByForm_apply, map_add, LinearMap.add_apply, Pi.add_apply, neg_add]

theorem contract1ByForm_smul (c : ℝ) (η : Cochain1 M) :
    contract1ByForm M (c • η) = c • contract1ByForm M η := by
  ext α v; simp only [contract1ByForm_apply, map_smul, LinearMap.smul_apply, Pi.smul_apply,
    Pi.neg_apply, smul_eq_mul, mul_neg]

@[simp] theorem contract2ByForm_zero : contract2ByForm M 0 = 0 := by
  ext ω e; rw [contract2ByForm_apply, map_zero, map_zero]; rfl

theorem contract2ByForm_add (η₁ η₂ : Cochain1 M) :
    contract2ByForm M (η₁ + η₂) = contract2ByForm M η₁ + contract2ByForm M η₂ := by
  ext ω e; simp only [contract2ByForm_apply, map_add, LinearMap.add_apply, Pi.add_apply]

theorem contract2ByForm_smul (c : ℝ) (η : Cochain1 M) :
    contract2ByForm M (c • η) = c • contract2ByForm M η := by
  ext ω e; simp only [contract2ByForm_apply, map_smul, LinearMap.smul_apply, Pi.smul_apply]

/-- Discrete contraction on `1`-forms along `X`, `i_X α = -⋆₂(⋆₁ α ∧ X♭)` (`eq:contraction`). -/
def contract1 (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    Cochain1 M →ₗ[ℝ] Cochain0 M :=
  contract1ByForm M (discreteFlat M X)

theorem contract1_def (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    contract1 M X = contract1ByForm M (discreteFlat M X) := (rfl)

@[simp] theorem contract1_apply (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (α : Cochain1 M) :
    contract1 M X α = -hodgeStar2 M (wedge11 M (hodgeStar1 M α) (discreteFlat M X)) := (rfl)

/-- Discrete contraction on `2`-forms along `X`, `i_X ω = ⋆₁(⋆₂ ω ∧ X♭)` (`eq:contraction`). -/
def contract2 (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    Cochain2 M →ₗ[ℝ] Cochain1 M :=
  contract2ByForm M (discreteFlat M X)

theorem contract2_def (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    contract2 M X = contract2ByForm M (discreteFlat M X) := (rfl)

@[simp] theorem contract2_apply (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ω : Cochain2 M) :
    contract2 M X ω = hodgeStar1 M (wedge01 M (hodgeStar2 M ω) (discreteFlat M X)) := (rfl)

@[simp] theorem contract1_zero_field : contract1 M 0 = 0 := by
  rw [contract1_def, discreteFlat_zero, contract1ByForm_zero]

theorem contract1_add_field {X Y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hX : Continuous X) (hY : Continuous Y) :
    contract1 M (X + Y) = contract1 M X + contract1 M Y := by
  rw [contract1_def, discreteFlat_add M hX hY, contract1ByForm_add,
    ← contract1_def, ← contract1_def]

@[simp] theorem contract1_smul_field (c : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    contract1 M (c • X) = c • contract1 M X := by
  rw [contract1_def, discreteFlat_smul, contract1ByForm_smul, ← contract1_def]

@[simp] theorem contract2_zero_field : contract2 M 0 = 0 := by
  rw [contract2_def, discreteFlat_zero, contract2ByForm_zero]

theorem contract2_add_field {X Y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hX : Continuous X) (hY : Continuous Y) :
    contract2 M (X + Y) = contract2 M X + contract2 M Y := by
  rw [contract2_def, discreteFlat_add M hX hY, contract2ByForm_add,
    ← contract2_def, ← contract2_def]

@[simp] theorem contract2_smul_field (c : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    contract2 M (c • X) = c • contract2 M X := by
  rw [contract2_def, discreteFlat_smul, contract2ByForm_smul, ← contract2_def]

/-- Contraction of `c • μ` by a `1`-form `η` equals `c • ★₁ η` under positive vertex weights. -/
theorem contract2ByForm_faceArea_const (hw : M.NonzeroVertexWeights) (η : Cochain1 M) (c : ℝ) :
    contract2ByForm M η (c • M.faceArea) = c • hodgeStar1 M η := by
  have hc : (c • fun _ : M.V ↦ (1 : ℝ)) = fun _ ↦ c := by ext v; simp
  rw [contract2ByForm_apply, map_smul, hodgeStar2_faceArea M hw, hc, wedge01_const_left, map_smul]

end Contraction

section PlanarExactness

private lemma areaForm_rot90_eq_neg_inner (u x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.stdPlaneOrientation.areaForm (rot90 u) x = -⟪u, x⟫ := by
  rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, rot90_apply_zero, rot90_apply_one,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma nonzeroFaceAreas_of_planar_pos (M : PolygonalMesh)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation) :
    M.NonzeroFaceAreas :=
  (M.nonzeroFaceAreas_iff).2 fun f ↦ by
    rw [M.faceArea_planar pos2 hpos f, abs_of_pos (harea f)]; exact harea f

/-- **Planar constant `1`-form contraction exactness**: `i_x (u♭) = fun _ ↦ ⟪u, x⟫`. -/
theorem contract1_discretize1_planarCovector (M : PolygonalMesh) (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (x u : EuclideanSpace ℝ (Fin 2)) :
    contract1 M (fun _ ↦ planarLift x) (discretize1 M (fun _ ↦ planarCovector u)) =
      fun _ ↦ ⟪u, x⟫ := by
  have hw := M.nonzeroVertexWeights_of_nonzeroFaceAreas
    (nonzeroFaceAreas_of_planar_pos M pos2 hpos harea)
  rw [contract1_def, contract1ByForm_apply, discreteFlat_planarLift_const,
    hodgeStar1_discretize1_planarCovector M hE pos2 hpos harea u]
  have hwedge :
      wedge11 M (discretize1 M (fun _ ↦ planarCovector (rot90 u)))
          (discretize1 M (fun _ ↦ planarCovector x)) = (-⟪u, x⟫) • M.faceArea := by
    ext f
    rw [wedge11_discretize1_planarCovector M hE pos2 hpos (rot90 u) x f,
      areaForm_rot90_eq_neg_inner, Pi.smul_apply, smul_eq_mul,
      M.faceArea_planar pos2 hpos f, abs_of_pos (harea f), mul_comm]
  rw [hwedge, map_smul, hodgeStar2_faceArea M hw]; ext v; simp

/-- **Planar constant `2`-form contraction exactness**: `i_x (c • μ) = c • (rot90 x)♭`. -/
theorem contract2_faceArea_const (M : PolygonalMesh) (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (x : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    contract2 M (fun _ ↦ planarLift x) (c • M.faceArea) =
      c • discretize1 M (fun _ ↦ planarCovector (rot90 x)) := by
  have hw := M.nonzeroVertexWeights_of_nonzeroFaceAreas
    (nonzeroFaceAreas_of_planar_pos M pos2 hpos harea)
  rw [contract2_def, discreteFlat_planarLift_const, contract2ByForm_faceArea_const M hw,
    hodgeStar1_discretize1_planarCovector M hE pos2 hpos harea x]

end PlanarExactness

/-! ### 3. Discrete Lie derivative (`eq:discreteLie`) -/

section LieDerivative

variable (M : PolygonalMesh)

/-- Discrete Lie derivative on `0`-forms parameterized by `η`: `L_η α = i_η (d₀ α)`. -/
def lieDeriv0ByForm (η : Cochain1 M) : Cochain0 M →ₗ[ℝ] Cochain0 M :=
  (contract1ByForm M η).comp (d0 M)

/-- Discrete Lie derivative on `1`-forms parameterized by `η`:
`L_η α = i_η (d₁ α) + d₀ (i_η α)`. -/
def lieDeriv1ByForm (η : Cochain1 M) : Cochain1 M →ₗ[ℝ] Cochain1 M :=
  (contract2ByForm M η).comp (d1 M) + (d0 M).comp (contract1ByForm M η)

/-- Discrete Lie derivative on `2`-forms parameterized by `η`: `L_η ω = d₁ (i_η ω)`. -/
def lieDeriv2ByForm (η : Cochain1 M) : Cochain2 M →ₗ[ℝ] Cochain2 M :=
  (d1 M).comp (contract2ByForm M η)

@[simp] theorem lieDeriv0ByForm_apply (η : Cochain1 M) (α : Cochain0 M) :
    lieDeriv0ByForm M η α = contract1ByForm M η (d0 M α) := (rfl)

@[simp] theorem lieDeriv1ByForm_apply (η : Cochain1 M) (α : Cochain1 M) :
    lieDeriv1ByForm M η α = contract2ByForm M η (d1 M α) + d0 M (contract1ByForm M η α) := (rfl)

@[simp] theorem lieDeriv2ByForm_apply (η : Cochain1 M) (ω : Cochain2 M) :
    lieDeriv2ByForm M η ω = d1 M (contract2ByForm M η ω) := (rfl)

/-- Discrete Lie derivative on `0`-forms along `X`: `L_X α = i_X (d₀ α)` (`eq:discreteLie`). -/
def lieDeriv0 (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    Cochain0 M →ₗ[ℝ] Cochain0 M :=
  lieDeriv0ByForm M (discreteFlat M X)

/-- Discrete Lie derivative on `1`-forms along `X`:
`L_X α = i_X (d₁ α) + d₀ (i_X α)` (`eq:discreteLie`). -/
def lieDeriv1 (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    Cochain1 M →ₗ[ℝ] Cochain1 M :=
  lieDeriv1ByForm M (discreteFlat M X)

/-- Discrete Lie derivative on `2`-forms along `X`: `L_X ω = d₁ (i_X ω)` (`eq:discreteLie`). -/
def lieDeriv2 (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    Cochain2 M →ₗ[ℝ] Cochain2 M :=
  lieDeriv2ByForm M (discreteFlat M X)

theorem lieDeriv0_def (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    lieDeriv0 M X = lieDeriv0ByForm M (discreteFlat M X) := (rfl)

theorem lieDeriv1_def (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    lieDeriv1 M X = lieDeriv1ByForm M (discreteFlat M X) := (rfl)

theorem lieDeriv2_def (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    lieDeriv2 M X = lieDeriv2ByForm M (discreteFlat M X) := (rfl)

@[simp] theorem lieDeriv0_apply (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (α : Cochain0 M) : lieDeriv0 M X α = contract1 M X (d0 M α) := (rfl)

@[simp] theorem lieDeriv1_apply (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (α : Cochain1 M) :
    lieDeriv1 M X α = contract2 M X (d1 M α) + d0 M (contract1 M X α) := (rfl)

@[simp] theorem lieDeriv2_apply (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ω : Cochain2 M) : lieDeriv2 M X ω = d1 M (contract2 M X ω) := (rfl)

/-- The exterior derivative `d₀` annihilates constant `0`-forms. -/
@[simp] theorem d0_const (c : ℝ) : d0 M (fun _ ↦ c) = 0 := by ext e; simp [d0_apply]

/-- Discrete Lie derivative of a constant `0`-form vanishes (`L_X c = 0`). -/
theorem lieDeriv0_const (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (c : ℝ) : lieDeriv0 M X (fun _ ↦ c) = 0 := by
  rw [lieDeriv0_apply, d0_const, map_zero]

/-- Discrete Lie derivative of a closed `0`-form vanishes (`L_X α = 0`). -/
theorem lieDeriv0_of_d0_eq_zero (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {α : Cochain0 M} (hα : d0 M α = 0) : lieDeriv0 M X α = 0 := by
  rw [lieDeriv0_apply, hα, map_zero]

private lemma d0_inner_planar (pos2 : M.V → EuclideanSpace ℝ (Fin 2))
    (hpos : M.pos = fun v ↦ planarLift (pos2 v)) (u : EuclideanSpace ℝ (Fin 2)) (c₀ : ℝ) :
    d0 M (fun v ↦ ⟪u, pos2 v⟫ + c₀) = discretize1 M (fun _ ↦ planarCovector u) := by
  ext e; rw [d0_apply, discretize1_const, planarCovector_apply, PolygonalMesh.edgeVec_def, hpos,
    ← planarLift_sub, inner_planarLift, inner_sub_right]; ring

/-- **Planar affine `0`-form Lie derivative exactness**: `L_x(⟨u, pos2 ·⟩ + c₀) = ⟨u, x⟩`. -/
theorem lieDeriv0_planarAffine (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (x u : EuclideanSpace ℝ (Fin 2)) (c₀ : ℝ) :
    lieDeriv0 M (fun _ ↦ planarLift x) (fun v ↦ ⟪u, pos2 v⟫ + c₀) = fun _ ↦ ⟪u, x⟫ := by
  rw [lieDeriv0_apply, d0_inner_planar M pos2 hpos u c₀]
  exact contract1_discretize1_planarCovector M hE pos2 hpos harea x u

/-- **Planar constant `1`-form Lie derivative exactness**: `L_x(u♭) = 0`. -/
theorem lieDeriv1_discretize1_planarCovector (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (x u : EuclideanSpace ℝ (Fin 2)) :
    lieDeriv1 M (fun _ ↦ planarLift x) (discretize1 M (fun _ ↦ planarCovector u)) = 0 := by
  rw [lieDeriv1_apply, ← d0_inner_planar M pos2 hpos u 0, d1_d0 M hE, map_zero,
    d0_inner_planar M pos2 hpos u 0,
    contract1_discretize1_planarCovector M hE pos2 hpos harea x u, d0_const, zero_add]

/-- **Planar constant `2`-form Lie derivative exactness**: `L_x(c • μ) = 0`. -/
theorem lieDeriv2_faceArea_const (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (x : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    lieDeriv2 M (fun _ ↦ planarLift x) (c • M.faceArea) = 0 := by
  rw [lieDeriv2_apply, contract2_faceArea_const M hE pos2 hpos harea x c, map_smul,
    ← d0_inner_planar M pos2 hpos (rot90 x) 0, d1_d0 M hE, smul_zero]

end LieDerivative

/-! ### 4. Conditional Leibniz rules and concrete `unitSquareMesh` counterexamples -/

section ConditionalLeibniz

variable (M : PolygonalMesh)

private lemma eq_const_fun_of_d0_eq_zero (hE : M.HasEdgeOrientation) {α : Cochain0 M}
    (hα : d0 M α = 0) : ∃ c : ℝ, α = fun _ ↦ c := by
  obtain ⟨v₀⟩ := (M.surface.graph.connected_iff.1 M.surface.connected).1
  exact ⟨α v₀, funext fun v ↦ eq_const_of_d0_eq_zero M hE hα v₀ v⟩

/-- Conditional contraction Leibniz rule `i_X(α⁰ ∧ β¹) = α⁰ ∧ i_X β¹` when `d₀ α = 0`. -/
theorem contract1_wedge01_of_d0_eq_zero (hE : M.HasEdgeOrientation)
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {α : Cochain0 M} (hα : d0 M α = 0) (β : Cochain1 M) :
    contract1 M X (wedge01 M α β) = wedge00 M α (contract1 M X β) := by
  obtain ⟨c, rfl⟩ := eq_const_fun_of_d0_eq_zero M hE hα
  rw [wedge01_const_left, map_smul, wedge00_const_left]

/-- Conditional contraction Leibniz rule `i_X(α¹ ∧ β⁰) = (i_X α¹) ∧ β⁰` when `d₀ β = 0`. -/
theorem contract1_wedge10_of_d0_eq_zero (hE : M.HasEdgeOrientation)
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (α : Cochain1 M) {β : Cochain0 M} (hβ : d0 M β = 0) :
    contract1 M X (wedge10 M α β) = wedge00 M (contract1 M X α) β := by
  obtain ⟨c, rfl⟩ := eq_const_fun_of_d0_eq_zero M hE hβ
  rw [wedge10_const_right, map_smul, wedge00_comm, wedge00_const_left]

/-- Conditional contraction Leibniz rule `i_X(α⁰ ∧ ω²) = α⁰ ∧ i_X ω²` when `d₀ α = 0`. -/
theorem contract2_wedge02_of_d0_eq_zero (hE : M.HasEdgeOrientation)
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {α : Cochain0 M} (hα : d0 M α = 0) (ω : Cochain2 M) :
    contract2 M X (wedge02 M α ω) = wedge01 M α (contract2 M X ω) := by
  obtain ⟨c, rfl⟩ := eq_const_fun_of_d0_eq_zero M hE hα
  rw [wedge02_const_left, map_smul, wedge01_const_left]

/-- Conditional contraction Leibniz rule `i_X(ω² ∧ α⁰) = (i_X ω²) ∧ α⁰` when `d₀ α = 0`. -/
theorem contract2_wedge20_of_d0_eq_zero (hE : M.HasEdgeOrientation)
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ω : Cochain2 M) {α : Cochain0 M} (hα : d0 M α = 0) :
    contract2 M X (wedge20 M ω α) = wedge10 M (contract2 M X ω) α := by
  obtain ⟨c, rfl⟩ := eq_const_fun_of_d0_eq_zero M hE hα
  rw [wedge20_const_right, map_smul, wedge10_const_right]

/-- Conditional Lie-derivative Leibniz rule on `0 ∧ 0` forms when the left factor is closed. -/
theorem lieDeriv0_wedge00_of_d0_eq_zero_left (hE : M.HasEdgeOrientation)
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {α : Cochain0 M} (hα : d0 M α = 0) (β : Cochain0 M) :
    lieDeriv0 M X (wedge00 M α β) =
      wedge00 M (lieDeriv0 M X α) β + wedge00 M α (lieDeriv0 M X β) := by
  obtain ⟨c, hc⟩ := eq_const_fun_of_d0_eq_zero M hE hα
  rw [lieDeriv0_of_d0_eq_zero M X hα, hc, wedge00_const_left, map_smul, map_zero,
    LinearMap.zero_apply, zero_add, wedge00_const_left]

/-- Conditional Lie-derivative Leibniz rule on `0 ∧ 0` forms when the right factor is closed. -/
theorem lieDeriv0_wedge00_of_d0_eq_zero_right (hE : M.HasEdgeOrientation)
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (α : Cochain0 M) {β : Cochain0 M} (hβ : d0 M β = 0) :
    lieDeriv0 M X (wedge00 M α β) =
      wedge00 M (lieDeriv0 M X α) β + wedge00 M α (lieDeriv0 M X β) := by
  obtain ⟨c, hc⟩ := eq_const_fun_of_d0_eq_zero M hE hβ
  rw [lieDeriv0_of_d0_eq_zero M X hβ, hc, wedge00_comm, wedge00_const_left, map_smul,
    wedge00_comm M _ (fun _ ↦ c), wedge00_const_left, map_zero, add_zero]

/-- Conditional Lie-derivative Leibniz rule on `0 ∧ 1` forms when `d₀ α = 0`. -/
theorem lieDeriv1_wedge01_of_d0_eq_zero (hE : M.HasEdgeOrientation)
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {α : Cochain0 M} (hα : d0 M α = 0) (β : Cochain1 M) :
    lieDeriv1 M X (wedge01 M α β) =
      wedge01 M (lieDeriv0 M X α) β + wedge01 M α (lieDeriv1 M X β) := by
  obtain ⟨c, hc⟩ := eq_const_fun_of_d0_eq_zero M hE hα
  rw [lieDeriv0_of_d0_eq_zero M X hα, hc, wedge01_const_left, map_smul, map_zero,
    LinearMap.zero_apply, zero_add, wedge01_const_left]

/-- Conditional Lie-derivative Leibniz rule on `1 ∧ 0` forms when `d₀ β = 0`. -/
theorem lieDeriv1_wedge10_of_d0_eq_zero (hE : M.HasEdgeOrientation)
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (α : Cochain1 M) {β : Cochain0 M} (hβ : d0 M β = 0) :
    lieDeriv1 M X (wedge10 M α β) =
      wedge10 M (lieDeriv1 M X α) β + wedge10 M α (lieDeriv0 M X β) := by
  obtain ⟨c, hc⟩ := eq_const_fun_of_d0_eq_zero M hE hβ
  rw [lieDeriv0_of_d0_eq_zero M X hβ, hc, wedge10_const_right, map_smul,
    wedge10_const_right, map_zero, add_zero]

/-- Conditional Lie-derivative Leibniz rule on `0 ∧ 2` forms when `d₀ α = 0`. -/
theorem lieDeriv2_wedge02_of_d0_eq_zero (hE : M.HasEdgeOrientation)
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {α : Cochain0 M} (hα : d0 M α = 0) (ω : Cochain2 M) :
    lieDeriv2 M X (wedge02 M α ω) =
      wedge02 M (lieDeriv0 M X α) ω + wedge02 M α (lieDeriv2 M X ω) := by
  obtain ⟨c, hc⟩ := eq_const_fun_of_d0_eq_zero M hE hα
  rw [lieDeriv0_of_d0_eq_zero M X hα, hc, wedge02_const_left, map_smul, map_zero,
    LinearMap.zero_apply, zero_add, wedge02_const_left]

/-- Conditional Lie-derivative Leibniz rule on `2 ∧ 0` forms when `d₀ α = 0`. -/
theorem lieDeriv2_wedge20_of_d0_eq_zero (hE : M.HasEdgeOrientation)
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ω : Cochain2 M) {α : Cochain0 M} (hα : d0 M α = 0) :
    lieDeriv2 M X (wedge20 M ω α) =
      wedge20 M (lieDeriv2 M X ω) α + wedge20 M ω (lieDeriv0 M X α) := by
  obtain ⟨c, hc⟩ := eq_const_fun_of_d0_eq_zero M hE hα
  rw [lieDeriv0_of_d0_eq_zero M X hα, hc, wedge20_const_right, map_smul,
    wedge20_const_right, map_zero, add_zero]

end ConditionalLeibniz

section Counterexamples

private abbrev sqEdge (k : Fin 4) : unitSquareMesh.E :=
  (finGeomEdgeEquiv 4 4 (simplePolygonEnds 4)).symm k

private lemma unitSquareMesh_halfDartVec (j : Fin 4) :
    unitSquareMesh.halfDartVec 0 j =
      planarLift (Polygon.unitSquarePolygon (finRotate 4 j) - Polygon.unitSquarePolygon j) := by
  have hp : ∀ v : Fin 4, unitSquareMesh.pos v = planarLift (Polygon.unitSquarePolygon v) :=
    simplePolygonMesh_pos 4 (by decide) _
  have hs : ∀ i : Fin 4, unitSquareMesh.halfDartSrc 0 i = i :=
    simplePolygonMesh_halfDartSrc 4 (by decide) _ 0
  rw [PolygonalMesh.halfDartVec_def, PolygonalMesh.halfDartTgt_eq_halfDartSrc_finRotate,
    hp, hp, hs, hs, planarLift_sub]

private lemma unitSquareMesh_halfEval (γ : Cochain1 unitSquareMesh) (j : Fin 4) :
    halfEval unitSquareMesh γ 0 j = γ (sqEdge j) := by
  rw [halfEval_def, simplePolygonMesh_halfDart 4 (by decide) _ 0 j,
    simplePolygonMesh_dartSign_true 4 (by decide) _ j, one_mul,
    (simplePolygonMesh_toGeomEdge_eq_symm_iff 4 (by decide) _ (j, true) j).2 rfl]

private lemma d0_unitSquareMesh (α : Cochain0 unitSquareMesh) (k : Fin 4) :
    d0 unitSquareMesh α (sqEdge k) = α (finRotate 4 k) - α k := by
  rw [d0_apply, simplePolygonMesh_edgeDart_symm 4 (by decide) _ k]; rfl

private lemma wedge01_unitSquareMesh (α : Cochain0 unitSquareMesh)
    (β : Cochain1 unitSquareMesh) (k : Fin 4) :
    wedge01 unitSquareMesh α β (sqEdge k) =
      (2 : ℝ)⁻¹ * (α k + α (finRotate 4 k)) * β (sqEdge k) := by
  rw [wedge01_apply, simplePolygonMesh_edgeDart_symm 4 (by decide) _ k]; rfl

private lemma wedge10_unitSquareMesh (α : Cochain1 unitSquareMesh)
    (β : Cochain0 unitSquareMesh) (k : Fin 4) :
    wedge10 unitSquareMesh α β (sqEdge k) =
      (2 : ℝ)⁻¹ * (β k + β (finRotate 4 k)) * α (sqEdge k) := by
  rw [wedge10_apply, simplePolygonMesh_edgeDart_symm 4 (by decide) _ k]; rfl

private lemma hodgeStar2_unitSquareMesh (ω : Cochain2 unitSquareMesh) (v : unitSquareMesh.V) :
    hodgeStar2 unitSquareMesh ω v = ω 0 := by
  rw [hodgeStar2_apply_eq_sum, Fin.sum_univ_one]
  have hwt : unitSquareMesh.vertexWeight v = fvMat unitSquareMesh 0 v := by
    rw [PolygonalMesh.vertexWeight_def, finsum_eq_sum_of_fintype, Fin.sum_univ_one,
      faceArea_unitSquareMesh, one_mul]
  exact hwt ▸ inv_mul_cancel_left₀ (hwt ▸ (nonzeroVertexWeights_unitSquareMesh.pos v).ne') (ω 0)

private lemma hodgeStar1_unitSquareMesh_apply (β : Cochain1 unitSquareMesh) (k : Fin 4) :
    hodgeStar1 unitSquareMesh β (sqEdge k) =
      (2 : ℝ)⁻¹ * (β (sqEdge ((finRotate 4).symm k)) - β (sqEdge (finRotate 4 k))) := by
  have hd : unitSquareMesh.halfDart 0 k = (k, true) :=
    simplePolygonMesh_halfDart 4 (by decide) _ 0 k
  have hfi :
      unitSquareMesh.surface.graph.toGeomEdge (unitSquareMesh.halfDart 0 k) = sqEdge k := by
    rw [hd]; exact (simplePolygonMesh_toGeomEdge_eq_symm_iff 4 (by decide) _ (k, true) k).2 rfl
  have hsign : unitSquareMesh.dartSign (unitSquareMesh.halfDart 0 k) = 1 := by
    rw [hd]; exact simplePolygonMesh_dartSign_true 4 (by decide) _ k
  rw [hodgeStar1_apply_of_isBoundaryEdge_unique unitSquareMesh
      (isBoundaryEdge_simplePolygonMesh 4 (by decide) _ k) hfi β, hsign, one_mul,
    halfStar1_apply_of_sides_eq_four_at unitSquareMesh β 0 rfl k, faceArea_unitSquareMesh,
    mul_one, unitSquareMesh_halfEval, unitSquareMesh_halfEval, unitSquareMesh_halfEval,
    unitSquareMesh_halfEval]
  simp only [unitSquareMesh_halfDartVec, inner_planarLift]
  have hr : ∀ a : Fin 4, finRotate 4 a = (![1, 2, 3, 0] : Fin 4 → Fin 4) a := by decide
  have hrs : ∀ a : Fin 4, (finRotate 4).symm a = (![3, 0, 1, 2] : Fin 4 → Fin 4) a := by decide
  have hr2 : ∀ a : Fin 4, (finRotate 4 ^ 2) a = (![2, 3, 0, 1] : Fin 4 → Fin 4) a := by decide
  rw [hr, hrs, hr2]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Polygon.unitSquarePolygon_zero,
    Polygon.unitSquarePolygon_one, Polygon.unitSquarePolygon_two, Polygon.unitSquarePolygon_three,
    PiLp.inner_apply, PiLp.sub_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] <;>
    norm_num <;> ring

private lemma discreteFlat_unitSquareMesh_e1 (k : Fin 4) :
    discreteFlat unitSquareMesh (fun _ ↦ !₂[(1 : ℝ), 0, 0]) (sqEdge k) =
      (![(1 : ℝ), 0, -1, 0]) k := by
  have hx : !₂[(1 : ℝ), 0, 0] = planarLift !₂[1, 0] := by
    ext i; fin_cases i <;> simp [planarLift_def]
  rw [hx, discreteFlat_planarLift_const, discretize1_const, planarCovector_apply,
    simplePolygonMesh_edgeVec_symm 4 (by decide) _ k, ← planarLift_sub, inner_planarLift]
  fin_cases k <;> simp [PiLp.inner_apply, Fin.sum_univ_two, finRotate_apply]

private lemma contract1_unitSquareMesh_e1 (α : Cochain1 unitSquareMesh) (v : unitSquareMesh.V) :
    contract1 unitSquareMesh (fun _ ↦ !₂[(1 : ℝ), 0, 0]) α v =
      (2 : ℝ)⁻¹ * (α (sqEdge 0) - α (sqEdge 2)) := by
  rw [contract1_apply, Pi.neg_apply, hodgeStar2_unitSquareMesh,
    wedge11_apply_of_sides_eq_four unitSquareMesh _ _ 0 rfl]
  simp only [unitSquareMesh_halfEval, hodgeStar1_unitSquareMesh_apply,
    discreteFlat_unitSquareMesh_e1]
  have hrot : (finRotate 4).symm 0 = 3 ∧ finRotate 4 0 = 1 ∧ (finRotate 4).symm 1 = 0 ∧
      finRotate 4 1 = 2 ∧ (finRotate 4).symm 2 = 1 ∧ finRotate 4 2 = 3 ∧
      (finRotate 4).symm 3 = 2 ∧ finRotate 4 3 = 0 := by decide
  simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, hrot.1, hrot.2.1, hrot.2.2.1, hrot.2.2.2.1,
    hrot.2.2.2.2.1, hrot.2.2.2.2.2.1, hrot.2.2.2.2.2.2.1, hrot.2.2.2.2.2.2.2]
  norm_num; ring

private lemma contract2_unitSquareMesh_e1 (ω : Cochain2 unitSquareMesh) (k : Fin 4) :
    contract2 unitSquareMesh (fun _ ↦ !₂[(1 : ℝ), 0, 0]) ω (sqEdge k) =
      ω 0 * (![(0 : ℝ), 1, 0, -1]) k := by
  have hω : hodgeStar2 unitSquareMesh ω = fun _ ↦ ω 0 := funext (hodgeStar2_unitSquareMesh ω)
  rw [contract2_apply, hω, wedge01_const_left, map_smul, Pi.smul_apply, smul_eq_mul,
    hodgeStar1_unitSquareMesh_apply]
  simp only [discreteFlat_unitSquareMesh_e1]
  fin_cases k <;> simp [finRotate_apply] <;> norm_num

private lemma lieDeriv1_unitSquareMesh_e1 (γ : Cochain1 unitSquareMesh) (k : Fin 4) :
    lieDeriv1 unitSquareMesh (fun _ ↦ !₂[(1 : ℝ), 0, 0]) γ (sqEdge k) =
      (∑ j : Fin 4, γ (sqEdge j)) * (![(0 : ℝ), 1, 0, -1]) k := by
  rw [lieDeriv1_apply, Pi.add_apply, d0_apply, contract1_unitSquareMesh_e1,
    contract1_unitSquareMesh_e1, sub_self, add_zero, contract2_unitSquareMesh_e1,
    d1_apply_eq_sum_halfDart]
  simp_rw [← halfEval_def, unitSquareMesh_halfEval]

private lemma lieDeriv2_unitSquareMesh_e1 (ω : Cochain2 unitSquareMesh) (f : unitSquareMesh.F) :
    lieDeriv2 unitSquareMesh (fun _ ↦ !₂[(1 : ℝ), 0, 0]) ω f = 0 := by
  have hf : f = 0 := Subsingleton.elim f 0; subst hf
  rw [lieDeriv2_apply, d1_apply_eq_sum_halfDart, Fin.sum_univ_four]
  simp_rw [← halfEval_def, unitSquareMesh_halfEval, contract2_unitSquareMesh_e1]; norm_num

/-- Failure of the contraction Leibniz rule on `0 ∧ 1` forms over `unitSquareMesh`. -/
theorem not_leibniz_contract1_wedge01_unitSquareMesh :
    let X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[1, 0, 0]
    ∃ α β, contract1 unitSquareMesh X (wedge01 unitSquareMesh α β) ≠
      wedge00 unitSquareMesh α (contract1 unitSquareMesh X β) := by
  intro X
  let α : Cochain0 unitSquareMesh := ![(1 : ℝ), 0, 0, 0]
  let β : Cochain1 unitSquareMesh :=
    (![(1 : ℝ), 0, 0, 0] : Fin 4 → ℝ) ∘ finGeomEdgeEquiv 4 4 (simplePolygonEnds 4)
  refine ⟨α, β, fun h ↦ ?_⟩
  have h0 := congrFun h 0; dsimp only [X] at h0
  rw [contract1_unitSquareMesh_e1, wedge00_apply, contract1_unitSquareMesh_e1,
    wedge01_unitSquareMesh, wedge01_unitSquareMesh] at h0
  simp only [α, β, sqEdge, finRotate_apply, Function.comp_apply, Equiv.apply_symm_apply] at h0
  norm_num at h0

/-- Failure of the contraction Leibniz rule on `1 ∧ 1` forms over `unitSquareMesh`. -/
theorem not_leibniz_contract2_wedge11_unitSquareMesh :
    let X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[1, 0, 0]
    ∃ α β, contract2 unitSquareMesh X (wedge11 unitSquareMesh α β) ≠
      wedge01 unitSquareMesh (contract1 unitSquareMesh X α) β -
        wedge10 unitSquareMesh α (contract1 unitSquareMesh X β) := by
  intro X
  let α : Cochain1 unitSquareMesh :=
    (![(1 : ℝ), 0, 0, 0] : Fin 4 → ℝ) ∘ finGeomEdgeEquiv 4 4 (simplePolygonEnds 4)
  let β : Cochain1 unitSquareMesh :=
    (![(0 : ℝ), 1, 0, 0] : Fin 4 → ℝ) ∘ finGeomEdgeEquiv 4 4 (simplePolygonEnds 4)
  refine ⟨α, β, fun h ↦ ?_⟩
  have h1 := congrFun h (sqEdge 1); dsimp only [X] at h1
  rw [contract2_unitSquareMesh_e1, wedge11_apply_of_sides_eq_four unitSquareMesh _ _ 0 rfl,
    Pi.sub_apply, wedge01_unitSquareMesh, wedge10_unitSquareMesh, contract1_unitSquareMesh_e1,
    contract1_unitSquareMesh_e1] at h1
  simp only [unitSquareMesh_halfEval, sqEdge, α, β, Function.comp_apply,
    Equiv.apply_symm_apply] at h1
  norm_num at h1

/-- Failure of the Lie-derivative Leibniz rule on `0 ∧ 0` forms over `unitSquareMesh`. -/
theorem not_leibniz_lieDeriv0_wedge00_unitSquareMesh :
    let X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[1, 0, 0]
    ∃ α β, lieDeriv0 unitSquareMesh X (wedge00 unitSquareMesh α β) ≠
      wedge00 unitSquareMesh (lieDeriv0 unitSquareMesh X α) β +
        wedge00 unitSquareMesh α (lieDeriv0 unitSquareMesh X β) := by
  intro X
  let α : Cochain0 unitSquareMesh := ![(0 : ℝ), 1, 0, 0]
  refine ⟨α, α, fun h ↦ ?_⟩
  have h0 := congrFun h 0; dsimp only [X] at h0
  rw [lieDeriv0_apply, contract1_unitSquareMesh_e1, Pi.add_apply, wedge00_apply, wedge00_apply,
    lieDeriv0_apply, contract1_unitSquareMesh_e1, d0_unitSquareMesh, d0_unitSquareMesh,
    d0_unitSquareMesh, d0_unitSquareMesh] at h0
  simp only [wedge00_apply, finRotate_apply, α] at h0; norm_num at h0

/-- Failure of the Lie-derivative Leibniz rule on `0 ∧ 1` forms over `unitSquareMesh`. -/
theorem not_leibniz_lieDeriv1_wedge01_unitSquareMesh :
    let X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[1, 0, 0]
    ∃ α β, lieDeriv1 unitSquareMesh X (wedge01 unitSquareMesh α β) ≠
      wedge01 unitSquareMesh (lieDeriv0 unitSquareMesh X α) β +
        wedge01 unitSquareMesh α (lieDeriv1 unitSquareMesh X β) := by
  intro X
  let α : Cochain0 unitSquareMesh := ![(1 : ℝ), 0, 0, 0]
  let β : Cochain1 unitSquareMesh :=
    (![(0 : ℝ), 1, 0, 0] : Fin 4 → ℝ) ∘ finGeomEdgeEquiv 4 4 (simplePolygonEnds 4)
  refine ⟨α, β, fun h ↦ ?_⟩
  have h1 := congrFun h (sqEdge 1); dsimp only [X] at h1
  rw [lieDeriv1_unitSquareMesh_e1, Pi.add_apply, wedge01_unitSquareMesh, wedge01_unitSquareMesh,
    lieDeriv0_apply, contract1_unitSquareMesh_e1, contract1_unitSquareMesh_e1,
    lieDeriv1_unitSquareMesh_e1, Fin.sum_univ_four, Fin.sum_univ_four, d0_unitSquareMesh,
    d0_unitSquareMesh] at h1
  simp only [wedge01_unitSquareMesh, finRotate_apply, sqEdge, α, β, Function.comp_apply,
    Equiv.apply_symm_apply] at h1
  norm_num at h1

/-- Failure of the Lie-derivative Leibniz rule on `1 ∧ 1` forms over `unitSquareMesh`. -/
theorem not_leibniz_lieDeriv2_wedge11_unitSquareMesh :
    let X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[1, 0, 0]
    ∃ α β, lieDeriv2 unitSquareMesh X (wedge11 unitSquareMesh α β) ≠
      wedge11 unitSquareMesh (lieDeriv1 unitSquareMesh X α) β +
        wedge11 unitSquareMesh α (lieDeriv1 unitSquareMesh X β) := by
  intro X
  let α : Cochain1 unitSquareMesh :=
    (![(1 : ℝ), 0, 0, 0] : Fin 4 → ℝ) ∘ finGeomEdgeEquiv 4 4 (simplePolygonEnds 4)
  let β : Cochain1 unitSquareMesh :=
    (![(0 : ℝ), 1, 0, 0] : Fin 4 → ℝ) ∘ finGeomEdgeEquiv 4 4 (simplePolygonEnds 4)
  refine ⟨α, β, fun h ↦ ?_⟩
  have h0 := congrFun h 0; dsimp only [X] at h0
  rw [lieDeriv2_unitSquareMesh_e1, Pi.add_apply,
    wedge11_apply_of_sides_eq_four unitSquareMesh _ _ 0 rfl,
    wedge11_apply_of_sides_eq_four unitSquareMesh _ _ 0 rfl] at h0
  simp only [unitSquareMesh_halfEval, lieDeriv1_unitSquareMesh_e1, Fin.sum_univ_four,
    sqEdge, α, β, Function.comp_apply, Equiv.apply_symm_apply] at h0
  norm_num at h0

end Counterexamples

end Papers.arxiv_2401_15436
