module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man-Chung Yue, Yves Rychener, Daniel Kuhn,
   Viet Anh Nguyen, "A Geometric Unification of Distributionally Robust Covariance Estimators:
   Shrinking the Spectrum by Inflating the Ambiguity Set", arXiv:2405.20124 (v1),
   https://arxiv.org/abs/2405.20124. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ForstnerDistance
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Order.WithTop
public import Papers.arxiv_2405_20124.Core

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Structured Matrix Divergences and Scalar Generators

This module formalizes the seven structured covariance divergences and their scalar generators,
and establishes spectrality on diagonal matrices, orthogonal equivariance, scalar generator
continuity, non-negativity, and identity of indiscernibles under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_20124.DivergenceKind`,
  `Papers.arxiv_2405_20124.matrixDivDomain`,
  `Papers.arxiv_2405_20124.genDivDomain`,
  `Papers.arxiv_2405_20124.matrixDiv`,
  `Papers.arxiv_2405_20124.genDiv`:
  the seven covariance divergences on real symmetric matrices and their scalar generators.
- `Papers.arxiv_2405_20124.matrixDiv_diagonal`,
  `Papers.arxiv_2405_20124.matrixDiv_conj_orthogonal`,
  `Papers.arxiv_2405_20124.continuousOn_genDiv`:
  diagonal spectrality, orthogonal equivariance, and continuity in the first argument.
- `Papers.arxiv_2405_20124.genDiv_nonneg`,
  `Papers.arxiv_2405_20124.genDiv_eq_zero_iff`,
  `Papers.arxiv_2405_20124.matrixDiv_nonneg`,
  `Papers.arxiv_2405_20124.matrixDiv_eq_zero_iff`:
  non-negativity and identity of indiscernibles for all seven divergences.

## Source correspondence

- `Table 1`: `DivergenceKind`, `matrixDiv`.
- `Table 2`: `genDiv`.
- `Assumption 2(a, b)`: `matrixDiv_diagonal`, `matrixDiv_conj_orthogonal`,
  `continuousOn_genDiv`, `matrixDiv_nonneg`, `matrixDiv_eq_zero_iff`.
-/

public section

open Finset Filter Set Topology
open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2405_20124

/-- The seven structured matrix divergences on real symmetric covariance matrices. -/
inductive DivergenceKind
  | kl
  | wasserstein
  | fisherRao
  | inverseStein
  | symmStein
  | quadratic
  | weightedQuadratic
  deriving DecidableEq

instance : Fintype DivergenceKind where
  elems := {.kl, .wasserstein, .fisherRao, .inverseStein, .symmStein, .quadratic,
    .weightedQuadratic}
  complete k := by cases k <;> simp

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Effective matrix domain `(X, Y)` for each `DivergenceKind`. -/
@[expose] def matrixDivDomain (k : DivergenceKind) {p : ℕ} (X Y : Matrix (Fin p) (Fin p) ℝ) :
    Prop :=
  match k with
  | .kl => X.PosDef ∧ Y.PosDef
  | .wasserstein => X.PosSemidef ∧ Y.PosSemidef
  | .fisherRao => X.PosDef ∧ Y.PosDef
  | .inverseStein => X.PosDef ∧ Y.PosDef
  | .symmStein => X.PosDef ∧ Y.PosDef
  | .quadratic => X.PosSemidef ∧ Y.PosSemidef
  | .weightedQuadratic => X.PosSemidef ∧ Y.PosDef

@[simp] theorem matrixDivDomain_kl {p : ℕ} (X Y : Matrix (Fin p) (Fin p) ℝ) :
    matrixDivDomain .kl X Y ↔ X.PosDef ∧ Y.PosDef := Iff.rfl

@[simp] theorem matrixDivDomain_wasserstein {p : ℕ} (X Y : Matrix (Fin p) (Fin p) ℝ) :
    matrixDivDomain .wasserstein X Y ↔ X.PosSemidef ∧ Y.PosSemidef := Iff.rfl

@[simp] theorem matrixDivDomain_fisherRao {p : ℕ} (X Y : Matrix (Fin p) (Fin p) ℝ) :
    matrixDivDomain .fisherRao X Y ↔ X.PosDef ∧ Y.PosDef := Iff.rfl

@[simp] theorem matrixDivDomain_inverseStein {p : ℕ} (X Y : Matrix (Fin p) (Fin p) ℝ) :
    matrixDivDomain .inverseStein X Y ↔ X.PosDef ∧ Y.PosDef := Iff.rfl

@[simp] theorem matrixDivDomain_symmStein {p : ℕ} (X Y : Matrix (Fin p) (Fin p) ℝ) :
    matrixDivDomain .symmStein X Y ↔ X.PosDef ∧ Y.PosDef := Iff.rfl

@[simp] theorem matrixDivDomain_quadratic {p : ℕ} (X Y : Matrix (Fin p) (Fin p) ℝ) :
    matrixDivDomain .quadratic X Y ↔ X.PosSemidef ∧ Y.PosSemidef := Iff.rfl

@[simp] theorem matrixDivDomain_weightedQuadratic {p : ℕ} (X Y : Matrix (Fin p) (Fin p) ℝ) :
    matrixDivDomain .weightedQuadratic X Y ↔ X.PosSemidef ∧ Y.PosDef := Iff.rfl

/-- Effective scalar domain `(a, b)` for each `DivergenceKind`. -/
@[expose] def genDivDomain (k : DivergenceKind) (a b : ℝ) : Prop :=
  match k with
  | .kl => 0 < a ∧ 0 < b
  | .wasserstein => 0 ≤ a ∧ 0 ≤ b
  | .fisherRao => 0 < a ∧ 0 < b
  | .inverseStein => 0 < a ∧ 0 < b
  | .symmStein => 0 < a ∧ 0 < b
  | .quadratic => 0 ≤ a ∧ 0 ≤ b
  | .weightedQuadratic => 0 ≤ a ∧ 0 < b

@[simp] theorem genDivDomain_kl (a b : ℝ) : genDivDomain .kl a b ↔ 0 < a ∧ 0 < b := Iff.rfl

@[simp] theorem genDivDomain_wasserstein (a b : ℝ) :
    genDivDomain .wasserstein a b ↔ 0 ≤ a ∧ 0 ≤ b := Iff.rfl

@[simp] theorem genDivDomain_fisherRao (a b : ℝ) :
    genDivDomain .fisherRao a b ↔ 0 < a ∧ 0 < b := Iff.rfl

@[simp] theorem genDivDomain_inverseStein (a b : ℝ) :
    genDivDomain .inverseStein a b ↔ 0 < a ∧ 0 < b := Iff.rfl

@[simp] theorem genDivDomain_symmStein (a b : ℝ) :
    genDivDomain .symmStein a b ↔ 0 < a ∧ 0 < b := Iff.rfl

@[simp] theorem genDivDomain_quadratic (a b : ℝ) :
    genDivDomain .quadratic a b ↔ 0 ≤ a ∧ 0 ≤ b := Iff.rfl

@[simp] theorem genDivDomain_weightedQuadratic (a b : ℝ) :
    genDivDomain .weightedQuadratic a b ↔ 0 ≤ a ∧ 0 < b := Iff.rfl

/-- Extended-real matrix divergence `D(X, Y)` on `Matrix (Fin p) (Fin p) ℝ`, returning `⊤`
outside `matrixDivDomain k X Y`. -/
def matrixDiv (k : DivergenceKind) {p : ℕ} (X Y : Matrix (Fin p) (Fin p) ℝ) : WithTop ℝ :=
  match k with
  | .kl =>
      if X.PosDef ∧ Y.PosDef then
        (((1 / 2 : ℝ) * ((Y⁻¹ * X).trace - (p : ℝ) + (Real.log Y.det - Real.log X.det)) : ℝ) :
          WithTop ℝ)
      else ⊤
  | .wasserstein =>
      if X.PosSemidef ∧ Y.PosSemidef then
        ((X.trace + Y.trace - 2 * (CFC.sqrt (CFC.sqrt Y * X * CFC.sqrt Y)).trace : ℝ) :
          WithTop ℝ)
      else ⊤
  | .fisherRao =>
      if X.PosDef ∧ Y.PosDef then (Matrix.forstnerDistSq Y X : WithTop ℝ) else ⊤
  | .inverseStein =>
      if X.PosDef ∧ Y.PosDef then
        (((1 / 2 : ℝ) * ((X⁻¹ * Y).trace - (p : ℝ) + Real.log (X * Y⁻¹).det) : ℝ) : WithTop ℝ)
      else ⊤
  | .symmStein =>
      if X.PosDef ∧ Y.PosDef then
        (((1 / 2 : ℝ) * ((X * Y⁻¹ + Y * X⁻¹).trace - 2 * (p : ℝ)) : ℝ) : WithTop ℝ)
      else ⊤
  | .quadratic =>
      if X.PosSemidef ∧ Y.PosSemidef then ((((X - Y) ^ 2).trace : ℝ) : WithTop ℝ) else ⊤
  | .weightedQuadratic =>
      if X.PosSemidef ∧ Y.PosDef then ((((X - Y) ^ 2 * Y⁻¹).trace : ℝ) : WithTop ℝ) else ⊤

/-- Extended-real scalar generator `d(a, b)` on `ℝ × ℝ`, returning `⊤` outside
`genDivDomain k a b`. -/
def genDiv (k : DivergenceKind) (a b : ℝ) : WithTop ℝ :=
  match k with
  | .kl =>
      if 0 < a ∧ 0 < b then
        (((1 / 2 : ℝ) * (a / b - 1 - Real.log (a / b)) : ℝ) : WithTop ℝ)
      else ⊤
  | .wasserstein =>
      if 0 ≤ a ∧ 0 ≤ b then ((a + b - 2 * Real.sqrt (a * b) : ℝ) : WithTop ℝ) else ⊤
  | .fisherRao =>
      if 0 < a ∧ 0 < b then ((Real.log (a / b) ^ 2 : ℝ) : WithTop ℝ) else ⊤
  | .inverseStein =>
      if 0 < a ∧ 0 < b then
        (((1 / 2 : ℝ) * (b / a - 1 - Real.log (b / a)) : ℝ) : WithTop ℝ)
      else ⊤
  | .symmStein =>
      if 0 < a ∧ 0 < b then
        (((1 / 2 : ℝ) * (b / a + a / b - 2) : ℝ) : WithTop ℝ)
      else ⊤
  | .quadratic =>
      if 0 ≤ a ∧ 0 ≤ b then (((a - b) ^ 2 : ℝ) : WithTop ℝ) else ⊤
  | .weightedQuadratic =>
      if 0 ≤ a ∧ 0 < b then (((a - b) ^ 2 / b : ℝ) : WithTop ℝ) else ⊤

@[simp]
lemma matrixDiv_ne_top_iff (k : DivergenceKind) {p : ℕ} (X Y : Matrix (Fin p) (Fin p) ℝ) :
    matrixDiv k X Y ≠ ⊤ ↔ matrixDivDomain k X Y := by
  cases k <;> simp only [matrixDiv, matrixDivDomain] <;> split_ifs with h
  all_goals simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, not_true_eq_false,
    true_iff, false_iff]
  all_goals exact h

@[simp]
lemma genDiv_ne_top_iff (k : DivergenceKind) (a b : ℝ) :
    genDiv k a b ≠ ⊤ ↔ genDivDomain k a b := by
  cases k <;> simp only [genDiv, genDivDomain] <;> split_ifs with h
  all_goals simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, not_true_eq_false,
    true_iff, false_iff]
  all_goals exact h

lemma matrixDiv_eq_top_iff (k : DivergenceKind) {p : ℕ} (X Y : Matrix (Fin p) (Fin p) ℝ) :
    matrixDiv k X Y = ⊤ ↔ ¬ matrixDivDomain k X Y := by
  rw [← not_ne_iff, not_iff_not, matrixDiv_ne_top_iff]

lemma genDiv_eq_top_iff (k : DivergenceKind) (a b : ℝ) :
    genDiv k a b = ⊤ ↔ ¬ genDivDomain k a b := by
  rw [← not_ne_iff, not_iff_not, genDiv_ne_top_iff]

lemma matrixDiv_kl {p : ℕ} {X Y : Matrix (Fin p) (Fin p) ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    matrixDiv .kl X Y =
      (((1 / 2 : ℝ) * ((Y⁻¹ * X).trace - (p : ℝ) + (Real.log Y.det - Real.log X.det)) : ℝ) :
        WithTop ℝ) := by
  dsimp only [matrixDiv]; simp [hX, hY]

lemma matrixDiv_wasserstein {p : ℕ} {X Y : Matrix (Fin p) (Fin p) ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    matrixDiv .wasserstein X Y =
      ((X.trace + Y.trace - 2 * (CFC.sqrt (CFC.sqrt Y * X * CFC.sqrt Y)).trace : ℝ) :
        WithTop ℝ) := by
  dsimp only [matrixDiv]; simp [hX, hY]

lemma matrixDiv_fisherRao {p : ℕ} {X Y : Matrix (Fin p) (Fin p) ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    matrixDiv .fisherRao X Y = (Matrix.forstnerDistSq Y X : WithTop ℝ) := by
  dsimp only [matrixDiv]; simp [hX, hY]

lemma matrixDiv_inverseStein {p : ℕ} {X Y : Matrix (Fin p) (Fin p) ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    matrixDiv .inverseStein X Y =
      (((1 / 2 : ℝ) * ((X⁻¹ * Y).trace - (p : ℝ) + Real.log (X * Y⁻¹).det) : ℝ) :
        WithTop ℝ) := by
  dsimp only [matrixDiv]; simp [hX, hY]

lemma matrixDiv_symmStein {p : ℕ} {X Y : Matrix (Fin p) (Fin p) ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    matrixDiv .symmStein X Y =
      (((1 / 2 : ℝ) * ((X * Y⁻¹ + Y * X⁻¹).trace - 2 * (p : ℝ)) : ℝ) : WithTop ℝ) := by
  dsimp only [matrixDiv]; simp [hX, hY]

lemma matrixDiv_quadratic {p : ℕ} {X Y : Matrix (Fin p) (Fin p) ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    matrixDiv .quadratic X Y = ((((X - Y) ^ 2).trace : ℝ) : WithTop ℝ) := by
  dsimp only [matrixDiv]; simp [hX, hY]

lemma matrixDiv_weightedQuadratic {p : ℕ} {X Y : Matrix (Fin p) (Fin p) ℝ}
    (hX : X.PosSemidef) (hY : Y.PosDef) :
    matrixDiv .weightedQuadratic X Y = ((((X - Y) ^ 2 * Y⁻¹).trace : ℝ) : WithTop ℝ) := by
  dsimp only [matrixDiv]; simp [hX, hY]

lemma genDiv_kl {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    genDiv .kl a b = (((1 / 2 : ℝ) * (a / b - 1 - Real.log (a / b)) : ℝ) : WithTop ℝ) := by
  dsimp only [genDiv]; simp [ha, hb]

lemma genDiv_wasserstein {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    genDiv .wasserstein a b = ((a + b - 2 * Real.sqrt (a * b) : ℝ) : WithTop ℝ) := by
  dsimp only [genDiv]; simp [ha, hb]

lemma genDiv_fisherRao {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    genDiv .fisherRao a b = ((Real.log (a / b) ^ 2 : ℝ) : WithTop ℝ) := by
  dsimp only [genDiv]; simp [ha, hb]

lemma genDiv_inverseStein {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    genDiv .inverseStein a b =
      (((1 / 2 : ℝ) * (b / a - 1 - Real.log (b / a)) : ℝ) : WithTop ℝ) := by
  dsimp only [genDiv]; simp [ha, hb]

lemma genDiv_symmStein {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    genDiv .symmStein a b = (((1 / 2 : ℝ) * (b / a + a / b - 2) : ℝ) : WithTop ℝ) := by
  dsimp only [genDiv]; simp [ha, hb]

lemma genDiv_quadratic {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    genDiv .quadratic a b = (((a - b) ^ 2 : ℝ) : WithTop ℝ) := by
  dsimp only [genDiv]; simp [ha, hb]

lemma genDiv_weightedQuadratic {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    genDiv .weightedQuadratic a b = (((a - b) ^ 2 / b : ℝ) : WithTop ℝ) := by
  dsimp only [genDiv]; simp [ha, hb]

lemma matrixDiv_kl_of_posDef {p : ℕ} {X Y : Matrix (Fin p) (Fin p) ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    matrixDiv .kl X Y =
      (((1 / 2 : ℝ) * ((Y⁻¹ * X).trace - (p : ℝ) + Real.log (Y * X⁻¹).det) : ℝ) : WithTop ℝ) := by
  have hdet : Real.log (Y * X⁻¹).det = Real.log Y.det - Real.log X.det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ← div_eq_mul_inv,
      Real.log_div hY.det_pos.ne' hX.det_pos.ne']
  rw [matrixDiv_kl hX hY, hdet]

lemma matrixDiv_inverseStein_of_posDef {p : ℕ} {X Y : Matrix (Fin p) (Fin p) ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    matrixDiv .inverseStein X Y =
      (((1 / 2 : ℝ) * ((X⁻¹ * Y).trace - (p : ℝ) + (Real.log X.det - Real.log Y.det)) : ℝ) :
        WithTop ℝ) := by
  have hdet : Real.log (X * Y⁻¹).det = Real.log X.det - Real.log Y.det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ← div_eq_mul_inv,
      Real.log_div hX.det_pos.ne' hY.det_pos.ne']
  rw [matrixDiv_inverseStein hX hY, hdet]

/-! ### Private Helpers for Diagonal, Orthogonal, and Continuity Proofs -/

section Helpers

private lemma cfc_sqrt_diagonal_nonneg {p : ℕ} {d : Fin p → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
  rw [CFC.sqrt_eq_rpow]
  simpa only [RCLike.ofReal_real_eq_id, Function.comp_def, id_eq, ← Real.sqrt_eq_rpow] using
    Matrix.rpow_diagonal_ofReal (𝕜 := ℝ) hd (1 / 2 : ℝ)

private lemma inv_diagonal_of_ne_zero {p : ℕ} {d : Fin p → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hd i)]
  · simp [hij]

private lemma matrixDivDomain_diagonal_iff (k : DivergenceKind) {p : ℕ} (x y : Fin p → ℝ) :
    matrixDivDomain k (Matrix.diagonal x) (Matrix.diagonal y) ↔
      ∀ i, genDivDomain k (x i) (y i) := by
  cases k <;> simp [matrixDivDomain, genDivDomain, Matrix.posDef_diagonal_iff,
    Matrix.posSemidef_diagonal_iff, forall_and]

private lemma orthogonal_isUnit {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) : IsUnit V := by
  have hVV : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV
  have hV'V : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV
  exact ⟨⟨V, Vᵀ, hVV, hV'V⟩, rfl⟩

private lemma orthogonal_inv_eq_transpose {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) : V⁻¹ = Vᵀ :=
  Matrix.inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV)

private lemma orthogonal_transpose_inv_eq {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) : (Vᵀ)⁻¹ = V :=
  Matrix.inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV)

private lemma posDef_conj_orthogonal_iff {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    (V * X * Vᵀ).PosDef ↔ X.PosDef := by
  have hVV : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV
  have hV'V : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV
  have hquad : ∀ z : Fin p → ℝ, z ⬝ᵥ (V * X * Vᵀ) *ᵥ z = (Vᵀ *ᵥ z) ⬝ᵥ X *ᵥ (Vᵀ *ᵥ z) := by
    intro z
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.vecMul_transpose, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hH : X.IsHermitian := by
      have h1 : (V * X * Vᵀ).IsHermitian := h.isHermitian
      have h2 : Vᵀ * (V * X * Vᵀ) * V = X := by
        calc Vᵀ * (V * X * Vᵀ) * V = (Vᵀ * V) * X * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [hV'V, Matrix.one_mul, Matrix.mul_one]
      rw [← h2]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
        Matrix.isHermitian_mul_mul_conjTranspose Vᵀ h1
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun z hz ↦ ?_
    have hVz : V *ᵥ z ≠ 0 := by
      intro h0; apply hz
      calc z = (Vᵀ * V) *ᵥ z := by rw [hV'V, Matrix.one_mulVec]
        _ = Vᵀ *ᵥ (V *ᵥ z) := (Matrix.mulVec_mulVec z Vᵀ V).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hpos := h.re_dotProduct_pos hVz
    rw [RCLike.re_to_real, star_trivial, hquad (V *ᵥ z), Matrix.mulVec_mulVec, hV'V,
      Matrix.one_mulVec] at hpos
    simpa only [RCLike.re_to_real, star_trivial] using hpos
  · have hH : (V * X * Vᵀ).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_mul_conjTranspose V h.isHermitian
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun z hz ↦ ?_
    have hVz : Vᵀ *ᵥ z ≠ 0 := by
      intro h0; apply hz
      calc z = (V * Vᵀ) *ᵥ z := by rw [hVV, Matrix.one_mulVec]
        _ = V *ᵥ (Vᵀ *ᵥ z) := (Matrix.mulVec_mulVec z V Vᵀ).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hpos := h.re_dotProduct_pos hVz
    simpa only [RCLike.re_to_real, star_trivial, hquad z] using hpos

private lemma posSemidef_conj_orthogonal_iff {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    (V * X * Vᵀ).PosSemidef ↔ X.PosSemidef := by
  have hV'V : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcancel : Vᵀ * (V * X * Vᵀ) * V = X := by
      calc Vᵀ * (V * X * Vᵀ) * V = (Vᵀ * V) * X * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hV'V, Matrix.one_mul, Matrix.mul_one]
    have h1 := h.mul_mul_conjTranspose_same Vᵀ
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, hcancel]
      using h1
  · have h1 := h.mul_mul_conjTranspose_same V
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h1

private lemma det_conj_orthogonal {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    (V * X * Vᵀ).det = X.det := by
  have hVV : V.det * Vᵀ.det = 1 := by
    rw [← Matrix.det_mul, (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hVV, one_mul]

private lemma trace_conj_orthogonal {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    (V * X * Vᵀ).trace = X.trace := by
  have hV'V : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV
  rw [Matrix.trace_mul_cycle, hV'V, Matrix.one_mul]

private lemma inv_conj_orthogonal {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    (V * X * Vᵀ)⁻¹ = V * X⁻¹ * Vᵀ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, orthogonal_inv_eq_transpose hV,
    orthogonal_transpose_inv_eq hV, Matrix.mul_assoc]

private lemma cfc_sqrt_conj_orthogonal {p : ℕ} {X : Matrix (Fin p) (Fin p) ℝ}
    (hX : X.PosSemidef) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    CFC.sqrt (V * X * Vᵀ) = V * CFC.sqrt X * Vᵀ := by
  have hU : V ∈ Matrix.unitaryGroup (Fin p) ℝ := hV
  simpa only [CFC.sqrt_eq_rpow, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hX.rpow_unitary_conj hU (1 / 2 : ℝ)

end Helpers

/-! ### 1. Spectrality, Orthogonal Equivariance, and Continuity -/

/-- **Spectrality**: on diagonal matrices, `matrixDiv k` reduces to the sum of `genDiv k`
over diagonal entries. -/
theorem matrixDiv_diagonal (k : DivergenceKind) {p : ℕ} (x y : Fin p → ℝ) :
    matrixDiv k (Matrix.diagonal x) (Matrix.diagonal y) =
      ∑ i : Fin p, genDiv k (x i) (y i) := by
  by_cases h : ∀ i, genDivDomain k (x i) (y i)
  · have hdom : matrixDivDomain k (Matrix.diagonal x) (Matrix.diagonal y) :=
      (matrixDivDomain_diagonal_iff k x y).mpr h
    have hlog_diag : ∀ w : Fin p → ℝ, (∀ i, w i ≠ 0) →
        Real.log (Matrix.diagonal w).det = ∑ i, Real.log (w i) := fun w hw ↦ by
      rw [Matrix.det_diagonal, Real.log_prod fun i _ ↦ hw i]
    have htr_inv : ∀ u v : Fin p → ℝ, (∀ i, u i ≠ 0) →
        ((Matrix.diagonal u)⁻¹ * Matrix.diagonal v).trace = ∑ i, v i / u i := fun u v hu ↦ by
      rw [inv_diagonal_of_ne_zero hu, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ inv_mul_eq_div (u i) (v i)
    simp only [genDivDomain] at h
    simp only [matrixDivDomain] at hdom
    cases k
    · rw [matrixDiv_kl hdom.1 hdom.2,
        show (∑ i : Fin p, genDiv .kl (x i) (y i)) =
          ((∑ i : Fin p, (1 / 2 : ℝ) * (x i / y i - 1 - Real.log (x i / y i)) : ℝ) :
            WithTop ℝ) by
          rw [Finset.sum_congr rfl fun i _ ↦ genDiv_kl (h i).1 (h i).2, ← WithTop.coe_sum]]
      congr 1
      rw [htr_inv y x fun i ↦ (h i).2.ne', hlog_diag y fun i ↦ (h i).2.ne',
        hlog_diag x fun i ↦ (h i).1.ne', ← Finset.mul_sum]
      congr 1
      simp_rw [Real.log_div (h _).1.ne' (h _).2.ne', Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    · rw [matrixDiv_wasserstein hdom.1 hdom.2,
        show (∑ i : Fin p, genDiv .wasserstein (x i) (y i)) =
          ((∑ i : Fin p, (x i + y i - 2 * Real.sqrt (x i * y i)) : ℝ) : WithTop ℝ) by
          rw [Finset.sum_congr rfl fun i _ ↦ genDiv_wasserstein (h i).1 (h i).2,
            ← WithTop.coe_sum]]
      congr 1
      rw [cfc_sqrt_diagonal_nonneg (fun i ↦ (h i).2), Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal,
        show (fun i ↦ Real.sqrt (y i) * x i * Real.sqrt (y i)) = fun i ↦ x i * y i from
          funext fun i ↦ by rw [mul_right_comm, Real.mul_self_sqrt (h i).2, mul_comm],
        cfc_sqrt_diagonal_nonneg (fun i ↦ mul_nonneg (h i).1 (h i).2),
        Matrix.trace_diagonal, Matrix.trace_diagonal, Matrix.trace_diagonal]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    · rw [matrixDiv_fisherRao hdom.1 hdom.2,
        show (∑ i : Fin p, genDiv .fisherRao (x i) (y i)) =
          ((∑ i : Fin p, Real.log (x i / y i) ^ 2 : ℝ) : WithTop ℝ) by
          rw [Finset.sum_congr rfl fun i _ ↦ genDiv_fisherRao (h i).1 (h i).2,
            ← WithTop.coe_sum]]
      congr 1
      have hmid : Matrix.forstnerMiddle (Matrix.diagonal y) (Matrix.diagonal x) =
          Matrix.diagonal (fun i ↦ x i / y i) := by
        rw [Matrix.forstnerMiddle_def, cfc_sqrt_diagonal_nonneg (fun i ↦ (h i).2.le),
          inv_diagonal_of_ne_zero fun i ↦ (Real.sqrt_pos.mpr (h i).2).ne',
          Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq]
          rw [mul_assoc, mul_left_comm, ← mul_inv, Real.mul_self_sqrt (h i).2.le,
            (div_eq_mul_inv _ _).symm]
        · simp [hij]
      have hcfc : cfc (fun t : ℝ ↦ Real.log t ^ 2) (Matrix.diagonal (fun i ↦ x i / y i)) =
          Matrix.diagonal (fun i ↦ Real.log (x i / y i) ^ 2) := by
        refine Matrix.toEuclideanLin.injective
          ((EuclideanSpace.basisFun (Fin p) ℝ).toBasis.ext fun k ↦ ?_)
        have heig : ∀ (w : Fin p → ℝ),
            Matrix.toEuclideanLin (Matrix.diagonal w) (EuclideanSpace.basisFun (Fin p) ℝ k) =
              w k • EuclideanSpace.basisFun (Fin p) ℝ k := fun w ↦ by
          ext j
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
            PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
            Pi.single_apply, mul_ite, mul_one, mul_zero]
          by_cases hjk : j = k <;> simp [hjk]
        have hherm : (Matrix.diagonal (fun i ↦ x i / y i)).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.diagonal_transpose]
        simp only [OrthonormalBasis.coe_toBasis]
        rw [hherm.toEuclideanLin_cfc_apply_of_apply_eq_smul _ (heig _), heig]
        rfl
      rw [Matrix.forstnerDistSq_def, hmid, hcfc, Matrix.trace_diagonal, RCLike.re_to_real]
    · rw [matrixDiv_inverseStein_of_posDef hdom.1 hdom.2,
        show (∑ i : Fin p, genDiv .inverseStein (x i) (y i)) =
          ((∑ i : Fin p, (1 / 2 : ℝ) * (y i / x i - 1 - Real.log (y i / x i)) : ℝ) :
            WithTop ℝ) by
          rw [Finset.sum_congr rfl fun i _ ↦ genDiv_inverseStein (h i).1 (h i).2,
            ← WithTop.coe_sum]]
      congr 1
      rw [htr_inv x y fun i ↦ (h i).1.ne', hlog_diag x fun i ↦ (h i).1.ne',
        hlog_diag y fun i ↦ (h i).2.ne', ← Finset.mul_sum]
      congr 1
      simp_rw [Real.log_div (h _).2.ne' (h _).1.ne', Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    · rw [matrixDiv_symmStein hdom.1 hdom.2,
        show (∑ i : Fin p, genDiv .symmStein (x i) (y i)) =
          ((∑ i : Fin p, (1 / 2 : ℝ) * (y i / x i + x i / y i - 2) : ℝ) : WithTop ℝ) by
          rw [Finset.sum_congr rfl fun i _ ↦ genDiv_symmStein (h i).1 (h i).2,
            ← WithTop.coe_sum]]
      congr 1
      have htr : (Matrix.diagonal x * (Matrix.diagonal y)⁻¹ +
          Matrix.diagonal y * (Matrix.diagonal x)⁻¹).trace = ∑ i, (y i / x i + x i / y i) := by
        rw [inv_diagonal_of_ne_zero fun i ↦ (h i).2.ne',
          inv_diagonal_of_ne_zero fun i ↦ (h i).1.ne', Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul_diagonal, Matrix.trace_add, Matrix.trace_diagonal,
          Matrix.trace_diagonal, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← div_eq_mul_inv, ← div_eq_mul_inv, add_comm]
      rw [htr, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    · rw [matrixDiv_quadratic hdom.1 hdom.2,
        show (∑ i : Fin p, genDiv .quadratic (x i) (y i)) =
          ((∑ i : Fin p, (x i - y i) ^ 2 : ℝ) : WithTop ℝ) by
          rw [Finset.sum_congr rfl fun i _ ↦ genDiv_quadratic (h i).1 (h i).2,
            ← WithTop.coe_sum]]
      congr 1
      have hsub : Matrix.diagonal x - Matrix.diagonal y = Matrix.diagonal (fun i ↦ x i - y i) :=
        Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij]
      rw [hsub, sq, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ (sq (x i - y i)).symm
    · rw [matrixDiv_weightedQuadratic hdom.1 hdom.2,
        show (∑ i : Fin p, genDiv .weightedQuadratic (x i) (y i)) =
          ((∑ i : Fin p, (x i - y i) ^ 2 / y i : ℝ) : WithTop ℝ) by
          rw [Finset.sum_congr rfl fun i _ ↦ genDiv_weightedQuadratic (h i).1 (h i).2,
            ← WithTop.coe_sum]]
      congr 1
      have hsub : Matrix.diagonal x - Matrix.diagonal y = Matrix.diagonal (fun i ↦ x i - y i) :=
        Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij]
      rw [hsub, sq, Matrix.diagonal_mul_diagonal, inv_diagonal_of_ne_zero fun i ↦ (h i).2.ne',
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [sq, ← div_eq_mul_inv]
  · push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    have hnd : ¬ matrixDivDomain k (Matrix.diagonal x) (Matrix.diagonal y) := by
      rw [matrixDivDomain_diagonal_iff]; push Not; exact ⟨i₀, hi₀⟩
    have htop1 : matrixDiv k (Matrix.diagonal x) (Matrix.diagonal y) = ⊤ :=
      (matrixDiv_eq_top_iff k _ _).mpr hnd
    have htop2 : (∑ i : Fin p, genDiv k (x i) (y i)) = ⊤ := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ genDiv k (x i) (y i)) (Finset.mem_univ i₀),
        (genDiv_eq_top_iff k (x i₀) (y i₀)).mpr hi₀, WithTop.top_add]
    rw [htop1, htop2]

/-- **Orthogonal equivariance**: `matrixDiv k` is invariant under simultaneous conjugation
`X ↦ V * X * Vᵀ`, `Y ↦ V * Y * Vᵀ` by any orthogonal matrix `V`. -/
theorem matrixDiv_conj_orthogonal (k : DivergenceKind) {p : ℕ}
    (X Y : Matrix (Fin p) (Fin p) ℝ) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    matrixDiv k (V * X * Vᵀ) (V * Y * Vᵀ) = matrixDiv k X Y := by
  have hV'V : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV
  have hXpd : (V * X * Vᵀ).PosDef ↔ X.PosDef := posDef_conj_orthogonal_iff X hV
  have hYpd : (V * Y * Vᵀ).PosDef ↔ Y.PosDef := posDef_conj_orthogonal_iff Y hV
  have hXpsd : (V * X * Vᵀ).PosSemidef ↔ X.PosSemidef := posSemidef_conj_orthogonal_iff X hV
  have hYpsd : (V * Y * Vᵀ).PosSemidef ↔ Y.PosSemidef := posSemidef_conj_orthogonal_iff Y hV
  have conj_mul : ∀ A B : Matrix (Fin p) (Fin p) ℝ,
      (V * A * Vᵀ) * (V * B * Vᵀ) = V * (A * B) * Vᵀ := fun A B ↦ by
    calc (V * A * Vᵀ) * (V * B * Vᵀ)
        = V * (A * (Vᵀ * V) * B) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (A * B) * Vᵀ := by rw [hV'V, Matrix.mul_one]
  have conj_sub : ∀ A B : Matrix (Fin p) (Fin p) ℝ,
      V * A * Vᵀ - V * B * Vᵀ = V * (A - B) * Vᵀ := fun A B ↦ by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  cases k
  · simp only [matrixDiv, hXpd, hYpd]
    split_ifs with h
    · rw [inv_conj_orthogonal Y hV, conj_mul, trace_conj_orthogonal _ hV,
        det_conj_orthogonal Y hV, det_conj_orthogonal X hV]
    · rfl
  · simp only [matrixDiv, hXpsd, hYpsd]
    split_ifs with h
    · have hsqY : (CFC.sqrt Y)ᵀ = CFC.sqrt Y := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Y)).isHermitian.eq
      have hmid_psd : (CFC.sqrt Y * X * CFC.sqrt Y).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hsqY] using
          h.1.mul_mul_conjTranspose_same (CFC.sqrt Y)
      rw [cfc_sqrt_conj_orthogonal h.2 hV, conj_mul, conj_mul,
        cfc_sqrt_conj_orthogonal hmid_psd hV, trace_conj_orthogonal X hV,
        trace_conj_orthogonal Y hV, trace_conj_orthogonal _ hV]
    · rfl
  · simp only [matrixDiv, hXpd, hYpd]
    split_ifs with h
    · congr 1
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.forstnerDistSq_conj_of_isUnit h.2 h.1 (orthogonal_isUnit hV)
    · rfl
  · simp only [matrixDiv, hXpd, hYpd]
    split_ifs with h
    · rw [inv_conj_orthogonal X hV, inv_conj_orthogonal Y hV, conj_mul, conj_mul,
        trace_conj_orthogonal _ hV, det_conj_orthogonal _ hV]
    · rfl
  · simp only [matrixDiv, hXpd, hYpd]
    split_ifs with h
    · rw [inv_conj_orthogonal X hV, inv_conj_orthogonal Y hV, conj_mul, conj_mul,
        Matrix.trace_add, trace_conj_orthogonal _ hV, trace_conj_orthogonal _ hV,
        ← Matrix.trace_add]
    · rfl
  · simp only [matrixDiv, hXpsd, hYpsd]
    split_ifs with h
    · rw [conj_sub, sq, sq, conj_mul, trace_conj_orthogonal _ hV]
    · rfl
  · simp only [matrixDiv, hXpsd, hYpd]
    split_ifs with h
    · rw [conj_sub, sq, sq, inv_conj_orthogonal Y hV, conj_mul, conj_mul,
        trace_conj_orthogonal _ hV]
    · rfl

private lemma continuousOn_withTop_of_ioi {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) (htop : Tendsto f (𝓝[>] 0) atTop)
    (g : ℝ → WithTop ℝ) (hg0 : g 0 = ⊤) (hgpos : ∀ a, 0 < a → g a = (f a : WithTop ℝ)) :
    ContinuousOn g (Set.Ici 0) := by
  intro a ha
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ha) with rfl | ha_pos
  · rw [ContinuousWithinAt, hg0, WithTop.tendsto_nhds_top_iff]
    intro M
    have hlt := htop.eventually (Filter.eventually_gt_atTop M)
    rw [eventually_nhdsWithin_iff] at hlt ⊢
    filter_upwards [hlt] with x hx hxi
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hxi) with rfl | hx_pos
    · rw [hg0]; exact WithTop.coe_lt_top M
    · rw [hgpos x hx_pos]; exact WithTop.coe_lt_coe.mpr (hx hx_pos)
  · have hcont : ContinuousAt (fun x : ℝ ↦ (f x : WithTop ℝ)) a :=
      WithTop.continuous_coe.continuousAt.comp
        ((hf a ha_pos).continuousAt (isOpen_Ioi.mem_nhds ha_pos))
    refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (hgpos a ha_pos)
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [isOpen_Ioi.mem_nhds ha_pos] with x hx _
    exact hgpos x hx

private lemma continuousOn_coe_of_eqOn (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ici 0))
    {g : ℝ → WithTop ℝ} (hfg : Set.EqOn g (fun a ↦ (f a : WithTop ℝ)) (Set.Ici 0)) :
    ContinuousOn g (Set.Ici 0) :=
  (WithTop.continuous_coe.comp_continuousOn hf).congr hfg

/-- Continuity of the scalar generator `a ↦ genDiv k a b` on `[0, ∞)` for every `b > 0`. -/
theorem continuousOn_genDiv (k : DivergenceKind) {b : ℝ} (hb : 0 < b) :
    ContinuousOn (fun a : ℝ ↦ genDiv k a b) (Set.Ici 0) := by
  have hdiv : Tendsto (fun a : ℝ ↦ a / b) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.div_const b).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds |>.trans_eq (by simp),
      eventually_nhdsWithin_of_forall fun a ha ↦ div_pos ha hb⟩
  have hinv : Tendsto (fun a : ℝ ↦ b / a) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hb tendsto_inv_nhdsGT_zero
  cases k
  · refine continuousOn_withTop_of_ioi
      (f := fun a ↦ (1 / 2 : ℝ) * (a / b - 1 - Real.log (a / b)))
      ?_ ?_ _ (by simp [genDiv]) (fun a ha ↦ by simp [genDiv, ha, hb])
    · exact ContinuousOn.const_mul (ContinuousOn.sub
        (ContinuousOn.sub (continuousOn_id.div_const b) continuousOn_const)
        (Real.continuousOn_log.comp (continuousOn_id.div_const b)
          fun _ ha ↦ (div_pos ha hb).ne')) _
    · have hlog : Tendsto (fun a : ℝ ↦ -Real.log (a / b)) (𝓝[>] 0) atTop :=
        tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hdiv)
      have hlin : Tendsto (fun a : ℝ ↦ a / b - 1) (𝓝[>] 0) (𝓝 (-1)) :=
        ((continuous_id.div_const b).sub continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds |>.trans_eq (by simp)
      exact Tendsto.const_mul_atTop (by norm_num)
        (by simpa only [sub_eq_add_neg] using hlin.add_atTop hlog)
  · refine continuousOn_coe_of_eqOn (fun a ↦ a + b - 2 * Real.sqrt (a * b))
      ((continuousOn_id.add continuousOn_const).sub
        (continuousOn_const.mul (Real.continuous_sqrt.continuousOn.comp
          (continuousOn_id.mul continuousOn_const) fun _ _ ↦ Set.mem_univ _)))
      fun a ha ↦ by simp [genDiv, Set.mem_Ici.mp ha, hb.le]
  · refine continuousOn_withTop_of_ioi (f := fun a ↦ Real.log (a / b) ^ 2)
      ?_ ?_ _ (by simp [genDiv]) (fun a ha ↦ by simp [genDiv, ha, hb])
    · exact (Real.continuousOn_log.comp (continuousOn_id.div_const b)
        fun _ ha ↦ (div_pos ha hb).ne').pow 2
    · simpa only [Function.comp_def, sq_abs] using (tendsto_pow_atTop two_ne_zero).comp
        (tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hdiv))
  · refine continuousOn_withTop_of_ioi
      (f := fun a ↦ (1 / 2 : ℝ) * (b / a - 1 - Real.log (b / a)))
      ?_ ?_ _ (by simp [genDiv]) (fun a ha ↦ by simp [genDiv, ha, hb])
    · exact ContinuousOn.const_mul (ContinuousOn.sub
        (ContinuousOn.sub (continuousOn_const.div continuousOn_id fun _ ha ↦ ne_of_gt ha)
          continuousOn_const)
        (Real.continuousOn_log.comp
          (continuousOn_const.div continuousOn_id fun _ ha ↦ ne_of_gt ha)
          fun _ ha ↦ (div_pos hb ha).ne')) _
    · have hsub : Tendsto (fun u : ℝ ↦ u - 1 - Real.log u) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro B
        refine ⟨max 1 (2 * (B + 1)), fun u hu ↦ ?_⟩
        have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
        have huB : 2 * (B + 1) ≤ u := (le_max_right _ _).trans hu
        have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 2)
        have h2 : Real.log u = Real.log (u / 2) + Real.log 2 := by
          rw [← Real.log_mul (by positivity) two_ne_zero, div_mul_cancel₀ _ two_ne_zero]
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        linarith
      exact Tendsto.const_mul_atTop (by norm_num) (hsub.comp hinv)
  · refine continuousOn_withTop_of_ioi (f := fun a ↦ (1 / 2 : ℝ) * (b / a + a / b - 2))
      ?_ ?_ _ (by simp [genDiv]) (fun a ha ↦ by simp [genDiv, ha, hb])
    · exact ContinuousOn.const_mul
        (((continuousOn_const.div continuousOn_id fun _ ha ↦ ne_of_gt ha).add
          (continuousOn_id.div_const b)).sub continuousOn_const) _
    · have hlin : Tendsto (fun a : ℝ ↦ a / b - 2) (𝓝[>] 0) (𝓝 (-2)) :=
        ((continuous_id.div_const b).sub continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds |>.trans_eq (by simp)
      exact Tendsto.const_mul_atTop (by norm_num)
        (by simpa only [add_sub_assoc, add_comm] using hlin.add_atTop hinv)
  · refine continuousOn_coe_of_eqOn (fun a ↦ (a - b) ^ 2)
      ((continuousOn_id.sub continuousOn_const).pow 2)
      fun a ha ↦ by simp [genDiv, Set.mem_Ici.mp ha, hb.le]
  · refine continuousOn_coe_of_eqOn (fun a ↦ (a - b) ^ 2 / b)
      (((continuousOn_id.sub continuousOn_const).pow 2).div_const b)
      fun a ha ↦ by simp [genDiv, Set.mem_Ici.mp ha, hb]

/-! ### 2. Non-Negativity and Identity of Indiscernibles -/

private lemma itakura_saito_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ u - 1 - Real.log u := by
  linarith [Real.log_le_sub_one_of_pos hu]

private lemma itakura_saito_eq_zero_iff {u : ℝ} (hu : 0 < u) :
    u - 1 - Real.log u = 0 ↔ u = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hne
  have hlt := Real.log_lt_sub_one_of_pos hu hne
  linarith

/-- Non-negativity of the scalar generator `genDiv k a b` for all `a, b ∈ ℝ`. -/
theorem genDiv_nonneg (k : DivergenceKind) (a b : ℝ) : 0 ≤ genDiv k a b := by
  cases k <;> simp only [genDiv] <;> split_ifs with h
  all_goals try exact le_top
  all_goals rw [← WithTop.coe_zero, WithTop.coe_le_coe]
  · exact mul_nonneg (by norm_num) (itakura_saito_nonneg (div_pos h.1 h.2))
  · have hsq : (Real.sqrt a - Real.sqrt b) ^ 2 = a + b - 2 * Real.sqrt (a * b) := by
      rw [sub_sq, Real.sq_sqrt h.1, Real.sq_sqrt h.2, Real.sqrt_mul h.1]
      ring
    linarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  · exact sq_nonneg _
  · exact mul_nonneg (by norm_num) (itakura_saito_nonneg (div_pos h.2 h.1))
  · have hid : b / a + a / b - 2 = (a - b) ^ 2 / (a * b) := by
      field_simp [h.1.ne', h.2.ne']; ring
    rw [hid]
    exact mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (mul_pos h.1 h.2).le)
  · exact sq_nonneg _
  · exact div_nonneg (sq_nonneg _) h.2.le

/-- Identity of indiscernibles for `genDiv k` on its effective domain. -/
theorem genDiv_eq_zero_iff (k : DivergenceKind) {a b : ℝ} (hdom : genDivDomain k a b) :
    genDiv k a b = 0 ↔ a = b := by
  cases k <;> simp only [genDivDomain] at hdom
  · rw [genDiv_kl hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_eq_coe, mul_eq_zero,
      or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
      itakura_saito_eq_zero_iff (div_pos hdom.1 hdom.2), div_eq_one_iff_eq hdom.2.ne']
  · rw [genDiv_wasserstein hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_eq_coe]
    have hsq : a + b - 2 * Real.sqrt (a * b) = (Real.sqrt a - Real.sqrt b) ^ 2 := by
      rw [sub_sq, Real.sq_sqrt hdom.1, Real.sq_sqrt hdom.2, Real.sqrt_mul hdom.1]; ring
    rw [hsq, sq_eq_zero_iff, sub_eq_zero, Real.sqrt_inj hdom.1 hdom.2]
  · rw [genDiv_fisherRao hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_eq_coe, sq_eq_zero_iff,
      Real.log_eq_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl (by rw [h, div_self hdom.2.ne']))⟩
    rcases h with h0 | h1 | hm1
    · exact absurd h0 (div_pos hdom.1 hdom.2).ne'
    · exact (div_eq_one_iff_eq hdom.2.ne').mp h1
    · linarith [div_pos hdom.1 hdom.2]
  · rw [genDiv_inverseStein hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_eq_coe, mul_eq_zero,
      or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
      itakura_saito_eq_zero_iff (div_pos hdom.2 hdom.1), div_eq_one_iff_eq hdom.1.ne', eq_comm]
  · rw [genDiv_symmStein hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_eq_coe]
    have hid : (1 / 2 : ℝ) * (b / a + a / b - 2) = (a - b) ^ 2 / (2 * a * b) := by
      field_simp [hdom.1.ne', hdom.2.ne']; ring
    have h2ab : 2 * a * b ≠ 0 := (mul_pos (mul_pos two_pos hdom.1) hdom.2).ne'
    rw [hid, div_eq_zero_iff, or_iff_left h2ab, sq_eq_zero_iff, sub_eq_zero]
  · rw [genDiv_quadratic hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_eq_coe, sq_eq_zero_iff,
      sub_eq_zero]
  · rw [genDiv_weightedQuadratic hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_eq_coe,
      div_eq_zero_iff, or_iff_left hdom.2.ne', sq_eq_zero_iff, sub_eq_zero]

private lemma posDef_trace_sub_card_add_log_det_nonneg {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosDef) :
    0 ≤ M.trace - (p : ℝ) - Real.log M.det ∧
      (M.trace - (p : ℝ) - Real.log M.det = 0 ↔ M = 1) := by
  obtain ⟨V, hV, hspec⟩ := exists_orthogonal_spectral_asc hM.1
  set lam := eigAsc hM.1
  have hlam_pos : ∀ i, 0 < lam i := eigAsc_posDef_pos hM
  have htr : M.trace = ∑ i, lam i := by
    conv_lhs => rw [hspec]
    rw [trace_conj_orthogonal _ hV, Matrix.trace_diagonal]
  have hdet : Real.log M.det = ∑ i, Real.log (lam i) := by
    conv_lhs => rw [hspec]
    rw [det_conj_orthogonal _ hV, Matrix.det_diagonal, Real.log_prod fun i _ ↦ (hlam_pos i).ne']
  have hexpr : M.trace - (p : ℝ) - Real.log M.det =
      ∑ i : Fin p, (lam i - 1 - Real.log (lam i)) := by
    rw [htr, hdet]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hexpr]
  refine ⟨Finset.sum_nonneg fun i _ ↦ itakura_saito_nonneg (hlam_pos i), ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ itakura_saito_nonneg (hlam_pos i)]
  refine ⟨fun hall ↦ ?_, fun h1 i _ ↦ ?_⟩
  · have hlam1 : lam = fun _ ↦ 1 := funext fun i ↦
      (itakura_saito_eq_zero_iff (hlam_pos i)).mp (hall i (Finset.mem_univ i))
    rw [hspec, hlam1, Matrix.diagonal_one, Matrix.mul_one]
    exact (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV
  · subst h1
    have hlam1 : lam i = 1 := by
      have heq := eigAsc_diagonal_of_monotone (x := fun _ : Fin p ↦ (1 : ℝ))
        (fun _ _ _ ↦ le_rfl) Matrix.isHermitian_one
      have := congrFun heq i
      simpa [lam, Matrix.diagonal_one] using this
    rw [hlam1]; simp

private lemma kl_core_nonneg_and_eq_zero_iff {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    0 ≤ (B⁻¹ * A).trace - (p : ℝ) + (Real.log B.det - Real.log A.det) ∧
      ((B⁻¹ * A).trace - (p : ℝ) + (Real.log B.det - Real.log A.det) = 0 ↔ A = B) := by
  have hS_pd : (CFC.sqrt B).PosDef := by
    rw [CFC.sqrt_eq_rpow]; exact hB.rpow_posDef (1 / 2)
  set S := CFC.sqrt B
  have hSi_pd : S⁻¹.PosDef := hS_pd.inv
  have hSit : (S⁻¹)ᵀ = S⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSi_pd.1.eq
  set M := S⁻¹ * A * S⁻¹
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hSiSi : S⁻¹ * S⁻¹ = B⁻¹ := by rw [← Matrix.mul_inv_rev, hSS]
  have hdetS : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne'
  have hS_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdetS
  have hSi_S : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdetS
  have hM_pd : M.PosDef := by
    have hH : M.IsHermitian := by
      simpa only [M, Matrix.conjTranspose_eq_transpose_of_trivial, hSit] using
        Matrix.isHermitian_mul_mul_conjTranspose S⁻¹ hA.1
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun z hz ↦ ?_
    have hSz : S⁻¹ *ᵥ z ≠ 0 := by
      intro h0; apply hz
      calc z = (S * S⁻¹) *ᵥ z := by rw [hS_inv, Matrix.one_mulVec]
        _ = S *ᵥ (S⁻¹ *ᵥ z) := (Matrix.mulVec_mulVec z S S⁻¹).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hpos := hA.re_dotProduct_pos hSz
    have hquad : z ⬝ᵥ M *ᵥ z = (S⁻¹ *ᵥ z) ⬝ᵥ A *ᵥ (S⁻¹ *ᵥ z) := by
      dsimp only [M]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      conv_lhs => rw [← hSit, Matrix.vecMul_transpose]
      rw [hSit]
    simpa only [RCLike.re_to_real, star_trivial, hquad] using hpos
  have htr : (B⁻¹ * A).trace = M.trace := by
    dsimp only [M]; rw [Matrix.trace_mul_cycle, hSiSi]
  have hdetM : Real.log M.det = Real.log A.det - Real.log B.det := by
    have h1 : M.det = A.det * B.det⁻¹ := by
      dsimp only [M]
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hSiSi,
        Matrix.det_nonsing_inv, Ring.inverse_eq_inv, mul_comm]
    rw [h1, ← div_eq_mul_inv, Real.log_div hA.det_pos.ne' hB.det_pos.ne']
  have hexpr : (B⁻¹ * A).trace - (p : ℝ) + (Real.log B.det - Real.log A.det) =
      M.trace - (p : ℝ) - Real.log M.det := by rw [htr, hdetM]; ring
  rw [hexpr]
  obtain ⟨hnn, hiff⟩ := posDef_trace_sub_card_add_log_det_nonneg hM_pd
  refine ⟨hnn, hiff.trans ⟨fun hM1 ↦ ?_, fun hAB ↦ ?_⟩⟩
  · calc A = (S * S⁻¹) * A * (S⁻¹ * S) := by rw [hS_inv, hSi_S, Matrix.one_mul, Matrix.mul_one]
      _ = S * M * S := by dsimp only [M]; simp only [Matrix.mul_assoc]
      _ = S * S := by rw [hM1, Matrix.mul_one]
      _ = B := hSS
  · subst hAB
    dsimp only [M]
    calc S⁻¹ * A * S⁻¹ = S⁻¹ * (S * S) * S⁻¹ := by rw [hSS]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSi_S, hS_inv, Matrix.mul_one]

private lemma bures_matrix_nonneg_and_eq_zero_iff {p : ℕ} {X Y : Matrix (Fin p) (Fin p) ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ X.trace + Y.trace - 2 * (CFC.sqrt (CFC.sqrt Y * X * CFC.sqrt Y)).trace ∧
      (X.trace + Y.trace - 2 * (CFC.sqrt (CFC.sqrt Y * X * CFC.sqrt Y)).trace = 0 ↔ X = Y) := by
  let _ : SeminormedAddCommGroup (Matrix (Fin p) (Fin p) ℝ) :=
    Matrix.frobeniusSeminormedAddCommGroup
  let _ : NormedAddCommGroup (Matrix (Fin p) (Fin p) ℝ) :=
    Matrix.frobeniusNormedAddCommGroup
  let L := CFC.sqrt Y
  let M := CFC.sqrt X
  have hL_psd : L.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)
  have hM_psd : M.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)
  have hLt : Lᵀ = L := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hL_psd.1.eq
  have hMt : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM_psd.1.eq
  have hLL : L * Lᵀ = Y := by
    rw [hLt]; exact CFC.sqrt_mul_sqrt_self Y hY.nonneg
  have hMM : M * Mᵀ = X := by
    rw [hMt]; exact CFC.sqrt_mul_sqrt_self X hX.nonneg
  have htr_nuc : (CFC.sqrt (CFC.sqrt Y * X * CFC.sqrt Y)).trace = Matrix.nuclearNorm (Lᵀ * M) := by
    have h := Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm L M
    simpa only [hLL, hMM] using h
  have hL_norm : ‖L‖ ^ 2 = Y.trace := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, hLt, ← hLL, hLt]
  have hM_norm : ‖M‖ ^ 2 = X.trace := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, hMt, ← hMM, hMt]
  have hexpr : X.trace + Y.trace - 2 * (CFC.sqrt (CFC.sqrt Y * X * CFC.sqrt Y)).trace =
      ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * Matrix.nuclearNorm (Lᵀ * M) := by
    rw [hL_norm, hM_norm, htr_nuc]; ring
  rw [hexpr]
  have hnn : 0 ≤ ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * Matrix.nuclearNorm (Lᵀ * M) := by
    linarith [Matrix.two_mul_nuclearNorm_transpose_mul_le_sq_add_sq L M]
  refine ⟨hnn, ⟨fun h0 ↦ ?_, fun hXY ↦ ?_⟩⟩
  · obtain ⟨Q, hQtQ, hQmem⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
    have hsub_sq := (Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet L M hQtQ).mpr hQmem
    rw [h0] at hsub_sq
    have hLMQ : L = M * Q := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq))
    have hQQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
    calc X = M * Mᵀ := hMM.symm
      _ = M * (Q * Qᵀ) * Mᵀ := by rw [hQQ', Matrix.mul_one]
      _ = (M * Q) * (M * Q)ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = L * Lᵀ := by rw [← hLMQ]
      _ = Y := hLL
  · subst hXY
    have hLM : L = M := rfl
    rw [hLM, hLt, show L * L = X from by simpa [hLt] using hLL,
      Matrix.nuclearNorm_of_posSemidef hX, hL_norm]
    ring

private lemma weighted_quad_trace_eq_frobNormSq {p : ℕ} {X Y : Matrix (Fin p) (Fin p) ℝ}
    (hX : X.PosSemidef) (hY : Y.PosDef) :
    ∃ S : Matrix (Fin p) (Fin p) ℝ, S.PosDef ∧
      ((X - Y) ^ 2 * Y⁻¹).trace = frobNormSq ((X - Y) * S) := by
  have hS_pd : (CFC.sqrt Y⁻¹).PosDef := by
    rw [CFC.sqrt_eq_rpow]; exact hY.inv.rpow_posDef (1 / 2)
  set S := CFC.sqrt Y⁻¹
  have hSt : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_pd.1.eq
  have hSS : S * S = Y⁻¹ := CFC.sqrt_mul_sqrt_self Y⁻¹ hY.inv.posSemidef.nonneg
  have hXt : Xᵀ = X := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hX.1.eq
  have hYt : Yᵀ = Y := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hY.posSemidef.1.eq
  have hsym : (X - Y)ᵀ = X - Y := by rw [Matrix.transpose_sub, hXt, hYt]
  refine ⟨S, hS_pd, ?_⟩
  rw [frobNormSq_def, Matrix.transpose_mul, hSt, hsym, sq, ← hSS]
  calc ((X - Y) * (X - Y) * (S * S)).trace
      = (((X - Y) * (X - Y) * S) * S).trace := by simp only [Matrix.mul_assoc]
    _ = (S * ((X - Y) * (X - Y) * S)).trace := Matrix.trace_mul_comm _ S
    _ = (S * (X - Y) * ((X - Y) * S)).trace := by simp only [Matrix.mul_assoc]

/-- **Non-negativity**: `0 ≤ matrixDiv k X Y` for all positive semidefinite `X, Y`. -/
theorem matrixDiv_nonneg (k : DivergenceKind) {p : ℕ}
    {X Y : Matrix (Fin p) (Fin p) ℝ} (_hX : X.PosSemidef) (_hY : Y.PosSemidef) :
    0 ≤ matrixDiv k X Y := by
  by_cases hdom : matrixDivDomain k X Y
  · cases k <;> simp only [matrixDivDomain] at hdom
    · rw [matrixDiv_kl hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_le_coe]
      exact mul_nonneg (by norm_num) (kl_core_nonneg_and_eq_zero_iff hdom.1 hdom.2).1
    · rw [matrixDiv_wasserstein hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_le_coe]
      exact (bures_matrix_nonneg_and_eq_zero_iff hdom.1 hdom.2).1
    · rw [matrixDiv_fisherRao hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_le_coe]
      exact Matrix.forstnerDistSq_nonneg Y X
    · rw [matrixDiv_inverseStein_of_posDef hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_le_coe]
      exact mul_nonneg (by norm_num) (kl_core_nonneg_and_eq_zero_iff hdom.2 hdom.1).1
    · rw [matrixDiv_symmStein hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_le_coe]
      have hle := Matrix.forstnerDistSq_le_re_trace_inv_mul_add hdom.2 hdom.1
      have hnn := Matrix.forstnerDistSq_nonneg Y X
      have htr_eq : (X * Y⁻¹ + Y * X⁻¹).trace =
          RCLike.re (Y⁻¹ * X).trace + RCLike.re (X⁻¹ * Y).trace := by
        rw [Matrix.trace_add, Matrix.trace_mul_comm X Y⁻¹, Matrix.trace_mul_comm Y X⁻¹,
          RCLike.re_to_real, RCLike.re_to_real]
      rw [htr_eq]
      simp only [Fintype.card_fin] at hle
      linarith
    · rw [matrixDiv_quadratic hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_le_coe]
      have hXt : Xᵀ = X := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hdom.1.1.eq
      have hYt : Yᵀ = Y := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hdom.2.1.eq
      have hsym : (X - Y)ᵀ = X - Y := by rw [Matrix.transpose_sub, hXt, hYt]
      have htr : ((X - Y) ^ 2).trace = frobNormSq (X - Y) := by rw [sq, frobNormSq_def, hsym]
      rw [htr]
      exact frobNormSq_nonneg (X - Y)
    · rw [matrixDiv_weightedQuadratic hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_le_coe]
      obtain ⟨S, _, htr⟩ := weighted_quad_trace_eq_frobNormSq hdom.1 hdom.2
      rw [htr]
      exact frobNormSq_nonneg _
  · rw [(matrixDiv_eq_top_iff k X Y).mpr hdom]
    exact le_top

/-- **Identity of indiscernibles**: on `matrixDivDomain k X Y`, `matrixDiv k X Y = 0 ↔ X = Y`. -/
theorem matrixDiv_eq_zero_iff (k : DivergenceKind) {p : ℕ}
    {X Y : Matrix (Fin p) (Fin p) ℝ}
    (_hX : X.PosSemidef) (_hY : Y.PosSemidef) (hfin : matrixDiv k X Y ≠ ⊤) :
    matrixDiv k X Y = 0 ↔ X = Y := by
  have hdom : matrixDivDomain k X Y := (matrixDiv_ne_top_iff k X Y).mp hfin
  cases k <;> simp only [matrixDivDomain] at hdom
  · rw [matrixDiv_kl hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_eq_coe, mul_eq_zero,
      or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    exact (kl_core_nonneg_and_eq_zero_iff hdom.1 hdom.2).2
  · rw [matrixDiv_wasserstein hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_eq_coe]
    exact (bures_matrix_nonneg_and_eq_zero_iff hdom.1 hdom.2).2
  · rw [matrixDiv_fisherRao hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_eq_coe,
      Matrix.forstnerDistSq_eq_zero_iff hdom.2 hdom.1, eq_comm]
  · rw [matrixDiv_inverseStein_of_posDef hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_eq_coe,
      mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    exact (kl_core_nonneg_and_eq_zero_iff hdom.2 hdom.1).2.trans eq_comm
  · rw [matrixDiv_symmStein hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_eq_coe,
      mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    refine ⟨fun h0 ↦ ?_, fun hXY ↦ ?_⟩
    · have hle := Matrix.forstnerDistSq_le_re_trace_inv_mul_add hdom.2 hdom.1
      have hnn := Matrix.forstnerDistSq_nonneg Y X
      have htr_eq : (X * Y⁻¹ + Y * X⁻¹).trace =
          RCLike.re (Y⁻¹ * X).trace + RCLike.re (X⁻¹ * Y).trace := by
        rw [Matrix.trace_add, Matrix.trace_mul_comm X Y⁻¹, Matrix.trace_mul_comm Y X⁻¹,
          RCLike.re_to_real, RCLike.re_to_real]
      simp only [Fintype.card_fin] at hle
      have hf0 : Matrix.forstnerDistSq Y X = 0 := by linarith
      exact ((Matrix.forstnerDistSq_eq_zero_iff hdom.2 hdom.1).mp hf0).symm
    · subst hXY
      have hinv : X * X⁻¹ = 1 :=
        Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hdom.1.det_pos.ne')
      rw [hinv, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin]; ring
  · rw [matrixDiv_quadratic hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_eq_coe]
    have hXt : Xᵀ = X := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hdom.1.1.eq
    have hYt : Yᵀ = Y := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hdom.2.1.eq
    have hsym : (X - Y)ᵀ = X - Y := by rw [Matrix.transpose_sub, hXt, hYt]
    rw [sq, show ((X - Y) * (X - Y)).trace = frobNormSq (X - Y) by rw [frobNormSq_def, hsym],
      frobNormSq_eq_zero_iff, sub_eq_zero]
  · rw [matrixDiv_weightedQuadratic hdom.1 hdom.2, ← WithTop.coe_zero, WithTop.coe_eq_coe]
    obtain ⟨S, hS_pd, htr⟩ := weighted_quad_trace_eq_frobNormSq hdom.1 hdom.2
    rw [htr, frobNormSq_eq_zero_iff]
    have hS_inv : S * S⁻¹ = 1 :=
      Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne')
    refine ⟨fun h0 ↦ sub_eq_zero.mp ?_, fun hXY ↦ by subst hXY; simp⟩
    calc X - Y = (X - Y) * (S * S⁻¹) := by rw [hS_inv, Matrix.mul_one]
      _ = ((X - Y) * S) * S⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [h0, Matrix.zero_mul]

end

end Papers.arxiv_2405_20124
