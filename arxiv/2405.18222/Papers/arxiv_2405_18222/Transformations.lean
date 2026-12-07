module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Castera, Peter Ochs, "From Learning
   to Optimize to Learning Optimization Algorithms", arXiv:2405.18222 (v3),
   https://arxiv.org/abs/2405.18222v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Problem Space, Geometric Transformations, and Equivariance Obstructions

This module formalizes the mathematical setting, domain/objective transformations, derivative
transformation laws, and equivariance characterizations and obstructions for Learned Optimization
Algorithms (LOA) from Castera and Ochs (`arXiv:2405.18222v3`).

## Main declarations

* Objective class and Hessian matrix:
  `Papers.arxiv_2405_18222.IsObjFn`, `Papers.arxiv_2405_18222.isObjFn_iff`,
  `Papers.arxiv_2405_18222.hessianMatrix`, `Papers.arxiv_2405_18222.hessianMatrix_isSymm`,
  `Papers.arxiv_2405_18222.toEuclideanLin_hessianMatrix`,
  `Papers.arxiv_2405_18222.hessianMatrix_mulVec`,
  `Papers.arxiv_2405_18222.isObjFn_half_norm_sq`.
* Geometric maps and transformed objectives:
  `Papers.arxiv_2405_18222.orthMap`, `Papers.arxiv_2405_18222.permMap`,
  `Papers.arxiv_2405_18222.translateObj`, `Papers.arxiv_2405_18222.orthObj`,
  `Papers.arxiv_2405_18222.permObj`, `Papers.arxiv_2405_18222.geomScaleObj`,
  `Papers.arxiv_2405_18222.funcScaleObj`,
  `Papers.arxiv_2405_18222.transformf_equiv`,
  `Papers.arxiv_2405_18222.invariance_of_equivariance`,
  and preservation of `IsObjFn` under all five transformations.
* Gradient and Hessian transformation laws under translation, orthogonal transformations,
  permutations, geometric rescaling, and function rescaling.
* Equivariance characterizations and obstructions:
  `Papers.arxiv_2405_18222.eq_add_iff_sum_sub_eq`,
  `Papers.arxiv_2405_18222.permEquivariant_matrix_iff`,
  `Papers.arxiv_2405_18222.permEquivariant_matrix_unique`,
  `Papers.arxiv_2405_18222.permEquivariant_affine_iff`,
  `Papers.arxiv_2405_18222.zero_bias_of_posHom`,
  `Papers.arxiv_2405_18222.permEquivariant_affine_posHom_iff`,
  `Papers.arxiv_2405_18222.coordwise_orthEquiv_iff_linear`,
  `Papers.arxiv_2405_18222.not_orthEquiv_coordwise_relu`,
  `Papers.arxiv_2405_18222.not_orthEquiv_fcReluLayer`,
  `Papers.arxiv_2405_18222.not_orthEquiv_coordwiseFcReluLayer`,
  `Papers.arxiv_2405_18222.coordwise_permEquiv`,
  `Papers.arxiv_2405_18222.coordwiseFc_permEquiv`.

## Source correspondence

From `arxiv.tex`:

* `sec::mathformalism`: `IsObjFn`, `hessianMatrix`, `hessianMatrix_isSymm`.
* `sec::principles`, `eq::transformf`, `eq::invarianceoff`: `transformf_equiv`,
  `invariance_of_equivariance`, `eq_add_iff_sum_sub_eq`, `permEquivariant_matrix_iff`,
  `permEquivariant_affine_iff`.
* `app:listoftransfo`: gradient and Hessian transformation laws for translations, orthogonal maps,
  permutations, geometric rescaling, and function rescaling.
* `app:orthoL2O`, `eq::LOAortho`, `eq::LOApermut`: `coordwise_orthEquiv_iff_linear`,
  `not_orthEquiv_coordwise_relu`, `not_orthEquiv_fcReluLayer`,
  `not_orthEquiv_coordwiseFcReluLayer`, `coordwise_permEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2405_18222

open scoped Gradient InnerProductSpace Matrix

/-! ### Objective Space and Coordinate Hessian Matrix -/

section ObjectiveAndHessian

/-- The objective function class of lower-bounded twice continuously differentiable functions on
`ℝ^n`. -/
def IsObjFn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  BddBelow (Set.range f) ∧ ContDiff ℝ 2 f

lemma isObjFn_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsObjFn f = (BddBelow (Set.range f) ∧ ContDiff ℝ 2 f) :=
  rfl

/-- Characterization of the objective function class as lower boundedness together with `C^2`
regularity. -/
theorem isObjFn_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsObjFn f ↔ BddBelow (Set.range f) ∧ ContDiff ℝ 2 f :=
  Iff.rfl

lemma IsObjFn.bddBelow {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsObjFn f) :
    BddBelow (Set.range f) :=
  hf.1

lemma IsObjFn.contDiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsObjFn f) :
    ContDiff ℝ 2 f :=
  hf.2

lemma IsObjFn.contDiffAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsObjFn f)
    (x : EuclideanSpace ℝ (Fin n)) : ContDiffAt ℝ 2 f x :=
  hf.2.contDiffAt

lemma IsObjFn.differentiable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsObjFn f) :
    Differentiable ℝ f :=
  hf.2.differentiable (by decide)

lemma IsObjFn.differentiableAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsObjFn f)
    (x : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ f x :=
  hf.differentiable x

/-- The coordinate Hessian matrix of `f : EuclideanSpace ℝ (Fin n) → ℝ` at `x` with respect to
the standard orthonormal basis. -/
noncomputable def hessianMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (TauCeti.hessianOperator f x).toLinearMap

lemma hessianMatrix_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix f x = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (TauCeti.hessianOperator f x).toLinearMap :=
  rfl

/-- Entry `(i, j)` of `hessianMatrix f x` is the second Fréchet derivative along the standard
basis vectors `e_j` and `e_i`. -/
theorem hessianMatrix_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix f x i j =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin n) ℝ j)
        (EuclideanSpace.basisFun (Fin n) ℝ i) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_hessianOperator_apply f x i j

/-- At any `C^2` point `x`, the coordinate Hessian matrix is symmetric. -/
theorem hessianMatrix_isSymm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    (hessianMatrix f x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, hessianMatrix_apply, hessianMatrix_apply]
  exact hf.isSymmSndFDerivAt (by simp) _ _

/-- The Euclidean linear map of `hessianMatrix f x` coincides with `TauCeti.hessianOperator f x`. -/
theorem toEuclideanLin_hessianMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (hessianMatrix f x).toEuclideanLin = (TauCeti.hessianOperator f x).toLinearMap := by
  rw [hessianMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]

/-- Matrix-vector multiplication by `hessianMatrix f x` computes the action of
`TauCeti.hessianOperator f x`. -/
theorem hessianMatrix_mulVec {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix f x *ᵥ v.ofLp = (TauCeti.hessianOperator f x v).ofLp := by
  have h := LinearMap.congr_fun (toEuclideanLin_hessianMatrix f x) v
  simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp h

/-- The canonical quadratic objective `x ↦ (1 / 2) * ‖x‖^2` belongs to the objective class
`IsObjFn`. -/
theorem isObjFn_half_norm_sq {n : ℕ} :
    IsObjFn (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨⟨0, ?_⟩, contDiff_const.mul (contDiff_norm_sq ℝ)⟩
  rintro _ ⟨x, rfl⟩
  positivity

end ObjectiveAndHessian

/-! ### Domain Transformations, Transformed Objectives, and Invariance -/

section Transformations

/-- Action of an `n × n` matrix `P` on `EuclideanSpace ℝ (Fin n)`. -/
def orthMap {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (P *ᵥ x.ofLp)

lemma orthMap_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    orthMap P x = WithLp.toLp 2 (P *ᵥ x.ofLp) :=
  rfl

@[simp, grind =]
lemma orthMap_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : orthMap P x i = (P *ᵥ x.ofLp) i :=
  rfl

@[simp]
lemma orthMap_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : orthMap 1 x = x := by
  ext i
  simp

lemma orthMap_mul {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    orthMap (P * Q) x = orthMap P (orthMap Q x) := by
  ext i
  simp only [orthMap_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

lemma orthMap_transpose_orthMap {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    orthMap Pᵀ (orthMap P x) = x := by
  rw [← orthMap_mul, (Matrix.mem_orthogonalGroup_iff' _ _).1 hP, orthMap_one]

lemma orthMap_orthMap_transpose {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    orthMap P (orthMap Pᵀ x) = x := by
  rw [← orthMap_mul, (Matrix.mem_orthogonalGroup_iff _ _).1 hP, orthMap_one]

/-- Coordinate permutation map on `EuclideanSpace ℝ (Fin n)` induced by `σ : Equiv.Perm (Fin n)`. -/
def permMap {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  orthMap (σ.permMatrix ℝ) x

lemma permMap_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    permMap σ x = orthMap (σ.permMatrix ℝ) x :=
  rfl

@[simp, grind =]
theorem permMap_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : permMap σ x i = x (σ i) := by
  simp [permMap_def, Matrix.permMatrix_mulVec]

@[simp]
lemma permMap_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : permMap 1 x = x := by
  ext i
  simp

lemma permMap_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    permMap (σ * τ) x = permMap τ (permMap σ x) := by
  ext i
  simp

lemma permMap_inv_permMap {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    permMap σ⁻¹ (permMap σ x) = x := by
  ext i
  simp

lemma permMap_permMap_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    permMap σ (permMap σ⁻¹ x) = x := by
  ext i
  simp

/-- Objective function transformed under domain translation `x ↦ x + v`, namely
`y ↦ f (y - v)`. -/
def translateObj {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun y ↦ f (y - v)

lemma translateObj_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    translateObj v f = fun y ↦ f (y - v) :=
  rfl

@[simp, grind =]
lemma translateObj_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    translateObj v f y = f (y - v) :=
  rfl

/-- Objective function transformed under orthogonal transformation `x ↦ P x`, namely
`y ↦ f (Pᵀ y)`. -/
def orthObj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun y ↦ f (orthMap Pᵀ y)

lemma orthObj_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    orthObj P f = fun y ↦ f (orthMap Pᵀ y) :=
  rfl

@[simp, grind =]
lemma orthObj_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    orthObj P f y = f (orthMap Pᵀ y) :=
  rfl

/-- Objective function transformed under coordinate permutation `σ`, namely
`y ↦ f (permMap σ⁻¹ y)`. -/
def permObj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun y ↦ f (permMap σ⁻¹ y)

lemma permObj_def {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    permObj σ f = fun y ↦ f (permMap σ⁻¹ y) :=
  rfl

@[simp, grind =]
lemma permObj_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    permObj σ f y = f (permMap σ⁻¹ y) :=
  rfl

/-- Permutation-transformed objectives agree with orthogonal-transformed objectives for permutation
matrices. -/
theorem permObj_eq_orthObj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    permObj σ f = orthObj (σ.permMatrix ℝ) f := by
  ext y
  simp [permObj_apply, orthObj_apply, permMap_def, Matrix.transpose_permMatrix]

/-- Objective function transformed under geometric rescaling `x ↦ c • x`, namely
`y ↦ f (c⁻¹ • y)`. -/
noncomputable def geomScaleObj {n : ℕ} (c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun y ↦ f (c⁻¹ • y)

lemma geomScaleObj_def {n : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    geomScaleObj c f = fun y ↦ f (c⁻¹ • y) :=
  rfl

@[simp, grind =]
lemma geomScaleObj_apply {n : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    geomScaleObj c f y = f (c⁻¹ • y) :=
  rfl

/-- Objective function transformed under scalar function rescaling, namely `y ↦ c * f y`. -/
def funcScaleObj {n : ℕ} (c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun y ↦ c * f y

lemma funcScaleObj_def {n : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    funcScaleObj c f = fun y ↦ c * f y :=
  rfl

@[simp, grind =]
lemma funcScaleObj_apply {n : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    funcScaleObj c f y = c * f y :=
  rfl

/-- Translation preserves membership in `IsObjFn`. -/
theorem isObjFn_translateObj {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsObjFn f) :
    IsObjFn (translateObj v f) := by
  refine ⟨hf.1.mono ?_, hf.2.comp (contDiff_id.sub contDiff_const)⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨y - v, rfl⟩

/-- Orthogonal linear change of coordinates preserves membership in `IsObjFn`. -/
theorem isObjFn_orthObj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsObjFn f) :
    IsObjFn (orthObj P f) := by
  refine ⟨hf.1.mono ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨orthMap Pᵀ y, rfl⟩
  · have hlin : orthMap Pᵀ = ⇑(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Pᵀ) := by
      ext y i
      simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
    rw [orthObj_def, hlin]
    exact hf.2.comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Pᵀ).contDiff

/-- Coordinate permutation preserves membership in `IsObjFn`. -/
theorem isObjFn_permObj {n : ℕ} (σ : Equiv.Perm (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsObjFn f) :
    IsObjFn (permObj σ f) := by
  rw [permObj_eq_orthObj]
  exact isObjFn_orthObj (σ.permMatrix ℝ) hf

/-- Nonzero geometric rescaling preserves the range of an objective function. -/
theorem range_geomScaleObj {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set.range (geomScaleObj c f) = Set.range f := by
  ext r
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨c⁻¹ • y, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨c • x, ?_⟩
    simp [geomScaleObj_apply, inv_smul_smul₀ hc]

/-- Nonzero geometric rescaling preserves membership in `IsObjFn`. -/
theorem isObjFn_geomScaleObj {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsObjFn f) :
    IsObjFn (geomScaleObj c f) := by
  refine ⟨?_, hf.2.comp (contDiff_id.const_smul c⁻¹)⟩
  rw [range_geomScaleObj hc]
  exact hf.1

/-- Nonnegative function rescaling preserves membership in `IsObjFn`. -/
theorem isObjFn_funcScaleObj {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsObjFn f) :
    IsObjFn (funcScaleObj c f) := by
  refine ⟨?_, contDiff_const.mul hf.2⟩
  obtain ⟨m, hm⟩ := hf.1
  refine ⟨c * m, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact mul_le_mul_of_nonneg_left (hm ⟨y, rfl⟩) hc

/-- General representation invariance identity `f x = (f ∘ e.symm) (e x)` for any equivalence
`e`. -/
theorem transformf_equiv {α β γ : Type*} (f : α → γ) (e : α ≃ β) (x : α) :
    f x = (f ∘ e.symm) (e x) := by
  simp

/-- Equivariance under an invertible transformation `T` implies invariance of transformed objective
values: if `Ahat = T A`, then `(f ∘ T.symm) Ahat = f A`. -/
theorem invariance_of_equivariance {α β γ : Type*} (f : α → γ) (T : α ≃ β)
    {A : α} {Ahat : β} (hA : Ahat = T A) :
    (f ∘ T.symm) Ahat = f A := by
  rw [hA, Function.comp_apply, T.symm_apply_apply]

/-- Sequence/trajectory version of `invariance_of_equivariance` across all iterations `K : ℕ`. -/
theorem invariance_of_equivariance_traj {α β γ : Type*} (f : α → γ) (T : α ≃ β)
    {A : ℕ → α} {Ahat : ℕ → β} (hA : ∀ K, Ahat K = T (A K)) (K : ℕ) :
    (f ∘ T.symm) (Ahat K) = f (A K) :=
  invariance_of_equivariance f T (hA K)

/-- Value identity under translation: `translateObj v f (x + v) = f x`. -/
theorem translateObj_apply_add {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    translateObj v f (x + v) = f x := by
  simp [translateObj_apply]

/-- Value identity under an orthogonal transformation: `orthObj P f (orthMap P x) = f x`. -/
theorem orthObj_apply_orthMap {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    orthObj P f (orthMap P x) = f x := by
  rw [orthObj_apply, orthMap_transpose_orthMap hP]

/-- Value identity under a permutation: `permObj σ f (permMap σ x) = f x`. -/
theorem permObj_apply_permMap {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    permObj σ f (permMap σ x) = f x := by
  rw [permObj_apply, permMap_inv_permMap]

/-- Value identity under nonzero geometric rescaling: `geomScaleObj c f (c • x) = f x`. -/
theorem geomScaleObj_apply_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    geomScaleObj c f (c • x) = f x := by
  simp [geomScaleObj_apply, inv_smul_smul₀ hc]

end Transformations

/-! ### Derivative Transformation Laws -/

section Derivatives

private noncomputable def orthEquiv {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨P, hP⟩

private lemma orthEquiv_apply {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    orthEquiv hP x = orthMap P x :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv_apply ⟨P, hP⟩ x

private lemma orthEquiv_symm_apply {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (orthEquiv hP).symm x = orthMap Pᵀ x := by
  rw [orthEquiv, ← Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.UnitaryGroup.inv_val]
  rfl

private lemma fderiv_comp_sub_right {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (v x : E) :
    fderiv ℝ (fun y ↦ f (y - v)) x = fderiv ℝ f (x - v) := by
  simpa [sub_eq_add_neg] using fderiv_comp_add_right (𝕜 := ℝ) (f := f) (-v) (x := x)

private lemma gradient_translateObj_all {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ∇ (translateObj v f) y = ∇ f (y - v) := by
  rw [gradient, gradient, translateObj_def, fderiv_comp_sub_right]

/-- Translation invariance of the gradient: `∇ (translateObj v f) (x + v) = ∇ f x`. -/
theorem gradient_translateObj {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (translateObj v f) (x + v) = ∇ f x := by
  rw [gradient_translateObj_all, add_sub_cancel_right]

/-- Translation invariance of the Hessian operator. -/
theorem hessianOperator_translateObj {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianOperator (translateObj v f) (x + v) = TauCeti.hessianOperator f x := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
  have hgrad : ∇ (translateObj v f) = fun y ↦ ∇ f (y - v) :=
    funext (gradient_translateObj_all v f)
  rw [hgrad, fderiv_comp_sub_right, add_sub_cancel_right]

/-- Translation invariance of the coordinate Hessian matrix. -/
theorem hessianMatrix_translateObj {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (translateObj v f) (x + v) = hessianMatrix f x := by
  rw [hessianMatrix_def, hessianMatrix_def, hessianOperator_translateObj]

private lemma gradient_orthObj_all {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∇ (orthObj P f) y = orthMap P (∇ f (orthMap Pᵀ y)) := by
  let U := orthEquiv hP
  have hfun : orthObj P f = f ∘ U.symm := by
    ext z
    simp [orthObj_apply, U, orthEquiv_symm_apply]
  rw [hfun, TauCeti.gradient_comp_linearIsometryEquiv_right U.symm f y,
    LinearIsometryEquiv.symm_symm]
  simp [U, orthEquiv_apply, orthEquiv_symm_apply]

/-- Orthogonal equivariance of the gradient: `∇ (orthObj P f) (orthMap P x) = orthMap P (∇ f x)`.
-/
theorem gradient_orthObj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (orthObj P f) (orthMap P x) = orthMap P (∇ f x) := by
  rw [gradient_orthObj_all hP, orthMap_transpose_orthMap hP]

/-- Orthogonal conjugation law for the Hessian operator. -/
theorem hessianOperator_orthObj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianOperator (orthObj P f) (orthMap P x) =
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨P, hP⟩).toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
        ((TauCeti.hessianOperator f x).comp
          ((Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨P, hP⟩).symm.toContinuousLinearEquiv :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) := by
  let U := orthEquiv hP
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
  have hgrad : ∇ (orthObj P f) = U ∘ (∇ f ∘ U.symm) := by
    ext y i
    rw [gradient_orthObj_all hP]
    simp [U, orthEquiv_apply, orthEquiv_symm_apply]
  have hx : orthMap P x = U x := (orthEquiv_apply hP x).symm
  rw [hgrad, hx, U.comp_fderiv, ← LinearIsometryEquiv.coe_toContinuousLinearEquiv U.symm,
    ContinuousLinearEquiv.comp_right_fderiv]
  rw [show (U.symm.toContinuousLinearEquiv) (U x) = U.symm (U x) from rfl, U.symm_apply_apply]
  rfl

/-- Orthogonal conjugation law for the coordinate Hessian matrix:
`hessianMatrix (orthObj P f) (orthMap P x) = P * hessianMatrix f x * Pᵀ`. -/
theorem hessianMatrix_orthObj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (orthObj P f) (orthMap P x) = P * hessianMatrix f x * Pᵀ := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_hessianMatrix, hessianOperator_orthObj hP]
  ext v i
  change (((orthEquiv hP) (TauCeti.hessianOperator f x ((orthEquiv hP).symm v))).ofLp) i =
    (((P * hessianMatrix f x * Pᵀ).toEuclideanLin v).ofLp) i
  have hmat := hessianMatrix_mulVec f x ((orthEquiv hP).symm v)
  rw [orthEquiv_apply, orthMap_def, WithLp.ofLp_toLp, ← hmat, orthEquiv_symm_apply, orthMap_def,
    WithLp.ofLp_toLp, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Permutation equivariance of the gradient:
`∇ (permObj σ f) (permMap σ x) = permMap σ (∇ f x)`. -/
theorem gradient_permObj {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (permObj σ f) (permMap σ x) = permMap σ (∇ f x) := by
  rw [permObj_eq_orthObj, permMap_def]
  exact gradient_orthObj (Matrix.permMatrix_mem_orthogonalGroup ℝ σ) f x

/-- Permutation conjugation law for the Hessian operator. -/
theorem hessianOperator_permObj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianOperator (permObj σ f) (permMap σ x) =
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv
          ⟨σ.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ⟩).toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
        ((TauCeti.hessianOperator f x).comp
          (((Matrix.UnitaryGroup.toLinearIsometryEquiv
            ⟨σ.permMatrix ℝ,
              Matrix.permMatrix_mem_orthogonalGroup ℝ σ⟩).symm.toContinuousLinearEquiv :
              EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))) := by
  rw [permObj_eq_orthObj, permMap_def]
  exact hessianOperator_orthObj (Matrix.permMatrix_mem_orthogonalGroup ℝ σ) f x

/-- Permutation conjugation law for the coordinate Hessian matrix. -/
theorem hessianMatrix_permObj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (permObj σ f) (permMap σ x) =
      σ.permMatrix ℝ * hessianMatrix f x * (σ.permMatrix ℝ)ᵀ := by
  rw [permObj_eq_orthObj, permMap_def]
  exact hessianMatrix_orthObj (Matrix.permMatrix_mem_orthogonalGroup ℝ σ) f x

private lemma gradient_geomScaleObj_all {n : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∇ (geomScaleObj c f) y = c⁻¹ • ∇ f (c⁻¹ • y) := by
  rw [gradient, gradient, geomScaleObj_def]
  have hf : fderiv ℝ (fun z ↦ f (c⁻¹ • z)) y = c⁻¹ • fderiv ℝ f (c⁻¹ • y) :=
    fderiv_comp_smul c⁻¹
  rw [hf, map_smul]

/-- Geometric rescaling law for the gradient:
`∇ (geomScaleObj c f) (c • x) = c⁻¹ • ∇ f x` for `c ≠ 0`. -/
theorem gradient_geomScaleObj {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (geomScaleObj c f) (c • x) = c⁻¹ • ∇ f x := by
  rw [gradient_geomScaleObj_all, inv_smul_smul₀ hc]

/-- Geometric rescaling law for the Hessian operator:
`TauCeti.hessianOperator (geomScaleObj c f) (c • x) = (c ^ 2)⁻¹ • TauCeti.hessianOperator f x`.
-/
theorem hessianOperator_geomScaleObj {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianOperator (geomScaleObj c f) (c • x) =
      (c ^ 2)⁻¹ • TauCeti.hessianOperator f x := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
  have hgrad : ∇ (geomScaleObj c f) = c⁻¹ • fun y ↦ ∇ f (c⁻¹ • y) :=
    funext (gradient_geomScaleObj_all c f)
  rw [hgrad, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul (f := ∇ f) c⁻¹]
  rw [inv_smul_smul₀ hc, smul_smul, ← mul_inv, ← sq]

/-- Geometric rescaling law for the coordinate Hessian matrix:
`hessianMatrix (geomScaleObj c f) (c • x) = (c ^ 2)⁻¹ • hessianMatrix f x`. -/
theorem hessianMatrix_geomScaleObj {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (geomScaleObj c f) (c • x) = (c ^ 2)⁻¹ • hessianMatrix f x := by
  rw [hessianMatrix_def, hessianMatrix_def, hessianOperator_geomScaleObj hc]
  rfl

/-- Function rescaling law for the gradient: `∇ (funcScaleObj c f) x = c • ∇ f x`. -/
theorem gradient_funcScaleObj {n : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (funcScaleObj c f) x = c • ∇ f x := by
  have hfun : funcScaleObj c f = c • f := rfl
  rw [hfun, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]

/-- Function rescaling law for the Hessian operator:
`TauCeti.hessianOperator (funcScaleObj c f) x = c • TauCeti.hessianOperator f x`. -/
theorem hessianOperator_funcScaleObj {n : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianOperator (funcScaleObj c f) x = c • TauCeti.hessianOperator f x := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
  have hgrad : ∇ (funcScaleObj c f) = c • ∇ f := funext (gradient_funcScaleObj c f)
  rw [hgrad, fderiv_const_smul_field, Pi.smul_apply]

/-- Function rescaling law for the coordinate Hessian matrix:
`hessianMatrix (funcScaleObj c f) x = c • hessianMatrix f x`. -/
theorem hessianMatrix_funcScaleObj {n : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (funcScaleObj c f) x = c • hessianMatrix f x := by
  rw [hessianMatrix_def, hessianMatrix_def, hessianOperator_funcScaleObj]
  rfl

end Derivatives

/-! ### Telescoping Identity, Zaheer Equivariance, and Orthogonal Obstruction -/

section EquivarianceAndObstruction

/-- Telescoping characterization of translation equivariance after `K` steps: if
`xhat 0 = x 0 + v`, then `xhat K = x K + v` holds if and only if the cumulative increments agree.
-/
theorem eq_add_iff_sum_sub_eq {n : ℕ} (x xhat : ℕ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (hx0 : xhat 0 = x 0 + v) (K : ℕ) :
    xhat K = x K + v ↔
      ∑ k ∈ Finset.range K, (xhat (k + 1) - xhat k) =
        ∑ k ∈ Finset.range K, (x (k + 1) - x k) := by
  rw [Finset.sum_range_sub (fun k ↦ xhat k) K, Finset.sum_range_sub (fun k ↦ x k) K, hx0]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    have hadd := congrArg (· + (x 0 + v)) h
    simpa [sub_add_cancel] using hadd.trans (by abel)

private lemma permMatrix_single_comp {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    ((Pi.single (σ k) (1 : ℝ)) ∘ σ) = Pi.single k 1 := by
  ext j
  simp [Function.comp_apply, Pi.single_apply, σ.injective.eq_iff]

/-- Zaheer–Ravanbakhsh–Poczos–Salakhutdinov characterization of permutation-equivariant linear
maps: an `n × n` real matrix `M` commutes with all coordinate permutations if and only if
`M = a • I + b • (11ᵀ)`. -/
theorem permEquivariant_matrix_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (∀ σ : Equiv.Perm (Fin n), ∀ v : Fin n → ℝ, M *ᵥ (v ∘ σ) = (M *ᵥ v) ∘ σ) ↔
      ∃ a b : ℝ, M = a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • Matrix.of (fun _ _ ↦ 1) := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · have hn : n = 0 := by omega
      subst hn
      refine ⟨0, 0, Matrix.ext fun i _ ↦ Fin.elim0 i⟩
    · refine ⟨M 0 0, 0, Matrix.ext fun i j ↦ ?_⟩
      fin_cases i; fin_cases j
      simp
    · let i₀ : Fin n := ⟨0, by omega⟩
      let i₁ : Fin n := ⟨1, by omega⟩
      have h01 : i₀ ≠ i₁ := by
        intro hEq
        have hv := congrArg Fin.val hEq
        norm_num [i₀, i₁] at hv
      have hconj : ∀ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, M (σ i) (σ j) = M i j := by
        intro σ i j
        have hv := congrFun (h σ (Pi.single (σ j) (1 : ℝ))) i
        rw [permMatrix_single_comp] at hv
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hv.symm
      refine ⟨M i₀ i₀ - M i₀ i₁, M i₀ i₁, Matrix.ext fun i j ↦ ?_⟩
      by_cases hij : i = j
      · subst hij
        have hdiag := hconj (Equiv.swap i₀ i) i₀ i₀
        simp only [Equiv.swap_apply_left] at hdiag
        simp [hdiag]
      · let σ₁ := Equiv.swap i₀ i
        let k := σ₁ i₁
        have hki : k ≠ i := by
          intro hEq
          apply h01
          apply σ₁.injective
          simp [k, σ₁, hEq]
        let σ := Equiv.swap k j * σ₁
        have hσ0 : σ i₀ = i := by
          simp [σ, σ₁, Equiv.swap_apply_of_ne_of_ne hki.symm hij]
        have hσ1 : σ i₁ = j := by
          simp [σ, k]
        have hoff := hconj σ i₀ i₁
        rw [hσ0, hσ1] at hoff
        simp [hij, hoff]
  · rintro ⟨a, b, rfl⟩ σ v
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply, one_mul]
    rw [Equiv.sum_comp σ v]

/-- Uniqueness of the scalar decomposition `a • I + b • (11ᵀ)` when `2 ≤ n`. -/
theorem permEquivariant_matrix_unique {n : ℕ} (hn : 2 ≤ n) {a₁ b₁ a₂ b₂ : ℝ}
    (h : a₁ • (1 : Matrix (Fin n) (Fin n) ℝ) + b₁ • Matrix.of (fun _ _ ↦ 1) =
      a₂ • (1 : Matrix (Fin n) (Fin n) ℝ) + b₂ • Matrix.of (fun _ _ ↦ 1)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro hEq
    have hv := congrArg Fin.val hEq
    norm_num [i₀, i₁] at hv
  have hb := congrFun (congrFun h i₀) i₁
  have ha := congrFun (congrFun h i₀) i₀
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, h01, ↓reduceIte,
    smul_eq_mul, mul_zero, zero_add, Matrix.of_apply, mul_one] at hb
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
    smul_eq_mul, mul_one, Matrix.of_apply] at ha
  exact ⟨by linarith, hb⟩

/-- Affine Zaheer characterization: `v ↦ M *ᵥ v + β` is permutation equivariant if and only if
`M = a • I + b • (11ᵀ)` and the bias `β` is constant across coordinates. -/
theorem permEquivariant_affine_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (β : Fin n → ℝ) :
    (∀ σ : Equiv.Perm (Fin n), ∀ v : Fin n → ℝ,
      M *ᵥ (v ∘ σ) + β = (M *ᵥ v + β) ∘ σ) ↔
      (∃ a b : ℝ, M = a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • Matrix.of (fun _ _ ↦ 1)) ∧
        (∃ c : ℝ, β = fun _ ↦ c) := by
  constructor
  · intro h
    have hβ : ∀ σ : Equiv.Perm (Fin n), β = β ∘ σ := by
      intro σ
      have h0 := h σ 0
      rw [show ((0 : Fin n → ℝ) ∘ ⇑σ) = 0 from rfl, Matrix.mulVec_zero, zero_add] at h0
      exact h0
    have hconst : ∃ c : ℝ, β = fun _ ↦ c := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, funext fun i ↦ Fin.elim0 i⟩
      · refine ⟨β ⟨0, hn⟩, funext fun i ↦ ?_⟩
        have h0 := congrFun (hβ (Equiv.swap ⟨0, hn⟩ i)) ⟨0, hn⟩
        simpa using h0.symm
    obtain ⟨c, hc⟩ := hconst
    refine ⟨(permEquivariant_matrix_iff M).1 fun σ v ↦ ?_, ⟨c, hc⟩⟩
    have hv := h σ v
    rw [hc] at hv
    ext i
    have hvi := congrFun hv i
    simpa [Function.comp_apply] using hvi
  · rintro ⟨hM, ⟨c, rfl⟩⟩ σ v
    have hm := (permEquivariant_matrix_iff M).2 hM σ v
    ext i
    simpa [Function.comp_apply] using congrArg (· i) hm

/-- Positive scaling equivariance of an affine map `v ↦ M *ᵥ v + β` forces the bias `β` to
vanish. -/
theorem zero_bias_of_posHom {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (β : Fin n → ℝ)
    (hscale : ∀ t : ℝ, 0 < t → ∀ v : Fin n → ℝ,
      M *ᵥ (t • v) + β = t • (M *ᵥ v + β)) :
    β = 0 := by
  have h2 := hscale 2 (by norm_num) 0
  simp only [smul_zero, Matrix.mulVec_zero, zero_add] at h2
  ext i
  have hi := congrFun h2 i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  change β i = 0
  linarith

/-- Full Zaheer characterization with positive scaling equivariance: an affine map
`v ↦ M *ᵥ v + β` is both permutation equivariant and positively homogeneous if and only if
`M = a • I + b • (11ᵀ)` and `β = 0`. -/
theorem permEquivariant_affine_posHom_iff {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (β : Fin n → ℝ) :
    ((∀ σ : Equiv.Perm (Fin n), ∀ v : Fin n → ℝ,
        M *ᵥ (v ∘ σ) + β = (M *ᵥ v + β) ∘ σ) ∧
      (∀ t : ℝ, 0 < t → ∀ v : Fin n → ℝ,
        M *ᵥ (t • v) + β = t • (M *ᵥ v + β))) ↔
      (∃ a b : ℝ, M = a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • Matrix.of (fun _ _ ↦ 1)) ∧
        β = 0 := by
  constructor
  · rintro ⟨hperm, hscale⟩
    exact ⟨((permEquivariant_affine_iff M β).1 hperm).1, zero_bias_of_posHom M β hscale⟩
  · rintro ⟨hM, rfl⟩
    refine ⟨fun σ v ↦ ?_, fun t _ v ↦ ?_⟩
    · simp only [add_zero]
      exact (permEquivariant_matrix_iff M).2 hM σ v
    · simp only [add_zero, Matrix.mulVec_smul]

private noncomputable def twoDimRotMatrix (n : ℕ) (hn : 2 ≤ n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let r : ℝ := Real.sqrt (t ^ 2 + 1)
  Matrix.of fun i j ↦
    if i = i₀ ∧ j = i₀ then t / r
    else if i = i₀ ∧ j = i₁ then 1 / r
    else if i = i₁ ∧ j = i₀ then -1 / r
    else if i = i₁ ∧ j = i₁ then t / r
    else if i = j ∧ i ≠ i₀ ∧ i ≠ i₁ then 1
    else 0

private lemma twoDimRotMatrix_i0_i0 (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    twoDimRotMatrix n hn t ⟨0, by omega⟩ ⟨0, by omega⟩ = t / Real.sqrt (t ^ 2 + 1) := by
  simp [twoDimRotMatrix]

private lemma twoDimRotMatrix_i0_i1 (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    twoDimRotMatrix n hn t ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 / Real.sqrt (t ^ 2 + 1) := by
  simp [twoDimRotMatrix]

private lemma twoDimRotMatrix_i1_i0 (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    twoDimRotMatrix n hn t ⟨1, by omega⟩ ⟨0, by omega⟩ = -1 / Real.sqrt (t ^ 2 + 1) := by
  have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    norm_num at this
  simp [twoDimRotMatrix, h10]

private lemma twoDimRotMatrix_i1_i1 (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    twoDimRotMatrix n hn t ⟨1, by omega⟩ ⟨1, by omega⟩ = t / Real.sqrt (t ^ 2 + 1) := by
  have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    norm_num at this
  simp [twoDimRotMatrix, h10]

private lemma twoDimRotMatrix_i0_rest (n : ℕ) (hn : 2 ≤ n) (t : ℝ) {j : Fin n}
    (hj0 : j ≠ ⟨0, by omega⟩) (hj1 : j ≠ ⟨1, by omega⟩) :
    twoDimRotMatrix n hn t ⟨0, by omega⟩ j = 0 := by
  simp [twoDimRotMatrix, hj0, hj1]

private lemma twoDimRotMatrix_i1_rest (n : ℕ) (hn : 2 ≤ n) (t : ℝ) {j : Fin n}
    (hj0 : j ≠ ⟨0, by omega⟩) (hj1 : j ≠ ⟨1, by omega⟩) :
    twoDimRotMatrix n hn t ⟨1, by omega⟩ j = 0 := by
  have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    norm_num at this
  simp [twoDimRotMatrix, h10, hj0, hj1]

private lemma twoDimRotMatrix_rest_i0 (n : ℕ) (hn : 2 ≤ n) (t : ℝ) {i : Fin n}
    (hi0 : i ≠ ⟨0, by omega⟩) (hi1 : i ≠ ⟨1, by omega⟩) :
    twoDimRotMatrix n hn t i ⟨0, by omega⟩ = 0 := by
  simp [twoDimRotMatrix, hi0, hi1]

private lemma twoDimRotMatrix_rest_i1 (n : ℕ) (hn : 2 ≤ n) (t : ℝ) {i : Fin n}
    (hi0 : i ≠ ⟨0, by omega⟩) (hi1 : i ≠ ⟨1, by omega⟩) :
    twoDimRotMatrix n hn t i ⟨1, by omega⟩ = 0 := by
  simp [twoDimRotMatrix, hi0, hi1]

private lemma twoDimRotMatrix_rest (n : ℕ) (hn : 2 ≤ n) (t : ℝ) {i : Fin n}
    (hi0 : i ≠ ⟨0, by omega⟩) (hi1 : i ≠ ⟨1, by omega⟩) (j : Fin n) :
    twoDimRotMatrix n hn t i j = if i = j then 1 else 0 := by
  simp [twoDimRotMatrix, hi0, hi1]

private lemma twoDimRotMatrix_col_rest (n : ℕ) (hn : 2 ≤ n) (t : ℝ) {j : Fin n}
    (hj0 : j ≠ ⟨0, by omega⟩) (hj1 : j ≠ ⟨1, by omega⟩) (i : Fin n) :
    twoDimRotMatrix n hn t i j = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [twoDimRotMatrix, hj0, hj1]
  · simp [twoDimRotMatrix, hij, hj0, hj1]

private lemma sum_fin_split_pair {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (f : Fin n → ℝ) :
    (∑ j : Fin n, f j) = f i₀ + f i₁ + ∑ j ∈ (Finset.univ.erase i₀).erase i₁, f j := by
  have hi₁ : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i₁⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀),
    ← Finset.add_sum_erase (Finset.univ.erase i₀) f hi₁, add_assoc]

private lemma twoDimRotMatrix_mem_orthogonalGroup (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    twoDimRotMatrix n hn t ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let r : ℝ := Real.sqrt (t ^ 2 + 1)
  have hr2 : r ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hne : i₀ ≠ i₁ := by
    intro hEq
    have hv := congrArg Fin.val hEq
    norm_num [i₀, i₁] at hv
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_pow two_ne_zero] at hr2
    nlinarith [sq_nonneg t]
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ j : Fin n, twoDimRotMatrix n hn t i j * twoDimRotMatrix n hn t k j =
    if i = k then 1 else 0
  by_cases hi0 : i = i₀
  · subst hi0
    rw [sum_fin_split_pair hne]
    have hsum0 : ∑ j ∈ (Finset.univ.erase i₀).erase i₁,
        twoDimRotMatrix n hn t i₀ j * twoDimRotMatrix n hn t k j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ i₁ := (Finset.mem_erase.1 hj).1
      have hj0 : j ≠ i₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
      rw [twoDimRotMatrix_i0_rest n hn t hj0 hj1, zero_mul]
    rw [hsum0, add_zero]
    by_cases hk0 : k = i₀
    · subst hk0
      rw [twoDimRotMatrix_i0_i0, twoDimRotMatrix_i0_i1]
      simp only [↓reduceIte]
      change (t / r) * (t / r) + (1 / r) * (1 / r) = 1
      field_simp [hr_ne]
      exact hr2.symm
    · by_cases hk1 : k = i₁
      · subst hk1
        rw [twoDimRotMatrix_i0_i0, twoDimRotMatrix_i0_i1, twoDimRotMatrix_i1_i0,
          twoDimRotMatrix_i1_i1]
        simp only [hne, ↓reduceIte]
        ring
      · rw [twoDimRotMatrix_rest_i0 n hn t hk0 hk1,
          twoDimRotMatrix_rest_i1 n hn t hk0 hk1]
        simp [Ne.symm hk0]
  · by_cases hi1 : i = i₁
    · subst hi1
      rw [sum_fin_split_pair hne]
      have hsum0 : ∑ j ∈ (Finset.univ.erase i₀).erase i₁,
          twoDimRotMatrix n hn t i₁ j * twoDimRotMatrix n hn t k j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : j ≠ i₁ := (Finset.mem_erase.1 hj).1
        have hj0 : j ≠ i₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
        rw [twoDimRotMatrix_i1_rest n hn t hj0 hj1, zero_mul]
      rw [hsum0, add_zero]
      by_cases hk0 : k = i₀
      · subst hk0
        rw [twoDimRotMatrix_i1_i0, twoDimRotMatrix_i1_i1, twoDimRotMatrix_i0_i0,
          twoDimRotMatrix_i0_i1]
        simp only [hne.symm, ↓reduceIte]
        ring
      · by_cases hk1 : k = i₁
        · subst hk1
          rw [twoDimRotMatrix_i1_i0, twoDimRotMatrix_i1_i1]
          simp only [↓reduceIte]
          change (-1 / r) * (-1 / r) + (t / r) * (t / r) = 1
          field_simp [hr_ne]
          linarith [hr2]
        · rw [twoDimRotMatrix_rest_i0 n hn t hk0 hk1,
            twoDimRotMatrix_rest_i1 n hn t hk0 hk1]
          simp [Ne.symm hk1]
    · simp_rw [twoDimRotMatrix_rest n hn t hi0 hi1]
      rw [Finset.sum_eq_single i]
      · simp [twoDimRotMatrix_col_rest n hn t hi0 hi1 k, eq_comm]
      · intro j _ hji
        simp [hji.symm]
      · intro hi_mem
        exact False.elim (hi_mem (Finset.mem_univ i))

/-- Characterization of coordinate-wise orthogonal equivariance (`2 ≤ n`): a scalar activation
`σ : ℝ → ℝ` satisfies `σ ∘ (P *ᵥ y) = P *ᵥ (σ ∘ y)` for all `P ∈ O(n)` and `y ∈ ℝ^n` if and only
if `σ` is linear (`∃ a : ℝ, ∀ t, σ t = a * t`). -/
theorem coordwise_orthEquiv_iff_linear {n : ℕ} (hn : 2 ≤ n) (σ : ℝ → ℝ) :
    (∀ P ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ y : Fin n → ℝ,
      (fun i ↦ σ ((P *ᵥ y) i)) = P *ᵥ (fun i ↦ σ (y i))) ↔
      ∃ a : ℝ, ∀ t : ℝ, σ t = a * t := by
  constructor
  · intro h
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by
      intro hEq
      have hv := congrArg Fin.val hEq
      norm_num [i₀, i₁] at hv
    have hneg_mem : (-1 : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      simp
    have h0 : σ 0 = 0 := by
      have hz := congrFun (h (-1) hneg_mem 0) i₀
      simp only [Matrix.mulVec_zero, Pi.zero_apply, Matrix.neg_mulVec, Matrix.one_mulVec,
        Pi.neg_apply] at hz
      linarith
    refine ⟨σ 1, fun t ↦ ?_⟩
    let P := twoDimRotMatrix n hn t
    let r : ℝ := Real.sqrt (t ^ 2 + 1)
    have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
    let y : Fin n → ℝ := fun j ↦ if j = i₀ then t else if j = i₁ then 1 else 0
    have hPy : (P *ᵥ y) i₁ = 0 := by
      rw [Matrix.mulVec, dotProduct, sum_fin_split_pair h01]
      have hrest : ∑ j ∈ (Finset.univ.erase i₀).erase i₁, P i₁ j * y j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : j ≠ i₁ := (Finset.mem_erase.1 hj).1
        have hj0 : j ≠ i₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
        simp [y, hj0, hj1]
      rw [hrest, add_zero]
      have hy0 : y i₀ = t := by simp [y]
      have hy1 : y i₁ = 1 := by simp [y, h01.symm]
      dsimp only [P]
      rw [hy0, hy1, twoDimRotMatrix_i1_i0, twoDimRotMatrix_i1_i1]
      ring
    have hPσy : (P *ᵥ (fun j ↦ σ (y j))) i₁ = (-1 / r) * σ t + (t / r) * σ 1 := by
      rw [Matrix.mulVec, dotProduct, sum_fin_split_pair h01]
      have hrest : ∑ j ∈ (Finset.univ.erase i₀).erase i₁, P i₁ j * σ (y j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : j ≠ i₁ := (Finset.mem_erase.1 hj).1
        have hj0 : j ≠ i₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
        simp [y, hj0, hj1, h0]
      rw [hrest, add_zero]
      have hy0 : y i₀ = t := by simp [y]
      have hy1 : y i₁ = 1 := by simp [y, h01.symm]
      dsimp only [P]
      rw [hy0, hy1, twoDimRotMatrix_i1_i0, twoDimRotMatrix_i1_i1]
    have heq := congrFun (h P (twoDimRotMatrix_mem_orthogonalGroup n hn t) y) i₁
    rw [hPy, h0, hPσy] at heq
    have hmul := congrArg (r * ·) heq
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hlin : 0 = -σ t + t * σ 1 := by
      calc
        0 = r * 0 := (mul_zero r).symm
        _ = r * ((-1 / r) * σ t + (t / r) * σ 1) := hmul
        _ = -σ t + t * σ 1 := by field_simp [hr_ne]
    linarith
  · rintro ⟨a, ha⟩ P _ y
    ext i
    simp [ha, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

/-- For `2 ≤ n`, coordinate-wise `NeuralNetwork.relu` is not orthogonally equivariant. -/
theorem not_orthEquiv_coordwise_relu {n : ℕ} (hn : 2 ≤ n) :
    ¬ (∀ P ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ y : Fin n → ℝ,
      (fun i ↦ NeuralNetwork.relu ((P *ᵥ y) i)) =
        P *ᵥ (fun i ↦ NeuralNetwork.relu (y i))) := by
  intro h
  obtain ⟨a, ha⟩ := (coordwise_orthEquiv_iff_linear hn NeuralNetwork.relu).1 h
  have h1 : (1 : ℝ) = a * 1 := by
    simpa [NeuralNetwork.relu_eq_self_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] using ha 1
  have hm1 : (0 : ℝ) = a * (-1) := by
    simpa [NeuralNetwork.relu_eq_zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)] using ha (-1)
  linarith

/-- Concrete two-dimensional counterexample showing coordinate-wise `NeuralNetwork.relu` fails
orthogonal equivariance. -/
theorem not_orthEquiv_coordwise_relu_fin2 :
    ∃ P ∈ Matrix.orthogonalGroup (Fin 2) ℝ, ∃ y : Fin 2 → ℝ,
      (fun i ↦ NeuralNetwork.relu ((P *ᵥ y) i)) ≠
        P *ᵥ (fun i ↦ NeuralNetwork.relu (y i)) := by
  by_contra h
  push Not at h
  exact not_orthEquiv_coordwise_relu (n := 2) le_rfl h

/-- A zero-bias fully connected layer `y ↦ relu (W *ᵥ y)` fails orthogonal equivariance whenever
`W ≠ 0`. -/
theorem not_orthEquiv_fcReluLayer {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ≠ 0) :
    ¬ (∀ P ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ y : Fin n → ℝ,
      (fun i ↦ NeuralNetwork.relu ((W *ᵥ (P *ᵥ y)) i)) =
        P *ᵥ (fun i ↦ NeuralNetwork.relu ((W *ᵥ y) i))) := by
  intro h
  have hneg_mem : (-1 : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp
  apply hW
  ext i j
  have heq := congrFun (h (-1) hneg_mem (Pi.single j 1)) i
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg, Pi.neg_apply] at heq
  have hnonneg₁ : 0 ≤ NeuralNetwork.relu (-(W *ᵥ Pi.single j 1) i) :=
    NeuralNetwork.relu_nonneg _
  have hnonneg₂ : 0 ≤ NeuralNetwork.relu ((W *ᵥ Pi.single j 1) i) :=
    NeuralNetwork.relu_nonneg _
  have hz₁ : NeuralNetwork.relu ((W *ᵥ Pi.single j 1) i) = 0 := by linarith
  have hz₂ : NeuralNetwork.relu (-(W *ᵥ Pi.single j 1) i) = 0 := by linarith
  have hsub := NeuralNetwork.relu_sub_relu_neg ((W *ᵥ Pi.single j 1) i)
  rw [hz₁, hz₂, sub_zero] at hsub
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hsub.symm

/-- A coordinate-wise fully connected layer with `NeuralNetwork.relu` operating across `n ≥ 1`
problem coordinates fails orthogonal equivariance whenever `W ≠ 0`. -/
theorem not_orthEquiv_coordwiseFcReluLayer {n m d : ℕ} (hn : 1 ≤ n)
    {W : Matrix (Fin m) (Fin d) ℝ} (hW : W ≠ 0) :
    ¬ (∀ P ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ X : Fin n → Fin d → ℝ, ∀ j : Fin m,
      (fun i ↦ NeuralNetwork.relu ((W *ᵥ (fun k ↦ (P *ᵥ (fun r ↦ X r k)) i)) j)) =
        P *ᵥ (fun i ↦ NeuralNetwork.relu ((W *ᵥ X i) j))) := by
  intro h
  have hneg_mem : (-1 : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp
  apply hW
  ext j l
  let i₀ : Fin n := ⟨0, hn⟩
  let v : Fin d → ℝ := Pi.single l 1
  let X : Fin n → Fin d → ℝ := fun _ ↦ v
  have heq := congrFun (h (-1) hneg_mem X j) i₀
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply] at heq
  change NeuralNetwork.relu ((W *ᵥ (-X i₀)) j) = -NeuralNetwork.relu ((W *ᵥ X i₀) j) at heq
  rw [Matrix.mulVec_neg, Pi.neg_apply] at heq
  have hnonneg₁ : 0 ≤ NeuralNetwork.relu (-(W *ᵥ X i₀) j) := NeuralNetwork.relu_nonneg _
  have hnonneg₂ : 0 ≤ NeuralNetwork.relu ((W *ᵥ X i₀) j) := NeuralNetwork.relu_nonneg _
  have hz₁ : NeuralNetwork.relu ((W *ᵥ X i₀) j) = 0 := by linarith
  have hz₂ : NeuralNetwork.relu (-(W *ᵥ X i₀) j) = 0 := by linarith
  have hsub := NeuralNetwork.relu_sub_relu_neg ((W *ᵥ X i₀) j)
  rw [hz₁, hz₂, sub_zero] at hsub
  simpa [X, v, Matrix.mulVec, dotProduct, Pi.single_apply] using hsub.symm

/-- Every coordinate-wise activation `σ_act : ℝ → ℝ` commutes with every permutation matrix. -/
theorem coordwise_permEquiv {n : ℕ} (σ_act : ℝ → ℝ) (τ : Equiv.Perm (Fin n))
    (y : Fin n → ℝ) :
    (fun i ↦ σ_act ((τ.permMatrix ℝ *ᵥ y) i)) =
      τ.permMatrix ℝ *ᵥ (fun i ↦ σ_act (y i)) := by
  simp only [Matrix.permMatrix_mulVec]
  rfl

/-- Coordinate-wise activation commutes with `permMap` on `EuclideanSpace ℝ (Fin n)`. -/
theorem coordwise_permMap {n : ℕ} (σ_act : ℝ → ℝ) (τ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (fun i ↦ σ_act (permMap τ x i)) =
      permMap τ (WithLp.toLp 2 (fun i ↦ σ_act (x i))) := by
  ext i
  simp [permMap_apply]

/-- A coordinate-wise fully connected layer with any activation `σ_act` is permutation equivariant
across the problem coordinates. -/
theorem coordwiseFc_permEquiv {n m d : ℕ} (σ_act : ℝ → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (τ : Equiv.Perm (Fin n)) (X : Fin n → Fin d → ℝ) (j : Fin m) :
    (fun i ↦ σ_act ((W *ᵥ (fun k ↦ (τ.permMatrix ℝ *ᵥ (fun r ↦ X r k)) i)) j)) =
      τ.permMatrix ℝ *ᵥ (fun i ↦ σ_act ((W *ᵥ X i) j)) := by
  ext i
  simp [Matrix.permMatrix_mulVec]

end EquivarianceAndObstruction

end Papers.arxiv_2405_18222
