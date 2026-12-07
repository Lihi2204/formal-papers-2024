module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blixt, Alejandro Jiménez Cano, Aneta
   Wojnar, "Foliation-generating observers under Lorentz transformations", arXiv:2408.16513
   (v2), https://arxiv.org/abs/2408.16513, DOI: https://doi.org/10.3390/sym16101384. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16513.Kinematics
public import Papers.arxiv_2408_16513.ChartMetrics

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Tetrads, Inter-Observer Kinematic Relations, and Lorentz Foliation Conditions

This module formalizes `(m + 1)`-dimensional orthonormal tetrads, dual cotetrads, local Lorentz
transformations, the kinematic transformation laws relating two observer `n`-fields, and the
foliation preservation conditions under local Lorentz rotations and boosts in Blixt, Jiménez Cano,
and Wojnar, *Foliation-generating observers under Lorentz transformations* (`arXiv:2408.16513v2`),
on any smooth pseudo-Riemannian manifold `(M, g)` modelled on a real normed space `E` under
standard Lean axioms.

## Main declarations

* `minkowskiDiag`, `minkowskiEta`, `IsLorentzMatrix`, `IsPureLorentzRotation`: the `(m + 1) ×
  (m + 1)` Minkowski metric matrix `η = diag(-1, 1, ..., 1)`, the Lorentz matrix condition
  `Λᵀ η Λ = η`, and pure spatial Lorentz rotations.
* `det_eq_neg_sq_det_cotetrad`, `sqrt_neg_det_eq_abs_det_cotetrad`: the metric-determinant and
  volume-element identity `√(-det G) = |det E|`.
* `OrthonormalTetrad`, `OrthonormalTetrad.cotetrad`, `OrthonormalTetrad.toBasis`,
  `OrthonormalTetrad.observer`, `OrthonormalTetrad.lorentzTransform`,
  `OrthonormalTetrad.lorentzBoostSection`, `OrthonormalTetrad.lorentzEndo`: smooth orthonormal
  frames, dual coframes, completeness and metric reconstruction, associated observer `u = e₀`,
  local Lorentz transformations `\tilde{e}_A = Λ^B_A e_B`, and the spacetime endomorphism
  `ξ^μ_ν = e_B^μ Λ^B_C E^C_ν`.
* `relFactor`, `relBoost`, `ObserverField.ofDecomp`: canonical orthogonal splitting
  `\tilde{u} = f u + b` of any pair of observer fields (`g(u, b) = 0`, `g(b, b) = f² - 1`) and
  its converse constructor, together with spatial projector transformation laws.
* `chiCovector`, `relTensorA`, `relTensorB`, `foliationRelForm`, `tilde_accel_eq`,
  `tilde_expansion_eq`, `tilde_vorticity_eq_relTensorA`, `tilde_shear_eq_relTensorAB`,
  `tilde_vorticity_eq_expanded`, `vorticity_free_pde_of_two_foliations`: transformation laws for
  acceleration, expansion, vorticity, and shear between two observers and the mutual foliation PDE.
* `OrthonormalTetrad.lorentzTransform_observer_eq_of_pureRotation`,
  `OrthonormalTetrad.pureRotation_isDistFoliation_iff`,
  `OrthonormalTetrad.pureRotation_geometry_unchanged`,
  `OrthonormalTetrad.lorentzTransform_isDistFoliation_iff`,
  `OrthonormalTetrad.lorentzTransform_isDistFoliation_of_cond`,
  `OrthonormalTetrad.lorentzTransform_isInvolutiveDistribution_iff`: foliation invariance under
  pure Lorentz rotations and characterization of foliation-preserving local Lorentz boosts.

## Source correspondence

* `mainv2.tex` (`arXiv:2408.16513v2`):
  - Sec. 2.1 (`\label{sec:Tetrad}`), Eqs. `\eqref{eq:fundrel}`, `\eqref{eq:orth}`, and volume
    element `√(-g) = |det(E^A_μ)|`: `minkowskiDiag`, `minkowskiEta`, `OrthonormalTetrad`,
    `OrthonormalTetrad.cotetrad`, `OrthonormalTetrad.cotetrad_apply_vec`,
    `OrthonormalTetrad.sum_cotetrad_smul_vec`, `OrthonormalTetrad.metric_vec_eq_minkowskiEta`,
    `OrthonormalTetrad.metric_eq_sum_cotetrad`, `sqrt_neg_det_eq_abs_det_cotetrad`,
    `OrthonormalTetrad.sqrt_neg_det_metricMatrix`.
  - Sec. 2.2.4, Eqs. `\eqref{transf}`, (241), (245), (249), (260), (262), `\eqref{eq:rel_rot2}`,
    (267), `\eqref{eq:defA}`, `\eqref{eq:defB}`, (280), `\eqref{eq:rel_rot3}`,
    `\eqref{eq:rel_2fol}`: `relFactor`, `relBoost`, `tilde_eq_relFactor_smul_add_relBoost`,
    `ObserverField.ofDecomp`, `metric_eq_neg_mul_add_spatialProj`, `spatialProj_eq_of_decomp`,
    `tilde_spatialProj_apply_u`, `tilde_spatialProj_apply_u_eq_neg_inv_b`, `tilde_accel_eq`,
    `tilde_expansion_eq`, `chiCovector_eq_decomp`, `relTensorA`, `relTensorB`,
    `relTensorB_eq_decomp`, `tilde_vorticity_eq_relTensorA`, `tilde_shear_eq_relTensorAB`,
    `tilde_vorticity_eq_expanded`, `vorticity_free_pde_of_two_foliations`.
  - Sec. 3 (`\label{sec:Condition}`), Eqs. (303), `\eqref{eq:LorentzObs}`, `\eqref{trivial}`,
    Proposition 3.1 (`\label{prop_rotation}`), and Theorem 3.2 (`\label{th:cond_foliation}`,
    `\eqref{theo}`): `IsPureLorentzRotation`, `OrthonormalTetrad.observer`,
    `OrthonormalTetrad.lorentzTransform`,
    `OrthonormalTetrad.lorentzTransform_observer_eq_of_pureRotation`,
    `OrthonormalTetrad.pureRotation_isDistFoliation_iff`,
    `OrthonormalTetrad.pureRotation_geometry_unchanged`,
    `OrthonormalTetrad.lorentzTransform_isDistFoliation_iff`,
    `OrthonormalTetrad.lorentzTransform_isDistFoliation_of_cond`.
  - Sec. 4.1, Eqs. (367)--(371): `OrthonormalTetrad.lorentzEndo`,
    `OrthonormalTetrad.lorentzTransform_vec_eq_lorentzEndo`,
    `OrthonormalTetrad.lorentzTransform_observer_eq_lorentzEndo`.

## Formalization notes

* Section 2.2.4, Eq. (245) (`arXiv:2408.16513v2`): the printed last term `- \tilde{h}_{μν}` has an
  inverted sign and is formalized as `+ \tilde{h}_{μν}` in `spatialProj_eq_of_decomp`.
* Section 2.2.4, Eq. (249) (`arXiv:2408.16513v2`): propagating the sign from Eq. (245), the printed
  middle expression `(f² - 1) u_ν + f b_ν` has an inverted overall sign and is formalized as
  `(1 - f²) u_ν - f b_ν` in `tilde_spatialProj_apply_u`; the outer identity
  `u^μ \tilde{h}_{μν} = -(1 / f) b^μ \tilde{h}_{μν}` holds as printed
  (`tilde_spatialProj_apply_u_eq_neg_inv_b`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle LinearMap Manifold Module Set TauCeti TauCeti.Manifold
open scoped Bundle ContDiff Manifold Matrix

namespace Papers.arxiv_2408_16513

/-! ### 1. `(m + 1)`-Dimensional Minkowski Matrix, Lorentz Group, and Volume Element -/

section LorentzAlgebra

/-- Diagonal entries `(-1, 1, ..., 1)` of the `(m + 1)`-dimensional Minkowski metric in
`(-, +, ..., +)` signature. -/
def minkowskiDiag (m : ℕ) : Fin (m + 1) → ℝ := Fin.cases (-1) (fun _ ↦ 1)

@[simp] theorem minkowskiDiag_zero (m : ℕ) : minkowskiDiag m 0 = -1 := by rfl
@[simp] theorem minkowskiDiag_succ (m : ℕ) (i : Fin m) : minkowskiDiag m i.succ = 1 := by rfl

/-- Every diagonal entry of the Minkowski metric squares to `1`. -/
theorem minkowskiDiag_sq (m : ℕ) (A : Fin (m + 1)) : (minkowskiDiag m A) ^ 2 = 1 := by
  refine Fin.cases ?_ (fun _ ↦ ?_) A <;> simp

@[simp]
theorem minkowskiDiag_mul_self (m : ℕ) (A : Fin (m + 1)) :
    minkowskiDiag m A * minkowskiDiag m A = 1 := by
  simpa [sq] using minkowskiDiag_sq m A

/-- The `(m + 1) × (m + 1)` Minkowski metric matrix `η = diag(-1, 1, ..., 1)`. -/
def minkowskiEta (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal (minkowskiDiag m)

theorem minkowskiEta_apply (m : ℕ) (A B : Fin (m + 1)) :
    minkowskiEta m A B = if A = B then minkowskiDiag m A else 0 := by
  exact Matrix.diagonal_apply (minkowskiDiag m) A B

@[simp] theorem minkowskiEta_zero_zero (m : ℕ) : minkowskiEta m 0 0 = -1 := by simp [minkowskiEta]

@[simp]
theorem minkowskiEta_succ_succ (m : ℕ) (i : Fin m) : minkowskiEta m i.succ i.succ = 1 := by
  simp [minkowskiEta]

/-- In dimension `3 + 1 = 4`, `minkowskiEta 3` coincides with `minkowskiMatrix4`. -/
theorem minkowskiEta_three_eq : minkowskiEta 3 = minkowskiMatrix4 := by
  let U : TopologicalSpace.Opens (Fin 4 → ℝ) := ⊤
  let x : U := ⟨0, trivial⟩
  ext μ ν
  rw [← minkowskiMetric4_apply_basis U x μ ν, minkowskiMetric4_apply]
  fin_cases μ <;> fin_cases ν <;>
    simp [minkowskiEta, minkowskiDiag, chartTangentEquiv_chartCoordBasis] <;> rfl

/-- The Minkowski matrix `minkowskiEta m` is symmetric. -/
theorem minkowskiEta_isSymm (m : ℕ) : (minkowskiEta m).IsSymm := by
  exact Matrix.isSymm_diagonal (minkowskiDiag m)

@[simp]
theorem minkowskiEta_transpose (m : ℕ) : (minkowskiEta m)ᵀ = minkowskiEta m :=
  (minkowskiEta_isSymm m).eq

/-- The Minkowski matrix is involutory: `η * η = 1`. -/
@[simp]
theorem minkowskiEta_mul_self (m : ℕ) : minkowskiEta m * minkowskiEta m = 1 := by
  rw [minkowskiEta, Matrix.diagonal_mul_diagonal]
  have h : (fun A ↦ minkowskiDiag m A * minkowskiDiag m A) = fun _ ↦ (1 : ℝ) :=
    funext (minkowskiDiag_mul_self m)
  rw [h, Matrix.diagonal_one]

/-- The determinant of the `(m + 1)`-dimensional Minkowski matrix is `-1`. -/
@[simp]
theorem minkowskiEta_det (m : ℕ) : (minkowskiEta m).det = -1 := by
  rw [minkowskiEta, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp

/-- A real `(m + 1) × (m + 1)` matrix `Λ` is a **Lorentz matrix** if `Λᵀ * η * Λ = η`. -/
def IsLorentzMatrix {m : ℕ} (Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Prop :=
  Λᵀ * minkowskiEta m * Λ = minkowskiEta m

theorem isLorentzMatrix_def {m : ℕ} (Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    IsLorentzMatrix Λ ↔ Λᵀ * minkowskiEta m * Λ = minkowskiEta m := by rfl

/-- Characterization of `4 × 4` Lorentz matrices in terms of `minkowskiMatrix4`. -/
theorem isLorentzMatrix_three_iff (Λ : Matrix (Fin 4) (Fin 4) ℝ) :
    IsLorentzMatrix Λ ↔ Λᵀ * minkowskiMatrix4 * Λ = minkowskiMatrix4 := by
  rw [isLorentzMatrix_def, minkowskiEta_three_eq]

/-- The identity matrix is a Lorentz matrix. -/
theorem IsLorentzMatrix.one (m : ℕ) :
    IsLorentzMatrix (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
  simp [IsLorentzMatrix]

/-- The Minkowski matrix itself is a Lorentz matrix. -/
theorem isLorentzMatrix_minkowskiEta (m : ℕ) : IsLorentzMatrix (minkowskiEta m) := by
  simp [IsLorentzMatrix]

/-- The product of two Lorentz matrices is a Lorentz matrix. -/
theorem IsLorentzMatrix.mul {m : ℕ} {Λ₁ Λ₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (h₁ : IsLorentzMatrix Λ₁) (h₂ : IsLorentzMatrix Λ₂) : IsLorentzMatrix (Λ₁ * Λ₂) := by
  rw [isLorentzMatrix_def, Matrix.transpose_mul]
  calc Λ₂ᵀ * Λ₁ᵀ * minkowskiEta m * (Λ₁ * Λ₂)
      = Λ₂ᵀ * (Λ₁ᵀ * minkowskiEta m * Λ₁) * Λ₂ := by simp only [Matrix.mul_assoc]
    _ = Λ₂ᵀ * minkowskiEta m * Λ₂ := by rw [h₁]
    _ = minkowskiEta m := h₂

/-- Every Lorentz matrix satisfies `(det Λ)² = 1`. -/
theorem IsLorentzMatrix.det_sq_eq_one {m : ℕ} {Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hΛ : IsLorentzMatrix Λ) : Λ.det ^ 2 = 1 := by
  have hdet := congrArg Matrix.det hΛ
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, minkowskiEta_det] at hdet
  linarith [sq Λ.det]

/-- The determinant of a Lorentz matrix is a unit in `ℝ`. -/
theorem IsLorentzMatrix.isUnit_det {m : ℕ} {Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hΛ : IsLorentzMatrix Λ) : IsUnit Λ.det :=
  isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have h1 := hΛ.det_sq_eq_one; rw [h0] at h1; norm_num at h1

/-- Explicit formula `Λ⁻¹ = η * Λᵀ * η` for the inverse of a Lorentz matrix. -/
theorem IsLorentzMatrix.inv_eq {m : ℕ} {Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hΛ : IsLorentzMatrix Λ) : Λ⁻¹ = minkowskiEta m * Λᵀ * minkowskiEta m := by
  apply Matrix.inv_eq_left_inv
  calc minkowskiEta m * Λᵀ * minkowskiEta m * Λ
      = minkowskiEta m * (Λᵀ * minkowskiEta m * Λ) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hΛ, minkowskiEta_mul_self]

/-- Dual Lorentz identity `Λ * η * Λᵀ = η`. -/
theorem IsLorentzMatrix.mul_eta_transpose {m : ℕ} {Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hΛ : IsLorentzMatrix Λ) : Λ * minkowskiEta m * Λᵀ = minkowskiEta m := by
  have hmul : Λ * (minkowskiEta m * Λᵀ * minkowskiEta m) = 1 := by
    rw [← hΛ.inv_eq]; exact Matrix.mul_nonsing_inv Λ hΛ.isUnit_det
  calc Λ * minkowskiEta m * Λᵀ
      = Λ * minkowskiEta m * Λᵀ * (minkowskiEta m * minkowskiEta m) := by
          rw [minkowskiEta_mul_self, Matrix.mul_one]
    _ = (Λ * (minkowskiEta m * Λᵀ * minkowskiEta m)) * minkowskiEta m := by
          simp only [Matrix.mul_assoc]
    _ = minkowskiEta m := by rw [hmul, Matrix.one_mul]

/-- The inverse of a Lorentz matrix is a Lorentz matrix. -/
theorem IsLorentzMatrix.inv {m : ℕ} {Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hΛ : IsLorentzMatrix Λ) : IsLorentzMatrix Λ⁻¹ := by
  have hT : IsLorentzMatrix Λᵀ := by simpa [IsLorentzMatrix] using hΛ.mul_eta_transpose
  rw [hΛ.inv_eq]
  exact ((isLorentzMatrix_minkowskiEta m).mul hT).mul (isLorentzMatrix_minkowskiEta m)

/-- Normalization of the zeroth column of a Lorentz matrix:
`(Λ 0 0)² - ∑ i : Fin m, (Λ i.succ 0)² = 1`. -/
theorem IsLorentzMatrix.col0_norm {m : ℕ} {Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hΛ : IsLorentzMatrix Λ) : (Λ 0 0) ^ 2 - ∑ i : Fin m, (Λ i.succ 0) ^ 2 = 1 := by
  have h00 := congrArg (fun M ↦ M 0 0) hΛ
  simp only [minkowskiEta, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h00
  rw [Fin.sum_univ_succ] at h00
  simp only [minkowskiDiag_zero, minkowskiDiag_succ, mul_neg, mul_one] at h00
  have hsq : -((Λ 0 0) ^ 2) + ∑ i : Fin m, (Λ i.succ 0) ^ 2 = -1 := by
    convert h00 using 2
    · ring
    · refine Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- A **pure Lorentz rotation** is a Lorentz matrix satisfying `Λ^A_0 = δ^A_0` and
`Λ^0_A = δ^0_A`, acting trivially on the timelike index `0` and orthogonally on spatial indices. -/
def IsPureLorentzRotation {m : ℕ} (Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Prop :=
  IsLorentzMatrix Λ ∧
    (∀ A : Fin (m + 1), Λ A 0 = if A = 0 then 1 else 0) ∧
    (∀ A : Fin (m + 1), Λ 0 A = if A = 0 then 1 else 0)

theorem isPureLorentzRotation_def {m : ℕ} (Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    IsPureLorentzRotation Λ ↔
      IsLorentzMatrix Λ ∧
        (∀ A : Fin (m + 1), Λ A 0 = if A = 0 then 1 else 0) ∧
        (∀ A : Fin (m + 1), Λ 0 A = if A = 0 then 1 else 0) := by rfl

/-- A pure Lorentz rotation is in particular a Lorentz matrix. -/
theorem IsPureLorentzRotation.isLorentzMatrix {m : ℕ}
    {Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (h : IsPureLorentzRotation Λ) :
    IsLorentzMatrix Λ := by exact h.1

/-- Zeroth-column condition `Λ A 0 = δ_{A, 0}` for a pure Lorentz rotation. -/
theorem IsPureLorentzRotation.col0 {m : ℕ} {Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (h : IsPureLorentzRotation Λ) (A : Fin (m + 1)) :
    Λ A 0 = if A = 0 then 1 else 0 := by exact h.2.1 A

/-- Zeroth-row condition `Λ 0 A = δ_{0, A}` for a pure Lorentz rotation. -/
theorem IsPureLorentzRotation.row0 {m : ℕ} {Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (h : IsPureLorentzRotation Λ) (A : Fin (m + 1)) :
    Λ 0 A = if A = 0 then 1 else 0 := by exact h.2.2 A

/-- The identity matrix is a pure Lorentz rotation. -/
theorem IsPureLorentzRotation.one (m : ℕ) :
    IsPureLorentzRotation (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
  refine ⟨IsLorentzMatrix.one m, fun _ ↦ Matrix.one_apply, fun _ ↦ ?_⟩
  simp [Matrix.one_apply, eq_comm]

/-- Pure Lorentz rotations are closed under matrix multiplication. -/
theorem IsPureLorentzRotation.mul {m : ℕ} {Λ₁ Λ₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (h₁ : IsPureLorentzRotation Λ₁) (h₂ : IsPureLorentzRotation Λ₂) :
    IsPureLorentzRotation (Λ₁ * Λ₂) := by
  refine ⟨h₁.1.mul h₂.1, fun A ↦ ?_, fun A ↦ ?_⟩
  · simp [Matrix.mul_apply, h₂.col0, h₁.col0 A]
  · simp [Matrix.mul_apply, h₁.row0, h₂.row0 A]

/-- Determinant relation `det G = -(det E)²` for any metric matrix `G = Eᵀ * η * E` expressed in
terms of a cotetrad matrix `E`. -/
theorem det_eq_neg_sq_det_cotetrad {m : ℕ}
    {G EMat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : G = EMatᵀ * minkowskiEta m * EMat) : G.det = -(EMat.det ^ 2) := by
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, minkowskiEta_det]
  ring

/-- Volume-element relation `√(-det G) = |det E|` for any metric matrix `G = Eᵀ * η * E` expressed
in terms of a cotetrad matrix `E`. -/
theorem sqrt_neg_det_eq_abs_det_cotetrad {m : ℕ}
    {G EMat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : G = EMatᵀ * minkowskiEta m * EMat) : Real.sqrt (-G.det) = |EMat.det| := by
  rw [det_eq_neg_sq_det_cotetrad hG, neg_neg, Real.sqrt_sq_eq_abs]

end LorentzAlgebra

/-! ### 2. Orthonormal Tetrads, Dual Cotetrads, and Local Lorentz Transformations -/

section SmoothSectionHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def smulTangentSection (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (s : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) :
    Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯ where
  toFun x := f x • s x
  contMDiff_toFun x := (hf x).smul_section (s.contMDiff x)

@[simp]
private theorem smulTangentSection_apply (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (s : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (x : M) :
    smulTangentSection f hf s x = f x • s x := rfl

@[simp]
private theorem contMDiffSection_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl

end SmoothSectionHelpers

section Tetrad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth **orthonormal tetrad** (or `(m + 1)`-bein) on `(M, g)` consists of `m + 1` smooth
tangent vector fields `e_A` satisfying `g(e_A, e_B) = η_{AB}` everywhere on `M`. -/
@[ext]
structure OrthonormalTetrad (m : ℕ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) where
  /-- The `m + 1` smooth frame vector fields `e_A`. -/
  vec : Fin (m + 1) → Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯
  /-- Pointwise Minkowski orthonormality `g_x(e_A(x), e_B(x)) = η_{AB}`. -/
  ortho (x : M) (A B : Fin (m + 1)) : g x (vec A x) (vec B x) = minkowskiEta m A B

namespace OrthonormalTetrad

variable {m : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- Fundamental tetrad-metric relation `g_x(e_A(x), e_B(x)) = η_{AB}`. -/
theorem metric_vec_eq_minkowskiEta (e : OrthonormalTetrad m g) (x : M) (A B : Fin (m + 1)) :
    g x (e.vec A x) (e.vec B x) = minkowskiEta m A B := by exact e.ortho x A B

/-- The **dual cotetrad** `E^A_μ = η^{AB} g_{μν} e_B^ν = η_{AA} g(e_A, ·)` associated to an
orthonormal tetrad `e`. -/
def cotetrad (e : OrthonormalTetrad m g) (A : Fin (m + 1)) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  minkowskiDiag m A • g x (e.vec A x)

theorem cotetrad_apply (e : OrthonormalTetrad m g) (A : Fin (m + 1)) (x : M)
    (v : TangentSpace I x) : e.cotetrad A x v = minkowskiDiag m A * g x (e.vec A x) v := by rfl

/-- Duality pairing `E^A_μ e_B^μ = δ^A_B` between the cotetrad and the tetrad. -/
@[simp]
theorem cotetrad_apply_vec (e : OrthonormalTetrad m g) (A B : Fin (m + 1)) (x : M) :
    e.cotetrad A x (e.vec B x) = if A = B then 1 else 0 := by
  rw [cotetrad_apply, e.ortho x A B, minkowskiEta_apply]
  split_ifs with h
  · exact minkowskiDiag_mul_self m A
  · ring

/-- At every point `x : M`, the `m + 1` tetrad vectors `e.vec A x` are `ℝ`-linearly independent. -/
theorem linearIndependent_vec (e : OrthonormalTetrad m g) (x : M) :
    LinearIndependent ℝ (fun A : Fin (m + 1) ↦ e.vec A x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc A
  have hpair := congrArg (e.cotetrad A x) hc
  simp only [map_sum, map_smul, smul_eq_mul, cotetrad_apply_vec, map_zero, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hpair
  exact hpair

/-- When `dim_ℝ E = m + 1`, an orthonormal tetrad `e` forms a `Module.Basis` of `TangentSpace I x`
at every point `x : M`. -/
def toBasis (e : OrthonormalTetrad m g) (hdim : Module.finrank ℝ E = m + 1) (x : M) :
    Module.Basis (Fin (m + 1)) ℝ (TangentSpace I x) :=
  basisOfLinearIndependentOfCardEqFinrank (e.linearIndependent_vec x)
    (by
      change Fintype.card (Fin (m + 1)) = Module.finrank ℝ E
      rw [Fintype.card_fin, hdim])

@[simp]
theorem toBasis_apply (e : OrthonormalTetrad m g) (hdim : Module.finrank ℝ E = m + 1) (x : M)
    (A : Fin (m + 1)) : e.toBasis hdim x A = e.vec A x := by
  simp [toBasis]

/-- Coordinates in the tetrad basis `e.toBasis hdim x` are given by the dual cotetrad `E^A`. -/
@[simp]
theorem toBasis_repr_apply (e : OrthonormalTetrad m g) (hdim : Module.finrank ℝ E = m + 1) (x : M)
    (v : TangentSpace I x) (A : Fin (m + 1)) :
    (e.toBasis hdim x).repr v A = e.cotetrad A x v := by
  conv_rhs => rw [← (e.toBasis hdim x).sum_repr v]
  simp only [toBasis_apply, map_sum, map_smul, smul_eq_mul, cotetrad_apply_vec, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Completeness relation `∑ A, E^A_x(v) • e_A(x) = v` (`E^A_μ e_A^ν = δ^ν_μ`). -/
theorem sum_cotetrad_smul_vec (e : OrthonormalTetrad m g) (hdim : Module.finrank ℝ E = m + 1)
    (x : M) (v : TangentSpace I x) :
    ∑ A : Fin (m + 1), e.cotetrad A x v • e.vec A x = v := by
  simpa only [toBasis_repr_apply, toBasis_apply] using (e.toBasis hdim x).sum_repr v

/-- Reconstruction of the spacetime metric from the dual cotetrad (`g_{μν} = η_{AB} E^A_μ E^B_ν`).
-/
theorem metric_eq_sum_cotetrad (e : OrthonormalTetrad m g) (hdim : Module.finrank ℝ E = m + 1)
    (x : M) (v w : TangentSpace I x) :
    g x v w =
      ∑ A : Fin (m + 1), ∑ B : Fin (m + 1),
        minkowskiEta m A B * e.cotetrad A x v * e.cotetrad B x w := by
  conv_lhs =>
    rw [← e.sum_cotetrad_smul_vec hdim x v, ← e.sum_cotetrad_smul_vec hdim x w]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    e.ortho x, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ by ring

/-- In any basis `b` of `T_x M`, the metric component matrix `G_{μν} = g(b_μ, b_ν)` and cotetrad
component matrix `E^A_μ = E^A(b_μ)` satisfy `√(-det G) = |det E|`. -/
theorem sqrt_neg_det_metricMatrix (e : OrthonormalTetrad m g) (hdim : Module.finrank ℝ E = m + 1)
    (x : M) (b : Module.Basis (Fin (m + 1)) ℝ (TangentSpace I x)) :
    Real.sqrt (-(Matrix.of fun μ ν ↦ g x (b μ) (b ν)).det) =
      |(Matrix.of fun A μ ↦ e.cotetrad A x (b μ)).det| := by
  refine sqrt_neg_det_eq_abs_det_cotetrad ?_
  ext μ ν
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [e.metric_eq_sum_cotetrad hdim x (b μ) (b ν), Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ by
    rw [(minkowskiEta_isSymm m).apply A B]; ring

/-- The **observer field** `u = e₀` oriented along the zeroth (timelike) leg of an orthonormal
tetrad `e`. -/
def observer (e : OrthonormalTetrad m g) : ObserverField g where
  toContMDiffSection := e.vec 0
  norm_sq x := by simp [e.ortho x 0 0]

@[simp]
theorem observer_apply (e : OrthonormalTetrad m g) (x : M) : e.observer x = e.vec 0 x := by rfl

/-- Local **Lorentz transformation** `\tilde{e}_A = ∑ B, Λ^B_A • e_B` of an orthonormal tetrad `e`
by a smooth field of Lorentz matrices `Λ`. -/
def lorentzTransform (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΛ_smooth : ∀ A B, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Λ x A B))
    (hΛ : ∀ x, IsLorentzMatrix (Λ x)) :
    OrthonormalTetrad m g where
  vec A := ∑ B : Fin (m + 1), smulTangentSection (fun x ↦ Λ x B A) (hΛ_smooth B A) (e.vec B)
  ortho x A B := by
    simp only [contMDiffSection_sum_apply, smulTangentSection_apply, map_sum, map_smul,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, e.ortho x, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hentry := congrArg (fun M ↦ M A B) (hΛ x)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at hentry
    rw [← hentry, Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun D _ ↦ by ring

@[simp]
theorem lorentzTransform_vec_apply (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΛ_smooth : ∀ A B, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Λ x A B))
    (hΛ : ∀ x, IsLorentzMatrix (Λ x)) (A : Fin (m + 1)) (x : M) :
    (e.lorentzTransform Λ hΛ_smooth hΛ).vec A x = ∑ B : Fin (m + 1), Λ x B A • e.vec B x := by
  simp [lorentzTransform]

/-- The Lorentz-transformed observer satisfies `\tilde{u}(x) = ∑ A, Λ(x)^A_0 • e_A(x)`. -/
theorem lorentzTransform_observer_apply (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΛ_smooth : ∀ A B, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Λ x A B))
    (hΛ : ∀ x, IsLorentzMatrix (Λ x)) (x : M) :
    (e.lorentzTransform Λ hΛ_smooth hΛ).observer x = ∑ A : Fin (m + 1), Λ x A 0 • e.vec A x := by
  simp [observer]

/-- The smooth spatial boost vector field `b(x) = ∑ i : Fin m, Λ(x)^{i+1}_0 • e_{i+1}(x)` induced
by a smooth matrix field `Λ` on a tetrad `e`. -/
def lorentzBoostSection (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΛ_smooth : ∀ A B, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Λ x A B)) :
    Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯ :=
  ∑ i : Fin m, smulTangentSection (fun x ↦ Λ x i.succ 0) (hΛ_smooth i.succ 0) (e.vec i.succ)

@[simp]
theorem lorentzBoostSection_apply (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΛ_smooth : ∀ A B, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Λ x A B)) (x : M) :
    e.lorentzBoostSection Λ hΛ_smooth x = ∑ i : Fin m, Λ x i.succ 0 • e.vec i.succ x := by
  simp [lorentzBoostSection]

/-- The spacetime tangent endomorphism `ξ(x)(v) = ∑ B, ∑ C, Λ(x)^B_C • (E^C_x(v) • e_B(x))`
(`ξ^μ_ν = e_B^μ Λ^B_C E^C_ν`) translating Lorentz transformations on tetrad indices into linear
maps on `TangentSpace I x`. -/
def lorentzEndo (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  ∑ B : Fin (m + 1), ∑ C : Fin (m + 1),
    Λ x B C • ((e.cotetrad C x).smulRight (e.vec B x))

theorem lorentzEndo_apply (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x : M) (v : TangentSpace I x) :
    e.lorentzEndo Λ x v =
      ∑ B : Fin (m + 1), ∑ C : Fin (m + 1), Λ x B C • (e.cotetrad C x v • e.vec B x) := by
  simp [lorentzEndo]

/-- Action of `lorentzEndo` on the `A`-th tetrad leg: `ξ(x)(e_A(x)) = ∑ B, Λ(x)^B_A • e_B(x)`. -/
@[simp]
theorem lorentzEndo_apply_vec (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x : M) (A : Fin (m + 1)) :
    e.lorentzEndo Λ x (e.vec A x) = ∑ B : Fin (m + 1), Λ x B A • e.vec B x := by
  rw [lorentzEndo_apply]
  exact Finset.sum_congr rfl fun B _ ↦ by simp

/-- Spacetime-index representation of a Lorentz-transformed tetrad:
`\tilde{e}_A(x) = ξ(x)(e_A(x))` (`\tilde{e}_A^μ = ξ^μ_ν e_A^ν`). -/
theorem lorentzTransform_vec_eq_lorentzEndo (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΛ_smooth : ∀ A B, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Λ x A B))
    (hΛ : ∀ x, IsLorentzMatrix (Λ x)) (A : Fin (m + 1)) (x : M) :
    (e.lorentzTransform Λ hΛ_smooth hΛ).vec A x = e.lorentzEndo Λ x (e.vec A x) := by
  rw [lorentzTransform_vec_apply, lorentzEndo_apply_vec]

/-- Spacetime-index representation of the Lorentz-transformed observer:
`\tilde{u}(x) = ξ(x)(u(x))` (`\tilde{u}^μ = ξ^μ_ν u^ν`). -/
theorem lorentzTransform_observer_eq_lorentzEndo (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΛ_smooth : ∀ A B, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Λ x A B))
    (hΛ : ∀ x, IsLorentzMatrix (Λ x)) (x : M) :
    (e.lorentzTransform Λ hΛ_smooth hΛ).observer x = e.lorentzEndo Λ x (e.observer x) :=
  e.lorentzTransform_vec_eq_lorentzEndo Λ hΛ_smooth hΛ 0 x

/-- Construct an `OrthonormalTetrad` on a coordinate chart domain
`U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)` from smooth coordinate component fields. -/
def ofChart {U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin (m + 1) → ℝ)) (M := U))
    (eVec : Fin (m + 1) → (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (he_smooth : ∀ A μ, ContDiffOn ℝ ∞ (fun x ↦ eVec A x μ) U)
    (he_ortho : ∀ (x : U) (A B : Fin (m + 1)),
      g x (chartVecSection U (eVec A) (he_smooth A) x)
        (chartVecSection U (eVec B) (he_smooth B) x) = minkowskiEta m A B) :
    OrthonormalTetrad m g where
  vec A := chartVecSection U (eVec A) (he_smooth A)
  ortho := he_ortho

@[simp]
theorem ofChart_vec_apply {U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin (m + 1) → ℝ)) (M := U))
    (eVec : Fin (m + 1) → (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (he_smooth : ∀ A μ, ContDiffOn ℝ ∞ (fun x ↦ eVec A x μ) U)
    (he_ortho : ∀ (x : U) (A B : Fin (m + 1)),
      g x (chartVecSection U (eVec A) (he_smooth A) x)
        (chartVecSection U (eVec B) (he_smooth B) x) = minkowskiEta m A B)
    (A : Fin (m + 1)) (x : U) :
    (ofChart g eVec he_smooth he_ortho).vec A x = chartVecSection U (eVec A) (he_smooth A) x := by
  rfl

/-- Any smooth nondegenerate metric on `U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)` admitting an
`OrthonormalTetrad m g` has Lorentzian signature `(m, 1)`. -/
theorem isLorentzianMetric {U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)}
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin (m + 1) → ℝ)) (M := U)}
    (e : OrthonormalTetrad m g) : IsLorentzianMetric m g := by
  refine isLorentzianMetric_of_frame g fun x ↦ ⟨e.vec 0 x, fun i ↦ e.vec i.succ x, ?_, ?_, ?_⟩
  · rw [e.ortho x 0 0]; norm_num
  · intro i; rw [e.ortho x i.succ i.succ]; norm_num
  · intro i j hij
    rw [e.ortho x i.succ j.succ, minkowskiEta_apply]
    simp [Fin.succ_inj.ne.mpr hij]

end OrthonormalTetrad

end Tetrad

/-! ### 3. Relations Between Different Observers -/

section ObserverRelations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- The relative Lorentz factor `f(x) = -g_x(u(x), \tilde{u}(x))` between two observer fields `u`
and `u_tilde`. -/
def relFactor (u u_tilde : ObserverField g) (x : M) : ℝ := -g x (u x) (u_tilde x)

theorem relFactor_def (u u_tilde : ObserverField g) (x : M) :
    relFactor u u_tilde x = -g x (u x) (u_tilde x) := by rfl

@[simp]
theorem relFactor_self (u : ObserverField g) (x : M) : relFactor u u x = 1 := by simp [relFactor]

/-- The relative factor `relFactor u u_tilde` is smooth on `M`. -/
theorem contMDiff_relFactor (u u_tilde : ObserverField g) :
    ContMDiff I 𝓘(ℝ) ∞ (relFactor u u_tilde) := by
  have hpair : ContMDiff I 𝓘(ℝ) ∞ (fun x : M ↦ g x (u x) (u_tilde x)) := fun x ↦ by
    simpa using (contMDiffAt_totalSpace_iff.mp
      ((g.contMDiff x).clm_bundle_apply₂ (u.contMDiff x) (u_tilde.contMDiff x))).2
  exact hpair.neg

/-- The relative factor `relFactor u u_tilde` is differentiable at every point `x : M`. -/
theorem mdifferentiableAt_relFactor (u u_tilde : ObserverField g) (x : M) :
    MDiffAt (relFactor u u_tilde) x :=
  ((contMDiff_relFactor u u_tilde).mdifferentiable (by simp)).mdifferentiableAt

/-- The smooth relative spatial boost vector field `b(x) = \tilde{u}(x) - f(x) • u(x)` orthogonal
to `u`. -/
def relBoost (u u_tilde : ObserverField g) : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯ :=
  u_tilde.toContMDiffSection -
    smulTangentSection (relFactor u u_tilde) (contMDiff_relFactor u u_tilde) u.toContMDiffSection

@[simp]
theorem relBoost_apply (u u_tilde : ObserverField g) (x : M) :
    relBoost u u_tilde x = u_tilde x - relFactor u u_tilde x • u x := by rfl

theorem relBoost_self (u : ObserverField g) (x : M) : relBoost u u x = 0 := by simp

/-- The relative boost section `relBoost u u_tilde` is differentiable at every point `x : M`. -/
theorem mdifferentiableAt_relBoost (u u_tilde : ObserverField g) (x : M) :
    MDiffAt (T% (relBoost u u_tilde : Π y : M, TangentSpace I y)) x :=
  (((relBoost u u_tilde).contMDiff).mdifferentiable (by simp)).mdifferentiableAt

/-- Canonical orthogonal decomposition `\tilde{u}(x) = f(x) • u(x) + b(x)` of any observer
`u_tilde` relative to `u`. -/
theorem tilde_eq_relFactor_smul_add_relBoost (u u_tilde : ObserverField g) (x : M) :
    u_tilde x = relFactor u u_tilde x • u x + relBoost u u_tilde x := by
  simp [relBoost_apply]

private theorem metric_tilde_left (u u_tilde : ObserverField g) (x : M) (w : TangentSpace I x) :
    g x (u_tilde x) w =
      relFactor u u_tilde x * g x (u x) w + g x (relBoost u u_tilde x) w := by
  conv_lhs => rw [tilde_eq_relFactor_smul_add_relBoost u u_tilde x]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]

/-- Orthogonality `g(u, b) = 0` between the reference observer `u` and `relBoost u u_tilde`. -/
theorem metric_self_relBoost (u u_tilde : ObserverField g) (x : M) :
    g x (u x) (relBoost u u_tilde x) = 0 := by
  simp only [relBoost_apply, relFactor_def, map_sub, map_smul, smul_eq_mul, u.apply_norm_sq x]
  ring

theorem metric_relBoost_self (u u_tilde : ObserverField g) (x : M) :
    g x (relBoost u u_tilde x) (u x) = 0 := by
  rw [g.apply_comm, metric_self_relBoost]

/-- The relative boost vector `b(x)` lies in `u.spatialDist x`. -/
theorem relBoost_mem_spatialDist (u u_tilde : ObserverField g) (x : M) :
    relBoost u u_tilde x ∈ u.spatialDist x :=
  (u.mem_spatialDist_iff).mpr (metric_self_relBoost u u_tilde x)

/-- Norm-squared relation `g(b, b) = f² - 1` for the relative boost vector `b`. -/
theorem metric_relBoost_relBoost (u u_tilde : ObserverField g) (x : M) :
    g x (relBoost u u_tilde x) (relBoost u u_tilde x) = (relFactor u u_tilde x) ^ 2 - 1 := by
  simp only [relBoost_apply, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    u.apply_norm_sq x, u_tilde.apply_norm_sq x, g.apply_comm x (u_tilde x) (u x)]
  have hf : g x (u x) (u_tilde x) = -relFactor u u_tilde x := by simp [relFactor_def]
  rw [hf]; ring

/-- Spatial projection invariance `b^μ h_{μν} = b_ν` (`u.spatialProj x (b x) v = g x (b x) v`). -/
theorem spatialProj_relBoost_left (u u_tilde : ObserverField g) (x : M) (v : TangentSpace I x) :
    u.spatialProj x (relBoost u u_tilde x) v = g x (relBoost u u_tilde x) v := by
  rw [u.spatialProj_apply, metric_self_relBoost, zero_mul, add_zero]

theorem spatialProj_relBoost_right (u u_tilde : ObserverField g) (x : M) (v : TangentSpace I x) :
    u.spatialProj x v (relBoost u u_tilde x) = g x v (relBoost u u_tilde x) := by
  rw [u.spatialProj_comm, spatialProj_relBoost_left, g.apply_comm]

/-- On a Lorentzian manifold `(M, g)`, any nonzero relative boost vector `b(x)` is spacelike. -/
theorem isSpacelikeVector_relBoost_of_ne_zero [FiniteDimensional ℝ E] {n : ℕ}
    (hg : IsLorentzianMetric n g) (u u_tilde : ObserverField g) {x : M}
    (hb : relBoost u u_tilde x ≠ 0) : IsSpacelikeVector g x (relBoost u u_tilde x) :=
  (isSpacelikeVector_iff g x (relBoost u u_tilde x)).mpr <|
    hg.pos_of_ortho_timelike ((isTimelikeVector_iff g x (u x)).mp (u.isTimelikeVector x))
      (metric_self_relBoost u u_tilde x) hb

/-- Converse observer constructor: any smooth function `f` and smooth vector field `b` satisfying
`g(u, b) = 0` and `g(b, b) = f² - 1` define a smooth unit timelike observer `\tilde{u} = f u + b`.
-/
def ObserverField.ofDecomp (u : ObserverField g) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (b : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (hub : ∀ x : M, g x (u x) (b x) = 0)
    (hbb : ∀ x : M, g x (b x) (b x) = (f x) ^ 2 - 1) : ObserverField g where
  toContMDiffSection := smulTangentSection f hf u.toContMDiffSection + b
  norm_sq x := by
    change g x (f x • u x + b x) (f x • u x + b x) = -1
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, u.apply_norm_sq x,
      g.apply_comm x (b x) (u x), hub x, hbb x]
    ring

@[simp]
theorem ObserverField.ofDecomp_apply (u : ObserverField g) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (b : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (hub : ∀ x : M, g x (u x) (b x) = 0) (hbb : ∀ x : M, g x (b x) (b x) = (f x) ^ 2 - 1)
    (x : M) : ObserverField.ofDecomp u f hf b hub hbb x = f x • u x + b x := by rfl

@[simp]
theorem relFactor_ofDecomp (u : ObserverField g) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (b : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (hub : ∀ x : M, g x (u x) (b x) = 0) (hbb : ∀ x : M, g x (b x) (b x) = (f x) ^ 2 - 1)
    (x : M) : relFactor u (ObserverField.ofDecomp u f hf b hub hbb) x = f x := by
  simp [relFactor_def, hub x]

theorem relBoost_ofDecomp (u : ObserverField g) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (b : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (hub : ∀ x : M, g x (u x) (b x) = 0) (hbb : ∀ x : M, g x (b x) (b x) = (f x) ^ 2 - 1)
    (x : M) : relBoost u (ObserverField.ofDecomp u f hf b hub hbb) x = b x := by
  simp

/-- Splitting of the spacetime metric `g_{μν} = -u_μ u_ν + h_{μν}` with respect to an observer `u`.
-/
theorem metric_eq_neg_mul_add_spatialProj (u : ObserverField g) (x : M)
    (v w : TangentSpace I x) :
    g x v w = -g x (u x) v * g x (u x) w + u.spatialProj x v w := by
  rw [u.spatialProj_apply]; ring

/-- Relation between the spatial projectors `h_{μν}` and `\tilde{h}_{μν}` of two observers `u` and
`u_tilde` (`h_{μν} = (1 - f²) u_μ u_ν - 2 f u_{(μ} b_{ν)} - b_μ b_ν + \tilde{h}_{μν}`). -/
theorem spatialProj_eq_of_decomp (u u_tilde : ObserverField g) (x : M)
    (v w : TangentSpace I x) :
    u.spatialProj x v w =
      (1 - (relFactor u u_tilde x) ^ 2) * g x (u x) v * g x (u x) w -
        relFactor u u_tilde x *
          (g x (u x) v * g x (relBoost u u_tilde x) w +
            g x (relBoost u u_tilde x) v * g x (u x) w) -
        g x (relBoost u u_tilde x) v * g x (relBoost u u_tilde x) w +
        u_tilde.spatialProj x v w := by
  rw [u.spatialProj_apply, u_tilde.spatialProj_apply,
    metric_tilde_left u u_tilde x v, metric_tilde_left u u_tilde x w]
  ring

/-- Evaluation of `\tilde{h}_{μν}` on `u`: `u^μ \tilde{h}_{μν} = (1 - f²) u_ν - f b_ν`. -/
theorem tilde_spatialProj_apply_u (u u_tilde : ObserverField g) (x : M)
    (v : TangentSpace I x) :
    u_tilde.spatialProj x (u x) v =
      (1 - (relFactor u u_tilde x) ^ 2) * g x (u x) v -
        relFactor u u_tilde x * g x (relBoost u u_tilde x) v := by
  rw [u_tilde.spatialProj_apply, g.apply_comm x (u_tilde x) (u x),
    metric_tilde_left u u_tilde x v]
  have h1 : g x (u x) (u_tilde x) = -relFactor u u_tilde x := by simp [relFactor_def]
  rw [h1]; ring

/-- Orthogonality relation `f * \tilde{h}(u, v) = -\tilde{h}(b, v)` derived from
`\tilde{h}(\tilde{u}, v) = 0`. -/
theorem relFactor_mul_tilde_spatialProj_apply_u (u u_tilde : ObserverField g) (x : M)
    (v : TangentSpace I x) :
    relFactor u u_tilde x * u_tilde.spatialProj x (u x) v =
      -u_tilde.spatialProj x (relBoost u u_tilde x) v := by
  have h0 : u_tilde.spatialProj x (u_tilde x) v = 0 := u_tilde.spatialProj_apply_self_left x v
  rw [tilde_eq_relFactor_smul_add_relBoost u u_tilde x, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul] at h0
  linarith

/-- Whenever `f(x) ≠ 0`, `u^μ \tilde{h}_{μν} = -(1 / f) b^μ \tilde{h}_{μν}`. -/
theorem tilde_spatialProj_apply_u_eq_neg_inv_b (u u_tilde : ObserverField g) {x : M}
    (hf : relFactor u u_tilde x ≠ 0) (v : TangentSpace I x) :
    u_tilde.spatialProj x (u x) v =
      -(relFactor u u_tilde x)⁻¹ * u_tilde.spatialProj x (relBoost u u_tilde x) v := by
  have h := relFactor_mul_tilde_spatialProj_apply_u u u_tilde x v
  calc u_tilde.spatialProj x (u x) v
      = (relFactor u u_tilde x)⁻¹ * (relFactor u u_tilde x * u_tilde.spatialProj x (u x) v) := by
        rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul]
    _ = -(relFactor u u_tilde x)⁻¹ * u_tilde.spatialProj x (relBoost u u_tilde x) v := by
        rw [h]; ring

/-! #### Kinematic Transformation Laws Between Two Observers -/

section KinematicTransforms

variable [FiniteDimensional ℝ E]

private theorem lcCovDeriv_add_apply {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    g.leviCivitaConnection (X + Y) x v =
      g.leviCivitaConnection X x v + g.leviCivitaConnection Y x v := by
  have hsum : X + Y = ∑ i : Fin 2, (![X, Y] i) := by ext y; simp [Fin.sum_univ_two]
  have hdiff : ∀ i ∈ (Finset.univ : Finset (Fin 2)), MDiffAt (T% (![X, Y] i)) x := fun i _ ↦ by
    fin_cases i <;> assumption
  rw [hsum, covariantDerivative_sum g.leviCivitaConnection.isCovariantDerivativeOnUniv
    (mem_univ x) hdiff]
  simp [Fin.sum_univ_two]

private theorem tilde_covDeriv_apply (u u_tilde : ObserverField g) (x : M)
    (z : TangentSpace I x) :
    g.leviCivitaConnection u_tilde x z =
      mvfderiv I (relFactor u u_tilde) x z • u x +
        relFactor u u_tilde x • g.leviCivitaConnection u x z +
        g.leviCivitaConnection (relBoost u u_tilde) x z := by
  let f := relFactor u u_tilde
  let b := relBoost u u_tilde
  have hf : MDiffAt f x := mdifferentiableAt_relFactor u u_tilde x
  have hu : MDiffAt (T% (u : Π y : M, TangentSpace I y)) x := u.mdifferentiableAt x
  have hb : MDiffAt (T% (b : Π y : M, TangentSpace I y)) x := mdifferentiableAt_relBoost u u_tilde x
  have hsec : (u_tilde : Π y : M, TangentSpace I y) =
      f • (u : Π y : M, TangentSpace I y) + b :=
    funext (tilde_eq_relFactor_smul_add_relBoost u u_tilde)
  rw [hsec, lcCovDeriv_add_apply (hf.smul_section hu) hb z,
    g.leviCivitaConnection.covariantDerivative_smul_section_apply hf hu]
  dsimp only [f, b]
  abel

/-- Transformation law for the acceleration vector:
`\tilde{\dot{u}} = f² \dot{u} + (f ∇_u f) u + f ∇_u b + ∇_b(f u + b)`. -/
theorem tilde_accel_eq (u u_tilde : ObserverField g) (x : M) :
    let f := relFactor u u_tilde
    let b := relBoost u u_tilde
    u_tilde.accel x =
      (f x) ^ 2 • u.accel x + (f x * mvfderiv I f x (u x)) • u x +
        f x • g.leviCivitaConnection b x (u x) +
        g.leviCivitaConnection (f • (u : Π y : M, TangentSpace I y) + b) x (b x) := by
  intro f b
  have hsec : (u_tilde : Π y : M, TangentSpace I y) =
      f • (u : Π y : M, TangentSpace I y) + b :=
    funext (tilde_eq_relFactor_smul_add_relBoost u u_tilde)
  rw [ObserverField.accel_def]
  conv_lhs =>
    rw [tilde_eq_relFactor_smul_add_relBoost u u_tilde x, map_add, map_smul,
      tilde_covDeriv_apply u u_tilde x (u x), hsec]
  rw [smul_add, smul_add, smul_smul, smul_smul, sq, ← ObserverField.accel_def]
  dsimp only [f, b]
  abel

/-- Transformation law for the expansion scalar: `\tilde{\Theta} = f \Theta + ∇_u f + ∇_ρ b^ρ`. -/
theorem tilde_expansion_eq (u u_tilde : ObserverField g) (x : M) :
    let f := relFactor u u_tilde
    let b := relBoost u u_tilde
    u_tilde.expansion x =
      f x * u.expansion x + mvfderiv I f x (u x) + divVec g.leviCivitaConnection b x := by
  intro f b
  have hlin : (g.leviCivitaConnection u_tilde x).toLinearMap =
      f x • (g.leviCivitaConnection u x).toLinearMap +
        (mvfderiv I f x).toLinearMap.smulRight (u x) +
        (g.leviCivitaConnection b x).toLinearMap := by
    ext z
    rw [ContinuousLinearMap.coe_coe, tilde_covDeriv_apply u u_tilde x z]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.coe_coe, f, b]
    abel
  rw [ObserverField.expansion_def, divVec_def, hlin, map_add, map_add, map_smul, smul_eq_mul,
    ← divVec_def, ← divVec_def, ← ObserverField.expansion_def]
  let e := Module.finBasis ℝ (TangentSpace I x)
  congr 2
  rw [LinearMap.trace_eq_matrix_trace ℝ e, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.smulRight_apply,
    ContinuousLinearMap.coe_coe, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  conv_rhs => rw [← e.sum_repr (u x)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- The auxiliary covector `χ_μ := b^ρ ∇_ρ u_μ = g(∇_b u, ·)` along a smooth vector field `b`. -/
def chiCovector (u : ObserverField g) (b : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  g x (g.leviCivitaConnection u x (b x))

@[simp]
theorem chiCovector_apply (u : ObserverField g) (b : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (x : M) (v : TangentSpace I x) :
    chiCovector u b x v = g x (g.leviCivitaConnection u x (b x)) v := by rfl

/-- Kinematic decomposition `χ_μ = ω_{μρ} b^ρ + σ_{μρ} b^ρ + (n - 1)⁻¹ b_μ Θ` for any vector field
`b` orthogonal to `u` at `x`. -/
theorem chiCovector_eq_decomp (u : ObserverField g)
    (b : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) {x : M}
    (hub : g x (u x) (b x) = 0) (v : TangentSpace I x) :
    chiCovector u b x v =
      u.vorticity x v (b x) + u.shear x v (b x) +
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * u.expansion x * g x (b x) v := by
  rw [chiCovector_apply, u.metric_covDeriv_eq_decomp x v (b x), u.spatialProj_apply, hub,
    g.apply_comm x v (b x)]
  ring

/-- The relative bilinear tensor `A_{μν}` governing the transformation of vorticity and shear
between two observers `u` and `u_tilde`. -/
def relTensorA (u u_tilde : ObserverField g) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  let f := relFactor u u_tilde
  let b := relBoost u u_tilde
  LinearMap.mk₂ ℝ
    (fun v w ↦
      g x (u x) v * mvfderiv I f x w + g x (g.leviCivitaConnection b x w) v +
        f x * g x (u.accel x) v * (f x * g x (u_tilde x) w - g x (u x) w) +
        g x (u x) v * g x (b x) w * mvfderiv I f x (u_tilde x) +
        (g x (g.leviCivitaConnection b x (u_tilde x)) v +
          f x * chiCovector u b x v) * g x (u_tilde x) w +
        f x * g x (u x) v * g x (u x) w * mvfderiv I f x (u_tilde x))
    (fun v₁ v₂ w ↦ by simp only [map_add]; ring)
    (fun c v w ↦ by simp only [map_smul, smul_eq_mul]; ring)
    (fun v w₁ w₂ ↦ by simp only [map_add, add_apply]; ring)
    (fun c v w ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; ring)

theorem relTensorA_apply (u u_tilde : ObserverField g) (x : M) (v w : TangentSpace I x) :
    let f := relFactor u u_tilde
    let b := relBoost u u_tilde
    relTensorA u u_tilde x v w =
      g x (u x) v * mvfderiv I f x w + g x (g.leviCivitaConnection b x w) v +
        f x * g x (u.accel x) v * (f x * g x (u_tilde x) w - g x (u x) w) +
        g x (u x) v * g x (b x) w * mvfderiv I f x (u_tilde x) +
        (g x (g.leviCivitaConnection b x (u_tilde x)) v +
          f x * chiCovector u b x v) * g x (u_tilde x) w +
        f x * g x (u x) v * g x (u x) w * mvfderiv I f x (u_tilde x) := by rfl

/-- The trace-correction bilinear tensor `B_{μν} = \tilde{h}_{μν} \tilde{\Theta} - f h_{μν} \Theta`
appearing in the shear transformation law. -/
def relTensorB (u u_tilde : ObserverField g) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  u_tilde.expansion x • u_tilde.spatialProj x -
    (relFactor u u_tilde x * u.expansion x) • u.spatialProj x

theorem relTensorB_apply (u u_tilde : ObserverField g) (x : M) (v w : TangentSpace I x) :
    relTensorB u u_tilde x v w =
      u_tilde.expansion x * u_tilde.spatialProj x v w -
        relFactor u u_tilde x * u.expansion x * u.spatialProj x v w := by
  simp [relTensorB]

/-- Expanded representation of `B_{μν}` in terms of `u`, `\tilde{u}`, `f`, and `b`:
`B_{μν} = (\tilde{u}_μ \tilde{u}_ν - u_μ u_ν + h_{μν})(∇_u f + ∇_ρ b^ρ)`
`  + (\tilde{u}_μ \tilde{u}_ν - u_μ u_ν) f Θ`. -/
theorem relTensorB_eq_decomp (u u_tilde : ObserverField g) (x : M) (v w : TangentSpace I x) :
    let f := relFactor u u_tilde
    let b := relBoost u u_tilde
    relTensorB u u_tilde x v w =
      (g x (u_tilde x) v * g x (u_tilde x) w - g x (u x) v * g x (u x) w +
          u.spatialProj x v w) *
        (mvfderiv I f x (u x) + divVec g.leviCivitaConnection b x) +
      (g x (u_tilde x) v * g x (u_tilde x) w - g x (u x) v * g x (u x) w) *
        (f x * u.expansion x) := by
  intro f b
  rw [relTensorB_apply, tilde_expansion_eq u u_tilde x, u_tilde.spatialProj_apply,
    metric_eq_neg_mul_add_spatialProj u x v w]
  dsimp only [f, b]
  ring

private theorem tilde_covDeriv_add_accel_eq (u u_tilde : ObserverField g) (x : M)
    (v w : TangentSpace I x) :
    g x (g.leviCivitaConnection u_tilde x w) v +
        g x (u_tilde.accel x) v * g x (u_tilde x) w =
      relFactor u u_tilde x *
          (g x (g.leviCivitaConnection u x w) v + g x (u.accel x) v * g x (u x) w) +
        relTensorA u u_tilde x v w := by
  let f := relFactor u u_tilde
  let b := relBoost u u_tilde
  have hcov : ∀ z : TangentSpace I x,
      g x (g.leviCivitaConnection u_tilde x z) v =
        mvfderiv I f x z * g x (u x) v + f x * g x (g.leviCivitaConnection u x z) v +
          g x (g.leviCivitaConnection b x z) v := fun z ↦ by
    rw [tilde_covDeriv_apply u u_tilde x z]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, f, b]
  have hcov_ut : g x (g.leviCivitaConnection u x (u_tilde x)) v =
      f x * g x (u.accel x) v + chiCovector u b x v := by
    conv_lhs => rw [tilde_eq_relFactor_smul_add_relBoost u u_tilde x]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ObserverField.accel_def,
      chiCovector_apply, f, b]
  have hacc : g x (u_tilde.accel x) v =
      mvfderiv I f x (u_tilde x) * g x (u x) v +
        f x * (f x * g x (u.accel x) v + chiCovector u b x v) +
        g x (g.leviCivitaConnection b x (u_tilde x)) v := by
    rw [ObserverField.accel_def, hcov (u_tilde x), hcov_ut]
  rw [hcov w, hacc, relTensorA_apply]
  change mvfderiv I f x w * g x (u x) v + f x * g x (g.leviCivitaConnection u x w) v +
        g x (g.leviCivitaConnection b x w) v +
      (mvfderiv I f x (u_tilde x) * g x (u x) v +
        f x * (f x * g x (u.accel x) v + chiCovector u b x v) +
        g x (g.leviCivitaConnection b x (u_tilde x)) v) * g x (u_tilde x) w =
    f x * (g x (g.leviCivitaConnection u x w) v + g x (u.accel x) v * g x (u x) w) +
      (g x (u x) v * mvfderiv I f x w + g x (g.leviCivitaConnection b x w) v +
        f x * g x (u.accel x) v * (f x * g x (u_tilde x) w - g x (u x) w) +
        g x (u x) v * g x (b x) w * mvfderiv I f x (u_tilde x) +
        (g x (g.leviCivitaConnection b x (u_tilde x)) v +
          f x * chiCovector u b x v) * g x (u_tilde x) w +
        f x * g x (u x) v * g x (u x) w * mvfderiv I f x (u_tilde x))
  have hlin : mvfderiv I f x (u_tilde x) * g x (u x) v * g x (u_tilde x) w =
      g x (u x) v * g x (b x) w * mvfderiv I f x (u_tilde x) +
        f x * g x (u x) v * g x (u x) w * mvfderiv I f x (u_tilde x) := by
    rw [metric_tilde_left u u_tilde x w]; dsimp only [f, b]; ring
  linarith

/-- Transformation law for the vorticity tensor in terms of `A_{[μν]}`:
`\tilde{\omega}_{μν} = f \omega_{μν} + (1 / 2)(A_{μν} - A_{νμ})`. -/
theorem tilde_vorticity_eq_relTensorA (u u_tilde : ObserverField g) (x : M)
    (v w : TangentSpace I x) :
    u_tilde.vorticity x v w =
      relFactor u u_tilde x * u.vorticity x v w +
        (2⁻¹ : ℝ) * (relTensorA u u_tilde x v w - relTensorA u u_tilde x w v) := by
  have hvw := tilde_covDeriv_add_accel_eq u u_tilde x v w
  have hwv := tilde_covDeriv_add_accel_eq u u_tilde x w v
  rw [u_tilde.vorticity_apply, u.vorticity_apply]
  linarith

/-- Transformation law for the shear tensor in terms of `A_{(μν)}` and `B_{μν}`:
`\tilde{\sigma}_{μν} = f \sigma_{μν} + (1 / 2)(A_{μν} + A_{νμ}) - (n - 1)⁻¹ B_{μν}`. -/
theorem tilde_shear_eq_relTensorAB (u u_tilde : ObserverField g) (x : M)
    (v w : TangentSpace I x) :
    u_tilde.shear x v w =
      relFactor u u_tilde x * u.shear x v w +
        (2⁻¹ : ℝ) * (relTensorA u u_tilde x v w + relTensorA u u_tilde x w v) -
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * relTensorB u u_tilde x v w := by
  have hvw := tilde_covDeriv_add_accel_eq u u_tilde x v w
  have hwv := tilde_covDeriv_add_accel_eq u u_tilde x w v
  have hK : u_tilde.extrinsicCurv x v w =
      relFactor u u_tilde x * u.extrinsicCurv x v w +
        (2⁻¹ : ℝ) * (relTensorA u u_tilde x v w + relTensorA u u_tilde x w v) := by
    rw [u_tilde.extrinsicCurv_apply, u.extrinsicCurv_apply]; linarith
  rw [u_tilde.extrinsicCurv_eq_shear_add x v w, u.extrinsicCurv_eq_shear_add x v w] at hK
  have hsub := congrArg
    (fun t ↦ t - ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * u_tilde.expansion x *
      u_tilde.spatialProj x v w) hK
  change u_tilde.shear x v w +
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * u_tilde.expansion x * u_tilde.spatialProj x v w -
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * u_tilde.expansion x * u_tilde.spatialProj x v w =
    relFactor u u_tilde x *
        (u.shear x v w +
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * u.expansion x * u.spatialProj x v w) +
      2⁻¹ * (relTensorA u u_tilde x v w + relTensorA u u_tilde x w v) -
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * u_tilde.expansion x *
        u_tilde.spatialProj x v w at hsub
  rw [add_sub_cancel_right] at hsub
  rw [hsub, relTensorB_apply]
  ring

/-- Explicit expanded vorticity transformation law obtained after substituting the kinematic
decomposition of `χ_μ`. -/
theorem tilde_vorticity_eq_expanded (u u_tilde : ObserverField g) (x : M)
    (v w : TangentSpace I x) :
    let f := relFactor u u_tilde
    let b := relBoost u u_tilde
    u_tilde.vorticity x v w =
      f x * u.vorticity x v w +
        (2⁻¹ : ℝ) * (g x (u x) v * mvfderiv I f x w - g x (u x) w * mvfderiv I f x v) +
        (2⁻¹ : ℝ) * (g x (g.leviCivitaConnection b x w) v -
          g x (g.leviCivitaConnection b x v) w) +
        (2⁻¹ : ℝ) * f x *
          (g x (u.accel x) v * (f x * g x (u_tilde x) w - g x (u x) w) -
            g x (u.accel x) w * (f x * g x (u_tilde x) v - g x (u x) v)) +
        (2⁻¹ : ℝ) * (g x (u x) v * g x (b x) w - g x (u x) w * g x (b x) v) *
          (mvfderiv I f x (u_tilde x) -
            ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * u.expansion x * (f x) ^ 2) +
        (2⁻¹ : ℝ) *
          ((g x (g.leviCivitaConnection b x (u_tilde x)) v +
              f x * (u.shear x (b x) v - u.vorticity x (b x) v)) * g x (u_tilde x) w -
            (g x (g.leviCivitaConnection b x (u_tilde x)) w +
              f x * (u.shear x (b x) w - u.vorticity x (b x) w)) * g x (u_tilde x) v) := by
  intro f b
  have hchi_v := chiCovector_eq_decomp u b (metric_self_relBoost u u_tilde x) v
  have hchi_w := chiCovector_eq_decomp u b (metric_self_relBoost u u_tilde x) w
  rw [tilde_vorticity_eq_relTensorA u u_tilde x v w, relTensorA_apply, relTensorA_apply]
  dsimp only [f, b] at hchi_v hchi_w ⊢
  rw [hchi_v, hchi_w, u.vorticity_antisymm x v (b x), u.vorticity_antisymm x w (b x),
    u.shear_symm x v (b x), u.shear_symm x w (b x)]
  have htrace_antisym :
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * u.expansion x * f x *
          (g x (b x) v * g x (u_tilde x) w - g x (b x) w * g x (u_tilde x) v) =
        -((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * u.expansion x * (f x) ^ 2 *
          (g x (u x) v * g x (b x) w - g x (u x) w * g x (b x) v) := by
    rw [metric_tilde_left u u_tilde x w, metric_tilde_left u u_tilde x v]
    dsimp only [f, b]
    ring
  dsimp only [f, b] at htrace_antisym ⊢
  linarith [htrace_antisym]

/-- The vorticity-free differential 2-form expression governing whether a transformed observer
`u_tilde` preserves the existence of an orthogonal foliation relative to a foliation-generating
observer `u` with boost parameters `(f, b)`. -/
def foliationRelForm (u : ObserverField g) (f : M → ℝ)
    (b : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (u_tilde : ObserverField g)
    (x : M) (v w : TangentSpace I x) : ℝ :=
  (2⁻¹ : ℝ) * (g x (u x) v * mvfderiv I f x w - g x (u x) w * mvfderiv I f x v) +
    (2⁻¹ : ℝ) * (g x (g.leviCivitaConnection b x w) v -
      g x (g.leviCivitaConnection b x v) w) +
    (2⁻¹ : ℝ) * f x *
      (g x (u.accel x) v * (f x * g x (u_tilde x) w - g x (u x) w) -
        g x (u.accel x) w * (f x * g x (u_tilde x) v - g x (u x) v)) +
    (2⁻¹ : ℝ) * (g x (u x) v * g x (b x) w - g x (u x) w * g x (b x) v) *
      (mvfderiv I f x (u_tilde x) -
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * u.expansion x * (f x) ^ 2) +
    (2⁻¹ : ℝ) *
      ((g x (g.leviCivitaConnection b x (u_tilde x)) v +
          f x * u.shear x (b x) v) * g x (u_tilde x) w -
        (g x (g.leviCivitaConnection b x (u_tilde x)) w +
          f x * u.shear x (b x) w) * g x (u_tilde x) v)

theorem foliationRelForm_def (u : ObserverField g) (f : M → ℝ)
    (b : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (u_tilde : ObserverField g)
    (x : M) (v w : TangentSpace I x) :
    foliationRelForm u f b u_tilde x v w =
      (2⁻¹ : ℝ) * (g x (u x) v * mvfderiv I f x w - g x (u x) w * mvfderiv I f x v) +
        (2⁻¹ : ℝ) * (g x (g.leviCivitaConnection b x w) v -
          g x (g.leviCivitaConnection b x v) w) +
        (2⁻¹ : ℝ) * f x *
          (g x (u.accel x) v * (f x * g x (u_tilde x) w - g x (u x) w) -
            g x (u.accel x) w * (f x * g x (u_tilde x) v - g x (u x) v)) +
        (2⁻¹ : ℝ) * (g x (u x) v * g x (b x) w - g x (u x) w * g x (b x) v) *
          (mvfderiv I f x (u_tilde x) -
            ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * u.expansion x * (f x) ^ 2) +
        (2⁻¹ : ℝ) *
          ((g x (g.leviCivitaConnection b x (u_tilde x)) v +
              f x * u.shear x (b x) v) * g x (u_tilde x) w -
            (g x (g.leviCivitaConnection b x (u_tilde x)) w +
              f x * u.shear x (b x) w) * g x (u_tilde x) v) := by rfl

/-- Equivalence characterizing when a second observer `u_tilde` defines a foliation given that `u`
already defines a foliation (`ω = 0`). -/
theorem tilde_isDistFoliation_iff_of_isDistFoliation (u u_tilde : ObserverField g)
    (hu : u.almostProduct.IsDistFoliation) :
    u_tilde.almostProduct.IsDistFoliation ↔
      ∀ (x : M) (v w : TangentSpace I x),
        foliationRelForm u (relFactor u u_tilde) (relBoost u u_tilde) u_tilde x v w = 0 := by
  have hu_vort : ∀ x : M, u.vorticity x = 0 := (u.spatialDist_isDistFoliation_iff).mp hu
  rw [u_tilde.spatialDist_isDistFoliation_iff]
  refine forall_congr' fun x ↦ ?_
  rw [LinearMap.ext_iff₂]
  refine forall_congr' fun v ↦ forall_congr' fun w ↦ ?_
  rw [LinearMap.zero_apply, LinearMap.zero_apply, tilde_vorticity_eq_expanded u u_tilde x v w,
    foliationRelForm_def]
  simp [hu_vort x]

/-- When both observers `u` and `u_tilde` define orthogonal foliations, the relative parameters
`(f, b)` satisfy the first-order vorticity-free differential system everywhere on `M`. -/
theorem vorticity_free_pde_of_two_foliations (u u_tilde : ObserverField g)
    (hu : u.almostProduct.IsDistFoliation)
    (hut : u_tilde.almostProduct.IsDistFoliation) (x : M) (v w : TangentSpace I x) :
    foliationRelForm u (relFactor u u_tilde) (relBoost u u_tilde) u_tilde x v w = 0 :=
  (tilde_isDistFoliation_iff_of_isDistFoliation u u_tilde hu).mp hut x v w

end KinematicTransforms

end ObserverRelations

/-! ### 4. Foliation Condition Under Local Lorentz Transformations -/

namespace OrthonormalTetrad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {m : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- Under any smooth field of pure Lorentz rotations `Λ`, the transformed observer `{}^{\mathrm{R}}
\tilde{u}` is identical to `e.observer` (`{}^{\mathrm{R}}\tilde{u}^μ = u^μ`). -/
theorem lorentzTransform_observer_eq_of_pureRotation (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΛ_smooth : ∀ A B, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Λ x A B))
    (hR : ∀ x, IsPureLorentzRotation (Λ x)) :
    (e.lorentzTransform Λ hΛ_smooth (fun x ↦ (hR x).isLorentzMatrix)).observer = e.observer := by
  ext x : 2
  change (e.lorentzTransform Λ hΛ_smooth (fun x ↦ (hR x).isLorentzMatrix)).observer x =
    e.observer x
  rw [e.lorentzTransform_observer_apply]
  simp [(hR x).col0]

/-- Equivalence of the foliation condition under a smooth pure Lorentz rotation. -/
theorem pureRotation_isDistFoliation_iff [FiniteDimensional ℝ E] (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΛ_smooth : ∀ A B, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Λ x A B))
    (hR : ∀ x, IsPureLorentzRotation (Λ x)) :
    let eR := e.lorentzTransform Λ hΛ_smooth (fun x ↦ (hR x).isLorentzMatrix)
    eR.observer.almostProduct.IsDistFoliation ↔ e.observer.almostProduct.IsDistFoliation := by
  intro eR
  rw [e.lorentzTransform_observer_eq_of_pureRotation Λ hΛ_smooth hR]

/-- If `e.observer` admits an orthogonal foliation, then the observer obtained from any smooth pure
Lorentz rotation also admits a foliation. -/
theorem pureRotation_isDistFoliation [FiniteDimensional ℝ E] (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΛ_smooth : ∀ A B, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Λ x A B))
    (hR : ∀ x, IsPureLorentzRotation (Λ x))
    (hu : e.observer.almostProduct.IsDistFoliation) :
    let eR := e.lorentzTransform Λ hΛ_smooth (fun x ↦ (hR x).isLorentzMatrix)
    eR.observer.almostProduct.IsDistFoliation :=
  (e.pureRotation_isDistFoliation_iff Λ hΛ_smooth hR).mpr hu

/-- Full geometric invariance under a smooth pure Lorentz rotation: the almost-product structure,
spatial distribution, spatial projector, acceleration, expansion, vorticity, shear, and extrinsic
curvature of the rotated observer coincide identically with those of `e.observer`. -/
theorem pureRotation_geometry_unchanged [FiniteDimensional ℝ E] (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΛ_smooth : ∀ A B, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Λ x A B))
    (hR : ∀ x, IsPureLorentzRotation (Λ x)) :
    let uR := (e.lorentzTransform Λ hΛ_smooth (fun x ↦ (hR x).isLorentzMatrix)).observer
    uR.almostProduct = e.observer.almostProduct ∧
      uR.spatialDist = e.observer.spatialDist ∧
      uR.spatialProj = e.observer.spatialProj ∧
      uR.accel = e.observer.accel ∧
      uR.expansion = e.observer.expansion ∧
      uR.vorticity = e.observer.vorticity ∧
      uR.shear = e.observer.shear ∧
      uR.extrinsicCurv = e.observer.extrinsicCurv := by
  intro uR
  have hu : uR = e.observer := e.lorentzTransform_observer_eq_of_pureRotation Λ hΛ_smooth hR
  simp [hu]

/-- For a Lorentz-transformed tetrad `\tilde{e}_A = Λ^B_A e_B`, the relative factor between
`u = e₀` and `\tilde{u} = \tilde{e}_0` is `f(x) = Λ(x)^0_0`. -/
theorem relFactor_lorentzTransform (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΛ_smooth : ∀ A B, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Λ x A B))
    (hΛ : ∀ x, IsLorentzMatrix (Λ x)) :
    relFactor e.observer (e.lorentzTransform Λ hΛ_smooth hΛ).observer = fun x ↦ Λ x 0 0 := by
  funext x
  rw [relFactor_def, e.observer_apply, e.lorentzTransform_observer_apply, map_sum,
    Fin.sum_univ_succ]
  have hz : ∀ i : Fin m, ¬ ((0 : Fin (m + 1)) = i.succ) := fun i h ↦ Fin.succ_ne_zero i h.symm
  simp [e.ortho x, minkowskiEta_apply, hz]

/-- For a Lorentz-transformed tetrad `\tilde{e}_A = Λ^B_A e_B`, the relative boost vector field
between `u = e₀` and `\tilde{u} = \tilde{e}_0` is `b(x) = ∑ i : Fin m, Λ(x)^{i+1}_0 • e_{i+1}(x)`.
-/
theorem relBoost_lorentzTransform (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΛ_smooth : ∀ A B, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Λ x A B))
    (hΛ : ∀ x, IsLorentzMatrix (Λ x)) :
    relBoost e.observer (e.lorentzTransform Λ hΛ_smooth hΛ).observer =
      e.lorentzBoostSection Λ hΛ_smooth := by
  ext x : 1
  rw [relBoost_apply, e.relFactor_lorentzTransform Λ hΛ_smooth hΛ, e.observer_apply,
    e.lorentzTransform_observer_apply, e.lorentzBoostSection_apply, Fin.sum_univ_succ]
  abel

/-- Necessary and sufficient partial differential condition for a Lorentz-transformed observer
`\tilde{u} = Λ^A_0 e_A` (`f = Λ^0_0`, `b = ∑ i, Λ^{i+1}_0 e_{i+1}`) to generate an orthogonal
foliation when `u = e₀` already generates a foliation. -/
theorem lorentzTransform_isDistFoliation_iff [FiniteDimensional ℝ E] (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΛ_smooth : ∀ A B, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Λ x A B))
    (hΛ : ∀ x, IsLorentzMatrix (Λ x))
    (hu : e.observer.almostProduct.IsDistFoliation) :
    let u := e.observer
    let u_tilde := (e.lorentzTransform Λ hΛ_smooth hΛ).observer
    let f : M → ℝ := fun x ↦ Λ x 0 0
    let b := e.lorentzBoostSection Λ hΛ_smooth
    u_tilde.almostProduct.IsDistFoliation ↔
      ∀ (x : M) (v w : TangentSpace I x),
        (2⁻¹ : ℝ) * (g x (u x) v * mvfderiv I f x w - g x (u x) w * mvfderiv I f x v) +
          (2⁻¹ : ℝ) * (g x (g.leviCivitaConnection b x w) v -
            g x (g.leviCivitaConnection b x v) w) +
          (2⁻¹ : ℝ) * f x *
            (g x (u.accel x) v * (f x * g x (u_tilde x) w - g x (u x) w) -
              g x (u.accel x) w * (f x * g x (u_tilde x) v - g x (u x) v)) +
          (2⁻¹ : ℝ) * (g x (u x) v * g x (b x) w - g x (u x) w * g x (b x) v) *
            (mvfderiv I f x (u_tilde x) -
              ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * u.expansion x * (f x) ^ 2) +
          (2⁻¹ : ℝ) *
            ((g x (g.leviCivitaConnection b x (u_tilde x)) v +
                f x * u.shear x (b x) v) * g x (u_tilde x) w -
              (g x (g.leviCivitaConnection b x (u_tilde x)) w +
                f x * u.shear x (b x) w) * g x (u_tilde x) v) = 0 := by
  intro u u_tilde f b
  have h := tilde_isDistFoliation_iff_of_isDistFoliation u u_tilde hu
  rw [e.relFactor_lorentzTransform Λ hΛ_smooth hΛ,
    e.relBoost_lorentzTransform Λ hΛ_smooth hΛ] at h
  exact h

/-- Sufficient condition for a Lorentz-transformed observer `\tilde{u} = Λ^A_0 e_A` to admit an
orthogonal foliation when `u = e₀` admits a foliation and `foliationRelForm` vanishes everywhere.
-/
theorem lorentzTransform_isDistFoliation_of_cond [FiniteDimensional ℝ E]
    (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΛ_smooth : ∀ A B, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Λ x A B))
    (hΛ : ∀ x, IsLorentzMatrix (Λ x))
    (hu : e.observer.almostProduct.IsDistFoliation)
    (hcond : ∀ (x : M) (v w : TangentSpace I x),
      foliationRelForm e.observer (fun x ↦ Λ x 0 0) (e.lorentzBoostSection Λ hΛ_smooth)
        (e.lorentzTransform Λ hΛ_smooth hΛ).observer x v w = 0) :
    (e.lorentzTransform Λ hΛ_smooth hΛ).observer.almostProduct.IsDistFoliation :=
  (e.lorentzTransform_isDistFoliation_iff Λ hΛ_smooth hΛ hu).mpr hcond

/-- Frobenius involutivity equivalence for the spatial distribution of a Lorentz-transformed
observer `\tilde{u} = Λ^A_0 e_A` when `u = e₀` admits an orthogonal foliation. -/
theorem lorentzTransform_isInvolutiveDistribution_iff [FiniteDimensional ℝ E]
    (e : OrthonormalTetrad m g)
    (Λ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΛ_smooth : ∀ A B, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Λ x A B))
    (hΛ : ∀ x, IsLorentzMatrix (Λ x))
    (hu : e.observer.almostProduct.IsDistFoliation) :
    IsInvolutiveDistribution I (e.lorentzTransform Λ hΛ_smooth hΛ).observer.spatialDist ↔
      ∀ (x : M) (v w : TangentSpace I x),
        foliationRelForm e.observer (fun x ↦ Λ x 0 0) (e.lorentzBoostSection Λ hΛ_smooth)
          (e.lorentzTransform Λ hΛ_smooth hΛ).observer x v w = 0 := by
  let u_tilde := (e.lorentzTransform Λ hΛ_smooth hΛ).observer
  rw [u_tilde.spatialDist_isInvolutiveDistribution_iff,
    ← u_tilde.spatialDist_isDistFoliation_iff]
  exact e.lorentzTransform_isDistFoliation_iff Λ hΛ_smooth hΛ hu

end OrthonormalTetrad

/-! ### 5. Counterexamples to Sign Typos in Section 2.2.4 Eqs. (245) and (249) -/

section ProjectorSignCounterexamples

private def sampleRestObs : ObserverField (minkowskiMetric4 ⊤) where
  toContMDiffSection := chartVecSection ⊤ (fun _ ↦ ![1, 0, 0, 0]) (fun _ ↦ contDiffOn_const)
  norm_sq x := by
    rw [minkowskiMetric4_apply, chartTangentEquiv_chartVecSection]
    norm_num

private def sampleBoostObs : ObserverField (minkowskiMetric4 ⊤) where
  toContMDiffSection :=
    chartVecSection ⊤ (fun _ ↦ ![Real.sqrt 2, 1, 0, 0]) (fun _ ↦ contDiffOn_const)
  norm_sq x := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [minkowskiMetric4_apply, chartTangentEquiv_chartVecSection]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [h2]

/-- On 4D Minkowski spacetime with distinct unit timelike observers `u = (1, 0, 0, 0)` and
`\tilde{u} = (√2, 1, 0, 0)` (`f = √2`, `b = (0, 1, 0, 0) ≠ 0`), the variant with `- \tilde{h}_{μν}`
in the spatial-projector identity fails on the transverse spatial vector `∂_y` (`1 ≠ -1`). -/
theorem spatialProj_eq_of_decomp_paperSign_false :
    ∃ (u u_tilde : ObserverField (minkowskiMetric4 ⊤))
      (x : (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)))
      (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x),
      relBoost u u_tilde x ≠ 0 ∧
      u.spatialProj x v w ≠
        (1 - (relFactor u u_tilde x) ^ 2) * minkowskiMetric4 ⊤ x (u x) v *
            minkowskiMetric4 ⊤ x (u x) w -
          relFactor u u_tilde x *
            (minkowskiMetric4 ⊤ x (u x) v * minkowskiMetric4 ⊤ x (relBoost u u_tilde x) w +
              minkowskiMetric4 ⊤ x (relBoost u u_tilde x) v * minkowskiMetric4 ⊤ x (u x) w) -
          minkowskiMetric4 ⊤ x (relBoost u u_tilde x) v *
            minkowskiMetric4 ⊤ x (relBoost u u_tilde x) w -
          u_tilde.spatialProj x v w := by
  let x : (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)) := ⟨0, trivial⟩
  refine ⟨sampleRestObs, sampleBoostObs, x, chartCoordBasis ⊤ x 2, chartCoordBasis ⊤ x 2, ?_, ?_⟩
  · intro hb
    have h1 := congrFun (congrArg (chartTangentEquiv ⊤ x) hb) 1
    simp [relBoost_apply, sampleRestObs, sampleBoostObs] at h1
  · have hu2 : minkowskiMetric4 ⊤ x (sampleRestObs x) (chartCoordBasis ⊤ x 2) = 0 := by
      rw [minkowskiMetric4_apply, chartTangentEquiv_chartCoordBasis]
      simp [sampleRestObs]
    have hut2 : minkowskiMetric4 ⊤ x (sampleBoostObs x) (chartCoordBasis ⊤ x 2) = 0 := by
      rw [minkowskiMetric4_apply, chartTangentEquiv_chartCoordBasis]
      simp [sampleBoostObs]
    have hb2 : minkowskiMetric4 ⊤ x (relBoost sampleRestObs sampleBoostObs x)
        (chartCoordBasis ⊤ x 2) = 0 := by
      rw [relBoost_apply]
      simp [hu2, hut2]
    have hg22 : minkowskiMetric4 ⊤ x (chartCoordBasis ⊤ x 2) (chartCoordBasis ⊤ x 2) = 1 := by
      rw [minkowskiMetric4_apply, chartTangentEquiv_chartCoordBasis]
      norm_num
    have hL : sampleRestObs.spatialProj x (chartCoordBasis ⊤ x 2) (chartCoordBasis ⊤ x 2) = 1 := by
      rw [ObserverField.spatialProj_apply, hg22, hu2]
      norm_num
    have hR : sampleBoostObs.spatialProj x (chartCoordBasis ⊤ x 2) (chartCoordBasis ⊤ x 2) = 1 := by
      rw [ObserverField.spatialProj_apply, hg22, hut2]
      norm_num
    intro heq
    rw [hL, hR, hu2, hb2] at heq
    norm_num at heq

/-- On 4D Minkowski spacetime with distinct unit timelike observers `u = (1, 0, 0, 0)` and
`\tilde{u} = (√2, 1, 0, 0)` (`f = √2`, `b = (0, 1, 0, 0) ≠ 0`), the sign-inverted expression
`(f² - 1) u_ν + f b_ν` differs from `u^μ \tilde{h}_{μν}` on `∂_t` (`1 ≠ -1`). -/
theorem tilde_spatialProj_apply_u_paperSign_false :
    ∃ (u u_tilde : ObserverField (minkowskiMetric4 ⊤))
      (x : (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)))
      (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x),
      relBoost u u_tilde x ≠ 0 ∧
      u_tilde.spatialProj x (u x) v ≠
        ((relFactor u u_tilde x) ^ 2 - 1) * minkowskiMetric4 ⊤ x (u x) v +
          relFactor u u_tilde x * minkowskiMetric4 ⊤ x (relBoost u u_tilde x) v := by
  let x : (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)) := ⟨0, trivial⟩
  refine ⟨sampleRestObs, sampleBoostObs, x, chartCoordBasis ⊤ x 0, ?_, ?_⟩
  · intro hb
    have h1 := congrFun (congrArg (chartTangentEquiv ⊤ x) hb) 1
    simp [relBoost_apply, sampleRestObs, sampleBoostObs] at h1
  · have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hf : relFactor sampleRestObs sampleBoostObs x = Real.sqrt 2 := by
      rw [relFactor_def, minkowskiMetric4_apply]
      simp [sampleRestObs, sampleBoostObs]
    have hu0 : minkowskiMetric4 ⊤ x (sampleRestObs x) (chartCoordBasis ⊤ x 0) = -1 := by
      rw [minkowskiMetric4_apply, chartTangentEquiv_chartCoordBasis]
      simp [sampleRestObs]
    have hut0 : minkowskiMetric4 ⊤ x (sampleBoostObs x) (chartCoordBasis ⊤ x 0) =
        -Real.sqrt 2 := by
      rw [minkowskiMetric4_apply, chartTangentEquiv_chartCoordBasis]
      simp [sampleBoostObs]
    have hb0 : minkowskiMetric4 ⊤ x (relBoost sampleRestObs sampleBoostObs x)
        (chartCoordBasis ⊤ x 0) = 0 := by
      rw [relBoost_apply]
      simp [hf, hu0, hut0]
    have hL : sampleBoostObs.spatialProj x (sampleRestObs x) (chartCoordBasis ⊤ x 0) = 1 := by
      rw [tilde_spatialProj_apply_u, hf, hu0, hb0, h2]
      norm_num
    intro heq
    rw [hL, hf, hu0, hb0, h2] at heq
    norm_num at heq

end ProjectorSignCounterexamples

end Papers.arxiv_2408_16513
