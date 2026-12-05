module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Grey, Nicholas Fisher, Andrew
   Glaws, "Explainable Binary Classification of Separable Shape Ensembles", arXiv:2410.12994
   (v1), https://arxiv.org/abs/2410.12994v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_12994/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_12994.MatrixManifolds

/-!
# Separable Shape Tensors and Landmark Standardizations

This module formalizes Section 1.5 (`Separable Shape Tensors`) of
Zachary Grey, Nicholas Fisher, and Andrew Glaws,
*Explainable Binary Classification of Separable Shape Ensembles* (`arXiv:2410.12994v1`).

## Main declarations

* `Papers.arxiv_2410_12994.landmarkMatrix`, `Papers.arxiv_2410_12994.onesMatrix`,
  `Papers.arxiv_2410_12994.centeringOp`, `Papers.arxiv_2410_12994.centeredLandmarks`:
  discrete landmark evaluation matrices $X = (\boldsymbol{c}(s_1), \dots,
  \boldsymbol{c}(s_n))^{\top}$, unbiased centering $B(X) = \frac{1}{n} \mathbf{1}_{n,n} X$,
  and centered configurations $X - B(X)$ with idempotence, zero column mean, translation
  invariance, and right-$GL(d, \mathbb{R})$ equivariance.
* `Papers.arxiv_2410_12994.ThinSVDData`,
  `Papers.arxiv_2410_12994.exists_thinSVDData_of_mem_noncompactStiefel`,
  `Papers.arxiv_2410_12994.polar_decomposition_unique`,
  `Papers.arxiv_2410_12994.existsUnique_polar_standardization`,
  `Papers.arxiv_2410_12994.separableShapeTensor`:
  thin SVD existence (with orientation-preserving $U \in SO(d)$), affine and polar landmark
  standardizations, uniqueness of the Stiefel–SPD polar factorization, and the separable shape
  tensor parametrization $X(\boldsymbol{t}, \boldsymbol{\ell}) =
  \widetilde{X}(\boldsymbol{t}) P(\boldsymbol{\ell})$.
* `Papers.arxiv_2410_12994.planarDiamondLandmarks`,
  `Papers.arxiv_2410_12994.planarDiamondSVD`:
  concrete $4 \times 2$ centered planar landmark configuration with distinct singular values
  $\sigma_1 = 2, \sigma_2 = 1$.

## Source correspondence

* Section 1.5 (`\label{subsec:SST}`, Eqs. 1–4, lines 217–260):
  `\label{eq:data}`, `\label{eq:SST}`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2410_12994

open Matrix
open scoped RealInnerProductSpace MatrixOrder

attribute [local instance] Classical.propDecidable

/-! ### Section 1.5: Landmark Sampling, Unbiased Centering, and Thin SVD Standardizations -/

/-- The $n \times d$ landmark configuration matrix $X = (\boldsymbol{c}(s_1), \dots,
\boldsymbol{c}(s_n))^{\top}$ sampled from a curve $\boldsymbol{c} : I \to \mathbb{R}^d$ at
parameter nodes $s_1, \dots, s_n$. -/
def landmarkMatrix {I : Type*} {n d : ℕ}
    (c : I → EuclideanSpace ℝ (Fin d)) (s : Fin n → I) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ c (s i) j

theorem landmarkMatrix_def {I : Type*} {n d : ℕ}
    (c : I → EuclideanSpace ℝ (Fin d)) (s : Fin n → I) :
    landmarkMatrix c s = Matrix.of fun i j ↦ c (s i) j :=
  rfl

@[simp, grind =]
theorem landmarkMatrix_apply {I : Type*} {n d : ℕ}
    (c : I → EuclideanSpace ℝ (Fin d)) (s : Fin n → I) (i : Fin n) (j : Fin d) :
    landmarkMatrix c s i j = c (s i) j :=
  rfl

/-- Right linear deformation equivariance: if $\boldsymbol{c}(u) = M^{\top}
\widetilde{\boldsymbol{c}}(u)$ for a $d \times d$ matrix $M$, then the sampled landmark matrix
satisfies $X = \widetilde{X} M$. -/
theorem landmarkMatrix_linearDeform {I : Type*} {n d : ℕ}
    (c_tilde : I → EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ) (s : Fin n → I) :
    landmarkMatrix (fun u ↦ WithLp.toLp 2 (Mᵀ *ᵥ (c_tilde u).ofLp)) s =
      landmarkMatrix c_tilde s * M := by
  ext i j
  simp [landmarkMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

theorem transpose_landmarkMatrix_linearDeform {I : Type*} {n d : ℕ}
    (c_tilde : I → EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ) (s : Fin n → I) :
    (landmarkMatrix (fun u ↦ WithLp.toLp 2 (Mᵀ *ᵥ (c_tilde u).ofLp)) s)ᵀ =
      Mᵀ * (landmarkMatrix c_tilde s)ᵀ := by
  rw [landmarkMatrix_linearDeform, transpose_mul]

/-- The $n \times n$ matrix of ones $\mathbf{1}_{n,n} \in \mathbb{R}^{n \times n}$. -/
def onesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ 1

theorem onesMatrix_def (n : ℕ) :
    onesMatrix n = Matrix.of fun _ _ ↦ 1 :=
  rfl

@[simp, grind =]
theorem onesMatrix_apply (n : ℕ) (i j : Fin n) :
    onesMatrix n i j = 1 :=
  rfl

@[simp]
theorem onesMatrix_transpose (n : ℕ) : (onesMatrix n)ᵀ = onesMatrix n := by
  ext i j
  rfl

theorem onesMatrix_mul_onesMatrix (n : ℕ) :
    onesMatrix n * onesMatrix n = (n : ℝ) • onesMatrix n := by
  ext i j
  simp [Matrix.mul_apply]

/-- The unbiased landmark centering operator $B(X) = \frac{1}{n} \mathbf{1}_{n,n} X$. -/
def centeringOp {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin n) (Fin d) ℝ :=
  (1 / (n : ℝ)) • (onesMatrix n * X)

theorem centeringOp_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    centeringOp X = (1 / (n : ℝ)) • (onesMatrix n * X) :=
  rfl

@[simp, grind =]
theorem centeringOp_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) (j : Fin d) :
    centeringOp X i j = (1 / (n : ℝ)) * ∑ k : Fin n, X k j := by
  simp [centeringOp, Matrix.mul_apply]

/-- The centered landmark configuration matrix $X - B(X)$. -/
def centeredLandmarks {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin n) (Fin d) ℝ :=
  X - centeringOp X

theorem centeredLandmarks_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    centeredLandmarks X = X - centeringOp X :=
  rfl

@[simp, grind =]
theorem centeredLandmarks_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (i : Fin n) (j : Fin d) :
    centeredLandmarks X i j = X i j - (1 / (n : ℝ)) * ∑ k : Fin n, X k j := by
  simp [centeredLandmarks]

theorem onesMatrix_mul_centeringOp {n d : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    onesMatrix n * centeringOp X = onesMatrix n * X := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [centeringOp, Matrix.mul_smul, ← Matrix.mul_assoc, onesMatrix_mul_onesMatrix,
    Matrix.smul_mul, smul_smul, one_div_mul_cancel hn', one_smul]

@[simp]
theorem centeringOp_idem {n d : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin d) ℝ) :
    centeringOp (centeringOp X) = centeringOp X := by
  rw [centeringOp, onesMatrix_mul_centeringOp hn, ← centeringOp]

@[simp]
theorem onesMatrix_mul_centeredLandmarks {n d : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    onesMatrix n * centeredLandmarks X = 0 := by
  rw [centeredLandmarks, Matrix.mul_sub, onesMatrix_mul_centeringOp hn, sub_self]

@[simp]
theorem centeringOp_centeredLandmarks {n d : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    centeringOp (centeredLandmarks X) = 0 := by
  rw [centeringOp, onesMatrix_mul_centeredLandmarks hn, smul_zero]

@[simp]
theorem centeredLandmarks_idem {n d : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin d) ℝ) :
    centeredLandmarks (centeredLandmarks X) = centeredLandmarks X := by
  rw [centeredLandmarks, centeringOp_centeredLandmarks hn, sub_zero]

/-- Constant row-wise translation matrix encoding a global translation by $\boldsymbol{b} \in
\mathbb{R}^d$ across all $n$ landmarks. -/
def translationMatrix (n : ℕ) {d : ℕ} (b : Fin d → ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun _ j ↦ b j

theorem translationMatrix_def (n : ℕ) {d : ℕ} (b : Fin d → ℝ) :
    translationMatrix n b = Matrix.of fun _ j ↦ b j :=
  rfl

@[simp, grind =]
theorem translationMatrix_apply (n : ℕ) {d : ℕ} (b : Fin d → ℝ) (i : Fin n) (j : Fin d) :
    translationMatrix n b i j = b j :=
  rfl

theorem centeringOp_translationMatrix {n : ℕ} {d : ℕ} (hn : 0 < n) (b : Fin d → ℝ) :
    centeringOp (translationMatrix n b) = translationMatrix n b := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext i j
  simp [centeringOp_apply, hn']

theorem centeringOp_add {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ) :
    centeringOp (X + Y) = centeringOp X + centeringOp Y := by
  simp [centeringOp, Matrix.mul_add, smul_add]

@[simp]
theorem centeredLandmarks_add_translationMatrix {n d : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) (b : Fin d → ℝ) :
    centeredLandmarks (X + translationMatrix n b) = centeredLandmarks X := by
  rw [centeredLandmarks, centeringOp_add, centeringOp_translationMatrix hn,
    add_sub_add_right_eq_sub, ← centeredLandmarks]

theorem centeringOp_mul {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin k) ℝ) :
    centeringOp (X * M) = centeringOp X * M := by
  simp [centeringOp, Matrix.mul_assoc, Matrix.smul_mul]

theorem centeredLandmarks_mul {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin k) ℝ) :
    centeredLandmarks (X * M) = centeredLandmarks X * M := by
  rw [centeredLandmarks, centeringOp_mul, ← Matrix.sub_mul, ← centeredLandmarks]

/-- Thin singular value decomposition data for a centered full-rank landmark matrix
$X_c \in \mathbb{R}^{n \times d}_*$: $(X_c)^{\top} = U \Sigma V^{\top}$ with $U \in O(d)$,
$V \in St(d, n)$, and strictly positive singular values $\sigma_1, \dots, \sigma_d > 0$. -/
structure ThinSVDData (n d : ℕ) where
  /-- The centered landmark configuration matrix $X_c = X - B(X) \in \mathbb{R}^{n \times d}$. -/
  X_c : Matrix (Fin n) (Fin d) ℝ
  /-- The $d \times d$ orthogonal matrix $U \in O(d)$ of right singular vectors. -/
  U : Matrix (Fin d) (Fin d) ℝ
  /-- The $d$ strictly positive singular values $\sigma_1, \dots, \sigma_d > 0$. -/
  σ : Fin d → ℝ
  /-- The $n \times d$ compact Stiefel matrix $V \in St(d, n)$ of left singular vectors. -/
  V : Matrix (Fin n) (Fin d) ℝ
  /-- Orthogonality $U \in O(d)$. -/
  U_mem_orthogonal : U ∈ Matrix.orthogonalGroup (Fin d) ℝ
  /-- Stiefel orthonormality $V^{\top} V = I_d$. -/
  V_mem_compactStiefel : V ∈ compactStiefel n d
  /-- Strict positivity of the singular values $\sigma_j > 0$. -/
  σ_pos : ∀ j : Fin d, 0 < σ j
  /-- Thin SVD factorization $X_c^{\top} = U \Sigma V^{\top}$. -/
  transpose_eq : X_cᵀ = U * Matrix.diagonal σ * Vᵀ

/-- Existence of an orientation-preserving thin SVD for every full-column-rank matrix
$X_c \in \mathbb{R}^{n \times d}_*$: there exists `S : ThinSVDData n d` with `S.X_c = X_c` and
$\det S.U = 1$ ($S.U \in SO(d)$). -/
theorem exists_thinSVDData_of_mem_noncompactStiefel {n d : ℕ}
    {X_c : Matrix (Fin n) (Fin d) ℝ} (hX : X_c ∈ noncompactStiefel n d) :
    ∃ S : ThinSVDData n d, S.X_c = X_c ∧ S.U.det = 1 := by
  have hG : X_cᵀ * X_c ∈ spdCone d :=
    mem_noncompactStiefel_iff_transpose_mul_self_mem_spdCone.mp hX
  obtain ⟨U, σ, hU_det, hσ_pos, hG_eq⟩ := exists_specialOrthogonal_eigendecomp_of_mem_spdCone hG
  let invD : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun j ↦ (σ j)⁻¹
  let V : Matrix (Fin n) (Fin d) ℝ := X_c * U.1 * invD
  have hUtU : U.1ᵀ * U.1 = 1 := transpose_mul_self_of_mem_orthogonalGroup U.2
  have hUUt : U.1 * U.1ᵀ = 1 := mul_transpose_self_of_mem_orthogonalGroup U.2
  have hD_inv : invD * Matrix.diagonal (fun j ↦ (σ j) ^ 2) * invD = 1 := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext j
    have hne : σ j ≠ 0 := (hσ_pos j).ne'
    field_simp [hne]
  have hV_stiefel : V ∈ compactStiefel n d := by
    rw [mem_compactStiefel_iff]
    calc
      Vᵀ * V = invD * U.1ᵀ * (X_cᵀ * X_c) * U.1 * invD := by
        simp [V, invD, transpose_mul, Matrix.mul_assoc]
      _ = invD * (U.1ᵀ * U.1) * Matrix.diagonal (fun j ↦ (σ j) ^ 2) * (U.1ᵀ * U.1) * invD := by
        rw [hG_eq]; simp [Matrix.mul_assoc]
      _ = invD * Matrix.diagonal (fun j ↦ (σ j) ^ 2) * invD := by
        rw [hUtU, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := hD_inv
  have hD_mul : invD * Matrix.diagonal σ = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext j
    exact inv_mul_cancel₀ (hσ_pos j).ne'
  have htrans : X_cᵀ = U.1 * Matrix.diagonal σ * Vᵀ := by
    have hfwd : V * Matrix.diagonal σ * U.1ᵀ = X_c := by
      calc
        V * Matrix.diagonal σ * U.1ᵀ = X_c * U.1 * (invD * Matrix.diagonal σ) * U.1ᵀ := by
          simp [V, Matrix.mul_assoc]
        _ = X_c * (U.1 * U.1ᵀ) := by rw [hD_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = X_c := by rw [hUUt, Matrix.mul_one]
    have h := congr_arg Matrix.transpose hfwd.symm
    simpa [transpose_mul, Matrix.mul_assoc] using h
  exact ⟨⟨X_c, U.1, σ, V, U.2, hV_stiefel, hσ_pos, htrans⟩, rfl, hU_det⟩

namespace ThinSVDData

variable {n d : ℕ} (S : ThinSVDData n d)

/-- Forward thin SVD factorization $X_c = V \Sigma U^{\top}$. -/
theorem matrix_eq : S.X_c = S.V * Matrix.diagonal S.σ * S.Uᵀ := by
  have h := congr_arg Matrix.transpose S.transpose_eq
  simpa [transpose_mul, Matrix.mul_assoc] using h

theorem diagonal_mem_spdCone : Matrix.diagonal S.σ ∈ spdCone d :=
  Papers.arxiv_2410_12994.diagonal_mem_spdCone S.σ_pos

theorem diagonal_mem_posDetGLSet : Matrix.diagonal S.σ ∈ posDetGLSet d :=
  spdCone_subset_posDetGLSet d S.diagonal_mem_spdCone

theorem diagonal_mem_glMatrixSet : Matrix.diagonal S.σ ∈ glMatrixSet d :=
  spdCone_subset_glMatrixSet d S.diagonal_mem_spdCone

/-- Representative undulation $\widetilde{X} \coloneqq V \in St(d, n)$ in the affine landmark
standardization. -/
def affineUndulation : Matrix (Fin n) (Fin d) ℝ :=
  S.V

/-- Linear deformation factor $M \coloneqq \Sigma U^{\top}$ in the affine landmark
standardization. -/
def affineScale : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal S.σ * S.Uᵀ

theorem affineUndulation_def : S.affineUndulation = S.V :=
  rfl

theorem affineScale_def : S.affineScale = Matrix.diagonal S.σ * S.Uᵀ :=
  rfl

/-- The affine standardization reconstructs $X_c = \widetilde{X} M$. -/
theorem affineUndulation_mul_affineScale :
    S.affineUndulation * S.affineScale = S.X_c := by
  rw [affineUndulation, affineScale, ← Matrix.mul_assoc, ← S.matrix_eq]

theorem affineUndulation_mem_compactStiefel :
    S.affineUndulation ∈ compactStiefel n d :=
  S.V_mem_compactStiefel

theorem affineUndulation_mem_noncompactStiefel :
    S.affineUndulation ∈ noncompactStiefel n d :=
  compactStiefel_subset_noncompactStiefel n d S.V_mem_compactStiefel

theorem affineScale_mem_glMatrixSet :
    S.affineScale ∈ glMatrixSet d :=
  mul_mem_glMatrixSet S.diagonal_mem_glMatrixSet
    (transpose_mem_glMatrixSet (orthogonalGroup_subset_glMatrixSet d S.U_mem_orthogonal))

theorem affineScale_mem_posDetGLSet (hU : 0 < S.U.det) :
    S.affineScale ∈ posDetGLSet d :=
  mul_mem_posDetGLSet S.diagonal_mem_posDetGLSet (transpose_mem_posDetGLSet hU)

/-- Representative undulation $\widetilde{X} \coloneqq V U^{\top} \in St(d, n)$ in the polar
landmark standardization. -/
def polarUndulation : Matrix (Fin n) (Fin d) ℝ :=
  S.V * S.Uᵀ

/-- Generalized anisotropic scale factor $P \coloneqq U \Sigma U^{\top} \in S^d_{++}$ in the polar
landmark standardization. -/
def polarScale : Matrix (Fin d) (Fin d) ℝ :=
  S.U * Matrix.diagonal S.σ * S.Uᵀ

theorem polarUndulation_def : S.polarUndulation = S.V * S.Uᵀ :=
  rfl

theorem polarScale_def : S.polarScale = S.U * Matrix.diagonal S.σ * S.Uᵀ :=
  rfl

/-- The polar standardization reconstructs $X_c = \widetilde{X} P$. -/
theorem polarUndulation_mul_polarScale :
    S.polarUndulation * S.polarScale = S.X_c := by
  rw [polarUndulation, polarScale]
  calc
    (S.V * S.Uᵀ) * (S.U * Matrix.diagonal S.σ * S.Uᵀ) =
        S.V * (S.Uᵀ * S.U) * Matrix.diagonal S.σ * S.Uᵀ := by
      simp [Matrix.mul_assoc]
    _ = S.V * Matrix.diagonal S.σ * S.Uᵀ := by
      rw [transpose_mul_self_of_mem_orthogonalGroup S.U_mem_orthogonal, Matrix.mul_one]
    _ = S.X_c := S.matrix_eq.symm

theorem polarUndulation_mem_compactStiefel :
    S.polarUndulation ∈ compactStiefel n d := by
  have hUt : S.Uᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    transpose_mem_unitaryGroup_iff.mpr S.U_mem_orthogonal
  exact mul_mem_compactStiefel_of_mem_orthogonalGroup S.V_mem_compactStiefel hUt

theorem polarUndulation_mem_noncompactStiefel :
    S.polarUndulation ∈ noncompactStiefel n d :=
  compactStiefel_subset_noncompactStiefel n d S.polarUndulation_mem_compactStiefel

theorem polarScale_mem_spdCone :
    S.polarScale ∈ spdCone d :=
  orthogonal_conj_mem_spdCone S.U_mem_orthogonal S.diagonal_mem_spdCone

theorem polarScale_sq :
    S.polarScale ^ 2 = S.X_cᵀ * S.X_c := by
  have hSymm : S.polarScaleᵀ = S.polarScale := (isSymm_of_mem_spdCone S.polarScale_mem_spdCone).eq
  calc
    S.polarScale ^ 2 = S.polarScaleᵀ * (S.polarUndulationᵀ * S.polarUndulation) * S.polarScale := by
      rw [mem_compactStiefel_iff.mp S.polarUndulation_mem_compactStiefel,
        Matrix.mul_one, hSymm, sq]
    _ = (S.polarUndulation * S.polarScale)ᵀ * (S.polarUndulation * S.polarScale) := by
      simp [transpose_mul, Matrix.mul_assoc]
    _ = S.X_cᵀ * S.X_c := by rw [S.polarUndulation_mul_polarScale]

theorem X_c_mem_noncompactStiefel :
    S.X_c ∈ noncompactStiefel n d := by
  rw [← S.affineUndulation_mul_affineScale]
  exact mul_mem_noncompactStiefel_of_mem_glMatrixSet
    S.affineUndulation_mem_noncompactStiefel S.affineScale_mem_glMatrixSet

/-- The affine and polar landmark standardizations define the same Grassmannian undulation class
$[\widetilde{X}] \in Gr(d, n)$. -/
theorem glRightEquiv_affine_polar :
    glRightEquiv S.affineUndulation S.polarUndulation := by
  refine ⟨S.Uᵀ, ?_, rfl⟩
  exact transpose_mem_glMatrixSet (orthogonalGroup_subset_glMatrixSet d S.U_mem_orthogonal)

theorem grassmannClass_affine_eq_polar :
    grassmannClass S.affineUndulation = grassmannClass S.polarUndulation :=
  grassmannClass_eq_iff.mpr S.glRightEquiv_affine_polar

end ThinSVDData

/-- Uniqueness of the polar landmark standardization $X_c = \widetilde{X} P$ with
$\widetilde{X} \in St(d, n)$ and $P \in S^d_{++}$. -/
theorem polar_decomposition_unique {n d : ℕ}
    {X₁ X₂ : Matrix (Fin n) (Fin d) ℝ} {P₁ P₂ : Matrix (Fin d) (Fin d) ℝ}
    (hX₁ : X₁ ∈ compactStiefel n d) (hX₂ : X₂ ∈ compactStiefel n d)
    (hP₁ : P₁ ∈ spdCone d) (hP₂ : P₂ ∈ spdCone d)
    (heq : X₁ * P₁ = X₂ * P₂) :
    P₁ = P₂ ∧ X₁ = X₂ := by
  have hsq : P₁ ^ 2 = P₂ ^ 2 := by
    calc
      P₁ ^ 2 = P₁ᵀ * (X₁ᵀ * X₁) * P₁ := by
        rw [mem_compactStiefel_iff.mp hX₁, Matrix.mul_one,
          (isSymm_of_mem_spdCone hP₁).eq, sq]
      _ = (X₁ * P₁)ᵀ * (X₁ * P₁) := by simp [transpose_mul, Matrix.mul_assoc]
      _ = (X₂ * P₂)ᵀ * (X₂ * P₂) := by rw [heq]
      _ = P₂ᵀ * (X₂ᵀ * X₂) * P₂ := by simp [transpose_mul, Matrix.mul_assoc]
      _ = P₂ ^ 2 := by
        rw [mem_compactStiefel_iff.mp hX₂, Matrix.mul_one,
          (isSymm_of_mem_spdCone hP₂).eq, sq]
  have hP : P₁ = P₂ := eq_of_posSemidef_of_sq_eq hP₁.posSemidef hP₂.posSemidef hsq
  refine ⟨hP, ?_⟩
  rw [← hP] at heq
  have hP₁_gl : IsUnit P₁.det := spdCone_subset_glMatrixSet d hP₁
  calc
    X₁ = X₁ * P₁ * P₁⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv _ hP₁_gl, Matrix.mul_one]
    _ = X₂ * P₁ * P₁⁻¹ := by rw [heq]
    _ = X₂ := by rw [Matrix.mul_assoc, mul_nonsing_inv _ hP₁_gl, Matrix.mul_one]

/-- Every full-column-rank matrix $X_c \in \mathbb{R}^{n \times d}_*$ admits a unique polar
landmark standardization $X_c = \widetilde{X} P$ with $\widetilde{X} \in St(d, n)$ and
$P \in S^d_{++}$. -/
theorem existsUnique_polar_standardization {n d : ℕ}
    {X_c : Matrix (Fin n) (Fin d) ℝ} (hX : X_c ∈ noncompactStiefel n d) :
    ∃! XP : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ,
      XP.1 ∈ compactStiefel n d ∧ XP.2 ∈ spdCone d ∧ XP.1 * XP.2 = X_c := by
  obtain ⟨S, rfl, -⟩ := exists_thinSVDData_of_mem_noncompactStiefel hX
  refine ⟨(S.polarUndulation, S.polarScale),
    ⟨S.polarUndulation_mem_compactStiefel, S.polarScale_mem_spdCone,
      S.polarUndulation_mul_polarScale⟩, ?_⟩
  rintro ⟨X₁, P₁⟩ ⟨hX₁, hP₁, hmul⟩
  have h := polar_decomposition_unique hX₁ S.polarUndulation_mem_compactStiefel
    hP₁ S.polarScale_mem_spdCone (hmul.trans S.polarUndulation_mul_polarScale.symm)
  exact Prod.ext h.2 h.1

/-- Separable shape tensor (SST) parametrization
$X(\boldsymbol{t}, \boldsymbol{\ell}) = \widetilde{X}(\boldsymbol{t}) P(\boldsymbol{\ell})$
factoring discrete shape variation into Grassmannian undulation parameters $\boldsymbol{t} \in
\mathbb{R}^r$ and symmetric positive definite scale parameters $\boldsymbol{\ell} \in
\mathbb{R}^k$. -/
def separableShapeTensor {n d r k : ℕ}
    (X_tilde : (Fin r → ℝ) → Matrix (Fin n) (Fin d) ℝ)
    (P : (Fin k → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (t : Fin r → ℝ) (l : Fin k → ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  X_tilde t * P l

theorem separableShapeTensor_def {n d r k : ℕ}
    (X_tilde : (Fin r → ℝ) → Matrix (Fin n) (Fin d) ℝ)
    (P : (Fin k → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (t : Fin r → ℝ) (l : Fin k → ℝ) :
    separableShapeTensor X_tilde P t l = X_tilde t * P l :=
  rfl

@[simp, grind =]
theorem separableShapeTensor_apply {n d r k : ℕ}
    (X_tilde : (Fin r → ℝ) → Matrix (Fin n) (Fin d) ℝ)
    (P : (Fin k → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (t : Fin r → ℝ) (l : Fin k → ℝ) (i : Fin n) (j : Fin d) :
    separableShapeTensor X_tilde P t l i j = (X_tilde t * P l) i j :=
  rfl

/-- For any anisotropic scale factor $P(\boldsymbol{\ell}) \in S^d_{++}$, the Grassmannian
undulation class of $X(\boldsymbol{t}, \boldsymbol{\ell}) = \widetilde{X}(\boldsymbol{t})
P(\boldsymbol{\ell})$ depends only on the undulation parameter $\boldsymbol{t}$. -/
theorem grassmannClass_separableShapeTensor {n d r k : ℕ}
    (X_tilde : (Fin r → ℝ) → Matrix (Fin n) (Fin d) ℝ)
    (P : (Fin k → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (t : Fin r → ℝ) {l : Fin k → ℝ} (hP : P l ∈ spdCone d) :
    grassmannClass (separableShapeTensor X_tilde P t l) = grassmannClass (X_tilde t) := by
  symm
  rw [grassmannClass_eq_iff]
  exact ⟨P l, spdCone_subset_glMatrixSet d hP, rfl⟩

/-! ### Non-Vacuity Witness: Explicit $4 \times 2$ Centered Planar Landmark Configuration -/

/-- Explicit $4 \times 2$ centered planar landmark configuration with rows $(1, 1/2)$,
$(1, -1/2)$, $(-1, 1/2)$, $(-1, -1/2)$ and distinct singular values $\sigma_1 = 2, \sigma_2 = 1$. -/
def planarDiamondLandmarks : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1, 1 / 2], ![1, -1 / 2], ![-1, 1 / 2], ![-1, -1 / 2]]

/-- Orthonormal left singular vector matrix $V \in St(2, 4)$ for `planarDiamondLandmarks`. -/
def planarDiamondStiefel : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, -1 / 2], ![-1 / 2, 1 / 2], ![-1 / 2, -1 / 2]]

theorem planarDiamondStiefel_mem_compactStiefel :
    planarDiamondStiefel ∈ compactStiefel 4 2 := by
  rw [mem_compactStiefel_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planarDiamondStiefel, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem onesMatrix_mul_planarDiamondLandmarks :
    onesMatrix 4 * planarDiamondLandmarks = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [onesMatrix, planarDiamondLandmarks, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem centeredLandmarks_planarDiamondLandmarks :
    centeredLandmarks planarDiamondLandmarks = planarDiamondLandmarks := by
  rw [centeredLandmarks, centeringOp, onesMatrix_mul_planarDiamondLandmarks, smul_zero, sub_zero]

/-- Explicit thin SVD witness for `planarDiamondLandmarks` with distinct singular values
$\sigma_1 = 2$ and $\sigma_2 = 1$. -/
def planarDiamondSVD : ThinSVDData 4 2 where
  X_c := planarDiamondLandmarks
  U := 1
  σ := ![2, 1]
  V := planarDiamondStiefel
  U_mem_orthogonal := Submonoid.one_mem _
  V_mem_compactStiefel := planarDiamondStiefel_mem_compactStiefel
  σ_pos := by
    intro j
    fin_cases j <;> norm_num
  transpose_eq := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planarDiamondLandmarks, planarDiamondStiefel, Matrix.mul_apply] <;> norm_num

theorem planarDiamondLandmarks_mem_noncompactStiefel :
    planarDiamondLandmarks ∈ noncompactStiefel 4 2 :=
  planarDiamondSVD.X_c_mem_noncompactStiefel

theorem planarDiamondSVD_polarScale_mem_spdCone :
    planarDiamondSVD.polarScale ∈ spdCone 2 :=
  planarDiamondSVD.polarScale_mem_spdCone

theorem planarDiamondSVD_affine_polar_grassmann_eq :
    grassmannClass planarDiamondSVD.affineUndulation =
      grassmannClass planarDiamondSVD.polarUndulation :=
  planarDiamondSVD.grassmannClass_affine_eq_polar

end Papers.arxiv_2410_12994
