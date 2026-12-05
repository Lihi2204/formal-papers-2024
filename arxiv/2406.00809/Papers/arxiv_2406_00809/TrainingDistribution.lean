module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Chen, "Graph Neural Preconditioners for
   Iterative Solutions of Sparse Linear Systems", arXiv:2406.00809,
   https://arxiv.org/abs/2406.00809. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Arnoldi Training Data Generation and Gaussian Covariance Laws

This module formalizes the training data generation scheme of Section 2.2 of Jie Chen,
*Graph Neural Preconditioners for Iterative Solutions of Sparse Linear Systems*
(`arXiv:2406.00809`), covering:

1. The isotropic Gaussian pushforwards `x ~ N(0, I) ↦ b = A x ~ N(0, A Aᵀ)` and
   `b ~ N(0, I) ↦ x = A⁻¹ b ~ N(0, A⁻¹ A⁻ᵀ)` (`law_mulVec_isotropic`,
   `law_inv_toEuclideanLin_isotropic`, `law_inv_solution_isotropic`).
2. The thin singular value decomposition pseudoinverse formula
   `Hbar_m⁺ = Z_m S_m⁻¹ W_mᵀ` (`pinv_eq_of_thin_svd`) and the Arnoldi training sample
   `x = V_m Z_m S_m⁻¹ ε` (`arnoldiTrainingSample`), together with its subspace membership
   `x ∈ range(V_m)` (`arnoldiTrainingSample_mem_range`) and covariance matrix
   `Σ_m^x = (V_m Hbar_m⁺)(V_m Hbar_m⁺)ᵀ` (`arnoldiTrainingXCov`, `arnoldiTrainingXCov_eq`).
3. The right-hand side transformation `b = A x = V_{m+1} W_m ε ∈ range(V_{m+1})` under the
   `m`-step unpreconditioned Arnoldi relation `A V_m = V_{m+1} Hbar_m`
   (`toEuclideanLin_arnoldiTrainingSample_eq`, `toEuclideanLin_arnoldiTrainingSample_mem_range`),
   the induced Gaussian laws `x ~ N(0, Σ_m^x)` and `b ~ N(0, Σ_m^b)`
   (`law_arnoldiTrainingSample`, `law_mulVec_arnoldiTrainingSample`), and the symmetric
   idempotent positive-semidefinite orthogonal projector property of
   `Σ_m^b = (V_{m+1} W_m)(V_{m+1} W_m)ᵀ` (`isOrthogonalProjector_arnoldiTrainingBCov`).
4. The balanced `1/2`-mixture training measure `(1/2) N(0, Σ_m^x) + (1/2) N(0, I)`
   (`gnpMixtureMeasure`, `isProbabilityMeasure_gnpMixtureMeasure`, `law_mulVec_gnpMixtureMeasure`)
   and a concrete two-dimensional non-vacuity witness
   (`exists_nontrivial_rankOne_arnoldiTrainingBCov`).

## Main declarations

- `Papers.arxiv_2406_00809.pinv_eq_of_thin_svd`
- `Papers.arxiv_2406_00809.arnoldiTrainingSample`
- `Papers.arxiv_2406_00809.arnoldiTrainingXCov`
- `Papers.arxiv_2406_00809.arnoldiTrainingBCov`
- `Papers.arxiv_2406_00809.arnoldiTrainingSample_mem_range`
- `Papers.arxiv_2406_00809.arnoldiTrainingXCov_eq`
- `Papers.arxiv_2406_00809.toEuclideanLin_arnoldiTrainingSample_eq`
- `Papers.arxiv_2406_00809.law_arnoldiTrainingSample`
- `Papers.arxiv_2406_00809.law_mulVec_arnoldiTrainingSample`
- `Papers.arxiv_2406_00809.isOrthogonalProjector_arnoldiTrainingBCov`
- `Papers.arxiv_2406_00809.law_mulVec_isotropic`
- `Papers.arxiv_2406_00809.law_inv_toEuclideanLin_isotropic`
- `Papers.arxiv_2406_00809.law_inv_solution_isotropic`
- `Papers.arxiv_2406_00809.gnpMixtureMeasure`
- `Papers.arxiv_2406_00809.isProbabilityMeasure_gnpMixtureMeasure`
- `Papers.arxiv_2406_00809.exists_nontrivial_rankOne_arnoldiTrainingBCov`

## Source correspondence

- `iclr2025_conference.tex`, Section 2.2
  ("Training Data Generation"):
  - Line 144 (`x ~ N(0, I_n) ↦ b ~ N(0, A Aᵀ)` and `b ~ N(0, I_n) ↦ x ~ N(0, A⁻¹ A⁻ᵀ)`):
    `law_mulVec_isotropic`, `law_inv_toEuclideanLin_isotropic`, `law_inv_solution_isotropic`.
  - `\label{eqn:arnoldi}` (`A V_m = V_{m+1} Hbar_m`) and `\label{eqn:training.x}`
    (`x = V_m Z_m S_m⁻¹ ε`): `arnoldiTrainingSample`, `toEuclideanLin_arnoldiTrainingSample_eq`,
    `IsRectArnoldi.toEuclideanLin_arnoldiTrainingSample_eq`.
  - Lines 155–162 (`x ∈ range(V_m)`, `x ~ N(0, Σ_m^x)`, `Σ_m^x = (V_m Hbar_m⁺)(V_m Hbar_m⁺)ᵀ`,
    `b ∈ range(V_{m+1})`, `b ~ N(0, Σ_m^b)`, `Σ_m^b = (V_{m+1} W_m)(V_{m+1} W_m)ᵀ`):
    `arnoldiTrainingSample_mem_range`, `pinv_eq_of_thin_svd`, `arnoldiTrainingXCov`,
    `arnoldiTrainingXCov_eq`, `law_arnoldiTrainingSample`,
    `toEuclideanLin_arnoldiTrainingSample_mem_range`, `arnoldiTrainingBCov`,
    `law_mulVec_arnoldiTrainingSample`.
  - Lines 164 and 255 (`Σ_m^b` as an orthogonal projector; `1/2` mixture of `N(0, Σ_m^x)` and
    `N(0, I_n)`): `isOrthogonalProjector_arnoldiTrainingBCov`, `gnpMixtureMeasure`,
    `isProbabilityMeasure_gnpMixtureMeasure`, `law_mulVec_gnpMixtureMeasure`.

-/

@[expose] public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2406_00809

/-! ### 1. Moore–Penrose pseudoinverse under thin singular value decomposition -/

section ThinSVDPinv

private lemma diagonal_mul_diagonal_inv {m : ℕ} {s : Fin m → ℝ} (hs : ∀ j, s j ≠ 0) :
    Matrix.diagonal s * Matrix.diagonal (fun j ↦ (s j)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; exact mul_inv_cancel₀ (hs i)
  · rfl

private lemma diagonal_inv_mul_diagonal {m : ℕ} {s : Fin m → ℝ} (hs : ∀ j, s j ≠ 0) :
    Matrix.diagonal (fun j ↦ (s j)⁻¹) * Matrix.diagonal s = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; exact inv_mul_cancel₀ (hs i)
  · rfl

/-- Under a thin singular value decomposition `Hbar_m = W_m * diagonal s * Z_mᵀ` with
orthonormal columns `W_m`, orthogonal `Z_m`, and nonzero singular values `s`, the matrix
`Z_m * diagonal (fun j ↦ (s j)⁻¹) * W_mᵀ` satisfies all four Moore–Penrose equations for
`Hbar_m`. -/
theorem isMoorePenroseInverse_of_thin_svd {m : ℕ}
    {Hbar_m W_m : Matrix (Fin (m + 1)) (Fin m) ℝ} {Z_m : Matrix (Fin m) (Fin m) ℝ}
    {s : Fin m → ℝ} (hHbar : Hbar_m = W_m * Matrix.diagonal s * Z_mᵀ)
    (hW : W_mᵀ * W_m = 1) (hZ₁ : Z_mᵀ * Z_m = 1) (hZ₂ : Z_m * Z_mᵀ = 1)
    (hs : ∀ j, s j ≠ 0) :
    Hbar_m.IsMoorePenroseInverse (Z_m * Matrix.diagonal (fun j ↦ (s j)⁻¹) * W_mᵀ) := by
  set D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal s
  set Dinv : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun j ↦ (s j)⁻¹)
  have hDDinv : D * Dinv = 1 := diagonal_mul_diagonal_inv hs
  have hDinvD : Dinv * D = 1 := diagonal_inv_mul_diagonal hs
  have hAG : Hbar_m * (Z_m * Dinv * W_mᵀ) = W_m * W_mᵀ := by
    calc
      Hbar_m * (Z_m * Dinv * W_mᵀ) = W_m * D * (Z_mᵀ * Z_m) * Dinv * W_mᵀ := by
        rw [hHbar]; simp only [Matrix.mul_assoc]
      _ = W_m * (D * Dinv) * W_mᵀ := by
        rw [hZ₁]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = W_m * W_mᵀ := by rw [hDDinv, Matrix.mul_one]
  have hGA : (Z_m * Dinv * W_mᵀ) * Hbar_m = 1 := by
    calc
      (Z_m * Dinv * W_mᵀ) * Hbar_m = Z_m * Dinv * (W_mᵀ * W_m) * D * Z_mᵀ := by
        rw [hHbar]; simp only [Matrix.mul_assoc]
      _ = Z_m * (Dinv * D) * Z_mᵀ := by
        rw [hW]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hDinvD, Matrix.mul_one, hZ₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      Hbar_m * (Z_m * Dinv * W_mᵀ) * Hbar_m = (W_m * W_mᵀ) * (W_m * D * Z_mᵀ) := by
        rw [hAG, hHbar]
      _ = W_m * (W_mᵀ * W_m) * D * Z_mᵀ := by simp only [Matrix.mul_assoc]
      _ = Hbar_m := by rw [hW, Matrix.mul_one, hHbar]
  · rw [hGA, Matrix.one_mul]
  · rw [hAG, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [hGA]; exact Matrix.isHermitian_one

/-- Under a thin singular value decomposition `Hbar_m = W_m * diagonal s * Z_mᵀ` with
orthonormal columns `W_m`, orthogonal `Z_m`, and nonzero singular values `s`, the Moore–Penrose
pseudoinverse of `Hbar_m` equals `Z_m * diagonal (fun j ↦ (s j)⁻¹) * W_mᵀ`. -/
theorem pinv_eq_of_thin_svd {m : ℕ}
    {Hbar_m W_m : Matrix (Fin (m + 1)) (Fin m) ℝ} {Z_m : Matrix (Fin m) (Fin m) ℝ}
    {s : Fin m → ℝ} (hHbar : Hbar_m = W_m * Matrix.diagonal s * Z_mᵀ)
    (hW : W_mᵀ * W_m = 1) (hZ₁ : Z_mᵀ * Z_m = 1) (hZ₂ : Z_m * Z_mᵀ = 1)
    (hs : ∀ j, s j ≠ 0) :
    Hbar_m.pinv = Z_m * Matrix.diagonal (fun j ↦ (s j)⁻¹) * W_mᵀ :=
  Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_of_thin_svd hHbar hW hZ₁ hZ₂ hs)

end ThinSVDPinv

/-! ### 2. Arnoldi training samples and covariance matrices -/

section TrainingDefinitions

/-- Unpreconditioned Arnoldi SVD training sample `x = V_m Z_m S_m⁻¹ ε` driven by a latent
vector `ε ∈ ℝ^m`. -/
noncomputable def arnoldiTrainingSample {I : Type*} {m : ℕ}
    (V_m : Matrix I (Fin m) ℝ) (Z_m : Matrix (Fin m) (Fin m) ℝ) (s : Fin m → ℝ)
    (ε : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ I :=
  (V_m * Z_m * Matrix.diagonal (fun j ↦ (s j)⁻¹)).toEuclideanLin ε

/-- Definitional expansion of `arnoldiTrainingSample`. -/
theorem arnoldiTrainingSample_def {I : Type*} {m : ℕ}
    (V_m : Matrix I (Fin m) ℝ) (Z_m : Matrix (Fin m) (Fin m) ℝ) (s : Fin m → ℝ)
    (ε : EuclideanSpace ℝ (Fin m)) :
    arnoldiTrainingSample V_m Z_m s ε =
      (V_m * Z_m * Matrix.diagonal (fun j ↦ (s j)⁻¹)).toEuclideanLin ε := rfl

/-- Coordinate application formula for `arnoldiTrainingSample`. -/
@[simp, grind =] theorem arnoldiTrainingSample_apply {I : Type*}
    {m : ℕ} (V_m : Matrix I (Fin m) ℝ) (Z_m : Matrix (Fin m) (Fin m) ℝ) (s : Fin m → ℝ)
    (ε : EuclideanSpace ℝ (Fin m)) (i : I) :
    (arnoldiTrainingSample V_m Z_m s ε).ofLp i =
      ((V_m * Z_m * Matrix.diagonal (fun j ↦ (s j)⁻¹)) *ᵥ ε.ofLp) i := rfl

/-- Zero latent vector maps to the zero solution sample. -/
@[simp, grind =] theorem arnoldiTrainingSample_zero {I : Type*} {m : ℕ}
    (V_m : Matrix I (Fin m) ℝ) (Z_m : Matrix (Fin m) (Fin m) ℝ) (s : Fin m → ℝ) :
    arnoldiTrainingSample V_m Z_m s 0 = 0 := by
  simp [arnoldiTrainingSample_def]

/-- Additivity of `arnoldiTrainingSample` in the latent vector `ε`. -/
theorem arnoldiTrainingSample_add {I : Type*} {m : ℕ} (V_m : Matrix I (Fin m) ℝ)
    (Z_m : Matrix (Fin m) (Fin m) ℝ) (s : Fin m → ℝ)
    (ε₁ ε₂ : EuclideanSpace ℝ (Fin m)) :
    arnoldiTrainingSample V_m Z_m s (ε₁ + ε₂) =
      arnoldiTrainingSample V_m Z_m s ε₁ + arnoldiTrainingSample V_m Z_m s ε₂ := by
  simp [arnoldiTrainingSample_def]

/-- Homogeneity of `arnoldiTrainingSample` under scalar multiplication. -/
theorem arnoldiTrainingSample_smul {I : Type*} {m : ℕ} (V_m : Matrix I (Fin m) ℝ)
    (Z_m : Matrix (Fin m) (Fin m) ℝ) (s : Fin m → ℝ) (c : ℝ)
    (ε : EuclideanSpace ℝ (Fin m)) :
    arnoldiTrainingSample V_m Z_m s (c • ε) = c • arnoldiTrainingSample V_m Z_m s ε := by
  simp [arnoldiTrainingSample_def]

/-- Every Arnoldi training sample `x = V_m Z_m S_m⁻¹ ε` lies in the Krylov column range of
`V_m`. -/
theorem arnoldiTrainingSample_mem_range {I : Type*} {m : ℕ}
    (V_m : Matrix I (Fin m) ℝ) (Z_m : Matrix (Fin m) (Fin m) ℝ) (s : Fin m → ℝ)
    (ε : EuclideanSpace ℝ (Fin m)) :
    arnoldiTrainingSample V_m Z_m s ε ∈ LinearMap.range V_m.toEuclideanLin := by
  refine ⟨(Z_m * Matrix.diagonal (fun j ↦ (s j)⁻¹)).toEuclideanLin ε, ?_⟩
  rw [arnoldiTrainingSample_def, Matrix.mul_assoc]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Solution-space covariance matrix `Σ_m^x = (V_m Hbar_m⁺)(V_m Hbar_m⁺)ᵀ` of the Arnoldi
training distribution. -/
noncomputable def arnoldiTrainingXCov {I : Type*} {m : ℕ}
    (V_m : Matrix I (Fin m) ℝ) (Hbar_m : Matrix (Fin (m + 1)) (Fin m) ℝ) : Matrix I I ℝ :=
  (V_m * Hbar_m.pinv) * (V_m * Hbar_m.pinv)ᵀ

/-- Definitional expansion of `arnoldiTrainingXCov`. -/
theorem arnoldiTrainingXCov_def {I : Type*} {m : ℕ} (V_m : Matrix I (Fin m) ℝ)
    (Hbar_m : Matrix (Fin (m + 1)) (Fin m) ℝ) :
    arnoldiTrainingXCov V_m Hbar_m = (V_m * Hbar_m.pinv) * (V_m * Hbar_m.pinv)ᵀ := rfl

/-- `arnoldiTrainingXCov` is symmetric. -/
theorem arnoldiTrainingXCov_transpose {I : Type*} {m : ℕ} (V_m : Matrix I (Fin m) ℝ)
    (Hbar_m : Matrix (Fin (m + 1)) (Fin m) ℝ) :
    (arnoldiTrainingXCov V_m Hbar_m)ᵀ = arnoldiTrainingXCov V_m Hbar_m := by
  rw [arnoldiTrainingXCov_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `arnoldiTrainingXCov` is unconditionally positive semidefinite. -/
theorem arnoldiTrainingXCov_posSemidef {I : Type*} [Finite I] {m : ℕ}
    (V_m : Matrix I (Fin m) ℝ) (Hbar_m : Matrix (Fin (m + 1)) (Fin m) ℝ) :
    (arnoldiTrainingXCov V_m Hbar_m).PosSemidef := by
  let _ := Fintype.ofFinite I
  unfold arnoldiTrainingXCov
  simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosSemidef.one.mul_mul_conjTranspose_same (V_m * Hbar_m.pinv)

/-- Under a thin singular value decomposition `Hbar_m = W_m * diagonal s * Z_mᵀ`, the solution
covariance `Σ_m^x` simplifies to `(V_m Z_m S_m⁻¹)(V_m Z_m S_m⁻¹)ᵀ`. -/
theorem arnoldiTrainingXCov_eq {I : Type*} {m : ℕ} (V_m : Matrix I (Fin m) ℝ)
    {Hbar_m W_m : Matrix (Fin (m + 1)) (Fin m) ℝ} {Z_m : Matrix (Fin m) (Fin m) ℝ}
    {s : Fin m → ℝ} (hHbar : Hbar_m = W_m * Matrix.diagonal s * Z_mᵀ)
    (hW : W_mᵀ * W_m = 1) (hZ₁ : Z_mᵀ * Z_m = 1) (hZ₂ : Z_m * Z_mᵀ = 1)
    (hs : ∀ j, s j ≠ 0) :
    arnoldiTrainingXCov V_m Hbar_m =
      (V_m * Z_m * Matrix.diagonal (fun j ↦ (s j)⁻¹)) *
        (V_m * Z_m * Matrix.diagonal (fun j ↦ (s j)⁻¹))ᵀ := by
  set L : Matrix I (Fin m) ℝ := V_m * Z_m * Matrix.diagonal (fun j ↦ (s j)⁻¹)
  have hVL : V_m * Hbar_m.pinv = L * W_mᵀ := by
    rw [pinv_eq_of_thin_svd hHbar hW hZ₁ hZ₂ hs]
    simp only [L, Matrix.mul_assoc]
  rw [arnoldiTrainingXCov_def, hVL, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    L * W_mᵀ * (W_m * Lᵀ) = L * (W_mᵀ * W_m) * Lᵀ := by simp only [Matrix.mul_assoc]
    _ = L * Lᵀ := by rw [hW, Matrix.mul_one]

/-- Right-hand side covariance matrix `Σ_m^b = (V_{m+1} W_m)(V_{m+1} W_m)ᵀ` induced by pushing
forward the Arnoldi training sample along `A`. -/
def arnoldiTrainingBCov {I : Type*} {m : ℕ}
    (V_m1 : Matrix I (Fin (m + 1)) ℝ) (W_m : Matrix (Fin (m + 1)) (Fin m) ℝ) : Matrix I I ℝ :=
  (V_m1 * W_m) * (V_m1 * W_m)ᵀ

/-- Definitional expansion of `arnoldiTrainingBCov`. -/
theorem arnoldiTrainingBCov_def {I : Type*} {m : ℕ} (V_m1 : Matrix I (Fin (m + 1)) ℝ)
    (W_m : Matrix (Fin (m + 1)) (Fin m) ℝ) :
    arnoldiTrainingBCov V_m1 W_m = (V_m1 * W_m) * (V_m1 * W_m)ᵀ := rfl

/-- `arnoldiTrainingBCov` is symmetric. -/
theorem arnoldiTrainingBCov_transpose {I : Type*} {m : ℕ}
    (V_m1 : Matrix I (Fin (m + 1)) ℝ) (W_m : Matrix (Fin (m + 1)) (Fin m) ℝ) :
    (arnoldiTrainingBCov V_m1 W_m)ᵀ = arnoldiTrainingBCov V_m1 W_m := by
  rw [arnoldiTrainingBCov_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `arnoldiTrainingBCov` is unconditionally positive semidefinite. -/
theorem arnoldiTrainingBCov_posSemidef {I : Type*} [Finite I] {m : ℕ}
    (V_m1 : Matrix I (Fin (m + 1)) ℝ) (W_m : Matrix (Fin (m + 1)) (Fin m) ℝ) :
    (arnoldiTrainingBCov V_m1 W_m).PosSemidef := by
  let _ := Fintype.ofFinite I
  unfold arnoldiTrainingBCov
  simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosSemidef.one.mul_mul_conjTranspose_same (V_m1 * W_m)

end TrainingDefinitions

/-! ### 3. Right-hand side transformation under the Arnoldi relation -/

section ArnoldiTransformation

/-- Matrix identity `A (V_m Z_m S_m⁻¹) = V_{m+1} W_m` combining the Arnoldi relation
`A V_m = V_{m+1} Hbar_m` with the thin SVD `Hbar_m = W_m S_m Z_mᵀ`. -/
theorem mul_arnoldi_svd_inv_eq {I : Type*} [Fintype I] {m : ℕ} {A : Matrix I I ℝ}
    {V_m : Matrix I (Fin m) ℝ} {V_m1 : Matrix I (Fin (m + 1)) ℝ}
    {Hbar_m W_m : Matrix (Fin (m + 1)) (Fin m) ℝ} {Z_m : Matrix (Fin m) (Fin m) ℝ}
    {s : Fin m → ℝ} (hAV : A * V_m = V_m1 * Hbar_m)
    (hHbar : Hbar_m = W_m * Matrix.diagonal s * Z_mᵀ)
    (hZ : Z_mᵀ * Z_m = 1) (hs : ∀ j, s j ≠ 0) :
    A * (V_m * Z_m * Matrix.diagonal (fun j ↦ (s j)⁻¹)) = V_m1 * W_m := by
  calc
    A * (V_m * Z_m * Matrix.diagonal (fun j ↦ (s j)⁻¹))
        = (A * V_m) * Z_m * Matrix.diagonal (fun j ↦ (s j)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = (V_m1 * (W_m * Matrix.diagonal s * Z_mᵀ)) * Z_m *
          Matrix.diagonal (fun j ↦ (s j)⁻¹) := by
          rw [hAV, hHbar]
    _ = V_m1 * W_m * Matrix.diagonal s * (Z_mᵀ * Z_m) *
          Matrix.diagonal (fun j ↦ (s j)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = V_m1 * W_m * (Matrix.diagonal s * Matrix.diagonal (fun j ↦ (s j)⁻¹)) := by
          rw [hZ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = V_m1 * W_m := by rw [diagonal_mul_diagonal_inv hs, Matrix.mul_one]

/-- Under the Arnoldi relation `A V_m = V_{m+1} Hbar_m` and thin SVD
`Hbar_m = W_m S_m Z_mᵀ`, applying `A` to `x = V_m Z_m S_m⁻¹ ε` produces
`b = A x = V_{m+1} W_m ε`. -/
theorem toEuclideanLin_arnoldiTrainingSample_eq {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    {A : Matrix I I ℝ} {V_m : Matrix I (Fin m) ℝ} {V_m1 : Matrix I (Fin (m + 1)) ℝ}
    {Hbar_m W_m : Matrix (Fin (m + 1)) (Fin m) ℝ} {Z_m : Matrix (Fin m) (Fin m) ℝ}
    {s : Fin m → ℝ} (hAV : A * V_m = V_m1 * Hbar_m)
    (hHbar : Hbar_m = W_m * Matrix.diagonal s * Z_mᵀ)
    (hZ : Z_mᵀ * Z_m = 1) (hs : ∀ j, s j ≠ 0)
    (ε : EuclideanSpace ℝ (Fin m)) :
    A.toEuclideanLin (arnoldiTrainingSample V_m Z_m s ε) =
      (V_m1 * W_m).toEuclideanLin ε := by
  have hmat := mul_arnoldi_svd_inv_eq hAV hHbar hZ hs
  rw [arnoldiTrainingSample_def]
  have hcomp :
      (A * (V_m * Z_m * Matrix.diagonal (fun j ↦ (s j)⁻¹))).toEuclideanLin ε =
        (V_m1 * W_m).toEuclideanLin ε := by rw [hmat]
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using hcomp

/-- Consequently, `b = A x` lies in the `(m + 1)`-dimensional Krylov subspace `range(V_{m+1})`. -/
theorem toEuclideanLin_arnoldiTrainingSample_mem_range {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} {A : Matrix I I ℝ} {V_m : Matrix I (Fin m) ℝ} {V_m1 : Matrix I (Fin (m + 1)) ℝ}
    {Hbar_m W_m : Matrix (Fin (m + 1)) (Fin m) ℝ} {Z_m : Matrix (Fin m) (Fin m) ℝ}
    {s : Fin m → ℝ} (hAV : A * V_m = V_m1 * Hbar_m)
    (hHbar : Hbar_m = W_m * Matrix.diagonal s * Z_mᵀ)
    (hZ : Z_mᵀ * Z_m = 1) (hs : ∀ j, s j ≠ 0)
    (ε : EuclideanSpace ℝ (Fin m)) :
    A.toEuclideanLin (arnoldiTrainingSample V_m Z_m s ε) ∈
      LinearMap.range V_m1.toEuclideanLin := by
  rw [toEuclideanLin_arnoldiTrainingSample_eq hAV hHbar hZ hs ε]
  refine ⟨W_m.toEuclideanLin ε, ?_⟩
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Specialization of `toEuclideanLin_arnoldiTrainingSample_eq` to a rectangular Arnoldi
decomposition `A.IsRectArnoldi V_m1 Hbar_m` with `V_m = V_m1.firstCols`. -/
theorem toEuclideanLin_arnoldiTrainingSample_eq_of_isRectArnoldi {I : Type*}
    [Fintype I] [DecidableEq I] {m : ℕ} {A : Matrix I I ℝ}
    {V_m1 : Matrix I (Fin (m + 1)) ℝ} {Hbar_m W_m : Matrix (Fin (m + 1)) (Fin m) ℝ}
    {Z_m : Matrix (Fin m) (Fin m) ℝ} {s : Fin m → ℝ}
    (hArn : A.IsRectArnoldi V_m1 Hbar_m)
    (hHbar : Hbar_m = W_m * Matrix.diagonal s * Z_mᵀ)
    (hZ : Z_mᵀ * Z_m = 1) (hs : ∀ j, s j ≠ 0)
    (ε : EuclideanSpace ℝ (Fin m)) :
    A.toEuclideanLin (arnoldiTrainingSample V_m1.firstCols Z_m s ε) =
      (V_m1 * W_m).toEuclideanLin ε :=
  toEuclideanLin_arnoldiTrainingSample_eq
    (Matrix.isRectArnoldi_iff.mp hArn).2.2 hHbar hZ hs ε

end ArnoldiTransformation

/-! ### 4. Orthogonal projector property of the right-hand side covariance -/

section OrthogonalProjector

/-- When `V_{m+1}` and `W_m` have orthonormal columns (`V_m1ᵀ * V_m1 = 1` and `W_mᵀ * W_m = 1`),
`Σ_m^b = (V_{m+1} W_m)(V_{m+1} W_m)ᵀ` is idempotent. -/
theorem arnoldiTrainingBCov_mul_self {I : Type*} [Fintype I] {m : ℕ}
    {V_m1 : Matrix I (Fin (m + 1)) ℝ} {W_m : Matrix (Fin (m + 1)) (Fin m) ℝ}
    (hV : V_m1ᵀ * V_m1 = 1) (hW : W_mᵀ * W_m = 1) :
    arnoldiTrainingBCov V_m1 W_m * arnoldiTrainingBCov V_m1 W_m =
      arnoldiTrainingBCov V_m1 W_m := by
  have hVW : (V_m1 * W_m)ᵀ * (V_m1 * W_m) = 1 := by
    calc
      (V_m1 * W_m)ᵀ * (V_m1 * W_m) = W_mᵀ * (V_m1ᵀ * V_m1) * W_m := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, hW]
  unfold arnoldiTrainingBCov
  calc
    (V_m1 * W_m) * (V_m1 * W_m)ᵀ * ((V_m1 * W_m) * (V_m1 * W_m)ᵀ)
        = (V_m1 * W_m) * ((V_m1 * W_m)ᵀ * (V_m1 * W_m)) * (V_m1 * W_m)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = (V_m1 * W_m) * (V_m1 * W_m)ᵀ := by rw [hVW, Matrix.mul_one]

/-- When `V_{m+1}` and `W_m` have orthonormal columns, `Σ_m^b` is an orthogonal projector:
symmetric, idempotent, and positive semidefinite. -/
theorem isOrthogonalProjector_arnoldiTrainingBCov {I : Type*} [Fintype I] {m : ℕ}
    {V_m1 : Matrix I (Fin (m + 1)) ℝ} {W_m : Matrix (Fin (m + 1)) (Fin m) ℝ}
    (hV : V_m1ᵀ * V_m1 = 1) (hW : W_mᵀ * W_m = 1) :
    (arnoldiTrainingBCov V_m1 W_m)ᵀ = arnoldiTrainingBCov V_m1 W_m ∧
      arnoldiTrainingBCov V_m1 W_m * arnoldiTrainingBCov V_m1 W_m =
        arnoldiTrainingBCov V_m1 W_m ∧
      (arnoldiTrainingBCov V_m1 W_m).PosSemidef :=
  ⟨arnoldiTrainingBCov_transpose V_m1 W_m,
    arnoldiTrainingBCov_mul_self hV hW,
    arnoldiTrainingBCov_posSemidef V_m1 W_m⟩

end OrthogonalProjector

/-! ### 5. Gaussian pushforward laws and training mixture measure -/

section GaussianPushforwards

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma map_toEuclideanLin_stdGaussian {J : Type*} [Fintype J] [DecidableEq J]
    (L : Matrix I J ℝ) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ J)).map L.toEuclideanLin =
      ProbabilityTheory.multivariateGaussian 0 (L * Lᵀ) := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ J) Matrix.PosSemidef.one L (0 : EuclideanSpace ℝ I)
  simpa only [ProbabilityTheory.multivariateGaussian_zero_one, add_zero, map_zero,
    Matrix.mul_one] using h

/-- Baseline isotropic solution sampling: if `x ~ N(0, I_n)`, then `b = A x ~ N(0, A Aᵀ)`. -/
theorem law_mulVec_isotropic (A : Matrix I I ℝ) :
    (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix I I ℝ)).map A.toEuclideanLin =
      ProbabilityTheory.multivariateGaussian 0 (A * Aᵀ) := by
  rw [ProbabilityTheory.multivariateGaussian_zero_one]
  exact map_toEuclideanLin_stdGaussian A

/-- Baseline isotropic right-hand side sampling: pushing forward `b ~ N(0, I_n)` along `A⁻¹`
yields `N(0, A⁻¹ A⁻ᵀ)`. -/
theorem law_inv_toEuclideanLin_isotropic (A : Matrix I I ℝ) :
    (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix I I ℝ)).map A⁻¹.toEuclideanLin =
      ProbabilityTheory.multivariateGaussian 0 (A⁻¹ * A⁻¹ᵀ) :=
  law_mulVec_isotropic A⁻¹

/-- When `A` is invertible (`IsUnit A`), sampling `b ~ N(0, I_n)` and solving `x = A⁻¹ b`
recovers `A x = b` pointwise with `x ~ N(0, A⁻¹ A⁻ᵀ)`. -/
theorem law_inv_solution_isotropic {A : Matrix I I ℝ} (hA : IsUnit A) :
    (∀ b : EuclideanSpace ℝ I, A.toEuclideanLin (A⁻¹.toEuclideanLin b) = b) ∧
      (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix I I ℝ)).map A⁻¹.toEuclideanLin =
        ProbabilityTheory.multivariateGaussian 0 (A⁻¹ * A⁻¹ᵀ) := by
  refine ⟨fun b ↦ ?_, law_inv_toEuclideanLin_isotropic A⟩
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hmul : (A * A⁻¹).toEuclideanLin b = (1 : Matrix I I ℝ).toEuclideanLin b := by
    rw [Matrix.mul_nonsing_inv A hdet]
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_one,
    LinearMap.comp_apply, LinearMap.id_apply] using hmul

/-- Under the thin SVD of `Hbar_m`, pushing forward `ε ~ N(0, I_m)` by `arnoldiTrainingSample`
yields `x ~ N(0, Σ_m^x)`. -/
theorem law_arnoldiTrainingSample {m : ℕ} (V_m : Matrix I (Fin m) ℝ)
    {Hbar_m W_m : Matrix (Fin (m + 1)) (Fin m) ℝ} {Z_m : Matrix (Fin m) (Fin m) ℝ}
    {s : Fin m → ℝ} (hHbar : Hbar_m = W_m * Matrix.diagonal s * Z_mᵀ)
    (hW : W_mᵀ * W_m = 1) (hZ₁ : Z_mᵀ * Z_m = 1) (hZ₂ : Z_m * Z_mᵀ = 1)
    (hs : ∀ j, s j ≠ 0) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))).map
        (arnoldiTrainingSample V_m Z_m s) =
      ProbabilityTheory.multivariateGaussian 0 (arnoldiTrainingXCov V_m Hbar_m) := by
  convert map_toEuclideanLin_stdGaussian
    (V_m * Z_m * Matrix.diagonal (fun j ↦ (s j)⁻¹)) using 2
  · rfl
  · exact arnoldiTrainingXCov_eq V_m hHbar hW hZ₁ hZ₂ hs

/-- Under the Arnoldi relation `A V_m = V_{m+1} Hbar_m` and thin SVD of `Hbar_m`, pushing
forward `ε ~ N(0, I_m)` by `ε ↦ A (arnoldiTrainingSample V_m Z_m s ε)` yields
`b ~ N(0, Σ_m^b)`. -/
theorem law_mulVec_arnoldiTrainingSample {m : ℕ} {A : Matrix I I ℝ}
    {V_m : Matrix I (Fin m) ℝ} {V_m1 : Matrix I (Fin (m + 1)) ℝ}
    {Hbar_m W_m : Matrix (Fin (m + 1)) (Fin m) ℝ} {Z_m : Matrix (Fin m) (Fin m) ℝ}
    {s : Fin m → ℝ} (hAV : A * V_m = V_m1 * Hbar_m)
    (hHbar : Hbar_m = W_m * Matrix.diagonal s * Z_mᵀ)
    (hZ : Z_mᵀ * Z_m = 1) (hs : ∀ j, s j ≠ 0) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))).map
        (fun ε ↦ A.toEuclideanLin (arnoldiTrainingSample V_m Z_m s ε)) =
      ProbabilityTheory.multivariateGaussian 0 (arnoldiTrainingBCov V_m1 W_m) := by
  have hfun :
      (fun ε ↦ A.toEuclideanLin (arnoldiTrainingSample V_m Z_m s ε)) =
        (V_m1 * W_m).toEuclideanLin :=
    funext (toEuclideanLin_arnoldiTrainingSample_eq hAV hHbar hZ hs)
  rw [hfun]
  unfold arnoldiTrainingBCov
  exact map_toEuclideanLin_stdGaussian (V_m1 * W_m)

/-- Balanced `1/2` mixture training measure `(1/2) N(0, Σ_m^x) + (1/2) N(0, I_n)` combining
Arnoldi bottom-eigenspace samples with full-space isotropic Gaussian samples. -/
noncomputable def gnpMixtureMeasure {m : ℕ} (V_m : Matrix I (Fin m) ℝ)
    (Hbar_m : Matrix (Fin (m + 1)) (Fin m) ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ I) :=
  (1 / 2 : ℝ≥0∞) • ProbabilityTheory.multivariateGaussian 0 (arnoldiTrainingXCov V_m Hbar_m) +
    (1 / 2 : ℝ≥0∞) • ProbabilityTheory.multivariateGaussian 0 1

/-- Definitional expansion of `gnpMixtureMeasure`. -/
theorem gnpMixtureMeasure_def {m : ℕ} (V_m : Matrix I (Fin m) ℝ)
    (Hbar_m : Matrix (Fin (m + 1)) (Fin m) ℝ) :
    gnpMixtureMeasure V_m Hbar_m =
      (1 / 2 : ℝ≥0∞) • ProbabilityTheory.multivariateGaussian 0 (arnoldiTrainingXCov V_m Hbar_m) +
        (1 / 2 : ℝ≥0∞) • ProbabilityTheory.multivariateGaussian 0 1 := rfl

/-- Evaluation of `gnpMixtureMeasure` on a measurable set. -/
@[simp, grind =] theorem gnpMixtureMeasure_apply {m : ℕ} (V_m : Matrix I (Fin m) ℝ)
    (Hbar_m : Matrix (Fin (m + 1)) (Fin m) ℝ) (S : Set (EuclideanSpace ℝ I)) :
    gnpMixtureMeasure V_m Hbar_m S =
      (1 / 2 : ℝ≥0∞) *
          ProbabilityTheory.multivariateGaussian 0 (arnoldiTrainingXCov V_m Hbar_m) S +
        (1 / 2 : ℝ≥0∞) * ProbabilityTheory.multivariateGaussian 0 1 S := by
  simp [gnpMixtureMeasure_def]

/-- `gnpMixtureMeasure` is a probability measure. -/
instance isProbabilityMeasure_gnpMixtureMeasure {m : ℕ} (V_m : Matrix I (Fin m) ℝ)
    (Hbar_m : Matrix (Fin (m + 1)) (Fin m) ℝ) :
    MeasureTheory.IsProbabilityMeasure (gnpMixtureMeasure V_m Hbar_m) where
  measure_univ := by
    simp [gnpMixtureMeasure_apply, MeasureTheory.measure_univ, ENNReal.inv_two_add_inv_two]

/-- Total mass of `gnpMixtureMeasure` is `1`. -/
theorem gnpMixtureMeasure_univ {m : ℕ} (V_m : Matrix I (Fin m) ℝ)
    (Hbar_m : Matrix (Fin (m + 1)) (Fin m) ℝ) :
    gnpMixtureMeasure V_m Hbar_m Set.univ = 1 :=
  MeasureTheory.measure_univ

/-- Pushing forward the balanced mixture `gnpMixtureMeasure` along `A` yields the `1/2`
Gaussian mixture `(1/2) N(0, Σ_m^b) + (1/2) N(0, A Aᵀ)` for the right-hand side `b = A x`. -/
theorem law_mulVec_gnpMixtureMeasure {m : ℕ} {A : Matrix I I ℝ}
    {V_m : Matrix I (Fin m) ℝ} {V_m1 : Matrix I (Fin (m + 1)) ℝ}
    {Hbar_m W_m : Matrix (Fin (m + 1)) (Fin m) ℝ} {Z_m : Matrix (Fin m) (Fin m) ℝ}
    {s : Fin m → ℝ} (hAV : A * V_m = V_m1 * Hbar_m)
    (hHbar : Hbar_m = W_m * Matrix.diagonal s * Z_mᵀ)
    (hW : W_mᵀ * W_m = 1) (hZ₁ : Z_mᵀ * Z_m = 1) (hZ₂ : Z_m * Z_mᵀ = 1)
    (hs : ∀ j, s j ≠ 0) :
    (gnpMixtureMeasure V_m Hbar_m).map A.toEuclideanLin =
      (1 / 2 : ℝ≥0∞) • ProbabilityTheory.multivariateGaussian 0 (arnoldiTrainingBCov V_m1 W_m) +
        (1 / 2 : ℝ≥0∞) • ProbabilityTheory.multivariateGaussian 0 (A * Aᵀ) := by
  have hmeasA : Measurable A.toEuclideanLin :=
    A.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hmeasS : Measurable (arnoldiTrainingSample V_m Z_m s) :=
    (V_m * Z_m * Matrix.diagonal
      (fun j ↦ (s j)⁻¹)).toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hpush1 :
      (ProbabilityTheory.multivariateGaussian 0 (arnoldiTrainingXCov V_m Hbar_m)).map
          A.toEuclideanLin =
        ProbabilityTheory.multivariateGaussian 0 (arnoldiTrainingBCov V_m1 W_m) := by
    rw [← law_arnoldiTrainingSample V_m hHbar hW hZ₁ hZ₂ hs,
      MeasureTheory.Measure.map_map hmeasA hmeasS]
    exact law_mulVec_arnoldiTrainingSample hAV hHbar hZ₁ hs
  rw [gnpMixtureMeasure_def, MeasureTheory.Measure.map_add _ _ hmeasA,
    MeasureTheory.Measure.map_smul, MeasureTheory.Measure.map_smul,
    hpush1, law_mulVec_isotropic A]
  · exact hmeasA.aemeasurable
  · exact hmeasA.aemeasurable

end GaussianPushforwards

/-! ### 6. Concrete two-dimensional non-vacuity witness -/

section NonVacuityWitness

/-- Two-dimensional swap matrix `[[0, 1], [1, 0]]` used as a concrete invertible test operator. -/
private def testMatrixA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Standard orthonormal basis `I₂` as a 1-step Arnoldi basis `V₂ ∈ ℝ^{2 × 2}`. -/
private def testArnoldiBasis : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Rectangular Hessenberg matrix `Hbar₁ = [0, 1]ᵀ ∈ ℝ^{2 × 1}`. -/
private def testHessenberg : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Left singular vector matrix `W₁ = [0, 1]ᵀ ∈ ℝ^{2 × 1}`. -/
private def testLeftSing : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Single nonzero singular value `s₀ = 1`. -/
private def testSingVals : Fin 1 → ℝ := fun _ ↦ 1

/-- Right singular orthogonal matrix `Z₁ = [1] ∈ ℝ^{1 × 1}`. -/
private def testRightSing : Matrix (Fin 1) (Fin 1) ℝ := 1

private lemma testMatrixA_mul_self : testMatrixA * testMatrixA = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [testMatrixA, Matrix.mul_apply, Fin.sum_univ_two]

private lemma testMatrixA_isUnit : IsUnit testMatrixA :=
  isUnit_iff_exists_inv.mpr ⟨testMatrixA, testMatrixA_mul_self⟩

private lemma testMatrixA_isRectArnoldi :
    testMatrixA.IsRectArnoldi testArnoldiBasis testHessenberg := by
  rw [Matrix.isRectArnoldi_iff]
  refine ⟨Matrix.isUnitaryCols_one, ?_, ?_⟩
  · rw [Matrix.isRectUpperHessenberg_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> omega
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [testMatrixA, testArnoldiBasis, testHessenberg, Matrix.mul_apply,
        Matrix.firstCols_apply, Matrix.one_apply]

private lemma testHessenberg_thin_svd :
    testHessenberg = testLeftSing * Matrix.diagonal testSingVals * testRightSingᵀ ∧
      testLeftSingᵀ * testLeftSing = 1 ∧
      testRightSingᵀ * testRightSing = 1 ∧
      testRightSing * testRightSingᵀ = 1 ∧
      ∀ j, testSingVals j ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, fun _ ↦ one_ne_zero⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [testHessenberg, testLeftSing, testSingVals, testRightSing, Matrix.mul_apply]
  · ext i j
    fin_cases i; fin_cases j
    simp [testLeftSing, Matrix.mul_apply]
  · simp [testRightSing]
  · simp [testRightSing]

private lemma testBCov_apply (i j : Fin 2) :
    arnoldiTrainingBCov testArnoldiBasis testLeftSing i j =
      if i = 1 ∧ j = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [arnoldiTrainingBCov, testArnoldiBasis, testLeftSing, Matrix.mul_apply]

private lemma testBCov_rank_eq_one :
    (arnoldiTrainingBCov testArnoldiBasis testLeftSing).rank = 1 := by
  have hfac : arnoldiTrainingBCov testArnoldiBasis testLeftSing = testLeftSing * testLeftSingᵀ := by
    simp [arnoldiTrainingBCov, testArnoldiBasis]
  have hW : testLeftSingᵀ * testLeftSing = 1 := testHessenberg_thin_svd.2.1
  have hinj : Function.Injective testLeftSing.mulVecLin := by
    intro x y hxy
    have hmul : (testLeftSingᵀ * testLeftSing) *ᵥ x = (testLeftSingᵀ * testLeftSing) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact congrArg testLeftSingᵀ.mulVec hxy
    simpa [hW] using hmul
  have hrankW : testLeftSing.rank = 1 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hrankWt : testLeftSingᵀ.rank = 1 := by
    rw [Matrix.rank_transpose, hrankW]
  refine le_antisymm ?_ ?_
  · rw [hfac]
    exact (Matrix.rank_mul_le_left testLeftSing testLeftSingᵀ).trans hrankW.le
  · have hmul_rank :
        (testLeftSingᵀ * arnoldiTrainingBCov testArnoldiBasis testLeftSing).rank = 1 := by
      rw [hfac, ← Matrix.mul_assoc, hW, Matrix.one_mul, hrankWt]
    calc
      1 = (testLeftSingᵀ * arnoldiTrainingBCov testArnoldiBasis testLeftSing).rank :=
          hmul_rank.symm
      _ ≤ (arnoldiTrainingBCov testArnoldiBasis testLeftSing).rank :=
          Matrix.rank_mul_le_right testLeftSingᵀ _

/-- Concrete non-vacuity witness on `Fin 2` (`m = 1`): exhibits an invertible matrix `A`, a
1-step Arnoldi decomposition `A V₁ = V₂ Hbar₁`, and a thin SVD of `Hbar₁` whose induced
right-hand side covariance `Σ₁^b` is a nonzero rank-1 orthogonal projector distinct from `0` and
`1`. -/
theorem exists_nontrivial_rankOne_arnoldiTrainingBCov :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ)
      (V_m1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Hbar_m W_m : Matrix (Fin 2) (Fin 1) ℝ)
      (Z_m : Matrix (Fin 1) (Fin 1) ℝ)
      (s : Fin 1 → ℝ),
      IsUnit A ∧
      A.IsRectArnoldi V_m1 Hbar_m ∧
      Hbar_m = W_m * Matrix.diagonal s * Z_mᵀ ∧
      W_mᵀ * W_m = 1 ∧
      Z_mᵀ * Z_m = 1 ∧
      Z_m * Z_mᵀ = 1 ∧
      (∀ j, s j ≠ 0) ∧
      arnoldiTrainingBCov V_m1 W_m ≠ 0 ∧
      arnoldiTrainingBCov V_m1 W_m ≠ 1 ∧
      (arnoldiTrainingBCov V_m1 W_m)ᵀ = arnoldiTrainingBCov V_m1 W_m ∧
      arnoldiTrainingBCov V_m1 W_m * arnoldiTrainingBCov V_m1 W_m =
        arnoldiTrainingBCov V_m1 W_m ∧
      (arnoldiTrainingBCov V_m1 W_m).PosSemidef ∧
      (arnoldiTrainingBCov V_m1 W_m).rank = 1 := by
  obtain ⟨hHbar, hW, hZ₁, hZ₂, hs⟩ := testHessenberg_thin_svd
  have hV : testArnoldiBasisᵀ * testArnoldiBasis = 1 := by simp [testArnoldiBasis]
  obtain ⟨hsym, hidem, hpsd⟩ := isOrthogonalProjector_arnoldiTrainingBCov hV hW
  refine ⟨testMatrixA, testArnoldiBasis, testHessenberg, testLeftSing, testRightSing,
    testSingVals, testMatrixA_isUnit, testMatrixA_isRectArnoldi,
    hHbar, hW, hZ₁, hZ₂, hs, ?_, ?_, hsym, hidem, hpsd, testBCov_rank_eq_one⟩
  · intro h0
    have h11 := congr_fun (congr_fun h0 1) 1
    simp [testBCov_apply] at h11
  · intro h1
    have h00 := congr_fun (congr_fun h1 0) 0
    simp [testBCov_apply] at h00

end NonVacuityWitness

end Papers.arxiv_2406_00809
