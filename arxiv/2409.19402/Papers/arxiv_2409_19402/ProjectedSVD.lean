module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Keegan, Elizabeth Newman,
   "Projected tensor-tensor products for efficient computation of optimal multiway data
   representations", arXiv:2409.19402, https://arxiv.org/abs/2409.19402, DOI:
   https://doi.org/10.1016/j.laa.2025.09.018. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2409_19402.ProjectedProducts

/-!
# Rectangular Matrix SVD Bridges and Projected `⋆_{Q^H}'`-SVD

Formalization of rectangular matrix SVD bridges and the projected `⋆_{Q^H}'`-SVD of Section 4.0
of Keegan–Newman (`arXiv:2409.19402`), proved under standard Lean axioms:
1. **Rectangular matrix SVD bridge**: `takeTopLeftMat`, `singularValueDiagMatrix`, `IsMatrixSVD`,
   `isMatrixSVD_of_stiefel_diag`, `exists_isMatrixSVD`, Frobenius Stiefel invariance,
   `matrixFrobNorm_sub_takeCols_proj_sq`, `matrixFrobNorm_sq_eq_sum_singularValues_sq`,
   `exists_factor_mul_conjTranspose_of_rank_le`,
   `sum_Ico_sq_singularValues_le_matrixFrobNorm_sub_sq_of_rank_le`, and
   `matrixFrobNorm_sub_takeCols_svd_sq`.
2. **Projected `⋆_{Q^H}'`-SVD and truncation**: `takeColsTensor`, `takeTopLeftTensor`,
   `projTruncatedSVD`, literal `IsProjSVD` and slicewise-ordered `IsOrderedProjSVD`,
   `isOrderedProjSVD_iff_slicewise_isMatrixSVD`, and constructive existence `exists_orderedProjSVD`.

## Main declarations

- `Papers.arxiv_2409_19402.singularValueDiagMatrix`, `Papers.arxiv_2409_19402.IsMatrixSVD`,
  `Papers.arxiv_2409_19402.isMatrixSVD_of_stiefel_diag`,
  `Papers.arxiv_2409_19402.exists_isMatrixSVD`,
  `Papers.arxiv_2409_19402.matrixFrobNorm_sub_takeCols_proj_sq`,
  `Papers.arxiv_2409_19402.matrixFrobNorm_sq_eq_sum_singularValues_sq`,
  `Papers.arxiv_2409_19402.exists_factor_mul_conjTranspose_of_rank_le`,
  `Papers.arxiv_2409_19402.matrixFrobNorm_sub_takeCols_svd_sq`.
- `Papers.arxiv_2409_19402.takeTopLeftMat`, `Papers.arxiv_2409_19402.takeColsTensor`,
  `Papers.arxiv_2409_19402.takeTopLeftTensor`, `Papers.arxiv_2409_19402.projTruncatedSVD`,
  `Papers.arxiv_2409_19402.IsProjSVD`, `Papers.arxiv_2409_19402.IsOrderedProjSVD`,
  `Papers.arxiv_2409_19402.isOrderedProjSVD_iff_slicewise_isMatrixSVD`,
  `Papers.arxiv_2409_19402.exists_orderedProjSVD`.

## Source correspondence

- `04_eckart_young.tex`, `\label{def:projtsvdq}`:
  `IsProjSVD`, `IsOrderedProjSVD`, `IsOrderedProjSVD.isMatrixSVD_frontalSlice`,
  `isOrderedProjSVD_iff_slicewise_isMatrixSVD`.
- `04_eckart_young.tex`, `\label{alg:tsvdq}`:
  `exists_orderedProjSVD`, `projTruncatedSVD`, `projTruncatedSVD_eq_mode3Prod_transform`.

## Formalization notes

See `Papers.arxiv_2409_19402.EckartYoung` and `## Formalization Notes` in
`Papers/arxiv_2409_19402/README.md` for the complex counterexample showing why `IsOrderedProjSVD`
is required in place of `IsProjSVD`.
-/

public section

namespace Papers.arxiv_2409_19402

open Matrix

/-! ### 1. Rectangular Matrix SVD Bridge and Low-Rank Factorization -/

section SubmatrixDefs

variable {n₁ n₂ k : ℕ} {R : Type*}

/-- Top-left `k × k` submatrix `M(1:k, 1:k)` of an `n₁ × n₂` matrix for `k ≤ n₁` and `k ≤ n₂`. -/
def takeTopLeftMat (M : Matrix (Fin n₁) (Fin n₂) R) (hk₁ : k ≤ n₁) (hk₂ : k ≤ n₂) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦ M (Fin.castLE hk₁ i) (Fin.castLE hk₂ j)
theorem takeTopLeftMat_def (M : Matrix (Fin n₁) (Fin n₂) R) (hk₁ : k ≤ n₁) (hk₂ : k ≤ n₂) :
    takeTopLeftMat M hk₁ hk₂ = Matrix.of fun i j ↦ M (Fin.castLE hk₁ i) (Fin.castLE hk₂ j) := by
  rfl
@[simp, grind =] theorem takeTopLeftMat_apply (M : Matrix (Fin n₁) (Fin n₂) R)
    (hk₁ : k ≤ n₁) (hk₂ : k ≤ n₂) (i j : Fin k) :
    takeTopLeftMat M hk₁ hk₂ i j = M (Fin.castLE hk₁ i) (Fin.castLE hk₂ j) := by rfl

end SubmatrixDefs

section MatrixSVD

variable {m n p k : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Rectangular `m × n` diagonal matrix carrying the ordered singular values of `toEuclideanLin A`
along `i.1 = j.1` and zeros elsewhere. -/
noncomputable def singularValueDiagMatrix (A : Matrix (Fin m) (Fin n) 𝕜) :
    Matrix (Fin m) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ if i.1 = j.1 then ((toEuclideanLin A).singularValues j.1 : 𝕜) else 0
theorem singularValueDiagMatrix_def (A : Matrix (Fin m) (Fin n) 𝕜) :
    singularValueDiagMatrix A =
      Matrix.of fun i j ↦ if i.1 = j.1 then ((toEuclideanLin A).singularValues j.1 : 𝕜) else 0 := by
  rfl
@[simp, grind =] theorem singularValueDiagMatrix_apply (A : Matrix (Fin m) (Fin n) 𝕜)
    (i : Fin m) (j : Fin n) :
    singularValueDiagMatrix A i j =
      if i.1 = j.1 then ((toEuclideanLin A).singularValues j.1 : 𝕜) else 0 := by rfl

/-- Full rectangular matrix singular value decomposition `A = U * S * Vᴴ` with square unitary
factors `U ∈ stiefelSet m m 𝕜`, `V ∈ stiefelSet n n 𝕜` and `S = singularValueDiagMatrix A`. -/
def IsMatrixSVD (A : Matrix (Fin m) (Fin n) 𝕜) (U : Matrix (Fin m) (Fin m) 𝕜)
    (S : Matrix (Fin m) (Fin n) 𝕜) (V : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  U ∈ stiefelSet m m 𝕜 ∧ V ∈ stiefelSet n n 𝕜 ∧ A = U * S * Vᴴ ∧ S = singularValueDiagMatrix A
theorem isMatrixSVD_def (A : Matrix (Fin m) (Fin n) 𝕜) (U : Matrix (Fin m) (Fin m) 𝕜)
    (S : Matrix (Fin m) (Fin n) 𝕜) (V : Matrix (Fin n) (Fin n) 𝕜) :
    IsMatrixSVD A U S V =
      (U ∈ stiefelSet m m 𝕜 ∧ V ∈ stiefelSet n n 𝕜 ∧
        A = U * S * Vᴴ ∧ S = singularValueDiagMatrix A) := by rfl
@[simp, grind =] theorem isMatrixSVD_iff {A : Matrix (Fin m) (Fin n) 𝕜}
    {U : Matrix (Fin m) (Fin m) 𝕜} {S : Matrix (Fin m) (Fin n) 𝕜}
    {V : Matrix (Fin n) (Fin n) 𝕜} :
    IsMatrixSVD A U S V ↔
      U ∈ stiefelSet m m 𝕜 ∧ V ∈ stiefelSet n n 𝕜 ∧
        A = U * S * Vᴴ ∧ S = singularValueDiagMatrix A := by rfl

private lemma toEuclideanLin_mul_eq_comp {a b c : ℕ}
    (X : Matrix (Fin a) (Fin b) 𝕜) (Y : Matrix (Fin b) (Fin c) 𝕜) :
    toEuclideanLin (X * Y) = toEuclideanLin X ∘ₗ toEuclideanLin Y := by
  rw [toEuclideanLin_eq_toLin_orthonormal, toEuclideanLin_eq_toLin_orthonormal,
    toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (EuclideanSpace.basisFun (Fin c) 𝕜).toBasis
      (EuclideanSpace.basisFun (Fin b) 𝕜).toBasis
      (EuclideanSpace.basisFun (Fin a) 𝕜).toBasis]

private lemma toEuclideanLin_one_eq_id (q : ℕ) :
    toEuclideanLin (1 : Matrix (Fin q) (Fin q) 𝕜) = LinearMap.id := by
  rw [toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_one (EuclideanSpace.basisFun (Fin q) 𝕜).toBasis]

private noncomputable def stiefelLinearIsometryEquiv {q : ℕ} {V : Matrix (Fin q) (Fin q) 𝕜}
    (hV : V ∈ stiefelSet q q 𝕜) :
    EuclideanSpace 𝕜 (Fin q) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin q) := by
  have hVV : V * Vᴴ = 1 := mul_conjTranspose_self_of_mem_stiefelSet_self hV
  refine
    { toFun := toEuclideanLin V
      invFun := toEuclideanLin Vᴴ
      left_inv := fun x ↦ by
        change (toEuclideanLin Vᴴ ∘ₗ toEuclideanLin V) x = x
        rw [← toEuclideanLin_mul_eq_comp, mem_stiefelSet_iff.mp hV, toEuclideanLin_one_eq_id,
          LinearMap.id_apply]
      right_inv := fun x ↦ by
        change (toEuclideanLin V ∘ₗ toEuclideanLin Vᴴ) x = x
        rw [← toEuclideanLin_mul_eq_comp, hVV, toEuclideanLin_one_eq_id, LinearMap.id_apply]
      map_add' := map_add (toEuclideanLin V)
      map_smul' := map_smul (toEuclideanLin V)
      norm_map' := fun x ↦ by
        change ‖toEuclideanLin V x‖ = ‖x‖
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [← @inner_self_eq_norm_sq 𝕜, ← @inner_self_eq_norm_sq 𝕜,
          ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
          ← LinearMap.comp_apply, ← toEuclideanLin_mul_eq_comp, mem_stiefelSet_iff.mp hV,
          toEuclideanLin_one_eq_id, LinearMap.id_apply] }

/-- Any factorization `A = U * S * Vᴴ` with unitary `U, V`, off-diagonally vanishing `S`, and
nonnegative antitone real diagonal `d` satisfies `IsMatrixSVD A U S V`. -/
theorem isMatrixSVD_of_stiefel_diag {A : Matrix (Fin m) (Fin n) 𝕜}
    {U : Matrix (Fin m) (Fin m) 𝕜} {S : Matrix (Fin m) (Fin n) 𝕜}
    {V : Matrix (Fin n) (Fin n) 𝕜} (hU : U ∈ stiefelSet m m 𝕜) (hV : V ∈ stiefelSet n n 𝕜)
    (hA : A = U * S * Vᴴ) (hoff : ∀ (i : Fin m) (j : Fin n), i.1 ≠ j.1 → S i j = 0)
    {d : Fin (min m n) → ℝ} (hd_nonneg : ∀ j, 0 ≤ d j) (hd_anti : Antitone d)
    (hd_diag : ∀ j : Fin (min m n),
      S (Fin.castLE (min_le_left m n) j) (Fin.castLE (min_le_right m n) j) = (d j : 𝕜)) :
    IsMatrixSVD A U S V := by
  refine ⟨hU, hV, hA, ?_⟩
  let μ : Fin n → ℝ := fun j ↦ if hj : j.1 < min m n then d ⟨j.1, hj⟩ ^ 2 else 0
  have hμ_anti : Antitone μ := fun j₁ j₂ hj₁₂ ↦ by
    have hj_val : j₁.1 ≤ j₂.1 := Fin.val_le_of_le hj₁₂
    dsimp only [μ]; split_ifs with h₂ h₁ h₁
    · exact pow_le_pow_left₀ (hd_nonneg _) (hd_anti (Fin.mk_le_mk.mpr hj_val)) 2
    · exact absurd (lt_of_le_of_lt hj_val h₂) h₁
    · exact sq_nonneg _
    · exact le_refl 0
  have hSS : Sᴴ * S = Matrix.diagonal fun j : Fin n ↦ (μ j : 𝕜) := by
    ext j₁ j₂; rw [Matrix.mul_apply]
    rcases eq_or_ne j₁ j₂ with rfl | hne
    · rw [Matrix.diagonal_apply_eq]; dsimp only [μ]
      split_ifs with hj
      · have hjm : j₁.1 < m := lt_of_lt_of_le hj (min_le_left m n)
        rw [Finset.sum_eq_single ⟨j₁.1, hjm⟩]
        · have hdj := hd_diag ⟨j₁.1, hj⟩
          have hcast₁ : Fin.castLE (min_le_left m n) ⟨j₁.1, hj⟩ = ⟨j₁.1, hjm⟩ := rfl
          have hcast₂ : Fin.castLE (min_le_right m n) ⟨j₁.1, hj⟩ = j₁ := by ext; rfl
          rw [hcast₁, hcast₂] at hdj
          rw [conjTranspose_apply, hdj, RCLike.star_def, RCLike.conj_ofReal,
            ← RCLike.ofReal_mul, sq]
        · intro i _ hi; simp [hoff i j₁ (fun hval ↦ hi (Fin.ext hval))]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [RCLike.ofReal_zero]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [hoff i j₁ (fun hval ↦ hj (lt_min (hval ▸ i.2) j₁.2))]
    · rw [Matrix.diagonal_apply_ne _ hne]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi₁ : i.1 = j₁.1
      · simp [hoff i j₂ (fun hval ↦ hne (Fin.ext (hi₁.symm.trans hval)))]
      · simp [hoff i j₁ hi₁]
  have hAHA : Aᴴ * A = V * Matrix.diagonal (fun j : Fin n ↦ (μ j : 𝕜)) * Vᴴ := by
    calc Aᴴ * A = (U * S * Vᴴ)ᴴ * (U * S * Vᴴ) := by rw [hA]
      _ = V * (Sᴴ * (Uᴴ * U) * S) * Vᴴ := by simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = V * (Sᴴ * S) * Vᴴ := by rw [mem_stiefelSet_iff.mp hU, Matrix.mul_one]
      _ = V * Matrix.diagonal (fun j : Fin n ↦ (μ j : 𝕜)) * Vᴴ := by rw [hSS]
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  let eV := e.map (stiefelLinearIsometryEquiv hV)
  have heigen (j : Fin n) :
      (LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A) (eV j) = (μ j : 𝕜) • eV j := by
    have heV : eV j = toEuclideanLin V (e j) := rfl
    have hmulV : (V * Matrix.diagonal (fun l : Fin n ↦ (μ l : 𝕜)) * Vᴴ) * V =
        V * Matrix.diagonal (fun l : Fin n ↦ (μ l : 𝕜)) := by
      rw [Matrix.mul_assoc, mem_stiefelSet_iff.mp hV, Matrix.mul_one]
    rw [heV, ← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_eq_comp, hAHA,
      ← LinearMap.comp_apply, ← toEuclideanLin_mul_eq_comp, hmulV, toEuclideanLin_mul_eq_comp,
      LinearMap.comp_apply, toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_diagonal_apply_self e (fun l : Fin n ↦ (μ l : 𝕜)) j,
      ← toEuclideanLin_eq_toLin_orthonormal, map_smul]
  have hsq := (toEuclideanLin A).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    eV hμ_anti heigen
  ext i j; rw [singularValueDiagMatrix_apply]; split_ifs with hij
  · have hjmin : j.1 < min m n := lt_min (hij ▸ i.2) j.2
    have hsqj := hsq j; dsimp only [μ] at hsqj; split_ifs at hsqj
    have hdj : (toEuclideanLin A).singularValues j.1 = d ⟨j.1, hjmin⟩ :=
      (sq_eq_sq₀ ((toEuclideanLin A).singularValues_nonneg j.1) (hd_nonneg _)).mp hsqj
    have hcast₁ : Fin.castLE (min_le_left m n) ⟨j.1, hjmin⟩ = i := by ext; exact hij.symm
    have hcast₂ : Fin.castLE (min_le_right m n) ⟨j.1, hjmin⟩ = j := by ext; rfl
    rw [hdj, ← hd_diag ⟨j.1, hjmin⟩, hcast₁, hcast₂]
  · exact hoff i j hij

/-- Every rectangular matrix `A : Matrix (Fin m) (Fin n) 𝕜` admits a singular value decomposition
`IsMatrixSVD A U S V`. -/
theorem exists_isMatrixSVD (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (U : Matrix (Fin m) (Fin m) 𝕜) (S : Matrix (Fin m) (Fin n) 𝕜)
      (V : Matrix (Fin n) (Fin n) 𝕜), IsMatrixSVD A U S V := by
  let e := EuclideanSpace.basisFun (Fin n) 𝕜; let f := EuclideanSpace.basisFun (Fin m) 𝕜
  obtain ⟨U₀, V₀, hA⟩ := (toEuclideanLin A).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let U : Matrix (Fin m) (Fin m) 𝕜 := LinearMap.toMatrix f.toBasis f.toBasis U₀.toLinearEquiv
  let V₀M : Matrix (Fin n) (Fin n) 𝕜 := LinearMap.toMatrix e.toBasis e.toBasis V₀.toLinearEquiv
  have hU : U ∈ stiefelSet m m 𝕜 := by
    rw [mem_stiefelSet_iff, ← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (U₀.toMatrix_mem_unitaryGroup f f)
  have hV : V₀Mᴴ ∈ stiefelSet n n 𝕜 := by
    rw [mem_stiefelSet_iff, conjTranspose_conjTranspose, ← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (V₀.toMatrix_mem_unitaryGroup e e)
  refine ⟨U, singularValueDiagMatrix A, V₀Mᴴ, hU, hV, ?_, rfl⟩
  have hlhs : LinearMap.toMatrix e.toBasis f.toBasis (toEuclideanLin A) = A := by
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hmat := congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hA
  rw [hlhs, LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
    LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis, LinearMap.toMatrix_toLin] at hmat
  change A = U * (singularValueDiagMatrix A * V₀M) at hmat
  rw [← Matrix.mul_assoc, ← conjTranspose_conjTranspose V₀M] at hmat; exact hmat

/-- Left multiplication by a Stiefel matrix `Q ∈ stiefelSet m p 𝕜` preserves
`Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_mul_left_of_mem_stiefelSet {Q : Matrix (Fin m) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet m p 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜) :
    matrixFrobNorm (Q * B) = matrixFrobNorm B := by
  refine (sq_eq_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg _)).mp ?_
  rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, conjTranspose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ Qᴴ Q, mem_stiefelSet_iff.mp hQ, Matrix.mul_one]

/-- Right multiplication by `Vᴴ` for `V ∈ stiefelSet n p 𝕜` preserves `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_mul_conjTranspose_right_of_mem_stiefelSet {V : Matrix (Fin n) (Fin p) 𝕜}
    (hV : V ∈ stiefelSet n p 𝕜) (B : Matrix (Fin m) (Fin p) 𝕜) :
    matrixFrobNorm (B * Vᴴ) = matrixFrobNorm B := by
  rw [← matrixFrobNorm_conjTranspose (B * Vᴴ), conjTranspose_mul, conjTranspose_conjTranspose,
    matrixFrobNorm_mul_left_of_mem_stiefelSet hV, matrixFrobNorm_conjTranspose]

/-- Projecting away the first `p ≤ m` left singular vectors of `M` leaves squared Frobenius norm
equal to the tail sum of squared singular values `∑_{j ≥ p} σ_j(M) ^ 2`. -/
theorem matrixFrobNorm_sub_takeCols_proj_sq {M : Matrix (Fin m) (Fin n) 𝕜}
    {U : Matrix (Fin m) (Fin m) 𝕜} {S : Matrix (Fin m) (Fin n) 𝕜}
    {V : Matrix (Fin n) (Fin n) 𝕜} (hSVD : IsMatrixSVD M U S V) (hp : p ≤ m) :
    matrixFrobNorm ((1 - takeColsMat U hp * (takeColsMat U hp)ᴴ) * M) ^ 2 =
      ∑ j : Fin m with p ≤ j.1, ((toEuclideanLin M).singularValues j.1) ^ 2 := by
  rcases hSVD with ⟨hU, hV, hM, hS⟩
  let D : Matrix (Fin m) (Fin m) 𝕜 := Matrix.diagonal fun i : Fin m ↦ if p ≤ i.1 then 1 else 0
  have hQU (l : Fin p) (j : Fin m) :
      ((takeColsMat U hp)ᴴ * U) l j = if l.1 = j.1 then 1 else 0 := by
    have h1 := congrArg (fun X ↦ X (Fin.castLE hp l) j) (mem_stiefelSet_iff.mp hU)
    simpa [Matrix.mul_apply, takeColsMat_apply, Matrix.one_apply, Fin.ext_iff] using h1
  have hUDU : (1 - takeColsMat U hp * (takeColsMat U hp)ᴴ) * U = U * D := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_diagonal]
    simp_rw [hQU, takeColsMat_apply]
    by_cases hj : j.1 < p
    · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
      · simp [not_le.mpr hj]
      · intro l _ hl; simp [show l.1 ≠ j.1 from fun hval ↦ hl (Fin.ext hval)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have h0 : ∑ l : Fin p, U i (Fin.castLE hp l) * (if l.1 = j.1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by simp [show l.1 ≠ j.1 from fun hval ↦ hj (hval ▸ l.2)]
      rw [h0]; simp [not_lt.mp hj]
  have hrewrite : (1 - takeColsMat U hp * (takeColsMat U hp)ᴴ) * M = U * (D * S) * Vᴴ := by
    rw [hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUDU, Matrix.mul_assoc U D S]
  rw [hrewrite, matrixFrobNorm_mul_conjTranspose_right_of_mem_stiefelSet hV,
    matrixFrobNorm_mul_left_of_mem_stiefelSet hU, matrixFrobNorm_sq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hDS (j : Fin n) : (D * S) i j = if p ≤ i.1 then S i j else 0 := by simp [D]
  simp_rw [hDS]; split_ifs with hi
  · rw [hS]
    by_cases hin : i.1 < n
    · rw [Finset.sum_eq_single ⟨i.1, hin⟩]
      · simp [abs_of_nonneg ((toEuclideanLin M).singularValues_nonneg i.1)]
      · intro j _ hj; simp [show i.1 ≠ j.1 from fun hval ↦ hj (Fin.ext hval.symm)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hge : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) ≤ i.1 := by
        rw [finrank_euclideanSpace, Fintype.card_fin]; exact not_lt.mp hin
      rw [(toEuclideanLin M).singularValues_of_finrank_le hge, zero_pow two_ne_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show i.1 ≠ j.1 from fun hval ↦ hin (hval ▸ j.2)]
  · simp

/-- The squared Frobenius norm of a rectangular `m × n` matrix equals the sum of its squared
singular values across `Fin m`. -/
theorem matrixFrobNorm_sq_eq_sum_singularValues_sq (M : Matrix (Fin m) (Fin n) 𝕜) :
    matrixFrobNorm M ^ 2 = ∑ j : Fin m, ((toEuclideanLin M).singularValues j.1) ^ 2 := by
  obtain ⟨U, S, V, hSVD⟩ := exists_isMatrixSVD M
  have h0 := matrixFrobNorm_sub_takeCols_proj_sq hSVD (Nat.zero_le m)
  have hproj0 : takeColsMat U (Nat.zero_le m) * (takeColsMat U (Nat.zero_le m))ᴴ = 0 := by
    ext a b; simp [Matrix.mul_apply]
  rw [hproj0, sub_zero, Matrix.one_mul] at h0; simpa using h0

/-- Every `m × n` matrix `B` over `𝕜` of rank at most `k` factors as `X * Yᴴ` for `m × k` and
`n × k` matrices `X` and `Y`. -/
theorem exists_factor_mul_conjTranspose_of_rank_le {B : Matrix (Fin m) (Fin n) 𝕜}
    (hB : B.rank ≤ k) :
    ∃ (X : Matrix (Fin m) (Fin k) 𝕜) (Y : Matrix (Fin n) (Fin k) 𝕜), B = X * Yᴴ := by
  obtain ⟨U, S, V, _, _, hBSV, hS⟩ := exists_isMatrixSVD B
  let X : Matrix (Fin m) (Fin k) 𝕜 := Matrix.of fun i r ↦
    if hr : r.1 < m then U i ⟨r.1, hr⟩ * ((toEuclideanLin B).singularValues r.1 : 𝕜) else 0
  let Y : Matrix (Fin n) (Fin k) 𝕜 := Matrix.of fun j r ↦ if hr : r.1 < n then V j ⟨r.1, hr⟩ else 0
  refine ⟨X, Y, ?_⟩; rw [hBSV, hS]; ext i j
  have hUS (l : Fin n) : (U * singularValueDiagMatrix B) i l =
      if hl : l.1 < m then U i ⟨l.1, hl⟩ * ((toEuclideanLin B).singularValues l.1 : 𝕜) else 0 := by
    rw [Matrix.mul_apply]; split_ifs with hl
    · rw [Finset.sum_eq_single ⟨l.1, hl⟩]
      · simp
      · intro s _ hs; simp [show s.1 ≠ l.1 from fun hval ↦ hs (Fin.ext hval)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · exact Finset.sum_eq_zero fun s _ ↦ by simp [show s.1 ≠ l.1 from fun hval ↦ hl (hval ▸ s.2)]
  rw [Matrix.mul_apply, Matrix.mul_apply]; simp_rw [hUS, conjTranspose_apply]; symm
  refine Finset.sum_bij_ne_zero
    (fun (r : Fin k) _ hr_ne ↦ ⟨r.1, by by_contra hnot; exact hr_ne (by simp [Y, hnot])⟩)
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj_iff.mp heq))
    (fun l _ hl_ne ↦ ?_)
    (fun r _ hr_ne ↦ ?_)
  · have hlm : l.1 < m := by by_contra hnot; exact hl_ne (by simp [hnot])
    have hσ_ne : (toEuclideanLin B).singularValues l.1 ≠ 0 :=
      fun h0 ↦ hl_ne (by simp [hlm, h0])
    have hlk : l.1 < k := by
      by_contra hnot
      have hge : Module.finrank 𝕜 (LinearMap.range (toEuclideanLin B)) ≤ l.1 := by
        rw [← rank_eq_finrank_range_toEuclideanLin]; exact hB.trans (not_lt.mp hnot)
      exact hσ_ne (((toEuclideanLin B).singularValues_eq_zero_iff_le_finrank_range).mpr hge)
    exact ⟨⟨l.1, hlk⟩, Finset.mem_univ _, by simpa [X, Y, hlm, l.2] using hl_ne, by ext; rfl⟩
  · have hrn : r.1 < n := by by_contra hnot; exact hr_ne (by simp [Y, hnot])
    simp [X, Y, hrn]

/-- `Matrix.matrixFrobNorm` form of the Mirsky–Eckart–Young Frobenius lower bound: for any
`B : Matrix (Fin m) (Fin n) 𝕜` with `B.rank ≤ k`,
`∑_{k ≤ j < min m n} σ_j(A) ^ 2 ≤ matrixFrobNorm (A - B) ^ 2`. -/
theorem sum_Ico_sq_singularValues_le_matrixFrobNorm_sub_sq_of_rank_le
    (A : Matrix (Fin m) (Fin n) 𝕜) {B : Matrix (Fin m) (Fin n) 𝕜} (hB : B.rank ≤ k) :
    ∑ j : Fin (min m n) with k ≤ j.1, ((toEuclideanLin A).singularValues j.1) ^ 2 ≤
      matrixFrobNorm (A - B) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hbound := sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le A hB
  open scoped Matrix.Norms.Frobenius in
  rw [← matrixFrobNorm_eq_frobenius_norm (A - B)] at hbound
  have hcard : min (Fintype.card (Fin n)) (Fintype.card (Fin m)) = min m n := by
    rw [Fintype.card_fin, Fintype.card_fin, Nat.min_comm]
  refine le_trans (le_of_eq ?_) hbound
  refine Finset.sum_bij (fun j _ ↦ Fin.cast hcard.symm j)
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] at hj ⊢; exact hj)
    (fun _ _ _ _ h ↦ (Fin.castOrderIso hcard.symm).injective h)
    (fun j' hj' ↦ ⟨Fin.cast hcard j',
      by simp [(Finset.mem_filter.mp hj').2], by ext; simp⟩)
    (fun _ _ ↦ by simp)

/-- Squared Frobenius error of the rank-`k` truncated matrix SVD equals the tail sum of squared
singular values `∑_{k ≤ j < min m n} σ_j(M) ^ 2`. -/
theorem matrixFrobNorm_sub_takeCols_svd_sq {M : Matrix (Fin m) (Fin n) 𝕜}
    {U : Matrix (Fin m) (Fin m) 𝕜} {S : Matrix (Fin m) (Fin n) 𝕜}
    {V : Matrix (Fin n) (Fin n) 𝕜} (hSVD : IsMatrixSVD M U S V) (hk : k ≤ min m n) :
    matrixFrobNorm (M -
        takeColsMat U (hk.trans (min_le_left m n)) *
          takeTopLeftMat S (hk.trans (min_le_left m n)) (hk.trans (min_le_right m n)) *
          (takeColsMat V (hk.trans (min_le_right m n)))ᴴ) ^ 2 =
      ∑ j : Fin (min m n) with k ≤ j.1, ((toEuclideanLin M).singularValues j.1) ^ 2 := by
  rcases hSVD with ⟨hU, hV, hM, hS⟩
  let hk₁ : k ≤ m := hk.trans (min_le_left m n)
  let hk₂ : k ≤ n := hk.trans (min_le_right m n)
  let Sk : Matrix (Fin m) (Fin n) 𝕜 := Matrix.of fun i j ↦
    if i.1 = j.1 ∧ j.1 < k then S i j else 0
  have htrunc : takeColsMat U hk₁ * takeTopLeftMat S hk₁ hk₂ * (takeColsMat V hk₂)ᴴ =
      U * Sk * Vᴴ := by
    ext i j
    have hUS_left (r : Fin k) :
        (takeColsMat U hk₁ * takeTopLeftMat S hk₁ hk₂) i r =
          U i (Fin.castLE hk₁ r) * S (Fin.castLE hk₁ r) (Fin.castLE hk₂ r) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · simp
      · intro s _ hs
        have hne : s.1 ≠ r.1 := fun hval ↦ hs (Fin.ext hval)
        simp [hS, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hUS_right (b : Fin n) :
        (U * Sk) i b = if hb : b.1 < k then
          U i ⟨b.1, lt_of_lt_of_le hb hk₁⟩ * S ⟨b.1, lt_of_lt_of_le hb hk₁⟩ b else 0 := by
      rw [Matrix.mul_apply]
      split_ifs with hb
      · rw [Finset.sum_eq_single ⟨b.1, lt_of_lt_of_le hb hk₁⟩]
        · simp [Sk, hb]
        · intro a _ ha; simp [Sk, show a.1 ≠ b.1 from fun hval ↦ ha (Fin.ext hval)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · refine Finset.sum_eq_zero fun a _ ↦ ?_; simp [Sk, hb]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [hUS_left, hUS_right, conjTranspose_apply, takeColsMat_apply]
    refine Finset.sum_bij_ne_zero (fun (r : Fin k) _ _ ↦ Fin.castLE hk₂ r)
      (fun _ _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ _ _ h ↦ Fin.castLE_injective hk₂ h)
      (fun b _ hb_ne ↦ ?_) (fun r _ _ ↦ ?_)
    · have hbk : b.1 < k := by by_contra hnot; exact hb_ne (by simp [hnot])
      exact ⟨⟨b.1, hbk⟩, Finset.mem_univ _, by simpa [hbk] using hb_ne, by ext; rfl⟩
    · rw [Fin.val_castLE, dite_eq_left_of_eq_true (eq_true r.2)]; rfl
  have hdiff : M - takeColsMat U hk₁ * takeTopLeftMat S hk₁ hk₂ * (takeColsMat V hk₂)ᴴ =
      U * (S - Sk) * Vᴴ := by rw [htrunc, hM, ← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hdiff, matrixFrobNorm_mul_conjTranspose_right_of_mem_stiefelSet hV,
    matrixFrobNorm_mul_left_of_mem_stiefelSet hU, matrixFrobNorm_sq]
  have hrow (i : Fin m) : ∑ j : Fin n, ‖(S - Sk) i j‖ ^ 2 =
      if i.1 < min m n ∧ k ≤ i.1 then ((toEuclideanLin M).singularValues i.1) ^ 2 else 0 := by
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i.1, lt_of_lt_of_le hi.1 (min_le_right m n)⟩]
      · simp [Sk, hS, not_lt.mpr hi.2, abs_of_nonneg ((toEuclideanLin M).singularValues_nonneg i.1)]
      · intro j _ hj; simp [Sk, hS, show i.1 ≠ j.1 from fun hval ↦ hj (Fin.ext hval.symm)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i.1 = j.1
      · have hlt : j.1 < k := by
          by_contra hnot
          exact hi ⟨lt_min i.2 (hij.symm ▸ j.2), hij.symm ▸ not_lt.mp hnot⟩
        simp [Sk, hij, hlt]
      · simp [Sk, hS, hij]
  simp_rw [hrow, ← Finset.sum_filter]
  exact Finset.sum_bij (fun (i : Fin m) hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2.1⟩)
    (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2.2])
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h))
    (fun j hj ↦ ⟨Fin.castLE (min_le_left m n) j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2, (Finset.mem_filter.mp hj).2⟩, by ext; rfl⟩)
    (fun _ _ ↦ rfl)

end MatrixSVD

/-! ### 2. Tensor Subblocks, `IsProjSVD`, `IsOrderedProjSVD`, and `projTruncatedSVD` -/

section TensorSubblocks

variable {n₁ m n₂ n₃ p k : ℕ} {R : Type*}

/-- First `k` lateral slices `A(:, 1:k, :)` of an `n₁ × m × n₃` tensor for `k ≤ m`. -/
def takeColsTensor (A : Tensor3 n₁ m n₃ R) (hk : k ≤ m) : Tensor3 n₁ k n₃ R :=
  fun i j l ↦ A i (Fin.castLE hk j) l
theorem takeColsTensor_def (A : Tensor3 n₁ m n₃ R) (hk : k ≤ m) :
  takeColsTensor A hk = fun i j l ↦ A i (Fin.castLE hk j) l := by rfl
@[simp, grind =] theorem takeColsTensor_apply (A : Tensor3 n₁ m n₃ R) (hk : k ≤ m)
    (i : Fin n₁) (j : Fin k) (l : Fin n₃) :
    takeColsTensor A hk i j l = A i (Fin.castLE hk j) l := by rfl
@[simp, grind =] theorem frontalSlice_takeColsTensor (A : Tensor3 n₁ m n₃ R) (hk : k ≤ m)
    (l : Fin n₃) :
    frontalSlice (takeColsTensor A hk) l = takeColsMat (frontalSlice A l) hk := by
  ext i j; simp

/-- Mode-`3` multiplication commutes with extracting the first `k` lateral slices. -/
theorem mode3Prod_takeColsTensor [Semiring R] (A : Tensor3 n₁ m n₃ R) (hk : k ≤ m)
    (M : Matrix (Fin p) (Fin n₃) R) :
    mode3Prod (takeColsTensor A hk) M = takeColsTensor (mode3Prod A M) hk := by
  funext i j l; simp [mode3Prod_apply]

/-- Top-left `k × k × n₃` subtensor `S(1:k, 1:k, :)` of an `n₁ × n₂ × n₃` tensor for `k ≤ n₁`
and `k ≤ n₂`. -/
def takeTopLeftTensor (S : Tensor3 n₁ n₂ n₃ R) (hk₁ : k ≤ n₁) (hk₂ : k ≤ n₂) :
    Tensor3 k k n₃ R :=
  fun i j l ↦ S (Fin.castLE hk₁ i) (Fin.castLE hk₂ j) l
theorem takeTopLeftTensor_def (S : Tensor3 n₁ n₂ n₃ R) (hk₁ : k ≤ n₁) (hk₂ : k ≤ n₂) :
    takeTopLeftTensor S hk₁ hk₂ = fun i j l ↦ S (Fin.castLE hk₁ i) (Fin.castLE hk₂ j) l := by rfl
@[simp, grind =] theorem takeTopLeftTensor_apply (S : Tensor3 n₁ n₂ n₃ R)
    (hk₁ : k ≤ n₁) (hk₂ : k ≤ n₂) (i j : Fin k) (l : Fin n₃) :
    takeTopLeftTensor S hk₁ hk₂ i j l = S (Fin.castLE hk₁ i) (Fin.castLE hk₂ j) l := by rfl
@[simp, grind =] theorem frontalSlice_takeTopLeftTensor (S : Tensor3 n₁ n₂ n₃ R)
    (hk₁ : k ≤ n₁) (hk₂ : k ≤ n₂) (l : Fin n₃) :
    frontalSlice (takeTopLeftTensor S hk₁ hk₂) l =
      takeTopLeftMat (frontalSlice S l) hk₁ hk₂ := by
  ext i j; simp

/-- Mode-`3` multiplication commutes with extracting the top-left `k × k × n₃` subtensor. -/
theorem mode3Prod_takeTopLeftTensor [Semiring R] (S : Tensor3 n₁ n₂ n₃ R)
    (hk₁ : k ≤ n₁) (hk₂ : k ≤ n₂) (M : Matrix (Fin p) (Fin n₃) R) :
    mode3Prod (takeTopLeftTensor S hk₁ hk₂) M =
      takeTopLeftTensor (mode3Prod S M) hk₁ hk₂ := by
  funext i j l; simp [mode3Prod_apply]

end TensorSubblocks

section ProjTruncatedSVDDef

variable {n₁ n₂ n₃ p k : ℕ} {R : Type*}

/-- Rank-`k` truncated `⋆_{Q^H}'`-SVD approximant
`U(:, 1:k, :) ⋆_{Q^H}' S(1:k, 1:k, :) ⋆_{Q^H}' V(:, 1:k, :)ᴴ`. -/
def projTruncatedSVD [Semiring R] [StarRing R] (Q : Matrix (Fin n₃) (Fin p) R)
    (U : Tensor3 n₁ n₁ n₃ R) (S : Tensor3 n₁ n₂ n₃ R) (V : Tensor3 n₂ n₂ n₃ R)
    (hk : k ≤ min n₁ n₂) : Tensor3 n₁ n₂ n₃ R :=
  projProd Q (projProd Q (takeColsTensor U (hk.trans (min_le_left n₁ n₂)))
      (takeTopLeftTensor S (hk.trans (min_le_left n₁ n₂)) (hk.trans (min_le_right n₁ n₂))))
    (projConjTranspose Q (takeColsTensor V (hk.trans (min_le_right n₁ n₂))))
theorem projTruncatedSVD_def [Semiring R] [StarRing R] (Q : Matrix (Fin n₃) (Fin p) R)
    (U : Tensor3 n₁ n₁ n₃ R) (S : Tensor3 n₁ n₂ n₃ R) (V : Tensor3 n₂ n₂ n₃ R)
    (hk : k ≤ min n₁ n₂) : projTruncatedSVD Q U S V hk =
      projProd Q (projProd Q (takeColsTensor U (hk.trans (min_le_left n₁ n₂)))
        (takeTopLeftTensor S (hk.trans (min_le_left n₁ n₂)) (hk.trans (min_le_right n₁ n₂))))
        (projConjTranspose Q (takeColsTensor V (hk.trans (min_le_right n₁ n₂)))) := by rfl

/-- `projTruncatedSVD Q U S V hk` belongs to `{projProd Q X (projConjTranspose Q Y)}`. -/
theorem exists_projProd_conjTranspose_eq_projTruncatedSVD [Semiring R] [StarRing R]
    (Q : Matrix (Fin n₃) (Fin p) R) (U : Tensor3 n₁ n₁ n₃ R) (S : Tensor3 n₁ n₂ n₃ R)
    (V : Tensor3 n₂ n₂ n₃ R) (hk : k ≤ min n₁ n₂) :
    ∃ (X : Tensor3 n₁ k n₃ R) (Y : Tensor3 n₂ k n₃ R),
      projTruncatedSVD Q U S V hk = projProd Q X (projConjTranspose Q Y) := ⟨_, _, rfl⟩

/-- Transform-domain frontal slices of `projTruncatedSVD` multiply the truncated slice factors. -/
theorem frontalSlice_mode3Prod_projTruncatedSVD [Semiring R] [StarRing R]
    {Q : Matrix (Fin n₃) (Fin p) R} (hQ : Q ∈ stiefelSet n₃ p R)
    (U : Tensor3 n₁ n₁ n₃ R) (S : Tensor3 n₁ n₂ n₃ R) (V : Tensor3 n₂ n₂ n₃ R)
    (hk : k ≤ min n₁ n₂) (i : Fin p) :
    frontalSlice (mode3Prod (projTruncatedSVD Q U S V hk) Qᴴ) i =
      takeColsMat (frontalSlice (mode3Prod U Qᴴ) i) (hk.trans (min_le_left n₁ n₂)) *
        takeTopLeftMat (frontalSlice (mode3Prod S Qᴴ) i)
          (hk.trans (min_le_left n₁ n₂)) (hk.trans (min_le_right n₁ n₂)) *
        (takeColsMat (frontalSlice (mode3Prod V Qᴴ) i) (hk.trans (min_le_right n₁ n₂)))ᴴ := by
  rw [projTruncatedSVD_def, mode3Prod_projProd_conjTranspose hQ,
    mode3Prod_projProd_conjTranspose hQ, frontalSlice_facewiseProd, frontalSlice_facewiseProd,
    frontalSlice_mode3Prod_projConjTranspose hQ, mode3Prod_takeColsTensor,
    mode3Prod_takeTopLeftTensor, mode3Prod_takeColsTensor, frontalSlice_takeColsTensor,
    frontalSlice_takeTopLeftTensor, frontalSlice_takeColsTensor]

/-- Returning truncated transform-domain slice products to the spatial domain via `×₃ Q` yields
`projTruncatedSVD`. -/
theorem projTruncatedSVD_eq_mode3Prod_transform [Semiring R] [StarRing R]
    {Q : Matrix (Fin n₃) (Fin p) R} (hQ : Q ∈ stiefelSet n₃ p R)
    (U : Tensor3 n₁ n₁ n₃ R) (S : Tensor3 n₁ n₂ n₃ R) (V : Tensor3 n₂ n₂ n₃ R)
    (hk : k ≤ min n₁ n₂) :
    projTruncatedSVD Q U S V hk =
      mode3Prod (ofFrontalSlices fun i : Fin p ↦
        takeColsMat (frontalSlice (mode3Prod U Qᴴ) i) (hk.trans (min_le_left n₁ n₂)) *
          takeTopLeftMat (frontalSlice (mode3Prod S Qᴴ) i)
            (hk.trans (min_le_left n₁ n₂)) (hk.trans (min_le_right n₁ n₂)) *
          (takeColsMat (frontalSlice (mode3Prod V Qᴴ) i) (hk.trans (min_le_right n₁ n₂)))ᴴ) Q := by
  have hproj : mode3Prod (mode3Prod (projTruncatedSVD Q U S V hk) Qᴴ) Q =
      projTruncatedSVD Q U S V hk := by
    rw [mode3Prod_conjTranspose_mode3Prod, projTruncatedSVD_def, mode3Prod_projProd_proj hQ]
  rw [← hproj]; congr 1; refine eq_of_frontalSlice_eq fun i ↦ ?_
  rw [frontalSlice_ofFrontalSlices, frontalSlice_mode3Prod_projTruncatedSVD hQ]

/-- The orthogonal mode-`3` component `(1 - Q * Qᴴ)` of `projTruncatedSVD Q U S V hk` vanishes. -/
theorem mode3Prod_projTruncatedSVD_orth_eq_zero [Ring R] [StarRing R]
    {Q : Matrix (Fin n₃) (Fin p) R} (hQ : Q ∈ stiefelSet n₃ p R)
    (U : Tensor3 n₁ n₁ n₃ R) (S : Tensor3 n₁ n₂ n₃ R) (V : Tensor3 n₂ n₂ n₃ R)
    (hk : k ≤ min n₁ n₂) :
    mode3Prod (projTruncatedSVD Q U S V hk) (1 - Q * Qᴴ) = 0 :=
  mode3Prod_projProd_orth_eq_zero hQ _ _

end ProjTruncatedSVDDef

section ProjSVD

variable {n₁ n₂ n₃ p : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Literal `⋆_{Q^H}'`-SVD predicate with `⋆_{Q^H}'`-unitary `U, V`, facewise diagonal `S`, and
antitone diagonal tube norms `‖S(j, j, :)‖_F` for `j : Fin (min n₁ n₂)`. -/
def IsProjSVD (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (U : Tensor3 n₁ n₁ n₃ 𝕜) (S : Tensor3 n₁ n₂ n₃ 𝕜) (V : Tensor3 n₂ n₂ n₃ 𝕜) : Prop :=
  mode3Prod A (Q * Qᴴ) = projProd Q (projProd Q U S) (projConjTranspose Q V) ∧
    IsProjUnitary Q U ∧ IsProjUnitary Q V ∧ IsFacewiseDiag S ∧
    Antitone fun j : Fin (min n₁ n₂) ↦
      tensorFrobNorm (tubeFiber S (Fin.castLE (min_le_left n₁ n₂) j)
        (Fin.castLE (min_le_right n₁ n₂) j))
theorem isProjSVD_def (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (U : Tensor3 n₁ n₁ n₃ 𝕜) (S : Tensor3 n₁ n₂ n₃ 𝕜) (V : Tensor3 n₂ n₂ n₃ 𝕜) :
    IsProjSVD Q A U S V =
      (mode3Prod A (Q * Qᴴ) = projProd Q (projProd Q U S) (projConjTranspose Q V) ∧
        IsProjUnitary Q U ∧ IsProjUnitary Q V ∧ IsFacewiseDiag S ∧
        Antitone fun j : Fin (min n₁ n₂) ↦ tensorFrobNorm (tubeFiber S
          (Fin.castLE (min_le_left n₁ n₂) j) (Fin.castLE (min_le_right n₁ n₂) j))) := by rfl
@[simp, grind =] theorem isProjSVD_iff {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    {A : Tensor3 n₁ n₂ n₃ 𝕜} {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜}
    {V : Tensor3 n₂ n₂ n₃ 𝕜} : IsProjSVD Q A U S V ↔
      mode3Prod A (Q * Qᴴ) = projProd Q (projProd Q U S) (projConjTranspose Q V) ∧
        IsProjUnitary Q U ∧ IsProjUnitary Q V ∧ IsFacewiseDiag S ∧
        Antitone fun j : Fin (min n₁ n₂) ↦ tensorFrobNorm (tubeFiber S
          (Fin.castLE (min_le_left n₁ n₂) j) (Fin.castLE (min_le_right n₁ n₂) j)) := by rfl

/-- Slicewise-ordered `⋆_{Q^H}'`-SVD predicate: extends `IsProjSVD` with `S ×₃ (Q * Qᴴ) = S` and
real, nonnegative, antitone diagonal entries on every transform slice `i : Fin p`. -/
def IsOrderedProjSVD (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (U : Tensor3 n₁ n₁ n₃ 𝕜) (S : Tensor3 n₁ n₂ n₃ 𝕜) (V : Tensor3 n₂ n₂ n₃ 𝕜) : Prop :=
  IsProjSVD Q A U S V ∧ mode3Prod S (Q * Qᴴ) = S ∧
    (∀ (i : Fin p) (j : Fin (min n₁ n₂)),
      RCLike.im (mode3Prod S Qᴴ (Fin.castLE (min_le_left n₁ n₂) j)
          (Fin.castLE (min_le_right n₁ n₂) j) i) = 0 ∧
        0 ≤ RCLike.re (mode3Prod S Qᴴ (Fin.castLE (min_le_left n₁ n₂) j)
          (Fin.castLE (min_le_right n₁ n₂) j) i)) ∧
    ∀ i : Fin p, Antitone fun j : Fin (min n₁ n₂) ↦
      RCLike.re (mode3Prod S Qᴴ (Fin.castLE (min_le_left n₁ n₂) j)
        (Fin.castLE (min_le_right n₁ n₂) j) i)
theorem isOrderedProjSVD_def (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (U : Tensor3 n₁ n₁ n₃ 𝕜) (S : Tensor3 n₁ n₂ n₃ 𝕜) (V : Tensor3 n₂ n₂ n₃ 𝕜) :
    IsOrderedProjSVD Q A U S V = (IsProjSVD Q A U S V ∧ mode3Prod S (Q * Qᴴ) = S ∧
      (∀ (i : Fin p) (j : Fin (min n₁ n₂)),
        RCLike.im (mode3Prod S Qᴴ (Fin.castLE (min_le_left n₁ n₂) j)
            (Fin.castLE (min_le_right n₁ n₂) j) i) = 0 ∧
          0 ≤ RCLike.re (mode3Prod S Qᴴ (Fin.castLE (min_le_left n₁ n₂) j)
            (Fin.castLE (min_le_right n₁ n₂) j) i)) ∧
      ∀ i : Fin p, Antitone fun j : Fin (min n₁ n₂) ↦ RCLike.re (mode3Prod S Qᴴ
        (Fin.castLE (min_le_left n₁ n₂) j) (Fin.castLE (min_le_right n₁ n₂) j) i)) := by rfl
@[simp, grind =] theorem isOrderedProjSVD_iff {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    {A : Tensor3 n₁ n₂ n₃ 𝕜} {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜}
    {V : Tensor3 n₂ n₂ n₃ 𝕜} : IsOrderedProjSVD Q A U S V ↔
      IsProjSVD Q A U S V ∧ mode3Prod S (Q * Qᴴ) = S ∧
        (∀ (i : Fin p) (j : Fin (min n₁ n₂)),
          RCLike.im (mode3Prod S Qᴴ (Fin.castLE (min_le_left n₁ n₂) j)
              (Fin.castLE (min_le_right n₁ n₂) j) i) = 0 ∧
            0 ≤ RCLike.re (mode3Prod S Qᴴ (Fin.castLE (min_le_left n₁ n₂) j)
              (Fin.castLE (min_le_right n₁ n₂) j) i)) ∧
        ∀ i : Fin p, Antitone fun j : Fin (min n₁ n₂) ↦ RCLike.re (mode3Prod S Qᴴ
          (Fin.castLE (min_le_left n₁ n₂) j) (Fin.castLE (min_le_right n₁ n₂) j) i) := by rfl

/-- Every `IsOrderedProjSVD` satisfies the `IsProjSVD` predicate. -/
theorem IsOrderedProjSVD.isProjSVD {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    {A : Tensor3 n₁ n₂ n₃ 𝕜} {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜}
    {V : Tensor3 n₂ n₂ n₃ 𝕜} (hSVD : IsOrderedProjSVD Q A U S V) :
    IsProjSVD Q A U S V := hSVD.1

/-- The singular-tube factor `S` of `IsOrderedProjSVD` lies in `\mathrm{col}(Q)`. -/
theorem IsOrderedProjSVD.mode3Prod_proj_eq {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    {A : Tensor3 n₁ n₂ n₃ 𝕜} {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜}
    {V : Tensor3 n₂ n₂ n₃ 𝕜} (hSVD : IsOrderedProjSVD Q A U S V) :
    mode3Prod S (Q * Qᴴ) = S := hSVD.2.1

/-- For `Q ∈ stiefelSet n₃ p 𝕜`, an ordered `⋆_{Q^H}'`-SVD induces `IsMatrixSVD` on every
transform-domain frontal slice `i : Fin p`. -/
theorem IsOrderedProjSVD.isMatrixSVD_frontalSlice {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    {A : Tensor3 n₁ n₂ n₃ 𝕜} {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜}
    {V : Tensor3 n₂ n₂ n₃ 𝕜} (hSVD : IsOrderedProjSVD Q A U S V)
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) (i : Fin p) :
    IsMatrixSVD (frontalSlice (mode3Prod A Qᴴ) i) (frontalSlice (mode3Prod U Qᴴ) i)
      (frontalSlice (mode3Prod S Qᴴ) i) (frontalSlice (mode3Prod V Qᴴ) i) := by
  rcases hSVD with ⟨⟨hfact, hU, hV, hSdiag, _⟩, _, hSreal, hSanti⟩
  have hUi : frontalSlice (mode3Prod U Qᴴ) i ∈ stiefelSet n₁ n₁ 𝕜 :=
    mem_stiefelSet_iff.mpr (((isProjUnitary_iff_frontalSlice hQ).mp hU i).1)
  have hVi : frontalSlice (mode3Prod V Qᴴ) i ∈ stiefelSet n₂ n₂ 𝕜 :=
    mem_stiefelSet_iff.mpr (((isProjUnitary_iff_frontalSlice hQ).mp hV i).1)
  have hAi_eq : mode3Prod A Qᴴ =
      facewiseProd (facewiseProd (mode3Prod U Qᴴ) (mode3Prod S Qᴴ))
        (mode3Prod (projConjTranspose Q V) Qᴴ) := by
    have h1 := congrArg (fun Z ↦ mode3Prod Z Qᴴ) hfact
    rw [mode3Prod_mode3Prod, ← Matrix.mul_assoc Qᴴ Q Qᴴ, mem_stiefelSet_iff.mp hQ,
      Matrix.one_mul, mode3Prod_projProd_conjTranspose hQ,
      mode3Prod_projProd_conjTranspose hQ] at h1
    exact h1
  have hAi : frontalSlice (mode3Prod A Qᴴ) i =
      frontalSlice (mode3Prod U Qᴴ) i * frontalSlice (mode3Prod S Qᴴ) i *
        (frontalSlice (mode3Prod V Qᴴ) i)ᴴ := by
    simpa [frontalSlice_mode3Prod_projConjTranspose hQ] using
      congrArg (fun Z ↦ frontalSlice Z i) hAi_eq
  have hoff : ∀ (a : Fin n₁) (b : Fin n₂), a.1 ≠ b.1 →
      frontalSlice (mode3Prod S Qᴴ) i a b = 0 :=
    (isFacewiseDiag_iff_frontalSlice.mp (isFacewiseDiag_mode3Prod hSdiag Qᴴ)) i
  refine isMatrixSVD_of_stiefel_diag hUi hVi hAi hoff
    (fun j ↦ (hSreal i j).2) (hSanti i) (fun j ↦ ?_)
  rw [frontalSlice_apply]
  set z : 𝕜 := mode3Prod S Qᴴ (Fin.castLE (min_le_left n₁ n₂) j)
    (Fin.castLE (min_le_right n₁ n₂) j) i
  have hre := RCLike.re_add_im z
  rw [(hSreal i j).1, RCLike.ofReal_zero, zero_mul, add_zero] at hre
  exact hre.symm

/-- Squared Frobenius norm of the `j`-th diagonal singular tube of `S` equals the sum of squared
`j`-th singular values across transform-domain frontal slices. -/
theorem tensorFrobNorm_tubeFiber_sq_of_slicewise_isMatrixSVD
    {Q : Matrix (Fin n₃) (Fin p) 𝕜} (hQ : Q ∈ stiefelSet n₃ p 𝕜)
    {A : Tensor3 n₁ n₂ n₃ 𝕜} {U : Tensor3 n₁ n₁ n₃ 𝕜}
    {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hS_proj : mode3Prod S (Q * Qᴴ) = S)
    (hSlices : ∀ i : Fin p,
      IsMatrixSVD (frontalSlice (mode3Prod A Qᴴ) i) (frontalSlice (mode3Prod U Qᴴ) i)
        (frontalSlice (mode3Prod S Qᴴ) i) (frontalSlice (mode3Prod V Qᴴ) i))
    (j : Fin (min n₁ n₂)) :
    tensorFrobNorm (tubeFiber S (Fin.castLE (min_le_left n₁ n₂) j)
        (Fin.castLE (min_le_right n₁ n₂) j)) ^ 2 =
      ∑ i : Fin p,
        ((toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues j.1) ^ 2 := by
  let j₁ : Fin n₁ := Fin.castLE (min_le_left n₁ n₂) j
  let j₂ : Fin n₂ := Fin.castLE (min_le_right n₁ n₂) j
  have htube : tubeFiber S j₁ j₂ = mode3Prod (tubeFiber (mode3Prod S Qᴴ) j₁ j₂) Q := by
    conv_lhs => rw [← hS_proj, ← mode3Prod_conjTranspose_mode3Prod]
    exact tubeFiber_mode3Prod (mode3Prod S Qᴴ) Q j₁ j₂
  rw [htube, tensorFrobNorm_mode3Prod_of_mem_stiefelSet hQ, tensorFrobNorm_tubeFiber_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hSi := congrArg (fun M ↦ M j₁ j₂) (hSlices i).2.2.2
  have hval : j₁.1 = j₂.1 := rfl
  simp only [frontalSlice_apply, singularValueDiagMatrix_apply, hval, ↓reduceIte] at hSi
  rw [hSi, RCLike.norm_ofReal,
    abs_of_nonneg ((toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues_nonneg _)]
  rfl

/-- For `Q ∈ stiefelSet n₃ p 𝕜`, `IsOrderedProjSVD Q A U S V` holds if and only if
`mode3Prod S (Q * Qᴴ) = S` and every transform-domain frontal slice `i : Fin p` satisfies
`IsMatrixSVD`. -/
theorem isOrderedProjSVD_iff_slicewise_isMatrixSVD {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜} :
    IsOrderedProjSVD Q A U S V ↔
      mode3Prod S (Q * Qᴴ) = S ∧ ∀ i : Fin p,
        IsMatrixSVD (frontalSlice (mode3Prod A Qᴴ) i) (frontalSlice (mode3Prod U Qᴴ) i)
          (frontalSlice (mode3Prod S Qᴴ) i) (frontalSlice (mode3Prod V Qᴴ) i) := by
  refine ⟨fun hSVD ↦ ⟨hSVD.mode3Prod_proj_eq, hSVD.isMatrixSVD_frontalSlice hQ⟩, ?_⟩
  rintro ⟨hS_proj, hSlices⟩
  have hfact : mode3Prod A (Q * Qᴴ) = projProd Q (projProd Q U S) (projConjTranspose Q V) := by
    rw [← mode3Prod_conjTranspose_mode3Prod A Q, projProd_def, mode3Prod_projProd_conjTranspose hQ]
    congr 1; refine eq_of_frontalSlice_eq fun i ↦ ?_
    rw [frontalSlice_facewiseProd, frontalSlice_facewiseProd,
      frontalSlice_mode3Prod_projConjTranspose hQ]
    exact (hSlices i).2.2.1
  have hU : IsProjUnitary Q U := (isProjUnitary_iff_frontalSlice hQ).mpr fun i ↦
    ⟨mem_stiefelSet_iff.mp (hSlices i).1,
      mul_conjTranspose_self_of_mem_stiefelSet_self (hSlices i).1⟩
  have hV : IsProjUnitary Q V := (isProjUnitary_iff_frontalSlice hQ).mpr fun i ↦
    ⟨mem_stiefelSet_iff.mp (hSlices i).2.1,
      mul_conjTranspose_self_of_mem_stiefelSet_self (hSlices i).2.1⟩
  have hSdiag : IsFacewiseDiag S := by
    rw [← hS_proj, ← mode3Prod_conjTranspose_mode3Prod]; refine isFacewiseDiag_mode3Prod ?_ Q
    rw [isFacewiseDiag_iff_frontalSlice]; intro i a b hab
    rw [(hSlices i).2.2.2, singularValueDiagMatrix_apply]; simp [hab]
  have htube_anti : Antitone fun j : Fin (min n₁ n₂) ↦
      tensorFrobNorm (tubeFiber S (Fin.castLE (min_le_left n₁ n₂) j)
        (Fin.castLE (min_le_right n₁ n₂) j)) := fun j₁ j₂ hj₁₂ ↦ by
    refine (pow_le_pow_iff_left₀ (tensorFrobNorm_nonneg _) (tensorFrobNorm_nonneg _)
      two_ne_zero).mp ?_
    rw [tensorFrobNorm_tubeFiber_sq_of_slicewise_isMatrixSVD hQ hS_proj hSlices j₁,
      tensorFrobNorm_tubeFiber_sq_of_slicewise_isMatrixSVD hQ hS_proj hSlices j₂]
    exact Finset.sum_le_sum fun i _ ↦
      (toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).sq_singularValues_antitone
        (Fin.val_le_of_le hj₁₂)
  have hS_entry (i : Fin p) (j : Fin (min n₁ n₂)) :
      mode3Prod S Qᴴ (Fin.castLE (min_le_left n₁ n₂) j) (Fin.castLE (min_le_right n₁ n₂) j) i =
        ((toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues j.1 : 𝕜) := by
    simpa [singularValueDiagMatrix_apply] using congrArg
      (fun M ↦ M (Fin.castLE (min_le_left n₁ n₂) j) (Fin.castLE (min_le_right n₁ n₂) j))
      (hSlices i).2.2.2
  refine ⟨⟨hfact, hU, hV, hSdiag, htube_anti⟩, hS_proj, ?_, ?_⟩
  · intro i j; rw [hS_entry i j]
    exact ⟨by simp, by simpa using
      (toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues_nonneg j.1⟩
  · intro i j₁ j₂ hj₁₂; dsimp only; rw [hS_entry i j₁, hS_entry i j₂]
    simpa using (toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues_antitone
      (Fin.val_le_of_le hj₁₂)

/-- Constructive existence of the ordered `⋆_{Q^H}'`-SVD. -/
theorem exists_orderedProjSVD {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    ∃ (U : Tensor3 n₁ n₁ n₃ 𝕜) (S : Tensor3 n₁ n₂ n₃ 𝕜) (V : Tensor3 n₂ n₂ n₃ 𝕜),
      IsOrderedProjSVD Q A U S V ∧ mode3Prod U (Q * Qᴴ) = U ∧ mode3Prod V (Q * Qᴴ) = V := by
  have hEx := fun i : Fin p ↦ exists_isMatrixSVD (frontalSlice (mode3Prod A Qᴴ) i)
  let Uhat : Fin p → Matrix (Fin n₁) (Fin n₁) 𝕜 := fun i ↦ (hEx i).choose
  let Shat : Fin p → Matrix (Fin n₁) (Fin n₂) 𝕜 := fun i ↦ (hEx i).choose_spec.choose
  let Vhat : Fin p → Matrix (Fin n₂) (Fin n₂) 𝕜 := fun i ↦ (hEx i).choose_spec.choose_spec.choose
  have hlift {a b : ℕ} (F : Fin p → Matrix (Fin a) (Fin b) 𝕜) :
      mode3Prod (mode3Prod (ofFrontalSlices F) Q) Qᴴ = ofFrontalSlices F ∧
        mode3Prod (mode3Prod (ofFrontalSlices F) Q) (Q * Qᴴ) =
          mode3Prod (ofFrontalSlices F) Q := by
    have h1 : mode3Prod (mode3Prod (ofFrontalSlices F) Q) Qᴴ = ofFrontalSlices F := by
      rw [mode3Prod_mode3Prod, mem_stiefelSet_iff.mp hQ, mode3Prod_one]
    exact ⟨h1, by rw [← mode3Prod_conjTranspose_mode3Prod, h1]⟩
  refine ⟨mode3Prod (ofFrontalSlices Uhat) Q, mode3Prod (ofFrontalSlices Shat) Q,
    mode3Prod (ofFrontalSlices Vhat) Q,
    (isOrderedProjSVD_iff_slicewise_isMatrixSVD hQ).mpr ⟨(hlift Shat).2, fun i ↦ ?_⟩,
    (hlift Uhat).2, (hlift Vhat).2⟩
  rw [(hlift Uhat).1, (hlift Shat).1, (hlift Vhat).1, frontalSlice_ofFrontalSlices,
    frontalSlice_ofFrontalSlices, frontalSlice_ofFrontalSlices]
  exact (hEx i).choose_spec.choose_spec.choose_spec

end ProjSVD

end Papers.arxiv_2409_19402
