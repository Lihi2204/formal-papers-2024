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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2409_19402.Defs

/-!
# Facewise Products, Stiefel Matrices, and Projected `⋆_{Q^H}'`-Tensor Products

Formalization of Sections 2.2 and 3.0–3.1 of Keegan–Newman (`arXiv:2409.19402`), proved under
standard Lean axioms:
1. **Facewise and `⋆_M`-products**: `facewiseProd`, `facewiseConjTranspose`, `starMProd`,
   invertibility / `GeneralLinearGroup` recovery, and tube-wise presentation.
2. **Stiefel matrices and mode-`3` orthogonal splitting**: `stiefelSet`, unitary-group bridge
   `mem_stiefelSet_self_iff_mem_unitaryGroup`, column/row subblocks (`takeColsMat`, `firstRowsMat`,
   `lastRowsMat`), and Pythagorean mode-`3` Frobenius splitting.
3. **Projected `⋆_{Q^H}'`-algebra**: `projIdentity`, `projProd`, `projConjTranspose`,
   `IsProjUnitary`, `IsFacewiseDiag`, nullspace annihilation, and a concrete complex non-involution
   witness.

## Main declarations

- `Papers.arxiv_2409_19402.facewiseProd`, `Papers.arxiv_2409_19402.facewiseConjTranspose`,
  `Papers.arxiv_2409_19402.starMProd`, `Papers.arxiv_2409_19402.stiefelSet`,
  `Papers.arxiv_2409_19402.takeColsMat`, `Papers.arxiv_2409_19402.firstRowsMat`,
  `Papers.arxiv_2409_19402.lastRowsMat`,
  `Papers.arxiv_2409_19402.tensorFrobNorm_sq_eq_proj_add_orth`.
- `Papers.arxiv_2409_19402.projIdentity`, `Papers.arxiv_2409_19402.projProd`,
  `Papers.arxiv_2409_19402.projConjTranspose`, `Papers.arxiv_2409_19402.IsProjUnitary`,
  `Papers.arxiv_2409_19402.IsFacewiseDiag`.

## Source correspondence

- `02_background.tex`, `\label{sec:background}`: `facewiseProd`, `starMProd`,
  `mode3Prod_starMProd_generalLinearGroup`, `tubeFiber_starMProd`.
- `03_projected_products.tex`, `\label{sec:projected_products}`:
  `stiefelSet`, `projProd`, `projIdentity`, `projConjTranspose`, `IsProjUnitary`, `IsFacewiseDiag`,
  `exists_mem_stiefelSet_and_mode3Prod_conjTranspose_mode3Prod_ne_self`.
- `03_01_special_considerations.tex`,
  `\label{sec:special_considerations}`:
  `mode3Prod_orth_mode3Prod_conjTranspose_eq_zero`, `projProd_add_mode3Prod_orth_right`,
  `projConjTranspose_add_mode3Prod_orth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_19402

open Matrix

/-! ### 1. Facewise Operations and the `⋆_M`-Product -/

section Facewise

variable {n₁ m m₁ m₂ n₂ n₃ : ℕ} {R S : Type*}

section Semiring

variable [Semiring R]

/-- The facewise product `A △ B` multiplying corresponding frontal slices. -/
def facewiseProd (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) : Tensor3 n₁ n₂ n₃ R :=
  ofFrontalSlices fun k ↦ frontalSlice A k * frontalSlice B k
theorem facewiseProd_def (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    facewiseProd A B = ofFrontalSlices fun k ↦ frontalSlice A k * frontalSlice B k := by rfl
@[simp, grind =] theorem frontalSlice_facewiseProd (A : Tensor3 n₁ m n₃ R)
    (B : Tensor3 m n₂ n₃ R) (k : Fin n₃) :
    frontalSlice (facewiseProd A B) k = frontalSlice A k * frontalSlice B k := by
  simp [facewiseProd_def]

/-- Entrywise expansion of `facewiseProd`. -/
theorem facewiseProd_apply (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    facewiseProd A B i j k = ∑ l : Fin m, A i l k * B l j k := by
  simp [facewiseProd_def, Matrix.mul_apply]

/-- Associativity of the facewise product on compatibly-sized tensors. -/
theorem facewiseProd_assoc (A : Tensor3 n₁ m₁ n₃ R) (B : Tensor3 m₁ m₂ n₃ R)
    (C : Tensor3 m₂ n₂ n₃ R) :
    facewiseProd (facewiseProd A B) C = facewiseProd A (facewiseProd B C) := by
  refine eq_of_frontalSlice_eq fun _ ↦ ?_; simp [Matrix.mul_assoc]

/-- Tube-fiber decomposition of `facewiseProd`. -/
theorem tubeFiber_facewiseProd (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R)
    (i : Fin n₁) (j : Fin n₂) :
    tubeFiber (facewiseProd A B) i j =
      ∑ l : Fin m, facewiseProd (tubeFiber A i l) (tubeFiber B l j) := by
  funext u v k; simp [facewiseProd_apply, Finset.sum_apply]

@[simp] theorem facewiseProd_zero_left (B : Tensor3 m n₂ n₃ R) :
    facewiseProd (0 : Tensor3 n₁ m n₃ R) B = 0 := by refine eq_of_frontalSlice_eq fun _ ↦ ?_; simp
@[simp] theorem facewiseProd_zero_right (A : Tensor3 n₁ m n₃ R) :
    facewiseProd A (0 : Tensor3 m n₂ n₃ R) = 0 := by refine eq_of_frontalSlice_eq fun _ ↦ ?_; simp
/-- Left additivity of `facewiseProd`. -/
theorem facewiseProd_add_left (A₁ A₂ : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    facewiseProd (A₁ + A₂) B = facewiseProd A₁ B + facewiseProd A₂ B := by
  refine eq_of_frontalSlice_eq fun _ ↦ ?_; simp [Matrix.add_mul]
/-- Right additivity of `facewiseProd`. -/
theorem facewiseProd_add_right (A : Tensor3 n₁ m n₃ R) (B₁ B₂ : Tensor3 m n₂ n₃ R) :
    facewiseProd A (B₁ + B₂) = facewiseProd A B₁ + facewiseProd A B₂ := by
  refine eq_of_frontalSlice_eq fun _ ↦ ?_; simp [Matrix.mul_add]
/-- Scalar-left compatibility of `facewiseProd`. -/
theorem facewiseProd_smul_left [DistribSMul S R] [IsScalarTower S R R]
    (c : S) (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    facewiseProd (c • A) B = c • facewiseProd A B := by
  funext i j k; simp [facewiseProd_apply, smul_mul_assoc, Finset.smul_sum]
/-- Scalar-right compatibility of `facewiseProd`. -/
theorem facewiseProd_smul_right [DistribSMul S R] [SMulCommClass S R R]
    (c : S) (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    facewiseProd A (c • B) = c • facewiseProd A B := by
  funext i j k; simp [facewiseProd_apply, mul_smul_comm, Finset.smul_sum]

end Semiring

section Ring

variable [Ring R]

@[simp] theorem facewiseProd_neg_left (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    facewiseProd (-A) B = -facewiseProd A B := by refine eq_of_frontalSlice_eq fun _ ↦ ?_; simp
@[simp] theorem facewiseProd_neg_right (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    facewiseProd A (-B) = -facewiseProd A B := by refine eq_of_frontalSlice_eq fun _ ↦ ?_; simp
/-- Left subtraction compatibility of `facewiseProd`. -/
theorem facewiseProd_sub_left (A₁ A₂ : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    facewiseProd (A₁ - A₂) B = facewiseProd A₁ B - facewiseProd A₂ B := by
  refine eq_of_frontalSlice_eq fun _ ↦ ?_; simp [Matrix.sub_mul]
/-- Right subtraction compatibility of `facewiseProd`. -/
theorem facewiseProd_sub_right (A : Tensor3 n₁ m n₃ R) (B₁ B₂ : Tensor3 m n₂ n₃ R) :
    facewiseProd A (B₁ - B₂) = facewiseProd A B₁ - facewiseProd A B₂ := by
  refine eq_of_frontalSlice_eq fun _ ↦ ?_; simp [Matrix.mul_sub]

end Ring

/-- Facewise conjugate transpose applying `Matrix.conjTranspose` to every frontal slice. -/
def facewiseConjTranspose [Star R] (A : Tensor3 n₁ n₂ n₃ R) : Tensor3 n₂ n₁ n₃ R :=
  ofFrontalSlices fun k ↦ (frontalSlice A k)ᴴ
theorem facewiseConjTranspose_def [Star R] (A : Tensor3 n₁ n₂ n₃ R) :
    facewiseConjTranspose A = ofFrontalSlices fun k ↦ (frontalSlice A k)ᴴ := by rfl
@[simp, grind =] theorem frontalSlice_facewiseConjTranspose [Star R]
    (A : Tensor3 n₁ n₂ n₃ R) (k : Fin n₃) :
    frontalSlice (facewiseConjTranspose A) k = (frontalSlice A k)ᴴ := by
  simp [facewiseConjTranspose_def]
/-- Entrywise expansion of `facewiseConjTranspose`. -/
@[simp, grind =] theorem facewiseConjTranspose_apply [Star R] (A : Tensor3 n₁ n₂ n₃ R)
    (j : Fin n₂) (i : Fin n₁) (k : Fin n₃) :
    facewiseConjTranspose A j i k = star (A i j k) := by
  simp [facewiseConjTranspose_def]
@[simp] theorem facewiseConjTranspose_facewiseConjTranspose [InvolutiveStar R]
    (A : Tensor3 n₁ n₂ n₃ R) : facewiseConjTranspose (facewiseConjTranspose A) = A := by
  refine eq_of_frontalSlice_eq fun _ ↦ ?_; simp

/-- Facewise conjugate transpose reverses facewise products: `(A △ B)ᴴ = Bᴴ △ Aᴴ`. -/
theorem facewiseConjTranspose_facewiseProd [Semiring R] [StarRing R]
    (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    facewiseConjTranspose (facewiseProd A B) =
      facewiseProd (facewiseConjTranspose B) (facewiseConjTranspose A) := by
  refine eq_of_frontalSlice_eq fun _ ↦ ?_; simp [conjTranspose_mul]

end Facewise

section StarMProd

variable {n₁ m n₂ n₃ : ℕ} {R : Type*} [CommRing R]

/-- The `⋆_M`-product `((A ×₃ M) △ (B ×₃ M)) ×₃ M⁻¹` of compatibly-sized order-`3` tensors. -/
noncomputable def starMProd (M : Matrix (Fin n₃) (Fin n₃) R) (A : Tensor3 n₁ m n₃ R)
    (B : Tensor3 m n₂ n₃ R) : Tensor3 n₁ n₂ n₃ R :=
  mode3Prod (facewiseProd (mode3Prod A M) (mode3Prod B M)) M⁻¹
theorem starMProd_def (M : Matrix (Fin n₃) (Fin n₃) R) (A : Tensor3 n₁ m n₃ R)
    (B : Tensor3 m n₂ n₃ R) :
    starMProd M A B = mode3Prod (facewiseProd (mode3Prod A M) (mode3Prod B M)) M⁻¹ := by rfl

/-- When `M` has unit determinant, transforming `A ⋆_M B` by `M` recovers `(A ×₃ M) △ (B ×₃ M)`. -/
theorem mode3Prod_starMProd_of_isUnit {M : Matrix (Fin n₃) (Fin n₃) R} (hM : IsUnit M.det)
    (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    mode3Prod (starMProd M A B) M = facewiseProd (mode3Prod A M) (mode3Prod B M) := by
  rw [starMProd_def, mode3Prod_mode3Prod, Matrix.mul_nonsing_inv M hM, mode3Prod_one]

/-- For `M ∈ GL_{n₃}(R)`, transforming `starMProd M.1 A B` by `M.1` recovers
`(A ×₃ M.1) △ (B ×₃ M.1)`. -/
theorem mode3Prod_starMProd_generalLinearGroup (M : Matrix.GeneralLinearGroup (Fin n₃) R)
    (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    mode3Prod (starMProd M.1 A B) M.1 = facewiseProd (mode3Prod A M.1) (mode3Prod B M.1) :=
  mode3Prod_starMProd_of_isUnit ((Matrix.isUnit_iff_isUnit_det M.1).mp M.isUnit) A B

/-- Tube-wise matrix-mimetic presentation of the `⋆_M`-product. -/
theorem tubeFiber_starMProd (M : Matrix (Fin n₃) (Fin n₃) R)
    (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) (i : Fin n₁) (j : Fin n₂) :
    tubeFiber (starMProd M A B) i j =
      ∑ l : Fin m, starMProd M (tubeFiber A i l) (tubeFiber B l j) := by
  rw [starMProd_def, tubeFiber_mode3Prod, tubeFiber_facewiseProd, mode3Prod_sum_left]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [starMProd_def, tubeFiber_mode3Prod, tubeFiber_mode3Prod]

end StarMProd

/-! ### 2. Stiefel Matrices, Row/Column Subblocks, and Mode-3 Orthogonal Splitting -/

section StiefelAndSubblocks

/-- The Stiefel set `St_{n₃, p}(R) = {X ∈ R^{n₃ × p} | Xᴴ * X = I_p}`, defined as the set of
`n₃ × p` matrices satisfying `Matrix.IsUnitaryCols`. -/
def stiefelSet (n₃ p : ℕ) (R : Type*) [Semiring R] [StarRing R] : Set (Matrix (Fin n₃) (Fin p) R) :=
  {X | X.IsUnitaryCols}
theorem stiefelSet_def (n₃ p : ℕ) (R : Type*) [Semiring R] [StarRing R] :
    stiefelSet n₃ p R = {X | X.IsUnitaryCols} := by rfl
/-- Membership in `stiefelSet n₃ p R` coincides with `Matrix.IsUnitaryCols`. -/
theorem mem_stiefelSet_iff_isUnitaryCols {n₃ p : ℕ} {R : Type*} [Semiring R] [StarRing R]
    {X : Matrix (Fin n₃) (Fin p) R} : X ∈ stiefelSet n₃ p R ↔ X.IsUnitaryCols := by rfl
@[simp, grind =] theorem mem_stiefelSet_iff {n₃ p : ℕ} {R : Type*} [Semiring R] [StarRing R]
    {X : Matrix (Fin n₃) (Fin p) R} : X ∈ stiefelSet n₃ p R ↔ Xᴴ * X = 1 :=
  Matrix.isUnitaryCols_iff

section SubblockDefs

variable {n₁ n₂ n₃ m n p : ℕ} {R : Type*}

/-- First `p` columns `U(:, 1:p)` of an `m × n` matrix `U` for `p ≤ n`. -/
def takeColsMat (U : Matrix (Fin m) (Fin n) R) (hp : p ≤ n) : Matrix (Fin m) (Fin p) R :=
  Matrix.of fun i j ↦ U i (Fin.castLE hp j)
theorem takeColsMat_def (U : Matrix (Fin m) (Fin n) R) (hp : p ≤ n) :
    takeColsMat U hp = Matrix.of fun i j ↦ U i (Fin.castLE hp j) := by rfl
@[simp, grind =] theorem takeColsMat_apply (U : Matrix (Fin m) (Fin n) R) (hp : p ≤ n)
    (i : Fin m) (j : Fin p) : takeColsMat U hp i j = U i (Fin.castLE hp j) := by rfl

/-- First `p` rows `M_{1:p, :}` of an `m × n` matrix `M` for `p ≤ m`. -/
def firstRowsMat (M : Matrix (Fin m) (Fin n) R) (hp : p ≤ m) : Matrix (Fin p) (Fin n) R :=
  Matrix.of fun i j ↦ M (Fin.castLE hp i) j
theorem firstRowsMat_def (M : Matrix (Fin m) (Fin n) R) (hp : p ≤ m) :
    firstRowsMat M hp = Matrix.of fun i j ↦ M (Fin.castLE hp i) j := by rfl
@[simp, grind =] theorem firstRowsMat_apply (M : Matrix (Fin m) (Fin n) R) (hp : p ≤ m)
    (i : Fin p) (j : Fin n) : firstRowsMat M hp i j = M (Fin.castLE hp i) j := by rfl

/-- Remaining `m - p` rows `M_{p+1:m, :}` of an `m × n` matrix `M` for `p ≤ m`. -/
def lastRowsMat (M : Matrix (Fin m) (Fin n) R) (hp : p ≤ m) : Matrix (Fin (m - p)) (Fin n) R :=
  Matrix.of fun i j ↦ M ⟨p + i.1, by omega⟩ j
theorem lastRowsMat_def (M : Matrix (Fin m) (Fin n) R) (hp : p ≤ m) :
    lastRowsMat M hp = Matrix.of fun i j ↦ M ⟨p + i.1, by omega⟩ j := by rfl
@[simp, grind =] theorem lastRowsMat_apply (M : Matrix (Fin m) (Fin n) R) (hp : p ≤ m)
    (i : Fin (m - p)) (j : Fin n) : lastRowsMat M hp i j = M ⟨p + i.1, by omega⟩ j := by rfl

@[simp] theorem conjTranspose_firstRowsMat [Star R] (M : Matrix (Fin m) (Fin n) R) (hp : p ≤ m) :
    (firstRowsMat M hp)ᴴ = takeColsMat Mᴴ hp := by rfl

/-- Frontal slices of `mode3Prod A (firstRowsMat M hp)` agree with the first `p` frontal slices of
`mode3Prod A M`. -/
@[simp] theorem frontalSlice_mode3Prod_firstRowsMat [Semiring R]
    (A : Tensor3 n₁ n₂ n₃ R) (M : Matrix (Fin n₃) (Fin n₃) R) (hp : p ≤ n₃) (i : Fin p) :
    frontalSlice (mode3Prod A (firstRowsMat M hp)) i =
      frontalSlice (mode3Prod A M) (Fin.castLE hp i) := by
  ext a b; simp [mode3Prod_apply]

/-- Frontal slices of `mode3Prod A (lastRowsMat M hp)` agree with the last `n₃ - p` frontal slices
of `mode3Prod A M`. -/
@[simp] theorem frontalSlice_mode3Prod_lastRowsMat [Semiring R]
    (A : Tensor3 n₁ n₂ n₃ R) (M : Matrix (Fin n₃) (Fin n₃) R) (hp : p ≤ n₃)
    (i : Fin (n₃ - p)) :
    frontalSlice (mode3Prod A (lastRowsMat M hp)) i =
      frontalSlice (mode3Prod A M) ⟨p + i.1, by omega⟩ := by
  ext a b; simp [mode3Prod_apply]

end SubblockDefs

section StiefelRCLike

variable {n₁ n₂ n₃ m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Any `n₃ × p` Stiefel matrix over `𝕜` satisfies `p ≤ n₃`. -/
theorem le_of_mem_stiefelSet {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) : p ≤ n₃ := by
  have hinj : Function.Injective Q.mulVecLin :=
    Function.LeftInverse.injective fun x ↦ by
      change Qᴴ.mulVec (Q.mulVec x) = x
      rw [Matrix.mulVec_mulVec, mem_stiefelSet_iff.mp hQ, Matrix.one_mulVec]
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- Extracting the first `p ≤ n` columns of an `m × n` Stiefel matrix yields an `m × p` Stiefel
matrix. -/
theorem takeColsMat_mem_stiefelSet {U : Matrix (Fin m) (Fin n) 𝕜}
    (hU : U ∈ stiefelSet m n 𝕜) (hp : p ≤ n) : takeColsMat U hp ∈ stiefelSet m p 𝕜 := by
  rw [mem_stiefelSet_iff]; ext j₁ j₂
  have h1 := congrArg (fun X ↦ X (Fin.castLE hp j₁) (Fin.castLE hp j₂)) (mem_stiefelSet_iff.mp hU)
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using h1

/-- `stiefelSet n₃ p 𝕜` is nonempty if and only if `p ≤ n₃`. -/
theorem stiefelSet_nonempty_iff : (stiefelSet n₃ p 𝕜).Nonempty ↔ p ≤ n₃ := by
  refine ⟨fun ⟨Q, hQ⟩ ↦ le_of_mem_stiefelSet hQ, fun hp ↦ ?_⟩
  have hI : (1 : Matrix (Fin n₃) (Fin n₃) 𝕜) ∈ stiefelSet n₃ n₃ 𝕜 := by simp [mem_stiefelSet_iff]
  exact ⟨takeColsMat 1 hp, takeColsMat_mem_stiefelSet hI hp⟩

/-- A square Stiefel matrix `M ∈ St_{n₃, n₃}(𝕜)` is two-sided unitary: `M * Mᴴ = 1`. -/
theorem mul_conjTranspose_self_of_mem_stiefelSet_self {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) : M * Mᴴ = 1 :=
  mul_eq_one_comm.mp (mem_stiefelSet_iff.mp hM)

/-- Square Stiefel matrices `stiefelSet n₃ n₃ 𝕜` coincide with `Matrix.unitaryGroup (Fin n₃) 𝕜`. -/
theorem mem_stiefelSet_self_iff_mem_unitaryGroup {M : Matrix (Fin n₃) (Fin n₃) 𝕜} :
    M ∈ stiefelSet n₃ n₃ 𝕜 ↔ M ∈ Matrix.unitaryGroup (Fin n₃) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, mem_stiefelSet_iff]

/-- For a square Stiefel matrix `M ∈ St_{n₃, n₃}(𝕜)`, its matrix inverse equals `Mᴴ`. -/
theorem inv_eq_conjTranspose_of_mem_stiefelSet_self {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) : M⁻¹ = Mᴴ :=
  Matrix.inv_eq_left_inv (mem_stiefelSet_iff.mp hM)

/-- Every square Stiefel matrix `M ∈ St_{n₃, n₃}(𝕜)` has unit determinant. -/
theorem isUnit_det_of_mem_stiefelSet_self {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) : IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp
    (IsUnit.of_mul_eq_one Mᴴ (mul_conjTranspose_self_of_mem_stiefelSet_self hM))

/-- For `M ∈ St_{n₃, n₃}(𝕜)` and `p ≤ n₃`, `(firstRowsMat M hp)ᴴ` belongs to `St_{n₃, p}(𝕜)`. -/
theorem conjTranspose_firstRowsMat_mem_stiefelSet {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) (hp : p ≤ n₃) : (firstRowsMat M hp)ᴴ ∈ stiefelSet n₃ p 𝕜 := by
  have hMH : Mᴴ ∈ stiefelSet n₃ n₃ 𝕜 := by
    rw [mem_stiefelSet_iff, conjTranspose_conjTranspose]
    exact mul_conjTranspose_self_of_mem_stiefelSet_self hM
  exact takeColsMat_mem_stiefelSet hMH hp

/-- For `M ∈ St_{n₃, n₃}(𝕜)` and `p ≤ n₃`, `(lastRowsMat M hp)ᴴ ∈ St_{n₃, n₃ - p}(𝕜)`. -/
theorem conjTranspose_lastRowsMat_mem_stiefelSet {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) (hp : p ≤ n₃) :
    (lastRowsMat M hp)ᴴ ∈ stiefelSet n₃ (n₃ - p) 𝕜 := by
  rw [mem_stiefelSet_iff, conjTranspose_conjTranspose]; ext i₁ i₂
  have h1 := congrArg (fun X ↦ X ⟨p + i₁.1, by omega⟩ ⟨p + i₂.1, by omega⟩)
    (mul_conjTranspose_self_of_mem_stiefelSet_self hM)
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h1

/-- Orthogonal row blocks satisfy `firstRowsMat M hp * (lastRowsMat M hp)ᴴ = 0`. -/
theorem firstRowsMat_mul_conjTranspose_lastRowsMat {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) (hp : p ≤ n₃) :
    firstRowsMat M hp * (lastRowsMat M hp)ᴴ = 0 := by
  ext i₁ i₂
  have h1 := congrArg (fun X ↦ X (Fin.castLE hp i₁) ⟨p + i₂.1, by omega⟩)
    (mul_conjTranspose_self_of_mem_stiefelSet_self hM)
  have hne : (Fin.castLE hp i₁ : Fin n₃) ≠ ⟨p + i₂.1, by omega⟩ := by simp [Fin.ext_iff]; omega
  simpa [Matrix.mul_apply, hne] using h1

/-- Orthogonal row blocks satisfy `lastRowsMat M hp * (firstRowsMat M hp)ᴴ = 0`. -/
theorem lastRowsMat_mul_conjTranspose_firstRowsMat {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) (hp : p ≤ n₃) :
    lastRowsMat M hp * (firstRowsMat M hp)ᴴ = 0 := by
  apply conjTranspose_injective
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero]
  exact firstRowsMat_mul_conjTranspose_lastRowsMat hM hp

/-- Complete orthogonal resolution of the identity from `firstRowsMat` and `lastRowsMat`. -/
theorem conjTranspose_firstRowsMat_mul_add_conjTranspose_lastRowsMat_mul
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : M ∈ stiefelSet n₃ n₃ 𝕜) (hp : p ≤ n₃) :
    (firstRowsMat M hp)ᴴ * firstRowsMat M hp +
      (lastRowsMat M hp)ᴴ * lastRowsMat M hp = 1 := by
  let e : Fin p ⊕ Fin (n₃ - p) ≃ Fin n₃ :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hp))
  have hinl (i : Fin p) : e (Sum.inl i) = Fin.castLE hp i := by ext; simp [e]
  have hinr (i : Fin (n₃ - p)) : e (Sum.inr i) = ⟨p + i.1, by omega⟩ := by ext; simp [e]
  ext j₁ j₂
  have hsplit : ∑ k : Fin n₃, star (M k j₁) * M k j₂ =
      (∑ i : Fin p, star (M (Fin.castLE hp i) j₁) * M (Fin.castLE hp i) j₂) +
        ∑ i : Fin (n₃ - p), star (M ⟨p + i.1, by omega⟩ j₁) * M ⟨p + i.1, by omega⟩ j₂ := by
    rw [← e.sum_comp, Fintype.sum_sum_type]; simp [hinl, hinr]
  have h1 := congrArg (fun X ↦ X j₁ j₂) (mem_stiefelSet_iff.mp hM)
  rw [Matrix.mul_apply] at h1
  simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, firstRowsMat_apply,
    lastRowsMat_apply]
  exact hsplit.symm.trans h1

/-- Mode-`3` multiplication by a Stiefel matrix `Q ∈ St_{n₃, p}(𝕜)` is a Frobenius isometry. -/
theorem tensorFrobNorm_mode3Prod_of_mem_stiefelSet {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) (B : Tensor3 n₁ n₂ p 𝕜) :
    tensorFrobNorm (mode3Prod B Q) = tensorFrobNorm B := by
  refine (sq_eq_sq₀ (tensorFrobNorm_nonneg _) (tensorFrobNorm_nonneg _)).mp ?_
  rw [← matrixFrobNorm_mode3Unfold (mode3Prod B Q), ← matrixFrobNorm_mode3Unfold B,
    mode3Unfold_mode3Prod, matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, conjTranspose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc (mode3Unfold B)ᴴ Qᴴ Q,
    mem_stiefelSet_iff.mp hQ, Matrix.mul_one]

/-- Projecting tubes onto `\mathrm{col}(Q)` via `Q * Qᴴ` has the same Frobenius norm as `×₃ Qᴴ`. -/
theorem tensorFrobNorm_mode3Prod_eq_of_proj {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    tensorFrobNorm (mode3Prod A (Q * Qᴴ)) = tensorFrobNorm (mode3Prod A Qᴴ) := by
  rw [← mode3Prod_mode3Prod, tensorFrobNorm_mode3Prod_of_mem_stiefelSet hQ]

/-- **Pythagorean mode-`3` orthogonal splitting**:
`‖A‖_F ^ 2 = ‖A ×₃ Qᴴ‖_F ^ 2 + ‖A ×₃ (I_{n₃} - Q Qᴴ)‖_F ^ 2`. -/
theorem tensorFrobNorm_sq_eq_proj_add_orth {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    tensorFrobNorm A ^ 2 =
      tensorFrobNorm (mode3Prod A Qᴴ) ^ 2 + tensorFrobNorm (mode3Prod A (1 - Q * Qᴴ)) ^ 2 := by
  let P : Matrix (Fin n₃) (Fin n₃) 𝕜 := Q * Qᴴ
  let X : Matrix (Fin n₃) (Fin (n₁ * n₂)) 𝕜 := mode3Unfold A
  have hPH : Pᴴ = P := by simp [P, conjTranspose_mul]
  have hPP : P * P = P := by
    dsimp [P]
    rw [Matrix.mul_assoc Q Qᴴ (Q * Qᴴ), ← Matrix.mul_assoc Qᴴ Q Qᴴ,
      mem_stiefelSet_iff.mp hQ, Matrix.one_mul]
  have h1P : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, hPH, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hPP]; abel
  rw [← tensorFrobNorm_mode3Prod_eq_of_proj hQ A, ← matrixFrobNorm_mode3Unfold A,
    ← matrixFrobNorm_mode3Unfold (mode3Prod A P),
    ← matrixFrobNorm_mode3Unfold (mode3Prod A (1 - P)),
    mode3Unfold_mode3Prod, mode3Unfold_mode3Prod,
    matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
  change RCLike.re (Xᴴ * X).trace =
    RCLike.re ((P * X)ᴴ * (P * X)).trace + RCLike.re (((1 - P) * X)ᴴ * ((1 - P) * X)).trace
  have htrP : ((P * X)ᴴ * (P * X)).trace = (Xᴴ * P * X).trace := by
    rw [conjTranspose_mul, hPH, ← Matrix.mul_assoc, Matrix.mul_assoc Xᴴ P P, hPP]
  have htr1P : (((1 - P) * X)ᴴ * ((1 - P) * X)).trace = (Xᴴ * (1 - P) * X).trace := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Xᴴ (1 - P)ᴴ (1 - P), h1P]
  have hsum : Xᴴ * P * X + Xᴴ * (1 - P) * X = Xᴴ * X := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]; abel
  rw [htrP, htr1P, ← map_add RCLike.re, ← trace_add, hsum]

/-- Squared error decomposition when `B ×₃ (I_{n₃} - Q Qᴴ) = 0`. -/
theorem tensorFrobNorm_sub_sq_of_mode3Prod_orth_eq_zero {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) {B : Tensor3 n₁ n₂ n₃ 𝕜}
    (hB : mode3Prod B (1 - Q * Qᴴ) = 0) :
    tensorFrobNorm (A - B) ^ 2 =
      tensorFrobNorm (mode3Prod A Qᴴ - mode3Prod B Qᴴ) ^ 2 +
        tensorFrobNorm (mode3Prod A (1 - Q * Qᴴ)) ^ 2 := by
  rw [tensorFrobNorm_sq_eq_proj_add_orth hQ (A - B), mode3Prod_sub_left, mode3Prod_sub_left,
    hB, sub_zero]

end StiefelRCLike

end StiefelAndSubblocks

/-! ### 3. Projected `⋆_{Q^H}'`-Product, Identity, Conjugate Transpose, and Unitarity -/

section ProjectedAlgebra

variable {n₁ m n₂ n₃ p : ℕ} {R : Type*}

section ProjIdentityDef

variable [Semiring R]

/-- The `⋆_{Q^H}'`-identity tensor. -/
def projIdentity (Q : Matrix (Fin n₃) (Fin p) R) (m : ℕ) : Tensor3 m m n₃ R :=
  mode3Prod (ofFrontalSlices fun _ : Fin p ↦ (1 : Matrix (Fin m) (Fin m) R)) Q
theorem projIdentity_def (Q : Matrix (Fin n₃) (Fin p) R) (m : ℕ) :
    projIdentity Q m =
      mode3Prod (ofFrontalSlices fun _ : Fin p ↦ (1 : Matrix (Fin m) (Fin m) R)) Q := by rfl

end ProjIdentityDef

section Semiring

variable [Semiring R] [StarRing R]

/-- The projected `⋆_{Q^H}'`-product `((A ×₃ Qᴴ) △ (B ×₃ Qᴴ)) ×₃ Q`. -/
def projProd (Q : Matrix (Fin n₃) (Fin p) R) (A : Tensor3 n₁ m n₃ R)
    (B : Tensor3 m n₂ n₃ R) : Tensor3 n₁ n₂ n₃ R :=
  mode3Prod (facewiseProd (mode3Prod A Qᴴ) (mode3Prod B Qᴴ)) Q
theorem projProd_def (Q : Matrix (Fin n₃) (Fin p) R) (A : Tensor3 n₁ m n₃ R)
    (B : Tensor3 m n₂ n₃ R) :
    projProd Q A B = mode3Prod (facewiseProd (mode3Prod A Qᴴ) (mode3Prod B Qᴴ)) Q := by rfl

/-- Applying `Qᴴ` followed by `Q` along mode `3` projects tubes via `Q * Qᴴ`. -/
theorem mode3Prod_conjTranspose_mode3Prod (A : Tensor3 n₁ n₂ n₃ R)
    (Q : Matrix (Fin n₃) (Fin p) R) :
    mode3Prod (mode3Prod A Qᴴ) Q = mode3Prod A (Q * Qᴴ) := mode3Prod_mode3Prod A Qᴴ Q

/-- Transforming `projProd Q A B` by `Qᴴ` recovers `(A ×₃ Qᴴ) △ (B ×₃ Qᴴ)` for `Q ∈ St_{n₃, p}`. -/
theorem mode3Prod_projProd_conjTranspose {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    mode3Prod (projProd Q A B) Qᴴ = facewiseProd (mode3Prod A Qᴴ) (mode3Prod B Qᴴ) := by
  rw [projProd_def, mode3Prod_mode3Prod, mem_stiefelSet_iff.mp hQ, mode3Prod_one]

/-- For `Q ∈ St_{n₃, p}(R)`, `projProd Q A B` is invariant under mode-`3` projection `Q * Qᴴ`. -/
theorem mode3Prod_projProd_proj {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    mode3Prod (projProd Q A B) (Q * Qᴴ) = projProd Q A B := by
  rw [← mode3Prod_mode3Prod, mode3Prod_projProd_conjTranspose hQ, ← projProd_def]

/-- Tube-wise presentation of `projProd`. -/
theorem tubeFiber_projProd (Q : Matrix (Fin n₃) (Fin p) R)
    (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) (i : Fin n₁) (j : Fin n₂) :
    tubeFiber (projProd Q A B) i j =
      ∑ l : Fin m, projProd Q (tubeFiber A i l) (tubeFiber B l j) := by
  rw [projProd_def, tubeFiber_mode3Prod, tubeFiber_facewiseProd, mode3Prod_sum_left]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [projProd_def, tubeFiber_mode3Prod, tubeFiber_mode3Prod]

@[simp] theorem projProd_zero_left (Q : Matrix (Fin n₃) (Fin p) R) (B : Tensor3 m n₂ n₃ R) :
    projProd Q (0 : Tensor3 n₁ m n₃ R) B = 0 := by
  rw [projProd_def, mode3Prod_zero_left, facewiseProd_zero_left, mode3Prod_zero_left]
@[simp] theorem projProd_zero_right (Q : Matrix (Fin n₃) (Fin p) R) (A : Tensor3 n₁ m n₃ R) :
    projProd Q A (0 : Tensor3 m n₂ n₃ R) = 0 := by
  rw [projProd_def, mode3Prod_zero_left, facewiseProd_zero_right, mode3Prod_zero_left]
/-- Left additivity of `projProd`. -/
theorem projProd_add_left (Q : Matrix (Fin n₃) (Fin p) R)
    (A₁ A₂ : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    projProd Q (A₁ + A₂) B = projProd Q A₁ B + projProd Q A₂ B := by
  rw [projProd_def, mode3Prod_add_left, facewiseProd_add_left, mode3Prod_add_left,
    ← projProd_def, ← projProd_def]
/-- Right additivity of `projProd`. -/
theorem projProd_add_right (Q : Matrix (Fin n₃) (Fin p) R)
    (A : Tensor3 n₁ m n₃ R) (B₁ B₂ : Tensor3 m n₂ n₃ R) :
    projProd Q A (B₁ + B₂) = projProd Q A B₁ + projProd Q A B₂ := by
  rw [projProd_def, mode3Prod_add_left, facewiseProd_add_right, mode3Prod_add_left,
    ← projProd_def, ← projProd_def]
/-- Scalar-left compatibility of `projProd`. -/
theorem projProd_smul_left {S : Type*} [DistribSMul S R] [SMulCommClass S R R]
    [IsScalarTower S R R] (Q : Matrix (Fin n₃) (Fin p) R) (c : S)
    (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    projProd Q (c • A) B = c • projProd Q A B := by
  rw [projProd_def, mode3Prod_smul_left, facewiseProd_smul_left, mode3Prod_smul_left,
    ← projProd_def]
/-- Scalar-right compatibility of `projProd`. -/
theorem projProd_smul_right {S : Type*} [DistribSMul S R] [SMulCommClass S R R]
    (Q : Matrix (Fin n₃) (Fin p) R) (c : S)
    (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    projProd Q A (c • B) = c • projProd Q A B := by
  rw [projProd_def, mode3Prod_smul_left, facewiseProd_smul_right, mode3Prod_smul_left,
    ← projProd_def]

/-- For `Q ∈ St_{n₃, p}(R)`, each frontal slice of `projIdentity Q m ×₃ Qᴴ` is `I_m`. -/
theorem frontalSlice_mode3Prod_projIdentity {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (m : ℕ) (k : Fin p) :
    frontalSlice (mode3Prod (projIdentity Q m) Qᴴ) k = 1 := by
  rw [projIdentity_def, mode3Prod_mode3Prod, mem_stiefelSet_iff.mp hQ, mode3Prod_one,
    frontalSlice_ofFrontalSlices]

/-- Right multiplication by `projIdentity Q n₂` under `projProd Q` projects `A` via `Q * Qᴴ`. -/
theorem projProd_projIdentity_right {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (A : Tensor3 n₁ n₂ n₃ R) :
    projProd Q A (projIdentity Q n₂) = mode3Prod A (Q * Qᴴ) := by
  have hface : facewiseProd (mode3Prod A Qᴴ) (mode3Prod (projIdentity Q n₂) Qᴴ) =
      mode3Prod A Qᴴ := by
    refine eq_of_frontalSlice_eq fun k ↦ ?_
    rw [frontalSlice_facewiseProd, frontalSlice_mode3Prod_projIdentity hQ n₂ k, Matrix.mul_one]
  rw [projProd_def, hface, mode3Prod_conjTranspose_mode3Prod]

/-- Left multiplication by `projIdentity Q n₁` under `projProd Q` projects `A` via `Q * Qᴴ`. -/
theorem projProd_projIdentity_left {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (A : Tensor3 n₁ n₂ n₃ R) :
    projProd Q (projIdentity Q n₁) A = mode3Prod A (Q * Qᴴ) := by
  have hface : facewiseProd (mode3Prod (projIdentity Q n₁) Qᴴ) (mode3Prod A Qᴴ) =
      mode3Prod A Qᴴ := by
    refine eq_of_frontalSlice_eq fun k ↦ ?_
    rw [frontalSlice_facewiseProd, frontalSlice_mode3Prod_projIdentity hQ n₁ k, Matrix.one_mul]
  rw [projProd_def, hface, mode3Prod_conjTranspose_mode3Prod]

/-- The `⋆_{Q^H}'`-conjugate transpose `(facewiseConjTranspose (A ×₃ Qᴴ)) ×₃ Q`. -/
def projConjTranspose (Q : Matrix (Fin n₃) (Fin p) R) (A : Tensor3 n₁ n₂ n₃ R) :
    Tensor3 n₂ n₁ n₃ R :=
  mode3Prod (facewiseConjTranspose (mode3Prod A Qᴴ)) Q
theorem projConjTranspose_def (Q : Matrix (Fin n₃) (Fin p) R) (A : Tensor3 n₁ n₂ n₃ R) :
    projConjTranspose Q A = mode3Prod (facewiseConjTranspose (mode3Prod A Qᴴ)) Q := by rfl

/-- Transform-domain frontal slices of `projConjTranspose Q A` are matrix conjugate transposes. -/
theorem frontalSlice_mode3Prod_projConjTranspose {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (A : Tensor3 n₁ n₂ n₃ R) (k : Fin p) :
    frontalSlice (mode3Prod (projConjTranspose Q A) Qᴴ) k =
      (frontalSlice (mode3Prod A Qᴴ) k)ᴴ := by
  rw [projConjTranspose_def, mode3Prod_mode3Prod, mem_stiefelSet_iff.mp hQ, mode3Prod_one,
    frontalSlice_facewiseConjTranspose]

/-- Applying `projConjTranspose Q` twice projects `A` onto `\mathrm{col}(Q)` via `Q * Qᴴ`. -/
theorem projConjTranspose_projConjTranspose {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (A : Tensor3 n₁ n₂ n₃ R) :
    projConjTranspose Q (projConjTranspose Q A) = mode3Prod A (Q * Qᴴ) := by
  rw [projConjTranspose_def, projConjTranspose_def, mode3Prod_mode3Prod,
    mem_stiefelSet_iff.mp hQ, mode3Prod_one, facewiseConjTranspose_facewiseConjTranspose,
    mode3Prod_conjTranspose_mode3Prod]

/-- For `Q ∈ St_{n₃, p}(R)`, `projIdentity Q m` is self-adjoint under `projConjTranspose Q`. -/
theorem projConjTranspose_projIdentity {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (m : ℕ) :
    projConjTranspose Q (projIdentity Q m) = projIdentity Q m := by
  rw [projConjTranspose_def, projIdentity_def]; congr 1; refine eq_of_frontalSlice_eq fun k ↦ ?_
  rw [frontalSlice_facewiseConjTranspose, ← projIdentity_def,
    frontalSlice_mode3Prod_projIdentity hQ m k, conjTranspose_one, frontalSlice_ofFrontalSlices]

/-- A square-face tensor `U` is `⋆_{Q^H}'`-unitary if `U^H ⋆_{Q^H}' U = U ⋆_{Q^H}' U^H = I`. -/
def IsProjUnitary (Q : Matrix (Fin n₃) (Fin p) R) (U : Tensor3 m m n₃ R) : Prop :=
  projProd Q (projConjTranspose Q U) U = projIdentity Q m ∧
    projProd Q U (projConjTranspose Q U) = projIdentity Q m
theorem isProjUnitary_def (Q : Matrix (Fin n₃) (Fin p) R) (U : Tensor3 m m n₃ R) :
    IsProjUnitary Q U =
      (projProd Q (projConjTranspose Q U) U = projIdentity Q m ∧
        projProd Q U (projConjTranspose Q U) = projIdentity Q m) := by rfl
@[simp, grind =] theorem isProjUnitary_iff {Q : Matrix (Fin n₃) (Fin p) R}
    {U : Tensor3 m m n₃ R} : IsProjUnitary Q U ↔
      projProd Q (projConjTranspose Q U) U = projIdentity Q m ∧
        projProd Q U (projConjTranspose Q U) = projIdentity Q m := by rfl

/-- Transform-domain frontal-slice characterization of `IsProjUnitary`. -/
theorem isProjUnitary_iff_frontalSlice {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) {U : Tensor3 m m n₃ R} :
    IsProjUnitary Q U ↔ ∀ k : Fin p,
      (frontalSlice (mode3Prod U Qᴴ) k)ᴴ * frontalSlice (mode3Prod U Qᴴ) k = 1 ∧
        frontalSlice (mode3Prod U Qᴴ) k * (frontalSlice (mode3Prod U Qᴴ) k)ᴴ = 1 := by
  have hinj : ∀ {X Y : Tensor3 m m p R}, mode3Prod X Q = mode3Prod Y Q ↔ X = Y := fun {X Y} ↦
    ⟨fun h ↦ by
      have h' := congrArg (fun Z ↦ mode3Prod Z Qᴴ) h
      simpa [mode3Prod_mode3Prod, mem_stiefelSet_iff.mp hQ] using h', fun h ↦ h ▸ rfl⟩
  have hUH : mode3Prod (projConjTranspose Q U) Qᴴ = facewiseConjTranspose (mode3Prod U Qᴴ) := by
    rw [projConjTranspose_def, mode3Prod_mode3Prod, mem_stiefelSet_iff.mp hQ, mode3Prod_one]
  rw [isProjUnitary_iff, projProd_def, projProd_def, hUH, projIdentity_def, hinj, hinj]
  refine ⟨fun ⟨h1, h2⟩ k ↦ ⟨by simpa using congrArg (fun Z ↦ frontalSlice Z k) h1,
    by simpa using congrArg (fun Z ↦ frontalSlice Z k) h2⟩,
    fun h ↦ ⟨eq_of_frontalSlice_eq fun k ↦ by simpa using (h k).1,
      eq_of_frontalSlice_eq fun k ↦ by simpa using (h k).2⟩⟩

/-- For `Q ∈ St_{n₃, p}(R)`, `projIdentity Q m` is `⋆_{Q^H}'`-unitary. -/
theorem isProjUnitary_projIdentity {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (m : ℕ) : IsProjUnitary Q (projIdentity Q m) := by
  rw [isProjUnitary_iff_frontalSlice hQ]; intro k
  rw [frontalSlice_mode3Prod_projIdentity hQ m k, conjTranspose_one, Matrix.mul_one]
  exact ⟨rfl, rfl⟩

end Semiring

section Ring

variable [Ring R] [StarRing R]

@[simp] theorem projProd_neg_left (Q : Matrix (Fin n₃) (Fin p) R)
    (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    projProd Q (-A) B = -projProd Q A B := by
  rw [projProd_def, mode3Prod_neg_left, facewiseProd_neg_left, mode3Prod_neg_left, ← projProd_def]
@[simp] theorem projProd_neg_right (Q : Matrix (Fin n₃) (Fin p) R)
    (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    projProd Q A (-B) = -projProd Q A B := by
  rw [projProd_def, mode3Prod_neg_left, facewiseProd_neg_right, mode3Prod_neg_left, ← projProd_def]
/-- Left subtraction compatibility of `projProd`. -/
theorem projProd_sub_left (Q : Matrix (Fin n₃) (Fin p) R)
    (A₁ A₂ : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    projProd Q (A₁ - A₂) B = projProd Q A₁ B - projProd Q A₂ B := by
  rw [sub_eq_add_neg, projProd_add_left, projProd_neg_left, ← sub_eq_add_neg]
/-- Right subtraction compatibility of `projProd`. -/
theorem projProd_sub_right (Q : Matrix (Fin n₃) (Fin p) R)
    (A : Tensor3 n₁ m n₃ R) (B₁ B₂ : Tensor3 m n₂ n₃ R) :
    projProd Q A (B₁ - B₂) = projProd Q A B₁ - projProd Q A B₂ := by
  rw [sub_eq_add_neg, projProd_add_right, projProd_neg_right, ← sub_eq_add_neg]

private lemma mode3Prod_orth_eq_zero_of_mode3Prod {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (C : Tensor3 n₁ n₂ p R) :
    mode3Prod (mode3Prod C Q) (1 - Q * Qᴴ) = 0 := by
  rw [mode3Prod_mode3Prod, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc Q Qᴴ Q,
    mem_stiefelSet_iff.mp hQ, Matrix.mul_one, sub_self, mode3Prod_zero_right]

/-- Nullspace annihilation in the transform domain. -/
theorem mode3Prod_orth_mode3Prod_conjTranspose_eq_zero {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (E : Tensor3 n₁ n₂ n₃ R) :
    mode3Prod (mode3Prod E (1 - Q * Qᴴ)) Qᴴ = 0 := by
  rw [mode3Prod_mode3Prod, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc Qᴴ Q Qᴴ,
    mem_stiefelSet_iff.mp hQ, Matrix.one_mul, sub_self, mode3Prod_zero_right]

/-- Any `projProd Q A B` vanishes under the orthogonal mode-`3` projector `1 - Q * Qᴴ`. -/
theorem mode3Prod_projProd_orth_eq_zero {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    mode3Prod (projProd Q A B) (1 - Q * Qᴴ) = 0 := mode3Prod_orth_eq_zero_of_mode3Prod hQ _
/-- `projIdentity Q m` vanishes under the orthogonal mode-`3` projector `1 - Q * Qᴴ`. -/
theorem mode3Prod_projIdentity_orth_eq_zero {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (m : ℕ) :
    mode3Prod (projIdentity Q m) (1 - Q * Qᴴ) = 0 := mode3Prod_orth_eq_zero_of_mode3Prod hQ _
/-- `projConjTranspose Q A` vanishes under the orthogonal mode-`3` projector `1 - Q * Qᴴ`. -/
theorem mode3Prod_projConjTranspose_orth_eq_zero {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (A : Tensor3 n₁ n₂ n₃ R) :
    mode3Prod (projConjTranspose Q A) (1 - Q * Qᴴ) = 0 := mode3Prod_orth_eq_zero_of_mode3Prod hQ _

/-- Adding `E ×₃ (I_{n₃} - Q Qᴴ)` on the right leaves `projProd Q` unchanged. -/
theorem projProd_add_mode3Prod_orth_right {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (A : Tensor3 n₁ m n₃ R) (B E : Tensor3 m n₂ n₃ R) :
    projProd Q A (B + mode3Prod E (1 - Q * Qᴴ)) = projProd Q A B := by
  rw [projProd_add_right, projProd_def Q A (mode3Prod E _),
    mode3Prod_orth_mode3Prod_conjTranspose_eq_zero hQ, facewiseProd_zero_right,
    mode3Prod_zero_left, add_zero]

/-- Adding `E ×₃ (I_{n₃} - Q Qᴴ)` leaves `projConjTranspose Q` unchanged. -/
theorem projConjTranspose_add_mode3Prod_orth {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (A E : Tensor3 n₁ n₂ n₃ R) :
    projConjTranspose Q (A + mode3Prod E (1 - Q * Qᴴ)) = projConjTranspose Q A := by
  rw [projConjTranspose_def, mode3Prod_add_left,
    mode3Prod_orth_mode3Prod_conjTranspose_eq_zero hQ, add_zero, ← projConjTranspose_def]

end Ring

/-- Explicit witness on `ℂ` (`p = 1, n₃ = 2`) where `Q ∈ St_{2, 1}(ℂ)` and `(A ×₃ Qᴴ) ×₃ Q ≠ A`. -/
theorem exists_mem_stiefelSet_and_mode3Prod_conjTranspose_mode3Prod_ne_self :
    ∃ (Q : Matrix (Fin 2) (Fin 1) ℂ) (A : Tensor3 2 2 2 ℂ),
      Q ∈ stiefelSet 2 1 ℂ ∧ mode3Prod (mode3Prod A Qᴴ) Q ≠ A := by
  have hp : 1 ≤ 2 := by decide
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ stiefelSet 2 2 ℂ := by simp [mem_stiefelSet_iff]
  let Q : Matrix (Fin 2) (Fin 1) ℂ := takeColsMat 1 hp
  let A : Tensor3 2 2 2 ℂ := fun _ _ k ↦ if k = 1 then 1 else 0
  refine ⟨Q, A, takeColsMat_mem_stiefelSet hI hp, fun hEq ↦ ?_⟩
  have hval := congrArg (fun X ↦ X 0 0 1) hEq
  rw [mode3Prod_conjTranspose_mode3Prod] at hval
  have hzero : mode3Prod A (Q * Qᴴ) 0 0 1 = 0 := by simp [Q, A, Matrix.mul_apply, Matrix.one_apply]
  have hone : A 0 0 1 = 1 := by simp [A]
  rw [hzero, hone] at hval; exact zero_ne_one hval

end ProjectedAlgebra

section FacewiseDiag

variable {n₁ n₂ n₃ p : ℕ} {R : Type*}

/-- An order-`3` tensor `D` is facewise diagonal if off-diagonal tube fibers vanish. -/
def IsFacewiseDiag [Zero R] (D : Tensor3 n₁ n₂ n₃ R) : Prop :=
  ∀ (i : Fin n₁) (j : Fin n₂), i.1 ≠ j.1 → tubeFiber D i j = 0
theorem isFacewiseDiag_def [Zero R] (D : Tensor3 n₁ n₂ n₃ R) :
    IsFacewiseDiag D = ∀ (i : Fin n₁) (j : Fin n₂), i.1 ≠ j.1 → tubeFiber D i j = 0 := by rfl
@[simp, grind =] theorem isFacewiseDiag_iff [Zero R] {D : Tensor3 n₁ n₂ n₃ R} :
    IsFacewiseDiag D ↔ ∀ (i : Fin n₁) (j : Fin n₂), i.1 ≠ j.1 → tubeFiber D i j = 0 := by rfl

/-- Off-diagonal entries of a facewise diagonal tensor vanish in every mode-`3` slice. -/
theorem IsFacewiseDiag.apply_eq_zero_of_ne [Zero R] {D : Tensor3 n₁ n₂ n₃ R}
    (hD : IsFacewiseDiag D) {i : Fin n₁} {j : Fin n₂} (hij : i.1 ≠ j.1) (k : Fin n₃) :
    D i j k = 0 := by simpa using congrArg (fun t ↦ t 0 0 k) (hD i j hij)

/-- Frontal-slice characterization of `IsFacewiseDiag`. -/
theorem isFacewiseDiag_iff_frontalSlice [Zero R] {D : Tensor3 n₁ n₂ n₃ R} :
    IsFacewiseDiag D ↔
      ∀ (k : Fin n₃) (i : Fin n₁) (j : Fin n₂), i.1 ≠ j.1 → frontalSlice D k i j = 0 := by
  refine ⟨fun hD k i j hij ↦ by rw [frontalSlice_apply]; exact hD.apply_eq_zero_of_ne hij k,
    fun h i j hij ↦ ?_⟩
  funext u v k; simpa using h k i j hij

/-- Mode-`3` products preserve facewise diagonality. -/
theorem isFacewiseDiag_mode3Prod [Semiring R] {D : Tensor3 n₁ n₂ n₃ R}
    (hD : IsFacewiseDiag D) (M : Matrix (Fin p) (Fin n₃) R) :
    IsFacewiseDiag (mode3Prod D M) := by
  intro i j hij; rw [tubeFiber_mode3Prod, hD i j hij, mode3Prod_zero_left]

/-- Every `⋆_{Q^H}'`-identity tensor `projIdentity Q m` is facewise diagonal. -/
theorem isFacewiseDiag_projIdentity [Semiring R] (Q : Matrix (Fin n₃) (Fin p) R) (m : ℕ) :
    IsFacewiseDiag (projIdentity Q m) := by
  rw [projIdentity_def]; refine isFacewiseDiag_mode3Prod ?_ Q
  rw [isFacewiseDiag_iff_frontalSlice]; intro k i j hij
  have hne : i ≠ j := fun h ↦ hij (congrArg Fin.val h)
  simp [hne]

end FacewiseDiag

end Papers.arxiv_2409_19402
