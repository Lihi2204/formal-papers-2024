module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Keita Ishizuka, Hadi
   Kharaghani, Sho Suda, Andrea Švob, "Constructions of self-orthogonal and LCD subspace codes",
   arXiv:2407.05695v1, https://arxiv.org/abs/2407.05695v1, DOI:
   https://doi.org/10.1016/j.disc.2026.115066. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LCD
public import PaperLib.InformationTheory.Coding.SubspaceCode
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Core Definitions for Self-Orthogonal and LCD Subspace Codes

This module formalizes the preliminary definitions and generator-matrix criteria from Section 2
of Dean Crnković, Keita Ishizuka, Hadi Kharaghani, Sho Suda, and Andrea Švob,
*Constructions of self-orthogonal and LCD subspace codes* (`arXiv:2407.05695`), building on the
canonical `TauCeti.LinearCode`, `Submodule.euclideanDual`, `Submodule.IsSelfOrthogonal`,
`Submodule.IsLCD`, and `SubspaceCode` APIs.

## Main Definitions

- `injectionDist`: the injection distance between two subspaces of a vector space (eq. (2)).
- `subspaceCodeDual`: the dual subspace code `𝒞⊥` (Definition 1).
- `IsSelfOrthogonalSubspaceCode`: self-orthogonal subspace codes `𝒞 ⊆ 𝒞⊥` (Definition 1).
- `IsLCDSubspaceCode`: LCD subspace codes `∀ C₁ C₂ ∈ 𝒞, C₁ ⊓ C₂⊥ = ⊥` (Definition 2).
- `modMat`, `matSpan`, `rowSpaceCode`, `augmentedRowSpaceCode`: row-space subspace codes
  associated to a family of integer square matrices over a field of prime characteristic `p`.

## Main Results

- `IsLCDSubspaceCode.isLCD_of_mem`: every codeword of an LCD subspace code is an LCD linear code.
- `isSelfOrthogonalSubspaceCode_range_generatedBy_iff`: `𝒞 = {rowspace(Gᵢ)}` is self-orthogonal
  iff `Gᵢ * Gⱼᵀ = 0` for all `i, j`.
- `isLCDSubspaceCode_range_generatedBy_of_isUnit` and
  `isLCDSubspaceCode_range_generatedBy_of_det_ne_zero`: if `Gᵢ * Gⱼᵀ` is nonsingular for all
  `i, j`, then `{rowspace(Gᵢ)}` is an LCD subspace code.
-/

namespace Papers.arxiv_2407_05695

open scoped Matrix

public section

/-! ### Injection Distance -/

/-- The injection distance between two subspaces `U` and `W` of a vector space `V` over a field `F`,
defined by `d_I(U, W) = max(dim U, dim W) - dim(U ∩ W)` (Section 2, eq. (2)). -/
noncomputable def injectionDist {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (U W : Submodule F V) : ℕ :=
  max (Module.finrank F U) (Module.finrank F W) - Module.finrank F ↥(U ⊓ W)

/-- Definitional unfolding of `injectionDist`. -/
lemma injectionDist_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (U W : Submodule F V) :
    injectionDist U W =
      max (Module.finrank F U) (Module.finrank F W) - Module.finrank F ↥(U ⊓ W) := by
  rfl

/-- Injection distance of a subspace to itself is `0`. -/
@[simp]
lemma injectionDist_self {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (U : Submodule F V) : injectionDist U U = 0 := by
  rw [injectionDist_def, max_self, inf_idem, Nat.sub_self]

/-- Injection distance is symmetric. -/
lemma injectionDist_comm {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (U W : Submodule F V) : injectionDist U W = injectionDist W U := by
  rw [injectionDist_def, injectionDist_def, max_comm, inf_comm]

/-- For finite-dimensional ambient spaces, the injection distance is at most the subspace
distance `SubspaceCode.subspaceDist`. -/
lemma injectionDist_le_subspaceDist {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (U W : Submodule F V) :
    injectionDist U W ≤ SubspaceCode.subspaceDist U W := by
  rw [injectionDist_def, SubspaceCode.subspaceDist_def]
  apply Nat.sub_le_sub_right
  exact max_le (Submodule.finrank_mono le_sup_left) (Submodule.finrank_mono le_sup_right)

/-! ### Dual, Self-Orthogonal, and LCD Subspace Codes (Definitions 1 and 2) -/

/-- The dual subspace code `𝒞⊥` of a subspace code `𝒞 ⊆ P_q(n)`: the set of all subspaces of
`ι → R` that are orthogonal to every subspace in `𝒞` (Definition 1). -/
def subspaceCodeDual {R ι : Type*} [CommSemiring R] [Fintype ι]
    (𝒞 : Set (Submodule R (ι → R))) : Set (Submodule R (ι → R)) :=
  {W | ∀ C ∈ 𝒞, W ≤ C.euclideanDual}

/-- Definitional unfolding of `subspaceCodeDual`. -/
lemma subspaceCodeDual_def {R ι : Type*} [CommSemiring R] [Fintype ι]
    (𝒞 : Set (Submodule R (ι → R))) :
    subspaceCodeDual 𝒞 = {W | ∀ C ∈ 𝒞, W ≤ C.euclideanDual} := by
  rfl

/-- Membership characterization for `subspaceCodeDual`. -/
@[simp]
lemma mem_subspaceCodeDual_iff {R ι : Type*} [CommSemiring R] [Fintype ι]
    {𝒞 : Set (Submodule R (ι → R))} {W : Submodule R (ι → R)} :
    W ∈ subspaceCodeDual 𝒞 ↔ ∀ C ∈ 𝒞, W ≤ C.euclideanDual := by
  rfl

/-- A subspace code `𝒞` is self-orthogonal if `𝒞 ⊆ subspaceCodeDual 𝒞` (Definition 1). -/
def IsSelfOrthogonalSubspaceCode {R ι : Type*} [CommSemiring R] [Fintype ι]
    (𝒞 : Set (Submodule R (ι → R))) : Prop :=
  𝒞 ⊆ subspaceCodeDual 𝒞

/-- Definitional unfolding of `IsSelfOrthogonalSubspaceCode`. -/
lemma isSelfOrthogonalSubspaceCode_def {R ι : Type*} [CommSemiring R] [Fintype ι]
    (𝒞 : Set (Submodule R (ι → R))) :
    IsSelfOrthogonalSubspaceCode 𝒞 = (𝒞 ⊆ subspaceCodeDual 𝒞) := by
  rfl

/-- Elementwise characterization of `IsSelfOrthogonalSubspaceCode`. -/
@[simp]
lemma isSelfOrthogonalSubspaceCode_iff {R ι : Type*} [CommSemiring R] [Fintype ι]
    {𝒞 : Set (Submodule R (ι → R))} :
    IsSelfOrthogonalSubspaceCode 𝒞 ↔ ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≤ C₂.euclideanDual := by
  rfl

/-- Pairwise dot-product characterization of `IsSelfOrthogonalSubspaceCode`. -/
lemma isSelfOrthogonalSubspaceCode_iff_dotProduct {R ι : Type*} [CommSemiring R] [Fintype ι]
    {𝒞 : Set (Submodule R (ι → R))} :
    IsSelfOrthogonalSubspaceCode 𝒞 ↔
      ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, ∀ x ∈ C₁, ∀ y ∈ C₂, x ⬝ᵥ y = 0 := by
  constructor
  · intro h C₁ h₁ C₂ h₂ x hx y hy
    exact (Submodule.mem_euclideanDual'.mp (h h₁ C₂ h₂ hx)) y hy
  · intro h C₁ h₁ C₂ h₂ x hx
    exact Submodule.mem_euclideanDual'.mpr fun y hy ↦ h C₁ h₁ C₂ h₂ x hx y hy

/-- Every codeword of a self-orthogonal subspace code is a self-orthogonal linear code. -/
lemma IsSelfOrthogonalSubspaceCode.isSelfOrthogonal_of_mem {R ι : Type*} [CommSemiring R]
    [Fintype ι] {𝒞 : Set (Submodule R (ι → R))} (h𝒞 : IsSelfOrthogonalSubspaceCode 𝒞)
    {C : Submodule R (ι → R)} (hC : C ∈ 𝒞) : C.IsSelfOrthogonal :=
  Submodule.isSelfOrthogonal_iff_le.mpr (h𝒞 hC C hC)

/-- A subspace code `𝒞` is an LCD subspace code if `C₁ ⊓ C₂⊥ = ⊥` for all `C₁, C₂ ∈ 𝒞`
(Definition 2). -/
def IsLCDSubspaceCode {R ι : Type*} [CommSemiring R] [Fintype ι]
    (𝒞 : Set (Submodule R (ι → R))) : Prop :=
  ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ⊓ C₂.euclideanDual = ⊥

/-- Definitional unfolding of `IsLCDSubspaceCode`. -/
lemma isLCDSubspaceCode_def {R ι : Type*} [CommSemiring R] [Fintype ι]
    (𝒞 : Set (Submodule R (ι → R))) :
    IsLCDSubspaceCode 𝒞 = (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ⊓ C₂.euclideanDual = ⊥) := by
  rfl

/-- Elementwise characterization of `IsLCDSubspaceCode`. -/
@[simp]
lemma isLCDSubspaceCode_iff {R ι : Type*} [CommSemiring R] [Fintype ι]
    {𝒞 : Set (Submodule R (ι → R))} :
    IsLCDSubspaceCode 𝒞 ↔ ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ⊓ C₂.euclideanDual = ⊥ := by
  rfl

/-- Disjointness characterization of `IsLCDSubspaceCode`. -/
lemma isLCDSubspaceCode_iff_disjoint {R ι : Type*} [CommSemiring R] [Fintype ι]
    {𝒞 : Set (Submodule R (ι → R))} :
    IsLCDSubspaceCode 𝒞 ↔ ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, Disjoint C₁ C₂.euclideanDual := by
  simp [isLCDSubspaceCode_iff, disjoint_iff]

/-- Every codeword of an LCD subspace code is an LCD linear code (Section 2, line 139). -/
lemma IsLCDSubspaceCode.isLCD_of_mem {R ι : Type*} [CommSemiring R] [Fintype ι]
    {𝒞 : Set (Submodule R (ι → R))} (h𝒞 : IsLCDSubspaceCode 𝒞)
    {C : Submodule R (ι → R)} (hC : C ∈ 𝒞) : C.IsLCD :=
  Submodule.isLCD_iff_inf_eq_bot.mpr (h𝒞 C hC C hC)

/-! ### Generator-Matrix Criteria (Section 2, lines 141–144) -/

/-- Two row-space codes `G₁.generatedBy` and `G₂.generatedBy` are mutually orthogonal iff
`G₁ * G₂ᵀ = 0`. -/
lemma generatedBy_le_euclideanDual_generatedBy_iff {F κ₁ κ₂ ι : Type*} [Field F]
    [Fintype κ₁] [Fintype κ₂] [Fintype ι] (G₁ : Matrix κ₁ ι F) (G₂ : Matrix κ₂ ι F) :
    G₁.generatedBy ≤ G₂.generatedBy.euclideanDual ↔ G₁ * G₂ᵀ = 0 := by
  constructor
  · intro h
    ext r s
    have hr : G₁.row r ∈ G₁.generatedBy := Matrix.row_mem_generatedBy G₁ r
    have hs : G₂.row s ∈ G₂.generatedBy := Matrix.row_mem_generatedBy G₂ s
    have hdot : G₁.row r ⬝ᵥ G₂.row s = 0 := (Submodule.mem_euclideanDual'.mp (h hr)) _ hs
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.row] using hdot
  · intro h
    rw [Matrix.generatedBy_eq_span_rows, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_euclideanDual']
    intro y hy
    rw [Matrix.generatedBy_eq_span_rows] at hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨s, rfl⟩
      have hrs := congr_fun (congr_fun h r) s
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.row] using hrs
    · simp
    · intro u v _ _ hu hv
      simp [dotProduct_add, hu, hv]
    · intro a u _ hu
      simp [dotProduct_smul, hu]

/-- A family of row spaces `{rowspace(Gᵢ)}` forms a self-orthogonal subspace code iff
`Gᵢ * Gⱼᵀ = 0` for all `i, j` (Section 2, lines 141–143). -/
theorem isSelfOrthogonalSubspaceCode_range_generatedBy_iff {F α κ ι : Type*} [Field F]
    [Fintype κ] [Fintype ι] (G : α → Matrix κ ι F) :
    IsSelfOrthogonalSubspaceCode (Set.range fun i ↦ (G i).generatedBy) ↔
      ∀ i j, G i * (G j)ᵀ = 0 := by
  constructor
  · intro h i j
    exact (generatedBy_le_euclideanDual_generatedBy_iff (G i) (G j)).mp
      (h ⟨i, rfl⟩ _ ⟨j, rfl⟩)
  · rintro h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (generatedBy_le_euclideanDual_generatedBy_iff (G i) (G j)).mpr (h i j)

/-- If `G₁ * G₂ᵀ` is a unit (nonsingular), then
`G₁.generatedBy ⊓ G₂.generatedBy.euclideanDual = ⊥`. -/
lemma generatedBy_inf_euclideanDual_eq_bot_of_isUnit {F κ ι : Type*} [Field F]
    [Fintype κ] [DecidableEq κ] [Fintype ι] {G₁ G₂ : Matrix κ ι F}
    (hu : IsUnit (G₁ * G₂ᵀ)) :
    G₁.generatedBy ⊓ G₂.generatedBy.euclideanDual = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rcases hx with ⟨hx₁, hx₂⟩
  rw [SetLike.mem_coe, Matrix.mem_generatedBy_iff] at hx₁
  rcases hx₁ with ⟨u, rfl⟩
  have hmul : u ᵥ* (G₁ * G₂ᵀ) = 0 := by
    ext s
    have hs : G₂.row s ∈ G₂.generatedBy := Matrix.row_mem_generatedBy G₂ s
    have hdot : (u ᵥ* G₁) ⬝ᵥ G₂.row s = 0 :=
      (Submodule.mem_euclideanDual'.mp (SetLike.mem_coe.mp hx₂)) _ hs
    rw [← Matrix.vecMul_vecMul]
    simpa [Matrix.vecMul, dotProduct, Matrix.transpose_apply, Matrix.row] using hdot
  rcases hu with ⟨U, hU⟩
  have hu0 : u = 0 := by
    calc
      u = u ᵥ* (1 : Matrix κ κ F) := by simp
      _ = u ᵥ* ((G₁ * G₂ᵀ) * (↑U⁻¹ : Matrix κ κ F)) := by rw [← hU, Units.mul_inv]
      _ = (u ᵥ* (G₁ * G₂ᵀ)) ᵥ* (↑U⁻¹ : Matrix κ κ F) := by rw [Matrix.vecMul_vecMul]
      _ = 0 := by simp [hmul]
  simp [hu0]

/-- If `Gᵢ * Gⱼᵀ` is a unit (nonsingular) for all `i, j`, then `{rowspace(Gᵢ)}` is an LCD
subspace code (Section 2, lines 143–144). -/
theorem isLCDSubspaceCode_range_generatedBy_of_isUnit {F α κ ι : Type*} [Field F]
    [Fintype κ] [DecidableEq κ] [Fintype ι] (G : α → Matrix κ ι F)
    (h : ∀ i j, IsUnit (G i * (G j)ᵀ)) :
    IsLCDSubspaceCode (Set.range fun i ↦ (G i).generatedBy) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact generatedBy_inf_euclideanDual_eq_bot_of_isUnit (h i j)

/-- Determinant form of the LCD subspace code criterion over a field: if `det(Gᵢ * Gⱼᵀ) ≠ 0`
for all `i, j`, then `{rowspace(Gᵢ)}` is an LCD subspace code. -/
theorem isLCDSubspaceCode_range_generatedBy_of_det_ne_zero {F α κ ι : Type*} [Field F]
    [Fintype κ] [DecidableEq κ] [Fintype ι] (G : α → Matrix κ ι F)
    (h : ∀ i j, (G i * (G j)ᵀ).det ≠ 0) :
    IsLCDSubspaceCode (Set.range fun i ↦ (G i).generatedBy) :=
  isLCDSubspaceCode_range_generatedBy_of_isUnit G fun i j ↦
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (h i j))

/-! ### Row-Space Subspace Codes from Integer Matrix Families -/

/-- Entrywise cast of an integer matrix into a ring `R`. -/
def modMat (R : Type*) [Ring R] {m n : Type*} (A : Matrix m n ℤ) : Matrix m n R :=
  A.map (Int.cast : ℤ → R)

/-- Definitional unfolding of `modMat`. -/
lemma modMat_def (R : Type*) [Ring R] {m n : Type*} (A : Matrix m n ℤ) :
    modMat R A = A.map (Int.cast : ℤ → R) := by
  rfl

/-- Entry evaluation of `modMat`. -/
@[simp]
lemma modMat_apply (R : Type*) [Ring R] {m n : Type*} (A : Matrix m n ℤ) (i : m) (j : n) :
    modMat R A i j = (A i j : R) := by
  rfl

/-- `modMat` commutes with transpose. -/
@[simp]
lemma modMat_transpose (R : Type*) [Ring R] {m n : Type*} (A : Matrix m n ℤ) :
    (modMat R A)ᵀ = modMat R Aᵀ := by
  rfl

/-- `modMat` commutes with matrix multiplication. -/
lemma modMat_mul (R : Type*) [Ring R] {m n k : Type*} [Fintype n]
    (A : Matrix m n ℤ) (B : Matrix n k ℤ) :
    modMat R (A * B) = modMat R A * modMat R B := by
  ext i j
  simp [modMat_def, Matrix.mul_apply]

/-- If `p : ℕ` divides every entry of an integer matrix `A`, then `modMat R A = 0` in any ring
`R` of characteristic `p`. -/
lemma modMat_eq_zero_of_dvd (R : Type*) [Ring R] {p : ℕ} [CharP R p] {m n : Type*}
    {A : Matrix m n ℤ} (hdvd : ∀ i j, (p : ℤ) ∣ A i j) :
    modMat R A = 0 := by
  ext i j
  rcases hdvd i j with ⟨k, hk⟩
  simp [modMat_apply, hk, CharP.cast_eq_zero]

/-- The `F`-linear span of the reductions `{modMat F (M i)}` of an integer matrix family `M`. -/
def matSpan (F : Type*) [Field F] {I n : Type*} (M : I → Matrix n n ℤ) :
    Submodule F (Matrix n n F) :=
  Submodule.span F (Set.range fun i ↦ modMat F (M i))

/-- Definitional unfolding of `matSpan`. -/
lemma matSpan_def (F : Type*) [Field F] {I n : Type*} (M : I → Matrix n n ℤ) :
    matSpan F M = Submodule.span F (Set.range fun i ↦ modMat F (M i)) := by
  rfl

/-- Each generator `modMat F (M i)` belongs to `matSpan F M`. -/
lemma modMat_mem_matSpan (F : Type*) [Field F] {I n : Type*} (M : I → Matrix n n ℤ) (i : I) :
    modMat F (M i) ∈ matSpan F M :=
  Submodule.subset_span ⟨i, rfl⟩

/-- The subspace code consisting of the row spaces of all nonzero elements `X ∈ matSpan F M`
(Theorem 1(1), Theorem 2(1), Corollary 1). -/
def rowSpaceCode (F : Type*) [Field F] {I n : Type*} [Fintype n] (M : I → Matrix n n ℤ) :
    Set (Submodule F (n → F)) :=
  {C | ∃ X ∈ matSpan F M, X ≠ 0 ∧ C = X.generatedBy}

/-- Definitional unfolding of `rowSpaceCode`. -/
lemma rowSpaceCode_def (F : Type*) [Field F] {I n : Type*} [Fintype n] (M : I → Matrix n n ℤ) :
    rowSpaceCode F M = {C | ∃ X ∈ matSpan F M, X ≠ 0 ∧ C = X.generatedBy} := by
  rfl

/-- Membership characterization for `rowSpaceCode`. -/
@[simp]
lemma mem_rowSpaceCode_iff (F : Type*) [Field F] {I n : Type*} [Fintype n]
    {M : I → Matrix n n ℤ} {C : Submodule F (n → F)} :
    C ∈ rowSpaceCode F M ↔ ∃ X ∈ matSpan F M, X ≠ 0 ∧ C = X.generatedBy := by
  rfl

/-- `rowSpaceCode F M` is nonempty whenever at least one generator reduces to a nonzero matrix. -/
lemma rowSpaceCode_nonempty (F : Type*) [Field F] {I n : Type*} [Fintype n]
    {M : I → Matrix n n ℤ} (h : ∃ i, modMat F (M i) ≠ 0) : (rowSpaceCode F M).Nonempty := by
  rcases h with ⟨i, hi⟩
  exact ⟨(modMat F (M i)).generatedBy, modMat F (M i), modMat_mem_matSpan F M i, hi, rfl⟩

/-- The subspace code consisting of the row spaces of `[X | α Iₙ]` for all nonzero
`X ∈ matSpan F M` and nonzero `α ∈ F` (Theorem 1(2), Theorem 2(2)). -/
def augmentedRowSpaceCode (F : Type*) [Field F] {I n : Type*} [Fintype n] [DecidableEq n]
    (M : I → Matrix n n ℤ) : Set (Submodule F (n ⊕ n → F)) :=
  {C | ∃ X ∈ matSpan F M, X ≠ 0 ∧ ∃ α : F, α ≠ 0 ∧
    C = (Matrix.fromCols X (α • (1 : Matrix n n F))).generatedBy}

/-- Definitional unfolding of `augmentedRowSpaceCode`. -/
lemma augmentedRowSpaceCode_def (F : Type*) [Field F] {I n : Type*} [Fintype n] [DecidableEq n]
    (M : I → Matrix n n ℤ) :
    augmentedRowSpaceCode F M =
      {C | ∃ X ∈ matSpan F M, X ≠ 0 ∧ ∃ α : F, α ≠ 0 ∧
        C = (Matrix.fromCols X (α • (1 : Matrix n n F))).generatedBy} := by
  rfl

/-- Membership characterization for `augmentedRowSpaceCode`. -/
@[simp]
lemma mem_augmentedRowSpaceCode_iff (F : Type*) [Field F] {I n : Type*} [Fintype n]
    [DecidableEq n] {M : I → Matrix n n ℤ} {C : Submodule F (n ⊕ n → F)} :
    C ∈ augmentedRowSpaceCode F M ↔
      ∃ X ∈ matSpan F M, X ≠ 0 ∧ ∃ α : F, α ≠ 0 ∧
        C = (Matrix.fromCols X (α • (1 : Matrix n n F))).generatedBy := by
  rfl

/-- `augmentedRowSpaceCode F M` is nonempty whenever at least one generator reduces to a nonzero
matrix. -/
lemma augmentedRowSpaceCode_nonempty (F : Type*) [Field F] {I n : Type*} [Fintype n]
    [DecidableEq n] {M : I → Matrix n n ℤ} (h : ∃ i, modMat F (M i) ≠ 0) :
    (augmentedRowSpaceCode F M).Nonempty := by
  rcases h with ⟨i, hi⟩
  exact ⟨(Matrix.fromCols (modMat F (M i)) ((1 : F) • (1 : Matrix n n F))).generatedBy,
    modMat F (M i), modMat_mem_matSpan F M i, hi, 1, one_ne_zero, rfl⟩

end

end Papers.arxiv_2407_05695
