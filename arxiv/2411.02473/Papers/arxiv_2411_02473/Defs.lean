module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "Schmidt Decomposition of
   Multipartite States", arXiv:2411.02473 (v5), https://arxiv.org/abs/2411.02473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Analysis.Matrix.PosDef

/-!
# Core Definitions for Multipartite Schmidt Decomposition

Defines pure density matrices, orthonormal vector families, multipartite Schmidt decompositions,
Schmidt rank and Schmidt dimension, unitary/simultaneous diagonalizability, positive commutation,
diagonalizing and bi-diagonalizing pairs, scaled unitary matrices, unit-decomposable matrix sets,
central and simultaneously bi-diagonalizable multipartite matrix families, subsystem partitions,
and purifications inside `Papers.«arxiv-2411.02473»`.

## Source correspondence

- `main.tex` (`arXiv:2411.02473v5`): Sections 1–6. Both literal and repaired predicates are
  recorded here for `README.md#formalization-notes` counterexamples and sharp theorems in
  downstream modules.
-/

public section

namespace Papers.arxiv_2411_02473

open scoped BigOperators ComplexOrder Matrix InnerProductSpace

/-! ### 1. Pure states, density matrices, and orthonormal families -/

/-- Squared Euclidean norm of a finite-dimensional state vector `ψ : α → ℂ`. -/
noncomputable def stateNormSq {α : Type*} [Fintype α] (ψ : α → ℂ) : ℝ :=
  ∑ x : α, ‖ψ x‖ ^ 2

/-- Definitional expansion of `stateNormSq`. -/
theorem stateNormSq_def {α : Type*} [Fintype α] (ψ : α → ℂ) :
    stateNormSq ψ = ∑ x : α, ‖ψ x‖ ^ 2 := by rfl

/-- Evaluation lemma for `stateNormSq`. -/
@[simp, grind =]
theorem stateNormSq_apply {α : Type*} [Fintype α] (ψ : α → ℂ) :
    stateNormSq ψ = ∑ x : α, ‖ψ x‖ ^ 2 := by rfl

/-- Normalization predicate `‖ψ‖^2 = 1` for a state vector `ψ : α → ℂ`. -/
def IsNormalizedVec {α : Type*} [Fintype α] (ψ : α → ℂ) : Prop :=
  stateNormSq ψ = 1

/-- Definitional characterization of `IsNormalizedVec`. -/
@[simp, grind =]
theorem isNormalizedVec_iff {α : Type*} [Fintype α] (ψ : α → ℂ) :
    IsNormalizedVec ψ ↔ stateNormSq ψ = 1 := by rfl

/-- Bridge linking `IsNormalizedVec` to `QuantumInformation.IsNormalizedState` on
`EuclideanSpace ℂ α`. -/
theorem isNormalizedVec_iff_isNormalizedState {α : Type*} [Fintype α] (ψ : α → ℂ) :
    IsNormalizedVec ψ ↔
      QuantumInformation.IsNormalizedState (WithLp.toLp 2 ψ : EuclideanSpace ℂ α) := by
  rw [isNormalizedVec_iff, stateNormSq_apply, QuantumInformation.isNormalizedState_iff,
    EuclideanSpace.norm_eq]
  constructor
  · intro h
    rw [h, Real.sqrt_one]
  · intro h
    have hnonneg : 0 ≤ ∑ x : α, ‖ψ x‖ ^ 2 :=
      Finset.sum_nonneg fun x _ ↦ sq_nonneg _
    have hsq := congrArg (· ^ 2) h
    simpa [Real.sq_sqrt hnonneg] using hsq

/-- Pure density operator `|ψ⟩⟨ψ| = Matrix.vecMulVec ψ (star ψ)`. -/
def pureDensity {α : Type*} (ψ : α → ℂ) : Matrix α α ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- Definitional expansion of `pureDensity`. -/
theorem pureDensity_def {α : Type*} (ψ : α → ℂ) :
    pureDensity ψ = Matrix.vecMulVec ψ (star ψ) := by rfl

/-- Entrywise evaluation of `pureDensity`. -/
@[simp, grind =]
theorem pureDensity_apply {α : Type*} (ψ : α → ℂ) (i j : α) :
    pureDensity ψ i j = ψ i * star (ψ j) := by rfl

/-- Every pure density operator `|ψ⟩⟨ψ|` is positive semidefinite. -/
theorem posSemidef_pureDensity {α : Type*} [Finite α] (ψ : α → ℂ) :
    (pureDensity ψ).PosSemidef := by
  rw [pureDensity_def]
  exact Matrix.posSemidef_vecMulVec_self_star ψ

/-- Trace of `|ψ⟩⟨ψ|` equals `stateNormSq ψ`. -/
@[simp]
theorem trace_pureDensity {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (pureDensity ψ).trace = (stateNormSq ψ : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, pureDensity_apply, stateNormSq_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- `|ψ⟩⟨ψ|` is a density matrix if and only if `ψ` is normalized. -/
theorem isDensityMatrix_pureDensity_iff {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (pureDensity ψ).IsDensityMatrix ↔ IsNormalizedVec ψ := by
  rw [Matrix.isDensityMatrix_iff, isNormalizedVec_iff, trace_pureDensity]
  exact ⟨fun ⟨_, ht⟩ ↦ Complex.ofReal_injective ht,
    fun h ↦ ⟨posSemidef_pureDensity ψ, by rw [h, Complex.ofReal_one]⟩⟩

/-- Predicate asserting that a family `u : Fin r → α → ℂ` is orthonormal under the complex
standard inner product `dotProduct (star (u a)) (u b)`. -/
def IsOrthonormalVecFamily {r : ℕ} {α : Type*} [Fintype α] (u : Fin r → α → ℂ) : Prop :=
  ∀ a b : Fin r, dotProduct (star (u a)) (u b) = if a = b then 1 else 0

/-- Definitional expansion of `IsOrthonormalVecFamily`. -/
theorem isOrthonormalVecFamily_def {r : ℕ} {α : Type*} [Fintype α] (u : Fin r → α → ℂ) :
    IsOrthonormalVecFamily u =
      (∀ a b : Fin r, dotProduct (star (u a)) (u b) = if a = b then 1 else 0) := by rfl

/-- Characterization of `IsOrthonormalVecFamily`. -/
@[simp, grind =]
theorem isOrthonormalVecFamily_iff {r : ℕ} {α : Type*} [Fintype α] (u : Fin r → α → ℂ) :
    IsOrthonormalVecFamily u ↔
      ∀ a b : Fin r, dotProduct (star (u a)) (u b) = if a = b then 1 else 0 := by rfl

/-- Matrix whose columns are the vectors of a family `u : Fin r → Fin m → ℂ`. -/
def colFamilyMatrix {m r : ℕ} (u : Fin r → Fin m → ℂ) : Matrix (Fin m) (Fin r) ℂ :=
  Matrix.of fun i l ↦ u l i

/-- Definitional expansion of `colFamilyMatrix`. -/
theorem colFamilyMatrix_def {m r : ℕ} (u : Fin r → Fin m → ℂ) :
    colFamilyMatrix u = Matrix.of fun i l ↦ u l i := by rfl

/-- Entrywise evaluation of `colFamilyMatrix`. -/
@[simp, grind =]
theorem colFamilyMatrix_apply {m r : ℕ} (u : Fin r → Fin m → ℂ) (i : Fin m) (l : Fin r) :
    colFamilyMatrix u i l = u l i := by rfl

/-- `IsOrthonormalVecFamily` is equivalent to isometric columns `(colFamilyMatrix u)ᴴ * _ = 1`. -/
theorem isOrthonormalVecFamily_iff_conjTranspose_mul_self {m r : ℕ} (u : Fin r → Fin m → ℂ) :
    IsOrthonormalVecFamily u ↔ (colFamilyMatrix u)ᴴ * colFamilyMatrix u = 1 := by
  rw [isOrthonormalVecFamily_iff]
  constructor
  · intro h
    ext a b
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using h a b
  · intro h a b
    have hab := congr_fun₂ h a b
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using hab

/-- When `r = m`, `IsOrthonormalVecFamily u` is equivalent to `colFamilyMatrix u ∈ unitaryGroup`. -/
theorem isOrthonormalVecFamily_iff_mem_unitaryGroup {m : ℕ} (u : Fin m → Fin m → ℂ) :
    IsOrthonormalVecFamily u ↔ colFamilyMatrix u ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [isOrthonormalVecFamily_iff_conjTranspose_mul_self, Matrix.mem_unitaryGroup_iff']
  rfl

/-- Bridge from `IsOrthonormalVecFamily` to `Orthonormal ℂ` in `EuclideanSpace ℂ α`. -/
theorem isOrthonormalVecFamily_iff_orthonormal {r : ℕ} {α : Type*} [Fintype α]
    (u : Fin r → α → ℂ) :
    IsOrthonormalVecFamily u ↔
      Orthonormal ℂ (fun a : Fin r ↦ (WithLp.toLp 2 (u a) : EuclideanSpace ℂ α)) := by
  rw [isOrthonormalVecFamily_iff, orthonormal_iff_ite]
  refine forall₂_congr fun a b ↦ ?_
  have hinner :
      ⟪(WithLp.toLp 2 (u a) : EuclideanSpace ℂ α),
        (WithLp.toLp 2 (u b) : EuclideanSpace ℂ α)⟫_ℂ =
        dotProduct (star (u a)) (u b) := by
    rw [PiLp.inner_apply]
    simp [dotProduct, RCLike.inner_apply, mul_comm]
  rw [hinner]

/-! ### 2. Multipartite Schmidt decomposition, Schmidt rank, and Schmidt dimension -/

/-- A multipartite state `ψ` has a Schmidt decomposition of rank `r` (with strictly positive
real coefficients `lam : Fin r → ℝ`) if `ψ = ∑ l, lam l • ∏ k, u k l` for orthonormal vector
families `u k : Fin r → Fin (d k) → ℂ`. -/
def HasSchmidtDecompOfRank {n : ℕ} {d : Fin n → ℕ}
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) (r : ℕ) : Prop :=
  ∃ (lam : Fin r → ℝ) (u : ∀ k : Fin n, Fin r → (Fin (d k) → ℂ)),
    (∀ l, 0 < lam l) ∧
    (∀ k, IsOrthonormalVecFamily (u k)) ∧
    (∀ x, ψ x = ∑ l : Fin r, (lam l : ℂ) * ∏ k : Fin n, u k l (x k))

/-- Definitional expansion of `HasSchmidtDecompOfRank`. -/
theorem hasSchmidtDecompOfRank_def {n : ℕ} {d : Fin n → ℕ}
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) (r : ℕ) :
    HasSchmidtDecompOfRank ψ r =
      ∃ (lam : Fin r → ℝ) (u : ∀ k : Fin n, Fin r → (Fin (d k) → ℂ)),
        (∀ l, 0 < lam l) ∧
        (∀ k, IsOrthonormalVecFamily (u k)) ∧
        (∀ x, ψ x = ∑ l : Fin r, (lam l : ℂ) * ∏ k : Fin n, u k l (x k)) := by rfl

/-- Characterization of `HasSchmidtDecompOfRank`. -/
@[simp, grind =]
theorem hasSchmidtDecompOfRank_iff {n : ℕ} {d : Fin n → ℕ}
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) (r : ℕ) :
    HasSchmidtDecompOfRank ψ r ↔
      ∃ (lam : Fin r → ℝ) (u : ∀ k : Fin n, Fin r → (Fin (d k) → ℂ)),
        (∀ l, 0 < lam l) ∧
        (∀ k, IsOrthonormalVecFamily (u k)) ∧
        (∀ x, ψ x = ∑ l : Fin r, (lam l : ℂ) * ∏ k : Fin n, u k l (x k)) := by rfl

/-- Existence of a multipartite Schmidt decomposition for `ψ`. -/
def IsSchmidtDecomposable {n : ℕ} {d : Fin n → ℕ}
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) : Prop :=
  ∃ r, HasSchmidtDecompOfRank ψ r

/-- Definitional expansion of `IsSchmidtDecomposable`. -/
theorem isSchmidtDecomposable_def {n : ℕ} {d : Fin n → ℕ}
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) :
    IsSchmidtDecomposable ψ = ∃ r, HasSchmidtDecompOfRank ψ r := by rfl

/-- Characterization of `IsSchmidtDecomposable`. -/
@[simp, grind =]
theorem isSchmidtDecomposable_iff {n : ℕ} {d : Fin n → ℕ}
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) :
    IsSchmidtDecomposable ψ ↔ ∃ r, HasSchmidtDecompOfRank ψ r := by rfl

/-- Schmidt decomposition with an explicit nonnegative coefficient family `lam : Fin r → ℝ`. -/
def HasSchmidtDecompWithCoeffs {n : ℕ} {d : Fin n → ℕ}
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) {r : ℕ} (lam : Fin r → ℝ) : Prop :=
  (∀ l, 0 ≤ lam l) ∧
  ∃ u : ∀ k : Fin n, Fin r → (Fin (d k) → ℂ),
    (∀ k, IsOrthonormalVecFamily (u k)) ∧
    (∀ x, ψ x = ∑ l : Fin r, (lam l : ℂ) * ∏ k : Fin n, u k l (x k))

/-- Definitional expansion of `HasSchmidtDecompWithCoeffs`. -/
theorem hasSchmidtDecompWithCoeffs_def {n : ℕ} {d : Fin n → ℕ}
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) {r : ℕ} (lam : Fin r → ℝ) :
    HasSchmidtDecompWithCoeffs ψ lam =
      ((∀ l, 0 ≤ lam l) ∧
      ∃ u : ∀ k : Fin n, Fin r → (Fin (d k) → ℂ),
        (∀ k, IsOrthonormalVecFamily (u k)) ∧
        (∀ x, ψ x = ∑ l : Fin r, (lam l : ℂ) * ∏ k : Fin n, u k l (x k))) := by rfl

/-- Characterization of `HasSchmidtDecompWithCoeffs`. -/
@[simp, grind =]
theorem hasSchmidtDecompWithCoeffs_iff {n : ℕ} {d : Fin n → ℕ}
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) {r : ℕ} (lam : Fin r → ℝ) :
    HasSchmidtDecompWithCoeffs ψ lam ↔
      (∀ l, 0 ≤ lam l) ∧
      ∃ u : ∀ k : Fin n, Fin r → (Fin (d k) → ℂ),
        (∀ k, IsOrthonormalVecFamily (u k)) ∧
        (∀ x, ψ x = ∑ l : Fin r, (lam l : ℂ) * ∏ k : Fin n, u k l (x k)) := by rfl

/-- Minimal Schmidt rank (number of positive Schmidt terms) of a multipartite state `ψ`,
defaulting to `0` when `ψ` is not Schmidt decomposable. -/
noncomputable def schmidtNumber {n : ℕ} {d : Fin n → ℕ}
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) : ℕ :=
  by
    classical
    exact if h : IsSchmidtDecomposable ψ then Nat.find h else 0

/-- Specification of `schmidtNumber` when `ψ` is Schmidt decomposable. -/
theorem hasSchmidtDecompOfRank_schmidtNumber {n : ℕ} {d : Fin n → ℕ}
    {ψ : (∀ k : Fin n, Fin (d k)) → ℂ} (h : IsSchmidtDecomposable ψ) :
    HasSchmidtDecompOfRank ψ (schmidtNumber ψ) := by
  classical
  simp only [schmidtNumber, dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.find_spec h

/-- `schmidtNumber ψ ≤ r` for any rank-`r` Schmidt decomposition of `ψ`. -/
theorem schmidtNumber_le_of_hasSchmidtDecompOfRank {n : ℕ} {d : Fin n → ℕ}
    {ψ : (∀ k : Fin n, Fin (d k)) → ℂ} {r : ℕ} (hr : HasSchmidtDecompOfRank ψ r) :
    schmidtNumber ψ ≤ r := by
  classical
  have h : IsSchmidtDecomposable ψ := ⟨r, hr⟩
  simp only [schmidtNumber, dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.find_min' h hr

/-- Schmidt dimension `(m, k)` of an `n`-partite state `ψ`. -/
def HasSchmidtDimension {n : ℕ} {d : Fin n → ℕ}
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) (m k : ℕ) : Prop :=
  m = n ∧ IsSchmidtDecomposable ψ ∧ schmidtNumber ψ = k

/-- Definitional expansion of `HasSchmidtDimension`. -/
theorem hasSchmidtDimension_def {n : ℕ} {d : Fin n → ℕ}
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) (m k : ℕ) :
    HasSchmidtDimension ψ m k =
      (m = n ∧ IsSchmidtDecomposable ψ ∧ schmidtNumber ψ = k) := by rfl

/-- Characterization of `HasSchmidtDimension`. -/
@[simp, grind =]
theorem hasSchmidtDimension_iff {n : ℕ} {d : Fin n → ℕ}
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) (m k : ℕ) :
    HasSchmidtDimension ψ m k ↔
      m = n ∧ IsSchmidtDecomposable ψ ∧ schmidtNumber ψ = k := by rfl

/-! ### 3. Diagonalizability, positive commutation, and scaled unitaries -/

/-- A square complex matrix `A` is unitarily diagonalizable (`A = Uᴴ D U`). -/
def IsUnitaryDiagonalizable {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : Prop :=
  ∃ (U : Matrix.unitaryGroup n ℂ) (d : n → ℂ),
    A = (U : Matrix n n ℂ)ᴴ * Matrix.diagonal d * (U : Matrix n n ℂ)

/-- Characterization of `IsUnitaryDiagonalizable`. -/
@[simp, grind =]
theorem isUnitaryDiagonalizable_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    IsUnitaryDiagonalizable A ↔
      ∃ (U : Matrix.unitaryGroup n ℂ) (d : n → ℂ),
        A = (U : Matrix n n ℂ)ᴴ * Matrix.diagonal d * (U : Matrix n n ℂ) := by rfl

/-- A family of square complex matrices `A : ι → Matrix n n ℂ` is simultaneously unitarily
diagonalizable (`A i = Uᴴ D_i U`). -/
def IsSimultaneouslyDiagonalizable {ι n : Type*} [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) : Prop :=
  ∃ (U : Matrix.unitaryGroup n ℂ) (d : ι → n → ℂ),
    ∀ i, A i = (U : Matrix n n ℂ)ᴴ * Matrix.diagonal (d i) * (U : Matrix n n ℂ)

/-- Characterization of `IsSimultaneouslyDiagonalizable`. -/
@[simp, grind =]
theorem isSimultaneouslyDiagonalizable_iff {ι n : Type*} [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) :
    IsSimultaneouslyDiagonalizable A ↔
      ∃ (U : Matrix.unitaryGroup n ℂ) (d : ι → n → ℂ),
        ∀ i, A i = (U : Matrix n n ℂ)ᴴ * Matrix.diagonal (d i) * (U : Matrix n n ℂ) := by rfl

/-- Rectangular diagonal predicate on `Matrix (Fin m) (Fin n) ℂ`: off-diagonal entries vanish. -/
def IsRectDiagonal {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, (i : ℕ) ≠ (j : ℕ) → M i j = 0

/-- Characterization of `IsRectDiagonal`. -/
@[simp, grind =]
theorem isRectDiagonal_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    IsRectDiagonal M ↔ ∀ i : Fin m, ∀ j : Fin n, (i : ℕ) ≠ (j : ℕ) → M i j = 0 := by rfl

/-- Equivalence between `IsRectDiagonal` and `Matrix.diagonal` on square matrices. -/
theorem isRectDiagonal_iff_eq_diagonal {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    IsRectDiagonal M ↔ M = Matrix.diagonal (Matrix.diag M) := by
  rw [isRectDiagonal_iff]
  constructor
  · intro h
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, h i j (Fin.val_ne_of_ne hij)]
  · intro h i j hij
    rw [h, Matrix.diagonal_apply_ne _ (fun heq ↦ hij (congrArg Fin.val heq))]

/-- Main diagonal vector of length `min m n` extracted from a rectangular matrix. -/
def rectDiagVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : Fin (min m n) → ℂ :=
  fun k ↦ M ⟨k.1, lt_of_lt_of_le k.2 (min_le_left m n)⟩
    ⟨k.1, lt_of_lt_of_le k.2 (min_le_right m n)⟩

/-- Definitional expansion of `rectDiagVec`. -/
theorem rectDiagVec_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    rectDiagVec M = fun k ↦ M ⟨k.1, lt_of_lt_of_le k.2 (min_le_left m n)⟩
      ⟨k.1, lt_of_lt_of_le k.2 (min_le_right m n)⟩ := by rfl

/-- Entrywise evaluation of `rectDiagVec`. -/
@[simp, grind =]
theorem rectDiagVec_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (k : Fin (min m n)) :
    rectDiagVec M k =
      M ⟨k.1, lt_of_lt_of_le k.2 (min_le_left m n)⟩
        ⟨k.1, lt_of_lt_of_le k.2 (min_le_right m n)⟩ := by rfl

/-- A family of `m × n` matrices positively commutes if all Gram matrices `A_iᴴ A_i` commute
pairwise and all left Gram matrices `A_i A_iᴴ` commute pairwise. -/
def PositivelyCommutes {ι m n : Type*} [Fintype m] [Fintype n]
    (A : ι → Matrix m n ℂ) : Prop :=
  (∀ i j, Commute ((A i)ᴴ * A i) ((A j)ᴴ * A j)) ∧
  (∀ i j, Commute (A i * (A i)ᴴ) (A j * (A j)ᴴ))

/-- Characterization of `PositivelyCommutes`. -/
@[simp, grind =]
theorem positivelyCommutes_iff {ι m n : Type*} [Fintype m] [Fintype n]
    (A : ι → Matrix m n ℂ) :
    PositivelyCommutes A ↔
      (∀ i j, Commute ((A i)ᴴ * A i) ((A j)ᴴ * A j)) ∧
      (∀ i j, Commute (A i * (A i)ᴴ) (A j * (A j)ᴴ)) := by rfl

/-- Diagonalizing pair `(P, Q)` in the sense of the paper's Lemma (Section 2):
for each `i`, `A_iᴴ A_i = Qᴴ D_i Q` and `A_i A_iᴴ = P D_i Pᴴ` with the same positive
semidefinite diagonal matrix `D_i`. -/
def IsDiagonalizingPair {ι n : Type*} [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (P Q : Matrix.unitaryGroup n ℂ) : Prop :=
  ∀ i, ∃ d : n → ℝ, (∀ k, 0 ≤ d k) ∧
    (A i)ᴴ * A i = (Q : Matrix n n ℂ)ᴴ * Matrix.diagonal (fun k ↦ (d k : ℂ)) *
      (Q : Matrix n n ℂ) ∧
    A i * (A i)ᴴ = (P : Matrix n n ℂ) * Matrix.diagonal (fun k ↦ (d k : ℂ)) *
      (P : Matrix n n ℂ)ᴴ

/-- Characterization of `IsDiagonalizingPair`. -/
@[simp, grind =]
theorem isDiagonalizingPair_iff {ι n : Type*} [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (P Q : Matrix.unitaryGroup n ℂ) :
    IsDiagonalizingPair A P Q ↔
      ∀ i, ∃ d : n → ℝ, (∀ k, 0 ≤ d k) ∧
        (A i)ᴴ * A i = (Q : Matrix n n ℂ)ᴴ * Matrix.diagonal (fun k ↦ (d k : ℂ)) *
          (Q : Matrix n n ℂ) ∧
        A i * (A i)ᴴ = (P : Matrix n n ℂ) * Matrix.diagonal (fun k ↦ (d k : ℂ)) *
          (P : Matrix n n ℂ)ᴴ := by rfl

/-- Simultaneous bi-diagonalizing pair `(P, Q)`: every `Pᴴ A_i Qᴴ` is rectangular-diagonal. -/
def IsBidiagonalizingPair {ι : Type*} {m n : ℕ} (A : ι → Matrix (Fin m) (Fin n) ℂ)
    (P : Matrix.unitaryGroup (Fin m) ℂ) (Q : Matrix.unitaryGroup (Fin n) ℂ) : Prop :=
  ∀ i, IsRectDiagonal ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * A i *
    (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ)

/-- Characterization of `IsBidiagonalizingPair`. -/
@[simp, grind =]
theorem isBidiagonalizingPair_iff {ι : Type*} {m n : ℕ} (A : ι → Matrix (Fin m) (Fin n) ℂ)
    (P : Matrix.unitaryGroup (Fin m) ℂ) (Q : Matrix.unitaryGroup (Fin n) ℂ) :
    IsBidiagonalizingPair A P Q ↔
      ∀ i, IsRectDiagonal ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * A i *
        (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by rfl

/-- Scaled unitary square matrix: `S = Λ U` with `U` unitary and `Λ` nonnegative diagonal
satisfying `Tr(Λ^2) = 1`. -/
def IsScaledUnitary {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℂ) : Prop :=
  ∃ (lam : n → ℝ) (U : Matrix.unitaryGroup n ℂ),
    (∀ l, 0 ≤ lam l) ∧ (∑ l, lam l ^ 2 = 1) ∧
    S = Matrix.diagonal (fun l ↦ (lam l : ℂ)) * (U : Matrix n n ℂ)

/-- Characterization of `IsScaledUnitary`. -/
@[simp, grind =]
theorem isScaledUnitary_iff {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℂ) :
    IsScaledUnitary S ↔
      ∃ (lam : n → ℝ) (U : Matrix.unitaryGroup n ℂ),
        (∀ l, 0 ≤ lam l) ∧ (∑ l, lam l ^ 2 = 1) ∧
        S = Matrix.diagonal (fun l ↦ (lam l : ℂ)) * (U : Matrix n n ℂ) := by rfl

/-- Rectangular generalization of `IsScaledUnitary` for `r × m` matrices: `S = Λ U` where
`Λ` is nonnegative diagonal with `∑ l, lam l ^ 2 = 1` and the rows of `U` on `{l | 0 < lam l}`
are orthonormal (`∀ l₁ l₂, 0 < lam l₁ → 0 < lam l₂ → ...`). -/
def IsRectScaledUnitary {r m : ℕ} (S : Matrix (Fin r) (Fin m) ℂ) : Prop :=
  ∃ (lam : Fin r → ℝ) (U : Matrix (Fin r) (Fin m) ℂ),
    (∀ l, 0 ≤ lam l) ∧ (∑ l, lam l ^ 2 = 1) ∧
    (∀ l₁ l₂, 0 < lam l₁ → 0 < lam l₂ →
      dotProduct (U l₁) (star (U l₂)) = if l₁ = l₂ then 1 else 0) ∧
    S = Matrix.diagonal (fun l ↦ (lam l : ℂ)) * U

/-- Characterization of `IsRectScaledUnitary`. -/
@[simp, grind =]
theorem isRectScaledUnitary_iff {r m : ℕ} (S : Matrix (Fin r) (Fin m) ℂ) :
    IsRectScaledUnitary S ↔
      ∃ (lam : Fin r → ℝ) (U : Matrix (Fin r) (Fin m) ℂ),
        (∀ l, 0 ≤ lam l) ∧ (∑ l, lam l ^ 2 = 1) ∧
        (∀ l₁ l₂, 0 < lam l₁ → 0 < lam l₂ →
          dotProduct (U l₁) (star (U l₂)) = if l₁ = l₂ then 1 else 0) ∧
        S = Matrix.diagonal (fun l ↦ (lam l : ℂ)) * U := by rfl

/-! ### 4. Tripartite, quadripartite, and multipartite matrix sets -/

/-- Tripartite slice matrices `A_i` of `(A_i)_{jk} = ψ i j k`. -/
def tripartiteMatrixSet {dA dB dC : ℕ} (ψ : Fin dA → Fin dB → Fin dC → ℂ)
    (i : Fin dA) : Matrix (Fin dB) (Fin dC) ℂ :=
  Matrix.of fun j k ↦ ψ i j k

/-- Entrywise evaluation of `tripartiteMatrixSet`. -/
@[simp, grind =]
theorem tripartiteMatrixSet_apply {dA dB dC : ℕ} (ψ : Fin dA → Fin dB → Fin dC → ℂ)
    (i : Fin dA) (j : Fin dB) (k : Fin dC) :
    tripartiteMatrixSet ψ i j k = ψ i j k := by rfl

/-- Matrix `S = [diag(Pᴴ A_i Qᴴ)]` whose `i`-th column is `rectDiagVec (Pᴴ A_i Qᴴ)`. -/
def tripartiteDiagMatrix {dA dB dC : ℕ} (ψ : Fin dA → Fin dB → Fin dC → ℂ)
    (P : Matrix.unitaryGroup (Fin dB) ℂ) (Q : Matrix.unitaryGroup (Fin dC) ℂ) :
    Matrix (Fin (min dB dC)) (Fin dA) ℂ :=
  Matrix.of fun l i ↦
    rectDiagVec ((P : Matrix (Fin dB) (Fin dB) ℂ)ᴴ * tripartiteMatrixSet ψ i *
      (Q : Matrix (Fin dC) (Fin dC) ℂ)ᴴ) l

/-- Entrywise evaluation of `tripartiteDiagMatrix`. -/
@[simp, grind =]
theorem tripartiteDiagMatrix_apply {dA dB dC : ℕ} (ψ : Fin dA → Fin dB → Fin dC → ℂ)
    (P : Matrix.unitaryGroup (Fin dB) ℂ) (Q : Matrix.unitaryGroup (Fin dC) ℂ)
    (l : Fin (min dB dC)) (i : Fin dA) :
    tripartiteDiagMatrix ψ P Q l i =
      rectDiagVec ((P : Matrix (Fin dB) (Fin dB) ℂ)ᴴ * tripartiteMatrixSet ψ i *
        (Q : Matrix (Fin dC) (Fin dC) ℂ)ᴴ) l := by rfl

/-- Quadripartite slice matrices `A^{lm}` of `(A^{lm})_{no} = ψ l m n o`. -/
def quadripartiteMatrixSet {dA dB dC dD : ℕ}
    (ψ : Fin dA → Fin dB → Fin dC → Fin dD → ℂ) (p : Fin dA × Fin dB) :
    Matrix (Fin dC) (Fin dD) ℂ :=
  Matrix.of fun n o ↦ ψ p.1 p.2 n o

/-- Entrywise evaluation of `quadripartiteMatrixSet`. -/
@[simp, grind =]
theorem quadripartiteMatrixSet_apply {dA dB dC dD : ℕ}
    (ψ : Fin dA → Fin dB → Fin dC → Fin dD → ℂ) (p : Fin dA × Fin dB)
    (n : Fin dC) (o : Fin dD) :
    quadripartiteMatrixSet ψ p n o = ψ p.1 p.2 n o := by rfl

/-- Quadripartite matrices `D_k = [diag(Pᴴ A^{lm} Qᴴ)_k]`. -/
def quadripartiteSliceMatrices {dA dB dC dD : ℕ}
    (ψ : Fin dA → Fin dB → Fin dC → Fin dD → ℂ)
    (P : Matrix.unitaryGroup (Fin dC) ℂ) (Q : Matrix.unitaryGroup (Fin dD) ℂ)
    (k : Fin (min dC dD)) : Matrix (Fin dA) (Fin dB) ℂ :=
  Matrix.of fun l m ↦
    rectDiagVec ((P : Matrix (Fin dC) (Fin dC) ℂ)ᴴ * quadripartiteMatrixSet ψ (l, m) *
      (Q : Matrix (Fin dD) (Fin dD) ℂ)ᴴ) k

/-- Entrywise evaluation of `quadripartiteSliceMatrices`. -/
@[simp, grind =]
theorem quadripartiteSliceMatrices_apply {dA dB dC dD : ℕ}
    (ψ : Fin dA → Fin dB → Fin dC → Fin dD → ℂ)
    (P : Matrix.unitaryGroup (Fin dC) ℂ) (Q : Matrix.unitaryGroup (Fin dD) ℂ)
    (k : Fin (min dC dD)) (l : Fin dA) (m : Fin dB) :
    quadripartiteSliceMatrices ψ P Q k l m =
      rectDiagVec ((P : Matrix (Fin dC) (Fin dC) ℂ)ᴴ * quadripartiteMatrixSet ψ (l, m) *
        (Q : Matrix (Fin dD) (Fin dD) ℂ)ᴴ) k := by rfl

/-- Literal unit-decomposability predicate from Section 3 (with `rank = 1` and square unitary
`U, V`, used to demonstrate the `README.md#formalization-notes` counterexamples). -/
def IsUnitDecomposableLiteral {r m n : ℕ}
    (D : Fin r → Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∃ (lam : Fin r → ℝ) (U : Matrix (Fin m) (Fin r) ℂ) (V : Matrix (Fin n) (Fin r) ℂ),
    m = r ∧ n = r ∧
    (∀ k, (D k).rank = 1) ∧
    (∀ k, 0 ≤ lam k) ∧
    (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
    (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
    (∀ k l m', D k l m' = (lam k : ℂ) * U l k * V m' k)

/-- Characterization of `IsUnitDecomposableLiteral`. -/
theorem isUnitDecomposableLiteral_iff {r m n : ℕ}
    (D : Fin r → Matrix (Fin m) (Fin n) ℂ) :
    IsUnitDecomposableLiteral D ↔
      ∃ (lam : Fin r → ℝ) (U : Matrix (Fin m) (Fin r) ℂ) (V : Matrix (Fin n) (Fin r) ℂ),
        m = r ∧ n = r ∧
        (∀ k, (D k).rank = 1) ∧
        (∀ k, 0 ≤ lam k) ∧
        (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
        (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
        (∀ k l m', D k l m' = (lam k : ℂ) * U l k * V m' k) := by rfl

/-- Repaired unit-decomposability predicate for quadripartite decomposition: each `D_k`
factors as `λ_k u_k v_kᵀ` with `λ_k ≥ 0`, `∑ λ_k^2 = 1`, and orthonormal `u_k`, `v_k` on
`{k | 0 < lam k}` (so `rank (D_k) ≤ 1`, equal to `1` iff `0 < lam k`). -/
def IsUnitDecomposable {r m n : ℕ} (D : Fin r → Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∃ (lam : Fin r → ℝ) (u : Fin r → Fin m → ℂ) (v : Fin r → Fin n → ℂ),
    (∀ k, 0 ≤ lam k) ∧
    (∑ k, lam k ^ 2 = 1) ∧
    (∀ k₁ k₂, 0 < lam k₁ → 0 < lam k₂ →
      dotProduct (star (u k₁)) (u k₂) = if k₁ = k₂ then 1 else 0) ∧
    (∀ k₁ k₂, 0 < lam k₁ → 0 < lam k₂ →
      dotProduct (star (v k₁)) (v k₂) = if k₁ = k₂ then 1 else 0) ∧
    (∀ k l m', D k l m' = (lam k : ℂ) * u k l * v k m')

/-- Characterization of `IsUnitDecomposable`. -/
@[simp, grind =]
theorem isUnitDecomposable_iff {r m n : ℕ} (D : Fin r → Matrix (Fin m) (Fin n) ℂ) :
    IsUnitDecomposable D ↔
      ∃ (lam : Fin r → ℝ) (u : Fin r → Fin m → ℂ) (v : Fin r → Fin n → ℂ),
        (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k ^ 2 = 1) ∧
        (∀ k₁ k₂, 0 < lam k₁ → 0 < lam k₂ →
          dotProduct (star (u k₁)) (u k₂) = if k₁ = k₂ then 1 else 0) ∧
        (∀ k₁ k₂, 0 < lam k₁ → 0 < lam k₂ →
          dotProduct (star (v k₁)) (v k₂) = if k₁ = k₂ then 1 else 0) ∧
        (∀ k l m', D k l m' = (lam k : ℂ) * u k l * v k m') := by rfl

/-- Complementary index type `S_{i_k, i_{n-1}}` for `k < n - 1`. -/
abbrev ComplPairIdx (n : ℕ) (k : Fin (n - 1)) : Type :=
  {j : Fin n // j.1 ≠ k.1 ∧ j.1 ≠ n - 1}

/-- Recombine a pair `(a, b)` for coordinates `(k, n-1)` with an assignment `s` on the
complementary coordinates `ComplPairIdx n k` (`n ≥ 2`, `k : Fin (n - 1)`). -/
def insertPairIdx {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ} (k : Fin (n - 1))
    (s : ∀ j : ComplPairIdx n k, Fin (d j.1))
    (a : Fin (d ⟨k.1, by omega⟩)) (b : Fin (d ⟨n - 1, by omega⟩)) :
    ∀ j : Fin n, Fin (d j) :=
  fun j ↦
    if hk : j.1 = k.1 then
      cast (congrArg (fun idx ↦ Fin (d idx)) (Fin.ext hk).symm) a
    else if hlast : j.1 = n - 1 then
      cast (congrArg (fun idx ↦ Fin (d idx)) (Fin.ext hlast).symm) b
    else
      s ⟨j, hk, hlast⟩

/-- Evaluation of `insertPairIdx` at coordinate `k`. -/
@[simp]
theorem insertPairIdx_self_left {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ} (k : Fin (n - 1))
    (s : ∀ j : ComplPairIdx n k, Fin (d j.1))
    (a : Fin (d ⟨k.1, by omega⟩)) (b : Fin (d ⟨n - 1, by omega⟩)) :
    insertPairIdx hn k s a b ⟨k.1, by omega⟩ = a := by
  simp [insertPairIdx]

/-- Evaluation of `insertPairIdx` at coordinate `n - 1`. -/
@[simp]
theorem insertPairIdx_self_right {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ} (k : Fin (n - 1))
    (s : ∀ j : ComplPairIdx n k, Fin (d j.1))
    (a : Fin (d ⟨k.1, by omega⟩)) (b : Fin (d ⟨n - 1, by omega⟩)) :
    insertPairIdx hn k s a b ⟨n - 1, by omega⟩ = b := by
  have hne : n - 1 ≠ k.1 := by omega
  simp [insertPairIdx, hne]

/-- Evaluation of `insertPairIdx` at a complementary coordinate `j`. -/
@[simp]
theorem insertPairIdx_compl {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ} (k : Fin (n - 1))
    (s : ∀ j : ComplPairIdx n k, Fin (d j.1))
    (a : Fin (d ⟨k.1, by omega⟩)) (b : Fin (d ⟨n - 1, by omega⟩))
    (j : ComplPairIdx n k) :
    insertPairIdx hn k s a b j.1 = s j := by
  simp [insertPairIdx, j.2.1, j.2.2]

/-- Multipartite matrix slice `A^{S_{i_k, i_{n-1}}}` obtained by fixing `s` on `ComplPairIdx n k`
and varying coordinates `k` and `n - 1`. -/
def multipartiteSlice {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ) (k : Fin (n - 1))
    (s : ∀ j : ComplPairIdx n k, Fin (d j.1)) :
    Matrix (Fin (d ⟨k.1, by omega⟩)) (Fin (d ⟨n - 1, by omega⟩)) ℂ :=
  Matrix.of fun a b ↦ ψ (insertPairIdx hn k s a b)

/-- Entrywise evaluation of `multipartiteSlice`. -/
@[simp, grind =]
theorem multipartiteSlice_apply {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ) (k : Fin (n - 1))
    (s : ∀ j : ComplPairIdx n k, Fin (d j.1))
    (a : Fin (d ⟨k.1, by omega⟩)) (b : Fin (d ⟨n - 1, by omega⟩)) :
    multipartiteSlice hn ψ k s a b = ψ (insertPairIdx hn k s a b) := by rfl

/-- Literal centrality predicate from Section 4 (used to exhibit the `|W⟩` counterexample in
`README.md#formalization-notes`): each slice collection `A_k` is positively commuting with
diagonalizing pair
`(P_k, Q)` sharing a common right unitary `Q` (for equal subsystem dimensions `d_k = d₀`). -/
def IsCentralMatrixFamily {n d₀ : ℕ} (hn : 2 ≤ n)
    (ψ : (∀ _ : Fin n, Fin d₀) → ℂ) : Prop :=
  ∃ (P : Fin (n - 1) → Matrix.unitaryGroup (Fin d₀) ℂ)
    (Q : Matrix.unitaryGroup (Fin d₀) ℂ),
    ∀ k : Fin (n - 1),
      PositivelyCommutes (multipartiteSlice hn ψ k) ∧
      IsDiagonalizingPair (multipartiteSlice hn ψ k) (P k) Q

/-- Characterization of `IsCentralMatrixFamily`. -/
theorem isCentralMatrixFamily_iff {n d₀ : ℕ} (hn : 2 ≤ n)
    (ψ : (∀ _ : Fin n, Fin d₀) → ℂ) :
    IsCentralMatrixFamily hn ψ ↔
      ∃ (P : Fin (n - 1) → Matrix.unitaryGroup (Fin d₀) ℂ)
        (Q : Matrix.unitaryGroup (Fin d₀) ℂ),
        ∀ k : Fin (n - 1),
          PositivelyCommutes (multipartiteSlice hn ψ k) ∧
          IsDiagonalizingPair (multipartiteSlice hn ψ k) (P k) Q := by rfl

/-- Repaired multipartite characterization condition: there exist unitaries `P_k` and a shared
right unitary `Q` simultaneously bi-diagonalizing every slice `A^{S_{i_k, i_{n-1}}}`. -/
def IsSimultaneouslyBidiagonalizableFamily {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ) : Prop :=
  ∃ (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ),
    ∀ k : Fin (n - 1), IsBidiagonalizingPair (multipartiteSlice hn ψ k) (P k) Q

/-- Characterization of `IsSimultaneouslyBidiagonalizableFamily`. -/
@[simp, grind =]
theorem isSimultaneouslyBidiagonalizableFamily_iff {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ) :
    IsSimultaneouslyBidiagonalizableFamily hn ψ ↔
      ∃ (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
        (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ),
        ∀ k : Fin (n - 1), IsBidiagonalizingPair (multipartiteSlice hn ψ k) (P k) Q := by rfl

/-! ### 5. Subsystem partitions and purifications -/

/-- Index type for a partitioned state space grouped by `π : Fin n → Fin m`. -/
abbrev PartitionPartIdx {n m : ℕ} (d : Fin n → ℕ) (π : Fin n → Fin m) (p : Fin m) : Type :=
  ∀ j : {j : Fin n // π j = p}, Fin (d j.1)

/-- Canonical bijection regrouping `(∀ p, PartitionPartIdx d π p)` to `∀ j, Fin (d j)`. -/
def partitionEquiv {n m : ℕ} (d : Fin n → ℕ) (π : Fin n → Fin m) :
    (∀ p : Fin m, PartitionPartIdx d π p) ≃ (∀ j : Fin n, Fin (d j)) where
  toFun f j := f (π j) ⟨j, rfl⟩
  invFun g p j := g j.1
  left_inv f := by
    funext p j
    rcases j with ⟨j, hj⟩
    cases hj
    rfl
  right_inv g := by
    funext j
    rfl

/-- Evaluation of `partitionEquiv`. -/
@[simp, grind =]
theorem partitionEquiv_apply {n m : ℕ} (d : Fin n → ℕ) (π : Fin n → Fin m)
    (f : ∀ p : Fin m, PartitionPartIdx d π p) (j : Fin n) :
    partitionEquiv d π f j = f (π j) ⟨j, rfl⟩ := by rfl

/-- Evaluation of `(partitionEquiv d π).symm`. -/
@[simp, grind =]
theorem partitionEquiv_symm_apply {n m : ℕ} (d : Fin n → ℕ) (π : Fin n → Fin m)
    (g : ∀ j : Fin n, Fin (d j)) (p : Fin m) (j : {j : Fin n // π j = p}) :
    (partitionEquiv d π).symm g p j = g j.1 := by rfl

/-- `ψ : (∀ j, Fin (d j)) → ℂ` viewed as an `m`-partite state under partition `π : Fin n → Fin m`
is Schmidt decomposable of rank `r` with positive coefficients `lam`. -/
def HasPartitionedSchmidtDecompOfRank {n m : ℕ} {d : Fin n → ℕ}
    (π : Fin n → Fin m) (ψ : (∀ j : Fin n, Fin (d j)) → ℂ) (r : ℕ) : Prop :=
  ∃ (lam : Fin r → ℝ) (u : ∀ p : Fin m, Fin r → (PartitionPartIdx d π p → ℂ)),
    (∀ l, 0 < lam l) ∧
    (∀ p, IsOrthonormalVecFamily (u p)) ∧
    (∀ f : ∀ p : Fin m, PartitionPartIdx d π p,
      ψ (partitionEquiv d π f) = ∑ l : Fin r, (lam l : ℂ) * ∏ p : Fin m, u p l (f p))

/-- Characterization of `HasPartitionedSchmidtDecompOfRank`. -/
@[simp, grind =]
theorem hasPartitionedSchmidtDecompOfRank_iff {n m : ℕ} {d : Fin n → ℕ}
    (π : Fin n → Fin m) (ψ : (∀ j : Fin n, Fin (d j)) → ℂ) (r : ℕ) :
    HasPartitionedSchmidtDecompOfRank π ψ r ↔
      ∃ (lam : Fin r → ℝ) (u : ∀ p : Fin m, Fin r → (PartitionPartIdx d π p → ℂ)),
        (∀ l, 0 < lam l) ∧
        (∀ p, IsOrthonormalVecFamily (u p)) ∧
        (∀ f : ∀ p : Fin m, PartitionPartIdx d π p,
          ψ (partitionEquiv d π f) = ∑ l : Fin r, (lam l : ℂ) * ∏ p : Fin m, u p l (f p)) := by
  rfl

/-- Purification predicate: `ψ : α × R → ℂ` purifies `ρ : Matrix α α ℂ` when tracing out the
ancilla system `R` returns `ρ`. -/
def IsPurification {α R : Type*} [Fintype R]
    (ρ : Matrix α α ℂ) (ψ : α × R → ℂ) : Prop :=
  Matrix.partialTraceRight (pureDensity ψ) = ρ

/-- Characterization of `IsPurification`. -/
@[simp, grind =]
theorem isPurification_iff {α R : Type*} [Fintype R]
    (ρ : Matrix α α ℂ) (ψ : α × R → ℂ) :
    IsPurification ρ ψ ↔ Matrix.partialTraceRight (pureDensity ψ) = ρ := by rfl

/-- Any nonzero Schmidt decomposable state has positive Schmidt number. -/
theorem schmidtNumber_pos_of_ne_zero {n : ℕ} {d : Fin n → ℕ}
    {ψ : (∀ k : Fin n, Fin (d k)) → ℂ} (hs : IsSchmidtDecomposable ψ) (hne : ψ ≠ 0) :
    0 < schmidtNumber ψ := by
  by_contra h0
  have hzero : schmidtNumber ψ = 0 := Nat.eq_zero_of_not_pos h0
  have hs0 : HasSchmidtDecompOfRank ψ 0 := hzero ▸ hasSchmidtDecompOfRank_schmidtNumber hs
  obtain ⟨lam, u, _, _, hψ⟩ := hs0
  apply hne
  ext x
  simpa using hψ x

/-- Any normalized Schmidt decomposable state has positive Schmidt number. -/
theorem schmidtNumber_pos_of_isNormalizedVec {n : ℕ} {d : Fin n → ℕ}
    {ψ : (∀ k : Fin n, Fin (d k)) → ℂ} (hs : IsSchmidtDecomposable ψ)
    (hnorm : IsNormalizedVec ψ) : 0 < schmidtNumber ψ := by
  refine schmidtNumber_pos_of_ne_zero hs fun hzero ↦ ?_
  rw [isNormalizedVec_iff, stateNormSq_apply, hzero] at hnorm
  simp at hnorm

end Papers.arxiv_2411_02473
