module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. R. Mishra, Yogesh Kumar, Susanta
   Samanta, Atul Gaur, "A New Algorithm for Computing Branch Number of Non-Singular Matrices
   over Finite Fields", arXiv:2405.07007, https://arxiv.org/abs/2405.07007, DOI:
   https://doi.org/10.1007/978-3-031-71073-5_9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07007.BranchNumber

import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# Involutory and Characteristic-2 Finite-Field Hadamard Matrices

Formalization of Subsection 4.1 ("A Special Type of Non-Singular Matrices") of
Mishra–Kumar–Samanta–Gaur (`arXiv:2405.07007`, lines 623–640).

## Main definitions

- `Papers.arxiv_2405_07007.IsInvolutory`: `M * M = 1`.
- `Papers.arxiv_2405_07007.finPowTwoSplit`, `blockHadamardStep`, `IsBlockHadamard`: recursive
  `2^m × 2^m` finite-field Hadamard matrices `[[U, V], [V, U]]` (Footnote 2).
- `Papers.arxiv_2405_07007.algStepSpecial`, `getBranchNumberSpecialLoop`,
  `getBranchNumberSpecialWith`, `getBranchNumberSpecial`: single-multiplication-per-vector
  variant of Algorithm 1 for involutory and characteristic-2 Hadamard matrices.

## Main results

- `IsInvolutory.hammingNorm_inv_mulVec`: `w_h(M⁻¹ x) = w_h(M x)` for involutory `M`.
- `IsBlockHadamard.comm`: any two `2^m × 2^m` block Hadamard matrices over a commutative semiring
  commute.
- `IsBlockHadamard.mul_self_eq_rowSum_sq_smul_one`: over characteristic `2`,
  `M * M = c ^ 2 • 1` where `c` is the sum of the entries in the first row.
- `IsBlockHadamard.inv_eq_rowSum_sq_inv_smul` and `IsBlockHadamard.hammingNorm_inv_mulVec`:
  for a non-singular characteristic-2 Hadamard matrix, `M⁻¹ = (c ^ 2)⁻¹ • M` and
  `w_h(M⁻¹ x) = w_h(M x)`.
- `diffBranchNumber_eq_sInf_repSet_one_side`,
  `getBranchNumberSpecial_eq_diffBranchNumber_of_isInvolutory`, and
  `getBranchNumberSpecial_eq_diffBranchNumber_of_isBlockHadamard`: one-sided branch number formula
  and correctness of the single-multiplication specialization of Algorithm 1.
-/

public section

namespace Papers.arxiv_2405_07007

open Matrix

section Involutory

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

/-- A square matrix `M` is involutory if `M * M = 1`. -/
def IsInvolutory (M : Matrix ι ι F) : Prop :=
  M * M = 1

/-- Unfolding identity for `IsInvolutory`. -/
theorem IsInvolutory.mul_self {M : Matrix ι ι F} (hM : IsInvolutory M) : M * M = 1 :=
  hM

/-- Every involutory matrix is invertible. -/
theorem IsInvolutory.isUnit {M : Matrix ι ι F} (hM : IsInvolutory M) : IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr (Matrix.isUnit_det_of_right_inverse hM)

/-- Every involutory matrix equals its own inverse (`M⁻¹ = M`). -/
theorem IsInvolutory.inv_eq {M : Matrix ι ι F} (hM : IsInvolutory M) : M⁻¹ = M := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  exact Matrix.right_inv_eq_right_inv (Matrix.mul_nonsing_inv M hdet) hM

/-- The transpose of an involutory matrix is involutory. -/
theorem IsInvolutory.transpose {M : Matrix ι ι F} (hM : IsInvolutory M) : IsInvolutory Mᵀ := by
  unfold IsInvolutory at hM ⊢
  rw [← Matrix.transpose_mul, hM, Matrix.transpose_one]

/-- For an involutory matrix `M`, `w_h(M⁻¹ x) = w_h(M x)` for every vector `x`. -/
theorem IsInvolutory.hammingNorm_inv_mulVec [DecidableEq F] {M : Matrix ι ι F}
    (hM : IsInvolutory M) (x : ι → F) :
    hammingNorm (M⁻¹ *ᵥ x) = hammingNorm (M *ᵥ x) := by
  rw [hM.inv_eq]

end Involutory

section BlockHadamard

/-- Canonical equivalence splitting `Fin (2 ^ (m + 1))` into upper and lower halves of size `2^m`.
-/
def finPowTwoSplit (m : ℕ) : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) where
  toFun
    | Sum.inl i => ⟨i.1, by have := i.2; have hp : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m; omega⟩
    | Sum.inr i =>
      ⟨2 ^ m + i.1, by have := i.2; have hp : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m; omega⟩
  invFun k :=
    if h : k.1 < 2 ^ m then
      Sum.inl ⟨k.1, h⟩
    else
      Sum.inr ⟨k.1 - 2 ^ m, by
        have hk := k.2
        have hp : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
        omega⟩
  left_inv s := by
    cases s with
    | inl i =>
      simp [i.2]
    | inr i =>
      have hge : ¬ 2 ^ m + i.1 < 2 ^ m := by omega
      simp [hge]
  right_inv k := by
    by_cases h : k.1 < 2 ^ m
    · simp [h]
    · simp only [h, dite_false]
      ext
      dsimp
      omega

/-- One recursive Hadamard doubling step `[[U, V], [V, U]]` reindexed to `Fin (2 ^ (m + 1))`. -/
def blockHadamardStep {F : Type*} {m : ℕ}
    (U V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F) :
    Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) F :=
  Matrix.reindex (finPowTwoSplit m) (finPowTwoSplit m) (Matrix.fromBlocks U V V U)

/-- Entrywise formula for `blockHadamardStep U V`. -/
theorem blockHadamardStep_apply {F : Type*} {m : ℕ}
    (U V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F) (i j : Fin (2 ^ (m + 1))) :
    blockHadamardStep U V i j =
      if hi : i.1 < 2 ^ m then
        if hj : j.1 < 2 ^ m then U ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else V ⟨i.1, hi⟩ ⟨j.1 - 2 ^ m, by
          have := j.2; have := pow_succ 2 m; omega⟩
      else
        if hj : j.1 < 2 ^ m then
          V ⟨i.1 - 2 ^ m, by
            have := i.2; have := pow_succ 2 m; omega⟩ ⟨j.1, hj⟩
        else
          U ⟨i.1 - 2 ^ m, by
              have := i.2; have := pow_succ 2 m; omega⟩
            ⟨j.1 - 2 ^ m, by
              have := j.2; have := pow_succ 2 m; omega⟩ := by
  unfold blockHadamardStep
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  unfold finPowTwoSplit
  dsimp only [Equiv.coe_fn_symm_mk]
  split_ifs <;> rfl

/-- Recursive finite-field Hadamard matrix of order `2^m` (Footnote 2, `main.tex:624-628`):
every `1 × 1` matrix is Hadamard, and `[[U, V], [V, U]]` is Hadamard whenever `U` and `V` are. -/
inductive IsBlockHadamard {F : Type*} :
    ∀ {m : ℕ}, Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F → Prop
  | base (M : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) F) : IsBlockHadamard M
  | step {m : ℕ} {U V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F}
      (hU : IsBlockHadamard U) (hV : IsBlockHadamard V) :
      IsBlockHadamard (blockHadamardStep U V)

private lemma fin_pow_zero_eq_zero (i : Fin (2 ^ 0)) : i = ⟨0, by decide⟩ := by
  ext
  have hi : i.1 < 1 := i.2
  omega

private lemma blockHadamardStep_mul {F : Type*} [Semiring F] {m : ℕ}
    (U₁ V₁ U₂ V₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F) :
    blockHadamardStep U₁ V₁ * blockHadamardStep U₂ V₂ =
      blockHadamardStep (U₁ * U₂ + V₁ * V₂) (U₁ * V₂ + V₁ * U₂) := by
  unfold blockHadamardStep
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv _ _ _ (finPowTwoSplit m).symm, Matrix.fromBlocks_multiply]
  congr 1
  ext i j
  cases i <;> cases j <;> simp [add_comm]

private lemma blockHadamardStep_one {F : Type*} [Semiring F] {m : ℕ} :
    blockHadamardStep (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F) 0 =
      (1 : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) F) := by
  unfold blockHadamardStep
  rw [Matrix.fromBlocks_one]
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

private lemma blockHadamardStep_smul {F : Type*} [Semiring F] {m : ℕ} (a : F)
    (U V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F) :
    blockHadamardStep (a • U) (a • V) = a • blockHadamardStep U V := by
  unfold blockHadamardStep
  ext i j
  cases h1 : (finPowTwoSplit m).symm i <;> cases h2 : (finPowTwoSplit m).symm j <;>
    simp [Matrix.reindex_apply, h1, h2]

/-- Every block Hadamard matrix is symmetric (`Mᵀ = M`). -/
theorem IsBlockHadamard.transpose_eq {F : Type*} :
    ∀ {m : ℕ} {M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F},
      IsBlockHadamard M → Mᵀ = M
  | 0, M, .base _ => by
    ext i j
    rw [fin_pow_zero_eq_zero i, fin_pow_zero_eq_zero j]
    rfl
  | m + 1, _, .step hU hV => by
    unfold blockHadamardStep
    ext i j
    cases hsi : (finPowTwoSplit m).symm i with
    | inl a =>
      cases hsj : (finPowTwoSplit m).symm j with
      | inl b =>
        simpa [Matrix.reindex_apply, hsi, hsj] using congr_fun (congr_fun hU.transpose_eq a) b
      | inr b =>
        simpa [Matrix.reindex_apply, hsi, hsj] using congr_fun (congr_fun hV.transpose_eq a) b
    | inr a =>
      cases hsj : (finPowTwoSplit m).symm j with
      | inl b =>
        simpa [Matrix.reindex_apply, hsi, hsj] using congr_fun (congr_fun hV.transpose_eq a) b
      | inr b =>
        simpa [Matrix.reindex_apply, hsi, hsj] using congr_fun (congr_fun hU.transpose_eq a) b

/-- Any two `2^m × 2^m` block Hadamard matrices over a commutative semiring commute. -/
theorem IsBlockHadamard.comm {F : Type*} [CommSemiring F] :
    ∀ {m : ℕ} {A B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F},
      IsBlockHadamard A → IsBlockHadamard B → A * B = B * A
  | 0, A, B, .base _, .base _ => by
    ext i j
    rw [fin_pow_zero_eq_zero i, fin_pow_zero_eq_zero j]
    simp [Matrix.mul_apply, mul_comm]
  | m + 1, _, _, .step (U := U₁) (V := V₁) hU₁ hV₁, .step (U := U₂) (V := V₂) hU₂ hV₂ => by
    rw [blockHadamardStep_mul, blockHadamardStep_mul]
    rw [hU₁.comm hU₂, hV₁.comm hV₂, hU₁.comm hV₂, hV₁.comm hU₂, add_comm (V₂ * U₁)]

/-- Sum of entries in the first row of a `2^m × 2^m` matrix. -/
def firstRowSum {F : Type*} [AddCommMonoid F] {m : ℕ}
    (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F) : F :=
  ∑ j : Fin (2 ^ m), M ⟨0, pow_pos (by omega) m⟩ j

/-- Explicit sum characterization of `firstRowSum`. -/
theorem firstRowSum_eq {F : Type*} [AddCommMonoid F] {m : ℕ}
    (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F) :
    firstRowSum M = ∑ j : Fin (2 ^ m), M ⟨0, pow_pos (by omega) m⟩ j := by
  rfl

private lemma firstRowSum_blockHadamardStep {F : Type*} [AddCommMonoid F] {m : ℕ}
    (U V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F) :
    firstRowSum (blockHadamardStep U V) = firstRowSum U + firstRowSum V := by
  unfold firstRowSum blockHadamardStep
  rw [← Equiv.sum_comp (finPowTwoSplit m), Fintype.sum_sum_type]
  have hzero : (finPowTwoSplit m).symm ⟨0, pow_pos (by omega) (m + 1)⟩ =
      Sum.inl ⟨0, pow_pos (by omega) m⟩ := by
    have hlt : 0 < 2 ^ m := pow_pos (by omega) m
    simp [finPowTwoSplit, hlt]
  have hL : ∀ a₁ : Fin (2 ^ m),
      (Matrix.reindex (finPowTwoSplit m) (finPowTwoSplit m) (Matrix.fromBlocks U V V U))
        ⟨0, pow_pos (by omega) (m + 1)⟩ (finPowTwoSplit m (Sum.inl a₁)) =
      U ⟨0, pow_pos (by omega) m⟩ a₁ := by
    intro a₁
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hzero, Equiv.symm_apply_apply]
    rfl
  have hR : ∀ a₂ : Fin (2 ^ m),
      (Matrix.reindex (finPowTwoSplit m) (finPowTwoSplit m) (Matrix.fromBlocks U V V U))
        ⟨0, pow_pos (by omega) (m + 1)⟩ (finPowTwoSplit m (Sum.inr a₂)) =
      V ⟨0, pow_pos (by omega) m⟩ a₂ := by
    intro a₂
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hzero, Equiv.symm_apply_apply]
    rfl
  simp only [hL, hR]

/-- Over any commutative ring of characteristic `2`, a `2^m × 2^m` block Hadamard matrix satisfies
`M * M = (firstRowSum M) ^ 2 • 1` (`main.tex:629`). -/
theorem IsBlockHadamard.mul_self_eq_rowSum_sq_smul_one {F : Type*} [CommRing F] [CharP F 2] :
    ∀ {m : ℕ} {M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F},
      IsBlockHadamard M → M * M = (firstRowSum M) ^ 2 • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F)
  | 0, M, .base _ => by
    ext i j
    rw [fin_pow_zero_eq_zero i, fin_pow_zero_eq_zero j]
    simp [firstRowSum, Matrix.mul_apply, sq]
  | m + 1, _, .step (U := U) (V := V) hU hV => by
    rw [blockHadamardStep_mul, hU.comm hV]
    have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
    have hzero : V * U + V * U = 0 := by
      ext i j
      change (V * U) i j + (V * U) i j = 0
      rw [← two_mul, h2, zero_mul]
    rw [hzero, hU.mul_self_eq_rowSum_sq_smul_one, hV.mul_self_eq_rowSum_sq_smul_one,
      ← add_smul, firstRowSum_blockHadamardStep]
    have hsq : firstRowSum U ^ 2 + firstRowSum V ^ 2 = (firstRowSum U + firstRowSum V) ^ 2 := by
      have hcalc : (firstRowSum U + firstRowSum V) ^ 2 =
          firstRowSum U ^ 2 + 2 * (firstRowSum U * firstRowSum V) + firstRowSum V ^ 2 := by ring
      rw [hcalc, h2, zero_mul, add_zero]
    rw [hsq]
    have hsmul : blockHadamardStep ((firstRowSum U + firstRowSum V) ^ 2 •
        (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F)) 0 =
        (firstRowSum U + firstRowSum V) ^ 2 •
          blockHadamardStep (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F) 0 := by
      simpa using blockHadamardStep_smul ((firstRowSum U + firstRowSum V) ^ 2)
        (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F) 0
    rw [hsmul, blockHadamardStep_one]

/-- Over a field of characteristic `2`, every non-singular block Hadamard matrix has nonzero
first-row sum `c` and satisfies `M⁻¹ = (c ^ 2)⁻¹ • M` (`main.tex:629`). -/
theorem IsBlockHadamard.inv_eq_rowSum_sq_inv_smul {F : Type*} [Field F] [CharP F 2]
    {m : ℕ} {M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F}
    (hH : IsBlockHadamard M) (hM : IsUnit M) :
    firstRowSum M ≠ 0 ∧ M⁻¹ = (firstRowSum M ^ 2)⁻¹ • M := by
  have hsq := hH.mul_self_eq_rowSum_sq_smul_one
  have hc0 : firstRowSum M ≠ 0 := by
    intro hc
    rw [hc, zero_pow (by omega), zero_smul] at hsq
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
    have h1 : (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F) = 0 := by
      calc (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F)
          = M⁻¹ * (M * M) * M⁻¹ := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hdet, Matrix.one_mul,
                Matrix.mul_nonsing_inv M hdet]
        _ = M⁻¹ * 0 * M⁻¹ := by rw [hsq]
        _ = 0 := by simp
    have h00 := congr_fun (congr_fun h1 ⟨0, pow_pos (by omega) m⟩) ⟨0, pow_pos (by omega) m⟩
    simp at h00
  have hc2 : firstRowSum M ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  have hrinv : M * ((firstRowSum M ^ 2)⁻¹ • M) = 1 := by
    rw [Matrix.mul_smul, hsq, smul_smul, inv_mul_cancel₀ hc2, one_smul]
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  exact ⟨hc0, Matrix.right_inv_eq_right_inv (Matrix.mul_nonsing_inv M hdet) hrinv⟩

/-- Over a field of characteristic `2`, a non-singular block Hadamard matrix satisfies
`w_h(M⁻¹ x) = w_h(M x)` for every vector `x` (`main.tex:629`). -/
theorem IsBlockHadamard.hammingNorm_inv_mulVec {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    {m : ℕ} {M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F}
    (hH : IsBlockHadamard M) (hM : IsUnit M) (x : Fin (2 ^ m) → F) :
    hammingNorm (M⁻¹ *ᵥ x) = hammingNorm (M *ᵥ x) := by
  obtain ⟨hc, hinv⟩ := hH.inv_eq_rowSum_sq_inv_smul hM
  rw [hinv, Matrix.smul_mulVec]
  have hne : (firstRowSum M ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hc)
  have hreg : ∀ _ : Fin (2 ^ m), IsSMulRegular F (firstRowSum M ^ 2)⁻¹ :=
    fun _ _ _ h ↦ mul_left_cancel₀ hne h
  exact hammingNorm_smul hreg (M *ᵥ x)

/-- Over a field of characteristic `2`, a block Hadamard matrix with first-row sum `1` is
involutory. -/
theorem IsBlockHadamard.isInvolutory_of_firstRowSum_eq_one {F : Type*} [Field F] [CharP F 2]
    {m : ℕ} {M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F}
    (hH : IsBlockHadamard M) (hc : firstRowSum M = 1) : IsInvolutory M := by
  unfold IsInvolutory
  rw [hH.mul_self_eq_rowSum_sq_smul_one, hc, one_pow, one_smul]

end BlockHadamard

section OneSidedAlgorithm

variable {F : Type*} [Field F] [DecidableEq F]

/-- When `w_h(M⁻¹ x) = w_h(M x)` for all `x` (in particular for any involutory or non-singular
characteristic-2 Hadamard matrix), Theorem 2 simplifies to a single matrix-vector product `M *ᵥ x`
per representative `x ∈ S_k`. -/
theorem diffBranchNumber_eq_sInf_repSet_one_side {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) F} (hM : IsUnit M)
    (hsym : ∀ x : Fin n → F, hammingNorm (M⁻¹ *ᵥ x) = hammingNorm (M *ᵥ x)) :
    diffBranchNumber M =
      sInf { d : ℕ | ∃ k, 1 ≤ k ∧ k ≤ (n + 1) / 2 ∧
        ∃ x ∈ repSet n F k, weightSum M x = d } := by
  rw [diffBranchNumber_eq_sInf_repSet hn hM]
  congr 1
  ext d
  constructor
  · rintro ⟨k, hk1, hkle, x, hx, rfl⟩
    refine ⟨k, hk1, hkle, x, hx, ?_⟩
    rw [weightSum_eq, weightSum_eq, hsym x, min_self]
  · rintro ⟨k, hk1, hkle, x, hx, rfl⟩
    refine ⟨k, hk1, hkle, x, hx, ?_⟩
    rw [weightSum_eq, weightSum_eq, hsym x, min_self]

/-- Single inner-loop step of the single-multiplication Algorithm 1 variant for involutory or
characteristic-2 Hadamard matrices (Section 4.1, `main.tex:630`). -/
def algStepSpecial {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (k : ℕ) (state : ℕ × ℕ)
    (z : Fin n → F) : ℕ × ℕ :=
  let w := hammingNorm (M *ᵥ z)
  let b := if w + k < state.1 then w + k else state.1
  let r := if b ≤ state.2 then b - 1 else state.2
  (b, r)

/-- Outer loop of the single-multiplication Algorithm 1 variant (Section 4.1). -/
def getBranchNumberSpecialLoop {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (enum : ℕ → List (Fin n → F)) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | _, 0, state => state
  | k, fuel + 1, state =>
      if k ≤ state.2 then
        let state' := (enum k).foldl (algStepSpecial M k) state
        getBranchNumberSpecialLoop M enum (k + 1) fuel state'
      else
        state

/-- Single-multiplication Algorithm 1 variant parameterized by an enumeration `enum` of `S_k`. -/
def getBranchNumberSpecialWith {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (enum : ℕ → List (Fin n → F)) : ℕ :=
  (getBranchNumberSpecialLoop M enum 1 ((n + 1) / 2) (n + 1, (n + 1) / 2)).1

/-- Single-multiplication Algorithm 1 variant over any finite field `F` (Section 4.1). -/
noncomputable def getBranchNumberSpecial [Fintype F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) : ℕ :=
  getBranchNumberSpecialWith M (fun k ↦ (repFinset n F k).toList)

private lemma algStepSpecial_eq_algStep {n : ℕ} {M Minv : Matrix (Fin n) (Fin n) F}
    (hsym : ∀ z : Fin n → F, hammingNorm (Minv *ᵥ z) = hammingNorm (M *ᵥ z))
    (k : ℕ) (state : ℕ × ℕ) (z : Fin n → F) :
    algStepSpecial M k state z = algStep M Minv k state z := by
  rcases state with ⟨b, r⟩
  rw [algStep_eq, hsym z, min_self]
  unfold algStepSpecial
  ext <;> dsimp <;> split_ifs <;> omega

private lemma getBranchNumberSpecialLoop_eq {n : ℕ} {M Minv : Matrix (Fin n) (Fin n) F}
    (hsym : ∀ z : Fin n → F, hammingNorm (Minv *ᵥ z) = hammingNorm (M *ᵥ z))
    (enum : ℕ → List (Fin n → F)) (k fuel : ℕ) (state : ℕ × ℕ) :
    getBranchNumberSpecialLoop M enum k fuel state =
      getBranchNumberLoop M Minv enum k fuel state := by
  induction fuel generalizing k state with
  | zero =>
    rw [getBranchNumberLoop_zero]
    rfl
  | succ fuel ih =>
    rw [getBranchNumberLoop_succ]
    unfold getBranchNumberSpecialLoop
    split_ifs
    · have hfold : (enum k).foldl (algStepSpecial M k) state =
          (enum k).foldl (algStep M Minv k) state := by
        congr 1
        funext st z
        exact algStepSpecial_eq_algStep hsym k st z
      rw [hfold]
      exact ih (k + 1) _
    · rfl

/-- Correctness of the single-multiplication Algorithm 1 variant for every involutory matrix
`M ∈ M_n(F)` (`n ≥ 1`). -/
theorem getBranchNumberSpecial_eq_diffBranchNumber_of_isInvolutory [Fintype F] {n : ℕ}
    (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) F} (hM : IsInvolutory M) :
    getBranchNumberSpecial M = diffBranchNumber M := by
  have heq : getBranchNumberSpecial M = getBranchNumber M := by
    rw [getBranchNumber_eq_getBranchNumberWith, getBranchNumberWith_eq]
    unfold getBranchNumberSpecial getBranchNumberSpecialWith
    rw [getBranchNumberSpecialLoop_eq hM.hammingNorm_inv_mulVec]
  rw [heq]
  exact getBranchNumber_eq_diffBranchNumber hn hM.isUnit

/-- Correctness of the single-multiplication Algorithm 1 variant for every non-singular
characteristic-2 block Hadamard matrix `M ∈ M_{2^m}(F)`. -/
theorem getBranchNumberSpecial_eq_diffBranchNumber_of_isBlockHadamard [Fintype F] [CharP F 2]
    {m : ℕ} {M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F}
    (hH : IsBlockHadamard M) (hM : IsUnit M) :
    getBranchNumberSpecial M = diffBranchNumber M := by
  have heq : getBranchNumberSpecial M = getBranchNumber M := by
    rw [getBranchNumber_eq_getBranchNumberWith, getBranchNumberWith_eq]
    unfold getBranchNumberSpecial getBranchNumberSpecialWith
    rw [getBranchNumberSpecialLoop_eq (hH.hammingNorm_inv_mulVec hM)]
  rw [heq]
  exact getBranchNumber_eq_diffBranchNumber (Nat.one_le_two_pow) hM

end OneSidedAlgorithm

end Papers.arxiv_2405_07007
