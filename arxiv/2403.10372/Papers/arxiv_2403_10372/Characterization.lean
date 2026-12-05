module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Kumar, P. R. Mishra, Susanta
   Samanta, Kishan Chand Gupta, Atul Gaur, "Construction of all MDS and involutory MDS
   matrices", arXiv:2403.10372, https://arxiv.org/abs/2403.10372, DOI:
   https://doi.org/10.3934/amc.2024033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10372.Defs

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Characterization of MDS and Involutory MDS Matrices (Section 3)

This module formalizes the main structural theorems, corollaries, remarks, and algorithms of
Section 3 of Kumar, Mishra, Samanta, Gupta, and Gaur,
*"Construction of all MDS and involutory MDS matrices"* (`arXiv:2403.10372`,
DOI `10.3934/amc.2024033`).

## Main definitions

* `Papers.arxiv_2403_10372.phiEquiv`: the bijection `Φ : 𝒮_n(F) ≃ 𝒯_n(F)` from Theorem 2
  (`thm:1`).
* `Papers.arxiv_2403_10372.IsRepInvolutoryLiftable`: the condition of Theorem 3 (`thm:2`)
  that a nonsingular representative matrix `M₁` admits `α : Fin n → F*` with
  `M₁⁻¹ i j = α i * α j * M₁ i j`.
* `Papers.arxiv_2403_10372.algorithm1Set` and `Papers.arxiv_2403_10372.algorithm2Set`:
  the sets of matrices produced by Algorithm 1 (`Revised_Algorithm_1`) and Algorithm 2
  (`Algorithm_2`).

## Main results

* `existsUnique_repTriple` and `card_mdsMatrix_eq_pow_mul_card_repMDS`: Theorem 2 (`thm:1`)
  and the `(q - 1)^(2n - 1)` counting factorization (`main.tex:748`).
* `not_isInvolutory_of_isRepMatrix_two`, `not_isInvolutory_of_isRepMatrix_three`,
  `not_isInvolutory_of_isRepMatrix_even_char_two`: exact regimes where Remark 2
  (`Remark:M1_not_involutory`) holds (the `5 × 5` counterexample over `𝔽_{2^4}` is proved in
  `Papers.arxiv_2403_10372.Examples`).
* `isInvolutory_phiMap_iff`, `exists_involutory_phiMap_iff`,
  `card_involutoryMDS_eq_pow_mul_card_repInvolutoryMDS_char_two`: Theorem 3 (`thm:2`) and the
  characteristic-`2` `(q - 1)^(n - 1)` involutory counting factorization (`main.tex:820`).
* `IsInvolutory.rep_diag_div_isQuadraticResidue` and `IsInvolutory.rep_inv_div_symm`:
  Corollary 1 (`main.tex:315-324`).
* `det_repMatrix_eq_det_sub_allOnes`: determinant identity `|M₁| = |R - U|` (`main.tex:351-360`).
* `IsMDSMatrix.satisfiesRepConditions`: Theorem 4 (`thm:3`, `main.tex:328-361`).
* `SatisfiesRepConditions.det_submatrix_ne_zero_of_mem`: Theorem 5 (`thm:4`, `main.tex:366-391`).
* `isMDSMatrix_repMatrix_iff_of_le_four`, `isMDSMatrix_repMatrix_iff_two`, `_three`, `_four`:
  Corollary 2 (`cor:2`, `main.tex:393-398`).
* `algorithm1Set_eq_mdsSet` and `algorithm2Set_eq_involutoryMDSSet`: soundness and completeness
  of Algorithms 1 and 2 (`main.tex:427-536`).
* `exists_satisfiesRepConditions_not_isMDSMatrix_five`: constructive `5 × 5` witness over
  `ZMod 13` for Remark 3 (`Remark_iff_condition`, `main.tex:400-402`).
-/

public section

namespace Papers.arxiv_2403_10372

open scoped Matrix

/-! ### Theorem 2 (`thm:1`): Unique factorization `M = D₁ M₁ D₂` and bijection `Φ` -/

section UniqueFactorization

variable {F : Type*} [Field F]

/-- Every matrix `Φ(D₁, D₂, M₁)` has all nonzero entries. -/
theorem hasAllNonzeroEntries_phiMap {n : ℕ} [NeZero n] (t : RepTriple n F) :
    HasAllNonzeroEntries (phiMap t) := by
  rw [hasAllNonzeroEntries_iff]
  intro i j
  rw [phiMap_apply]
  exact mul_ne_zero (mul_ne_zero (t.lam_ne_zero i) (t.isRep.entry_ne_zero i j)) (t.theta_ne_zero j)

/-- Explicit inverse of `Φ` constructing the unique triple `(D₁, D₂, M₁)` for any matrix `M`
with all nonzero entries (`main.tex:174-182`). -/
def repTripleOfMatrix {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) F)
    (hM : HasAllNonzeroEntries M) : RepTriple n F where
  lam := fun i ↦ M i 0
  theta := fun j ↦ (M 0 0)⁻¹ * M 0 j
  lam_ne_zero := fun i ↦ hM.apply_ne_zero i 0
  theta_ne_zero := fun j ↦ mul_ne_zero (inv_ne_zero (hM.apply_ne_zero 0 0)) (hM.apply_ne_zero 0 j)
  theta_zero := inv_mul_cancel₀ (hM.apply_ne_zero 0 0)
  mat := Matrix.of fun i j ↦ (M i 0)⁻¹ * M i j * M 0 0 * (M 0 j)⁻¹
  isRep := by
    rw [isRepMatrix_iff, hasAllNonzeroEntries_iff]
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (inv_ne_zero (hM.apply_ne_zero i 0)) (hM.apply_ne_zero i j))
          (hM.apply_ne_zero 0 0))
        (inv_ne_zero (hM.apply_ne_zero 0 j))
    · simp only [Matrix.of_apply]
      have h00 : M 0 0 ≠ 0 := hM.apply_ne_zero 0 0
      have h0j : M 0 j ≠ 0 := hM.apply_ne_zero 0 j
      field_simp
    · simp only [Matrix.of_apply]
      have h00 : M 0 0 ≠ 0 := hM.apply_ne_zero 0 0
      have hi0 : M i 0 ≠ 0 := hM.apply_ne_zero i 0
      field_simp

/-- `Φ` is a left inverse to `repTripleOfMatrix`. -/
theorem phiMap_repTripleOfMatrix {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) F)
    (hM : HasAllNonzeroEntries M) : phiMap (repTripleOfMatrix M hM) = M := by
  ext i j
  simp only [phiMap_apply, repTripleOfMatrix, Matrix.of_apply]
  have h00 : M 0 0 ≠ 0 := hM.apply_ne_zero 0 0
  have hi0 : M i 0 ≠ 0 := hM.apply_ne_zero i 0
  have h0j : M 0 j ≠ 0 := hM.apply_ne_zero 0 j
  field_simp

/-- `repTripleOfMatrix` is a left inverse to `Φ`. -/
theorem repTripleOfMatrix_phiMap {n : ℕ} [NeZero n] (t : RepTriple n F) :
    repTripleOfMatrix (phiMap t) (hasAllNonzeroEntries_phiMap t) = t := by
  ext i j
  · simp [repTripleOfMatrix, phiMap_apply, t.isRep.zero_right i, t.theta_zero]
  · simp only [repTripleOfMatrix, phiMap_apply, t.isRep.zero_left i, t.isRep.zero_left 0,
      t.theta_zero, mul_one]
    exact inv_mul_cancel_left₀ (t.lam_ne_zero 0) (t.theta i)
  · simp only [repTripleOfMatrix, Matrix.of_apply, phiMap_apply, t.isRep.zero_right i,
      t.isRep.zero_left j, t.isRep.zero_left 0, t.theta_zero, mul_one]
    have hli : t.lam i ≠ 0 := t.lam_ne_zero i
    have hl0 : t.lam 0 ≠ 0 := t.lam_ne_zero 0
    have htj : t.theta j ≠ 0 := t.theta_ne_zero j
    field_simp

/-- **Theorem 2** (`thm:1`, `main.tex:170-213`): every `n × n` matrix `M` (`n ≥ 1`) with all
nonzero entries admits a unique factorization `M = D₁ * M₁ * D₂`, where `D₁` and `D₂` are
nonsingular diagonal matrices with `D₂ 0 0 = 1` and `M₁` is a representative matrix. -/
theorem existsUnique_repTriple {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) F)
    (hM : HasAllNonzeroEntries M) : ∃! t : RepTriple n F, phiMap t = M := by
  refine ⟨repTripleOfMatrix M hM, phiMap_repTripleOfMatrix M hM, fun t ht ↦ ?_⟩
  rw [← repTripleOfMatrix_phiMap t]
  subst ht
  rfl

end UniqueFactorization

/-- **Correspondence `Φ : 𝒮_n(F) ≃ 𝒯_n(F)`** (`main.tex:215`): one-to-one correspondence between
`RepTriple n F` and `n × n` matrices with all nonzero entries. -/
def phiEquiv (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    RepTriple n F ≃ { M : Matrix (Fin n) (Fin n) F // HasAllNonzeroEntries M } where
  toFun := fun t ↦ ⟨phiMap t, hasAllNonzeroEntries_phiMap t⟩
  invFun := fun M ↦ repTripleOfMatrix M.1 M.2
  left_inv := repTripleOfMatrix_phiMap
  right_inv := fun M ↦ Subtype.ext (phiMap_repTripleOfMatrix M.1 M.2)

/-- `Φ(D₁, D₂, M₁)` is MDS if and only if its representative matrix `M₁` is MDS. -/
theorem isMDSMatrix_phiMap_iff {F : Type*} [Field F] {n : ℕ} [NeZero n] (t : RepTriple n F) :
    IsMDSMatrix (phiMap t) ↔ IsMDSMatrix t.mat := by
  rw [phiMap_eq]
  exact isMDSMatrix_diagonal_mul_mul_diagonal_iff t.mat t.lam_ne_zero t.theta_ne_zero

/-- Every `n × n` MDS matrix (`n ≥ 1`) corresponds uniquely to a tuple `(lam, theta', M₁)` where
`lam : Fin n → Fˣ`, `theta' : {j : Fin n // j ≠ 0} → Fˣ`, and `M₁` is a representative MDS matrix.
-/
def mdsMatrixEquiv (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    { M : Matrix (Fin n) (Fin n) F // IsMDSMatrix M } ≃
      (Fin n → Fˣ) × ({ j : Fin n // j ≠ 0 } → Fˣ) ×
        { M : Matrix (Fin n) (Fin n) F // IsRepMatrix M ∧ IsMDSMatrix M } where
  toFun := fun M ↦
    let t := repTripleOfMatrix M.1 M.2.hasAllNonzeroEntries
    have hmds : IsMDSMatrix t.mat :=
      (isMDSMatrix_phiMap_iff t).mp (by rw [phiMap_repTripleOfMatrix]; exact M.2)
    ⟨fun i ↦ Units.mk0 (t.lam i) (t.lam_ne_zero i),
     fun j ↦ Units.mk0 (t.theta j.1) (t.theta_ne_zero j.1),
     ⟨t.mat, t.isRep, hmds⟩⟩
  invFun := fun ⟨lam, theta', M₁⟩ ↦
    let t : RepTriple n F :=
      { lam := fun i ↦ (lam i : F)
        theta := fun j ↦ if h : j = 0 then 1 else (theta' ⟨j, h⟩ : F)
        lam_ne_zero := fun i ↦ (lam i).ne_zero
        theta_ne_zero := fun j ↦ by
          by_cases h : j = 0
          · simp [h]
          · simp [h, (theta' ⟨j, h⟩).ne_zero]
        theta_zero := by simp
        mat := M₁.1
        isRep := M₁.2.1 }
    ⟨phiMap t, (isMDSMatrix_phiMap_iff t).mpr M₁.2.2⟩
  left_inv := fun M ↦ by
    apply Subtype.ext
    set t := repTripleOfMatrix M.1 M.2.hasAllNonzeroEntries
    change phiMap _ = M.1
    trans phiMap t
    · congr 1
      ext i j
      · rfl
      · by_cases h : i = 0
        · subst h; simp [t, t.theta_zero]
        · simp [t, h]
      · rfl
    · exact phiMap_repTripleOfMatrix M.1 _
  right_inv := fun ⟨lam, theta', M₁⟩ ↦ by
    set t : RepTriple n F :=
      { lam := fun i ↦ (lam i : F)
        theta := fun j ↦ if h : j = 0 then 1 else (theta' ⟨j, h⟩ : F)
        lam_ne_zero := fun i ↦ (lam i).ne_zero
        theta_ne_zero := fun j ↦ by
          by_cases h : j = 0
          · simp [h]
          · simp [h, (theta' ⟨j, h⟩).ne_zero]
        theta_zero := by simp
        mat := M₁.1
        isRep := M₁.2.1 }
    have ht : repTripleOfMatrix (phiMap t)
        ((isMDSMatrix_phiMap_iff t).mpr M₁.2.2).hasAllNonzeroEntries = t :=
      repTripleOfMatrix_phiMap t
    refine Prod.ext (funext fun i ↦ Units.ext ?_)
      (Prod.ext (funext fun j ↦ Units.ext ?_) (Subtype.ext ?_))
    · simpa [t] using congrFun (congrArg RepTriple.lam ht) i
    · simpa [t, j.2] using congrFun (congrArg RepTriple.theta ht) j.1
    · simpa [t] using congrArg RepTriple.mat ht

section UniqueFactorization

variable {F : Type*} [Field F]

/-- **Counting factorization for MDS matrices** (`main.tex:748`): over a finite field `F` of order
`q`, the number of `n × n` MDS matrices (`n ≥ 1`) equals `(q - 1)^(2n - 1)` times the number of
`n × n` representative MDS matrices. -/
theorem card_mdsMatrix_eq_pow_mul_card_repMDS [Fintype F] {n : ℕ} [NeZero n] :
    Nat.card { M : Matrix (Fin n) (Fin n) F // IsMDSMatrix M } =
      (Fintype.card F - 1) ^ (2 * n - 1) *
        Nat.card { M : Matrix (Fin n) (Fin n) F // IsRepMatrix M ∧ IsMDSMatrix M } := by
  classical
  have h1 := Nat.card_congr (mdsMatrixEquiv n F)
  rw [Nat.card_prod, Nat.card_prod] at h1
  have hc1 : Nat.card (Fin n → Fˣ) = (Fintype.card F - 1) ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_units, Fintype.card_fin]
  have hsub : Fintype.card { j : Fin n // j ≠ 0 } = n - 1 := by
    have hcard := Fintype.card_subtype_compl (fun j : Fin n ↦ j = 0)
    have h0 : Fintype.card { j : Fin n // j = 0 } = 1 := by simp
    rw [Fintype.card_fin, h0] at hcard
    exact hcard
  have hc2 : Nat.card ({ j : Fin n // j ≠ 0 } → Fˣ) = (Fintype.card F - 1) ^ (n - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_units, hsub]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hexp : n + (n - 1) = 2 * n - 1 := by omega
  rw [h1, hc1, hc2, ← mul_assoc, ← pow_add, hexp]

end UniqueFactorization

/-! ### Remark 2 (`Remark:M1_not_involutory`): Positive non-involutory regimes for `M₁` -/

section Remark2Positive

variable {F : Type*} [Field F]

/-- No `2 × 2` representative matrix over any field is involutory (since `(M₁^2)_{0,0} = 2 ≠ 1`). -/
theorem not_isInvolutory_of_isRepMatrix_two {M₁ : Matrix (Fin 2) (Fin 2) F}
    (hrep : IsRepMatrix M₁) : ¬ IsInvolutory M₁ := by
  intro hinv
  have h00 := congrFun (congrFun hinv.mul_self 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hrep.zero_left, hrep.zero_right,
    Matrix.one_apply_eq, mul_one] at h00
  have h10 : (1 : F) = 0 := by
    have := congrArg (· - 1) h00
    simp at this
  exact one_ne_zero h10

/-- No `3 × 3` representative matrix over any field is involutory. -/
theorem not_isInvolutory_of_isRepMatrix_three {M₁ : Matrix (Fin 3) (Fin 3) F}
    (hrep : IsRepMatrix M₁) : ¬ IsInvolutory M₁ := by
  intro hinv
  have h00 := congrFun (congrFun hinv.mul_self 0) 0
  have h01 := congrFun (congrFun hinv.mul_self 0) 1
  have h10 := congrFun (congrFun hinv.mul_self 1) 0
  have h11 := congrFun (congrFun hinv.mul_self 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_three, hrep.zero_left, hrep.zero_right,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0), mul_one, one_mul] at h00 h01 h10 h11
  have h2 : (2 : F) = 0 := by
    have : (1 : F) + 1 + 1 - 1 = 1 - 1 := congrArg (· - 1) h00
    calc
      (2 : F) = 1 + 1 + 1 - 1 := by ring
      _ = 1 - 1 := this
      _ = 0 := sub_self 1
  have hbc : M₁ 1 2 = M₁ 2 1 := by
    have h1 : M₁ 1 2 = -(1 + M₁ 1 1) := eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using h10)
    have h2' : M₁ 2 1 = -(1 + M₁ 1 1) :=
      eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using h01)
    rw [h1, h2']
  have hsq : M₁ 1 2 * M₁ 2 1 = 1 + M₁ 1 1 * M₁ 1 1 := by
    have h1 : M₁ 1 2 = -(1 + M₁ 1 1) := eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using h10)
    rw [← hbc, h1]
    have : (-(1 + M₁ 1 1)) * (-(1 + M₁ 1 1)) = 1 + 2 * M₁ 1 1 + M₁ 1 1 * M₁ 1 1 := by ring
    rw [this, h2, zero_mul, add_zero]
  rw [hsq] at h11
  have hzero : (2 : F) * (1 + M₁ 1 1 * M₁ 1 1) = 1 := by
    calc
      (2 : F) * (1 + M₁ 1 1 * M₁ 1 1) = 1 + M₁ 1 1 * M₁ 1 1 + (1 + M₁ 1 1 * M₁ 1 1) := by ring
      _ = 1 := h11
  rw [h2, zero_mul] at hzero
  exact zero_ne_one hzero

/-- Over a field of characteristic `2`, no representative matrix of even positive order `2k`
is involutory (since `(M₁^2)_{0,0} = 2k = 0 ≠ 1`). -/
theorem not_isInvolutory_of_isRepMatrix_even_char_two [CharP F 2] {k : ℕ} [NeZero (2 * k)]
    {M₁ : Matrix (Fin (2 * k)) (Fin (2 * k)) F} (hrep : IsRepMatrix M₁) :
    ¬ IsInvolutory M₁ := by
  intro hinv
  have h00 := congrFun (congrFun hinv.mul_self 0) 0
  simp only [Matrix.mul_apply, hrep.zero_left, hrep.zero_right, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Matrix.one_apply_eq] at h00
  have hzero : ((2 * k : ℕ) : F) = 0 := by
    rw [Nat.cast_mul, CharP.cast_eq_zero F 2, zero_mul]
  rw [hzero] at h00
  exact zero_ne_one h00

end Remark2Positive

/-! ### Theorem 3 (`thm:2`) & Corollary 1: Involutory characterization -/

section InvolutoryCharacterization

variable {F : Type*} [Field F]

/-- Condition of **Theorem 3** (`thm:2`, `main.tex:227-237`): a nonsingular representative matrix
`M₁` admits nonzero scalars `αᵢ` such that `(M₁⁻¹)_{i,j} = αᵢ αⱼ (M₁)_{i,j}` for all `i, j`. -/
def IsRepInvolutoryLiftable {n : ℕ} (M₁ : Matrix (Fin n) (Fin n) F) : Prop :=
  M₁.det ≠ 0 ∧ ∃ α : Fin n → F, (∀ i, α i ≠ 0) ∧ ∀ i j, M₁⁻¹ i j = α i * α j * M₁ i j

/-- Characterization of `IsRepInvolutoryLiftable`. -/
theorem isRepInvolutoryLiftable_iff {n : ℕ} (M₁ : Matrix (Fin n) (Fin n) F) :
    IsRepInvolutoryLiftable M₁ ↔
      M₁.det ≠ 0 ∧ ∃ α : Fin n → F, (∀ i, α i ≠ 0) ∧ ∀ i j, M₁⁻¹ i j = α i * α j * M₁ i j :=
  Iff.rfl

/-- **Theorem 3** (`thm:2`, `main.tex:227-313`): for a triple `t = (D₁, D₂, M₁)` with `M₁`
nonsingular, `Φ(D₁, D₂, M₁)` is involutory if and only if there exist `αᵢ ∈ F*` such that
`(M₁⁻¹)_{i,j} = αᵢ αⱼ (M₁)_{i,j}` for all `i, j`, and `D₁`, `D₂` take the form
`D₁ = Diag(α₁, λ₂, …, λₙ)` and `D₂ = Diag(1, α₂/λ₂, …, αₙ/λₙ)`. -/
theorem isInvolutory_phiMap_iff {n : ℕ} [NeZero n] (t : RepTriple n F)
    (hdet : t.mat.det ≠ 0) :
    IsInvolutory (phiMap t) ↔
      ∃ α : Fin n → F, (∀ i, α i ≠ 0) ∧
        (∀ i j, t.mat⁻¹ i j = α i * α j * t.mat i j) ∧
        t.lam 0 = α 0 ∧ ∀ i : Fin n, i ≠ 0 → t.theta i = α i / t.lam i := by
  have hdetU : IsUnit t.mat.det := isUnit_iff_ne_zero.mpr hdet
  constructor
  · intro hinv
    let D₁ := Matrix.diagonal t.lam
    let D₂ := Matrix.diagonal t.theta
    let D₁inv := Matrix.diagonal (fun i ↦ (t.lam i)⁻¹)
    have hD₁_mul : D₁inv * D₁ = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with i
      exact inv_mul_cancel₀ (t.lam_ne_zero i)
    have hsq : D₁ * t.mat * D₂ * (D₁ * t.mat * D₂) = 1 := by
      simpa only [D₁, D₂, phiMap_eq] using hinv.mul_self
    have hstep : t.mat * (D₂ * D₁ * t.mat * D₂ * D₁) = 1 := by
      calc
        t.mat * (D₂ * D₁ * t.mat * D₂ * D₁)
          = D₁inv * (D₁ * t.mat * D₂ * (D₁ * t.mat * D₂)) * D₁ := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc D₁inv D₁, hD₁_mul, Matrix.one_mul]
        _ = D₁inv * 1 * D₁ := by rw [hsq]
        _ = 1 := by rw [Matrix.mul_one, hD₁_mul]
    have hinv_eq : t.mat⁻¹ = D₂ * D₁ * t.mat * D₂ * D₁ := by
      have hm := congrArg (t.mat⁻¹ * ·) hstep
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetU, Matrix.one_mul,
        Matrix.mul_one] at hm
      exact hm.symm
    let α : Fin n → F := fun i ↦ t.lam i * t.theta i
    refine ⟨α, fun i ↦ mul_ne_zero (t.lam_ne_zero i) (t.theta_ne_zero i),
      fun i j ↦ ?_, ?_, fun i _ ↦ ?_⟩
    · have hij := congrFun (congrFun hinv_eq i) j
      simp only [D₁, D₂, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.mul_assoc] at hij
      rw [hij]
      simp only [α]
      ring
    · simp [α, t.theta_zero]
    · simp only [α]
      exact (mul_div_cancel_left₀ (t.theta i) (t.lam_ne_zero i)).symm
  · rintro ⟨α, hα, hmat, hlam0, htheta⟩
    have hprod : ∀ i : Fin n, t.lam i * t.theta i = α i := by
      intro i
      by_cases hi : i = 0
      · subst hi; rw [t.theta_zero, mul_one, hlam0]
      · rw [htheta i hi, mul_div_cancel₀ _ (t.lam_ne_zero i)]
    rw [isInvolutory_iff_mul_self]
    ext i j
    rw [Matrix.mul_apply]
    have hterm : ∀ k : Fin n,
        phiMap t i k * phiMap t k j = (t.lam i * (t.lam j)⁻¹) * (t.mat i k * t.mat⁻¹ k j) := by
      intro k
      rw [phiMap_apply, phiMap_apply, hmat k j]
      have hk := hprod k
      have hj := hprod j
      have hlj : t.lam j ≠ 0 := t.lam_ne_zero j
      have hαj : α j ≠ 0 := hα j
      have htj : t.theta j = α j * (t.lam j)⁻¹ := by
        rw [← hj]
        field_simp
      rw [htj]
      calc
        t.lam i * t.mat i k * t.theta k * (t.lam k * t.mat k j * (α j * (t.lam j)⁻¹))
          = (t.lam i * (t.lam j)⁻¹) * (t.mat i k * ((t.lam k * t.theta k) * α j * t.mat k j)) := by
            ring
        _ = (t.lam i * (t.lam j)⁻¹) * (t.mat i k * (α k * α j * t.mat k j)) := by rw [hk]
    simp_rw [hterm, ← Finset.mul_sum]
    have hmul1 : (t.mat * t.mat⁻¹) i j = (1 : Matrix (Fin n) (Fin n) F) i j := by
      rw [Matrix.mul_nonsing_inv _ hdetU]
    rw [Matrix.mul_apply] at hmul1
    rw [hmul1]
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (t.lam_ne_zero i)]
    · simp [hij]

/-- **Theorem 3 (existence form)** (`thm:2`, `main.tex:227-237`): a nonsingular representative
matrix `M₁` lifts to an involutory matrix `Φ(D₁, D₂, M₁)` if and only if
`IsRepInvolutoryLiftable M₁`. -/
theorem exists_involutory_phiMap_iff {n : ℕ} [NeZero n] {M₁ : Matrix (Fin n) (Fin n) F}
    (hrep : IsRepMatrix M₁) (hdet : M₁.det ≠ 0) :
    (∃ t : RepTriple n F, t.mat = M₁ ∧ IsInvolutory (phiMap t)) ↔
      IsRepInvolutoryLiftable M₁ := by
  constructor
  · rintro ⟨t, rfl, hinv⟩
    obtain ⟨α, hα, hmat, -, -⟩ := (isInvolutory_phiMap_iff t hdet).mp hinv
    exact ⟨hdet, α, hα, hmat⟩
  · rintro ⟨-, α, hα, hmat⟩
    let t : RepTriple n F :=
      { lam := fun i ↦ if i = 0 then α 0 else 1
        theta := fun j ↦ if j = 0 then 1 else α j
        lam_ne_zero := fun i ↦ by split_ifs <;> [exact hα 0; exact one_ne_zero]
        theta_ne_zero := fun j ↦ by split_ifs <;> [exact one_ne_zero; exact hα j]
        theta_zero := by simp
        mat := M₁
        isRep := hrep }
    refine ⟨t, rfl, (isInvolutory_phiMap_iff t hdet).mpr ⟨α, hα, hmat, by simp [t], ?_⟩⟩
    intro i hi
    simp [t, hi]

/-- **Corollary 1, Part 1** (`main.tex:315-324`): if `Φ(D₁, D₂, M₁)` is involutory, then
`d_{i,i} / c_{i,i} ∈ QR(F)` for all `i`, and in particular `d_{0,0} ∈ QR(F)`. -/
theorem IsInvolutory.rep_diag_div_isQuadraticResidue {n : ℕ} [NeZero n] {t : RepTriple n F}
    (hdet : t.mat.det ≠ 0) (hinv : IsInvolutory (phiMap t)) (i : Fin n) :
    IsQuadraticResidue (t.mat⁻¹ i i / t.mat i i) := by
  obtain ⟨α, hα, hmat, -, -⟩ := (isInvolutory_phiMap_iff t hdet).mp hinv
  refine isQuadraticResidue_of_sq (hα i) ?_
  rw [hmat i i, mul_div_cancel_right₀ _ (t.isRep.entry_ne_zero i i), sq]

/-- Special case of Corollary 1, Part 1: `(M₁⁻¹)_{0,0} ∈ QR(F)`. -/
theorem IsInvolutory.rep_inv_zero_zero_isQuadraticResidue {n : ℕ} [NeZero n] {t : RepTriple n F}
    (hdet : t.mat.det ≠ 0) (hinv : IsInvolutory (phiMap t)) :
    IsQuadraticResidue (t.mat⁻¹ 0 0) := by
  have h := hinv.rep_diag_div_isQuadraticResidue hdet 0
  rwa [t.isRep.zero_left 0, div_one] at h

/-- **Corollary 1, Part 2** (`main.tex:315-324`): if `Φ(D₁, D₂, M₁)` is involutory, then
`d_{i,j} / c_{i,j} = d_{j,i} / c_{j,i}` for all `i, j`. -/
theorem IsInvolutory.rep_inv_div_symm {n : ℕ} [NeZero n] {t : RepTriple n F}
    (hdet : t.mat.det ≠ 0) (hinv : IsInvolutory (phiMap t)) (i j : Fin n) :
    t.mat⁻¹ i j / t.mat i j = t.mat⁻¹ j i / t.mat j i := by
  obtain ⟨α, _, hmat, -, -⟩ := (isInvolutory_phiMap_iff t hdet).mp hinv
  rw [hmat i j, hmat j i, mul_div_cancel_right₀ _ (t.isRep.entry_ne_zero i j),
    mul_div_cancel_right₀ _ (t.isRep.entry_ne_zero j i), mul_comm]

/-- Special case of Corollary 1, Part 2: `(M₁⁻¹)_{i,0} = (M₁⁻¹)_{0,i}` for all `i`. -/
theorem IsInvolutory.rep_inv_zero_symm {n : ℕ} [NeZero n] {t : RepTriple n F}
    (hdet : t.mat.det ≠ 0) (hinv : IsInvolutory (phiMap t)) (i : Fin n) :
    t.mat⁻¹ i 0 = t.mat⁻¹ 0 i := by
  have h := hinv.rep_inv_div_symm hdet i 0
  rwa [t.isRep.zero_right i, t.isRep.zero_left i, div_one, div_one] at h

/-- In characteristic `2`, the scalar vector `α` in Theorem 3 (`thm:2`) is uniquely determined by
a representative matrix `M₁`. -/
theorem IsRepInvolutoryLiftable.unique_alpha_char_two [CharP F 2] {n : ℕ} [NeZero n]
    {M₁ : Matrix (Fin n) (Fin n) F} (hrep : IsRepMatrix M₁)
    {α β : Fin n → F}
    (hα : ∀ i j, M₁⁻¹ i j = α i * α j * M₁ i j)
    (hβ : ∀ i j, M₁⁻¹ i j = β i * β j * M₁ i j) :
    α = β := by
  ext i
  have heq : α i * α i * M₁ i i = β i * β i * M₁ i i := (hα i i).symm.trans (hβ i i)
  have hsq : α i ^ 2 = β i ^ 2 := by
    simpa [sq] using mul_right_cancel₀ (hrep.entry_ne_zero i i) heq
  have hdiff : (α i + β i) ^ 2 = 0 := by
    rw [CharTwo.add_sq, hsq, CharTwo.add_self_eq_zero]
  have hadd : α i + β i = 0 := sq_eq_zero_iff.mp hdiff
  exact CharTwo.add_eq_zero.mp hadd

/-- Over a finite field of characteristic `2`, every involutory MDS matrix corresponds uniquely to
a pair `(λ', M₁)` where `λ' : {i : Fin n // i ≠ 0} → Fˣ` and `M₁` is an involutory-liftable
representative MDS matrix (`main.tex:820`). -/
noncomputable def involutoryMDSEquivCharTwo [CharP F 2] (n : ℕ) [NeZero n] :
    { M : Matrix (Fin n) (Fin n) F // IsInvolutory M ∧ IsMDSMatrix M } ≃
      ({ i : Fin n // i ≠ 0 } → Fˣ) ×
        { M : Matrix (Fin n) (Fin n) F //
            IsRepMatrix M ∧ IsMDSMatrix M ∧ IsRepInvolutoryLiftable M } where
  toFun := fun M ↦
    let t := repTripleOfMatrix M.1 M.2.2.hasAllNonzeroEntries
    have hmds_t : IsMDSMatrix t.mat :=
      (isMDSMatrix_phiMap_iff t).mp (by rw [phiMap_repTripleOfMatrix]; exact M.2.2)
    have hinv_t : IsInvolutory (phiMap t) := by rw [phiMap_repTripleOfMatrix]; exact M.2.1
    have hlift : IsRepInvolutoryLiftable t.mat :=
      (exists_involutory_phiMap_iff t.isRep hmds_t.det_ne_zero).mp ⟨t, rfl, hinv_t⟩
    ⟨fun i ↦ Units.mk0 (t.lam i.1) (t.lam_ne_zero i.1), ⟨t.mat, t.isRep, hmds_t, hlift⟩⟩
  invFun := fun ⟨lam', M₁⟩ ↦
    let α := M₁.2.2.2.2.choose
    have hα : (∀ i, α i ≠ 0) ∧ ∀ i j, M₁.1⁻¹ i j = α i * α j * M₁.1 i j :=
      M₁.2.2.2.2.choose_spec
    let lam : Fin n → F := fun i ↦ if h : i = 0 then α 0 else (lam' ⟨i, h⟩ : F)
    have hlam : ∀ i, lam i ≠ 0 := fun i ↦ by
      by_cases h : i = 0
      · simp [lam, h, hα.1 0]
      · simp [lam, h, (lam' ⟨i, h⟩).ne_zero]
    let theta : Fin n → F := fun j ↦ if h : j = 0 then 1 else α j / (lam' ⟨j, h⟩ : F)
    have htheta : ∀ j, theta j ≠ 0 := fun j ↦ by
      by_cases h : j = 0
      · simp [theta, h]
      · simp [theta, h, div_ne_zero (hα.1 j) (lam' ⟨j, h⟩).ne_zero]
    let t : RepTriple n F :=
      { lam := lam
        theta := theta
        lam_ne_zero := hlam
        theta_ne_zero := htheta
        theta_zero := by simp [theta]
        mat := M₁.1
        isRep := M₁.2.1 }
    have hinv : IsInvolutory (phiMap t) := by
      refine (isInvolutory_phiMap_iff t M₁.2.2.1.det_ne_zero).mpr
        ⟨α, hα.1, hα.2, by simp [t, lam], fun i hi ↦ by simp [t, lam, theta, hi]⟩
    ⟨phiMap t, hinv, (isMDSMatrix_phiMap_iff t).mpr M₁.2.2.1⟩
  left_inv := fun M ↦ by
    apply Subtype.ext
    set t := repTripleOfMatrix M.1 M.2.2.hasAllNonzeroEntries
    have hmds_t : IsMDSMatrix t.mat :=
      (isMDSMatrix_phiMap_iff t).mp (by rw [phiMap_repTripleOfMatrix]; exact M.2.2)
    have hinv_t : IsInvolutory (phiMap t) := by rw [phiMap_repTripleOfMatrix]; exact M.2.1
    obtain ⟨β, _, hβ_mat, hβ_lam0, hβ_theta⟩ :=
      (isInvolutory_phiMap_iff t hmds_t.det_ne_zero).mp hinv_t
    change phiMap _ = M.1
    trans phiMap t
    · congr 1
      ext i j
      · by_cases hi : i = 0
        · subst hi
          simp only [dite_true]
          have hαeq := IsRepInvolutoryLiftable.unique_alpha_char_two t.isRep
            ((exists_involutory_phiMap_iff t.isRep hmds_t.det_ne_zero).mp
              ⟨t, rfl, hinv_t⟩).2.choose_spec.2 hβ_mat
          rw [hαeq, hβ_lam0]
        · simp [t, hi]
      · by_cases hi : i = 0
        · subst hi; simp [t.theta_zero]
        · simp only [hi, dite_false]
          have hαeq := IsRepInvolutoryLiftable.unique_alpha_char_two t.isRep
            ((exists_involutory_phiMap_iff t.isRep hmds_t.det_ne_zero).mp
              ⟨t, rfl, hinv_t⟩).2.choose_spec.2 hβ_mat
          simpa [t, hαeq] using (hβ_theta i hi).symm
      · rfl
    · exact phiMap_repTripleOfMatrix M.1 _
  right_inv := fun ⟨lam', M₁⟩ ↦ by
    let α := M₁.2.2.2.2.choose
    have hα : (∀ i, α i ≠ 0) ∧ ∀ i j, M₁.1⁻¹ i j = α i * α j * M₁.1 i j :=
      M₁.2.2.2.2.choose_spec
    let t : RepTriple n F :=
      { lam := fun i ↦ if h : i = 0 then α 0 else (lam' ⟨i, h⟩ : F)
        theta := fun j ↦ if h : j = 0 then 1 else α j / (lam' ⟨j, h⟩ : F)
        lam_ne_zero := fun i ↦ by
          by_cases h : i = 0
          · simp [h, hα.1 0]
          · simp [h, (lam' ⟨i, h⟩).ne_zero]
        theta_ne_zero := fun j ↦ by
          by_cases h : j = 0
          · simp [h]
          · simp [h, div_ne_zero (hα.1 j) (lam' ⟨j, h⟩).ne_zero]
        theta_zero := by simp
        mat := M₁.1
        isRep := M₁.2.1 }
    have ht : repTripleOfMatrix (phiMap t)
        ((isMDSMatrix_phiMap_iff t).mpr M₁.2.2.1).hasAllNonzeroEntries = t :=
      repTripleOfMatrix_phiMap t
    refine Prod.ext (funext fun i ↦ Units.ext ?_) (Subtype.ext ?_)
    · simpa [t, i.2] using congrFun (congrArg RepTriple.lam ht) i.1
    · simpa [t] using congrArg RepTriple.mat ht

/-- **Characteristic-2 counting factorization for involutory MDS matrices** (`main.tex:820`):
over a finite field `F` of characteristic `2` and order `q`, the number of `n × n` involutory MDS
matrices (`n ≥ 1`) equals `(q - 1)^(n - 1)` times the number of involutory-liftable `n × n`
representative MDS matrices. -/
theorem card_involutoryMDS_eq_pow_mul_card_repInvolutoryMDS_char_two
    [Fintype F] [CharP F 2] {n : ℕ} [NeZero n] :
    Nat.card { M : Matrix (Fin n) (Fin n) F // IsInvolutory M ∧ IsMDSMatrix M } =
      (Fintype.card F - 1) ^ (n - 1) *
        Nat.card { M : Matrix (Fin n) (Fin n) F //
          IsRepMatrix M ∧ IsMDSMatrix M ∧ IsRepInvolutoryLiftable M } := by
  classical
  have h1 := Nat.card_congr (involutoryMDSEquivCharTwo (F := F) n)
  rw [Nat.card_prod] at h1
  have hsub : Fintype.card { i : Fin n // i ≠ 0 } = n - 1 := by
    have hcard := Fintype.card_subtype_compl (fun i : Fin n ↦ i = 0)
    have h0 : Fintype.card { i : Fin n // i = 0 } = 1 := by simp
    rw [Fintype.card_fin, h0] at hcard
    exact hcard
  have hc : Nat.card ({ i : Fin n // i ≠ 0 } → Fˣ) = (Fintype.card F - 1) ^ (n - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_units, hsub]
  rw [h1, hc]

end InvolutoryCharacterization

/-! ### Theorems 4 & 5 (`thm:3`, `thm:4`) and Corollary 2 (`cor:2`) -/

section NecessaryAndSufficientConditions

variable {F : Type*} [Field F]

/-- **Determinant identity `|M₁| = |R - U|`** (`main.tex:351-360, 390`): for any `m × m` matrix `R`
over a field (in any characteristic), subtracting row `0` from each remaining row transforms
`repMatrix R` into an upper-block-triangular matrix with determinant `(R - U).det`. -/
theorem det_repMatrix_eq_det_sub_allOnes {m : ℕ} (R : Matrix (Fin m) (Fin m) F) :
    (repMatrix R).det = (R - allOnesMatrix m F).det := by
  let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))
  have he_inl : e (Sum.inl 0) = 0 := by ext; simp [e]
  have he_inr : ∀ i : Fin m, e (Sum.inr i) = i.succ := fun i ↦ by
    ext
    simp [e]
  have he_symm_0 : e.symm 0 = Sum.inl 0 := e.symm_apply_eq.mpr he_inl.symm
  have he_symm_succ : ∀ i : Fin m, e.symm i.succ = Sum.inr i := fun i ↦
    e.symm_apply_eq.mpr (he_inr i).symm
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    Matrix.reindex e e (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0
      (Matrix.of fun _ _ ↦ (-1 : F)) (1 : Matrix (Fin m) (Fin m) F))
  have hdetL : L.det = 1 := by
    simp [L]
  have hprod : L * repMatrix R =
      Matrix.reindex e e (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F)
        (Matrix.of fun _ _ ↦ (1 : F)) 0 (R - allOnesMatrix m F)) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [L, he_symm_0, he_symm_succ]
    · simp [L, he_symm_0, he_symm_succ]
    · simp [L, he_symm_0, he_symm_succ, Matrix.one_apply]
    · simp [L, he_symm_0, he_symm_succ, Matrix.one_apply, sub_eq_add_neg, add_comm]
  have hdet_prod : (L * repMatrix R).det = (R - allOnesMatrix m F).det := by
    rw [hprod, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  rw [Matrix.det_mul, hdetL, one_mul] at hdet_prod
  exact hdet_prod

private lemma replaceRowOnes_eq_submatrix {m : ℕ} (R : Matrix (Fin m) (Fin m) F) (i : Fin m) :
    replaceRowOnes R i = (repMatrix R).submatrix (Function.update Fin.succ i 0) Fin.succ := by
  ext r c
  rw [replaceRowOnes_apply, Matrix.submatrix_apply]
  by_cases hr : r = i
  · subst hr; simp
  · simp [Function.update, hr]

private lemma replaceColOnes_eq_submatrix {m : ℕ} (R : Matrix (Fin m) (Fin m) F) (j : Fin m) :
    replaceColOnes R j = (repMatrix R).submatrix Fin.succ (Function.update Fin.succ j 0) := by
  ext r c
  rw [replaceColOnes_apply, Matrix.submatrix_apply]
  by_cases hc : c = j
  · subst hc; simp
  · simp [Function.update, hc]

private lemma replaceRowColOnes_eq_submatrix {m : ℕ} (R : Matrix (Fin m) (Fin m) F)
    (i j : Fin m) :
    replaceRowColOnes R i j =
      (repMatrix R).submatrix (Function.update Fin.succ i 0) (Function.update Fin.succ j 0) := by
  ext r c
  rw [replaceRowColOnes_apply, Matrix.submatrix_apply]
  by_cases hr : r = i
  · subst hr; simp
  · by_cases hc : c = j
    · subst hc; simp [Function.update, hr]
    · simp [Function.update, hr, hc]

private lemma injective_update_succ_zero {m : ℕ} (i : Fin m) :
    Function.Injective (Function.update (Fin.succ : Fin m → Fin (m + 1)) i 0) := by
  intro a b hab
  by_cases ha : a = i <;> by_cases hb : b = i
  · rw [ha, hb]
  · subst ha
    simp only [Function.update_self, Function.update_of_ne hb] at hab
    exact (Fin.succ_ne_zero b hab.symm).elim
  · subst hb
    simp only [Function.update_self, Function.update_of_ne ha] at hab
    exact (Fin.succ_ne_zero a hab).elim
  · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact Fin.succ_injective _ hab

/-- **Theorem 4** (`thm:3`, `main.tex:328-361`): if the representative matrix `M₁ = repMatrix R`
of order `m + 1` is MDS, then `R` satisfies all five conditions of `SatisfiesRepConditions`. -/
theorem IsMDSMatrix.satisfiesRepConditions {m : ℕ} {R : Matrix (Fin m) (Fin m) F}
    (hM : IsMDSMatrix (repMatrix R)) : SatisfiesRepConditions R where
  isMDS := by
    have hsub := hM.submatrix (Fin.succ_injective m) (Fin.succ_injective m)
    simpa [submatrix_repMatrix_succ] using hsub
  det_replaceRowOnes_ne_zero := fun i ↦ by
    rw [replaceRowOnes_eq_submatrix]
    exact hM m _ _ (injective_update_succ_zero i) (Fin.succ_injective m)
  det_replaceColOnes_ne_zero := fun j ↦ by
    rw [replaceColOnes_eq_submatrix]
    exact hM m _ _ (Fin.succ_injective m) (injective_update_succ_zero j)
  det_replaceRowColOnes_ne_zero := fun i j ↦ by
    rw [replaceRowColOnes_eq_submatrix]
    exact hM m _ _ (injective_update_succ_zero i) (injective_update_succ_zero j)
  entry_ne_one := fun i j hij ↦ by
    have hdet := hM 2 ![0, i.succ] ![0, j.succ]
      (fun a b h ↦ by
        fin_cases a <;> fin_cases b <;>
          simp_all [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm])
      (fun a b h ↦ by
        fin_cases a <;> fin_cases b <;>
          simp_all [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm])
    rw [Matrix.det_fin_two] at hdet
    simp [hij] at hdet
  row_injective := fun i j₁ j₂ hij ↦ by
    by_contra hne
    have hg : Function.Injective ![j₁.succ, j₂.succ] := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [Fin.succ_inj]
    have hf : Function.Injective ![0, i.succ] := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
    have hdet := hM 2 ![0, i.succ] ![j₁.succ, j₂.succ] hf hg
    rw [Matrix.det_fin_two] at hdet
    simp [hij] at hdet
  col_injective := fun j i₁ i₂ hij ↦ by
    by_contra hne
    have hf : Function.Injective ![i₁.succ, i₂.succ] := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [Fin.succ_inj]
    have hg : Function.Injective ![0, j.succ] := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
    have hdet := hM 2 ![i₁.succ, i₂.succ] ![0, j.succ] hf hg
    rw [Matrix.det_fin_two] at hdet
    simp [hij] at hdet
  det_sub_allOnes_ne_zero := by
    rw [← det_repMatrix_eq_det_sub_allOnes]
    exact hM.det_ne_zero

private lemma exists_perm_of_injective_fin_succ {m : ℕ} (f : Fin m → Fin (m + 1))
    (hf : Function.Injective f) :
    (∃ σ : Equiv.Perm (Fin m), f = Fin.succ ∘ σ) ∨
      ∃ (i : Fin m) (σ : Equiv.Perm (Fin m)), f = Function.update Fin.succ i 0 ∘ σ := by
  have hnot_surj : ¬ Function.Surjective f := by
    intro hsurj
    have hle := Fintype.card_le_of_surjective f hsurj
    simp at hle
  obtain ⟨r₀, hr₀⟩ := Classical.not_forall.mp hnot_surj
  have hr₀_mem : r₀ ∉ Set.range f := fun ⟨x, hx⟩ ↦ hr₀ ⟨x, hx⟩
  have hrange_eq : Set.range f = ({r₀}ᶜ : Set (Fin (m + 1))) := by
    have hsub : Set.range f ⊆ ({r₀}ᶜ : Set (Fin (m + 1))) := by
      rintro y ⟨x, rfl⟩ hy
      exact hr₀_mem ⟨x, hy⟩
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
    rw [Set.ncard_range_of_injective hf, Nat.card_fin]
    have hc := Set.ncard_add_ncard_compl ({r₀} : Set (Fin (m + 1)))
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
    omega
  refine Fin.cases ?_ (fun i ↦ ?_) r₀ hr₀_mem hrange_eq
  · intro _ hrange
    left
    have hsub : ∀ x : Fin m, ∃ y : Fin m, Fin.succ y = f x := by
      intro x
      have hx : f x ∈ ({(0 : Fin (m + 1))}ᶜ : Set (Fin (m + 1))) := by
        rw [← hrange]; exact ⟨x, rfl⟩
      exact Fin.exists_succ_eq.mpr hx
    choose g hg using hsub
    have hginj : Function.Injective g := fun a b hab ↦
      hf (by rw [← hg a, ← hg b, hab])
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), funext fun x ↦ ?_⟩
    exact (hg x).symm
  · intro _ hrange
    right
    have hrange_u : Set.range (Function.update (Fin.succ : Fin m → Fin (m + 1)) i 0) =
        ({i.succ}ᶜ : Set (Fin (m + 1))) := by
      have hsub : Set.range (Function.update (Fin.succ : Fin m → Fin (m + 1)) i 0) ⊆
          ({i.succ}ᶜ : Set (Fin (m + 1))) := by
        rintro y ⟨x, rfl⟩ hy
        simp only [Set.mem_singleton_iff] at hy
        by_cases hx : x = i
        · subst hx
          simp only [Function.update_self] at hy
          exact Fin.succ_ne_zero x hy.symm
        · simp only [Function.update_of_ne hx, Fin.succ_inj] at hy
          exact hx hy
      refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
      rw [Set.ncard_range_of_injective (injective_update_succ_zero i), Nat.card_fin]
      have hc := Set.ncard_add_ncard_compl ({i.succ} : Set (Fin (m + 1)))
      rw [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
      omega
    have hsub : ∀ x : Fin m, ∃ y : Fin m, Function.update Fin.succ i 0 y = f x := by
      intro x
      have hx : f x ∈ Set.range (Function.update (Fin.succ : Fin m → Fin (m + 1)) i 0) := by
        rw [hrange_u, ← hrange]; exact ⟨x, rfl⟩
      exact hx
    choose g hg using hsub
    have hginj : Function.Injective g := fun a b hab ↦
      hf (by rw [← hg a, ← hg b, hab])
    refine ⟨i, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), funext fun x ↦ ?_⟩
    exact (hg x).symm

private lemma sign_cast_ne_zero {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ((Equiv.Perm.sign σ : ℤ) : F) ≠ 0 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma det_submatrix_perm_perm_ne_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) F)
    (σ τ : Equiv.Perm (Fin k)) (hdet : A.det ≠ 0) :
    (A.submatrix σ τ).det ≠ 0 := by
  have h1 : A.submatrix σ τ = (A.submatrix σ id).submatrix id τ := rfl
  rw [h1, Matrix.det_permute', Matrix.det_permute]
  exact mul_ne_zero (sign_cast_ne_zero τ) (mul_ne_zero (sign_cast_ne_zero σ) hdet)

private lemma det_submatrix_comp_perm_ne_zero {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (f g : Fin m → Fin (m + 1)) (σ τ : Equiv.Perm (Fin m))
    (hdet : (M.submatrix f g).det ≠ 0) :
    (M.submatrix (f ∘ σ) (g ∘ τ)).det ≠ 0 :=
  det_submatrix_perm_perm_ne_zero (M.submatrix f g) σ τ hdet

/-- **Theorem 5** (`thm:4`, `main.tex:366-391`): if an `m × m` matrix `R` satisfies the five
conditions of Theorem 4 (`SatisfiesRepConditions R`), then all minors of `repMatrix R` of orders
`1`, `2`, `m`, and `m + 1` are nonzero. -/
theorem SatisfiesRepConditions.det_submatrix_ne_zero_of_mem {m : ℕ}
    {R : Matrix (Fin m) (Fin m) F} (hR : SatisfiesRepConditions R)
    {s : ℕ} (hs : s = 1 ∨ s = 2 ∨ s = m ∨ s = m + 1)
    {f g : Fin s → Fin (m + 1)} (hf : Function.Injective f) (hg : Function.Injective g) :
    ((repMatrix R).submatrix f g).det ≠ 0 := by
  rcases hs with rfl | rfl | rfl | rfl
  · -- Order 1
    rw [Matrix.det_fin_one, Matrix.submatrix_apply]
    rcases Fin.eq_zero_or_eq_succ (f 0) with hf0 | ⟨i, hf0⟩
    · rw [hf0, repMatrix_zero_left]; exact one_ne_zero
    · rcases Fin.eq_zero_or_eq_succ (g 0) with hg0 | ⟨j, hg0⟩
      · rw [hg0, repMatrix_zero_right]; exact one_ne_zero
      · rw [hf0, hg0, repMatrix_succ_succ]; exact hR.isMDS.entry_ne_zero i j
  · -- Order 2
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    have hf01 : f 0 ≠ f 1 := fun h ↦ by have := hf h; omega
    have hg01 : g 0 ≠ g 1 := fun h ↦ by have := hg h; omega
    rcases Fin.eq_zero_or_eq_succ (f 0) with ha | ⟨a', ha⟩ <;>
    rcases Fin.eq_zero_or_eq_succ (f 1) with hb | ⟨b', hb⟩ <;>
    rcases Fin.eq_zero_or_eq_succ (g 0) with hc | ⟨c', hc⟩ <;>
    rcases Fin.eq_zero_or_eq_succ (g 1) with hd | ⟨d', hd⟩ <;>
    (rw [ha, hb] at hf01; rw [hc, hd] at hg01; rw [ha, hb, hc, hd])
    · exact (hf01 rfl).elim
    · exact (hf01 rfl).elim
    · exact (hf01 rfl).elim
    · exact (hf01 rfl).elim
    · exact (hg01 rfl).elim
    · simp only [repMatrix_zero_left, repMatrix_zero_right, repMatrix_succ_succ, one_mul, mul_one]
      exact sub_ne_zero.mpr (hR.entry_ne_one b' d')
    · simp only [repMatrix_zero_left, repMatrix_zero_right, repMatrix_succ_succ, one_mul, mul_one]
      exact sub_ne_zero.mpr (hR.entry_ne_one b' c').symm
    · simp only [repMatrix_zero_left, repMatrix_succ_succ, one_mul]
      exact sub_ne_zero.mpr fun h ↦ hg01 (congrArg Fin.succ (hR.row_injective b' h).symm)
    · exact (hg01 rfl).elim
    · simp only [repMatrix_zero_left, repMatrix_zero_right, repMatrix_succ_succ, mul_one]
      exact sub_ne_zero.mpr (hR.entry_ne_one a' d').symm
    · simp only [repMatrix_zero_left, repMatrix_zero_right, repMatrix_succ_succ, mul_one]
      exact sub_ne_zero.mpr (hR.entry_ne_one a' c')
    · simp only [repMatrix_zero_left, repMatrix_succ_succ, mul_one]
      exact sub_ne_zero.mpr fun h ↦ hg01 (congrArg Fin.succ (hR.row_injective a' h))
    · exact (hg01 rfl).elim
    · simp only [repMatrix_zero_right, repMatrix_succ_succ, one_mul, mul_one]
      exact sub_ne_zero.mpr fun h ↦ hf01 (congrArg Fin.succ (hR.col_injective d' h.symm))
    · simp only [repMatrix_zero_right, repMatrix_succ_succ, one_mul, mul_one]
      exact sub_ne_zero.mpr fun h ↦ hf01 (congrArg Fin.succ (hR.col_injective c' h))
    · have hsub := hR.isMDS 2 ![a', b'] ![c', d']
        (fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all [Fin.succ_inj])
        (fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all [Fin.succ_inj])
      rw [Matrix.det_fin_two] at hsub
      simpa using hsub
  · -- Order m (= n - 1)
    rcases exists_perm_of_injective_fin_succ f hf with ⟨σ, rfl⟩ | ⟨i, σ, rfl⟩ <;>
    rcases exists_perm_of_injective_fin_succ g hg with ⟨τ, rfl⟩ | ⟨j, τ, rfl⟩
    · refine det_submatrix_comp_perm_ne_zero _ _ _ σ τ ?_
      rw [submatrix_repMatrix_succ]
      exact hR.isMDS.det_ne_zero
    · refine det_submatrix_comp_perm_ne_zero _ _ _ σ τ ?_
      rw [← replaceColOnes_eq_submatrix]
      exact hR.det_replaceColOnes_ne_zero j
    · refine det_submatrix_comp_perm_ne_zero _ _ _ σ τ ?_
      rw [← replaceRowOnes_eq_submatrix]
      exact hR.det_replaceRowOnes_ne_zero i
    · refine det_submatrix_comp_perm_ne_zero _ _ _ σ τ ?_
      rw [← replaceRowColOnes_eq_submatrix]
      exact hR.det_replaceRowColOnes_ne_zero i j
  · -- Order m + 1 (= n)
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
    refine det_submatrix_perm_perm_ne_zero (repMatrix R) σ τ ?_
    rw [det_repMatrix_eq_det_sub_allOnes]
    exact hR.det_sub_allOnes_ne_zero

/-- **Corollary 2** (`cor:2`, `main.tex:393-398`): for any order `m + 1 ≤ 4` (in particular orders
`2`, `3`, and `4`), `repMatrix R` is MDS if and only if `R` satisfies `SatisfiesRepConditions`. -/
theorem isMDSMatrix_repMatrix_iff_of_le_four {m : ℕ} (hm : m ≤ 3)
    (R : Matrix (Fin m) (Fin m) F) :
    IsMDSMatrix (repMatrix R) ↔ SatisfiesRepConditions R := by
  refine ⟨IsMDSMatrix.satisfiesRepConditions, fun hR s f g hf hg ↦ ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp
  · have hs_le : s ≤ m + 1 := by
      simpa using Fintype.card_le_of_injective f hf
    have hmem : s = 1 ∨ s = 2 ∨ s = m ∨ s = m + 1 := by omega
    exact hR.det_submatrix_ne_zero_of_mem hmem hf hg

/-- **Corollary 2 (`n = 2`)** (`cor:2`, `main.tex:393-398`). -/
theorem isMDSMatrix_repMatrix_iff_two (R : Matrix (Fin 1) (Fin 1) F) :
    IsMDSMatrix (repMatrix R) ↔ SatisfiesRepConditions R :=
  isMDSMatrix_repMatrix_iff_of_le_four (by decide) R

/-- **Corollary 2 (`n = 3`)** (`cor:2`, `main.tex:393-398`). -/
theorem isMDSMatrix_repMatrix_iff_three (R : Matrix (Fin 2) (Fin 2) F) :
    IsMDSMatrix (repMatrix R) ↔ SatisfiesRepConditions R :=
  isMDSMatrix_repMatrix_iff_of_le_four (by decide) R

/-- **Corollary 2 (`n = 4`)** (`cor:2`, `main.tex:393-398`). -/
theorem isMDSMatrix_repMatrix_iff_four (R : Matrix (Fin 3) (Fin 3) F) :
    IsMDSMatrix (repMatrix R) ↔ SatisfiesRepConditions R :=
  isMDSMatrix_repMatrix_iff_of_le_four (by decide) R

end NecessaryAndSufficientConditions

/-! ### Algorithms 1 & 2 (`Revised_Algorithm_1`, `Algorithm_2`) -/

section Algorithms

/-- The set of `(m + 1) × (m + 1)` matrices generated by **Algorithm 1**
(`Revised_Algorithm_1`, `main.tex:427-456`): scan `R` over `F*` satisfying
`SatisfiesRepConditions R`, additionally check `IsMDSMatrix (repMatrix R)` only when `m + 1 > 4`,
and emit `D₁ * repMatrix R * D₂` for all `D₁ ∈ diagSet1`, `D₂ ∈ diagSet2`. -/
def algorithm1Set (m : ℕ) (F : Type*) [Field F] : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) F) :=
  { M | ∃ (R : Matrix (Fin m) (Fin m) F) (D₁ D₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) F),
      HasAllNonzeroEntries R ∧ SatisfiesRepConditions R ∧
      (4 < m + 1 → IsMDSMatrix (repMatrix R)) ∧
      D₁ ∈ diagSet1 (m + 1) F ∧ D₂ ∈ diagSet2 (m + 1) F ∧
      M = D₁ * repMatrix R * D₂ }

/-- **Soundness and completeness of Algorithm 1** (`Revised_Algorithm_1`, `main.tex:427-461`):
Algorithm 1 outputs precisely the set of all `(m + 1) × (m + 1)` MDS matrices over `F`. -/
theorem algorithm1Set_eq_mdsSet {F : Type*} [Field F] (m : ℕ) :
    algorithm1Set m F = { M : Matrix (Fin (m + 1)) (Fin (m + 1)) F | IsMDSMatrix M } := by
  ext M
  simp only [algorithm1Set, Set.mem_ofPred_eq, mem_diagSet1_iff, mem_diagSet2_iff]
  constructor
  · rintro ⟨R, D₁, D₂, _, hcond, hgt, ⟨lam, hlam, rfl⟩, ⟨theta, _, htheta, rfl⟩, rfl⟩
    have hM₁ : IsMDSMatrix (repMatrix R) := by
      by_cases h : 4 < m + 1
      · exact hgt h
      · exact (isMDSMatrix_repMatrix_iff_of_le_four (by omega) R).mpr hcond
    exact hM₁.diagonal_mul_mul_diagonal hlam htheta
  · intro hM
    let t := repTripleOfMatrix M hM.hasAllNonzeroEntries
    have hphi : phiMap t = M := phiMap_repTripleOfMatrix M _
    have hM₁ : IsMDSMatrix t.mat := (isMDSMatrix_phiMap_iff t).mp (by rwa [hphi])
    let R := t.mat.submatrix Fin.succ Fin.succ
    have hrepR : t.mat = repMatrix R := t.isRep.eq_repMatrix_submatrix
    have hMDS_R : IsMDSMatrix (repMatrix R) := hrepR ▸ hM₁
    have hRnz : HasAllNonzeroEntries R :=
      (hasAllNonzeroEntries_iff R).mpr fun i j ↦ t.isRep.entry_ne_zero i.succ j.succ
    refine ⟨R, Matrix.diagonal t.lam, Matrix.diagonal t.theta, hRnz,
      hMDS_R.satisfiesRepConditions, fun _ ↦ hMDS_R,
      ⟨t.lam, t.lam_ne_zero, rfl⟩,
      ⟨t.theta, t.theta_zero, t.theta_ne_zero, rfl⟩, ?_⟩
    rw [← hrepR, ← phiMap_eq]
    exact hphi.symm

/-- The set of `(m + 1) × (m + 1)` matrices generated by **Algorithm 2**
(`Algorithm_2`, `main.tex:491-531`): filter representative MDS matrices satisfying Theorem 3's
involutory criterion `d_{i,j} = αᵢ αⱼ c_{i,j}` and emit `D₁ * M₁ * D₂` for
`D₁ = Diag(α₀, λ₁, …) ∈ 𝒟_{α₀, m+1}` and `D₂ = Diag(1, α₁/λ₁, …)`. -/
def algorithm2Set (m : ℕ) (F : Type*) [Field F] : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) F) :=
  { M | ∃ (R : Matrix (Fin m) (Fin m) F) (α lam : Fin (m + 1) → F),
      HasAllNonzeroEntries R ∧ SatisfiesRepConditions R ∧
      (4 < m + 1 → IsMDSMatrix (repMatrix R)) ∧
      (∀ i, α i ≠ 0) ∧
      (∀ i j, (repMatrix R)⁻¹ i j = α i * α j * repMatrix R i j) ∧
      lam 0 = α 0 ∧ (∀ i, lam i ≠ 0) ∧
      M = Matrix.diagonal lam * repMatrix R *
            Matrix.diagonal (fun j ↦ if j = 0 then 1 else α j / lam j) }

/-- **Soundness and completeness of Algorithm 2** (`Algorithm_2`, `main.tex:491-536`):
Algorithm 2 outputs precisely the set of all `(m + 1) × (m + 1)` involutory MDS matrices over `F`.
-/
theorem algorithm2Set_eq_involutoryMDSSet {F : Type*} [Field F] (m : ℕ) :
    algorithm2Set m F =
      { M : Matrix (Fin (m + 1)) (Fin (m + 1)) F | IsInvolutory M ∧ IsMDSMatrix M } := by
  ext M
  simp only [algorithm2Set, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨R, α, lam, hRnz, hcond, hgt, hα, hinv_eq, hlam0, hlam, rfl⟩
    have hM₁ : IsMDSMatrix (repMatrix R) := by
      by_cases h : 4 < m + 1
      · exact hgt h
      · exact (isMDSMatrix_repMatrix_iff_of_le_four (by omega) R).mpr hcond
    let theta : Fin (m + 1) → F := fun j ↦ if j = 0 then 1 else α j / lam j
    have htheta : ∀ j, theta j ≠ 0 := fun j ↦ by
      by_cases hj : j = 0
      · simp [theta, hj]
      · simp [theta, hj, div_ne_zero (hα j) (hlam j)]
    let t : RepTriple (m + 1) F :=
      { lam := lam
        theta := theta
        lam_ne_zero := hlam
        theta_ne_zero := htheta
        theta_zero := by simp [theta]
        mat := repMatrix R
        isRep := (isRepMatrix_repMatrix_iff R).mpr hRnz }
    have hinv : IsInvolutory (phiMap t) :=
      (isInvolutory_phiMap_iff t hM₁.det_ne_zero).mpr
        ⟨α, hα, hinv_eq, hlam0, fun i hi ↦ by simp [t, theta, hi]⟩
    have hmds : IsMDSMatrix (phiMap t) := (isMDSMatrix_phiMap_iff t).mpr hM₁
    simpa only [phiMap_eq] using And.intro hinv hmds
  · rintro ⟨hinv, hM⟩
    let t := repTripleOfMatrix M hM.hasAllNonzeroEntries
    have hphi : phiMap t = M := phiMap_repTripleOfMatrix M _
    have hM₁ : IsMDSMatrix t.mat := (isMDSMatrix_phiMap_iff t).mp (by rwa [hphi])
    have hinv_t : IsInvolutory (phiMap t) := by rwa [hphi]
    obtain ⟨α, hα, hmat, hlam0, htheta⟩ :=
      (isInvolutory_phiMap_iff t hM₁.det_ne_zero).mp hinv_t
    let R := t.mat.submatrix Fin.succ Fin.succ
    have hrepR : t.mat = repMatrix R := t.isRep.eq_repMatrix_submatrix
    have hMDS_R : IsMDSMatrix (repMatrix R) := hrepR ▸ hM₁
    have hRnz : HasAllNonzeroEntries R :=
      (hasAllNonzeroEntries_iff R).mpr fun i j ↦ t.isRep.entry_ne_zero i.succ j.succ
    have htheta_eq : t.theta = fun j ↦ if j = 0 then 1 else α j / t.lam j := by
      ext j
      by_cases hj : j = 0
      · subst hj; simp [t.theta_zero]
      · simp [hj, htheta j hj]
    refine ⟨R, α, t.lam, hRnz, hMDS_R.satisfiesRepConditions, fun _ ↦ hMDS_R, hα, ?_,
      hlam0, t.lam_ne_zero, ?_⟩
    · simpa [← hrepR] using hmat
    · rw [← htheta_eq, ← hrepR, ← phiMap_eq]
      exact hphi.symm

end Algorithms

/-! ### Remark 3 (`Remark_iff_condition`): Non-sufficiency for `n = 5` -/

section Remark3Counterexample

private def remark3D1 : Fin 4 → ZMod 13 := ![2, 5, 3, 4]
private def remark3D2 : Fin 4 → ZMod 13 := ![5, 2, 6, 11]

private def remark3RLit : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
  Matrix.of fun i j : Fin 4 ↦
    match i.1, j.1 with
    | 0, 0 => 4 | 0, 1 => 7 | 0, 2 => 11 | 0, 3 => 8
    | 1, 0 => 9 | 1, 1 => 4 | 1, 2 => 7 | 1, 3 => 6
    | 2, 0 => 12 | 2, 1 => 11 | 2, 2 => 2 | 2, 3 => 9
    | _, 0 => 6 | _, 1 => 9 | _, 2 => 5 | _, _ => 2

private lemma det_fin_four_eq {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
               A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
               A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
               A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
               A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) -
               A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
               A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) -
               A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
               A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove]
  norm_num [Fin.lt_def]
  ring

private lemma remark3RLit_replaceRow (i : Fin 4) :
    (replaceRowOnes remark3RLit i).det ≠ 0 := by
  rw [det_fin_four_eq]
  fin_cases i <;> simp only [replaceRowOnes_apply, remark3RLit, Matrix.of_apply] <;> decide

private lemma remark3RLit_replaceCol (j : Fin 4) :
    (replaceColOnes remark3RLit j).det ≠ 0 := by
  rw [det_fin_four_eq]
  fin_cases j <;> simp only [replaceColOnes_apply, remark3RLit, Matrix.of_apply] <;> decide

private lemma remark3RLit_replaceRowCol (i j : Fin 4) :
    (replaceRowColOnes remark3RLit i j).det ≠ 0 := by
  rw [det_fin_four_eq]
  fin_cases i <;> fin_cases j <;>
    simp only [replaceRowColOnes_apply, remark3RLit, Matrix.of_apply] <;> decide

private lemma remark3RLit_ne_one (i j : Fin 4) : remark3RLit i j ≠ 1 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma remark3RLit_row_inj (i : Fin 4) :
    Function.Injective (fun j : Fin 4 ↦ remark3RLit i j) := by
  intro j₁ j₂ h
  fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | exact absurd h (by decide)

private lemma remark3RLit_col_inj (j : Fin 4) :
    Function.Injective (fun i : Fin 4 ↦ remark3RLit i j) := by
  intro i₁ i₂ h
  fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact absurd h (by decide)

private lemma remark3RLit_sub_allOnes :
    (remark3RLit - allOnesMatrix 4 (ZMod 13)).det ≠ 0 := by
  rw [det_fin_four_eq]
  simp only [Matrix.sub_apply, allOnesMatrix_apply, remark3RLit, Matrix.of_apply]
  decide

private lemma remark3RLit_sub3_det_zero :
    ((repMatrix remark3RLit).submatrix (Fin.castLE (by decide : 3 ≤ 5))
      (Fin.castLE (by decide : 3 ≤ 5))).det = 0 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.castLE_zero, Fin.isValue]
  have h11 : repMatrix remark3RLit (Fin.castLE (by decide : 3 ≤ 5) (1 : Fin 3))
      (Fin.castLE (by decide : 3 ≤ 5) (1 : Fin 3)) = 4 := by
    simpa [remark3RLit] using repMatrix_succ_succ remark3RLit 0 0
  have h12 : repMatrix remark3RLit (Fin.castLE (by decide : 3 ≤ 5) (1 : Fin 3))
      (Fin.castLE (by decide : 3 ≤ 5) (2 : Fin 3)) = 7 := by
    simpa [remark3RLit] using repMatrix_succ_succ remark3RLit 0 1
  have h21 : repMatrix remark3RLit (Fin.castLE (by decide : 3 ≤ 5) (2 : Fin 3))
      (Fin.castLE (by decide : 3 ≤ 5) (1 : Fin 3)) = 9 := by
    simpa [remark3RLit] using repMatrix_succ_succ remark3RLit 1 0
  have h22 : repMatrix remark3RLit (Fin.castLE (by decide : 3 ≤ 5) (2 : Fin 3))
      (Fin.castLE (by decide : 3 ≤ 5) (2 : Fin 3)) = 4 := by
    simpa [remark3RLit] using repMatrix_succ_succ remark3RLit 1 1
  rw [repMatrix_zero_left, repMatrix_zero_left, repMatrix_zero_left,
    repMatrix_zero_right, repMatrix_zero_right, h11, h12, h21, h22]
  decide

private lemma remark3_mul_check (i j : Fin 4) :
    remark3D1 i * remark3D2 j =
      remark3RLit i j * ((i : ZMod 13) - ((4 + (j : ℕ) : ℕ) : ZMod 13)) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma remark3_denom_ne_zero (i j : Fin 4) :
    ((i : ZMod 13) - ((4 + (j : ℕ) : ℕ) : ZMod 13)) ≠ 0 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma remark3D1_ne_zero (i : Fin 4) : remark3D1 i ≠ 0 := by
  fin_cases i <;> decide

private lemma remark3D2_ne_zero (j : Fin 4) : remark3D2 j ≠ 0 := by
  fin_cases j <;> decide

/-- **Remark 3 (unconditional existential form)** (`Remark_iff_condition`, `main.tex:400-402`):
for `n = 5`, the five conditions of Theorem 4 (`SatisfiesRepConditions`) do not suffice for
`repMatrix R` to be MDS. Explicitly, over `ZMod 13` there is a `4 × 4` MDS matrix `R` satisfying
all five conditions while `repMatrix R` has a singular `3 × 3` submatrix. -/
theorem exists_satisfiesRepConditions_not_isMDSMatrix_five :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (R : Matrix (Fin 4) (Fin 4) F),
      SatisfiesRepConditions R ∧ ¬ IsMDSMatrix (repMatrix R) := by
  have _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hcauchy : IsMDSMatrix (Matrix.cauchyNat (ZMod 13) 4) :=
    Matrix.isTotallyRegular_cauchyNat_zmod (q := 13) (N := 4) (by decide)
  have heq : Matrix.diagonal remark3D1 * Matrix.cauchyNat (ZMod 13) 4 *
      Matrix.diagonal remark3D2 = remark3RLit := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.cauchyNat, Matrix.cauchy_apply]
    have hden : ((i : ZMod 13) - ((4 + (j : ℕ) : ℕ) : ZMod 13)) ≠ 0 := remark3_denom_ne_zero i j
    have hmul := remark3_mul_check i j
    calc
      remark3D1 i * ((i : ZMod 13) - ((4 + (j : ℕ) : ℕ) : ZMod 13))⁻¹ * remark3D2 j
        = (remark3D1 i * remark3D2 j) * ((i : ZMod 13) - ((4 + (j : ℕ) : ℕ) : ZMod 13))⁻¹ := by
          ring
      _ = remark3RLit i j * ((i : ZMod 13) - ((4 + (j : ℕ) : ℕ) : ZMod 13)) *
            ((i : ZMod 13) - ((4 + (j : ℕ) : ℕ) : ZMod 13))⁻¹ := by rw [hmul]
      _ = remark3RLit i j := mul_inv_cancel_right₀ hden _
  have hmds : IsMDSMatrix remark3RLit := by
    rw [← heq]
    exact hcauchy.diagonal_mul_mul_diagonal remark3D1_ne_zero remark3D2_ne_zero
  refine ⟨ZMod 13, inferInstance, inferInstance, remark3RLit,
    ⟨hmds, remark3RLit_replaceRow, remark3RLit_replaceCol, remark3RLit_replaceRowCol,
      remark3RLit_ne_one, remark3RLit_row_inj, remark3RLit_col_inj, remark3RLit_sub_allOnes⟩, ?_⟩
  intro hMDS
  have hdet := hMDS 3 (Fin.castLE (by decide : 3 ≤ 5)) (Fin.castLE (by decide : 3 ≤ 5))
    (Fin.castLE_injective _) (Fin.castLE_injective _)
  exact hdet remark3RLit_sub3_det_zero

end Remark3Counterexample

end Papers.arxiv_2403_10372
