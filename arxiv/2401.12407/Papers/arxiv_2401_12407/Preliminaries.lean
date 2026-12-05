module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Hua Guo, "Comments on finite
   termination of the generalized Newton method for absolute value equations",
   arXiv:2401.12407 (v1), https://arxiv.org/abs/2401.12407v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Basic.Real.Sign

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Preliminaries on Absolute Value Equations, Generalized Newton Iteration, and M-Matrices

This module formalizes Sections 1 and 2 of Chun-Hua Guo, *Comments on finite termination of the
generalized Newton method for absolute value equations* (`arXiv:2401.12407v1`) in Lean with
standard axioms:

1. **Absolute value equations and generalized Newton iteration**: the absolute value equation
   `A *ᵥ x - |x| = b` (`IsAVESolution`), the componentwise sign vector `signVec` and diagonal
   generalized Jacobian `diagSign`, the generalized Newton step `gnmStep` and iterate sequence
   `gnmSeq`, finite-horizon and global nonsingularity predicates (`IsGNMDefinedUpTo`,
   `IsGNMWellDefined`), and regular interval matrices `[A - I, A + I]` (`IsRegularInterval`) with
   diagonal reduction, iterate well-definedness, solution uniqueness, and sufficient spectral and
   operator-norm criteria.
2. **Perron–Frobenius and M-matrix preliminaries**: transposition invariance for M-matrices,
   nonsingular M-matrices, and singular M-matrices; Perron–Frobenius eigenvalue and positive
   eigenvector uniqueness theorems; positive nullvectors of block-irreducible singular M-matrices;
   inverse-positivity and positive-subinvariance characterizations of nonsingular M-matrices;
   spectral-radius domination and entrywise monotonicity; and the Neumann resolvent spectral-radius
   identity `perronRoot ((1 - X)⁻¹ * X) = perronRoot X / (1 - perronRoot X)`.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2401_12407`:

* `IsAVESolution`, `signVec`, `diagSign`, `l2_opNorm_diagSign_le_one`.
* `gnmStep`, `gnmSeq`, `IsGNMDefinedUpTo`, `IsGNMWellDefined`.
* `IsRegularInterval`, `isRegularInterval_iff_forall_diagonal`,
  `IsRegularInterval.isGNMWellDefined`, `eq_of_isAVESolution_of_isRegularInterval`,
  `isRegularInterval_of_l2_opNorm_inv_lt_one`,
  `isRegularInterval_of_perronRoot_entrywiseAbs_inv_lt_one`,
  `isRegularInterval_of_isNonsingularMMatrix_sub_one`.
* `isMMatrix_transpose_iff`, `isNonsingularMMatrix_transpose_iff`,
  `isSingularMMatrix_transpose_iff`.
* `perronRoot_isEigenvalue_of_nonneg`, `hasEigenvalue_perronRoot_of_nonneg`,
  `perronRoot_pos_and_exists_pos_eigenvector_unique_of_isIrreducible`,
  `perronRoot_pos_and_exists_pos_eigenvector_unique_of_isBlockIrreducible`.
* `exists_pos_mulVec_eq_zero_unique_of_isSingularMMatrix`,
  `isNonsingularMMatrix_iff_isUnit_and_inv_nonneg`,
  `isNonsingularMMatrix_iff_exists_pos_mulVec_nonneg_ne_zero`.
* `perronRoot_le_perronRoot_abs`, `perronRoot_mono_of_nonneg`, `perronRoot_inv_one_sub_mul_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.12407v1`), Sections 1–2:
* Section 1:
  - Eq. `(1)`: `IsAVESolution`, `isAVESolution_def`, `isAVESolution_iff`,
    `IsAVESolution.mulVec_sub_abs_eq`, `isAVESolution_iff_sub_diagSign_mulVec`.
  - Sign vector and Eq. `(2)`: `signVec`, `diagSign`, `diagSign_mulVec_self`,
    `mulVec_sub_diagSign_self`, `diagSign_eq_one_iff`, `diagSign_ne_one_iff`,
    `one_sub_diagSign_eq_diagonal`, `entrywiseAbs_diagSign_le_one`, `l2_opNorm_diagSign_le_one`.
  - Eq. `(3)`: `gnmStep`, `gnmSeq`, `sub_diagSign_mulVec_gnmSeq_succ`,
    `IsGNMDefinedUpTo`, `IsGNMWellDefined`.
* Section 2:
  - Regular interval matrices `[A - I, A + I]` and sufficient conditions: `IsRegularInterval`,
    `isRegularInterval_iff_forall_diagonal`, `IsRegularInterval.isGNMWellDefined`,
    `eq_of_isAVESolution_of_isRegularInterval`, `isRegularInterval_of_l2_opNorm_inv_lt_one`,
    `isRegularInterval_of_perronRoot_entrywiseAbs_inv_lt_one`,
    `isRegularInterval_of_isNonsingularMMatrix_sub_one`.
  - Transposition invariance of M-matrices: `isMMatrix_transpose_iff`,
    `isNonsingularMMatrix_transpose_iff`, `isSingularMMatrix_transpose_iff`.
  - Lemma 1: `perronRoot_isEigenvalue_of_nonneg`,
    `hasEigenvalue_perronRoot_of_nonneg`,
    `perronRoot_pos_and_exists_pos_eigenvector_unique_of_isIrreducible`,
    `perronRoot_pos_and_exists_pos_eigenvector_unique_of_isBlockIrreducible`.
  - Lemma 2: `exists_pos_mulVec_eq_zero_unique_of_isSingularMMatrix`.
  - Lemma 3: `isNonsingularMMatrix_iff_isUnit_and_inv_nonneg`.
  - Lemma 4: `isNonsingularMMatrix_iff_exists_pos_mulVec_nonneg_ne_zero`.
  - Lemma 5: `perronRoot_le_perronRoot_abs`, `perronRoot_mono_of_nonneg`.
  - Lemma 6: `perronRoot_inv_one_sub_mul_eq`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2401_12407

/-! ### 1. Absolute value equations, sign Jacobians, and generalized Newton iteration -/

section AVEAndSign

/-- The vector `x : ι → ℝ` is a solution of the absolute value equation `A *ᵥ x - |x| = b`. -/
def IsAVESolution {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (b x : ι → ℝ) : Prop :=
  A *ᵥ x - |x| = b

/-- Definitional expansion of `IsAVESolution`. -/
theorem isAVESolution_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (b x : ι → ℝ) :
    IsAVESolution A b x ↔ A *ᵥ x - |x| = b :=
  Iff.rfl

/-- `IsAVESolution A b x` holds if and only if `A *ᵥ x - |x| = b`. -/
@[simp, grind =]
theorem isAVESolution_iff {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {b x : ι → ℝ} :
    IsAVESolution A b x ↔ A *ᵥ x - |x| = b :=
  Iff.rfl

/-- Extract the equation `A *ᵥ x - |x| = b` from `IsAVESolution A b x`. -/
theorem IsAVESolution.mulVec_sub_abs_eq {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {b x : ι → ℝ}
    (hx : IsAVESolution A b x) : A *ᵥ x - |x| = b :=
  hx

/-- Componentwise sign vector of `x : ι → ℝ`, taking values in `{-1, 0, 1}` via `Real.sign`. -/
noncomputable def signVec {ι : Type*} (x : ι → ℝ) : ι → ℝ :=
  fun j ↦ Real.sign (x j)

/-- Definitional expansion of `signVec`. -/
theorem signVec_def {ι : Type*} (x : ι → ℝ) : signVec x = fun j ↦ Real.sign (x j) := by
  rfl

/-- Coordinatewise evaluation of `signVec`. -/
@[simp, grind =]
theorem signVec_apply {ι : Type*} (x : ι → ℝ) (j : ι) : signVec x j = Real.sign (x j) := by
  rfl

/-- Every component of `signVec x` equals `-1`, `0`, or `1`. -/
theorem signVec_mem_set {ι : Type*} (x : ι → ℝ) (j : ι) :
    signVec x j = -1 ∨ signVec x j = 0 ∨ signVec x j = 1 :=
  Real.sign_apply_eq (x j)

/-- Every component of `signVec x` has absolute value at most `1`. -/
theorem abs_signVec_le_one {ι : Type*} (x : ι → ℝ) (j : ι) : |signVec x j| ≤ 1 := by
  rcases signVec_mem_set x j with h | h | h <;> rw [h] <;> norm_num

/-- Multiplying the `j`th component of `x` by `signVec x j` recovers `|x j|`. -/
theorem signVec_mul_self {ι : Type*} (x : ι → ℝ) (j : ι) : signVec x j * x j = |x j| := by
  rcases lt_trichotomy (x j) 0 with hneg | hzero | hpos
  · simp [signVec_apply, Real.sign_of_neg hneg, abs_of_neg hneg]
  · simp [signVec_apply, hzero]
  · simp [signVec_apply, Real.sign_of_pos hpos, abs_of_pos hpos]

/-- Componentwise monotonicity of `signVec`: `x ≤ y` implies `signVec x ≤ signVec y`. -/
theorem signVec_mono {ι : Type*} {x y : ι → ℝ} (h : x ≤ y) : signVec x ≤ signVec y := by
  intro j
  have hj : x j ≤ y j := h j
  rcases lt_trichotomy (x j) 0 with hx | hx | hx <;>
    rcases lt_trichotomy (y j) 0 with hy | hy | hy
  · simp [Real.sign_of_neg hx, Real.sign_of_neg hy]
  · simp [Real.sign_of_neg hx, hy]
  · simp [Real.sign_of_neg hx, Real.sign_of_pos hy]
  · linarith
  · simp [hx, hy]
  · simp [hx, Real.sign_of_pos hy]
  · linarith
  · linarith
  · simp [Real.sign_of_pos hx, Real.sign_of_pos hy]

/-- The vector `1 - signVec x` is entrywise nonnegative. -/
theorem one_sub_signVec_nonneg {ι : Type*} (x : ι → ℝ) : 0 ≤ (1 : ι → ℝ) - signVec x := by
  intro j
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.one_apply, sub_nonneg]
  exact (le_abs_self _).trans (abs_signVec_le_one x j)

/-- A component of `signVec x` equals `1` if and only if the corresponding component of `x` is
strictly positive. -/
theorem signVec_apply_eq_one_iff {ι : Type*} {x : ι → ℝ} {j : ι} :
    signVec x j = 1 ↔ 0 < x j := by
  rw [signVec_apply]
  refine ⟨fun h ↦ ?_, Real.sign_of_pos⟩
  rcases lt_trichotomy (x j) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg] at h; norm_num at h
  · rw [hzero, Real.sign_zero] at h; norm_num at h
  · exact hpos

/-- A component of `signVec x` equals `-1` if and only if the corresponding component of `x` is
strictly negative. -/
theorem signVec_apply_eq_neg_one_iff {ι : Type*} {x : ι → ℝ} {j : ι} :
    signVec x j = -1 ↔ x j < 0 := by
  rw [signVec_apply]
  refine ⟨fun h ↦ ?_, Real.sign_of_neg⟩
  rcases lt_trichotomy (x j) 0 with hneg | hzero | hpos
  · exact hneg
  · rw [hzero, Real.sign_zero] at h; norm_num at h
  · rw [Real.sign_of_pos hpos] at h; norm_num at h

/-- Diagonal generalized Jacobian `D(x) = \mathrm{diag}(\mathrm{sign}(x))` of `x ↦ |x|`. -/
noncomputable def diagSign {ι : Type*} [DecidableEq ι] (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (signVec x)

/-- Definitional expansion of `diagSign`. -/
theorem diagSign_def {ι : Type*} [DecidableEq ι] (x : ι → ℝ) :
    diagSign x = Matrix.diagonal (signVec x) := by
  rfl

/-- Diagonal entries of `diagSign x` equal `signVec x`. -/
@[simp, grind =]
theorem diagSign_apply_self {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (j : ι) :
    diagSign x j j = signVec x j := by
  exact Matrix.diagonal_apply_eq _ j

/-- Off-diagonal entries of `diagSign x` vanish. -/
@[simp, grind =]
theorem diagSign_apply_ne {ι : Type*} [DecidableEq ι] (x : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    diagSign x i j = 0 := by
  exact Matrix.diagonal_apply_ne _ hij

/-- `diagSign x` is symmetric. -/
@[simp]
theorem diagSign_transpose {ι : Type*} [DecidableEq ι] (x : ι → ℝ) :
    (diagSign x)ᵀ = diagSign x := by
  rw [diagSign_def, Matrix.diagonal_transpose]

/-- Acting by `diagSign x` on `x` produces the entrywise absolute value vector `|x|`. -/
@[simp]
theorem diagSign_mulVec_self {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    diagSign x *ᵥ x = |x| := by
  ext j
  rw [diagSign_def, Matrix.mulVec_diagonal, Pi.abs_apply, signVec_mul_self]

/-- Identity `(A - diagSign x) *ᵥ x = A *ᵥ x - |x|`. -/
theorem mulVec_sub_diagSign_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    (A - diagSign x) *ᵥ x = A *ᵥ x - |x| := by
  rw [Matrix.sub_mulVec, diagSign_mulVec_self]

/-- `x` solves `A *ᵥ x - |x| = b` if and only if `(A - diagSign x) *ᵥ x = b`. -/
theorem isAVESolution_iff_sub_diagSign_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {b x : ι → ℝ} :
    IsAVESolution A b x ↔ (A - diagSign x) *ᵥ x = b := by
  rw [isAVESolution_iff, mulVec_sub_diagSign_self]

/-- `diagSign x = 1` holds if and only if every component of `x` is strictly positive. -/
theorem diagSign_eq_one_iff {ι : Type*} [DecidableEq ι] {x : ι → ℝ} :
    diagSign x = 1 ↔ ∀ j, 0 < x j := by
  constructor
  · intro h j
    have hjj := congr_fun₂ h j j
    rw [diagSign_apply_self, Matrix.one_apply_eq] at hjj
    exact signVec_apply_eq_one_iff.mp hjj
  · intro h
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [diagSign_apply_self, signVec_apply, Real.sign_of_pos (h i), Matrix.one_apply_eq]
    · rw [diagSign_apply_ne x hij, Matrix.one_apply_ne hij]

/-- `diagSign x ≠ 1` holds if and only if `x` has at least one nonpositive component. -/
theorem diagSign_ne_one_iff {ι : Type*} [DecidableEq ι] {x : ι → ℝ} :
    diagSign x ≠ 1 ↔ ∃ j, x j ≤ 0 := by
  rw [Ne, diagSign_eq_one_iff]
  push Not
  rfl

/-- Diagonal representation of `1 - diagSign x`. -/
theorem one_sub_diagSign_eq_diagonal {ι : Type*} [DecidableEq ι] (x : ι → ℝ) :
    (1 : Matrix ι ι ℝ) - diagSign x = Matrix.diagonal (fun j ↦ 1 - signVec x j) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Entrywise bound `|(diagSign x)_{ij}| ≤ I_{ij}`. -/
theorem entrywiseAbs_diagSign_le_one {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (i j : ι) :
    (diagSign x).entrywiseAbs i j ≤ (1 : Matrix ι ι ℝ) i j := by
  by_cases hij : i = j
  · subst hij
    rw [Matrix.entrywiseAbs_apply, diagSign_apply_self, Real.norm_eq_abs, Matrix.one_apply_eq]
    exact abs_signVec_le_one x i
  · rw [Matrix.entrywiseAbs_apply, diagSign_apply_ne x hij, norm_zero, Matrix.one_apply_ne hij]

/-- Right-multiplying any real matrix by `diagSign x` does not increase its entrywise modulus. -/
theorem entrywiseAbs_mul_diagSign_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x : ι → ℝ) (i j : ι) :
    (M * diagSign x).entrywiseAbs i j ≤ M.entrywiseAbs i j := by
  rw [diagSign_def, Matrix.entrywiseAbs_apply, Matrix.mul_diagonal, Real.norm_eq_abs, abs_mul,
    Matrix.entrywiseAbs_apply, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_signVec_le_one x j)

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm `‖diagSign x‖` is at most `1`. -/
theorem l2_opNorm_diagSign_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    ‖diagSign x‖ ≤ 1 := by
  rw [diagSign_def, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
    rw [Real.norm_eq_abs]
    exact abs_signVec_le_one x j

end AVEAndSign

section GNMIteration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single generalized Newton iteration map `x ↦ (A - diagSign x)⁻¹ *ᵥ b`. -/
noncomputable def gnmStep (A : Matrix ι ι ℝ) (b x : ι → ℝ) : ι → ℝ :=
  (A - diagSign x)⁻¹ *ᵥ b

/-- Definitional expansion of `gnmStep`. -/
theorem gnmStep_def (A : Matrix ι ι ℝ) (b x : ι → ℝ) :
    gnmStep A b x = (A - diagSign x)⁻¹ *ᵥ b := by
  rfl

/-- Generalized Newton iterate sequence `x^0 = x₀`, `x^{i+1} = (A - D(x^i))⁻¹ *ᵥ b`. -/
noncomputable def gnmSeq (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => x₀
  | i + 1 => (A - diagSign (gnmSeq A b x₀ i))⁻¹ *ᵥ b

/-- Initial iterate `gnmSeq A b x₀ 0 = x₀`. -/
@[simp, grind =]
theorem gnmSeq_zero (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) :
    gnmSeq A b x₀ 0 = x₀ := by
  rfl

/-- Successor recurrence `gnmSeq A b x₀ (i + 1) = (A - diagSign (gnmSeq A b x₀ i))⁻¹ *ᵥ b`. -/
@[simp, grind =]
theorem gnmSeq_succ (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) (i : ℕ) :
    gnmSeq A b x₀ (i + 1) = (A - diagSign (gnmSeq A b x₀ i))⁻¹ *ᵥ b := by
  rfl

/-- Representation of `gnmSeq` as the `i`-fold iterate of `gnmStep A b` applied to `x₀`. -/
theorem gnmSeq_def (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) (i : ℕ) :
    gnmSeq A b x₀ i = (gnmStep A b)^[i] x₀ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ← ih, gnmSeq_succ, gnmStep_def]

/-- Whenever `A - diagSign (gnmSeq A b x₀ i)` is nonsingular, the next generalized Newton iterate
satisfies `(A - diagSign (gnmSeq A b x₀ i)) *ᵥ gnmSeq A b x₀ (i + 1) = b`. -/
theorem sub_diagSign_mulVec_gnmSeq_succ {A : Matrix ι ι ℝ} {b x₀ : ι → ℝ} {i : ℕ}
    (h : IsUnit (A - diagSign (gnmSeq A b x₀ i))) :
    (A - diagSign (gnmSeq A b x₀ i)) *ᵥ gnmSeq A b x₀ (i + 1) = b := by
  rw [gnmSeq_succ, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h), Matrix.one_mulVec]

/-- Finite-horizon well-definedness of the generalized Newton sequence up to step `m`: for every
`k < m`, the iteration matrix `A - diagSign (gnmSeq A b x₀ k)` is nonsingular. -/
def IsGNMDefinedUpTo (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) (m : ℕ) : Prop :=
  ∀ k < m, IsUnit (A - diagSign (gnmSeq A b x₀ k))

/-- Definitional expansion of `IsGNMDefinedUpTo`. -/
theorem isGNMDefinedUpTo_def (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) (m : ℕ) :
    IsGNMDefinedUpTo A b x₀ m ↔ ∀ k < m, IsUnit (A - diagSign (gnmSeq A b x₀ k)) :=
  Iff.rfl

/-- Characterization of `IsGNMDefinedUpTo`. -/
@[simp, grind =]
theorem isGNMDefinedUpTo_iff {A : Matrix ι ι ℝ} {b x₀ : ι → ℝ} {m : ℕ} :
    IsGNMDefinedUpTo A b x₀ m ↔ ∀ k < m, IsUnit (A - diagSign (gnmSeq A b x₀ k)) :=
  Iff.rfl

/-- Nonsingularity of `A - diagSign (gnmSeq A b x₀ k)` for `k < m` from `IsGNMDefinedUpTo`. -/
theorem IsGNMDefinedUpTo.isUnit {A : Matrix ι ι ℝ} {b x₀ : ι → ℝ} {m : ℕ}
    (h : IsGNMDefinedUpTo A b x₀ m) {k : ℕ} (hk : k < m) :
    IsUnit (A - diagSign (gnmSeq A b x₀ k)) :=
  h k hk

/-- Downward monotonicity of `IsGNMDefinedUpTo` in the step bound. -/
theorem IsGNMDefinedUpTo.mono {A : Matrix ι ι ℝ} {b x₀ : ι → ℝ} {m n : ℕ}
    (h : IsGNMDefinedUpTo A b x₀ n) (hmn : m ≤ n) :
    IsGNMDefinedUpTo A b x₀ m :=
  fun k hk ↦ h k (lt_of_lt_of_le hk hmn)

/-- Global well-definedness of the generalized Newton sequence: `A - diagSign (gnmSeq A b x₀ k)`
is nonsingular at every iteration `k : ℕ`. -/
def IsGNMWellDefined (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) : Prop :=
  ∀ k : ℕ, IsUnit (A - diagSign (gnmSeq A b x₀ k))

/-- Definitional expansion of `IsGNMWellDefined`. -/
theorem isGNMWellDefined_def (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) :
    IsGNMWellDefined A b x₀ ↔ ∀ k : ℕ, IsUnit (A - diagSign (gnmSeq A b x₀ k)) :=
  Iff.rfl

/-- Characterization of `IsGNMWellDefined`. -/
@[simp, grind =]
theorem isGNMWellDefined_iff {A : Matrix ι ι ℝ} {b x₀ : ι → ℝ} :
    IsGNMWellDefined A b x₀ ↔ ∀ k : ℕ, IsUnit (A - diagSign (gnmSeq A b x₀ k)) :=
  Iff.rfl

/-- Nonsingularity of `A - diagSign (gnmSeq A b x₀ k)` from `IsGNMWellDefined`. -/
theorem IsGNMWellDefined.isUnit {A : Matrix ι ι ℝ} {b x₀ : ι → ℝ}
    (h : IsGNMWellDefined A b x₀) (k : ℕ) :
    IsUnit (A - diagSign (gnmSeq A b x₀ k)) :=
  h k

/-- Global well-definedness implies finite-horizon well-definedness up to any `m`. -/
theorem IsGNMWellDefined.isGNMDefinedUpTo {A : Matrix ι ι ℝ} {b x₀ : ι → ℝ}
    (h : IsGNMWellDefined A b x₀) (m : ℕ) :
    IsGNMDefinedUpTo A b x₀ m :=
  fun k _ ↦ h k

end GNMIteration

/-! ### 2. Regular interval matrices `[A - I, A + I]` -/

section RegularInterval

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The interval matrix `[A - 1, A + 1]` is **regular** if every matrix `X` satisfying
`A - 1 ≤ X ≤ A + 1` entrywise is nonsingular (`IsUnit X`). -/
def IsRegularInterval (A : Matrix ι ι ℝ) : Prop :=
  ∀ X : Matrix ι ι ℝ, (∀ i j, (A - 1) i j ≤ X i j) → (∀ i j, X i j ≤ (A + 1) i j) → IsUnit X

/-- Definitional expansion of `IsRegularInterval`. -/
theorem isRegularInterval_def (A : Matrix ι ι ℝ) :
    IsRegularInterval A ↔
      ∀ X : Matrix ι ι ℝ, (∀ i j, (A - 1) i j ≤ X i j) → (∀ i j, X i j ≤ (A + 1) i j) →
        IsUnit X :=
  Iff.rfl

/-- Characterization of `IsRegularInterval`. -/
@[simp, grind =]
theorem isRegularInterval_iff {A : Matrix ι ι ℝ} :
    IsRegularInterval A ↔
      ∀ X : Matrix ι ι ℝ, (∀ i j, (A - 1) i j ≤ X i j) → (∀ i j, X i j ≤ (A + 1) i j) →
        IsUnit X :=
  Iff.rfl

/-- Since `A - 1` and `A + 1` agree off the diagonal, `[A - 1, A + 1]` is regular if and only if
`A - Matrix.diagonal d` is nonsingular for every diagonal vector `d` with `-1 ≤ d i ≤ 1`. -/
theorem isRegularInterval_iff_forall_diagonal {A : Matrix ι ι ℝ} :
    IsRegularInterval A ↔
      ∀ d : ι → ℝ, (∀ i, -1 ≤ d i ∧ d i ≤ 1) → IsUnit (A - Matrix.diagonal d) := by
  constructor
  · intro hA d hd
    refine hA (A - Matrix.diagonal d) (fun i j ↦ ?_) (fun i j ↦ ?_)
    · by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
        linarith [(hd i).2]
      · simp [hij]
    · by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq,
          Matrix.diagonal_apply_eq]
        linarith [(hd i).1]
      · simp [hij]
  · intro hd X hlo hhi
    let d : ι → ℝ := fun i ↦ A i i - X i i
    have hd_mem : ∀ i, -1 ≤ d i ∧ d i ≤ 1 := fun i ↦ by
      have h1 := hlo i i
      have h2 := hhi i i
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq] at h1 h2
      exact ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
    have hX : X = A - Matrix.diagonal d := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [d]
      · have h1 := hlo i j
        have h2 := hhi i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_ne hij, sub_zero,
          add_zero] at h1 h2
        rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, sub_zero]
        exact le_antisymm h2 h1
    rw [hX]
    exact hd d hd_mem

/-- If `[A - 1, A + 1]` is regular, the generalized Newton sequence is globally well-defined for
every right-hand side `b` and initial vector `x₀`. -/
theorem IsRegularInterval.isGNMWellDefined {A : Matrix ι ι ℝ} (hA : IsRegularInterval A)
    (b x₀ : ι → ℝ) : IsGNMWellDefined A b x₀ := by
  intro k
  rw [diagSign_def]
  exact isRegularInterval_iff_forall_diagonal.mp hA _ fun i ↦
    abs_le.mp (abs_signVec_le_one (gnmSeq A b x₀ k) i)

/-- If `[A - 1, A + 1]` is regular, any two solutions of `A *ᵥ x - |x| = b` coincide. -/
theorem eq_of_isAVESolution_of_isRegularInterval {A : Matrix ι ι ℝ} (hA : IsRegularInterval A)
    {b x y : ι → ℝ} (hx : IsAVESolution A b x) (hy : IsAVESolution A b y) : x = y := by
  let d : ι → ℝ := fun j ↦ if x j = y j then 0 else (|x j| - |y j|) / (x j - y j)
  have hd : ∀ j, -1 ≤ d j ∧ d j ≤ 1 := fun j ↦ by
    dsimp only [d]
    split_ifs with hxy
    · exact ⟨by norm_num, by norm_num⟩
    · refine abs_le.mp ?_
      have hsub_ne : x j - y j ≠ 0 := sub_ne_zero.mpr hxy
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr hsub_ne)).mpr (abs_abs_sub_abs_le (x j) (y j))
  have hsec : Matrix.diagonal d *ᵥ (x - y) = |x| - |y| := by
    ext j
    rw [Matrix.mulVec_diagonal, Pi.sub_apply, Pi.sub_apply, Pi.abs_apply, Pi.abs_apply]
    dsimp only [d]
    split_ifs with hxy
    · simp [hxy]
    · exact div_mul_cancel₀ _ (sub_ne_zero.mpr hxy)
  have hker : (A - Matrix.diagonal d) *ᵥ (x - y) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, hsec]
    ext j
    have hxj := congrFun hx.mulVec_sub_abs_eq j
    have hyj := congrFun hy.mulVec_sub_abs_eq j
    simp only [Pi.sub_apply, Pi.abs_apply, Pi.zero_apply] at hxj hyj ⊢
    linarith
  have hu : IsUnit (A - Matrix.diagonal d) := isRegularInterval_iff_forall_diagonal.mp hA d hd
  have hdet : IsUnit (A - Matrix.diagonal d).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hzero : x - y = 0 := by
    calc x - y = 1 *ᵥ (x - y) := (Matrix.one_mulVec _).symm
      _ = ((A - Matrix.diagonal d)⁻¹ * (A - Matrix.diagonal d)) *ᵥ (x - y) := by
          rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (A - Matrix.diagonal d)⁻¹ *ᵥ ((A - Matrix.diagonal d) *ᵥ (x - y)) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hker, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hzero

open scoped Matrix.Norms.L2Operator in
/-- Sufficient operator-norm condition for interval regularity: if `A` is nonsingular and
`‖A⁻¹‖ < 1` in the Euclidean `L²` operator norm, then `[A - 1, A + 1]` is regular. -/
theorem isRegularInterval_of_l2_opNorm_inv_lt_one {A : Matrix ι ι ℝ}
    (hA : IsUnit A) (hnorm : ‖A⁻¹‖ < 1) : IsRegularInterval A := by
  rw [isRegularInterval_iff_forall_diagonal]
  intro d hd
  have hd_norm : ‖(Matrix.diagonal d : Matrix ι ι ℝ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr (hd i)
  have hprod_lt : ‖A⁻¹ * Matrix.diagonal d‖ < 1 :=
    (norm_mul_le A⁻¹ (Matrix.diagonal d)).trans_lt
      (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hd_norm) hnorm)
  have hu1 : IsUnit ((1 : Matrix ι ι ℝ) - A⁻¹ * Matrix.diagonal d) :=
    isUnit_one_sub_of_norm_lt_one hprod_lt
  have hmul : A * ((1 : Matrix ι ι ℝ) - A⁻¹ * Matrix.diagonal d) = A - Matrix.diagonal d := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), Matrix.one_mul]
  rw [← hmul]
  exact hA.mul hu1

/-- Sufficient spectral-radius condition for interval regularity: if `A` is nonsingular and
`Matrix.perronRoot A⁻¹.entrywiseAbs < 1`, then `[A - 1, A + 1]` is regular. -/
theorem isRegularInterval_of_perronRoot_entrywiseAbs_inv_lt_one {A : Matrix ι ι ℝ}
    (hA : IsUnit A) (hρ : Matrix.perronRoot A⁻¹.entrywiseAbs < 1) :
    IsRegularInterval A := by
  rw [isRegularInterval_iff_forall_diagonal]
  intro d hd
  have hdom : ∀ i j, (A⁻¹ * Matrix.diagonal d).entrywiseAbs i j ≤ A⁻¹.entrywiseAbs i j := by
    intro i j
    rw [Matrix.entrywiseAbs_apply, Matrix.mul_diagonal, Real.norm_eq_abs, abs_mul,
      Matrix.entrywiseAbs_apply, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (hd j))
  have hρ_lt : Matrix.perronRoot (A⁻¹ * Matrix.diagonal d) < 1 :=
    (Matrix.perronRoot_le_perronRoot_entrywiseAbs _).trans_lt <|
      (Matrix.perronRoot_le_of_entrywise_le
        (Matrix.entrywiseAbs_isEntrywiseNonneg _) hdom).trans_lt hρ
  have hu1 : IsUnit ((1 : Matrix ι ι ℝ) - A⁻¹ * Matrix.diagonal d) :=
    Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ_lt
  have hmul : A * ((1 : Matrix ι ι ℝ) - A⁻¹ * Matrix.diagonal d) = A - Matrix.diagonal d := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), Matrix.one_mul]
  rw [← hmul]
  exact hA.mul hu1

/-- If `A - 1` is a nonsingular M-matrix, then `[A - 1, A + 1]` is regular. -/
theorem isRegularInterval_of_isNonsingularMMatrix_sub_one {A : Matrix ι ι ℝ}
    (hA : (A - 1).IsNonsingularMMatrix) : IsRegularInterval A := by
  rw [isRegularInterval_iff_forall_diagonal]
  intro d hd
  have hsplit : A - Matrix.diagonal d = (A - 1) + Matrix.diagonal (fun i ↦ 1 - d i) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      ring
    · simp [hij]
  rw [hsplit]
  exact (hA.add_diagonal fun i ↦ sub_nonneg.mpr (hd i).2).isUnit

end RegularInterval

/-! ### 3. Preliminaries on nonnegative matrices and M-matrices -/

section MMatrixAndPerronPreliminaries

private lemma exists_pos_shift_of_isZMatrix {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    ∃ α : ℝ, 0 < α ∧ (∀ i, A i i < α) ∧ (α • (1 : Matrix ι ι ℝ) - A).IsEntrywiseNonneg := by
  let _ := Fintype.ofFinite ι
  let α : ℝ := 1 + ∑ i : ι, max (A i i) 0
  have hα_pos : 0 < α := by
    have hsum : 0 ≤ ∑ i : ι, max (A i i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    linarith
  have hα_gt : ∀ i : ι, A i i < α := fun i ↦ by
    have hle : A i i ≤ ∑ j : ι, max (A j j) 0 :=
      (le_max_left (A i i) 0).trans <|
        Finset.single_le_sum (fun j _ ↦ le_max_right (A j j) 0) (Finset.mem_univ i)
    linarith
  refine ⟨α, hα_pos, hα_gt, Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ ?_⟩
  change 0 ≤ α * (1 : Matrix ι ι ℝ) i j - A i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, mul_one]
    exact (sub_pos.mpr (hα_gt i)).le
  · rw [Matrix.one_apply_ne hij, mul_zero, zero_sub, neg_nonneg]
    exact hZ.offDiag_nonpos hij

private lemma isMMatrix_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsMMatrix) : Aᵀ.IsMMatrix := by
  obtain ⟨α, N, hα, hN, hρ, hEq⟩ := Matrix.isMMatrix_iff.mp hA
  refine Matrix.isMMatrix_iff.mpr ⟨α, Nᵀ, hα, hN.transpose, ?_, ?_⟩
  · rwa [Matrix.perronRoot_transpose]
  · rw [hEq, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]

/-- A real square matrix is an M-matrix if and only if its transpose is an M-matrix. -/
theorem isMMatrix_transpose_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} :
    Aᵀ.IsMMatrix ↔ A.IsMMatrix :=
  ⟨fun h ↦ by simpa using isMMatrix_transpose h, isMMatrix_transpose⟩

/-- A real square matrix is a nonsingular M-matrix if and only if its transpose is a nonsingular
M-matrix. -/
theorem isNonsingularMMatrix_transpose_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} : Aᵀ.IsNonsingularMMatrix ↔ A.IsNonsingularMMatrix := by
  rw [Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix,
    Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix,
    Matrix.isZMatrix_transpose_iff, Matrix.isPMatrix_transpose_iff]

/-- A real square matrix is a singular M-matrix if and only if its transpose is a singular
M-matrix. -/
theorem isSingularMMatrix_transpose_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} : Aᵀ.IsSingularMMatrix ↔ A.IsSingularMMatrix := by
  rw [Matrix.isSingularMMatrix_iff, Matrix.isSingularMMatrix_iff, isMMatrix_transpose_iff,
    Matrix.det_transpose]

/-- Every entrywise nonnegative square matrix on a nonempty finite index type admits a nonzero
nonnegative eigenvector for its spectral radius `Matrix.perronRoot A`. -/
theorem perronRoot_isEigenvalue_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) :
    ∃ u : ι → ℝ, 0 ≤ u ∧ u ≠ 0 ∧ A *ᵥ u = Matrix.perronRoot A • u := by
  obtain ⟨r, hr0, hspec, u, hu0, hune, hAu⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hA.apply i j)
  have hr : Matrix.perronRoot A = r := by
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  exact ⟨u, hu0, hune, hr ▸ hAu⟩

/-- For an entrywise nonnegative square matrix on a nonempty finite index type, `Matrix.perronRoot
A` is an eigenvalue of `A.toLin'`. -/
theorem hasEigenvalue_perronRoot_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) :
    Module.End.HasEigenvalue A.toLin' (Matrix.perronRoot A) := by
  obtain ⟨u, _, hune, hAu⟩ := perronRoot_isEigenvalue_of_nonneg hA
  refine Module.End.hasEigenvalue_iff.mpr fun hbot ↦ hune ?_
  have hmem : u ∈ Module.End.eigenspace A.toLin' (Matrix.perronRoot A) :=
    Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact hAu)
  rwa [hbot, Submodule.mem_bot] at hmem

/-- **Perron–Frobenius theorem for irreducible matrices**: if `A` is irreducible on a nonempty
finite index type, then `Matrix.perronRoot A > 0` and `A` admits a strictly positive eigenvector
for `Matrix.perronRoot A` that is unique up to scalar multiples. -/
theorem perronRoot_pos_and_exists_pos_eigenvector_unique_of_isIrreducible
    {ι : Type*} [Fintype ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    0 < Matrix.perronRoot A ∧
      ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ A *ᵥ u = Matrix.perronRoot A • u ∧
        ∀ w : ι → ℝ, A *ᵥ w = Matrix.perronRoot A • w → ∃ c : ℝ, w = c • u := by
  obtain ⟨r, hr, u, hu, hAu⟩ := hA.exists_mulVec_eq_smul
  have hr_eq : Matrix.perronRoot A = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hA hr.le hu hAu
  have hAu' : A *ᵥ u = Matrix.perronRoot A • u := hr_eq ▸ hAu
  exact ⟨hr_eq ▸ hr, u, hu, hAu', fun w hAw ↦ hA.exists_eq_smul_of_mulVec_eq_smul hu hAu' hAw⟩

/-- On a nontrivial finite index type, a block-irreducible entrywise nonnegative matrix has
strictly positive spectral radius and a strictly positive Perron eigenvector unique up to scalar
multiples. -/
theorem perronRoot_pos_and_exists_pos_eigenvector_unique_of_isBlockIrreducible
    {ι : Type*} [Fintype ι] [Nontrivial ι] {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) (hirr : A.IsBlockIrreducible) :
    0 < Matrix.perronRoot A ∧
      ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ A *ᵥ u = Matrix.perronRoot A • u ∧
        ∀ w : ι → ℝ, A *ᵥ w = Matrix.perronRoot A • w → ∃ c : ℝ, w = c • u :=
  perronRoot_pos_and_exists_pos_eigenvector_unique_of_isIrreducible
    ((Matrix.isIrreducible_iff_isBlockIrreducible hA).mpr hirr)

/-- Every block-irreducible singular M-matrix admits a strictly positive nullvector `u > 0` with
`A *ᵥ u = 0`, unique up to scalar multiples. -/
theorem exists_pos_mulVec_eq_zero_unique_of_isSingularMMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hirr : A.IsBlockIrreducible) (hsing : A.IsSingularMMatrix) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ A *ᵥ u = 0 ∧
      ∀ w : ι → ℝ, A *ᵥ w = 0 → ∃ c : ℝ, w = c • u := by
  have _ : Nonempty ι := hirr.nonempty
  have hM : A.IsMMatrix := hsing.isMMatrix
  have hZ : A.IsZMatrix := hsing.isZMatrix
  have hdet : A.det = 0 := hsing.det_eq_zero
  obtain ⟨α, hα_pos, hα_gt, hN⟩ := exists_pos_shift_of_isZMatrix hZ
  let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
  have hNirr : N.IsIrreducible := hirr.isIrreducible_smul_one_sub hZ hα_gt
  obtain ⟨_, u, hu_pos, hNu, _⟩ :=
    perronRoot_pos_and_exists_pos_eigenvector_unique_of_isIrreducible hNirr
  set ρ := Matrix.perronRoot N
  have hα_le : α ≤ ρ := by
    by_contra hlt
    push Not at hlt
    have hns : A.IsNonsingularMMatrix :=
      Matrix.isNonsingularMMatrix_iff.mpr ⟨α, N, hα_pos.le, hN, hlt, by simp [N]⟩
    exact hns.det_ne_zero hdet
  have hρ_le : ρ ≤ α := by
    by_contra hgt
    push Not at hgt
    have hP : (A + ((ρ - α) / 2) • (1 : Matrix ι ι ℝ)).IsPMatrix :=
      ((Matrix.isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hM).2
        ((ρ - α) / 2) (by linarith)).isPMatrix
    obtain ⟨i₀⟩ := hirr.nonempty
    obtain ⟨i, hi⟩ := hP.exists_mul_mulVec_pos (Function.ne_iff.mpr ⟨i₀, (hu_pos i₀).ne'⟩)
    have hAu_shift : (A + ((ρ - α) / 2) • (1 : Matrix ι ι ℝ)) *ᵥ u =
        (α + (ρ - α) / 2 - ρ) • u := by
      have hAN : A = α • (1 : Matrix ι ι ℝ) - N := by simp [N]
      rw [hAN, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hNu]
      ext j; simp [ρ]; ring
    rw [hAu_shift, Pi.smul_apply, smul_eq_mul] at hi
    have hle0 : (α + (ρ - α) / 2 - ρ) * (u i * u i) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_self_nonneg (u i))
    linarith
  have hρα : ρ = α := le_antisymm hρ_le hα_le
  have hAu : A *ᵥ u = 0 := by
    have hAN : A = α • (1 : Matrix ι ι ℝ) - N := by simp [N]
    rw [hAN, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hNu, hρα, sub_self]
  exact ⟨u, hu_pos, hAu, fun w hAw ↦
    (hZ.mulVec_eq_zero_iff_exists_smul_of_isBlockIrreducible hirr hu_pos hAu w).mp hAw⟩

/-- A Z-matrix `A` is a nonsingular M-matrix if and only if `A` is nonsingular (`IsUnit A`) and
`A⁻¹` is entrywise nonnegative. -/
theorem isNonsingularMMatrix_iff_isUnit_and_inv_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    A.IsNonsingularMMatrix ↔ IsUnit A ∧ A⁻¹.IsEntrywiseNonneg := by
  constructor
  · intro hA
    obtain ⟨α, N, _, hN, hρ, rfl⟩ := Matrix.isNonsingularMMatrix_iff.mp hA
    exact ⟨Matrix.isUnit_smul_one_sub_of_perronRoot_lt hρ,
      Matrix.inv_smul_one_sub_isEntrywiseNonneg_of_perronRoot_lt hN hρ⟩
  · rintro ⟨hu, hinv⟩
    obtain ⟨α, hα_pos, _, hN⟩ := exists_pos_shift_of_isZMatrix hZ
    let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
    have hAN : α • (1 : Matrix ι ι ℝ) - N = A := by simp [N]
    have hu' : IsUnit (α • (1 : Matrix ι ι ℝ) - N) := hAN.symm ▸ hu
    have hinv' : (α • (1 : Matrix ι ι ℝ) - N)⁻¹.IsEntrywiseNonneg := hAN.symm ▸ hinv
    have hw_pos : ∀ i, 0 < Matrix.perronWeight N α i :=
      Matrix.perronWeight_pos_of_isUnit_inv_nonneg hu' hinv'
    have hNw : ∀ i, (N *ᵥ Matrix.perronWeight N α) i < α * Matrix.perronWeight N α i := fun i ↦ by
      have hi := congrFun (Matrix.mulVec_perronWeight_of_isUnit hu') i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      linarith
    exact Matrix.isNonsingularMMatrix_iff.mpr
      ⟨α, N, hα_pos.le, hN, Matrix.perronRoot_lt_of_exists_pos_mulVec_lt hN hα_pos hw_pos hNw,
        hAN.symm⟩

/-- A block-irreducible Z-matrix `A` is a nonsingular M-matrix if and only if there exists a
strictly positive vector `u > 0` such that `A *ᵥ u` is nonnegative and nonzero. -/
theorem isNonsingularMMatrix_iff_exists_pos_mulVec_nonneg_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hirr : A.IsBlockIrreducible) :
    A.IsNonsingularMMatrix ↔ ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ 0 ≤ A *ᵥ u ∧ A *ᵥ u ≠ 0 := by
  have _ : Nonempty ι := hirr.nonempty
  constructor
  · intro hA
    obtain ⟨hu, hinv⟩ := (isNonsingularMMatrix_iff_isUnit_and_inv_nonneg hZ).mp hA
    obtain ⟨α, hα_pos, _, _⟩ := exists_pos_shift_of_isZMatrix hZ
    let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
    have hAN : α • (1 : Matrix ι ι ℝ) - N = A := by simp [N]
    let u : ι → ℝ := A⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))
    have hu_eq : u = Matrix.perronWeight N α := by rw [Matrix.perronWeight_def, hAN]
    have hu_pos : ∀ i, 0 < u i := fun i ↦ by
      rw [hu_eq]
      exact Matrix.perronWeight_pos_of_isUnit_inv_nonneg (hAN.symm ▸ hu) (hAN.symm ▸ hinv) i
    have hAu : A *ᵥ u = fun _ ↦ (1 : ℝ) := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]
    obtain ⟨i₀⟩ := hirr.nonempty
    exact ⟨u, hu_pos, hAu ▸ fun _ ↦ zero_le_one,
      hAu ▸ fun h0 ↦ one_ne_zero (congrFun h0 i₀)⟩
  · rintro ⟨u, hu_pos, hAu_nn, hAu_ne⟩
    obtain ⟨α, hα_pos, hα_gt, hN⟩ := exists_pos_shift_of_isZMatrix hZ
    let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
    have hNirr : N.IsIrreducible := hirr.isIrreducible_smul_one_sub hZ hα_gt
    obtain ⟨_, v, hv_pos, hNTv, _⟩ :=
      perronRoot_pos_and_exists_pos_eigenvector_unique_of_isIrreducible hNirr.transpose
    rw [Matrix.perronRoot_transpose] at hNTv
    set r := Matrix.perronRoot N
    obtain ⟨i₀, hi₀_ne⟩ := Function.ne_iff.mp hAu_ne
    have hdot_pos : 0 < v ⬝ᵥ (A *ᵥ u) :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (hv_pos i).le (hAu_nn i))
        ⟨i₀, Finset.mem_univ i₀,
          mul_pos (hv_pos i₀) (lt_of_le_of_ne (hAu_nn i₀) hi₀_ne.symm)⟩
    have hdot_vu : 0 < v ⬝ᵥ u :=
      Finset.sum_pos (fun i _ ↦ mul_pos (hv_pos i) (hu_pos i)) Finset.univ_nonempty
    have hdot_N : v ⬝ᵥ (N *ᵥ u) = r * (v ⬝ᵥ u) := by
      calc v ⬝ᵥ (N *ᵥ u) = (v ᵥ* N) ⬝ᵥ u := Matrix.dotProduct_mulVec v N u
        _ = (Nᵀ *ᵥ v) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
        _ = (r • v) ⬝ᵥ u := by rw [hNTv]
        _ = r * (v ⬝ᵥ u) := by rw [smul_dotProduct, smul_eq_mul]
    have hdot_eq : v ⬝ᵥ (A *ᵥ u) = (α - r) * (v ⬝ᵥ u) := by
      have hAN : A = α • (1 : Matrix ι ι ℝ) - N := by simp [N]
      rw [hAN, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot_N, sub_mul]
    have hlt : r < α := by
      have hsub_pos : 0 < α - r := pos_of_mul_pos_left (hdot_eq ▸ hdot_pos) hdot_vu.le
      linarith
    exact Matrix.isNonsingularMMatrix_iff.mpr ⟨α, N, hα_pos.le, hN, hlt, by simp [N]⟩

/-- For any real square matrix `X`, its spectral radius is bounded above by the spectral radius of
its entrywise absolute value `X.entrywiseAbs`. -/
theorem perronRoot_le_perronRoot_abs {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) :
    Matrix.perronRoot X ≤ Matrix.perronRoot X.entrywiseAbs :=
  Matrix.perronRoot_le_perronRoot_entrywiseAbs X

/-- Entrywise monotonicity of the spectral radius on nonnegative matrices: if `0 ≤ X ≤ Y`
entrywise, then `Matrix.perronRoot X ≤ Matrix.perronRoot Y`. -/
theorem perronRoot_mono_of_nonneg {ι : Type*} [Fintype ι] {X Y : Matrix ι ι ℝ}
    (hX : X.IsEntrywiseNonneg) (hXY : ∀ i j, X i j ≤ Y i j) :
    Matrix.perronRoot X ≤ Matrix.perronRoot Y :=
  Matrix.perronRoot_le_of_entrywise_le hX hXY

/-- For an entrywise nonnegative real square matrix `X` with `Matrix.perronRoot X < 1`, the matrix
`Y = (1 - X)⁻¹ * X` has spectral radius `Matrix.perronRoot X / (1 - Matrix.perronRoot X)`. -/
theorem perronRoot_inv_one_sub_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : X.IsEntrywiseNonneg) (hρ : Matrix.perronRoot X < 1) :
    Matrix.perronRoot (((1 : Matrix ι ι ℝ) - X)⁻¹ * X) =
      Matrix.perronRoot X / (1 - Matrix.perronRoot X) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Matrix.perronRoot_eq_zero_of_isEmpty]
  · set r := Matrix.perronRoot X
    set Y : Matrix ι ι ℝ := ((1 : Matrix ι ι ℝ) - X)⁻¹ * X
    have hr0 : 0 ≤ r := Matrix.perronRoot_nonneg X
    have h1r : 0 < 1 - r := sub_pos.mpr hρ
    have hs0 : 0 ≤ r / (1 - r) := div_nonneg hr0 h1r.le
    have hu : IsUnit ((1 : Matrix ι ι ℝ) - X) := Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ
    have hdet : IsUnit ((1 : Matrix ι ι ℝ) - X).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
    have hmul_l : ((1 : Matrix ι ι ℝ) - X)⁻¹ * ((1 : Matrix ι ι ℝ) - X) = 1 :=
      Matrix.nonsing_inv_mul _ hdet
    have hmul_r : ((1 : Matrix ι ι ℝ) - X) * ((1 : Matrix ι ι ℝ) - X)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hdet
    have hXY : ((1 : Matrix ι ι ℝ) - X) * Y = X := by
      dsimp only [Y]
      rw [← Matrix.mul_assoc, hmul_r, Matrix.one_mul]
    obtain ⟨v, _, hv_ne, hXv⟩ := perronRoot_isEigenvalue_of_nonneg hX
    have h1Xv : ((1 : Matrix ι ι ℝ) - X) *ᵥ v = (1 - r) • v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hXv, sub_smul, one_smul]
    have hinv_v : ((1 : Matrix ι ι ℝ) - X)⁻¹ *ᵥ v = (1 - r)⁻¹ • v := by
      have h1 : v = (1 - r) • (((1 : Matrix ι ι ℝ) - X)⁻¹ *ᵥ v) := by
        calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
          _ = (((1 : Matrix ι ι ℝ) - X)⁻¹ * ((1 : Matrix ι ι ℝ) - X)) *ᵥ v := by rw [hmul_l]
          _ = ((1 : Matrix ι ι ℝ) - X)⁻¹ *ᵥ (((1 : Matrix ι ι ℝ) - X) *ᵥ v) := by
              rw [Matrix.mulVec_mulVec]
          _ = (1 - r) • (((1 : Matrix ι ι ℝ) - X)⁻¹ *ᵥ v) := by
              rw [h1Xv, Matrix.mulVec_smul]
      calc ((1 : Matrix ι ι ℝ) - X)⁻¹ *ᵥ v
          = (1 - r)⁻¹ • ((1 - r) • (((1 : Matrix ι ι ℝ) - X)⁻¹ *ᵥ v)) := by
            rw [smul_smul, inv_mul_cancel₀ h1r.ne', one_smul]
        _ = (1 - r)⁻¹ • v := by rw [← h1]
    have hYv : Y *ᵥ v = (r / (1 - r)) • v := by
      dsimp only [Y]
      rw [← Matrix.mulVec_mulVec, hXv, Matrix.mulVec_smul, hinv_v, smul_smul, div_eq_mul_inv]
    have hspec : spectralRadius ℂ (Y.map Complex.ofReal) = ENNReal.ofReal (r / (1 - r)) := by
      refine Matrix.spectralRadius_eq_of_mulVec_eq_smul_of_forall_norm_le hv_ne hYv
        fun μ z hz hYz ↦ ?_
      have hXYc : ((1 : Matrix ι ι ℂ) - X.map Complex.ofReal) * Y.map Complex.ofReal =
          X.map Complex.ofReal := by
        have hmap := congrArg (Matrix.map · Complex.ofReal) hXY
        ext i j
        have hij := congr_fun₂ hmap i j
        simpa [Matrix.mul_apply, Matrix.one_apply, sub_mul] using hij
      have hXz_rel : (1 + μ) • (X.map Complex.ofReal *ᵥ z) = μ • z := by
        have hstep : X.map Complex.ofReal *ᵥ z = μ • z - μ • (X.map Complex.ofReal *ᵥ z) := by
          calc X.map Complex.ofReal *ᵥ z
              = (((1 : Matrix ι ι ℂ) - X.map Complex.ofReal) * Y.map Complex.ofReal) *ᵥ z := by
                rw [hXYc]
            _ = ((1 : Matrix ι ι ℂ) - X.map Complex.ofReal) *ᵥ (Y.map Complex.ofReal *ᵥ z) := by
                rw [Matrix.mulVec_mulVec]
            _ = ((1 : Matrix ι ι ℂ) - X.map Complex.ofReal) *ᵥ (μ • z) := by rw [hYz]
            _ = μ • z - μ • (X.map Complex.ofReal *ᵥ z) := by
                rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec, smul_sub]
        ext i
        have hi := congrFun hstep i
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
        linear_combination hi
      have h1μ : 1 + μ ≠ 0 := by
        intro h0
        have hμ : μ = -1 := by linear_combination h0
        rw [h0, zero_smul, hμ] at hXz_rel
        exact hz (neg_eq_zero.mp (by simpa using hXz_rel.symm))
      have hXz : X.map Complex.ofReal *ᵥ z = (μ / (1 + μ)) • z := by
        calc X.map Complex.ofReal *ᵥ z
            = (1 + μ)⁻¹ • ((1 + μ) • (X.map Complex.ofReal *ᵥ z)) := by
              rw [smul_smul, inv_mul_cancel₀ h1μ, one_smul]
          _ = (μ / (1 + μ)) • z := by rw [hXz_rel, smul_smul, div_eq_inv_mul]
      have hmem : μ / (1 + μ) ∈ spectrum ℂ (X.map Complex.ofReal) :=
        Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hXz⟩
      have hle_enn : (‖μ / (1 + μ)‖₊ : ENNReal) ≤ ENNReal.ofReal r := by
        rw [Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot X, spectralRadius_eq_of_unital]
        exact le_iSup₂_of_le (μ / (1 + μ)) hmem le_rfl
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hle_enn
      have hdiv_le : ‖μ / (1 + μ)‖ ≤ r := (ENNReal.ofReal_le_ofReal_iff hr0).mp hle_enn
      rw [norm_div] at hdiv_le
      have hnorm_pos : 0 < ‖1 + μ‖ := norm_pos_iff.mpr h1μ
      have hμ_le1 : ‖μ‖ ≤ r * ‖1 + μ‖ := (div_le_iff₀ hnorm_pos).mp hdiv_le
      have hμ_le2 : ‖μ‖ ≤ r * (1 + ‖μ‖) :=
        hμ_le1.trans <| mul_le_mul_of_nonneg_left
          ((norm_add_le (1 : ℂ) μ).trans_eq (by simp)) hr0
      rw [le_div_iff₀ h1r]
      linarith
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hs0]

end MMatrixAndPerronPreliminaries

end Papers.arxiv_2401_12407
