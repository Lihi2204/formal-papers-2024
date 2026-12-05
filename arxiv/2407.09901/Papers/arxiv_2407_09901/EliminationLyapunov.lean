module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoquan Zhou, Hao Wang, Tianxu Wang, Daqing
   Jiang, "Stochastic generalized Kolmogorov systems with small diffusion: II. Explicit
   approximations for periodic solutions in distribution", arXiv:2407.09901,
   https://arxiv.org/abs/2407.09901. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2407_09901.EliminationStepper

import PaperLib.Optimization.Control.DiscreteLyapunov.SpectralSolvability
import Mathlib.Basic.Real.Basic

/-!
# Standardized Discrete Lyapunov Solution, History Vectors, and Spectral Positivity

This module formalizes the complete algebraic cores (`Step 1` and `Step 2`) of Theorems 3.1, 3.2,
4.1, 4.2 and Corollaries 3.1, 4.1 from `arXiv:2407.09901`:

- Standardized similarity transformation `elimStdTransform` (`\mathcal{M}_{[1]\eta_k}`), full
  transformation `elimFullTransform`, pivot product `elimPivotProd`, symmetric positive-definite
  Toeplitz core `elimToeplitzCore` (`\Xi_{[1]\phi, \eta}`), and explicit rank-one Lyapunov solution
  `elimSolMatrix` (`\Sigma_{[1]\phi}`).
- Existence and uniqueness (`discreteLyapunovOp_elimSolMatrix_eq_zero`,
  `eq_elimSolMatrix_of_discreteLyapunovOp_eq_zero`) of the solution to
  `\Im_d(\Sigma_\phi, A, \amalg_{n, \phi}) = \mathbb{O}` in both full-rank (`\eta = n`) and
  block-upper-triangular (`\eta < n`) regimes.
- History vectors `elimHistoryVec` (`\mathbf{H}_{[1]\phi, j}`), telescoping identity
  `elimHistoryVec_telescoping`, positive semidefiniteness `elimSolMatrix_posSemidef`, spectral
  quadratic lower bound `elimSolMatrix_quad_lower_bound` via `elimQuadCore` and minimal eigenvalue
  `elimMinEig`, full-rank positive definiteness `elimSolMatrix_posDef_of_eta_eq_n`, and general
  weighted-sum orthogonal-conjugate quadratic lower bound and positive definiteness
  `weightedElimSum_quad_and_posDef`.

## Source correspondence

- `SPSD_approximation_II.tex`:
  - Theorem 3.1, Eqs. `(3.4)`--`(3.5)` and `(3.17)`--`(3.34)`.
  - Theorem 3.2, Eqs. `(3.42)`, `(3.44)`.
  - Corollary 3.1.
  - Theorem 4.1, Eqs. `(4.6)`--`(4.10)`.
  - Theorem 4.2, Corollary 4.1.

## Formalization Notes

- Case 2 proof after `(3.27)` writes `\sum_{i=1}^{\eta_k} (1 - \lambda_i)` instead of
  `\prod_{i=1}^{\eta_k} (1 - \lambda_i)` for `\det(A_s^{(\eta_k)} - I)`.
- Statements of Theorems 4.1 and 4.2 write `\sum_{i=0}^{j-1}` instead of `\prod_{i=0}^{j-1}` in
  `\mathbf{H}_{[3]\mu_k, j}` and `\mathbf{H}_{[4]\overline{\mu}_k, j}`; `elimInvTransProd` and
  `elimHistoryVec` formalize the exact matrix product.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2407_09901

/-! ### 1. Standardized Similarity Reduction and Lyapunov Solution Formula (`(3.17)`--`(3.29)`) -/

section StandardizedLyapunov

/-- Standardized upper-left transformation `\mathcal{M}_{[1]\eta}` applying `upperCMTransform` to
the principal `η × η` submatrix of `elimIter A φ ν η`. -/
noncomputable def elimStdTransform {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    {η : ℕ} (hη : η ≤ n) (ν : ℕ → Fin n) : Matrix (Fin η) (Fin η) ℝ :=
  upperCMTransform (upperLeftBlock n η hη (elimIter A φ ν η))

theorem elimStdTransform_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    {η : ℕ} (hη : η ≤ n) (ν : ℕ → Fin n) :
    elimStdTransform A φ hη ν =
      upperCMTransform (upperLeftBlock n η hη (elimIter A φ ν η)) := by rfl

@[simp, grind =]
theorem elimStdTransform_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    {η : ℕ} (hη : η ≤ n) (ν : ℕ → Fin n) (r c : Fin η) :
    elimStdTransform A φ hη ν r c =
      upperCMTransform (upperLeftBlock n η hη (elimIter A φ ν η)) r c := by rfl

/-- Full similarity transformation `T = M_{[1]\phi, \eta} (\prod_{i=0}^{\eta-1} Q_i P_i)
J_{[1]\phi}` reducing `A` to standardized block form. -/
noncomputable def elimFullTransform {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    {η : ℕ} (hη : η ≤ n) (ν : ℕ → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  blockDiagPadId n η (elimStdTransform A φ hη ν) * elimPrefixProd A φ ν η *
    coordToFirstPerm n φ

theorem elimFullTransform_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    {η : ℕ} (hη : η ≤ n) (ν : ℕ → Fin n) :
    elimFullTransform A φ hη ν =
      blockDiagPadId n η (elimStdTransform A φ hη ν) * elimPrefixProd A φ ν η *
        coordToFirstPerm n φ := by rfl

@[simp, grind =]
theorem elimFullTransform_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    {η : ℕ} (hη : η ≤ n) (ν : ℕ → Fin n) (r c : Fin n) :
    elimFullTransform A φ hη ν r c =
      (blockDiagPadId n η (elimStdTransform A φ hη ν) * elimPrefixProd A φ ν η *
        coordToFirstPerm n φ) r c := by rfl

/-- Product `\prod_{i=0}^{\eta-1} \mathrm{elimPivot}(A, \phi, \nu, i)` of pivot entries along an
elimination run of length `η` (`1` at `i = 0`). -/
noncomputable def elimPivotProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (ν : ℕ → Fin n) (η : ℕ) : ℝ :=
  ∏ i ∈ Finset.range η, elimPivot A φ ν i

theorem elimPivotProd_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (ν : ℕ → Fin n) (η : ℕ) :
    elimPivotProd A φ ν η = ∏ i ∈ Finset.range η, elimPivot A φ ν i := by rfl

@[simp, grind =]
theorem elimPivotProd_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) (ν : ℕ → Fin n) :
    elimPivotProd A φ ν 0 = 1 := by simp [elimPivotProd]

/-- Unique symmetric positive-definite Toeplitz solution `\Xi_{[1]\phi, \eta}` to the standardized
`η × η` discrete Lyapunov equation on the principal block. -/
noncomputable def elimToeplitzCore {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) : Matrix (Fin η) (Fin η) ℝ :=
  Classical.choose
    (prop2_1_standardL0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hval.one_le)
      (prop2_2_upperCMHessenberg
        (isUpperCMHessenberg_upperLeftBlock_elimIter hA φ hval)).2.2.1).2.2

/-- Explicit elementary solution `\Sigma_{[1]\phi}` to the rank-one discrete Lyapunov equation
`discreteLyapunovOp S A (diagUnit n φ) = 0`. -/
noncomputable def elimSolMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) : Matrix (Fin n) (Fin n) ℝ :=
  let T := elimFullTransform A φ hval.le_n ν
  (elimPivotProd A φ ν η) ^ 2 •
    (T⁻¹ * blockDiagPadZero n η (elimToeplitzCore hA φ hval) * (T⁻¹)ᵀ)

theorem elimSolMatrix_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) :
    elimSolMatrix hA φ hval =
      (elimPivotProd A φ ν η) ^ 2 •
        ((elimFullTransform A φ hval.le_n ν)⁻¹ *
          blockDiagPadZero n η (elimToeplitzCore hA φ hval) *
          ((elimFullTransform A φ hval.le_n ν)⁻¹)ᵀ) := by rfl

@[simp, grind =]
theorem elimSolMatrix_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) (r c : Fin n) :
    elimSolMatrix hA φ hval r c =
      ((elimPivotProd A φ ν η) ^ 2 •
        ((elimFullTransform A φ hval.le_n ν)⁻¹ *
          blockDiagPadZero n η (elimToeplitzCore hA φ hval) *
          ((elimFullTransform A φ hval.le_n ν)⁻¹)ᵀ)) r c := by rfl

/-- `elimToeplitzCore hA φ hval` is positive definite and solves the standardized `η × η` discrete
Lyapunov equation on the top-left block. -/
theorem elimToeplitzCore_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) :
    let hη₀ : 0 < η := Nat.lt_of_lt_of_le Nat.zero_lt_one hval.one_le
    let As_top := elimStdTransform A φ hval.le_n ν *
      upperLeftBlock n η hval.le_n (elimIter A φ ν η) *
      (elimStdTransform A φ hval.le_n ν)⁻¹
    discreteLyapunovOp (elimToeplitzCore hA φ hval) As_top (diagUnit η ⟨0, hη₀⟩) = 0 ∧
      (elimToeplitzCore hA φ hval).PosDef := by
  have hspec := Classical.choose_spec
    (prop2_1_standardL0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hval.one_le)
      (prop2_2_upperCMHessenberg
        (isUpperCMHessenberg_upperLeftBlock_elimIter hA φ hval)).2.2.1).2.2
  exact ⟨hspec.1, hspec.2.1⟩

/-- For any admissible pivot chain, the pivot product `elimPivotProd A φ ν η` is non-zero. -/
theorem elimPivotProd_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    {η : ℕ} {ν : ℕ → Fin n} (hval : IsElimPivotChain A φ η ν) :
    elimPivotProd A φ ν η ≠ 0 := by
  rw [elimPivotProd_def, Finset.prod_ne_zero_iff]
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases hi0 : i = 0
  · subst hi0; simp
  · exact (hval.pivot_ok i (Nat.pos_of_ne_zero hi0) hi).2

/-- Invertibility of `elimStdTransform A φ hval.le_n ν`. -/
theorem isUnit_elimStdTransform {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) :
    IsUnit (elimStdTransform A φ hval.le_n ν) :=
  (prop2_2_upperCMHessenberg (isUpperCMHessenberg_upperLeftBlock_elimIter hA φ hval)).2.1

/-- Invertibility of `elimFullTransform A φ hval.le_n ν`. -/
theorem isUnit_elimFullTransform {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) :
    IsUnit (elimFullTransform A φ hval.le_n ν) :=
  ((isUnit_blockDiagPadId hval.le_n (isUnit_elimStdTransform hA φ hval)).mul
    (isUnit_elimPrefixProd A φ ν η)).mul (isUnit_coordToFirstPerm n φ)

private lemma subdiag_prod_eq_elimPivotProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    {η : ℕ} {ν : ℕ → Fin n} (hval : IsElimPivotChain A φ η ν) :
    (∏ m : Fin (η - 1),
      upperLeftBlock n η hval.le_n (elimIter A φ ν η)
        ⟨m.val + 1, by have := m.isLt; omega⟩ ⟨m.val, by have := m.isLt; omega⟩) =
      elimPivotProd A φ ν η := by
  obtain ⟨_, h_sub⟩ := elimIter_prefix_invariants A φ hval η hval.one_le (le_refl η)
  have h1 := hval.one_le
  have hηn := hval.le_n
  have hrew : ∀ m : Fin (η - 1),
      upperLeftBlock n η hηn (elimIter A φ ν η)
        ⟨m.val + 1, by have := m.isLt; omega⟩ ⟨m.val, by have := m.isLt; omega⟩ =
      elimPivot A φ ν (m.val + 1) := by
    intro m
    simp only [upperLeftBlock_apply]
    have hsub_m := h_sub (Fin.castLE hηn ⟨m.val, by have := m.isLt; omega⟩)
      (by change m.val < η - 1; exact m.isLt)
    have hidx : (⟨(Fin.castLE hηn ⟨m.val, by have := m.isLt; omega⟩).val + 1,
          Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt
            (show (Fin.castLE hηn ⟨m.val, by have := m.isLt; omega⟩).val < η - 1 from m.isLt))
            (Nat.sub_lt h1 Nat.one_pos)) (Nat.le_trans (le_refl η) hηn)⟩ : Fin n) =
        Fin.castLE hηn ⟨m.val + 1, by have := m.isLt; omega⟩ := Fin.ext rfl
    rw [hidx] at hsub_m
    exact hsub_m
  simp_rw [hrew, elimPivotProd_def]
  have hsplit : Finset.range η = insert 0 ((Finset.range (η - 1)).image (· + 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr ⟨x - 1, by omega, by omega⟩
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact Nat.lt_of_lt_of_le Nat.zero_lt_one h1
      · omega
  rw [hsplit, Finset.prod_insert (by simp), Finset.prod_image (fun _ _ _ _ h ↦ by omega),
    elimPivot_zero, one_mul, ← Fin.prod_univ_eq_prod_range]

/-- Congruence of `diagUnit n φ` under `elimFullTransform` yields
`(elimPivotProd A φ ν η) ^ 2 • diagUnit n 0`. -/
theorem elimFullTransform_conj_diagUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν)
    (h0 : 0 < n := Nat.zero_lt_of_lt φ.isLt) :
    let T := elimFullTransform A φ hval.le_n ν
    T * diagUnit n φ * Tᵀ = (elimPivotProd A φ ν η) ^ 2 • diagUnit n ⟨0, h0⟩ := by
  dsimp only [elimFullTransform]
  set M := blockDiagPadId n η (elimStdTransform A φ hval.le_n ν)
  set P := elimPrefixProd A φ ν η
  set J := coordToFirstPerm n φ
  have hη₀ : 0 < η := Nat.lt_of_lt_of_le Nat.zero_lt_one hval.one_le
  have hM_diag : elimStdTransform A φ hval.le_n ν * diagUnit η ⟨0, hη₀⟩ *
      (elimStdTransform A φ hval.le_n ν)ᵀ =
      (∏ m : Fin (η - 1),
        upperLeftBlock n η hval.le_n (elimIter A φ ν η)
          ⟨m.val + 1, by have := m.isLt; omega⟩ ⟨m.val, by have := m.isLt; omega⟩) ^ 2 •
        diagUnit η ⟨0, hη₀⟩ :=
    (prop2_2_upperCMHessenberg
      (isUpperCMHessenberg_upperLeftBlock_elimIter hA φ hval)).2.2.2 hη₀
  calc
    M * P * J * diagUnit n φ * (M * P * J)ᵀ
      = M * (P * (J * diagUnit n φ * Jᵀ) * Pᵀ) * Mᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = M * (P * diagUnit n ⟨0, h0⟩ * Pᵀ) * Mᵀ := by
        rw [coordToFirstPerm_conj_diagUnit φ h0]
    _ = M * diagUnit n ⟨0, h0⟩ * Mᵀ := by
        rw [elimPrefixProd_conj_diagUnit A φ ν h0 η]
    _ = blockDiagPadZero n η
          (elimStdTransform A φ hval.le_n ν * diagUnit η ⟨0, hη₀⟩ *
            (elimStdTransform A φ hval.le_n ν)ᵀ) :=
        blockDiagPadId_conj_diagUnit hη₀ hval.le_n _
    _ = blockDiagPadZero n η
          ((∏ m : Fin (η - 1),
            upperLeftBlock n η hval.le_n (elimIter A φ ν η)
              ⟨m.val + 1, by have := m.isLt; omega⟩ ⟨m.val, by have := m.isLt; omega⟩) ^ 2 •
            diagUnit η ⟨0, hη₀⟩) := by
        rw [hM_diag]
    _ = (elimPivotProd A φ ν η) ^ 2 • blockDiagPadZero n η (diagUnit η ⟨0, hη₀⟩) := by
        rw [subdiag_prod_eq_elimPivotProd A φ hval, ← blockDiagPadZero_smul]
    _ = (elimPivotProd A φ ν η) ^ 2 • diagUnit n ⟨0, h0⟩ := by
        rw [← diagUnit_zero_eq_blockDiagPadZero hη₀ hval.le_n h0]

/-- Zero-padded `elimToeplitzCore hA φ hval` solves the standardized `n × n` discrete Lyapunov
equation in both the full-rank (`η = n`) and block-upper-triangular (`η < n`) cases. -/
theorem elimStdLyapunov_block_solution {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν)
    (h0 : 0 < n := Nat.zero_lt_of_lt φ.isLt) :
    let M := blockDiagPadId n η (elimStdTransform A φ hval.le_n ν)
    let As := M * elimIter A φ ν η * M⁻¹
    let Δ := blockDiagPadZero n η (elimToeplitzCore hA φ hval)
    discreteLyapunovOp Δ As (diagUnit n ⟨0, h0⟩) = 0 := by
  dsimp only
  have hηn := hval.le_n
  have hη₀ : 0 < η := Nat.lt_of_lt_of_le Nat.zero_lt_one hval.one_le
  let e := (finSplitEquiv hηn).symm
  let φe := Matrix.reindexAlgEquiv ℝ ℝ e
  apply φe.injective
  rw [map_zero, discreteLyapunovOp_def, map_add, map_sub, map_mul, map_mul]
  change Matrix.reindex e e _ * Matrix.reindex e e _ *
      Matrix.reindex e e _ - Matrix.reindex e e _ + Matrix.reindex e e _ = 0
  rw [← Matrix.transpose_reindex]
  have hrmul : ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
      Matrix.reindex e e (X * Y) = Matrix.reindex e e X * Matrix.reindex e e Y :=
    fun X Y ↦ map_mul φe X Y
  set ℳ := elimStdTransform A φ hηn ν
  have hℳ_unit : IsUnit ℳ := isUnit_elimStdTransform hA φ hval
  rw [blockDiagPadId_inv hηn hℳ_unit, hrmul, hrmul, reindex_blockDiagPadId hηn ℳ,
    reindex_blockDiagPadId hηn ℳ⁻¹, reindex_blockDiagPadZero hηn (elimToeplitzCore hA φ hval),
    reindex_eq_fromBlocks_of_lowerLeft_zero hηn (elimIter A φ ν η)
      (fun r c hr hc ↦ elimIter_lowerLeft_eq_zero A φ hval hr hc)]
  have hdiag : Matrix.reindex e e (diagUnit n ⟨0, h0⟩) =
      Matrix.fromBlocks (diagUnit η ⟨0, hη₀⟩) 0 0 0 := by
    rw [diagUnit_zero_eq_blockDiagPadZero hη₀ hηn h0,
      reindex_blockDiagPadZero hηn (diagUnit η ⟨0, hη₀⟩)]
  rw [hdiag]
  simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, sub_eq_add_neg,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.transpose_zero, neg_zero, add_zero, zero_add]
  have hcore : elimStdTransform A φ hηn ν * upperLeftBlock n η hηn (elimIter A φ ν η) *
      (elimStdTransform A φ hηn ν)⁻¹ * elimToeplitzCore hA φ hval *
      (elimStdTransform A φ hηn ν * upperLeftBlock n η hηn (elimIter A φ ν η) *
        (elimStdTransform A φ hηn ν)⁻¹)ᵀ +
      -elimToeplitzCore hA φ hval + diagUnit η ⟨0, hη₀⟩ = 0 := by
    simpa only [discreteLyapunovOp_def, sub_eq_add_neg] using (elimToeplitzCore_spec hA φ hval).1
  rw [hcore, Matrix.fromBlocks_zero]

/-- For any contracting invertible matrix `A`, starting coordinate `φ`, and admissible pivot chain
`hval`, `elimSolMatrix hA φ hval` solves `discreteLyapunovOp S A (diagUnit n φ) = 0`. -/
theorem discreteLyapunovOp_elimSolMatrix_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) :
    discreteLyapunovOp (elimSolMatrix hA φ hval) A (diagUnit n φ) = 0 := by
  have h0 : 0 < n := Nat.zero_lt_of_lt φ.isLt
  set T := elimFullTransform A φ hval.le_n ν
  have hT_unit : IsUnit T := isUnit_elimFullTransform hA φ hval
  have hT_det : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT_unit
  set M := blockDiagPadId n η (elimStdTransform A φ hval.le_n ν)
  set P := elimPrefixProd A φ ν η
  set J := coordToFirstPerm n φ
  set U := P * J
  have hAs : M * elimIter A φ ν η * M⁻¹ = T * A * T⁻¹ := by
    rw [elimIter_eq_conj]
    change M * (U * A * U⁻¹) * M⁻¹ = T * A * T⁻¹
    dsimp only [T, elimFullTransform, U, M, P, J]
    simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hstd := elimStdLyapunov_block_solution hA φ hval h0
  change discreteLyapunovOp (blockDiagPadZero n η (elimToeplitzCore hA φ hval))
    (M * elimIter A φ ν η * M⁻¹) (diagUnit n ⟨0, h0⟩) = 0 at hstd
  rw [hAs] at hstd
  set D0 := blockDiagPadZero n η (elimToeplitzCore hA φ hval)
  set p := elimPivotProd A φ ν η
  have hconj_eq : T * discreteLyapunovOp (elimSolMatrix hA φ hval) A (diagUnit n φ) * Tᵀ =
      discreteLyapunovOp (T * elimSolMatrix hA φ hval * Tᵀ) (T * A * T⁻¹)
        (T * diagUnit n φ * Tᵀ) :=
    discreteLyapunovOp_conj hT_unit
  have hTST : T * elimSolMatrix hA φ hval * Tᵀ = p ^ 2 • D0 := by
    dsimp only [elimSolMatrix]
    change T * (p ^ 2 • (T⁻¹ * D0 * (T⁻¹)ᵀ)) * Tᵀ = p ^ 2 • D0
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T⁻¹ _, Matrix.mul_nonsing_inv T hT_det, Matrix.one_mul,
      ← Matrix.transpose_mul, Matrix.mul_nonsing_inv T hT_det, Matrix.transpose_one,
      Matrix.mul_one]
  have hTdT : T * diagUnit n φ * Tᵀ = p ^ 2 • diagUnit n ⟨0, h0⟩ :=
    elimFullTransform_conj_diagUnit hA φ hval h0
  have hzero : T * discreteLyapunovOp (elimSolMatrix hA φ hval) A (diagUnit n φ) * Tᵀ = 0 := by
    rw [hconj_eq, hTST, hTdT, discreteLyapunovOp_smul, hstd, smul_zero]
  have hleft := congrArg (fun X ↦ T⁻¹ * X * (Tᵀ)⁻¹) hzero
  rw [Matrix.mul_zero, Matrix.zero_mul] at hleft
  simp only [Matrix.mul_assoc] at hleft
  rw [← Matrix.mul_assoc T⁻¹ T _, Matrix.nonsing_inv_mul T hT_det, Matrix.one_mul,
    Matrix.mul_nonsing_inv Tᵀ (by simpa using hT_det), Matrix.mul_one] at hleft
  exact hleft

/-- Uniqueness of the elementary discrete Lyapunov solution `elimSolMatrix hA φ hval` when
`IsContractingInvertible A`. -/
theorem eq_elimSolMatrix_of_discreteLyapunovOp_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : discreteLyapunovOp S A (diagUnit n φ) = 0) :
    S = elimSolMatrix hA φ hval := by
  have hschur : A.IsSchurStable := hA.isSchurStable
  have huniq := lemma2_1_barraud_general hschur.forall_spectrum_mul_ne_one (diagUnit n φ)
  exact huniq.unique hS (discreteLyapunovOp_elimSolMatrix_eq_zero hA φ hval)

end StandardizedLyapunov

/-! ### 2. History Vectors, Telescoping `(3.32)`, Spectral Lower Bounds `(3.34)`, and Positivity -/

section HistoryVectorsAndPositivity

/-- History vector `\mathbf{H}_{[1]\phi, j} = (\prod_{i=0}^{j-1} (Q_i⁻¹)ᵀ P_i) J_{[1]\phi} z` at
step `j` for input vector `z`. -/
noncomputable def elimHistoryVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (ν : ℕ → Fin n) (z : Fin n → ℝ) (j : ℕ) : Fin n → ℝ :=
  elimInvTransProd A φ ν j *ᵥ (coordToFirstPerm n φ *ᵥ z)

theorem elimHistoryVec_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (ν : ℕ → Fin n) (z : Fin n → ℝ) (j : ℕ) :
    elimHistoryVec A φ ν z j = elimInvTransProd A φ ν j *ᵥ (coordToFirstPerm n φ *ᵥ z) := by rfl

@[simp, grind =]
theorem elimHistoryVec_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (ν : ℕ → Fin n) (z : Fin n → ℝ) (j : ℕ) (r : Fin n) :
    elimHistoryVec A φ ν z j r =
      (elimInvTransProd A φ ν j *ᵥ (coordToFirstPerm n φ *ᵥ z)) r := by rfl

/-- At `j = 1`, coordinate `0` of `elimHistoryVec A φ ν z 1` equals `z φ`. -/
theorem elimHistoryVec_one_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (ν : ℕ → Fin n) (z : Fin n → ℝ) (h0 : 0 < n := Nat.zero_lt_of_lt φ.isLt) :
    elimHistoryVec A φ ν z 1 ⟨0, h0⟩ = z φ := by
  rw [elimHistoryVec_apply, elimInvTransProd_succ, elimInvTransProd_zero]
  simp only [elimStepP_zero, elimStepQ_zero, inv_one, Matrix.transpose_one, Matrix.mul_one,
    Matrix.one_mulVec]
  exact coordToFirstPerm_mulVec_zero φ z h0

/-- Single-step coordinate preservation: for `1 ≤ k` and `r < k`, coordinate `r` of
`elimHistoryVec` is unchanged from step `k` to step `k + 1`. -/
theorem elimHistoryVec_step_preserves_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (ν : ℕ → Fin n) (z : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) {r : Fin n} (hr : r.val < k) :
    elimHistoryVec A φ ν z (k + 1) r = elimHistoryVec A φ ν z k r := by
  have hk0 : k ≠ 0 := by omega
  rw [elimHistoryVec_apply, elimHistoryVec_apply, elimInvTransProd_succ,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, elimStepP_of_ne_zero hk0,
    elimStepQ_of_ne_zero hk0, gaussElimMatrix_inv_transpose_mulVec_of_lt _ _ hr,
    pivotShiftPerm_mulVec_of_lt (ν k) _ hr]

/-- Telescoping coordinate identity: for `j ≤ l` and `r < j`, coordinate `r` of `elimHistoryVec`
at step `l` equals coordinate `r` at step `j`. -/
theorem elimHistoryVec_telescoping {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (ν : ℕ → Fin n) (z : Fin n → ℝ) {j l : ℕ} (hjl : j ≤ l) {r : Fin n} (hr : r.val < j) :
    elimHistoryVec A φ ν z l r = elimHistoryVec A φ ν z j r := by
  induction l, hjl using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hm1 : 1 ≤ m := Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)) hm
    rw [elimHistoryVec_step_preserves_lt A φ ν z hm1 (Nat.lt_of_lt_of_le hr hm), ih]

/-- Duality relation `elimInvTransProd A φ ν k * (elimPrefixProd A φ ν k)ᵀ = 1`. -/
theorem elimInvTransProd_mul_transpose_elimPrefixProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (φ : Fin n) (ν : ℕ → Fin n) :
    ∀ k : ℕ, elimInvTransProd A φ ν k * (elimPrefixProd A φ ν k)ᵀ = 1
  | 0 => by simp
  | k + 1 => by
    rw [elimInvTransProd_succ, elimPrefixProd_succ]
    set Ak := elimIter A φ ν k
    set Pk := elimStepP n k (ν k)
    set Qk := elimStepQ n k (Pk * Ak * Pk⁻¹)
    have hPk : Pk * Pkᵀ = 1 := elimStepP_mul_transpose n k (ν k)
    have hQk : IsUnit Qk := isUnit_elimStepQ n k _
    have hQk_det : IsUnit Qk.det := (Matrix.isUnit_iff_isUnit_det Qk).mp hQk
    rw [Matrix.transpose_mul, Matrix.transpose_mul]
    calc
      Qk⁻¹ᵀ * Pk * elimInvTransProd A φ ν k *
          ((elimPrefixProd A φ ν k)ᵀ * (Pkᵀ * Qkᵀ))
        = Qk⁻¹ᵀ * (Pk * (elimInvTransProd A φ ν k * (elimPrefixProd A φ ν k)ᵀ) * Pkᵀ) * Qkᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Qk⁻¹ᵀ * (Pk * Pkᵀ) * Qkᵀ := by
          rw [elimInvTransProd_mul_transpose_elimPrefixProd A φ ν k, Matrix.mul_one]
      _ = (Qk * Qk⁻¹)ᵀ := by
          rw [hPk, Matrix.mul_one, Matrix.transpose_mul]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv Qk hQk_det, Matrix.transpose_one]

/-- Duality identity identifying `(((elimPrefixProd A φ ν η * coordToFirstPerm n φ)⁻¹)ᵀ *ᵥ z)`
with the history vector `elimHistoryVec A φ ν z η`. -/
theorem prefixFull_inv_transpose_mulVec_eq_elimHistoryVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (φ : Fin n) (ν : ℕ → Fin n) (η : ℕ) (z : Fin n → ℝ) :
    (((elimPrefixProd A φ ν η * coordToFirstPerm n φ)⁻¹)ᵀ *ᵥ z) =
      elimHistoryVec A φ ν z η := by
  set P := elimPrefixProd A φ ν η
  set J := coordToFirstPerm n φ
  have hP_inv : P⁻¹ = (elimInvTransProd A φ ν η)ᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    have h := congrArg Matrix.transpose (elimInvTransProd_mul_transpose_elimPrefixProd A φ ν η)
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using h
  rw [Matrix.mul_inv_rev, Matrix.transpose_mul, coordToFirstPerm_inv, Matrix.transpose_transpose,
    hP_inv, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
  rfl

/-- Symmetric positive-definite `η × η` quadratic core
`\mathcal{M}_{[1]\eta}⁻¹ \Xi_{[1]\phi, \eta} (\mathcal{M}_{[1]\eta}⁻¹)ᵀ`. -/
noncomputable def elimQuadCore {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) : Matrix (Fin η) (Fin η) ℝ :=
  let ℳ := elimStdTransform A φ hval.le_n ν
  ℳ⁻¹ * elimToeplitzCore hA φ hval * (ℳ⁻¹)ᵀ

theorem elimQuadCore_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) :
    elimQuadCore hA φ hval =
      (elimStdTransform A φ hval.le_n ν)⁻¹ * elimToeplitzCore hA φ hval *
        ((elimStdTransform A φ hval.le_n ν)⁻¹)ᵀ := by rfl

@[simp, grind =]
theorem elimQuadCore_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) (r c : Fin η) :
    elimQuadCore hA φ hval r c =
      ((elimStdTransform A φ hval.le_n ν)⁻¹ * elimToeplitzCore hA φ hval *
        ((elimStdTransform A φ hval.le_n ν)⁻¹)ᵀ) r c := by rfl

private lemma posSemidef_smul_nonneg {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef) : (c • M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans ?_) fun x ↦ ?_
  · rw [Matrix.transpose_smul, (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
    exact mul_nonneg hc (by simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x)

private lemma sum_fin_eq_zero_add_Ico {η : ℕ} (hη : 1 ≤ η) (f : Fin η → ℝ) :
    ∑ j : Fin η, f j = f ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hη⟩ +
      ∑ r ∈ (Finset.Ico 1 η).attach, f ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩ := by
  have huniv : (Finset.univ : Finset (Fin η)) =
      insert ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hη⟩
        ((Finset.Ico 1 η).attach.image fun r ↦ ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩) := by
    ext j
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists, Finset.mem_Ico, Fin.ext_iff]
    by_cases hj : j.val = 0
    · exact Or.inl hj
    · exact Or.inr ⟨j.val, ⟨Nat.pos_of_ne_zero hj, j.isLt⟩, rfl⟩
  rw [huniv, Finset.sum_insert (by simp),
    Finset.sum_image (fun a _ b _ h ↦ Subtype.ext (Fin.mk.inj h))]

/-- Positive definiteness of `elimQuadCore hA φ hval`. -/
theorem elimQuadCore_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) :
    (elimQuadCore hA φ hval).PosDef := by
  have hΞ : (elimToeplitzCore hA φ hval).PosDef := (elimToeplitzCore_spec hA φ hval).2
  have hℳ_det : IsUnit (elimStdTransform A φ hval.le_n ν).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_elimStdTransform hA φ hval)
  have hℳ_inv : IsUnit (elimStdTransform A φ hval.le_n ν)⁻¹ :=
    ⟨⟨_, _, Matrix.nonsing_inv_mul _ hℳ_det, Matrix.mul_nonsing_inv _ hℳ_det⟩, rfl⟩
  dsimp only [elimQuadCore]
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  change ((elimStdTransform A φ hval.le_n ν)⁻¹ * elimToeplitzCore hA φ hval *
    star (elimStdTransform A φ hval.le_n ν)⁻¹).PosDef
  rw [Matrix.IsUnit.posDef_star_right_conjugate_iff hℳ_inv]
  exact hΞ

/-- Smallest eigenvalue `\widehat{\lambda}` of the positive-definite core `elimQuadCore`. -/
noncomputable def elimMinEig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) : ℝ :=
  Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hval.one_le⟩⟩)
    (elimQuadCore_posDef hA φ hval).1.eigenvalues

theorem elimMinEig_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) :
    elimMinEig hA φ hval =
      Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hval.one_le⟩⟩)
        (elimQuadCore_posDef hA φ hval).1.eigenvalues := by rfl

/-- Strict positivity `0 < elimMinEig hA φ hval`. -/
theorem elimMinEig_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) :
    0 < elimMinEig hA φ hval := by
  rw [elimMinEig_def, Finset.lt_inf'_iff]
  intro i _
  have hH := (elimQuadCore_posDef hA φ hval).1
  let v : Fin η → ℝ := (hH.eigenvectorBasis i : Fin η → ℝ)
  have hv_ne : v ≠ 0 :=
    (WithLp.equiv 2 (Fin η → ℝ)).injective.ne (hH.eigenvectorBasis.orthonormal.ne_zero i)
  have hpos := (elimQuadCore_posDef hA φ hval).dotProduct_mulVec_pos hv_ne
  rw [hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, star_trivial] at hpos
  exact pos_of_mul_pos_left hpos (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (v j))

/-- Rayleigh--Ritz quadratic lower bound `elimMinEig * ∑ (y j)^2 ≤ yᵀ (elimQuadCore *ᵥ y)`. -/
theorem elimQuadCore_quad_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) (y : Fin η → ℝ) :
    elimMinEig hA φ hval * ∑ j : Fin η, (y j) ^ 2 ≤
      star y ⬝ᵥ (elimQuadCore hA φ hval *ᵥ y) := by
  set H := elimQuadCore hA φ hval
  have hH : H.IsHermitian := (elimQuadCore_posDef hA φ hval).1
  set U : Matrix (Fin η) (Fin η) ℝ := (hH.eigenvectorUnitary : Matrix (Fin η) (Fin η) ℝ)
  have hU_star : star U = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hUU : U * Uᵀ = 1 := by
    rw [← hU_star]; exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, hU_star] at hs
    exact hs
  let w : Fin η → ℝ := Uᵀ *ᵥ y
  have hw_norm : ∑ i : Fin η, (w i) ^ 2 = ∑ j : Fin η, (y j) ^ 2 := by
    have hdot : w ⬝ᵥ w = y ⬝ᵥ y := by
      dsimp only [w]
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose,
        Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one]
    simpa only [dotProduct, sq] using hdot
  have hquad : star y ⬝ᵥ (H *ᵥ y) = ∑ i : Fin η, hH.eigenvalues i * (w i) ^ 2 := by
    conv_lhs =>
      rw [star_trivial, hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose U, Matrix.vecMul_transpose]
    change w ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ w) = _
    simp only [dotProduct, Matrix.mulVec_diagonal, sq]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad, ← hw_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [elimMinEig_def]
  exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg (w i))

/-- Positive semidefiniteness of the elementary Lyapunov solution `elimSolMatrix hA φ hval`. -/
theorem elimSolMatrix_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) :
    (elimSolMatrix hA φ hval).PosSemidef := by
  dsimp only [elimSolMatrix]
  set T := elimFullTransform A φ hval.le_n ν
  have hΔ : (blockDiagPadZero n η (elimToeplitzCore hA φ hval)).PosSemidef :=
    posSemidef_blockDiagPadZero hval.le_n (elimToeplitzCore_spec hA φ hval).2.posSemidef
  have hconj : (T⁻¹ * blockDiagPadZero n η (elimToeplitzCore hA φ hval) * (T⁻¹)ᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hΔ.mul_mul_conjTranspose_same T⁻¹
  exact posSemidef_smul_nonneg (sq_nonneg _) hconj

/-- Elementary quadratic lower bound for `elimSolMatrix hA φ hval` in terms of `(z φ) ^ 2` and
squared diagonal coordinates of the history vectors `elimHistoryVec A φ ν z (r + 1)`. -/
theorem elimSolMatrix_quad_lower_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) (z : Fin n → ℝ) :
    elimMinEig hA φ hval * (elimPivotProd A φ ν η) ^ 2 *
        ((z φ) ^ 2 + ∑ r ∈ (Finset.Ico 1 η).attach,
          (elimHistoryVec A φ ν z (r.1 + 1)
            ⟨r.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 hval.le_n⟩) ^ 2) ≤
      z ⬝ᵥ (elimSolMatrix hA φ hval *ᵥ z) := by
  have h0 : 0 < n := Nat.zero_lt_of_lt φ.isLt
  have hηn := hval.le_n
  set M := blockDiagPadId n η (elimStdTransform A φ hηn ν)
  set U := elimPrefixProd A φ ν η * coordToFirstPerm n φ
  set T := elimFullTransform A φ hηn ν
  have hT_inv : T⁻¹ = U⁻¹ * M⁻¹ := by
    dsimp only [T, elimFullTransform]
    rw [Matrix.mul_assoc]
    exact Matrix.mul_inv_rev _ _
  set h := elimHistoryVec A φ ν z η
  have hh_eq : (U⁻¹)ᵀ *ᵥ z = h :=
    prefixFull_inv_transpose_mulVec_eq_elimHistoryVec A φ ν η z
  set y : Fin η → ℝ := fun i ↦ h (Fin.castLE hηn i)
  have hquad_id : z ⬝ᵥ (elimSolMatrix hA φ hval *ᵥ z) =
      (elimPivotProd A φ ν η) ^ 2 * (star y ⬝ᵥ (elimQuadCore hA φ hval *ᵥ y)) := by
    rw [elimSolMatrix_def]
    change z ⬝ᵥ (((elimPivotProd A φ ν η) ^ 2 •
      (T⁻¹ * blockDiagPadZero n η (elimToeplitzCore hA φ hval) * (T⁻¹)ᵀ)) *ᵥ z) = _
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    set Δ := blockDiagPadZero n η (elimToeplitzCore hA φ hval)
    set Q := M⁻¹ * Δ * (M⁻¹)ᵀ
    have hconj_T : T⁻¹ * Δ * (T⁻¹)ᵀ = U⁻¹ * Q * (U⁻¹)ᵀ := by
      dsimp only [Q]
      rw [hT_inv, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hconj_T, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hh_eq,
      Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose U⁻¹, Matrix.vecMul_transpose, hh_eq]
    have hM_inv : M⁻¹ = blockDiagPadId n η (elimStdTransform A φ hηn ν)⁻¹ :=
      blockDiagPadId_inv hηn (isUnit_elimStdTransform hA φ hval)
    have hcore_pad : Q = blockDiagPadZero n η (elimQuadCore hA φ hval) := by
      dsimp only [Q, Δ]
      rw [hM_inv, blockDiagPadId_mul_blockDiagPadZero hηn,
        blockDiagPadId_transpose, blockDiagPadZero_mul_blockDiagPadId hηn]
      rfl
    rw [hcore_pad, star_trivial, dotProduct_blockDiagPadZero_mulVec hηn]
  have hsum_y : ∑ j : Fin η, (y j) ^ 2 =
      (z φ) ^ 2 + ∑ r ∈ (Finset.Ico 1 η).attach,
        (elimHistoryVec A φ ν z (r.1 + 1)
          ⟨r.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 hηn⟩) ^ 2 := by
    rw [sum_fin_eq_zero_add_Ico hval.one_le]
    congr 1
    · dsimp only [y, h]
      have hfin0 : Fin.castLE hηn ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hval.one_le⟩ =
          ⟨0, Nat.zero_lt_of_lt φ.isLt⟩ := Fin.ext rfl
      rw [hfin0, elimHistoryVec_telescoping A φ ν z hval.one_le (by change 0 < 1; omega),
        elimHistoryVec_one_zero A φ ν z h0]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      dsimp only [y, h]
      exact elimHistoryVec_telescoping A φ ν z (Finset.mem_Ico.mp r.2).2
        (by change r.1 < r.1 + 1; omega)
  rw [hquad_id, ← hsum_y]
  calc
    elimMinEig hA φ hval * (elimPivotProd A φ ν η) ^ 2 * ∑ j : Fin η, (y j) ^ 2
      = (elimPivotProd A φ ν η) ^ 2 * (elimMinEig hA φ hval * ∑ j : Fin η, (y j) ^ 2) := by ring
    _ ≤ (elimPivotProd A φ ν η) ^ 2 * (star y ⬝ᵥ (elimQuadCore hA φ hval *ᵥ y)) :=
      mul_le_mul_of_nonneg_left (elimQuadCore_quad_ge hA φ hval y) (sq_nonneg _)

/-- Full-rank positive definiteness: if the stopping rank satisfies `η = n`, then
`elimSolMatrix hA φ hval` is strictly positive definite. -/
theorem elimSolMatrix_posDef_of_eta_eq_n {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) (hfull : η = n) :
    (elimSolMatrix hA φ hval).PosDef := by
  have hpsd := elimSolMatrix_posSemidef hA φ hval
  have hsymm : (elimSolMatrix hA φ hval).IsSymm :=
    (Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian).eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans hsymm) ?_
  intro z hz
  rw [star_trivial]
  have hcoeff : 0 < elimMinEig hA φ hval * (elimPivotProd A φ ν η) ^ 2 :=
    mul_pos (elimMinEig_pos hA φ hval) (sq_pos_of_ne_zero (elimPivotProd_ne_zero A φ hval))
  have hlb := elimSolMatrix_quad_lower_bound hA φ hval z
  suffices hsum_pos : 0 < (z φ) ^ 2 + ∑ r ∈ (Finset.Ico 1 η).attach,
      (elimHistoryVec A φ ν z (r.1 + 1)
        ⟨r.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 hval.le_n⟩) ^ 2 from
    lt_of_lt_of_le (mul_pos hcoeff hsum_pos) hlb
  have hnonneg : 0 ≤ (z φ) ^ 2 + ∑ r ∈ (Finset.Ico 1 η).attach,
      (elimHistoryVec A φ ν z (r.1 + 1)
        ⟨r.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 hval.le_n⟩) ^ 2 :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine lt_of_le_of_ne hnonneg fun heq ↦ hz ?_
  symm at heq
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at heq
  obtain ⟨hzφ, hrest⟩ := heq
  have hη_zero : elimHistoryVec A φ ν z η = 0 := by
    ext r
    simp only [Pi.zero_apply]
    by_cases hr0 : r.val = 0
    · have hr_eq : r = ⟨0, Nat.zero_lt_of_lt φ.isLt⟩ := Fin.ext hr0
      rw [hr_eq, elimHistoryVec_telescoping A φ ν z hval.one_le (by change 0 < 1; omega),
        elimHistoryVec_one_zero]
      exact sq_eq_zero_iff.mp hzφ
    · have hmem : r.val ∈ Finset.Ico 1 η :=
        Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hr0, hfull ▸ r.isLt⟩
      have hsq := hrest ⟨r.val, hmem⟩ (Finset.mem_attach _ _)
      have hr_eq : r = ⟨r.val, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp hmem).2 hval.le_n⟩ :=
        Fin.ext rfl
      rw [hr_eq, elimHistoryVec_telescoping A φ ν z (Finset.mem_Ico.mp hmem).2
        (by change r.val < r.val + 1; omega)]
      exact sq_eq_zero_iff.mp hsq
  set U := elimPrefixProd A φ ν η * coordToFirstPerm n φ
  have hU_unit : IsUnit U := (isUnit_elimPrefixProd A φ ν η).mul (isUnit_coordToFirstPerm n φ)
  have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
  rw [← prefixFull_inv_transpose_mulVec_eq_elimHistoryVec] at hη_zero
  have hz_eq := congrArg (fun v ↦ Uᵀ *ᵥ v) hη_zero
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul U hU_det,
    Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at hz_eq
  exact hz_eq

/-- Uniform positive lower-bound constant `\rho` across a family of `ξ > 0` weighted elimination
channels `(φ k, w k, η k, ν k)`. -/
noncomputable def elimWeightedLowerBound {n ξ : ℕ} (hξ : 0 < ξ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsContractingInvertible A)
    (φ : Fin ξ → Fin n) (w : Fin ξ → ℝ) {η : Fin ξ → ℕ} {ν : Fin ξ → ℕ → Fin n}
    (hval : ∀ k : Fin ξ, IsElimPivotChain A (φ k) (η k) (ν k)) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hξ⟩⟩) fun k : Fin ξ ↦
    elimMinEig hA (φ k) (hval k) * w k * (elimPivotProd A (φ k) (ν k) (η k)) ^ 2

theorem elimWeightedLowerBound_def {n ξ : ℕ} (hξ : 0 < ξ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsContractingInvertible A)
    (φ : Fin ξ → Fin n) (w : Fin ξ → ℝ) {η : Fin ξ → ℕ} {ν : Fin ξ → ℕ → Fin n}
    (hval : ∀ k : Fin ξ, IsElimPivotChain A (φ k) (η k) (ν k)) :
    elimWeightedLowerBound hξ hA φ w hval =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hξ⟩⟩) fun k : Fin ξ ↦
        elimMinEig hA (φ k) (hval k) * w k * (elimPivotProd A (φ k) (ν k) (η k)) ^ 2 := by rfl

/-- Strict positivity `0 < elimWeightedLowerBound` when every channel weight `w k` is positive. -/
theorem elimWeightedLowerBound_pos {n ξ : ℕ} (hξ : 0 < ξ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsContractingInvertible A)
    (φ : Fin ξ → Fin n) {w : Fin ξ → ℝ} (hw : ∀ k : Fin ξ, 0 < w k)
    {η : Fin ξ → ℕ} {ν : Fin ξ → ℕ → Fin n}
    (hval : ∀ k : Fin ξ, IsElimPivotChain A (φ k) (η k) (ν k)) :
    0 < elimWeightedLowerBound hξ hA φ w hval := by
  rw [elimWeightedLowerBound_def, Finset.lt_inf'_iff]
  intro k _
  exact mul_pos (mul_pos (elimMinEig_pos hA (φ k) (hval k)) (hw k))
    (sq_pos_of_ne_zero (elimPivotProd_ne_zero A (φ k) (hval k)))

/-- Weighted-sum and orthogonal-conjugate quadratic lower bound and positive-definiteness criterion:
for any positive-weight sum `S_sum = ∑ k, w k • elimSolMatrix hA (φ k) (hval k) + S_aux` with
`S_aux.PosSemidef` and orthogonal `G` (`G * Gᵀ = 1`, `Gᵀ * G = 1`), `Gᵀ * S_sum * G` satisfies
the history-vector quadratic lower bound with constant `elimWeightedLowerBound` and is strictly
positive definite whenever either `Function.Surjective φ` or some channel attains full stopping
rank `η k = n`. -/
theorem weightedElimSum_quad_and_posDef {n ξ : ℕ} (hξ : 0 < ξ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsContractingInvertible A)
    (φ : Fin ξ → Fin n) {w : Fin ξ → ℝ} (hw : ∀ k : Fin ξ, 0 < w k)
    {η : Fin ξ → ℕ} {ν : Fin ξ → ℕ → Fin n}
    (hval : ∀ k : Fin ξ, IsElimPivotChain A (φ k) (η k) (ν k))
    {S_aux : Matrix (Fin n) (Fin n) ℝ} (haux : S_aux.PosSemidef)
    {G : Matrix (Fin n) (Fin n) ℝ} (hGT : G * Gᵀ = 1) (hTG : Gᵀ * G = 1) :
    let S_sum := ∑ k : Fin ξ, w k • elimSolMatrix hA (φ k) (hval k) + S_aux
    let ρ := elimWeightedLowerBound hξ hA φ w hval
    0 < ρ ∧
      (∀ x : Fin n → ℝ,
        let z := G *ᵥ x
        ρ * ∑ k : Fin ξ, ((z (φ k)) ^ 2 + ∑ r ∈ (Finset.Ico 1 (η k)).attach,
          (elimHistoryVec A (φ k) (ν k) z (r.1 + 1)
            ⟨r.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 (hval k).le_n⟩) ^ 2) ≤
          x ⬝ᵥ ((Gᵀ * S_sum * G) *ᵥ x)) ∧
      ((Function.Surjective φ ∨ ∃ k : Fin ξ, η k = n) → (Gᵀ * S_sum * G).PosDef) := by
  dsimp only
  set S_sum := ∑ k : Fin ξ, w k • elimSolMatrix hA (φ k) (hval k) + S_aux
  set ρ := elimWeightedLowerBound hξ hA φ w hval
  have hρ : 0 < ρ := elimWeightedLowerBound_pos hξ hA φ hw hval
  have hquad : ∀ x : Fin n → ℝ,
      let z := G *ᵥ x
      ρ * ∑ k : Fin ξ, ((z (φ k)) ^ 2 + ∑ r ∈ (Finset.Ico 1 (η k)).attach,
        (elimHistoryVec A (φ k) (ν k) z (r.1 + 1)
          ⟨r.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 (hval k).le_n⟩) ^ 2) ≤
        x ⬝ᵥ ((Gᵀ * S_sum * G) *ᵥ x) := by
    intro x
    dsimp only
    set z := G *ᵥ x
    have hdot_G : x ⬝ᵥ ((Gᵀ * S_sum * G) *ᵥ x) = z ⬝ᵥ (S_sum *ᵥ z) := by
      dsimp only [z]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [hdot_G]
    have haux_nonneg : 0 ≤ z ⬝ᵥ (S_aux *ᵥ z) := by
      simpa only [star_trivial] using haux.dotProduct_mulVec_nonneg z
    have hsum_expand : z ⬝ᵥ (S_sum *ᵥ z) =
        ∑ k : Fin ξ, w k * (z ⬝ᵥ (elimSolMatrix hA (φ k) (hval k) *ᵥ z)) +
          z ⬝ᵥ (S_aux *ᵥ z) := by
      dsimp only [S_sum]
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hsum_expand, Finset.mul_sum]
    have hterm : ∀ k : Fin ξ,
        ρ * ((z (φ k)) ^ 2 + ∑ r ∈ (Finset.Ico 1 (η k)).attach,
          (elimHistoryVec A (φ k) (ν k) z (r.1 + 1)
            ⟨r.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 (hval k).le_n⟩) ^ 2) ≤
        w k * (z ⬝ᵥ (elimSolMatrix hA (φ k) (hval k) *ᵥ z)) := by
      intro k
      have hρ_le : ρ ≤ elimMinEig hA (φ k) (hval k) * w k *
          (elimPivotProd A (φ k) (ν k) (η k)) ^ 2 := by
        dsimp only [ρ]
        rw [elimWeightedLowerBound_def]
        exact Finset.inf'_le _ (Finset.mem_univ k)
      have hnonneg_k : 0 ≤ (z (φ k)) ^ 2 + ∑ r ∈ (Finset.Ico 1 (η k)).attach,
          (elimHistoryVec A (φ k) (ν k) z (r.1 + 1)
            ⟨r.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 (hval k).le_n⟩) ^ 2 :=
        add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      calc
        ρ * ((z (φ k)) ^ 2 + ∑ r ∈ (Finset.Ico 1 (η k)).attach, _)
          ≤ (elimMinEig hA (φ k) (hval k) * w k * (elimPivotProd A (φ k) (ν k) (η k)) ^ 2) *
              ((z (φ k)) ^ 2 + ∑ r ∈ (Finset.Ico 1 (η k)).attach, _) :=
            mul_le_mul_of_nonneg_right hρ_le hnonneg_k
        _ = w k * (elimMinEig hA (φ k) (hval k) * (elimPivotProd A (φ k) (ν k) (η k)) ^ 2 *
              ((z (φ k)) ^ 2 + ∑ r ∈ (Finset.Ico 1 (η k)).attach, _)) := by ring
        _ ≤ w k * (z ⬝ᵥ (elimSolMatrix hA (φ k) (hval k) *ᵥ z)) :=
            mul_le_mul_of_nonneg_left (elimSolMatrix_quad_lower_bound hA (φ k) (hval k) z)
              (le_of_lt (hw k))
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hterm k
    linarith
  refine ⟨hρ, hquad, fun hcond ↦ ?_⟩
  have hGt_unit : IsUnit Gᵀ := ⟨⟨Gᵀ, G, hTG, hGT⟩, rfl⟩
  have hconj_G : Gᵀ * S_sum * G = Gᵀ * S_sum * star Gᵀ := by
    change Gᵀ * S_sum * G = Gᵀ * S_sum * (Gᵀ)ᴴ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rw [hconj_G, Matrix.IsUnit.posDef_star_right_conjugate_iff hGt_unit]
  have hS_psd : S_sum.PosSemidef := by
    dsimp only [S_sum]
    have hsum_psd : (∑ k : Fin ξ, w k • elimSolMatrix hA (φ k) (hval k)).PosSemidef :=
      Matrix.posSemidef_sum Finset.univ fun k _ ↦
        posSemidef_smul_nonneg (le_of_lt (hw k)) (elimSolMatrix_posSemidef hA (φ k) (hval k))
    exact hsum_psd.add haux
  have hS_symm : S_sum.IsSymm := (Matrix.isHermitian_iff_isSymm.mp hS_psd.isHermitian).eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans hS_symm) ?_
  intro z hz
  rw [star_trivial]
  rcases hcond with hsurj | ⟨k₀, hfull⟩
  · let x : Fin n → ℝ := Gᵀ *ᵥ z
    have hGx : G *ᵥ x = z := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec, hGT, Matrix.one_mulVec]
    have hlb := hquad x
    dsimp only at hlb
    have hdot_x : x ⬝ᵥ ((Gᵀ * S_sum * G) *ᵥ x) = z ⬝ᵥ (S_sum *ᵥ z) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, hGx]
    rw [hGx, hdot_x] at hlb
    suffices hpos : 0 < ∑ k : Fin ξ, ((z (φ k)) ^ 2 + ∑ r ∈ (Finset.Ico 1 (η k)).attach,
        (elimHistoryVec A (φ k) (ν k) z (r.1 + 1)
          ⟨r.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 (hval k).le_n⟩) ^ 2) from
      lt_of_lt_of_le (mul_pos hρ hpos) hlb
    have hnonneg : 0 ≤ ∑ k : Fin ξ, ((z (φ k)) ^ 2 + ∑ r ∈ (Finset.Ico 1 (η k)).attach,
        (elimHistoryVec A (φ k) (ν k) z (r.1 + 1)
          ⟨r.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 (hval k).le_n⟩) ^ 2) :=
      Finset.sum_nonneg fun k _ ↦ add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    refine lt_of_le_of_ne hnonneg fun heq ↦ hz ?_
    symm at heq
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))] at heq
    ext i
    obtain ⟨k, rfl⟩ := hsurj i
    have hk := heq k (Finset.mem_univ k)
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hk
    exact sq_eq_zero_iff.mp hk.1
  · have hpd_k0 := elimSolMatrix_posDef_of_eta_eq_n hA (φ k₀) (hval k₀) hfull
    have hpos_k0 : 0 < w k₀ * (z ⬝ᵥ (elimSolMatrix hA (φ k₀) (hval k₀) *ᵥ z)) :=
      mul_pos (hw k₀) (by simpa only [star_trivial] using hpd_k0.dotProduct_mulVec_pos hz)
    have hrem_nonneg : 0 ≤ ∑ k ∈ Finset.univ.erase k₀,
        w k * (z ⬝ᵥ (elimSolMatrix hA (φ k) (hval k) *ᵥ z)) + z ⬝ᵥ (S_aux *ᵥ z) := by
      refine add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (le_of_lt (hw k)) ?_) ?_
      · simpa only [star_trivial] using
          (elimSolMatrix_posSemidef hA (φ k) (hval k)).dotProduct_mulVec_nonneg z
      · simpa only [star_trivial] using haux.dotProduct_mulVec_nonneg z
    have hsplit_sum : z ⬝ᵥ (S_sum *ᵥ z) =
        w k₀ * (z ⬝ᵥ (elimSolMatrix hA (φ k₀) (hval k₀) *ᵥ z)) +
          (∑ k ∈ Finset.univ.erase k₀,
            w k * (z ⬝ᵥ (elimSolMatrix hA (φ k) (hval k) *ᵥ z)) + z ⬝ᵥ (S_aux *ᵥ z)) := by
      dsimp only [S_sum]
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      ring
    linarith

end HistoryVectorsAndPositivity

end Papers.arxiv_2407_09901
