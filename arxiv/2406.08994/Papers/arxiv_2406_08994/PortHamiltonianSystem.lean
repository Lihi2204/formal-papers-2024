module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delin Chu, Volker Mehrmann, "Asymptotic
   Stability and Strict Passivity of Port-Hamiltonian Descriptor Systems via State Feedback",
   arXiv:2406.08994 (v3), https://arxiv.org/abs/2406.08994v3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Linear Port-Hamiltonian Descriptor Systems, Power Balance, and Proportional State Feedback

This module formalizes the linear time-invariant port-Hamiltonian descriptor system framework, the
pointwise and integrated power balance equation, the resulting Willems dissipation inequality,
proportional state feedback transformations, and the Moore–Penrose projector and feedthrough kernel
identities underlying closed-loop structure preservation and passivity.

## Main declarations

- **Open-loop structure and dissipation matrices**:
  `Papers.arxiv_2406_08994.phStructureMatrix`,
  `Papers.arxiv_2406_08994.phDissipationMatrix`,
  `Papers.arxiv_2406_08994.IsPHDescriptorSystem`,
  `Papers.arxiv_2406_08994.feedthroughSymmPart`,
  `Papers.arxiv_2406_08994.feedthroughSkewPart`.
- **Hamiltonian storage function and trajectories**:
  `Papers.arxiv_2406_08994.phStorageFun`,
  `Papers.arxiv_2406_08994.phStateRHS`,
  `Papers.arxiv_2406_08994.phOutput`,
  `Papers.arxiv_2406_08994.IsPHDescriptorSolutionAt`,
  `Papers.arxiv_2406_08994.IsPHDescriptorSolutionOn`.
- **Power balance and dissipation inequality**:
  `Papers.arxiv_2406_08994.hasDerivAt_phStorageFun_of_hasDerivAt`,
  `Papers.arxiv_2406_08994.hasDerivAt_phStorageFun_powerBalance`,
  `Papers.arxiv_2406_08994.deriv_phStorageFun_powerBalance`,
  `Papers.arxiv_2406_08994.phStorageFun_sub_eq_integral_powerBalance`,
  `Papers.arxiv_2406_08994.phStorageFun_sub_le_integral_supply`,
  `Papers.arxiv_2406_08994.phStorageFun_sub_le_integral_supply_of_continuousOn`.
- **Proportional state feedback and closed-loop passivity**:
  `Papers.arxiv_2406_08994.closedLoopJ`,
  `Papers.arxiv_2406_08994.closedLoopR`,
  `Papers.arxiv_2406_08994.closedLoopG`,
  `Papers.arxiv_2406_08994.closedLoopP`,
  `Papers.arxiv_2406_08994.closedLoopW`,
  `Papers.arxiv_2406_08994.IsClosedLoopPH`,
  `Papers.arxiv_2406_08994.IsClosedLoopStrictlyPassive`,
  `Papers.arxiv_2406_08994.closedLoopJ_sub_closedLoopR`,
  `Papers.arxiv_2406_08994.closedLoopG_sub_closedLoopP`,
  `Papers.arxiv_2406_08994.transpose_closedLoopG_add_closedLoopP`,
  `Papers.arxiv_2406_08994.isPHDescriptorSolutionAt_closedLoop_iff`,
  `Papers.arxiv_2406_08994.isClosedLoopPH_iff_posSemidef_closedLoopW`.
- **Feedthrough kernel, Moore–Penrose projectors, and necessity decomposition**:
  `Papers.arxiv_2406_08994.ker_add_eq_inf_of_posSemidef_skewSymm`,
  `Papers.arxiv_2406_08994.ker_transpose_add_eq_ker_add_of_posSemidef_skewSymm`,
  `Papers.arxiv_2406_08994.isUnit_add_of_posDef_skewSymm`,
  `Papers.arxiv_2406_08994.mul_pinv_eq_pinv_mul_of_posSemidef_skewSymm`,
  `Papers.arxiv_2406_08994.mul_pinv_mul_self_of_posSemidef_skewSymm`,
  `Papers.arxiv_2406_08994.self_mul_pinv_mul_of_posSemidef_skewSymm`,
  `Papers.arxiv_2406_08994.offDiag_mul_pinv_mul_of_posSemidef`,
  `Papers.arxiv_2406_08994.mul_pinv_mul_transpose_offDiag_of_posSemidef`,
  `Papers.arxiv_2406_08994.add_mul_feedback_mulVec_mem_range_of_closedLoopPH`,
  `Papers.arxiv_2406_08994.range_sub_mul_feedback_le_of_closedLoopPH`,
  `Papers.arxiv_2406_08994.transpose_sub_mul_feedback_mulVec_eq_zero_of_closedLoopPH`.

## Source correspondence

- `main.tex` (`arXiv:2406.08994v3`), Section :
  - `\eqref{genphdae}`, `\eqref{lmi-1}`: `phStructureMatrix`, `phDissipationMatrix`,
    `IsPHDescriptorSystem`, `feedthroughSymmPart`, `feedthroughSkewPart`, `phStorageFun`,
    `phStateRHS`, `phOutput`, `IsPHDescriptorSolutionAt`, `IsPHDescriptorSolutionOn`.
  - Theorem  (`\eqref{eq:powerBalanceEq}`, `\eqref{eq:dissIneq}`):
    `hasDerivAt_phStorageFun_of_hasDerivAt`, `hasDerivAt_phStorageFun_powerBalance`,
    `deriv_phStorageFun_powerBalance`, `phStorageFun_sub_eq_integral_powerBalance`,
    `phStorageFun_sub_le_integral_supply`, `phStorageFun_sub_le_integral_supply_of_continuousOn`.
  - `\eqref{clo-sys1}`, `\eqref{pa1}`: `closedLoopJ`, `closedLoopR`, `closedLoopG`, `closedLoopP`,
    `closedLoopW`, `IsClosedLoopPH`, `IsClosedLoopStrictlyPassive`, `closedLoopJ_sub_closedLoopR`,
    `closedLoopG_sub_closedLoopP`, `transpose_closedLoopG_add_closedLoopP`,
    `isPHDescriptorSolutionAt_closedLoop_iff`, `isClosedLoopPH_iff_posSemidef_closedLoopW`.
- `main.tex`, Section  (feedthrough algebra in the
  proofs of  and ):
  `ker_add_eq_inf_of_posSemidef_skewSymm`, `ker_transpose_add_eq_ker_add_of_posSemidef_skewSymm`,
  `isUnit_add_of_posDef_skewSymm`, `mul_pinv_eq_pinv_mul_of_posSemidef_skewSymm`,
  `mul_pinv_mul_self_of_posSemidef_skewSymm`, `self_mul_pinv_mul_of_posSemidef_skewSymm`,
  `offDiag_mul_pinv_mul_of_posSemidef`, `mul_pinv_mul_transpose_offDiag_of_posSemidef`,
  `add_mul_feedback_mulVec_mem_range_of_closedLoopPH`,
  `range_sub_mul_feedback_le_of_closedLoopPH`,
  `transpose_sub_mul_feedback_mulVec_eq_zero_of_closedLoopPH`.

## Formalization Notes

None.
-/

public section

open Matrix MeasureTheory intervalIntegral
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2406_08994

/-! ### 1. Matrix quadratic-form and symmetry helpers -/

section MatrixHelpers

private lemma transpose_eq_of_isHermitian {k : Type*} {M : Matrix k k ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := by
  simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM

private lemma isHermitian_of_transpose_eq {k : Type*} {M : Matrix k k ℝ} (hM : Mᵀ = M) :
    M.IsHermitian := by
  simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM

private lemma dotProduct_mulVec_skewSymm {k : Type*} [Fintype k] {J : Matrix k k ℝ}
    (hJ : Jᵀ = -J) (v : k → ℝ) : v ⬝ᵥ J *ᵥ v = 0 := by
  have h : v ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ v) := by
    calc v ⬝ᵥ J *ᵥ v = (Jᵀ *ᵥ v) ⬝ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = ((-J) *ᵥ v) ⬝ᵥ v := by rw [hJ]
      _ = -(v ⬝ᵥ J *ᵥ v) := by rw [neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

private lemma eq_zero_of_dotProduct_self_eq_zero {k : Type*} [Fintype k] {v : k → ℝ}
    (hv : v ⬝ᵥ v = 0) : v = 0 := by
  have hsum : ∑ i : k, v i * v i = 0 := hv
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (v i))).mp hsum
  ext i
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

private lemma sum_elim_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (x₁ x₂ : n → ℝ) (u₁ u₂ : m → ℝ) :
    Sum.elim x₁ u₁ ⬝ᵥ Sum.elim x₂ u₂ = x₁ ⬝ᵥ x₂ + u₁ ⬝ᵥ u₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- For a real positive semidefinite matrix `M`, `M *ᵥ v = 0` holds if and only if the associated
quadratic form `v ⬝ᵥ M *ᵥ v` vanishes. -/
theorem posSemidef_mulVec_eq_zero_iff {k : Type*} [Fintype k] {M : Matrix k k ℝ}
    (hM : M.PosSemidef) (v : k → ℝ) :
    M *ᵥ v = 0 ↔ v ⬝ᵥ M *ᵥ v = 0 := by
  refine ⟨fun hv ↦ by rw [hv, dotProduct_zero], fun hv ↦ ?_⟩
  have hMsym : Mᵀ = M := transpose_eq_of_isHermitian hM.isHermitian
  let w : k → ℝ := M *ᵥ v
  let a : ℝ := w ⬝ᵥ w
  let b : ℝ := w ⬝ᵥ M *ᵥ w
  have hb : 0 ≤ b := by simpa only [b, star_trivial] using hM.dotProduct_mulVec_nonneg w
  have hz : 0 ≤ ((b + 1) • v - a • w) ⬝ᵥ M *ᵥ ((b + 1) • v - a • w) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg ((b + 1) • v - a • w)
  have hvMw : v ⬝ᵥ M *ᵥ w = a := by
    calc v ⬝ᵥ M *ᵥ w = (Mᵀ *ᵥ v) ⬝ᵥ w := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = a := by rw [hMsym]
  have hwMv : w ⬝ᵥ M *ᵥ v = a := rfl
  have hwMw : w ⬝ᵥ M *ᵥ w = b := rfl
  have hexp : ((b + 1) • v - a • w) ⬝ᵥ M *ᵥ ((b + 1) • v - a • w) = -a ^ 2 * (b + 2) := by
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [hv, hvMw, hwMv, hwMw]
    ring
  rw [hexp] at hz
  have ha0 : a = 0 := by nlinarith
  exact eq_zero_of_dotProduct_self_eq_zero ha0

private lemma matrix_eq_of_mulVec_eq {p q : Type*} [Fintype q] {A B : Matrix p q ℝ}
    (h : ∀ u : q → ℝ, A *ᵥ u = B *ᵥ u) : A = B := by
  classical
  ext i j
  simpa only [mulVec_single_one, col_apply] using congrFun (h (Pi.single j 1)) i

end MatrixHelpers

/-! ### 2. Port-Hamiltonian descriptor structure, dissipation matrix, and feedthrough splitting -/

section BlockMatrices

variable {n m : Type*}

/-- Block interconnection-input structure matrix `Matrix.fromBlocks J G (-Gᵀ) N` of a linear
port-Hamiltonian descriptor system. -/
def phStructureMatrix (J : Matrix n n ℝ) (G : Matrix n m ℝ) (N : Matrix m m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks J G (-Gᵀ) N
/-- Definitional expansion of `phStructureMatrix`. -/
theorem phStructureMatrix_def (J : Matrix n n ℝ) (G : Matrix n m ℝ) (N : Matrix m m ℝ) :
    phStructureMatrix J G N = Matrix.fromBlocks J G (-Gᵀ) N := by rfl
@[simp, grind =] theorem phStructureMatrix_apply_inl_inl (J : Matrix n n ℝ) (G : Matrix n m ℝ)
    (N : Matrix m m ℝ) (i j : n) :
    phStructureMatrix J G N (Sum.inl i) (Sum.inl j) = J i j := by rfl
@[simp, grind =] theorem phStructureMatrix_apply_inl_inr (J : Matrix n n ℝ) (G : Matrix n m ℝ)
    (N : Matrix m m ℝ) (i : n) (j : m) :
    phStructureMatrix J G N (Sum.inl i) (Sum.inr j) = G i j := by rfl
@[simp, grind =] theorem phStructureMatrix_apply_inr_inl (J : Matrix n n ℝ) (G : Matrix n m ℝ)
    (N : Matrix m m ℝ) (i : m) (j : n) :
    phStructureMatrix J G N (Sum.inr i) (Sum.inl j) = -G j i := by rfl
@[simp, grind =] theorem phStructureMatrix_apply_inr_inr (J : Matrix n n ℝ) (G : Matrix n m ℝ)
    (N : Matrix m m ℝ) (i j : m) :
    phStructureMatrix J G N (Sum.inr i) (Sum.inr j) = N i j := by rfl

/-- The block structure matrix `phStructureMatrix J G N` is skew-symmetric if and only if both
diagonal blocks `J` and `N` are skew-symmetric. -/
@[simp] theorem transpose_phStructureMatrix_eq_neg_iff {J : Matrix n n ℝ} {G : Matrix n m ℝ}
    {N : Matrix m m ℝ} :
    (phStructureMatrix J G N)ᵀ = -phStructureMatrix J G N ↔ Jᵀ = -J ∧ Nᵀ = -N := by
  rw [phStructureMatrix_def, fromBlocks_transpose, fromBlocks_neg, transpose_neg,
    transpose_transpose, neg_neg, fromBlocks_inj]
  exact ⟨fun h ↦ ⟨h.1, h.2.2.2⟩, fun ⟨hJ, hN⟩ ↦ ⟨hJ, rfl, rfl, hN⟩⟩

/-- Block dissipation matrix `Matrix.fromBlocks R P Pᵀ S` of a linear port-Hamiltonian descriptor
system. -/
def phDissipationMatrix (R : Matrix n n ℝ) (P : Matrix n m ℝ) (S : Matrix m m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks R P Pᵀ S
/-- Definitional expansion of `phDissipationMatrix`. -/
theorem phDissipationMatrix_def (R : Matrix n n ℝ) (P : Matrix n m ℝ) (S : Matrix m m ℝ) :
    phDissipationMatrix R P S = Matrix.fromBlocks R P Pᵀ S := by rfl
@[simp, grind =] theorem phDissipationMatrix_apply_inl_inl (R : Matrix n n ℝ) (P : Matrix n m ℝ)
    (S : Matrix m m ℝ) (i j : n) :
    phDissipationMatrix R P S (Sum.inl i) (Sum.inl j) = R i j := by rfl
@[simp, grind =] theorem phDissipationMatrix_apply_inl_inr (R : Matrix n n ℝ) (P : Matrix n m ℝ)
    (S : Matrix m m ℝ) (i : n) (j : m) :
    phDissipationMatrix R P S (Sum.inl i) (Sum.inr j) = P i j := by rfl
@[simp, grind =] theorem phDissipationMatrix_apply_inr_inl (R : Matrix n n ℝ) (P : Matrix n m ℝ)
    (S : Matrix m m ℝ) (i : m) (j : n) :
    phDissipationMatrix R P S (Sum.inr i) (Sum.inl j) = P j i := by rfl
@[simp, grind =] theorem phDissipationMatrix_apply_inr_inr (R : Matrix n n ℝ) (P : Matrix n m ℝ)
    (S : Matrix m m ℝ) (i j : m) :
    phDissipationMatrix R P S (Sum.inr i) (Sum.inr j) = S i j := by rfl

/-- The block dissipation matrix `phDissipationMatrix R P S` is symmetric if and only if both
diagonal blocks `R` and `S` are symmetric. -/
@[simp] theorem transpose_phDissipationMatrix_eq_self_iff {R : Matrix n n ℝ} {P : Matrix n m ℝ}
    {S : Matrix m m ℝ} :
    (phDissipationMatrix R P S)ᵀ = phDissipationMatrix R P S ↔ Rᵀ = R ∧ Sᵀ = S := by
  rw [phDissipationMatrix_def, fromBlocks_transpose, transpose_transpose, fromBlocks_inj]
  exact ⟨fun h ↦ ⟨h.1, h.2.2.2⟩, fun ⟨hR, hS⟩ ↦ ⟨hR, rfl, rfl, hS⟩⟩

/-- Symmetry of the state dissipation block `R` from positive semidefiniteness of
`phDissipationMatrix R P S`. -/
theorem transpose_left_of_posSemidef_phDissipationMatrix {R : Matrix n n ℝ} {P : Matrix n m ℝ}
    {S : Matrix m m ℝ} (hW : (phDissipationMatrix R P S).PosSemidef) : Rᵀ = R :=
  (transpose_phDissipationMatrix_eq_self_iff.mp (transpose_eq_of_isHermitian hW.isHermitian)).1

/-- Symmetry of the feedthrough dissipation block `S` from positive semidefiniteness of
`phDissipationMatrix R P S`. -/
theorem transpose_right_of_posSemidef_phDissipationMatrix {R : Matrix n n ℝ} {P : Matrix n m ℝ}
    {S : Matrix m m ℝ} (hW : (phDissipationMatrix R P S).PosSemidef) : Sᵀ = S :=
  (transpose_phDissipationMatrix_eq_self_iff.mp (transpose_eq_of_isHermitian hW.isHermitian)).2

/-- Symmetric part `(1 / 2) • (D + Dᵀ)` of a square feedthrough matrix `D`. -/
noncomputable def feedthroughSymmPart (D : Matrix m m ℝ) : Matrix m m ℝ :=
  (1 / 2 : ℝ) • (D + Dᵀ)
/-- Definitional expansion of `feedthroughSymmPart`. -/
theorem feedthroughSymmPart_def (D : Matrix m m ℝ) :
    feedthroughSymmPart D = (1 / 2 : ℝ) • (D + Dᵀ) := by rfl
@[simp, grind =] theorem feedthroughSymmPart_apply (D : Matrix m m ℝ) (i j : m) :
    feedthroughSymmPart D i j = (1 / 2 : ℝ) * (D i j + D j i) := by rfl

/-- Skew-symmetric part `(1 / 2) • (D - Dᵀ)` of a square feedthrough matrix `D`. -/
noncomputable def feedthroughSkewPart (D : Matrix m m ℝ) : Matrix m m ℝ :=
  (1 / 2 : ℝ) • (D - Dᵀ)
/-- Definitional expansion of `feedthroughSkewPart`. -/
theorem feedthroughSkewPart_def (D : Matrix m m ℝ) :
    feedthroughSkewPart D = (1 / 2 : ℝ) • (D - Dᵀ) := by rfl
@[simp, grind =] theorem feedthroughSkewPart_apply (D : Matrix m m ℝ) (i j : m) :
    feedthroughSkewPart D i j = (1 / 2 : ℝ) * (D i j - D j i) := by rfl

/-- The symmetric part `feedthroughSymmPart D` is symmetric. -/
@[simp] theorem transpose_feedthroughSymmPart (D : Matrix m m ℝ) :
    (feedthroughSymmPart D)ᵀ = feedthroughSymmPart D := by
  ext i j; simp only [Matrix.transpose_apply, feedthroughSymmPart_apply]; ring

/-- The skew-symmetric part `feedthroughSkewPart D` is skew-symmetric. -/
@[simp] theorem transpose_feedthroughSkewPart (D : Matrix m m ℝ) :
    (feedthroughSkewPart D)ᵀ = -feedthroughSkewPart D := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, feedthroughSkewPart_apply]; ring

/-- Every square matrix `D` splits as `feedthroughSymmPart D + feedthroughSkewPart D = D`. -/
@[simp] theorem feedthroughSymmPart_add_feedthroughSkewPart (D : Matrix m m ℝ) :
    feedthroughSymmPart D + feedthroughSkewPart D = D := by
  ext i j; simp only [Matrix.add_apply, feedthroughSymmPart_apply, feedthroughSkewPart_apply]; ring

/-- Uniqueness of the symmetric feedthrough component: if `Sᵀ = S` and `Nᵀ = -N`, then
`feedthroughSymmPart (S + N) = S`. -/
theorem feedthroughSymmPart_add_eq_left {S N : Matrix m m ℝ} (hS : Sᵀ = S) (hN : Nᵀ = -N) :
    feedthroughSymmPart (S + N) = S := by
  rw [feedthroughSymmPart_def, transpose_add, hS, hN]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Uniqueness of the skew-symmetric feedthrough component: if `Sᵀ = S` and `Nᵀ = -N`, then
`feedthroughSkewPart (S + N) = N`. -/
theorem feedthroughSkewPart_add_eq_right {S N : Matrix m m ℝ} (hS : Sᵀ = S) (hN : Nᵀ = -N) :
    feedthroughSkewPart (S + N) = N := by
  rw [feedthroughSkewPart_def, transpose_add, hS, hN]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Characterization of the feedthrough splitting `D = S + N` into symmetric and skew-symmetric
parts. -/
theorem eq_feedthroughSymmPart_and_skewPart_iff {D S N : Matrix m m ℝ} :
    D = S + N ∧ Sᵀ = S ∧ Nᵀ = -N ↔
      S = feedthroughSymmPart D ∧ N = feedthroughSkewPart D := by
  refine ⟨fun ⟨hD, hS, hN⟩ ↦ ?_, fun ⟨hS, hN⟩ ↦ ?_⟩
  · subst hD
    exact ⟨(feedthroughSymmPart_add_eq_left hS hN).symm,
      (feedthroughSkewPart_add_eq_right hS hN).symm⟩
  · subst hS hN
    exact ⟨(feedthroughSymmPart_add_feedthroughSkewPart D).symm,
      transpose_feedthroughSymmPart D, transpose_feedthroughSkewPart D⟩

end BlockMatrices

section DissipationProjections

/-- Expansion of the block quadratic form
`Sum.elim x u ⬝ᵥ phDissipationMatrix R P S *ᵥ Sum.elim x u` into state, cross-coupling, and input
quadratic terms. -/
theorem dotProduct_phDissipationMatrix_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (R : Matrix n n ℝ) (P : Matrix n m ℝ) (S : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) :
    Sum.elim x u ⬝ᵥ phDissipationMatrix R P S *ᵥ Sum.elim x u =
      x ⬝ᵥ R *ᵥ x + 2 * (x ⬝ᵥ P *ᵥ u) + u ⬝ᵥ S *ᵥ u := by
  rw [phDissipationMatrix_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sum_elim_dotProduct, dotProduct_add, dotProduct_add]
  have hP : u ⬝ᵥ Pᵀ *ᵥ x = x ⬝ᵥ P *ᵥ u := by
    rw [dotProduct_comm, dotProduct_mulVec, mulVec_transpose]
  rw [hP]
  ring

/-- Positive semidefiniteness of the state dissipation block `R` from positive semidefiniteness of
`phDissipationMatrix R P S`. -/
theorem posSemidef_left_of_posSemidef_phDissipationMatrix {n m : Type*} [Finite n] [Finite m]
    {R : Matrix n n ℝ} {P : Matrix n m ℝ} {S : Matrix m m ℝ}
    (hW : (phDissipationMatrix R P S).PosSemidef) : R.PosSemidef := by
  have := Fintype.ofFinite n; have := Fintype.ofFinite m
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_transpose_eq (transpose_left_of_posSemidef_phDissipationMatrix hW)) fun x ↦ ?_
  have h := hW.dotProduct_mulVec_nonneg (Sum.elim x 0)
  simpa only [star_trivial, dotProduct_phDissipationMatrix_mulVec, mulVec_zero, dotProduct_zero,
    zero_dotProduct, mul_zero, add_zero] using h

/-- Positive semidefiniteness of the feedthrough dissipation block `S` from positive
semidefiniteness of `phDissipationMatrix R P S`. -/
theorem posSemidef_right_of_posSemidef_phDissipationMatrix {n m : Type*} [Finite n] [Finite m]
    {R : Matrix n n ℝ} {P : Matrix n m ℝ} {S : Matrix m m ℝ}
    (hW : (phDissipationMatrix R P S).PosSemidef) : S.PosSemidef := by
  have := Fintype.ofFinite n; have := Fintype.ofFinite m
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_transpose_eq (transpose_right_of_posSemidef_phDissipationMatrix hW)) fun u ↦ ?_
  have h := hW.dotProduct_mulVec_nonneg (Sum.elim 0 u)
  simpa only [star_trivial, dotProduct_phDissipationMatrix_mulVec, mulVec_zero, dotProduct_zero,
    zero_dotProduct, mul_zero, add_zero, zero_add] using h

/-- Off-diagonal null-vector annihilation: if `phDissipationMatrix R P S` is positive semidefinite
and `S *ᵥ u = 0`, then `P *ᵥ u = 0`. -/
theorem offDiag_mulVec_eq_zero_of_posSemidef_phDissipationMatrix {n m : Type*}
    [Finite n] [Fintype m] {R : Matrix n n ℝ} {P : Matrix n m ℝ} {S : Matrix m m ℝ}
    (hW : (phDissipationMatrix R P S).PosSemidef) {u : m → ℝ} (hu : S *ᵥ u = 0) :
    P *ᵥ u = 0 := by
  have := Fintype.ofFinite n
  have hquad : Sum.elim (0 : n → ℝ) u ⬝ᵥ phDissipationMatrix R P S *ᵥ Sum.elim 0 u = 0 := by
    simp [dotProduct_phDissipationMatrix_mulVec, hu]
  have hzero := (posSemidef_mulVec_eq_zero_iff hW (Sum.elim 0 u)).mpr hquad
  rw [phDissipationMatrix_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    mulVec_zero, zero_add] at hzero
  ext i
  exact congrFun hzero (Sum.inl i)

/-- Dual off-diagonal null-vector annihilation: if `phDissipationMatrix R P S` is positive
semidefinite and `R *ᵥ x = 0`, then `Pᵀ *ᵥ x = 0`. -/
theorem transpose_offDiag_mulVec_eq_zero_of_posSemidef_phDissipationMatrix {n m : Type*}
    [Fintype n] [Finite m] {R : Matrix n n ℝ} {P : Matrix n m ℝ} {S : Matrix m m ℝ}
    (hW : (phDissipationMatrix R P S).PosSemidef) {x : n → ℝ} (hx : R *ᵥ x = 0) :
    Pᵀ *ᵥ x = 0 := by
  have := Fintype.ofFinite m
  have hquad : Sum.elim x (0 : m → ℝ) ⬝ᵥ phDissipationMatrix R P S *ᵥ Sum.elim x 0 = 0 := by
    simp [dotProduct_phDissipationMatrix_mulVec, hx]
  have hzero := (posSemidef_mulVec_eq_zero_iff hW (Sum.elim x 0)).mpr hquad
  simp only [phDissipationMatrix_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    mulVec_zero, add_zero] at hzero
  ext j
  exact congrFun hzero (Sum.inr j)

/-- Positive definiteness of the state dissipation block `R` from positive definiteness of
`phDissipationMatrix R P S`. -/
theorem posDef_left_of_posDef_phDissipationMatrix {n m : Type*} [Finite n] [Finite m]
    {R : Matrix n n ℝ} {P : Matrix n m ℝ} {S : Matrix m m ℝ}
    (hW : (phDissipationMatrix R P S).PosDef) : R.PosDef := by
  have := Fintype.ofFinite n; have := Fintype.ofFinite m
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_of_transpose_eq
      (transpose_left_of_posSemidef_phDissipationMatrix hW.posSemidef)) fun x hx ↦ ?_
  have hne : Sum.elim x (0 : m → ℝ) ≠ 0 := fun h0 ↦ hx (funext fun i ↦ congrFun h0 (Sum.inl i))
  have h := hW.dotProduct_mulVec_pos hne
  simpa only [star_trivial, dotProduct_phDissipationMatrix_mulVec, mulVec_zero, dotProduct_zero,
    zero_dotProduct, mul_zero, add_zero] using h

/-- Positive definiteness of the feedthrough dissipation block `S` from positive definiteness of
`phDissipationMatrix R P S`. -/
theorem posDef_right_of_posDef_phDissipationMatrix {n m : Type*} [Finite n] [Finite m]
    {R : Matrix n n ℝ} {P : Matrix n m ℝ} {S : Matrix m m ℝ}
    (hW : (phDissipationMatrix R P S).PosDef) : S.PosDef := by
  have := Fintype.ofFinite n; have := Fintype.ofFinite m
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_of_transpose_eq
      (transpose_right_of_posSemidef_phDissipationMatrix hW.posSemidef)) fun u hu ↦ ?_
  have hne : Sum.elim (0 : n → ℝ) u ≠ 0 := fun h0 ↦ hu (funext fun j ↦ congrFun h0 (Sum.inr j))
  have h := hW.dotProduct_mulVec_pos hne
  simpa only [star_trivial, dotProduct_phDissipationMatrix_mulVec, mulVec_zero, dotProduct_zero,
    zero_dotProduct, mul_zero, add_zero, zero_add] using h

end DissipationProjections

section SystemPredicate

/-- Predicate characterizing coefficient matrices `(E, J, R, G, P, S, N)` of a linear
time-invariant port-Hamiltonian descriptor system: `E` is positive semidefinite, the structure
matrix `phStructureMatrix J G N` is skew-symmetric, and the dissipation matrix
`phDissipationMatrix R P S` is positive semidefinite. -/
def IsPHDescriptorSystem {n m : Type*}
    (E J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) : Prop :=
  E.PosSemidef ∧ (phStructureMatrix J G N)ᵀ = -phStructureMatrix J G N ∧
    (phDissipationMatrix R P S).PosSemidef

section Projections

variable {n m : Type*}
  {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}

/-- Definitional expansion of `IsPHDescriptorSystem`. -/
theorem isPHDescriptorSystem_def (E J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) :
    IsPHDescriptorSystem E J R G P S N ↔
      E.PosSemidef ∧ (phStructureMatrix J G N)ᵀ = -phStructureMatrix J G N ∧
        (phDissipationMatrix R P S).PosSemidef := Iff.rfl

@[simp, grind =] theorem isPHDescriptorSystem_iff :
    IsPHDescriptorSystem E J R G P S N ↔
      E.PosSemidef ∧ (phStructureMatrix J G N)ᵀ = -phStructureMatrix J G N ∧
        (phDissipationMatrix R P S).PosSemidef := Iff.rfl

/-- Block-level characterization of `IsPHDescriptorSystem` in terms of `E.PosSemidef`,
`Jᵀ = -J`, `Nᵀ = -N`, and `(phDissipationMatrix R P S).PosSemidef`. -/
theorem isPHDescriptorSystem_iff_blocks :
    IsPHDescriptorSystem E J R G P S N ↔
      E.PosSemidef ∧ Jᵀ = -J ∧ Nᵀ = -N ∧ (phDissipationMatrix R P S).PosSemidef := by
  rw [isPHDescriptorSystem_iff, transpose_phStructureMatrix_eq_neg_iff, and_assoc]

/-- Positive semidefiniteness of `E` in a port-Hamiltonian descriptor system. -/
theorem IsPHDescriptorSystem.posSemidef_E (h : IsPHDescriptorSystem E J R G P S N) :
    E.PosSemidef := h.1

/-- Symmetry `Eᵀ = E` of the descriptor matrix in a port-Hamiltonian descriptor system. -/
theorem IsPHDescriptorSystem.transpose_E (h : IsPHDescriptorSystem E J R G P S N) : Eᵀ = E :=
  transpose_eq_of_isHermitian h.posSemidef_E.isHermitian

/-- Skew-symmetry of the block structure matrix in a port-Hamiltonian descriptor system. -/
theorem IsPHDescriptorSystem.skewSymm_structure (h : IsPHDescriptorSystem E J R G P S N) :
    (phStructureMatrix J G N)ᵀ = -phStructureMatrix J G N := h.2.1

/-- Skew-symmetry `Jᵀ = -J` in a port-Hamiltonian descriptor system. -/
theorem IsPHDescriptorSystem.skewSymm_J (h : IsPHDescriptorSystem E J R G P S N) : Jᵀ = -J :=
  (transpose_phStructureMatrix_eq_neg_iff.mp h.2.1).1

/-- Skew-symmetry `Nᵀ = -N` in a port-Hamiltonian descriptor system. -/
theorem IsPHDescriptorSystem.skewSymm_N (h : IsPHDescriptorSystem E J R G P S N) : Nᵀ = -N :=
  (transpose_phStructureMatrix_eq_neg_iff.mp h.2.1).2

/-- Positive semidefiniteness of `phDissipationMatrix R P S` in a port-Hamiltonian descriptor
system. -/
theorem IsPHDescriptorSystem.posSemidef_W (h : IsPHDescriptorSystem E J R G P S N) :
    (phDissipationMatrix R P S).PosSemidef := h.2.2

/-- Positive semidefiniteness of `R` in a port-Hamiltonian descriptor system. -/
theorem IsPHDescriptorSystem.posSemidef_R [Finite n] [Finite m]
    (h : IsPHDescriptorSystem E J R G P S N) :
    R.PosSemidef :=
  posSemidef_left_of_posSemidef_phDissipationMatrix h.posSemidef_W

/-- Positive semidefiniteness of `S` in a port-Hamiltonian descriptor system. -/
theorem IsPHDescriptorSystem.posSemidef_S [Finite n] [Finite m]
    (h : IsPHDescriptorSystem E J R G P S N) :
    S.PosSemidef :=
  posSemidef_right_of_posSemidef_phDissipationMatrix h.posSemidef_W

/-- Symmetry `Rᵀ = R` in a port-Hamiltonian descriptor system. -/
theorem IsPHDescriptorSystem.transpose_R (h : IsPHDescriptorSystem E J R G P S N) : Rᵀ = R :=
  transpose_left_of_posSemidef_phDissipationMatrix h.posSemidef_W

/-- Symmetry `Sᵀ = S` in a port-Hamiltonian descriptor system. -/
theorem IsPHDescriptorSystem.transpose_S (h : IsPHDescriptorSystem E J R G P S N) : Sᵀ = S :=
  transpose_right_of_posSemidef_phDissipationMatrix h.posSemidef_W

end Projections

end SystemPredicate

/-! ### 3. Storage function, system trajectories, power balance, and dissipation inequality -/

section StorageFun

variable {n : Type*} [Fintype n]

/-- Quadratic Hamiltonian storage function `(1 / 2) * (x ⬝ᵥ E *ᵥ x)` of a port-Hamiltonian
descriptor system. -/
noncomputable def phStorageFun (E : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ E *ᵥ x)

/-- Definitional expansion of `phStorageFun`. -/
theorem phStorageFun_def (E : Matrix n n ℝ) :
    phStorageFun E = fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ E *ᵥ x) := by rfl

@[grind =] theorem phStorageFun_apply (E : Matrix n n ℝ) (x : n → ℝ) :
    phStorageFun E x = (1 / 2 : ℝ) * (x ⬝ᵥ E *ᵥ x) := by rfl

/-- The storage function vanishes at the origin. -/
@[simp, grind =] theorem phStorageFun_zero (E : Matrix n n ℝ) : phStorageFun E 0 = 0 := by
  simp [phStorageFun_apply]

/-- Nonnegativity of `phStorageFun E x` whenever `E` is positive semidefinite. -/
theorem phStorageFun_nonneg {E : Matrix n n ℝ} (hE : E.PosSemidef) (x : n → ℝ) :
    0 ≤ phStorageFun E x := by
  rw [phStorageFun_apply]
  have hx : 0 ≤ x ⬝ᵥ E *ᵥ x := by simpa only [star_trivial] using hE.dotProduct_mulVec_nonneg x
  linarith

end StorageFun

section PowerBalance

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Right-hand side `(J - R) *ᵥ x + (G - P) *ᵥ u` of the port-Hamiltonian descriptor state
equation. -/
def phStateRHS (J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) : n → ℝ :=
  (J - R) *ᵥ x + (G - P) *ᵥ u

/-- Definitional expansion of `phStateRHS`. -/
theorem phStateRHS_def (J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) :
    phStateRHS J R G P x u = (J - R) *ᵥ x + (G - P) *ᵥ u := by rfl

@[simp, grind =] theorem phStateRHS_apply (J R : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (x : n → ℝ) (u : m → ℝ) (i : n) :
    phStateRHS J R G P x u i = ((J - R) *ᵥ x) i + ((G - P) *ᵥ u) i := by rfl

@[simp] theorem phStateRHS_zero_zero (J R : Matrix n n ℝ) (G P : Matrix n m ℝ) :
    phStateRHS J R G P 0 0 = 0 := by
  rw [phStateRHS_def, mulVec_zero, mulVec_zero, add_zero]

/-- Output map `(G + P)ᵀ *ᵥ x + (S + N) *ᵥ u` of a port-Hamiltonian descriptor system. -/
def phOutput (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) : m → ℝ :=
  (G + P)ᵀ *ᵥ x + (S + N) *ᵥ u

/-- Definitional expansion of `phOutput`. -/
theorem phOutput_def (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) :
    phOutput G P S N x u = (G + P)ᵀ *ᵥ x + (S + N) *ᵥ u := by rfl

@[simp, grind =] theorem phOutput_apply (G P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (x : n → ℝ) (u : m → ℝ) (j : m) :
    phOutput G P S N x u j = ((G + P)ᵀ *ᵥ x) j + ((S + N) *ᵥ u) j := by rfl

@[simp] theorem phOutput_zero_zero (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) :
    phOutput G P S N 0 0 = 0 := by
  rw [phOutput_def, mulVec_zero, mulVec_zero, add_zero]

/-- Pointwise solution predicate at time `t` for the port-Hamiltonian descriptor system
`E *ᵥ deriv x t = (J - R) *ᵥ x t + (G - P) *ᵥ u t`, `y t = (G + P)ᵀ *ᵥ x t + (S + N) *ᵥ u t`. -/
def IsPHDescriptorSolutionAt (E J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (x : ℝ → n → ℝ) (u y : ℝ → m → ℝ) (t : ℝ) : Prop :=
  DifferentiableAt ℝ x t ∧ E *ᵥ deriv x t = phStateRHS J R G P (x t) (u t) ∧
    y t = phOutput G P S N (x t) (u t)

/-- Definitional expansion of `IsPHDescriptorSolutionAt`. -/
theorem isPHDescriptorSolutionAt_def (E J R : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (S N : Matrix m m ℝ) (x : ℝ → n → ℝ) (u y : ℝ → m → ℝ) (t : ℝ) :
    IsPHDescriptorSolutionAt E J R G P S N x u y t ↔
      DifferentiableAt ℝ x t ∧ E *ᵥ deriv x t = phStateRHS J R G P (x t) (u t) ∧
        y t = phOutput G P S N (x t) (u t) := Iff.rfl

@[simp, grind =] theorem isPHDescriptorSolutionAt_iff {E J R : Matrix n n ℝ}
    {G P : Matrix n m ℝ} {S N : Matrix m m ℝ} {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ} {t : ℝ} :
    IsPHDescriptorSolutionAt E J R G P S N x u y t ↔
      DifferentiableAt ℝ x t ∧ E *ᵥ deriv x t = phStateRHS J R G P (x t) (u t) ∧
        y t = phOutput G P S N (x t) (u t) := Iff.rfl

/-- Solution predicate on a time set `s : Set ℝ` for a port-Hamiltonian descriptor system. -/
def IsPHDescriptorSolutionOn (E J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (x : ℝ → n → ℝ) (u y : ℝ → m → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, IsPHDescriptorSolutionAt E J R G P S N x u y t

/-- Definitional expansion of `IsPHDescriptorSolutionOn`. -/
theorem isPHDescriptorSolutionOn_def (E J R : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (S N : Matrix m m ℝ) (x : ℝ → n → ℝ) (u y : ℝ → m → ℝ) (s : Set ℝ) :
    IsPHDescriptorSolutionOn E J R G P S N x u y s ↔
      ∀ t ∈ s, IsPHDescriptorSolutionAt E J R G P S N x u y t := Iff.rfl

@[simp, grind =] theorem isPHDescriptorSolutionOn_iff {E J R : Matrix n n ℝ}
    {G P : Matrix n m ℝ} {S N : Matrix m m ℝ} {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ} {s : Set ℝ} :
    IsPHDescriptorSolutionOn E J R G P S N x u y s ↔
      ∀ t ∈ s, IsPHDescriptorSolutionAt E J R G P S N x u y t := Iff.rfl

/-- Monotonicity of `IsPHDescriptorSolutionOn` with respect to shrinking the time domain. -/
theorem IsPHDescriptorSolutionOn.mono {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ}
    {S N : Matrix m m ℝ} {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ} {s₁ s₂ : Set ℝ}
    (h : IsPHDescriptorSolutionOn E J R G P S N x u y s₂) (hsub : s₁ ⊆ s₂) :
    IsPHDescriptorSolutionOn E J R G P S N x u y s₁ :=
  fun t ht ↦ h t (hsub ht)

/-- Any trajectory solving the port-Hamiltonian descriptor system on `s` has continuous state `x`
on `s`. -/
theorem IsPHDescriptorSolutionOn.continuousOn_state {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ}
    {S N : Matrix m m ℝ} {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ} {s : Set ℝ}
    (h : IsPHDescriptorSolutionOn E J R G P S N x u y s) : ContinuousOn x s :=
  fun t ht ↦ (h t ht).1.continuousAt.continuousWithinAt

/-- Algebraic pointwise power balance identity: when `Jᵀ = -J` and `Nᵀ = -N`, the inner product of
the state `x` with `phStateRHS J R G P x u` equals minus the dissipated quadratic power plus the
supplied power `phOutput G P S N x u ⬝ᵥ u`. -/
theorem dotProduct_phStateRHS_powerBalance {J R : Matrix n n ℝ} {G P : Matrix n m ℝ}
    {S N : Matrix m m ℝ} (hJ : Jᵀ = -J) (hN : Nᵀ = -N) (x : n → ℝ) (u : m → ℝ) :
    x ⬝ᵥ phStateRHS J R G P x u =
      -(Sum.elim x u ⬝ᵥ phDissipationMatrix R P S *ᵥ Sum.elim x u) +
        phOutput G P S N x u ⬝ᵥ u := by
  rw [phStateRHS_def, phOutput_def, dotProduct_phDissipationMatrix_mulVec, sub_mulVec, sub_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_sub, dotProduct_mulVec_skewSymm hJ, add_dotProduct,
    transpose_add, add_mulVec, add_dotProduct, add_mulVec, add_dotProduct]
  have hG : (Gᵀ *ᵥ x) ⬝ᵥ u = x ⬝ᵥ G *ᵥ u := by rw [dotProduct_mulVec, mulVec_transpose]
  have hP : (Pᵀ *ᵥ x) ⬝ᵥ u = x ⬝ᵥ P *ᵥ u := by rw [dotProduct_mulVec, mulVec_transpose]
  have hS : (S *ᵥ u) ⬝ᵥ u = u ⬝ᵥ S *ᵥ u := dotProduct_comm _ _
  have hNu : (N *ᵥ u) ⬝ᵥ u = 0 := by rw [dotProduct_comm, dotProduct_mulVec_skewSymm hN]
  rw [hG, hP, hS, hNu]
  ring

/-- Pointwise power balance equation (`HasDerivAt` form with explicit state derivative `x'`):
along a curve `x` with `HasDerivAt x x' t` satisfying the descriptor state and output equations at
`t`, the time derivative of `phStorageFun E (x τ)` equals minus the dissipated power plus the
supplied power `y t ⬝ᵥ u t`. -/
theorem hasDerivAt_phStorageFun_of_hasDerivAt {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ}
    {S N : Matrix m m ℝ} {x : ℝ → n → ℝ} {x' : n → ℝ} {u y : ℝ → m → ℝ} {t : ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N) (hx : HasDerivAt x x' t)
    (hstate : E *ᵥ x' = phStateRHS J R G P (x t) (u t))
    (hout : y t = phOutput G P S N (x t) (u t)) :
    HasDerivAt (fun τ ↦ phStorageFun E (x τ))
      (-(Sum.elim (x t) (u t) ⬝ᵥ phDissipationMatrix R P S *ᵥ Sum.elim (x t) (u t)) +
        y t ⬝ᵥ u t) t := by
  have hquad := Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM hx
    (Dynamics.hasFDerivAt_quadraticForm hsys.transpose_E (x t))
  have hval : (E *ᵥ x t) ⬝ᵥ x' =
      -(Sum.elim (x t) (u t) ⬝ᵥ phDissipationMatrix R P S *ᵥ Sum.elim (x t) (u t)) +
        y t ⬝ᵥ u t := by
    have hsym : (E *ᵥ x t) ⬝ᵥ x' = x t ⬝ᵥ (E *ᵥ x') := by
      calc (E *ᵥ x t) ⬝ᵥ x' = (Eᵀ *ᵥ x t) ⬝ᵥ x' := by rw [hsys.transpose_E]
        _ = x t ⬝ᵥ (E *ᵥ x') := by rw [dotProduct_mulVec, mulVec_transpose]
    rw [hsym, hstate, hout, dotProduct_phStateRHS_powerBalance hsys.skewSymm_J hsys.skewSymm_N]
  simpa only [phStorageFun_apply, hval] using hquad

/-- Pointwise power balance equation (`HasDerivAt` form) along any solution of a port-Hamiltonian
descriptor system at time `t`. -/
theorem hasDerivAt_phStorageFun_powerBalance {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ}
    {S N : Matrix m m ℝ} {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ} {t : ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N)
    (hsol : IsPHDescriptorSolutionAt E J R G P S N x u y t) :
    HasDerivAt (fun τ ↦ phStorageFun E (x τ))
      (-(Sum.elim (x t) (u t) ⬝ᵥ phDissipationMatrix R P S *ᵥ Sum.elim (x t) (u t)) +
        y t ⬝ᵥ u t) t :=
  hasDerivAt_phStorageFun_of_hasDerivAt hsys hsol.1.hasDerivAt hsol.2.1 hsol.2.2

/-- Pointwise power balance equation (`deriv` form) along any solution of a port-Hamiltonian
descriptor system at time `t`. -/
theorem deriv_phStorageFun_powerBalance {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ}
    {S N : Matrix m m ℝ} {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ} {t : ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N)
    (hsol : IsPHDescriptorSolutionAt E J R G P S N x u y t) :
    deriv (fun τ ↦ phStorageFun E (x τ)) t =
      -(Sum.elim (x t) (u t) ⬝ᵥ phDissipationMatrix R P S *ᵥ Sum.elim (x t) (u t)) +
        y t ⬝ᵥ u t :=
  (hasDerivAt_phStorageFun_powerBalance hsys hsol).deriv

/-- Integrated power balance equation on `Set.uIcc t₁ t₂`: the net change in stored Hamiltonian
energy equals minus the integrated dissipation plus the integrated supply rate. -/
theorem phStorageFun_sub_eq_integral_powerBalance {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ}
    {S N : Matrix m m ℝ} {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ} {t₁ t₂ : ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N)
    (hsol : IsPHDescriptorSolutionOn E J R G P S N x u y (Set.uIcc t₁ t₂))
    (hintW : IntervalIntegrable
      (fun τ ↦ Sum.elim (x τ) (u τ) ⬝ᵥ phDissipationMatrix R P S *ᵥ Sum.elim (x τ) (u τ))
      MeasureTheory.volume t₁ t₂)
    (hintS : IntervalIntegrable (fun τ ↦ y τ ⬝ᵥ u τ) MeasureTheory.volume t₁ t₂) :
    phStorageFun E (x t₂) - phStorageFun E (x t₁) =
      -(∫ τ in t₁..t₂,
          Sum.elim (x τ) (u τ) ⬝ᵥ phDissipationMatrix R P S *ᵥ Sum.elim (x τ) (u τ)) +
        ∫ τ in t₁..t₂, y τ ⬝ᵥ u τ := by
  have hftc := integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hasDerivAt_phStorageFun_powerBalance hsys (hsol τ hτ))
    (hintW.neg.add hintS)
  have hsplit := intervalIntegral.integral_add hintW.neg hintS
  have hneg := intervalIntegral.integral_neg
    (f := fun τ ↦ Sum.elim (x τ) (u τ) ⬝ᵥ phDissipationMatrix R P S *ᵥ Sum.elim (x τ) (u τ))
    (μ := MeasureTheory.volume) (a := t₁) (b := t₂)
  dsimp only [Pi.neg_apply, Pi.add_apply] at hsplit hneg
  linarith

/-- Dissipation inequality (under interval integrability): for `t₁ ≤ t₂`, along any solution of a
port-Hamiltonian descriptor system on `Set.Icc t₁ t₂`,
`phStorageFun E (x t₂) - phStorageFun E (x t₁) ≤ ∫ τ in t₁..t₂, y τ ⬝ᵥ u τ`. -/
theorem phStorageFun_sub_le_integral_supply {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ}
    {S N : Matrix m m ℝ} {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ} {t₁ t₂ : ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N) (ht : t₁ ≤ t₂)
    (hsol : IsPHDescriptorSolutionOn E J R G P S N x u y (Set.Icc t₁ t₂))
    (hintW : IntervalIntegrable
      (fun τ ↦ Sum.elim (x τ) (u τ) ⬝ᵥ phDissipationMatrix R P S *ᵥ Sum.elim (x τ) (u τ))
      MeasureTheory.volume t₁ t₂)
    (hintS : IntervalIntegrable (fun τ ↦ y τ ⬝ᵥ u τ) MeasureTheory.volume t₁ t₂) :
    phStorageFun E (x t₂) - phStorageFun E (x t₁) ≤ ∫ τ in t₁..t₂, y τ ⬝ᵥ u τ := by
  have hbal := phStorageFun_sub_eq_integral_powerBalance hsys
    (by rwa [Set.uIcc_of_le ht]) hintW hintS
  have hdiss : 0 ≤ ∫ τ in t₁..t₂,
      Sum.elim (x τ) (u τ) ⬝ᵥ phDissipationMatrix R P S *ᵥ Sum.elim (x τ) (u τ) :=
    integral_nonneg ht fun τ _ ↦ by
      simpa only [star_trivial] using
        hsys.posSemidef_W.dotProduct_mulVec_nonneg (Sum.elim (x τ) (u τ))
  linarith

/-- Dissipation inequality for continuous inputs: if `u` is continuous on `Set.Icc t₁ t₂`
(`t₁ ≤ t₂`), then every solution on `Set.Icc t₁ t₂` satisfies
`phStorageFun E (x t₂) - phStorageFun E (x t₁) ≤ ∫ τ in t₁..t₂, y τ ⬝ᵥ u τ`. -/
theorem phStorageFun_sub_le_integral_supply_of_continuousOn {E J R : Matrix n n ℝ}
    {G P : Matrix n m ℝ} {S N : Matrix m m ℝ} {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ} {t₁ t₂ : ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N) (ht : t₁ ≤ t₂)
    (hsol : IsPHDescriptorSolutionOn E J R G P S N x u y (Set.Icc t₁ t₂))
    (hu : ContinuousOn u (Set.Icc t₁ t₂)) :
    phStorageFun E (x t₂) - phStorageFun E (x t₁) ≤ ∫ τ in t₁..t₂, y τ ⬝ᵥ u τ := by
  have hx : ContinuousOn x (Set.Icc t₁ t₂) := hsol.continuousOn_state
  have hz : ContinuousOn (fun τ ↦ Sum.elim (x τ) (u τ)) (Set.Icc t₁ t₂) := by
    refine continuousOn_pi.mpr ?_
    rintro (i | j)
    · exact continuousOn_pi.mp hx i
    · exact continuousOn_pi.mp hu j
  have hWz : ContinuousOn
      (fun τ ↦ phDissipationMatrix R P S *ᵥ Sum.elim (x τ) (u τ)) (Set.Icc t₁ t₂) := by
    simpa only [Function.comp_def, Dynamics.mulVecCLM_apply] using
      (Dynamics.mulVecCLM (phDissipationMatrix R P S)).continuous.comp_continuousOn hz
  have hintW : IntervalIntegrable
      (fun τ ↦ Sum.elim (x τ) (u τ) ⬝ᵥ phDissipationMatrix R P S *ᵥ Sum.elim (x τ) (u τ))
      MeasureTheory.volume t₁ t₂ :=
    (Dynamics.continuousOn_dotProduct hz hWz).intervalIntegrable_of_Icc ht
  have hy₁ : ContinuousOn (fun τ ↦ (G + P)ᵀ *ᵥ x τ) (Set.Icc t₁ t₂) := by
    simpa only [Function.comp_def, Dynamics.mulVecCLM_apply] using
      (Dynamics.mulVecCLM (G + P)ᵀ).continuous.comp_continuousOn hx
  have hy₂ : ContinuousOn (fun τ ↦ (S + N) *ᵥ u τ) (Set.Icc t₁ t₂) := by
    simpa only [Function.comp_def, Dynamics.mulVecCLM_apply] using
      (Dynamics.mulVecCLM (S + N)).continuous.comp_continuousOn hu
  have hy : ContinuousOn y (Set.Icc t₁ t₂) :=
    (hy₁.add hy₂).congr fun τ hτ ↦ by simp only [Pi.add_apply, (hsol τ hτ).2.2, phOutput_def]
  have hintS : IntervalIntegrable (fun τ ↦ y τ ⬝ᵥ u τ) MeasureTheory.volume t₁ t₂ :=
    (Dynamics.continuousOn_dotProduct hy hu).intervalIntegrable_of_Icc ht
  exact phStorageFun_sub_le_integral_supply hsys ht hsol hintW hintS

end PowerBalance

/-! ### 4. Proportional state feedback `u = F *ᵥ x + v` and closed-loop structure -/

section ClosedLoopMatrices

variable {n m : Type*} [Fintype m]

/-- Closed-loop interconnection matrix `J + (1 / 2) • ((G - P) * F - Fᵀ * (G - P)ᵀ)` under
proportional state feedback `u = F *ᵥ x + v`. -/
noncomputable def closedLoopJ (J : Matrix n n ℝ) (G P : Matrix n m ℝ) (F : Matrix m n ℝ) :
    Matrix n n ℝ :=
  J + (1 / 2 : ℝ) • ((G - P) * F - Fᵀ * (G - P)ᵀ)
/-- Definitional expansion of `closedLoopJ`. -/
theorem closedLoopJ_def (J : Matrix n n ℝ) (G P : Matrix n m ℝ) (F : Matrix m n ℝ) :
    closedLoopJ J G P F = J + (1 / 2 : ℝ) • ((G - P) * F - Fᵀ * (G - P)ᵀ) := by rfl
@[simp, grind =] theorem closedLoopJ_apply (J : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (F : Matrix m n ℝ) (i j : n) :
    closedLoopJ J G P F i j =
      J i j + (1 / 2 : ℝ) * (((G - P) * F) i j - (Fᵀ * (G - P)ᵀ) i j) := by rfl
@[simp] theorem closedLoopJ_zero (J : Matrix n n ℝ) (G P : Matrix n m ℝ) :
    closedLoopJ J G P 0 = J := by simp [closedLoopJ_def]

/-- Closed-loop state dissipation matrix `R - (1 / 2) • ((G - P) * F + Fᵀ * (G - P)ᵀ)` under
proportional state feedback `u = F *ᵥ x + v`. -/
noncomputable def closedLoopR (R : Matrix n n ℝ) (G P : Matrix n m ℝ) (F : Matrix m n ℝ) :
    Matrix n n ℝ :=
  R - (1 / 2 : ℝ) • ((G - P) * F + Fᵀ * (G - P)ᵀ)
/-- Definitional expansion of `closedLoopR`. -/
theorem closedLoopR_def (R : Matrix n n ℝ) (G P : Matrix n m ℝ) (F : Matrix m n ℝ) :
    closedLoopR R G P F = R - (1 / 2 : ℝ) • ((G - P) * F + Fᵀ * (G - P)ᵀ) := by rfl
@[simp, grind =] theorem closedLoopR_apply (R : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (F : Matrix m n ℝ) (i j : n) :
    closedLoopR R G P F i j =
      R i j - (1 / 2 : ℝ) * (((G - P) * F) i j + (Fᵀ * (G - P)ᵀ) i j) := by rfl
@[simp] theorem closedLoopR_zero (R : Matrix n n ℝ) (G P : Matrix n m ℝ) :
    closedLoopR R G P 0 = R := by simp [closedLoopR_def]

/-- Closed-loop input-port matrix `G + (1 / 2) • (Fᵀ * (S + N)ᵀ)` under proportional state feedback
`u = F *ᵥ x + v`. -/
noncomputable def closedLoopG (G : Matrix n m ℝ) (S N : Matrix m m ℝ) (F : Matrix m n ℝ) :
    Matrix n m ℝ :=
  G + (1 / 2 : ℝ) • (Fᵀ * (S + N)ᵀ)
/-- Definitional expansion of `closedLoopG`. -/
theorem closedLoopG_def (G : Matrix n m ℝ) (S N : Matrix m m ℝ) (F : Matrix m n ℝ) :
    closedLoopG G S N F = G + (1 / 2 : ℝ) • (Fᵀ * (S + N)ᵀ) := by rfl
@[simp, grind =] theorem closedLoopG_apply (G : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (F : Matrix m n ℝ) (i : n) (j : m) :
    closedLoopG G S N F i j = G i j + (1 / 2 : ℝ) * (Fᵀ * (S + N)ᵀ) i j := by rfl
@[simp] theorem closedLoopG_zero (G : Matrix n m ℝ) (S N : Matrix m m ℝ) :
    closedLoopG G S N 0 = G := by simp [closedLoopG_def]

/-- Closed-loop off-diagonal dissipation matrix `P + (1 / 2) • (Fᵀ * (S + N)ᵀ)` under proportional
state feedback `u = F *ᵥ x + v`. -/
noncomputable def closedLoopP (P : Matrix n m ℝ) (S N : Matrix m m ℝ) (F : Matrix m n ℝ) :
    Matrix n m ℝ :=
  P + (1 / 2 : ℝ) • (Fᵀ * (S + N)ᵀ)
/-- Definitional expansion of `closedLoopP`. -/
theorem closedLoopP_def (P : Matrix n m ℝ) (S N : Matrix m m ℝ) (F : Matrix m n ℝ) :
    closedLoopP P S N F = P + (1 / 2 : ℝ) • (Fᵀ * (S + N)ᵀ) := by rfl
@[simp, grind =] theorem closedLoopP_apply (P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (F : Matrix m n ℝ) (i : n) (j : m) :
    closedLoopP P S N F i j = P i j + (1 / 2 : ℝ) * (Fᵀ * (S + N)ᵀ) i j := by rfl
@[simp] theorem closedLoopP_zero (P : Matrix n m ℝ) (S N : Matrix m m ℝ) :
    closedLoopP P S N 0 = P := by simp [closedLoopP_def]

/-- Closed-loop block dissipation matrix
`phDissipationMatrix (closedLoopR R G P F) (closedLoopP P S N F) S`. -/
noncomputable def closedLoopW (R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (F : Matrix m n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  phDissipationMatrix (closedLoopR R G P F) (closedLoopP P S N F) S
/-- Definitional expansion of `closedLoopW`. -/
theorem closedLoopW_def (R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (F : Matrix m n ℝ) :
    closedLoopW R G P S N F =
      phDissipationMatrix (closedLoopR R G P F) (closedLoopP P S N F) S := by rfl
@[simp, grind =] theorem closedLoopW_apply_inl_inl (R : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (S N : Matrix m m ℝ) (F : Matrix m n ℝ) (i j : n) :
    closedLoopW R G P S N F (Sum.inl i) (Sum.inl j) = closedLoopR R G P F i j := by rfl
@[simp, grind =] theorem closedLoopW_apply_inl_inr (R : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (S N : Matrix m m ℝ) (F : Matrix m n ℝ) (i : n) (j : m) :
    closedLoopW R G P S N F (Sum.inl i) (Sum.inr j) = closedLoopP P S N F i j := by rfl
@[simp, grind =] theorem closedLoopW_apply_inr_inl (R : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (S N : Matrix m m ℝ) (F : Matrix m n ℝ) (i : m) (j : n) :
    closedLoopW R G P S N F (Sum.inr i) (Sum.inl j) = closedLoopP P S N F j i := by rfl
@[simp, grind =] theorem closedLoopW_apply_inr_inr (R : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (S N : Matrix m m ℝ) (F : Matrix m n ℝ) (i j : m) :
    closedLoopW R G P S N F (Sum.inr i) (Sum.inr j) = S i j := by rfl
@[simp] theorem closedLoopW_zero (R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) :
    closedLoopW R G P S N 0 = phDissipationMatrix R P S := by
  rw [closedLoopW_def, closedLoopR_zero, closedLoopP_zero]

/-- `closedLoopJ J G P F` is skew-symmetric if and only if `J` is skew-symmetric. -/
@[simp] theorem transpose_closedLoopJ_eq_neg_iff {J : Matrix n n ℝ} {G P : Matrix n m ℝ}
    {F : Matrix m n ℝ} :
    (closedLoopJ J G P F)ᵀ = -closedLoopJ J G P F ↔ Jᵀ = -J := by
  have hskew : (((G - P) * F - Fᵀ * (G - P)ᵀ))ᵀ = -((G - P) * F - Fᵀ * (G - P)ᵀ) := by
    rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      neg_sub]
  rw [closedLoopJ_def, transpose_add, transpose_smul, hskew, smul_neg, neg_add]
  exact ⟨fun h ↦ by simpa using congrArg (· + (1 / 2 : ℝ) • ((G - P) * F - Fᵀ * (G - P)ᵀ)) h,
    fun hJ ↦ by rw [hJ]⟩

/-- Skew-symmetry preservation `Jᵀ = -J → (closedLoopJ J G P F)ᵀ = -closedLoopJ J G P F`. -/
theorem transpose_closedLoopJ_eq_neg {J : Matrix n n ℝ} (hJ : Jᵀ = -J) (G P : Matrix n m ℝ)
    (F : Matrix m n ℝ) :
    (closedLoopJ J G P F)ᵀ = -closedLoopJ J G P F :=
  transpose_closedLoopJ_eq_neg_iff.mpr hJ

/-- `closedLoopR R G P F` is symmetric if and only if `R` is symmetric. -/
@[simp] theorem transpose_closedLoopR_eq_self_iff {R : Matrix n n ℝ} {G P : Matrix n m ℝ}
    {F : Matrix m n ℝ} :
    (closedLoopR R G P F)ᵀ = closedLoopR R G P F ↔ Rᵀ = R := by
  have hsym : (((G - P) * F + Fᵀ * (G - P)ᵀ))ᵀ = (G - P) * F + Fᵀ * (G - P)ᵀ := by
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      add_comm]
  rw [closedLoopR_def, transpose_sub, transpose_smul, hsym]
  exact ⟨fun h ↦ by simpa using congrArg (· + (1 / 2 : ℝ) • ((G - P) * F + Fᵀ * (G - P)ᵀ)) h,
    fun hR ↦ by rw [hR]⟩

/-- Transpose formula `(closedLoopP P S N F)ᵀ = Pᵀ + (1 / 2) • ((S + N) * F)`. -/
theorem transpose_closedLoopP (P : Matrix n m ℝ) (S N : Matrix m m ℝ) (F : Matrix m n ℝ) :
    (closedLoopP P S N F)ᵀ = Pᵀ + (1 / 2 : ℝ) • ((S + N) * F) := by
  rw [closedLoopP_def, transpose_add, transpose_smul, transpose_mul, transpose_transpose,
    transpose_transpose]

/-- Transpose formula `(closedLoopG G S N F)ᵀ = Gᵀ + (1 / 2) • ((S + N) * F)`. -/
theorem transpose_closedLoopG (G : Matrix n m ℝ) (S N : Matrix m m ℝ) (F : Matrix m n ℝ) :
    (closedLoopG G S N F)ᵀ = Gᵀ + (1 / 2 : ℝ) • ((S + N) * F) := by
  rw [closedLoopG_def, transpose_add, transpose_smul, transpose_mul, transpose_transpose,
    transpose_transpose]

/-- Closed-loop state matrix identity:
`closedLoopJ J G P F - closedLoopR R G P F = J - R + (G - P) * F`. -/
theorem closedLoopJ_sub_closedLoopR (J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (F : Matrix m n ℝ) :
    closedLoopJ J G P F - closedLoopR R G P F = J - R + (G - P) * F := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, closedLoopJ_apply, closedLoopR_apply]
  ring

/-- Closed-loop input matrix identity:
`closedLoopG G S N F - closedLoopP P S N F = G - P`. -/
theorem closedLoopG_sub_closedLoopP (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) (F : Matrix m n ℝ) :
    closedLoopG G S N F - closedLoopP P S N F = G - P := by
  ext i j; simp only [Matrix.sub_apply, closedLoopG_apply, closedLoopP_apply]; ring

/-- Closed-loop output matrix identity:
`(closedLoopG G S N F + closedLoopP P S N F)ᵀ = (G + P)ᵀ + (S + N) * F`. -/
theorem transpose_closedLoopG_add_closedLoopP (G P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (F : Matrix m n ℝ) :
    (closedLoopG G S N F + closedLoopP P S N F)ᵀ = (G + P)ᵀ + (S + N) * F := by
  rw [transpose_add, transpose_closedLoopG, transpose_closedLoopP, transpose_add]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

end ClosedLoopMatrices

/-- Strict passivity of the closed-loop system under state feedback `F`, defined by positive
definiteness `(closedLoopW R G P S N F).PosDef` of the closed-loop dissipation matrix. -/
def IsClosedLoopStrictlyPassive {n m : Type*} [Fintype m]
    (R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) (F : Matrix m n ℝ) : Prop :=
  (closedLoopW R G P S N F).PosDef

section ClosedLoopSystem

variable {n m : Type*} [Fintype m]

/-- Predicate that state feedback `F` preserves the port-Hamiltonian descriptor structure on the
closed-loop system. -/
def IsClosedLoopPH (E J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (F : Matrix m n ℝ) : Prop :=
  IsPHDescriptorSystem E (closedLoopJ J G P F) (closedLoopR R G P F)
    (closedLoopG G S N F) (closedLoopP P S N F) S N
/-- Definitional expansion of `IsClosedLoopPH`. -/
theorem isClosedLoopPH_def (E J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (F : Matrix m n ℝ) :
    IsClosedLoopPH E J R G P S N F ↔
      IsPHDescriptorSystem E (closedLoopJ J G P F) (closedLoopR R G P F)
        (closedLoopG G S N F) (closedLoopP P S N F) S N := Iff.rfl
@[simp, grind =] theorem isClosedLoopPH_iff {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ}
    {S N : Matrix m m ℝ} {F : Matrix m n ℝ} :
    IsClosedLoopPH E J R G P S N F ↔
      IsPHDescriptorSystem E (closedLoopJ J G P F) (closedLoopR R G P F)
        (closedLoopG G S N F) (closedLoopP P S N F) S N := Iff.rfl

/-- Definitional expansion of `IsClosedLoopStrictlyPassive`. -/
theorem isClosedLoopStrictlyPassive_def (R : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (S N : Matrix m m ℝ) (F : Matrix m n ℝ) :
    IsClosedLoopStrictlyPassive R G P S N F ↔ (closedLoopW R G P S N F).PosDef := Iff.rfl
@[simp, grind =] theorem isClosedLoopStrictlyPassive_iff {R : Matrix n n ℝ} {G P : Matrix n m ℝ}
    {S N : Matrix m m ℝ} {F : Matrix m n ℝ} :
    IsClosedLoopStrictlyPassive R G P S N F ↔ (closedLoopW R G P S N F).PosDef := Iff.rfl

section SolutionsAndW

variable [Fintype n]

/-- Closed-loop state right-hand side equals the open-loop right-hand side evaluated at
`u = F *ᵥ x + v`. -/
theorem phStateRHS_closedLoop (J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (F : Matrix m n ℝ) (x : n → ℝ) (v : m → ℝ) :
    phStateRHS (closedLoopJ J G P F) (closedLoopR R G P F)
      (closedLoopG G S N F) (closedLoopP P S N F) x v =
      phStateRHS J R G P x (F *ᵥ x + v) := by
  rw [phStateRHS_def, phStateRHS_def, closedLoopJ_sub_closedLoopR, closedLoopG_sub_closedLoopP,
    add_mulVec, mulVec_add, ← mulVec_mulVec, add_assoc]

/-- Closed-loop output equals the open-loop output evaluated at `u = F *ᵥ x + v`. -/
theorem phOutput_closedLoop (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) (F : Matrix m n ℝ)
    (x : n → ℝ) (v : m → ℝ) :
    phOutput (closedLoopG G S N F) (closedLoopP P S N F) S N x v =
      phOutput G P S N x (F *ᵥ x + v) := by
  rw [phOutput_def, phOutput_def, transpose_closedLoopG_add_closedLoopP, add_mulVec, mulVec_add,
    ← mulVec_mulVec, add_assoc]

/-- Equivalence between closed-loop solutions with new input `v` and open-loop solutions under the
state feedback law `u τ = F *ᵥ x τ + v τ` at time `t`. -/
theorem isPHDescriptorSolutionAt_closedLoop_iff (E J R : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (S N : Matrix m m ℝ) (F : Matrix m n ℝ) (x : ℝ → n → ℝ) (v y : ℝ → m → ℝ) (t : ℝ) :
    IsPHDescriptorSolutionAt E (closedLoopJ J G P F) (closedLoopR R G P F)
        (closedLoopG G S N F) (closedLoopP P S N F) S N x v y t ↔
      IsPHDescriptorSolutionAt E J R G P S N x (fun τ ↦ F *ᵥ x τ + v τ) y t := by
  simp only [isPHDescriptorSolutionAt_iff, phStateRHS_closedLoop, phOutput_closedLoop]

/-- Pointwise closed-loop solution equivalence when `u t = F *ᵥ x t + v t`. -/
theorem isPHDescriptorSolutionAt_closedLoop_iff_of_eq (E J R : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (S N : Matrix m m ℝ) (F : Matrix m n ℝ) {x : ℝ → n → ℝ} {u v y : ℝ → m → ℝ} {t : ℝ}
    (hu : u t = F *ᵥ x t + v t) :
    IsPHDescriptorSolutionAt E (closedLoopJ J G P F) (closedLoopR R G P F)
        (closedLoopG G S N F) (closedLoopP P S N F) S N x v y t ↔
      IsPHDescriptorSolutionAt E J R G P S N x u y t := by
  rw [isPHDescriptorSolutionAt_closedLoop_iff]
  simp only [isPHDescriptorSolutionAt_iff, ← hu]

/-- Equivalence between closed-loop solutions with input `v` on `s` and open-loop solutions under
`u τ = F *ᵥ x τ + v τ` on `s`. -/
theorem isPHDescriptorSolutionOn_closedLoop_iff (E J R : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (S N : Matrix m m ℝ) (F : Matrix m n ℝ) (x : ℝ → n → ℝ) (v y : ℝ → m → ℝ) (s : Set ℝ) :
    IsPHDescriptorSolutionOn E (closedLoopJ J G P F) (closedLoopR R G P F)
        (closedLoopG G S N F) (closedLoopP P S N F) S N x v y s ↔
      IsPHDescriptorSolutionOn E J R G P S N x (fun τ ↦ F *ᵥ x τ + v τ) y s := by
  simp only [isPHDescriptorSolutionOn_iff, isPHDescriptorSolutionAt_closedLoop_iff]

end SolutionsAndW

/-- For an open-loop port-Hamiltonian descriptor system, the closed-loop system under feedback `F`
is port-Hamiltonian if and only if the closed-loop dissipation matrix `closedLoopW R G P S N F` is
positive semidefinite. -/
theorem isClosedLoopPH_iff_posSemidef_closedLoopW {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ}
    {S N : Matrix m m ℝ} (hsys : IsPHDescriptorSystem E J R G P S N) (F : Matrix m n ℝ) :
    IsClosedLoopPH E J R G P S N F ↔ (closedLoopW R G P S N F).PosSemidef := by
  rw [isClosedLoopPH_iff, isPHDescriptorSystem_iff_blocks, transpose_closedLoopJ_eq_neg_iff,
    ← closedLoopW_def]
  exact ⟨fun h ↦ h.2.2.2, fun hW ↦ ⟨hsys.posSemidef_E, hsys.skewSymm_J, hsys.skewSymm_N, hW⟩⟩

/-- Strict passivity of the closed-loop dissipation matrix implies positive semidefiniteness of
`closedLoopW R G P S N F`. -/
theorem IsClosedLoopStrictlyPassive.posSemidef_closedLoopW {R : Matrix n n ℝ}
    {G P : Matrix n m ℝ} {S N : Matrix m m ℝ} {F : Matrix m n ℝ}
    (h : IsClosedLoopStrictlyPassive R G P S N F) : (closedLoopW R G P S N F).PosSemidef :=
  h.posSemidef

/-- Strict passivity of the closed-loop dissipation matrix together with `E.PosSemidef`, `Jᵀ = -J`,
and `Nᵀ = -N` yields `IsClosedLoopPH E J R G P S N F`. -/
theorem IsClosedLoopStrictlyPassive.isClosedLoopPH {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ}
    {S N : Matrix m m ℝ} {F : Matrix m n ℝ} (h : IsClosedLoopStrictlyPassive R G P S N F)
    (hE : E.PosSemidef) (hJ : Jᵀ = -J) (hN : Nᵀ = -N) :
    IsClosedLoopPH E J R G P S N F := by
  rw [isClosedLoopPH_iff, isPHDescriptorSystem_iff_blocks, transpose_closedLoopJ_eq_neg_iff,
    ← closedLoopW_def]
  exact ⟨hE, hJ, hN, h.posSemidef⟩

/-- Strict passivity of the closed-loop system implies positive definiteness of the closed-loop
state dissipation block `closedLoopR R G P F`. -/
theorem IsClosedLoopStrictlyPassive.posDef_closedLoopR [Finite n] {R : Matrix n n ℝ}
    {G P : Matrix n m ℝ} {S N : Matrix m m ℝ} {F : Matrix m n ℝ}
    (h : IsClosedLoopStrictlyPassive R G P S N F) :
    (closedLoopR R G P F).PosDef :=
  posDef_left_of_posDef_phDissipationMatrix h

/-- Strict passivity of the closed-loop system implies positive definiteness of the feedthrough
dissipation block `S`. -/
theorem IsClosedLoopStrictlyPassive.posDef_S [Finite n] {R : Matrix n n ℝ} {G P : Matrix n m ℝ}
    {S N : Matrix m m ℝ} {F : Matrix m n ℝ} (h : IsClosedLoopStrictlyPassive R G P S N F) :
    S.PosDef :=
  posDef_right_of_posDef_phDissipationMatrix h

end ClosedLoopSystem

/-! ### 5. Feedthrough `S + N` kernel, Moore–Penrose projectors, and necessity decomposition -/

section PinvHelpers

private lemma ker_mul_pinv_eq_ker_transpose {p q : Type*} [Fintype p] [Fintype q]
    (D : Matrix p q ℝ) :
    LinearMap.ker (D * D.pinv).mulVecLin = LinearMap.ker Dᵀ.mulVecLin := by
  have hsym : (D * D.pinv)ᵀ = D * D.pinv := transpose_eq_of_isHermitian (isHermitian_mul_pinv D)
  ext u
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · have hDT : Dᵀ = Dᵀ * (D * D.pinv) := by
      calc Dᵀ = (D * D.pinv * D)ᵀ := by rw [mul_pinv_mul_self]
        _ = Dᵀ * (D * D.pinv)ᵀ := transpose_mul (D * D.pinv) D
        _ = Dᵀ * (D * D.pinv) := by rw [hsym]
    rw [hDT, ← mulVec_mulVec, hu, mulVec_zero]
  · rw [← hsym, transpose_mul, ← mulVec_mulVec, hu, mulVec_zero]

private lemma ker_pinv_mul_eq_ker {p q : Type*} [Fintype p] [Fintype q]
    (D : Matrix p q ℝ) :
    LinearMap.ker (D.pinv * D).mulVecLin = LinearMap.ker D.mulVecLin := by
  ext u
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun hu ↦ ?_, fun hu ↦ by rw [← mulVec_mulVec, hu, mulVec_zero]⟩
  calc D *ᵥ u = (D * D.pinv * D) *ᵥ u := by rw [mul_pinv_mul_self]
    _ = D *ᵥ ((D.pinv * D) *ᵥ u) := by rw [Matrix.mul_assoc, ← mulVec_mulVec]
    _ = 0 := by rw [hu, mulVec_zero]

private lemma mul_pinv_mul_eq_self_of_ker_le {k m q : Type*} [Fintype m] [Fintype q]
    {M : Matrix k m ℝ} {D : Matrix q m ℝ}
    (hker : LinearMap.ker D.mulVecLin ≤ LinearMap.ker M.mulVecLin) :
    M * D.pinv * D = M := by
  refine matrix_eq_of_mulVec_eq fun u ↦ ?_
  have hw : u - (D.pinv * D) *ᵥ u ∈ LinearMap.ker D.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
      mul_pinv_mul_self, sub_self]
  have hMw : M *ᵥ (u - (D.pinv * D) *ᵥ u) = 0 := hker hw
  rw [mulVec_sub, sub_eq_zero] at hMw
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← hMw]

end PinvHelpers

section FeedthroughSquare

variable {m : Type*} [Fintype m]

/-- Fredholm range characterization for a symmetric real matrix `S`: a vector `z` lies in
`LinearMap.range S.mulVecLin` if and only if `u ⬝ᵥ z = 0` for every `u` with `S *ᵥ u = 0`. -/
theorem mem_range_mulVecLin_iff_of_transpose_eq {S : Matrix m m ℝ} (hS : Sᵀ = S) (z : m → ℝ) :
    z ∈ LinearMap.range S.mulVecLin ↔ ∀ u : m → ℝ, S *ᵥ u = 0 → u ⬝ᵥ z = 0 := by
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨y, rfl⟩ u hu
    calc u ⬝ᵥ S *ᵥ y = (Sᵀ *ᵥ u) ⬝ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = 0 := by rw [hS, hu, zero_dotProduct]
  · let P : Matrix m m ℝ := S * S.pinv
    have hPsym : Pᵀ = P := transpose_eq_of_isHermitian (isHermitian_mul_pinv S)
    have hSP : S * P = S := by
      calc S * P = Sᵀ * Pᵀ := by rw [hS, hPsym]
        _ = (P * S)ᵀ := (transpose_mul P S).symm
        _ = Sᵀ := by rw [show P * S = S * S.pinv * S from rfl, mul_pinv_mul_self]
        _ = S := hS
    let r : m → ℝ := z - P *ᵥ z
    have hSr : S *ᵥ r = 0 := by rw [mulVec_sub, mulVec_mulVec, hSP, sub_self]
    have hrz : r ⬝ᵥ z = 0 := hz r hSr
    have hrPz : r ⬝ᵥ P *ᵥ z = 0 := by
      calc r ⬝ᵥ P *ᵥ z = (Pᵀ *ᵥ r) ⬝ᵥ z := by rw [dotProduct_mulVec, ← mulVec_transpose]
        _ = ((S.pinvᵀ * Sᵀ) *ᵥ r) ⬝ᵥ z := by rw [transpose_mul]
        _ = (S.pinvᵀ *ᵥ (S *ᵥ r)) ⬝ᵥ z := by rw [hS, ← mulVec_mulVec]
        _ = 0 := by rw [hSr, mulVec_zero, zero_dotProduct]
    have hrr : r ⬝ᵥ r = 0 := by
      rw [show r ⬝ᵥ r = r ⬝ᵥ (z - P *ᵥ z) from rfl, dotProduct_sub, hrz, hrPz, sub_self]
    have hr0 : r = 0 := eq_zero_of_dotProduct_self_eq_zero hrr
    refine ⟨S.pinv *ᵥ z, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec]
    exact (sub_eq_zero.mp hr0).symm

/-- For positive semidefinite `S` and skew-symmetric `N`, the right nullspace of `S + N` is the
intersection of the right nullspaces of `S` and `N`. -/
theorem ker_add_eq_inf_of_posSemidef_skewSymm {S N : Matrix m m ℝ}
    (hS : S.PosSemidef) (hN : Nᵀ = -N) :
    LinearMap.ker (S + N).mulVecLin = LinearMap.ker S.mulVecLin ⊓ LinearMap.ker N.mulVecLin := by
  ext u
  simp only [LinearMap.mem_ker, Submodule.mem_inf, mulVecLin_apply]
  refine ⟨fun hu ↦ ?_, fun ⟨hSu, hNu⟩ ↦ by rw [add_mulVec, hSu, hNu, add_zero]⟩
  have hquad : u ⬝ᵥ (S + N) *ᵥ u = 0 := by rw [hu, dotProduct_zero]
  rw [add_mulVec, dotProduct_add, dotProduct_mulVec_skewSymm hN, add_zero] at hquad
  have hSu : S *ᵥ u = 0 := (posSemidef_mulVec_eq_zero_iff hS u).mpr hquad
  rw [add_mulVec, hSu, zero_add] at hu
  exact ⟨hSu, hu⟩

/-- For positive semidefinite `S` and skew-symmetric `N`, `(S + N)ᵀ` and `S + N` have the exact
same right nullspace. -/
theorem ker_transpose_add_eq_ker_add_of_posSemidef_skewSymm {S N : Matrix m m ℝ}
    (hS : S.PosSemidef) (hN : Nᵀ = -N) :
    LinearMap.ker (S + N)ᵀ.mulVecLin = LinearMap.ker (S + N).mulVecLin := by
  have hSsym : Sᵀ = S := transpose_eq_of_isHermitian hS.isHermitian
  have hnegN : (-N)ᵀ = -(-N) := by rw [transpose_neg, hN]
  have htrans : (S + N)ᵀ = S + (-N) := by rw [transpose_add, hSsym, hN]
  have hker_neg : LinearMap.ker (-N).mulVecLin = LinearMap.ker N.mulVecLin := by
    ext u; simp only [LinearMap.mem_ker, mulVecLin_apply, neg_mulVec, neg_eq_zero]
  rw [htrans, ker_add_eq_inf_of_posSemidef_skewSymm hS hnegN, hker_neg,
    ker_add_eq_inf_of_posSemidef_skewSymm hS hN]

/-- Range and row-space Moore–Penrose projectors of `S + N` coincide whenever `S` is positive
semidefinite and `N` is skew-symmetric: `(S + N) * (S + N).pinv = (S + N).pinv * (S + N)`. -/
theorem mul_pinv_eq_pinv_mul_of_posSemidef_skewSymm {S N : Matrix m m ℝ}
    (hS : S.PosSemidef) (hN : Nᵀ = -N) :
    (S + N) * (S + N).pinv = (S + N).pinv * (S + N) := by
  let D : Matrix m m ℝ := S + N
  let P₁ : Matrix m m ℝ := D * D.pinv
  let P₂ : Matrix m m ℝ := D.pinv * D
  have hP₁sym : P₁ᵀ = P₁ := transpose_eq_of_isHermitian (isHermitian_mul_pinv D)
  have hP₂sym : P₂ᵀ = P₂ := transpose_eq_of_isHermitian (isHermitian_pinv_mul D)
  have hker : LinearMap.ker P₁.mulVecLin = LinearMap.ker P₂.mulVecLin := by
    rw [ker_mul_pinv_eq_ker_transpose, ker_pinv_mul_eq_ker,
      ker_transpose_add_eq_ker_add_of_posSemidef_skewSymm hS hN]
  have h12 : P₁ * P₂ = P₁ := by
    change P₁ * (D.pinv * D) = P₁
    rw [← Matrix.mul_assoc]
    exact mul_pinv_mul_eq_self_of_ker_le (by rw [← ker_pinv_mul_eq_ker, ← hker])
  have h21 : P₂ * P₁ = P₂ := by
    refine matrix_eq_of_mulVec_eq fun u ↦ ?_
    have hP₁_idem : P₁ * P₁ = P₁ := by
      change (D * D.pinv) * (D * D.pinv) = D * D.pinv
      rw [← Matrix.mul_assoc, mul_pinv_mul_self]
    have hw : u - P₁ *ᵥ u ∈ LinearMap.ker P₁.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, hP₁_idem, sub_self]
    have hP₂w : P₂ *ᵥ (u - P₁ *ᵥ u) = 0 := by rw [hker] at hw; exact hw
    rw [mulVec_sub, sub_eq_zero] at hP₂w
    rw [← mulVec_mulVec, ← hP₂w]
  calc P₁ = P₁ᵀ := hP₁sym.symm
    _ = (P₁ * P₂)ᵀ := by rw [h12]
    _ = P₂ᵀ * P₁ᵀ := transpose_mul P₁ P₂
    _ = P₂ * P₁ := by rw [hP₁sym, hP₂sym]
    _ = P₂ := h21

/-- Right absorption of `S` by `(S + N).pinv * (S + N)`: if `S` is positive semidefinite and `N` is
skew-symmetric, then `S * (S + N).pinv * (S + N) = S`. -/
theorem self_mul_pinv_mul_of_posSemidef_skewSymm {S N : Matrix m m ℝ}
    (hS : S.PosSemidef) (hN : Nᵀ = -N) :
    S * (S + N).pinv * (S + N) = S := by
  refine mul_pinv_mul_eq_self_of_ker_le ?_
  rw [ker_add_eq_inf_of_posSemidef_skewSymm hS hN]
  exact inf_le_left

/-- Left absorption of `S` by `(S + N) * (S + N).pinv`: if `S` is positive semidefinite and `N` is
skew-symmetric, then `(S + N) * (S + N).pinv * S = S`. -/
theorem mul_pinv_mul_self_of_posSemidef_skewSymm {S N : Matrix m m ℝ}
    (hS : S.PosSemidef) (hN : Nᵀ = -N) :
    (S + N) * (S + N).pinv * S = S := by
  have hSsym : Sᵀ = S := transpose_eq_of_isHermitian hS.isHermitian
  have hPsym : ((S + N).pinv * (S + N))ᵀ = (S + N).pinv * (S + N) :=
    transpose_eq_of_isHermitian (isHermitian_pinv_mul (S + N))
  calc (S + N) * (S + N).pinv * S
      = ((S + N).pinv * (S + N))ᵀ * Sᵀ := by
          rw [mul_pinv_eq_pinv_mul_of_posSemidef_skewSymm hS hN, hPsym, hSsym]
    _ = (S * ((S + N).pinv * (S + N)))ᵀ := (transpose_mul S _).symm
    _ = (S * (S + N).pinv * (S + N))ᵀ := by rw [Matrix.mul_assoc]
    _ = Sᵀ := by rw [self_mul_pinv_mul_of_posSemidef_skewSymm hS hN]
    _ = S := hSsym

end FeedthroughSquare

section FeedthroughUnits

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- If `S` is positive definite and `N` is skew-symmetric, then `S + N` is nonsingular
(`IsUnit`). -/
theorem isUnit_add_of_posDef_skewSymm {S N : Matrix m m ℝ} (hS : S.PosDef) (hN : Nᵀ = -N) :
    IsUnit (S + N) := by
  rw [← mulVec_injective_iff_isUnit]
  change Function.Injective (S + N).mulVecLin
  rw [← LinearMap.ker_eq_bot, ker_add_eq_inf_of_posSemidef_skewSymm hS.posSemidef hN, eq_bot_iff]
  intro u hu
  rw [Submodule.mem_bot]
  by_contra hne
  have hpos := hS.dotProduct_mulVec_pos hne
  simp only [star_trivial] at hpos
  have hSu : S *ᵥ u = 0 := hu.1
  rw [hSu, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- If `S` is positive definite and `N` is skew-symmetric, then `(S + N)ᵀ` is nonsingular
(`IsUnit`). -/
theorem isUnit_transpose_add_of_posDef_skewSymm {S N : Matrix m m ℝ}
    (hS : S.PosDef) (hN : Nᵀ = -N) :
    IsUnit (S + N)ᵀ := by
  rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  exact isUnit_add_of_posDef_skewSymm hS hN

end FeedthroughUnits

section OffDiagAndFeedbackNecessity

/-- Off-diagonal right absorption: if `phDissipationMatrix R P S` is positive semidefinite and `N`
is skew-symmetric, then `P * (S + N).pinv * (S + N) = P`. -/
theorem offDiag_mul_pinv_mul_of_posSemidef {n m : Type*} [Finite n] [Fintype m]
    {R : Matrix n n ℝ} {P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hW : (phDissipationMatrix R P S).PosSemidef) (hN : Nᵀ = -N) :
    P * (S + N).pinv * (S + N) = P := by
  have hS : S.PosSemidef := posSemidef_right_of_posSemidef_phDissipationMatrix hW
  refine mul_pinv_mul_eq_self_of_ker_le ?_
  rw [ker_add_eq_inf_of_posSemidef_skewSymm hS hN]
  intro u hu
  exact offDiag_mulVec_eq_zero_of_posSemidef_phDissipationMatrix hW hu.1

/-- Off-diagonal left absorption: if `phDissipationMatrix R P S` is positive semidefinite and `N`
is skew-symmetric, then `(S + N) * (S + N).pinv * Pᵀ = Pᵀ`. -/
theorem mul_pinv_mul_transpose_offDiag_of_posSemidef {n m : Type*} [Finite n] [Fintype m]
    {R : Matrix n n ℝ} {P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hW : (phDissipationMatrix R P S).PosSemidef) (hN : Nᵀ = -N) :
    (S + N) * (S + N).pinv * Pᵀ = Pᵀ := by
  have hS : S.PosSemidef := posSemidef_right_of_posSemidef_phDissipationMatrix hW
  have hPsym : ((S + N).pinv * (S + N))ᵀ = (S + N).pinv * (S + N) :=
    transpose_eq_of_isHermitian (isHermitian_pinv_mul (S + N))
  calc (S + N) * (S + N).pinv * Pᵀ
      = ((S + N).pinv * (S + N))ᵀ * Pᵀ := by
          rw [mul_pinv_eq_pinv_mul_of_posSemidef_skewSymm hS hN, hPsym]
    _ = (P * ((S + N).pinv * (S + N)))ᵀ := (transpose_mul P _).symm
    _ = (P * (S + N).pinv * (S + N))ᵀ := by rw [Matrix.mul_assoc]
    _ = Pᵀ := by rw [offDiag_mul_pinv_mul_of_posSemidef hW hN]

section FeedbackNecessity

variable {n m : Type*} [Fintype n] [Fintype m]

/-- If `phDissipationMatrix R P S` is positive semidefinite, every column combination `Pᵀ *ᵥ x` lies
in `LinearMap.range S.mulVecLin`. -/
theorem transpose_offDiag_mulVec_mem_range_of_posSemidef {R : Matrix n n ℝ} {P : Matrix n m ℝ}
    {S : Matrix m m ℝ} (hW : (phDissipationMatrix R P S).PosSemidef) (x : n → ℝ) :
    Pᵀ *ᵥ x ∈ LinearMap.range S.mulVecLin := by
  rw [mem_range_mulVecLin_iff_of_transpose_eq
    (transpose_right_of_posSemidef_phDissipationMatrix hW)]
  intro u hu
  have hPu : P *ᵥ u = 0 := offDiag_mulVec_eq_zero_of_posSemidef_phDissipationMatrix hW hu
  calc u ⬝ᵥ Pᵀ *ᵥ x = (P *ᵥ u) ⬝ᵥ x := by
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    _ = 0 := by rw [hPu, zero_dotProduct]

/-- Structure-preservation necessity condition on the feedback matrix `F`: if both the open-loop
system and the closed-loop system under `F` are port-Hamiltonian descriptor systems, then for every
state vector `x`, `((S + N) * F) *ᵥ x` lies in `LinearMap.range S.mulVecLin`. -/
theorem add_mul_feedback_mulVec_mem_range_of_closedLoopPH {E J R : Matrix n n ℝ}
    {G P : Matrix n m ℝ} {S N : Matrix m m ℝ} {F : Matrix m n ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N) (hcl : IsClosedLoopPH E J R G P S N F)
    (x : n → ℝ) :
    ((S + N) * F) *ᵥ x ∈ LinearMap.range S.mulVecLin := by
  rw [mem_range_mulVecLin_iff_of_transpose_eq hsys.transpose_S]
  intro u hu
  have hPu : P *ᵥ u = 0 :=
    offDiag_mulVec_eq_zero_of_posSemidef_phDissipationMatrix hsys.posSemidef_W hu
  have hclPu : closedLoopP P S N F *ᵥ u = 0 :=
    offDiag_mulVec_eq_zero_of_posSemidef_phDissipationMatrix hcl.posSemidef_W hu
  have h1 : u ⬝ᵥ Pᵀ *ᵥ x = 0 := by
    calc u ⬝ᵥ Pᵀ *ᵥ x = (P *ᵥ u) ⬝ᵥ x := by
          rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
      _ = 0 := by rw [hPu, zero_dotProduct]
  have h2 : u ⬝ᵥ (closedLoopP P S N F)ᵀ *ᵥ x = 0 := by
    calc u ⬝ᵥ (closedLoopP P S N F)ᵀ *ᵥ x = (closedLoopP P S N F *ᵥ u) ⬝ᵥ x := by
          rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
      _ = 0 := by rw [hclPu, zero_dotProduct]
  rw [transpose_closedLoopP, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, h1, zero_add] at h2
  linarith

/-- Column-space inclusion for structure-preserving state feedback: if both the open-loop system
and the closed-loop system under `F` are port-Hamiltonian descriptor systems, then the column space
of `(G - P) * F` is contained in the sum of the image of `LinearMap.range S.mulVecLin` under
`(G - P) * (S + N).pinv` and the image of `LinearMap.ker (S + N).mulVecLin` under `G - P`. -/
theorem range_sub_mul_feedback_le_of_closedLoopPH {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ}
    {S N : Matrix m m ℝ} {F : Matrix m n ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N) (hcl : IsClosedLoopPH E J R G P S N F) :
    LinearMap.range ((G - P) * F).mulVecLin ≤
      (LinearMap.range S.mulVecLin).map ((G - P) * (S + N).pinv).mulVecLin ⊔
        (LinearMap.ker (S + N).mulVecLin).map (G - P).mulVecLin := by
  rintro _ ⟨x, rfl⟩
  let u : m → ℝ := ((S + N) * F) *ᵥ x
  let v : m → ℝ := F *ᵥ x - (S + N).pinv *ᵥ u
  have hu : u ∈ LinearMap.range S.mulVecLin :=
    add_mul_feedback_mulVec_mem_range_of_closedLoopPH hsys hcl x
  have hv : v ∈ LinearMap.ker (S + N).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub]
    have hD : (S + N) *ᵥ ((S + N).pinv *ᵥ u) = ((S + N) * F) *ᵥ x := by
      calc (S + N) *ᵥ ((S + N).pinv *ᵥ (((S + N) * F) *ᵥ x))
          = ((S + N) * (S + N).pinv) *ᵥ ((S + N) *ᵥ (F *ᵥ x)) := by
              rw [mulVec_mulVec, ← mulVec_mulVec x (S + N) F]
        _ = ((S + N) * (S + N).pinv * (S + N)) *ᵥ (F *ᵥ x) := by rw [mulVec_mulVec]
        _ = ((S + N) * F) *ᵥ x := by rw [mul_pinv_mul_self, mulVec_mulVec]
    rw [hD, mulVec_mulVec, sub_self]
  have hdecomp : ((G - P) * F).mulVecLin x =
      ((G - P) * (S + N).pinv).mulVecLin u + (G - P).mulVecLin v := by
    simp only [mulVecLin_apply]
    rw [← mulVec_mulVec x (G - P) F, ← mulVec_mulVec u (G - P) (S + N).pinv, ← mulVec_add]
    congr 1
    dsimp only [v]
    abel
  rw [hdecomp]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hu) (Submodule.mem_map_of_mem hv)

/-- Coordinate-free left-nullspace necessity theorem for structure-preserving state feedback: if
the open-loop and closed-loop systems are port-Hamiltonian descriptor systems, and `w : n → ℝ` is
orthogonal to `((G - P) * (S + N).pinv) *ᵥ u` for all `u ∈ LinearMap.range S.mulVecLin` and to
`(G - P) *ᵥ v` for all `v ∈ LinearMap.ker (S + N).mulVecLin`, then `((G - P) * F)ᵀ *ᵥ w = 0`. -/
theorem transpose_sub_mul_feedback_mulVec_eq_zero_of_closedLoopPH {E J R : Matrix n n ℝ}
    {G P : Matrix n m ℝ} {S N : Matrix m m ℝ} {F : Matrix m n ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N) (hcl : IsClosedLoopPH E J R G P S N F)
    (w : n → ℝ)
    (hRange : ∀ u ∈ LinearMap.range S.mulVecLin, w ⬝ᵥ (((G - P) * (S + N).pinv) *ᵥ u) = 0)
    (hKer : ∀ v ∈ LinearMap.ker (S + N).mulVecLin, w ⬝ᵥ ((G - P) *ᵥ v) = 0) :
    ((G - P) * F)ᵀ *ᵥ w = 0 := by
  let z : n → ℝ := ((G - P) * F)ᵀ *ᵥ w
  have horth : ∀ x : n → ℝ, x ⬝ᵥ z = 0 := fun x ↦ by
    have hmem : ((G - P) * F).mulVecLin x ∈
        (LinearMap.range S.mulVecLin).map ((G - P) * (S + N).pinv).mulVecLin ⊔
          (LinearMap.ker (S + N).mulVecLin).map (G - P).mulVecLin :=
      range_sub_mul_feedback_le_of_closedLoopPH hsys hcl ⟨x, rfl⟩
    obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hy₁
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hy₂
    have hw : w ⬝ᵥ (((G - P) * F) *ᵥ x) = 0 := by
      change w ⬝ᵥ ((G - P) * F).mulVecLin x = 0
      rw [← hy, mulVecLin_apply, mulVecLin_apply, dotProduct_add, hRange u hu, hKer v hv, add_zero]
    calc x ⬝ᵥ z = (((G - P) * F) *ᵥ x) ⬝ᵥ w := by
          rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
      _ = w ⬝ᵥ (((G - P) * F) *ᵥ x) := dotProduct_comm _ _
      _ = 0 := hw
  exact eq_zero_of_dotProduct_self_eq_zero (horth z)

end FeedbackNecessity

end OffDiagAndFeedbackNecessity

/-! ### 6. Non-degenerate singular port-Hamiltonian descriptor witness -/

section Witness

/-- Concrete `2 × 2` singular descriptor port-Hamiltonian system (`E.det = 0`, `E ≠ 0`, `J ≠ 0`,
`N ≠ 0`) admitting strictly passive structure-preserving proportional state feedback. -/
theorem exists_singular_phDescriptorSystem_strictlyPassive_fin_two :
    ∃ (E J R G P S N F : Matrix (Fin 2) (Fin 2) ℝ),
      E ≠ 0 ∧ E.det = 0 ∧ J ≠ 0 ∧ N ≠ 0 ∧
        IsPHDescriptorSystem E J R G P S N ∧
        IsClosedLoopStrictlyPassive R G P S N F ∧
        IsClosedLoopPH E J R G P S N F := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P : Matrix (Fin 2) (Fin 2) ℝ := 0
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
  have hE_ne : E ≠ 0 := fun h ↦ by simpa [E] using congrFun (congrFun h 0) 0
  have hE_det : E.det = 0 := by simp [E, det_fin_two]
  have hJ_ne : J ≠ 0 := fun h ↦ by simpa [J] using congrFun (congrFun h 0) 1
  have hE_psd : E.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · refine isHermitian_of_transpose_eq ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [E]
    · have hx : x ⬝ᵥ E *ᵥ x = x 0 * x 0 := by
        simp [E, dotProduct, mulVec, Fin.sum_univ_two]
      rw [star_trivial, hx]
      exact mul_self_nonneg (x 0)
  have hJ_skew : Jᵀ = -J := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hW_pd : (phDissipationMatrix R P S).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
    · refine isHermitian_of_transpose_eq ?_
      rw [transpose_phDissipationMatrix_eq_self_iff]
      exact ⟨transpose_one, transpose_one⟩
    · have hz_decomp : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
      rw [hz_decomp, star_trivial, dotProduct_phDissipationMatrix_mulVec]
      simp only [R, P, S, one_mulVec, zero_mulVec, dotProduct_zero, mul_zero, add_zero]
      rcases Function.ne_iff.mp hz with ⟨i | j, hk⟩
      · have hi : 0 < z (Sum.inl i) * z (Sum.inl i) := mul_self_pos.mpr hk
        have h1 : z (Sum.inl i) * z (Sum.inl i) ≤ (z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl) :=
          Finset.single_le_sum (fun a _ ↦ mul_self_nonneg (z (Sum.inl a))) (Finset.mem_univ i)
        have h2 : 0 ≤ (z ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr) :=
          Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _
        linarith
      · have hj : 0 < z (Sum.inr j) * z (Sum.inr j) := mul_self_pos.mpr hk
        have h1 : 0 ≤ (z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl) :=
          Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _
        have h2 : z (Sum.inr j) * z (Sum.inr j) ≤ (z ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr) :=
          Finset.single_le_sum (fun b _ ↦ mul_self_nonneg (z (Sum.inr b))) (Finset.mem_univ j)
        linarith
  have hsys : IsPHDescriptorSystem E J R G P S N :=
    isPHDescriptorSystem_iff_blocks.mpr ⟨hE_psd, hJ_skew, hJ_skew, hW_pd.posSemidef⟩
  have hsp : IsClosedLoopStrictlyPassive R G P S N 0 := by
    rw [isClosedLoopStrictlyPassive_iff, closedLoopW_zero]
    exact hW_pd
  exact ⟨E, J, R, G, P, S, N, 0, hE_ne, hE_det, hJ_ne, hJ_ne, hsys, hsp,
    hsp.isClosedLoopPH hE_psd hJ_skew hJ_skew⟩

end Witness

end Papers.arxiv_2406_08994
