module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenli Wang, Duo Liu, Gangrong Qu, "Greedy
   randomized block Kaczmarz method for matrix equation AXB=C and its applications in color
   image restoration", arXiv:2408.05444v2, https://arxiv.org/abs/2408.05444. Original paper
   copyright (c) 2024-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Definitions for Block Kaczmarz Methods on $A X B = C$

This module defines the linear matrix equation $A X B = C$, its Moore–Penrose minimum-norm
solution $X_* = A^+ C B^+$, general solution family, single-row block Kaczmarz update step,
and the iterative methods studied in `arXiv:2408.05444v2` (Sections 2–4):
- **ME-RBK**: Randomized block Kaczmarz method (Algorithm 2.1).
- **ME-BK**: Cyclic block Kaczmarz method (Algorithm 3.1).
- **ME-GRBK**: Greedy randomized block Kaczmarz method (Algorithm 4.1).
- **ME-RGRBK**: Relaxed greedy randomized block Kaczmarz method (Algorithm 4.2).
- **ME-MWRBK**: Maximal weighted residual block Kaczmarz method (Algorithm 4.3).

## Main declarations

* `Papers.«arxiv-2408.05444».IsConsistent`, `Papers.«arxiv-2408.05444».leastNormSol`,
  `Papers.«arxiv-2408.05444».generalSol`, `Papers.«arxiv-2408.05444».initProjectedSol`:
  consistency and Moore–Penrose solution formulas for $A X B = C$.
* `Papers.«arxiv-2408.05444».frobCondNumber`, `Papers.«arxiv-2408.05444».rowNormSq`,
  `Papers.«arxiv-2408.05444».rowBlockStep`: Frobenius condition number $\kappa_{F,2}$, squared
  Euclidean row norms, and the single-row block Kaczmarz update.
* `Papers.«arxiv-2408.05444».mebkIter`, `Papers.«arxiv-2408.05444».merbkStepPMF`,
  `Papers.«arxiv-2408.05444».megrbkStepPMF`, `Papers.«arxiv-2408.05444».mergrbkStepPMF`,
  `Papers.«arxiv-2408.05444».IsMemwrbkTrajectory`: definitions of the five iterative schemes.
* `Papers.«arxiv-2408.05444».kaczmarzTrajPMF`, `Papers.«arxiv-2408.05444».kaczmarzTrajApply`,
  `Papers.«arxiv-2408.05444».kaczmarzExpectation`: finite-horizon trajectory distribution and
  expectation operators for randomized row-selection methods.

## Source correspondence

Corresponds to `Greedy_randomized_block_Kaczmarz.tex`,
Sections 1–4 (eqs. (1.1), (2.2), (2.3), (3.1), (4.1)–(4.3), (4.13)–(4.16)).
See `README.md#formalization-notes` for trajectory-measurability and index-offset
clarifications in eqs. (4.3), (4.15), and (4.16).
-/

public section

namespace Papers.arxiv_2408_05444

open scoped Matrix Matrix.Norms.Frobenius Kronecker

noncomputable section

section MatrixSolutions

variable {m p q n : Type*}

/-- Consistency of the linear matrix equation `A * X * B = C` (eq. (1.1)). -/
def IsConsistent [Fintype p] [Fintype q] (A : Matrix m p ℝ) (B : Matrix q n ℝ)
    (C : Matrix m n ℝ) : Prop :=
  ∃ X : Matrix p q ℝ, A * X * B = C

/-- Unfolding of `IsConsistent`. -/
theorem isConsistent_def [Fintype p] [Fintype q] (A : Matrix m p ℝ) (B : Matrix q n ℝ)
    (C : Matrix m n ℝ) :
    IsConsistent A B C ↔ ∃ X : Matrix p q ℝ, A * X * B = C := by
  unfold IsConsistent
  rfl

/-- The unique minimum-Frobenius-norm solution `X_* = A⁺ C B⁺` of `A * X * B = C` (Section 2). -/
def leastNormSol [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ) : Matrix p q ℝ :=
  A.pinv * C * B.pinv

/-- Definitional expansion of `leastNormSol`. -/
theorem leastNormSol_def [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ) :
    leastNormSol A B C = A.pinv * C * B.pinv := by
  unfold leastNormSol
  rfl

/-- General solution parameterization `X_M = A⁺ C B⁺ + Y - A⁺ A Y B B⁺` (eq. (2.2)). -/
def generalSol [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ) (Y : Matrix p q ℝ) :
    Matrix p q ℝ :=
  leastNormSol A B C + Y - A.pinv * A * Y * B * B.pinv

/-- Definitional expansion of `generalSol`. -/
theorem generalSol_def [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ) (Y : Matrix p q ℝ) :
    generalSol A B C Y = leastNormSol A B C + Y - A.pinv * A * Y * B * B.pinv := by
  unfold generalSol
  rfl

/-- The `X₀`-closest solution `X_*⁰ = X_* + X₀ - A⁺ A X₀ B B⁺` (Section 3). -/
def initProjectedSol [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ) (X₀ : Matrix p q ℝ) :
    Matrix p q ℝ :=
  leastNormSol A B C + X₀ - A.pinv * A * X₀ * B * B.pinv

/-- Definitional expansion of `initProjectedSol`. -/
theorem initProjectedSol_def [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ) (X₀ : Matrix p q ℝ) :
    initProjectedSol A B C X₀ = leastNormSol A B C + X₀ - A.pinv * A * X₀ * B * B.pinv := by
  unfold initProjectedSol
  rfl

/-- `initProjectedSol` agrees with `generalSol` at `Y = X₀`. -/
theorem initProjectedSol_eq_generalSol [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ) (X₀ : Matrix p q ℝ) :
    initProjectedSol A B C X₀ = generalSol A B C X₀ := by
  unfold initProjectedSol generalSol
  rfl

/-- Mixed Frobenius–spectral condition number `κ_{F,2}(A) = ‖A‖_F * ‖A⁺‖_2` (Lemma 2.1). -/
def frobCondNumber [Fintype m] [Fintype p] [DecidableEq m] (A : Matrix m p ℝ) : ℝ :=
  ‖A‖ * A.pinv.spectralNorm

/-- Definitional expansion of `frobCondNumber`. -/
theorem frobCondNumber_def [Fintype m] [Fintype p] [DecidableEq m] (A : Matrix m p ℝ) :
    frobCondNumber A = ‖A‖ * A.pinv.spectralNorm := by
  unfold frobCondNumber
  rfl

end MatrixSolutions

section RowStep

variable {m p q n : Type*}

/-- Squared Euclidean norm `‖A_{i,:}‖₂² = ∑ j, (A i j)^2` of row `i` of `A`. -/
def rowNormSq [Fintype p] (A : Matrix m p ℝ) (i : m) : ℝ :=
  ∑ j : p, (A i j) ^ 2

/-- Definitional expansion of `rowNormSq`. -/
theorem rowNormSq_def [Fintype p] (A : Matrix m p ℝ) (i : m) :
    rowNormSq A i = ∑ j : p, (A i j) ^ 2 := by
  unfold rowNormSq
  rfl

/-- `rowNormSq` is always non-negative. -/
theorem rowNormSq_nonneg [Fintype p] (A : Matrix m p ℝ) (i : m) : 0 ≤ rowNormSq A i := by
  rw [rowNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `rowNormSq A i = 0` iff row `i` of `A` is zero. -/
@[simp]
theorem rowNormSq_eq_zero_iff [Fintype p] (A : Matrix m p ℝ) (i : m) :
    rowNormSq A i = 0 ↔ A i = 0 := by
  rw [rowNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

/-- Strictly positive row norm squared iff row `i` is nonzero. -/
theorem rowNormSq_pos_iff [Fintype p] (A : Matrix m p ℝ) (i : m) : 0 < rowNormSq A i ↔ A i ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  constructor
  · intro h
    exact (rowNormSq_eq_zero_iff A i).not.mp h.2
  · intro h
    exact ⟨rowNormSq_nonneg A i, (rowNormSq_eq_zero_iff A i).not.mpr h⟩

/-- The sum of `rowNormSq A i` over all rows equals `‖A‖ ^ 2`. -/
theorem sum_rowNormSq_eq_frobenius_norm_sq [Fintype m] [Fintype p] (A : Matrix m p ℝ) :
    ∑ i : m, rowNormSq A i = ‖A‖ ^ 2 := by
  simp only [rowNormSq_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp

/-- Single-row block Kaczmarz update step for `A * X * B = C`:
`X + (α / ‖A_{i,:}‖₂²) * A_{i,:}ᵀ * (C_{i,:} - A_{i,:} * X * B) * Bᵀ`. -/
def rowBlockStep [Fintype p] [Fintype q] [Fintype n] (A : Matrix m p ℝ) (B : Matrix q n ℝ)
    (C : Matrix m n ℝ) (α : ℝ) (i : m) (X : Matrix p q ℝ) : Matrix p q ℝ :=
  X + (α / rowNormSq A i) • (Matrix.vecMulVec (A i) ((C - A * X * B) i) * Bᵀ)

/-- Definitional expansion of `rowBlockStep`. -/
theorem rowBlockStep_def [Fintype p] [Fintype q] [Fintype n] (A : Matrix m p ℝ) (B : Matrix q n ℝ)
    (C : Matrix m n ℝ) (α : ℝ) (i : m) (X : Matrix p q ℝ) :
    rowBlockStep A B C α i X =
      X + (α / rowNormSq A i) • (Matrix.vecMulVec (A i) ((C - A * X * B) i) * Bᵀ) := by
  unfold rowBlockStep
  rfl

end RowStep

section Algorithms

variable {m p q n : Type*}

/-- Cyclic row index `i_k = k mod m` for the ME-BK method (Algorithm 3.1). -/
def mebkIndex (m : Type*) [Fintype m] [Nonempty m] (k : ℕ) : m :=
  (Fintype.equivFin m).symm ⟨k % Fintype.card m, Nat.mod_lt k Fintype.card_pos⟩

/-- Definitional expansion of `mebkIndex`. -/
theorem mebkIndex_def (m : Type*) [Fintype m] [Nonempty m] (k : ℕ) :
    mebkIndex m k =
      (Fintype.equivFin m).symm ⟨k % Fintype.card m, Nat.mod_lt k Fintype.card_pos⟩ := by
  unfold mebkIndex
  rfl

/-- The deterministic ME-BK sequence `{X^k}` obtained by cyclic row sweeps (Algorithm 3.1). -/
def mebkIter [Fintype m] [Fintype p] [Fintype q] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ)
    (α : ℝ) (X₀ : Matrix p q ℝ) : ℕ → Matrix p q ℝ
  | 0 => X₀
  | k + 1 => rowBlockStep A B C α (mebkIndex m k) (mebkIter A B C α X₀ k)

/-- Initial iterate `mebkIter ... 0 = X₀`. -/
@[simp]
theorem mebkIter_zero [Fintype m] [Fintype p] [Fintype q] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ) (α : ℝ) (X₀ : Matrix p q ℝ) :
    mebkIter A B C α X₀ 0 = X₀ := by
  unfold mebkIter
  rfl

/-- Recurrence relation `mebkIter ... (k + 1)`. -/
@[simp]
theorem mebkIter_succ [Fintype m] [Fintype p] [Fintype q] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ) (α : ℝ) (X₀ : Matrix p q ℝ)
    (k : ℕ) :
    mebkIter A B C α X₀ (k + 1) =
      rowBlockStep A B C α (mebkIndex m k) (mebkIter A B C α X₀ k) := by
  simp [mebkIter]

/-- Row-selection `PMF m` for ME-RBK (Algorithm 2.1): `Pr(row = i) = ‖A_{i,:}‖₂² / ‖A‖_F²`. -/
def merbkStepPMF [Fintype m] [Fintype p] [Nonempty m] (A : Matrix m p ℝ) : PMF m :=
  if hA : 0 < ‖A‖ ^ 2 then
    PMF.ofFintype (fun i ↦ ENNReal.ofReal (rowNormSq A i / ‖A‖ ^ 2)) (by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset m), 0 ≤ rowNormSq A i / ‖A‖ ^ 2 :=
        fun i _ ↦ div_nonneg (rowNormSq_nonneg A i) (le_of_lt hA)
      rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, ← Finset.sum_div,
        sum_rowNormSq_eq_frobenius_norm_sq, div_self (ne_of_gt hA), ENNReal.ofReal_one])
  else
    PMF.pure (Classical.arbitrary m)

/-- Real probability `(merbkStepPMF A i).toReal = rowNormSq A i / ‖A‖ ^ 2` when `A ≠ 0`. -/
theorem merbkStepPMF_toReal [Fintype m] [Fintype p] [Nonempty m] {A : Matrix m p ℝ} (hA : A ≠ 0)
    (i : m) :
    (merbkStepPMF A i).toReal = rowNormSq A i / ‖A‖ ^ 2 := by
  have hpos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hA)
  unfold merbkStepPMF
  split_ifs
  rw [PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (rowNormSq_nonneg A i) (le_of_lt hpos))

/-- Greedy threshold `ζ_k = (1/2) * (max_i (‖R_{i,:}‖₂² / ‖A_{i,:}‖₂²) / ‖R‖_F² + 1 / ‖A‖_F²)`
for ME-GRBK (Algorithm 4.1). -/
def megrbkThreshold [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) : ℝ :=
  (1 / 2) *
    ((Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i) /
        ‖R‖ ^ 2 + 1 / ‖A‖ ^ 2)

/-- Definitional expansion of `megrbkThreshold`. -/
theorem megrbkThreshold_def [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) :
    megrbkThreshold A R =
      (1 / 2) *
        ((Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i) /
            ‖R‖ ^ 2 + 1 / ‖A‖ ^ 2) := by
  unfold megrbkThreshold
  rfl

/-- Greedy index set `𝒥_k = { i | ‖R_{i,:}‖₂² ≥ ζ_k * ‖A_{i,:}‖₂² * ‖R‖_F² }` (Algorithm 4.1). -/
def megrbkIndexSet [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) : Finset m :=
  Finset.univ.filter fun i : m ↦
    megrbkThreshold A R * rowNormSq A i * ‖R‖ ^ 2 ≤ rowNormSq R i

/-- Membership characterization for `megrbkIndexSet`. -/
@[simp]
theorem mem_megrbkIndexSet [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) (i : m) :
    i ∈ megrbkIndexSet A R ↔
      megrbkThreshold A R * rowNormSq A i * ‖R‖ ^ 2 ≤ rowNormSq R i := by
  unfold megrbkIndexSet
  simp

/-- Masked residual row `R̃_{i,:}` in ME-GRBK (Algorithm 4.1). -/
def megrbkMaskedRow [Fintype m] [Fintype p] [Fintype n] [Nonempty m] [DecidableEq m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) (i : m) : n → ℝ :=
  if i ∈ megrbkIndexSet A R then R i else 0

/-- Row-selection `PMF m` for ME-GRBK (Algorithm 4.1). -/
def megrbkStepPMF [Fintype m] [Fintype p] [Fintype n] [Nonempty m] [DecidableEq m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) : PMF m :=
  let J := megrbkIndexSet A R
  let S := ∑ i ∈ J, rowNormSq R i
  if hS : 0 < S then
    PMF.ofFintype (fun i ↦ ENNReal.ofReal (if i ∈ J then rowNormSq R i / S else 0)) (by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset m),
          0 ≤ (if i ∈ J then rowNormSq R i / S else 0) := by
        intro i _
        split_ifs
        · exact div_nonneg (rowNormSq_nonneg R i) (le_of_lt hS)
        · exact le_rfl
      rw [← ENNReal.ofReal_sum_of_nonneg hnonneg]
      have hsum : (∑ i : m, if i ∈ J then rowNormSq R i / S else 0) = 1 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, div_self (ne_of_gt hS)]
      rw [hsum, ENNReal.ofReal_one])
  else
    PMF.pure (Classical.arbitrary m)

/-- Real probability `(megrbkStepPMF A R i).toReal` when the masked energy is positive. -/
theorem megrbkStepPMF_toReal_of_pos [Fintype m] [Fintype p] [Fintype n] [Nonempty m] [DecidableEq m]
    {A : Matrix m p ℝ} {R : Matrix m n ℝ} (hS : 0 < ∑ i ∈ megrbkIndexSet A R, rowNormSq R i)
    (i : m) :
    (megrbkStepPMF A R i).toReal =
      if i ∈ megrbkIndexSet A R then
        rowNormSq R i / ∑ j ∈ megrbkIndexSet A R, rowNormSq R j
      else 0 := by
  unfold megrbkStepPMF
  dsimp only
  split_ifs
  · rw [PMF.ofFintype_apply]
    simp only [*, ↓reduceIte]
    exact ENNReal.toReal_ofReal (div_nonneg (rowNormSq_nonneg R i) (le_of_lt hS))
  · rw [PMF.ofFintype_apply]
    simp [*]

/-- Relaxed greedy threshold
`ξ_k = (θ / ‖R‖_F²) * max_i (‖R_{i,:}‖₂² / ‖A_{i,:}‖₂²) + (1 - θ) / ‖A‖_F²`
for ME-RGRBK (Algorithm 4.2). -/
def mergrbkThreshold [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) (θ : ℝ) : ℝ :=
  (θ / ‖R‖ ^ 2) *
      (Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i) +
    (1 - θ) / ‖A‖ ^ 2

/-- Definitional expansion of `mergrbkThreshold`. -/
theorem mergrbkThreshold_def [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) (θ : ℝ) :
    mergrbkThreshold A R θ =
      (θ / ‖R‖ ^ 2) *
          (Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i) +
        (1 - θ) / ‖A‖ ^ 2 := by
  unfold mergrbkThreshold
  rfl

/-- At `θ = 1 / 2`, `mergrbkThreshold` coincides with `megrbkThreshold` (Remark 4.4). -/
theorem mergrbkThreshold_half [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) :
    mergrbkThreshold A R (1 / 2) = megrbkThreshold A R := by
  rw [mergrbkThreshold_def, megrbkThreshold_def]
  ring

/-- Relaxed greedy index set `ℋ_k = { i | ‖R_{i,:}‖₂² ≥ ξ_k * ‖A_{i,:}‖₂² * ‖R‖_F² }`
(Algorithm 4.2). -/
def mergrbkIndexSet [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) (θ : ℝ) : Finset m :=
  Finset.univ.filter fun i : m ↦
    mergrbkThreshold A R θ * rowNormSq A i * ‖R‖ ^ 2 ≤ rowNormSq R i

/-- Membership characterization for `mergrbkIndexSet`. -/
@[simp]
theorem mem_mergrbkIndexSet [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) (θ : ℝ) (i : m) :
    i ∈ mergrbkIndexSet A R θ ↔
      mergrbkThreshold A R θ * rowNormSq A i * ‖R‖ ^ 2 ≤ rowNormSq R i := by
  unfold mergrbkIndexSet
  simp

/-- At `θ = 1 / 2`, `mergrbkIndexSet` coincides with `megrbkIndexSet` (Remark 4.4). -/
theorem mergrbkIndexSet_half [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) :
    mergrbkIndexSet A R (1 / 2) = megrbkIndexSet A R := by
  ext i
  rw [mem_mergrbkIndexSet, mem_megrbkIndexSet, mergrbkThreshold_half]

/-- Row-selection `PMF m` for ME-RGRBK (Algorithm 4.2). -/
def mergrbkStepPMF [Fintype m] [Fintype p] [Fintype n] [Nonempty m] [DecidableEq m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) (θ : ℝ) : PMF m :=
  let H := mergrbkIndexSet A R θ
  let S := ∑ i ∈ H, rowNormSq R i
  if hS : 0 < S then
    PMF.ofFintype (fun i ↦ ENNReal.ofReal (if i ∈ H then rowNormSq R i / S else 0)) (by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset m),
          0 ≤ (if i ∈ H then rowNormSq R i / S else 0) := by
        intro i _
        split_ifs
        · exact div_nonneg (rowNormSq_nonneg R i) (le_of_lt hS)
        · exact le_rfl
      rw [← ENNReal.ofReal_sum_of_nonneg hnonneg]
      have hsum : (∑ i : m, if i ∈ H then rowNormSq R i / S else 0) = 1 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, div_self (ne_of_gt hS)]
      rw [hsum, ENNReal.ofReal_one])
  else
    PMF.pure (Classical.arbitrary m)

/-- Real probability `(mergrbkStepPMF A R θ i).toReal` when the masked energy is positive. -/
theorem mergrbkStepPMF_toReal_of_pos [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    [DecidableEq m] {A : Matrix m p ℝ} {R : Matrix m n ℝ} {θ : ℝ}
    (hS : 0 < ∑ i ∈ mergrbkIndexSet A R θ, rowNormSq R i) (i : m) :
    (mergrbkStepPMF A R θ i).toReal =
      if i ∈ mergrbkIndexSet A R θ then
        rowNormSq R i / ∑ j ∈ mergrbkIndexSet A R θ, rowNormSq R j
      else 0 := by
  unfold mergrbkStepPMF
  dsimp only
  split_ifs
  · rw [PMF.ofFintype_apply]
    simp only [*, ↓reduceIte]
    exact ENNReal.toReal_ofReal (div_nonneg (rowNormSq_nonneg R i) (le_of_lt hS))
  · rw [PMF.ofFintype_apply]
    simp [*]

/-- At `θ = 1 / 2`, `mergrbkStepPMF` coincides with `megrbkStepPMF` (Remark 4.4). -/
theorem mergrbkStepPMF_half [Fintype m] [Fintype p] [Fintype n] [Nonempty m] [DecidableEq m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) :
    mergrbkStepPMF A R (1 / 2) = megrbkStepPMF A R := by
  unfold mergrbkStepPMF megrbkStepPMF
  simp only [mergrbkIndexSet_half]

/-- Maximal weighted residual index set `𝒢_k = argmax_i (‖R_{i,:}‖₂² / ‖A_{i,:}‖₂²)` for ME-MWRBK
(Algorithm 4.3). -/
def memwrbkIndexSet [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) : Finset m :=
  Finset.univ.filter fun i : m ↦
    rowNormSq R i / rowNormSq A i =
      Finset.univ.sup' Finset.univ_nonempty fun j : m ↦ rowNormSq R j / rowNormSq A j

/-- Membership characterization for `memwrbkIndexSet`. -/
@[simp]
theorem mem_memwrbkIndexSet [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) (i : m) :
    i ∈ memwrbkIndexSet A R ↔
      rowNormSq R i / rowNormSq A i =
        Finset.univ.sup' Finset.univ_nonempty fun j : m ↦ rowNormSq R j / rowNormSq A j := by
  unfold memwrbkIndexSet
  simp

/-- Predicate characterizing an iterate sequence `{X^k}` produced by the deterministic ME-MWRBK
method (Algorithm 4.3 & Remark 4.6), permitting any tie-breaking choice `i_k ∈ 𝒢_k`. -/
def IsMemwrbkTrajectory [Fintype m] [Fintype p] [Fintype q] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ) (α : ℝ)
    (X₀ : Matrix p q ℝ) (X : ℕ → Matrix p q ℝ) : Prop :=
  X 0 = X₀ ∧ ∀ k : ℕ, ∃ i ∈ memwrbkIndexSet A (C - A * X k * B),
    X (k + 1) = rowBlockStep A B C α i (X k)

/-- Definitional expansion of `IsMemwrbkTrajectory`. -/
theorem isMemwrbkTrajectory_def [Fintype m] [Fintype p] [Fintype q] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ) (α : ℝ)
    (X₀ : Matrix p q ℝ) (X : ℕ → Matrix p q ℝ) :
    IsMemwrbkTrajectory A B C α X₀ X ↔
      X 0 = X₀ ∧ ∀ k : ℕ, ∃ i ∈ memwrbkIndexSet A (C - A * X k * B),
        X (k + 1) = rowBlockStep A B C α i (X k) := by
  unfold IsMemwrbkTrajectory
  rfl

end Algorithms

section TrajectoryExpectation

variable {m p q n : Type*}

/-- Deterministic state rollout after `k` steps along row-index sequence `ω : Fin k → m`. -/
def kaczmarzTrajApply [Fintype p] [Fintype q] [Fintype n] (A : Matrix m p ℝ) (B : Matrix q n ℝ)
    (C : Matrix m n ℝ) (α : ℝ) (X₀ : Matrix p q ℝ) : {k : ℕ} → (Fin k → m) → Matrix p q ℝ
  | 0, _ => X₀
  | _ + 1, ω =>
      rowBlockStep A B C α (ω (Fin.last _)) (kaczmarzTrajApply A B C α X₀ (Fin.init ω))

/-- Base case `k = 0` for `kaczmarzTrajApply`. -/
@[simp]
theorem kaczmarzTrajApply_zero [Fintype p] [Fintype q] [Fintype n] (A : Matrix m p ℝ)
    (B : Matrix q n ℝ) (C : Matrix m n ℝ) (α : ℝ) (X₀ : Matrix p q ℝ) (ω : Fin 0 → m) :
    kaczmarzTrajApply A B C α X₀ ω = X₀ := by
  unfold kaczmarzTrajApply
  rfl

/-- Step recurrence `k + 1` for `kaczmarzTrajApply` along `Fin.snoc ω i`. -/
@[simp]
theorem kaczmarzTrajApply_snoc [Fintype p] [Fintype q] [Fintype n] (A : Matrix m p ℝ)
    (B : Matrix q n ℝ) (C : Matrix m n ℝ) (α : ℝ) (X₀ : Matrix p q ℝ) {k : ℕ}
    (ω : Fin k → m) (i : m) :
    kaczmarzTrajApply A B C α X₀ (Fin.snoc ω i) =
      rowBlockStep A B C α i (kaczmarzTrajApply A B C α X₀ ω) := by
  simp [kaczmarzTrajApply]

/-- Finite-horizon trajectory `PMF (Fin k → m)` generated by a state-dependent row-selection
kernel `stepPMF : Matrix p q ℝ → PMF m`. -/
def kaczmarzTrajPMF [Fintype p] [Fintype q] [Fintype n] (A : Matrix m p ℝ) (B : Matrix q n ℝ)
    (C : Matrix m n ℝ) (α : ℝ) (X₀ : Matrix p q ℝ) (stepPMF : Matrix p q ℝ → PMF m) :
    (k : ℕ) → PMF (Fin k → m)
  | 0 => PMF.pure Fin.elim0
  | k + 1 =>
      (kaczmarzTrajPMF A B C α X₀ stepPMF k).bind fun ω ↦
        (stepPMF (kaczmarzTrajApply A B C α X₀ ω)).map fun i ↦ Fin.snoc ω i

/-- Base case `k = 0` for `kaczmarzTrajPMF`. -/
@[simp]
theorem kaczmarzTrajPMF_zero [Fintype p] [Fintype q] [Fintype n] (A : Matrix m p ℝ)
    (B : Matrix q n ℝ) (C : Matrix m n ℝ) (α : ℝ) (X₀ : Matrix p q ℝ)
    (stepPMF : Matrix p q ℝ → PMF m) :
    kaczmarzTrajPMF A B C α X₀ stepPMF 0 = PMF.pure Fin.elim0 := by
  unfold kaczmarzTrajPMF
  rfl

/-- Step recurrence `k + 1` for `kaczmarzTrajPMF`. -/
@[simp]
theorem kaczmarzTrajPMF_succ [Fintype p] [Fintype q] [Fintype n] (A : Matrix m p ℝ)
    (B : Matrix q n ℝ) (C : Matrix m n ℝ) (α : ℝ) (X₀ : Matrix p q ℝ)
    (stepPMF : Matrix p q ℝ → PMF m) (k : ℕ) :
    kaczmarzTrajPMF A B C α X₀ stepPMF (k + 1) =
      (kaczmarzTrajPMF A B C α X₀ stepPMF k).bind fun ω ↦
        (stepPMF (kaczmarzTrajApply A B C α X₀ ω)).map fun i ↦ Fin.snoc ω i := by
  conv_lhs => unfold kaczmarzTrajPMF

/-- Finite-horizon expectation `E[f]` with respect to `μ : PMF (Fin k → m)`. -/
def kaczmarzExpectation [Fintype m] {k : ℕ} (μ : PMF (Fin k → m)) (f : (Fin k → m) → ℝ) : ℝ :=
  ∑ ω : Fin k → m, (μ ω).toReal * f ω

/-- Definitional expansion of `kaczmarzExpectation`. -/
theorem kaczmarzExpectation_def [Fintype m] {k : ℕ} (μ : PMF (Fin k → m))
    (f : (Fin k → m) → ℝ) :
    kaczmarzExpectation μ f = ∑ ω : Fin k → m, (μ ω).toReal * f ω := by
  unfold kaczmarzExpectation
  rfl

end TrajectoryExpectation

section RateParameters

variable {m p q n : Type*}

/-- Zero-residual row index set `Ω_k = { i | ‖R_{i,:}‖₂² = 0 }` (Theorems 4.2, 4.5, 4.8). -/
def zeroResidualSet [Fintype m] [Fintype n] (R : Matrix m n ℝ) : Finset m :=
  Finset.univ.filter fun i : m ↦ rowNormSq R i = 0

/-- Membership in `zeroResidualSet`. -/
@[simp]
theorem mem_zeroResidualSet [Fintype m] [Fintype n] (R : Matrix m n ℝ) (i : m) :
    i ∈ zeroResidualSet R ↔ rowNormSq R i = 0 := by
  unfold zeroResidualSet
  simp

/-- Active row-energy denominator `γ_k = ‖A‖_F² - ∑ i ∈ Ω_k, ‖A_{i,:}‖₂²` (Theorems 4.2–4.8). -/
def activeRowEnergy [Fintype m] [Fintype p] [Fintype n]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) : ℝ :=
  ‖A‖ ^ 2 - ∑ i ∈ zeroResidualSet R, rowNormSq A i

/-- Definitional expansion of `activeRowEnergy`. -/
theorem activeRowEnergy_def [Fintype m] [Fintype p] [Fintype n]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) :
    activeRowEnergy A R = ‖A‖ ^ 2 - ∑ i ∈ zeroResidualSet R, rowNormSq A i := by
  unfold activeRowEnergy
  rfl

/-- Adaptive factor `φ_k = ‖Bᵀ ⊗ A‖_F² / (2 γ_k) + ‖B‖_F² / 2` in Theorem 4.2. -/
def megrbkPhi [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (R : Matrix m n ℝ) : ℝ :=
  ‖Bᵀ ⊗ₖ A‖ ^ 2 / (2 * activeRowEnergy A R) + ‖B‖ ^ 2 / 2

/-- Definitional expansion of `megrbkPhi`. -/
theorem megrbkPhi_def [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (R : Matrix m n ℝ) :
    megrbkPhi A B R = ‖Bᵀ ⊗ₖ A‖ ^ 2 / (2 * activeRowEnergy A R) + ‖B‖ ^ 2 / 2 := by
  unfold megrbkPhi
  rfl

/-- Initial ME-GRBK contraction factor `ρ_0` in Theorem 4.2 (eq. (4.1)). -/
def megrbkInitRate [Fintype m] [Fintype p] [Fintype q] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (α : ℝ) : ℝ :=
  1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) * ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2

/-- Definitional expansion of `megrbkInitRate`. -/
theorem megrbkInitRate_def [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m p ℝ) (B : Matrix q n ℝ) (α : ℝ) :
    megrbkInitRate A B α =
      1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) * ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 := by
  unfold megrbkInitRate
  rfl

/-- Step-`k` ME-GRBK contraction factor `ρ_k` in Theorem 4.2 (eq. (4.2), `0` if `R = 0`). -/
def megrbkStepRate [Fintype m] [Fintype p] [Fintype q] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (α : ℝ) (R : Matrix m n ℝ) : ℝ :=
  if R = 0 then 0
  else 1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) * megrbkPhi A B R / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2

/-- Definitional expansion of `megrbkStepRate`. -/
theorem megrbkStepRate_def [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m p ℝ) (B : Matrix q n ℝ) (α : ℝ)
    (R : Matrix m n ℝ) :
    megrbkStepRate A B α R =
      if R = 0 then 0
      else
        1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) * megrbkPhi A B R /
          frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 := by
  unfold megrbkStepRate
  rfl

/-- Relaxed adaptive factor `ϕ_k = θ ‖Bᵀ ⊗ A‖_F² / γ_k + (1 - θ) ‖B‖_F²` in Theorem 4.5. -/
def mergrbkPhi [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (R : Matrix m n ℝ) (θ : ℝ) : ℝ :=
  θ * ‖Bᵀ ⊗ₖ A‖ ^ 2 / activeRowEnergy A R + (1 - θ) * ‖B‖ ^ 2

/-- Definitional expansion of `mergrbkPhi`. -/
theorem mergrbkPhi_def [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (R : Matrix m n ℝ) (θ : ℝ) :
    mergrbkPhi A B R θ = θ * ‖Bᵀ ⊗ₖ A‖ ^ 2 / activeRowEnergy A R + (1 - θ) * ‖B‖ ^ 2 := by
  unfold mergrbkPhi
  rfl

/-- Step-`k` ME-RGRBK contraction factor `ρ_{k,θ}` in Theorem 4.5 (eq. (4.14), `0` if `R = 0`). -/
def mergrbkStepRate [Fintype m] [Fintype p] [Fintype q] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (α : ℝ) (R : Matrix m n ℝ) (θ : ℝ) : ℝ :=
  if R = 0 then 0
  else
    1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) * mergrbkPhi A B R θ / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2

/-- Definitional expansion of `mergrbkStepRate`. -/
theorem mergrbkStepRate_def [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m p ℝ) (B : Matrix q n ℝ) (α : ℝ)
    (R : Matrix m n ℝ) (θ : ℝ) :
    mergrbkStepRate A B α R θ =
      if R = 0 then 0
      else
        1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) * mergrbkPhi A B R θ /
          frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 := by
  unfold mergrbkStepRate
  rfl

/-- Step-`l` ME-MWRBK contraction factor `ρ̃_l` in Theorem 4.8 (`0` if `R = 0`). -/
def memwrbkStepRate [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq p] [DecidableEq n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (α : ℝ) (R : Matrix m n ℝ) : ℝ :=
  if R = 0 then 0
  else
    1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) / activeRowEnergy A R *
      A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2

/-- Definitional expansion of `memwrbkStepRate`. -/
theorem memwrbkStepRate_def [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq p] [DecidableEq n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (α : ℝ) (R : Matrix m n ℝ) :
    memwrbkStepRate A B α R =
      if R = 0 then 0
      else
        1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) / activeRowEnergy A R *
          A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by
  unfold memwrbkStepRate
  rfl

end RateParameters

end

end Papers.arxiv_2408_05444
