module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runzhong Wang, Yunhao Zhang, Ziao Guo,
   Tianyi Chen, Xiaokang Yang, Junchi Yan, "LinSATNet: The Positive Linear Satisfiability Neural
   Networks", arXiv:2407.13917 (v1), https://arxiv.org/abs/2407.13917, DOI:
   https://doi.org/10.5555/3618408.3619931. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2407_13917.Defs
public import Papers.arxiv_2407_13917.LinSATLayer
public import Papers.arxiv_2407_13917.CaseStudies

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positive Linear System Encodings and Sinkhorn Realizability for Case Studies

This module connects the three constrained decision and optimization case studies from
`CaseStudies.lean` (Sections 4, 5, and 6 of Wang, Zhang, Guo, Chen, Yang, and Yan,
*LinSATNet: The Positive Linear Satisfiability Neural Networks*, `arXiv:2407.13917v1`) directly
to the general positive linear constraint framework `PosLinearSystem` and `IsPosLinearFeasible`
in `LinSATLayer.lean`, as well as to stacked multi-set Sinkhorn marginal matrices and feasible
plans in `Defs.lean`. All definitions and proofs are carried out under standard Lean axioms.

## Main declarations

- **Matrix flattening and unflattening**: `flattenMatrix`, `unflattenVec`,
  `unflattenVec_flattenMatrix`, `flattenMatrix_unflattenVec`, `sum_flattenMatrix_eq`,
  `sum_mul_flattenMatrix_eq`, `sum_rowIndicator_mul_flattenMatrix`,
  `sum_colIndicator_mul_flattenMatrix`, `sum_entryIndicator_mul_flattenMatrix`,
  `sum_priorityIndicator_mul_flattenMatrix`.
- **Multi-set Sinkhorn plan bridge**: `stackedMarginal_isBalancedMarginals`,
  `isPosLinearFeasible_iff_exists_feasiblePlan`.
- **Case Study I (TSP-SE and TSP-PRI)**: `tspSESystem`,
  `isPosLinearFeasible_tspSESystem_iff`, `exists_marginalMatrix_of_tspSE`,
  `tspPRISystem`, `isPosLinearFeasible_tspPRISystem_iff`, `exists_marginalMatrix_of_tspPRI`.
- **Case Study II (Partial Graph Matching with Outliers)**: `partialGMSystem`,
  `isPosLinearFeasible_partialGMSystem_iff`, `exists_marginalMatrix_of_partialGM`.
- **Case Study III (Predictive Portfolio Allocation)**: `portfolioSystem`,
  `isPosLinearFeasible_portfolioSystem_iff`, `exists_marginalMatrix_of_portfolioFeasible`,
  `exists_marginalMatrix_sp500_benchmark`.

## Source correspondence

- `example_paper.tex` (`arXiv:2407.13917v1`):
  - Section 3.2 & Section 3.3: `stackedMarginal_isBalancedMarginals`,
    `isPosLinearFeasible_iff_exists_feasiblePlan`.
  - Section 4.2, Eqs. (17)/(17a)–(17d): `tspSESystem`, `isPosLinearFeasible_tspSESystem_iff`,
    `exists_marginalMatrix_of_tspSE`.
  - Section 4.2, Eq. (18): `tspPRISystem`, `isPosLinearFeasible_tspPRISystem_iff`,
    `exists_marginalMatrix_of_tspPRI`.
  - Section 5.2, Eqs. (19a)–(19c): `partialGMSystem`,
    `isPosLinearFeasible_partialGMSystem_iff`, `exists_marginalMatrix_of_partialGM`.
  - Section 6.2 & Section 6.4, Eq. (20): `portfolioSystem`,
    `isPosLinearFeasible_portfolioSystem_iff`, `exists_marginalMatrix_of_portfolioFeasible`,
    `exists_marginalMatrix_sp500_benchmark`.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2407_13917

/-! ### Matrix Flattening and Unflattening Helpers -/

section MatrixFlatten

/-- Flattens an `m × n` real matrix into a vector of length `m * n` via `finProdFinEquiv`. -/
def flattenMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : Fin (m * n) → ℝ :=
  fun idx ↦ X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Definitional unfolding of `flattenMatrix`. -/
theorem flattenMatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    flattenMatrix X =
      fun idx ↦ X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by rfl

/-- Entrywise evaluation of `flattenMatrix`. -/
@[simp]
theorem flattenMatrix_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (idx : Fin (m * n)) :
    flattenMatrix X idx = X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by rfl

/-- Evaluation of `flattenMatrix X` at `finProdFinEquiv (i, j)`. -/
theorem flattenMatrix_finProdFinEquiv {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    flattenMatrix X (finProdFinEquiv (i, j)) = X i j := by simp

/-- Reshapes a vector of length `m * n` into an `m × n` real matrix via `finProdFinEquiv`. -/
def unflattenVec {m n : ℕ} (x : Fin (m * n) → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ x (finProdFinEquiv (i, j))

/-- Definitional unfolding of `unflattenVec`. -/
theorem unflattenVec_def {m n : ℕ} (x : Fin (m * n) → ℝ) :
    unflattenVec x = Matrix.of fun i j ↦ x (finProdFinEquiv (i, j)) := by rfl

/-- Entrywise evaluation of `unflattenVec`. -/
@[simp]
theorem unflattenVec_apply {m n : ℕ} (x : Fin (m * n) → ℝ) (i : Fin m) (j : Fin n) :
    unflattenVec x i j = x (finProdFinEquiv (i, j)) := by rfl

/-- Unflattening a flattened matrix recovers the original matrix. -/
@[simp]
theorem unflattenVec_flattenMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    unflattenVec (flattenMatrix X) = X := by ext i j; simp

/-- Flattening an unflattened vector recovers the original vector. -/
@[simp]
theorem flattenMatrix_unflattenVec {m n : ℕ} (x : Fin (m * n) → ℝ) :
    flattenMatrix (unflattenVec x) = x := by
  ext idx; rw [flattenMatrix_apply, unflattenVec_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Entrywise `[0, 1]` bounds on `flattenMatrix X` are equivalent to `[0, 1]` bounds on `X`. -/
theorem flattenMatrix_bounds_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (∀ idx, 0 ≤ flattenMatrix X idx ∧ flattenMatrix X idx ≤ 1) ↔
      (∀ i j, 0 ≤ X i j ∧ X i j ≤ 1) := by
  refine ⟨fun h i j ↦ by simpa using h (finProdFinEquiv (i, j)), fun h idx ↦ ?_⟩
  exact h (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- The sum of all entries of `flattenMatrix X` equals the double sum of `X`. -/
theorem sum_flattenMatrix_eq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ∑ idx, flattenMatrix X idx = ∑ i, ∑ j, X i j := by
  rw [← Equiv.sum_comp finProdFinEquiv]; simp [Fintype.sum_prod_type]

/-- Weighted inner product of `w` against `flattenMatrix X` as a double sum over `X`. -/
theorem sum_mul_flattenMatrix_eq {m n : ℕ} (w : Fin (m * n) → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    ∑ idx, w idx * flattenMatrix X idx =
      ∑ i, ∑ j, w (finProdFinEquiv (i, j)) * X i j := by
  rw [← Equiv.sum_comp finProdFinEquiv]; simp [Fintype.sum_prod_type]

/-- Summing the row-`i₀` indicator against `flattenMatrix X` yields the `i₀`-th row sum of `X`. -/
theorem sum_rowIndicator_mul_flattenMatrix {m n : ℕ} (i₀ : Fin m)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    ∑ idx, (if (finProdFinEquiv.symm idx).1 = i₀ then (1 : ℝ) else 0) *
      flattenMatrix X idx = ∑ j, X i₀ j := by
  rw [sum_mul_flattenMatrix_eq]
  simp only [Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Summing the column-`j₀` indicator against `flattenMatrix X` yields the `j₀`-th column sum. -/
theorem sum_colIndicator_mul_flattenMatrix {m n : ℕ} (j₀ : Fin n)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    ∑ idx, (if (finProdFinEquiv.symm idx).2 = j₀ then (1 : ℝ) else 0) *
      flattenMatrix X idx = ∑ i, X i j₀ := by
  rw [sum_mul_flattenMatrix_eq]
  simp only [Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Summing the `(i₀, j₀)` entry indicator against `flattenMatrix X` extracts `X i₀ j₀`. -/
theorem sum_entryIndicator_mul_flattenMatrix {m n : ℕ} (i₀ : Fin m) (j₀ : Fin n)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    ∑ idx, (if finProdFinEquiv.symm idx = (i₀, j₀) then (1 : ℝ) else 0) *
      flattenMatrix X idx = X i₀ j₀ := by
  rw [sum_mul_flattenMatrix_eq]
  simp only [Equiv.symm_apply_apply, Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i₀]
  · simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  · intro hmem
    exact absurd (Finset.mem_univ i₀) hmem

/-- Summing the priority-city prefix indicator `(i = p ∧ k ≤ m)` against `flattenMatrix X`
yields `∑ k ≤ m, X p k`. -/
theorem sum_priorityIndicator_mul_flattenMatrix {n : ℕ} (p : Fin n) (m : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    ∑ idx, (if (finProdFinEquiv.symm idx).1 = p ∧
        (finProdFinEquiv.symm idx).2.val ≤ m then (1 : ℝ) else 0) *
      flattenMatrix X idx =
      ∑ k : Fin n, (if k.val ≤ m then X p k else 0) := by
  rw [sum_mul_flattenMatrix_eq]
  simp only [Equiv.symm_apply_apply, ite_and, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single p]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.val ≤ m <;> simp [hk]
  · intro i _ hi
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hi]
  · intro hmem
    exact absurd (Finset.mem_univ p) hmem

/-- Summing the all-ones vector against `flattenMatrix X` yields the total entry sum of `X`. -/
theorem sum_one_mul_flattenMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ∑ idx, (1 : ℝ) * flattenMatrix X idx = ∑ i, ∑ j, X i j := by
  simp_rw [one_mul]; exact sum_flattenMatrix_eq X

end MatrixFlatten

/-! ### Multi-Set Sinkhorn Plan Bridge -/

section SinkhornBridge

/-- The stacked marginal pairs `(stackedMarginalU sys, stackedMarginalV sys)` satisfy
`IsBalancedMarginals`. -/
theorem stackedMarginal_isBalancedMarginals {mA mC mE l : ℕ}
    (sys : PosLinearSystem mA mC mE l) :
    IsBalancedMarginals (stackedMarginalU sys) (stackedMarginalV sys) := by
  rw [isBalancedMarginals_iff]
  intro η; rw [totalMass_apply, totalMass_apply]; exact (stackedMarginal_balanced sys η).symm

/-- Equivalence between positive linear feasibility of `sys` at `x` and existence of a multi-set
Sinkhorn feasible plan `Z` extending `x`. -/
theorem isPosLinearFeasible_iff_exists_feasiblePlan {mA mC mE l : ℕ}
    (sys : PosLinearSystem mA mC mE l) (x : Fin l → ℝ)
    (hd_pos : ∀ i, 0 < sys.d i) (hd_le : ∀ i, sys.d i ≤ ∑ j, sys.C i j) :
    IsPosLinearFeasible sys x ↔
      ∃ Z : Matrix (Fin 2) (Fin (l + (mA + mC + mE))) ℝ,
        IsFeasiblePlan (stackedMarginalU sys) (stackedMarginalV sys) Z ∧
        ∀ j : Fin l, Z 0 (Fin.castAdd (mA + mC + mE) j) = x j := by
  rw [isPosLinearFeasible_iff_exists_marginalMatrix sys x hd_pos hd_le]
  refine ⟨fun ⟨Z, h0, hc, hx, hm⟩ ↦ ⟨Z, (isFeasiblePlan_iff _ _ Z).mpr ⟨h0, hc, hm⟩, hx⟩, ?_⟩
  rintro ⟨Z, hplan, hx⟩
  rcases (isFeasiblePlan_iff _ _ Z).mp hplan with ⟨h0, hc, hm⟩
  exact ⟨Z, h0, hc, hx, hm⟩

end SinkhornBridge

/-! ### Private Helpers for Constraint Matrices -/

section IndicatorHelpers

private lemma matrix_of_apply_row {m n : ℕ} (f : Fin m → Fin n → ℝ) (i : Fin m) :
    Matrix.of f i = f i := by ext j; rfl

private lemma ite_zero_one_nonneg (P : Prop) [Decidable P] :
    (0 : ℝ) ≤ if P then 1 else 0 := by split_ifs <;> norm_num

end IndicatorHelpers

/-! ### Case Study I: Traveling Salesman Problem with Extra Constraints -/

section CaseStudyTSP

/-- Positive linear constraint system (`0` packing, `0` covering, `n + n + 2` equalities on
`n * n` variables) encoding the continuous TSP-SE relaxation with start `s` and end `e`. -/
def tspSESystem (n : ℕ) [NeZero n] (s e : Fin n) : PosLinearSystem 0 0 (n + n + 2) (n * n) where
  A := Matrix.of fun i _ ↦ Fin.elim0 i
  b := Fin.elim0
  C := Matrix.of fun i _ ↦ Fin.elim0 i
  d := Fin.elim0
  E := Matrix.of
    (Fin.addCases (m := n + n) (n := 2)
      (Fin.addCases (m := n) (n := n)
        (fun k idx ↦ if (finProdFinEquiv.symm idx).2 = k then 1 else 0)
        (fun i idx ↦ if (finProdFinEquiv.symm idx).1 = i then 1 else 0))
      (fun r idx ↦ if r = 0
        then (if finProdFinEquiv.symm idx = (s, ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)
          then 1 else 0)
        else (if finProdFinEquiv.symm idx = (e, ⟨n - 1,
          Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩) then 1 else 0)))
  f := fun _ ↦ 1
  A_nonneg := fun i ↦ Fin.elim0 i
  b_nonneg := fun i ↦ Fin.elim0 i
  C_nonneg := fun i ↦ Fin.elim0 i
  d_nonneg := fun i ↦ Fin.elim0 i
  E_nonneg := fun row idx ↦ by
    rw [Matrix.of_apply]; revert row; rw [Fin.forall_fin_add]
    refine ⟨?_, ?_⟩
    · rw [Fin.forall_fin_add]
      exact ⟨fun k ↦ by simpa only [Fin.addCases_left] using ite_zero_one_nonneg _,
        fun i ↦ by simpa only [Fin.addCases_left, Fin.addCases_right] using ite_zero_one_nonneg _⟩
    · rw [Fin.forall_fin_two]
      refine ⟨by simpa only [Fin.addCases_right, ↓reduceIte] using ite_zero_one_nonneg _, ?_⟩
      simp only [Fin.addCases_right, one_ne_zero, ↓reduceIte]; exact ite_zero_one_nonneg _
  f_nonneg := fun _ ↦ zero_le_one

/-- Entrywise evaluation of the equality target vector `f` of `tspSESystem`. -/
@[simp]
theorem tspSESystem_f_apply (n : ℕ) [NeZero n] (s e : Fin n) (row : Fin (n + n + 2)) :
    (tspSESystem n s e).f row = 1 := by rfl

private lemma forall_tspSE_rows (n : ℕ) [NeZero n] (s e : Fin n)
    (P : (Fin (n * n) → ℝ) → ℝ → Prop) :
    (∀ row : Fin (n + n + 2), P ((tspSESystem n s e).E row) ((tspSESystem n s e).f row)) ↔
      (∀ k : Fin n, P (fun idx ↦ if (finProdFinEquiv.symm idx).2 = k then 1 else 0) 1) ∧
      (∀ i : Fin n, P (fun idx ↦ if (finProdFinEquiv.symm idx).1 = i then 1 else 0) 1) ∧
      P (fun idx ↦ if finProdFinEquiv.symm idx =
        (s, ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) then 1 else 0) 1 ∧
      P (fun idx ↦ if finProdFinEquiv.symm idx =
        (e, ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩)
          then 1 else 0) 1 := by
  rw [Fin.forall_fin_add, Fin.forall_fin_two, Fin.forall_fin_add]
  simp only [tspSESystem, matrix_of_apply_row, Fin.addCases_left, Fin.addCases_right,
    ↓reduceIte, one_ne_zero]
  tauto

/-- Positive linear feasibility of `tspSESystem n s e` at `flattenMatrix X` is equivalent to
continuous TSP-SE feasibility `IsTSPSEMatrix n s e X`. -/
theorem isPosLinearFeasible_tspSESystem_iff {n : ℕ} [NeZero n] {s e : Fin n}
    {X : Matrix (Fin n) (Fin n) ℝ} :
    IsPosLinearFeasible (tspSESystem n s e) (flattenMatrix X) ↔ IsTSPSEMatrix n s e X := by
  rw [isPosLinearFeasible_def, isTSPSEMatrix_def, flattenMatrix_bounds_iff]
  rw [forall_tspSE_rows n s e (fun rowVec rhs ↦ ∑ idx, rowVec idx * flattenMatrix X idx = rhs)]
  simp only [sum_colIndicator_mul_flattenMatrix, sum_rowIndicator_mul_flattenMatrix,
    sum_entryIndicator_mul_flattenMatrix]
  exact ⟨fun ⟨hb, _, _, hrest⟩ ↦ ⟨hb, hrest⟩,
    fun ⟨hb, hrest⟩ ↦ ⟨hb, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, hrest⟩⟩

/-- Every feasible TSP-SE matrix `X` admits a stacked Sinkhorn marginal matrix `Z` extending
`flattenMatrix X`. -/
theorem exists_marginalMatrix_of_tspSE {n : ℕ} [NeZero n] {s e : Fin n}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsTSPSEMatrix n s e X) :
    ∃ Z : Matrix (Fin 2) (Fin (n * n + (0 + 0 + (n + n + 2)))) ℝ,
      (∀ i j, 0 ≤ Z i j) ∧ (∀ j, ∑ i, Z i j = 1) ∧
      (∀ j : Fin (n * n), Z 0 (Fin.castAdd (0 + 0 + (n + n + 2)) j) = flattenMatrix X j) ∧
      (∀ η i, ∑ j, Z i j * stackedMarginalU (tspSESystem n s e) η j =
        stackedMarginalV (tspSESystem n s e) η i) :=
  (isPosLinearFeasible_iff_exists_marginalMatrix (tspSESystem n s e) (flattenMatrix X)
    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)).mp
    (isPosLinearFeasible_tspSESystem_iff.mpr hX)

/-- Positive linear constraint system (`0` packing, `0` covering, `n + n + 3` equalities on
`n * n` variables) encoding the continuous TSP-PRI relaxation with priority city `p` and step
bound `m`. -/
def tspPRISystem (n : ℕ) [NeZero n] (s e p : Fin n) (m : ℕ) :
    PosLinearSystem 0 0 (n + n + 3) (n * n) where
  A := Matrix.of fun i _ ↦ Fin.elim0 i
  b := Fin.elim0
  C := Matrix.of fun i _ ↦ Fin.elim0 i
  d := Fin.elim0
  E := Matrix.of
    (Fin.addCases (m := n + n + 2) (n := 1)
      (fun row idx ↦ (tspSESystem n s e).E row idx)
      (fun _ idx ↦ if (finProdFinEquiv.symm idx).1 = p ∧
        (finProdFinEquiv.symm idx).2.val ≤ m then 1 else 0))
  f := fun _ ↦ 1
  A_nonneg := fun i ↦ Fin.elim0 i
  b_nonneg := fun i ↦ Fin.elim0 i
  C_nonneg := fun i ↦ Fin.elim0 i
  d_nonneg := fun i ↦ Fin.elim0 i
  E_nonneg := fun row idx ↦ by
    rw [Matrix.of_apply]; revert row
    change ∀ row : Fin ((n + n + 2) + 1),
      (0 : ℝ) ≤ Fin.addCases (m := n + n + 2) (n := 1)
        (fun r idx ↦ (tspSESystem n s e).E r idx)
        (fun _ idx ↦ if (finProdFinEquiv.symm idx).1 = p ∧
          (finProdFinEquiv.symm idx).2.val ≤ m then 1 else 0) row idx
    rw [Fin.forall_fin_add]
    exact ⟨fun r ↦ by simpa only [Fin.addCases_left] using (tspSESystem n s e).E_nonneg r idx,
      fun _ ↦ by simpa only [Fin.addCases_right] using ite_zero_one_nonneg _⟩
  f_nonneg := fun _ ↦ zero_le_one

/-- Entrywise evaluation of the equality target vector `f` of `tspPRISystem`. -/
@[simp]
theorem tspPRISystem_f_apply (n : ℕ) [NeZero n] (s e p : Fin n) (m : ℕ)
    (row : Fin (n + n + 3)) :
    (tspPRISystem n s e p m).f row = 1 := by rfl

private lemma forall_tspPRI_rows (n : ℕ) [NeZero n] (s e p : Fin n) (m : ℕ)
    (P : (Fin (n * n) → ℝ) → ℝ → Prop) :
    (∀ row : Fin (n + n + 3),
      P ((tspPRISystem n s e p m).E row) ((tspPRISystem n s e p m).f row)) ↔
      (∀ row : Fin (n + n + 2),
        P ((tspSESystem n s e).E row) ((tspSESystem n s e).f row)) ∧
      P (fun idx ↦ if (finProdFinEquiv.symm idx).1 = p ∧
        (finProdFinEquiv.symm idx).2.val ≤ m then 1 else 0) 1 := by
  change (∀ row : Fin ((n + n + 2) + 1),
    P ((tspPRISystem n s e p m).E row) ((tspPRISystem n s e p m).f row)) ↔ _
  rw [Fin.forall_fin_add, Fin.forall_fin_one]
  simp only [tspPRISystem, matrix_of_apply_row, Fin.addCases_left, Fin.addCases_right,
    tspSESystem_f_apply]

/-- Positive linear feasibility of `tspPRISystem n s e p m` at `flattenMatrix X` is equivalent to
continuous TSP-PRI feasibility `IsTSPPRIMatrix n s e p m X`. -/
theorem isPosLinearFeasible_tspPRISystem_iff {n : ℕ} [NeZero n] {s e p : Fin n} {m : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} :
    IsPosLinearFeasible (tspPRISystem n s e p m) (flattenMatrix X) ↔
      IsTSPPRIMatrix n s e p m X := by
  rw [isTSPPRIMatrix_def, ← isPosLinearFeasible_tspSESystem_iff]
  rw [isPosLinearFeasible_def, isPosLinearFeasible_def]
  rw [forall_tspPRI_rows n s e p m (fun rowVec rhs ↦ ∑ idx, rowVec idx * flattenMatrix X idx = rhs)]
  rw [sum_priorityIndicator_mul_flattenMatrix p m X]
  exact ⟨fun ⟨hb, _, _, hE1, hE2⟩ ↦ ⟨⟨hb, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, hE1⟩, hE2⟩,
    fun ⟨⟨hb, _, _, hE1⟩, hE2⟩ ↦ ⟨hb, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, hE1, hE2⟩⟩

/-- Every feasible TSP-PRI matrix `X` admits a stacked Sinkhorn marginal matrix `Z` extending
`flattenMatrix X`. -/
theorem exists_marginalMatrix_of_tspPRI {n : ℕ} [NeZero n] {s e p : Fin n} {m : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsTSPPRIMatrix n s e p m X) :
    ∃ Z : Matrix (Fin 2) (Fin (n * n + (0 + 0 + (n + n + 3)))) ℝ,
      (∀ i j, 0 ≤ Z i j) ∧ (∀ j, ∑ i, Z i j = 1) ∧
      (∀ j : Fin (n * n), Z 0 (Fin.castAdd (0 + 0 + (n + n + 3)) j) = flattenMatrix X j) ∧
      (∀ η i, ∑ j, Z i j * stackedMarginalU (tspPRISystem n s e p m) η j =
        stackedMarginalV (tspPRISystem n s e p m) η i) :=
  (isPosLinearFeasible_iff_exists_marginalMatrix (tspPRISystem n s e p m) (flattenMatrix X)
    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)).mp
    (isPosLinearFeasible_tspPRISystem_iff.mpr hX)

end CaseStudyTSP

/-! ### Case Study II: Partial Graph Matching with Outliers -/

section CaseStudyPartialGM

/-- Positive linear constraint system (`n₂ + n₁ + 1` packing, `0` covering, `0` equalities on
`n₁ * n₂` variables) encoding partial graph matching with inlier capacity bound `φ`. -/
def partialGMSystem (n₁ n₂ : ℕ) (φ : ℝ) (hφ : 0 ≤ φ) :
    PosLinearSystem (n₂ + n₁ + 1) 0 0 (n₁ * n₂) where
  A := Matrix.of
    (Fin.addCases (m := n₂ + n₁) (n := 1)
      (Fin.addCases (m := n₂) (n := n₁)
        (fun j idx ↦ if (finProdFinEquiv.symm idx).2 = j then 1 else 0)
        (fun i idx ↦ if (finProdFinEquiv.symm idx).1 = i then 1 else 0))
      (fun _ _ ↦ 1))
  b := Fin.addCases (m := n₂ + n₁) (n := 1) (fun _ ↦ 1) (fun _ ↦ φ)
  C := Matrix.of fun i _ ↦ Fin.elim0 i
  d := Fin.elim0
  E := Matrix.of fun i _ ↦ Fin.elim0 i
  f := Fin.elim0
  A_nonneg := fun row idx ↦ by
    rw [Matrix.of_apply]; revert row; rw [Fin.forall_fin_add]
    refine ⟨?_, fun _ ↦ by simpa only [Fin.addCases_right] using zero_le_one⟩
    rw [Fin.forall_fin_add]
    exact ⟨fun j ↦ by simpa only [Fin.addCases_left] using ite_zero_one_nonneg _,
      fun i ↦ by simpa only [Fin.addCases_left, Fin.addCases_right] using ite_zero_one_nonneg _⟩
  b_nonneg := fun row ↦ by
    revert row; rw [Fin.forall_fin_add]
    exact ⟨fun _ ↦ by simpa only [Fin.addCases_left] using zero_le_one,
      fun _ ↦ by simpa only [Fin.addCases_right] using hφ⟩
  C_nonneg := fun i ↦ Fin.elim0 i
  d_nonneg := fun i ↦ Fin.elim0 i
  E_nonneg := fun i ↦ Fin.elim0 i
  f_nonneg := fun i ↦ Fin.elim0 i

private lemma forall_partialGM_rows (n₁ n₂ : ℕ) (φ : ℝ) (hφ : 0 ≤ φ)
    (P : (Fin (n₁ * n₂) → ℝ) → ℝ → Prop) :
    (∀ row : Fin (n₂ + n₁ + 1),
      P ((partialGMSystem n₁ n₂ φ hφ).A row) ((partialGMSystem n₁ n₂ φ hφ).b row)) ↔
      (∀ j : Fin n₂, P (fun idx ↦ if (finProdFinEquiv.symm idx).2 = j then 1 else 0) 1) ∧
      (∀ i : Fin n₁, P (fun idx ↦ if (finProdFinEquiv.symm idx).1 = i then 1 else 0) 1) ∧
      P (fun _ ↦ 1) φ := by
  rw [Fin.forall_fin_add, Fin.forall_fin_one, Fin.forall_fin_add]
  simp only [partialGMSystem, matrix_of_apply_row, Fin.addCases_left, Fin.addCases_right]
  tauto

/-- Positive linear feasibility of `partialGMSystem n₁ n₂ φ hφ` at `flattenMatrix X` is
equivalent to continuous partial graph matching feasibility `IsPartialGMMatrix n₁ n₂ φ X`. -/
theorem isPosLinearFeasible_partialGMSystem_iff {n₁ n₂ : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {X : Matrix (Fin n₁) (Fin n₂) ℝ} :
    IsPosLinearFeasible (partialGMSystem n₁ n₂ φ hφ) (flattenMatrix X) ↔
      IsPartialGMMatrix n₁ n₂ φ X := by
  rw [isPosLinearFeasible_def, isPartialGMMatrix_def, flattenMatrix_bounds_iff]
  rw [forall_partialGM_rows n₁ n₂ φ hφ
    (fun rowVec rhs ↦ ∑ idx, rowVec idx * flattenMatrix X idx ≤ rhs)]
  simp only [sum_colIndicator_mul_flattenMatrix, sum_rowIndicator_mul_flattenMatrix,
    sum_one_mul_flattenMatrix]
  exact ⟨fun ⟨hb, hpack, _, _⟩ ↦ ⟨hb, hpack⟩,
    fun ⟨hb, hpack⟩ ↦ ⟨hb, hpack, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩

/-- Every feasible partial graph matching matrix `X` admits a stacked Sinkhorn marginal matrix `Z`
extending `flattenMatrix X`. -/
theorem exists_marginalMatrix_of_partialGM {n₁ n₂ : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {X : Matrix (Fin n₁) (Fin n₂) ℝ} (hX : IsPartialGMMatrix n₁ n₂ φ X) :
    ∃ Z : Matrix (Fin 2) (Fin (n₁ * n₂ + (n₂ + n₁ + 1 + 0 + 0))) ℝ,
      (∀ i j, 0 ≤ Z i j) ∧ (∀ j, ∑ i, Z i j = 1) ∧
      (∀ j : Fin (n₁ * n₂), Z 0 (Fin.castAdd (n₂ + n₁ + 1 + 0 + 0) j) = flattenMatrix X j) ∧
      (∀ η i, ∑ j, Z i j * stackedMarginalU (partialGMSystem n₁ n₂ φ hφ) η j =
        stackedMarginalV (partialGMSystem n₁ n₂ φ hφ) η i) :=
  (isPosLinearFeasible_iff_exists_marginalMatrix (partialGMSystem n₁ n₂ φ hφ) (flattenMatrix X)
    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)).mp
    ((isPosLinearFeasible_partialGMSystem_iff hφ).mpr hX)

end CaseStudyPartialGM

/-! ### Case Study III: Predictive Portfolio Allocation -/

section CaseStudyPortfolio

/-- Positive linear constraint system (`0` packing, `1` covering, `1` equality on `n` variables)
encoding the portfolio allocation constraints `∑_{i ∈ C} x_i ≥ p` and `∑_i x_i = 1`. -/
def portfolioSystem (n : ℕ) (C : Finset (Fin n)) (p : ℝ) (hp : 0 ≤ p) :
    PosLinearSystem 0 1 1 n where
  A := Matrix.of fun i _ ↦ Fin.elim0 i
  b := Fin.elim0
  C := Matrix.of fun _ i ↦ if i ∈ C then 1 else 0
  d := fun _ ↦ p
  E := Matrix.of fun _ _ ↦ 1
  f := fun _ ↦ 1
  A_nonneg := fun i ↦ Fin.elim0 i
  b_nonneg := fun i ↦ Fin.elim0 i
  C_nonneg := fun _ i ↦ by rw [Matrix.of_apply]; exact ite_zero_one_nonneg _
  d_nonneg := fun _ ↦ hp
  E_nonneg := fun _ _ ↦ zero_le_one
  f_nonneg := fun _ ↦ zero_le_one

/-- Entrywise evaluation of the covering matrix `C` of `portfolioSystem`. -/
@[simp]
theorem portfolioSystem_C_apply (n : ℕ) (C : Finset (Fin n)) (p : ℝ) (hp : 0 ≤ p)
    (i : Fin 1) (j : Fin n) :
    (portfolioSystem n C p hp).C i j = if j ∈ C then 1 else 0 := by rfl

/-- Entrywise evaluation of the covering lower bound `d` of `portfolioSystem`. -/
@[simp]
theorem portfolioSystem_d_apply (n : ℕ) (C : Finset (Fin n)) (p : ℝ) (hp : 0 ≤ p) (i : Fin 1) :
    (portfolioSystem n C p hp).d i = p := by rfl

/-- Entrywise evaluation of the equality matrix `E` of `portfolioSystem`. -/
@[simp]
theorem portfolioSystem_E_apply (n : ℕ) (C : Finset (Fin n)) (p : ℝ) (hp : 0 ≤ p)
    (i : Fin 1) (j : Fin n) :
    (portfolioSystem n C p hp).E i j = 1 := by rfl

/-- Entrywise evaluation of the equality target `f` of `portfolioSystem`. -/
@[simp]
theorem portfolioSystem_f_apply (n : ℕ) (C : Finset (Fin n)) (p : ℝ) (hp : 0 ≤ p) (i : Fin 1) :
    (portfolioSystem n C p hp).f i = 1 := by rfl

/-- Positive linear feasibility of `portfolioSystem n C p hp` at `x` is equivalent to
portfolio feasibility `IsPortfolioFeasible n C p x`. -/
theorem isPosLinearFeasible_portfolioSystem_iff {n : ℕ} {C : Finset (Fin n)} {p : ℝ}
    (hp : 0 ≤ p) {x : Fin n → ℝ} :
    IsPosLinearFeasible (portfolioSystem n C p hp) x ↔ IsPortfolioFeasible n C p x := by
  rw [isPosLinearFeasible_def, isPortfolioFeasible_def, Fin.forall_fin_one, Fin.forall_fin_one]
  simp only [portfolioSystem_C_apply, portfolioSystem_d_apply, portfolioSystem_E_apply,
    portfolioSystem_f_apply, one_mul, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  exact ⟨fun ⟨hb, _, hc, he⟩ ↦ ⟨hb, he, hc⟩,
    fun ⟨hb, he, hc⟩ ↦ ⟨hb, fun i ↦ Fin.elim0 i, hc, he⟩⟩

/-- When `0 < p` and `p ≤ (C.card : ℝ)`, every feasible portfolio `x` admits a stacked Sinkhorn
marginal matrix `Z` extending `x`. -/
theorem exists_marginalMatrix_of_portfolioFeasible {n : ℕ} {C : Finset (Fin n)} {p : ℝ}
    (hp_pos : 0 < p) (hp_card : p ≤ (C.card : ℝ))
    {x : Fin n → ℝ} (hx : IsPortfolioFeasible n C p x) :
    ∃ Z : Matrix (Fin 2) (Fin (n + (0 + 1 + 1))) ℝ,
      (∀ i j, 0 ≤ Z i j) ∧ (∀ j, ∑ i, Z i j = 1) ∧
      (∀ j : Fin n, Z 0 (Fin.castAdd (0 + 1 + 1) j) = x j) ∧
      (∀ η i, ∑ j, Z i j * stackedMarginalU (portfolioSystem n C p hp_pos.le) η j =
        stackedMarginalV (portfolioSystem n C p hp_pos.le) η i) := by
  refine (isPosLinearFeasible_iff_exists_marginalMatrix (portfolioSystem n C p hp_pos.le) x
    ?_ ?_).mp ((isPosLinearFeasible_portfolioSystem_iff hp_pos.le).mpr hx)
  · rw [Fin.forall_fin_one]; exact hp_pos
  · rw [Fin.forall_fin_one]
    simp only [portfolioSystem_d_apply, portfolioSystem_C_apply, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact hp_card

/-- Existence of a feasible portfolio `x` and a realizing stacked Sinkhorn marginal matrix `Z` for
the S&P 500 tech-giant benchmark (`n = 494`, `|C| = 6`, preference threshold `p = 1 / 2`). -/
theorem exists_marginalMatrix_sp500_benchmark {C : Finset (Fin 494)} (hC : C.card = 6) :
    ∃ (x : Fin 494 → ℝ) (Z : Matrix (Fin 2) (Fin (494 + (0 + 1 + 1))) ℝ),
      IsPortfolioFeasible 494 C (1 / 2) x ∧
      (∀ i j, 0 ≤ Z i j) ∧ (∀ j, ∑ i, Z i j = 1) ∧
      (∀ j : Fin 494, Z 0 (Fin.castAdd (0 + 1 + 1) j) = x j) ∧
      (∀ η i, ∑ j, Z i j * stackedMarginalU (portfolioSystem 494 C (1 / 2) (by norm_num)) η j =
        stackedMarginalV (portfolioSystem 494 C (1 / 2) (by norm_num)) η i) := by
  obtain ⟨x, hx⟩ := exists_portfolioFeasible_sp500_benchmark hC
  obtain ⟨Z, hZ⟩ := exists_marginalMatrix_of_portfolioFeasible (by norm_num)
    (by rw [hC]; norm_num) hx
  exact ⟨x, Z, hx, hZ⟩

end CaseStudyPortfolio

end Papers.arxiv_2407_13917
