module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jan Pablo Burgard, Maria Eduarda Pinheiro, and Martin
Schmidt, "Mixed-Integer Linear Optimization for Cardinality-Constrained Random
Forests", arXiv:2405.09832 (2024-05-16), https://arxiv.org/abs/2405.09832.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2405_09832/README.md. -/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# MILP Formulation for Cardinality-Constrained Random Forests

Formalization of the mixed-integer linear programming formulation for cardinality-constrained
random forests (`C^2RF`) on binary classification matrices with entries in `{-1, 1}`, including
majority-vote reduction under equal tree weights, valid linear big-`M` sufficiency and sharpness,
and automatic satisfaction of the auxiliary deviation bound `\bar{\eta}` at optimality.

## Main declarations

- **Tree classification matrix and majority vote**: `IsSignMatrix`, `treeCol`, `majorityVoteScore`,
  `majorityVotePred`, `dotProduct_const_treeCol`, `zero_lt_dotProduct_const_iff`,
  `dotProduct_const_lt_zero_iff`.
- **Big-`M` MILP formulation and margin implications**: `etaUpperBound`, `validBigM`,
  `IsFeasibleC2RF`, `IsOptimalC2RF`, `abs_sum_sub_le_eta`,
  `eta_eq_abs_sum_sub_of_isOptimalC2RF`, `c2rfProgram`, `c2rfProgram_isMIPFeasible_iff`,
  `marginBigM_iff_satisfiesLowerBigM`, `IsFeasibleC2RF.eq_one_of_one_le`,
  `IsFeasibleC2RF.eq_zero_of_le_neg_one`, `IsFeasibleC2RF.eq_one_iff_one_le`,
  `IsFeasibleC2RF.eq_zero_iff_le_neg_one`, `IsFeasibleC2RF.dotProduct_le_neg_one_or_one_le`.
- **Big-`M` validity and sharpness**: `IsIndicatorFeasibleC2RF`, `IsIndicatorOptimalC2RF`,
  `neg_sum_le_dotProduct_treeCol`, `dotProduct_treeCol_le_sum`, `neg_mul_le_dotProduct_treeCol`,
  `dotProduct_treeCol_le_mul`, `isFeasibleC2RF_of_ge_validBigM_iff_indicator`,
  `isFeasibleC2RF_validBigM_iff_indicator`, `isFeasibleC2RF_validBigM_iff_of_ge`,
  `isOptimalC2RF_validBigM_iff_of_ge`, `not_isIndicatorFeasibleC2RF_of_mul_lt_one`,
  `exists_cut_off_of_lt_validBigM`, `exists_optimal_cut_off_of_lt_validBigM`.
- **Deviation upper bound without explicit upper constraint**: `IsFeasibleC2RFUnboundedEta`,
  `IsOptimalC2RFUnboundedEta`, `eta_eq_abs_sum_sub_of_isOptimalC2RFUnboundedEta`,
  `eta_le_etaUpperBound_of_isOptimalC2RFUnboundedEta`,
  `isOptimalC2RFUnboundedEta_iff_isOptimalC2RF`.

## Source correspondence

Corresponds to `MILP-formulation.tex`:
`\label{sec:MILP-formulation}`, and
`\label{propeta}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_09832

open Optimization

/-! ### Sign-entry tree classification matrix and majority vote -/

section TreeMatrixAndMajorityVote

/-- A `t × m` real matrix `R` is a sign-entry tree classification matrix if every entry
`R j i` belongs to `{-1, 1}`, recording the class label assigned by tree `j` to point `i`. -/
def IsSignMatrix {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) : Prop :=
  ∀ j : Fin t, ∀ i : Fin m, R j i = -1 ∨ R j i = 1

lemma isSignMatrix_def {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) :
    IsSignMatrix R = (∀ j : Fin t, ∀ i : Fin m, R j i = -1 ∨ R j i = 1) := rfl

@[simp, grind =]
lemma isSignMatrix_iff {t m : ℕ} {R : Matrix (Fin t) (Fin m) ℝ} :
    IsSignMatrix R ↔ ∀ j : Fin t, ∀ i : Fin m, R j i = -1 ∨ R j i = 1 := Iff.rfl

/-- Every entry of a sign-entry classification matrix is at least `-1`. -/
theorem IsSignMatrix.neg_one_le {t m : ℕ} {R : Matrix (Fin t) (Fin m) ℝ}
    (hR : IsSignMatrix R) (j : Fin t) (i : Fin m) : -1 ≤ R j i := by
  rcases hR j i with h | h <;> linarith

/-- Every entry of a sign-entry classification matrix is at most `1`. -/
theorem IsSignMatrix.le_one {t m : ℕ} {R : Matrix (Fin t) (Fin m) ℝ}
    (hR : IsSignMatrix R) (j : Fin t) (i : Fin m) : R j i ≤ 1 := by
  rcases hR j i with h | h <;> linarith

/-- Every entry of a sign-entry classification matrix has absolute value `1`. -/
theorem IsSignMatrix.abs_eq_one {t m : ℕ} {R : Matrix (Fin t) (Fin m) ℝ}
    (hR : IsSignMatrix R) (j : Fin t) (i : Fin m) : |R j i| = 1 := by
  rcases hR j i with h | h <;> simp [h]

/-- Every entry of a sign-entry classification matrix squares to `1`. -/
theorem IsSignMatrix.sq_eq_one {t m : ℕ} {R : Matrix (Fin t) (Fin m) ℝ}
    (hR : IsSignMatrix R) (j : Fin t) (i : Fin m) : R j i ^ 2 = 1 := by
  rcases hR j i with h | h <;> simp [h]

/-- The `i`-th column of the tree classification matrix `R : Matrix (Fin t) (Fin m) ℝ`,
giving the classifications of unlabeled point `i` across all `t` trees. -/
abbrev treeCol {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (i : Fin m) : Fin t → ℝ :=
  fun j ↦ R j i

/-- Unweighted majority-vote score `∑ j, R j i` of unlabeled point `i` across all `t` trees. -/
def majorityVoteScore {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin t, R j i

lemma majorityVoteScore_def {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (i : Fin m) :
    majorityVoteScore R i = ∑ j : Fin t, R j i := rfl

@[simp, grind =]
lemma majorityVoteScore_apply {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (i : Fin m) :
    majorityVoteScore R i = ∑ j : Fin t, R j i := rfl

/-- Boolean majority-vote prediction for point `i`, true iff `0 < majorityVoteScore R i`. -/
noncomputable def majorityVotePred {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (i : Fin m) : Bool :=
  decide (0 < majorityVoteScore R i)

lemma majorityVotePred_def {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (i : Fin m) :
    majorityVotePred R i = decide (0 < majorityVoteScore R i) := rfl

@[simp, grind =]
lemma majorityVotePred_eq_true_iff {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (i : Fin m) :
    majorityVotePred R i = true ↔ 0 < majorityVoteScore R i := by
  rw [majorityVotePred_def, decide_eq_true_eq]

@[simp, grind =]
lemma majorityVotePred_eq_false_iff {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (i : Fin m) :
    majorityVotePred R i = false ↔ majorityVoteScore R i ≤ 0 := by
  rw [majorityVotePred_def, decide_eq_false_iff_not, not_lt]

/-- Equal-weight reduction: when all tree weights equal `c`, the weighted vote `α ⬝ᵥ treeCol R i`
equals `c * majorityVoteScore R i`. -/
theorem dotProduct_const_treeCol {t m : ℕ} {R : Matrix (Fin t) (Fin m) ℝ}
    {α : Fin t → ℝ} {c : ℝ} (hα : ∀ j : Fin t, α j = c) (i : Fin m) :
    dotProduct α (treeCol R i) = c * majorityVoteScore R i := by
  simp only [dotProduct, treeCol, hα, majorityVoteScore_apply, Finset.mul_sum]

/-- When all tree weights equal a positive constant `c > 0`, positive weighted vote coincides with
positive majority-vote score. -/
theorem zero_lt_dotProduct_const_iff {t m : ℕ} {R : Matrix (Fin t) (Fin m) ℝ}
    {α : Fin t → ℝ} {c : ℝ} (hc : 0 < c) (hα : ∀ j : Fin t, α j = c) (i : Fin m) :
    0 < dotProduct α (treeCol R i) ↔ 0 < majorityVoteScore R i := by
  rw [dotProduct_const_treeCol hα i, mul_pos_iff_of_pos_left hc]

/-- When all tree weights equal a positive constant `c > 0`, negative weighted vote coincides with
negative majority-vote score. -/
theorem dotProduct_const_lt_zero_iff {t m : ℕ} {R : Matrix (Fin t) (Fin m) ℝ}
    {α : Fin t → ℝ} {c : ℝ} (hc : 0 < c) (hα : ∀ j : Fin t, α j = c) (i : Fin m) :
    dotProduct α (treeCol R i) < 0 ↔ majorityVoteScore R i < 0 := by
  rw [dotProduct_const_treeCol hα i, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hc, neg_pos]

end TreeMatrixAndMajorityVote

/-! ### Big-`M` MILP formulation and margin implications -/

section MILPFormulation

/-- Redundant upper bound `max λ (m - λ)` (in `ℝ`) on the cardinality-deviation variable `η` for
`m` unlabeled points and target positive count `λ`. -/
def etaUpperBound (m lam : ℕ) : ℝ :=
  max (lam : ℝ) ((m : ℝ) - (lam : ℝ))

lemma etaUpperBound_def (m lam : ℕ) :
    etaUpperBound m lam = max (lam : ℝ) ((m : ℝ) - (lam : ℝ)) := rfl

@[simp, grind =]
lemma etaUpperBound_apply (m lam : ℕ) :
    etaUpperBound m lam = max (lam : ℝ) ((m : ℝ) - (lam : ℝ)) := rfl

/-- The deviation upper bound `etaUpperBound m lam` is nonnegative. -/
theorem etaUpperBound_nonneg (m lam : ℕ) : 0 ≤ etaUpperBound m lam :=
  le_max_of_le_left (Nat.cast_nonneg lam)

private lemma sum_nonneg_of_isBinaryVec {m : ℕ} {z : Fin m → ℝ} (hz : IsBinaryVec z) :
    0 ≤ ∑ i : Fin m, z i :=
  Finset.sum_nonneg fun i _ ↦ (hz i).nonneg

private lemma sum_le_of_isBinaryVec {m : ℕ} {z : Fin m → ℝ} (hz : IsBinaryVec z) :
    ∑ i : Fin m, z i ≤ (m : ℝ) := by
  calc
    ∑ i : Fin m, z i ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hz i).le_one
    _ = (m : ℝ) := by simp

/-- For any binary vector `z : Fin m → ℝ`, the absolute cardinality deviation
`|(∑ i, z i) - lam|` is bounded above by `etaUpperBound m lam`. -/
theorem abs_sum_sub_le_etaUpperBound {m lam : ℕ} {z : Fin m → ℝ} (hz : IsBinaryVec z) :
    |(∑ i : Fin m, z i) - (lam : ℝ)| ≤ etaUpperBound m lam := by
  have h0 : 0 ≤ ∑ i : Fin m, z i := sum_nonneg_of_isBinaryVec hz
  have hm : ∑ i : Fin m, z i ≤ (m : ℝ) := sum_le_of_isBinaryVec hz
  have hL : (lam : ℝ) ≤ etaUpperBound m lam := le_max_left _ _
  have hR : (m : ℝ) - (lam : ℝ) ≤ etaUpperBound m lam := le_max_right _ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Valid big-`M` threshold `u * t + 1` linear in the number of trees `t` and weight upper bound
`u`. -/
def validBigM (t : ℕ) (u : ℝ) : ℝ := u * (t : ℝ) + 1

lemma validBigM_def (t : ℕ) (u : ℝ) : validBigM t u = u * (t : ℝ) + 1 := rfl

@[simp, grind =]
lemma validBigM_apply (t : ℕ) (u : ℝ) : validBigM t u = u * (t : ℝ) + 1 := rfl

/-- Whenever `0 ≤ u`, `validBigM t u ≥ 1`. -/
theorem one_le_validBigM {t : ℕ} {u : ℝ} (hu : 0 ≤ u) : 1 ≤ validBigM t u := by
  rw [validBigM_apply]
  linarith [mul_nonneg hu (Nat.cast_nonneg t)]

/-- Feasibility predicate for the cardinality-constrained random forest MILP with classification
matrix `R`, positive-class target `lam`, weight bounds `ℓ, u`, big-`M` parameter `M`, and
decision variables `(α, η, z)`. -/
def IsFeasibleC2RF {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ) (ℓ u M : ℝ)
    (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, dotProduct α (treeCol R i) ≤ -1 + z i * M) ∧
    (∀ i : Fin m, 1 - (1 - z i) * M ≤ dotProduct α (treeCol R i)) ∧
    ((lam : ℝ) - η ≤ ∑ i : Fin m, z i ∧ ∑ i : Fin m, z i ≤ (lam : ℝ) + η) ∧
    (∀ j : Fin t, ℓ ≤ α j ∧ α j ≤ u) ∧
    (0 ≤ η ∧ η ≤ etaUpperBound m lam) ∧
    IsBinaryVec z

lemma isFeasibleC2RF_def {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ) (ℓ u M : ℝ)
    (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) :
    IsFeasibleC2RF R lam ℓ u M α η z =
      ((∀ i : Fin m, dotProduct α (treeCol R i) ≤ -1 + z i * M) ∧
        (∀ i : Fin m, 1 - (1 - z i) * M ≤ dotProduct α (treeCol R i)) ∧
        ((lam : ℝ) - η ≤ ∑ i : Fin m, z i ∧ ∑ i : Fin m, z i ≤ (lam : ℝ) + η) ∧
        (∀ j : Fin t, ℓ ≤ α j ∧ α j ≤ u) ∧
        (0 ≤ η ∧ η ≤ etaUpperBound m lam) ∧
        IsBinaryVec z) := rfl

@[simp, grind =]
lemma isFeasibleC2RF_iff {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ) (ℓ u M : ℝ)
    (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) :
    IsFeasibleC2RF R lam ℓ u M α η z ↔
      (∀ i : Fin m, dotProduct α (treeCol R i) ≤ -1 + z i * M) ∧
        (∀ i : Fin m, 1 - (1 - z i) * M ≤ dotProduct α (treeCol R i)) ∧
        ((lam : ℝ) - η ≤ ∑ i : Fin m, z i ∧ ∑ i : Fin m, z i ≤ (lam : ℝ) + η) ∧
        (∀ j : Fin t, ℓ ≤ α j ∧ α j ≤ u) ∧
        (0 ≤ η ∧ η ≤ etaUpperBound m lam) ∧
        IsBinaryVec z := Iff.rfl

section FeasibleProjections
variable {t m lam : ℕ} {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u M : ℝ}
  {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ}

/-- Upper big-`M` margin inequality `α ⬝ᵥ treeCol R i ≤ -1 + z i * M` for feasible points. -/
theorem IsFeasibleC2RF.upper_margin (h : IsFeasibleC2RF R lam ℓ u M α η z) (i : Fin m) :
    dotProduct α (treeCol R i) ≤ -1 + z i * M :=
  h.1 i

/-- Lower big-`M` margin inequality `1 - (1 - z i) * M ≤ α ⬝ᵥ treeCol R i` for feasible points. -/
theorem IsFeasibleC2RF.lower_margin (h : IsFeasibleC2RF R lam ℓ u M α η z) (i : Fin m) :
    1 - (1 - z i) * M ≤ dotProduct α (treeCol R i) :=
  h.2.1 i

/-- Cardinality-deviation bounds `lam - η ≤ ∑ i, z i ≤ lam + η` for feasible points. -/
theorem IsFeasibleC2RF.card_bounds (h : IsFeasibleC2RF R lam ℓ u M α η z) :
    (lam : ℝ) - η ≤ ∑ i : Fin m, z i ∧ ∑ i : Fin m, z i ≤ (lam : ℝ) + η :=
  h.2.2.1

/-- Tree-weight box bounds `ℓ ≤ α j ≤ u` for feasible points. -/
theorem IsFeasibleC2RF.weight_bounds (h : IsFeasibleC2RF R lam ℓ u M α η z) (j : Fin t) :
    ℓ ≤ α j ∧ α j ≤ u :=
  h.2.2.2.1 j

/-- Deviation variable bounds `0 ≤ η ≤ etaUpperBound m lam` for feasible points. -/
theorem IsFeasibleC2RF.eta_bounds (h : IsFeasibleC2RF R lam ℓ u M α η z) :
    0 ≤ η ∧ η ≤ etaUpperBound m lam :=
  h.2.2.2.2.1

/-- Binary integrality `IsBinaryVec z` for feasible points. -/
theorem IsFeasibleC2RF.isBinaryVec (h : IsFeasibleC2RF R lam ℓ u M α η z) :
    IsBinaryVec z :=
  h.2.2.2.2.2

/-- Every feasible point satisfies `|(∑ i, z i) - lam| ≤ η`. -/
theorem abs_sum_sub_le_eta (h : IsFeasibleC2RF R lam ℓ u M α η z) :
    |(∑ i : Fin m, z i) - (lam : ℝ)| ≤ η := by
  rcases h.card_bounds with ⟨hLo, hHi⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end FeasibleProjections

/-- Optimality predicate for the cardinality-constrained random forest MILP: `(α, η, z)` is
feasible and minimizes `η` among all feasible points. -/
def IsOptimalC2RF {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ) (ℓ u M : ℝ)
    (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) : Prop :=
  IsFeasibleC2RF R lam ℓ u M α η z ∧
    ∀ α' η' z', IsFeasibleC2RF R lam ℓ u M α' η' z' → η ≤ η'

lemma isOptimalC2RF_def {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ) (ℓ u M : ℝ)
    (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) :
    IsOptimalC2RF R lam ℓ u M α η z =
      (IsFeasibleC2RF R lam ℓ u M α η z ∧
        ∀ α' η' z', IsFeasibleC2RF R lam ℓ u M α' η' z' → η ≤ η') := rfl

@[simp, grind =]
lemma isOptimalC2RF_iff {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ) (ℓ u M : ℝ)
    (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) :
    IsOptimalC2RF R lam ℓ u M α η z ↔
      IsFeasibleC2RF R lam ℓ u M α η z ∧
        ∀ α' η' z', IsFeasibleC2RF R lam ℓ u M α' η' z' → η ≤ η' := Iff.rfl

/-- At every optimal solution `(α, η, z)` of the cardinality-constrained random forest MILP, the
deviation variable equals `|(∑ i, z i) - lam|`. -/
theorem eta_eq_abs_sum_sub_of_isOptimalC2RF {t m lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u M : ℝ} {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ}
    (hOpt : IsOptimalC2RF R lam ℓ u M α η z) :
    η = |(∑ i : Fin m, z i) - (lam : ℝ)| := by
  have hLe : |(∑ i : Fin m, z i) - (lam : ℝ)| ≤ η := abs_sum_sub_le_eta hOpt.1
  let η' : ℝ := |(∑ i : Fin m, z i) - (lam : ℝ)|
  have hCard : (lam : ℝ) - η' ≤ ∑ i : Fin m, z i ∧ ∑ i : Fin m, z i ≤ (lam : ℝ) + η' := by
    have hAbs := abs_le.mp (le_rfl : |(∑ i : Fin m, z i) - (lam : ℝ)| ≤ η')
    exact ⟨by linarith, by linarith⟩
  have hFeas' : IsFeasibleC2RF R lam ℓ u M α η' z :=
    ⟨hOpt.1.upper_margin, hOpt.1.lower_margin, hCard, hOpt.1.weight_bounds,
      ⟨abs_nonneg _, abs_sum_sub_le_etaUpperBound hOpt.1.isBinaryVec⟩, hOpt.1.isBinaryVec⟩
  exact le_antisymm (hOpt.2 α η' z hFeas') hLe

/-- Canonical `MixedBinaryProgram` representation of the cardinality-constrained random forest
MILP with binary vector `z : Fin m → ℝ` and continuous variables `(α, η) : (Fin t → ℝ) × ℝ`. -/
def c2rfProgram {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ) (ℓ u M : ℝ) :
    MixedBinaryProgram (Fin m) ((Fin t → ℝ) × ℝ) where
  obj := fun _ p ↦ p.2
  constraintSet :=
    {q | (∀ i : Fin m, dotProduct q.2.1 (treeCol R i) ≤ -1 + q.1 i * M) ∧
      (∀ i : Fin m, 1 - (1 - q.1 i) * M ≤ dotProduct q.2.1 (treeCol R i)) ∧
      ((lam : ℝ) - q.2.2 ≤ ∑ i : Fin m, q.1 i ∧ ∑ i : Fin m, q.1 i ≤ (lam : ℝ) + q.2.2) ∧
      (∀ j : Fin t, ℓ ≤ q.2.1 j ∧ q.2.1 j ≤ u) ∧
      (0 ≤ q.2.2 ∧ q.2.2 ≤ etaUpperBound m lam)}

lemma c2rfProgram_obj_apply {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ) (ℓ u M : ℝ)
    (z : Fin m → ℝ) (α : Fin t → ℝ) (η : ℝ) :
    (c2rfProgram R lam ℓ u M).obj z (α, η) = η := rfl

/-- Exact equivalence between MIP feasibility of `c2rfProgram` and `IsFeasibleC2RF`. -/
theorem c2rfProgram_isMIPFeasible_iff {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ)
    (ℓ u M : ℝ) (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) :
    (c2rfProgram R lam ℓ u M).IsMIPFeasible z (α, η) ↔
      IsFeasibleC2RF R lam ℓ u M α η z := by
  simp only [MixedBinaryProgram.isMIPFeasible_iff, MixedBinaryProgram.constraints_iff,
    c2rfProgram, Set.mem_ofPred_eq, isFeasibleC2RF_iff]
  tauto

/-- Equivalence between `c2rfProgram` minimality + MIP feasibility and `IsOptimalC2RF`. -/
theorem c2rfProgram_isMinOn_iff_isOptimalC2RF {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ)
    (lam : ℕ) (ℓ u M : ℝ) (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) :
    (IsMinOn (fun p ↦ (c2rfProgram R lam ℓ u M).obj p.1 p.2)
        (c2rfProgram R lam ℓ u M).mipFeasibleSet (z, (α, η)) ∧
      (c2rfProgram R lam ℓ u M).IsMIPFeasible z (α, η)) ↔
      IsOptimalC2RF R lam ℓ u M α η z := by
  simp only [isMinOn_iff, MixedBinaryProgram.mem_mipFeasibleSet_iff, c2rfProgram_obj_apply,
    isOptimalC2RF_iff]
  constructor
  · rintro ⟨hMin, hFeas⟩
    refine ⟨(c2rfProgram_isMIPFeasible_iff R lam ℓ u M α η z).mp hFeas, fun α' η' z' hFeas' ↦ ?_⟩
    exact hMin (z', (α', η')) ((c2rfProgram_isMIPFeasible_iff R lam ℓ u M α' η' z').mpr hFeas')
  · rintro ⟨hFeas, hMin⟩
    refine ⟨?_, (c2rfProgram_isMIPFeasible_iff R lam ℓ u M α η z).mpr hFeas⟩
    rintro ⟨z', ⟨α', η'⟩⟩ hFeas'
    exact hMin α' η' z' ((c2rfProgram_isMIPFeasible_iff R lam ℓ u M α' η' z').mp hFeas')

/-- Exact equivalence between the big-`M` margin inequalities for point `i` and
`SatisfiesLowerBigM 1 (dotProduct α (treeCol R i)) 2 M M (z i)`. -/
theorem marginBigM_iff_satisfiesLowerBigM {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ)
    (M : ℝ) (α : Fin t → ℝ) (z : Fin m → ℝ) (i : Fin m) :
    (dotProduct α (treeCol R i) ≤ -1 + z i * M ∧
      1 - (1 - z i) * M ≤ dotProduct α (treeCol R i)) ↔
      SatisfiesLowerBigM 1 (dotProduct α (treeCol R i)) 2 M M (z i) := by
  simp only [satisfiesLowerBigM_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

section MarginImplications
variable {t m lam : ℕ} {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u M : ℝ}
  {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ}

/-- Every feasible point satisfies
`SatisfiesLowerBigM 1 (dotProduct α (treeCol R i)) 2 M M (z i)`. -/
theorem IsFeasibleC2RF.satisfiesLowerBigM (h : IsFeasibleC2RF R lam ℓ u M α η z) (i : Fin m) :
    SatisfiesLowerBigM 1 (dotProduct α (treeCol R i)) 2 M M (z i) :=
  (marginBigM_iff_satisfiesLowerBigM R M α z i).mp ⟨h.upper_margin i, h.lower_margin i⟩

/-- For a feasible point, `z i = 1 ↔ 1 ≤ dotProduct α (treeCol R i)`. -/
theorem IsFeasibleC2RF.eq_one_iff_one_le (h : IsFeasibleC2RF R lam ℓ u M α η z) (i : Fin m) :
    z i = 1 ↔ 1 ≤ dotProduct α (treeCol R i) :=
  (h.satisfiesLowerBigM i).eq_one_iff_le_of_pos (by norm_num) (h.isBinaryVec i)

/-- For a feasible point, `1 ≤ dotProduct α (treeCol R i)` implies `z i = 1`. -/
theorem IsFeasibleC2RF.eq_one_of_one_le (h : IsFeasibleC2RF R lam ℓ u M α η z) {i : Fin m}
    (hi : 1 ≤ dotProduct α (treeCol R i)) : z i = 1 :=
  (h.eq_one_iff_one_le i).mpr hi

/-- For a feasible point, `z i = 0 ↔ dotProduct α (treeCol R i) ≤ -1`. -/
theorem IsFeasibleC2RF.eq_zero_iff_le_neg_one (h : IsFeasibleC2RF R lam ℓ u M α η z)
    (i : Fin m) :
    z i = 0 ↔ dotProduct α (treeCol R i) ≤ -1 := by
  rcases h.isBinaryVec i with hz0 | hz1
  · have hUpper := h.upper_margin i
    rw [hz0, zero_mul, add_zero] at hUpper
    simp [hz0, hUpper]
  · have hLower := h.lower_margin i
    rw [hz1, sub_self, zero_mul, sub_zero] at hLower
    constructor
    · intro h01; norm_num [hz1] at h01
    · intro hNeg; linarith

/-- For a feasible point, `dotProduct α (treeCol R i) ≤ -1` implies `z i = 0`. -/
theorem IsFeasibleC2RF.eq_zero_of_le_neg_one (h : IsFeasibleC2RF R lam ℓ u M α η z) {i : Fin m}
    (hi : dotProduct α (treeCol R i) ≤ -1) : z i = 0 :=
  (h.eq_zero_iff_le_neg_one i).mpr hi

/-- No feasible point can have `-1 < dotProduct α (treeCol R i) < 1`: every weighted vote satisfies
`dotProduct α (treeCol R i) ≤ -1` or `1 ≤ dotProduct α (treeCol R i)`. -/
theorem IsFeasibleC2RF.dotProduct_le_neg_one_or_one_le (h : IsFeasibleC2RF R lam ℓ u M α η z)
    (i : Fin m) :
    dotProduct α (treeCol R i) ≤ -1 ∨ 1 ≤ dotProduct α (treeCol R i) := by
  by_contra hStrip
  push Not at hStrip
  exact not_satisfiesLowerBigM_of_strip ⟨by linarith [hStrip.1], hStrip.2⟩
    (h.isBinaryVec i) (h.satisfiesLowerBigM i)

end MarginImplications

end MILPFormulation

/-! ### Big-`M` validity and sharpness -/

section BigMValidity

/-- Big-`M`-free disjunctive margin feasibility predicate for cardinality-constrained random
forests: replacing the big-`M` inequalities with exact implications from `z i = 0` and
`z i = 1`. -/
def IsIndicatorFeasibleC2RF {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ) (ℓ u : ℝ)
    (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, (z i = 0 → dotProduct α (treeCol R i) ≤ -1) ∧
    (z i = 1 → 1 ≤ dotProduct α (treeCol R i))) ∧
    ((lam : ℝ) - η ≤ ∑ i : Fin m, z i ∧ ∑ i : Fin m, z i ≤ (lam : ℝ) + η) ∧
    (∀ j : Fin t, ℓ ≤ α j ∧ α j ≤ u) ∧
    (0 ≤ η ∧ η ≤ etaUpperBound m lam) ∧
    IsBinaryVec z

lemma isIndicatorFeasibleC2RF_def {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ) (ℓ u : ℝ)
    (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) :
    IsIndicatorFeasibleC2RF R lam ℓ u α η z =
      ((∀ i : Fin m, (z i = 0 → dotProduct α (treeCol R i) ≤ -1) ∧
        (z i = 1 → 1 ≤ dotProduct α (treeCol R i))) ∧
        ((lam : ℝ) - η ≤ ∑ i : Fin m, z i ∧ ∑ i : Fin m, z i ≤ (lam : ℝ) + η) ∧
        (∀ j : Fin t, ℓ ≤ α j ∧ α j ≤ u) ∧
        (0 ≤ η ∧ η ≤ etaUpperBound m lam) ∧
        IsBinaryVec z) := rfl

@[simp, grind =]
lemma isIndicatorFeasibleC2RF_iff {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ) (ℓ u : ℝ)
    (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) :
    IsIndicatorFeasibleC2RF R lam ℓ u α η z ↔
      (∀ i : Fin m, (z i = 0 → dotProduct α (treeCol R i) ≤ -1) ∧
        (z i = 1 → 1 ≤ dotProduct α (treeCol R i))) ∧
        ((lam : ℝ) - η ≤ ∑ i : Fin m, z i ∧ ∑ i : Fin m, z i ≤ (lam : ℝ) + η) ∧
        (∀ j : Fin t, ℓ ≤ α j ∧ α j ≤ u) ∧
        (0 ≤ η ∧ η ≤ etaUpperBound m lam) ∧
        IsBinaryVec z := Iff.rfl

/-- Optimality predicate for the big-`M`-free disjunctive C$^2$RF formulation. -/
def IsIndicatorOptimalC2RF {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ) (ℓ u : ℝ)
    (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) : Prop :=
  IsIndicatorFeasibleC2RF R lam ℓ u α η z ∧
    ∀ α' η' z', IsIndicatorFeasibleC2RF R lam ℓ u α' η' z' → η ≤ η'

lemma isIndicatorOptimalC2RF_def {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ) (ℓ u : ℝ)
    (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) :
    IsIndicatorOptimalC2RF R lam ℓ u α η z =
      (IsIndicatorFeasibleC2RF R lam ℓ u α η z ∧
        ∀ α' η' z', IsIndicatorFeasibleC2RF R lam ℓ u α' η' z' → η ≤ η') := rfl

@[simp, grind =]
lemma isIndicatorOptimalC2RF_iff {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ) (ℓ u : ℝ)
    (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) :
    IsIndicatorOptimalC2RF R lam ℓ u α η z ↔
      IsIndicatorFeasibleC2RF R lam ℓ u α η z ∧
        ∀ α' η' z', IsIndicatorFeasibleC2RF R lam ℓ u α' η' z' → η ≤ η' := Iff.rfl

section WeightSumBounds
variable {t m : ℕ} {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u : ℝ} {α : Fin t → ℝ}

/-- Lower bound `-∑ j, α j ≤ α ⬝ᵥ treeCol R i` for a sign-entry classification matrix and
nonnegative weights `0 ≤ ℓ ≤ α j ≤ u`. -/
theorem neg_sum_le_dotProduct_treeCol (hR : IsSignMatrix R) (hℓ : 0 ≤ ℓ)
    (hα : ∀ j : Fin t, ℓ ≤ α j ∧ α j ≤ u) (i : Fin m) :
    -∑ j : Fin t, α j ≤ dotProduct α (treeCol R i) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hNonneg : 0 ≤ α j := hℓ.trans (hα j).1
  simpa using mul_le_mul_of_nonneg_left (hR.neg_one_le j i) hNonneg

/-- Upper bound `α ⬝ᵥ treeCol R i ≤ ∑ j, α j` for a sign-entry classification matrix and
nonnegative weights `0 ≤ ℓ ≤ α j ≤ u`. -/
theorem dotProduct_treeCol_le_sum (hR : IsSignMatrix R) (hℓ : 0 ≤ ℓ)
    (hα : ∀ j : Fin t, ℓ ≤ α j ∧ α j ≤ u) (i : Fin m) :
    dotProduct α (treeCol R i) ≤ ∑ j : Fin t, α j := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hNonneg : 0 ≤ α j := hℓ.trans (hα j).1
  simpa using mul_le_mul_of_nonneg_left (hR.le_one j i) hNonneg

private lemma sum_weights_le_mul {t : ℕ} {u : ℝ} {α : Fin t → ℝ}
    (hα : ∀ j : Fin t, α j ≤ u) :
    ∑ j : Fin t, α j ≤ u * (t : ℝ) := by
  calc
    ∑ j : Fin t, α j ≤ ∑ _j : Fin t, u := Finset.sum_le_sum fun j _ ↦ hα j
    _ = u * (t : ℝ) := by simp [mul_comm]

/-- Lower box bound `-u * t ≤ α ⬝ᵥ treeCol R i` for a sign-entry classification matrix and
nonnegative weights `0 ≤ ℓ ≤ α j ≤ u`. -/
theorem neg_mul_le_dotProduct_treeCol (hR : IsSignMatrix R) (hℓ : 0 ≤ ℓ)
    (hα : ∀ j : Fin t, ℓ ≤ α j ∧ α j ≤ u) (i : Fin m) :
    -u * (t : ℝ) ≤ dotProduct α (treeCol R i) := by
  have hSum : ∑ j : Fin t, α j ≤ u * (t : ℝ) := sum_weights_le_mul fun j ↦ (hα j).2
  linarith [neg_sum_le_dotProduct_treeCol hR hℓ hα i]

/-- Upper box bound `α ⬝ᵥ treeCol R i ≤ u * t` for a sign-entry classification matrix and
nonnegative weights `0 ≤ ℓ ≤ α j ≤ u`. -/
theorem dotProduct_treeCol_le_mul (hR : IsSignMatrix R) (hℓ : 0 ≤ ℓ)
    (hα : ∀ j : Fin t, ℓ ≤ α j ∧ α j ≤ u) (i : Fin m) :
    dotProduct α (treeCol R i) ≤ u * (t : ℝ) :=
  (dotProduct_treeCol_le_sum hR hℓ hα i).trans (sum_weights_le_mul fun j ↦ (hα j).2)

end WeightSumBounds

/-- Every point feasible at any `M ≥ validBigM t u` is indicator-feasible, and conversely every
indicator-feasible point satisfies the big-`M` constraints at any `M ≥ validBigM t u`. -/
theorem isFeasibleC2RF_of_ge_validBigM_iff_indicator {t m lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u M : ℝ}
    (hR : IsSignMatrix R) (hℓ : 0 ≤ ℓ) (hM : validBigM t u ≤ M)
    {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ} :
    IsFeasibleC2RF R lam ℓ u M α η z ↔ IsIndicatorFeasibleC2RF R lam ℓ u α η z := by
  constructor
  · intro h
    refine ⟨fun i ↦ ⟨fun hz0 ↦ (h.eq_zero_iff_le_neg_one i).mp hz0,
      fun hz1 ↦ (h.eq_one_iff_one_le i).mp hz1⟩,
      h.card_bounds, h.weight_bounds, h.eta_bounds, h.isBinaryVec⟩
  · intro h
    rcases h with ⟨hMargin, hCard, hAlpha, hEta, hBin⟩
    rw [validBigM_apply] at hM
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, hCard, hAlpha, hEta, hBin⟩
    · rcases hBin i with hz0 | hz1
      · rw [hz0, zero_mul, add_zero]
        exact (hMargin i).1 hz0
      · rw [hz1, one_mul]
        linarith [dotProduct_treeCol_le_mul hR hℓ hAlpha i]
    · rcases hBin i with hz0 | hz1
      · rw [hz0, sub_zero, one_mul]
        linarith [neg_mul_le_dotProduct_treeCol hR hℓ hAlpha i]
      · rw [hz1, sub_self, zero_mul, sub_zero]
        exact (hMargin i).2 hz1

/-- Big-`M` exactness at `M = validBigM t u`: feasibility for `IsFeasibleC2RF` coincides with
disjunctive indicator feasibility `IsIndicatorFeasibleC2RF`. -/
theorem isFeasibleC2RF_validBigM_iff_indicator {t m lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u : ℝ}
    (hR : IsSignMatrix R) (hℓ : 0 ≤ ℓ)
    {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ} :
    IsFeasibleC2RF R lam ℓ u (validBigM t u) α η z ↔
      IsIndicatorFeasibleC2RF R lam ℓ u α η z :=
  isFeasibleC2RF_of_ge_validBigM_iff_indicator hR hℓ le_rfl

/-- Big-`M` optimality equivalence for any `M ≥ validBigM t u` against the indicator model. -/
theorem isOptimalC2RF_of_ge_validBigM_iff_indicator {t m lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u M : ℝ}
    (hR : IsSignMatrix R) (hℓ : 0 ≤ ℓ) (hM : validBigM t u ≤ M)
    {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ} :
    IsOptimalC2RF R lam ℓ u M α η z ↔ IsIndicatorOptimalC2RF R lam ℓ u α η z := by
  simp only [isOptimalC2RF_iff, isIndicatorOptimalC2RF_iff]
  constructor <;> rintro ⟨hFeas, hMin⟩
  · exact ⟨(isFeasibleC2RF_of_ge_validBigM_iff_indicator hR hℓ hM).mp hFeas,
      fun α' η' z' hFeas' ↦ hMin α' η' z'
        ((isFeasibleC2RF_of_ge_validBigM_iff_indicator hR hℓ hM).mpr hFeas')⟩
  · exact ⟨(isFeasibleC2RF_of_ge_validBigM_iff_indicator hR hℓ hM).mpr hFeas,
      fun α' η' z' hFeas' ↦ hMin α' η' z'
        ((isFeasibleC2RF_of_ge_validBigM_iff_indicator hR hℓ hM).mp hFeas')⟩

/-- Big-`M` stability of feasibility for all `M ≥ validBigM t u`. -/
theorem isFeasibleC2RF_validBigM_iff_of_ge {t m lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u M : ℝ}
    (hR : IsSignMatrix R) (hℓ : 0 ≤ ℓ) (hM : validBigM t u ≤ M)
    {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ} :
    IsFeasibleC2RF R lam ℓ u (validBigM t u) α η z ↔ IsFeasibleC2RF R lam ℓ u M α η z :=
  (isFeasibleC2RF_validBigM_iff_indicator hR hℓ).trans
    (isFeasibleC2RF_of_ge_validBigM_iff_indicator hR hℓ hM).symm

/-- Big-`M` stability of optimality for all `M ≥ validBigM t u`. -/
theorem isOptimalC2RF_validBigM_iff_of_ge {t m lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u M : ℝ}
    (hR : IsSignMatrix R) (hℓ : 0 ≤ ℓ) (hM : validBigM t u ≤ M)
    {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ} :
    IsOptimalC2RF R lam ℓ u (validBigM t u) α η z ↔ IsOptimalC2RF R lam ℓ u M α η z :=
  (isOptimalC2RF_of_ge_validBigM_iff_indicator hR hℓ le_rfl).trans
    (isOptimalC2RF_of_ge_validBigM_iff_indicator hR hℓ hM).symm

/-- Necessity of `1 ≤ u * t` for indicator feasibility when `0 < m` and `0 ≤ ℓ`: if `u * t < 1`,
no `(α, η, z)` satisfies `IsIndicatorFeasibleC2RF` for any sign matrix `R`. -/
theorem not_isIndicatorFeasibleC2RF_of_mul_lt_one {t m lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u : ℝ}
    (hm : 0 < m) (hR : IsSignMatrix R) (hℓ : 0 ≤ ℓ) (hut : u * (t : ℝ) < 1)
    {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ} :
    ¬ IsIndicatorFeasibleC2RF R lam ℓ u α η z := by
  intro h
  rcases h with ⟨hMargin, _, hAlpha, _, hBin⟩
  let i0 : Fin m := ⟨0, hm⟩
  have hLo := neg_mul_le_dotProduct_treeCol hR hℓ hAlpha i0
  have hHi := dotProduct_treeCol_le_mul hR hℓ hAlpha i0
  rcases hBin i0 with hz0 | hz1
  · linarith [(hMargin i0).1 hz0]
  · linarith [(hMargin i0).2 hz1]

/-- Sharpness of `validBigM t u`: whenever `ℓ ≤ u`, `1 ≤ u * t`, and `M < validBigM t u`,
there exist a sign-entry matrix `R : Matrix (Fin t) (Fin 1) ℝ` and an indicator-feasible point
`(α, η, z)` for `lam = 1` that is cut off by the big-`M` constraint at `M`. -/
theorem exists_cut_off_of_lt_validBigM {t : ℕ} {ℓ u M : ℝ}
    (hℓu : ℓ ≤ u) (hut : 1 ≤ u * (t : ℝ)) (hM : M < validBigM t u) :
    ∃ (R : Matrix (Fin t) (Fin 1) ℝ) (α : Fin t → ℝ) (η : ℝ) (z : Fin 1 → ℝ),
      IsSignMatrix R ∧ IsIndicatorFeasibleC2RF R 1 ℓ u α η z ∧
        ¬ IsFeasibleC2RF R 1 ℓ u M α η z := by
  let R : Matrix (Fin t) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let α : Fin t → ℝ := fun _ ↦ u
  let z : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
  have hDot : dotProduct α (treeCol R 0) = u * (t : ℝ) := by
    simp [dotProduct, treeCol, R, α, mul_comm]
  refine ⟨R, α, 0, z, fun _ _ ↦ Or.inr rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    obtain rfl : i = 0 := Fin.eq_zero i
    exact ⟨fun h01 ↦ by simp [z] at h01, fun _ ↦ by linarith⟩
  · simp [z]
  · intro _; exact ⟨hℓu, le_rfl⟩
  · simp only [etaUpperBound_apply, Nat.cast_one, sub_self]
    exact ⟨le_rfl, le_max_of_le_left zero_le_one⟩
  · intro _; exact isBinary_one
  · intro hFeas
    have hUpper := hFeas.upper_margin 0
    simp only [z] at hUpper
    rw [validBigM_apply] at hM
    linarith

/-- Optimal-solution sharpness of `validBigM t u`: under `ℓ ≤ u`, `1 ≤ u * t`, and
`M < validBigM t u`, an indicator-optimal solution at `(α, 0, z)` with `lam = 1` is cut off by the
big-`M` formulation at `M`. -/
theorem exists_optimal_cut_off_of_lt_validBigM {t : ℕ} {ℓ u M : ℝ}
    (hℓu : ℓ ≤ u) (hut : 1 ≤ u * (t : ℝ)) (hM : M < validBigM t u) :
    ∃ (R : Matrix (Fin t) (Fin 1) ℝ) (α : Fin t → ℝ) (η : ℝ) (z : Fin 1 → ℝ),
      IsSignMatrix R ∧ IsIndicatorOptimalC2RF R 1 ℓ u α η z ∧
        ¬ IsFeasibleC2RF R 1 ℓ u M α η z := by
  let R : Matrix (Fin t) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let α : Fin t → ℝ := fun _ ↦ u
  let z : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
  have hDot : dotProduct α (treeCol R 0) = u * (t : ℝ) := by
    simp [dotProduct, treeCol, R, α, mul_comm]
  refine ⟨R, α, 0, z, fun _ _ ↦ Or.inr rfl,
    ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ hFeas' ↦ hFeas'.2.2.2.1.1⟩, ?_⟩
  · intro i
    obtain rfl : i = 0 := Fin.eq_zero i
    exact ⟨fun h01 ↦ by simp [z] at h01, fun _ ↦ by linarith⟩
  · simp [z]
  · intro _; exact ⟨hℓu, le_rfl⟩
  · simp only [etaUpperBound_apply, Nat.cast_one, sub_self]
    exact ⟨le_rfl, le_max_of_le_left zero_le_one⟩
  · intro _; exact isBinary_one
  · intro hFeas
    have hUpper := hFeas.upper_margin 0
    simp only [z] at hUpper
    rw [validBigM_apply] at hM
    linarith

end BigMValidity

/-! ### Redundancy of the deviation upper bound at optimality -/

section UnboundedEta

/-- Feasibility predicate for the cardinality-constrained random forest MILP when the upper bound
`η ≤ etaUpperBound m lam` is dropped and replaced by `0 ≤ η`. -/
def IsFeasibleC2RFUnboundedEta {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ) (ℓ u M : ℝ)
    (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, dotProduct α (treeCol R i) ≤ -1 + z i * M) ∧
    (∀ i : Fin m, 1 - (1 - z i) * M ≤ dotProduct α (treeCol R i)) ∧
    ((lam : ℝ) - η ≤ ∑ i : Fin m, z i ∧ ∑ i : Fin m, z i ≤ (lam : ℝ) + η) ∧
    (∀ j : Fin t, ℓ ≤ α j ∧ α j ≤ u) ∧
    0 ≤ η ∧
    IsBinaryVec z

lemma isFeasibleC2RFUnboundedEta_def {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ)
    (ℓ u M : ℝ) (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) :
    IsFeasibleC2RFUnboundedEta R lam ℓ u M α η z =
      ((∀ i : Fin m, dotProduct α (treeCol R i) ≤ -1 + z i * M) ∧
        (∀ i : Fin m, 1 - (1 - z i) * M ≤ dotProduct α (treeCol R i)) ∧
        ((lam : ℝ) - η ≤ ∑ i : Fin m, z i ∧ ∑ i : Fin m, z i ≤ (lam : ℝ) + η) ∧
        (∀ j : Fin t, ℓ ≤ α j ∧ α j ≤ u) ∧
        0 ≤ η ∧
        IsBinaryVec z) := rfl

@[simp, grind =]
lemma isFeasibleC2RFUnboundedEta_iff {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ)
    (ℓ u M : ℝ) (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) :
    IsFeasibleC2RFUnboundedEta R lam ℓ u M α η z ↔
      (∀ i : Fin m, dotProduct α (treeCol R i) ≤ -1 + z i * M) ∧
        (∀ i : Fin m, 1 - (1 - z i) * M ≤ dotProduct α (treeCol R i)) ∧
        ((lam : ℝ) - η ≤ ∑ i : Fin m, z i ∧ ∑ i : Fin m, z i ≤ (lam : ℝ) + η) ∧
        (∀ j : Fin t, ℓ ≤ α j ∧ α j ≤ u) ∧
        0 ≤ η ∧
        IsBinaryVec z := Iff.rfl

section UnboundedEtaProjections
variable {t m lam : ℕ} {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u M : ℝ}
  {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ}

/-- Upper big-`M` margin inequality for `IsFeasibleC2RFUnboundedEta`. -/
theorem IsFeasibleC2RFUnboundedEta.upper_margin
    (h : IsFeasibleC2RFUnboundedEta R lam ℓ u M α η z) (i : Fin m) :
    dotProduct α (treeCol R i) ≤ -1 + z i * M :=
  h.1 i

/-- Lower big-`M` margin inequality for `IsFeasibleC2RFUnboundedEta`. -/
theorem IsFeasibleC2RFUnboundedEta.lower_margin
    (h : IsFeasibleC2RFUnboundedEta R lam ℓ u M α η z) (i : Fin m) :
    1 - (1 - z i) * M ≤ dotProduct α (treeCol R i) :=
  h.2.1 i

/-- Cardinality-deviation bounds `lam - η ≤ ∑ i, z i ≤ lam + η` for `IsFeasibleC2RFUnboundedEta`. -/
theorem IsFeasibleC2RFUnboundedEta.card_bounds
    (h : IsFeasibleC2RFUnboundedEta R lam ℓ u M α η z) :
    (lam : ℝ) - η ≤ ∑ i : Fin m, z i ∧ ∑ i : Fin m, z i ≤ (lam : ℝ) + η :=
  h.2.2.1

/-- Tree-weight box bounds `ℓ ≤ α j ≤ u` for `IsFeasibleC2RFUnboundedEta`. -/
theorem IsFeasibleC2RFUnboundedEta.weight_bounds
    (h : IsFeasibleC2RFUnboundedEta R lam ℓ u M α η z) (j : Fin t) :
    ℓ ≤ α j ∧ α j ≤ u :=
  h.2.2.2.1 j

/-- Nonnegativity `0 ≤ η` for `IsFeasibleC2RFUnboundedEta`. -/
theorem IsFeasibleC2RFUnboundedEta.eta_nonneg
    (h : IsFeasibleC2RFUnboundedEta R lam ℓ u M α η z) : 0 ≤ η :=
  h.2.2.2.2.1

/-- Binary integrality `IsBinaryVec z` for `IsFeasibleC2RFUnboundedEta`. -/
theorem IsFeasibleC2RFUnboundedEta.isBinaryVec
    (h : IsFeasibleC2RFUnboundedEta R lam ℓ u M α η z) : IsBinaryVec z :=
  h.2.2.2.2.2

/-- Every point feasible for `IsFeasibleC2RF` is feasible for `IsFeasibleC2RFUnboundedEta`. -/
theorem IsFeasibleC2RF.isFeasibleC2RFUnboundedEta (h : IsFeasibleC2RF R lam ℓ u M α η z) :
    IsFeasibleC2RFUnboundedEta R lam ℓ u M α η z :=
  ⟨h.upper_margin, h.lower_margin, h.card_bounds, h.weight_bounds, h.eta_bounds.1, h.isBinaryVec⟩

/-- Equivalence between `IsFeasibleC2RF` and `IsFeasibleC2RFUnboundedEta` augmented with
`η ≤ etaUpperBound m lam`. -/
theorem isFeasibleC2RF_iff_isFeasibleC2RFUnboundedEta_and_le :
    IsFeasibleC2RF R lam ℓ u M α η z ↔
      IsFeasibleC2RFUnboundedEta R lam ℓ u M α η z ∧ η ≤ etaUpperBound m lam :=
  ⟨fun h ↦ ⟨h.isFeasibleC2RFUnboundedEta, h.eta_bounds.2⟩,
    fun ⟨h, hLe⟩ ↦ ⟨h.upper_margin, h.lower_margin, h.card_bounds, h.weight_bounds,
      ⟨h.eta_nonneg, hLe⟩, h.isBinaryVec⟩⟩

end UnboundedEtaProjections

/-- Optimality predicate for the cardinality-constrained random forest MILP when `η ≥ 0` replaces
`0 ≤ η ≤ etaUpperBound m lam`. -/
def IsOptimalC2RFUnboundedEta {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ) (ℓ u M : ℝ)
    (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) : Prop :=
  IsFeasibleC2RFUnboundedEta R lam ℓ u M α η z ∧
    ∀ α' η' z', IsFeasibleC2RFUnboundedEta R lam ℓ u M α' η' z' → η ≤ η'

lemma isOptimalC2RFUnboundedEta_def {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ)
    (ℓ u M : ℝ) (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) :
    IsOptimalC2RFUnboundedEta R lam ℓ u M α η z =
      (IsFeasibleC2RFUnboundedEta R lam ℓ u M α η z ∧
        ∀ α' η' z', IsFeasibleC2RFUnboundedEta R lam ℓ u M α' η' z' → η ≤ η') := rfl

@[simp, grind =]
lemma isOptimalC2RFUnboundedEta_iff {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ)
    (ℓ u M : ℝ) (α : Fin t → ℝ) (η : ℝ) (z : Fin m → ℝ) :
    IsOptimalC2RFUnboundedEta R lam ℓ u M α η z ↔
      IsFeasibleC2RFUnboundedEta R lam ℓ u M α η z ∧
        ∀ α' η' z', IsFeasibleC2RFUnboundedEta R lam ℓ u M α' η' z' → η ≤ η' := Iff.rfl

/-- At every optimal solution `(α, η, z)` with `0 ≤ η` (and no explicit upper bound on `η`), the
deviation variable equals `|(∑ i, z i) - lam|`. -/
theorem eta_eq_abs_sum_sub_of_isOptimalC2RFUnboundedEta {t m lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u M : ℝ} {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ}
    (hOpt : IsOptimalC2RFUnboundedEta R lam ℓ u M α η z) :
    η = |(∑ i : Fin m, z i) - (lam : ℝ)| := by
  have hLe : |(∑ i : Fin m, z i) - (lam : ℝ)| ≤ η := by
    rcases hOpt.1.card_bounds with ⟨hLo, hHi⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let η' : ℝ := |(∑ i : Fin m, z i) - (lam : ℝ)|
  have hCard : (lam : ℝ) - η' ≤ ∑ i : Fin m, z i ∧ ∑ i : Fin m, z i ≤ (lam : ℝ) + η' := by
    have hAbs := abs_le.mp (le_rfl : |(∑ i : Fin m, z i) - (lam : ℝ)| ≤ η')
    exact ⟨by linarith, by linarith⟩
  have hFeas' : IsFeasibleC2RFUnboundedEta R lam ℓ u M α η' z :=
    ⟨hOpt.1.upper_margin, hOpt.1.lower_margin, hCard, hOpt.1.weight_bounds, abs_nonneg _,
      hOpt.1.isBinaryVec⟩
  exact le_antisymm (hOpt.2 α η' z hFeas') hLe

/-- Every optimal solution `(α, η, z)` of the unbounded-`η` (`η ≥ 0`) formulation automatically
satisfies `η ≤ etaUpperBound m lam`. -/
theorem eta_le_etaUpperBound_of_isOptimalC2RFUnboundedEta {t m lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u M : ℝ} {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ}
    (hOpt : IsOptimalC2RFUnboundedEta R lam ℓ u M α η z) :
    η ≤ etaUpperBound m lam := by
  rw [eta_eq_abs_sum_sub_of_isOptimalC2RFUnboundedEta hOpt]
  exact abs_sum_sub_le_etaUpperBound hOpt.1.isBinaryVec

/-- Equivalence of optimal solution sets: `(α, η, z)` is optimal for the `0 ≤ η` problem iff it
is optimal for the bounded-`η` (`0 ≤ η ≤ etaUpperBound m lam`) problem. -/
theorem isOptimalC2RFUnboundedEta_iff_isOptimalC2RF {t m lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u M : ℝ} {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ} :
    IsOptimalC2RFUnboundedEta R lam ℓ u M α η z ↔ IsOptimalC2RF R lam ℓ u M α η z := by
  constructor
  · intro hOpt
    have hLe : η ≤ etaUpperBound m lam :=
      eta_le_etaUpperBound_of_isOptimalC2RFUnboundedEta hOpt
    refine ⟨isFeasibleC2RF_iff_isFeasibleC2RFUnboundedEta_and_le.mpr ⟨hOpt.1, hLe⟩,
      fun α' η' z' hFeas' ↦ hOpt.2 α' η' z' hFeas'.isFeasibleC2RFUnboundedEta⟩
  · intro hOpt
    refine ⟨hOpt.1.isFeasibleC2RFUnboundedEta, fun α' η' z' hFeas' ↦ ?_⟩
    let η'' : ℝ := |(∑ i : Fin m, z' i) - (lam : ℝ)|
    have hCard'' : (lam : ℝ) - η'' ≤ ∑ i : Fin m, z' i ∧ ∑ i : Fin m, z' i ≤ (lam : ℝ) + η'' := by
      have hAbs := abs_le.mp (le_rfl : |(∑ i : Fin m, z' i) - (lam : ℝ)| ≤ η'')
      exact ⟨by linarith, by linarith⟩
    have hLe'' : η'' ≤ η' := by
      rcases hFeas'.card_bounds with ⟨hLo, hHi⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hFeas'' : IsFeasibleC2RF R lam ℓ u M α' η'' z' :=
      ⟨hFeas'.upper_margin, hFeas'.lower_margin, hCard'', hFeas'.weight_bounds,
        ⟨abs_nonneg _, abs_sum_sub_le_etaUpperBound hFeas'.isBinaryVec⟩, hFeas'.isBinaryVec⟩
    exact (hOpt.2 α' η'' z' hFeas'').trans hLe''

end UnboundedEta

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Non-vacuity witness on a `3 × 3` sign-entry classification matrix: unweighted majority vote
predicts positive on all three points (`majorityVotePred R i = true` for all `i`), while
`C^2RF` with `lam = 1`, `ℓ = 1 / 2`, `u = 2`, and `M = validBigM 3 2` achieves an optimal
solution with `η = 0`, separating weighted cardinality-constrained forests from equal-weight
majority vote and demonstrating non-vacuity of the full parameter regime. -/
theorem exists_c2rf_nonvacuity_witness :
    ∃ (R : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ) (z : Fin 3 → ℝ),
      IsSignMatrix R ∧
        (∀ i : Fin 3, majorityVotePred R i = true) ∧
        IsOptimalC2RF R 1 (1 / 2) 2 (validBigM 3 2) α 0 z ∧
        (∃ M < validBigM 3 2,
          ∃ α' : Fin 3 → ℝ, ∃ z' : Fin 3 → ℝ,
            IsIndicatorOptimalC2RF R 1 (1 / 2) 2 α' 0 z' ∧
              ¬ IsFeasibleC2RF R 1 (1 / 2) 2 M α' 0 z') := by
  let R : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun j i ↦ if j = 2 then (if i = 0 then 1 else -1) else 1
  let α : Fin 3 → ℝ := fun j ↦ if j = 2 then 2 else 1 / 2
  let z : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hR : IsSignMatrix R := by
    intro j i
    dsimp [R]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl; exact Or.inr rfl]
  have hMaj : ∀ i : Fin 3, majorityVotePred R i = true := by
    intro i
    rw [majorityVotePred_eq_true_iff, majorityVoteScore_apply, Fin.sum_univ_three]
    (fin_cases i <;> simp [R]); norm_num
  have hDot0 : dotProduct α (treeCol R 0) = 3 := by
    simp [dotProduct, treeCol, Fin.sum_univ_three, R, α]
    norm_num
  have hDot1 : dotProduct α (treeCol R 1) = -1 := by
    simp [dotProduct, treeCol, Fin.sum_univ_three, R, α]
    norm_num
  have hDot2 : dotProduct α (treeCol R 2) = -1 := by
    simp [dotProduct, treeCol, Fin.sum_univ_three, R, α]
    norm_num
  have hIndOpt : IsIndicatorOptimalC2RF R 1 (1 / 2) 2 α 0 z := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ hFeas' ↦ hFeas'.2.2.2.1.1⟩
    · intro i
      fin_cases i
      · simp [z, hDot0]
      · simp [z, hDot1]
      · simp [z, hDot2]
    · simp [z]
    · intro j; fin_cases j <;> simp [α] <;> norm_num
    · simp only [etaUpperBound_apply]
      norm_num
    · intro i; fin_cases i <;> simp [z]
  have hOpt : IsOptimalC2RF R 1 (1 / 2) 2 (validBigM 3 2) α 0 z :=
    (isOptimalC2RF_of_ge_validBigM_iff_indicator hR (by norm_num) le_rfl).mpr hIndOpt
  have hNotFeas : ¬ IsFeasibleC2RF R 1 (1 / 2) 2 3 α 0 z := by
    intro hF
    have hUp := hF.upper_margin 0
    simp only [z, hDot0] at hUp
    norm_num at hUp
  refine ⟨R, α, z, hR, hMaj, hOpt, 3, by simp [validBigM_apply]; norm_num, α, z, hIndOpt,
    hNotFeas⟩

end Witnesses

end Papers.arxiv_2405_09832
