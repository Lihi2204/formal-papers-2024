module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lihua Lei, Timothy Sudijono,
"Inference for Synthetic Controls via Refined Placebo Tests",
arXiv:2401.07152 (v1), https://arxiv.org/abs/2401.07152.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_07152.PlaceboSetup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Weighted Leave-Two-Out Placebo Tests and Sensitivity Analysis under Non-Uniform Assignments

This module formalizes Section 3 and Appendix B.3 of Lihua Lei and Timothy Sudijono,
*Inference for Synthetic Controls via Refined Placebo Tests* (`arXiv:2401.07152v1`), covering
weighted Leave-Two-Out (LTO) placebo $p$-values under non-uniform treatment assignment
propensities $\pi = (\pi_1, \ldots, \pi_N)$, the nonconvex binary integer-programming Type-I error
bound, the closed-form sensitivity-analysis Type-I error bound over the Rosenbaum propensity box
$\pi_i \in [1 / (\Gamma N), \Gamma / N]$, and the quadratic programming reformulation of the
sensitivity analysis maximization problem.

## Main declarations

* `SyntheticControl.IsPropensityVec`: propensity vectors $\pi \in \mathbb{R}^N$ satisfying
  $\pi_i \ge 0$ and $\sum_{i=1}^N \pi_i = 1$.
* `SyntheticControl.weightedLTODenom`: normalizing denominator
  $(1 - \pi_I)^2 - \sum_{l \neq I} \pi_l^2$ for the weighted LTO $p$-value of unit $I$.
* `SyntheticControl.sum_ltoPairs_mul_eq_weightedLTODenom`: identity
  $\sum_{j \neq k,\, j, k \neq I} \pi_j \pi_k = (1 - \pi_I)^2 - \sum_{l \neq I} \pi_l^2$ for
  vectors summing to $1$.
* `SyntheticControl.weightedLTOPValue`: weighted Leave-Two-Out placebo $p$-value
  $p_{\mathrm{w\text{-}LTO}}(\pi)$ (Definition 3.1).
* `SyntheticControl.weightedLTOPValue_uniform_eq_naiveLTOPValue`: recovery of
  `naiveLTOPValue` when $\pi_i = 1 / N$ for all $i$.
* `SyntheticControl.weightedRejectProb`: rejection probability
  $\mathbb{P}_{I \sim \pi}(p(I) \le \alpha) = \sum_{I : p(I) \le \alpha} \pi_I$ under propensity
  vector $\pi$.
* `SyntheticControl.weightedPowerSum`, `SyntheticControl.IsBinaryIndicator`,
  `SyntheticControl.SatisfiesWeightedLTOCubicConstraint`,
  `SyntheticControl.weightedStrangeIndicator`: power-sum functionals
  $L_k(z) = \sum_{i=1}^N \pi_i^k z_i$, binary indicator constraints $z_i \in \{0, 1\}$, cubic
  tournament packing inequality, and strange-unit indicator vector for Theorem 3.1.
* `SyntheticControl.satisfiesWeightedLTOCubicConstraint_weightedStrangeIndicator`,
  `SyntheticControl.weightedRejectProb_weightedLTOPValue_le_sSup`: integer-programming Type-I
  error bound for the weighted LTO placebo test (Theorem 3.1).
* `SyntheticControl.InSensitivityBox`, `SyntheticControl.weightedLTOErrorBoundFn`,
  `SyntheticControl.weightedLTOErrorBoundFn_one_eq_ltoErrorBoundFn`,
  `SyntheticControl.weightedRejectProb_weightedLTOPValue_le_bound`: sensitivity analysis
  propensity box $\pi_i \in [1 / (\Gamma N), \Gamma / N]$, closed-form Type-I error bound function,
  recovery of `ltoErrorBoundFn` at $\Gamma = 1$, and Theorem 3.2.
* `SyntheticControl.sensitivityLossMatrix`, `SyntheticControl.sensitivityQPMatrix`,
  `SyntheticControl.weightedLTOPValue_gt_iff_qp`: loss matrix $G$, quadratic program matrix
  $A = G + \alpha I_N - 2\alpha e_I e_I^\top$, and quadratic programming reformulation of
  $p_{\mathrm{w\text{-}LTO}}(\pi) > \alpha$.

## Source correspondence

* Section 3.1, Definition 3.1 and lines 389–399, 1035:
  `SyntheticControl.IsPropensityVec`, `SyntheticControl.weightedLTODenom`,
  `SyntheticControl.sum_ltoPairs_mul_eq_weightedLTODenom`, `SyntheticControl.weightedLTOPValue`,
  `SyntheticControl.weightedLTOPValue_uniform_eq_naiveLTOPValue`.
* Section 3.1, Theorem 3.1 (`thm:TypeIerror_weighted_LTO`, lines 402–410) and Appendix B.3,
  `\eqref{eq:weighted_TypeIerror_key}` (lines 1034–1076):
  `SyntheticControl.weightedRejectProb`, `SyntheticControl.weightedPowerSum`,
  `SyntheticControl.IsBinaryIndicator`, `SyntheticControl.SatisfiesWeightedLTOCubicConstraint`,
  `SyntheticControl.weightedStrangeIndicator`,
  `SyntheticControl.satisfiesWeightedLTOCubicConstraint_weightedStrangeIndicator`,
  `SyntheticControl.weightedRejectProb_weightedLTOPValue_le_sSup`.
* Section 3.2, `\eqref{eq:optimization_sa_constaint}`, Theorem 3.2
  (`thm:weighted_alphaless1/n_typeIerror`, lines 421–447) and Appendix B.3,
  `\eqref{eq:sensitivity_quadratic}` (lines 1078–1095):
  `SyntheticControl.InSensitivityBox`, `SyntheticControl.weightedLTOErrorBoundFn`,
  `SyntheticControl.weightedLTOErrorBoundFn_one_eq_ltoErrorBoundFn`,
  `SyntheticControl.weightedRejectProb_weightedLTOPValue_le_bound`.
* Section 3.2, Computational Details (lines 450–458):
  `SyntheticControl.sensitivityLossMatrix`, `SyntheticControl.sensitivityQPMatrix`,
  `SyntheticControl.weightedLTOPValue_gt_iff_qp`.
-/

@[expose] public section

namespace Papers.arxiv_2401_07152.SyntheticControl

/-! ### Propensity Vectors and Weighted Leave-Two-Out $p$-Values -/

/-- A treatment assignment propensity vector $\pi = (\pi_1, \ldots, \pi_N)$ on $N$ units,
requiring non-negative weights that sum to $1$. -/
def IsPropensityVec {N : ℕ} (π : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1

/-- Definitional characterization of `IsPropensityVec`. -/
theorem isPropensityVec_def {N : ℕ} (π : Fin N → ℝ) :
    IsPropensityVec π ↔ (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 :=
  Iff.rfl

@[simp]
theorem isPropensityVec_iff {N : ℕ} (π : Fin N → ℝ) :
    IsPropensityVec π ↔ (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 :=
  Iff.rfl

/-- The normalizing denominator $(1 - \pi_I)^2 - \sum_{l \neq I} \pi_l^2$ of the weighted
Leave-Two-Out $p$-value for treated unit $I$. -/
def weightedLTODenom {N : ℕ} (π : Fin N → ℝ) (I : Fin N) : ℝ :=
  (1 - π I) ^ 2 - ∑ l ∈ Finset.univ.erase I, π l ^ 2

/-- Definitional unfolding of `weightedLTODenom`. -/
theorem weightedLTODenom_def {N : ℕ} (π : Fin N → ℝ) (I : Fin N) :
    weightedLTODenom π I = (1 - π I) ^ 2 - ∑ l ∈ Finset.univ.erase I, π l ^ 2 :=
  rfl

private lemma sum_distinct_pairs_eq {N : ℕ} (A : Finset (Fin N)) (π : Fin N → ℝ) :
    (∑ i ∈ A, ∑ j ∈ A, if i ≠ j then π i * π j else 0) =
      (∑ i ∈ A, π i) ^ 2 - ∑ i ∈ A, π i ^ 2 := by
  have hinner : ∀ i ∈ A,
      (∑ j ∈ A, if i ≠ j then π i * π j else 0) = π i * (∑ j ∈ A, π j) - π i ^ 2 := by
    intro i hi
    have hsplit :
        (∑ j ∈ A, π i * π j) =
          (∑ j ∈ A, if i ≠ j then π i * π j else 0) + π i ^ 2 := by
      rw [← Finset.sum_erase_add A (fun j ↦ π i * π j) hi]
      congr 1
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext j
        simp [Finset.mem_erase, Finset.mem_filter, ne_comm, and_comm]
      · ring
    rw [← Finset.mul_sum] at hsplit
    linarith
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]

/-- When $\sum_{i=1}^N \pi_i = 1$, the sum of $\pi_j \pi_k$ over ordered distinct control pairs
$(j, k) \in \mathrm{ltoPairs}(I)$ equals `weightedLTODenom π I`. -/
theorem sum_ltoPairs_mul_eq_weightedLTODenom {N : ℕ} {π : Fin N → ℝ}
    (hπ : ∑ i, π i = 1) (I : Fin N) :
    ∑ p ∈ ltoPairs I, π p.1 * π p.2 = weightedLTODenom π I := by
  rw [ltoPairs_def, Finset.sum_filter, Finset.sum_product,
    sum_distinct_pairs_eq (Finset.univ.erase I) π, weightedLTODenom_def]
  have herase : ∑ i ∈ Finset.univ.erase I, π i = 1 - π I := by
    have hadd := Finset.sum_erase_add Finset.univ π (Finset.mem_univ I)
    linarith
  rw [herase]

/-- For any propensity vector $\pi$, the normalizing denominator `weightedLTODenom π I` is
non-negative. -/
theorem weightedLTODenom_nonneg {N : ℕ} {π : Fin N → ℝ} (hπ : IsPropensityVec π) (I : Fin N) :
    0 ≤ weightedLTODenom π I := by
  rw [← sum_ltoPairs_mul_eq_weightedLTODenom hπ.2 I]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hπ.1 p.1) (hπ.1 p.2)

/-- The weighted Leave-Two-Out placebo $p$-value
$p_{\mathrm{w\text{-}LTO}}(\pi) =
\sum_{j \neq k,\, j, k \neq I} \frac{\pi_j \pi_k}{(1 - \pi_I)^2 - \sum_{l \neq I} \pi_l^2}
\mathbb{I}(I \not\succ j, k)$ for treated unit $I$ under assignment propensity vector $\pi$. -/
noncomputable def weightedLTOPValue {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (π : Fin N → ℝ) (I : Fin N) : ℝ := by
  classical
  exact (∑ p ∈ (ltoPairs I).filter (fun p ↦ ¬ ltoWins R I p.1 p.2), π p.1 * π p.2) /
    weightedLTODenom π I

/-- Definitional unfolding of `weightedLTOPValue`. -/
theorem weightedLTOPValue_def {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (π : Fin N → ℝ) (I : Fin N)
    [DecidablePred (fun p : Fin N × Fin N ↦ ltoWins R I p.1 p.2)] :
    weightedLTOPValue R π I =
      (∑ p ∈ (ltoPairs I).filter (fun p ↦ ¬ ltoWins R I p.1 p.2), π p.1 * π p.2) /
        weightedLTODenom π I := by
  unfold weightedLTOPValue
  rw [Finset.filter_congr_decidable]

/-- The weighted LTO $p$-value is non-negative for any propensity vector $\pi$. -/
theorem weightedLTOPValue_nonneg {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    {π : Fin N → ℝ} (hπ : IsPropensityVec π) (I : Fin N) :
    0 ≤ weightedLTOPValue R π I := by
  classical
  rw [weightedLTOPValue_def]
  exact div_nonneg (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hπ.1 p.1) (hπ.1 p.2))
    (weightedLTODenom_nonneg hπ I)

/-- The weighted LTO $p$-value is at most $1$ for any propensity vector $\pi$. -/
theorem weightedLTOPValue_le_one {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    {π : Fin N → ℝ} (hπ : IsPropensityVec π) (I : Fin N) :
    weightedLTOPValue R π I ≤ 1 := by
  classical
  rw [weightedLTOPValue_def]
  have hle :
      ∑ p ∈ (ltoPairs I).filter (fun p ↦ ¬ ltoWins R I p.1 p.2), π p.1 * π p.2 ≤
        weightedLTODenom π I := by
    rw [← sum_ltoPairs_mul_eq_weightedLTODenom hπ.2 I]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ ↦ mul_nonneg (hπ.1 p.1) (hπ.1 p.2))
  exact div_le_one_of_le₀ hle (weightedLTODenom_nonneg hπ I)

/-- Under uniform treatment assignment $\pi_i = 1 / N$ with $N \ge 3$, the weighted LTO $p$-value
coincides with the naive LTO $p$-value `naiveLTOPValue`. -/
theorem weightedLTOPValue_uniform_eq_naiveLTOPValue {N : ℕ} (hN : 3 ≤ N)
    (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N) :
    weightedLTOPValue R (fun _ ↦ 1 / (N : ℝ)) I = naiveLTOPValue R I := by
  classical
  rw [weightedLTOPValue_def, naiveLTOPValue_def]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ _i : Fin N, (1 / (N : ℝ)) = 1 := by
    simp [hN0]
  rw [← sum_ltoPairs_mul_eq_weightedLTODenom hsum I]
  simp only [Finset.sum_const, nsmul_eq_mul, card_ltoPairs, Nat.cast_mul]
  have hc : (1 / (N : ℝ)) * (1 / (N : ℝ)) ≠ 0 :=
    mul_ne_zero (one_div_ne_zero hN0) (one_div_ne_zero hN0)
  exact mul_div_mul_right _ _ hc

/-! ### Integer-Programming Type-I Error Bound for Weighted LTO -/

/-- Rejection probability $\mathbb{P}_{I \sim \pi}(p(I) \le \alpha) =
\sum_{I : p(I) \le \alpha} \pi_I$ under propensity vector $\pi$. -/
noncomputable def weightedRejectProb {N : ℕ} (π : Fin N → ℝ) (p : Fin N → ℝ) (α : ℝ) : ℝ := by
  classical
  exact ∑ I ∈ Finset.univ.filter (fun I : Fin N ↦ p I ≤ α), π I

/-- Definitional unfolding of `weightedRejectProb`. -/
theorem weightedRejectProb_def {N : ℕ} (π : Fin N → ℝ) (p : Fin N → ℝ) (α : ℝ)
    [DecidablePred (fun I : Fin N ↦ p I ≤ α)] :
    weightedRejectProb π p α =
      ∑ I ∈ Finset.univ.filter (fun I : Fin N ↦ p I ≤ α), π I := by
  unfold weightedRejectProb
  rw [Finset.filter_congr_decidable]

/-- For a propensity vector $\pi$, the weighted rejection probability lies in $[0, 1]$. -/
theorem weightedRejectProb_nonneg {N : ℕ} {π : Fin N → ℝ} (hπ : IsPropensityVec π)
    (p : Fin N → ℝ) (α : ℝ) :
    0 ≤ weightedRejectProb π p α := by
  classical
  rw [weightedRejectProb_def]
  exact Finset.sum_nonneg fun I _ ↦ hπ.1 I

/-- For a propensity vector $\pi$, the weighted rejection probability is at most $1$. -/
theorem weightedRejectProb_le_one {N : ℕ} {π : Fin N → ℝ} (hπ : IsPropensityVec π)
    (p : Fin N → ℝ) (α : ℝ) :
    weightedRejectProb π p α ≤ 1 := by
  classical
  rw [weightedRejectProb_def, ← hπ.2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun I _ _ ↦ hπ.1 I)

/-- The $k$-th propensity power-sum functional $L_k(z) = \sum_{i=1}^N \pi_i^k z_i$. -/
def weightedPowerSum {N : ℕ} (π : Fin N → ℝ) (k : ℕ) (z : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, π i ^ k * z i

/-- Definitional unfolding of `weightedPowerSum`. -/
theorem weightedPowerSum_def {N : ℕ} (π : Fin N → ℝ) (k : ℕ) (z : Fin N → ℝ) :
    weightedPowerSum π k z = ∑ i : Fin N, π i ^ k * z i :=
  rfl

/-- Predicate stating that $z \in \mathbb{R}^N$ is a binary $\{0, 1\}$-valued vector. -/
def IsBinaryIndicator {N : ℕ} (z : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, z i = 0 ∨ z i = 1

/-- Definitional characterization of `IsBinaryIndicator`. -/
theorem isBinaryIndicator_def {N : ℕ} (z : Fin N → ℝ) :
    IsBinaryIndicator z ↔ ∀ i : Fin N, z i = 0 ∨ z i = 1 :=
  Iff.rfl

@[simp]
theorem isBinaryIndicator_iff {N : ℕ} (z : Fin N → ℝ) :
    IsBinaryIndicator z ↔ ∀ i : Fin N, z i = 0 ∨ z i = 1 :=
  Iff.rfl

/-- The cubic integer-programming constraint
$\frac{1}{3} L_1(z)^3 - L_1(z)^2 + L_1(z)[L_2(z) + \alpha(1 - \sum_{l=1}^N \pi_l^2)] \ge
(\frac{4}{3} - 2\alpha) L_3(z) - (1 - 2\alpha) L_2(z)$ bounding the strange-unit indicator vector
of the weighted LTO test. -/
def SatisfiesWeightedLTOCubicConstraint {N : ℕ} (π : Fin N → ℝ) (α : ℝ)
    (z : Fin N → ℝ) : Prop :=
  (1 / 3 : ℝ) * weightedPowerSum π 1 z ^ 3 - weightedPowerSum π 1 z ^ 2 +
      weightedPowerSum π 1 z * (weightedPowerSum π 2 z + α * (1 - ∑ l : Fin N, π l ^ 2)) ≥
    (4 / 3 - 2 * α) * weightedPowerSum π 3 z - (1 - 2 * α) * weightedPowerSum π 2 z

/-- Definitional characterization of `SatisfiesWeightedLTOCubicConstraint`. -/
theorem satisfiesWeightedLTOCubicConstraint_def {N : ℕ} (π : Fin N → ℝ) (α : ℝ)
    (z : Fin N → ℝ) :
    SatisfiesWeightedLTOCubicConstraint π α z ↔
      (1 / 3 : ℝ) * weightedPowerSum π 1 z ^ 3 - weightedPowerSum π 1 z ^ 2 +
          weightedPowerSum π 1 z * (weightedPowerSum π 2 z + α * (1 - ∑ l : Fin N, π l ^ 2)) ≥
        (4 / 3 - 2 * α) * weightedPowerSum π 3 z - (1 - 2 * α) * weightedPowerSum π 2 z :=
  Iff.rfl

/-- The strange-unit indicator vector
$z_i = \mathbb{I}(p_{\mathrm{w\text{-}LTO}}(\pi, i) \le \alpha)$
for the weighted Leave-Two-Out test at level $\alpha$. -/
noncomputable def weightedStrangeIndicator {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (π : Fin N → ℝ) (α : ℝ) (i : Fin N) : ℝ := by
  classical
  exact if weightedLTOPValue R π i ≤ α then 1 else 0

/-- Definitional unfolding of `weightedStrangeIndicator`. -/
theorem weightedStrangeIndicator_def {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (π : Fin N → ℝ) (α : ℝ) (i : Fin N)
    [Decidable (weightedLTOPValue R π i ≤ α)] :
    weightedStrangeIndicator R π α i =
      if weightedLTOPValue R π i ≤ α then 1 else 0 := by
  unfold weightedStrangeIndicator
  split_ifs <;> rfl

/-- The strange-unit indicator vector `weightedStrangeIndicator` is binary-valued. -/
theorem isBinaryIndicator_weightedStrangeIndicator {N : ℕ}
    (R : Finset (Fin N) → Fin N → ℝ) (π : Fin N → ℝ) (α : ℝ) :
    IsBinaryIndicator (weightedStrangeIndicator R π α) := by
  classical
  intro i
  rw [weightedStrangeIndicator_def]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The first power sum $L_1(z)$ evaluated at `weightedStrangeIndicator` equals the weighted
rejection probability `weightedRejectProb π (weightedLTOPValue R π) α`. -/
theorem weightedPowerSum_one_weightedStrangeIndicator_eq_weightedRejectProb {N : ℕ}
    (R : Finset (Fin N) → Fin N → ℝ) (π : Fin N → ℝ) (α : ℝ) :
    weightedPowerSum π 1 (weightedStrangeIndicator R π α) =
      weightedRejectProb π (weightedLTOPValue R π) α := by
  classical
  rw [weightedPowerSum_def, weightedRejectProb_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedStrangeIndicator_def, pow_one]
  split_ifs <;> ring

private lemma weightedPowerSum_weightedStrangeIndicator_eq_sum_filter {N : ℕ}
    (R : Finset (Fin N) → Fin N → ℝ) (π : Fin N → ℝ) (α : ℝ) (k : ℕ)
    [DecidablePred (fun i : Fin N ↦ weightedLTOPValue R π i ≤ α)] :
    weightedPowerSum π k (weightedStrangeIndicator R π α) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ weightedLTOPValue R π i ≤ α), π i ^ k := by
  rw [weightedPowerSum_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedStrangeIndicator_def]
  split_ifs <;> ring

private lemma sum_distinct3_mul_eq {N : ℕ} (A : Finset (Fin N)) (π : Fin N → ℝ) :
    (∑ k ∈ A, ∑ i ∈ A, ∑ j ∈ A,
      if i ≠ k ∧ j ≠ k ∧ i ≠ j then π k * π i * π j else 0) =
    (∑ i ∈ A, π i) ^ 3 - 3 * (∑ i ∈ A, π i) * (∑ i ∈ A, π i ^ 2) +
      2 * (∑ i ∈ A, π i ^ 3) := by
  have hinner : ∀ k ∈ A,
      (∑ i ∈ A, ∑ j ∈ A, if i ≠ k ∧ j ≠ k ∧ i ≠ j then π k * π i * π j else 0) =
        π k * (((∑ i ∈ A, π i) - π k) ^ 2 - ((∑ i ∈ A, π i ^ 2) - π k ^ 2)) := by
    intro k hk
    have h1 :
        (∑ i ∈ A, ∑ j ∈ A, if i ≠ k ∧ j ≠ k ∧ i ≠ j then π k * π i * π j else 0) =
          π k * ∑ i ∈ A.erase k, ∑ j ∈ A.erase k, if i ≠ j then π i * π j else 0 := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_erase_add A
        (fun i ↦ ∑ j ∈ A, if i ≠ k ∧ j ≠ k ∧ i ≠ j then π k * π i * π j else 0) hk]
      have hzero : (∑ j ∈ A, if k ≠ k ∧ j ≠ k ∧ k ≠ j then π k * π k * π j else 0) = 0 := by
        simp
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      rw [Finset.mul_sum]
      rw [← Finset.sum_erase_add A
        (fun j ↦ if i ≠ k ∧ j ≠ k ∧ i ≠ j then π k * π i * π j else 0) hk]
      have hzero2 : (if i ≠ k ∧ k ≠ k ∧ i ≠ k then π k * π i * π k else 0) = 0 := by
        split_ifs with h
        · exact False.elim (h.2.1 rfl)
        · rfl
      rw [hzero2, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      split_ifs with h1 h2 h2
      · ring
      · exact False.elim (h2 h1.2.2)
      · exact False.elim (h1 ⟨hik, hjk, h2⟩)
      · ring
    rw [h1, sum_distinct_pairs_eq (A.erase k) π]
    have herase1 : ∑ i ∈ A.erase k, π i = (∑ i ∈ A, π i) - π k := by
      have h := Finset.sum_erase_add A π hk
      linarith
    have herase2 : ∑ i ∈ A.erase k, π i ^ 2 = (∑ i ∈ A, π i ^ 2) - π k ^ 2 := by
      have h := Finset.sum_erase_add A (fun i ↦ π i ^ 2) hk
      linarith
    rw [herase1, herase2]
  rw [Finset.sum_congr rfl hinner]
  have hexpand : ∀ k ∈ A,
      π k * (((∑ i ∈ A, π i) - π k) ^ 2 - ((∑ i ∈ A, π i ^ 2) - π k ^ 2)) =
        ((∑ i ∈ A, π i) ^ 2 - ∑ i ∈ A, π i ^ 2) * π k -
          2 * (∑ i ∈ A, π i) * π k ^ 2 + 2 * π k ^ 3 := by
    intro k _
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private lemma sum_distinct3_two_one_eq {N : ℕ} (S : Finset (Fin N)) (π : Fin N → ℝ) :
    (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ,
      if i ≠ k ∧ j ≠ k ∧ i ≠ j then π k * π i * π j else 0) =
    ((∑ i ∈ S, π i) ^ 2 - ∑ i ∈ S, π i ^ 2) * (∑ j ∈ Sᶜ, π j) := by
  have h1 :
      (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ,
        if i ≠ k ∧ j ≠ k ∧ i ≠ j then π k * π i * π j else 0) =
      ∑ k ∈ S, ∑ i ∈ S, (if k ≠ i then π k * π i else 0) * (∑ j ∈ Sᶜ, π j) := by
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := by
      intro h
      exact Finset.mem_compl.mp hj (h ▸ hk)
    have hij : i ≠ j := by
      intro h
      exact Finset.mem_compl.mp hj (h ▸ hi)
    split_ifs with h1 h2 h2
    · ring
    · exact False.elim (h2 h1.1.symm)
    · exact False.elim (h1 ⟨h2.symm, hjk, hij⟩)
    · ring
  rw [h1]
  simp_rw [← Finset.sum_mul]
  rw [sum_distinct_pairs_eq S π]

private lemma sum_distinct3_one_two_eq {N : ℕ} (S : Finset (Fin N)) (π : Fin N → ℝ) :
    (∑ k ∈ S, ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ,
      if i ≠ k ∧ j ≠ k ∧ i ≠ j then π k * π i * π j else 0) =
    (∑ k ∈ S, π k) * ((∑ i ∈ Sᶜ, π i) ^ 2 - ∑ i ∈ Sᶜ, π i ^ 2) := by
  have h1 :
      (∑ k ∈ S, ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ,
        if i ≠ k ∧ j ≠ k ∧ i ≠ j then π k * π i * π j else 0) =
      ∑ k ∈ S, π k * (∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, if i ≠ j then π i * π j else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hik : i ≠ k := by
      intro h
      exact Finset.mem_compl.mp hi (h ▸ hk)
    have hjk : j ≠ k := by
      intro h
      exact Finset.mem_compl.mp hj (h ▸ hk)
    split_ifs with h1 h2 h2
    · ring
    · exact False.elim (h2 h1.2.2)
    · exact False.elim (h1 ⟨hik, hjk, h2⟩)
    · ring
  rw [h1, ← Finset.sum_mul, sum_distinct_pairs_eq Sᶜ π]

private lemma sum_triple_cycle {α : Type*} (S : Finset α) (f : α → α → α → ℝ) :
    (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, f k i j) =
      ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, f j k i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]

/-- The strange-unit indicator vector `weightedStrangeIndicator R π α` satisfies the cubic
tournament packing constraint `SatisfiesWeightedLTOCubicConstraint π α`. -/
theorem satisfiesWeightedLTOCubicConstraint_weightedStrangeIndicator {N : ℕ}
    (R : Finset (Fin N) → Fin N → ℝ) {π : Fin N → ℝ} (hπ : IsPropensityVec π)
    (hpos : ∀ I : Fin N, 0 < weightedLTODenom π I) (α : ℝ) :
    SatisfiesWeightedLTOCubicConstraint π α (weightedStrangeIndicator R π α) := by
  classical
  rw [satisfiesWeightedLTOCubicConstraint_def]
  set S := Finset.univ.filter (fun i : Fin N ↦ weightedLTOPValue R π i ≤ α)
  set L1 := ∑ i ∈ S, π i
  set L2 := ∑ i ∈ S, π i ^ 2
  set L3 := ∑ i ∈ S, π i ^ 3
  have hL1 : weightedPowerSum π 1 (weightedStrangeIndicator R π α) = L1 := by
    rw [weightedPowerSum_weightedStrangeIndicator_eq_sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ pow_one (π i)
  have hL2 : weightedPowerSum π 2 (weightedStrangeIndicator R π α) = L2 :=
    weightedPowerSum_weightedStrangeIndicator_eq_sum_filter R π α 2
  have hL3 : weightedPowerSum π 3 (weightedStrangeIndicator R π α) = L3 :=
    weightedPowerSum_weightedStrangeIndicator_eq_sum_filter R π α 3
  rw [hL1, hL2, hL3]
  set d3 : Fin N → Fin N → Fin N → ℝ := fun k i j ↦
    if i ≠ k ∧ j ≠ k ∧ i ≠ j then π k * π i * π j else 0
  set winInd : Fin N → Fin N → Fin N → ℝ := fun k i j ↦
    if ltoWins R k i j then 1 else 0
  set term : Fin N → Fin N → Fin N → ℝ := fun k i j ↦ d3 k i j * winInd k i j
  have hd3_nonneg : ∀ k i j : Fin N, 0 ≤ d3 k i j := by
    intro k i j
    dsimp only [d3]
    split_ifs
    · exact mul_nonneg (mul_nonneg (hπ.1 k) (hπ.1 i)) (hπ.1 j)
    · exact le_rfl
  have hd3_kji : ∀ k i j : Fin N, d3 k j i = d3 k i j := by
    intro k i j
    dsimp only [d3]
    split_ifs with h1 h2 h2
    · ring
    · exact False.elim (h2 ⟨h1.2.1, h1.1, h1.2.2.symm⟩)
    · exact False.elim (h1 ⟨h2.2.1, h2.1, h2.2.2.symm⟩)
    · rfl
  have hd3_ijk : ∀ k i j : Fin N, d3 i j k = d3 k i j := by
    intro k i j
    dsimp only [d3]
    split_ifs with h1 h2 h2
    · ring
    · exact False.elim (h2 ⟨h1.2.1.symm, h1.2.2, h1.1.symm⟩)
    · exact False.elim (h1 ⟨h2.2.2.symm, h2.1.symm, h2.2.1⟩)
    · rfl
  have hd3_jki : ∀ k i j : Fin N, d3 j k i = d3 k i j :=
    fun k i j ↦ (hd3_ijk i j k).trans (hd3_ijk k i j)
  have hd3_ikj : ∀ k i j : Fin N, d3 i k j = d3 k i j :=
    fun k i j ↦ (hd3_kji i j k).trans (hd3_ijk k i j)
  have hterm_comm : ∀ k i j : Fin N, term k i j = term k j i := by
    intro k i j
    dsimp only [term, winInd]
    rw [hd3_kji k i j]
    congr 1
    have hiff := ltoWins_comm R k i j
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (hiff.mp h1))
    · exact False.elim (h1 (hiff.mpr h2))
    · rfl
  have hlow_k : ∀ k ∈ S,
      (1 - α) * (π k * weightedLTODenom π k) ≤
        ∑ i : Fin N, ∑ j : Fin N, term k i j := by
    intro k hk
    have hkα : weightedLTOPValue R π k ≤ α := (Finset.mem_filter.mp hk).2
    rw [weightedLTOPValue_def, div_le_iff₀ (hpos k)] at hkα
    have hpart :
        (∑ p ∈ (ltoPairs k).filter (fun p ↦ ltoWins R k p.1 p.2), π p.1 * π p.2) +
          (∑ p ∈ (ltoPairs k).filter (fun p ↦ ¬ ltoWins R k p.1 p.2), π p.1 * π p.2) =
        weightedLTODenom π k := by
      rw [Finset.sum_filter_add_sum_filter_not, sum_ltoPairs_mul_eq_weightedLTODenom hπ.2 k]
    have hwin_ge :
        (1 - α) * weightedLTODenom π k ≤
          ∑ p ∈ (ltoPairs k).filter (fun p ↦ ltoWins R k p.1 p.2), π p.1 * π p.2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hwin_ge (hπ.1 k)
    have hsum_eq :
        π k * (∑ p ∈ (ltoPairs k).filter (fun p ↦ ltoWins R k p.1 p.2), π p.1 * π p.2) =
          ∑ i : Fin N, ∑ j : Fin N, term k i j := by
      rw [Finset.mul_sum, Finset.sum_filter, ← Fintype.sum_prod_type']
      refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans
        (Finset.sum_subset (Finset.subset_univ (ltoPairs k)) ?_)
      · have hmem : p.1 ≠ k ∧ p.2 ≠ k ∧ p.1 ≠ p.2 := mem_ltoPairs_iff.mp hp
        have hd3 : d3 k p.1 p.2 = π k * π p.1 * π p.2 := by
          dsimp only [d3]
          split_ifs
          rfl
        dsimp only [term, winInd]
        rw [hd3]
        split_ifs <;> ring
      · intro p _ hp
        have hnot : ¬ (p.1 ≠ k ∧ p.2 ≠ k ∧ p.1 ≠ p.2) :=
          fun h ↦ hp (mem_ltoPairs_iff.mpr h)
        have hd3 : d3 k p.1 p.2 = 0 := by
          dsimp only [d3]
          split_ifs
          rfl
        dsimp only [term]
        rw [hd3, zero_mul]
    linarith
  have hRHS_eq :
      (1 - α) * (∑ k ∈ S, π k * weightedLTODenom π k) =
        (1 - α) * (L1 - 2 * L2 + 2 * L3 - L1 * (∑ l : Fin N, π l ^ 2)) := by
    congr 1
    have hdenom_k : ∀ k ∈ S,
        π k * weightedLTODenom π k =
          π k - 2 * π k ^ 2 + 2 * π k ^ 3 - π k * (∑ l : Fin N, π l ^ 2) := by
      intro k _
      rw [weightedLTODenom_def]
      have herase : ∑ l ∈ Finset.univ.erase k, π l ^ 2 = (∑ l : Fin N, π l ^ 2) - π k ^ 2 := by
        have h := Finset.sum_erase_add Finset.univ (fun l ↦ π l ^ 2) (Finset.mem_univ k)
        linarith
      rw [herase]
      ring
    rw [Finset.sum_congr rfl hdenom_k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  set sumI := ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, term k i j
  set sumII := ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, term k i j
  set sumIII := ∑ k ∈ S, ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, term k i j
  have hsplit_total :
      (∑ k ∈ S, ∑ i : Fin N, ∑ j : Fin N, term k i j) =
        sumI + 2 * sumII + sumIII := by
    have hsplit_k : ∀ k ∈ S,
        (∑ i : Fin N, ∑ j : Fin N, term k i j) =
          (∑ i ∈ S, ∑ j ∈ S, term k i j) +
          (∑ i ∈ S, ∑ j ∈ Sᶜ, term k i j) +
          (∑ i ∈ Sᶜ, ∑ j ∈ S, term k i j) +
          (∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, term k i j) := by
      intro k _
      rw [← Finset.sum_add_sum_compl S (fun i ↦ ∑ j : Fin N, term k i j)]
      have hS :
          (∑ i ∈ S, ∑ j : Fin N, term k i j) =
            (∑ i ∈ S, ∑ j ∈ S, term k i j) + (∑ i ∈ S, ∑ j ∈ Sᶜ, term k i j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (Finset.sum_add_sum_compl S (fun j ↦ term k i j)).symm
      have hSc :
          (∑ i ∈ Sᶜ, ∑ j : Fin N, term k i j) =
            (∑ i ∈ Sᶜ, ∑ j ∈ S, term k i j) + (∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, term k i j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (Finset.sum_add_sum_compl S (fun j ↦ term k i j)).symm
      rw [hS, hSc]
      ring
    have hsym_k : ∀ k ∈ S,
        (∑ i ∈ Sᶜ, ∑ j ∈ S, term k i j) = ∑ i ∈ S, ∑ j ∈ Sᶜ, term k i j := by
      intro k _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact hterm_comm k j i
    rw [Finset.sum_congr rfl hsplit_k, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_congr rfl hsym_k]
    dsimp only [sumI, sumII, sumIII]
    ring
  have hboundI :
      sumI ≤ (1 / 3 : ℝ) * (L1 ^ 3 - 3 * L1 * L2 + 2 * L3) := by
    have hcyc2 :
        sumI = ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, term j k i :=
      sum_triple_cycle S term
    have hcyc1 :
        sumI = ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, term i j k :=
      hcyc2.trans (sum_triple_cycle S fun k i j ↦ term j k i)
    have h3 :
        3 * sumI ≤ ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, d3 k i j := by
      have h3eq :
          3 * sumI =
            ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, (term k i j + term i j k + term j k i) := by
        calc
          3 * sumI =
              (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, term k i j) +
                (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, term i j k) +
                (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, term j k i) := by
            rw [← hcyc1, ← hcyc2]
            ring
          _ = ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, (term k i j + term i j k + term j k i) := by
            simp_rw [← Finset.sum_add_distrib]
      rw [h3eq]
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [term]
      rw [hd3_ijk k i j, hd3_jki k i j, ← mul_add, ← mul_add]
      exact mul_le_of_le_one_right (hd3_nonneg k i j) (ltoWins_ind_add_cyclic_le_one R k i j)
    rw [sum_distinct3_mul_eq S π] at h3
    linarith
  have hboundII :
      2 * sumII ≤ (L1 ^ 2 - L2) * (1 - L1) := by
    have hswap :
        sumII = ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, term i k j := by
      dsimp only [sumII]
      rw [Finset.sum_comm]
    have h2eq :
        2 * sumII = ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, (term k i j + term i k j) := by
      calc
        2 * sumII =
            (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, term k i j) +
              (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, term i k j) := by
          rw [← hswap]
          ring
        _ = ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, (term k i j + term i k j) := by
          simp_rw [← Finset.sum_add_distrib]
    have h2le :
        2 * sumII ≤ ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, d3 k i j := by
      rw [h2eq]
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [term]
      rw [hd3_ikj k i j, ← mul_add]
      exact mul_le_of_le_one_right (hd3_nonneg k i j) (ltoWins_ind_add_swap_le_one R k i j)
    have hcompl1 : ∑ j ∈ Sᶜ, π j = 1 - L1 := by
      have h := Finset.sum_add_sum_compl S π
      linarith [hπ.2]
    rw [sum_distinct3_two_one_eq S π, hcompl1] at h2le
    exact h2le
  have hboundIII :
      sumIII ≤ L1 * ((1 - L1) ^ 2 - ((∑ l : Fin N, π l ^ 2) - L2)) := by
    have hle :
        sumIII ≤ ∑ k ∈ S, ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, d3 k i j := by
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [term, winInd]
      refine mul_le_of_le_one_right (hd3_nonneg k i j) ?_
      split_ifs <;> norm_num
    have hcompl1 : ∑ i ∈ Sᶜ, π i = 1 - L1 := by
      have h := Finset.sum_add_sum_compl S π
      linarith [hπ.2]
    have hcompl2 : ∑ i ∈ Sᶜ, π i ^ 2 = (∑ l : Fin N, π l ^ 2) - L2 := by
      have h := Finset.sum_add_sum_compl S (fun i ↦ π i ^ 2)
      linarith
    rw [sum_distinct3_one_two_eq S π, hcompl1, hcompl2] at hle
    exact hle
  have hlow_sum :
      (1 - α) * (L1 - 2 * L2 + 2 * L3 - L1 * (∑ l : Fin N, π l ^ 2)) ≤
        sumI + 2 * sumII + sumIII := by
    rw [← hRHS_eq, ← hsplit_total, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ by
      have h := hlow_k k hk
      linarith
  linarith

/-- Any binary indicator vector $z \in \{0, 1\}^N$ has first propensity power sum
$L_1(z) \le 1$ when $\pi$ is a propensity vector. -/
theorem weightedPowerSum_one_le_one_of_isBinaryIndicator {N : ℕ} {π : Fin N → ℝ}
    (hπ : IsPropensityVec π) {z : Fin N → ℝ} (hz : IsBinaryIndicator z) :
    weightedPowerSum π 1 z ≤ 1 := by
  rw [weightedPowerSum_def, ← hπ.2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [pow_one]
  rcases hz i with h0 | h1
  · rw [h0, mul_zero]
    exact hπ.1 i
  · rw [h1, mul_one]

/-- The weighted rejection probability of `weightedLTOPValue` at level $\alpha$ is achieved by a
feasible binary indicator vector satisfying the cubic tournament packing constraint. -/
theorem exists_binaryIndicator_weightedRejectProb_eq {N : ℕ}
    (R : Finset (Fin N) → Fin N → ℝ) {π : Fin N → ℝ} (hπ : IsPropensityVec π)
    (hpos : ∀ I : Fin N, 0 < weightedLTODenom π I) (α : ℝ) :
    ∃ z : Fin N → ℝ,
      IsBinaryIndicator z ∧ SatisfiesWeightedLTOCubicConstraint π α z ∧
        weightedRejectProb π (weightedLTOPValue R π) α = weightedPowerSum π 1 z :=
  ⟨weightedStrangeIndicator R π α,
    isBinaryIndicator_weightedStrangeIndicator R π α,
    satisfiesWeightedLTOCubicConstraint_weightedStrangeIndicator R hπ hpos α,
    (weightedPowerSum_one_weightedStrangeIndicator_eq_weightedRejectProb R π α).symm⟩

/-- The weighted rejection probability
$\mathbb{P}_{I \sim \pi}(p_{\mathrm{w\text{-}LTO}}(\pi) \le \alpha)$
is upper bounded by the optimal value of the binary integer program maximizing $L_1(z)$ subject to
$z \in \{0, 1\}^N$ and `SatisfiesWeightedLTOCubicConstraint π α z`. -/
theorem weightedRejectProb_weightedLTOPValue_le_sSup {N : ℕ}
    (R : Finset (Fin N) → Fin N → ℝ) {π : Fin N → ℝ} (hπ : IsPropensityVec π)
    (hpos : ∀ I : Fin N, 0 < weightedLTODenom π I) (α : ℝ) :
    weightedRejectProb π (weightedLTOPValue R π) α ≤
      sSup (weightedPowerSum π 1 ''
        {z : Fin N → ℝ | IsBinaryIndicator z ∧ SatisfiesWeightedLTOCubicConstraint π α z}) := by
  rw [← weightedPowerSum_one_weightedStrangeIndicator_eq_weightedRejectProb R π α]
  refine le_csSup ?_ ?_
  · refine ⟨1, ?_⟩
    rintro _ ⟨z, ⟨hz, _⟩, rfl⟩
    exact weightedPowerSum_one_le_one_of_isBinaryIndicator hπ hz
  · exact ⟨weightedStrangeIndicator R π α,
      ⟨isBinaryIndicator_weightedStrangeIndicator R π α,
        satisfiesWeightedLTOCubicConstraint_weightedStrangeIndicator R hπ hpos α⟩,
      rfl⟩

/-! ### Sensitivity Analysis Propensity Box and Closed-Form Type-I Error Bound -/

/-- The sensitivity analysis propensity uncertainty box
$B_\Gamma = \{\pi \in \Delta^{N-1} :
\pi_i \in [1 / (\Gamma N), \Gamma / N] \text{ for all } i\}$. -/
def InSensitivityBox {N : ℕ} (Γ : ℝ) (π : Fin N → ℝ) : Prop :=
  IsPropensityVec π ∧ ∀ i : Fin N, 1 / (Γ * (N : ℝ)) ≤ π i ∧ π i ≤ Γ / (N : ℝ)

/-- Definitional characterization of `InSensitivityBox`. -/
theorem inSensitivityBox_def {N : ℕ} (Γ : ℝ) (π : Fin N → ℝ) :
    InSensitivityBox Γ π ↔
      IsPropensityVec π ∧ ∀ i : Fin N, 1 / (Γ * (N : ℝ)) ≤ π i ∧ π i ≤ Γ / (N : ℝ) :=
  Iff.rfl

@[simp]
theorem inSensitivityBox_iff {N : ℕ} (Γ : ℝ) (π : Fin N → ℝ) :
    InSensitivityBox Γ π ↔
      IsPropensityVec π ∧ ∀ i : Fin N, 1 / (Γ * (N : ℝ)) ≤ π i ∧ π i ≤ Γ / (N : ℝ) :=
  Iff.rfl

/-- The closed-form finite-sample Type-I error bound function for the weighted Leave-Two-Out
placebo test over the sensitivity box $B_\Gamma$. -/
noncomputable def weightedLTOErrorBoundFn (N : ℕ) (Γ α : ℝ) : ℝ :=
  (3 - 3 * Γ / (N : ℝ) -
    Real.sqrt (9 * (1 - Γ / (N : ℝ)) ^ 2 -
      12 * (-4 * Γ ^ 2 / (3 * (N : ℝ) ^ 2) + Γ / (N : ℝ) +
        α * (1 - (2 * Γ + 1) / (N : ℝ) + 2 * Γ ^ 2 / (N : ℝ) ^ 2)))) / 2

/-- Definitional unfolding of `weightedLTOErrorBoundFn`. -/
theorem weightedLTOErrorBoundFn_def (N : ℕ) (Γ α : ℝ) :
    weightedLTOErrorBoundFn N Γ α =
      (3 - 3 * Γ / (N : ℝ) -
        Real.sqrt (9 * (1 - Γ / (N : ℝ)) ^ 2 -
          12 * (-4 * Γ ^ 2 / (3 * (N : ℝ) ^ 2) + Γ / (N : ℝ) +
            α * (1 - (2 * Γ + 1) / (N : ℝ) + 2 * Γ ^ 2 / (N : ℝ) ^ 2)))) / 2 :=
  rfl

/-- At $\Gamma = 1$ (uniform assignment), `weightedLTOErrorBoundFn N 1 α` recovers the naive LTO
Type-I error bound `ltoErrorBoundFn N α`. -/
theorem weightedLTOErrorBoundFn_one_eq_ltoErrorBoundFn (N : ℕ) (α : ℝ) :
    weightedLTOErrorBoundFn N 1 α = ltoErrorBoundFn N α := by
  rw [weightedLTOErrorBoundFn_def, ltoErrorBoundFn_def]
  have hinner :
      9 * (1 - 1 / (N : ℝ)) ^ 2 -
        12 * (-4 * 1 ^ 2 / (3 * (N : ℝ) ^ 2) + 1 / (N : ℝ) +
          α * (1 - (2 * 1 + 1) / (N : ℝ) + 2 * 1 ^ 2 / (N : ℝ) ^ 2)) =
      9 * (1 - 1 / (N : ℝ)) ^ 2 -
        12 * (-4 / (3 * (N : ℝ) ^ 2) + 1 / (N : ℝ) +
          α * (1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ))) := by
    rcases eq_or_ne (N : ℝ) 0 with hN | hN
    · simp [hN]
    · field_simp
      ring
  rw [mul_one, hinner]

private lemma one_div_le_sum_sq_of_sum_eq_one {N : ℕ} (hN : 0 < N) {π : Fin N → ℝ}
    (hsum : ∑ i : Fin N, π i = 1) :
    1 / (N : ℝ) ≤ ∑ i : Fin N, π i ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hnonneg : 0 ≤ ∑ i : Fin N, (π i - 1 / (N : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand :
      (∑ i : Fin N, (π i - 1 / (N : ℝ)) ^ 2) =
        (∑ i : Fin N, π i ^ 2) - 1 / (N : ℝ) := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        (π i - 1 / (N : ℝ)) ^ 2 =
          π i ^ 2 - 2 * (1 / (N : ℝ)) * π i + (1 / (N : ℝ)) ^ 2 := by
      intro i _
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  linarith

private lemma one_le_gamma_of_inSensitivityBox {N : ℕ} (hN : 0 < N) {Γ : ℝ} {π : Fin N → ℝ}
    (hBox : InSensitivityBox Γ π) :
    1 ≤ Γ := by
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hle : (1 : ℝ) ≤ ∑ _i : Fin N, (Γ / (N : ℝ)) := by
    rw [← hBox.1.2]
    exact Finset.sum_le_sum fun i _ ↦ (hBox.2 i).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  rwa [mul_div_cancel₀ _ hNne] at hle

private lemma weightedLTODenom_pos_of_inSensitivityBox {N : ℕ} (hN : 3 ≤ N) {Γ : ℝ}
    {π : Fin N → ℝ} (hBox : InSensitivityBox Γ π) (I : Fin N) :
    0 < weightedLTODenom π I := by
  have hNpos : 0 < N := by omega
  have hΓ : 1 ≤ Γ := one_le_gamma_of_inSensitivityBox hNpos hBox
  have hπpos : ∀ i : Fin N, 0 < π i := by
    intro i
    have hdiv : 0 < 1 / (Γ * (N : ℝ)) :=
      div_pos one_pos (mul_pos (by linarith) (Nat.cast_pos.mpr hNpos))
    exact hdiv.trans_le (hBox.2 i).1
  rw [← sum_ltoPairs_mul_eq_weightedLTODenom hBox.1.2 I]
  have hcard : 0 < (ltoPairs I).card := by
    rw [card_ltoPairs]
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  exact Finset.sum_pos' (fun q _ ↦ mul_nonneg (hBox.1.1 q.1) (hBox.1.1 q.2))
    ⟨p, hp, mul_pos (hπpos p.1) (hπpos p.2)⟩

private lemma le_smaller_root_of_quadratic {β B C : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hB : 2 ≤ B) (hC : 0 < C)
    (hq1 : 1 - B + 3 * C < 0)
    (hquad : 0 ≤ β * (β ^ 2 - B * β + 3 * C)) :
    β ≤ (B - Real.sqrt (B ^ 2 - 12 * C)) / 2 := by
  have hD_gt_sq : (B - 2) ^ 2 < B ^ 2 - 12 * C := by
    have : (B ^ 2 - 12 * C) - (B - 2) ^ 2 = -4 * (1 - B + 3 * C) := by ring
    linarith
  have hD_pos : 0 < B ^ 2 - 12 * C := by
    have : 0 ≤ (B - 2) ^ 2 := sq_nonneg _
    linarith
  have hsqrt_gt : B - 2 < Real.sqrt (B ^ 2 - 12 * C) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ B - 2)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hD_gt_sq
  have hroot2_gt_one : 1 < (B + Real.sqrt (B ^ 2 - 12 * C)) / 2 := by linarith
  have hsqrt_le_B : Real.sqrt (B ^ 2 - 12 * C) ≤ B := by
    have hle : B ^ 2 - 12 * C ≤ B ^ 2 := by linarith
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by linarith : 0 ≤ B))
  rcases eq_or_lt_of_le hβ0 with hβeq | hβpos
  · linarith
  · have hq_nonneg : 0 ≤ β ^ 2 - B * β + 3 * C :=
      nonneg_of_mul_nonneg_right hquad hβpos
    have hfactor :
        β ^ 2 - B * β + 3 * C =
          (β - (B - Real.sqrt (B ^ 2 - 12 * C)) / 2) *
            (β - (B + Real.sqrt (B ^ 2 - 12 * C)) / 2) := by
      have hsq : Real.sqrt (B ^ 2 - 12 * C) ^ 2 = B ^ 2 - 12 * C :=
        Real.sq_sqrt hD_pos.le
      calc
        β ^ 2 - B * β + 3 * C = (β - B / 2) ^ 2 - (B ^ 2 - 12 * C) / 4 := by ring
        _ = (β - B / 2) ^ 2 - Real.sqrt (B ^ 2 - 12 * C) ^ 2 / 4 := by rw [hsq]
        _ = (β - (B - Real.sqrt (B ^ 2 - 12 * C)) / 2) *
              (β - (B + Real.sqrt (B ^ 2 - 12 * C)) / 2) := by ring
    rw [hfactor] at hq_nonneg
    have hsecond_neg : β - (B + Real.sqrt (B ^ 2 - 12 * C)) / 2 < 0 := by linarith
    by_contra hlt
    have hfirst_pos : 0 < β - (B - Real.sqrt (B ^ 2 - 12 * C)) / 2 := by linarith
    have hprod_neg := mul_neg_of_pos_of_neg hfirst_pos hsecond_neg
    linarith

private lemma sensitivity_quadratic_aux {γ α invN C : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 3)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 4)
    (hinv0 : 0 < invN) (hinv1 : invN ≤ 1 / 4)
    (hC : C = α * (1 - invN) - (4 / 3 - 2 * α) * γ ^ 2 + (1 - 2 * α) * γ) :
    2 ≤ 3 * (1 - γ) ∧ 0 < C ∧ 1 - 3 * (1 - γ) + 3 * C < 0 := by
  refine ⟨by linarith, ?_, ?_⟩
  · rw [hC]
    have h1 : 0 < -(4 / 3 : ℝ) * γ ^ 2 + γ := by nlinarith
    have h2 : 0 ≤ α * (1 - invN - 2 * γ + 2 * γ ^ 2) :=
      mul_nonneg hα0 (by nlinarith)
    linarith
  · have hrew :
        1 - 3 * (1 - γ) + 3 * C =
          3 * (-2 / 3 + α * (1 - invN) +
            ((2 - 2 * α) * γ - (4 / 3 - 2 * α) * γ ^ 2)) := by
      rw [hC]
      ring
    have hgtilde :
        (2 - 2 * α) * γ - (4 / 3 - 2 * α) * γ ^ 2 ≤
          (2 - 2 * α) * (1 / 4 : ℝ) - (4 / 3 - 2 * α) * (1 / 4 : ℝ) ^ 2 := by
      have hdiff :
          ((2 - 2 * α) * (1 / 4 : ℝ) - (4 / 3 - 2 * α) * (1 / 4 : ℝ) ^ 2) -
            ((2 - 2 * α) * γ - (4 / 3 - 2 * α) * γ ^ 2) =
          (1 / 4 - γ) * (2 - 2 * α - (4 / 3 - 2 * α) * (γ + 1 / 4)) := by
        ring
      have hnonneg :
          0 ≤ (1 / 4 - γ) * (2 - 2 * α - (4 / 3 - 2 * α) * (γ + 1 / 4)) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    have hα_term : α * (1 - invN) ≤ α := by nlinarith
    linarith

/-- Closed-form finite-sample Type-I error bound for the weighted Leave-Two-Out placebo test over
the sensitivity box $B_\Gamma$: when $N \ge 4$, $\alpha \in [0, 1 / 3]$, $\Gamma \le N / 4$, and
$\pi \in B_\Gamma$, we have
$\mathbb{P}_{I \sim \pi}(p_{\mathrm{w\text{-}LTO}}(\pi) \le \alpha) \le
\mathrm{weightedLTOErrorBoundFn}(N, \Gamma, \alpha)$. -/
theorem weightedRejectProb_weightedLTOPValue_le_bound {N : ℕ} (hN : 4 ≤ N)
    (R : Finset (Fin N) → Fin N → ℝ) {π : Fin N → ℝ} {Γ α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 3) (hΓ : Γ ≤ (N : ℝ) / 4)
    (hBox : InSensitivityBox Γ π) :
    weightedRejectProb π (weightedLTOPValue R π) α ≤ weightedLTOErrorBoundFn N Γ α := by
  have hNpos : 0 < N := by omega
  have hN3 : 3 ≤ N := by omega
  have hNr4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNrpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNrne : (N : ℝ) ≠ 0 := hNrpos.ne'
  have hΓ1 : 1 ≤ Γ := one_le_gamma_of_inSensitivityBox hNpos hBox
  have hpos : ∀ I : Fin N, 0 < weightedLTODenom π I :=
    weightedLTODenom_pos_of_inSensitivityBox hN3 hBox
  have hcs : 1 / (N : ℝ) ≤ ∑ l : Fin N, π l ^ 2 :=
    one_div_le_sum_sq_of_sum_eq_one hNpos hBox.1.2
  set z := weightedStrangeIndicator R π α
  set β := weightedRejectProb π (weightedLTOPValue R π) α
  have hβ0 : 0 ≤ β := weightedRejectProb_nonneg hBox.1 _ _
  have hβ1 : β ≤ 1 := weightedRejectProb_le_one hBox.1 _ _
  have hL1 : weightedPowerSum π 1 z = β :=
    weightedPowerSum_one_weightedStrangeIndicator_eq_weightedRejectProb R π α
  have hcubic := satisfiesWeightedLTOCubicConstraint_weightedStrangeIndicator R hBox.1 hpos α
  rw [satisfiesWeightedLTOCubicConstraint_def, hL1] at hcubic
  set γ := Γ / (N : ℝ)
  have hγ_pos : 0 < γ := div_pos (by linarith) hNrpos
  have hγ_le : γ ≤ 1 / 4 := by
    dsimp only [γ]
    rw [div_le_iff₀ hNrpos]
    linarith
  have h1N_pos : 0 < 1 / (N : ℝ) := one_div_pos.mpr hNrpos
  have h1N_le : 1 / (N : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hNrpos]
    linarith
  have hg_bound :
      (4 / 3 - 2 * α) * weightedPowerSum π 3 z -
        (1 + β - 2 * α) * weightedPowerSum π 2 z ≥
      β * ((4 / 3 - 2 * α) * γ ^ 2 - (1 + β - 2 * α) * γ) := by
    have hrew :
        (4 / 3 - 2 * α) * weightedPowerSum π 3 z -
          (1 + β - 2 * α) * weightedPowerSum π 2 z =
        ∑ i : Fin N, (π i * z i) *
          ((4 / 3 - 2 * α) * π i ^ 2 - (1 + β - 2 * α) * π i) := by
      rw [weightedPowerSum_def, weightedPowerSum_def, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hRHS :
        β * ((4 / 3 - 2 * α) * γ ^ 2 - (1 + β - 2 * α) * γ) =
          ∑ i : Fin N, (π i * z i) *
            ((4 / 3 - 2 * α) * γ ^ 2 - (1 + β - 2 * α) * γ) := by
      rw [← Finset.sum_mul, ← hL1, weightedPowerSum_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_one]
    rw [hrew, hRHS]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hzi : 0 ≤ z i := by
      rcases isBinaryIndicator_weightedStrangeIndicator R π α i with h0 | h1 <;> linarith
    have hpz : 0 ≤ π i * z i := mul_nonneg (hBox.1.1 i) hzi
    refine mul_le_mul_of_nonneg_left ?_ hpz
    have hπi_le : π i ≤ γ := (hBox.2 i).2
    have hπi_0 : 0 ≤ π i := hBox.1.1 i
    have hdiff :
        ((4 / 3 - 2 * α) * π i ^ 2 - (1 + β - 2 * α) * π i) -
          ((4 / 3 - 2 * α) * γ ^ 2 - (1 + β - 2 * α) * γ) =
        (γ - π i) * (1 + β - 2 * α - (4 / 3 - 2 * α) * (π i + γ)) := by
      ring
    have hfactor2 : 0 ≤ 1 + β - 2 * α - (4 / 3 - 2 * α) * (π i + γ) := by
      nlinarith
    have hprod : 0 ≤ (γ - π i) * (1 + β - 2 * α - (4 / 3 - 2 * α) * (π i + γ)) :=
      mul_nonneg (by linarith) hfactor2
    linarith
  have hcs_mul : β * α * (1 - ∑ l : Fin N, π l ^ 2) ≤ β * α * (1 - 1 / (N : ℝ)) := by
    have hβa : 0 ≤ β * α := mul_nonneg hβ0 hα0
    nlinarith
  set C := -4 * Γ ^ 2 / (3 * (N : ℝ) ^ 2) + Γ / (N : ℝ) +
    α * (1 - (2 * Γ + 1) / (N : ℝ) + 2 * Γ ^ 2 / (N : ℝ) ^ 2)
  have hC_eq :
      C = α * (1 - 1 / (N : ℝ)) - (4 / 3 - 2 * α) * γ ^ 2 + (1 - 2 * α) * γ := by
    dsimp only [C, γ]
    field_simp
    ring
  have hβ_quad : 0 ≤ β * (β ^ 2 - 3 * (1 - γ) * β + 3 * C) := by
    have h1 :
        β * ((1 / 3 : ℝ) * β ^ 2 - (1 - γ) * β + C) =
          ((1 / 3 : ℝ) * β ^ 3 - β ^ 2 + β * α * (1 - 1 / (N : ℝ))) -
            β * ((4 / 3 - 2 * α) * γ ^ 2 - (1 + β - 2 * α) * γ) := by
      rw [hC_eq]
      ring
    linarith
  obtain ⟨hB, hC_pos, hq1⟩ :=
    sensitivity_quadratic_aux hα0 hα1 hγ_pos hγ_le h1N_pos h1N_le hC_eq
  have hroot := le_smaller_root_of_quadratic hβ0 hβ1 hB hC_pos hq1 hβ_quad
  have hfn_eq :
      weightedLTOErrorBoundFn N Γ α =
        (3 * (1 - γ) - Real.sqrt ((3 * (1 - γ)) ^ 2 - 12 * C)) / 2 := by
    rw [weightedLTOErrorBoundFn_def]
    dsimp only [C, γ]
    have h1 : 3 - 3 * Γ / (N : ℝ) = 3 * (1 - Γ / (N : ℝ)) := by ring
    have h2 : 9 * (1 - Γ / (N : ℝ)) ^ 2 = (3 * (1 - Γ / (N : ℝ))) ^ 2 := by ring
    rw [h1, h2]
  rwa [hfn_eq]

/-! ### Quadratic Programming Reformulation for Sensitivity Analysis -/

/-- Decidability of `ltoWins R I j k` from a decidable predicate on pairs. -/
instance instDecidableLtoWinsCurried {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N)
    [h : DecidablePred (fun p : Fin N × Fin N ↦ ltoWins R I p.1 p.2)]
    (j k : Fin N) : Decidable (ltoWins R I j k) :=
  h (j, k)

/-- The zero-one sensitivity analysis loss matrix $G \in \mathbb{R}^{N \times N}$ with entries
$G_{j,k} = \mathbb{I}(I \not\succ j, k)$ for $(j, k) \in \mathrm{ltoPairs}(I)$ and $0$ otherwise. -/
noncomputable def sensitivityLossMatrix {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (I : Fin N) : Matrix (Fin N) (Fin N) ℝ := by
  classical
  exact Matrix.of fun j k ↦ if (j, k) ∈ ltoPairs I ∧ ¬ ltoWins R I j k then 1 else 0

/-- Definitional unfolding of `sensitivityLossMatrix`. -/
theorem sensitivityLossMatrix_def {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (I j k : Fin N)
    [DecidablePred (fun p : Fin N × Fin N ↦ ltoWins R I p.1 p.2)] :
    sensitivityLossMatrix R I j k =
      if (j, k) ∈ ltoPairs I ∧ ¬ ltoWins R I j k then 1 else 0 := by
  unfold sensitivityLossMatrix
  dsimp only [Matrix.of_apply]
  split_ifs <;> rfl

/-- The quadratic programming matrix $A = G + \alpha I_N - 2\alpha e_I e_I^\top$ for sensitivity
analysis of the weighted Leave-Two-Out placebo test at significance level $\alpha$. -/
noncomputable def sensitivityQPMatrix {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (I : Fin N) (α : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦
    sensitivityLossMatrix R I j k + (if j = k then α else 0) -
      (if j = I ∧ k = I then 2 * α else 0)

/-- Definitional unfolding of `sensitivityQPMatrix`. -/
theorem sensitivityQPMatrix_def {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (I : Fin N) (α : ℝ) (j k : Fin N) :
    sensitivityQPMatrix R I α j k =
      sensitivityLossMatrix R I j k + (if j = k then α else 0) -
        (if j = I ∧ k = I then 2 * α else 0) :=
  rfl

/-- Algebraic quadratic-form identity relating $\pi^\top A \pi + 2\alpha \pi_I - \alpha$ to the
numerator and denominator of `weightedLTOPValue`. -/
theorem dotProduct_sensitivityQPMatrix_mulVec {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (π : Fin N → ℝ) (I : Fin N) (α : ℝ)
    [DecidablePred (fun p : Fin N × Fin N ↦ ltoWins R I p.1 p.2)] :
    dotProduct π ((sensitivityQPMatrix R I α).mulVec π) + 2 * α * π I - α =
      (∑ p ∈ (ltoPairs I).filter (fun p ↦ ¬ ltoWins R I p.1 p.2), π p.1 * π p.2) -
        α * weightedLTODenom π I := by
  set g : Fin N → Fin N → ℝ := fun j k ↦
    if (j, k) ∈ ltoPairs I ∧ ¬ ltoWins R I j k then 1 else 0
  have hqp :
      dotProduct π ((sensitivityQPMatrix R I α).mulVec π) =
        (∑ j : Fin N, ∑ k : Fin N, π j * g j k * π k) +
          (∑ j : Fin N, ∑ k : Fin N, π j * (if j = k then α else 0) * π k) -
          (∑ j : Fin N, ∑ k : Fin N, π j * (if j = I ∧ k = I then 2 * α else 0) * π k) := by
    simp only [Matrix.mulVec, dotProduct]
    simp only [sensitivityQPMatrix_def, sensitivityLossMatrix_def]
    dsimp only [g]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hG :
      (∑ j : Fin N, ∑ k : Fin N, π j * g j k * π k) =
        ∑ p ∈ (ltoPairs I).filter (fun p ↦ ¬ ltoWins R I p.1 p.2), π p.1 * π p.2 := by
    rw [Finset.sum_filter, ← Fintype.sum_prod_type']
    refine (Finset.sum_subset (Finset.subset_univ (ltoPairs I)) ?_).symm.trans ?_
    · intro ⟨j, k⟩ _ hjk
      dsimp only [g]
      split_ifs with h
      · exact False.elim (hjk h.1)
      · ring
    · refine Finset.sum_congr rfl fun ⟨j, k⟩ hjk ↦ ?_
      change π j * g j k * π k = if ¬ ltoWins R I j k then π j * π k else 0
      have hg : g j k = if ¬ ltoWins R I j k then 1 else 0 := by
        dsimp only [g]
        split_ifs with h1 h2 h2
        · exact False.elim (h1.2 h2)
        · rfl
        · rfl
        · exact False.elim (h1 ⟨hjk, h2⟩)
      rw [hg]
      split_ifs <;> ring
  have hDiag :
      (∑ j : Fin N, ∑ k : Fin N, π j * (if j = k then α else 0) * π k) =
        α * ∑ j : Fin N, π j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_erase_add Finset.univ
      (fun k ↦ π j * (if j = k then α else 0) * π k) (Finset.mem_univ j)]
    have h0 :
        (∑ k ∈ Finset.univ.erase j, π j * (if j = k then α else 0) * π k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      simp [hne]
    rw [h0, zero_add]
    simp only [↓reduceIte]
    ring
  have hII :
      (∑ j : Fin N, ∑ k : Fin N, π j * (if j = I ∧ k = I then 2 * α else 0) * π k) =
        2 * α * π I ^ 2 := by
    rw [← Finset.sum_erase_add Finset.univ
      (fun j ↦ ∑ k : Fin N, π j * (if j = I ∧ k = I then 2 * α else 0) * π k)
      (Finset.mem_univ I)]
    have h0 :
        (∑ j ∈ Finset.univ.erase I,
          ∑ k : Fin N, π j * (if j = I ∧ k = I then 2 * α else 0) * π k) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : j ≠ I := (Finset.mem_erase.mp hj).1
      simp [hne]
    rw [h0, zero_add]
    rw [← Finset.sum_erase_add Finset.univ
      (fun k ↦ π I * (if I = I ∧ k = I then 2 * α else 0) * π k) (Finset.mem_univ I)]
    have h0' :
        (∑ k ∈ Finset.univ.erase I,
          π I * (if I = I ∧ k = I then 2 * α else 0) * π k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : k ≠ I := (Finset.mem_erase.mp hk).1
      simp [hne]
    rw [h0', zero_add]
    simp only [and_self, ↓reduceIte]
    ring
  have herase :
      ∑ l : Fin N, π l ^ 2 = (∑ l ∈ Finset.univ.erase I, π l ^ 2) + π I ^ 2 := by
    exact (Finset.sum_erase_add Finset.univ (fun l ↦ π l ^ 2) (Finset.mem_univ I)).symm
  rw [hqp, hG, hDiag, hII, weightedLTODenom_def, herase]
  ring

/-- When `0 < weightedLTODenom π I`, the condition $p_{\mathrm{w\text{-}LTO}}(\pi) > \alpha$ is
equivalent to the quadratic programming inequality
$\pi^\top A \pi + 2\alpha \pi_I > \alpha$. -/
theorem weightedLTOPValue_gt_iff_qp {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (π : Fin N → ℝ) (I : Fin N) (hpos : 0 < weightedLTODenom π I) (α : ℝ) :
    α < weightedLTOPValue R π I ↔
      α < dotProduct π ((sensitivityQPMatrix R I α).mulVec π) + 2 * α * π I := by
  classical
  rw [weightedLTOPValue_def, lt_div_iff₀ hpos]
  have hid := dotProduct_sensitivityQPMatrix_mulVec R π I α
  constructor <;> intro h <;> linarith

/-- Over the sensitivity uncertainty box $B_\Gamma$ (with $N \ge 3$), the existence of a propensity
vector $\pi \in B_\Gamma$ with $p_{\mathrm{w\text{-}LTO}}(\pi) > \alpha$ is equivalent to the
existence of $\pi \in B_\Gamma$ satisfying $\pi^\top A \pi + 2\alpha \pi_I > \alpha$. -/
theorem exists_inSensitivityBox_weightedLTOPValue_gt_iff_qp {N : ℕ} (hN : 3 ≤ N)
    (R : Finset (Fin N) → Fin N → ℝ) (Γ : ℝ) (I : Fin N) (α : ℝ) :
    (∃ π : Fin N → ℝ, InSensitivityBox Γ π ∧ α < weightedLTOPValue R π I) ↔
      (∃ π : Fin N → ℝ, InSensitivityBox Γ π ∧
        α < dotProduct π ((sensitivityQPMatrix R I α).mulVec π) + 2 * α * π I) := by
  refine exists_congr fun π ↦ and_congr_right fun hBox ↦ ?_
  exact weightedLTOPValue_gt_iff_qp R π I (weightedLTODenom_pos_of_inSensitivityBox hN hBox I) α

end Papers.arxiv_2401_07152.SyntheticControl
end
