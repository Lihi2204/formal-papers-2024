module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Takumi Noro, and Koki Ho,
   "Analysis and Design of Satellite Constellation Spare Strategy Using Markov Chain",
   arXiv:2408.09250 (v1), https://arxiv.org/abs/2408.09250 (AAS 24-165, 2024).
   Original paper copyright (c) 2024 Seungyeop Han, Takumi Noro, and Koki Ho, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Unichain

/-!
# Markov Chain Core Infrastructure for Satellite Constellation Spare Strategies

This module formalizes the foundational finite-state Markov chain machinery used across the direct
and indirect resupply analyses of satellite constellation spare management:

1. **Standard simplex and probability distributions**: `standardSimplex`, bridged to
   `ProbabilityTheory.IsProbDist` and `Convexity.StdSimplex`, together with nonemptiness,
   compactness, convexity, and closedness.
2. **Descending stock-level indexing and state-division matrices**: the descending bijection
   `stockIdx` and level map `stockLevel` matching $\pi = [\pi_N, \dots, \pi_0]^\top$, the
   diagonal state-division projectors `stateDivPos` ($C_r^+$) and `stateDivNeg` ($C_r^-$), their
   orthogonal idempotent algebra, vector action, and block-matrix reindexing via `splitStockEquiv`.
3. **Weighted $\ell_1$-contraction Neumann series and matrix inverse continuity**: entrywise
   summability and invertibility of $I - A$ when $\sum_i w_i A_{ij} \le \theta w_j$ ($\theta < 1$),
   the nonnegative Neumann series expansion of $(I - A)^{-1}$, scalar specializations for
   $\alpha P$ with $P$ column-stochastic and $\alpha \in [0, 1)$, total-mass formula
   $\sum_i ((I - \alpha P)^{-1} v)_i = (1 - \alpha)^{-1} \sum_i v_i$, and continuity of matrix
   inversion on unit loci (`continuousOn_matrix_inv`).
4. **Column-stochastic unichain stationary distributions and continuity**: sufficient $k$-step
   positive reachability criterion for `Pᵀ.IsUnichain`, canonical stationary distribution
   `colStochasticStationary`, uniqueness, and continuity on families of column-stochastic matrices
   with unichain transposes (`continuousOn_colStochasticStationary`).

## Main declarations

* `Papers.«arxiv-2408.09250».standardSimplex`,
  `Papers.«arxiv-2408.09250».mem_standardSimplex_iff`,
  `Papers.«arxiv-2408.09250».nonempty_standardSimplex`,
  `Papers.«arxiv-2408.09250».isCompact_standardSimplex`,
  `Papers.«arxiv-2408.09250».convex_standardSimplex`,
  `Papers.«arxiv-2408.09250».isClosed_standardSimplex`.
* `Papers.«arxiv-2408.09250».stockIdx`, `Papers.«arxiv-2408.09250».stockLevel`,
  `Papers.«arxiv-2408.09250».stateDivPos`, `Papers.«arxiv-2408.09250».stateDivNeg`,
  `Papers.«arxiv-2408.09250».splitStockEquiv`,
  `Papers.«arxiv-2408.09250».stateDivPos_add_stateDivNeg`,
  `Papers.«arxiv-2408.09250».stateDivPos_reindex_eq_fromBlocks`,
  `Papers.«arxiv-2408.09250».stateDivNeg_reindex_eq_fromBlocks`.
* `Papers.«arxiv-2408.09250».pow_weighted_sum_le`,
  `Papers.«arxiv-2408.09250».summable_pow_of_weighted_lt_one`,
  `Papers.«arxiv-2408.09250».isUnit_one_sub_of_weighted_lt_one`,
  `Papers.«arxiv-2408.09250».hasSum_pow_inv_one_sub_of_weighted_lt_one`,
  `Papers.«arxiv-2408.09250».inv_one_sub_nonneg_of_weighted_lt_one`,
  `Papers.«arxiv-2408.09250».mulVec_inv_one_sub_hasSum_of_weighted_lt_one`,
  `Papers.«arxiv-2408.09250».isUnit_one_sub_smul_of_colStochastic`,
  `Papers.«arxiv-2408.09250».hasSum_smul_pow_inv_one_sub_of_colStochastic`,
  `Papers.«arxiv-2408.09250».inv_one_sub_smul_nonneg_of_colStochastic`,
  `Papers.«arxiv-2408.09250».sum_inv_one_sub_smul_mulVec`,
  `Papers.«arxiv-2408.09250».continuousOn_matrix_inv`.
* `Papers.«arxiv-2408.09250».isUnichain_transpose_of_colStochastic_exists_pow_pos`,
  `Papers.«arxiv-2408.09250».colStochasticStationary`,
  `Papers.«arxiv-2408.09250».isProbDist_colStochasticStationary`,
  `Papers.«arxiv-2408.09250».mem_standardSimplex_colStochasticStationary`,
  `Papers.«arxiv-2408.09250».mulVec_colStochasticStationary`,
  `Papers.«arxiv-2408.09250».eq_colStochasticStationary_of_mulVec`,
  `Papers.«arxiv-2408.09250».continuousOn_colStochasticStationary`.

## Source correspondence

* `AAStemplatev2_0_6.tex` (`arXiv:2408.09250v1`), Section 2.3
  (lines 125–183: state-space vector convention $\pi_k$, stationary distributions, state-division
  matrices $C_r^+, C_r^-$) plus weighted $\ell_1$-contraction Neumann series and unichain stationary
  continuity lemmas supporting Sections 3–4.

-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2408_09250

/-! ### 1. Standard simplex and `IsProbDist` bridge -/

section StandardSimplex

/-- The standard probability simplex on `Fin (N + 1)` embedded in `Fin (N + 1) → ℝ`. -/
def standardSimplex (N : ℕ) : Set (Fin (N + 1) → ℝ) :=
  Set.range fun t : Convexity.StdSimplex ℝ (Fin (N + 1)) ↦ (t.weights : Fin (N + 1) → ℝ)

/-- Definitional formula for `standardSimplex`. -/
theorem standardSimplex_def (N : ℕ) :
    standardSimplex N =
      Set.range fun t : Convexity.StdSimplex ℝ (Fin (N + 1)) ↦ (t.weights : Fin (N + 1) → ℝ) := by
  rfl

/-- Membership in `standardSimplex N` coincides with `ProbabilityTheory.IsProbDist`. -/
@[simp, grind =]
theorem mem_standardSimplex_iff (N : ℕ) {p : Fin (N + 1) → ℝ} :
    p ∈ standardSimplex N ↔ ProbabilityTheory.IsProbDist p := by
  rw [standardSimplex_def, Convexity.StdSimplex.mem_range_toFun_comp_weights_iff,
    ProbabilityTheory.isProbDist_iff]

/-- The standard simplex `standardSimplex N` is nonempty for every `N : ℕ`. -/
theorem nonempty_standardSimplex (N : ℕ) : (standardSimplex N).Nonempty := by
  exact ⟨(Convexity.StdSimplex.single (0 : Fin (N + 1)) :
    Convexity.StdSimplex ℝ (Fin (N + 1))).weights, Set.mem_range_self _⟩

/-- The standard simplex `standardSimplex N` is compact. -/
theorem isCompact_standardSimplex (N : ℕ) : IsCompact (standardSimplex N) := by
  rw [standardSimplex_def]
  exact isCompact_range
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (N + 1))).continuous

/-- The standard simplex `standardSimplex N` is convex over `ℝ`. -/
theorem convex_standardSimplex (N : ℕ) : Convex ℝ (standardSimplex N) := by
  rw [standardSimplex_def]
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin (N + 1))

/-- The standard simplex `standardSimplex N` is closed in `Fin (N + 1) → ℝ`. -/
theorem isClosed_standardSimplex (N : ℕ) : IsClosed (standardSimplex N) :=
  (isCompact_standardSimplex N).isClosed

end StandardSimplex

/-! ### 2. Descending stock-level indexing and state division matrices -/

section StockIndexing

/-- Descending stock-level equivalence on `Fin (N + 1)`: index `0` corresponds to stock level `N`
and index `N` corresponds to stock level `0`. -/
def stockIdx (N : ℕ) : Fin (N + 1) ≃ Fin (N + 1) :=
  Fin.revPerm

/-- Definitional formula for `stockIdx`. -/
theorem stockIdx_def (N : ℕ) : stockIdx N = Fin.revPerm := by
  rfl

/-- Coordinate evaluation of `stockIdx`. -/
@[simp, grind =]
theorem stockIdx_apply (N : ℕ) (i : Fin (N + 1)) : stockIdx N i = Fin.rev i := by
  rfl

/-- Symmetry involution of `stockIdx`. -/
@[simp, grind =]
theorem stockIdx_symm (N : ℕ) : (stockIdx N).symm = stockIdx N := by
  rfl

/-- Stock level `N - i` corresponding to vector index `i : Fin (N + 1)` under the descending
ordering $\pi = [\pi_N, \pi_{N-1}, \dots, \pi_0]^\top$. -/
def stockLevel (N : ℕ) (i : Fin (N + 1)) : ℕ :=
  (Fin.rev i : ℕ)

/-- Definitional formula for `stockLevel`. -/
theorem stockLevel_def (N : ℕ) (i : Fin (N + 1)) : stockLevel N i = (Fin.rev i : ℕ) := by
  rfl

/-- Every stock level lies strictly below `N + 1`. -/
theorem stockLevel_lt_succ (N : ℕ) (i : Fin (N + 1)) : stockLevel N i < N + 1 :=
  (Fin.rev i).isLt

/-- Evaluating `stockLevel` at `stockIdx N k` recovers `(k : ℕ)`. -/
@[grind =]
theorem stockLevel_stockIdx (N : ℕ) (k : Fin (N + 1)) : stockLevel N (stockIdx N k) = (k : ℕ) := by
  simp [stockLevel_def, stockIdx_apply]

/-- Evaluating `stockLevel` at `Fin.rev k` recovers `(k : ℕ)`. -/
@[simp, grind =]
theorem stockLevel_rev (N : ℕ) (k : Fin (N + 1)) : stockLevel N (Fin.rev k) = (k : ℕ) := by
  simp [stockLevel_def]

/-- Evaluating `stockIdx` at the stock level of `i` recovers `i`. -/
@[grind =]
theorem stockIdx_stockLevel (N : ℕ) (i : Fin (N + 1)) :
    stockIdx N ⟨stockLevel N i, stockLevel_lt_succ N i⟩ = i := by
  ext
  simp only [stockIdx_apply, stockLevel_def, Fin.val_rev]
  have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.isLt
  omega

/-- Reversing the index built from `stockLevel N i` recovers `i`. -/
@[simp, grind =]
theorem rev_stockLevel (N : ℕ) (i : Fin (N + 1)) :
    Fin.rev ⟨stockLevel N i, stockLevel_lt_succ N i⟩ = i :=
  stockIdx_stockLevel N i

/-- `stockIdx N` is an involution on `Fin (N + 1)`. -/
theorem stockIdx_involutive (N : ℕ) : Function.Involutive (stockIdx N) :=
  Fin.rev_involutive

/-- Index `0` corresponds to the maximum stock level `N`. -/
theorem stockLevel_zero (N : ℕ) : stockLevel N 0 = N := by
  simp [stockLevel_def]

/-- The final index `Fin.last N` corresponds to stock level `0`. -/
theorem stockLevel_last (N : ℕ) : stockLevel N (Fin.last N) = 0 := by
  simp [stockLevel_def]

/-- Arithmetic expression `stockLevel N i = N - (i : ℕ)`. -/
theorem stockLevel_eq_sub (N : ℕ) (i : Fin (N + 1)) : stockLevel N i = N - (i : ℕ) := by
  rw [stockLevel_def, Fin.val_rev]
  omega

end StockIndexing

section StateDivisionMatrices

/-- Upper state-division matrix $C_r^+$ projecting onto coordinates with stock level strictly
greater than `r`. -/
def stateDivPos (N r : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j ∧ r < stockLevel N i then 1 else 0

/-- Definitional formula for `stateDivPos`. -/
theorem stateDivPos_def (N r : ℕ) :
    stateDivPos N r = Matrix.of fun i j ↦ if i = j ∧ r < stockLevel N i then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `stateDivPos`. -/
@[simp, grind =]
theorem stateDivPos_apply (N r : ℕ) (i j : Fin (N + 1)) :
    stateDivPos N r i j = if i = j ∧ r < stockLevel N i then 1 else 0 := by
  rfl

/-- Lower state-division matrix $C_r^-$ projecting onto coordinates with stock level at most `r`. -/
def stateDivNeg (N r : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j ∧ stockLevel N i ≤ r then 1 else 0

/-- Definitional formula for `stateDivNeg`. -/
theorem stateDivNeg_def (N r : ℕ) :
    stateDivNeg N r = Matrix.of fun i j ↦ if i = j ∧ stockLevel N i ≤ r then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `stateDivNeg`. -/
@[simp, grind =]
theorem stateDivNeg_apply (N r : ℕ) (i j : Fin (N + 1)) :
    stateDivNeg N r i j = if i = j ∧ stockLevel N i ≤ r then 1 else 0 := by
  rfl

/-- Every entry of `stateDivPos N r` is nonnegative. -/
theorem stateDivPos_nonneg (N r : ℕ) (i j : Fin (N + 1)) : 0 ≤ stateDivPos N r i j := by
  rw [stateDivPos_apply]
  split_ifs <;> norm_num

/-- Every entry of `stateDivNeg N r` is nonnegative. -/
theorem stateDivNeg_nonneg (N r : ℕ) (i j : Fin (N + 1)) : 0 ≤ stateDivNeg N r i j := by
  rw [stateDivNeg_apply]
  split_ifs <;> norm_num

/-- Resolution of the identity $C_r^+ + C_r^- = I_{N+1}$. -/
theorem stateDivPos_add_stateDivNeg (N r : ℕ) : stateDivPos N r + stateDivNeg N r = 1 := by
  ext i j
  simp only [Matrix.add_apply, stateDivPos_apply, stateDivNeg_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hlt : r < stockLevel N i
    · simp [hlt, not_le.mpr hlt]
    · simp [hlt, not_lt.mp hlt]
  · simp [hij]

private lemma diagInd_mul {N : ℕ} (p q : Fin (N + 1) → Prop) [DecidablePred p] [DecidablePred q] :
    (Matrix.of fun i j : Fin (N + 1) ↦ if i = j ∧ p i then (1 : ℝ) else 0) *
      (Matrix.of fun i j : Fin (N + 1) ↦ if i = j ∧ q i then (1 : ℝ) else 0) =
      Matrix.of fun i j : Fin (N + 1) ↦ if i = j ∧ (p i ∧ q i) then (1 : ℝ) else 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply, Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      by_cases hp : p i <;> by_cases hq : q i <;> simp [hp, hq]
    · simp [hij]
  · intro k _ hki
    simp [hki.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Idempotence of $C_r^+$: `stateDivPos N r * stateDivPos N r = stateDivPos N r`. -/
theorem stateDivPos_mul_self (N r : ℕ) : stateDivPos N r * stateDivPos N r = stateDivPos N r := by
  rw [stateDivPos_def, diagInd_mul]
  ext i j
  simp

/-- Idempotence of $C_r^-$: `stateDivNeg N r * stateDivNeg N r = stateDivNeg N r`. -/
theorem stateDivNeg_mul_self (N r : ℕ) : stateDivNeg N r * stateDivNeg N r = stateDivNeg N r := by
  rw [stateDivNeg_def, diagInd_mul]
  ext i j
  simp

/-- Orthogonality of state-division projectors: `stateDivPos N r * stateDivNeg N r = 0`. -/
theorem stateDivPos_mul_stateDivNeg (N r : ℕ) : stateDivPos N r * stateDivNeg N r = 0 := by
  rw [stateDivPos_def, stateDivNeg_def, diagInd_mul]
  ext i j
  simp [not_le]

/-- Orthogonality of state-division projectors: `stateDivNeg N r * stateDivPos N r = 0`. -/
theorem stateDivNeg_mul_stateDivPos (N r : ℕ) : stateDivNeg N r * stateDivPos N r = 0 := by
  rw [stateDivNeg_def, stateDivPos_def, diagInd_mul]
  ext i j
  simp

/-- Coordinate action of $C_r^+$ on a vector `v`: keeps coordinates with `r < stockLevel N i`
and zeroes the rest. -/
theorem stateDivPos_mulVec_apply (N r : ℕ) (v : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (stateDivPos N r *ᵥ v) i = if r < stockLevel N i then v i else 0 := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · by_cases hlt : r < stockLevel N i <;> simp [hlt]
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Coordinate action of $C_r^-$ on a vector `v`: keeps coordinates with `stockLevel N i ≤ r`
and zeroes the rest. -/
theorem stateDivNeg_mulVec_apply (N r : ℕ) (v : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (stateDivNeg N r *ᵥ v) i = if stockLevel N i ≤ r then v i else 0 := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · by_cases hle : stockLevel N i ≤ r <;> simp [hle]
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Total mass decomposition under the state-division projectors $C_r^+$ and $C_r^-$. -/
theorem sum_stateDivPos_mulVec_add_stateDivNeg_mulVec (N r : ℕ) (v : Fin (N + 1) → ℝ) :
    (∑ i, (stateDivPos N r *ᵥ v) i) + (∑ i, (stateDivNeg N r *ᵥ v) i) = ∑ i, v i := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := congr_fun
    (by rw [← Matrix.add_mulVec, stateDivPos_add_stateDivNeg, Matrix.one_mulVec] :
      stateDivPos N r *ᵥ v + stateDivNeg N r *ᵥ v = v) i
  simpa using h

/-- Splitting equivalence decomposing `Fin (N + 1)` into the upper block `Fin (N - r)` (stock
levels `N, …, r + 1`) and the lower block `Fin (r + 1)` (stock levels `r, …, 0`) when `r ≤ N`. -/
def splitStockEquiv (N r : ℕ) (hr : r ≤ N) : Fin (N - r) ⊕ Fin (r + 1) ≃ Fin (N + 1) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Definitional formula for `splitStockEquiv`. -/
theorem splitStockEquiv_def (N r : ℕ) (hr : r ≤ N) :
    splitStockEquiv N r hr = finSumFinEquiv.trans (finCongr (by omega)) := by
  rfl

/-- Evaluation of `splitStockEquiv` on the left summand `Fin (N - r)`. -/
@[simp, grind =]
theorem splitStockEquiv_apply_inl (N r : ℕ) (hr : r ≤ N) (i : Fin (N - r)) :
    (splitStockEquiv N r hr (Sum.inl i) : ℕ) = i := by
  simp [splitStockEquiv_def, finSumFinEquiv_apply_left]

/-- Evaluation of `splitStockEquiv` on the right summand `Fin (r + 1)`. -/
@[simp, grind =]
theorem splitStockEquiv_apply_inr (N r : ℕ) (hr : r ≤ N) (j : Fin (r + 1)) :
    (splitStockEquiv N r hr (Sum.inr j) : ℕ) = (N - r) + j := by
  simp [splitStockEquiv_def, finSumFinEquiv_apply_right]

private lemma lt_stockLevel_splitStockEquiv_inl (N r : ℕ) (hr : r ≤ N) (i : Fin (N - r)) :
    r < stockLevel N (splitStockEquiv N r hr (Sum.inl i)) := by
  rw [stockLevel_eq_sub, splitStockEquiv_apply_inl]
  omega

private lemma stockLevel_splitStockEquiv_inr_le (N r : ℕ) (hr : r ≤ N) (j : Fin (r + 1)) :
    stockLevel N (splitStockEquiv N r hr (Sum.inr j)) ≤ r := by
  rw [stockLevel_eq_sub, splitStockEquiv_apply_inr]
  omega

/-- Block-matrix correspondence for $C_r^+$: under `splitStockEquiv N r hr`, `stateDivPos N r`
is `diag(I_{N-r}, 0_{r+1})`. -/
theorem stateDivPos_reindex_eq_fromBlocks (N r : ℕ) (hr : r ≤ N) :
    (stateDivPos N r).reindex (splitStockEquiv N r hr).symm (splitStockEquiv N r hr).symm =
      Matrix.fromBlocks (1 : Matrix (Fin (N - r)) (Fin (N - r)) ℝ) 0 0 0 := by
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  rcases a with i | i <;> rcases b with j | j
  · have hlt := lt_stockLevel_splitStockEquiv_inl N r hr i
    simp [stateDivPos_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, hlt,
      (splitStockEquiv N r hr).injective.eq_iff]
  · simp [stateDivPos_apply, Matrix.fromBlocks_apply₁₂,
      (splitStockEquiv N r hr).injective.eq_iff]
  · simp [stateDivPos_apply, Matrix.fromBlocks_apply₂₁,
      (splitStockEquiv N r hr).injective.eq_iff]
  · have hnot : ¬ r < stockLevel N (splitStockEquiv N r hr (Sum.inr i)) :=
      not_lt.mpr (stockLevel_splitStockEquiv_inr_le N r hr i)
    simp [stateDivPos_apply, Matrix.fromBlocks_apply₂₂, hnot]

/-- Block-matrix correspondence for $C_r^-$: under `splitStockEquiv N r hr`, `stateDivNeg N r`
is `diag(0_{N-r}, I_{r+1})`. -/
theorem stateDivNeg_reindex_eq_fromBlocks (N r : ℕ) (hr : r ≤ N) :
    (stateDivNeg N r).reindex (splitStockEquiv N r hr).symm (splitStockEquiv N r hr).symm =
      Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) := by
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  rcases a with i | i <;> rcases b with j | j
  · have hnot : ¬ stockLevel N (splitStockEquiv N r hr (Sum.inl i)) ≤ r :=
      not_le.mpr (lt_stockLevel_splitStockEquiv_inl N r hr i)
    simp [stateDivNeg_apply, Matrix.fromBlocks_apply₁₁, hnot]
  · simp [stateDivNeg_apply, Matrix.fromBlocks_apply₁₂,
      (splitStockEquiv N r hr).injective.eq_iff]
  · simp [stateDivNeg_apply, Matrix.fromBlocks_apply₂₁,
      (splitStockEquiv N r hr).injective.eq_iff]
  · have hle := stockLevel_splitStockEquiv_inr_le N r hr i
    simp [stateDivNeg_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, hle,
      (splitStockEquiv N r hr).injective.eq_iff]

end StateDivisionMatrices

/-! ### 3. Weighted `ℓ¹`-contraction Neumann series and matrix inverse continuity -/

section WeightedNeumannSeries

/-- Inductive weighted column-sum bound for powers of a nonnegative matrix `A` satisfying
`∑ i, w i * A i j ≤ θ * w j` for a positive weight vector `w` and `0 ≤ θ`. -/
theorem pow_weighted_sum_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) {θ : ℝ} (hθ : 0 ≤ θ)
    (hbound : ∀ j, ∑ i, w i * A i j ≤ θ * w j) (k : ℕ) (j : Fin N) :
    (∀ i, 0 ≤ (A ^ k) i j) ∧ ∑ i, w i * (A ^ k) i j ≤ θ ^ k * w j := by
  have hratio : ∀ k j, (∀ i, 0 ≤ (A ^ k) i j) ∧
      (∑ i, w i * (A ^ k) i j) / w j ≤ θ ^ k := by
    intro k
    induction k with
    | zero =>
      intro j
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [pow_zero, Matrix.one_apply]
        split_ifs <;> norm_num
      · simp [pow_zero, Matrix.one_apply, div_self (hw j).ne']
    | succ k ih =>
      intro j
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun m _ ↦ mul_nonneg ((ih m).1 i) (hA m j)
      · rw [div_le_iff₀ (hw j)]
        calc
          ∑ i, w i * (A ^ (k + 1)) i j
              = ∑ i, w i * ∑ m, (A ^ k) i m * A m j := by
                simp only [pow_succ, Matrix.mul_apply]
          _ = ∑ m, (∑ i, w i * (A ^ k) i m) * A m j := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ ≤ ∑ m, (θ ^ k * w m) * A m j := by
                refine Finset.sum_le_sum fun m _ ↦ ?_
                have hm : ∑ i, w i * (A ^ k) i m ≤ θ ^ k * w m :=
                  (div_le_iff₀ (hw m)).mp (ih m).2
                exact mul_le_mul_of_nonneg_right hm (hA m j)
          _ = θ ^ k * ∑ m, w m * A m j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ ↦ by ring
          _ ≤ θ ^ k * (θ * w j) := mul_le_mul_of_nonneg_left (hbound j) (pow_nonneg hθ k)
          _ = θ ^ (k + 1) * w j := by rw [pow_succ]; ring
  obtain ⟨hnn, hdiv⟩ := hratio k j
  exact ⟨hnn, (div_le_iff₀ (hw j)).mp hdiv⟩

/-- Entrywise summability of `fun k ↦ (A ^ k) i j` when `A` is a weighted `ℓ¹` contraction with
rate `θ < 1`. -/
theorem summable_pow_of_weighted_lt_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ < 1) (hbound : ∀ j, ∑ i, w i * A i j ≤ θ * w j) (i j : Fin N) :
    Summable fun k : ℕ ↦ (A ^ k) i j := by
  refine Summable.of_nonneg_of_le (fun k ↦ (pow_weighted_sum_le hA hw hθ hbound k j).1 i)
    (fun k ↦ ?_) ((summable_geometric_of_lt_one hθ hθ1).mul_left (w j / w i))
  have ⟨hnn, hsum⟩ := pow_weighted_sum_le hA hw hθ hbound k j
  have hsingle : w i * (A ^ k) i j ≤ ∑ m, w m * (A ^ k) m j :=
    Finset.single_le_sum (fun m _ ↦ mul_nonneg (hw m).le (hnn m)) (Finset.mem_univ i)
  have hle : w i * (A ^ k) i j ≤ θ ^ k * w j := hsingle.trans hsum
  calc
    (A ^ k) i j = (w i * (A ^ k) i j) / w i := by field_simp [(hw i).ne']
    _ ≤ (θ ^ k * w j) / w i := div_le_div_of_nonneg_right hle (hw i).le
    _ = (w j / w i) * θ ^ k := by ring

private lemma one_sub_mul_neumann_eq_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ < 1) (hbound : ∀ j, ∑ i, w i * A i j ≤ θ * w j) :
    (1 - A) * Matrix.of (fun i j ↦ ∑' k : ℕ, (A ^ k) i j) = 1 := by
  let S : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ ∑' k : ℕ, (A ^ k) i j
  have hs : ∀ i j, Summable fun k : ℕ ↦ (A ^ k) i j :=
    summable_pow_of_weighted_lt_one hA hw hθ hθ1 hbound
  ext i j
  have hAS : (A * S) i j = ∑' k : ℕ, (A ^ (k + 1)) i j := by
    rw [Matrix.mul_apply]
    have hterm (m : Fin N) : A i m * S m j = ∑' k : ℕ, A i m * (A ^ k) m j :=
      ((hs m j).tsum_mul_left (A i m)).symm
    have hhas : HasSum (fun k : ℕ ↦ ∑ m : Fin N, A i m * (A ^ k) m j)
        (∑ m : Fin N, A i m * ∑' k : ℕ, (A ^ k) m j) :=
      hasSum_sum fun m _ ↦ (hs m j).hasSum.mul_left (A i m)
    have hsum_eq : (∑ m : Fin N, A i m * S m j) = ∑' k : ℕ, ∑ m : Fin N, A i m * (A ^ k) m j :=
      hhas.tsum_eq.symm
    rw [hsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [pow_succ', Matrix.mul_apply]
  have hsplit : S i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j + ∑' k : ℕ, (A ^ (k + 1)) i j := by
    simpa [S, pow_zero] using (hs i j).tsum_eq_zero_add
  have hdiff : S i j - (A * S) i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
    rw [hAS, hsplit, add_sub_cancel_right]
  simpa only [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply] using hdiff

/-- Invertibility of `1 - A` when `A` is a nonnegative weighted `ℓ¹` contraction with rate
`θ < 1`. -/
theorem isUnit_one_sub_of_weighted_lt_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ < 1) (hbound : ∀ j, ∑ i, w i * A i j ≤ θ * w j) : IsUnit (1 - A) := by
  have hmul := one_sub_mul_neumann_eq_one hA hw hθ hθ1 hbound
  have hdet : (1 - A).det * (Matrix.of fun i j ↦ ∑' k : ℕ, (A ^ k) i j).det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_one] using congr_arg Matrix.det hmul
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)

/-- Neumann series expansion `(1 - A)⁻¹ i j = ∑' k, (A ^ k) i j` for weighted `ℓ¹`
contractions. -/
theorem hasSum_pow_inv_one_sub_of_weighted_lt_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ < 1) (hbound : ∀ j, ∑ i, w i * A i j ≤ θ * w j) (i j : Fin N) :
    HasSum (fun k : ℕ ↦ (A ^ k) i j) ((1 - A)⁻¹ i j) := by
  have hinv : (1 - A)⁻¹ = Matrix.of fun i j ↦ ∑' k : ℕ, (A ^ k) i j :=
    Matrix.inv_eq_right_inv (one_sub_mul_neumann_eq_one hA hw hθ hθ1 hbound)
  rw [hinv, Matrix.of_apply]
  exact (summable_pow_of_weighted_lt_one hA hw hθ hθ1 hbound i j).hasSum

/-- Entrywise nonnegativity of `(1 - A)⁻¹` for weighted `ℓ¹` contractions. -/
theorem inv_one_sub_nonneg_of_weighted_lt_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ < 1) (hbound : ∀ j, ∑ i, w i * A i j ≤ θ * w j) (i j : Fin N) :
    0 ≤ (1 - A)⁻¹ i j := by
  have hinv : (1 - A)⁻¹ = Matrix.of fun i j ↦ ∑' k : ℕ, (A ^ k) i j :=
    Matrix.inv_eq_right_inv (one_sub_mul_neumann_eq_one hA hw hθ hθ1 hbound)
  rw [hinv, Matrix.of_apply]
  exact tsum_nonneg fun k ↦ (pow_weighted_sum_le hA hw hθ hbound k j).1 i

/-- Neumann series expansion for `(1 - A)⁻¹ *ᵥ v` applied to any vector `v : Fin N → ℝ`. -/
theorem mulVec_inv_one_sub_hasSum_of_weighted_lt_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ < 1) (hbound : ∀ j, ∑ i, w i * A i j ≤ θ * w j)
    (v : Fin N → ℝ) (i : Fin N) :
    HasSum (fun k : ℕ ↦ ((A ^ k) *ᵥ v) i) (((1 - A)⁻¹ *ᵥ v) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact hasSum_sum fun j _ ↦
    (hasSum_pow_inv_one_sub_of_weighted_lt_one hA hw hθ hθ1 hbound i j).mul_right (v j)

private lemma smul_colStochastic_nonneg {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin (N + 1))) {α : ℝ} (hα0 : 0 ≤ α)
    (i j : Fin (N + 1)) : 0 ≤ (α • P) i j :=
  mul_nonneg hα0 (Matrix.nonneg_of_mem_colStochastic hP)

private lemma smul_colStochastic_weighted_bound {N : ℕ}
    {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hP : P ∈ Matrix.colStochastic ℝ (Fin (N + 1)))
    (α : ℝ) (j : Fin (N + 1)) :
    ∑ i : Fin (N + 1), (1 : ℝ) * (α • P) i j ≤ α * (1 : ℝ) := by
  simp only [one_mul, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    Matrix.sum_col_of_mem_colStochastic hP j, mul_one, le_rfl]

/-- Invertibility of `1 - α • P` for any column-stochastic `P` and scalar `0 ≤ α < 1`. -/
theorem isUnit_one_sub_smul_of_colStochastic {N : ℕ}
    {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hP : P ∈ Matrix.colStochastic ℝ (Fin (N + 1)))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) : IsUnit (1 - α • P) :=
  isUnit_one_sub_of_weighted_lt_one (smul_colStochastic_nonneg hP hα0) (fun _ ↦ zero_lt_one)
    hα0 hα1 (smul_colStochastic_weighted_bound hP α)

/-- Neumann series expansion for `(1 - α • P)⁻¹` when `P` is column-stochastic and `0 ≤ α < 1`. -/
theorem hasSum_smul_pow_inv_one_sub_of_colStochastic {N : ℕ}
    {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hP : P ∈ Matrix.colStochastic ℝ (Fin (N + 1)))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : Fin (N + 1)) :
    HasSum (fun k : ℕ ↦ ((α • P) ^ k) i j) ((1 - α • P)⁻¹ i j) :=
  hasSum_pow_inv_one_sub_of_weighted_lt_one (smul_colStochastic_nonneg hP hα0)
    (fun _ ↦ zero_lt_one) hα0 hα1 (smul_colStochastic_weighted_bound hP α) i j

/-- Entrywise nonnegativity of `(1 - α • P)⁻¹` when `P` is column-stochastic and `0 ≤ α < 1`. -/
theorem inv_one_sub_smul_nonneg_of_colStochastic {N : ℕ}
    {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hP : P ∈ Matrix.colStochastic ℝ (Fin (N + 1)))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : Fin (N + 1)) :
    0 ≤ (1 - α • P)⁻¹ i j :=
  inv_one_sub_nonneg_of_weighted_lt_one (smul_colStochastic_nonneg hP hα0)
    (fun _ ↦ zero_lt_one) hα0 hα1 (smul_colStochastic_weighted_bound hP α) i j

/-- Total-mass amplification identity: `∑ i, ((1 - α • P)⁻¹ *ᵥ v) i = (1 - α)⁻¹ * ∑ i, v i`
when `P` is column-stochastic and `0 ≤ α < 1`. -/
theorem sum_inv_one_sub_smul_mulVec {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin (N + 1))) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (v : Fin (N + 1) → ℝ) :
    ∑ i, ((1 - α • P)⁻¹ *ᵥ v) i = (1 - α)⁻¹ * ∑ i, v i := by
  set u := (1 - α • P)⁻¹ *ᵥ v
  have hdet : IsUnit (1 - α • P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_colStochastic hP hα0 hα1)
  have hu : (1 - α • P) *ᵥ u = v := by
    rw [show u = (1 - α • P)⁻¹ *ᵥ v from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hsum_v : ∑ i, v i = (1 - α) * ∑ i, u i := by
    calc
      ∑ i, v i = ∑ i, ((1 - α • P) *ᵥ u) i := by rw [hu]
      _ = ∑ i, (u i - α * (P *ᵥ u) i) := by
            simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul]
      _ = (∑ i, u i) - α * ∑ i, (P *ᵥ u) i := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (1 - α) * ∑ i, u i := by
            rw [Matrix.sum_mulVec_of_mem_colStochastic hP]
            ring
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
  rw [hsum_v, ← mul_assoc, inv_mul_cancel₀ h1α, one_mul]

/-- Continuity of matrix inversion on any subset where `f x` is invertible. -/
theorem continuousOn_matrix_inv {E : Type*} [TopologicalSpace E] {N : ℕ}
    {f : E → Matrix (Fin N) (Fin N) ℝ} {s : Set E} (hf : ContinuousOn f s)
    (hu : ∀ x ∈ s, IsUnit (f x)) : ContinuousOn (fun x ↦ (f x)⁻¹) s := by
  have hcont : Continuous (s.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf
  have hdet : ContinuousOn (fun x ↦ (f x).det) s :=
    continuousOn_iff_continuous_domRestrict.mpr hcont.matrix_det
  have hadj : ContinuousOn (fun x ↦ (f x).adjugate) s :=
    continuousOn_iff_continuous_domRestrict.mpr hcont.matrix_adjugate
  have hne : ∀ x ∈ s, (f x).det ≠ 0 := fun x hx ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hu x hx))
  have hinv_eq : (fun x ↦ (f x)⁻¹) = fun x ↦ (f x).det⁻¹ • (f x).adjugate := by
    ext x i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv_eq]
  exact (hdet.inv₀ hne).smul hadj

end WeightedNeumannSeries

/-! ### 4. Column-stochastic unichain stationary distributions and continuity -/

section ColStochasticStationary

/-- A column-stochastic matrix `P` whose `k`-th power has a strictly positive row `x₀` has a
unichain transpose `Pᵀ` (since every state reaches `x₀` in `k` steps under `Pᵀ`). -/
theorem isUnichain_transpose_of_colStochastic_exists_pow_pos {N : ℕ}
    {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hP : P ∈ Matrix.colStochastic ℝ (Fin (N + 1)))
    (x₀ : Fin (N + 1)) (k : ℕ) (hpos : ∀ y : Fin (N + 1), 0 < (P ^ k) x₀ y) :
    Pᵀ.IsUnichain := by
  have hStoch : ProbabilityTheory.IsStochasticMatrix Pᵀ :=
    (ProbabilityTheory.isStochasticMatrix_iff_mem_rowStochastic Pᵀ).mpr
      ((Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic).mpr hP)
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨x₀, fun y ↦ ⟨k, ?_⟩⟩
  rw [← Matrix.transpose_pow, Matrix.transpose_apply]
  exact hpos y

/-- The unique stationary probability distribution of a column-stochastic matrix `P` whose
transpose `Pᵀ` is unichain. -/
noncomputable def colStochasticStationary {N : ℕ}
    {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (_hP : P ∈ Matrix.colStochastic ℝ (Fin (N + 1))) (hU : Pᵀ.IsUnichain) :
    Fin (N + 1) → ℝ :=
  hU.stationary

/-- Definitional formula for `colStochasticStationary`. -/
theorem colStochasticStationary_def {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin (N + 1))) (hU : Pᵀ.IsUnichain) :
    colStochasticStationary hP hU = hU.stationary := by
  rfl

/-- `colStochasticStationary hP hU` is a probability distribution on `Fin (N + 1)`. -/
theorem isProbDist_colStochasticStationary {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin (N + 1))) (hU : Pᵀ.IsUnichain) :
    ProbabilityTheory.IsProbDist (colStochasticStationary hP hU) := by
  exact hU.isProbDist_stationary

/-- `colStochasticStationary hP hU` lies in `standardSimplex N`. -/
theorem mem_standardSimplex_colStochasticStationary {N : ℕ}
    {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin (N + 1))) (hU : Pᵀ.IsUnichain) :
    colStochasticStationary hP hU ∈ standardSimplex N :=
  (mem_standardSimplex_iff N).mpr (isProbDist_colStochasticStationary hP hU)

/-- Right eigenvector stationarity:
`P *ᵥ colStochasticStationary hP hU = colStochasticStationary hP hU`. -/
theorem mulVec_colStochasticStationary {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin (N + 1))) (hU : Pᵀ.IsUnichain) :
    P *ᵥ colStochasticStationary hP hU = colStochasticStationary hP hU := by
  rw [colStochasticStationary_def, ← Matrix.vecMul_transpose]
  exact (ProbabilityTheory.isStationaryMeasure_iff Pᵀ hU.stationary).mp
    hU.isStationaryMeasure_stationary

/-- Uniqueness of the stationary probability distribution for `P` when `Pᵀ.IsUnichain`. -/
theorem eq_colStochasticStationary_of_mulVec {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin (N + 1))) (hU : Pᵀ.IsUnichain)
    {π : Fin (N + 1) → ℝ} (hπ_prob : ProbabilityTheory.IsProbDist π)
    (hπ_mul : P *ᵥ π = π) :
    π = colStochasticStationary hP hU := by
  rw [colStochasticStationary_def]
  refine hU.eq_stationary hπ_prob ?_
  rw [ProbabilityTheory.isStationaryMeasure_iff, Matrix.vecMul_transpose, hπ_mul]

/-- Continuity of the unique stationary distribution for any continuous family of column-stochastic
matrices whose transposes are unichain on `s`. -/
theorem continuousOn_colStochasticStationary {E : Type*} [TopologicalSpace E] {N : ℕ}
    {s : Set E} {F : E → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hF_cont : ContinuousOn F s)
    (hF_col : ∀ x ∈ s, F x ∈ Matrix.colStochastic ℝ (Fin (N + 1)))
    (hF_uni : ∀ x ∈ s, (F x)ᵀ.IsUnichain) :
    ContinuousOn
      (fun x ↦ @dite (Fin (N + 1) → ℝ) (x ∈ s) (Classical.propDecidable _)
        (fun hx ↦ colStochasticStationary (hF_col x hx) (hF_uni x hx)) (fun _ ↦ 0))
      s := by
  classical
  let g : E → Fin (N + 1) → ℝ :=
    fun x ↦ @dite (Fin (N + 1) → ℝ) (x ∈ s) (Classical.propDecidable _)
      (fun hx ↦ colStochasticStationary (hF_col x hx) (hF_uni x hx)) (fun _ ↦ 0)
  intro x₀ hx₀
  change Tendsto g (𝓝[s] x₀) (𝓝 (g x₀))
  have hg_x₀ : g x₀ = colStochasticStationary (hF_col x₀ hx₀) (hF_uni x₀ hx₀) :=
    dite_eq_left hx₀
  rw [hg_x₀]
  refine (isCompact_standardSimplex N).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [g, dite_eq_left hx]
    exact mem_standardSimplex_colStochasticStationary (hF_col x hx) (hF_uni x hx)
  · intro π hπ_mem hclust
    have hπ_prob : ProbabilityTheory.IsProbDist π := (mem_standardSimplex_iff N).mp hπ_mem
    refine eq_colStochasticStationary_of_mulVec (hF_col x₀ hx₀) (hF_uni x₀ hx₀) hπ_prob ?_
    by_contra hneq
    have hsub_ne : (0 : Fin (N + 1) → ℝ) ≠ F x₀ *ᵥ π - π := by
      intro h0
      exact hneq (sub_eq_zero.mp h0.symm)
    obtain ⟨W₀, W₁, hW₀_open, hW₁_open, h0_W₀, h1_W₁, hdisj⟩ := t2_separation hsub_ne
    have hcont_phi :
        Continuous (fun p : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ × (Fin (N + 1) → ℝ) ↦
          p.1 *ᵥ p.2 - p.2) :=
      (continuous_fst.matrix_mulVec continuous_snd).sub continuous_snd
    have hpre :
        (fun p : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ × (Fin (N + 1) → ℝ) ↦
          p.1 *ᵥ p.2 - p.2) ⁻¹' W₁ ∈ 𝓝 (F x₀, π) :=
      hcont_phi.continuousAt (hW₁_open.mem_nhds h1_W₁)
    rw [nhds_prod_eq] at hpre
    obtain ⟨U_M, hU_M, U_v, hU_v, hsub⟩ := Filter.mem_prod_iff.mp hpre
    have hF_ev : ∀ᶠ x in 𝓝[s] x₀, F x ∈ U_M := hF_cont x₀ hx₀ hU_M
    have hmem_ev : ∀ᶠ x in 𝓝[s] x₀, x ∈ s ∧ F x ∈ U_M :=
      eventually_mem_nhdsWithin.and hF_ev
    have hg_freq : ∃ᶠ x in 𝓝[s] x₀, g x ∈ U_v :=
      mapClusterPt_iff_frequently.mp hclust U_v hU_v
    obtain ⟨x, hgx_mem, hx_s, hFx_mem⟩ := (hg_freq.and_eventually hmem_ev).exists
    have hgx_eq : g x = colStochasticStationary (hF_col x hx_s) (hF_uni x hx_s) :=
      dite_eq_left hx_s
    have hzero : F x *ᵥ g x - g x = 0 := by
      rw [hgx_eq, mulVec_colStochasticStationary (hF_col x hx_s) (hF_uni x hx_s), sub_self]
    have h_in_W₀ : F x *ᵥ g x - g x ∈ W₀ := by rwa [hzero]
    have h_in_W₁ : F x *ᵥ g x - g x ∈ W₁ := hsub (Set.mk_mem_prod hFx_mem hgx_mem)
    exact Set.disjoint_left.mp hdisj h_in_W₀ h_in_W₁

end ColStochasticStationary

end Papers.arxiv_2408_09250
