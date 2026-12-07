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

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case Studies for Positive Linear Satisfiability Networks

Formalization of the three constrained decision and optimization case studies from Wang et al.,
*LinSATNet: The Positive Linear Satisfiability Neural Networks* (arXiv:2407.13917v1):

1. **Traveling Salesman Problem with Extra Constraints (Section 4)**:
   Continuous and binary formulations for TSP with starting/ending cities (`IsTSPSEMatrix`,
   `IsBinaryTSPSEMatrix`) and priority cities (`IsTSPPRIMatrix`, `IsBinaryTSPPRIMatrix`),
   quadratic tour length (`tspTourCost`), doubly stochastic embedding
   (`isTSPSEMatrix_mem_doublyStochastic`), tour-reversal symmetry (`reverseTourMatrix`),
   permutation matrix bijection (`permToMatrix`, `permToMatrix_injective`,
   `binaryTSPSE_iff_exists_perm`, `tspTourCost_permToMatrix`, `binaryTSPPRI_iff_exists_perm`),
   non-vacuity (`exists_tspSE_feasible`, `exists_tspPRI_feasible`), and boundary sharpness.
2. **Partial Graph Matching with Outliers on Both Sides (Section 5)**:
   Continuous and binary rectangular partial matching constraints (`IsPartialGMMatrix`,
   `IsBinaryPartialGMMatrix`), partial bijection matrices (`IsPartialBijectionMatrix`),
   cardinality equivalence (`binaryPartialGM_iff_partialBijection`), graph adjacency preservation
   (`IsGraphPreservingPartialMatch`), graph isomorphism encoding (`graphIsoToMatrix`), partial
   diagonal witnesses (`partialDiagMatrix`), and doubly stochastic inclusion
   (`doublyStochastic_subset_partialGM`).
3. **Predictive Portfolio Allocation (Section 6)**:
   Sharpe ratio (`sharpeRatio`, `sharpeRatio_pos_of_gt`, `sharpeRatio_le_sharpeRatio_of_le`),
   expected portfolio return (`portfolioReturn`), simplex and preference-covering feasibility
   (`IsPortfolioFeasible`), convexity and return bounds, complete feasibility characterizations
   (`exists_portfolioFeasible_iff_of_pos`, `exists_portfolioFeasible_iff_of_nonpos`), and the
   S&P 500 tech-giant benchmark (`exists_portfolioFeasible_sp500_benchmark`).

## Main declarations

- `Papers.arxiv_2407_13917.IsTSPSEMatrix`, `Papers.arxiv_2407_13917.IsBinaryTSPSEMatrix`,
  `Papers.arxiv_2407_13917.IsTSPPRIMatrix`, `Papers.arxiv_2407_13917.IsBinaryTSPPRIMatrix`,
  `Papers.arxiv_2407_13917.tspTourCost`, `Papers.arxiv_2407_13917.permToMatrix`,
  `Papers.arxiv_2407_13917.isTSPSEMatrix_mem_doublyStochastic`,
  `Papers.arxiv_2407_13917.permToMatrix_injective`,
  `Papers.arxiv_2407_13917.binaryTSPSE_iff_exists_perm`,
  `Papers.arxiv_2407_13917.tspTourCost_permToMatrix`,
  `Papers.arxiv_2407_13917.binaryTSPPRI_iff_exists_perm`,
  `Papers.arxiv_2407_13917.exists_tspSE_feasible`,
  `Papers.arxiv_2407_13917.exists_tspPRI_feasible`
- `Papers.arxiv_2407_13917.IsPartialGMMatrix`,
  `Papers.arxiv_2407_13917.IsBinaryPartialGMMatrix`,
  `Papers.arxiv_2407_13917.IsPartialBijectionMatrix`,
  `Papers.arxiv_2407_13917.binaryPartialGM_iff_partialBijection`,
  `Papers.arxiv_2407_13917.IsGraphPreservingPartialMatch`,
  `Papers.arxiv_2407_13917.graphIsoToMatrix`,
  `Papers.arxiv_2407_13917.doublyStochastic_subset_partialGM`
- `Papers.arxiv_2407_13917.sharpeRatio`, `Papers.arxiv_2407_13917.portfolioReturn`,
  `Papers.arxiv_2407_13917.IsPortfolioFeasible`,
  `Papers.arxiv_2407_13917.exists_portfolioFeasible_iff_of_pos`,
  `Papers.arxiv_2407_13917.exists_portfolioFeasible_iff_of_nonpos`,
  `Papers.arxiv_2407_13917.exists_portfolioFeasible_sp500_benchmark`

## Source correspondence

- Section 4.2, Eqs. (17)/(17a)–(17d) & Eq. (18) (TSP-SE and TSP-PRI): `IsTSPSEMatrix`,
  `IsBinaryTSPSEMatrix`, `IsTSPPRIMatrix`, `IsBinaryTSPPRIMatrix`, `tspTourCost`,
  `permToMatrix`, `binaryTSPSE_iff_exists_perm`, `tspTourCost_permToMatrix`,
  `binaryTSPPRI_iff_exists_perm`, `exists_tspSE_feasible`, `exists_tspPRI_feasible`.
- Section 5.2, Eqs. (19a)–(19c) (Partial Graph Matching with Outliers): `IsPartialGMMatrix`,
  `IsBinaryPartialGMMatrix`, `IsPartialBijectionMatrix`,
  `binaryPartialGM_iff_partialBijection`, `IsGraphPreservingPartialMatch`,
  `graphIsoToMatrix`, `doublyStochastic_subset_partialGM`.
- Section 6.2 & 6.4, Eq. (20) (Portfolio Allocation and S&P 500 Benchmark): `sharpeRatio`,
  `portfolioReturn`, `IsPortfolioFeasible`, `exists_portfolioFeasible_iff_of_pos`,
  `exists_portfolioFeasible_iff_of_nonpos`, `exists_portfolioFeasible_sp500_benchmark`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_13917

open Finset Matrix

/-! ### Private Algebraic Helpers -/

private lemma zero_le_of_eq_zero_or_one {x : ℝ} (hx : x = 0 ∨ x = 1) : 0 ≤ x := by
  rcases hx with rfl | rfl <;> norm_num

private lemma le_one_of_eq_zero_or_one {x : ℝ} (hx : x = 0 ∨ x = 1) : x ≤ 1 := by
  rcases hx with rfl | rfl <;> norm_num

private lemma eq_zero_of_sum_le_one_of_eq_one {ι : Type*} [Fintype ι]
    {f : ι → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hsum : ∑ i, f i ≤ 1)
    {a b : ι} (ha : f a = 1) (hab : b ≠ a) : f b = 0 := by
  classical
  have hs : ∑ i ∈ ({a, b} : Finset ι), f i ≤ ∑ i, f i :=
    Finset.sum_le_univ_sum_of_nonneg hf0
  rw [Finset.sum_pair hab.symm, ha] at hs
  have hb0 : 0 ≤ f b := hf0 b
  linarith

private lemma eq_one_unique_of_sum_le_one {ι : Type*} [Fintype ι]
    {f : ι → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hsum : ∑ i, f i ≤ 1)
    {a b : ι} (ha : f a = 1) (hb : f b = 1) : a = b := by
  by_contra hab
  have hzero : f b = 0 := eq_zero_of_sum_le_one_of_eq_one hf0 hsum ha (Ne.symm hab)
  linarith

private lemma exists_eq_one_of_binary_sum_eq_one {ι : Type*} [Fintype ι]
    {f : ι → ℝ} (hbin : ∀ i, f i = 0 ∨ f i = 1) (hsum : ∑ i, f i = 1) :
    ∃ a, f a = 1 := by
  by_contra! hall
  have hzero : ∀ i, f i = 0 := fun i ↦ (hbin i).resolve_right (hall i)
  simp [hzero] at hsum

private lemma sum_le_one_of_binary_unique {ι : Type*} [Fintype ι]
    {f : ι → ℝ} (hbin : ∀ i, f i = 0 ∨ f i = 1)
    (huniq : ∀ a b, f a = 1 → f b = 1 → a = b) : ∑ i, f i ≤ 1 := by
  classical
  by_cases hex : ∃ a, f a = 1
  · rcases hex with ⟨a, ha⟩
    have hother : ∀ i ∈ Finset.univ, i ≠ a → f i = 0 :=
      fun i _ hia ↦ (hbin i).resolve_right fun h1 ↦ hia (huniq i a h1 ha)
    rw [Finset.sum_eq_single a hother (fun h ↦ absurd (Finset.mem_univ a) h), ha]
  · push Not at hex
    have hzero : ∀ i, f i = 0 := fun i ↦ (hbin i).resolve_right (hex i)
    simp [hzero]

private lemma sum_eq_card_filter_one {n₁ n₂ : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hbin : ∀ i j, X i j = 0 ∨ X i j = 1) :
    ∑ i, ∑ j, X i j =
      ((Finset.univ.filter (fun p : Fin n₁ × Fin n₂ ↦ X p.1 p.2 = 1)).card : ℝ) := by
  classical
  rw [← Fintype.sum_prod_type (fun p : Fin n₁ × Fin n₂ ↦ X p.1 p.2)]
  have hterm : ∀ p : Fin n₁ × Fin n₂,
      X p.1 p.2 = if X p.1 p.2 = 1 then (1 : ℝ) else 0 := by
    intro p
    rcases hbin p.1 p.2 with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; simp
  rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Finset.sum_boole]

/-! ### Case Study I: Traveling Salesman Problem with Extra Constraints -/

/-- Continuous matrix relaxation for the Traveling Salesman Problem with fixed starting city `s`
and ending city `e` (TSP-SE): doubly stochastic assignment matrices `X ∈ [0, 1]^{n × n}` satisfying
`X_{s, 0} = 1` and `X_{e, n - 1} = 1`. -/
def IsTSPSEMatrix (n : ℕ) [NeZero n] (s e : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) ∧
    (∀ k, ∑ i, X i k = 1) ∧
    (∀ i, ∑ k, X i k = 1) ∧
    X s ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ = 1 ∧
    X e ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩ = 1

/-- Unfolding lemma for `IsTSPSEMatrix`. -/
lemma isTSPSEMatrix_def (n : ℕ) [NeZero n] (s e : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsTSPSEMatrix n s e X ↔
      (∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) ∧
        (∀ k, ∑ i, X i k = 1) ∧
        (∀ i, ∑ k, X i k = 1) ∧
        X s ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ = 1 ∧
        X e ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩ = 1 :=
  Iff.rfl

/-- Binary integer-programming feasible set for TSP-SE: matrices in `IsTSPSEMatrix n s e` whose
entries lie in `{0, 1}`. -/
def IsBinaryTSPSEMatrix (n : ℕ) [NeZero n] (s e : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsTSPSEMatrix n s e X ∧ ∀ i k, X i k = 0 ∨ X i k = 1

/-- Unfolding lemma for `IsBinaryTSPSEMatrix`. -/
lemma isBinaryTSPSEMatrix_def (n : ℕ) [NeZero n] (s e : Fin n)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsBinaryTSPSEMatrix n s e X ↔ IsTSPSEMatrix n s e X ∧ ∀ i k, X i k = 0 ∨ X i k = 1 :=
  Iff.rfl

/-- Continuous matrix relaxation for the Traveling Salesman Problem with starting city `s`,
ending city `e`, and priority city `p` visited within the first `m` steps (TSP-PRI). -/
def IsTSPPRIMatrix (n : ℕ) [NeZero n] (s e p : Fin n) (m : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsTSPSEMatrix n s e X ∧ ∑ k : Fin n, (if k.val ≤ m then X p k else 0) = 1

/-- Unfolding lemma for `IsTSPPRIMatrix`. -/
lemma isTSPPRIMatrix_def (n : ℕ) [NeZero n] (s e p : Fin n) (m : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsTSPPRIMatrix n s e p m X ↔
      IsTSPSEMatrix n s e X ∧ ∑ k : Fin n, (if k.val ≤ m then X p k else 0) = 1 :=
  Iff.rfl

/-- Binary integer-programming feasible set for TSP-PRI: matrices in `IsTSPPRIMatrix n s e p m`
whose entries lie in `{0, 1}`. -/
def IsBinaryTSPPRIMatrix (n : ℕ) [NeZero n] (s e p : Fin n) (m : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsTSPPRIMatrix n s e p m X ∧ ∀ i k, X i k = 0 ∨ X i k = 1

/-- Unfolding lemma for `IsBinaryTSPPRIMatrix`. -/
lemma isBinaryTSPPRIMatrix_def (n : ℕ) [NeZero n] (s e p : Fin n) (m : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsBinaryTSPPRIMatrix n s e p m X ↔
      IsTSPPRIMatrix n s e p m X ∧ ∀ i k, X i k = 0 ∨ X i k = 1 :=
  Iff.rfl

/-- Equivalence expressing `IsBinaryTSPPRIMatrix` as a binary TSP-SE matrix satisfying the
priority-city step bound. -/
lemma isBinaryTSPPRIMatrix_iff_binaryTSPSE (n : ℕ) [NeZero n] (s e p : Fin n) (m : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsBinaryTSPPRIMatrix n s e p m X ↔
      IsBinaryTSPSEMatrix n s e X ∧ ∑ k : Fin n, (if k.val ≤ m then X p k else 0) = 1 := by
  simp only [IsBinaryTSPPRIMatrix, IsTSPPRIMatrix, IsBinaryTSPSEMatrix]
  tauto

/-- Quadratic TSP tour length objective evaluated on distance matrix `D` and assignment matrix
`X`. -/
def tspTourCost {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, D i j * ∑ k : Fin (n - 1), X i ⟨k.val, by omega⟩ * X j ⟨k.val + 1, by omega⟩

/-- Unfolding lemma for `tspTourCost`. -/
lemma tspTourCost_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    tspTourCost D X =
      ∑ i, ∑ j, D i j * ∑ k : Fin (n - 1), X i ⟨k.val, by omega⟩ * X j ⟨k.val + 1, by omega⟩ := by
  rfl

/-- Nonnegativity of `tspTourCost` when `D` and `X` have nonnegative entries. -/
lemma tspTourCost_nonneg {n : ℕ} {D X : Matrix (Fin n) (Fin n) ℝ}
    (hD : ∀ i j, 0 ≤ D i j) (hX : ∀ i k, 0 ≤ X i k) :
    0 ≤ tspTourCost D X := by
  unfold tspTourCost
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  refine mul_nonneg (hD i j) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact mul_nonneg (hX i _) (hX j _)

/-- Every continuous TSP-SE feasible matrix belongs to the Birkhoff polytope of doubly stochastic
matrices. -/
theorem isTSPSEMatrix_mem_doublyStochastic {n : ℕ} [NeZero n] {s e : Fin n}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsTSPSEMatrix n s e X) :
    X ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  rcases hX with ⟨hbounds, hcol, hrow, _, _⟩
  exact ⟨fun i j ↦ (hbounds i j).1, hrow, hcol⟩

/-- Every continuous TSP-PRI feasible matrix belongs to the Birkhoff polytope of doubly stochastic
matrices. -/
theorem isTSPPRIMatrix_mem_doublyStochastic {n : ℕ} [NeZero n] {s e p : Fin n} {m : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsTSPPRIMatrix n s e p m X) :
    X ∈ doublyStochastic ℝ (Fin n) :=
  isTSPSEMatrix_mem_doublyStochastic hX.1

/-- Permutation matrix `permToMatrix σ` associated with a tour permutation `σ : Equiv.Perm (Fin n)`,
where `permToMatrix σ i k = 1` iff `σ k = i` (city `i` is visited at step `k`). -/
def permToMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ if σ k = i then 1 else 0

/-- Entrywise evaluation lemma for `permToMatrix`. -/
@[simp]
lemma permToMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i k : Fin n) :
    permToMatrix σ i k = if σ k = i then 1 else 0 := by
  rfl

/-- Every permutation matrix `permToMatrix σ` is doubly stochastic. -/
lemma permToMatrix_mem_doublyStochastic {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permToMatrix σ ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_, fun k ↦ ?_⟩
  · simp only [permToMatrix_apply]
    split_ifs <;> norm_num
  · have hrew : ∀ k : Fin n, permToMatrix σ i k = if σ.symm i = k then (1 : ℝ) else 0 := by
      intro k
      simp only [permToMatrix_apply]
      by_cases h : σ.symm i = k
      · have hk : σ k = i := by rw [← h, Equiv.apply_symm_apply]
        simp [h, hk]
      · have hk : σ k ≠ i := fun hk ↦ h (σ.symm_apply_eq.mpr hk.symm)
        simp [h, hk]
    simp_rw [hrew]
    simp
  · simp [permToMatrix_apply]

/-- The map `permToMatrix` from permutations on `Fin n` to `n × n` real matrices is injective. -/
theorem permToMatrix_injective {n : ℕ} : Function.Injective (@permToMatrix n) := by
  intro σ₁ σ₂ h
  ext k
  have h1 : permToMatrix σ₁ (σ₁ k) k = permToMatrix σ₂ (σ₁ k) k := by
    rw [h]
  simp only [permToMatrix_apply, ↓reduceIte] at h1
  split_ifs at h1 with h2
  · exact congrArg Fin.val h2.symm
  · norm_num at h1

/-- If `σ` visits `s` at step `0` and `e` at step `n - 1`, then `permToMatrix σ` is a binary
TSP-SE feasible matrix. -/
theorem permToMatrix_isBinaryTSPSEMatrix {n : ℕ} [NeZero n] {s e : Fin n}
    (σ : Equiv.Perm (Fin n))
    (hs : σ ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ = s)
    (he : σ ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩ = e) :
    IsBinaryTSPSEMatrix n s e (permToMatrix σ) := by
  have hds := mem_doublyStochastic_iff_sum.mp (permToMatrix_mem_doublyStochastic σ)
  refine ⟨⟨fun i k ↦ ⟨hds.1 i k, ?_⟩, hds.2.2, hds.2.1, ?_, ?_⟩, fun i k ↦ ?_⟩
  · simp only [permToMatrix_apply]
    split_ifs <;> norm_num
  · simp only [permToMatrix_apply]
    rw [hs]
    simp
  · simp only [permToMatrix_apply]
    rw [he]
    simp
  · simp only [permToMatrix_apply]
    split_ifs <;> simp

/-- Exact characterization of binary TSP-SE matrices: `X` satisfies `IsBinaryTSPSEMatrix n s e X`
if and only if `X = permToMatrix σ` for a permutation `σ : Equiv.Perm (Fin n)` with `σ 0 = s`
and `σ (n - 1) = e`. -/
theorem binaryTSPSE_iff_exists_perm {n : ℕ} [NeZero n] {s e : Fin n}
    {X : Matrix (Fin n) (Fin n) ℝ} :
    IsBinaryTSPSEMatrix n s e X ↔
      ∃ σ : Equiv.Perm (Fin n),
        σ ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ = s ∧
        σ ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩ = e ∧
        X = permToMatrix σ := by
  constructor
  · rintro ⟨⟨_, hcol, hrow, hs, he⟩, hbin⟩
    have hnonneg : ∀ i k, 0 ≤ X i k := fun i k ↦ zero_le_of_eq_zero_or_one (hbin i k)
    let f : Fin n → Fin n := fun k ↦
      Classical.choose (exists_eq_one_of_binary_sum_eq_one (fun i ↦ hbin i k) (hcol k))
    have hf : ∀ k, X (f k) k = 1 := fun k ↦
      Classical.choose_spec (exists_eq_one_of_binary_sum_eq_one (fun i ↦ hbin i k) (hcol k))
    let g : Fin n → Fin n := fun i ↦
      Classical.choose (exists_eq_one_of_binary_sum_eq_one (fun k ↦ hbin i k) (hrow i))
    have hg : ∀ i, X i (g i) = 1 := fun i ↦
      Classical.choose_spec (exists_eq_one_of_binary_sum_eq_one (fun k ↦ hbin i k) (hrow i))
    have hgf : Function.LeftInverse g f := fun k ↦
      eq_one_unique_of_sum_le_one (fun j ↦ hnonneg (f k) j) (le_of_eq (hrow (f k)))
        (hg (f k)) (hf k)
    have hfg : Function.RightInverse g f := fun i ↦
      eq_one_unique_of_sum_le_one (fun r ↦ hnonneg r (g i)) (le_of_eq (hcol (g i)))
        (hf (g i)) (hg i)
    let σ : Equiv.Perm (Fin n) := ⟨f, g, hgf, hfg⟩
    refine ⟨σ, ?_, ?_, ?_⟩
    · exact eq_one_unique_of_sum_le_one (fun r ↦ hnonneg r _) (le_of_eq (hcol _)) (hf _) hs
    · exact eq_one_unique_of_sum_le_one (fun r ↦ hnonneg r _) (le_of_eq (hcol _)) (hf _) he
    · ext i k
      simp only [permToMatrix_apply]
      split_ifs with hσ
      · rw [← hσ]
        exact hf k
      · exact (hbin i k).resolve_right fun h1 ↦
          hσ (eq_one_unique_of_sum_le_one (fun r ↦ hnonneg r k) (le_of_eq (hcol k)) (hf k) h1)
  · rintro ⟨σ, hs, he, rfl⟩
    exact permToMatrix_isBinaryTSPSEMatrix σ hs he

/-- Evaluation of the quadratic TSP objective `tspTourCost` on a permutation matrix
`permToMatrix σ`: it equals the sum of step distances `D (σ k) (σ (k + 1))` along the path. -/
theorem tspTourCost_permToMatrix {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n)} :
    tspTourCost D (permToMatrix σ) =
      ∑ k : Fin (n - 1), D (σ ⟨k.val, by omega⟩) (σ ⟨k.val + 1, by omega⟩) := by
  unfold tspTourCost
  simp_rw [permToMatrix_apply, Finset.mul_sum]
  have hswap : ∀ i : Fin n,
      (∑ j : Fin n, ∑ k : Fin (n - 1),
        D i j * ((if σ ⟨k.val, by omega⟩ = i then (1 : ℝ) else 0) *
          (if σ ⟨k.val + 1, by omega⟩ = j then (1 : ℝ) else 0))) =
      ∑ k : Fin (n - 1), ∑ j : Fin n,
        D i j * ((if σ ⟨k.val, by omega⟩ = i then (1 : ℝ) else 0) *
          (if σ ⟨k.val + 1, by omega⟩ = j then (1 : ℝ) else 0)) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : ∀ i : Fin n,
      ∑ j : Fin n, D i j * ((if σ ⟨k.val, by omega⟩ = i then (1 : ℝ) else 0) *
        (if σ ⟨k.val + 1, by omega⟩ = j then (1 : ℝ) else 0)) =
        if σ ⟨k.val, by omega⟩ = i then D i (σ ⟨k.val + 1, by omega⟩) else 0 := by
    intro i
    have hterm : ∀ j : Fin n,
        D i j * ((if σ ⟨k.val, by omega⟩ = i then (1 : ℝ) else 0) *
          (if σ ⟨k.val + 1, by omega⟩ = j then (1 : ℝ) else 0)) =
          if σ ⟨k.val + 1, by omega⟩ = j then
            (if σ ⟨k.val, by omega⟩ = i then D i j else 0)
          else 0 := by
      intro j
      split_ifs <;> ring
    simp_rw [hterm]
    simp
  simp_rw [hinner]
  simp

/-- Exact characterization of binary TSP-PRI matrices: `X` satisfies
`IsBinaryTSPPRIMatrix n s e p m X` if and only if `X = permToMatrix σ` for a permutation
`σ : Equiv.Perm (Fin n)` with `σ 0 = s`, `σ (n - 1) = e`, and `(σ.symm p).val ≤ m`. -/
theorem binaryTSPPRI_iff_exists_perm {n : ℕ} [NeZero n] {s e p : Fin n} {m : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} :
    IsBinaryTSPPRIMatrix n s e p m X ↔
      ∃ σ : Equiv.Perm (Fin n),
        σ ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ = s ∧
        σ ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩ = e ∧
        (σ.symm p).val ≤ m ∧
        X = permToMatrix σ := by
  rw [isBinaryTSPPRIMatrix_iff_binaryTSPSE, binaryTSPSE_iff_exists_perm]
  have hsum : ∀ σ : Equiv.Perm (Fin n),
      ∑ k : Fin n, (if k.val ≤ m then permToMatrix σ p k else 0) =
        if (σ.symm p).val ≤ m then (1 : ℝ) else 0 := by
    intro σ
    have hterm : ∀ k : Fin n,
        (if k.val ≤ m then permToMatrix σ p k else 0) =
          if σ.symm p = k then (if k.val ≤ m then (1 : ℝ) else 0) else 0 := by
      intro k
      simp only [permToMatrix_apply]
      by_cases h : σ.symm p = k
      · have hk : σ k = p := by rw [← h, Equiv.apply_symm_apply]
        simp [h, hk]
      · have hk : σ k ≠ p := fun hk ↦ h (σ.symm_apply_eq.mpr hk.symm)
        simp [h, hk]
    simp_rw [hterm]
    simp
  constructor
  · rintro ⟨⟨σ, hs, he, rfl⟩, hpri⟩
    refine ⟨σ, hs, he, ?_, rfl⟩
    rw [hsum σ] at hpri
    split_ifs at hpri with hle
    · exact hle
    · norm_num at hpri
  · rintro ⟨σ, hs, he, hm, rfl⟩
    refine ⟨⟨σ, hs, he, rfl⟩, ?_⟩
    rw [hsum σ]
    simp [hm]

/-- Existence of a binary feasible matrix for TSP-SE whenever `2 ≤ n` and `s ≠ e`. -/
theorem exists_binaryTSPSE_feasible {n : ℕ} [NeZero n] {s e : Fin n}
    (hn : 2 ≤ n) (hse : s ≠ e) :
    ∃ X, IsBinaryTSPSEMatrix n s e X := by
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let i₁ : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have hv : i₀.val = i₁.val := congrArg Fin.val h
    dsimp only [i₀, i₁] at hv
    omega
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ s
  have hτ₁_i₀ : τ₁ i₀ = s := Equiv.swap_apply_left i₀ s
  have hτ₁_ne : τ₁ i₁ ≠ s := by
    intro h
    exact hi₀₁ (τ₁.injective (hτ₁_i₀.trans h.symm))
  let τ₂ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ i₁) e
  let σ : Equiv.Perm (Fin n) := τ₁.trans τ₂
  refine ⟨permToMatrix σ, permToMatrix_isBinaryTSPSEMatrix σ ?_ ?_⟩
  · change τ₂ (τ₁ i₀) = s
    rw [hτ₁_i₀]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hτ₁_ne) hse
  · change τ₂ (τ₁ i₁) = e
    exact Equiv.swap_apply_left (τ₁ i₁) e

/-- Existence of a continuous feasible matrix for TSP-SE whenever `2 ≤ n` and `s ≠ e`. -/
theorem exists_tspSE_feasible {n : ℕ} [NeZero n] {s e : Fin n}
    (hn : 2 ≤ n) (hse : s ≠ e) :
    ∃ X, IsTSPSEMatrix n s e X := by
  rcases exists_binaryTSPSE_feasible hn hse with ⟨X, hX⟩
  exact ⟨X, hX.1⟩

/-- Existence of a binary feasible matrix for TSP-PRI whenever `2 ≤ n`, `s ≠ e`, `p ≠ s`,
`p ≠ e`, and `1 ≤ m`. -/
theorem exists_binaryTSPPRI_feasible {n : ℕ} [NeZero n] {s e p : Fin n} {m : ℕ}
    (hn : 2 ≤ n) (hse : s ≠ e) (hps : p ≠ s) (hpe : p ≠ e) (hm : 1 ≤ m) :
    ∃ X, IsBinaryTSPPRIMatrix n s e p m X := by
  have hn3 : 3 ≤ n := by
    by_contra! hlt
    have hs_lt : s.val < n := s.isLt
    have he_lt : e.val < n := e.isLt
    have hp_lt : p.val < n := p.isLt
    have hcases : s.val = e.val ∨ p.val = s.val ∨ p.val = e.val := by omega
    rcases hcases with h | h | h
    · exact hse (Fin.ext h)
    · exact hps (Fin.ext h)
    · exact hpe (Fin.ext h)
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have hv : i₀.val = i₁.val := congrArg Fin.val h; dsimp only [i₀, i₁] at hv; omega
  have hi₀₂ : i₀ ≠ i₂ := fun h ↦ by
    have hv : i₀.val = i₂.val := congrArg Fin.val h; dsimp only [i₀, i₂] at hv; omega
  have hi₁₂ : i₁ ≠ i₂ := fun h ↦ by
    have hv : i₁.val = i₂.val := congrArg Fin.val h; dsimp only [i₁, i₂] at hv; omega
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ s
  have h1_i₀ : τ₁ i₀ = s := Equiv.swap_apply_left i₀ s
  have h1_i₁ : τ₁ i₁ ≠ s := fun h ↦ hi₀₁ (τ₁.injective (h1_i₀.trans h.symm))
  let τ₂ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ i₁) p
  have h2_i₀ : τ₂ (τ₁ i₀) = s := by
    rw [h1_i₀]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h1_i₁) hps.symm
  have h2_i₁ : τ₂ (τ₁ i₁) = p := Equiv.swap_apply_left (τ₁ i₁) p
  have h2_i₂_s : τ₂ (τ₁ i₂) ≠ s := fun h ↦ by
    have h1 : τ₁ i₀ = τ₁ i₂ := τ₂.injective (h2_i₀.trans h.symm)
    exact hi₀₂ (τ₁.injective h1)
  have h2_i₂_p : τ₂ (τ₁ i₂) ≠ p := fun h ↦ by
    have h1 : τ₁ i₁ = τ₁ i₂ := τ₂.injective (h2_i₁.trans h.symm)
    exact hi₁₂ (τ₁.injective h1)
  let τ₃ : Equiv.Perm (Fin n) := Equiv.swap (τ₂ (τ₁ i₂)) e
  let σ : Equiv.Perm (Fin n) := (τ₁.trans τ₂).trans τ₃
  have hσ_i₀ : σ i₀ = s := by
    change τ₃ (τ₂ (τ₁ i₀)) = s
    rw [h2_i₀]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h2_i₂_s) hse
  have hσ_i₁ : σ i₁ = p := by
    change τ₃ (τ₂ (τ₁ i₁)) = p
    rw [h2_i₁]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h2_i₂_p) hpe
  have hσ_i₂ : σ i₂ = e := by
    change τ₃ (τ₂ (τ₁ i₂)) = e
    exact Equiv.swap_apply_left (τ₂ (τ₁ i₂)) e
  refine ⟨permToMatrix σ, binaryTSPPRI_iff_exists_perm.mpr ⟨σ, hσ_i₀, hσ_i₂, ?_, rfl⟩⟩
  have hsymm : σ.symm p = i₁ := σ.symm_apply_eq.mpr hσ_i₁.symm
  rw [hsymm]
  exact hm

/-- Existence of a continuous feasible matrix for TSP-PRI whenever `2 ≤ n`, `s ≠ e`, `p ≠ s`,
`p ≠ e`, and `1 ≤ m`. -/
theorem exists_tspPRI_feasible {n : ℕ} [NeZero n] {s e p : Fin n} {m : ℕ}
    (hn : 2 ≤ n) (hse : s ≠ e) (hps : p ≠ s) (hpe : p ≠ e) (hm : 1 ≤ m) :
    ∃ X, IsTSPPRIMatrix n s e p m X := by
  rcases exists_binaryTSPPRI_feasible hn hse hps hpe hm with ⟨X, hX⟩
  exact ⟨X, hX.1⟩

/-- Sharpness of `s ≠ e` for `2 ≤ n`: when `s = e`, no TSP-SE feasible matrix exists. -/
theorem not_isTSPSEMatrix_of_eq {n : ℕ} [NeZero n] {s : Fin n}
    (hn : 2 ≤ n) {X : Matrix (Fin n) (Fin n) ℝ} :
    ¬ IsTSPSEMatrix n s s X := by
  rintro ⟨hbounds, _, hrow, hs0, hs1⟩
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let i₁ : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have hv : i₀.val = i₁.val := congrArg Fin.val h; dsimp only [i₀, i₁] at hv; omega
  have hzero : X s i₁ = 0 :=
    eq_zero_of_sum_le_one_of_eq_one (fun k ↦ (hbounds s k).1) (le_of_eq (hrow s)) hs0 hi₀₁.symm
  linarith

/-- Sharpness of `1 ≤ m` for TSP-PRI: when `m = 0` and `p ≠ s`, no TSP-PRI feasible matrix exists
because step `0` is already occupied by city `s`. -/
theorem not_isTSPPRIMatrix_of_zero {n : ℕ} [NeZero n] {s e p : Fin n}
    (hps : p ≠ s) {X : Matrix (Fin n) (Fin n) ℝ} :
    ¬ IsTSPPRIMatrix n s e p 0 X := by
  rintro ⟨⟨hbounds, hcol, _, hs0, _⟩, hpri⟩
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hp0 : X p i₀ = 0 :=
    eq_zero_of_sum_le_one_of_eq_one (fun r ↦ (hbounds r i₀).1) (le_of_eq (hcol i₀)) hs0 hps
  have hsum : ∑ k : Fin n, (if k.val ≤ 0 then X p k else 0) = X p i₀ := by
    have hterm : ∀ k : Fin n, (if k.val ≤ 0 then X p k else 0) = if i₀ = k then X p k else 0 := by
      intro k
      by_cases hk : i₀ = k
      · subst hk; simp [i₀]
      · have hk0 : ¬ k.val ≤ 0 := by
          intro hle
          have hv : i₀.val = k.val := by dsimp only [i₀]; omega
          exact hk (Fin.ext hv)
        simp [hk, hk0]
    simp_rw [hterm]
    simp
  rw [hsum, hp0] at hpri
  norm_num at hpri

/-- Automatic satisfaction of the priority constraint when `p ≠ e` and `n - 2 ≤ m`: since
step `n - 1` is occupied by `e`, any TSP-SE matrix already visits `p` within the first `n - 2`
steps. -/
theorem isTSPPRIMatrix_of_ge_sub_two {n : ℕ} [NeZero n] {s e p : Fin n} {m : ℕ}
    (hpe : p ≠ e) (hm : n - 2 ≤ m) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsTSPSEMatrix n s e X) :
    IsTSPPRIMatrix n s e p m X := by
  refine ⟨hX, ?_⟩
  rcases hX with ⟨hbounds, hcol, hrow, _, he⟩
  let i₁ : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩
  have hpe0 : X p i₁ = 0 :=
    eq_zero_of_sum_le_one_of_eq_one (fun r ↦ (hbounds r i₁).1) (le_of_eq (hcol i₁)) he hpe
  have hterm : ∀ k : Fin n, (if k.val ≤ m then X p k else 0) = X p k := by
    intro k
    by_cases hkm : k.val ≤ m
    · simp [hkm]
    · have hk_eq : k = i₁ := by
        have hklt : k.val < n := k.isLt
        exact Fin.ext (by dsimp only [i₁]; omega)
      subst hk_eq
      simp [hkm, hpe0]
  simp_rw [hterm]
  exact hrow p

/-- Reversal of the step order of an `n × n` tour assignment matrix `X`. -/
def reverseTourMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ X i ⟨n - 1 - k.val, by have := k.isLt; omega⟩

/-- Entrywise evaluation lemma for `reverseTourMatrix`. -/
@[simp]
lemma reverseTourMatrix_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    reverseTourMatrix X i k = X i ⟨n - 1 - k.val, by have := k.isLt; omega⟩ := by
  rfl

/-- Reversing the tour order twice recovers the original matrix. -/
@[simp]
lemma reverseTourMatrix_involutive {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    reverseTourMatrix (reverseTourMatrix X) = X := by
  ext i k
  simp only [reverseTourMatrix_apply]
  congr 1
  exact Fin.ext (by dsimp only; have := k.isLt; omega)

/-- Reversing the step order maps a TSP-SE matrix from `s` to `e` to a TSP-SE matrix from `e`
to `s`. -/
theorem isTSPSEMatrix_reverseTourMatrix {n : ℕ} [NeZero n] {s e : Fin n}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsTSPSEMatrix n s e X) :
    IsTSPSEMatrix n e s (reverseTourMatrix X) := by
  rcases hX with ⟨hbounds, hcol, hrow, hs, he⟩
  let revEquiv : Fin n ≃ Fin n :=
    { toFun := fun k ↦ ⟨n - 1 - k.val, by have := k.isLt; omega⟩
      invFun := fun k ↦ ⟨n - 1 - k.val, by have := k.isLt; omega⟩
      left_inv := fun k ↦ Fin.ext (by dsimp only; have := k.isLt; omega)
      right_inv := fun k ↦ Fin.ext (by dsimp only; have := k.isLt; omega) }
  refine ⟨fun i k ↦ hbounds i _, fun k ↦ hcol _, fun i ↦ ?_, ?_, ?_⟩
  · change ∑ k : Fin n, X i (revEquiv k) = 1
    rw [Equiv.sum_comp revEquiv (fun k ↦ X i k), hrow i]
  · simpa [reverseTourMatrix_apply] using he
  · have h0 : (⟨n - 1 - (n - 1), by have := Nat.pos_of_ne_zero (NeZero.ne n); omega⟩ : Fin n) =
        ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ := Fin.ext (by dsimp only; omega)
    simpa [reverseTourMatrix_apply, h0] using hs

/-- For symmetric distance matrices `D`, reversing the tour order leaves `tspTourCost D X`
invariant. -/
theorem tspTourCost_reverseTourMatrix_of_symm {n : ℕ} {D X : Matrix (Fin n) (Fin n) ℝ}
    (hD : ∀ i j, D i j = D j i) :
    tspTourCost D (reverseTourMatrix X) = tspTourCost D X := by
  let revStep : Fin (n - 1) ≃ Fin (n - 1) :=
    { toFun := fun k ↦ ⟨n - 2 - k.val, by have := k.isLt; omega⟩
      invFun := fun k ↦ ⟨n - 2 - k.val, by have := k.isLt; omega⟩
      left_inv := fun k ↦ Fin.ext (by dsimp only; have := k.isLt; omega)
      right_inv := fun k ↦ Fin.ext (by dsimp only; have := k.isLt; omega) }
  unfold tspTourCost
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hD i j]
  congr 1
  have hcomp : ∀ k : Fin (n - 1),
      reverseTourMatrix X i ⟨k.val, by omega⟩ * reverseTourMatrix X j ⟨k.val + 1, by omega⟩ =
        X j ⟨(revStep k).val, by omega⟩ * X i ⟨(revStep k).val + 1, by omega⟩ := by
    intro k
    simp only [reverseTourMatrix_apply, revStep, Equiv.coe_fn_mk]
    have hidx1 : (⟨n - 1 - (k.val + 1), by have := k.isLt; omega⟩ : Fin n) =
        ⟨n - 2 - k.val, by omega⟩ := Fin.ext (by dsimp only; have := k.isLt; omega)
    have hidx2 : (⟨n - 1 - k.val, by have := k.isLt; omega⟩ : Fin n) =
        ⟨n - 2 - k.val + 1, by omega⟩ := Fin.ext (by dsimp only; have := k.isLt; omega)
    rw [hidx1, hidx2, mul_comm]
  simp_rw [hcomp]
  exact Equiv.sum_comp revStep
    (fun k ↦ X j ⟨k.val, by omega⟩ * X i ⟨k.val + 1, by omega⟩)

/-! ### Case Study II: Partial Graph Matching with Outliers on Both Sides -/

/-- Continuous relaxation for partial graph matching with outliers on both sides: rectangular
matrices `X ∈ [0, 1]^{n₁ × n₂}` whose column sums and row sums are at most `1` and whose total
entry sum does not exceed the inlier bound `φ`. -/
def IsPartialGMMatrix (n₁ n₂ : ℕ) (φ : ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ) : Prop :=
  (∀ i j, 0 ≤ X i j ∧ X i j ≤ 1) ∧
    (∀ j, ∑ i, X i j ≤ 1) ∧
    (∀ i, ∑ j, X i j ≤ 1) ∧
    (∑ i, ∑ j, X i j ≤ φ)

/-- Unfolding lemma for `IsPartialGMMatrix`. -/
lemma isPartialGMMatrix_def (n₁ n₂ : ℕ) (φ : ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsPartialGMMatrix n₁ n₂ φ X ↔
      (∀ i j, 0 ≤ X i j ∧ X i j ≤ 1) ∧
        (∀ j, ∑ i, X i j ≤ 1) ∧
        (∀ i, ∑ j, X i j ≤ 1) ∧
        (∑ i, ∑ j, X i j ≤ φ) :=
  Iff.rfl

/-- Binary partial graph matching feasible set: matrices in `IsPartialGMMatrix n₁ n₂ φ` with
entries in `{0, 1}`. -/
def IsBinaryPartialGMMatrix (n₁ n₂ : ℕ) (φ : ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ) : Prop :=
  IsPartialGMMatrix n₁ n₂ φ X ∧ ∀ i j, X i j = 0 ∨ X i j = 1

/-- Unfolding lemma for `IsBinaryPartialGMMatrix`. -/
lemma isBinaryPartialGMMatrix_def (n₁ n₂ : ℕ) (φ : ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsBinaryPartialGMMatrix n₁ n₂ φ X ↔
      IsPartialGMMatrix n₁ n₂ φ X ∧ ∀ i j, X i j = 0 ∨ X i j = 1 :=
  Iff.rfl

/-- Partial bijection matrix predicate: binary `{0, 1}` matrix with at most one `1` in each row
and at most one `1` in each column. -/
def IsPartialBijectionMatrix {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) : Prop :=
  (∀ i j, X i j = 0 ∨ X i j = 1) ∧
    (∀ i j₁ j₂, X i j₁ = 1 → X i j₂ = 1 → j₁ = j₂) ∧
    (∀ i₁ i₂ j, X i₁ j = 1 → X i₂ j = 1 → i₁ = i₂)

/-- Unfolding lemma for `IsPartialBijectionMatrix`. -/
lemma isPartialBijectionMatrix_def {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsPartialBijectionMatrix X ↔
      (∀ i j, X i j = 0 ∨ X i j = 1) ∧
        (∀ i j₁ j₂, X i j₁ = 1 → X i j₂ = 1 → j₁ = j₂) ∧
        (∀ i₁ i₂ j, X i₁ j = 1 → X i₂ j = 1 → i₁ = i₂) :=
  Iff.rfl

/-- Equivalence characterizing binary partial graph matching matrices for `0 ≤ φ` as partial
bijection matrices with at most `⌊φ⌋₊` matched pairs. -/
theorem binaryPartialGM_iff_partialBijection {n₁ n₂ : ℕ} {φ : ℝ}
    {X : Matrix (Fin n₁) (Fin n₂) ℝ} (hφ : 0 ≤ φ) :
    IsBinaryPartialGMMatrix n₁ n₂ φ X ↔
      IsPartialBijectionMatrix X ∧
        (Finset.univ.filter (fun p : Fin n₁ × Fin n₂ ↦ X p.1 p.2 = 1)).card ≤ Nat.floor φ := by
  constructor
  · rintro ⟨⟨hbounds, hcol, hrow, htotal⟩, hbin⟩
    refine ⟨⟨hbin, fun i j₁ j₂ h1 h2 ↦ ?_, fun i₁ i₂ j h1 h2 ↦ ?_⟩, ?_⟩
    · exact eq_one_unique_of_sum_le_one (fun j ↦ (hbounds i j).1) (hrow i) h1 h2
    · exact eq_one_unique_of_sum_le_one (fun i ↦ (hbounds i j).1) (hcol j) h1 h2
    · rw [sum_eq_card_filter_one hbin] at htotal
      exact (Nat.le_floor_iff hφ).mpr htotal
  · rintro ⟨⟨hbin, hrow_uniq, hcol_uniq⟩, hcard⟩
    refine ⟨⟨fun i j ↦ ⟨zero_le_of_eq_zero_or_one (hbin i j),
        le_one_of_eq_zero_or_one (hbin i j)⟩, ?_, ?_, ?_⟩, hbin⟩
    · exact fun j ↦ sum_le_one_of_binary_unique (fun i ↦ hbin i j)
        (fun i₁ i₂ h1 h2 ↦ hcol_uniq i₁ i₂ j h1 h2)
    · exact fun i ↦ sum_le_one_of_binary_unique (fun j ↦ hbin i j)
        (fun j₁ j₂ h1 h2 ↦ hrow_uniq i j₁ j₂ h1 h2)
    · rw [sum_eq_card_filter_one hbin]
      exact (Nat.le_floor_iff hφ).mp hcard

/-- A partial bijection matrix `X` is graph-preserving between `G₁` and `G₂` if matched vertex
pairs preserve and reflect graph adjacency. -/
def IsGraphPreservingPartialMatch {n₁ n₂ : ℕ}
    (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) : Prop :=
  IsPartialBijectionMatrix X ∧
    ∀ i₁ i₂ j₁ j₂, X i₁ j₁ = 1 → X i₂ j₂ = 1 → (G₁.Adj i₁ i₂ ↔ G₂.Adj j₁ j₂)

/-- Unfolding lemma for `IsGraphPreservingPartialMatch`. -/
lemma isGraphPreservingPartialMatch_def {n₁ n₂ : ℕ}
    (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsGraphPreservingPartialMatch G₁ G₂ X ↔
      IsPartialBijectionMatrix X ∧
        ∀ i₁ i₂ j₁ j₂, X i₁ j₁ = 1 → X i₂ j₂ = 1 → (G₁.Adj i₁ i₂ ↔ G₂.Adj j₁ j₂) :=
  Iff.rfl

/-- Indicator matching matrix induced by a graph isomorphism `e : G₁ ≃g G₂`. -/
def graphIsoToMatrix {n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (e : G₁ ≃g G₂) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  Matrix.of fun i j ↦ if e i = j then 1 else 0

/-- Entrywise evaluation lemma for `graphIsoToMatrix`. -/
@[simp]
lemma graphIsoToMatrix_apply {n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (e : G₁ ≃g G₂) (i : Fin n₁) (j : Fin n₂) :
    graphIsoToMatrix e i j = if e i = j then 1 else 0 := by
  rfl

/-- Every graph isomorphism `e : G₁ ≃g G₂` induces a binary partial graph matching matrix for
capacity `φ = n₁`. -/
theorem graphIsoToMatrix_isBinaryPartialGM {n₁ n₂ : ℕ}
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)} (e : G₁ ≃g G₂) :
    IsBinaryPartialGMMatrix n₁ n₂ (n₁ : ℝ) (graphIsoToMatrix e) := by
  have hrow : ∀ i : Fin n₁, ∑ j : Fin n₂, graphIsoToMatrix e i j = 1 := by
    intro i
    simp [graphIsoToMatrix_apply]
  have hcol : ∀ j : Fin n₂, ∑ i : Fin n₁, graphIsoToMatrix e i j = 1 := by
    intro j
    have hrew : ∀ i : Fin n₁,
        graphIsoToMatrix e i j = if e.symm j = i then (1 : ℝ) else 0 := by
      intro i
      simp only [graphIsoToMatrix_apply]
      by_cases h : e.symm j = i
      · have hi : e i = j := by rw [← h, e.apply_symm_apply]
        simp [h, hi]
      · have hi : e i ≠ j := fun hi ↦ h (e.symm_apply_eq.mpr hi.symm)
        simp [h, hi]
    simp_rw [hrew]
    simp
  refine ⟨⟨fun i j ↦ ?_, fun j ↦ le_of_eq (hcol j), fun i ↦ le_of_eq (hrow i), ?_⟩,
    fun i j ↦ ?_⟩
  · simp only [graphIsoToMatrix_apply]
    split_ifs <;> norm_num
  · simp_rw [hrow]
    simp
  · simp only [graphIsoToMatrix_apply]
    split_ifs <;> simp

/-- Every graph isomorphism `e : G₁ ≃g G₂` induces a graph-preserving partial matching matrix. -/
theorem graphIsoToMatrix_isGraphPreservingPartialMatch {n₁ n₂ : ℕ}
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)} (e : G₁ ≃g G₂) :
    IsGraphPreservingPartialMatch G₁ G₂ (graphIsoToMatrix e) := by
  have hgm := graphIsoToMatrix_isBinaryPartialGM e
  refine ⟨(binaryPartialGM_iff_partialBijection (Nat.cast_nonneg n₁)).mp hgm |>.1, ?_⟩
  intro i₁ i₂ j₁ j₂ h1 h2
  simp only [graphIsoToMatrix_apply] at h1 h2
  have hj₁ : e i₁ = j₁ := by
    split_ifs at h1 with heq
    · exact heq
    · norm_num at h1
  have hj₂ : e i₂ = j₂ := by
    split_ifs at h2 with heq
    · exact heq
    · norm_num at h2
  rw [← hj₁, ← hj₂]
  exact e.map_rel_iff.symm

/-- Existence of a binary graph-preserving partial matching matrix whenever `G₁ ≃g G₂` is
inhabited. -/
theorem exists_graphPreservingPartialMatch_of_iso {n₁ n₂ : ℕ}
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)} (hiso : Nonempty (G₁ ≃g G₂)) :
    ∃ X, IsBinaryPartialGMMatrix n₁ n₂ (n₁ : ℝ) X ∧ IsGraphPreservingPartialMatch G₁ G₂ X := by
  rcases hiso with ⟨e⟩
  exact ⟨graphIsoToMatrix e, graphIsoToMatrix_isBinaryPartialGM e,
    graphIsoToMatrix_isGraphPreservingPartialMatch e⟩

/-- Every `n × n` doubly stochastic matrix belongs to the continuous partial graph matching
feasible region whenever `(n : ℝ) ≤ φ`. -/
theorem doublyStochastic_subset_partialGM {n : ℕ} {φ : ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ doublyStochastic ℝ (Fin n)) (hφ : (n : ℝ) ≤ φ) :
    IsPartialGMMatrix n n φ X := by
  refine ⟨fun i j ↦ ⟨nonneg_of_mem_doublyStochastic hX, le_one_of_mem_doublyStochastic hX⟩,
    fun j ↦ le_of_eq (sum_col_of_mem_doublyStochastic hX j),
    fun i ↦ le_of_eq (sum_row_of_mem_doublyStochastic hX i), ?_⟩
  simp_rw [sum_row_of_mem_doublyStochastic hX]
  simpa using hφ

/-- Transpose symmetry for `IsPartialGMMatrix`. -/
theorem isPartialGMMatrix_transpose {n₁ n₂ : ℕ} {φ : ℝ} {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hX : IsPartialGMMatrix n₁ n₂ φ X) :
    IsPartialGMMatrix n₂ n₁ φ Xᵀ := by
  rcases hX with ⟨hbounds, hcol, hrow, htotal⟩
  refine ⟨fun j i ↦ hbounds i j, fun i ↦ hrow i, fun j ↦ hcol j, ?_⟩
  rw [Finset.sum_comm (f := fun j i ↦ Xᵀ j i)]
  exact htotal

/-- Transpose symmetry for `IsBinaryPartialGMMatrix`. -/
theorem isBinaryPartialGMMatrix_transpose {n₁ n₂ : ℕ} {φ : ℝ} {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hX : IsBinaryPartialGMMatrix n₁ n₂ φ X) :
    IsBinaryPartialGMMatrix n₂ n₁ φ Xᵀ :=
  ⟨isPartialGMMatrix_transpose hX.1, fun j i ↦ hX.2 i j⟩

/-- Transpose symmetry for `IsGraphPreservingPartialMatch`. -/
theorem isGraphPreservingPartialMatch_transpose {n₁ n₂ : ℕ}
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    {X : Matrix (Fin n₁) (Fin n₂) ℝ} (hX : IsGraphPreservingPartialMatch G₁ G₂ X) :
    IsGraphPreservingPartialMatch G₂ G₁ Xᵀ := by
  rcases hX with ⟨⟨hbin, hrow, hcol⟩, hadj⟩
  refine ⟨⟨fun j i ↦ hbin i j, fun j i₁ i₂ h1 h2 ↦ hcol i₁ i₂ j h1 h2,
    fun j₁ j₂ i h1 h2 ↦ hrow i j₁ j₂ h1 h2⟩, ?_⟩
  intro j₁ j₂ i₁ i₂ h1 h2
  exact (hadj i₁ i₂ j₁ j₂ h1 h2).symm

/-- Partial diagonal binary matching matrix with `k` matched pairs `(0, 0), ..., (k - 1, k - 1)`
and `n₁ - k`, `n₂ - k` unmatched outliers on the two sides. -/
def partialDiagMatrix (n₁ n₂ k : ℕ) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val ∧ i.val < k then 1 else 0

/-- Entrywise evaluation lemma for `partialDiagMatrix`. -/
@[simp]
lemma partialDiagMatrix_apply (n₁ n₂ k : ℕ) (i : Fin n₁) (j : Fin n₂) :
    partialDiagMatrix n₁ n₂ k i j = if i.val = j.val ∧ i.val < k then 1 else 0 := by
  rfl

/-- Feasibility of `partialDiagMatrix n₁ n₂ k` whenever `k ≤ n₁`, `k ≤ n₂`, and `(k : ℝ) ≤ φ`. -/
theorem partialDiagMatrix_isBinaryPartialGM {n₁ n₂ k : ℕ} {φ : ℝ}
    (hk₁ : k ≤ n₁) (hk₂ : k ≤ n₂) (hφ : (k : ℝ) ≤ φ) :
    IsBinaryPartialGMMatrix n₁ n₂ φ (partialDiagMatrix n₁ n₂ k) := by
  have hbin : ∀ i j, partialDiagMatrix n₁ n₂ k i j = 0 ∨ partialDiagMatrix n₁ n₂ k i j = 1 := by
    intro i j
    simp only [partialDiagMatrix_apply]
    split_ifs <;> simp
  have hpb : IsPartialBijectionMatrix (partialDiagMatrix n₁ n₂ k) := by
    refine ⟨hbin, fun i j₁ j₂ h1 h2 ↦ ?_, fun i₁ i₂ j h1 h2 ↦ ?_⟩
    · simp only [partialDiagMatrix_apply] at h1 h2
      split_ifs at h1 h2
      · exact Fin.ext (by omega)
      all_goals linarith
    · simp only [partialDiagMatrix_apply] at h1 h2
      split_ifs at h1 h2
      · exact Fin.ext (by omega)
      all_goals linarith
  have hsum : ∑ i, ∑ j, partialDiagMatrix n₁ n₂ k i j = (k : ℝ) := by
    have hrow : ∀ i : Fin n₁,
        ∑ j : Fin n₂, partialDiagMatrix n₁ n₂ k i j = if i.val < k then (1 : ℝ) else 0 := by
      intro i
      by_cases hik : i.val < k
      · have hij : i.val < n₂ := lt_of_lt_of_le hik hk₂
        let j₀ : Fin n₂ := ⟨i.val, hij⟩
        have hrew : ∀ j : Fin n₂,
            partialDiagMatrix n₁ n₂ k i j = if j₀ = j then (1 : ℝ) else 0 := by
          intro j
          simp only [partialDiagMatrix_apply, hik, and_true]
          by_cases hj : j₀ = j
          · subst hj; simp [j₀]
          · have hv : i.val ≠ j.val := fun hv ↦ hj (Fin.ext hv)
            simp [hj, hv]
        simp_rw [hrew]
        simp [hik]
      · simp [partialDiagMatrix_apply, hik]
    simp_rw [hrow]
    have hcard : (Finset.univ.filter (fun i : Fin n₁ ↦ i.val < k)).card = k := by
      have himg : Finset.univ.filter (fun i : Fin n₁ ↦ i.val < k) =
          (Finset.range k).attach.map
            ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk₁⟩,
              fun x y h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach]
        constructor
        · intro hi
          exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, Fin.ext rfl⟩
        · rintro ⟨⟨v, hv⟩, rfl⟩
          exact Finset.mem_range.mp hv
      rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]
    simp [Finset.sum_boole, hcard]
  have h0φ : 0 ≤ φ := le_trans (Nat.cast_nonneg k) hφ
  refine (binaryPartialGM_iff_partialBijection h0φ).mpr ⟨hpb, ?_⟩
  have hcard_nat :
      (Finset.univ.filter (fun p : Fin n₁ × Fin n₂ ↦
        partialDiagMatrix n₁ n₂ k p.1 p.2 = 1)).card = k :=
    Nat.cast_injective ((sum_eq_card_filter_one hbin).symm.trans hsum)
  rw [hcard_nat]
  exact (Nat.le_floor_iff h0φ).mpr hφ

/-! ### Case Study III: Predictive Portfolio Allocation -/

/-- Financial Sharpe ratio `(expectedReturn - riskFreeRate) / risk` measuring excess return per
unit of volatility risk. -/
noncomputable def sharpeRatio (expectedReturn riskFreeRate risk : ℝ) : ℝ :=
  (expectedReturn - riskFreeRate) / risk

/-- Unfolding lemma for `sharpeRatio`. -/
lemma sharpeRatio_def (expectedReturn riskFreeRate risk : ℝ) :
    sharpeRatio expectedReturn riskFreeRate risk = (expectedReturn - riskFreeRate) / risk := by
  rfl

/-- Strict positivity of the Sharpe ratio when expected return exceeds the risk-free rate and
volatility risk is positive. -/
theorem sharpeRatio_pos_of_gt {expectedReturn riskFreeRate risk : ℝ}
    (hret : riskFreeRate < expectedReturn) (hrisk : 0 < risk) :
    0 < sharpeRatio expectedReturn riskFreeRate risk :=
  div_pos (sub_pos.mpr hret) hrisk

/-- Nonnegativity of the Sharpe ratio when expected return is at least the risk-free rate and
volatility risk is nonnegative. -/
lemma sharpeRatio_nonneg_of_ge {expectedReturn riskFreeRate risk : ℝ}
    (hret : riskFreeRate ≤ expectedReturn) (hrisk : 0 ≤ risk) :
    0 ≤ sharpeRatio expectedReturn riskFreeRate risk :=
  div_nonneg (sub_nonneg.mpr hret) hrisk

/-- Monotonicity of the Sharpe ratio with respect to expected return for fixed risk-free rate and
nonnegative risk. -/
theorem sharpeRatio_le_sharpeRatio_of_le {r₁ r₂ riskFreeRate risk : ℝ}
    (hle : r₁ ≤ r₂) (hrisk : 0 ≤ risk) :
    sharpeRatio r₁ riskFreeRate risk ≤ sharpeRatio r₂ riskFreeRate risk :=
  div_le_div_of_nonneg_right (sub_le_sub_right hle riskFreeRate) hrisk

/-- Joint monotonicity of the Sharpe ratio in return and inverse risk when excess return is
nonnegative. -/
theorem sharpeRatio_le_of_le_of_le {r₁ r₂ riskFreeRate risk₁ risk₂ : ℝ}
    (hexcess : riskFreeRate ≤ r₁) (hret : r₁ ≤ r₂) (hrisk₂ : 0 < risk₂) (hrisk : risk₂ ≤ risk₁) :
    sharpeRatio r₁ riskFreeRate risk₁ ≤ sharpeRatio r₂ riskFreeRate risk₂ := by
  calc
    sharpeRatio r₁ riskFreeRate risk₁ ≤ sharpeRatio r₁ riskFreeRate risk₂ :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hexcess) hrisk₂ hrisk
    _ ≤ sharpeRatio r₂ riskFreeRate risk₂ :=
      sharpeRatio_le_sharpeRatio_of_le hret (le_of_lt hrisk₂)

/-- Expected return `∑ i, assetReturns i * x i` of a portfolio allocation `x` under asset
returns `assetReturns`. -/
def portfolioReturn {n : ℕ} (assetReturns x : Fin n → ℝ) : ℝ :=
  ∑ i, assetReturns i * x i

/-- Unfolding lemma for `portfolioReturn`. -/
lemma portfolioReturn_def {n : ℕ} (assetReturns x : Fin n → ℝ) :
    portfolioReturn assetReturns x = ∑ i, assetReturns i * x i := by
  rfl

/-- Portfolio feasibility predicate combining box bounds `x_i ∈ [0, 1]`, the budget simplex
constraint `∑ i, x_i = 1`, and the expert-preference covering constraint `∑_{i ∈ C} x_i ≥ p`. -/
def IsPortfolioFeasible (n : ℕ) (C : Finset (Fin n)) (p : ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∑ i, x i = 1) ∧ (p ≤ ∑ i ∈ C, x i)

/-- Unfolding lemma for `IsPortfolioFeasible`. -/
lemma isPortfolioFeasible_def (n : ℕ) (C : Finset (Fin n)) (p : ℝ) (x : Fin n → ℝ) :
    IsPortfolioFeasible n C p x ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∑ i, x i = 1) ∧ (p ≤ ∑ i ∈ C, x i) :=
  Iff.rfl

/-- Upper bound on expected portfolio return by the maximum individual asset return. -/
theorem portfolioReturn_le_of_le {n : ℕ} {C : Finset (Fin n)} {p M : ℝ}
    {assetReturns x : Fin n → ℝ} (hx : IsPortfolioFeasible n C p x)
    (hM : ∀ i, assetReturns i ≤ M) :
    portfolioReturn assetReturns x ≤ M := by
  rcases hx with ⟨hbounds, hsum, _⟩
  calc
    portfolioReturn assetReturns x = ∑ i, assetReturns i * x i := rfl
    _ ≤ ∑ i, M * x i := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hM i) (hbounds i).1
    _ = M * ∑ i, x i := (Finset.mul_sum _ _ _).symm
    _ = M := by rw [hsum, mul_one]

/-- Lower bound on expected portfolio return by the minimum individual asset return. -/
theorem le_portfolioReturn_of_le {n : ℕ} {C : Finset (Fin n)} {p m : ℝ}
    {assetReturns x : Fin n → ℝ} (hx : IsPortfolioFeasible n C p x)
    (hm : ∀ i, m ≤ assetReturns i) :
    m ≤ portfolioReturn assetReturns x := by
  rcases hx with ⟨hbounds, hsum, _⟩
  calc
    m = m * ∑ i, x i := by rw [hsum, mul_one]
    _ = ∑ i, m * x i := Finset.mul_sum _ _ _
    _ ≤ ∑ i, assetReturns i * x i := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hm i) (hbounds i).1

/-- Convexity of the feasible portfolio set `IsPortfolioFeasible n C p`. -/
theorem isPortfolioFeasible_convex {n : ℕ} {C : Finset (Fin n)} {p a b : ℝ}
    {x y : Fin n → ℝ} (hx : IsPortfolioFeasible n C p x) (hy : IsPortfolioFeasible n C p y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsPortfolioFeasible n C p (fun i ↦ a * x i + b * y i) := by
  rcases hx with ⟨hx_b, hx_s, hx_p⟩
  rcases hy with ⟨hy_b, hy_s, hy_p⟩
  refine ⟨fun i ↦ ⟨add_nonneg (mul_nonneg ha (hx_b i).1) (mul_nonneg hb (hy_b i).1), ?_⟩, ?_, ?_⟩
  · calc
      a * x i + b * y i ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx_b i).2 ha)
          (mul_le_mul_of_nonneg_left (hy_b i).2 hb)
      _ = 1 := by linarith
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx_s, hy_s]
    linarith
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      p = a * p + b * p := by linear_combination -p * hab
      _ ≤ a * ∑ i ∈ C, x i + b * ∑ i ∈ C, y i :=
        add_le_add (mul_le_mul_of_nonneg_left hx_p ha) (mul_le_mul_of_nonneg_left hy_p hb)

/-- Uniform portfolio allocating equal weight `1 / |C|` to every asset in the preference set `C`
and `0` outside `C`. -/
noncomputable def uniformSubPortfolio (n : ℕ) (C : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ C then (1 : ℝ) / C.card else 0

/-- Feasibility of `uniformSubPortfolio n C` whenever `C` is nonempty and `p ≤ 1`. -/
theorem uniformSubPortfolio_isPortfolioFeasible {n : ℕ} {C : Finset (Fin n)} {p : ℝ}
    (hp : p ≤ 1) (hC : C.Nonempty) :
    IsPortfolioFeasible n C p (uniformSubPortfolio n C) := by
  have hcard_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hC)
  have hcard_ne : (C.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hsumC : ∑ i ∈ C, uniformSubPortfolio n C i = 1 := by
    have hconst : ∀ i ∈ C, uniformSubPortfolio n C i = (1 : ℝ) / C.card :=
      fun i hi ↦ ite_eq_left_iff.mpr fun hni ↦ absurd hi hni
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hsumUniv : ∑ i : Fin n, uniformSubPortfolio n C i = 1 := by
    have hsplit : ∑ i : Fin n, uniformSubPortfolio n C i =
        ∑ i ∈ Finset.univ \ C, uniformSubPortfolio n C i + ∑ i ∈ C, uniformSubPortfolio n C i :=
      (Finset.sum_sdiff (Finset.subset_univ C)).symm
    have hzero : ∑ i ∈ Finset.univ \ C, uniformSubPortfolio n C i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hni : i ∉ C := (Finset.mem_sdiff.mp hi).2
      simp [uniformSubPortfolio, hni]
    linarith
  refine ⟨fun i ↦ ?_, hsumUniv, by linarith⟩
  simp only [uniformSubPortfolio]
  split_ifs
  · refine ⟨by positivity, ?_⟩
    rw [div_le_one hcard_pos]
    exact Nat.one_le_cast.mpr (Finset.card_pos.mpr hC)
  · norm_num

/-- Complete feasibility characterization for positive preference threshold `0 < p`: a feasible
portfolio exists if and only if `p ≤ 1` and the preference set `C` is nonempty. -/
theorem exists_portfolioFeasible_iff_of_pos {n : ℕ} {C : Finset (Fin n)} {p : ℝ} (hp : 0 < p) :
    (∃ x, IsPortfolioFeasible n C p x) ↔ p ≤ 1 ∧ C.Nonempty := by
  constructor
  · rintro ⟨x, hbounds, hsum, hpC⟩
    refine ⟨?_, ?_⟩
    · have hle : ∑ i ∈ C, x i ≤ ∑ i : Fin n, x i :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hbounds i).1
      linarith
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp at hpC
      linarith
  · rintro ⟨hp1, hC⟩
    exact ⟨uniformSubPortfolio n C, uniformSubPortfolio_isPortfolioFeasible hp1 hC⟩

/-- Complete feasibility characterization for non-positive preference threshold `p ≤ 0`: a feasible
portfolio exists if and only if the asset universe is nonempty (`0 < n`). -/
theorem exists_portfolioFeasible_iff_of_nonpos {n : ℕ} {C : Finset (Fin n)} {p : ℝ} (hp : p ≤ 0) :
    (∃ x, IsPortfolioFeasible n C p x) ↔ 0 < n := by
  constructor
  · rintro ⟨x, _, hsum, _⟩
    by_contra! hn
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0
    simp at hsum
  · intro hn
    let i₀ : Fin n := ⟨0, hn⟩
    refine ⟨fun i ↦ if i = i₀ then 1 else 0, fun i ↦ ?_, ?_, ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    · have hrew : ∀ i : Fin n,
          (if i = i₀ then (1 : ℝ) else 0) = if i₀ = i then 1 else 0 := by
        intro i
        by_cases h : i = i₀ <;> simp [h, eq_comm]
      simp_rw [hrew]
      simp
    · have hnonneg : 0 ≤ ∑ i ∈ C, (if i = i₀ then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
      linarith

/-- Non-vacuity witness for the S&P 500 empirical benchmark (`n = 494` assets, preference set `C`
of `6` technology stocks, preference threshold `p = 1 / 2`). -/
theorem exists_portfolioFeasible_sp500_benchmark {C : Finset (Fin 494)} (hC : C.card = 6) :
    ∃ x, IsPortfolioFeasible 494 C (1 / 2) x :=
  (exists_portfolioFeasible_iff_of_pos (by norm_num)).mpr
    ⟨by norm_num, Finset.card_pos.mp (by omega)⟩

end Papers.arxiv_2407_13917
