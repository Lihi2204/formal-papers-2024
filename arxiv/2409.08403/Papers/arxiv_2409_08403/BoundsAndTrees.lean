module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugh Medal, Samuel Affar, "A Successive
   Refinement for Solving Stochastic Programs with Decision-Dependent Random Capacities",
   arXiv:2409.08403, https://arxiv.org/abs/2409.08403. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08403.Formulation
public import PaperLib.Optimization.StochasticProgramming.SupportTreeBounds


import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Elementary Bounds, Penalized Recourse Reformulation, and Partition-Tree Bounds

Formalization of the structural bounding theory for stochastic programs with decision-dependent
random capacities (SP-DDRC) from Hugh Medal and Samuel Affar, *A Successive Refinement for
Solving Stochastic Programs with Decision-Dependent Random Capacities* (`arXiv:2409.08403`),
proved under standard Lean axioms.

## Main declarations

- **Elementary lower bound**: `meanCapacityVec`, `recourseExpectation`,
  `mvp_le_recourseExpectation`, `mvp_recourseVal_le_recourseExpectation`.
- **Repaired binary penalized recourse LP and upper bound**: `RecourseLP.IsPenalizedFeasible`,
  `RecourseLP.penalizedRecourseVal`, `RecourseLP.penalizedRecourseVal_bddBelow_of_dualFeasible`,
  `RecourseLP.concaveOn_penalizedRecourseVal_of_dualFeasible`,
  `RecourseLP.penalizedRecourseVal_eq_recourseVal_on_binary`,
  `recourseExpectation_le_concave_mvp`, `recourseExpectation_le_penalized_mvp`.
- **Partition-tree bounds and refinement monotonicity**: `nodeFixedCoords`, `nodeFixedVal`,
  `treeNodeProb`, `treeLeafProb_eq_leafProb`, `treeLowerBound`, `treeUpperBound`,
  `treeLowerBound_le_expectation`, `treeLowerBound_recourseVal_le_expectation`,
  `treeLowerBound_rootTree_eq_mvp`, `treeLowerBound_fullTree_eq_expectation`,
  `treeUpperBound_fullTree_eq_expectation`, `treeLowerBound_fullTree_eq_penalized_fullTree`,
  `fig1FullTree`, `IsSuperTree`, `fig2PartialTree`, `treeLowerBound_mono_refine`,
  `expectation_le_treeUpperBound`, `treeUpperBound_antitone_refine`, `treeMasterLowerBound`,
  `treeMasterLowerBound_mono_refine`, `treeMasterLowerBound_le_fullTree`,
  `treeMasterLowerBound_fullTree_eq_firstStageOptVal`,
  `treeMasterLowerBound_fullTree_eq_multiProgramOptVal`.
- **Non-degenerate intended-domain witnesses**: `exists_recourseLP_bounds_and_tree_witness`,
  `exists_strict_three_level_recourse_tree_witness`.

## Source correspondence

Corresponds to `ArXiV.tex`:
- Section 4.1: `\eqref{eqn:lb}`, `\eqref{mod:mvp-recourse}`, `\eqref{mod:penalty-mvp}`,
  `\eqref{eqn:ub}`.
- Section 4.2: `\eqref{eqn:nodeprob}`, Theorem `\ref{thm:lb}`, Root Remark,
  Corollary `\ref{cor:full}`, Figure `\ref{fig:1}`, Definition `\ref{def:refine}`,
  Figure `\ref{fig:2}`, Theorem `\ref{thm:lb-refine}`, Corollary `\ref{cor:ub}`,
  Corollary `\ref{cor:ub-refine}`, `\eqref{mod:mvp-part}`, Corollary `\ref{cor:lb}`.

## Formalization Notes

In `ArXiV.tex` (Section 4.1, `\eqref{mod:penalty-mvp}`), the
penalized upper-bound LP writes penalty term `+\xi^\top M y` without upper capacity bounds
`y_i \le u_i`; for `K = 1`, `RecourseLP.penalizedRecourseVal` repairs this with
`M_i (1 - \xi_i) y_i` and `y_i \le u_i`, and exactness on `{0, 1}^n` requires `M` to dominate a
dual optimal capacity multiplier at each scenario rather than an arbitrary dual feasible vector.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2409_08403

/-! ### 1. Elementary lower and upper bounds -/

section ElementaryBounds

/-- Mean capacity realization vector `\bar{\xi}(x)` whose `i`-th coordinate is the expected
capacity level under the marginal distribution `discreteMarginalProb f x i`. -/
def meanCapacityVec {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) : Fin n → ℝ :=
  Optimization.prodExpectation (discreteMarginalProb f x)

lemma meanCapacityVec_def {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) :
    meanCapacityVec f x = Optimization.prodExpectation (discreteMarginalProb f x) := rfl

@[simp, grind =] lemma meanCapacityVec_apply {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (x : Fin n → Fin (L + 1) → ℝ) (i : Fin n) :
    meanCapacityVec f x i = ∑ κ : Fin (K + 1), (κ : ℝ) * discreteMarginalProb f x i κ :=
  Optimization.prodExpectation_apply (discreteMarginalProb f x) i

/-- For valid marginal probability weights `f` and simplex-normalized rows `x`,
`meanCapacityVec f x` belongs to `Optimization.supportBox n K`. -/
theorem meanCapacityVec_mem_supportBox_of_simplex {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) {x : Fin n → Fin (L + 1) → ℝ}
    (hx0 : ∀ i l, 0 ≤ x i l) (hx1 : ∀ i, ∑ l : Fin (L + 1), x i l = 1) :
    meanCapacityVec f x ∈ Optimization.supportBox n K :=
  Optimization.prodExpectation_mem_box (isProbWeights_discreteMarginalProb_of_simplex hf hx0 hx1)

/-- For valid marginal probability weights `f` and any one-hot binary matrix `x`,
`meanCapacityVec f x` belongs to `Optimization.supportBox n K`. -/
theorem meanCapacityVec_mem_supportBox {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    {x : Fin n → Fin (L + 1) → ℝ} (hx : IsOneHotBinary x) :
    meanCapacityVec f x ∈ Optimization.supportBox n K :=
  Optimization.prodExpectation_mem_box (isProbWeights_discreteMarginalProb hf hx)

/-- Expected second-stage objective `\mathbb{E}[\Theta(\xi) \mid x]` under the multilinear
product law `discreteProdLaw f x`. -/
def recourseExpectation {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) (x : Fin n → Fin (L + 1) → ℝ) : ℝ :=
  ∑ ξ : Fin n → Fin (K + 1), discreteProdLaw f x ξ * Θ (fun i ↦ (ξ i : ℝ))

lemma recourseExpectation_def {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) (x : Fin n → Fin (L + 1) → ℝ) :
    recourseExpectation f Θ x =
      ∑ ξ : Fin n → Fin (K + 1), discreteProdLaw f x ξ * Θ (fun i ↦ (ξ i : ℝ)) := rfl

@[simp, grind =] lemma recourseExpectation_apply {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ : (Fin n → ℝ) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) :
    recourseExpectation f Θ x =
      ∑ ξ : Fin n → Fin (K + 1), discreteProdLaw f x ξ * Θ (fun i ↦ (ξ i : ℝ)) := rfl

/-- Bridge expressing `recourseExpectation f Θ x` via `Optimization.prodProbWeights` on
`discreteMarginalProb f x`. -/
theorem recourseExpectation_eq_prodProbWeights {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ : (Fin n → ℝ) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) :
    recourseExpectation f Θ x =
      ∑ ξ : Fin n → Fin (K + 1),
        Optimization.prodProbWeights (discreteMarginalProb f x) ξ * Θ (fun i ↦ (ξ i : ℝ)) := by
  rw [recourseExpectation_apply]
  exact Finset.sum_congr rfl fun ξ _ ↦ by
    rw [discreteProdLaw_apply, Optimization.prodProbWeights_apply]

/-- For a one-hot binary matrix `x`, `recourseExpectation f Θ x` equals the scenario expectation
under `prodLaw` at the decoded allocation `oneHotEquiv n L ⟨x, hx⟩`. -/
theorem recourseExpectation_eq_expectation {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ : (Fin n → ℝ) → ℝ)
    {x : Fin n → Fin (L + 1) → ℝ} (hx : IsOneHotBinary x) :
    recourseExpectation f Θ x =
      ∑ ξ : Fin n → Fin (K + 1),
        prodLaw (fun i κ (ℓ : Fin n → Fin (L + 1)) ↦ f i κ (ℓ i))
          (oneHotEquiv n L ⟨x, hx⟩) ξ * Θ (fun i ↦ (ξ i : ℝ)) := by
  rw [recourseExpectation_apply]
  exact Finset.sum_congr rfl fun ξ _ ↦ by rw [discreteProdLaw_eq_prodLaw_of_isOneHot f hx ξ]

/-- Adding first-stage cost `c x` to `recourseExpectation f Θ x` recovers `firstStageObj`. -/
theorem add_recourseExpectation_eq_firstStageObj {n K L : ℕ}
    (c : (Fin n → Fin (L + 1) → ℝ) → ℝ) (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) (x : Fin n → Fin (L + 1) → ℝ) :
    c x + recourseExpectation f Θ x =
      firstStageObj c (fun i κ x' ↦ discreteMarginalProb f x' i κ) Θ x := by
  rw [recourseExpectation_apply, firstStageObj_apply, Finset.sum_congr rfl fun ξ _ ↦ ?_]
  rw [discreteProdLaw_apply, prodLaw_apply]

/-- Jensen lower bound `\Theta(\bar{\xi}(x)) \le \mathbb{E}[\Theta(\xi) \mid x]` for any
function `\Theta` convex on `Optimization.supportBox n K` and valid marginal probability weights
`discreteMarginalProb f x`. -/
theorem mvp_le_recourseExpectation_of_probWeights {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ : (Fin n → ℝ) → ℝ}
    {x : Fin n → Fin (L + 1) → ℝ}
    (hm : ∀ i, Optimization.IsProbWeights (discreteMarginalProb f x i))
    (hΘ : ConvexOn ℝ (Optimization.supportBox n K) Θ) :
    Θ (meanCapacityVec f x) ≤ recourseExpectation f Θ x := by
  have hBound := Optimization.partitionTreeLowerBound_le_expectation hm
    (Optimization.SupportPartitionTree.isPathDistinct_leaf n K) hΘ
  rwa [Optimization.partitionTreeLowerBound_root, ← meanCapacityVec_def,
    ← recourseExpectation_eq_prodProbWeights] at hBound

/-- Mean-value Jensen lower bound `\Theta(\bar{\xi}(x)) \le \mathbb{E}[\Theta(\xi) \mid x]` for
any one-hot binary allocation matrix `x` and convex recourse function `\Theta` on
`Optimization.supportBox n K`. -/
theorem mvp_le_recourseExpectation {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ : (Fin n → ℝ) → ℝ}
    {x : Fin n → Fin (L + 1) → ℝ} (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    (hx : IsOneHotBinary x) (hΘ : ConvexOn ℝ (Optimization.supportBox n K) Θ) :
    Θ (meanCapacityVec f x) ≤ recourseExpectation f Θ x :=
  mvp_le_recourseExpectation_of_probWeights (isProbWeights_discreteMarginalProb hf hx) hΘ

/-- Specialization of the mean-value Jensen lower bound to a second-stage recourse LP `P` that is
primal feasible across `Optimization.supportBox n K` and globally dual feasible. -/
theorem mvp_recourseVal_le_recourseExpectation {m n n₂ K L : ℕ} (P : RecourseLP m n n₂)
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {x : Fin n → Fin (L + 1) → ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) (hx : IsOneHotBinary x)
    (hP : ∀ ξ ∈ Optimization.supportBox n K, ∃ y, P.IsFeasible ξ y)
    (hD : ∃ α β, P.IsDualFeasible α β) :
    P.recourseVal (meanCapacityVec f x) ≤ recourseExpectation f P.recourseVal x :=
  mvp_le_recourseExpectation hf hx
    (P.convexOn_recourseVal_of_dualFeasible (Optimization.convex_supportBox n K) hP hD)

/-- Feasibility in the repaired binary penalized recourse LP (`K = 1`), retaining static capacity
upper bounds `y_i \le u_i` for `i < n`. -/
def RecourseLP.IsPenalizedFeasible {m n n₂ : ℕ} (P : RecourseLP m n n₂) (y : Fin n₂ → ℝ) : Prop :=
  P.W *ᵥ y = P.b ∧ (∀ i : Fin n, y (Fin.castLE P.hn i) ≤ P.u i) ∧ ∀ j : Fin n₂, 0 ≤ y j

lemma RecourseLP.isPenalizedFeasible_def {m n n₂ : ℕ} (P : RecourseLP m n n₂) (y : Fin n₂ → ℝ) :
    P.IsPenalizedFeasible y =
      (P.W *ᵥ y = P.b ∧ (∀ i : Fin n, y (Fin.castLE P.hn i) ≤ P.u i) ∧
        ∀ j : Fin n₂, 0 ≤ y j) := rfl

@[simp, grind =] lemma RecourseLP.isPenalizedFeasible_iff {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    {y : Fin n₂ → ℝ} :
    P.IsPenalizedFeasible y ↔
      P.W *ᵥ y = P.b ∧ (∀ i : Fin n, y (Fin.castLE P.hn i) ≤ P.u i) ∧
        ∀ j : Fin n₂, 0 ≤ y j := .rfl

/-- Equality constraints `W y = b` of a penalized-feasible vector `y`. -/
theorem RecourseLP.IsPenalizedFeasible.mulVec_eq {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    {y : Fin n₂ → ℝ} (hy : P.IsPenalizedFeasible y) : P.W *ᵥ y = P.b := hy.1

/-- Static upper capacity bound `y_i \le u_i` of a penalized-feasible vector `y`. -/
theorem RecourseLP.IsPenalizedFeasible.cap_le {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    {y : Fin n₂ → ℝ} (hy : P.IsPenalizedFeasible y) (i : Fin n) :
    y (Fin.castLE P.hn i) ≤ P.u i := hy.2.1 i

/-- Nonnegativity `0 \le y_j` of a penalized-feasible vector `y`. -/
theorem RecourseLP.IsPenalizedFeasible.nonneg {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    {y : Fin n₂ → ℝ} (hy : P.IsPenalizedFeasible y) (j : Fin n₂) : 0 ≤ y j := hy.2.2 j

/-- Convexity of the penalized feasible set `{y | P.IsPenalizedFeasible y}`. -/
theorem RecourseLP.convex_isPenalizedFeasible {m n n₂ : ℕ} (P : RecourseLP m n n₂) :
    Convex ℝ {y | P.IsPenalizedFeasible y} := by
  rintro y₁ ⟨hW₁, hCap₁, hy₁⟩ y₂ ⟨hW₂, hCap₂, hy₂⟩ a b ha hb hab
  refine ⟨?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hW₁, hW₂, ← add_smul, hab, one_smul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * y₁ (Fin.castLE P.hn i) + b * y₂ (Fin.castLE P.hn i)
        ≤ a * P.u i + b * P.u i :=
          add_le_add (mul_le_mul_of_nonneg_left (hCap₁ i) ha)
            (mul_le_mul_of_nonneg_left (hCap₂ i) hb)
      _ = P.u i := by rw [← add_mul, hab, one_mul]
  · exact add_nonneg (mul_nonneg ha (hy₁ j)) (mul_nonneg hb (hy₂ j))

/-- Repaired penalized second-stage recourse value for binary random capacities (`K = 1`) with
capacity penalty weights `M : Fin n → ℝ`. -/
noncomputable def RecourseLP.penalizedRecourseVal {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (M : Fin n → ℝ) (ξ : Fin n → ℝ) : ℝ :=
  sInf ((fun y ↦ P.q ⬝ᵥ y + ∑ i : Fin n, M i * (1 - ξ i) * y (Fin.castLE P.hn i)) ''
    {y | P.IsPenalizedFeasible y})

lemma RecourseLP.penalizedRecourseVal_def {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (M : Fin n → ℝ) (ξ : Fin n → ℝ) :
    P.penalizedRecourseVal M ξ =
      sInf ((fun y ↦ P.q ⬝ᵥ y + ∑ i : Fin n, M i * (1 - ξ i) * y (Fin.castLE P.hn i)) ''
        {y | P.IsPenalizedFeasible y}) := rfl

@[simp, grind =] lemma RecourseLP.penalizedRecourseVal_apply {m n n₂ : ℕ}
    (P : RecourseLP m n n₂) (M : Fin n → ℝ) (ξ : Fin n → ℝ) :
    P.penalizedRecourseVal M ξ =
      sInf ((fun y ↦ P.q ⬝ᵥ y + ∑ i : Fin n, M i * (1 - ξ i) * y (Fin.castLE P.hn i)) ''
        {y | P.IsPenalizedFeasible y}) := rfl

private lemma dualObj_le_penalizedObj {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    {M ξ : Fin n → ℝ} (hξ : ξ ∈ Optimization.supportBox n 1)
    {α : Fin m → ℝ} {β : Fin n → ℝ} (hD : P.IsDualFeasible α β) (hM : ∀ i, β i ≤ M i)
    {y : Fin n₂ → ℝ} (hy : P.IsPenalizedFeasible y) :
    P.dualObj ξ α β ≤ P.q ⬝ᵥ y + ∑ i : Fin n, M i * (1 - ξ i) * y (Fin.castLE P.hn i) := by
  have hW : (P.Wᵀ *ᵥ α) ⬝ᵥ y = P.b ⬝ᵥ α := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hy.mulVec_eq,
      dotProduct_comm]
  have hQ : (P.Wᵀ *ᵥ α) ⬝ᵥ y - ∑ i : Fin n, β i * y (Fin.castLE P.hn i) ≤ P.q ⬝ᵥ y := by
    have h1 :
        ∑ j : Fin n₂, ((P.Wᵀ *ᵥ α) j - if h : (j : ℕ) < n then β ⟨j, h⟩ else 0) * y j ≤
          ∑ j : Fin n₂, P.q j * y j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hD.le j) (hy.nonneg j)
    have h2 :
        ∑ j : Fin n₂, (if h : (j : ℕ) < n then β ⟨j, h⟩ else 0) * y j =
          ∑ i : Fin n, β i * y (Fin.castLE P.hn i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n₂ ↦ (j : ℕ) < n)]
      have hHi : ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ ¬ (j : ℕ) < n),
          (if h : (j : ℕ) < n then β ⟨j, h⟩ else 0) * y j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
      rw [hHi, add_zero]
      refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨Fin.castLE P.hn i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
        fun j hj ↦ by simp only [(Finset.mem_filter.mp hj).2, ↓reduceDIte]; rfl
    simp only [sub_mul, Finset.sum_sub_distrib] at h1
    change (P.Wᵀ *ᵥ α) ⬝ᵥ y - ∑ j : Fin n₂, (if h : (j : ℕ) < n then β ⟨j, h⟩ else 0) * y j ≤
        P.q ⬝ᵥ y at h1
    rwa [h2] at h1
  have hPen : -∑ i : Fin n, P.u i * ξ i * β i ≤
      ∑ i : Fin n, M i * (1 - ξ i) * y (Fin.castLE P.hn i) -
        ∑ i : Fin n, β i * y (Fin.castLE P.hn i) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1ξ : 0 ≤ 1 - ξ i := sub_nonneg.mpr (by simpa using (hξ i).2)
    have hM1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM i) h1ξ)
      (hy.nonneg (Fin.castLE P.hn i))
    have hCap := mul_le_mul_of_nonneg_left (hy.cap_le i) (mul_nonneg (hD.nonneg i) (hξ i).1)
    linarith
  rw [P.dualObj_apply]; linarith

/-- Any dual-feasible multiplier pair `(\alpha, \beta)` with `\beta_i \le M_i` ensures that the
penalized objective image is bounded below at every `\xi \in \mathrm{supportBox}\;n\;1`. -/
theorem RecourseLP.penalizedRecourseVal_bddBelow_of_dualFeasible {m n n₂ : ℕ}
    (P : RecourseLP m n n₂) {M ξ : Fin n → ℝ} (hξ : ξ ∈ Optimization.supportBox n 1)
    (hD : ∃ α β, P.IsDualFeasible α β ∧ ∀ i, β i ≤ M i) :
    BddBelow ((fun y ↦ P.q ⬝ᵥ y + ∑ i : Fin n, M i * (1 - ξ i) * y (Fin.castLE P.hn i)) ''
      {y | P.IsPenalizedFeasible y}) := by
  obtain ⟨α, β, hdual, hM⟩ := hD
  exact ⟨P.dualObj ξ α β, by rintro _ ⟨y, hy, rfl⟩; exact dualObj_le_penalizedObj P hξ hdual hM hy⟩

/-- Concavity of `P.penalizedRecourseVal M` over `Optimization.supportBox n 1` whenever a dual
feasible pair `(\alpha, \beta)` exists with `\beta_i \le M_i`. -/
theorem RecourseLP.concaveOn_penalizedRecourseVal_of_dualFeasible {m n n₂ : ℕ}
    (P : RecourseLP m n n₂) {M : Fin n → ℝ}
    (hD : ∃ α β, P.IsDualFeasible α β ∧ ∀ i, β i ≤ M i) :
    ConcaveOn ℝ (Optimization.supportBox n 1) (P.penalizedRecourseVal M) := by
  refine ⟨Optimization.convex_supportBox n 1, fun ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab ↦ ?_⟩
  by_cases hNe : ∃ y, P.IsPenalizedFeasible y
  · obtain ⟨y₀, hy₀⟩ := hNe
    have hBdd₁ := P.penalizedRecourseVal_bddBelow_of_dualFeasible hξ₁ hD
    have hBdd₂ := P.penalizedRecourseVal_bddBelow_of_dualFeasible hξ₂ hD
    rw [P.penalizedRecourseVal_apply M (a • ξ₁ + b • ξ₂)]
    refine le_csInf ⟨_, y₀, hy₀, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    have hSum :
        ∑ i : Fin n, M i * (1 - (a • ξ₁ + b • ξ₂) i) * y (Fin.castLE P.hn i) =
          a * (∑ i : Fin n, M i * (1 - ξ₁ i) * y (Fin.castLE P.hn i)) +
            b * (∑ i : Fin n, M i * (1 - ξ₂ i) * y (Fin.castLE P.hn i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc M i * (1 - (a * ξ₁ i + b * ξ₂ i)) * y (Fin.castLE P.hn i)
          = M i * ((a + b) - (a * ξ₁ i + b * ξ₂ i)) * y (Fin.castLE P.hn i) := by rw [hab]
        _ = a * (M i * (1 - ξ₁ i) * y (Fin.castLE P.hn i)) +
              b * (M i * (1 - ξ₂ i) * y (Fin.castLE P.hn i)) := by ring
    have hAff : P.q ⬝ᵥ y + ∑ i : Fin n, M i * (1 - (a • ξ₁ + b • ξ₂) i) * y (Fin.castLE P.hn i) =
        a * (P.q ⬝ᵥ y + ∑ i : Fin n, M i * (1 - ξ₁ i) * y (Fin.castLE P.hn i)) +
          b * (P.q ⬝ᵥ y + ∑ i : Fin n, M i * (1 - ξ₂ i) * y (Fin.castLE P.hn i)) := by
      rw [hSum]; calc P.q ⬝ᵥ y + (a * _ + b * _) = (a + b) * (P.q ⬝ᵥ y) + _ := by rw [hab, one_mul]
        _ = _ := by ring
    have h₁ : P.penalizedRecourseVal M ξ₁ ≤
        P.q ⬝ᵥ y + ∑ i : Fin n, M i * (1 - ξ₁ i) * y (Fin.castLE P.hn i) :=
      csInf_le hBdd₁ ⟨y, hy, rfl⟩
    have h₂ : P.penalizedRecourseVal M ξ₂ ≤
        P.q ⬝ᵥ y + ∑ i : Fin n, M i * (1 - ξ₂ i) * y (Fin.castLE P.hn i) :=
      csInf_le hBdd₂ ⟨y, hy, rfl⟩
    simp only [smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
  · have hEmpty : {y | P.IsPenalizedFeasible y} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ hNe ⟨y, hy⟩
    simp only [RecourseLP.penalizedRecourseVal_apply, hEmpty, Set.image_empty, Real.sInf_empty,
      smul_eq_mul, mul_zero, add_zero, le_rfl]

private lemma penalizedFeasible_of_binary_feasible {m n n₂ : ℕ} {P : RecourseLP m n n₂}
    (hu : ∀ i, 0 ≤ P.u i) {ξ : Fin n → Fin 2} {y : Fin n₂ → ℝ}
    (hy : P.IsFeasible (fun i ↦ (ξ i : ℝ)) y) :
    P.IsPenalizedFeasible y ∧ (∀ i : Fin n, (1 - (ξ i : ℝ)) * y (Fin.castLE P.hn i) = 0) := by
  refine ⟨⟨hy.mulVec_eq, fun i ↦ ?_, hy.nonneg⟩, fun i ↦ ?_⟩
  · have hξ1 : ((ξ i : ℕ) : ℝ) ≤ 1 := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_lt_succ (ξ i).isLt)
    exact (hy.cap_le i).trans (mul_le_of_le_one_right (hu i) hξ1)
  · generalize hκ : ξ i = κ; fin_cases κ
    · simp [le_antisymm (by simpa [hκ] using hy.cap_le i) (hy.nonneg _)]
    · simp

/-- On any binary scenario `\xi : \mathrm{Fin}\, n \to \mathrm{Fin}\, 2`, if capacities `u` are
nonnegative, `P` is primal feasible at `\xi`, and some dual feasible `(\alpha, \beta)` with
`\beta_i \le M_i` exists, then `P.penalizedRecourseVal M \xi \le P.recourseVal \xi`. -/
theorem RecourseLP.penalizedRecourseVal_le_recourseVal_on_binary {m n n₂ : ℕ}
    (P : RecourseLP m n n₂) {M : Fin n → ℝ} (ξ : Fin n → Fin 2) (hu : ∀ i, 0 ≤ P.u i)
    (hP : ∃ y, P.IsFeasible (fun i ↦ (ξ i : ℝ)) y)
    (hD : ∃ α β, P.IsDualFeasible α β ∧ ∀ i, β i ≤ M i) :
    P.penalizedRecourseVal M (fun i ↦ (ξ i : ℝ)) ≤ P.recourseVal (fun i ↦ (ξ i : ℝ)) := by
  have hBddPen := P.penalizedRecourseVal_bddBelow_of_dualFeasible
    (Optimization.gridPoint_mem_supportBox ξ) hD
  rw [P.recourseVal_apply]
  obtain ⟨y₀, hy₀⟩ := hP
  refine le_csInf ⟨P.q ⬝ᵥ y₀, y₀, hy₀, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  dsimp only
  obtain ⟨hyPen, hPen0⟩ := penalizedFeasible_of_binary_feasible hu hy
  have hZero : ∑ i : Fin n, M i * (1 - (ξ i : ℝ)) * y (Fin.castLE P.hn i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [mul_assoc, hPen0 i, mul_zero]
  rw [← add_zero (P.q ⬝ᵥ y), ← hZero]
  exact csInf_le hBddPen ⟨y, hyPen, rfl⟩

/-- Exact equality `P.penalizedRecourseVal M \xi = P.recourseVal \xi` on a binary scenario
`\xi : \mathrm{Fin}\, n \to \mathrm{Fin}\, 2` when `u \ge 0`, `P` is primal feasible at `\xi`,
and there exists a dual optimal multiplier pair `(\alpha, \beta)` at `\xi` with `\beta_i \le M_i`.
-/
theorem RecourseLP.penalizedRecourseVal_eq_recourseVal_on_binary {m n n₂ : ℕ}
    (P : RecourseLP m n n₂) {M : Fin n → ℝ} (ξ : Fin n → Fin 2) (hu : ∀ i, 0 ≤ P.u i)
    (hP : ∃ y, P.IsFeasible (fun i ↦ (ξ i : ℝ)) y)
    (hOpt : ∃ α β, P.IsDualOptimal (fun i ↦ (ξ i : ℝ)) α β ∧ ∀ i, β i ≤ M i) :
    P.penalizedRecourseVal M (fun i ↦ (ξ i : ℝ)) = P.recourseVal (fun i ↦ (ξ i : ℝ)) := by
  obtain ⟨α, β, hDualOpt, hM⟩ := hOpt
  refine le_antisymm
    (P.penalizedRecourseVal_le_recourseVal_on_binary ξ hu hP ⟨α, β, hDualOpt.isDualFeasible, hM⟩) ?_
  obtain ⟨y₀, hy₀⟩ := hP
  obtain ⟨hy₀Pen, _⟩ := penalizedFeasible_of_binary_feasible hu hy₀
  obtain ⟨yStar, αStar, βStar, hyStar, hDualStar, hEqStar⟩ :=
    P.exists_primalOptimal_and_dualOptimal_recourse ⟨y₀, hy₀⟩ ⟨α, β, hDualOpt.isDualFeasible⟩
  have hValEq : P.recourseVal (fun i ↦ (ξ i : ℝ)) = P.dualObj (fun i ↦ (ξ i : ℝ)) α β := by
    rw [← hyStar.dotProduct_eq_recourseVal, hEqStar]
    exact le_antisymm (hDualOpt.dualObj_le hDualStar.isDualFeasible)
      (hDualStar.dualObj_le hDualOpt.isDualFeasible)
  rw [hValEq, P.penalizedRecourseVal_apply]
  refine le_csInf ⟨_, y₀, hy₀Pen, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact dualObj_le_penalizedObj P (Optimization.gridPoint_mem_supportBox ξ)
    hDualOpt.isDualFeasible hM hy

/-- Elementary concave upper bound `\mathbb{E}[\Theta(\xi) \mid x] \le \tilde{\Theta}(\bar{\xi}(x))`
for any concave dominating function `\tilde{\Theta}` on `Optimization.supportBox n K`. -/
theorem recourseExpectation_le_concave_mvp {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ Θtilde : (Fin n → ℝ) → ℝ}
    {x : Fin n → Fin (L + 1) → ℝ} (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    (hx : IsOneHotBinary x) (hΘtilde : ConcaveOn ℝ (Optimization.supportBox n K) Θtilde)
    (hDom : ∀ ξ : Fin n → Fin (K + 1), Θ (fun i ↦ (ξ i : ℝ)) ≤ Θtilde (fun i ↦ (ξ i : ℝ))) :
    recourseExpectation f Θ x ≤ Θtilde (meanCapacityVec f x) := by
  have hNeg := mvp_le_recourseExpectation hf hx hΘtilde.neg
  have hExp : recourseExpectation f Θ x ≤ recourseExpectation f Θtilde x :=
    Finset.sum_le_sum fun ξ _ ↦
      mul_le_mul_of_nonneg_left (hDom ξ) ((isProbWeights_discreteProdLaw hf hx).nonneg ξ)
  have hNegExp : recourseExpectation f (-Θtilde) x = -recourseExpectation f Θtilde x := by
    simp [recourseExpectation_apply, Finset.sum_neg_distrib]
  simp only [Pi.neg_apply, hNegExp] at hNeg; linarith

/-- Elementary penalized upper bound for a binary recourse LP (`K = 1`):
`\mathbb{E}[\Theta(\xi) \mid x] \le \tilde{\Theta}(\bar{\xi}(x))`. -/
theorem recourseExpectation_le_penalized_mvp {m n n₂ L : ℕ} (P : RecourseLP m n n₂)
    {M : Fin n → ℝ} {f : Fin n → Fin 2 → Fin (L + 1) → ℝ} {x : Fin n → Fin (L + 1) → ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) (hx : IsOneHotBinary x)
    (hu : ∀ i, 0 ≤ P.u i) (hP : ∀ ξ : Fin n → Fin 2, ∃ y, P.IsFeasible (fun i ↦ (ξ i : ℝ)) y)
    (hOpt : ∀ ξ : Fin n → Fin 2,
      ∃ α β, P.IsDualOptimal (fun i ↦ (ξ i : ℝ)) α β ∧ ∀ i, β i ≤ M i) :
    recourseExpectation f P.recourseVal x ≤ P.penalizedRecourseVal M (meanCapacityVec f x) := by
  obtain ⟨α, β, hO, hM⟩ := hOpt (fun _ ↦ 0)
  exact recourseExpectation_le_concave_mvp hf hx
    (P.concaveOn_penalizedRecourseVal_of_dualFeasible ⟨α, β, hO.isDualFeasible, hM⟩) fun ξ ↦
      (P.penalizedRecourseVal_eq_recourseVal_on_binary ξ hu (hP ξ) (hOpt ξ)).symm.le

end ElementaryBounds

/-! ### 2. Partition-tree probabilities, bounds, refinement, and master problem -/

section PartitionTreeBounds

/-- Coordinates fixed along the root-to-node path of `η : Optimization.SupportNode T`. -/
def nodeFixedCoords {n K : ℕ} :
    {T : Optimization.SupportPartitionTree n K} → Optimization.SupportNode T → Finset (Fin n)
  | .leaf, .root => ∅
  | .branch _ _, .nodeHere => ∅
  | .branch i _, .child _ η => insert i (nodeFixedCoords η)

lemma nodeFixedCoords_def {n K : ℕ} {T : Optimization.SupportPartitionTree n K}
    (η : Optimization.SupportNode T) :
    nodeFixedCoords η = match T, η with
      | .leaf, .root => ∅
      | .branch _ _, .nodeHere => ∅
      | .branch i _, .child _ η' => insert i (nodeFixedCoords η') := by cases η <;> rfl

@[simp, grind =] lemma nodeFixedCoords_root {n K : ℕ} :
    nodeFixedCoords (Optimization.SupportNode.root :
      Optimization.SupportNode (.leaf : Optimization.SupportPartitionTree n K)) = ∅ := rfl

@[simp, grind =] lemma nodeFixedCoords_nodeHere {n K : ℕ} {i : Fin n}
    {c : Fin (K + 1) → Optimization.SupportPartitionTree n K} :
    nodeFixedCoords (Optimization.SupportNode.nodeHere :
      Optimization.SupportNode (.branch i c)) = ∅ := rfl

@[simp, grind =] lemma nodeFixedCoords_child {n K : ℕ} {i : Fin n}
    {c : Fin (K + 1) → Optimization.SupportPartitionTree n K} (κ : Fin (K + 1))
    (η : Optimization.SupportNode (c κ)) :
    nodeFixedCoords (Optimization.SupportNode.child κ η :
      Optimization.SupportNode (.branch i c)) = insert i (nodeFixedCoords η) := rfl

/-- On leaf embeddings `l.toNode`, `nodeFixedCoords l.toNode` agrees with `l.fixedCoords`. -/
theorem nodeFixedCoords_toNode {n K : ℕ} :
    ∀ {T : Optimization.SupportPartitionTree n K} (l : Optimization.SupportLeaf T),
      nodeFixedCoords l.toNode = l.fixedCoords
  | .leaf, .here => rfl
  | .branch _ _, .child _ l => by
    rw [Optimization.SupportLeaf.toNode_child, nodeFixedCoords_child,
      Optimization.SupportLeaf.fixedCoords_child, nodeFixedCoords_toNode l]

/-- Capacity levels fixed along the root-to-node path of `η : Optimization.SupportNode T`. -/
def nodeFixedVal {n K : ℕ} :
    {T : Optimization.SupportPartitionTree n K} → Optimization.SupportNode T → Fin n → Fin (K + 1)
  | .leaf, .root => fun _ ↦ 0
  | .branch _ _, .nodeHere => fun _ ↦ 0
  | .branch i _, .child κ η => Function.update (nodeFixedVal η) i κ

lemma nodeFixedVal_def {n K : ℕ} {T : Optimization.SupportPartitionTree n K}
    (η : Optimization.SupportNode T) :
    nodeFixedVal η = match T, η with
      | .leaf, .root => fun _ ↦ 0
      | .branch _ _, .nodeHere => fun _ ↦ 0
      | .branch i _, .child κ η' => Function.update (nodeFixedVal η') i κ := by
  cases η <;> rfl

@[simp, grind =] lemma nodeFixedVal_root {n K : ℕ} :
    nodeFixedVal (Optimization.SupportNode.root :
      Optimization.SupportNode (.leaf : Optimization.SupportPartitionTree n K)) =
      fun _ ↦ 0 := rfl

@[simp, grind =] lemma nodeFixedVal_nodeHere {n K : ℕ} {i : Fin n}
    {c : Fin (K + 1) → Optimization.SupportPartitionTree n K} :
    nodeFixedVal (Optimization.SupportNode.nodeHere :
      Optimization.SupportNode (.branch i c)) = fun _ ↦ 0 := rfl

@[simp, grind =] lemma nodeFixedVal_child {n K : ℕ} {i : Fin n}
    {c : Fin (K + 1) → Optimization.SupportPartitionTree n K} (κ : Fin (K + 1))
    (η : Optimization.SupportNode (c κ)) :
    nodeFixedVal (Optimization.SupportNode.child κ η :
      Optimization.SupportNode (.branch i c)) = Function.update (nodeFixedVal η) i κ := rfl

/-- Path realization probability `\mathbb{P}[\eta \mid x]` of a partition-tree node `\eta`,
multiplying marginal probabilities over `i \in \mathrm{nodeFixedCoords}\;\eta`. -/
def treeNodeProb {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) {T : Optimization.SupportPartitionTree n K}
    (η : Optimization.SupportNode T) : ℝ :=
  ∏ i ∈ nodeFixedCoords η, discreteMarginalProb f x i (nodeFixedVal η i)

lemma treeNodeProb_def {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) {T : Optimization.SupportPartitionTree n K}
    (η : Optimization.SupportNode T) :
    treeNodeProb f x η =
      ∏ i ∈ nodeFixedCoords η, discreteMarginalProb f x i (nodeFixedVal η i) := rfl

@[simp, grind =] lemma treeNodeProb_apply {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (x : Fin n → Fin (L + 1) → ℝ)
    {T : Optimization.SupportPartitionTree n K} (η : Optimization.SupportNode T) :
    treeNodeProb f x η =
      ∏ i ∈ nodeFixedCoords η, discreteMarginalProb f x i (nodeFixedVal η i) := rfl

@[simp] theorem treeNodeProb_root {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) :
    treeNodeProb f x (Optimization.SupportNode.root :
      Optimization.SupportNode (.leaf : Optimization.SupportPartitionTree n K)) = 1 := by
  simp [treeNodeProb_apply]

@[simp] theorem treeNodeProb_nodeHere {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) {i : Fin n}
    {c : Fin (K + 1) → Optimization.SupportPartitionTree n K} :
    treeNodeProb f x (Optimization.SupportNode.nodeHere :
      Optimization.SupportNode (.branch i c)) = 1 := by
  simp [treeNodeProb_apply]

private lemma pathDistinctFrom_node_notMem {n K : ℕ} :
    ∀ {T : Optimization.SupportPartitionTree n K} {fixed : Finset (Fin n)},
      T.PathDistinctFrom fixed → ∀ (η : Optimization.SupportNode T),
        ∀ j ∈ nodeFixedCoords η, j ∉ fixed
  | .leaf, _, _, .root, j, hj => by simp at hj
  | .branch _ _, _, _, .nodeHere, j, hj => by simp at hj
  | .branch i _, fixed, hT, .child κ η, j, hj => by
    rw [Optimization.SupportPartitionTree.pathDistinctFrom_branch] at hT
    rw [nodeFixedCoords_child, Finset.mem_insert] at hj
    rcases hj with rfl | hj'
    · exact hT.1
    · exact fun hM ↦ pathDistinctFrom_node_notMem (hT.2 κ) η j hj' (Finset.mem_insert_of_mem hM)

private lemma treeLeafProb_eq_leafProb_aux {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (x : Fin n → Fin (L + 1) → ℝ) :
    ∀ {T : Optimization.SupportPartitionTree n K} {fixed : Finset (Fin n)},
      T.PathDistinctFrom fixed → ∀ (l : Optimization.SupportLeaf T),
        treeNodeProb f x l.toNode = Optimization.leafProb (discreteMarginalProb f x) T l
  | .leaf, _, _, .here => by
    rw [Optimization.SupportLeaf.toNode_here, treeNodeProb_root, Optimization.leafProb_leaf]
  | .branch i c, fixed, hT, .child κ l => by
    rw [Optimization.SupportPartitionTree.pathDistinctFrom_branch] at hT
    have hiNot : i ∉ nodeFixedCoords l.toNode := fun hMem ↦
      pathDistinctFrom_node_notMem (hT.2 κ) l.toNode i hMem (Finset.mem_insert_self i fixed)
    rw [treeNodeProb_apply, Optimization.SupportLeaf.toNode_child, nodeFixedCoords_child,
      nodeFixedVal_child, Finset.prod_insert hiNot, Function.update_self,
      Optimization.leafProb_branch]
    have hCongr :
        ∏ j ∈ nodeFixedCoords l.toNode,
            discreteMarginalProb f x j (Function.update (nodeFixedVal l.toNode) i κ j) =
          ∏ j ∈ nodeFixedCoords l.toNode,
            discreteMarginalProb f x j (nodeFixedVal l.toNode j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hne : j ≠ i := fun hEq ↦ hiNot (hEq ▸ hj)
        rw [Function.update_of_ne hne]
    rw [hCongr, ← treeNodeProb_apply, treeLeafProb_eq_leafProb_aux f x (hT.2 κ) l]

/-- For any path-distinct partition tree `T`, the node probability `treeNodeProb f x l.toNode` at
a leaf agrees with `Optimization.leafProb (discreteMarginalProb f x) T l`. -/
theorem treeLeafProb_eq_leafProb {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) {T : Optimization.SupportPartitionTree n K}
    (hT : T.IsPathDistinct) (l : Optimization.SupportLeaf T) :
    treeNodeProb f x l.toNode = Optimization.leafProb (discreteMarginalProb f x) T l :=
  treeLeafProb_eq_leafProb_aux f x hT l

/-- Partition-tree lower bound `\underline{w}(x; \mathcal{T})` evaluating `\Theta` at each leaf
conditional expectation and weighting by leaf probability. -/
def treeLowerBound {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (x : Fin n → Fin (L + 1) → ℝ) : ℝ :=
  Optimization.partitionTreeLowerBound (discreteMarginalProb f x) Θ T

lemma treeLowerBound_def {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (x : Fin n → Fin (L + 1) → ℝ) :
    treeLowerBound f Θ T x =
      Optimization.partitionTreeLowerBound (discreteMarginalProb f x) Θ T := rfl

@[simp, grind =] lemma treeLowerBound_apply {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (x : Fin n → Fin (L + 1) → ℝ) :
    treeLowerBound f Θ T x =
      ∑ l : Optimization.SupportLeaf T,
        Optimization.leafProb (discreteMarginalProb f x) T l *
          Θ (Optimization.leafCondExp (discreteMarginalProb f x) T l) :=
  Optimization.partitionTreeLowerBound_apply (discreteMarginalProb f x) Θ T

/-- Partition-tree upper bound `\overline{w}(x; \mathcal{T})` evaluating a concave dominating
function `\tilde{\Theta}` at each leaf conditional expectation. -/
def treeUpperBound {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θtilde : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (x : Fin n → Fin (L + 1) → ℝ) : ℝ :=
  Optimization.partitionTreeUpperBound (discreteMarginalProb f x) Θtilde T

lemma treeUpperBound_def {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θtilde : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (x : Fin n → Fin (L + 1) → ℝ) :
    treeUpperBound f Θtilde T x =
      Optimization.partitionTreeUpperBound (discreteMarginalProb f x) Θtilde T := rfl

@[simp, grind =] lemma treeUpperBound_apply {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θtilde : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (x : Fin n → Fin (L + 1) → ℝ) :
    treeUpperBound f Θtilde T x =
      ∑ l : Optimization.SupportLeaf T,
        Optimization.leafProb (discreteMarginalProb f x) T l *
          Θtilde (Optimization.leafCondExp (discreteMarginalProb f x) T l) :=
  Optimization.partitionTreeUpperBound_apply (discreteMarginalProb f x) Θtilde T

/-- Jensen partition-tree lower bound `\underline{w}(x; \mathcal{T}) \le
\mathbb{E}[\Theta(\xi) \mid x]` for valid marginal probability weights `discreteMarginalProb f x`
and convex `\Theta` on `Optimization.supportBox n K`. -/
theorem treeLowerBound_le_expectation_of_probWeights {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ : (Fin n → ℝ) → ℝ}
    {T : Optimization.SupportPartitionTree n K} {x : Fin n → Fin (L + 1) → ℝ}
    (hm : ∀ i, Optimization.IsProbWeights (discreteMarginalProb f x i))
    (hT : T.IsPathDistinct) (hΘ : ConvexOn ℝ (Optimization.supportBox n K) Θ) :
    treeLowerBound f Θ T x ≤ recourseExpectation f Θ x := by
  rw [treeLowerBound_def, recourseExpectation_eq_prodProbWeights]
  exact Optimization.partitionTreeLowerBound_le_expectation hm hT hΘ

/-- Partition-tree lower bound `\underline{w}(x; \mathcal{T}) \le \mathbb{E}[\Theta(\xi) \mid x]`
for any one-hot binary allocation `x`, path-distinct tree `T`, and convex `\Theta`. -/
theorem treeLowerBound_le_expectation {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ : (Fin n → ℝ) → ℝ}
    {T : Optimization.SupportPartitionTree n K} {x : Fin n → Fin (L + 1) → ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) (hx : IsOneHotBinary x)
    (hT : T.IsPathDistinct) (hΘ : ConvexOn ℝ (Optimization.supportBox n K) Θ) :
    treeLowerBound f Θ T x ≤ recourseExpectation f Θ x :=
  treeLowerBound_le_expectation_of_probWeights (isProbWeights_discreteMarginalProb hf hx) hT hΘ

/-- Specialization of the partition-tree lower bound to a recourse LP `P` that is primal feasible
across `Optimization.supportBox n K` and globally dual feasible. -/
theorem treeLowerBound_recourseVal_le_expectation {m n n₂ K L : ℕ} (P : RecourseLP m n n₂)
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ}
    {T : Optimization.SupportPartitionTree n K} {x : Fin n → Fin (L + 1) → ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) (hx : IsOneHotBinary x)
    (hT : T.IsPathDistinct) (hP : ∀ ξ ∈ Optimization.supportBox n K, ∃ y, P.IsFeasible ξ y)
    (hD : ∃ α β, P.IsDualFeasible α β) :
    treeLowerBound f P.recourseVal T x ≤ recourseExpectation f P.recourseVal x :=
  treeLowerBound_le_expectation hf hx hT
    (P.convexOn_recourseVal_of_dualFeasible (Optimization.convex_supportBox n K) hP hD)

/-- Root partition tree lower bound recovers the elementary mean-value objective
`\Theta(\bar{\xi}(x))`. -/
theorem treeLowerBound_rootTree_eq_mvp {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ : (Fin n → ℝ) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) :
    treeLowerBound f Θ (Optimization.rootTree n K) x = Θ (meanCapacityVec f x) := by
  rw [treeLowerBound_def, Optimization.rootTree_eq, Optimization.partitionTreeLowerBound_root,
    meanCapacityVec_def]

/-- Exactness of the full partition tree lower bound for valid marginal probability weights:
`\underline{w}(x; \mathcal{T}^F) = \mathbb{E}[\Theta(\xi) \mid x]`. -/
theorem treeLowerBound_fullTree_eq_expectation_of_probWeights {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} (Θ : (Fin n → ℝ) → ℝ)
    {x : Fin n → Fin (L + 1) → ℝ}
    (hm : ∀ i, Optimization.IsProbWeights (discreteMarginalProb f x i)) :
    treeLowerBound f Θ (Optimization.fullTree n K) x = recourseExpectation f Θ x := by
  rw [treeLowerBound_def, recourseExpectation_eq_prodProbWeights]
  exact Optimization.partitionTreeLowerBound_fullTree hm Θ

/-- Exactness of the full partition tree lower bound for any one-hot binary matrix `x`:
`\underline{w}(x; \mathcal{T}^F) = \mathbb{E}[\Theta(\xi) \mid x]`. -/
theorem treeLowerBound_fullTree_eq_expectation {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} (Θ : (Fin n → ℝ) → ℝ)
    {x : Fin n → Fin (L + 1) → ℝ} (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    (hx : IsOneHotBinary x) :
    treeLowerBound f Θ (Optimization.fullTree n K) x = recourseExpectation f Θ x :=
  treeLowerBound_fullTree_eq_expectation_of_probWeights Θ
    (isProbWeights_discreteMarginalProb hf hx)

/-- Exactness of the full partition tree upper bound:
`\overline{w}(x; \mathcal{T}^F) = \mathbb{E}[\tilde{\Theta}(\xi) \mid x]`. -/
theorem treeUpperBound_fullTree_eq_expectation {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} (Θtilde : (Fin n → ℝ) → ℝ)
    {x : Fin n → Fin (L + 1) → ℝ} (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    (hx : IsOneHotBinary x) :
    treeUpperBound f Θtilde (Optimization.fullTree n K) x = recourseExpectation f Θtilde x :=
  treeLowerBound_fullTree_eq_expectation Θtilde hf hx

/-- At the full binary partition tree `Optimization.fullTree n 1`, the lower and penalized upper
bounds both collapse to the exact expected recourse value `recourseExpectation f P.recourseVal x`.
-/
theorem treeLowerBound_fullTree_eq_penalized_fullTree {m n n₂ L : ℕ} (P : RecourseLP m n n₂)
    {M : Fin n → ℝ} {f : Fin n → Fin 2 → Fin (L + 1) → ℝ} {x : Fin n → Fin (L + 1) → ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) (hx : IsOneHotBinary x)
    (hu : ∀ i, 0 ≤ P.u i) (hP : ∀ ξ : Fin n → Fin 2, ∃ y, P.IsFeasible (fun i ↦ (ξ i : ℝ)) y)
    (hOpt : ∀ ξ : Fin n → Fin 2,
      ∃ α β, P.IsDualOptimal (fun i ↦ (ξ i : ℝ)) α β ∧ ∀ i, β i ≤ M i) :
    treeLowerBound f P.recourseVal (Optimization.fullTree n 1) x =
      treeUpperBound f (P.penalizedRecourseVal M) (Optimization.fullTree n 1) x := by
  rw [treeLowerBound_fullTree_eq_expectation P.recourseVal hf hx,
    treeUpperBound_fullTree_eq_expectation (P.penalizedRecourseVal M) hf hx,
    recourseExpectation_apply, recourseExpectation_apply]
  exact Finset.sum_congr rfl fun ξ _ ↦ by
    rw [P.penalizedRecourseVal_eq_recourseVal_on_binary ξ hu (hP ξ) (hOpt ξ)]

/-- Canonical full binary partition tree on three arcs (`n = 3, K = 1`). -/
def fig1FullTree : Optimization.SupportPartitionTree 3 1 := Optimization.fullTree 3 1

lemma fig1FullTree_def : fig1FullTree = Optimization.fullTree 3 1 := rfl

/-- `fig1FullTree` has pairwise distinct split coordinates along every root-to-leaf path. -/
theorem fig1FullTree_isPathDistinct : fig1FullTree.IsPathDistinct :=
  Optimization.isPathDistinct_fullTree 3 1

/-- `fig1FullTree` has `8` leaves corresponding to the `2^3` binary arc realizations. -/
theorem card_supportLeaf_fig1FullTree :
    Fintype.card (Optimization.SupportLeaf fig1FullTree) = 8 := by
  rw [fig1FullTree_def, Fintype.card_congr (Optimization.fullTreeLeafEquiv 3 1)]; simp

/-- At every leaf of `fig1FullTree`, all three arc coordinates are fixed. -/
theorem fig1FullTree_fixedCoords_eq_univ (l : Optimization.SupportLeaf fig1FullTree) :
    l.fixedCoords = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro j
  have hCast : ∀ {T₁ T₂ : Optimization.SupportPartitionTree 3 1} (h : T₁ = T₂)
      (l' : Optimization.SupportLeaf T₁),
      (Optimization.castLeaf h l').fixedCoords = l'.fixedCoords := fun h l' ↦ by subst h; rfl
  have hEq : fig1FullTree = Optimization.fullTreeSuffix 3 1 3 := rfl
  rw [← hCast hEq l]
  exact Optimization.fixedCoords_fullTreeSuffix 3 le_rfl (Optimization.castLeaf hEq l) j (by simp)

/-- Super-tree relation `IsSuperTree T T'` asserting that `T'` refines `T` (`T.Refines T'`). -/
def IsSuperTree {n K : ℕ} (T T' : Optimization.SupportPartitionTree n K) : Prop := T.Refines T'

lemma isSuperTree_def {n K : ℕ} (T T' : Optimization.SupportPartitionTree n K) :
    IsSuperTree T T' = T.Refines T' := rfl

@[simp, grind =] lemma isSuperTree_iff {n K : ℕ} {T T' : Optimization.SupportPartitionTree n K} :
    IsSuperTree T T' ↔ T.Refines T' := .rfl

/-- Reflexivity of `IsSuperTree`. -/
theorem IsSuperTree.refl {n K : ℕ} (T : Optimization.SupportPartitionTree n K) : IsSuperTree T T :=
  Optimization.SupportPartitionTree.Refines.refl T

/-- Transitivity of `IsSuperTree`. -/
theorem IsSuperTree.trans {n K : ℕ} {T₁ T₂ T₃ : Optimization.SupportPartitionTree n K}
    (h₁₂ : IsSuperTree T₁ T₂) (h₂₃ : IsSuperTree T₂ T₃) : IsSuperTree T₁ T₃ :=
  Optimization.SupportPartitionTree.Refines.trans h₁₂ h₂₃

/-- Splitting any leaf `l` of `T` along coordinate `i` produces a super tree `T.refineLeaf l i`.
-/
theorem isSuperTree_refineLeaf {n K : ℕ} (T : Optimization.SupportPartitionTree n K)
    (l : Optimization.SupportLeaf T) (i : Fin n) : IsSuperTree T (T.refineLeaf l i) :=
  T.refines_refineLeaf l i

/-- Illustrative partially refined binary partition tree on three arcs: splits on arc `0` at the
root, leaves branch `κ = 0` unsplit, and splits branch `κ = 1` on arc `1`. -/
def fig2PartialTree : Optimization.SupportPartitionTree 3 1 :=
  .branch 0 fun κ ↦ if κ = 1 then .branch 1 (fun _ ↦ .leaf) else .leaf

lemma fig2PartialTree_def :
    fig2PartialTree =
      .branch 0 fun κ ↦ if κ = 1 then .branch 1 (fun _ ↦ .leaf) else .leaf := rfl

/-- `fig2PartialTree` refines `Optimization.rootTree 3 1`. -/
theorem rootTree_refines_fig2PartialTree : (Optimization.rootTree 3 1).Refines fig2PartialTree := by
  rw [Optimization.rootTree_eq]; exact .leaf fig2PartialTree

/-- `fig2PartialTree` is a super tree of the single-coordinate split on arc `0`. -/
theorem branch0_refines_fig2PartialTree :
    IsSuperTree (.branch 0 (fun _ ↦ .leaf) : Optimization.SupportPartitionTree 3 1)
      fig2PartialTree := .branch 0 _ _ fun _ ↦ .leaf _

/-- `fig1FullTree` is a super tree of `fig2PartialTree`. -/
theorem fig2PartialTree_refines_fig1FullTree : fig2PartialTree.Refines fig1FullTree := by
  rw [fig1FullTree_def, Optimization.fullTree_def,
    Optimization.fullTreeSuffix_succ_eq (n := 3) (m := 2) le_rfl]
  refine .branch 0 _ _ fun κ ↦ ?_
  split_ifs
  · rw [Optimization.fullTreeSuffix_succ_eq (n := 3) (m := 1) (by omega)]
    exact .branch 1 _ _ fun _ ↦ .leaf _
  · exact .leaf _

/-- `fig2PartialTree` has pairwise distinct split coordinates along every root-to-leaf path. -/
theorem fig2PartialTree_isPathDistinct : fig2PartialTree.IsPathDistinct := by
  rw [fig2PartialTree, Optimization.SupportPartitionTree.isPathDistinct_branch]
  intro κ; split_ifs
  · rw [Optimization.SupportPartitionTree.pathDistinctFrom_branch]
    exact ⟨by decide, fun _ ↦ .leaf _⟩
  · exact .leaf _

/-- `fig2PartialTree` has `3` leaves, strictly fewer than the `8` leaves of `fig1FullTree`. -/
theorem card_supportLeaf_fig2PartialTree :
    Fintype.card (Optimization.SupportLeaf fig2PartialTree) = 3 := by
  have hLeaf : Fintype.card (Optimization.SupportLeaf
      (.leaf : Optimization.SupportPartitionTree 3 1)) = 1 := by
    rw [Fintype.card_eq_sum_ones, Optimization.sum_supportLeaf_leaf]
  have hB1 : Fintype.card (Optimization.SupportLeaf
      (.branch 1 (fun _ ↦ .leaf) : Optimization.SupportPartitionTree 3 1)) = 2 := by
    rw [Fintype.card_eq_sum_ones, Optimization.sum_supportLeaf_branch, Fin.sum_univ_two]
    simp [hLeaf]
  rw [fig2PartialTree, Fintype.card_eq_sum_ones, Optimization.sum_supportLeaf_branch,
    Fin.sum_univ_two]
  simp [hLeaf, hB1]

/-- Strict leaf-count reduction `Fintype.card (SupportLeaf fig2PartialTree) < 8`. -/
theorem card_supportLeaf_fig2PartialTree_lt :
    Fintype.card (Optimization.SupportLeaf fig2PartialTree) < 8 := by
  rw [card_supportLeaf_fig2PartialTree]; omega

/-- Monotonicity of the partition-tree lower bound under super-tree refinement for arbitrary
marginal probability weights `discreteMarginalProb f x`. -/
theorem treeLowerBound_mono_refine_of_probWeights {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ : (Fin n → ℝ) → ℝ}
    {T T' : Optimization.SupportPartitionTree n K} {x : Fin n → Fin (L + 1) → ℝ}
    (hm : ∀ i, Optimization.IsProbWeights (discreteMarginalProb f x i))
    (hT' : T'.IsPathDistinct) (hRef : IsSuperTree T T')
    (hΘ : ConvexOn ℝ (Optimization.supportBox n K) Θ) :
    treeLowerBound f Θ T x ≤ treeLowerBound f Θ T' x :=
  Optimization.partitionTreeLowerBound_mono_refines hm hT' hRef hΘ

/-- Refinement monotonicity `\underline{w}(x; \mathcal{T}) \le \underline{w}(x; \mathcal{T}')`
when `T'` is a super tree of `T`, `T'` is path-distinct, `x` is one-hot binary, and `\Theta` is
convex on `Optimization.supportBox n K`. -/
theorem treeLowerBound_mono_refine {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ : (Fin n → ℝ) → ℝ}
    {T T' : Optimization.SupportPartitionTree n K} {x : Fin n → Fin (L + 1) → ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    (hx : IsOneHotBinary x) (hT' : T'.IsPathDistinct) (hRef : IsSuperTree T T')
    (hΘ : ConvexOn ℝ (Optimization.supportBox n K) Θ) :
    treeLowerBound f Θ T x ≤ treeLowerBound f Θ T' x :=
  treeLowerBound_mono_refine_of_probWeights (isProbWeights_discreteMarginalProb hf hx) hT' hRef hΘ

/-- Specialization of refinement monotonicity to a second-stage recourse LP `P`. -/
theorem treeLowerBound_recourseVal_mono_refine {m n n₂ K L : ℕ} (P : RecourseLP m n n₂)
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ}
    {T T' : Optimization.SupportPartitionTree n K} {x : Fin n → Fin (L + 1) → ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    (hx : IsOneHotBinary x) (hT' : T'.IsPathDistinct) (hRef : IsSuperTree T T')
    (hP : ∀ ξ ∈ Optimization.supportBox n K, ∃ y, P.IsFeasible ξ y)
    (hD : ∃ α β, P.IsDualFeasible α β) :
    treeLowerBound f P.recourseVal T x ≤ treeLowerBound f P.recourseVal T' x :=
  treeLowerBound_mono_refine hf hx hT' hRef
    (P.convexOn_recourseVal_of_dualFeasible (Optimization.convex_supportBox n K) hP hD)

/-- Partition-tree upper bound `\mathbb{E}[\Theta(\xi) \mid x] \le \overline{w}(x; \mathcal{T})`
for any concave dominating function `\tilde{\Theta}` on `Optimization.supportBox n K`. -/
theorem expectation_le_treeUpperBound {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ Θtilde : (Fin n → ℝ) → ℝ}
    {T : Optimization.SupportPartitionTree n K} {x : Fin n → Fin (L + 1) → ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) (hx : IsOneHotBinary x)
    (hT : T.IsPathDistinct) (hΘtilde : ConcaveOn ℝ (Optimization.supportBox n K) Θtilde)
    (hDom : ∀ ξ : Fin n → Fin (K + 1), Θ (fun i ↦ (ξ i : ℝ)) ≤ Θtilde (fun i ↦ (ξ i : ℝ))) :
    recourseExpectation f Θ x ≤ treeUpperBound f Θtilde T x := by
  rw [recourseExpectation_eq_prodProbWeights, treeUpperBound_def]
  exact Optimization.expectation_le_partitionTreeUpperBound
    (isProbWeights_discreteMarginalProb hf hx) hT hΘtilde hDom

/-- Specialization of the partition-tree upper bound to the repaired binary penalized recourse LP
(`K = 1`). -/
theorem expectation_le_treeUpperBound_penalized {m n n₂ L : ℕ} (P : RecourseLP m n n₂)
    {M : Fin n → ℝ} {f : Fin n → Fin 2 → Fin (L + 1) → ℝ}
    {T : Optimization.SupportPartitionTree n 1} {x : Fin n → Fin (L + 1) → ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    (hx : IsOneHotBinary x) (hT : T.IsPathDistinct) (hu : ∀ i, 0 ≤ P.u i)
    (hP : ∀ ξ : Fin n → Fin 2, ∃ y, P.IsFeasible (fun i ↦ (ξ i : ℝ)) y)
    (hOpt : ∀ ξ : Fin n → Fin 2,
      ∃ α β, P.IsDualOptimal (fun i ↦ (ξ i : ℝ)) α β ∧ ∀ i, β i ≤ M i) :
    recourseExpectation f P.recourseVal x ≤ treeUpperBound f (P.penalizedRecourseVal M) T x := by
  obtain ⟨α, β, hO, hM⟩ := hOpt (fun _ ↦ 0)
  exact expectation_le_treeUpperBound hf hx hT
    (P.concaveOn_penalizedRecourseVal_of_dualFeasible ⟨α, β, hO.isDualFeasible, hM⟩) fun ξ ↦
      (P.penalizedRecourseVal_eq_recourseVal_on_binary ξ hu (hP ξ) (hOpt ξ)).symm.le

/-- Refinement antitonicity `\overline{w}(x; \mathcal{T}') \le \overline{w}(x; \mathcal{T})` for
a concave function `\tilde{\Theta}` on `Optimization.supportBox n K`. -/
theorem treeUpperBound_antitone_refine {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θtilde : (Fin n → ℝ) → ℝ}
    {T T' : Optimization.SupportPartitionTree n K} {x : Fin n → Fin (L + 1) → ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) (hx : IsOneHotBinary x)
    (hT' : T'.IsPathDistinct) (hRef : IsSuperTree T T')
    (hΘtilde : ConcaveOn ℝ (Optimization.supportBox n K) Θtilde) :
    treeUpperBound f Θtilde T' x ≤ treeUpperBound f Θtilde T x :=
  Optimization.partitionTreeUpperBound_antitone_refines
    (isProbWeights_discreteMarginalProb hf hx) hT' hRef hΘtilde

/-- Specialization of partition-tree upper-bound antitonicity to `P.penalizedRecourseVal M`. -/
theorem treeUpperBound_penalized_antitone_refine {m n n₂ L : ℕ} (P : RecourseLP m n n₂)
    {M : Fin n → ℝ} {f : Fin n → Fin 2 → Fin (L + 1) → ℝ}
    {T T' : Optimization.SupportPartitionTree n 1} {x : Fin n → Fin (L + 1) → ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    (hx : IsOneHotBinary x) (hT' : T'.IsPathDistinct) (hRef : IsSuperTree T T')
    (hD : ∃ α β, P.IsDualFeasible α β ∧ ∀ i, β i ≤ M i) :
    treeUpperBound f (P.penalizedRecourseVal M) T' x ≤
      treeUpperBound f (P.penalizedRecourseVal M) T x :=
  treeUpperBound_antitone_refine hf hx hT' hRef
    (P.concaveOn_penalizedRecourseVal_of_dualFeasible hD)

/-- Mean value lower-bound master problem value
`\underline{w}(\mathcal{T}) = \inf_{x \in X} (c(x) + \underline{w}(x; \mathcal{T}))`. -/
noncomputable def treeMasterLowerBound {n K L : ℕ} (X : Set (Fin n → Fin (L + 1) → ℝ))
    (c : (Fin n → Fin (L + 1) → ℝ) → ℝ) (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K) : ℝ :=
  sInf ((fun x ↦ c x + treeLowerBound f Θ T x) '' X)

lemma treeMasterLowerBound_def {n K L : ℕ} (X : Set (Fin n → Fin (L + 1) → ℝ))
    (c : (Fin n → Fin (L + 1) → ℝ) → ℝ) (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K) :
    treeMasterLowerBound X c f Θ T = sInf ((fun x ↦ c x + treeLowerBound f Θ T x) '' X) := rfl

@[simp, grind =] lemma treeMasterLowerBound_apply {n K L : ℕ}
    (X : Set (Fin n → Fin (L + 1) → ℝ)) (c : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) :
    treeMasterLowerBound X c f Θ T = sInf ((fun x ↦ c x + treeLowerBound f Θ T x) '' X) := rfl

/-- Any real-valued image of a subset `X` of one-hot binary matrices is finite and hence bounded
below. -/
theorem bddBelow_image_of_subset_isOneHotBinary {n L : ℕ} {X : Set (Fin n → Fin (L + 1) → ℝ)}
    (hX : ∀ x ∈ X, IsOneHotBinary x) (g : (Fin n → Fin (L + 1) → ℝ) → ℝ) : BddBelow (g '' X) := by
  have : Finite {x : Fin n → Fin (L + 1) → ℝ // IsOneHotBinary x} := finite_isOneHotBinary n L
  have hSub : X ⊆ Subtype.val '' (Set.univ :
      Set {x : Fin n → Fin (L + 1) → ℝ // IsOneHotBinary x}) :=
    fun x hx ↦ ⟨⟨x, hX x hx⟩, Set.mem_univ _, rfl⟩
  exact ((Set.finite_univ.image Subtype.val |>.subset hSub).image g).bddBelow

/-- Master lower-bound monotonicity under super-tree refinement for general feasible sets `X`
carrying bounded-below master objectives. -/
theorem treeMasterLowerBound_mono_refine_of_bddBelow {n K L : ℕ}
    {X : Set (Fin n → Fin (L + 1) → ℝ)} (c : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ : (Fin n → ℝ) → ℝ}
    {T T' : Optimization.SupportPartitionTree n K} (hNe : X.Nonempty)
    (hBdd : BddBelow ((fun x ↦ c x + treeLowerBound f Θ T x) '' X))
    (hm : ∀ x ∈ X, ∀ i, Optimization.IsProbWeights (discreteMarginalProb f x i))
    (hT' : T'.IsPathDistinct) (hRef : IsSuperTree T T')
    (hΘ : ConvexOn ℝ (Optimization.supportBox n K) Θ) :
    treeMasterLowerBound X c f Θ T ≤ treeMasterLowerBound X c f Θ T' := by
  rw [treeMasterLowerBound_apply, treeMasterLowerBound_apply]
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (csInf_le hBdd ⟨x, hx, rfl⟩).trans
    (add_le_add_right (treeLowerBound_mono_refine_of_probWeights (hm x hx) hT' hRef hΘ) (c x))

/-- Master lower-bound monotonicity `\underline{w}(\mathcal{T}) \le \underline{w}(\mathcal{T}')`
for nonempty one-hot binary feasible sets `X`, with `BddBelow` inferred automatically from
finiteness of `IsOneHotBinary`. -/
theorem treeMasterLowerBound_mono_refine {n K L : ℕ}
    {X : Set (Fin n → Fin (L + 1) → ℝ)} (c : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ : (Fin n → ℝ) → ℝ}
    {T T' : Optimization.SupportPartitionTree n K} (hNe : X.Nonempty)
    (hX : ∀ x ∈ X, IsOneHotBinary x) (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    (hT' : T'.IsPathDistinct) (hRef : IsSuperTree T T')
    (hΘ : ConvexOn ℝ (Optimization.supportBox n K) Θ) :
    treeMasterLowerBound X c f Θ T ≤ treeMasterLowerBound X c f Θ T' :=
  treeMasterLowerBound_mono_refine_of_bddBelow c hNe (bddBelow_image_of_subset_isOneHotBinary hX _)
    (fun x hx ↦ isProbWeights_discreteMarginalProb hf (hX x hx)) hT' hRef hΘ

/-- Master lower bound is dominated by the full-tree master value for any path-distinct tree `T`
and bounded-below master objective. -/
theorem treeMasterLowerBound_le_fullTree_of_bddBelow {n K L : ℕ}
    {X : Set (Fin n → Fin (L + 1) → ℝ)} (c : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ : (Fin n → ℝ) → ℝ}
    {T : Optimization.SupportPartitionTree n K} (hNe : X.Nonempty)
    (hBdd : BddBelow ((fun x ↦ c x + treeLowerBound f Θ T x) '' X))
    (hm : ∀ x ∈ X, ∀ i, Optimization.IsProbWeights (discreteMarginalProb f x i))
    (hT : T.IsPathDistinct) (hΘ : ConvexOn ℝ (Optimization.supportBox n K) Θ) :
    treeMasterLowerBound X c f Θ T ≤ treeMasterLowerBound X c f Θ (Optimization.fullTree n K) := by
  rw [treeMasterLowerBound_apply, treeMasterLowerBound_apply]
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  refine (csInf_le hBdd ⟨x, hx, rfl⟩).trans (add_le_add_right ?_ (c x))
  rw [treeLowerBound_fullTree_eq_expectation_of_probWeights Θ (hm x hx)]
  exact treeLowerBound_le_expectation_of_probWeights (hm x hx) hT hΘ

/-- Master lower bound `\underline{w}(\mathcal{T}) \le \underline{w}(\mathcal{T}^F)` for any
nonempty one-hot binary feasible region `X` and path-distinct partition tree `T`. -/
theorem treeMasterLowerBound_le_fullTree {n K L : ℕ}
    {X : Set (Fin n → Fin (L + 1) → ℝ)} (c : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ : (Fin n → ℝ) → ℝ}
    {T : Optimization.SupportPartitionTree n K} (hNe : X.Nonempty)
    (hX : ∀ x ∈ X, IsOneHotBinary x) (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    (hT : T.IsPathDistinct) (hΘ : ConvexOn ℝ (Optimization.supportBox n K) Θ) :
    treeMasterLowerBound X c f Θ T ≤ treeMasterLowerBound X c f Θ (Optimization.fullTree n K) :=
  treeMasterLowerBound_le_fullTree_of_bddBelow c hNe (bddBelow_image_of_subset_isOneHotBinary hX _)
    (fun x hx ↦ isProbWeights_discreteMarginalProb hf (hX x hx)) hT hΘ

/-- Exact equality `\underline{w}(\mathcal{T}^F) = z^*` between the full-tree master lower bound
and the true first-stage optimal value `firstStageOptVal` over any one-hot binary set `X`. -/
theorem treeMasterLowerBound_fullTree_eq_firstStageOptVal {n K L : ℕ}
    (X : Set (Fin n → Fin (L + 1) → ℝ)) (c : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ : (Fin n → ℝ) → ℝ)
    (hX : ∀ x ∈ X, IsOneHotBinary x) (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) :
    treeMasterLowerBound X c f Θ (Optimization.fullTree n K) =
      firstStageOptVal X c (fun i κ x' ↦ discreteMarginalProb f x' i κ) Θ := by
  have hImg : (fun x ↦ c x + treeLowerBound f Θ (Optimization.fullTree n K) x) '' X =
      firstStageObj c (fun i κ x' ↦ discreteMarginalProb f x' i κ) Θ '' X := by
    ext v; simp only [Set.mem_image]
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩
    · rw [treeLowerBound_fullTree_eq_expectation Θ hf (hX x hx),
        add_recourseExpectation_eq_firstStageObj]
    · rw [← add_recourseExpectation_eq_firstStageObj,
        treeLowerBound_fullTree_eq_expectation Θ hf (hX x hx)]
  rw [treeMasterLowerBound_apply, firstStageOptVal_apply, hImg]

/-- Exact equality `\underline{w}(\mathcal{T}^F) = z^*` with the deterministic-equivalent
multilinear program optimal value `multiProgramOptVal X c f P`. -/
theorem treeMasterLowerBound_fullTree_eq_multiProgramOptVal {m n n₂ K L : ℕ}
    (X : Set (Fin n → Fin (L + 1) → ℝ)) (c : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (P : RecourseLP m n n₂)
    (hX : ∀ x ∈ X, IsOneHotBinary x) (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    (hP : ∀ ξ : Fin n → Fin (K + 1), ∃ y₀, P.IsFeasible (fun i ↦ (ξ i : ℝ)) y₀)
    (hD : ∃ α β, P.IsDualFeasible α β) :
    treeMasterLowerBound X c f P.recourseVal (Optimization.fullTree n K) =
      multiProgramOptVal X c f P := by
  have hm : ∀ x ∈ X, ∀ i κ, 0 ≤ discreteMarginalProb f x i κ :=
    fun x hx i κ ↦ (isProbWeights_discreteMarginalProb hf (hX x hx) i).nonneg κ
  rw [treeMasterLowerBound_fullTree_eq_firstStageOptVal X c f P.recourseVal hX hf,
    multiProgramOptVal_eq_firstStageOptVal c f P hm hP hD]

end PartitionTreeBounds

/-! ### 3. Non-degenerate intended-domain witnesses -/

section Witnesses

private noncomputable def witnessLP (b₀ : ℝ) : RecourseLP 1 2 3 where
  hn := by decide
  q := ![0, 1, 3]
  W := Matrix.of fun _ _ ↦ 1
  b := fun _ ↦ b₀
  u := fun _ ↦ 1

private lemma witnessLP_isFeasible_iff (b₀ : ℝ) (ξ : Fin 2 → ℝ) (y : Fin 3 → ℝ) :
    (witnessLP b₀).IsFeasible ξ y ↔
      y 0 + y 1 + y 2 = b₀ ∧ y 0 ≤ ξ 0 ∧ y 1 ≤ ξ 1 ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 := by
  rw [RecourseLP.isFeasible_iff]
  refine ⟨fun ⟨hW, hCap, hy0⟩ ↦ ⟨?_, ?_, ?_, hy0 0, hy0 1, hy0 2⟩,
      fun ⟨hsum, h0, h1, hy0, hy1, hy2⟩ ↦ ⟨funext fun r ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · simpa [witnessLP, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using congrFun hW 0
  · simpa [witnessLP] using hCap 0
  · simpa [witnessLP] using hCap 1
  · fin_cases r
    simp only [witnessLP, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three, one_mul]
    linarith
  · fin_cases i <;> simpa [witnessLP]
  · fin_cases j <;> assumption

private lemma witnessLP_isPenalizedFeasible_iff (b₀ : ℝ) (y : Fin 3 → ℝ) :
    (witnessLP b₀).IsPenalizedFeasible y ↔
      y 0 + y 1 + y 2 = b₀ ∧ y 0 ≤ 1 ∧ y 1 ≤ 1 ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 := by
  rw [RecourseLP.isPenalizedFeasible_iff]
  refine ⟨fun ⟨hW, hCap, hy0⟩ ↦ ⟨?_, ?_, ?_, hy0 0, hy0 1, hy0 2⟩,
      fun ⟨hsum, h0, h1, hy0, hy1, hy2⟩ ↦ ⟨funext fun r ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · simpa [witnessLP, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using congrFun hW 0
  · simpa [witnessLP] using hCap 0
  · simpa [witnessLP] using hCap 1
  · fin_cases r
    simp only [witnessLP, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three, one_mul]
    linarith
  · fin_cases i <;> simpa [witnessLP]
  · fin_cases j <;> assumption

private lemma witnessLP_isDualFeasible (b₀ α₀ β₀ β₁ : ℝ)
    (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁) (h0 : α₀ - β₀ ≤ 0) (h1 : α₀ - β₁ ≤ 1) (h2 : α₀ ≤ 3) :
    (witnessLP b₀).IsDualFeasible (fun _ ↦ α₀) ![β₀, β₁] :=
  ⟨fun i ↦ by fin_cases i <;> assumption,
    fun j ↦ by fin_cases j <;> simp [witnessLP, Matrix.mulVec, dotProduct] <;> linarith⟩

private lemma witnessLP_recourseVal_eq {b₀ val : ℝ} {ξ : Fin 2 → ℝ} {y : Fin 3 → ℝ}
    {α₀ β₀ β₁ : ℝ} (hP : (witnessLP b₀).IsFeasible ξ y)
    (hD : (witnessLP b₀).IsDualFeasible (fun _ ↦ α₀) ![β₀, β₁])
    (hq : (witnessLP b₀).q ⬝ᵥ y = val)
    (hd : (witnessLP b₀).dualObj ξ (fun _ ↦ α₀) ![β₀, β₁] = val) :
    (witnessLP b₀).recourseVal ξ = val :=
  le_antisymm
    (hq ▸ (witnessLP b₀).recourseVal_le ((witnessLP b₀).bddBelow_of_dualFeasible ⟨_, _, hD⟩ ξ) hP)
    (hd ▸ (witnessLP b₀).le_recourseVal ⟨y, hP⟩ fun _ hy' ↦
      (witnessLP b₀).weak_duality_recourse hy' hD)

private lemma witnessLP_penalizedObj_eq {b₀ : ℝ} (ξ : Fin 2 → ℝ) (y : Fin 3 → ℝ) :
    (witnessLP b₀).q ⬝ᵥ y +
        ∑ i : Fin 2, (![3, 2] : Fin 2 → ℝ) i * (1 - ξ i) * y (Fin.castLE (witnessLP b₀).hn i) =
      3 * (1 - ξ 0) * y 0 + (1 + 2 * (1 - ξ 1)) * y 1 + 3 * y 2 := by
  have hc0 : Fin.castLE (witnessLP b₀).hn 0 = (0 : Fin 3) := rfl
  have hc1 : Fin.castLE (witnessLP b₀).hn 1 = (1 : Fin 3) := rfl
  simp only [witnessLP, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, hc0, hc1,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul]
  ring

private lemma witnessLP_penalized_eval {b₀ ξ₀ ξ₁ val : ℝ} (y₀ y₁ y₂ : ℝ)
    (hξ0 : 0 ≤ ξ₀ ∧ ξ₀ ≤ 1) (hξ1 : 0 ≤ ξ₁ ∧ ξ₁ ≤ 1)
    (hD32 : (witnessLP b₀).IsDualFeasible (fun _ ↦ 3) ![3, 2])
    (hy : y₀ + y₁ + y₂ = b₀ ∧ y₀ ≤ 1 ∧ y₁ ≤ 1 ∧ 0 ≤ y₀ ∧ 0 ≤ y₁ ∧ 0 ≤ y₂)
    (hAtt : 3 * (1 - ξ₀) * y₀ + (1 + 2 * (1 - ξ₁)) * y₁ + 3 * y₂ = val)
    (hMin : ∀ z₀ z₁ z₂ : ℝ, z₀ + z₁ + z₂ = b₀ → z₀ ≤ 1 → z₁ ≤ 1 →
      0 ≤ z₀ → 0 ≤ z₁ → 0 ≤ z₂ →
      val ≤ 3 * (1 - ξ₀) * z₀ + (1 + 2 * (1 - ξ₁)) * z₁ + 3 * z₂) :
    (witnessLP b₀).penalizedRecourseVal ![3, 2] ![ξ₀, ξ₁] = val := by
  have hDM : ∃ α β, (witnessLP b₀).IsDualFeasible α β ∧ ∀ i, β i ≤ (![3, 2] : Fin 2 → ℝ) i :=
    ⟨fun _ ↦ 3, ![3, 2], hD32, fun i ↦ by fin_cases i <;> norm_num⟩
  have hξ : ![ξ₀, ξ₁] ∈ Optimization.supportBox 2 1 := fun i ↦ by fin_cases i <;> simpa using ‹_›
  have hBdd := (witnessLP b₀).penalizedRecourseVal_bddBelow_of_dualFeasible hξ hDM
  have hyP : (witnessLP b₀).IsPenalizedFeasible ![y₀, y₁, y₂] :=
    (witnessLP_isPenalizedFeasible_iff b₀ ![y₀, y₁, y₂]).mpr (by simpa)
  rw [RecourseLP.penalizedRecourseVal_apply]
  refine le_antisymm ?_ (le_csInf ⟨_, ![y₀, y₁, y₂], hyP, rfl⟩ ?_)
  · have hEq : (witnessLP b₀).q ⬝ᵥ ![y₀, y₁, y₂] + ∑ i : Fin 2,
        (![3, 2] : Fin 2 → ℝ) i * (1 - ![ξ₀, ξ₁] i) *
          ![y₀, y₁, y₂] (Fin.castLE (witnessLP b₀).hn i) = val := by
      rw [witnessLP_penalizedObj_eq]; simpa using hAtt
    rw [← hEq]
    exact csInf_le hBdd ⟨![y₀, y₁, y₂], hyP, rfl⟩
  · rintro _ ⟨y', hy', rfl⟩
    dsimp only
    rw [witnessLP_penalizedObj_eq]
    obtain ⟨hs, h0, h1, hy0, hy1, hy2⟩ := (witnessLP_isPenalizedFeasible_iff b₀ y').mp hy'
    simpa using hMin (y' 0) (y' 1) (y' 2) hs h0 h1 hy0 hy1 hy2

private noncomputable def witnessF : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun _ κ l ↦ if l = 0 then (1 / 2 : ℝ) else if κ = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)

private lemma witnessF_probWeights :
    ∀ i l : Fin 2, Optimization.IsProbWeights (fun κ ↦ witnessF i κ l) := fun i l ↦
  ⟨fun κ ↦ by fin_cases l <;> fin_cases κ <;> norm_num [witnessF],
    by fin_cases l <;> rw [Fin.sum_univ_two] <;> norm_num [witnessF]⟩

private lemma witness_discreteMarginalProb_x0 :
    discreteMarginalProb witnessF ((oneHotEquiv 2 1).symm ![0, 0]).1 = fun _ _ ↦ (1 / 2 : ℝ) := by
  ext i κ
  rw [discreteMarginalProb_eq_of_isOneHot witnessF ((oneHotEquiv 2 1).symm ![0, 0]).2 i κ,
    (oneHotEquiv 2 1).apply_symm_apply]
  fin_cases i <;> simp [witnessF]

private lemma witness_discreteMarginalProb_x1 :
    discreteMarginalProb witnessF ((oneHotEquiv 2 1).symm ![0, 1]).1 =
      fun i κ ↦ if i = 0 then (1 / 2 : ℝ) else if κ = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ) := by
  ext i κ
  rw [discreteMarginalProb_eq_of_isOneHot witnessF ((oneHotEquiv 2 1).symm ![0, 1]).2 i κ,
    (oneHotEquiv 2 1).apply_symm_apply]
  fin_cases i <;> fin_cases κ <;> norm_num [witnessF]

private lemma witness_treeLB_branch1 (Θ : (Fin 2 → ℝ) → ℝ) (x₀ : Fin 2 → Fin 2 → ℝ)
    (hm : discreteMarginalProb witnessF x₀ = fun _ _ ↦ (1 / 2 : ℝ)) :
    treeLowerBound witnessF Θ (.branch 1 (fun _ ↦ .leaf)) x₀ =
      (1 / 2 : ℝ) * (Θ ![1 / 2, 0] + Θ ![1 / 2, 1]) := by
  rw [treeLowerBound_def, Optimization.partitionTreeLowerBound_branch, hm, Fin.sum_univ_two]
  have hLeaf : ∀ κ : Fin 2,
      ∑ l : Optimization.SupportLeaf .leaf,
          Optimization.leafProb (fun _ _ ↦ (1 / 2 : ℝ)) .leaf l *
            Θ (Function.update (Optimization.leafCondExp (fun _ _ ↦ (1 / 2 : ℝ)) .leaf l) 1
              (κ : ℝ)) = Θ ![1 / 2, (κ : ℝ)] := fun κ ↦ by
    rw [Optimization.sum_supportLeaf_leaf, Optimization.leafProb_leaf, one_mul,
      Optimization.leafCondExp_leaf]
    have hExp : Optimization.prodExpectation (fun (_ : Fin 2) (_ : Fin 2) ↦ (1 / 2 : ℝ)) =
        fun _ ↦ 1 / 2 := by
      ext j; rw [Optimization.prodExpectation_apply, Fin.sum_univ_two]; norm_num
    rw [hExp]; congr 1; ext j; fin_cases j <;> simp [Function.update]
  rw [hLeaf 0, hLeaf 1]; norm_num; ring

private lemma witnessLP_binary_dualOptimal {b₀ : ℝ} (hb1 : 1 ≤ b₀) (hb2 : b₀ ≤ 2) :
    (∀ ξ ∈ Optimization.supportBox 2 1, ∃ y, (witnessLP b₀).IsFeasible ξ y) ∧
    (witnessLP b₀).IsDualFeasible (fun _ ↦ 3) ![3, 2] ∧
    (witnessLP b₀).IsDualFeasible (fun _ ↦ 1) ![1, 0] ∧
    (∀ ξ : Fin 2 → Fin 2, ∃ α β, (witnessLP b₀).IsDualOptimal (fun i ↦ (ξ i : ℝ)) α β ∧
      ∀ i, β i ≤ (![3, 2] : Fin 2 → ℝ) i) ∧
    (witnessLP b₀).recourseVal ![0, 0] = 3 * b₀ ∧
    (witnessLP b₀).recourseVal ![0, 1] = 3 * b₀ - 2 ∧
    (witnessLP b₀).recourseVal ![1, 0] = 3 * b₀ - 3 ∧
    (witnessLP b₀).recourseVal ![1, 1] = b₀ - 1 := by
  have hD32 := witnessLP_isDualFeasible b₀ 3 3 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hD11 := witnessLP_isDualFeasible b₀ 1 1 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hP : ∀ ξ ∈ Optimization.supportBox 2 1, ∃ y, (witnessLP b₀).IsFeasible ξ y := fun ξ hξ ↦
    ⟨![0, 0, b₀], (witnessLP_isFeasible_iff b₀ ξ _).mpr
      ⟨by simp, (hξ 0).1, (hξ 1).1, le_rfl, le_rfl, by simp; linarith⟩⟩
  have hF00 : (witnessLP b₀).IsFeasible ![0, 0] ![0, 0, b₀] :=
    (witnessLP_isFeasible_iff b₀ _ _).mpr
      ⟨by simp, le_rfl, le_rfl, le_rfl, le_rfl, by simp; linarith⟩
  have hF01 : (witnessLP b₀).IsFeasible ![0, 1] ![0, 1, b₀ - 1] :=
    (witnessLP_isFeasible_iff b₀ _ _).mpr
      ⟨by simp, le_rfl, le_rfl, le_rfl, zero_le_one, by simp; linarith⟩
  have hF10 : (witnessLP b₀).IsFeasible ![1, 0] ![1, 0, b₀ - 1] :=
    (witnessLP_isFeasible_iff b₀ _ _).mpr
      ⟨by simp, le_rfl, le_rfl, zero_le_one, le_rfl, by simp; linarith⟩
  have hF11 : (witnessLP b₀).IsFeasible ![1, 1] ![1, b₀ - 1, 0] :=
    (witnessLP_isFeasible_iff b₀ _ _).mpr
      ⟨by simp, le_rfl, by simp; linarith, zero_le_one, by simp; linarith, le_rfl⟩
  have hOpt : ∀ ξ : Fin 2 → Fin 2, ∃ α β, (witnessLP b₀).IsDualOptimal (fun i ↦ (ξ i : ℝ)) α β ∧
      ∀ i, β i ≤ (![3, 2] : Fin 2 → ℝ) i := by
    intro ξ
    have hSub : ∀ (ξR : Fin 2 → ℝ) (α₀ β₀ β₁ : ℝ) (y : Fin 3 → ℝ),
        (fun i ↦ (ξ i : ℝ)) = ξR → (witnessLP b₀).IsFeasible ξR y →
        (witnessLP b₀).IsDualFeasible (fun _ ↦ α₀) ![β₀, β₁] →
        (witnessLP b₀).q ⬝ᵥ y = (witnessLP b₀).dualObj ξR (fun _ ↦ α₀) ![β₀, β₁] →
        β₀ ≤ 3 → β₁ ≤ 2 → ∃ α β, (witnessLP b₀).IsDualOptimal (fun i ↦ (ξ i : ℝ)) α β ∧
          ∀ i, β i ≤ (![3, 2] : Fin 2 → ℝ) i := by
      rintro ξR α₀ β₀ β₁ y rfl hy hD hEq hβ₀ hβ₁
      exact ⟨fun _ ↦ α₀, ![β₀, β₁], ⟨hD, fun α' β' hD' ↦ hEq ▸
        (witnessLP b₀).weak_duality_recourse hy hD'⟩, fun i ↦ by fin_cases i <;> simpa⟩
    generalize h0 : ξ 0 = κ₀; generalize h1 : ξ 1 = κ₁
    fin_cases κ₀ <;> fin_cases κ₁
    · refine hSub ![0, 0] 3 3 2 ![0, 0, b₀] (by ext i; fin_cases i <;> simp [h0, h1]) hF00 hD32
        (by simp [witnessLP, RecourseLP.dualObj_apply, dotProduct, Fin.sum_univ_three]; ring)
        (by norm_num) (by norm_num)
    · refine hSub ![0, 1] 3 3 2 ![0, 1, b₀ - 1] (by ext i; fin_cases i <;> simp [h0, h1]) hF01
        hD32 (by simp [witnessLP, RecourseLP.dualObj_apply, dotProduct, Fin.sum_univ_three]; ring)
        (by norm_num) (by norm_num)
    · refine hSub ![1, 0] 3 3 2 ![1, 0, b₀ - 1] (by ext i; fin_cases i <;> simp [h0, h1]) hF10
        hD32 (by simp [witnessLP, RecourseLP.dualObj_apply, dotProduct, Fin.sum_univ_three]; ring)
        (by norm_num) (by norm_num)
    · refine hSub ![1, 1] 1 1 0 ![1, b₀ - 1, 0] (by ext i; fin_cases i <;> simp [h0, h1]) hF11
        hD11 (by simp [witnessLP, RecourseLP.dualObj_apply, dotProduct, Fin.sum_univ_three])
        (by norm_num) (by norm_num)
  exact ⟨hP, hD32, hD11, hOpt,
    witnessLP_recourseVal_eq hF00 hD32 (by simp [witnessLP, dotProduct, Fin.sum_univ_three])
      (by simp [witnessLP, RecourseLP.dualObj_apply, dotProduct]; ring),
    witnessLP_recourseVal_eq hF01 hD32 (by simp [witnessLP, dotProduct, Fin.sum_univ_three]; ring)
      (by simp [witnessLP, RecourseLP.dualObj_apply, dotProduct]; ring),
    witnessLP_recourseVal_eq hF10 hD32 (by simp [witnessLP, dotProduct, Fin.sum_univ_three]; ring)
      (by simp [witnessLP, RecourseLP.dualObj_apply, dotProduct]; ring),
    witnessLP_recourseVal_eq hF11 hD11 (by simp [witnessLP, dotProduct, Fin.sum_univ_three])
      (by simp [witnessLP, RecourseLP.dualObj_apply, dotProduct])⟩

private lemma witnessLP_binary_sum (g : (Fin 2 → Fin 2) → ℝ)
    (f2 : Fin 2 → Fin 2 → ℝ) (hf2 : ∀ ξ, g ξ = f2 (ξ 0) (ξ 1)) :
    ∑ ξ : Fin 2 → Fin 2, g ξ = f2 0 0 + f2 0 1 + (f2 1 0 + f2 1 1) := by
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun ξ ↦ (ξ 0, ξ 1), invFun := fun q i ↦ if i = 0 then q.1 else q.2
      left_inv := fun ξ ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun q ↦ by ext <;> rfl }
  rw [Fintype.sum_equiv e _ (fun q ↦ f2 q.1 q.2) (fun ξ ↦ hf2 ξ), Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]

private lemma witnessLP_fullLB_x0 {b₀ : ℝ} (hb1 : 1 ≤ b₀) (hb2 : b₀ ≤ 2) :
    treeLowerBound witnessF (witnessLP b₀).recourseVal (Optimization.fullTree 2 1)
      ((oneHotEquiv 2 1).symm ![0, 0]).1 = (10 * b₀ - 6) / 4 := by
  have hx₀ := ((oneHotEquiv 2 1).symm ![0, 0]).2
  have hm0 := witness_discreteMarginalProb_x0
  obtain ⟨_, _, _, _, h00, h01, h10, h11⟩ := witnessLP_binary_dualOptimal hb1 hb2
  rw [treeLowerBound_fullTree_eq_expectation (witnessLP b₀).recourseVal witnessF_probWeights hx₀,
    recourseExpectation_apply]
  have hSum : ∀ ξ : Fin 2 → Fin 2,
      discreteProdLaw witnessF ((oneHotEquiv 2 1).symm ![0, 0]).1 ξ = 1 / 4 := fun ξ ↦ by
    rw [discreteProdLaw_apply, hm0, Fin.prod_univ_two]; norm_num
  simp only [hSum, ← Finset.mul_sum]
  rw [witnessLP_binary_sum _ (fun a b ↦ (witnessLP b₀).recourseVal ![(a : ℝ), (b : ℝ)])
    (fun ξ ↦ by congr 1; ext i; fin_cases i <;> rfl)]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, Nat.one_mod, Nat.cast_one]
  rw [h00, h01, h10, h11]; ring

/-- Non-degenerate intended-domain witness on the `n = 2, K = 1, L = 1` recourse LP from
`Formulation.lean` (`b = ![1]`), instantiating `treeLowerBound`, `treeUpperBound`,
`penalizedRecourseVal`, and `treeMasterLowerBound` across root, single-coordinate, and full
partition trees (`1 / 2 < 1 < 5 / 4 < 3 / 2`) alongside the master lower-bound gap
`1 / 2 < 1 = firstStageOptVal`. -/
theorem exists_recourseLP_bounds_and_tree_witness :
    ∃ (P : RecourseLP 1 2 3) (M : Fin 2 → ℝ) (f : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (X : Set (Fin 2 → Fin 2 → ℝ)) (c : (Fin 2 → Fin 2 → ℝ) → ℝ)
      (x₀ : Fin 2 → Fin 2 → ℝ) (Tpart : Optimization.SupportPartitionTree 2 1),
      P.W = Matrix.of (fun _ _ ↦ 1) ∧ P.b = (fun _ ↦ 1) ∧ P.q = ![0, 1, 3] ∧
      P.u = (fun _ ↦ 1) ∧ (∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) ∧
      (∀ x ∈ X, IsOneHotBinary x) ∧ X.Nonempty ∧ x₀ ∈ X ∧
      (∀ ξ ∈ Optimization.supportBox 2 1, ∃ y, P.IsFeasible ξ y) ∧
      (∀ ξ : Fin 2 → Fin 2,
        ∃ α β, P.IsDualOptimal (fun i ↦ (ξ i : ℝ)) α β ∧ ∀ i, β i ≤ M i) ∧
      ConcaveOn ℝ (Optimization.supportBox 2 1) (P.penalizedRecourseVal M) ∧
      treeLowerBound f P.recourseVal (Optimization.rootTree 2 1) x₀ = 1 / 2 ∧
      treeLowerBound f P.recourseVal (Optimization.fullTree 2 1) x₀ = 1 ∧
      treeUpperBound f (P.penalizedRecourseVal M) (Optimization.fullTree 2 1) x₀ = 1 ∧
      treeUpperBound f (P.penalizedRecourseVal M) Tpart x₀ = 5 / 4 ∧
      treeUpperBound f (P.penalizedRecourseVal M) (Optimization.rootTree 2 1) x₀ = 3 / 2 ∧
      treeMasterLowerBound X c f P.recourseVal (Optimization.rootTree 2 1) = 1 / 2 ∧
      treeMasterLowerBound X c f P.recourseVal (Optimization.fullTree 2 1) = 1 ∧
      treeMasterLowerBound X c f P.recourseVal (Optimization.fullTree 2 1) =
        firstStageOptVal X c (fun i κ x' ↦ discreteMarginalProb f x' i κ) P.recourseVal := by
  let P : RecourseLP 1 2 3 := witnessLP 1; let M : Fin 2 → ℝ := ![3, 2]
  let x₀ : Fin 2 → Fin 2 → ℝ := ((oneHotEquiv 2 1).symm ![0, 0]).1
  let x₁ : Fin 2 → Fin 2 → ℝ := ((oneHotEquiv 2 1).symm ![0, 1]).1
  let X : Set (Fin 2 → Fin 2 → ℝ) := {x₀, x₁}
  let c : (Fin 2 → Fin 2 → ℝ) → ℝ := fun x ↦ (x 0 1 + x 1 1) / 4
  let Tpart : Optimization.SupportPartitionTree 2 1 := .branch 1 (fun _ ↦ .leaf)
  have hx₀ := ((oneHotEquiv 2 1).symm ![0, 0]).2
  have hx₁ := ((oneHotEquiv 2 1).symm ![0, 1]).2
  have hX : ∀ x ∈ X, IsOneHotBinary x := fun x hx ↦ by rcases hx with rfl | rfl <;> assumption
  obtain ⟨hP, hD32, hD11, hOpt, h00, h01, h10, h11⟩ :=
    witnessLP_binary_dualOptimal (b₀ := 1) le_rfl (by norm_num)
  have hm0 := witness_discreteMarginalProb_x0; have hm1 := witness_discreteMarginalProb_x1
  have hMean0 : meanCapacityVec witnessF x₀ = ![1 / 2, 1 / 2] := by
    ext i; rw [meanCapacityVec_apply, hm0, Fin.sum_univ_two]; fin_cases i <;> norm_num
  have hMean1 : meanCapacityVec witnessF x₁ = ![1 / 2, 3 / 4] := by
    ext i; rw [meanCapacityVec_apply, hm1, Fin.sum_univ_two]; fin_cases i <;> norm_num
  have hRecHalf : P.recourseVal ![1 / 2, 1 / 2] = 1 / 2 :=
    witnessLP_recourseVal_eq ((witnessLP_isFeasible_iff 1 _ ![1 / 2, 1 / 2, 0]).mpr (by norm_num))
      hD11 (by simp [witnessLP, dotProduct, Fin.sum_univ_three])
      (by simp [witnessLP, RecourseLP.dualObj_apply, dotProduct]; norm_num)
  have hRec134 : P.recourseVal ![1 / 2, 3 / 4] = 1 / 2 :=
    witnessLP_recourseVal_eq ((witnessLP_isFeasible_iff 1 _ ![1 / 2, 1 / 2, 0]).mpr (by norm_num))
      hD11 (by simp [witnessLP, dotProduct, Fin.sum_univ_three])
      (by simp [witnessLP, RecourseLP.dualObj_apply, dotProduct]; norm_num)
  have hRootLB : treeLowerBound witnessF P.recourseVal (Optimization.rootTree 2 1) x₀ = 1 / 2 := by
    rw [treeLowerBound_rootTree_eq_mvp, hMean0, hRecHalf]
  have hFullLB : treeLowerBound witnessF P.recourseVal (Optimization.fullTree 2 1) x₀ = 1 := by
    rw [show treeLowerBound witnessF P.recourseVal (Optimization.fullTree 2 1) x₀ =
        (10 * 1 - 6) / 4 from witnessLP_fullLB_x0 le_rfl (by norm_num)]; norm_num
  have hPenHalf : P.penalizedRecourseVal M ![1 / 2, 1 / 2] = 3 / 2 :=
    witnessLP_penalized_eval 1 0 0 (by norm_num) (by norm_num) hD32 (by norm_num) (by norm_num)
      fun _ _ _ _ _ _ _ _ _ ↦ by linarith
  have hPenHalf0 : P.penalizedRecourseVal M ![1 / 2, 0] = 3 / 2 :=
    witnessLP_penalized_eval 1 0 0 (by norm_num) (by norm_num) hD32 (by norm_num) (by norm_num)
      fun _ _ _ _ _ _ _ _ _ ↦ by linarith
  have hPenHalf1 : P.penalizedRecourseVal M ![1 / 2, 1] = 1 :=
    witnessLP_penalized_eval 0 1 0 (by norm_num) (by norm_num) hD32 (by norm_num) (by norm_num)
      fun _ _ _ _ _ _ _ _ _ ↦ by linarith
  have hExp1 : recourseExpectation witnessF P.recourseVal x₁ = 3 / 4 := by
    rw [recourseExpectation_apply, witnessLP_binary_sum _
      (fun a b ↦ (discreteMarginalProb witnessF x₁ 0 a * discreteMarginalProb witnessF x₁ 1 b) *
        P.recourseVal ![(a : ℝ), (b : ℝ)])
      (fun ξ ↦ by
        rw [discreteProdLaw_apply, Fin.prod_univ_two]; congr 2; ext i; fin_cases i <;> rfl)]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, Nat.one_mod, Nat.cast_one]
    rw [hm1]; simp only [↓reduceIte, Fin.isValue, one_ne_zero]; rw [h00, h01, h10, h11]; norm_num
  have hCx0 : c x₀ = 0 := by simp [c, x₀, oneHotEquiv_symm_apply]
  have hCx1 : c x₁ = 1 / 4 := by simp [c, x₁, oneHotEquiv_symm_apply]
  have hRootLB1 : treeLowerBound witnessF P.recourseVal (Optimization.rootTree 2 1) x₁ = 1 / 2 := by
    rw [treeLowerBound_rootTree_eq_mvp, hMean1, hRec134]
  have hFullLB1 : treeLowerBound witnessF P.recourseVal (Optimization.fullTree 2 1) x₁ = 3 / 4 := by
    rw [treeLowerBound_fullTree_eq_expectation P.recourseVal witnessF_probWeights hx₁, hExp1]
  exact ⟨P, M, witnessF, X, c, x₀, Tpart, rfl, rfl, rfl, rfl, witnessF_probWeights, hX,
    ⟨x₀, Set.mem_insert _ _⟩, Set.mem_insert _ _, hP, hOpt,
    P.concaveOn_penalizedRecourseVal_of_dualFeasible
      ⟨_, _, hD32, fun i ↦ by fin_cases i <;> simp [M]⟩,
    hRootLB, hFullLB,
    by rw [← treeLowerBound_fullTree_eq_penalized_fullTree P witnessF_probWeights hx₀
        (fun _ ↦ zero_le_one) (fun ξ ↦ hP _ (Optimization.gridPoint_mem_supportBox ξ)) hOpt,
      hFullLB],
    by rw [treeUpperBound_def, Optimization.partitionTreeUpperBound_def, ← treeLowerBound_def,
      witness_treeLB_branch1 (P.penalizedRecourseVal M) x₀ hm0, hPenHalf0, hPenHalf1]; norm_num,
    by rw [treeUpperBound_def, Optimization.partitionTreeUpperBound_def, ← treeLowerBound_def,
      treeLowerBound_rootTree_eq_mvp, hMean0, hPenHalf],
    by rw [treeMasterLowerBound_apply, show X = {x₀, x₁} from rfl, Set.image_pair, hCx0, hCx1,
      hRootLB, hRootLB1, csInf_pair]; norm_num,
    by rw [treeMasterLowerBound_apply, show X = {x₀, x₁} from rfl, Set.image_pair, hCx0, hCx1,
      hFullLB, hFullLB1, show ({0 + 1, 1 / 4 + 3 / 4} : Set ℝ) = {1} from by
        ext v; simp; norm_num, csInf_singleton],
    treeMasterLowerBound_fullTree_eq_firstStageOptVal X c witnessF P.recourseVal
      hX witnessF_probWeights⟩

/-- Strict three-level partition-tree witness (`n = 2, K = 1`, `b = ![5 / 4]`) separating both the
lower-bound chain and the penalized upper-bound chain across `rootTree 2 1 ⪯ Tpart` (with `Tpart`
refining a full depth-2 binary partition tree):
`5 / 4 = root_lb < 3 / 2 = partial_lb < 13 / 8 = full_lb = penalized_full` and
`13 / 8 < 29 / 16 = partial_ub < 2 = root_ub`. -/
theorem exists_strict_three_level_recourse_tree_witness :
    ∃ (P : RecourseLP 1 2 3) (M : Fin 2 → ℝ) (f : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (x₀ : Fin 2 → Fin 2 → ℝ) (Tpart : Optimization.SupportPartitionTree 2 1),
      (∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) ∧ IsOneHotBinary x₀ ∧
      (Optimization.rootTree 2 1).Refines Tpart ∧
      Tpart.Refines (.branch 1 fun _ ↦ .branch 0 fun _ ↦ .leaf) ∧ Tpart.IsPathDistinct ∧
      (∀ ξ ∈ Optimization.supportBox 2 1, ∃ y, P.IsFeasible ξ y) ∧
      (∀ ξ : Fin 2 → Fin 2,
        ∃ α β, P.IsDualOptimal (fun i ↦ (ξ i : ℝ)) α β ∧ ∀ i, β i ≤ M i) ∧
      treeLowerBound f P.recourseVal (Optimization.rootTree 2 1) x₀ = 5 / 4 ∧
      treeLowerBound f P.recourseVal Tpart x₀ = 3 / 2 ∧
      treeLowerBound f P.recourseVal (Optimization.fullTree 2 1) x₀ = 13 / 8 ∧
      treeUpperBound f (P.penalizedRecourseVal M) (Optimization.fullTree 2 1) x₀ = 13 / 8 ∧
      treeUpperBound f (P.penalizedRecourseVal M) Tpart x₀ = 29 / 16 ∧
      treeUpperBound f (P.penalizedRecourseVal M) (Optimization.rootTree 2 1) x₀ = 2 := by
  let P : RecourseLP 1 2 3 := witnessLP (5 / 4); let M : Fin 2 → ℝ := ![3, 2]
  let x₀ : Fin 2 → Fin 2 → ℝ := ((oneHotEquiv 2 1).symm ![0, 0]).1
  let Tpart : Optimization.SupportPartitionTree 2 1 := .branch 1 (fun _ ↦ .leaf)
  have hx₀ := ((oneHotEquiv 2 1).symm ![0, 0]).2
  obtain ⟨hP, hD32, hD11, hOpt, _, _, _, _⟩ :=
    witnessLP_binary_dualOptimal (b₀ := 5 / 4) (by norm_num) (by norm_num)
  have hm0 := witness_discreteMarginalProb_x0
  have hMean0 : meanCapacityVec witnessF x₀ = ![1 / 2, 1 / 2] := by
    ext i; rw [meanCapacityVec_apply, hm0, Fin.sum_univ_two]; fin_cases i <;> norm_num
  have hRecHalf : P.recourseVal ![1 / 2, 1 / 2] = 5 / 4 :=
    witnessLP_recourseVal_eq
      ((witnessLP_isFeasible_iff (5 / 4) _ ![1 / 2, 1 / 2, 1 / 4]).mpr (by norm_num)) hD32
      (by simp [witnessLP, dotProduct, Fin.sum_univ_three]; norm_num)
      (by simp [witnessLP, RecourseLP.dualObj_apply, dotProduct]; norm_num)
  have hRecHalf0 : P.recourseVal ![1 / 2, 0] = 9 / 4 :=
    witnessLP_recourseVal_eq
      ((witnessLP_isFeasible_iff (5 / 4) _ ![1 / 2, 0, 3 / 4]).mpr (by norm_num)) hD32
      (by simp [witnessLP, dotProduct, Fin.sum_univ_three]; norm_num)
      (by simp [witnessLP, RecourseLP.dualObj_apply, dotProduct]; norm_num)
  have hRecHalf1 : P.recourseVal ![1 / 2, 1] = 3 / 4 :=
    witnessLP_recourseVal_eq
      ((witnessLP_isFeasible_iff (5 / 4) _ ![1 / 2, 3 / 4, 0]).mpr (by norm_num)) hD11
      (by simp [witnessLP, dotProduct, Fin.sum_univ_three])
      (by simp [witnessLP, RecourseLP.dualObj_apply, dotProduct]; norm_num)
  have hFullLB :
      treeLowerBound witnessF P.recourseVal (Optimization.fullTree 2 1) x₀ = 13 / 8 := by
    rw [show treeLowerBound witnessF P.recourseVal (Optimization.fullTree 2 1) x₀ =
        (10 * (5 / 4) - 6) / 4 from witnessLP_fullLB_x0 (by norm_num) (by norm_num)]; norm_num
  have hPenHalf : P.penalizedRecourseVal M ![1 / 2, 1 / 2] = 2 :=
    witnessLP_penalized_eval 1 (1 / 4) 0 (by norm_num) (by norm_num) hD32 (by norm_num)
      (by norm_num) fun _ _ _ _ _ _ _ _ _ ↦ by linarith
  have hPenHalf0 : P.penalizedRecourseVal M ![1 / 2, 0] = 9 / 4 :=
    witnessLP_penalized_eval 1 0 (1 / 4) (by norm_num) (by norm_num) hD32 (by norm_num)
      (by norm_num) fun _ _ _ _ _ _ _ _ _ ↦ by linarith
  have hPenHalf1 : P.penalizedRecourseVal M ![1 / 2, 1] = 11 / 8 :=
    witnessLP_penalized_eval (1 / 4) 1 0 (by norm_num) (by norm_num) hD32 (by norm_num)
      (by norm_num) fun _ _ _ _ _ _ _ _ _ ↦ by linarith
  exact ⟨P, M, witnessF, x₀, Tpart, witnessF_probWeights, hx₀,
    by rw [Optimization.rootTree_eq]; exact .leaf _,
    .branch (1 : Fin 2) _ _ (fun _ ↦ .leaf _),
    by rw [Optimization.SupportPartitionTree.isPathDistinct_branch]; intro _; exact .leaf _,
    hP, hOpt,
    by rw [treeLowerBound_rootTree_eq_mvp, hMean0, hRecHalf],
    by rw [witness_treeLB_branch1 P.recourseVal x₀ hm0, hRecHalf0, hRecHalf1]; norm_num,
    hFullLB,
    by rw [← treeLowerBound_fullTree_eq_penalized_fullTree P witnessF_probWeights hx₀
        (fun _ ↦ zero_le_one) (fun ξ ↦ hP _ (Optimization.gridPoint_mem_supportBox ξ)) hOpt,
      hFullLB],
    by rw [treeUpperBound_def, Optimization.partitionTreeUpperBound_def, ← treeLowerBound_def,
      witness_treeLB_branch1 (P.penalizedRecourseVal M) x₀ hm0, hPenHalf0, hPenHalf1]; norm_num,
    by rw [treeUpperBound_def, Optimization.partitionTreeUpperBound_def, ← treeLowerBound_def,
      treeLowerBound_rootTree_eq_mvp, hMean0, hPenHalf]⟩

end Witnesses

end Papers.arxiv_2409_08403
