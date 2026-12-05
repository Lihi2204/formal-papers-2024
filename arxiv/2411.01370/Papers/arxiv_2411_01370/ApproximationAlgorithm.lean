module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Siqian Shen, "On the Value of
   Risk-Averse Multistage Stochastic Programming in Capacity Planning", arXiv:2411.01370,
   https://arxiv.org/abs/2411.01370v1, DOI: https://doi.org/10.1287/ijoc.2023.0396. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01370.StochasticModels

import Mathlib.Topology.Order.Compact

/-!
# Approximation Algorithm for Risk-Averse Multistage Capacity Planning

This module formalizes the iterative LP-rounding and node-decomposition approximation algorithm
for risk-averse multistage stochastic capacity planning over finite scenario trees under standard
Lean axioms. We formalize the closed-form substructure update, the node-independent operational
subproblem, finite-step termination for every positive tolerance, iteration monotonicity, the
maintenance-cost optimality-gap bound, and the multiplicative approximation ratio.

## Main declarations

- `Papers.arxiv_2411_01370.StochCapacityParams.algStep4X`,
  `Papers.arxiv_2411_01370.StochCapacityParams.algStep4Eta`,
  `Papers.arxiv_2411_01370.StochCapacityParams.nodeStep5Obj`,
  `Papers.arxiv_2411_01370.StochCapacityParams.IsNodeStep5Feasible`,
  `Papers.arxiv_2411_01370.StochCapacityParams.IsNodeStep5Optimal`,
  `Papers.arxiv_2411_01370.StochCapacityParams.exists_isNodeStep5Optimal`: analytical capacity
  and VaR updates and nodewise operational subproblems with existence of optimal solutions.
- `Papers.arxiv_2411_01370.StochCapacityParams.IsApproxAlgIterSequence`,
  `Papers.arxiv_2411_01370.StochCapacityParams.approxIterDist`,
  `Papers.arxiv_2411_01370.StochCapacityParams.IsApproxAlgOutput`,
  `Papers.arxiv_2411_01370.StochCapacityParams.exists_isApproxAlgOutput`: execution trace,
  stopping criterion, output predicate, and unconditional finite termination.
- `Papers.arxiv_2411_01370.StochCapacityParams.approxAlg_iter_feasible`,
  `Papers.arxiv_2411_01370.StochCapacityParams.zMSR_le_approxAlg_iter`,
  `Papers.arxiv_2411_01370.StochCapacityParams.approxAlg_iter_antitone`: multistage feasibility
  and monotone improvement of the objective across iterations.
- `Papers.arxiv_2411_01370.StochCapacityParams.approxAlg_gap_nonneg`,
  `Papers.arxiv_2411_01370.StochCapacityParams.approxAlg_gap_le_sum_maintCost`,
  `Papers.arxiv_2411_01370.StochCapacityParams.approxLowerBound`,
  `Papers.arxiv_2411_01370.StochCapacityParams.approxLowerBound_le_zMSR`,
  `Papers.arxiv_2411_01370.StochCapacityParams.approxAlg_ratio_le`: additive optimality-gap bound
  and multiplicative approximation ratio.

## Source correspondence

Source: Xian Yu and Siqian Shen, *On the Value of Risk-Averse Multistage Stochastic Programming in
Capacity Planning*, `arXiv:2411.01370v1` (`INFORMS-IJOC-Template.tex`):

- Section 4, Algorithm 1 (`\label{alg:approx-multistage}`, Steps 1–9, Eq. `(16)`):
  `algStep4X`, `algStep4Eta`, `nodeStep5Obj`, `IsNodeStep5Feasible`, `IsNodeStep5Optimal`,
  `exists_isNodeStep5Optimal`, `IsApproxAlgIterSequence`, `approxIterDist`, `IsApproxAlgOutput`,
  `exists_isApproxAlgOutput`.
- Section 4, Propositions 3–4 and Theorem 4 (`\label{prop:alg}`, and Appendix B):
  `approxAlg_iter_feasible`, `zMSR_le_approxAlg_iter`,
  `approxAlg_iter_antitone`, `approxAlg_gap_nonneg`, `approxAlg_gap_le_sum_maintCost`,
  `hMax`, `fMax`, `fMin`, `cMin`, `dMin`, `mMin`, `approxLowerBound`, `approxLowerBound_le_zMSR`,
  `approxAlg_ratio_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2411_01370

namespace StochCapacityParams

variable {T M N : ℕ} {V : Type*} [Fintype V] {tree : ScenarioTree T V}
  (P : StochCapacityParams T M N tree)

/-! ### Step 4: Analytical substructure update for capacity and VaR variables -/

/-- Analytical integer capacity-expansion update `x^{k+1}` in Step 4 of the multistage
approximation algorithm for fixed operational allocations `y`. -/
noncomputable def algStep4X (y : V → Fin M → Fin N → ℝ) (n : V) (i : Fin M) : ℤ :=
  if (tree.stage n).val = 0 then ⌈P.reqCap tree.root y i⌉
  else
    (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ ⌈P.reqCap m y i⌉) -
      (tree.ancestors (tree.parent n)).sup' (tree.ancestors_nonempty (tree.parent n))
        (fun m ↦ ⌈P.reqCap m y i⌉)

/-- Unfolding formula for `StochCapacityParams.algStep4X`. -/
lemma algStep4X_def (y : V → Fin M → Fin N → ℝ) (n : V) (i : Fin M) :
    P.algStep4X y n i =
      if (tree.stage n).val = 0 then ⌈P.reqCap tree.root y i⌉
      else
        (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ ⌈P.reqCap m y i⌉) -
          (tree.ancestors (tree.parent n)).sup' (tree.ancestors_nonempty (tree.parent n))
            (fun m ↦ ⌈P.reqCap m y i⌉) := by rfl

/-- Evaluation of `algStep4X` at `tree.root`. -/
@[simp, grind =]
lemma algStep4X_root (y : V → Fin M → Fin N → ℝ) (i : Fin M) :
    P.algStep4X y tree.root i = ⌈P.reqCap tree.root y i⌉ := by
  simp [algStep4X, tree.stage_root]

/-- Evaluation of `algStep4X` at any non-root node `n ≠ tree.root`. -/
lemma algStep4X_of_ne_root (y : V → Fin M → Fin N → ℝ) {n : V} (hn : n ≠ tree.root) (i : Fin M) :
    P.algStep4X y n i =
      (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ ⌈P.reqCap m y i⌉) -
        (tree.ancestors (tree.parent n)).sup' (tree.ancestors_nonempty (tree.parent n))
          (fun m ↦ ⌈P.reqCap m y i⌉) := by
  unfold algStep4X; split_ifs with h0
  · exact absurd (tree.stage_val_eq_zero_iff.mp h0) hn
  · rfl

/-- Telescoping ancestor sum of `algStep4X` in `ℤ`. -/
theorem sum_ancestors_algStep4X_int (y : V → Fin M → Fin N → ℝ) (n : V) (i : Fin M) :
    ∑ m ∈ tree.ancestors n, P.algStep4X y m i =
      (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ ⌈P.reqCap m y i⌉) := by
  refine tree.sum_ancestors_telescope (fun m ↦ P.algStep4X y m i)
    (fun m ↦ (tree.ancestors m).sup' (tree.ancestors_nonempty m) (fun l ↦ ⌈P.reqCap l y i⌉)) ?_
    (fun m hm ↦ P.algStep4X_of_ne_root y hm i) n
  simp [tree.ancestors_root]

private lemma cast_finset_sup'_int {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℤ) :
    ((s.sup' hs f : ℤ) : ℝ) = s.sup' hs (fun m ↦ (f m : ℝ)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton m => simp
  | cons m t hmt hne ih => rw [Finset.sup'_cons hne, Finset.sup'_cons hne, Int.cast_max, ih]

/-- Telescoping ancestor sum of `algStep4X` cast to `ℝ`. -/
theorem sum_ancestors_algStep4X (y : V → Fin M → Fin N → ℝ) (n : V) (i : Fin M) :
    ∑ m ∈ tree.ancestors n, (P.algStep4X y m i : ℝ) =
      (tree.ancestors n).sup' (tree.ancestors_nonempty n)
        (fun m ↦ (⌈P.reqCap m y i⌉ : ℝ)) := by
  rw [← Int.cast_sum, P.sum_ancestors_algStep4X_int, cast_finset_sup'_int]

/-- Nonnegativity of `algStep4X` for nonnegative allocations `y`. -/
lemma algStep4X_nonneg {y : V → Fin M → Fin N → ℝ} (hy : ∀ n i j, 0 ≤ y n i j)
    (n : V) (i : Fin M) : 0 ≤ P.algStep4X y n i := by
  unfold algStep4X; split_ifs with h0
  · exact Int.ceil_nonneg (P.reqCap_nonneg (fun j ↦ hy tree.root i j))
  · refine sub_nonneg.mpr (Finset.sup'_le _ _ fun m hm ↦
      Finset.le_sup' (fun l ↦ ⌈P.reqCap l y i⌉) ?_)
    exact tree.ancestors_parent_subset (mt tree.stage_val_eq_zero_iff.mpr h0) hm

/-- `algStep4X` satisfies the nodewise capacity requirement for any `y`. -/
lemma reqCap_le_sum_ancestors_algStep4X (y : V → Fin M → Fin N → ℝ) (n : V) (i : Fin M) :
    P.reqCap n y i ≤ ∑ m ∈ tree.ancestors n, (P.algStep4X y m i : ℝ) := by
  rw [P.sum_ancestors_algStep4X]
  exact (Int.le_ceil _).trans
    (Finset.le_sup' (fun m ↦ (⌈P.reqCap m y i⌉ : ℝ)) (tree.mem_ancestors_self n))

/-- Analytical auxiliary VaR update `η^{k+1}` in Step 4 of the multistage approximation algorithm
(`0` on leaf nodes). -/
noncomputable def algStep4Eta (x : V → Fin M → ℤ) (y : V → Fin M → Fin N → ℝ)
    (u : V → ℝ) (n : V) : ℝ :=
  if hn : (tree.stage n).val + 1 < T then
    (tree.children n).sup' (tree.children_nonempty_of_lt hn)
      (fun m ↦ P.nodeStageCost (fun l i ↦ (x l i : ℝ)) y m - u m)
  else 0

/-- Unfolding formula for `StochCapacityParams.algStep4Eta`. -/
lemma algStep4Eta_def (x : V → Fin M → ℤ) (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) (n : V) :
    P.algStep4Eta x y u n =
      if hn : (tree.stage n).val + 1 < T then
        (tree.children n).sup' (tree.children_nonempty_of_lt hn)
          (fun m ↦ P.nodeStageCost (fun l i ↦ (x l i : ℝ)) y m - u m)
      else 0 := by rfl

/-- Evaluation of `algStep4Eta` on non-leaf nodes `(tree.stage n).val + 1 < T`. -/
lemma algStep4Eta_of_lt (x : V → Fin M → ℤ) (y : V → Fin M → Fin N → ℝ) (u : V → ℝ)
    {n : V} (hn : (tree.stage n).val + 1 < T) :
    P.algStep4Eta x y u n =
      (tree.children n).sup' (tree.children_nonempty_of_lt hn)
        (fun m ↦ P.nodeStageCost (fun l i ↦ (x l i : ℝ)) y m - u m) := by
  rw [algStep4Eta, dite_eq_left hn]

/-- Evaluation of `algStep4Eta` on leaf nodes `n ∈ tree.leaves`. -/
@[simp, grind =]
lemma algStep4Eta_of_mem_leaves (x : V → Fin M → ℤ) (y : V → Fin M → Fin N → ℝ) (u : V → ℝ)
    {n : V} (hn : n ∈ tree.leaves) : P.algStep4Eta x y u n = 0 := by
  have hnot : ¬ (tree.stage n).val + 1 < T := by
    rw [← tree.notMem_leaves_iff]; exact not_not.mpr hn
  rw [algStep4Eta, dite_eq_right hnot]

/-- `algStep4Eta` satisfies the excess-cost constraint at every non-root node. -/
lemma nodeStageCost_le_u_add_algStep4Eta (x : V → Fin M → ℤ) (y : V → Fin M → Fin N → ℝ)
    (u : V → ℝ) {n : V} (hn : n ≠ tree.root) :
    P.nodeStageCost (fun l i ↦ (x l i : ℝ)) y n ≤
      u n + P.algStep4Eta x y u (tree.parent n) := by
  have hpar := tree.stage_parent n hn
  have hlt : (tree.stage (tree.parent n)).val + 1 < T := by
    linarith [(tree.stage n).isLt]
  have hmem : n ∈ tree.children (tree.parent n) := tree.mem_children_iff.mpr ⟨hn, rfl⟩
  have hle : P.nodeStageCost (fun l i ↦ (x l i : ℝ)) y n - u n ≤
      P.algStep4Eta x y u (tree.parent n) := by
    rw [P.algStep4Eta_of_lt x y u hlt]
    exact Finset.le_sup' (fun m ↦ P.nodeStageCost (fun l i ↦ (x l i : ℝ)) y m - u m) hmem
  linarith

/-- Step-4 optimality: for fixed `(y, u)`, `(algStep4X y, algStep4Eta (algStep4X y) y u)` minimizes
`extensiveObj` over all nonnegative integer `x'` and auxiliary `eta'` satisfying the capacity and
excess-cost constraints with `(y, u)`. -/
theorem extensiveObj_algStep4_le (y : V → Fin M → Fin N → ℝ) (u : V → ℝ)
    (x' : V → Fin M → ℤ) (eta' : V → ℝ)
    (hx'_nn : ∀ n i, 0 ≤ x' n i)
    (hcap : ∀ n i, P.reqCap n y i ≤ ∑ m ∈ tree.ancestors n, (x' m i : ℝ))
    (heta : ∀ n, n ≠ tree.root →
      P.nodeStageCost (fun l i ↦ (x' l i : ℝ)) y n ≤ u n + eta' (tree.parent n)) :
    P.extensiveObj (fun n i ↦ (P.algStep4X y n i : ℝ))
        (P.algStep4Eta (P.algStep4X y) y u) y u ≤
      P.extensiveObj (fun n i ↦ (x' n i : ℝ)) eta' y u := by
  have hcum : ∀ n i, ∑ m ∈ tree.ancestors n, (P.algStep4X y m i : ℝ) ≤
      ∑ m ∈ tree.ancestors n, (x' m i : ℝ) := fun n i ↦ by
    rw [← Int.cast_sum, ← Int.cast_sum, Int.cast_le, P.sum_ancestors_algStep4X_int]
    refine Finset.sup'_le _ _ fun m hm ↦ Int.ceil_le.mpr ?_
    rw [Int.cast_sum]
    exact (hcap m i).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (tree.ancestors_subset_of_mem_ancestors hm)
        fun l _ _ ↦ by exact_mod_cast hx'_nn l i)
  have hstage : ∀ m : V,
      P.nodeStageCost (fun l i ↦ (P.algStep4X y l i : ℝ)) y m ≤
        P.nodeStageCost (fun l i ↦ (x' l i : ℝ)) y m := fun m ↦
    add_le_add_left (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hcum m i) (P.maintCost_nonneg (tree.stage m) i)) _
  rw [P.extensiveObj_eq_add, P.extensiveObj_eq_add]
  refine add_le_add_left (Finset.sum_le_sum fun n _ ↦
    mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (tree.prob_nonneg n)) _
  · exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hcum n i) (P.tildeMaint_nonneg n i)
  · by_cases hlt : (tree.stage n).val + 1 < T
    · refine mul_le_mul_of_nonneg_left ?_ (P.tildeLam_nonneg n)
      rw [P.algStep4Eta_of_lt _ y u hlt]
      refine Finset.sup'_le _ _ fun m hm ↦ ?_
      have hne : m ≠ tree.root := tree.ne_root_of_mem_children hm
      have hpar : tree.parent m = n := tree.parent_eq_of_mem_children hm
      have hc := heta m hne
      rw [hpar] at hc
      linarith [hstage m]
    · have hleaf : n ∈ tree.leaves := by
        rw [← not_not (a := n ∈ tree.leaves), tree.notMem_leaves_iff]; exact hlt
      simp [P.tildeLam_of_mem_leaves hleaf]

/-! ### Step 5: Node-independent operational and excess-cost subproblems -/

/-- Nodewise objective `c̃_n^T y_n + α̃_n u_n` in Step 5 of the multistage approximation algorithm
(noting `tildeAlpha tree.root = 0` at the root node). -/
noncomputable def nodeStep5Obj (n : V) (yn : Fin M → Fin N → ℝ) (un : ℝ) : ℝ :=
  (∑ i : Fin M, ∑ j : Fin N, P.tildeOp n i j * yn i j) + P.tildeAlpha n * un

/-- Unfolding formula for `StochCapacityParams.nodeStep5Obj`. -/
lemma nodeStep5Obj_def (n : V) (yn : Fin M → Fin N → ℝ) (un : ℝ) :
    P.nodeStep5Obj n yn un =
      (∑ i : Fin M, ∑ j : Fin N, P.tildeOp n i j * yn i j) + P.tildeAlpha n * un := by rfl

/-- Nodewise feasibility predicate for Step 5 of the multistage approximation algorithm at fixed
`(x, eta)` and node `n` (omitting `u_n` constraints at `n = tree.root`). -/
def IsNodeStep5Feasible (x : V → Fin M → ℤ) (eta : V → ℝ) (n : V)
    (yn : Fin M → Fin N → ℝ) (un : ℝ) : Prop :=
  (∀ i : Fin M, (∑ j : Fin N, yn i j) / P.unitCap (tree.stage n) i ≤
      ∑ m ∈ tree.ancestors n, (x m i : ℝ)) ∧
    (∀ j : Fin N, ∑ i : Fin M, yn i j = P.demand n j) ∧
    (n ≠ tree.root →
      (∑ i : Fin M, P.maintCost (tree.stage n) i * ∑ m ∈ tree.ancestors n, (x m i : ℝ)) +
        (∑ i : Fin M, ∑ j : Fin N, P.opCost (tree.stage n) i j * yn i j) ≤
          un + eta (tree.parent n)) ∧
    (∀ i : Fin M, ∀ j : Fin N, 0 ≤ yn i j) ∧
    (n ≠ tree.root → 0 ≤ un)

/-- Unfolding formula for `StochCapacityParams.IsNodeStep5Feasible`. -/
lemma isNodeStep5Feasible_def (x : V → Fin M → ℤ) (eta : V → ℝ) (n : V)
    (yn : Fin M → Fin N → ℝ) (un : ℝ) :
    P.IsNodeStep5Feasible x eta n yn un =
      ((∀ i : Fin M, (∑ j : Fin N, yn i j) / P.unitCap (tree.stage n) i ≤
          ∑ m ∈ tree.ancestors n, (x m i : ℝ)) ∧
        (∀ j : Fin N, ∑ i : Fin M, yn i j = P.demand n j) ∧
        (n ≠ tree.root →
          (∑ i : Fin M, P.maintCost (tree.stage n) i * ∑ m ∈ tree.ancestors n, (x m i : ℝ)) +
            (∑ i : Fin M, ∑ j : Fin N, P.opCost (tree.stage n) i j * yn i j) ≤
              un + eta (tree.parent n)) ∧
        (∀ i : Fin M, ∀ j : Fin N, 0 ≤ yn i j) ∧
        (n ≠ tree.root → 0 ≤ un)) := by rfl

/-- Nodewise optimality predicate for Step 5 of the multistage approximation algorithm. -/
def IsNodeStep5Optimal (x : V → Fin M → ℤ) (eta : V → ℝ) (n : V)
    (yn : Fin M → Fin N → ℝ) (un : ℝ) : Prop :=
  P.IsNodeStep5Feasible x eta n yn un ∧
    ∀ yn' un', P.IsNodeStep5Feasible x eta n yn' un' →
      P.nodeStep5Obj n yn un ≤ P.nodeStep5Obj n yn' un'

/-- Unfolding formula for `StochCapacityParams.IsNodeStep5Optimal`. -/
lemma isNodeStep5Optimal_def (x : V → Fin M → ℤ) (eta : V → ℝ) (n : V)
    (yn : Fin M → Fin N → ℝ) (un : ℝ) :
    P.IsNodeStep5Optimal x eta n yn un =
      (P.IsNodeStep5Feasible x eta n yn un ∧
        ∀ yn' un', P.IsNodeStep5Feasible x eta n yn' un' →
          P.nodeStep5Obj n yn un ≤ P.nodeStep5Obj n yn' un') := by rfl

/-- Assembling nodewise Step-5 feasible solutions across all `n : V` with nonnegative `x` yields a
multistage feasible solution `IsMSFeasible`. -/
lemma isMSFeasible_of_isNodeStep5Feasible {x : V → Fin M → ℤ} {eta : V → ℝ}
    {y : V → Fin M → Fin N → ℝ} {u : V → ℝ}
    (hx_nn : ∀ n i, 0 ≤ x n i)
    (hnode : ∀ n, P.IsNodeStep5Feasible x eta n (y n) (u n)) :
    P.IsMSFeasible x eta y u :=
  ⟨fun n j ↦ (hnode n).2.1 j, fun n i ↦ (hnode n).1 i, fun n hn ↦ (hnode n).2.2.1 hn,
    fun n i ↦ Int.cast_nonneg (hx_nn n i), fun n i j ↦ (hnode n).2.2.2.1 i j,
    fun n hn ↦ (hnode n).2.2.2.2 hn⟩

/-- Conversely, any `MSLP`/`MS` feasible `(y, u)` with
`(algStep4X y, algStep4Eta (algStep4X y) y u)` is Step-5 feasible at every node `n`. -/
lemma isNodeStep5Feasible_algStep4 {y : V → Fin M → Fin N → ℝ} {u : V → ℝ}
    (hy_dem : ∀ n j, ∑ i : Fin M, y n i j = P.demand n j)
    (hy_nn : ∀ n i j, 0 ≤ y n i j)
    (hu_nn : ∀ n, n ≠ tree.root → 0 ≤ u n) (n : V) :
    P.IsNodeStep5Feasible (P.algStep4X y) (P.algStep4Eta (P.algStep4X y) y u) n (y n) (u n) :=
  ⟨fun i ↦ P.reqCap_le_sum_ancestors_algStep4X y n i,
   fun j ↦ hy_dem n j,
   fun hn ↦ P.nodeStageCost_le_u_add_algStep4Eta (P.algStep4X y) y u hn,
   fun i j ↦ hy_nn n i j,
   fun hn ↦ hu_nn n hn⟩

/-- Nodewise Step-5 optimality implies global optimality of `(y, u)` in `extensiveObj` for fixed
`(x, eta)`. -/
lemma extensiveObj_le_of_isNodeStep5Optimal {x : V → Fin M → ℤ} {eta : V → ℝ}
    {y y' : V → Fin M → Fin N → ℝ} {u u' : V → ℝ}
    (hopt : ∀ n, P.IsNodeStep5Optimal x eta n (y n) (u n))
    (hfeas : ∀ n, P.IsNodeStep5Feasible x eta n (y' n) (u' n)) :
    P.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u ≤
      P.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y' u' := by
  rw [P.extensiveObj_eq_add, P.extensiveObj_eq_add]
  exact add_le_add_right (Finset.sum_le_sum fun n _ ↦
    mul_le_mul_of_nonneg_left ((hopt n).2 (y' n) (u' n) (hfeas n)) (tree.prob_nonneg n)) _

/-- Existence of an optimal nodewise Step-5 solution whenever a feasible allocation exists
at `n`. -/
theorem exists_isNodeStep5Optimal (x : V → Fin M → ℤ) (eta : V → ℝ) (n : V)
    (hfeas : ∃ yn₀ : Fin M → Fin N → ℝ,
      (∀ i : Fin M, (∑ j : Fin N, yn₀ i j) / P.unitCap (tree.stage n) i ≤
        ∑ m ∈ tree.ancestors n, (x m i : ℝ)) ∧
      (∀ j : Fin N, ∑ i : Fin M, yn₀ i j = P.demand n j) ∧
      (∀ i : Fin M, ∀ j : Fin N, 0 ≤ yn₀ i j)) :
    ∃ yn un, P.IsNodeStep5Optimal x eta n yn un := by
  let S : Set (Fin M → Fin N → ℝ) :=
    {yn | (∀ i j, 0 ≤ yn i j) ∧ (∀ j, ∑ i, yn i j = P.demand n j) ∧
      ∀ i, (∑ j, yn i j) / P.unitCap (tree.stage n) i ≤ ∑ m ∈ tree.ancestors n, (x m i : ℝ)}
  obtain ⟨yn₀, hcap₀, hdem₀, hnn₀⟩ := hfeas
  have hS_ne : S.Nonempty := ⟨yn₀, hnn₀, hdem₀, hcap₀⟩
  have hS_closed : IsClosed S := by
    have heq : S =
        (⋂ i : Fin M, ⋂ j : Fin N, {yn : Fin M → Fin N → ℝ | 0 ≤ yn i j}) ∩
        ((⋂ j : Fin N, {yn : Fin M → Fin N → ℝ | ∑ i : Fin M, yn i j = P.demand n j}) ∩
         (⋂ i : Fin M, {yn : Fin M → Fin N → ℝ |
            (∑ j : Fin N, yn i j) / P.unitCap (tree.stage n) i ≤
              ∑ m ∈ tree.ancestors n, (x m i : ℝ)})) := by
      ext yn; simp [S]
    rw [heq]
    exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const))
  have hS_compact : IsCompact S := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin M ↦
        Set.pi Set.univ fun j : Fin N ↦ Set.Icc (0 : ℝ) (P.demand n j)) :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hbox.of_isClosed_subset hS_closed fun yn hyn i _ j _ ↦ ⟨hyn.1 i j, ?_⟩
    rw [← hyn.2.1 j]
    exact Finset.single_le_sum (fun i' _ ↦ hyn.1 i' j) (Finset.mem_univ i)
  let uOf : (Fin M → Fin N → ℝ) → ℝ := fun yn ↦
    if (tree.stage n).val = 0 then 0
    else max ((∑ i : Fin M, P.maintCost (tree.stage n) i * ∑ m ∈ tree.ancestors n, (x m i : ℝ)) +
      (∑ i : Fin M, ∑ j : Fin N, P.opCost (tree.stage n) i j * yn i j) - eta (tree.parent n)) 0
  have hcont : Continuous (fun yn ↦ P.nodeStep5Obj n yn (uOf yn)) := by
    unfold nodeStep5Obj uOf
    by_cases h0 : (tree.stage n).val = 0
    · simp only [h0, ↓reduceIte]; fun_prop
    · simp only [h0, ↓reduceIte]; fun_prop
  obtain ⟨ynStar, hynStar, hmin⟩ := hS_compact.exists_isMinOn hS_ne hcont.continuousOn
  refine ⟨ynStar, uOf ynStar, ⟨hynStar.2.2, hynStar.2.1, fun hn ↦ ?_, hynStar.1, fun hn ↦ ?_⟩,
    fun yn' un' hfeas' ↦ ?_⟩
  · have h0 : (tree.stage n).val ≠ 0 := mt tree.stage_val_eq_zero_iff.mp hn
    dsimp only [uOf]; rw [ite_eq_right h0]
    linarith [le_max_left ((∑ i : Fin M, P.maintCost (tree.stage n) i *
      ∑ m ∈ tree.ancestors n, (x m i : ℝ)) +
      (∑ i : Fin M, ∑ j : Fin N, P.opCost (tree.stage n) i j * ynStar i j) - eta (tree.parent n)) 0]
  · have h0 : (tree.stage n).val ≠ 0 := mt tree.stage_val_eq_zero_iff.mp hn
    dsimp only [uOf]; rw [ite_eq_right h0]; exact le_max_right _ _
  · have hyn'_mem : yn' ∈ S := ⟨hfeas'.2.2.2.1, hfeas'.2.1, hfeas'.1⟩
    have hle1 : P.nodeStep5Obj n ynStar (uOf ynStar) ≤ P.nodeStep5Obj n yn' (uOf yn') :=
      hmin hyn'_mem
    refine hle1.trans (add_le_add_right ?_ _)
    rcases eq_or_ne n tree.root with rfl | hne
    · simp [P.tildeAlpha_root]
    · have h0 : (tree.stage n).val ≠ 0 := mt tree.stage_val_eq_zero_iff.mp hne
      refine mul_le_mul_of_nonneg_left ?_ (P.tildeAlpha_nonneg n)
      dsimp only [uOf]; rw [ite_eq_right h0]
      exact max_le (by linarith [hfeas'.2.2.1 hne]) (hfeas'.2.2.2.2 hne)

/-! ### Execution trace, stopping rule, and unconditional finite termination -/

/-- Valid infinite iteration sequence `(x^k, η^k, y^k, u^k)_{k ≥ 1}` generated from an optimal
`MSLP` relaxation solution `(x0, eta0, y0, u0)` by alternating Step 4 and Step 5. -/
def IsApproxAlgIterSequence (x0 : V → Fin M → ℝ) (eta0 : V → ℝ)
    (y0 : V → Fin M → Fin N → ℝ) (u0 : V → ℝ)
    (x : ℕ → V → Fin M → ℤ) (eta : ℕ → V → ℝ)
    (y : ℕ → V → Fin M → Fin N → ℝ) (u : ℕ → V → ℝ) : Prop :=
  P.IsMSLPOptimal x0 eta0 y0 u0 ∧
    x 1 = P.algStep4X y0 ∧
    eta 1 = P.algStep4Eta (x 1) y0 u0 ∧
    (∀ n, P.IsNodeStep5Optimal (x 1) (eta 1) n (y 1 n) (u 1 n)) ∧
    ∀ k ≥ 1, x (k + 1) = P.algStep4X (y k) ∧
      eta (k + 1) = P.algStep4Eta (x (k + 1)) (y k) (u k) ∧
      ∀ n, P.IsNodeStep5Optimal (x (k + 1)) (eta (k + 1)) n (y (k + 1) n) (u (k + 1) n)

/-- Unfolding formula for `StochCapacityParams.IsApproxAlgIterSequence`. -/
lemma isApproxAlgIterSequence_def (x0 : V → Fin M → ℝ) (eta0 : V → ℝ)
    (y0 : V → Fin M → Fin N → ℝ) (u0 : V → ℝ)
    (x : ℕ → V → Fin M → ℤ) (eta : ℕ → V → ℝ)
    (y : ℕ → V → Fin M → Fin N → ℝ) (u : ℕ → V → ℝ) :
    P.IsApproxAlgIterSequence x0 eta0 y0 u0 x eta y u =
      (P.IsMSLPOptimal x0 eta0 y0 u0 ∧
        x 1 = P.algStep4X y0 ∧
        eta 1 = P.algStep4Eta (x 1) y0 u0 ∧
        (∀ n, P.IsNodeStep5Optimal (x 1) (eta 1) n (y 1 n) (u 1 n)) ∧
        ∀ k ≥ 1, x (k + 1) = P.algStep4X (y k) ∧
          eta (k + 1) = P.algStep4Eta (x (k + 1)) (y k) (u k) ∧
          ∀ n, P.IsNodeStep5Optimal (x (k + 1)) (eta (k + 1)) n (y (k + 1) n) (u (k + 1) n)) := by
  rfl

/-- Total `ℓ₁` iterate change at step `k ≥ 1` across `(x, η, y, u)`, comparing iterate `1` against
`(x0, eta0, y0, u0)` and iterate `k ≥ 2` against iterate `k - 1`. -/
noncomputable def approxIterDist (x0 : V → Fin M → ℝ) (eta0 : V → ℝ)
    (y0 : V → Fin M → Fin N → ℝ) (u0 : V → ℝ)
    (x : ℕ → V → Fin M → ℤ) (eta : ℕ → V → ℝ)
    (y : ℕ → V → Fin M → Fin N → ℝ) (u : ℕ → V → ℝ) (k : ℕ) : ℝ :=
  let xPrev : V → Fin M → ℝ := if k ≤ 1 then x0 else fun n i ↦ (x (k - 1) n i : ℝ)
  let etaPrev : V → ℝ := if k ≤ 1 then eta0 else eta (k - 1)
  let yPrev : V → Fin M → Fin N → ℝ := if k ≤ 1 then y0 else y (k - 1)
  let uPrev : V → ℝ := if k ≤ 1 then u0 else u (k - 1)
  (∑ n : V, ∑ i : Fin M, |(x k n i : ℝ) - xPrev n i|) +
    (∑ n : V, |eta k n - etaPrev n|) +
    (∑ n : V, ∑ i : Fin M, ∑ j : Fin N, |y k n i j - yPrev n i j|) +
    ∑ n : V, |u k n - uPrev n|

/-- Unfolding formula for `StochCapacityParams.approxIterDist`. -/
lemma approxIterDist_def (x0 : V → Fin M → ℝ) (eta0 : V → ℝ)
    (y0 : V → Fin M → Fin N → ℝ) (u0 : V → ℝ)
    (x : ℕ → V → Fin M → ℤ) (eta : ℕ → V → ℝ)
    (y : ℕ → V → Fin M → Fin N → ℝ) (u : ℕ → V → ℝ) (k : ℕ) :
    approxIterDist x0 eta0 y0 u0 x eta y u k =
      (∑ n : V, ∑ i : Fin M,
        |(x k n i : ℝ) - (if k ≤ 1 then x0 else fun n i ↦ (x (k - 1) n i : ℝ)) n i|) +
      (∑ n : V, |eta k n - (if k ≤ 1 then eta0 else eta (k - 1)) n|) +
      (∑ n : V, ∑ i : Fin M, ∑ j : Fin N,
        |y k n i j - (if k ≤ 1 then y0 else y (k - 1)) n i j|) +
      ∑ n : V, |u k n - (if k ≤ 1 then u0 else u (k - 1)) n| := by rfl

/-- Output characterization for the multistage approximation algorithm with stopping tolerance
`ε`: either an integral `MSLP`-optimal solution returned immediately at Step 1, or the first
iterate `K ≥ 1` with `approxIterDist < ε` starting from a fractional `MSLP`-optimal solution. -/
def IsApproxAlgOutput (ε : ℝ) (xH : V → Fin M → ℤ) (etaH : V → ℝ)
    (yH : V → Fin M → Fin N → ℝ) (uH : V → ℝ) : Prop :=
  P.IsMSLPOptimal (fun n i ↦ (xH n i : ℝ)) etaH yH uH ∨
    ∃ (x0 : V → Fin M → ℝ) (eta0 : V → ℝ) (y0 : V → Fin M → Fin N → ℝ) (u0 : V → ℝ)
      (x : ℕ → V → Fin M → ℤ) (eta : ℕ → V → ℝ)
      (y : ℕ → V → Fin M → Fin N → ℝ) (u : ℕ → V → ℝ) (K : ℕ),
      (¬ ∃ xInt : V → Fin M → ℤ, x0 = fun n i ↦ (xInt n i : ℝ)) ∧
      P.IsApproxAlgIterSequence x0 eta0 y0 u0 x eta y u ∧
      1 ≤ K ∧
      (∀ k, 1 ≤ k → k < K → ε ≤ approxIterDist x0 eta0 y0 u0 x eta y u k) ∧
      approxIterDist x0 eta0 y0 u0 x eta y u K < ε ∧
      xH = x K ∧ etaH = eta K ∧ yH = y K ∧ uH = u K

/-- Unfolding formula for `StochCapacityParams.IsApproxAlgOutput`. -/
lemma isApproxAlgOutput_def (ε : ℝ) (xH : V → Fin M → ℤ) (etaH : V → ℝ)
    (yH : V → Fin M → Fin N → ℝ) (uH : V → ℝ) :
    P.IsApproxAlgOutput ε xH etaH yH uH =
      (P.IsMSLPOptimal (fun n i ↦ (xH n i : ℝ)) etaH yH uH ∨
        ∃ (x0 : V → Fin M → ℝ) (eta0 : V → ℝ) (y0 : V → Fin M → Fin N → ℝ) (u0 : V → ℝ)
          (x : ℕ → V → Fin M → ℤ) (eta : ℕ → V → ℝ)
          (y : ℕ → V → Fin M → Fin N → ℝ) (u : ℕ → V → ℝ) (K : ℕ),
          (¬ ∃ xInt : V → Fin M → ℤ, x0 = fun n i ↦ (xInt n i : ℝ)) ∧
          P.IsApproxAlgIterSequence x0 eta0 y0 u0 x eta y u ∧
          1 ≤ K ∧
          (∀ k, 1 ≤ k → k < K → ε ≤ approxIterDist x0 eta0 y0 u0 x eta y u k) ∧
          approxIterDist x0 eta0 y0 u0 x eta y u K < ε ∧
          xH = x K ∧ etaH = eta K ∧ yH = y K ∧ uH = u K) := by rfl

private lemma eq_of_sum_ancestors_eq {tree : ScenarioTree T V} {x₁ x₂ : V → Fin M → ℤ}
    (hsum : ∀ n i, ∑ m ∈ tree.ancestors n, x₁ m i = ∑ m ∈ tree.ancestors n, x₂ m i) :
    x₁ = x₂ := by
  ext n i
  rcases eq_or_ne n tree.root with rfl | hne
  · simpa [tree.ancestors_root] using hsum tree.root i
  · have h₁ := tree.sum_ancestors_of_ne_root hne (fun m ↦ x₁ m i)
    have h₂ := tree.sum_ancestors_of_ne_root hne (fun m ↦ x₂ m i)
    linarith [hsum n i, hsum (tree.parent n) i]

private lemma exists_const_step_nat (S : ℕ → ℕ) (hanti : ∀ k, S (k + 1) ≤ S k) :
    ∃ k, S (k + 1) = S k := by
  by_contra! hne
  have hlt : ∀ k, S (k + 1) < S k := fun k ↦ lt_of_le_of_ne (hanti k) (hne k)
  have hbound : ∀ k, S k + k ≤ S 0 := fun k ↦ by
    induction k with
    | zero => omega
    | succ k ih => have := hlt k; omega
  have hbad := hbound (S 0 + 1)
  omega

/-- Every risk-averse multistage capacity planning instance admits a valid finite-step output of
the approximation algorithm for every stopping tolerance `0 < ε`. -/
theorem exists_isApproxAlgOutput {ε : ℝ} (hε : 0 < ε) :
    ∃ xH etaH yH uH, P.IsApproxAlgOutput ε xH etaH yH uH := by
  classical
  obtain ⟨x0, eta0, y0, u0, hopt0⟩ := P.exists_isMSLPOptimal
  by_cases hint : ∃ xInt : V → Fin M → ℤ, x0 = fun n i ↦ (xInt n i : ℝ)
  · obtain ⟨xInt, hxInt⟩ := hint
    exact ⟨xInt, eta0, y0, u0, Or.inl (hxInt ▸ hopt0)⟩
  · let StepState := (V → Fin M → ℤ) × (V → ℝ) × (V → Fin M → Fin N → ℝ) × (V → ℝ)
    let x1 := P.algStep4X y0
    let eta1 := P.algStep4Eta x1 y0 u0
    have hex1 : ∀ n, ∃ yn un, P.IsNodeStep5Optimal x1 eta1 n yn un := fun n ↦
      P.exists_isNodeStep5Optimal x1 eta1 n
        ⟨y0 n, fun i ↦ P.reqCap_le_sum_ancestors_algStep4X y0 n i,
         fun j ↦ hopt0.1.1 n j, fun i j ↦ hopt0.1.2.2.2.2.1 n i j⟩
    choose y1 u1 hyu1 using hex1
    let nextState : StepState → StepState := fun st ↦
      let xk := st.1
      let _etak := st.2.1
      let yk := st.2.2.1
      let uk := st.2.2.2
      let xNext := P.algStep4X yk
      let etaNext := P.algStep4Eta xNext yk uk
      if xNext = xk ∧ (∀ n, P.IsNodeStep5Optimal xNext etaNext n (yk n) (uk n)) then
        (xNext, etaNext, yk, uk)
      else
        if hfeas : ∀ n, ∃ yn₀ : Fin M → Fin N → ℝ,
            (∀ i, (∑ j, yn₀ i j) / P.unitCap (tree.stage n) i ≤
              ∑ m ∈ tree.ancestors n, (xNext m i : ℝ)) ∧
            (∀ j, ∑ i, yn₀ i j = P.demand n j) ∧
            (∀ i j, 0 ≤ yn₀ i j) then
          let yNext := fun n ↦ (P.exists_isNodeStep5Optimal xNext etaNext n (hfeas n)).choose
          let uNext := fun n ↦
            (P.exists_isNodeStep5Optimal xNext etaNext n (hfeas n)).choose_spec.choose
          (xNext, etaNext, yNext, uNext)
        else (xNext, etaNext, yk, uk)
    let seq : ℕ → StepState := fun k ↦
      if k = 0 then (x1, eta1, y1, u1) else nextState^[k - 1] (x1, eta1, y1, u1)
    let x : ℕ → V → Fin M → ℤ := fun k ↦ (seq k).1
    let eta : ℕ → V → ℝ := fun k ↦ (seq k).2.1
    let y : ℕ → V → Fin M → Fin N → ℝ := fun k ↦ (seq k).2.2.1
    let u : ℕ → V → ℝ := fun k ↦ (seq k).2.2.2
    have hseq_succ : ∀ k ≥ 1, seq (k + 1) = nextState (seq k) := fun k hk ↦ by
      have hk1 : ¬ k + 1 = 0 := by omega
      have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
      simp only [seq, hk1, ↓reduceIte, hsub, Function.iterate_succ_apply']
      rcases Nat.eq_or_lt_of_le hk with rfl | hgt
      · rfl
      · have hk0 : ¬ k = 0 := by omega
        simp [hk0]
    have hstep_props : ∀ k ≥ 1,
        (∀ n, P.IsNodeStep5Optimal (x k) (eta k) n (y k n) (u k n)) ∧
        (∀ n ∈ tree.leaves, eta k n = 0) ∧
        (∀ n i, 0 ≤ x k n i) := by
      intro k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      clear hk
      induction m with
      | zero =>
        exact ⟨hyu1, fun n hn ↦ P.algStep4Eta_of_mem_leaves x1 y0 u0 hn,
          fun n i ↦ P.algStep4X_nonneg hopt0.1.2.2.2.2.1 n i⟩
      | succ m ih =>
        have hm1 : 1 ≤ m + 1 := by omega
        have hsucc := hseq_succ (m + 1) hm1
        have hxNext_eq : (nextState (seq (m + 1))).1 = P.algStep4X (y (m + 1)) := by
          dsimp only [nextState]; split_ifs <;> rfl
        have hetaNext_eq : (nextState (seq (m + 1))).2.1 =
            P.algStep4Eta (P.algStep4X (y (m + 1))) (y (m + 1)) (u (m + 1)) := by
          dsimp only [nextState]; split_ifs <;> rfl
        have hy_nn : ∀ n i j, 0 ≤ y (m + 1) n i j := fun n i j ↦ (ih.1 n).1.2.2.2.1 i j
        have hfeas_all : ∀ n, ∃ yn₀ : Fin M → Fin N → ℝ,
            (∀ i, (∑ j, yn₀ i j) / P.unitCap (tree.stage n) i ≤
              ∑ l ∈ tree.ancestors n, (P.algStep4X (y (m + 1)) l i : ℝ)) ∧
            (∀ j, ∑ i, yn₀ i j = P.demand n j) ∧ (∀ i j, 0 ≤ yn₀ i j) := fun n ↦
          ⟨y (m + 1) n, fun i ↦ P.reqCap_le_sum_ancestors_algStep4X (y (m + 1)) n i,
           fun j ↦ (ih.1 n).1.2.1 j, fun i j ↦ hy_nn n i j⟩
        refine ⟨?_, fun n hn ↦ ?_, fun n i ↦ ?_⟩
        · intro n
          change P.IsNodeStep5Optimal (seq (m + 2)).1 (seq (m + 2)).2.1 n
            ((seq (m + 2)).2.2.1 n) ((seq (m + 2)).2.2.2 n)
          rw [hsucc]
          dsimp only [nextState]
          by_cases hcond : P.algStep4X (y (m + 1)) = x (m + 1) ∧
              ∀ n', P.IsNodeStep5Optimal (P.algStep4X (y (m + 1)))
                (P.algStep4Eta (P.algStep4X (y (m + 1))) (y (m + 1)) (u (m + 1))) n'
                  (y (m + 1) n') (u (m + 1) n')
          · rw [ite_eq_left hcond]; exact hcond.2 n
          · rw [ite_eq_right hcond, dite_eq_left hfeas_all]
            exact (P.exists_isNodeStep5Optimal _ _ n (hfeas_all n)).choose_spec.choose_spec
        · change (seq (m + 2)).2.1 n = 0
          rw [hsucc, hetaNext_eq]
          exact P.algStep4Eta_of_mem_leaves _ _ _ hn
        · change 0 ≤ (seq (m + 2)).1 n i
          rw [hsucc, hxNext_eq]
          exact P.algStep4X_nonneg hy_nn n i
    have hiter : P.IsApproxAlgIterSequence x0 eta0 y0 u0 x eta y u := by
      refine ⟨hopt0, rfl, rfl, hyu1, fun k hk ↦ ?_⟩
      have hsucc := hseq_succ k hk
      refine ⟨?_, ?_, (hstep_props (k + 1) (by omega)).1⟩
      · change (seq (k + 1)).1 = P.algStep4X (y k)
        rw [hsucc]; dsimp only [nextState]; split_ifs <;> rfl
      · change (seq (k + 1)).2.1 = P.algStep4Eta (x (k + 1)) (y k) (u k)
        have hx_eq : x (k + 1) = P.algStep4X (y k) := by
          change (seq (k + 1)).1 = P.algStep4X (y k)
          rw [hsucc]; dsimp only [nextState]; split_ifs <;> rfl
        rw [hx_eq, hsucc]; dsimp only [nextState]; split_ifs <;> rfl
    let X : ℕ → V → Fin M → ℤ := fun k n i ↦ ∑ m ∈ tree.ancestors n, x k m i
    have hX_nn : ∀ k ≥ 1, ∀ n i, 0 ≤ X k n i := fun k hk n i ↦
      Finset.sum_nonneg fun m _ ↦ (hstep_props k hk).2.2 m i
    have hX_anti : ∀ k ≥ 1, ∀ n i, X (k + 1) n i ≤ X k n i := fun k hk n i ↦ by
      dsimp only [X]
      rw [(hiter.2.2.2.2 k hk).1, P.sum_ancestors_algStep4X_int]
      refine Finset.sup'_le _ _ fun m hm ↦ Int.ceil_le.mpr ?_
      have hcap := ((hstep_props k hk).1 m).1.1 i
      have hsub : ∑ l ∈ tree.ancestors m, (x k l i : ℝ) ≤
          ∑ l ∈ tree.ancestors n, (x k l i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (tree.ancestors_subset_of_mem_ancestors hm)
          fun l _ _ ↦ by exact_mod_cast (hstep_props k hk).2.2 l i
      rw [Int.cast_sum]
      exact hcap.trans hsub
    let S : ℕ → ℕ := fun r ↦ ∑ n : V, ∑ i : Fin M, (X (r + 1) n i).toNat
    have hS_anti : ∀ r, S (r + 1) ≤ S r := fun r ↦
      Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun i _ ↦
        Int.toNat_le_toNat (hX_anti (r + 1) (by omega) n i)
    obtain ⟨r₀, hr₀⟩ := exists_const_step_nat S hS_anti
    let k₀ := r₀ + 1
    have hk₀ : 1 ≤ k₀ := by omega
    have hx_eq_k0 : x (k₀ + 1) = x k₀ := by
      refine eq_of_sum_ancestors_eq (tree := tree) fun n i ↦ ?_
      have hle_term : ∀ n' i', (X (k₀ + 1) n' i').toNat ≤ (X k₀ n' i').toNat := fun n' i' ↦
        Int.toNat_le_toNat (hX_anti k₀ hk₀ n' i')
      have hdiff_zero : ∑ n' : V, ∑ i' : Fin M,
          ((X k₀ n' i').toNat - (X (k₀ + 1) n' i').toNat) = 0 := by
        have hadd : ∑ n' : V, ∑ i' : Fin M,
            (((X k₀ n' i').toNat - (X (k₀ + 1) n' i').toNat) + (X (k₀ + 1) n' i').toNat) =
            ∑ n' : V, ∑ i' : Fin M, (X k₀ n' i').toNat :=
          Finset.sum_congr rfl fun n' _ ↦ Finset.sum_congr rfl fun i' _ ↦
            Nat.sub_add_cancel (hle_term n' i')
        simp_rw [Finset.sum_add_distrib] at hadd
        have hr₀' : S r₀ = S (r₀ + 1) := hr₀.symm
        change (∑ n', ∑ i', (X k₀ n' i').toNat) =
          ∑ n', ∑ i', (X (k₀ + 1) n' i').toNat at hr₀'
        omega
      have hterm0 : (X k₀ n i).toNat - (X (k₀ + 1) n i).toNat = 0 := by
        have houter := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp
          hdiff_zero n (Finset.mem_univ n)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp
          houter i (Finset.mem_univ i)
      have hnat_eq : (X (k₀ + 1) n i).toNat = (X k₀ n i).toNat := by
        have := hle_term n i; omega
      have h1 := Int.toNat_of_nonneg (hX_nn (k₀ + 1) (by omega) n i)
      have h2 := Int.toNat_of_nonneg (hX_nn k₀ hk₀ n i)
      linarith [congrArg (Nat.cast (R := ℤ)) hnat_eq]
    have heta_le_k0 : ∀ n, eta (k₀ + 1) n ≤ eta k₀ n := fun n ↦ by
      rw [(hiter.2.2.2.2 k₀ hk₀).2.1]
      by_cases hlt : (tree.stage n).val + 1 < T
      · rw [P.algStep4Eta_of_lt _ _ _ hlt]
        refine Finset.sup'_le _ _ fun m hm ↦ ?_
        have hne : m ≠ tree.root := tree.ne_root_of_mem_children hm
        have hpar : tree.parent m = n := tree.parent_eq_of_mem_children hm
        have hc := ((hstep_props k₀ hk₀).1 m).1.2.2.1 hne
        rw [hx_eq_k0]
        rw [hpar] at hc
        change P.nodeStageCost (fun l i ↦ (x k₀ l i : ℝ)) (y k₀) m - u k₀ m ≤ eta k₀ n
        linarith [P.nodeStageCost_def (fun l i ↦ (x k₀ l i : ℝ)) (y k₀) m]
      · have hleaf : n ∈ tree.leaves := by
          rw [← not_not (a := n ∈ tree.leaves), tree.notMem_leaves_iff]; exact hlt
        rw [P.algStep4Eta_of_mem_leaves _ _ _ hleaf, (hstep_props k₀ hk₀).2.1 n hleaf]
    have hyk0_opt_next : ∀ n,
        P.IsNodeStep5Optimal (x (k₀ + 1)) (eta (k₀ + 1)) n (y k₀ n) (u k₀ n) := fun n ↦ by
      have hfeas_yk0 : P.IsNodeStep5Feasible (x (k₀ + 1)) (eta (k₀ + 1)) n (y k₀ n) (u k₀ n) := by
        rw [(hiter.2.2.2.2 k₀ hk₀).2.1, (hiter.2.2.2.2 k₀ hk₀).1]
        exact P.isNodeStep5Feasible_algStep4
          (fun m j ↦ ((hstep_props k₀ hk₀).1 m).1.2.1 j)
          (fun m i j ↦ ((hstep_props k₀ hk₀).1 m).1.2.2.2.1 i j)
          (fun m hm ↦ ((hstep_props k₀ hk₀).1 m).1.2.2.2.2 hm) n
      refine ⟨hfeas_yk0, fun yn' un' hfeas' ↦ ((hstep_props k₀ hk₀).1 n).2 yn' un' ?_⟩
      refine ⟨by simpa [hx_eq_k0] using hfeas'.1, hfeas'.2.1, fun hne ↦ ?_,
        hfeas'.2.2.2.1, hfeas'.2.2.2.2⟩
      have hc' := hfeas'.2.2.1 hne
      rw [hx_eq_k0] at hc'
      linarith [heta_le_k0 (tree.parent n)]
    have hyu_eq_k0 : y (k₀ + 1) = y k₀ ∧ u (k₀ + 1) = u k₀ := by
      have hsucc := hseq_succ k₀ hk₀
      have hcond : P.algStep4X (y k₀) = x k₀ ∧
          ∀ n, P.IsNodeStep5Optimal (P.algStep4X (y k₀))
            (P.algStep4Eta (P.algStep4X (y k₀)) (y k₀) (u k₀)) n (y k₀ n) (u k₀ n) := by
        rw [← (hiter.2.2.2.2 k₀ hk₀).1]
        rw [← (hiter.2.2.2.2 k₀ hk₀).2.1]
        exact ⟨hx_eq_k0, hyk0_opt_next⟩
      have hst : seq (k₀ + 1) =
          (P.algStep4X (y k₀), P.algStep4Eta (P.algStep4X (y k₀)) (y k₀) (u k₀), y k₀, u k₀) := by
        rw [hsucc]; dsimp only [nextState]; rw [ite_eq_left hcond]
      exact ⟨congrArg (fun s ↦ s.2.2.1) hst, congrArg (fun s ↦ s.2.2.2) hst⟩
    have hx_eq_k1 : x (k₀ + 2) = x (k₀ + 1) := by
      rw [(hiter.2.2.2.2 (k₀ + 1) (by omega)).1, hyu_eq_k0.1, ← (hiter.2.2.2.2 k₀ hk₀).1]
    have heta_eq_k1 : eta (k₀ + 2) = eta (k₀ + 1) := by
      rw [(hiter.2.2.2.2 (k₀ + 1) (by omega)).2.1, hx_eq_k1, hyu_eq_k0.1, hyu_eq_k0.2,
        ← (hiter.2.2.2.2 k₀ hk₀).2.1]
    have hyu_eq_k1 : y (k₀ + 2) = y (k₀ + 1) ∧ u (k₀ + 2) = u (k₀ + 1) := by
      have hsucc := hseq_succ (k₀ + 1) (by omega)
      have hcond : P.algStep4X (y (k₀ + 1)) = x (k₀ + 1) ∧
          ∀ n, P.IsNodeStep5Optimal (P.algStep4X (y (k₀ + 1)))
            (P.algStep4Eta (P.algStep4X (y (k₀ + 1))) (y (k₀ + 1)) (u (k₀ + 1))) n
              (y (k₀ + 1) n) (u (k₀ + 1) n) := by
        rw [← (hiter.2.2.2.2 (k₀ + 1) (by omega)).1]
        rw [← (hiter.2.2.2.2 (k₀ + 1) (by omega)).2.1, hx_eq_k1, heta_eq_k1]
        exact ⟨rfl, (hstep_props (k₀ + 1) (by omega)).1⟩
      have hst : seq (k₀ + 2) =
          (P.algStep4X (y (k₀ + 1)),
            P.algStep4Eta (P.algStep4X (y (k₀ + 1))) (y (k₀ + 1)) (u (k₀ + 1)),
            y (k₀ + 1), u (k₀ + 1)) := by
        rw [hsucc]; dsimp only [nextState]; rw [ite_eq_left hcond]
      exact ⟨congrArg (fun s ↦ s.2.2.1) hst, congrArg (fun s ↦ s.2.2.2) hst⟩
    have hdist_zero : approxIterDist x0 eta0 y0 u0 x eta y u (k₀ + 2) = 0 := by
      have hnot1 : ¬ k₀ + 2 ≤ 1 := by omega
      have hsub : k₀ + 2 - 1 = k₀ + 1 := by omega
      unfold approxIterDist
      rw [ite_eq_right hnot1, hsub, hx_eq_k1, heta_eq_k1, hyu_eq_k1.1, hyu_eq_k1.2]
      simp
    have hex_stop : ∃ K, 1 ≤ K ∧ approxIterDist x0 eta0 y0 u0 x eta y u K < ε :=
      ⟨k₀ + 2, by omega, by rwa [hdist_zero]⟩
    let K := Nat.find hex_stop
    have hK := Nat.find_spec hex_stop
    refine ⟨x K, eta K, y K, u K, Or.inr ⟨x0, eta0, y0, u0, x, eta, y, u, K,
      hint, hiter, hK.1, fun k hk1 hklt ↦ ?_, hK.2, rfl, rfl, rfl, rfl⟩⟩
    by_contra! hlt
    exact Nat.find_min hex_stop hklt ⟨hk1, hlt⟩

/-! ### Iteration monotonicity, optimality-gap bound, and approximation ratio -/

/-- Every iterate `(x^k, η^k, y^k, u^k)` (`k ≥ 1`) of `IsApproxAlgIterSequence` is feasible for
the integer risk-averse multistage model (`IsMSFeasible`). -/
theorem approxAlg_iter_feasible {x0 : V → Fin M → ℝ} {eta0 : V → ℝ}
    {y0 : V → Fin M → Fin N → ℝ} {u0 : V → ℝ}
    {x : ℕ → V → Fin M → ℤ} {eta : ℕ → V → ℝ}
    {y : ℕ → V → Fin M → Fin N → ℝ} {u : ℕ → V → ℝ}
    (hseq : P.IsApproxAlgIterSequence x0 eta0 y0 u0 x eta y u) {k : ℕ} (hk : 1 ≤ k) :
    P.IsMSFeasible (x k) (eta k) (y k) (u k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m with
  | zero =>
    refine P.isMSFeasible_of_isNodeStep5Feasible ?_ (fun n ↦ (hseq.2.2.2.1 n).1)
    rw [hseq.2.1]
    exact fun n i ↦ P.algStep4X_nonneg hseq.1.1.2.2.2.2.1 n i
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hstep := hseq.2.2.2.2 (m + 1) hm1
    refine P.isMSFeasible_of_isNodeStep5Feasible ?_ (fun n ↦ (hstep.2.2 n).1)
    rw [hstep.1]
    exact fun n i ↦ P.algStep4X_nonneg ih.2.2.2.2.1 n i

/-- Every iterate `(x^{k+1}, η^{k+1}, y^{k+1}, u^{k+1})` (`k ≥ 1`) provides an upper bound on the
optimal multistage value `P.zMSR`. -/
theorem zMSR_le_approxAlg_iter {x0 : V → Fin M → ℝ} {eta0 : V → ℝ}
    {y0 : V → Fin M → Fin N → ℝ} {u0 : V → ℝ}
    {x : ℕ → V → Fin M → ℤ} {eta : ℕ → V → ℝ}
    {y : ℕ → V → Fin M → Fin N → ℝ} {u : ℕ → V → ℝ}
    (hseq : P.IsApproxAlgIterSequence x0 eta0 y0 u0 x eta y u) {k : ℕ} (hk : 1 ≤ k) :
    P.zMSR ≤
      P.extensiveObj (fun n i ↦ (x (k + 1) n i : ℝ)) (eta (k + 1)) (y (k + 1)) (u (k + 1)) :=
  P.zMSR_le_of_feasible (P.approxAlg_iter_feasible hseq (by omega))

/-- Monotonicity across iterations: the objective value at iteration `k + 1` never exceeds the
objective value at iteration `k` for every `k ≥ 1`. -/
theorem approxAlg_iter_antitone {x0 : V → Fin M → ℝ} {eta0 : V → ℝ}
    {y0 : V → Fin M → Fin N → ℝ} {u0 : V → ℝ}
    {x : ℕ → V → Fin M → ℤ} {eta : ℕ → V → ℝ}
    {y : ℕ → V → Fin M → Fin N → ℝ} {u : ℕ → V → ℝ}
    (hseq : P.IsApproxAlgIterSequence x0 eta0 y0 u0 x eta y u) {k : ℕ} (hk : 1 ≤ k) :
    P.extensiveObj (fun n i ↦ (x (k + 1) n i : ℝ)) (eta (k + 1)) (y (k + 1)) (u (k + 1)) ≤
      P.extensiveObj (fun n i ↦ (x k n i : ℝ)) (eta k) (y k) (u k) := by
  have hfeask := P.approxAlg_iter_feasible hseq hk
  have hstep := hseq.2.2.2.2 k hk
  have hstep5 : P.extensiveObj (fun n i ↦ (x (k + 1) n i : ℝ)) (eta (k + 1))
      (y (k + 1)) (u (k + 1)) ≤
      P.extensiveObj (fun n i ↦ (x (k + 1) n i : ℝ)) (eta (k + 1)) (y k) (u k) := by
    refine P.extensiveObj_le_of_isNodeStep5Optimal hstep.2.2 fun n ↦ ?_
    rw [hstep.2.1, hstep.1]
    exact P.isNodeStep5Feasible_algStep4 hfeask.1 hfeask.2.2.2.2.1 hfeask.2.2.2.2.2 n
  have hstep4 : P.extensiveObj (fun n i ↦ (x (k + 1) n i : ℝ)) (eta (k + 1)) (y k) (u k) ≤
      P.extensiveObj (fun n i ↦ (x k n i : ℝ)) (eta k) (y k) (u k) := by
    rw [hstep.2.1, hstep.1]
    exact P.extensiveObj_algStep4_le (y k) (u k) (x k) (eta k)
      (fun n i ↦ Int.cast_nonneg_iff.mp (hfeask.2.2.2.1 n i)) hfeask.2.1 hfeask.2.2.1
  exact hstep5.trans hstep4

private lemma approxAlg_iter_le_one {x0 : V → Fin M → ℝ} {eta0 : V → ℝ}
    {y0 : V → Fin M → Fin N → ℝ} {u0 : V → ℝ}
    {x : ℕ → V → Fin M → ℤ} {eta : ℕ → V → ℝ}
    {y : ℕ → V → Fin M → Fin N → ℝ} {u : ℕ → V → ℝ}
    (hseq : P.IsApproxAlgIterSequence x0 eta0 y0 u0 x eta y u) {K : ℕ} (hK : 1 ≤ K) :
    P.extensiveObj (fun n i ↦ (x K n i : ℝ)) (eta K) (y K) (u K) ≤
      P.extensiveObj (fun n i ↦ (x 1 n i : ℝ)) (eta 1) (y 1) (u 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  clear hK
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact (P.approxAlg_iter_antitone hseq (by omega)).trans ih

/-- Every output `(xH, etaH, yH, uH)` of the approximation algorithm is multistage feasible. -/
theorem isMSFeasible_of_isApproxAlgOutput {ε : ℝ} {xH : V → Fin M → ℤ} {etaH : V → ℝ}
    {yH : V → Fin M → Fin N → ℝ} {uH : V → ℝ}
    (hout : P.IsApproxAlgOutput ε xH etaH yH uH) :
    P.IsMSFeasible xH etaH yH uH := by
  rcases hout with hopt | ⟨_, _, _, _, x, eta, y, u, K, _, hseq, hK, _, _, rfl, rfl, rfl, rfl⟩
  · exact hopt.1
  · exact P.approxAlg_iter_feasible hseq hK

/-- Nonnegativity of the optimality gap of any output of the approximation algorithm. -/
theorem approxAlg_gap_nonneg {ε : ℝ} {xH : V → Fin M → ℤ} {etaH : V → ℝ}
    {yH : V → Fin M → Fin N → ℝ} {uH : V → ℝ}
    (hout : P.IsApproxAlgOutput ε xH etaH yH uH) :
    0 ≤ P.extensiveObj (fun n i ↦ (xH n i : ℝ)) etaH yH uH - P.zMSR :=
  sub_nonneg.mpr (P.zMSR_le_of_feasible (P.isMSFeasible_of_isApproxAlgOutput hout))

private lemma sum_univ_eq_sum_stageNodes {M₀ : Type*} [AddCommMonoid M₀] (f : V → M₀) :
    ∑ n : V, f n = ∑ t : Fin T, ∑ n ∈ tree.stageNodes t, f n := by
  classical
  have huniv : (Finset.univ : Finset V) = Finset.univ.biUnion tree.stageNodes := by
    ext n; simp [ScenarioTree.mem_stageNodes_iff]
  conv_lhs => rw [huniv]
  refine Finset.sum_biUnion fun t₁ _ t₂ _ hne ↦ Finset.disjoint_left.mpr fun n h₁ h₂ ↦ hne ?_
  rw [← tree.mem_stageNodes_iff.mp h₁, tree.mem_stageNodes_iff.mp h₂]

private lemma sum_prob_tildeMaint_add_tildeLam :
    (∑ n : V, tree.prob n * ∑ i : Fin M, P.tildeMaint n i) +
      (∑ n : V, tree.prob n * (P.tildeLam n *
        (if h : (tree.stage n).val + 1 < T then
          ∑ i : Fin M, P.maintCost ⟨(tree.stage n).val + 1, h⟩ i
         else 0))) =
      ∑ t : Fin T, ∑ i : Fin M, P.maintCost t i := by
  classical
  conv_lhs =>
    rw [sum_univ_eq_sum_stageNodes (tree := tree)
      (fun n ↦ tree.prob n * ∑ i : Fin M, P.tildeMaint n i),
      sum_univ_eq_sum_stageNodes (tree := tree)
      (fun n ↦ tree.prob n * (P.tildeLam n *
        (if h : (tree.stage n).val + 1 < T then
          ∑ i : Fin M, P.maintCost ⟨(tree.stage n).val + 1, h⟩ i else 0)))]
  have hterm1 : ∀ t : Fin T,
      ∑ n ∈ tree.stageNodes t, tree.prob n * ∑ i : Fin M, P.tildeMaint n i =
        if t.val = 0 then ∑ i : Fin M, P.maintCost t i
        else (1 - P.lam t) * ∑ i : Fin M, P.maintCost t i := fun t ↦ by
    by_cases ht0 : t.val = 0
    · have ht_eq : t = ⟨0, tree.hT⟩ := Fin.ext ht0
      subst ht_eq
      simp [tree.stageNodes_zero, tree.prob_root, tree.stage_root]
    · have hcongr : ∀ n ∈ tree.stageNodes t,
          tree.prob n * ∑ i : Fin M, P.tildeMaint n i =
            tree.prob n * ((1 - P.lam t) * ∑ i : Fin M, P.maintCost t i) := fun n hn ↦ by
        have hst := tree.mem_stageNodes_iff.mp hn
        have hne : n ≠ tree.root := tree.ne_root_iff_stage_pos.mpr (by rw [hst]; omega)
        simp_rw [P.tildeMaint_of_ne_root hne, hst, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, tree.sum_stageNodes_prob, one_mul,
        ite_eq_right ht0]
  have hterm2 : ∀ t : Fin T,
      ∑ n ∈ tree.stageNodes t, tree.prob n * (P.tildeLam n *
        (if h : (tree.stage n).val + 1 < T then
          ∑ i : Fin M, P.maintCost ⟨(tree.stage n).val + 1, h⟩ i
         else 0)) =
        if h : t.val + 1 < T then
          P.lam ⟨t.val + 1, h⟩ * ∑ i : Fin M, P.maintCost ⟨t.val + 1, h⟩ i
        else 0 := fun t ↦ by
    by_cases hlt : t.val + 1 < T
    · have hcongr : ∀ n ∈ tree.stageNodes t,
          tree.prob n * (P.tildeLam n *
            (if h : (tree.stage n).val + 1 < T then
              ∑ i : Fin M, P.maintCost ⟨(tree.stage n).val + 1, h⟩ i
             else 0)) =
            tree.prob n * (P.lam ⟨t.val + 1, hlt⟩ *
              ∑ i : Fin M, P.maintCost ⟨t.val + 1, hlt⟩ i) := fun n hn ↦ by
        have hst := tree.mem_stageNodes_iff.mp hn
        have hn_lt : (tree.stage n).val + 1 < T := by rw [hst]; exact hlt
        have hfin : (⟨(tree.stage n).val + 1, hn_lt⟩ : Fin T) = ⟨t.val + 1, hlt⟩ :=
          Fin.ext (by simp [hst])
        rw [P.tildeLam_of_lt hn_lt, dite_eq_left hn_lt, hfin]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, tree.sum_stageNodes_prob, one_mul,
        dite_eq_left hlt]
    · rw [dite_eq_right hlt]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hst := tree.mem_stageNodes_iff.mp hn
      have hn_not : ¬ (tree.stage n).val + 1 < T := by rw [hst]; exact hlt
      rw [dite_eq_right hn_not, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm1 t, Finset.sum_congr rfl fun t _ ↦ hterm2 t]
  have hreindex : (∑ t : Fin T, if h : t.val + 1 < T then
        P.lam ⟨t.val + 1, h⟩ * ∑ i : Fin M, P.maintCost ⟨t.val + 1, h⟩ i else 0) =
      ∑ s : Fin T, if s.val = 0 then 0 else P.lam s * ∑ i : Fin M, P.maintCost s i := by
    let S₁ : Finset (Fin T) := Finset.univ.filter (fun t ↦ t.val + 1 < T)
    let S₂ : Finset (Fin T) := Finset.univ.filter (fun s ↦ s.val ≠ 0)
    have hlhs : (∑ t : Fin T, if h : t.val + 1 < T then
          P.lam ⟨t.val + 1, h⟩ * ∑ i : Fin M, P.maintCost ⟨t.val + 1, h⟩ i else 0) =
        ∑ t ∈ S₁.attach,
          P.lam ⟨t.val.val + 1, (Finset.mem_filter.mp t.prop).2⟩ *
            ∑ i : Fin M, P.maintCost ⟨t.val.val + 1, (Finset.mem_filter.mp t.prop).2⟩ i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T ↦ t.val + 1 < T)]
      have hz : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ ¬ t.val + 1 < T),
          (if h : t.val + 1 < T then
            P.lam ⟨t.val + 1, h⟩ * ∑ i : Fin M, P.maintCost ⟨t.val + 1, h⟩ i else 0) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ dite_eq_right (Finset.mem_filter.mp ht).2
      rw [hz, add_zero, ← Finset.sum_attach S₁]
      exact Finset.sum_congr rfl fun ⟨t, ht⟩ _ ↦ dite_eq_left (Finset.mem_filter.mp ht).2
    have hrhs : (∑ s : Fin T, if s.val = 0 then 0 else P.lam s * ∑ i : Fin M, P.maintCost s i) =
        ∑ s ∈ S₂, P.lam s * ∑ i : Fin M, P.maintCost s i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin T ↦ s.val ≠ 0)]
      have hz : ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ ¬ s.val ≠ 0),
          (if s.val = 0 then 0 else P.lam s * ∑ i : Fin M, P.maintCost s i) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ ite_eq_left (not_not.mp (Finset.mem_filter.mp hs).2)
      rw [hz, add_zero]
      exact Finset.sum_congr rfl fun s hs ↦ ite_eq_right (Finset.mem_filter.mp hs).2
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun t _ ↦ ⟨t.val.val + 1, (Finset.mem_filter.mp t.prop).2⟩)
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun a _ b _ hab ↦ Subtype.ext (Fin.ext (by
        have := congrArg Fin.val hab; dsimp at this; omega)))
      (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
    have hs0 : s.val ≠ 0 := (Finset.mem_filter.mp hs).2
    have hslt : (s.val - 1) + 1 < T := by have := s.isLt; omega
    let t₀ : Fin T := ⟨s.val - 1, by omega⟩
    have ht₀ : t₀ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hslt⟩
    exact ⟨⟨t₀, ht₀⟩, Finset.mem_attach _ _, Fin.ext (by dsimp [t₀]; omega)⟩
  rw [hreindex, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs0 : s.val = 0
  · simp [hs0]
  · simp only [hs0, ↓reduceIte]; ring

/-- Additive optimality-gap bound: for any output `(xH, etaH, yH, uH)` of the multistage
approximation algorithm, the excess cost over `P.zMSR` is bounded above by the sum of all unit
maintenance costs `∑ t, ∑ i, P.maintCost t i`. -/
theorem approxAlg_gap_le_sum_maintCost {ε : ℝ} {xH : V → Fin M → ℤ} {etaH : V → ℝ}
    {yH : V → Fin M → Fin N → ℝ} {uH : V → ℝ}
    (hout : P.IsApproxAlgOutput ε xH etaH yH uH) :
    P.extensiveObj (fun n i ↦ (xH n i : ℝ)) etaH yH uH - P.zMSR ≤
      ∑ t : Fin T, ∑ i : Fin M, P.maintCost t i := by
  rcases hout with hopt | ⟨x0, eta0, y0, u0, x, eta, y, u, K, _, hseq, hK, _, _, rfl, rfl, rfl, rfl⟩
  · have hle : P.extensiveObj (fun n i ↦ (xH n i : ℝ)) etaH yH uH ≤ P.zMSR :=
      hopt.extensiveObj_eq_zMSLP.trans_le P.zMSLP_le_zMSR
    have hsum_nn : 0 ≤ ∑ t : Fin T, ∑ i : Fin M, P.maintCost t i :=
      Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ P.maintCost_nonneg t i
    linarith
  · have hle_one := P.approxAlg_iter_le_one hseq hK
    have hstep5_1 : P.extensiveObj (fun n i ↦ (x 1 n i : ℝ)) (eta 1) (y 1) (u 1) ≤
        P.extensiveObj (fun n i ↦ (x 1 n i : ℝ)) (eta 1) y0 u0 := by
      refine P.extensiveObj_le_of_isNodeStep5Optimal hseq.2.2.2.1 fun n ↦ ?_
      rw [hseq.2.2.1, hseq.2.1]
      exact P.isNodeStep5Feasible_algStep4 hseq.1.1.1 hseq.1.1.2.2.2.2.1 hseq.1.1.2.2.2.2.2 n
    have hz0 : P.extensiveObj x0 eta0 y0 u0 ≤ P.zMSR :=
      hseq.1.extensiveObj_eq_zMSLP.trans_le P.zMSLP_le_zMSR
    have hgap1 : P.extensiveObj (fun n i ↦ (x K n i : ℝ)) (eta K) (y K) (u K) - P.zMSR ≤
        P.extensiveObj (fun n i ↦ (x 1 n i : ℝ)) (eta 1) y0 u0 -
          P.extensiveObj x0 eta0 y0 u0 := by linarith
    refine hgap1.trans ?_
    have hcum_diff : ∀ n i,
        ∑ m ∈ tree.ancestors n, (x 1 m i : ℝ) - ∑ m ∈ tree.ancestors n, x0 m i ≤ 1 := fun n i ↦ by
      rw [hseq.2.1, P.sum_ancestors_algStep4X]
      have hsup_le : (tree.ancestors n).sup' (tree.ancestors_nonempty n)
          (fun m ↦ (⌈P.reqCap m y0 i⌉ : ℝ)) ≤ (∑ m ∈ tree.ancestors n, x0 m i) + 1 := by
        refine Finset.sup'_le _ _ fun m hm ↦ ?_
        have hceil : (⌈P.reqCap m y0 i⌉ : ℝ) ≤ P.reqCap m y0 i + 1 := (Int.ceil_lt_add_one _).le
        have hcap := hseq.1.1.2.1 m i
        have hsub : ∑ l ∈ tree.ancestors m, x0 l i ≤ ∑ l ∈ tree.ancestors n, x0 l i :=
          Finset.sum_le_sum_of_subset_of_nonneg (tree.ancestors_subset_of_mem_ancestors hm)
            fun l _ _ ↦ hseq.1.1.2.2.2.1 l i
        linarith
      linarith
    have heta_diff : ∀ n : V, P.tildeLam n * (eta 1 n - eta0 n) ≤
        P.tildeLam n * (if h : (tree.stage n).val + 1 < T then
          ∑ i : Fin M, P.maintCost ⟨(tree.stage n).val + 1, h⟩ i else 0) := fun n ↦ by
      by_cases hlt : (tree.stage n).val + 1 < T
      · refine mul_le_mul_of_nonneg_left ?_ (P.tildeLam_nonneg n)
        rw [dite_eq_left hlt, hseq.2.2.1, P.algStep4Eta_of_lt _ y0 u0 hlt]
        have hsup_le : (tree.children n).sup' (tree.children_nonempty_of_lt hlt)
            (fun m ↦ P.nodeStageCost (fun l i ↦ (x 1 l i : ℝ)) y0 m - u0 m) ≤
            eta0 n + ∑ i : Fin M, P.maintCost ⟨(tree.stage n).val + 1, hlt⟩ i := by
          refine Finset.sup'_le _ _ fun m hm ↦ ?_
          have hne : m ≠ tree.root := tree.ne_root_of_mem_children hm
          have hpar : tree.parent m = n := tree.parent_eq_of_mem_children hm
          have hst : tree.stage m = ⟨(tree.stage n).val + 1, hlt⟩ :=
            Fin.ext (tree.stage_of_mem_children hm)
          have hc0 := hseq.1.1.2.2.1 m hne
          rw [hpar] at hc0
          have hg_diff : P.nodeStageCost (fun l i ↦ (x 1 l i : ℝ)) y0 m -
              P.nodeStageCost x0 y0 m ≤
              ∑ i : Fin M, P.maintCost ⟨(tree.stage n).val + 1, hlt⟩ i := by
            simp only [nodeStageCost_def, hst]
            have hsum_sub : (∑ i : Fin M, P.maintCost ⟨(tree.stage n).val + 1, hlt⟩ i *
                ∑ l ∈ tree.ancestors m, (x 1 l i : ℝ)) -
              (∑ i : Fin M, P.maintCost ⟨(tree.stage n).val + 1, hlt⟩ i *
                ∑ l ∈ tree.ancestors m, x0 l i) =
              ∑ i : Fin M, P.maintCost ⟨(tree.stage n).val + 1, hlt⟩ i *
                (∑ l ∈ tree.ancestors m, (x 1 l i : ℝ) - ∑ l ∈ tree.ancestors m, x0 l i) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
            have hle_sum : ∑ i : Fin M, P.maintCost ⟨(tree.stage n).val + 1, hlt⟩ i *
                (∑ l ∈ tree.ancestors m, (x 1 l i : ℝ) - ∑ l ∈ tree.ancestors m, x0 l i) ≤
                ∑ i : Fin M, P.maintCost ⟨(tree.stage n).val + 1, hlt⟩ i * 1 :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hcum_diff m i) (P.maintCost_nonneg _ i)
            simp only [mul_one] at hle_sum
            linarith
          linarith
        linarith
      · have hleaf : n ∈ tree.leaves := by
          rw [← not_not (a := n ∈ tree.leaves), tree.notMem_leaves_iff]; exact hlt
        simp [P.tildeLam_of_mem_leaves hleaf]
    have hobj_diff : P.extensiveObj (fun n i ↦ (x 1 n i : ℝ)) (eta 1) y0 u0 -
        P.extensiveObj x0 eta0 y0 u0 =
        (∑ n : V, tree.prob n * ∑ i : Fin M, P.tildeMaint n i *
          (∑ m ∈ tree.ancestors n, (x 1 m i : ℝ) - ∑ m ∈ tree.ancestors n, x0 m i)) +
        ∑ n : V, tree.prob n * (P.tildeLam n * (eta 1 n - eta0 n)) := by
      rw [P.extensiveObj_eq_add, P.extensiveObj_eq_add]
      have hcancel : ∀ a b c : ℝ, (a + c) - (b + c) = a - b := fun a b c ↦ by ring
      rw [hcancel, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hinner : (∑ i : Fin M, P.tildeMaint n i * ∑ m ∈ tree.ancestors n, (x 1 m i : ℝ)) -
          (∑ i : Fin M, P.tildeMaint n i * ∑ m ∈ tree.ancestors n, x0 m i) =
          ∑ i : Fin M, P.tildeMaint n i *
            (∑ m ∈ tree.ancestors n, (x 1 m i : ℝ) - ∑ m ∈ tree.ancestors n, x0 m i) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      calc tree.prob n *
            ((∑ i : Fin M, P.tildeMaint n i * ∑ m ∈ tree.ancestors n, (x 1 m i : ℝ)) +
              P.tildeLam n * eta 1 n) -
          tree.prob n *
            ((∑ i : Fin M, P.tildeMaint n i * ∑ m ∈ tree.ancestors n, x0 m i) +
              P.tildeLam n * eta0 n)
          = tree.prob n *
              ((∑ i : Fin M, P.tildeMaint n i * ∑ m ∈ tree.ancestors n, (x 1 m i : ℝ)) -
                (∑ i : Fin M, P.tildeMaint n i * ∑ m ∈ tree.ancestors n, x0 m i)) +
            tree.prob n * (P.tildeLam n * (eta 1 n - eta0 n)) := by ring
        _ = tree.prob n * (∑ i : Fin M, P.tildeMaint n i *
              (∑ m ∈ tree.ancestors n, (x 1 m i : ℝ) - ∑ m ∈ tree.ancestors n, x0 m i)) +
            tree.prob n * (P.tildeLam n * (eta 1 n - eta0 n)) := by rw [hinner]
    rw [hobj_diff, ← P.sum_prob_tildeMaint_add_tildeLam]
    refine add_le_add (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_
      (tree.prob_nonneg n)) (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
      (heta_diff n) (tree.prob_nonneg n))
    calc ∑ i : Fin M, P.tildeMaint n i *
          (∑ m ∈ tree.ancestors n, (x 1 m i : ℝ) - ∑ m ∈ tree.ancestors n, x0 m i)
        ≤ ∑ i : Fin M, P.tildeMaint n i * 1 :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hcum_diff n i) (P.tildeMaint_nonneg n i)
      _ = ∑ i : Fin M, P.tildeMaint n i := by simp

/-- Maximum first-stage unit service capacity `h_{max} = max_i h_{0, i}`. -/
noncomputable def hMax : ℝ :=
  (Finset.univ : Finset (Fin M)).sup' ⟨⟨0, P.hM⟩, Finset.mem_univ _⟩
    (fun i ↦ P.unitCap ⟨0, tree.hT⟩ i)

/-- Unfolding formula for `StochCapacityParams.hMax`. -/
lemma hMax_def :
    P.hMax =
      (Finset.univ : Finset (Fin M)).sup' ⟨⟨0, P.hM⟩, Finset.mem_univ _⟩
        (fun i ↦ P.unitCap ⟨0, tree.hT⟩ i) := by rfl

/-- Maximum unit maintenance cost `f_{t, max} = max_i f_{t, i}` in stage `t`. -/
noncomputable def fMax (t : Fin T) : ℝ :=
  (Finset.univ : Finset (Fin M)).sup' ⟨⟨0, P.hM⟩, Finset.mem_univ _⟩ (fun i ↦ P.maintCost t i)

/-- Unfolding formula for `StochCapacityParams.fMax`. -/
lemma fMax_def (t : Fin T) :
    P.fMax t =
      (Finset.univ : Finset (Fin M)).sup' ⟨⟨0, P.hM⟩, Finset.mem_univ _⟩
        (fun i ↦ P.maintCost t i) := by rfl

/-- Minimum unit maintenance cost `f_{t, min} = min_i f_{t, i}` in stage `t`. -/
noncomputable def fMin (t : Fin T) : ℝ :=
  (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, P.hM⟩, Finset.mem_univ _⟩ (fun i ↦ P.maintCost t i)

/-- Unfolding formula for `StochCapacityParams.fMin`. -/
lemma fMin_def (t : Fin T) :
    P.fMin t =
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, P.hM⟩, Finset.mem_univ _⟩
        (fun i ↦ P.maintCost t i) := by rfl

/-- Minimum unit operational cost `c_{t, min} = min_{i, j} c_{t, i, j}` in stage `t`. -/
noncomputable def cMin (t : Fin T) : ℝ :=
  (Finset.univ : Finset (Fin M × Fin N)).inf' ⟨(⟨0, P.hM⟩, ⟨0, P.hN⟩), Finset.mem_univ _⟩
    (fun p ↦ P.opCost t p.1 p.2)

/-- Unfolding formula for `StochCapacityParams.cMin`. -/
lemma cMin_def (t : Fin T) :
    P.cMin t =
      (Finset.univ : Finset (Fin M × Fin N)).inf' ⟨(⟨0, P.hM⟩, ⟨0, P.hN⟩), Finset.mem_univ _⟩
        (fun p ↦ P.opCost t p.1 p.2) := by rfl

/-- Minimum total customer demand `d_{t, min} = min_{n ∈ 𝒯_t} ∑_j d_{n, j}` across nodes in
stage `t`. -/
noncomputable def dMin (t : Fin T) : ℝ :=
  (tree.stageNodes t).inf' (tree.stageNodes_nonempty t) (fun n ↦ ∑ j : Fin N, P.demand n j)

/-- Unfolding formula for `StochCapacityParams.dMin`. -/
lemma dMin_def (t : Fin T) :
    P.dMin t =
      (tree.stageNodes t).inf' (tree.stageNodes_nonempty t)
        (fun n ↦ ∑ j : Fin N, P.demand n j) := by rfl

/-- Minimum total initial resource units `M_{min} = ⌈(∑_j d_{root, j}) / h_{max}⌉` required to
cover first-stage customer demand. -/
noncomputable def mMin : ℤ :=
  ⌈(∑ j : Fin N, P.demand tree.root j) / P.hMax⌉

/-- Unfolding formula for `StochCapacityParams.mMin`. -/
lemma mMin_def :
    P.mMin = ⌈(∑ j : Fin N, P.demand tree.root j) / P.hMax⌉ := by rfl

/-- Analytical lower bound `M_{min} ∑_t f_{t, min} + ∑_t c_{t, min} d_{t, min}` on `P.zMSR`. -/
noncomputable def approxLowerBound : ℝ :=
  (P.mMin : ℝ) * (∑ t : Fin T, P.fMin t) + ∑ t : Fin T, P.cMin t * P.dMin t

/-- Unfolding formula for `StochCapacityParams.approxLowerBound`. -/
lemma approxLowerBound_def :
    P.approxLowerBound =
      (P.mMin : ℝ) * (∑ t : Fin T, P.fMin t) + ∑ t : Fin T, P.cMin t * P.dMin t := by rfl

lemma hMax_pos : 0 < P.hMax :=
  (P.unitCap_pos ⟨0, tree.hT⟩ ⟨0, P.hM⟩).trans_le
    (Finset.le_sup' (fun i ↦ P.unitCap ⟨0, tree.hT⟩ i) (Finset.mem_univ ⟨0, P.hM⟩))

lemma fMax_nonneg (t : Fin T) : 0 ≤ P.fMax t :=
  (P.maintCost_nonneg t ⟨0, P.hM⟩).trans
    (Finset.le_sup' (fun i ↦ P.maintCost t i) (Finset.mem_univ ⟨0, P.hM⟩))

lemma fMin_nonneg (t : Fin T) : 0 ≤ P.fMin t :=
  Finset.le_inf' _ _ fun i _ ↦ P.maintCost_nonneg t i

lemma cMin_nonneg (t : Fin T) : 0 ≤ P.cMin t :=
  Finset.le_inf' _ _ fun p _ ↦ P.opCost_nonneg t p.1 p.2

lemma dMin_nonneg (t : Fin T) : 0 ≤ P.dMin t :=
  Finset.le_inf' _ _ fun n _ ↦ Finset.sum_nonneg fun j _ ↦ P.demand_nonneg n j

lemma mMin_nonneg : 0 ≤ P.mMin :=
  Int.ceil_nonneg (div_nonneg (Finset.sum_nonneg fun j _ ↦ P.demand_nonneg tree.root j)
    P.hMax_pos.le)

/-- Unconditional lower bound `P.approxLowerBound ≤ P.zMSR` for the risk-averse multistage optimal
objective value. -/
theorem approxLowerBound_le_zMSR : P.approxLowerBound ≤ P.zMSR := by
  obtain ⟨x, eta, y, u, hfeas, heq⟩ := P.isLeast_zMSR_set.1
  let xc : V → Fin M → ℝ := fun n i ↦ (x n i : ℝ)
  rw [← heq]
  refine le_trans ?_ (P.treeECRMObj_le_extensiveObj xc eta y u hfeas.2.2.1 hfeas.2.2.2.2.2)
  have hmMin_le : (P.mMin : ℝ) ≤ ∑ i : Fin M, (x tree.root i : ℝ) := by
    have hdem_le : ∑ j : Fin N, P.demand tree.root j ≤
        P.hMax * ∑ i : Fin M, (x tree.root i : ℝ) := by
      have h1 : ∑ j : Fin N, P.demand tree.root j = ∑ i : Fin M, ∑ j : Fin N, y tree.root i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (hfeas.1 tree.root j).symm
      rw [h1, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcap := (P.reqCap_le_iff tree.root y i
        (∑ m ∈ tree.ancestors tree.root, (x m i : ℝ))).mp (hfeas.2.1 tree.root i)
      simp only [tree.stage_root, tree.ancestors_root, Finset.sum_singleton] at hcap
      exact hcap.trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun i' ↦ P.unitCap ⟨0, tree.hT⟩ i') (Finset.mem_univ i))
        (hfeas.2.2.2.1 tree.root i))
    have hdiv : (∑ j : Fin N, P.demand tree.root j) / P.hMax ≤
        (∑ i : Fin M, x tree.root i : ℤ) := by
      rw [Int.cast_sum, div_le_iff₀ P.hMax_pos, mul_comm]
      exact hdem_le
    rw [← Int.cast_sum]
    exact_mod_cast Int.ceil_le.mpr hdiv
  let L : Fin T → ℝ := fun t ↦ (P.mMin : ℝ) * P.fMin t + P.cMin t * P.dMin t
  have hL_stage : ∀ m : V, L (tree.stage m) ≤ P.nodeStageCost xc y m := fun m ↦ by
    let t := tree.stage m
    have hmaint_ge : (P.mMin : ℝ) * P.fMin t ≤
        ∑ i : Fin M, P.maintCost t i * ∑ l ∈ tree.ancestors m, (x l i : ℝ) := by
      calc (P.mMin : ℝ) * P.fMin t
          ≤ (∑ i : Fin M, (x tree.root i : ℝ)) * P.fMin t :=
            mul_le_mul_of_nonneg_right hmMin_le (P.fMin_nonneg t)
        _ = ∑ i : Fin M, P.fMin t * (x tree.root i : ℝ) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        _ ≤ ∑ i : Fin M, P.maintCost t i * ∑ l ∈ tree.ancestors m, (x l i : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul
              (Finset.inf'_le (fun i' ↦ P.maintCost t i') (Finset.mem_univ i))
              (Finset.single_le_sum (fun l _ ↦ hfeas.2.2.2.1 l i) (tree.root_mem_ancestors m))
              (hfeas.2.2.2.1 tree.root i) (P.maintCost_nonneg t i)
    have hop_ge : P.cMin t * P.dMin t ≤ ∑ i : Fin M, ∑ j : Fin N, P.opCost t i j * y m i j := by
      calc P.cMin t * P.dMin t
          ≤ P.cMin t * ∑ j : Fin N, P.demand m j :=
            mul_le_mul_of_nonneg_left
              (Finset.inf'_le (fun n ↦ ∑ j : Fin N, P.demand n j)
                (tree.mem_stageNodes_iff.mpr rfl))
              (P.cMin_nonneg t)
        _ = ∑ i : Fin M, ∑ j : Fin N, P.cMin t * y m i j := by
            have hsum_y : ∑ j : Fin N, P.demand m j = ∑ i : Fin M, ∑ j : Fin N, y m i j := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (hfeas.1 m j).symm
            rw [hsum_y, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin M, ∑ j : Fin N, P.opCost t i j * y m i j :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right
                (Finset.inf'_le (fun p : Fin M × Fin N ↦ P.opCost t p.1 p.2)
                  (Finset.mem_univ (i, j)))
                (hfeas.2.2.2.2.1 m i j)
    exact add_le_add hmaint_ge hop_ge
  have hcond_ge : ∀ n ∈ tree.nonLeaves,
      ∀ hlt : (tree.stage n).val + 1 < T,
        L ⟨(tree.stage n).val + 1, hlt⟩ ≤ P.nodeCondRisk xc y n := by
    intro n _ hlt
    have _ : Nonempty (tree.children n) := (tree.children_nonempty_of_lt hlt).coe_sort
    let t' : Fin T := ⟨(tree.stage n).val + 1, hlt⟩
    rw [P.nodeCondRisk_of_lt xc y hlt]
    have hexp_ge :
        L t' ≤ ∑ m : tree.children n, tree.condProb n m * P.nodeStageCost xc y m.val := by
      have hprob := tree.isProbDist_condProb hlt
      calc L t' = (∑ m : tree.children n, tree.condProb n m) * L t' := by
            rw [hprob.sum_eq_one, one_mul]
        _ = ∑ m : tree.children n, tree.condProb n m * L t' := Finset.sum_mul _ _ _
        _ ≤ ∑ m : tree.children n, tree.condProb n m * P.nodeStageCost xc y m.val :=
            Finset.sum_le_sum fun m _ ↦ by
              have hst : tree.stage m.val = t' := Fin.ext (tree.stage_of_mem_children m.prop)
              exact mul_le_mul_of_nonneg_left (hst ▸ hL_stage m.val) (hprob.nonneg m)
    have hcvar_ge : L t' ≤ ProbabilityTheory.finCVaR (tree.condProb n) (P.alpha t')
        (fun m : tree.children n ↦ P.nodeStageCost xc y m.val) :=
      hexp_ge.trans (sum_mul_le_finCVaR (tree.isProbDist_condProb hlt) (P.alpha_mem t') _)
    nlinarith [P.one_sub_lam_nonneg t', P.lam_nonneg t']
  have hsum_L : P.approxLowerBound = L ⟨0, tree.hT⟩ +
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val ≠ 0), L s := by
    rw [approxLowerBound, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin T ↦ s.val ≠ 0)]
    have hzero_set : Finset.univ.filter (fun s : Fin T ↦ ¬ s.val ≠ 0) = {⟨0, tree.hT⟩} := by
      ext s; simp [Fin.ext_iff]
    rw [hzero_set, Finset.sum_singleton, add_comm]
  rw [hsum_L, P.treeECRMObj_def]
  refine add_le_add (by simpa [tree.stage_root] using hL_stage tree.root) ?_
  have hpart : ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val ≠ 0), L s =
      ∑ s ∈ (Finset.univ.filter (fun s : Fin T ↦ s.val ≠ 0)).attach,
        ∑ n ∈ tree.stageNodes ⟨s.val.val - 1, by have := s.val.isLt; omega⟩,
          tree.prob n * L s.val := by
    rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun ⟨s, hs⟩ _ ↦ ?_
    rw [← Finset.sum_mul, tree.sum_stageNodes_prob, one_mul]
  rw [hpart]
  -- Embed disjoint stageNode slices into `tree.nonLeaves`
  let S₂ := Finset.univ.filter (fun s : Fin T ↦ s.val ≠ 0)
  have hbi : ∑ s ∈ S₂.attach,
        ∑ n ∈ tree.stageNodes ⟨s.val.val - 1, by have := s.val.isLt; omega⟩,
          tree.prob n * L s.val ≤
      ∑ s ∈ S₂.attach,
        ∑ n ∈ tree.stageNodes ⟨s.val.val - 1, by have := s.val.isLt; omega⟩,
          tree.prob n * P.nodeCondRisk xc y n := by
    refine Finset.sum_le_sum fun ⟨s, hs⟩ _ ↦ Finset.sum_le_sum fun n hn ↦ ?_
    have hs0 : s.val ≠ 0 := (Finset.mem_filter.mp hs).2
    have hst := tree.mem_stageNodes_iff.mp hn
    have hlt : (tree.stage n).val + 1 < T := by rw [hst]; dsimp; have := s.isLt; omega
    have hn_nl : n ∈ tree.nonLeaves := tree.mem_nonLeaves_iff.mpr hlt
    have hs_eq : (⟨(tree.stage n).val + 1, hlt⟩ : Fin T) = s := Fin.ext (by simp [hst]; omega)
    exact mul_le_mul_of_nonneg_left (hs_eq ▸ hcond_ge n hn_nl hlt) (tree.prob_nonneg n)
  refine hbi.trans ?_
  classical
  rw [← Finset.sum_biUnion fun s₁ _ s₂ _ hne ↦ Finset.disjoint_left.mpr fun n h₁ h₂ ↦ hne ?_]
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun n _ _ ↦ ?_
    · rcases Finset.mem_biUnion.mp hn with ⟨⟨s, hs⟩, _, hns⟩
      have hs0 : s.val ≠ 0 := (Finset.mem_filter.mp hs).2
      have hst := tree.mem_stageNodes_iff.mp hns
      exact tree.mem_nonLeaves_iff.mpr (by rw [hst]; dsimp; have := s.isLt; omega)
    · -- Node conditional risk is nonnegative for nonnegative `(x, y)`
      have hlt : (tree.stage n).val + 1 < T := tree.mem_nonLeaves_iff.mp ‹_›
      have _ : Nonempty (tree.children n) := (tree.children_nonempty_of_lt hlt).coe_sort
      let t' : Fin T := ⟨(tree.stage n).val + 1, hlt⟩
      refine mul_nonneg (tree.prob_nonneg n) ?_
      have hL_nn : 0 ≤ L t' := add_nonneg
        (mul_nonneg (by exact_mod_cast P.mMin_nonneg) (P.fMin_nonneg t'))
        (mul_nonneg (P.cMin_nonneg t') (P.dMin_nonneg t'))
      exact hL_nn.trans (hcond_ge n ‹_› hlt)
  · have hs₁ : s₁.val.val ≠ 0 := (Finset.mem_filter.mp s₁.prop).2
    have hs₂ : s₂.val.val ≠ 0 := (Finset.mem_filter.mp s₂.prop).2
    have hst₁ := tree.mem_stageNodes_iff.mp h₁
    have hst₂ := tree.mem_stageNodes_iff.mp h₂
    have heq := hst₁.symm.trans hst₂
    have hv := congrArg Fin.val heq
    dsimp at hv
    exact Subtype.ext (Fin.ext (by omega))

/-- Multiplicative approximation ratio of the multistage approximation algorithm: whenever
`0 < P.approxLowerBound`, every output `(xH, etaH, yH, uH)` achieves ratio at most
`1 + (M * ∑ t, P.fMax t) / P.approxLowerBound`. -/
theorem approxAlg_ratio_le {ε : ℝ} {xH : V → Fin M → ℤ} {etaH : V → ℝ}
    {yH : V → Fin M → Fin N → ℝ} {uH : V → ℝ}
    (hout : P.IsApproxAlgOutput ε xH etaH yH uH) (hLB : 0 < P.approxLowerBound) :
    P.extensiveObj (fun n i ↦ (xH n i : ℝ)) etaH yH uH / P.zMSR ≤
      1 + ((M : ℝ) * ∑ t : Fin T, P.fMax t) / P.approxLowerBound := by
  have hz_pos : 0 < P.zMSR := hLB.trans_le P.approxLowerBound_le_zMSR
  have hgap := P.approxAlg_gap_le_sum_maintCost hout
  have hmaint_ub : ∑ t : Fin T, ∑ i : Fin M, P.maintCost t i ≤
      (M : ℝ) * ∑ t : Fin T, P.fMax t := by
    calc ∑ t : Fin T, ∑ i : Fin M, P.maintCost t i
        ≤ ∑ t : Fin T, ∑ _i : Fin M, P.fMax t :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦
            Finset.le_sup' (fun i' ↦ P.maintCost t i') (Finset.mem_univ i)
      _ = (M : ℝ) * ∑ t : Fin T, P.fMax t := by
          simp [Finset.sum_const, Finset.mul_sum]
  have hnum_nn : 0 ≤ (M : ℝ) * ∑ t : Fin T, P.fMax t :=
    (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ P.maintCost_nonneg t i).trans hmaint_ub
  calc P.extensiveObj (fun n i ↦ (xH n i : ℝ)) etaH yH uH / P.zMSR
      = 1 + (P.extensiveObj (fun n i ↦ (xH n i : ℝ)) etaH yH uH - P.zMSR) / P.zMSR := by
          field_simp [hz_pos.ne']; ring
    _ ≤ 1 + ((M : ℝ) * ∑ t : Fin T, P.fMax t) / P.zMSR := by
          refine add_le_add_right ?_ 1
          exact div_le_div_of_nonneg_right (hgap.trans hmaint_ub) hz_pos.le
    _ ≤ 1 + ((M : ℝ) * ∑ t : Fin T, P.fMax t) / P.approxLowerBound := by
          refine add_le_add_right ?_ 1
          exact div_le_div_of_nonneg_left hnum_nn hLB P.approxLowerBound_le_zMSR

end StochCapacityParams

end Papers.arxiv_2411_01370
