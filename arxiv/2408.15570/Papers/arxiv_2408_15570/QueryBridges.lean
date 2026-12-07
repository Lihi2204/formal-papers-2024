module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Direct sum theorems beyond
   query complexity", arXiv:2408.15570v1, https://arxiv.org/abs/2408.15570, DOI:
   https://doi.org/10.1109/ISIT63088.2025.11195428. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.AndOrTree.Randomized
public import Papers.arxiv_2408_15570.ClassicalCounterexamples
import Mathlib.Data.Fintype.Pi

/-!
# Boolean Query Complexity Bridges, Small-Error Derandomization, and Constant-Error Direct Sum

This module formalizes the classical Boolean query-complexity embeddings, exact `CslibFrontier`
isomorphisms, Appendix A small-error derandomization, and Section 1 Corollary 2 of Daiki Suruga,
*Direct sum theorems beyond query complexity* (`arXiv:2408.15570v1`):

## Main definitions

* `Papers.arxiv_2408_15570.boolQueryOracle`, `Papers.arxiv_2408_15570.queryRandProblem`:
  embedding of any Boolean function `f : (ι → Bool) → Bool` into a classical randomized oracle
  problem `P_R = (F_Θ, N_Θ)` (`Preliminaries.tex:130–137`).
* `Papers.arxiv_2408_15570.ofDecisionTree`, `Papers.arxiv_2408_15570.toDecisionTree`,
  `Papers.arxiv_2408_15570.ofRandomizedDecisionTree`,
  `Papers.arxiv_2408_15570.toRandomizedDecisionTree`: mutual depth-, cost-, and error-preserving
  translations between `OracleAlg` and `Cslib.RandomizedDecisionTree`.

## Main results

* `Papers.arxiv_2408_15570.worst_queryRandProblem_eq_randomizedComplexity`,
  `Papers.arxiv_2408_15570.worst_zero_queryRandProblem_eq_complexity`,
  `Papers.arxiv_2408_15570.exp_zero_queryRandProblem_eq_zeroErrorComplexity`: exact 1:1
  identities `R([f, ε]) = Cslib.QueryComplexity.randomizedComplexity ε f`,
  `R([f, 0]) = Cslib.DecisionTree.complexity f`, and
  `R̄([f, 0]) = Cslib.QueryComplexity.zeroErrorComplexity f`.
* `Papers.arxiv_2408_15570.prop_appendix_cont`,
  `Papers.arxiv_2408_15570.prop_appendix_cont_fin` (`Appendix.tex:3–5`): for
  `0 ≤ ε < 1 / 2 ^ k`, `R([f, ε]) = R([f, 0]) = Det(f)`.
* `Papers.arxiv_2408_15570.worst_one_third_le_75_mul_exp`,
  `Papers.arxiv_2408_15570.cor_direct_sum_one_third` (`Introduction.tex:180–187`, Corollary 2):
  for every Boolean function `f` and `n : ℕ`, `(1 / 75) · n · R([f, 1/3]) ≤ R([f^n, 1/3])`.
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter MeasureTheory Topology
open scoped ENNReal NNReal

/-! ### Part 1: Embedding Boolean Query Complexity and Exact `CslibFrontier` Bridges -/

/-- Canonical equivalence `DFin 2 ≃ Bool` (`⟨0⟩ ↦ false`, `⟨1⟩ ↦ true`). -/
def boolOfDFin2 : DFin 2 ≃ Bool where
  toFun x := decide (x.ofDFin.val = 1)
  invFun b := if b then ⟨1⟩ else ⟨0⟩
  left_inv := fun ⟨i⟩ ↦ by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

/-- Canonical equivalence `(ι → DFin 2) ≃ (ι → Bool)` between compact metric parameter tuples and
Boolean input assignments. -/
@[expose] def boolAssignmentEquiv (ι : Type*) : (ι → DFin 2) ≃ (ι → Bool) where
  toFun θ i := boolOfDFin2 (θ i)
  invFun x i := boolOfDFin2.symm (x i)
  left_inv θ := funext fun i ↦ boolOfDFin2.symm_apply_apply (θ i)
  right_inv x := funext fun i ↦ boolOfDFin2.apply_symm_apply (x i)

/-- Coordinate evaluation of `boolAssignmentEquiv`. -/
@[simp]
theorem boolAssignmentEquiv_apply (ι : Type*) (θ : ι → DFin 2) (i : ι) :
    boolAssignmentEquiv ι θ i = boolOfDFin2 (θ i) := rfl

/-- Encode a Boolean value `b : Bool` as `0` or `e_0` in `ℝ^1` (`Preliminaries.tex:133`). -/
noncomputable def boolOutVec (b : Bool) : EuclideanSpace ℝ (Fin 1) :=
  if b then EuclideanSpace.single 0 (1 : ℝ) else 0

/-- Decode a vector `v ∈ ℝ^1` to `Bool` by testing `v = e_0`. -/
noncomputable def vecToBool (v : EuclideanSpace ℝ (Fin 1)) : Bool :=
  decide (v = EuclideanSpace.single 0 (1 : ℝ))

/-- Decoding `boolOutVec b` recovers `b`. -/
@[simp]
theorem vecToBool_boolOutVec (b : Bool) : vecToBool (boolOutVec b) = b := by
  have h01 : (0 : EuclideanSpace ℝ (Fin 1)) ≠ EuclideanSpace.single 0 (1 : ℝ) := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp at this
  cases b
  · simp [vecToBool, boolOutVec, h01]
  · simp [vecToBool, boolOutVec]

private theorem vecToBool_eq_of_mem_singleton {v : EuclideanSpace ℝ (Fin 1)} {b : Bool}
    (hv : v ∈ ({boolOutVec b} : Set (EuclideanSpace ℝ (Fin 1)))) : vecToBool v = b := by
  rw [Set.mem_singleton_iff.mp hv, vecToBool_boolOutVec]

/-- Deterministic coordinate-bit query oracle `N_Θ` on `Θ = ι → DFin 2`
(`Preliminaries.tex:136`). -/
@[expose] noncomputable def boolQueryOracle (ι : Type*) :
    ClassicalOracle (ι → DFin 2) ι Bool where
  prob θ i y := if boolOfDFin2 (θ i) = y then 1 else 0
  prob_nonneg _ _ _ := by split_ifs <;> norm_num
  sum_prob θ i := by simp
  continuous_prob i y := by
    let g : DFin 2 → ℝ := fun z ↦ if boolOfDFin2 z = y then 1 else 0
    have hg : Continuous g := continuous_of_discreteTopology
    exact hg.comp (continuous_apply i)

/-- Transition probability of `boolQueryOracle`. -/
@[simp]
theorem boolQueryOracle_prob (ι : Type*) (θ : ι → DFin 2) (i : ι) (y : Bool) :
    (boolQueryOracle ι).prob θ i y = if boolOfDFin2 (θ i) = y then 1 else 0 := rfl

/-- The Boolean coordinate query oracle is deterministic. -/
theorem isDeterministic_boolQueryOracle (ι : Type*) :
    (boolQueryOracle ι).IsDeterministic := by
  intro θ i y
  simp only [boolQueryOracle_prob]
  split_ifs <;> simp

/-- Embed an upstream `Cslib.DecisionTree ι Bool` into an `OracleTree ι Bool ℝ^1`. -/
noncomputable def ofDecisionTree {ι : Type*} :
    Cslib.DecisionTree ι Bool → OracleTree ι Bool (EuclideanSpace ℝ (Fin 1))
  | .leaf b => .leaf (boolOutVec b)
  | .node i t₀ t₁ => .query i fun b ↦ cond b (ofDecisionTree t₁) (ofDecisionTree t₀)

/-- Project an `OracleTree ι Bool ℝ^1` to an upstream `Cslib.DecisionTree ι Bool`. -/
noncomputable def toDecisionTree {ι : Type*} :
    OracleTree ι Bool (EuclideanSpace ℝ (Fin 1)) → Cslib.DecisionTree ι Bool
  | .leaf v => .leaf (vecToBool v)
  | .query i next => .node i (toDecisionTree (next false)) (toDecisionTree (next true))

/-- Embedding a `Cslib.DecisionTree` preserves worst-case depth. -/
@[simp]
theorem depth_ofDecisionTree {ι : Type*} (t : Cslib.DecisionTree ι Bool) :
    (ofDecisionTree t).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [ofDecisionTree, OracleTree.depth_query, Cslib.DecisionTree.depth_node]
    have hu : (univ : Finset Bool) = {false, true} := by ext b; cases b <;> simp
    rw [hu, sup_insert, sup_singleton]
    simp [ih₀, ih₁]

/-- Projecting an `OracleTree` to a `Cslib.DecisionTree` preserves worst-case depth. -/
@[simp]
theorem depth_toDecisionTree {ι : Type*} (u : OracleTree ι Bool (EuclideanSpace ℝ (Fin 1))) :
    (toDecisionTree u).depth = u.depth := by
  induction u with
  | leaf _ => rfl
  | query i next ih =>
    simp only [toDecisionTree, Cslib.DecisionTree.depth_node, OracleTree.depth_query]
    have hu : (univ : Finset Bool) = {false, true} := by ext b; cases b <;> simp
    rw [hu, sup_insert, sup_singleton]
    simp [ih]

/-- Pointwise expected query cost of `ofDecisionTree t` equals `t.cost`. -/
theorem expectedCost_ofDecisionTree {ι : Type*} (t : Cslib.DecisionTree ι Bool)
    (θ : ι → DFin 2) :
    (ofDecisionTree t).expectedCost (boolQueryOracle ι) θ =
      (t.cost (boolAssignmentEquiv ι θ) : ℝ) := by
  induction t with
  | leaf _ => simp [ofDecisionTree]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases h : boolOfDFin2 (θ i)
    · simp [ofDecisionTree, boolQueryOracle_prob,
        Cslib.DecisionTree.cost_node, boolAssignmentEquiv_apply, h, ih₀, add_comm]
    · simp [ofDecisionTree, boolQueryOracle_prob,
        Cslib.DecisionTree.cost_node, boolAssignmentEquiv_apply, h, ih₁, add_comm]

/-- Pointwise query cost of `toDecisionTree u` equals `u.expectedCost`. -/
theorem cost_toDecisionTree {ι : Type*} (u : OracleTree ι Bool (EuclideanSpace ℝ (Fin 1)))
    (θ : ι → DFin 2) :
    ((toDecisionTree u).cost (boolAssignmentEquiv ι θ) : ℝ) =
      u.expectedCost (boolQueryOracle ι) θ := by
  induction u with
  | leaf _ => simp [toDecisionTree]
  | query i next ih =>
    cases h : boolOfDFin2 (θ i)
    · simp only [toDecisionTree, Cslib.DecisionTree.cost_node, OracleTree.expectedCost_query,
        Fintype.sum_bool, boolQueryOracle_prob, boolAssignmentEquiv_apply, h,
        Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, Bool.cond_false,
        Nat.cast_add, Nat.cast_one, zero_add]
      rw [ih false, add_comm]
    · simp only [toDecisionTree, Cslib.DecisionTree.cost_node, OracleTree.expectedCost_query,
        Fintype.sum_bool, boolQueryOracle_prob, boolAssignmentEquiv_apply, h,
        ↓reduceIte, Bool.true_eq_false, zero_mul, one_mul, Bool.cond_true,
        Nat.cast_add, Nat.cast_one, add_zero]
      rw [ih true, add_comm]

/-- Pointwise error probability of `ofDecisionTree t` against any Boolean target `g : Θ → Bool`
under any deterministic oracle `N` whose bit responses match `x : Θ → ι → Bool`. -/
theorem errorProb_ofDecisionTree_gen {Θ ι : Type*} [TopologicalSpace Θ]
    {N : ClassicalOracle Θ ι Bool} {x : Θ → ι → Bool}
    (hN : ∀ θ i y, N.prob θ i y = if x θ i = y then 1 else 0)
    (t : Cslib.DecisionTree ι Bool) (g : Θ → Bool) (θ : Θ) :
    (ofDecisionTree t).errorProb N (fun θ' ↦ ({boolOutVec (g θ')} : Set _)) θ =
      if t.eval (x θ) = g θ then 0 else 1 := by
  classical
  induction t with
  | leaf b =>
    rw [ofDecisionTree, OracleTree.errorProb_leaf]
    have hinj : ∀ b₁ b₂ : Bool, boolOutVec b₁ = boolOutVec b₂ ↔ b₁ = b₂ := fun b₁ b₂ ↦
      ⟨fun h ↦ by simpa using congrArg vecToBool h, fun h ↦ h ▸ rfl⟩
    by_cases hb : b = g θ <;> simp [hb, hinj]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases h : x θ i
    · simp [ofDecisionTree, OracleTree.errorProb_query, hN,
        Cslib.DecisionTree.eval_node, h, ih₀]
    · simp [ofDecisionTree, OracleTree.errorProb_query, hN,
        Cslib.DecisionTree.eval_node, h, ih₁]

/-- Pointwise error probability of `ofDecisionTree t` for `boolQueryOracle ι`. -/
theorem errorProb_ofDecisionTree {ι : Type*} (t : Cslib.DecisionTree ι Bool)
    (f : (ι → Bool) → Bool) (θ : ι → DFin 2) :
    (ofDecisionTree t).errorProb (boolQueryOracle ι)
      (fun θ' ↦ ({boolOutVec (f (boolAssignmentEquiv ι θ'))} : Set _)) θ =
      if t.eval (boolAssignmentEquiv ι θ) = f (boolAssignmentEquiv ι θ) then 0 else 1 :=
  errorProb_ofDecisionTree_gen (fun _ _ _ ↦ rfl) t (fun θ' ↦ f (boolAssignmentEquiv ι θ')) θ

/-- Pointwise evaluation error of `toDecisionTree u` is bounded by `u.errorProb`. -/
theorem eval_error_le_errorProb_toDecisionTree {ι : Type*}
    (u : OracleTree ι Bool (EuclideanSpace ℝ (Fin 1)))
    (f : (ι → Bool) → Bool) (θ : ι → DFin 2) :
    (if (toDecisionTree u).eval (boolAssignmentEquiv ι θ) = f (boolAssignmentEquiv ι θ)
      then (0 : ℝ) else 1) ≤
      u.errorProb (boolQueryOracle ι)
        (fun θ' ↦ ({boolOutVec (f (boolAssignmentEquiv ι θ'))} : Set _)) θ := by
  classical
  induction u with
  | leaf v =>
    rw [toDecisionTree, Cslib.DecisionTree.eval_leaf, OracleTree.errorProb_leaf]
    by_cases hmem : v ∈ ({boolOutVec (f (boolAssignmentEquiv ι θ))} : Set _)
    · rw [vecToBool_eq_of_mem_singleton hmem]
      simp [hmem]
    · simp only [hmem, ↓reduceIte]
      split_ifs <;> norm_num
  | query i next ih =>
    cases h : boolOfDFin2 (θ i)
    · simpa [toDecisionTree, Cslib.DecisionTree.eval_node, OracleTree.errorProb_query,
        Fintype.sum_bool, boolQueryOracle_prob, boolAssignmentEquiv_apply, h] using ih false
    · simpa [toDecisionTree, Cslib.DecisionTree.eval_node, OracleTree.errorProb_query,
        Fintype.sum_bool, boolQueryOracle_prob, boolAssignmentEquiv_apply, h] using ih true

/-- Classical randomized oracle problem `P_R` associated with a Boolean function
`f : (ι → Bool) → Bool` (`Preliminaries.tex:130–137`). -/
@[expose] noncomputable def queryRandProblem {ι : Type} [Fintype ι]
    (f : (ι → Bool) → Bool) : RandProblem (ι → DFin 2) ι Bool 1 where
  target θ := {boolOutVec (f (boolAssignmentEquiv ι θ))}
  measurableSet_target := by
    have heq : {p : (ι → DFin 2) × EuclideanSpace ℝ (Fin 1) |
        p.2 ∈ ({boolOutVec (f (boolAssignmentEquiv ι p.1))} : Set _)} =
        ⋃ θ : ι → DFin 2, ({θ} : Set (ι → DFin 2)) ×ˢ
          ({boolOutVec (f (boolAssignmentEquiv ι θ))} : Set _) := by
      ext ⟨θ, v⟩; simp [eq_comm]
    rw [heq]
    exact MeasurableSet.iUnion fun θ ↦
      (measurableSet_singleton θ).prod (measurableSet_singleton _)
  oracle := boolQueryOracle ι
  feasible_pos ε hε := by
    obtain ⟨t, ht, _⟩ := Cslib.DecisionTree.exists_computes f
    refine ⟨ClassicalAlg.ofTree (ofDecisionTree t), fun θ ↦ ?_⟩
    rw [errorProbAt_ofTree, errorProb_ofDecisionTree, ht (boolAssignmentEquiv ι θ)]
    simp [hε.le]

@[simp] theorem queryRandProblem_oracle {ι : Type} [Fintype ι] (f : (ι → Bool) → Bool) :
    (queryRandProblem f).oracle = boolQueryOracle ι := rfl

@[simp] theorem queryRandProblem_target {ι : Type} [Fintype ι] (f : (ι → Bool) → Bool)
    (θ : ι → DFin 2) :
    (queryRandProblem f).target θ = {boolOutVec (f (boolAssignmentEquiv ι θ))} := rfl

/-- Convert an upstream `Cslib.RandomizedDecisionTree ι Bool` into an `OracleAlg` for
`queryRandProblem f`. -/
noncomputable def ofRandomizedDecisionTree {ι : Type}
    (μ : Cslib.RandomizedDecisionTree ι Bool) :
    OracleAlg (ι → DFin 2) ι Bool (EuclideanSpace ℝ (Fin 1)) := by
  classical
  have hne : μ.weights.support.Nonempty := μ.support_weights_nonempty
  have : NeZero μ.weights.support.card := ⟨(Finset.card_pos.mpr hne).ne'⟩
  let e : Fin μ.weights.support.card ≃ μ.weights.support := μ.weights.support.equivFin.symm
  let πs : Fin μ.weights.support.card →
      OracleAlg (ι → DFin 2) ι Bool (EuclideanSpace ℝ (Fin 1)) :=
    fun j ↦ ClassicalAlg.ofTree (ofDecisionTree (e j).1)
  let ws : Fin μ.weights.support.card → ℝ := fun j ↦ μ.weights (e j).1
  have hws0 : ∀ j, 0 ≤ ws j := fun j ↦ μ.weights_nonneg (e j).1
  have hws1 : ∑ j, ws j = 1 := by
    rw [Equiv.sum_comp e (fun t : μ.weights.support ↦ μ.weights t.1),
      Finset.sum_coe_sort μ.weights.support]
    exact μ.total
  exact ClassicalAlg.mixFin πs ws hws0 hws1

private theorem ofRandomizedDecisionTree_specs {ι : Type} [Fintype ι]
    (μ : Cslib.RandomizedDecisionTree ι Bool) (f : (ι → Bool) → Bool) :
    (ofRandomizedDecisionTree μ).worstCost ≤ μ.depth ∧
      (∀ θ : ι → DFin 2,
        (ofRandomizedDecisionTree μ).expectedCostAt (boolQueryOracle ι) θ =
          μ.expectedCost (boolAssignmentEquiv ι θ)) ∧
      (∀ θ : ι → DFin 2,
        (ofRandomizedDecisionTree μ).errorProbAt (boolQueryOracle ι)
          (queryRandProblem f).target θ =
          μ.errorProb f (boolAssignmentEquiv ι θ)) := by
  classical
  have : NeZero μ.weights.support.card := ⟨(Finset.card_pos.mpr μ.support_weights_nonempty).ne'⟩
  refine ⟨?_, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · refine (ClassicalAlg.worstCost_le_bound _).trans ?_
    change (Finset.univ.sup fun j : Fin μ.weights.support.card ↦
      (ClassicalAlg.ofTree (ofDecisionTree (μ.weights.support.equivFin.symm j).1) :
        OracleAlg (ι → DFin 2) ι Bool (EuclideanSpace ℝ (Fin 1))).bound) ≤ μ.depth
    refine Finset.sup_le fun j _ ↦ ?_
    simp only [ClassicalAlg.bound_ofTree, depth_ofDecisionTree]
    exact Cslib.RandomizedDecisionTree.depth_le_depth (μ.weights.support.equivFin.symm j).2
  · dsimp only [ofRandomizedDecisionTree]
    rw [ClassicalAlg.expectedCostAt_mixFin]
    simp_rw [expectedCostAt_ofTree, expectedCost_ofDecisionTree]
    rw [Equiv.sum_comp μ.weights.support.equivFin.symm
        (fun t : μ.weights.support ↦
          μ.weights t.1 * (t.1.cost (boolAssignmentEquiv ι θ) : ℝ)),
      Finset.sum_coe_sort μ.weights.support
        (fun t ↦ μ.weights t * (t.cost (boolAssignmentEquiv ι θ) : ℝ)),
      Cslib.RandomizedDecisionTree.expectedCost_eq_sum]
    rfl
  · dsimp only [ofRandomizedDecisionTree]
    rw [ClassicalAlg.errorProbAt_mixFin _ _ _ _ _ (queryRandProblem f).measurableSet_target]
    simp_rw [errorProbAt_ofTree]
    have herr : ∀ j : Fin μ.weights.support.card,
        (ofDecisionTree (μ.weights.support.equivFin.symm j).1).errorProb (boolQueryOracle ι)
          (queryRandProblem f).target θ =
          if (μ.weights.support.equivFin.symm j).1.eval (boolAssignmentEquiv ι θ) =
            f (boolAssignmentEquiv ι θ) then 0 else 1 :=
      fun j ↦ errorProb_ofDecisionTree (μ.weights.support.equivFin.symm j).1 f θ
    simp_rw [herr]
    rw [Equiv.sum_comp μ.weights.support.equivFin.symm
        (fun t : μ.weights.support ↦
          μ.weights t.1 * if t.1.eval (boolAssignmentEquiv ι θ) =
            f (boolAssignmentEquiv ι θ) then (0 : ℝ) else 1),
      Finset.sum_coe_sort μ.weights.support
        (fun t ↦ μ.weights t *
          if t.eval (boolAssignmentEquiv ι θ) = f (boolAssignmentEquiv ι θ) then (0 : ℝ) else 1),
      Cslib.RandomizedDecisionTree.errorProb_eq_sum]
    rfl

private def dtSkeleton {ι : Type*} : Cslib.DecisionTree ι Bool → OracleTree ι Bool Unit
  | .leaf _ => .leaf ()
  | .node i t₀ t₁ => .query i fun b ↦ cond b (dtSkeleton t₁) (dtSkeleton t₀)

private def dtOutputAt {ι : Type*} : Cslib.DecisionTree ι Bool → List Bool → Bool
  | .leaf b, [] => b
  | .leaf _, _ :: _ => false
  | .node _ _ _, [] => false
  | .node _ t₀ t₁, y :: ys => cond y (dtOutputAt t₁ ys) (dtOutputAt t₀ ys)

private theorem toDecisionTree_eq_iff {ι : Type*}
    (u : OracleTree ι Bool (EuclideanSpace ℝ (Fin 1))) (t : Cslib.DecisionTree ι Bool) :
    toDecisionTree u = t ↔
      u.skeleton = dtSkeleton t ∧
        ∀ ys ∈ (dtSkeleton t).leafPaths, vecToBool (u.outputOr 0 ys) = dtOutputAt t ys := by
  induction t generalizing u with
  | leaf b =>
    cases u with
    | leaf v =>
      simp [toDecisionTree, dtSkeleton, dtOutputAt]
    | query i next =>
      simp [toDecisionTree, dtSkeleton]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases u with
    | leaf v =>
      simp [toDecisionTree, dtSkeleton]
    | query j next =>
      simp only [toDecisionTree, Cslib.DecisionTree.node.injEq, ih₀ (next false),
        ih₁ (next true), dtSkeleton, OracleTree.skeleton_query, OracleTree.query.injEq,
        funext_iff, OracleTree.leafPaths_query, List.mem_flatMap, Finset.mem_toList,
        Finset.mem_univ, true_and, List.mem_map]
      constructor
      · rintro ⟨rfl, ⟨hs₀, hp₀⟩, ⟨hs₁, hp₁⟩⟩
        refine ⟨⟨rfl, fun y ↦ by cases y <;> assumption⟩, ?_⟩
        rintro _ ⟨y, zs, hzs, rfl⟩
        cases y
        · exact hp₀ zs hzs
        · exact hp₁ zs hzs
      · rintro ⟨⟨rfl, hsk⟩, hp⟩
        refine ⟨rfl, ⟨hsk false, fun zs hzs ↦ hp (false :: zs) ⟨false, zs, hzs, rfl⟩⟩,
          ⟨hsk true, fun zs hzs ↦ hp (true :: zs) ⟨true, zs, hzs, rfl⟩⟩⟩

private theorem measurableSet_toDecisionTree_eq {ι : Type}
    (π : OracleAlg (ι → DFin 2) ι Bool (EuclideanSpace ℝ (Fin 1)))
    (t : Cslib.DecisionTree ι Bool) :
    MeasurableSet {r : π.Seed | toDecisionTree (π.tree r) = t} := by
  have heq : {r : π.Seed | toDecisionTree (π.tree r) = t} =
      {r : π.Seed | (π.tree r).skeleton = dtSkeleton t} ∩
        ⋂ ys ∈ (dtSkeleton t).leafPaths,
          {r : π.Seed | vecToBool ((π.tree r).outputOr 0 ys) = dtOutputAt t ys} := by
    ext r
    simp [toDecisionTree_eq_iff]
  rw [heq]
  refine (π.measurableSet_skeleton (dtSkeleton t)).inter ?_
  have hlist : ∀ L : List (List Bool),
      MeasurableSet (⋂ ys ∈ L,
        {r : π.Seed | vecToBool ((π.tree r).outputOr 0 ys) = dtOutputAt t ys}) := by
    intro L
    induction L with
    | nil => simp
    | cons ys rest ih =>
      have hcongr : (⋂ zs ∈ ys :: rest,
          {r : π.Seed | vecToBool ((π.tree r).outputOr 0 zs) = dtOutputAt t zs}) =
          {r : π.Seed | vecToBool ((π.tree r).outputOr 0 ys) = dtOutputAt t ys} ∩
            ⋂ zs ∈ rest,
              {r : π.Seed | vecToBool ((π.tree r).outputOr 0 zs) = dtOutputAt t zs} := by
        ext r; simp
      rw [hcongr]
      refine MeasurableSet.inter ?_ ih
      cases hb : dtOutputAt t ys
      · have hs : {r : π.Seed | vecToBool ((π.tree r).outputOr 0 ys) = false} =
            (fun r ↦ (π.tree r).outputOr 0 ys) ⁻¹' ({EuclideanSpace.single 0 (1 : ℝ)}ᶜ) := by
          ext r; simp [vecToBool]
        rw [hs]
        exact (measurableSet_singleton _).compl.preimage (π.measurable_outputOr 0 ys)
      · have hs : {r : π.Seed | vecToBool ((π.tree r).outputOr 0 ys) = true} =
            (fun r ↦ (π.tree r).outputOr 0 ys) ⁻¹' {EuclideanSpace.single 0 (1 : ℝ)} := by
          ext r; simp [vecToBool]
        rw [hs]
        exact (measurableSet_singleton _).preimage (π.measurable_outputOr 0 ys)
  exact hlist (dtSkeleton t).leafPaths

private def decEqDecisionTree {ι : Type*} [DecidableEq ι] :
    DecidableEq (Cslib.DecisionTree ι Bool)
  | .leaf b₁, .leaf b₂ =>
      if h : b₁ = b₂ then isTrue (h ▸ rfl)
      else isFalse fun heq ↦ h (Cslib.DecisionTree.leaf.inj heq)
  | .leaf _, .node _ _ _ => isFalse nofun
  | .node _ _ _, .leaf _ => isFalse nofun
  | .node i₁ l₁ r₁, .node i₂ l₂ r₂ =>
      if hi : i₁ = i₂ then
        match decEqDecisionTree l₁ l₂, decEqDecisionTree r₁ r₂ with
        | isTrue hl, isTrue hr => isTrue (by rw [hi, hl, hr])
        | isFalse hl, _ => isFalse fun h ↦ hl (Cslib.DecisionTree.node.inj h).2.1
        | _, isFalse hr => isFalse fun h ↦ hr (Cslib.DecisionTree.node.inj h).2.2
      else isFalse fun h ↦ hi (Cslib.DecisionTree.node.inj h).1

private noncomputable def decisionTreesLe (ι : Type*) [Fintype ι] :
    ℕ → Finset (Cslib.DecisionTree ι Bool)
  | 0 => by
      let _ : DecidableEq (Cslib.DecisionTree ι Bool) :=
        @decEqDecisionTree ι (Classical.decEq ι)
      exact {.leaf false, .leaf true}
  | B + 1 => by
      let _ : DecidableEq (Cslib.DecisionTree ι Bool) :=
        @decEqDecisionTree ι (Classical.decEq ι)
      let sub := decisionTreesLe ι B
      exact sub ∪ ((Finset.univ : Finset ι) ×ˢ (sub ×ˢ sub)).image
        fun q ↦ .node q.1 q.2.1 q.2.2

private theorem mem_decisionTreesLe_iff {ι : Type*} [Fintype ι]
    (B : ℕ) (t : Cslib.DecisionTree ι Bool) :
    t ∈ decisionTreesLe ι B ↔ t.depth ≤ B := by
  let : DecidableEq (Cslib.DecisionTree ι Bool) :=
    @decEqDecisionTree ι (Classical.decEq ι)
  induction B generalizing t with
  | zero =>
    cases t with
    | leaf b => cases b <;> simp [decisionTreesLe]
    | node _ _ _ => simp [decisionTreesLe]
  | succ B ih =>
    simp only [decisionTreesLe, mem_union, ih, mem_image, mem_product, mem_univ, true_and,
      Prod.exists]
    constructor
    · rintro (h | ⟨i, l, r, ⟨hl, hr⟩, rfl⟩)
      · exact h.trans (Nat.le_succ B)
      · simp only [Cslib.DecisionTree.depth_node]
        omega
    · intro hd
      cases t with
      | leaf b =>
        left
        simp
      | node i l r =>
        right
        simp only [Cslib.DecisionTree.depth_node] at hd
        exact ⟨i, l, r, ⟨by omega, by omega⟩, rfl⟩

/-- Convert any `OracleAlg` for `boolQueryOracle ι` into an upstream
`Cslib.RandomizedDecisionTree ι Bool` of no greater worst-case depth, identical pointwise expected
cost, and no greater pointwise error probability. -/
noncomputable def toRandomizedDecisionTree {ι : Type} [Fintype ι]
    (π : OracleAlg (ι → DFin 2) ι Bool (EuclideanSpace ℝ (Fin 1))) :
    Cslib.RandomizedDecisionTree ι Bool := by
  let S := decisionTreesLe ι π.worstCost
  let w : S → ℝ := fun t ↦ (π.law : Measure π.Seed).real {r | toDecisionTree (π.tree r) = t.1}
  have hw0 : ∀ t : S, 0 ≤ w t := fun _ ↦ measureReal_nonneg
  have hw1 : (Finsupp.equivFunOnFinite.symm w).sum (fun _ wt ↦ wt) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ t : S, w t = 1
    rw [Finset.sum_coe_sort S fun t ↦
      (π.law : Measure π.Seed).real {r | toDecisionTree (π.tree r) = t}]
    rw [← measureReal_biUnion_finset (μ := (π.law : Measure π.Seed))
      (fun t₁ _ t₂ _ hne ↦ Set.disjoint_left.mpr fun r
        (h1 : toDecisionTree (π.tree r) = t₁) (h2 : toDecisionTree (π.tree r) = t₂) ↦
          hne (h1.symm.trans h2))
      (fun t _ ↦ measurableSet_toDecisionTree_eq π t)
      (fun _ _ ↦ measure_ne_top _ _)]
    have huniv : (⋃ t ∈ S, {r : π.Seed | toDecisionTree (π.tree r) = t}) = Set.univ := by
      ext r
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨toDecisionTree (π.tree r),
        (mem_decisionTreesLe_iff π.worstCost _).mpr
          ((depth_toDecisionTree (π.tree r)).trans_le (π.depth_le_worstCost r)),
        rfl⟩
    rw [huniv]
    simp [Measure.real]
  exact Convexity.StdSimplex.map Subtype.val
    { weights := Finsupp.equivFunOnFinite.symm w
      nonneg := fun t ↦ hw0 t
      total := hw1 }

/-- Worst-case depth, pointwise expected cost, and pointwise error bounds for
`toRandomizedDecisionTree π`. -/
theorem toRandomizedDecisionTree_specs {ι : Type} [Fintype ι]
    (π : OracleAlg (ι → DFin 2) ι Bool (EuclideanSpace ℝ (Fin 1)))
    (f : (ι → Bool) → Bool) :
    (toRandomizedDecisionTree π).depth ≤ π.worstCost ∧
      (∀ θ : ι → DFin 2,
        (toRandomizedDecisionTree π).expectedCost (boolAssignmentEquiv ι θ) =
          π.expectedCostAt (boolQueryOracle ι) θ) ∧
      (∀ θ : ι → DFin 2,
        (toRandomizedDecisionTree π).errorProb f (boolAssignmentEquiv ι θ) ≤
          π.errorProbAt (boolQueryOracle ι) (queryRandProblem f).target θ) := by
  classical
  let S := decisionTreesLe ι π.worstCost
  let A : Cslib.DecisionTree ι Bool → Set π.Seed := fun t ↦ {r | toDecisionTree (π.tree r) = t}
  refine ⟨?_, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · rw [Cslib.RandomizedDecisionTree.depth_le_iff]
    intro u hu
    obtain ⟨t, -, rfl⟩ := Convexity.StdSimplex.exists_of_mem_support_map hu
    exact (mem_decisionTreesLe_iff π.worstCost t.1).mp t.2
  · dsimp only [toRandomizedDecisionTree]
    rw [Cslib.RandomizedDecisionTree.expectedCost_map,
      Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
    change ∑ t : S, (π.law : Measure π.Seed).real (A t.1) *
      (t.1.cost (boolAssignmentEquiv ι θ) : ℝ) = _
    rw [Finset.sum_coe_sort S fun t ↦
      (π.law : Measure π.Seed).real (A t) * (t.cost (boolAssignmentEquiv ι θ) : ℝ)]
    rw [← π.integral_expectedCost_eq]
    have hpt : (fun r : π.Seed ↦ (π.tree r).expectedCost (boolQueryOracle ι) θ) = fun r ↦
        ∑ t ∈ S, (A t).indicator (fun _ ↦ (t.cost (boolAssignmentEquiv ι θ) : ℝ)) r := by
      ext r
      have hmem : toDecisionTree (π.tree r) ∈ S :=
        (mem_decisionTreesLe_iff π.worstCost _).mpr
          ((depth_toDecisionTree _).trans_le (π.depth_le_worstCost r))
      rw [Finset.sum_eq_single (toDecisionTree (π.tree r))]
      · rw [Set.indicator_of_mem (by simp [A]), cost_toDecisionTree]
      · intro t _ hne; exact Set.indicator_of_notMem (by simp [A, Ne.symm hne]) _
      · intro hn; exact absurd hmem hn
    rw [hpt, integral_finsetSum _ fun t _ ↦
      (integrable_const _).indicator (measurableSet_toDecisionTree_eq π t)]
    exact (sum_congr rfl fun t _ ↦ by
      rw [integral_indicator_const _ (measurableSet_toDecisionTree_eq π t), smul_eq_mul]).symm
  · rw [Cslib.RandomizedDecisionTree.errorProb_eq_sum]
    dsimp only [toRandomizedDecisionTree]
    rw [Convexity.StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
    change ∑ t : S, (π.law : Measure π.Seed).real (A t.1) *
      (if t.1.eval (boolAssignmentEquiv ι θ) = f (boolAssignmentEquiv ι θ) then (0 : ℝ) else 1) ≤ _
    rw [Finset.sum_coe_sort S fun t ↦
      (π.law : Measure π.Seed).real (A t) *
        if t.eval (boolAssignmentEquiv ι θ) = f (boolAssignmentEquiv ι θ) then (0 : ℝ) else 1]
    let lhsFn : π.Seed → ℝ := fun r ↦
      ∑ t ∈ S, (A t).indicator
        (fun _ ↦ if t.eval (boolAssignmentEquiv ι θ) = f (boolAssignmentEquiv ι θ)
          then (0 : ℝ) else 1) r
    have hlhs_int : Integrable lhsFn (π.law : Measure π.Seed) :=
      integrable_finsetSum _ fun t _ ↦
        (integrable_const _).indicator (measurableSet_toDecisionTree_eq π t)
    have hlhs_eq : ∫ r, lhsFn r ∂(π.law : Measure π.Seed) =
        ∑ t ∈ S, (π.law : Measure π.Seed).real (A t) *
          if t.eval (boolAssignmentEquiv ι θ) = f (boolAssignmentEquiv ι θ)
            then (0 : ℝ) else 1 := by
      dsimp only [lhsFn]
      rw [integral_finsetSum _ fun t _ ↦
        (integrable_const _).indicator (measurableSet_toDecisionTree_eq π t)]
      exact sum_congr rfl fun t _ ↦ by
        rw [integral_indicator_const _ (measurableSet_toDecisionTree_eq π t), smul_eq_mul]
    rw [← hlhs_eq]
    refine integral_mono hlhs_int
      (π.integrable_tree_errorProb_seed (boolQueryOracle ι)
        (queryRandProblem f).measurableSet_target θ) fun r ↦ ?_
    dsimp only [lhsFn]
    have hmem : toDecisionTree (π.tree r) ∈ S :=
      (mem_decisionTreesLe_iff π.worstCost _).mpr
        ((depth_toDecisionTree _).trans_le (π.depth_le_worstCost r))
    rw [Finset.sum_eq_single (toDecisionTree (π.tree r))]
    · rw [Set.indicator_of_mem (by simp [A])]
      exact eval_error_le_errorProb_toDecisionTree (π.tree r) f θ
    · intro t _ hne; exact Set.indicator_of_notMem (by simp [A, Ne.symm hne]) _
    · intro hn; exact absurd hmem hn

/-- **Exact Worst-Case Randomized Query Complexity Bridge**: for every `ε : ℝ≥0` and Boolean
function `f : (ι → Bool) → Bool`, `R([f, ε]) = Cslib.QueryComplexity.randomizedComplexity ε f`. -/
theorem worst_queryRandProblem_eq_randomizedComplexity {ι : Type} [Fintype ι]
    (ε : ℝ≥0) (f : (ι → Bool) → Bool) :
    (queryRandProblem f).worst ε = Cslib.QueryComplexity.randomizedComplexity ε f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨μ, hμ, hd⟩ :=
      Cslib.QueryComplexity.exists_computes_depth_eq_randomizedComplexity (ε := ε) f
    obtain ⟨hwc, _, herr⟩ := ofRandomizedDecisionTree_specs μ f
    have hfeas : ofRandomizedDecisionTree μ ∈ (queryRandProblem f).feasible ε := fun θ ↦ by
      change (ofRandomizedDecisionTree μ).errorProbAt (boolQueryOracle ι)
        (queryRandProblem f).target θ ≤ ε
      rw [herr θ]
      exact hμ (boolAssignmentEquiv ι θ)
    have : Nonempty ((queryRandProblem f).feasible ε) := ⟨⟨_, hfeas⟩⟩
    exact (Nat.sInf_le (Set.mem_range_self (⟨_, hfeas⟩ : (queryRandProblem f).feasible ε))).trans
      (hwc.trans_eq hd)
  · obtain ⟨t, ht, _⟩ := Cslib.DecisionTree.exists_computes f
    have hfeas_t : ClassicalAlg.ofTree (ofDecisionTree t) ∈ (queryRandProblem f).feasible ε :=
      fun θ ↦ by
        change (ClassicalAlg.ofTree (ofDecisionTree t)).errorProbAt (boolQueryOracle ι)
          (fun θ' ↦ {boolOutVec (f (boolAssignmentEquiv ι θ'))}) θ ≤ ε
        rw [errorProbAt_ofTree, errorProb_ofDecisionTree, ht (boolAssignmentEquiv ι θ)]
        simp
    have : Nonempty ((queryRandProblem f).feasible ε) := ⟨⟨_, hfeas_t⟩⟩
    obtain ⟨⟨π, hπ⟩, hwc⟩ :=
      Nat.sInf_mem (Set.range_nonempty fun σ : (queryRandProblem f).feasible ε ↦ σ.1.worstCost)
    obtain ⟨hdepth, _, herr⟩ := toRandomizedDecisionTree_specs π f
    have hcomp : (toRandomizedDecisionTree π).Computes ε f := fun x ↦ by
      let θ := (boolAssignmentEquiv ι).symm x
      have hx : boolAssignmentEquiv ι θ = x := (boolAssignmentEquiv ι).apply_symm_apply x
      rw [← hx]
      exact (herr θ).trans (hπ θ)
    exact (Cslib.QueryComplexity.randomizedComplexity_le_depth hcomp).trans
      (hdepth.trans_eq hwc)

/-- **Exact Deterministic Query Complexity Bridge**:
`R([f, 0]) = Cslib.DecisionTree.complexity f`. -/
theorem worst_zero_queryRandProblem_eq_complexity {ι : Type} [Fintype ι]
    (f : (ι → Bool) → Bool) :
    (queryRandProblem f).worst 0 = Cslib.DecisionTree.complexity f := by
  simpa [Cslib.QueryComplexity.randomizedComplexity_zero] using
    worst_queryRandProblem_eq_randomizedComplexity 0 f

/-- **Exact Zero-Error Las Vegas Query Complexity Bridge**:
`R̄([f, 0]) = Cslib.QueryComplexity.zeroErrorComplexity f`. -/
theorem exp_zero_queryRandProblem_eq_zeroErrorComplexity {ι : Type} [Fintype ι]
    (f : (ι → Bool) → Bool) :
    (queryRandProblem f).exp 0 = Cslib.QueryComplexity.zeroErrorComplexity f := by
  classical
  obtain ⟨t₀, ht₀, _⟩ := Cslib.DecisionTree.exists_computes f
  have hfeas0 : ((queryRandProblem f).feasible 0).Nonempty :=
    ⟨ClassicalAlg.ofTree (ofDecisionTree t₀), fun θ ↦ by
      change (ClassicalAlg.ofTree (ofDecisionTree t₀)).errorProbAt (boolQueryOracle ι)
        (fun θ' ↦ {boolOutVec (f (boolAssignmentEquiv ι θ'))}) θ ≤ 0
      rw [errorProbAt_ofTree, errorProb_ofDecisionTree, ht₀ (boolAssignmentEquiv ι θ)]
      simp⟩
  have : Nonempty ((queryRandProblem f).feasible 0) := hfeas0.to_subtype
  have : Nonempty (ProbabilityMeasure (ι → DFin 2)) :=
    ⟨diracProb (Classical.arbitrary (ι → DFin 2))⟩
  refine le_antisymm ?_ ?_
  · refine Cslib.QueryComplexity.le_zeroErrorComplexity fun μ c hμ hc ↦ ?_
    obtain ⟨_, hcost, herr⟩ := ofRandomizedDecisionTree_specs μ f
    have hfeas : ofRandomizedDecisionTree μ ∈ (queryRandProblem f).feasible 0 := fun θ ↦ by
      change (ofRandomizedDecisionTree μ).errorProbAt (boolQueryOracle ι)
        (queryRandProblem f).target θ ≤ 0
      rw [herr θ]; exact hμ (boolAssignmentEquiv ι θ)
    refine (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun _ ↦
      σ.1.expectedCost_nonneg _ _⟩ (⟨_, hfeas⟩ : (queryRandProblem f).feasible 0)).trans ?_
    refine ciSup_le fun ν ↦ ?_
    rw [ClassicalAlg.expectedCost_eq_integral, integral_fintype_prob ν]
    calc ∑ θ : ι → DFin 2, (ν : Measure _).real {θ} *
          (ofRandomizedDecisionTree μ).expectedCostAt (boolQueryOracle ι) θ
        ≤ ∑ θ : ι → DFin 2, (ν : Measure _).real {θ} * c :=
          sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left
            ((hcost θ).trans_le (hc (boolAssignmentEquiv ι θ))) measureReal_nonneg
      _ = c := by rw [← sum_mul, sum_measureReal_singleton, one_mul]
  · refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
    obtain ⟨_, hcost, herr⟩ := toRandomizedDecisionTree_specs π f
    have hcomp : (toRandomizedDecisionTree π).Computes 0 f := fun x ↦ by
      let θ := (boolAssignmentEquiv ι).symm x
      have hx : boolAssignmentEquiv ι θ = x := (boolAssignmentEquiv ι).apply_symm_apply x
      rw [← hx]
      exact (herr θ).trans (hπ θ)
    refine Cslib.QueryComplexity.zeroErrorComplexity_le hcomp fun x ↦ ?_
    let θ := (boolAssignmentEquiv ι).symm x
    have hx : boolAssignmentEquiv ι θ = x := (boolAssignmentEquiv ι).apply_symm_apply x
    rw [← hx, hcost θ]
    have hdir : π.expectedCost (boolQueryOracle ι) (diracProb θ) =
        π.expectedCostAt (boolQueryOracle ι) θ :=
      π.expectedCost_dirac (boolQueryOracle ι) θ
    rw [← hdir]
    exact le_ciSup ⟨(π.worstCost : ℝ), by
      rintro _ ⟨ν, rfl⟩; exact π.expectedCost_le_worstCost _ _⟩ (diracProb θ)

/-! ### Part 2: Appendix A Proposition `Prop_appendix_cont` (`Appendix.tex:3–5`) -/

/-- **Proposition `Prop_appendix_cont`** (`Appendix.tex:3–5`): for any Boolean function
`f : (ι → Bool) → Bool` over `Fintype.card ι` variables and any error budget
`0 ≤ ε < 1 / 2 ^ Fintype.card ι`, `R([f, ε]) = R([f, 0]) = Det(f)`. -/
theorem prop_appendix_cont {ι : Type} [Fintype ι] (f : (ι → Bool) → Bool)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / (2 : ℝ) ^ Fintype.card ι) :
    (queryRandProblem f).worst ε = (queryRandProblem f).worst 0 ∧
      (queryRandProblem f).worst ε = Cslib.DecisionTree.complexity f := by
  classical
  let εnn : ℝ≥0 := ⟨ε, hε0⟩
  have hcoe : (εnn : ℝ) = ε := rfl
  rw [← hcoe, worst_queryRandProblem_eq_randomizedComplexity εnn f,
    worst_zero_queryRandProblem_eq_complexity f]
  have heq : Cslib.QueryComplexity.randomizedComplexity εnn f =
      Cslib.DecisionTree.complexity f := by
    refine le_antisymm (Cslib.DecisionTree.randomizedComplexity_le_complexity f) ?_
    obtain ⟨μ, hμ, hd⟩ :=
      Cslib.QueryComplexity.exists_computes_depth_eq_randomizedComplexity (ε := εnn) f
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
    have hsum_err : ∑ x : ι → Bool, μ.errorProb f x < 1 := by
      calc ∑ x : ι → Bool, μ.errorProb f x
          ≤ ∑ _x : ι → Bool, (εnn : ℝ) := sum_le_sum fun x _ ↦ hμ x
        _ = ((2 : ℝ) ^ Fintype.card ι) * ε := by
            rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat, hcoe]
        _ < 1 := by
            have := (lt_div_iff₀ hpow_pos).mp hε
            linarith
    have hex : ∃ t ∈ μ.weights.support, t.Computes f := by
      by_contra hbad
      push Not at hbad
      have hge1 : ∀ t ∈ μ.weights.support,
          (1 : ℝ) ≤ ∑ x : ι → Bool, if t.eval x = f x then (0 : ℝ) else 1 := fun t ht ↦ by
        have hnot : ¬∀ x : ι → Bool, t.eval x = f x := hbad t ht
        push Not at hnot
        obtain ⟨x₀, hne⟩ := hnot
        refine le_trans ?_
          (single_le_sum (f := fun x ↦ if t.eval x = f x then (0 : ℝ) else 1)
            (fun _ _ ↦ by split_ifs <;> norm_num) (mem_univ x₀))
        simp [hne]
      have hsum_swap : ∑ x : ι → Bool, μ.errorProb f x =
          μ.weights.sum fun t w ↦ w * ∑ x : ι → Bool, if t.eval x = f x then (0 : ℝ) else 1 := by
        simp_rw [Cslib.RandomizedDecisionTree.errorProb_eq_sum, Finsupp.sum, Finset.mul_sum]
        exact sum_comm
      have h1 : (1 : ℝ) ≤ ∑ x : ι → Bool, μ.errorProb f x := by
        rw [hsum_swap]
        calc (1 : ℝ) = μ.weights.sum fun _ w ↦ w * 1 := by simp [μ.total]
          _ ≤ μ.weights.sum fun t w ↦
                w * ∑ x : ι → Bool, if t.eval x = f x then (0 : ℝ) else 1 :=
              sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hge1 t ht) (μ.weights_nonneg t)
      linarith
    obtain ⟨t, ht_supp, ht_comp⟩ := hex
    exact hd ▸ (Cslib.DecisionTree.complexity_le_depth ht_comp).trans
      (Cslib.RandomizedDecisionTree.depth_le_depth ht_supp)
  exact ⟨heq, heq⟩

/-- `Fin k` specialization of `prop_appendix_cont` matching `Appendix.tex:3–5` verbatim. -/
theorem prop_appendix_cont_fin {k : ℕ} (f : (Fin k → Bool) → Bool)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / (2 : ℝ) ^ k) :
    (queryRandProblem f).worst ε = (queryRandProblem f).worst 0 :=
  (prop_appendix_cont f hε0 (by simpa [Fintype.card_fin] using hε)).1

/-! ### Part 3: Section 1 Corollary 2 (`Introduction.tex:180–187`, Constant-Error Direct Sum) -/

private def seqDT {ι α : Type*} :
    Cslib.DecisionTree ι Bool → (Bool → Cslib.DecisionTree ι α) → Cslib.DecisionTree ι α
  | .leaf b, k => k b
  | .node i l r, k => .node i (seqDT l k) (seqDT r k)

private theorem eval_seqDT {ι α : Type*} (t : Cslib.DecisionTree ι Bool)
    (k : Bool → Cslib.DecisionTree ι α) (x : ι → Bool) :
    (seqDT t k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf _ => rfl
  | node i l r ihl ihr =>
    simp only [seqDT, Cslib.DecisionTree.eval_node]
    cases x i <;> simp [ihl, ihr]

private theorem depth_seqDT_le {ι α : Type*} (t : Cslib.DecisionTree ι Bool)
    (k : Bool → Cslib.DecisionTree ι α) {d : ℕ} (hk : ∀ b, (k b).depth ≤ d) :
    (seqDT t k).depth ≤ t.depth + d := by
  induction t with
  | leaf b =>
    dsimp only [seqDT, Cslib.DecisionTree.depth_leaf]
    simpa using hk b
  | node i l r ihl ihr =>
    simp only [seqDT, Cslib.DecisionTree.depth_node]
    omega

private def runCountDT {ι : Type*} :
    ∀ (r : ℕ), (Fin r → Cslib.DecisionTree ι Bool) → ℕ → Cslib.DecisionTree ι Bool
  | 0, _, trues => .leaf (decide (3 ≤ trues))
  | r + 1, ts, trues =>
      seqDT (ts 0) fun b ↦ runCountDT r (Fin.tail ts) (trues + if b then 1 else 0)

private def countTrue : ∀ {r : ℕ}, (Fin r → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, bs => (if bs 0 then 1 else 0) + countTrue (Fin.tail bs)

private theorem eval_runCountDT {ι : Type*} :
    ∀ (r : ℕ) (ts : Fin r → Cslib.DecisionTree ι Bool) (trues : ℕ) (x : ι → Bool),
      (runCountDT r ts trues).eval x =
        decide (3 ≤ trues + countTrue (fun j ↦ (ts j).eval x))
  | 0, _, trues, _ => by simp [runCountDT, countTrue]
  | r + 1, ts, trues, x => by
      rw [runCountDT, eval_seqDT, eval_runCountDT]
      congr 2
      exact Nat.add_assoc trues (if (ts 0).eval x then 1 else 0)
        (countTrue fun j : Fin r ↦ (Fin.tail ts j).eval x)

private theorem depth_runCountDT_le {ι : Type*} :
    ∀ (r : ℕ) (ts : Fin r → Cslib.DecisionTree ι Bool) {B : ℕ},
      (∀ j, (ts j).depth ≤ B) → ∀ trues : ℕ, (runCountDT r ts trues).depth ≤ r * B
  | 0, _, _, _, _ => by simp [runCountDT]
  | r + 1, ts, B, hts, trues => by
      rw [runCountDT]
      refine (depth_seqDT_le (ts 0) _ fun b ↦
        depth_runCountDT_le r (Fin.tail ts) (fun j ↦ hts j.succ) _).trans ?_
      have h0 := hts 0
      calc (ts 0).depth + r * B ≤ B + r * B := Nat.add_le_add_right h0 _
        _ = (r + 1) * B := by ring

private def binomTail (p : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | r + 1, k + 1 => p * binomTail p r k + (1 - p) * binomTail p r (k + 1)

private theorem binomTail_antitone_k {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (r k : ℕ), binomTail p r (k + 1) ≤ binomTail p r k ∧
      0 ≤ binomTail p r k ∧ binomTail p r k ≤ 1
  | 0, 0 => by simp [binomTail]
  | 0, _ + 1 => by simp [binomTail]
  | r + 1, 0 => by
      obtain ⟨_, h0, h1⟩ := binomTail_antitone_k hp0 hp1 r 0
      obtain ⟨_, h0', h1'⟩ := binomTail_antitone_k hp0 hp1 r 1
      simp only [binomTail]
      refine ⟨?_, zero_le_one, le_rfl⟩
      nlinarith
  | r + 1, k + 1 => by
      obtain ⟨hle1, h01, h11⟩ := binomTail_antitone_k hp0 hp1 r k
      obtain ⟨hle2, h02, h12⟩ := binomTail_antitone_k hp0 hp1 r (k + 1)
      simp only [binomTail]
      refine ⟨?_, by nlinarith, by nlinarith⟩
      nlinarith

private theorem binomTail_mono_p {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) :
    ∀ (r k : ℕ), binomTail p₁ r k ≤ binomTail p₂ r k
  | 0, 0 => le_rfl
  | 0, _ + 1 => le_rfl
  | _ + 1, 0 => le_rfl
  | r + 1, k + 1 => by
      have ih_k := binomTail_mono_p hp₁ hp₁₂ hp₂ r k
      have ih_k1 := binomTail_mono_p hp₁ hp₁₂ hp₂ r (k + 1)
      have hanti := (binomTail_antitone_k (hp₁.trans hp₁₂) hp₂ r k).1
      simp only [binomTail]
      calc p₁ * binomTail p₁ r k + (1 - p₁) * binomTail p₁ r (k + 1)
          ≤ p₁ * binomTail p₂ r k + (1 - p₁) * binomTail p₂ r (k + 1) := by nlinarith
        _ = binomTail p₂ r (k + 1) + p₁ * (binomTail p₂ r k - binomTail p₂ r (k + 1)) := by ring
        _ ≤ binomTail p₂ r (k + 1) + p₂ * (binomTail p₂ r k - binomTail p₂ r (k + 1)) := by
            nlinarith
        _ = p₂ * binomTail p₂ r k + (1 - p₂) * binomTail p₂ r (k + 1) := by ring

private def countNe (target : Bool) : ∀ {r : ℕ}, (Fin r → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, bs => (if bs 0 = target then 0 else 1) + countNe target (Fin.tail bs)

private theorem countTrue_add_countNe_true : ∀ {r : ℕ} (bs : Fin r → Bool),
    countTrue bs + countNe true bs = r
  | 0, _ => rfl
  | _ + 1, bs => by
      have ih := countTrue_add_countNe_true (Fin.tail bs)
      dsimp only [countTrue, countNe]
      cases bs 0 <;> simp <;> omega

private theorem countTrue_eq_countNe_false : ∀ {r : ℕ} (bs : Fin r → Bool),
    countTrue bs = countNe false bs
  | 0, _ => rfl
  | _ + 1, bs => by
      have ih := countTrue_eq_countNe_false (Fin.tail bs)
      dsimp only [countTrue, countNe]
      cases bs 0 <;> simp [ih]

private theorem sum_prod_countNe_eq_binomTail {T : Type*} [Fintype T]
    (w : T → ℝ) (hw1 : ∑ t : T, w t = 1) (val : T → Bool) (target : Bool) :
    ∀ (r k : ℕ),
      (∑ ts : Fin r → T, (∏ j : Fin r, w (ts j)) *
        if k ≤ countNe target (fun j ↦ val (ts j)) then (1 : ℝ) else 0) =
      binomTail (∑ t : T, w t * if val t = target then (0 : ℝ) else 1) r k
  | 0, 0 => by simp [countNe, binomTail]
  | 0, _ + 1 => by simp [countNe, binomTail]
  | r + 1, 0 => by
      simp only [Nat.zero_le, ↓reduceIte, mul_one, binomTail]
      rw [← Fintype.prod_sum (fun (_ : Fin (r + 1)) (t : T) ↦ w t)]
      simp [hw1]
  | r + 1, k + 1 => by
      let p := ∑ t : T, w t * if val t = target then (0 : ℝ) else 1
      have h1mp : ∑ t : T, w t * (if val t = target then (1 : ℝ) else 0) = 1 - p := by
        have hsum : (∑ t : T, w t * if val t = target then (1 : ℝ) else 0) + p =
            ∑ t : T, w t := by
          dsimp only [p]; rw [← sum_add_distrib]
          exact sum_congr rfl fun t _ ↦ by split_ifs <;> ring
        linarith
      let consT : T × (Fin r → T) ≃ (Fin (r + 1) → T) :=
        Fin.consEquiv (fun _ : Fin (r + 1) ↦ T)
      rw [← consT.sum_comp, Fintype.sum_prod_type]
      have hstep : ∀ t₀ : T,
          (∑ ts : Fin r → T,
            (∏ j : Fin (r + 1), w (consT (t₀, ts) j)) *
              if k + 1 ≤ countNe target (fun j ↦ val (consT (t₀, ts) j)) then (1 : ℝ) else 0) =
          w t₀ * (if val t₀ = target then binomTail p r (k + 1) else binomTail p r k) :=
        fun t₀ ↦ by
          have hfn : ∀ ts : Fin r → T,
              (∏ j : Fin (r + 1), w (consT (t₀, ts) j)) *
                (if k + 1 ≤ countNe target (fun j ↦ val (consT (t₀, ts) j))
                  then (1 : ℝ) else 0) =
              w t₀ * ((∏ j : Fin r, w (ts j)) *
                if val t₀ = target then
                  (if k + 1 ≤ countNe target (fun j ↦ val (ts j)) then (1 : ℝ) else 0)
                else (if k ≤ countNe target (fun j ↦ val (ts j)) then (1 : ℝ) else 0)) :=
            fun ts ↦ by
              have hprod : (∏ j : Fin (r + 1), w (consT (t₀, ts) j)) =
                  w t₀ * ∏ j : Fin r, w (ts j) := by
                rw [Fin.prod_univ_succ]; rfl
              have hcn : countNe target (fun j ↦ val (consT (t₀, ts) j)) =
                  (if val t₀ = target then 0 else 1) + countNe target (fun j ↦ val (ts j)) := rfl
              rw [hprod, hcn, mul_assoc]
              congr 1
              by_cases hv : val t₀ = target <;> simp [hv, Nat.add_comm 1]
          simp_rw [hfn, ← mul_sum]
          congr 1
          by_cases hv : val t₀ = target
          · simp only [hv, ↓reduceIte]
            exact sum_prod_countNe_eq_binomTail w hw1 val target r (k + 1)
          · simp only [hv, ↓reduceIte]
            exact sum_prod_countNe_eq_binomTail w hw1 val target r k
      simp_rw [hstep]
      have hsplit : ∀ t₀ : T,
          w t₀ * (if val t₀ = target then binomTail p r (k + 1) else binomTail p r k) =
            (w t₀ * if val t₀ = target then (0 : ℝ) else 1) * binomTail p r k +
              (w t₀ * if val t₀ = target then (1 : ℝ) else 0) * binomTail p r (k + 1) :=
        fun t₀ ↦ by split_ifs <;> ring
      simp_rw [hsplit, sum_add_distrib, ← sum_mul, h1mp]
      rfl

/-- Single-instance worst-case bounded-error complexity is within factor `75` of expected bounded-
error complexity (`R([f, 1/3]) ≤ 75 · R̄([f, 1/3])`), proved by truncating at `15 · E` queries
(Markov error `≤ 1 / 15`, total error `≤ 2 / 5`) followed by `5`-fold independent majority vote
(`Binomial(5, 2/5)` tail `992 / 3125 < 1 / 3`). -/
theorem worst_one_third_le_75_mul_exp {ι : Type} [Fintype ι] (f : (ι → Bool) → Bool) :
    ((queryRandProblem f).worst (1 / 3) : ℝ) ≤ 75 * (queryRandProblem f).exp (1 / 3) := by
  classical
  let P := queryRandProblem f
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hδ : 0 < η / 75 := div_pos hη (by norm_num)
  have hfeas13 : (P.feasible (1 / 3)).Nonempty := P.feasible_pos (1 / 3) (by norm_num)
  have : Nonempty (P.feasible (1 / 3)) := hfeas13.to_subtype
  have : Nonempty (ProbabilityMeasure (ι → DFin 2)) :=
    ⟨diracProb (Classical.arbitrary (ι → DFin 2))⟩
  obtain ⟨⟨π, hπ⟩, hlt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (P.exp (1 / 3)) hδ)
  let E : ℝ := P.exp (1 / 3) + η / 75
  have hE_pos : 0 < E := add_pos_of_nonneg_of_pos (P.exp_nonneg _) hδ
  have hcost_pt : ∀ θ : ι → DFin 2, π.expectedCostAt P.oracle θ ≤ E := fun θ ↦ by
    have hdir : π.expectedCost P.oracle (diracProb θ) = π.expectedCostAt P.oracle θ :=
      π.expectedCost_dirac P.oracle θ
    rw [← hdir]
    exact (le_ciSup ⟨(π.worstCost : ℝ), by
      rintro _ ⟨ν, rfl⟩; exact π.expectedCost_le_worstCost _ _⟩ (diracProb θ)).trans hlt.le
  let B : ℕ := Nat.floor (15 * E)
  have hB_le : (B : ℝ) ≤ 15 * E := Nat.floor_le (by positivity)
  have h15E_lt : 15 * E < (B : ℝ) + 1 := Nat.lt_floor_add_one (15 * E)
  let π₁ := π.truncate 0 B
  have hπ₁_wc : π₁.worstCost ≤ B := ClassicalAlg.worstCost_truncate_le π 0 B
  have hπ₁_err : ∀ θ : ι → DFin 2, π₁.errorProbAt P.oracle P.target θ ≤ 2 / 5 := fun θ ↦ by
    have htr := π.errorProbAt_truncate_le P.oracle P.measurableSet_target 0 B θ
    have hmarkov := π.integral_tailProb_le_expectedCost_div P.oracle (diracProb θ) B
    simp only [coe_diracProb, integral_dirac, ClassicalAlg.expectedCost_dirac] at hmarkov
    have htail : ∫ r, (π.tree r).tailProb P.oracle θ B ∂(π.law : Measure π.Seed) ≤ 1 / 15 := by
      refine hmarkov.trans ?_
      rw [div_le_iff₀ (by positivity)]
      calc π.expectedCostAt P.oracle θ ≤ E := hcost_pt θ
        _ ≤ 1 / 15 * ((B : ℝ) + 1) := by linarith
    calc π₁.errorProbAt P.oracle P.target θ
        ≤ π.errorProbAt P.oracle P.target θ + 1 / 15 := htr.trans (add_le_add le_rfl htail)
      _ ≤ 1 / 3 + 1 / 15 := add_le_add (hπ θ) le_rfl
      _ = 2 / 5 := by norm_num
  let μ₁ := toRandomizedDecisionTree π₁
  obtain ⟨hμ₁_d, _, hμ₁_err⟩ := toRandomizedDecisionTree_specs π₁ f
  have hμ₁_le : ∀ x : ι → Bool, μ₁.errorProb f x ≤ 2 / 5 := fun x ↦ by
    let θ := (boolAssignmentEquiv ι).symm x
    have hx : boolAssignmentEquiv ι θ = x := (boolAssignmentEquiv ι).apply_symm_apply x
    rw [← hx]
    exact (hμ₁_err θ).trans (hπ₁_err θ)
  let T := μ₁.weights.support
  have hT_ne : T.Nonempty := μ₁.support_weights_nonempty
  let wT : T → ℝ := fun t ↦ μ₁.weights t.1
  have hwT1 : ∑ t : T, wT t = 1 := by
    rw [Finset.sum_coe_sort T (fun t ↦ μ₁.weights t)]
    exact μ₁.total
  let wG : (Fin 5 → T) → ℝ := fun ts ↦ ∏ j : Fin 5, wT (ts j)
  have hwG0 : ∀ ts : Fin 5 → T, 0 ≤ wG ts :=
    fun ts ↦ prod_nonneg fun j _ ↦ μ₁.weights_nonneg (ts j).1
  have hwG1 : (Finsupp.equivFunOnFinite.symm wG).sum (fun _ w ↦ w) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ ts : Fin 5 → T, wG ts = 1
    dsimp only [wG]
    rw [← Fintype.prod_sum (fun (_ : Fin 5) (t : T) ↦ wT t), hwT1, Finset.prod_const_one]
  let pG : Convexity.StdSimplex ℝ (Fin 5 → T) :=
    { weights := Finsupp.equivFunOnFinite.symm wG
      nonneg := hwG0
      total := hwG1 }
  let majRDT : Cslib.RandomizedDecisionTree ι Bool :=
    Convexity.StdSimplex.map (fun ts : Fin 5 → T ↦ runCountDT 5 (fun j ↦ (ts j).1) 0) pG
  have hmaj_depth : majRDT.depth ≤ 5 * B := by
    rw [Cslib.RandomizedDecisionTree.depth_le_iff]
    intro u hu
    obtain ⟨ts, -, rfl⟩ := Convexity.StdSimplex.exists_of_mem_support_map hu
    exact depth_runCountDT_le 5 (fun j ↦ (ts j).1)
      (fun j ↦ (Cslib.RandomizedDecisionTree.depth_le_depth (ts j).2).trans
        (hμ₁_d.trans hπ₁_wc)) 0
  have hmaj_comp : majRDT.Computes (1 / 3 : ℝ≥0) f := fun x ↦ by
    rw [Cslib.RandomizedDecisionTree.errorProb_eq_sum]
    dsimp only [majRDT]
    rw [Convexity.StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
    change ∑ ts : Fin 5 → T, wG ts *
      (if (runCountDT 5 (fun j ↦ (ts j).1) 0).eval x = f x then (0 : ℝ) else 1) ≤ _
    dsimp only [wG]
    have hmaj_err : ∀ ts : Fin 5 → T,
        (if (runCountDT 5 (fun j ↦ (ts j).1) 0).eval x = f x then (0 : ℝ) else 1) =
          if 3 ≤ countNe (f x) (fun j ↦ (ts j).1.eval x) then (1 : ℝ) else 0 := fun ts ↦ by
      rw [eval_runCountDT, zero_add]
      cases hfx : f x
      · rw [countTrue_eq_countNe_false]
        by_cases h3 : 3 ≤ countNe false (fun j ↦ (ts j).1.eval x) <;> simp [h3]
      · have hsum5 := countTrue_add_countNe_true (fun j : Fin 5 ↦ (ts j).1.eval x)
        by_cases h3 : 3 ≤ countNe true (fun j ↦ (ts j).1.eval x)
        · have hlt3 : ¬(3 ≤ countTrue (fun j : Fin 5 ↦ (ts j).1.eval x)) := by omega
          simp [h3, hlt3]
        · have hge3 : 3 ≤ countTrue (fun j : Fin 5 ↦ (ts j).1.eval x) := by omega
          simp [h3, hge3]
    simp_rw [hmaj_err]
    have hpx : (∑ t : T, wT t * if t.1.eval x = f x then (0 : ℝ) else 1) = μ₁.errorProb f x := by
      rw [Finset.sum_coe_sort T (fun t ↦
          μ₁.weights t * if t.eval x = f x then (0 : ℝ) else 1),
        Cslib.RandomizedDecisionTree.errorProb_eq_sum]
      rfl
    rw [sum_prod_countNe_eq_binomTail wT hwT1 (fun t : T ↦ t.1.eval x) (f x) 5 3, hpx]
    calc binomTail (μ₁.errorProb f x) 5 3
        ≤ binomTail (2 / 5) 5 3 :=
          binomTail_mono_p Cslib.RandomizedDecisionTree.errorProb_nonneg (hμ₁_le x) (by norm_num)
            5 3
      _ ≤ (1 / 3 : ℝ≥0) := by norm_num [binomTail]
  have h13 : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
  rw [← h13, worst_queryRandProblem_eq_randomizedComplexity (1 / 3) f]
  have hrc : Cslib.QueryComplexity.randomizedComplexity (1 / 3) f ≤ 5 * B :=
    (Cslib.QueryComplexity.randomizedComplexity_le_depth hmaj_comp).trans hmaj_depth
  calc (Cslib.QueryComplexity.randomizedComplexity (1 / 3) f : ℝ)
      ≤ ((5 * B : ℕ) : ℝ) := Nat.cast_le.mpr hrc
    _ = 5 * (B : ℝ) := by push_cast; ring
    _ ≤ 5 * (15 * E) := mul_le_mul_of_nonneg_left hB_le (by norm_num)
    _ = 75 * P.exp (1 / 3) + η := by dsimp only [E]; ring

/-- **Corollary 2** (`Introduction.tex:180–187`): for any Boolean-valued function
`f : (ι → Bool) → Bool` and any `n : ℕ`, both `R([f, 1/3]^n)` and `R([f^n, 1/3])` are
`Ω(n · R([f, 1/3]))` with explicit universal constant `1 / 75`. -/
theorem cor_direct_sum_one_third {ι : Type} [Fintype ι] (f : (ι → Bool) → Bool) (n : ℕ) :
    (1 / 75 : ℝ) * (n : ℝ) * ((queryRandProblem f).worst (1 / 3) : ℝ) ≤
      ((queryRandProblem f).worstCoord n (1 / 3) : ℝ) ∧
    (1 / 75 : ℝ) * (n : ℝ) * ((queryRandProblem f).worst (1 / 3) : ℝ) ≤
      ((queryRandProblem f).worstJoint n (1 / 3) : ℝ) := by
  let P := queryRandProblem f
  have hfeas : (P.feasible (1 / 3)).Nonempty := P.feasible_pos (1 / 3) (by norm_num)
  have h75 := worst_one_third_le_75_mul_exp f
  have hcoord : (1 / 75 : ℝ) * (n : ℝ) * (P.worst (1 / 3) : ℝ) ≤
      (P.worstCoord n (1 / 3) : ℝ) := by
    calc (1 / 75 : ℝ) * (n : ℝ) * (P.worst (1 / 3) : ℝ)
        ≤ (1 / 75 : ℝ) * (n : ℝ) * (75 * P.exp (1 / 3)) :=
          mul_le_mul_of_nonneg_left h75 (by positivity)
      _ = (n : ℝ) * P.exp (1 / 3) := by ring
      _ = P.expCoord n (1 / 3) := (prop_direct_sum_randomized_go P n hfeas).symm
      _ ≤ (P.worstCoord n (1 / 3) : ℝ) :=
          P.expCoord_le_worstCoord n (P.feasibleCoord_nonempty n hfeas)
  refine ⟨hcoord, hcoord.trans (Nat.cast_le.mpr ?_)⟩
  have hfj : (P.feasibleJoint n (1 / 3)).Nonempty :=
    P.feasibleJoint_nonempty_pos n (by norm_num)
  have : Nonempty (P.feasibleJoint n (1 / 3)) := hfj.to_subtype
  have : Nonempty (P.feasibleCoord n (1 / 3)) := (P.feasibleCoord_nonempty n hfeas).to_subtype
  obtain ⟨⟨π, hπ⟩, hwc⟩ :=
    Nat.sInf_mem (Set.range_nonempty fun σ : P.feasibleJoint n (1 / 3) ↦ σ.1.worstCost)
  have hle : P.worstCoord n (1 / 3) ≤ π.worstCost :=
    Nat.sInf_le (Set.mem_range_self
      (⟨π, P.feasibleJoint_subset_feasibleCoord n (1 / 3) hπ⟩ : P.feasibleCoord n (1 / 3)))
  have heq : π.worstCost = P.worstJoint n (1 / 3) := hwc
  exact hle.trans_eq heq

end Papers.arxiv_2408_15570
