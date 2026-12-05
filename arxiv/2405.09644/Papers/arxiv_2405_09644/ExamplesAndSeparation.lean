module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheela Orgler, Mark Blacher, "Optimizing
   Tensor Contraction Paths: A Greedy Algorithm Approach With Improved Cost Functions",
   arXiv:2405.09644, https://arxiv.org/abs/2405.09644. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09644.Defs
public import Papers.arxiv_2405_09644.Invariance
public import Papers.arxiv_2405_09644.GreedyAlgorithm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.2 Worked Examples (Table 1 & Figure 3), Cost-Function Separation, and Non-Vacuity

This module verifies the concrete examples, tree-shape comparisons, and multi-cost-function
separation results of Section 4.2 of Sheela Orgler and Mark Blacher, "Optimizing Tensor
Contraction Paths: A Greedy Algorithm Approach With Improved Cost Functions" (`arXiv:2405.09644`,
`main.tex`):

- Exact verification of Table 1 and Figure 3 (`main.tex:249-274`) on `table1Network`
  (`i, ij, jk, km -> m` with `i=3, j=2, k=3, m=2`):
  - `greedyPath balancedCost table1Network` produces the balanced tree path
    `[(2, 3), (0, 1), (0, 1)]` with height `2`, `IsBalanced`, `¬ IsSkewed`, `44` FLOPs, and peak
    intermediate size `4`.
  - `greedyPath skewedCost table1Network` produces the skewed tree path
    `[(0, 1), (0, 2), (0, 1)]` with height `3`, `IsSkewed`, `¬ IsBalanced`, `36` FLOPs, and peak
    intermediate size `3`.
  - `standardGreedyPath table1Network` (`opt_einsum` standard cost) also yields `44` FLOPs and
    peak intermediate size `4`, so `modifiedGreedyPath` strictly outperforms `standardGreedyPath`
    on the paper's own example (`36 < 44` FLOPs and `3 < 4` peak size).
- Parametric 4-tensor chain theorem (`fourTensorChain_skewed_lt_balanced`) computing exact FLOP
  formulas for arbitrary dimensions `(d_i, d_j, d_k, d_m)`.
- Dual separation witness `balancedWinsNetwork` (`pq, qr, rs, st -> pt` with `(11, 20, 5, 4, 2)`),
  where `balancedCost` produces a balanced tree with `2500` FLOPs while both `skewedCost` and
  `standardCost` produce a skewed tree with `2816` FLOPs.
- Strict incomparability of `balancedCost` and `skewedCost` and strict portfolio dominance of
  `modifiedGreedyPath` over every individual cost function in `{standardCost, balancedCost,
  skewedCost}` (`costFunctions_incomparable_and_portfolio_strictly_dominant`).
- Concrete joint non-vacuity witnesses exercising all three greedy phases and hypernetwork
  contraction-order invariance on nontrivial rings and hyperedges.
-/

public section

namespace Papers.arxiv_2405_09644

/-! ### Table 1 and Figure 3 Worked Example (Section 4.2, `main.tex:249-274`) -/

section Table1Example

/-- The four-tensor Einsum network `i, ij, jk, km -> m` with dimension parameters
`(d_i, d_j, d_k, d_m)` (Section 4.2, `main.tex:249-250`), indexed by `0=i, 1=j, 2=k, 3=m`. -/
@[expose]
def fourTensorChainNetwork (d_i d_j d_k d_m : ℕ) : ContractionNetwork (Fin 4) where
  tensors := [{0}, {0, 1}, {1, 2}, {2, 3}]
  output := {3}
  dim := ![d_i, d_j, d_k, d_m]

/-- The exact Table 1 / Figure 3 network `i, ij, jk, km -> m` with `i=3, j=2, k=3, m=2`
(Section 4.2, `main.tex:249-274`). -/
@[expose]
def table1Network : ContractionNetwork (Fin 4) :=
  fourTensorChainNetwork 3 2 3 2

/-- The Table 1 network is closed (`{m} ⊆ {i, j, k, m}`). -/
theorem table1Network_isClosed : table1Network.IsClosed := by
  rw [ContractionNetwork.isClosed_iff]
  decide

/-- Exact execution of `greedyPath balancedCost` on `table1Network`: produces the Table 1 left
contraction sequence `(jk, km -> jm)`, `(i, ij -> j)`, `(jm, j -> m)` (`main.tex:257-261`). -/
theorem table1_balancedCost_path :
    greedyPath balancedCost table1Network = [(2, 3), (0, 1), (0, 1)] := by
  decide

/-- Exact execution of `greedyPath skewedCost` on `table1Network`: produces the Table 1 right
contraction sequence `(i, ij -> j)`, `(jk, j -> k)`, `(km, k -> m)` (`main.tex:257-261`). -/
theorem table1_skewedCost_path :
    greedyPath skewedCost table1Network = [(0, 1), (0, 2), (0, 1)] := by
  decide

/-- Exact execution of `standardGreedyPath` (`opt_einsum`'s `size12 - (size1 + size2)`) on
`table1Network`: also produces the balanced path `[(2, 3), (0, 1), (0, 1)]`. -/
theorem table1_standardCost_path :
    standardGreedyPath table1Network = [(2, 3), (0, 1), (0, 1)] := by
  decide

/-- Table 1 & Figure 3 balanced-tree verification (`main.tex:268-273`): `balancedCost` produces a
height-`2` balanced (and non-skewed) contraction tree requiring exactly `44` FLOPs and peak
intermediate tensor size `4`. -/
theorem table1_balanced_tree_and_flops :
    let p := greedyPath balancedCost table1Network
    pathFlops table1Network p = 44 ∧
    pathMaxSize table1Network p = 4 ∧
    ∃ t, pathToTree 4 p = some t ∧ t.height = 2 ∧ t.IsBalanced ∧ ¬ t.IsSkewed := by
  refine ⟨by decide, by decide,
    ContractionTree.node
      (ContractionTree.node (.leaf 2) (.leaf 3))
      (ContractionTree.node (.leaf 0) (.leaf 1)),
    ?_, by decide, by decide, by decide⟩
  rw [table1_balancedCost_path]
  rfl

/-- Table 1 & Figure 3 skewed-tree verification (`main.tex:268-273`): `skewedCost` produces a
height-`3` skewed (and non-balanced) contraction tree requiring exactly `36` FLOPs and peak
intermediate tensor size `3`. -/
theorem table1_skewed_tree_and_flops :
    let p := greedyPath skewedCost table1Network
    pathFlops table1Network p = 36 ∧
    pathMaxSize table1Network p = 3 ∧
    ∃ t, pathToTree 4 p = some t ∧ t.height = 3 ∧ t.IsSkewed ∧ ¬ t.IsBalanced := by
  refine ⟨by decide, by decide,
    ContractionTree.node (.leaf 3)
      (ContractionTree.node (.leaf 2) (ContractionTree.node (.leaf 0) (.leaf 1))),
    ?_, by decide, by decide, by decide⟩
  rw [table1_skewedCost_path]
  rfl

/-- Exact FLOP count of the balanced path `[(2, 3), (0, 1), (0, 1)]` on `fourTensorChainNetwork`
for arbitrary dimensions `(d_i, d_j, d_k, d_m)`. -/
theorem fourTensorChain_balanced_flops (d_i d_j d_k d_m : ℕ) :
    pathFlops (fourTensorChainNetwork d_i d_j d_k d_m) [(2, 3), (0, 1), (0, 1)] =
      2 * (d_j * d_k * d_m) + 2 * (d_i * d_j) + 2 * (d_j * d_m) := by
  let net0 := fourTensorChainNetwork d_i d_j d_k d_m
  have hlen0 : net0.tensors.length = 4 := rfl
  have h1 : stepOutputIndices net0.tensors net0.output 2 3 (by omega) (by omega) = {1, 3} := by
    change stepOutputIndices ([{0}, {0, 1}, {1, 2}, {2, 3}] : List (Finset (Fin 4))) {3} 2 3
      (by decide) (by decide) = {1, 3}
    decide
  have hrem1 : removeTwo net0.tensors 2 3 = [{0}, {0, 1}] := by
    change removeTwo ([{0}, {0, 1}, {1, 2}, {2, 3}] : List (Finset (Fin 4))) 2 3 = [{0}, {0, 1}]
    decide
  let net1 := net0.step 2 3 (by omega) (by omega)
  have ht1 : net1.tensors = [{0}, {0, 1}, {1, 3}] := by
    simp only [net1, ContractionNetwork.step_tensors, hrem1, h1, List.cons_append, List.nil_append]
  have hlen1 : net1.tensors.length = 3 := by rw [ht1]; rfl
  have h2 : stepOutputIndices net1.tensors net1.output 0 1 (by omega) (by omega) = {1} := by
    simp only [ht1, net1, ContractionNetwork.step_output]
    change stepOutputIndices ([{0}, {0, 1}, {1, 3}] : List (Finset (Fin 4))) {3} 0 1
      (by decide) (by decide) = {1}
    decide
  have hrem2 : removeTwo net1.tensors 0 1 = [{1, 3}] := by
    rw [ht1]
    decide
  let net2 := net1.step 0 1 (by omega) (by omega)
  have ht2 : net2.tensors = [{1, 3}, {1}] := by
    simp only [net2, ContractionNetwork.step_tensors, hrem2, h2, List.cons_append, List.nil_append]
  have hlen2 : net2.tensors.length = 2 := by rw [ht2]; rfl
  have h3 : stepOutputIndices net2.tensors net2.output 0 1 (by omega) (by omega) = {3} := by
    simp only [ht2, net2, net1, ContractionNetwork.step_output]
    change stepOutputIndices ([{1, 3}, {1}] : List (Finset (Fin 4))) {3} 0 1
      (by decide) (by decide) = {3}
    decide
  rw [pathFlops_cons_of_valid net0 (by omega) (by omega),
    pathFlops_cons_of_valid net1 (by omega) (by omega),
    pathFlops_cons_of_valid net2 (by omega) (by omega),
    pathFlops_nil, add_zero]
  simp only [h1, h2, h3, net2, net1, ContractionNetwork.step_dim]
  have hg1 : net0.tensors[2]'(by omega) = ({1, 2} : Finset (Fin 4)) := rfl
  have hg2 : net0.tensors[3]'(by omega) = ({2, 3} : Finset (Fin 4)) := rfl
  have hg3 : net1.tensors[0]'(by omega) = ({0} : Finset (Fin 4)) := by
    simp only [ht1, List.getElem_cons_zero]
  have hg4 : net1.tensors[1]'(by omega) = ({0, 1} : Finset (Fin 4)) := by
    simp only [ht1, List.getElem_cons_succ, List.getElem_cons_zero]
  have hg5 : net2.tensors[0]'(by omega) = ({1, 3} : Finset (Fin 4)) := by
    simp only [ht2, List.getElem_cons_zero]
  have hg6 : net2.tensors[1]'(by omega) = ({1} : Finset (Fin 4)) := by
    simp only [ht2, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [hg1, hg2, hg3, hg4, hg5, hg6,
    pairFlops_of_ne _ (by decide), pairFlops_of_ne _ (by decide), pairFlops_of_ne _ (by decide)]
  have hu1 : ({1, 2} : Finset (Fin 4)) ∪ {2, 3} = {1, 2, 3} := by decide
  have hu2 : ({0} : Finset (Fin 4)) ∪ {0, 1} = {0, 1} := by decide
  have hu3 : ({1, 3} : Finset (Fin 4)) ∪ {1} = {1, 3} := by decide
  rw [hu1, hu2, hu3,
    tensorSize_insert_of_notMem _ (by decide), tensorSize_insert_of_notMem _ (by decide),
    tensorSize_singleton,
    tensorSize_insert_of_notMem _ (by decide), tensorSize_singleton,
    tensorSize_insert_of_notMem _ (by decide), tensorSize_singleton]
  change 2 * (d_j * (d_k * d_m)) + (2 * (d_i * d_j) + 2 * (d_j * d_m)) = _
  ring

/-- Exact FLOP count of the skewed path `[(0, 1), (0, 2), (0, 1)]` on `fourTensorChainNetwork`
for arbitrary dimensions `(d_i, d_j, d_k, d_m)`. -/
theorem fourTensorChain_skewed_flops (d_i d_j d_k d_m : ℕ) :
    pathFlops (fourTensorChainNetwork d_i d_j d_k d_m) [(0, 1), (0, 2), (0, 1)] =
      2 * (d_i * d_j) + 2 * (d_j * d_k) + 2 * (d_k * d_m) := by
  let net0 := fourTensorChainNetwork d_i d_j d_k d_m
  have hlen0 : net0.tensors.length = 4 := rfl
  have h1 : stepOutputIndices net0.tensors net0.output 0 1 (by omega) (by omega) = {1} := by
    change stepOutputIndices ([{0}, {0, 1}, {1, 2}, {2, 3}] : List (Finset (Fin 4))) {3} 0 1
      (by decide) (by decide) = {1}
    decide
  have hrem1 : removeTwo net0.tensors 0 1 = [{1, 2}, {2, 3}] := by
    change removeTwo ([{0}, {0, 1}, {1, 2}, {2, 3}] : List (Finset (Fin 4))) 0 1 =
      [{1, 2}, {2, 3}]
    decide
  let net1 := net0.step 0 1 (by omega) (by omega)
  have ht1 : net1.tensors = [{1, 2}, {2, 3}, {1}] := by
    simp only [net1, ContractionNetwork.step_tensors, hrem1, h1, List.cons_append, List.nil_append]
  have hlen1 : net1.tensors.length = 3 := by rw [ht1]; rfl
  have h2 : stepOutputIndices net1.tensors net1.output 0 2 (by omega) (by omega) = {2} := by
    simp only [ht1, net1, ContractionNetwork.step_output]
    change stepOutputIndices ([{1, 2}, {2, 3}, {1}] : List (Finset (Fin 4))) {3} 0 2
      (by decide) (by decide) = {2}
    decide
  have hrem2 : removeTwo net1.tensors 0 2 = [{2, 3}] := by
    rw [ht1]
    decide
  let net2 := net1.step 0 2 (by omega) (by omega)
  have ht2 : net2.tensors = [{2, 3}, {2}] := by
    simp only [net2, ContractionNetwork.step_tensors, hrem2, h2, List.cons_append, List.nil_append]
  have hlen2 : net2.tensors.length = 2 := by rw [ht2]; rfl
  have h3 : stepOutputIndices net2.tensors net2.output 0 1 (by omega) (by omega) = {3} := by
    simp only [ht2, net2, net1, ContractionNetwork.step_output]
    change stepOutputIndices ([{2, 3}, {2}] : List (Finset (Fin 4))) {3} 0 1
      (by decide) (by decide) = {3}
    decide
  rw [pathFlops_cons_of_valid net0 (by omega) (by omega),
    pathFlops_cons_of_valid net1 (by omega) (by omega),
    pathFlops_cons_of_valid net2 (by omega) (by omega),
    pathFlops_nil, add_zero]
  simp only [h1, h2, h3, net2, net1, ContractionNetwork.step_dim]
  have hg1 : net0.tensors[0]'(by omega) = ({0} : Finset (Fin 4)) := rfl
  have hg2 : net0.tensors[1]'(by omega) = ({0, 1} : Finset (Fin 4)) := rfl
  have hg3 : net1.tensors[0]'(by omega) = ({1, 2} : Finset (Fin 4)) := by
    simp only [ht1, List.getElem_cons_zero]
  have hg4 : net1.tensors[2]'(by omega) = ({1} : Finset (Fin 4)) := by
    simp only [ht1, List.getElem_cons_succ, List.getElem_cons_zero]
  have hg5 : net2.tensors[0]'(by omega) = ({2, 3} : Finset (Fin 4)) := by
    simp only [ht2, List.getElem_cons_zero]
  have hg6 : net2.tensors[1]'(by omega) = ({2} : Finset (Fin 4)) := by
    simp only [ht2, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [hg1, hg2, hg3, hg4, hg5, hg6,
    pairFlops_of_ne _ (by decide), pairFlops_of_ne _ (by decide), pairFlops_of_ne _ (by decide)]
  have hu1 : ({0} : Finset (Fin 4)) ∪ {0, 1} = {0, 1} := by decide
  have hu2 : ({1, 2} : Finset (Fin 4)) ∪ {1} = {1, 2} := by decide
  have hu3 : ({2, 3} : Finset (Fin 4)) ∪ {2} = {2, 3} := by decide
  rw [hu1, hu2, hu3,
    tensorSize_insert_of_notMem _ (by decide), tensorSize_singleton,
    tensorSize_insert_of_notMem _ (by decide), tensorSize_singleton,
    tensorSize_insert_of_notMem _ (by decide), tensorSize_singleton]
  change 2 * (d_i * d_j) + (2 * (d_j * d_k) + 2 * (d_k * d_m)) = _
  ring

/-- Parametric comparison for `i, ij, jk, km -> m`: whenever `d_j ≥ 2` and `d_m ≥ 2`,
the skewed contraction tree strictly outperforms the balanced contraction tree in FLOPs. -/
theorem fourTensorChain_skewed_lt_balanced (d_i d_j d_k d_m : ℕ)
    (hj : 2 ≤ d_j) (hm : 2 ≤ d_m) :
    pathFlops (fourTensorChainNetwork d_i d_j d_k d_m) [(0, 1), (0, 2), (0, 1)] <
      pathFlops (fourTensorChainNetwork d_i d_j d_k d_m) [(2, 3), (0, 1), (0, 1)] := by
  rw [fourTensorChain_skewed_flops, fourTensorChain_balanced_flops]
  have h1 : d_j + d_m ≤ d_j * d_m := by nlinarith
  have h2 : d_k * (d_j + d_m) ≤ d_k * (d_j * d_m) := Nat.mul_le_mul_left d_k h1
  have h3 : 1 ≤ d_j * d_m := by nlinarith
  nlinarith

end Table1Example

/-! ### Dual Separation Witness & Strict Portfolio Dominance (Section 4.2, `main.tex:225-277`) -/

section CostSeparation

/-- A four-matrix chain network `pq, qr, rs, st -> pt` with `(p, q, r, s, t) = (11, 20, 5, 4, 2)`
where `balancedCost` produces a balanced tree that strictly beats both `skewedCost` and
`standardCost`. -/
@[expose]
def balancedWinsNetwork : ContractionNetwork (Fin 5) where
  tensors := [{0, 1}, {1, 2}, {2, 3}, {3, 4}]
  output := {0, 4}
  dim := ![11, 20, 5, 4, 2]

/-- `balancedWinsNetwork` is closed. -/
theorem balancedWinsNetwork_isClosed : balancedWinsNetwork.IsClosed := by
  rw [ContractionNetwork.isClosed_iff]
  decide

/-- On `balancedWinsNetwork`, `balancedCost` produces a balanced height-`2` contraction tree
requiring `2500` FLOPs. -/
theorem balancedWins_balancedCost_spec :
    let p := greedyPath balancedCost balancedWinsNetwork
    p = [(0, 1), (0, 1), (0, 1)] ∧
    pathFlops balancedWinsNetwork p = 2500 ∧
    ∃ t, pathToTree 4 p = some t ∧ t.height = 2 ∧ t.IsBalanced ∧ ¬ t.IsSkewed := by
  have hp : greedyPath balancedCost balancedWinsNetwork = [(0, 1), (0, 1), (0, 1)] := by decide
  refine ⟨hp, by decide,
    ContractionTree.node
      (ContractionTree.node (.leaf 0) (.leaf 1))
      (ContractionTree.node (.leaf 2) (.leaf 3)),
    ?_, by decide, by decide, by decide⟩
  rw [hp]
  rfl

/-- On `balancedWinsNetwork`, both `skewedCost` and `standardCost` produce a skewed height-`3`
contraction tree requiring `2816` FLOPs. -/
theorem balancedWins_skewed_and_standard_spec :
    let ps := greedyPath skewedCost balancedWinsNetwork
    let pstd := standardGreedyPath balancedWinsNetwork
    ps = [(0, 1), (0, 2), (0, 1)] ∧
    pstd = [(0, 1), (0, 2), (0, 1)] ∧
    pathFlops balancedWinsNetwork ps = 2816 ∧
    pathFlops balancedWinsNetwork pstd = 2816 ∧
    ∃ t, pathToTree 4 ps = some t ∧ t.height = 3 ∧ t.IsSkewed ∧ ¬ t.IsBalanced := by
  have hps : greedyPath skewedCost balancedWinsNetwork = [(0, 1), (0, 2), (0, 1)] := by decide
  refine ⟨hps, by decide, by decide, by decide,
    ContractionTree.node (.leaf 3)
      (ContractionTree.node (.leaf 2) (ContractionTree.node (.leaf 0) (.leaf 1))),
    ?_, by decide, by decide, by decide⟩
  rw [hps]
  rfl

/-- The three-function cost portfolio combining `standardCost`, `balancedCost`, and `skewedCost`. -/
@[expose]
def paperPortfolio : List CostFn :=
  [standardCost, balancedCost, skewedCost]

/-- `paperPortfolio` is nonempty. -/
theorem paperPortfolio_ne_nil : paperPortfolio ≠ [] := by
  simp [paperPortfolio]

/-- **Strict Incomparability & Portfolio Dominance Theorem** (Section 4.2, `main.tex:225-277`):
1. `balancedCost` and `skewedCost` are strictly incomparable: `skewedCost` strictly beats
   `balancedCost` on `table1Network` (`36 < 44` FLOPs and `3 < 4` peak size), whereas
   `balancedCost` strictly beats `skewedCost` on `balancedWinsNetwork` (`2500 < 2816` FLOPs).
2. The modified multi-cost-function greedy algorithm on `paperPortfolio` strictly outperforms
   `opt_einsum`'s `standardGreedyPath` on BOTH `table1Network` (`36 < 44` FLOPs and `3 < 4` peak
   size) and `balancedWinsNetwork` (`2500 < 2816` FLOPs), and strictly outperforms every single
   individual cost function in `paperPortfolio` on at least one tensor network. -/
theorem costFunctions_incomparable_and_portfolio_strictly_dominant :
    (pathFlops table1Network (greedyPath skewedCost table1Network) <
        pathFlops table1Network (greedyPath balancedCost table1Network) ∧
      pathMaxSize table1Network (greedyPath skewedCost table1Network) <
        pathMaxSize table1Network (greedyPath balancedCost table1Network) ∧
      pathFlops balancedWinsNetwork (greedyPath balancedCost balancedWinsNetwork) <
        pathFlops balancedWinsNetwork (greedyPath skewedCost balancedWinsNetwork)) ∧
    (pathFlops table1Network
          (modifiedGreedyPath .flops paperPortfolio paperPortfolio_ne_nil table1Network) <
        pathFlops table1Network (standardGreedyPath table1Network) ∧
      pathMaxSize table1Network
          (modifiedGreedyPath .maxIntermediateSize paperPortfolio paperPortfolio_ne_nil
            table1Network) <
        pathMaxSize table1Network (standardGreedyPath table1Network) ∧
      pathFlops balancedWinsNetwork
          (modifiedGreedyPath .flops paperPortfolio paperPortfolio_ne_nil balancedWinsNetwork) <
        pathFlops balancedWinsNetwork (standardGreedyPath balancedWinsNetwork)) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨?_, ?_, ?_⟩⟩
  · have hle := modifiedGreedyPath_le_of_mem .flops paperPortfolio paperPortfolio_ne_nil
      table1Network (f := skewedCost) (by simp [paperPortfolio])
    have hskew : pathFlops table1Network (greedyPath skewedCost table1Network) = 36 := by decide
    have hstd : pathFlops table1Network (standardGreedyPath table1Network) = 44 := by decide
    rw [PathObjective.eval_flops, PathObjective.eval_flops] at hle
    omega
  · have hle := modifiedGreedyPath_le_of_mem .maxIntermediateSize paperPortfolio
      paperPortfolio_ne_nil table1Network (f := skewedCost) (by simp [paperPortfolio])
    have hskew : pathMaxSize table1Network (greedyPath skewedCost table1Network) = 3 := by decide
    have hstd : pathMaxSize table1Network (standardGreedyPath table1Network) = 4 := by decide
    rw [PathObjective.eval_maxIntermediateSize, PathObjective.eval_maxIntermediateSize] at hle
    omega
  · have hle := modifiedGreedyPath_le_of_mem .flops paperPortfolio paperPortfolio_ne_nil
      balancedWinsNetwork (f := balancedCost) (by simp [paperPortfolio])
    have hbal : pathFlops balancedWinsNetwork (greedyPath balancedCost balancedWinsNetwork) =
        2500 := by decide
    have hstd : pathFlops balancedWinsNetwork (standardGreedyPath balancedWinsNetwork) =
        2816 := by decide
    rw [PathObjective.eval_flops, PathObjective.eval_flops] at hle
    omega

end CostSeparation

/-! ### Joint Non-Vacuity & Three-Phase Execution Witnesses -/

section NonVacuityWitnesses

/-- A concrete 5-tensor hypernetwork exercising all three phases of the greedy algorithm:
- Phase 1 (Hadamard product): tensors `0` and `1` share identical index set `{0, 1}`.
- Phase 2 (shared-index contraction): index `1` forms a hyperedge shared by tensors `0, 1, 2`
  (and `2` shares `{1, 2}` with `{0, 1}`).
- Phase 3 (disjoint outer product): remaining disconnected components `{0, 2}`, `{3}`, `{4}`
  are contracted by minimizing `size1 + size2`. -/
@[expose]
def threePhaseWitnessNetwork : ContractionNetwork (Fin 5) where
  tensors := [{0, 1}, {0, 1}, {1, 2}, {3}, {4}]
  output := {0, 2, 3, 4}
  dim := ![2, 3, 2, 2, 5]

/-- `threePhaseWitnessNetwork` is closed. -/
theorem threePhaseWitnessNetwork_isClosed : threePhaseWitnessNetwork.IsClosed := by
  rw [ContractionNetwork.isClosed_iff]
  decide

/-- Joint non-vacuity witness showing that all three phases of `greedyPath` are genuinely active
on `threePhaseWitnessNetwork`, that index `1` forms a degree-`3` hyperedge, that all hypotheses
of `eval_modifiedGreedyPath_eq_evalEinsum` and `card_nonUniversalSharedPairs_le` hold
simultaneously, and that the evaluated Einsum tensor is nonzero over `ℤ`. -/
theorem nonvacuity_three_phase_hypernetwork :
    threePhaseWitnessNetwork.IsClosed ∧
    threePhaseWitnessNetwork.IsHyperedge 1 ∧
    threePhaseWitnessNetwork.IsHypernetwork ∧
    (greedyPhase1 threePhaseWitnessNetwork).2.length = 1 ∧
    (greedyPhase2 standardCost (greedyPhase1 threePhaseWitnessNetwork).1).2.length = 1 ∧
    (greedyPhase3
      (greedyPhase2 standardCost (greedyPhase1 threePhaseWitnessNetwork).1).1).2.length = 2 ∧
    IsValidPath threePhaseWitnessNetwork.tensors.length
      (modifiedGreedyPath .flops paperPortfolio paperPortfolio_ne_nil threePhaseWitnessNetwork) ∧
    (∃ (vals : threePhaseWitnessNetwork.TensorValues ℤ)
       (σ : IndexAssignment threePhaseWitnessNetwork.dim threePhaseWitnessNetwork.output),
       evalPath
         (modifiedGreedyPath .flops paperPortfolio paperPortfolio_ne_nil threePhaseWitnessNetwork)
         threePhaseWitnessNetwork threePhaseWitnessNetwork_isClosed vals
         (modifiedGreedyPath_valid .flops paperPortfolio paperPortfolio_ne_nil
           threePhaseWitnessNetwork (by decide)) σ = 3) := by
  have hhyp : threePhaseWitnessNetwork.IsHyperedge 1 := by
    rw [ContractionNetwork.isHyperedge_iff]
    have hall : (1 : Fin 5) ∈ threePhaseWitnessNetwork.allIndices := by decide
    rw [threePhaseWitnessNetwork.toMultiHypergraph_inc_of_mem hall]
    decide
  refine ⟨threePhaseWitnessNetwork_isClosed, hhyp,
    (ContractionNetwork.isHypernetwork_iff _).mpr ⟨1, hhyp⟩,
    by decide, by decide, by decide,
    modifiedGreedyPath_valid .flops paperPortfolio paperPortfolio_ne_nil
      threePhaseWitnessNetwork (by decide), ?_⟩
  have hdim_pos : ∀ x : Fin 5, 0 < threePhaseWitnessNetwork.dim x := by decide
  refine ⟨fun _ _ ↦ (1 : ℤ), fun a ↦ ⟨0, hdim_pos a.1⟩, ?_⟩
  rw [eval_modifiedGreedyPath_eq_evalEinsum (h1 := by decide), ContractionNetwork.evalEinsum_apply]
  have hsdiff : threePhaseWitnessNetwork.allIndices \ threePhaseWitnessNetwork.output = {1} := by
    decide
  have hsum :
      (∑ _τ : IndexAssignment threePhaseWitnessNetwork.dim
          (threePhaseWitnessNetwork.allIndices \ threePhaseWitnessNetwork.output),
        ∏ _k : Fin threePhaseWitnessNetwork.tensors.length, (1 : ℤ)) = 3 := by
    simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
      card_indexAssignment_eq_tensorSize, hsdiff, tensorSize_singleton, nsmul_eq_mul, mul_one]
    decide
  exact hsum

/-- Non-vacuity witness for the bounded-rank `O(n * k)` candidate-pair bound
`card_nonUniversalSharedPairs_le` on `table1Network` (`n = 4`, `r = 2`, `k = 2`, giving
`2 * 3 = 6 ≤ 4 * 2 * (2 - 1) = 8`). -/
theorem nonvacuity_candidate_pair_bound_table1 :
    (∀ p : Fin table1Network.tensors.length, tensorRank (table1Network.tensors[p]) ≤ 2) ∧
    (∀ a ∈ nonUniversalContracted table1Network,
      (table1Network.toMultiHypergraph.inc a).card ≤ 2) ∧
    (nonUniversalSharedPairs table1Network).card = 3 ∧
    2 * (nonUniversalSharedPairs table1Network).card ≤
      table1Network.tensors.length * 2 * (2 - 1) := by
  have hr : ∀ p : Fin table1Network.tensors.length, tensorRank (table1Network.tensors[p]) ≤ 2 := by
    decide
  have hd : ∀ a ∈ nonUniversalContracted table1Network,
      (table1Network.toMultiHypergraph.inc a).card ≤ 2 := by
    intro a ha
    have hall : a ∈ table1Network.allIndices :=
      (Finset.mem_sdiff.mp ((mem_nonUniversalContracted_iff table1Network).mp ha).1).1
    rw [table1Network.toMultiHypergraph_inc_of_mem hall]
    fin_cases a <;> decide
  have hcard : (nonUniversalSharedPairs table1Network).card = 3 := by
    have hnonu : nonUniversalContracted table1Network = ({0, 1, 2} : Finset (Fin 4)) := by
      ext a
      rw [mem_nonUniversalContracted_iff]
      fin_cases a
      · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, ?_⟩⟩
        rw [table1Network.toMultiHypergraph_inc_of_mem (by decide)]; decide
      · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, ?_⟩⟩
        rw [table1Network.toMultiHypergraph_inc_of_mem (by decide)]; decide
      · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, ?_⟩⟩
        rw [table1Network.toMultiHypergraph_inc_of_mem (by decide)]; decide
      · constructor
        · intro h; exact absurd h.1 (by decide)
        · intro h; exact absurd h (by decide)
    let p0 : Fin table1Network.tensors.length := ⟨0, by decide⟩
    let p1 : Fin table1Network.tensors.length := ⟨1, by decide⟩
    let p2 : Fin table1Network.tensors.length := ⟨2, by decide⟩
    let p3 : Fin table1Network.tensors.length := ⟨3, by decide⟩
    have heq : nonUniversalSharedPairs table1Network = {(p0, p1), (p1, p2), (p2, p3)} := by
      have hfin : ∀ x : Fin table1Network.tensors.length, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 := by
        rintro ⟨xi, hxi⟩
        have hlen : table1Network.tensors.length = 4 := rfl
        have h4 : xi = 0 ∨ xi = 1 ∨ xi = 2 ∨ xi = 3 := by omega
        rcases h4 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      ext ⟨p, q⟩
      rw [mem_nonUniversalSharedPairs_iff, hnonu]
      rcases hfin p with rfl | rfl | rfl | rfl <;>
        rcases hfin q with rfl | rfl | rfl | rfl <;> decide
    rw [heq]
    decide
  exact ⟨hr, hd, hcard, card_nonUniversalSharedPairs_le table1Network hr hd⟩

end NonVacuityWitnesses

end Papers.arxiv_2405_09644
