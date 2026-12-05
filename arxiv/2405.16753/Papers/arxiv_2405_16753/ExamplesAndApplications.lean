module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhefan Li, Pingyi Fan, "Multi-answer
   Constrained Optimal Querying: Maximum Information Gain Coding", arXiv:2405.16753 (v1),
   https://arxiv.org/abs/2405.16753v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16753.DecisionTree

/-!
# Worked Examples and Practical Applications of MIGC

Formalizes the worked examples and practical applications of Maximum Information Gain Coding (MIGC)
from Li and Fan (`arXiv:2405.16753v1`, Sections II--IV):
- **Example 1** (`MIGC.tex:227-247`, Figs. 1 & 2): $4$-symbol source with distribution
  $(0.1, 0.4, 0.2, 0.3)$ and constrained binary query family $\{\{1,2\}, \{2,3\}, \{3,4\}\}$,
  proving that the Huffman root split $\{\{2\}, \{1,3,4\}\}$ is unreachable while the balanced
  GBSC tree achieves constrained MIGC optimality with expected query count $2$.
- **Example 2** (`MIGC.tex:291-301`, Fig. 3): $5$-symbol source with distribution
  $(0.1, 0.2, 0.3, 0.15, 0.25)$ and $D = 3$, proving unconstrained optimality of the root ternary
  partition $(\{1,5\}, \{3\}, \{2,4\})$ with weights $(0.35, 0.30, 0.35)$ and verifying the
  ternary MIGC decision tree with expected query count $1.7$.
- **DNA Detection** (`MIGC.tex:483-491`, Fig. 6): $4$-ary partition of exon pairs `(A, B)`
  induced by a continuous interval query $[a, b]$.
- **2-Player Battleship** (`MIGC.tex:511-553`): $3$-ary hit-outcome partition induced by bombing
  grid coordinate `(i, j)`, the information-theoretic lower bound $\ge 12$ tries on $3^{12}$
  equally likely board layouts, and the board uncertainty $H(X_t) = \log_3 |X_t|$.

## Main declarations
- Example 1: `example1PMF`, `example1Queries`, `example1HuffmanRoot`,
  `example1_huffman_root_not_reachable`, `example1_gbsc_tree`,
  `example1_gbsc_tree_isConstrainedMIGC`, `example1_gbsc_expectedCodeLength`
- Example 2: `example2PMF`, `example2RootPartition`, `example2_root_partition_isOptimal`,
  `example2_migc_tree`, `example2_migc_tree_isMIGC`, `example2_migc_expectedCodeLength`
- DNA detection: `ExonPair`, `dnaIntervalPartition`, `dnaIntervalPartition_parts`,
  `dnaQueryFamily`
- Battleship: `BoardCoord`, `IsLegalTwoPlayerShips`, `battleshipBombPartition`,
  `battleshipBombPartition_parts`, `battleship_uniform_min_tries_ge_twelve`,
  `battleship_board_uncertainty_eq_log3`, `battleship_board_uncertainty_eq_zero_iff`

## Source correspondence
In `MIGC.tex` (`arXiv:2405.16753v1`, Sections II--IV):
- Example 1 (`MIGC.tex:227-247`, Figs. 1 & 2): `example1PMF`, `example1Queries`,
  `example1_huffman_root_not_reachable`, `example1_gbsc_tree`,
  `example1_gbsc_tree_isConstrainedMIGC`, `example1_gbsc_expectedCodeLength`
- Example 2 (`MIGC.tex:291-301`, Fig. 3): `example2PMF`, `example2RootPartition`,
  `example2_root_partition_isOptimal`, `example2_migc_tree`, `example2_migc_tree_isMIGC`,
  `example2_migc_expectedCodeLength`
- Application to DNA Detection (`MIGC.tex:483-491`, Fig. 6): `ExonPair`,
  `dnaIntervalPartition`, `dnaQueryFamily`
- Application to 2-Player Battleship (`MIGC.tex:511-553`): `BoardCoord`,
  `IsLegalTwoPlayerShips`, `battleshipBombPartition`, `battleship_uniform_min_tries_ge_twelve`,
  `battleship_board_uncertainty_eq_log3`, `battleship_board_uncertainty_eq_zero_iff`

## Formalization Notes
None in Examples 1 & 2 or Section IV.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2405_16753

/-! ### Section 1: Example 1 (Constrained Binary Identification, Figs. 1 & 2) -/

section Example1

private def example1Mass : Fin 4 → ℝ≥0∞
  | 0 => 1 / 10
  | 1 => 4 / 10
  | 2 => 2 / 10
  | 3 => 3 / 10

private lemma sum_example1Mass : ∑ i : Fin 4, example1Mass i = 1 := by
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin 4)), example1Mass i ≠ ∞ := by
    intro i _
    fin_cases i <;> simp [example1Mass, ENNReal.div_eq_top]
  rw [← ENNReal.toReal_eq_one_iff, ENNReal.toReal_sum hne, Fin.sum_univ_four]
  simp only [example1Mass, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  norm_num

/-- Source distribution $P = \{0.1, 0.4, 0.2, 0.3\}$ on $\{1, 2, 3, 4\}$ (indexed by `Fin 4`) in
Example 1 (`MIGC.tex:228`). -/
def example1PMF : PMF (Fin 4) :=
  PMF.ofFintype example1Mass sum_example1Mass

private lemma example1PMF_toReal (i : Fin 4) :
    (example1PMF i).toReal = (example1Mass i).toReal := by
  simp [example1PMF, PMF.ofFintype_apply]

/-- Binary partition of `Finset.univ` induced by asking whether $X \in U$ (`0`) or
$X \in U^c$ (`1`). -/
def binaryQuestionPartition {X : Type*} [Fintype X] [DecidableEq X] (U : Finset X) :
    DPartition 2 (Finset.univ : Finset X) where
  parts j := if j = 0 then U else Finset.univ \ U
  mem_iff x := by
    simp only [Finset.mem_univ, true_iff]
    by_cases hx : x ∈ U
    · exact ⟨0, by simp [hx]⟩
    · exact ⟨1, by simp [hx]⟩
  disjoint i j hij := by
    dsimp only
    split_ifs with hi hj
    · exact False.elim (hij (hi.trans hj.symm))
    · exact Finset.disjoint_sdiff
    · exact Finset.disjoint_sdiff.symm
    · fin_cases i <;> fin_cases j <;> simp_all

/-- Evaluation of `binaryQuestionPartition` parts. -/
@[simp, grind =] lemma binaryQuestionPartition_parts {X : Type*} [Fintype X] [DecidableEq X]
    (U : Finset X) (j : Fin 2) :
    (binaryQuestionPartition U).parts j = if j = 0 then U else Finset.univ \ U := by rfl

/-- Constrained binary query family corresponding to $A = \{\{1,2\}, \{2,3\}, \{3,4\}\}$ on
`Fin 4` (with both answer orientations included) (`MIGC.tex:228`). -/
def example1Queries : Set (DPartition 2 (Finset.univ : Finset (Fin 4))) :=
  { binaryQuestionPartition ({0, 1} : Finset (Fin 4)),
    binaryQuestionPartition ({2, 3} : Finset (Fin 4)),
    binaryQuestionPartition ({1, 2} : Finset (Fin 4)),
    binaryQuestionPartition ({0, 3} : Finset (Fin 4)) }

/-- Root binary partition of the Huffman decision tree in Fig. 1, splitting $\{1, 2, 3, 4\}$ into
$\{1, 3, 4\}$ (`{0, 2, 3}`, probability $0.6$) and $\{2\}$ (`{1}`, probability $0.4$). -/
def example1HuffmanRoot : DPartition 2 (Finset.univ : Finset (Fin 4)) :=
  binaryQuestionPartition ({0, 2, 3} : Finset (Fin 4))

/-- The Huffman root partition in Fig. 1 has branch probabilities $0.6$ and $0.4$. -/
lemma example1HuffmanRoot_probs :
    subsetProb example1PMF (example1HuffmanRoot.parts 0) = 6 / 10 ∧
      subsetProb example1PMF (example1HuffmanRoot.parts 1) = 4 / 10 := by
  have hp0 : example1HuffmanRoot.parts 0 = {0, 2, 3} := by decide
  have hp1 : example1HuffmanRoot.parts 1 = {1} := by decide
  rw [hp0, hp1, subsetProb_def, subsetProb_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    example1PMF_toReal, example1Mass, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  norm_num

/-- **Unreachability of the Huffman tree in Example 1** (`MIGC.tex:231`, Fig. 1): no query in
`example1Queries` restricts on `Finset.univ` to the Huffman root partition `{{1,3,4}, {2}}` (in
either branch orientation). -/
theorem example1_huffman_root_not_reachable :
    ∀ Q ∈ example1Queries,
      Q.restrict Finset.univ (Finset.subset_univ _) ≠ example1HuffmanRoot ∧
        Q.restrict Finset.univ (Finset.subset_univ _) ≠
          binaryQuestionPartition ({1} : Finset (Fin 4)) := by
  intro Q hQ
  simp only [example1Queries, Set.mem_insert_iff, Set.mem_singleton_iff] at hQ
  rcases hQ with rfl | rfl | rfl | rfl <;>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have h0 := congrArg (fun S ↦ (S.parts 0).card) h <;>
    simp only [DPartition.restrict_parts, binaryQuestionPartition_parts, ↓reduceIte,
      Finset.inter_univ, example1HuffmanRoot] at h0 <;>
    revert h0 <;>
    decide

/-- Balanced GBSC binary decision tree for Example 1 (`MIGC.tex:240`, Fig. 2), splitting
$\{1, 2, 3, 4\}$ into $\{1, 2\}$ ($0.5$) and $\{3, 4\}$ ($0.5$), and then into singletons. -/
def example1_gbsc_tree : DecisionTree 2 (Fin 4) :=
  .branch fun j : Fin 2 ↦
    if j = 0 then
      .branch fun k : Fin 2 ↦ if k = 0 then .leaf 0 else .leaf 1
    else
      .branch fun k : Fin 2 ↦ if k = 0 then .leaf 2 else .leaf 3

private def example1Child0 : DecisionTree 2 (Fin 4) :=
  .branch fun k : Fin 2 ↦ if k = 0 then .leaf 0 else .leaf 1

private def example1Child1 : DecisionTree 2 (Fin 4) :=
  .branch fun k : Fin 2 ↦ if k = 0 then .leaf 2 else .leaf 3

private lemma example1Child0_support : example1Child0.support = {0, 1} := by
  ext x
  simp only [example1Child0, DecisionTree.support_branch, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨k, hk⟩
    split_ifs at hk
    · simp only [DecisionTree.support_leaf, Finset.mem_singleton] at hk; subst hk; decide
    · simp only [DecisionTree.support_leaf, Finset.mem_singleton] at hk; subst hk; decide
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private lemma example1Child1_support : example1Child1.support = {2, 3} := by
  ext x
  simp only [example1Child1, DecisionTree.support_branch, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨k, hk⟩
    split_ifs at hk
    · simp only [DecisionTree.support_leaf, Finset.mem_singleton] at hk; subst hk; decide
    · simp only [DecisionTree.support_leaf, Finset.mem_singleton] at hk; subst hk; decide
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private lemma example1_gbsc_tree_support_eq :
    example1_gbsc_tree.support = (Finset.univ : Finset (Fin 4)) := by
  have htree : example1_gbsc_tree = DecisionTree.branch fun j : Fin 2 ↦
      if j = 0 then example1Child0 else example1Child1 := rfl
  rw [htree, DecisionTree.support_branch]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  fin_cases x
  · exact ⟨0, by simp [example1Child0_support]⟩
  · exact ⟨0, by simp [example1Child0_support]⟩
  · exact ⟨1, by simp [example1Child1_support]⟩
  · exact ⟨1, by simp [example1Child1_support]⟩

private lemma example1_subprob_pair (a b : Fin 4) (hab : a ≠ b) :
    subsetProb example1PMF {a, b} = (example1Mass a).toReal + (example1Mass b).toReal := by
  rw [subsetProb_def, Finset.sum_pair hab, example1PMF_toReal, example1PMF_toReal]

private lemma example1_root_entropy_eq :
    partitionEntropy example1PMF (binaryQuestionPartition ({0, 1} : Finset (Fin 4))) =
      Real.negMulLog (5 / 10) + Real.negMulLog (5 / 10) := by
  rw [partitionEntropy_def, Fin.sum_univ_two]
  have hp0 : (binaryQuestionPartition ({0, 1} : Finset (Fin 4))).parts 0 = {0, 1} := by decide
  have hp1 : (binaryQuestionPartition ({0, 1} : Finset (Fin 4))).parts 1 = {2, 3} := by decide
  rw [hp0, hp1, example1_subprob_pair 0 1 (by decide), example1_subprob_pair 2 3 (by decide)]
  simp only [example1Mass, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  norm_num

private lemma example1Child0_isConstrainedMIGC :
    example1Child0.IsConstrainedMIGCTree example1PMF example1Queries := by
  have hsupp₁ : (DecisionTree.branch fun k : Fin 2 ↦
      if k = 0 then (.leaf 0 : DecisionTree 2 (Fin 4)) else .leaf 1).support = {0, 1} :=
    example1Child0_support
  rw [example1Child0, DecisionTree.isConstrainedMIGCTree_branch]
  refine ⟨by rw [hsupp₁]; decide,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, ?_,
    fun k ↦ by fin_cases k <;> simp⟩
  let S₁ : DPartition 2 (DecisionTree.branch fun k : Fin 2 ↦
      if k = 0 then (.leaf 0 : DecisionTree 2 (Fin 4)) else .leaf 1).support :=
    { parts := fun k ↦ if k = 0 then {0} else {1}
      mem_iff := fun x ↦ by rw [hsupp₁]; fin_cases x <;> decide
      disjoint := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all }
  refine ⟨S₁, fun k ↦ by fin_cases k <;> simp [S₁], ?_⟩
  rw [isOptimalPartition_iff]
  refine ⟨⟨binaryQuestionPartition {0, 3}, by simp [example1Queries],
    DPartition.ext (funext fun k ↦ ?_)⟩, ?_⟩
  · rw [DPartition.restrict_parts]
    simp only [S₁, hsupp₁, binaryQuestionPartition_parts]
    fin_cases k <;> decide
  · have hS₁_ent : partitionEntropy example1PMF S₁ =
        Real.negMulLog (1 / 10) + Real.negMulLog (4 / 10) := by
      rw [partitionEntropy_def, Fin.sum_univ_two]
      simp only [S₁, ↓reduceIte, Fin.reduceEq, subsetProb_singleton, example1PMF_toReal,
        example1Mass, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    rw [hS₁_ent]
    rintro R ⟨Q, hQ, rfl⟩
    simp only [example1Queries, Set.mem_insert_iff, Set.mem_singleton_iff] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · have heq : partitionEntropy example1PMF
          ((binaryQuestionPartition ({0, 1} : Finset (Fin 4))).restrict
            (DecisionTree.branch fun k : Fin 2 ↦
              if k = 0 then (.leaf 0 : DecisionTree 2 (Fin 4)) else .leaf 1).support
            (Finset.subset_univ _)) =
          Real.negMulLog (5 / 10) := by
        rw [partitionEntropy_def, Fin.sum_univ_two]
        simp only [DPartition.restrict_parts, hsupp₁, binaryQuestionPartition_parts,
          ↓reduceIte, Fin.reduceEq]
        rw [show (({0, 1} : Finset (Fin 4)) ∩ {0, 1}) = {0, 1} by decide,
          show ((Finset.univ \ ({0, 1} : Finset (Fin 4))) ∩ {0, 1}) = ∅ by decide,
          subsetProb_empty, Real.negMulLog_zero, add_zero,
          example1_subprob_pair 0 1 (by decide)]
        simp only [example1Mass, ENNReal.toReal_div, ENNReal.toReal_ofNat]
        norm_num
      rw [heq]
      have hlt := negMulLog_add_lt (a := 1 / 10) (b := 4 / 10) (by norm_num) (by norm_num)
      have h5 : (1 : ℝ) / 10 + 4 / 10 = 5 / 10 := by norm_num
      rw [h5] at hlt
      exact hlt.le
    · have heq : partitionEntropy example1PMF
          ((binaryQuestionPartition ({2, 3} : Finset (Fin 4))).restrict
            (DecisionTree.branch fun k : Fin 2 ↦
              if k = 0 then (.leaf 0 : DecisionTree 2 (Fin 4)) else .leaf 1).support
            (Finset.subset_univ _)) =
          Real.negMulLog (5 / 10) := by
        rw [partitionEntropy_def, Fin.sum_univ_two]
        simp only [DPartition.restrict_parts, hsupp₁, binaryQuestionPartition_parts,
          ↓reduceIte, Fin.reduceEq]
        rw [show (({2, 3} : Finset (Fin 4)) ∩ {0, 1}) = ∅ by decide,
          show ((Finset.univ \ ({2, 3} : Finset (Fin 4))) ∩ {0, 1}) = {0, 1} by decide,
          subsetProb_empty, Real.negMulLog_zero, zero_add,
          example1_subprob_pair 0 1 (by decide)]
        simp only [example1Mass, ENNReal.toReal_div, ENNReal.toReal_ofNat]
        norm_num
      rw [heq]
      have hlt := negMulLog_add_lt (a := 1 / 10) (b := 4 / 10) (by norm_num) (by norm_num)
      have h5 : (1 : ℝ) / 10 + 4 / 10 = 5 / 10 := by norm_num
      rw [h5] at hlt
      exact hlt.le
    · have heq : partitionEntropy example1PMF
          ((binaryQuestionPartition ({1, 2} : Finset (Fin 4))).restrict
            (DecisionTree.branch fun k : Fin 2 ↦
              if k = 0 then (.leaf 0 : DecisionTree 2 (Fin 4)) else .leaf 1).support
            (Finset.subset_univ _)) =
          Real.negMulLog (4 / 10) + Real.negMulLog (1 / 10) := by
        rw [partitionEntropy_def, Fin.sum_univ_two]
        simp only [DPartition.restrict_parts, hsupp₁, binaryQuestionPartition_parts,
          ↓reduceIte, Fin.reduceEq]
        rw [show (({1, 2} : Finset (Fin 4)) ∩ {0, 1}) = {1} by decide,
          show ((Finset.univ \ ({1, 2} : Finset (Fin 4))) ∩ {0, 1}) = {0} by decide,
          subsetProb_singleton, subsetProb_singleton, example1PMF_toReal, example1PMF_toReal]
        simp only [example1Mass, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      linarith
    · have heq : partitionEntropy example1PMF
          ((binaryQuestionPartition ({0, 3} : Finset (Fin 4))).restrict
            (DecisionTree.branch fun k : Fin 2 ↦
              if k = 0 then (.leaf 0 : DecisionTree 2 (Fin 4)) else .leaf 1).support
            (Finset.subset_univ _)) =
          Real.negMulLog (1 / 10) + Real.negMulLog (4 / 10) := by
        rw [partitionEntropy_def, Fin.sum_univ_two]
        simp only [DPartition.restrict_parts, hsupp₁, binaryQuestionPartition_parts,
          ↓reduceIte, Fin.reduceEq]
        rw [show (({0, 3} : Finset (Fin 4)) ∩ {0, 1}) = {0} by decide,
          show ((Finset.univ \ ({0, 3} : Finset (Fin 4))) ∩ {0, 1}) = {1} by decide,
          subsetProb_singleton, subsetProb_singleton, example1PMF_toReal, example1PMF_toReal]
        simp only [example1Mass, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      linarith

private lemma example1Child1_isConstrainedMIGC :
    example1Child1.IsConstrainedMIGCTree example1PMF example1Queries := by
  have hsupp₂ : (DecisionTree.branch fun k : Fin 2 ↦
      if k = 0 then (.leaf 2 : DecisionTree 2 (Fin 4)) else .leaf 3).support = {2, 3} :=
    example1Child1_support
  rw [example1Child1, DecisionTree.isConstrainedMIGCTree_branch]
  refine ⟨by rw [hsupp₂]; decide,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, ?_,
    fun k ↦ by fin_cases k <;> simp⟩
  let S₂ : DPartition 2 (DecisionTree.branch fun k : Fin 2 ↦
      if k = 0 then (.leaf 2 : DecisionTree 2 (Fin 4)) else .leaf 3).support :=
    { parts := fun k ↦ if k = 0 then {2} else {3}
      mem_iff := fun x ↦ by rw [hsupp₂]; fin_cases x <;> decide
      disjoint := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all }
  refine ⟨S₂, fun k ↦ by fin_cases k <;> simp [S₂], ?_⟩
  rw [isOptimalPartition_iff]
  refine ⟨⟨binaryQuestionPartition {1, 2}, by simp [example1Queries],
    DPartition.ext (funext fun k ↦ ?_)⟩, ?_⟩
  · rw [DPartition.restrict_parts]
    simp only [S₂, hsupp₂, binaryQuestionPartition_parts]
    fin_cases k <;> decide
  · have hS₂_ent : partitionEntropy example1PMF S₂ =
        Real.negMulLog (2 / 10) + Real.negMulLog (3 / 10) := by
      rw [partitionEntropy_def, Fin.sum_univ_two]
      simp only [S₂, ↓reduceIte, Fin.reduceEq, subsetProb_singleton, example1PMF_toReal,
        example1Mass, ENNReal.toReal_div, ENNReal.toReal_ofNat]
    rw [hS₂_ent]
    rintro R ⟨Q, hQ, rfl⟩
    simp only [example1Queries, Set.mem_insert_iff, Set.mem_singleton_iff] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · have heq : partitionEntropy example1PMF
          ((binaryQuestionPartition ({0, 1} : Finset (Fin 4))).restrict
            (DecisionTree.branch fun k : Fin 2 ↦
              if k = 0 then (.leaf 2 : DecisionTree 2 (Fin 4)) else .leaf 3).support
            (Finset.subset_univ _)) =
          Real.negMulLog (5 / 10) := by
        rw [partitionEntropy_def, Fin.sum_univ_two]
        simp only [DPartition.restrict_parts, hsupp₂, binaryQuestionPartition_parts,
          ↓reduceIte, Fin.reduceEq]
        rw [show (({0, 1} : Finset (Fin 4)) ∩ {2, 3}) = ∅ by decide,
          show ((Finset.univ \ ({0, 1} : Finset (Fin 4))) ∩ {2, 3}) = {2, 3} by decide,
          subsetProb_empty, Real.negMulLog_zero, zero_add,
          example1_subprob_pair 2 3 (by decide)]
        simp only [example1Mass, ENNReal.toReal_div, ENNReal.toReal_ofNat]
        norm_num
      rw [heq]
      have hlt := negMulLog_add_lt (a := 2 / 10) (b := 3 / 10) (by norm_num) (by norm_num)
      have h5 : (2 : ℝ) / 10 + 3 / 10 = 5 / 10 := by norm_num
      rw [h5] at hlt
      exact hlt.le
    · have heq : partitionEntropy example1PMF
          ((binaryQuestionPartition ({2, 3} : Finset (Fin 4))).restrict
            (DecisionTree.branch fun k : Fin 2 ↦
              if k = 0 then (.leaf 2 : DecisionTree 2 (Fin 4)) else .leaf 3).support
            (Finset.subset_univ _)) =
          Real.negMulLog (5 / 10) := by
        rw [partitionEntropy_def, Fin.sum_univ_two]
        simp only [DPartition.restrict_parts, hsupp₂, binaryQuestionPartition_parts,
          ↓reduceIte, Fin.reduceEq]
        rw [show (({2, 3} : Finset (Fin 4)) ∩ {2, 3}) = {2, 3} by decide,
          show ((Finset.univ \ ({2, 3} : Finset (Fin 4))) ∩ {2, 3}) = ∅ by decide,
          subsetProb_empty, Real.negMulLog_zero, add_zero,
          example1_subprob_pair 2 3 (by decide)]
        simp only [example1Mass, ENNReal.toReal_div, ENNReal.toReal_ofNat]
        norm_num
      rw [heq]
      have hlt := negMulLog_add_lt (a := 2 / 10) (b := 3 / 10) (by norm_num) (by norm_num)
      have h5 : (2 : ℝ) / 10 + 3 / 10 = 5 / 10 := by norm_num
      rw [h5] at hlt
      exact hlt.le
    · have heq : partitionEntropy example1PMF
          ((binaryQuestionPartition ({1, 2} : Finset (Fin 4))).restrict
            (DecisionTree.branch fun k : Fin 2 ↦
              if k = 0 then (.leaf 2 : DecisionTree 2 (Fin 4)) else .leaf 3).support
            (Finset.subset_univ _)) =
          Real.negMulLog (2 / 10) + Real.negMulLog (3 / 10) := by
        rw [partitionEntropy_def, Fin.sum_univ_two]
        simp only [DPartition.restrict_parts, hsupp₂, binaryQuestionPartition_parts,
          ↓reduceIte, Fin.reduceEq]
        rw [show (({1, 2} : Finset (Fin 4)) ∩ {2, 3}) = {2} by decide,
          show ((Finset.univ \ ({1, 2} : Finset (Fin 4))) ∩ {2, 3}) = {3} by decide,
          subsetProb_singleton, subsetProb_singleton, example1PMF_toReal, example1PMF_toReal]
        simp only [example1Mass, ENNReal.toReal_div, ENNReal.toReal_ofNat]
      linarith
    · have heq : partitionEntropy example1PMF
          ((binaryQuestionPartition ({0, 3} : Finset (Fin 4))).restrict
            (DecisionTree.branch fun k : Fin 2 ↦
              if k = 0 then (.leaf 2 : DecisionTree 2 (Fin 4)) else .leaf 3).support
            (Finset.subset_univ _)) =
          Real.negMulLog (3 / 10) + Real.negMulLog (2 / 10) := by
        rw [partitionEntropy_def, Fin.sum_univ_two]
        simp only [DPartition.restrict_parts, hsupp₂, binaryQuestionPartition_parts,
          ↓reduceIte, Fin.reduceEq]
        rw [show (({0, 3} : Finset (Fin 4)) ∩ {2, 3}) = {3} by decide,
          show ((Finset.univ \ ({0, 3} : Finset (Fin 4))) ∩ {2, 3}) = {2} by decide,
          subsetProb_singleton, subsetProb_singleton, example1PMF_toReal, example1PMF_toReal]
        simp only [example1Mass, ENNReal.toReal_div, ENNReal.toReal_ofNat]
      linarith

/-- **Constrained MIGC optimality of the GBSC tree in Example 1** (`MIGC.tex:240-247`, Fig. 2):
every internal split of `example1_gbsc_tree` maximizes partition entropy over the restricted
queries from `example1Queries`. -/
theorem example1_gbsc_tree_isConstrainedMIGC :
    example1_gbsc_tree.IsConstrainedMIGCTree example1PMF example1Queries := by
  have htree : example1_gbsc_tree = DecisionTree.branch fun j : Fin 2 ↦
      if j = 0 then example1Child0 else example1Child1 := rfl
  rw [htree, DecisionTree.isConstrainedMIGCTree_branch]
  have hchild_supp : ∀ j : Fin 2,
      (if j = 0 then example1Child0 else example1Child1).support =
        if j = 0 then {0, 1} else {2, 3} := by
    intro j
    split_ifs
    · exact example1Child0_support
    · exact example1Child1_support
  have hsupp_root : (DecisionTree.branch fun j : Fin 2 ↦
      if j = 0 then example1Child0 else example1Child1).support =
      Finset.univ := example1_gbsc_tree_support_eq
  refine ⟨by rw [hsupp_root]; decide, ?_, ?_, fun j ↦ ?_⟩
  · intro i j hij
    rw [hchild_supp i, hchild_supp j]
    fin_cases i <;> fin_cases j <;> simp_all
  · let S₀ : DPartition 2 (DecisionTree.branch fun j : Fin 2 ↦
        if j = 0 then example1Child0 else example1Child1).support :=
      { parts := fun j ↦ if j = 0 then {0, 1} else {2, 3}
        mem_iff := fun x ↦ by rw [hsupp_root]; fin_cases x <;> decide
        disjoint := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all }
    refine ⟨S₀, fun j ↦ (hchild_supp j).symm, ?_⟩
    rw [isOptimalPartition_iff]
    refine ⟨⟨binaryQuestionPartition {0, 1}, by simp [example1Queries],
      DPartition.ext (funext fun j ↦ ?_)⟩, ?_⟩
    · rw [DPartition.restrict_parts]
      simp only [S₀, hsupp_root, Finset.inter_univ, binaryQuestionPartition_parts]
      fin_cases j <;> decide
    · rintro R ⟨Q, hQ, rfl⟩
      have hS₀_ent : partitionEntropy example1PMF S₀ =
          Real.negMulLog (5 / 10) + Real.negMulLog (5 / 10) := by
        have heq : partitionEntropy example1PMF S₀ =
            partitionEntropy example1PMF (binaryQuestionPartition ({0, 1} : Finset (Fin 4))) := by
          rw [partitionEntropy_def, partitionEntropy_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hpj : S₀.parts j = (binaryQuestionPartition ({0, 1} : Finset (Fin 4))).parts j := by
            fin_cases j
            · simp only [S₀, Fin.zero_eta, binaryQuestionPartition_parts, ↓reduceIte]
            · simp only [S₀, Fin.mk_one, binaryQuestionPartition_parts, one_ne_zero, ↓reduceIte]
              decide
          rw [hpj]
        rw [heq, example1_root_entropy_eq]
      rw [hS₀_ent]
      simp only [example1Queries, Set.mem_insert_iff, Set.mem_singleton_iff] at hQ
      rcases hQ with rfl | rfl | rfl | rfl
      · have heq : partitionEntropy example1PMF
            ((binaryQuestionPartition ({0, 1} : Finset (Fin 4))).restrict
              (DecisionTree.branch fun j : Fin 2 ↦
                if j = 0 then example1Child0 else example1Child1).support
              (Finset.subset_univ _)) =
            Real.negMulLog (5 / 10) + Real.negMulLog (5 / 10) := by
          rw [partitionEntropy_def, Fin.sum_univ_two]
          simp only [DPartition.restrict_parts, hsupp_root, Finset.inter_univ,
            binaryQuestionPartition_parts, ↓reduceIte, Fin.reduceEq]
          rw [example1_subprob_pair 0 1 (by decide),
            show (Finset.univ \ ({0, 1} : Finset (Fin 4))) = {2, 3} by decide,
            example1_subprob_pair 2 3 (by decide)]
          simp only [example1Mass, ENNReal.toReal_div, ENNReal.toReal_ofNat]
          norm_num
        linarith
      · have heq : partitionEntropy example1PMF
            ((binaryQuestionPartition ({2, 3} : Finset (Fin 4))).restrict
              (DecisionTree.branch fun j : Fin 2 ↦
                if j = 0 then example1Child0 else example1Child1).support
              (Finset.subset_univ _)) =
            Real.negMulLog (5 / 10) + Real.negMulLog (5 / 10) := by
          rw [partitionEntropy_def, Fin.sum_univ_two]
          simp only [DPartition.restrict_parts, hsupp_root, Finset.inter_univ,
            binaryQuestionPartition_parts, ↓reduceIte, Fin.reduceEq]
          rw [example1_subprob_pair 2 3 (by decide),
            show (Finset.univ \ ({2, 3} : Finset (Fin 4))) = {0, 1} by decide,
            example1_subprob_pair 0 1 (by decide)]
          simp only [example1Mass, ENNReal.toReal_div, ENNReal.toReal_ofNat]
          norm_num
        linarith
      · have heq : partitionEntropy example1PMF
            ((binaryQuestionPartition ({1, 2} : Finset (Fin 4))).restrict
              (DecisionTree.branch fun j : Fin 2 ↦
                if j = 0 then example1Child0 else example1Child1).support
              (Finset.subset_univ _)) =
            Real.negMulLog (6 / 10) + Real.negMulLog (4 / 10) := by
          rw [partitionEntropy_def, Fin.sum_univ_two]
          simp only [DPartition.restrict_parts, hsupp_root, Finset.inter_univ,
            binaryQuestionPartition_parts, ↓reduceIte, Fin.reduceEq]
          rw [example1_subprob_pair 1 2 (by decide),
            show (Finset.univ \ ({1, 2} : Finset (Fin 4))) = {0, 3} by decide,
            example1_subprob_pair 0 3 (by decide)]
          simp only [example1Mass, ENNReal.toReal_div, ENNReal.toReal_ofNat]
          norm_num
        rw [heq]
        have hlt := negMulLog_add_sub_gt (a := 4 / 10) (b := 6 / 10) (δ := 1 / 10)
          (by norm_num) (by norm_num) (by norm_num)
        have h5 : (4 : ℝ) / 10 + 1 / 10 = 5 / 10 := by norm_num
        have h5' : (6 : ℝ) / 10 - 1 / 10 = 5 / 10 := by norm_num
        rw [h5, h5'] at hlt
        linarith
      · have heq : partitionEntropy example1PMF
            ((binaryQuestionPartition ({0, 3} : Finset (Fin 4))).restrict
              (DecisionTree.branch fun j : Fin 2 ↦
                if j = 0 then example1Child0 else example1Child1).support
              (Finset.subset_univ _)) =
            Real.negMulLog (4 / 10) + Real.negMulLog (6 / 10) := by
          rw [partitionEntropy_def, Fin.sum_univ_two]
          simp only [DPartition.restrict_parts, hsupp_root, Finset.inter_univ,
            binaryQuestionPartition_parts, ↓reduceIte, Fin.reduceEq]
          rw [example1_subprob_pair 0 3 (by decide),
            show (Finset.univ \ ({0, 3} : Finset (Fin 4))) = {1, 2} by decide,
            example1_subprob_pair 1 2 (by decide)]
          simp only [example1Mass, ENNReal.toReal_div, ENNReal.toReal_ofNat]
          norm_num
        rw [heq]
        have hlt := negMulLog_add_sub_gt (a := 4 / 10) (b := 6 / 10) (δ := 1 / 10)
          (by norm_num) (by norm_num) (by norm_num)
        have h5 : (4 : ℝ) / 10 + 1 / 10 = 5 / 10 := by norm_num
        have h5' : (6 : ℝ) / 10 - 1 / 10 = 5 / 10 := by norm_num
        rw [h5, h5'] at hlt
        linarith
  · split_ifs
    · exact example1Child0_isConstrainedMIGC
    · exact example1Child1_isConstrainedMIGC

/-- The GBSC tree of Fig. 2 is valid for `Finset.univ : Finset (Fin 4)`. -/
theorem example1_gbsc_tree_isValidFor :
    example1_gbsc_tree.IsValidFor (Finset.univ : Finset (Fin 4)) :=
  (DecisionTree.isValidFor_iff _ _).mpr
    ⟨example1_gbsc_tree_isConstrainedMIGC.isValidTree, example1_gbsc_tree_support_eq⟩

/-- The expected query count of the GBSC tree in Example 1 is $2$. -/
theorem example1_gbsc_expectedCodeLength :
    InformationTheory.expectedCodeLength example1PMF example1_gbsc_tree.codeLength = 2 := by
  have hval := ((DecisionTree.isValidFor_iff _ _).mp example1_gbsc_tree_isValidFor).1
  have hval₀ : (DecisionTree.branch fun k : Fin 2 ↦
      if k = 0 then (.leaf 0 : DecisionTree 2 (Fin 4)) else .leaf 1).IsValidTree :=
    ((DecisionTree.isValidTree_branch _).mp hval).2.2 0
  have hval₁ : (DecisionTree.branch fun k : Fin 2 ↦
      if k = 0 then (.leaf 2 : DecisionTree 2 (Fin 4)) else .leaf 3).IsValidTree :=
    ((DecisionTree.isValidTree_branch _).mp hval).2.2 1
  have hlen : ∀ x : Fin 4, example1_gbsc_tree.codeLength x = 2 := by
    intro x
    fin_cases x
    · rw [example1_gbsc_tree, DecisionTree.codeLength_branch_of_mem hval (j₀ := 0) (by simp)]
      simp only [↓reduceIte]
      rw [DecisionTree.codeLength_branch_of_mem hval₀ (j₀ := 0) (by simp)]
      simp only [Fin.zero_eta, ↓reduceIte, DecisionTree.codeLength_leaf]
    · rw [example1_gbsc_tree, DecisionTree.codeLength_branch_of_mem hval (j₀ := 0) (by simp)]
      simp only [↓reduceIte]
      rw [DecisionTree.codeLength_branch_of_mem hval₀ (j₀ := 1) (by simp)]
      simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, DecisionTree.codeLength_leaf]
    · rw [example1_gbsc_tree, DecisionTree.codeLength_branch_of_mem hval (j₀ := 1) (by simp)]
      simp only [Fin.reduceEq, ↓reduceIte]
      rw [DecisionTree.codeLength_branch_of_mem hval₁ (j₀ := 0) (by simp)]
      simp only [↓reduceIte]
      rw [show (DecisionTree.leaf 2 : DecisionTree 2 (Fin 4)) = .leaf ⟨2, by omega⟩ from rfl,
        DecisionTree.codeLength_leaf]
    · rw [example1_gbsc_tree, DecisionTree.codeLength_branch_of_mem hval (j₀ := 1) (by simp)]
      simp only [Fin.reduceEq, ↓reduceIte]
      rw [DecisionTree.codeLength_branch_of_mem hval₁ (j₀ := 1) (by simp)]
      simp only [Fin.reduceEq, ↓reduceIte]
      rw [show (DecisionTree.leaf 3 : DecisionTree 2 (Fin 4)) = .leaf ⟨3, by omega⟩ from rfl,
        DecisionTree.codeLength_leaf]
  simp only [InformationTheory.expectedCodeLength_def, hlen, Nat.cast_ofNat, ← Finset.sum_mul]
  have hsum1 : ∑ i : Fin 4, (example1PMF i).toReal = 1 := by
    have h := subsetProb_univ example1PMF
    rwa [subsetProb_def] at h
  rw [hsum1, one_mul]

end Example1

/-! ### Section 2: Example 2 (Unconstrained Ternary MIGC, Fig. 3) -/

section Example2

private def example2Weight : Fin 5 → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 3
  | 4 => 5

private def example2Mass : Fin 5 → ℝ≥0∞ :=
  fun i ↦ (example2Weight i : ℝ≥0∞) / 20

private lemma sum_example2Mass : ∑ i : Fin 5, example2Mass i = 1 := by
  rw [← ENNReal.toReal_eq_one_iff,
    ENNReal.toReal_sum (s := Finset.univ) (f := example2Mass) fun i _ ↦
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by norm_num)]
  rw [Fin.sum_univ_five]
  simp only [example2Mass, example2Weight, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat]
  norm_num

/-- Source distribution $P = \{0.1, 0.2, 0.3, 0.15, 0.25\}$ on $\{1, 2, 3, 4, 5\}$ (indexed by
`Fin 5`) in Example 2 (`MIGC.tex:292`). -/
def example2PMF : PMF (Fin 5) :=
  PMF.ofFintype example2Mass sum_example2Mass

private lemma example2PMF_toReal (i : Fin 5) :
    (example2PMF i).toReal = (example2Weight i : ℝ) / 20 := by
  simp only [example2PMF, PMF.ofFintype_apply, example2Mass, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat]

private lemma subsetProb_example2PMF (U : Finset (Fin 5)) :
    subsetProb example2PMF U = ((∑ i ∈ U, example2Weight i : ℕ) : ℝ) / 20 := by
  rw [subsetProb_def]
  simp only [example2PMF_toReal, ← Finset.sum_div, Nat.cast_sum]

/-- Optimal ternary root partition $(\{1, 5\}, \{3\}, \{2, 4\})$ (indexed on `Fin 5` as
$(\{0, 4\}, \{2\}, \{1, 3\})$) with branch weights $(0.35, 0.30, 0.35)$ in Fig. 3. -/
def example2RootPartition : DPartition 3 (Finset.univ : Finset (Fin 5)) where
  parts j := if j = 0 then {0, 4} else if j = 1 then {2} else {1, 3}
  mem_iff x := by fin_cases x <;> decide
  disjoint i j hij := by fin_cases i <;> fin_cases j <;> simp_all

/-- Evaluation of `example2RootPartition` parts. -/
@[simp, grind =] lemma example2RootPartition_parts (j : Fin 3) :
    example2RootPartition.parts j = if j = 0 then {0, 4} else if j = 1 then {2} else {1, 3} := by
  rfl

private lemma negMulLog_nat_swap_lt {x y : ℕ} (hxy : x + 2 ≤ y) :
    Real.negMulLog ((x : ℝ) / 20) + Real.negMulLog ((y : ℝ) / 20) <
      Real.negMulLog (((x + 1 : ℕ) : ℝ) / 20) + Real.negMulLog (((y - 1 : ℕ) : ℝ) / 20) := by
  have hy1 : 1 ≤ y := by omega
  have hlt := negMulLog_add_sub_gt (a := (x : ℝ) / 20) (b := (y : ℝ) / 20) (δ := 1 / 20)
    (by positivity) (by norm_num) (by
      have hxy' : (x : ℝ) + 2 ≤ (y : ℝ) := by exact_mod_cast hxy
      linarith)
  have h1 : (x : ℝ) / 20 + 1 / 20 = ((x + 1 : ℕ) : ℝ) / 20 := by push_cast; ring
  have h2 : (y : ℝ) / 20 - 1 / 20 = ((y - 1 : ℕ) : ℝ) / 20 := by
    rw [Nat.cast_sub hy1]; push_cast; ring
  rwa [h1, h2] at hlt

private lemma negMulLog_triple_le_balanced :
    ∀ (E : ℕ) (a b c : ℕ), a ^ 2 + b ^ 2 + c ^ 2 = E → a + b + c = 20 →
      Real.negMulLog ((a : ℝ) / 20) + Real.negMulLog ((b : ℝ) / 20) +
        Real.negMulLog ((c : ℝ) / 20) ≤
        Real.negMulLog (7 / 20) + Real.negMulLog (6 / 20) + Real.negMulLog (7 / 20) := by
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro a b c hE hsum
    by_cases hbal : max a (max b c) - min a (min b c) ≤ 1
    · have hcases :
          (a = 7 ∧ b = 7 ∧ c = 6) ∨ (a = 7 ∧ b = 6 ∧ c = 7) ∨ (a = 6 ∧ b = 7 ∧ c = 7) := by
        omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        norm_num <;>
        linarith
    · have hstep :
          ∃ a' b' c' : ℕ,
            a' ^ 2 + b' ^ 2 + c' ^ 2 < E ∧ a' + b' + c' = 20 ∧
            Real.negMulLog ((a : ℝ) / 20) + Real.negMulLog ((b : ℝ) / 20) +
              Real.negMulLog ((c : ℝ) / 20) <
              Real.negMulLog ((a' : ℝ) / 20) + Real.negMulLog ((b' : ℝ) / 20) +
                Real.negMulLog ((c' : ℝ) / 20) := by
        by_cases hab : a + 2 ≤ b
        · refine ⟨a + 1, b - 1, c, ?_, by omega, ?_⟩
          · have : (a + 1) ^ 2 + (b - 1) ^ 2 < a ^ 2 + b ^ 2 := by
              zify [show 1 ≤ b by omega]
              nlinarith
            omega
          · linarith [negMulLog_nat_swap_lt hab]
        · by_cases hba : b + 2 ≤ a
          · refine ⟨a - 1, b + 1, c, ?_, by omega, ?_⟩
            · have : (a - 1) ^ 2 + (b + 1) ^ 2 < a ^ 2 + b ^ 2 := by
                zify [show 1 ≤ a by omega]
                nlinarith
              omega
            · linarith [negMulLog_nat_swap_lt hba]
          · by_cases hac : a + 2 ≤ c
            · refine ⟨a + 1, b, c - 1, ?_, by omega, ?_⟩
              · have : (a + 1) ^ 2 + (c - 1) ^ 2 < a ^ 2 + c ^ 2 := by
                  zify [show 1 ≤ c by omega]
                  nlinarith
                omega
              · linarith [negMulLog_nat_swap_lt hac]
            · by_cases hca : c + 2 ≤ a
              · refine ⟨a - 1, b, c + 1, ?_, by omega, ?_⟩
                · have : (a - 1) ^ 2 + (c + 1) ^ 2 < a ^ 2 + c ^ 2 := by
                    zify [show 1 ≤ a by omega]
                    nlinarith
                  omega
                · linarith [negMulLog_nat_swap_lt hca]
              · by_cases hbc : b + 2 ≤ c
                · refine ⟨a, b + 1, c - 1, ?_, by omega, ?_⟩
                  · have : (b + 1) ^ 2 + (c - 1) ^ 2 < b ^ 2 + c ^ 2 := by
                      zify [show 1 ≤ c by omega]
                      nlinarith
                    omega
                  · linarith [negMulLog_nat_swap_lt hbc]
                · have hcb : c + 2 ≤ b := by omega
                  refine ⟨a, b - 1, c + 1, ?_, by omega, ?_⟩
                  · have : (b - 1) ^ 2 + (c + 1) ^ 2 < b ^ 2 + c ^ 2 := by
                      zify [show 1 ≤ b by omega]
                      nlinarith
                    omega
                  · linarith [negMulLog_nat_swap_lt hcb]
      obtain ⟨a', b', c', hElt, hsum', hgt⟩ := hstep
      exact hgt.le.trans (ih _ hElt a' b' c' rfl hsum')

/-- **Unconstrained optimality of the Example 2 root partition** (`MIGC.tex:295`, Fig. 3):
$(\{1, 5\}, \{3\}, \{2, 4\})$ with probabilities $(0.35, 0.30, 0.35)$ maximizes `partitionEntropy`
over all $3$-ary partitions of $\{1, 2, 3, 4, 5\}$. -/
theorem example2_root_partition_isOptimal :
    IsOptimalUnconstrainedPartition example2PMF example2RootPartition := by
  rw [isOptimalUnconstrainedPartition_iff]
  intro S
  have hroot : partitionEntropy example2PMF example2RootPartition =
      Real.negMulLog (7 / 20) + Real.negMulLog (6 / 20) + Real.negMulLog (7 / 20) := by
    rw [partitionEntropy_def, Fin.sum_univ_three]
    have hp0 : example2RootPartition.parts 0 = {0, 4} := by decide
    have hp1 : example2RootPartition.parts 1 = {2} := by decide
    have hp2 : example2RootPartition.parts 2 = {1, 3} := by decide
    rw [hp0, hp1, hp2, subsetProb_example2PMF, subsetProb_example2PMF, subsetProb_example2PMF]
    have hs0 : ∑ i ∈ ({0, 4} : Finset (Fin 5)), example2Weight i = 7 := by decide
    have hs1 : ∑ i ∈ ({2} : Finset (Fin 5)), example2Weight i = 6 := by decide
    have hs2 : ∑ i ∈ ({1, 3} : Finset (Fin 5)), example2Weight i = 7 := by decide
    rw [hs0, hs1, hs2]
    norm_num
  rw [hroot, partitionEntropy_def, Fin.sum_univ_three, subsetProb_example2PMF,
    subsetProb_example2PMF, subsetProb_example2PMF]
  let a : ℕ := ∑ i ∈ S.parts 0, example2Weight i
  let b : ℕ := ∑ i ∈ S.parts 1, example2Weight i
  let c : ℕ := ∑ i ∈ S.parts 2, example2Weight i
  have hsum_parts : a + b + c = 20 := by
    have hbi := S.biUnion_parts
    have hsum_all : ∑ j : Fin 3, ∑ i ∈ S.parts j, example2Weight i =
        ∑ i ∈ Finset.univ, example2Weight i := by
      rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ S.disjoint hij), hbi]
    rw [Fin.sum_univ_three] at hsum_all
    have huniv : ∑ i ∈ (Finset.univ : Finset (Fin 5)), example2Weight i = 20 := by decide
    dsimp [a, b, c]
    omega
  exact negMulLog_triple_le_balanced (a ^ 2 + b ^ 2 + c ^ 2) a b c rfl hsum_parts

/-- Ternary MIGC decision tree for Example 2 (`MIGC.tex:295`, Fig. 3). -/
def example2_migc_tree : DecisionTree 3 (Fin 5) :=
  .branch fun j : Fin 3 ↦
    if j = 0 then
      .branch fun k : Fin 3 ↦ if k = 0 then .leaf 0 else if k = 1 then .leaf 4 else .empty
    else if j = 1 then
      .leaf 2
    else
      .branch fun k : Fin 3 ↦ if k = 0 then .leaf 1 else if k = 1 then .leaf 3 else .empty

private lemma isOptimalUnconstrainedPartition_three_pair {X : Type*} [DecidableEq X] (p : PMF X)
    {x y : X} (hxy : x ≠ y) (hx : 0 < (p x).toReal) (hy : 0 < (p y).toReal)
    {S : DPartition 3 ({x, y} : Finset X)}
    (hS0 : S.parts 0 = {x}) (hS1 : S.parts 1 = {y}) (hS2 : S.parts 2 = ∅) :
    IsOptimalUnconstrainedPartition p S := by
  rw [isOptimalUnconstrainedPartition_iff]
  intro R
  have hS_ent : partitionEntropy p S =
      Real.negMulLog (p x).toReal + Real.negMulLog (p y).toReal := by
    rw [partitionEntropy_def, Fin.sum_univ_three, hS0, hS1, hS2, subsetProb_singleton,
      subsetProb_singleton, subsetProb_empty, Real.negMulLog_zero, add_zero]
  rw [hS_ent]
  obtain ⟨jx, hxj⟩ := (R.mem_iff x).mp (by simp)
  obtain ⟨jy, hyj⟩ := (R.mem_iff y).mp (by simp)
  by_cases hjxy : jx = jy
  · rw [← hjxy] at hyj
    have hparts_jx : R.parts jx = {x, y} := by
      ext z
      refine ⟨fun hz ↦ (R.mem_iff z).mpr ⟨jx, hz⟩, fun hz ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hxj
      · rw [Finset.mem_singleton.mp hz']
        exact hyj
    have hparts_other : ∀ j : Fin 3, j ≠ jx → R.parts j = ∅ := by
      intro j hjjx
      rw [← Finset.disjoint_self_iff_empty]
      have hd : Disjoint (R.parts j) (R.parts jx) := R.disjoint hjjx
      rw [hparts_jx] at hd
      exact Finset.disjoint_of_subset_right (R.parts_subset j) hd
    have hR_ent : partitionEntropy p R = Real.negMulLog ((p x).toReal + (p y).toReal) := by
      rw [partitionEntropy_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jx)]
      have hzero : ∑ j ∈ Finset.univ.erase jx, Real.negMulLog (subsetProb p (R.parts j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hparts_other j (Finset.mem_erase.mp hj).1, subsetProb_empty, Real.negMulLog_zero]
      rw [hzero, add_zero, hparts_jx, subsetProb_def, Finset.sum_pair hxy]
    rw [hR_ent]
    exact (negMulLog_add_lt hx hy).le
  · have hparts_jx : R.parts jx = {x} := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [Finset.mem_singleton.mp hz]; exact hxj⟩
      have hzV : z ∈ ({x, y} : Finset X) := (R.mem_iff z).mpr ⟨jx, hz⟩
      rcases Finset.mem_insert.mp hzV with rfl | hz'
      · simp
      · rw [Finset.mem_singleton.mp hz'] at hz
        exact False.elim ((Finset.disjoint_left.mp (R.disjoint hjxy)) hz hyj)
    have hparts_jy : R.parts jy = {y} := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [Finset.mem_singleton.mp hz]; exact hyj⟩
      have hzV : z ∈ ({x, y} : Finset X) := (R.mem_iff z).mpr ⟨jy, hz⟩
      rcases Finset.mem_insert.mp hzV with rfl | hz'
      · exact False.elim ((Finset.disjoint_left.mp (R.disjoint hjxy)) hxj hz)
      · exact hz'
    have hparts_other : ∀ j : Fin 3, j ≠ jx → j ≠ jy → R.parts j = ∅ := by
      intro j hj1 hj2
      ext z
      simp only [Finset.notMem_empty, iff_false]
      intro hz
      have hzV : z ∈ ({x, y} : Finset X) := (R.mem_iff z).mpr ⟨j, hz⟩
      rcases Finset.mem_insert.mp hzV with rfl | hz'
      · exact (Finset.disjoint_left.mp (R.disjoint hj1)) hz hxj
      · rw [Finset.mem_singleton.mp hz'] at hz
        exact (Finset.disjoint_left.mp (R.disjoint hj2)) hz hyj
    have hjy_mem : jy ∈ Finset.univ.erase jx :=
      Finset.mem_erase.mpr ⟨Ne.symm hjxy, Finset.mem_univ jy⟩
    have hR_ent : partitionEntropy p R =
        Real.negMulLog (p x).toReal + Real.negMulLog (p y).toReal := by
      rw [partitionEntropy_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jx),
        ← Finset.add_sum_erase (Finset.univ.erase jx) _ hjy_mem]
      have hzero : ∑ j ∈ (Finset.univ.erase jx).erase jy,
          Real.negMulLog (subsetProb p (R.parts j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj2 : j ≠ jy := (Finset.mem_erase.mp hj).1
          have hj1 : j ≠ jx := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          rw [hparts_other j hj1 hj2, subsetProb_empty, Real.negMulLog_zero]
      rw [hzero, add_zero, hparts_jx, hparts_jy, subsetProb_singleton, subsetProb_singleton]
    rw [hR_ent]

private def example2Child0 : DecisionTree 3 (Fin 5) :=
  .branch fun k : Fin 3 ↦ if k = 0 then .leaf 0 else if k = 1 then .leaf 4 else .empty

private def example2Child2 : DecisionTree 3 (Fin 5) :=
  .branch fun k : Fin 3 ↦ if k = 0 then .leaf 1 else if k = 1 then .leaf 3 else .empty

private lemma example2Child0_support : example2Child0.support = {0, 4} := by
  ext x
  simp only [example2Child0, DecisionTree.support_branch, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨k, hk⟩
    split_ifs at hk
    · simp only [DecisionTree.support_leaf, Finset.mem_singleton] at hk; subst hk; decide
    · simp only [DecisionTree.support_leaf, Finset.mem_singleton] at hk; subst hk; decide
    · simp only [DecisionTree.support_empty, Finset.notMem_empty] at hk
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private lemma example2Child2_support : example2Child2.support = {1, 3} := by
  ext x
  simp only [example2Child2, DecisionTree.support_branch, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨k, hk⟩
    split_ifs at hk
    · simp only [DecisionTree.support_leaf, Finset.mem_singleton] at hk; subst hk; decide
    · simp only [DecisionTree.support_leaf, Finset.mem_singleton] at hk; subst hk; decide
    · simp only [DecisionTree.support_empty, Finset.notMem_empty] at hk
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private lemma example2Child0_isMIGC : example2Child0.IsMIGCTree example2PMF := by
  have hsupp₀ : (DecisionTree.branch fun k : Fin 3 ↦
      if k = 0 then (.leaf 0 : DecisionTree 3 (Fin 5))
      else if k = 1 then .leaf 4 else .empty).support = {0, 4} := example2Child0_support
  rw [example2Child0, DecisionTree.isMIGCTree_branch]
  refine ⟨by rw [hsupp₀]; decide,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, ?_,
    fun k ↦ by fin_cases k <;> simp⟩
  let S₀ : DPartition 3 ({0, 4} : Finset (Fin 5)) :=
    { parts := fun k ↦ if k = 0 then {0} else if k = 1 then {4} else ∅
      mem_iff := fun x ↦ by fin_cases x <;> decide
      disjoint := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all }
  have hopt₀ : IsOptimalUnconstrainedPartition example2PMF S₀ :=
    isOptimalUnconstrainedPartition_three_pair example2PMF (by decide)
      (by rw [example2PMF_toReal]; norm_num [example2Weight])
      (by rw [example2PMF_toReal]; norm_num [example2Weight])
      rfl rfl rfl
  let S₀' : DPartition 3 (DecisionTree.branch fun k : Fin 3 ↦
      if k = 0 then (.leaf 0 : DecisionTree 3 (Fin 5))
      else if k = 1 then .leaf 4 else .empty).support :=
    { parts := S₀.parts
      mem_iff := fun x ↦ by rw [hsupp₀]; exact S₀.mem_iff x
      disjoint := S₀.disjoint }
  refine ⟨S₀', fun k ↦ ?_, ?_⟩
  · dsimp only [S₀', S₀]
    split_ifs <;> simp
  · rw [isOptimalUnconstrainedPartition_iff]
    intro R
    let R' : DPartition 3 ({0, 4} : Finset (Fin 5)) :=
      { parts := R.parts
        mem_iff := fun x ↦ by rw [← hsupp₀]; exact R.mem_iff x
        disjoint := R.disjoint }
    simpa [partitionEntropy_def, S₀', R'] using
      (isOptimalUnconstrainedPartition_iff example2PMF).mp hopt₀ R'

private lemma example2Child2_isMIGC : example2Child2.IsMIGCTree example2PMF := by
  have hsupp₂ : (DecisionTree.branch fun k : Fin 3 ↦
      if k = 0 then (.leaf 1 : DecisionTree 3 (Fin 5))
      else if k = 1 then .leaf 3 else .empty).support = {1, 3} := example2Child2_support
  rw [example2Child2, DecisionTree.isMIGCTree_branch]
  refine ⟨by rw [hsupp₂]; decide,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, ?_,
    fun k ↦ by fin_cases k <;> simp⟩
  let S₂ : DPartition 3 ({1, 3} : Finset (Fin 5)) :=
    { parts := fun k ↦ if k = 0 then {1} else if k = 1 then {3} else ∅
      mem_iff := fun x ↦ by fin_cases x <;> decide
      disjoint := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all }
  have hopt₂ : IsOptimalUnconstrainedPartition example2PMF S₂ :=
    isOptimalUnconstrainedPartition_three_pair example2PMF (by decide)
      (by rw [example2PMF_toReal]; norm_num [example2Weight])
      (by rw [example2PMF_toReal]; norm_num [example2Weight])
      rfl rfl rfl
  let S₂' : DPartition 3 (DecisionTree.branch fun k : Fin 3 ↦
      if k = 0 then (.leaf 1 : DecisionTree 3 (Fin 5))
      else if k = 1 then .leaf 3 else .empty).support :=
    { parts := S₂.parts
      mem_iff := fun x ↦ by rw [hsupp₂]; exact S₂.mem_iff x
      disjoint := S₂.disjoint }
  refine ⟨S₂', fun k ↦ ?_, ?_⟩
  · dsimp only [S₂', S₂]
    split_ifs <;> simp
  · rw [isOptimalUnconstrainedPartition_iff]
    intro R
    let R' : DPartition 3 ({1, 3} : Finset (Fin 5)) :=
      { parts := R.parts
        mem_iff := fun x ↦ by rw [← hsupp₂]; exact R.mem_iff x
        disjoint := R.disjoint }
    simpa [partitionEntropy_def, S₂', R'] using
      (isOptimalUnconstrainedPartition_iff example2PMF).mp hopt₂ R'

private lemma example2_migc_tree_support_eq :
    example2_migc_tree.support = (Finset.univ : Finset (Fin 5)) := by
  have htree : example2_migc_tree = DecisionTree.branch fun j : Fin 3 ↦
      if j = 0 then example2Child0 else if j = 1 then .leaf 2 else example2Child2 := rfl
  rw [htree, DecisionTree.support_branch]
  have hsupp : ∀ j : Fin 3,
      (if j = 0 then example2Child0 else if j = 1 then .leaf 2 else example2Child2).support =
        example2RootPartition.parts j := by
    intro j
    rw [example2RootPartition_parts]
    split_ifs
    · exact example2Child0_support
    · simp
    · exact example2Child2_support
  simp only [hsupp]
  exact example2RootPartition.biUnion_parts

/-- **Unconstrained MIGC optimality of the ternary tree in Example 2** (`MIGC.tex:295`, Fig. 3):
every internal split of `example2_migc_tree` maximizes unconstrained $3$-ary partition entropy. -/
theorem example2_migc_tree_isMIGC :
    example2_migc_tree.IsMIGCTree example2PMF := by
  have htree : example2_migc_tree = DecisionTree.branch fun j : Fin 3 ↦
      if j = 0 then example2Child0 else if j = 1 then .leaf 2 else example2Child2 := rfl
  rw [htree, DecisionTree.isMIGCTree_branch]
  have hchild_supp : ∀ j : Fin 3,
      (if j = 0 then example2Child0 else if j = 1 then .leaf 2 else example2Child2).support =
        example2RootPartition.parts j := by
    intro j
    rw [example2RootPartition_parts]
    split_ifs
    · exact example2Child0_support
    · simp
    · exact example2Child2_support
  have hsupp_root : (DecisionTree.branch fun j : Fin 3 ↦
      if j = 0 then example2Child0 else if j = 1 then .leaf 2 else example2Child2).support =
      Finset.univ := example2_migc_tree_support_eq
  refine ⟨by rw [hsupp_root]; decide, ?_, ?_, fun j ↦ ?_⟩
  · intro i j hij
    rw [hchild_supp i, hchild_supp j]
    exact example2RootPartition.disjoint hij
  · let S_root : DPartition 3 (DecisionTree.branch fun j : Fin 3 ↦
        if j = 0 then example2Child0 else if j = 1 then .leaf 2 else example2Child2).support :=
      { parts := example2RootPartition.parts
        mem_iff := fun x ↦ by rw [hsupp_root]; exact example2RootPartition.mem_iff x
        disjoint := example2RootPartition.disjoint }
    refine ⟨S_root, fun j ↦ (hchild_supp j).symm, ?_⟩
    rw [isOptimalUnconstrainedPartition_iff]
    intro R
    let R' : DPartition 3 (Finset.univ : Finset (Fin 5)) :=
      { parts := R.parts
        mem_iff := fun x ↦ by rw [← hsupp_root]; exact R.mem_iff x
        disjoint := R.disjoint }
    have hopt := (isOptimalUnconstrainedPartition_iff example2PMF).mp
      example2_root_partition_isOptimal R'
    simpa [partitionEntropy_def, S_root, R'] using hopt
  · split_ifs
    · exact example2Child0_isMIGC
    · simp
    · exact example2Child2_isMIGC

/-- The ternary MIGC decision tree of Fig. 3 is valid for `Finset.univ : Finset (Fin 5)`. -/
theorem example2_migc_tree_isValidFor :
    example2_migc_tree.IsValidFor (Finset.univ : Finset (Fin 5)) :=
  (DecisionTree.isValidFor_iff _ _).mpr
    ⟨example2_migc_tree_isMIGC.isValidTree, example2_migc_tree_support_eq⟩

/-- The expected query count of the ternary MIGC tree in Example 2 is $1.7 = 17 / 10$. -/
theorem example2_migc_expectedCodeLength :
    InformationTheory.expectedCodeLength example2PMF example2_migc_tree.codeLength = 17 / 10 := by
  have hval := ((DecisionTree.isValidFor_iff _ _).mp example2_migc_tree_isValidFor).1
  have hval₀ : (DecisionTree.branch fun k : Fin 3 ↦
      if k = 0 then (.leaf 0 : DecisionTree 3 (Fin 5))
      else if k = 1 then .leaf 4 else .empty).IsValidTree :=
    ((DecisionTree.isValidTree_branch _).mp hval).2.2 0
  have hval₂ : (DecisionTree.branch fun k : Fin 3 ↦
      if k = 0 then (.leaf 1 : DecisionTree 3 (Fin 5))
      else if k = 1 then .leaf 3 else .empty).IsValidTree :=
    ((DecisionTree.isValidTree_branch _).mp hval).2.2 2
  have hl0 : example2_migc_tree.codeLength 0 = 2 := by
    rw [example2_migc_tree, DecisionTree.codeLength_branch_of_mem hval (j₀ := 0) (by
      simp only [↓reduceIte, DecisionTree.support_branch, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      exact ⟨0, by simp⟩)]
    simp only [↓reduceIte]
    rw [DecisionTree.codeLength_branch_of_mem hval₀ (j₀ := 0) (by simp)]
    simp only [↓reduceIte, DecisionTree.codeLength_leaf]
  have hl1 : example2_migc_tree.codeLength 1 = 2 := by
    rw [example2_migc_tree, DecisionTree.codeLength_branch_of_mem hval (j₀ := 2) (by
      simp only [Fin.reduceEq, ↓reduceIte, DecisionTree.support_branch, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      exact ⟨0, by simp⟩)]
    simp only [Fin.reduceEq, ↓reduceIte]
    rw [DecisionTree.codeLength_branch_of_mem hval₂ (j₀ := 0) (by simp)]
    simp only [↓reduceIte, DecisionTree.codeLength_leaf]
  have hl2 : example2_migc_tree.codeLength 2 = 1 := by
    rw [example2_migc_tree, DecisionTree.codeLength_branch_of_mem hval (j₀ := 1) (by simp)]
    simp only [Fin.reduceEq, ↓reduceIte, DecisionTree.codeLength_leaf]
  have hl3 : example2_migc_tree.codeLength 3 = 2 := by
    rw [example2_migc_tree, DecisionTree.codeLength_branch_of_mem hval (j₀ := 2) (by
      simp only [Fin.reduceEq, ↓reduceIte, DecisionTree.support_branch, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      exact ⟨1, by simp⟩)]
    simp only [Fin.reduceEq, ↓reduceIte]
    rw [DecisionTree.codeLength_branch_of_mem hval₂ (j₀ := 1) (by simp)]
    simp only [Fin.reduceEq, ↓reduceIte, DecisionTree.codeLength_leaf]
  have hl4 : example2_migc_tree.codeLength 4 = 2 := by
    rw [example2_migc_tree, DecisionTree.codeLength_branch_of_mem hval (j₀ := 0) (by
      simp only [↓reduceIte, DecisionTree.support_branch, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      exact ⟨1, by simp⟩)]
    simp only [↓reduceIte]
    rw [DecisionTree.codeLength_branch_of_mem hval₀ (j₀ := 1) (by simp)]
    simp only [Fin.reduceEq, ↓reduceIte, DecisionTree.codeLength_leaf]
  rw [InformationTheory.expectedCodeLength_def, Fin.sum_univ_five]
  simp only [hl0, hl1, hl2, hl3, hl4, example2PMF_toReal, example2Weight]
  norm_num

end Example2

/-! ### Section 3: Application to DNA Detection (Section IV-B, Fig. 6) -/

section DNADetection

/-- State space of pairs `(A, B)` of single-exon target genes among `N` exons (`MIGC.tex:484`). -/
abbrev ExonPair (N : ℕ) : Type := Fin N × Fin N

private def dnaIntervalPart (N : ℕ) (a b : Fin N) (j : Fin 4) : Finset (ExonPair N) :=
  if j = 0 then
    Finset.univ.filter fun p : ExonPair N ↦ p.1 ∈ Finset.Icc a b ∧ p.2 ∉ Finset.Icc a b
  else if j = 1 then
    Finset.univ.filter fun p : ExonPair N ↦ p.1 ∉ Finset.Icc a b ∧ p.2 ∈ Finset.Icc a b
  else if j = 2 then
    Finset.univ.filter fun p : ExonPair N ↦ p.1 ∈ Finset.Icc a b ∧ p.2 ∈ Finset.Icc a b
  else
    Finset.univ.filter fun p : ExonPair N ↦ p.1 ∉ Finset.Icc a b ∧ p.2 ∉ Finset.Icc a b

/-- The $4$-ary partition of exon pairs `(A, B)` induced by detecting a continuous exon interval
`Finset.Icc a b` (`MIGC.tex:484-485`, Fig. 6):
- `0`: "detect A" ($A \in [a, b], B \notin [a, b]$),
- `1`: "detect B" ($A \notin [a, b], B \in [a, b]$),
- `2`: "detect A and B" ($A \in [a, b], B \in [a, b]$),
- `3`: "detect neither" ($A \notin [a, b], B \notin [a, b]$). -/
def dnaIntervalPartition (N : ℕ) (a b : Fin N) :
    DPartition 4 (Finset.univ : Finset (ExonPair N)) where
  parts := dnaIntervalPart N a b
  mem_iff p := by
    simp only [Finset.mem_univ, true_iff]
    by_cases hp1 : p.1 ∈ Finset.Icc a b <;> by_cases hp2 : p.2 ∈ Finset.Icc a b
    · refine ⟨2, ?_⟩
      simp only [dnaIntervalPart, Fin.reduceEq, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨hp1, hp2⟩
    · refine ⟨0, ?_⟩
      simp only [dnaIntervalPart, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp1, hp2⟩
    · refine ⟨1, ?_⟩
      simp only [dnaIntervalPart, Fin.reduceEq, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨hp1, hp2⟩
    · refine ⟨3, ?_⟩
      simp only [dnaIntervalPart, Fin.reduceEq, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨hp1, hp2⟩
  disjoint i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all [dnaIntervalPart, Finset.disjoint_left]

/-- Evaluation of the four outcome subsets of `dnaIntervalPartition`. -/
@[simp, grind =] lemma dnaIntervalPartition_parts (N : ℕ) (a b : Fin N) (j : Fin 4) :
    (dnaIntervalPartition N a b).parts j =
      if j = 0 then
        Finset.univ.filter fun p : ExonPair N ↦ p.1 ∈ Finset.Icc a b ∧ p.2 ∉ Finset.Icc a b
      else if j = 1 then
        Finset.univ.filter fun p : ExonPair N ↦ p.1 ∉ Finset.Icc a b ∧ p.2 ∈ Finset.Icc a b
      else if j = 2 then
        Finset.univ.filter fun p : ExonPair N ↦ p.1 ∈ Finset.Icc a b ∧ p.2 ∈ Finset.Icc a b
      else
        Finset.univ.filter fun p : ExonPair N ↦ p.1 ∉ Finset.Icc a b ∧ p.2 ∉ Finset.Icc a b := by
  rfl

/-- Constrained $4$-ary query family consisting of all continuous interval detections $[a, b]$
($a \le b$) across `N` exons (`MIGC.tex:484-493`). -/
def dnaQueryFamily (N : ℕ) : Set (DPartition 4 (Finset.univ : Finset (ExonPair N))) :=
  { S | ∃ a b : Fin N, a ≤ b ∧ S = dnaIntervalPartition N a b }

/-- For $1 \le N$, the continuous-interval DNA query family is nonempty. -/
lemma dnaQueryFamily_nonempty {N : ℕ} (hN : 1 ≤ N) : (dnaQueryFamily N).Nonempty := by
  let z : Fin N := ⟨0, by omega⟩
  exact ⟨dnaIntervalPartition N z z, z, z, le_rfl, rfl⟩

end DNADetection

/-! ### Section 4: Application to 2-Player Battleship (Section IV-C) -/

section Battleship

/-- Grid coordinates $(i, j)$ on the $10 \times 10$ Battleship board (`MIGC.tex:512, 520`). -/
abbrev BoardCoord : Type := Fin 10 × Fin 10

/-- Legality predicate for two players' ship placements `S₁, S₂ : Finset BoardCoord` on the
$10 \times 10$ board (`MIGC.tex:516-522`): disjoint ship sets of $5 + 3 = 8$ squares each. -/
def IsLegalTwoPlayerShips (s₁ s₂ : Finset BoardCoord) : Prop :=
  Disjoint s₁ s₂ ∧ s₁.card = 8 ∧ s₂.card = 8

/-- Definitional unfolding of `IsLegalTwoPlayerShips`. -/
lemma isLegalTwoPlayerShips_def (s₁ s₂ : Finset BoardCoord) :
    IsLegalTwoPlayerShips s₁ s₂ = (Disjoint s₁ s₂ ∧ s₁.card = 8 ∧ s₂.card = 8) := by rfl

/-- Equivalence characterization of `IsLegalTwoPlayerShips`. -/
@[simp, grind =] lemma isLegalTwoPlayerShips_iff {s₁ s₂ : Finset BoardCoord} :
    IsLegalTwoPlayerShips s₁ s₂ ↔ Disjoint s₁ s₂ ∧ s₁.card = 8 ∧ s₂.card = 8 := by rfl

/-- Explicit witness showing that disjoint $1 \times 5$ and $1 \times 3$ ship placements for two
players exist on the $10 \times 10$ board. -/
theorem exists_isLegalTwoPlayerShips :
    ∃ s₁ s₂ : Finset BoardCoord, IsLegalTwoPlayerShips s₁ s₂ := by
  let s₁ : Finset BoardCoord :=
    {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2)}
  let s₂ : Finset BoardCoord :=
    {(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2)}
  refine ⟨s₁, s₂, ?_⟩
  rw [isLegalTwoPlayerShips_iff]
  decide

private def battleshipBombPart (Ω : Finset (Finset BoardCoord × Finset BoardCoord))
    (c : BoardCoord) (j : Fin 3) : Finset (Finset BoardCoord × Finset BoardCoord) :=
  if j = 0 then
    Ω.filter fun ω ↦ c ∈ ω.1
  else if j = 1 then
    Ω.filter fun ω ↦ c ∈ ω.2
  else
    Ω.filter fun ω ↦ c ∉ ω.1 ∧ c ∉ ω.2

/-- The $3$-ary partition of disjoint two-player board layouts `Ω` induced by bombing grid
coordinate `c : BoardCoord` (`MIGC.tex:516-520`):
- `0`: "hit player 1's ship" ($c \in S_1$),
- `1`: "hit player 2's ship" ($c \in S_2$),
- `2`: "hit nothing" ($c \notin S_1$ and $c \notin S_2$). -/
def battleshipBombPartition (Ω : Finset (Finset BoardCoord × Finset BoardCoord))
    (hdisj : ∀ ω ∈ Ω, Disjoint ω.1 ω.2) (c : BoardCoord) :
    DPartition 3 Ω where
  parts := battleshipBombPart Ω c
  mem_iff ω := by
    constructor
    · intro hω
      by_cases hc1 : c ∈ ω.1
      · exact ⟨0, by simp [battleshipBombPart, hω, hc1]⟩
      · by_cases hc2 : c ∈ ω.2
        · exact ⟨1, by simp [battleshipBombPart, hω, hc2]⟩
        · exact ⟨2, by simp [battleshipBombPart, hω, hc1, hc2]⟩
    · rintro ⟨j, hj⟩
      dsimp only [battleshipBombPart] at hj
      split_ifs at hj <;> exact (Finset.mem_filter.mp hj).1
  disjoint i j hij := by
    dsimp only
    rw [Finset.disjoint_left]
    intro ω hωi hωj
    dsimp only [battleshipBombPart] at hωi hωj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.reduceEq, Finset.mem_filter] at hωi hωj
      exact (Finset.disjoint_left.mp (hdisj ω hωi.1)) hωi.2 hωj.2
    · simp only [Fin.zero_eta, ↓reduceIte, Finset.mem_filter] at hωi
      split_ifs at hωj with hj0 hj1
      · exact absurd hj0 (by decide)
      · exact absurd hj1 (by decide)
      · rw [Finset.mem_filter] at hωj; exact hωj.2.1 hωi.2
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.reduceEq, ↓reduceIte, Finset.mem_filter] at hωi hωj
      exact (Finset.disjoint_left.mp (hdisj ω hωi.1)) hωj.2 hωi.2
    · exact hij rfl
    · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_filter] at hωi
      split_ifs at hωj with hj0 hj1
      · exact absurd hj0 (by decide)
      · exact absurd hj1 (by decide)
      · rw [Finset.mem_filter] at hωj; exact hωj.2.2 hωi.2
    · simp only [Fin.zero_eta, ↓reduceIte, Finset.mem_filter] at hωj
      split_ifs at hωi with hi0 hi1
      · exact absurd hi0 (by decide)
      · exact absurd hi1 (by decide)
      · rw [Finset.mem_filter] at hωi; exact hωi.2.1 hωj.2
    · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_filter] at hωj
      split_ifs at hωi with hi0 hi1
      · exact absurd hi0 (by decide)
      · exact absurd hi1 (by decide)
      · rw [Finset.mem_filter] at hωi; exact hωi.2.2 hωj.2
    · exact hij rfl

/-- Evaluation of the three hit-outcome subsets of `battleshipBombPartition`. -/
@[simp, grind =] lemma battleshipBombPartition_parts
    (Ω : Finset (Finset BoardCoord × Finset BoardCoord))
    (hdisj : ∀ ω ∈ Ω, Disjoint ω.1 ω.2) (c : BoardCoord) (j : Fin 3) :
    (battleshipBombPartition Ω hdisj c).parts j =
      if j = 0 then
        Ω.filter fun ω ↦ c ∈ ω.1
      else if j = 1 then
        Ω.filter fun ω ↦ c ∈ ω.2
      else
        Ω.filter fun ω ↦ c ∉ ω.1 ∧ c ∉ ω.2 := by
  rfl

/-- **Theoretical minimum average tries in 2-player Battleship** (`MIGC.tex:522`): on any uniform
layout space `Ω` of cardinality $3^{12}$, every valid ternary decision tree `t` for `Finset.univ`
requires expected number of bombing tries at least $12$. -/
theorem battleship_uniform_min_tries_ge_twelve {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] (hcard : Fintype.card Ω = 3 ^ 12) {t : DecisionTree 3 Ω}
    (hval : t.IsValidFor (Finset.univ : Finset Ω)) :
    (12 : ℝ) ≤ InformationTheory.expectedCodeLength (PMF.uniformFintype Ω) t.codeLength := by
  have hlb := DecisionTree.IsValidFor.pmfEntropyBase_le_expectedCodeLength
    (by decide : 2 ≤ 3) (PMF.uniformFintype Ω) hval
  have hent : InformationTheory.pmfEntropyBase 3 (PMF.uniformFintype Ω) = 12 := by
    rw [InformationTheory.pmfEntropyBase_def]
    have hsh : ∑ ω : Ω, Real.negMulLog ((PMF.uniformFintype Ω ω).toReal) =
        InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype Ω) := by
      rw [InformationTheory.pmfShannonEntropyReal_def]
    rw [hsh,
      (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Ω)).mpr rfl,
      hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_ofNat]
    have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog3]
  linarith

/-- **Board uncertainty formula in 2-player Battleship** (`MIGC.tex:541`): for any nonempty finite
set $X_t \subseteq \Omega$ of surviving board layouts consistent with the first $t$ bombing
results, the base-$3$ Shannon entropy of the uniform distribution on $X_t$ equals
$H(X_t) = \log_3 |X_t| = \log |X_t| / \log 3$. -/
theorem battleship_board_uncertainty_eq_log3 {Ω : Type*} (X_t : Finset Ω) (hXt : X_t.Nonempty) :
    InformationTheory.pmfEntropyBase 3 (@PMF.uniformFintype X_t _ hXt.to_subtype) =
      Real.log (X_t.card : ℝ) / Real.log 3 := by
  let _ : Nonempty X_t := hXt.to_subtype
  rw [InformationTheory.pmfEntropyBase_def]
  have hsh : ∑ ω : X_t, Real.negMulLog ((PMF.uniformFintype X_t ω).toReal) =
      InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype X_t) := by
    rw [InformationTheory.pmfShannonEntropyReal_def]
  rw [hsh,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype X_t)).mpr rfl,
    Fintype.card_coe, Nat.cast_ofNat]

/-- **Termination condition for Battleship uncertainty** (`MIGC.tex:541`): the board uncertainty
$H(X_t) = \log_3 |X_t|$ vanishes if and only if $|X_t| = 1$ (a unique layout remains). -/
theorem battleship_board_uncertainty_eq_zero_iff {Ω : Type*} (X_t : Finset Ω) (hXt : X_t.Nonempty) :
    InformationTheory.pmfEntropyBase 3 (@PMF.uniformFintype X_t _ hXt.to_subtype) = 0 ↔
      X_t.card = 1 := by
  rw [battleship_board_uncertainty_eq_log3 X_t hXt]
  have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hcard_pos : (0 : ℝ) < (X_t.card : ℝ) := Nat.cast_pos.mpr hXt.card_pos
  rw [div_eq_zero_iff]
  simp only [hlog3, or_false, Real.log_eq_zero, hcard_pos.ne', false_or]
  constructor
  · rintro (h1 | hm1)
    · exact Nat.cast_eq_one.mp h1
    · linarith
  · intro h1
    left
    exact Nat.cast_eq_one.mpr h1

end Battleship

end Papers.arxiv_2405_16753

end
