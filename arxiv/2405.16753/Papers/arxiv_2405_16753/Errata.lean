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

public import Papers.arxiv_2405_16753.Optimality
public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Source Discrepancy Counterexamples and Sharp Repairs

Formalizes compiling counterexamples and sharp repairs for two minor notation/statement
discrepancies in `arXiv:2405.16753v1` (`MIGC.tex`):

1. **Lemma 2 (`MIGC.tex:373`)**: the literal inequality $L_D \le \lceil \log p \rceil$ has a
   missing minus sign and logarithm base $D$ ($\lceil \log p \rceil \le 0$ for $p \in (0, 1]$).
   On a uniform binary distribution over `Bool`, $L_2 = 1 > 0 = \lceil \log(1/2) \rceil$; the
   intended bound is $L_D \le \lceil -\log_D p \rceil$
   (`lemma_two_codeLength_le_shannonCodeLength`).
2. **Proof of Lemma 2 (`MIGC.tex:387`, `MIGC.tex:389-396`)**:
   - The strict-inequality sorting assumption $p_{n(i)} < p_{n(j)}$ for $i < j$ fails on
     distributions with equal sibling masses (e.g., uniform over `Bool`, where both children
     have mass $1/2$). Non-strict sorting $p_{n(i)} \le p_{n(j)}$ is required and suffices.
   - When $D$ exceeds the number of remaining symbols in a node (e.g., $D = 3$ on a 2-symbol
     node, as in Example 2 Fig. 3), the smallest child part is empty (`p_{k+1(1)} = 0`), so
     $1 + p_{k+1(1)} = 1$ does not strictly exceed $1$. Restricting $p_{k+1(1)}$ to the minimal
     *positive-mass* sibling ensures $p_{k+1(1)} > 0$.

## Main declarations
- `erratum_lemma2_literal_sign_counterexample`
- `erratum_lemma2_strict_order_counterexample`
- `erratum_lemma2_empty_sibling_counterexample`

## Source correspondence
In `MIGC.tex` (`arXiv:2405.16753v1`, Section III-C):
- Lemma 2 (`MIGC.tex:372-374`): `erratum_lemma2_literal_sign_counterexample`
- Lemma 2 proof (`MIGC.tex:387`, `MIGC.tex:389-399`, `MIGC.tex:291-301`):
  `erratum_lemma2_strict_order_counterexample`, `erratum_lemma2_empty_sibling_counterexample`
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2405_16753

/-- Counterexample to the literal inequality $L_D \le \lceil \log p \rceil$ in Lemma 2
(`MIGC.tex:373`, missing minus sign and base $D$): on the uniform distribution
`PMF.uniformFintype Bool` and the optimal binary MIGC tree, `t.codeLength true = 1` while
`⌈Real.log (1 / 2)⌉ ≤ 0`. -/
theorem erratum_lemma2_literal_sign_counterexample :
    ∃ (p : PMF Bool) (t : DecisionTree 2 Bool),
      t.IsMIGCTree p ∧ t.IsValidFor (Finset.univ : Finset Bool) ∧
        (p true).toReal = 1 / 2 ∧
        (⌈Real.log (p true).toReal⌉ : ℤ) < (t.codeLength true : ℤ) := by
  let p : PMF Bool := PMF.uniformFintype Bool
  let ch : Fin 2 → DecisionTree 2 Bool := fun j ↦ if j = 0 then .leaf false else .leaf true
  let t : DecisionTree 2 Bool := .branch ch
  have hsupp_eq : t.support = (Finset.univ : Finset Bool) := by
    ext b
    cases b
    · rw [DecisionTree.support_branch, Finset.mem_biUnion]
      exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨0, Finset.mem_univ _, by simp [ch]⟩⟩
    · rw [DecisionTree.support_branch, Finset.mem_biUnion]
      exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨1, Finset.mem_univ _, by simp [ch]⟩⟩
  have hdisj : Pairwise fun j q : Fin 2 ↦ Disjoint (ch j).support (ch q).support := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ch]
  let S : DPartition 2 t.support :=
    DPartition.ofBiUnion (fun j ↦ (ch j).support) (DecisionTree.support_branch ch).symm hdisj
  have hSopt : IsOptimalUnconstrainedPartition p S := by
    rw [isOptimalUnconstrainedPartition_iff]
    intro R
    rw [partitionEntropy_def, partitionEntropy_def]
    have hS0 : subsetProb p (S.parts 0) = 1 / 2 := by
      simp [S, ch, p, subsetProb_singleton]
    have hS1 : subsetProb p (S.parts 1) = 1 / 2 := by
      simp [S, ch, p, subsetProb_singleton]
    have hS_ent :
        ∑ j : Fin 2, Real.negMulLog (subsetProb p (S.parts j)) =
          Real.negMulLog (1 / 2) + Real.negMulLog (1 / 2) := by
      rw [Fin.sum_univ_two, hS0, hS1]
    have hsumR : subsetProb p (R.parts 0) + subsetProb p (R.parts 1) = 1 := by
      have hs := sum_subsetProb_parts p R
      rw [Fin.sum_univ_two] at hs
      rw [hs, hsupp_eq, subsetProb_univ]
    have hR0_nn : 0 ≤ subsetProb p (R.parts 0) := subsetProb_nonneg p _
    have hR1_nn : 0 ≤ subsetProb p (R.parts 1) := subsetProb_nonneg p _
    have hconc := Real.strictConcaveOn_negMulLog.concaveOn.2
      hR0_nn hR1_nn (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid : (1 / 2 : ℝ) • subsetProb p (R.parts 0) + (1 / 2 : ℝ) • subsetProb p (R.parts 1) =
        1 / 2 := by
      simp only [smul_eq_mul]
      linarith
    rw [hmid] at hconc
    simp only [smul_eq_mul] at hconc
    rw [Fin.sum_univ_two, hS_ent]
    linarith
  have hmigc : t.IsMIGCTree p := by
    rw [DecisionTree.isMIGCTree_branch]
    refine ⟨by rw [hsupp_eq]; decide, hdisj, ⟨S, fun j ↦ by simp [S], hSopt⟩, fun j ↦ ?_⟩
    fin_cases j <;> simp [ch]
  have hval : t.IsValidFor (Finset.univ : Finset Bool) :=
    (DecisionTree.isValidFor_iff _ _).mpr ⟨hmigc.isValidTree, hsupp_eq⟩
  have hptrue : (p true).toReal = 1 / 2 := by
    simp [p, PMF.uniformFintype_apply]
  have hcl : t.codeLength true = 1 := by
    have h1 : true ∈ (ch 1).support := by simp [ch]
    rw [DecisionTree.codeLength_branch_of_mem ((DecisionTree.isValidFor_iff _ _).mp hval).1 h1]
    simp [ch]
  have hlog_neg : Real.log (1 / 2 : ℝ) ≤ 0 := by
    exact Real.log_nonpos (by norm_num) (by norm_num)
  have hceil_le : (⌈Real.log (1 / 2 : ℝ)⌉ : ℤ) ≤ 0 := Int.ceil_le.mpr (by exact_mod_cast hlog_neg)
  refine ⟨p, t, hmigc, hval, hptrue, ?_⟩
  rw [hptrue, hcl]
  omega

/-- Counterexample showing strict sibling probability inequality $p_{n(i)} < p_{n(j)}$ for
$i < j$ (`MIGC.tex:387`) cannot hold on all optimal partitions: on the uniform distribution over
`Bool`, both child parts of the optimal binary partition have equal probability $1/2$. -/
theorem erratum_lemma2_strict_order_counterexample :
    ∃ (p : PMF Bool) (S : DPartition 2 (Finset.univ : Finset Bool)),
      IsOptimalUnconstrainedPartition p S ∧
        ∃ i j : Fin 2, i < j ∧ subsetProb p (S.parts i) = subsetProb p (S.parts j) := by
  let p : PMF Bool := PMF.uniformFintype Bool
  let S : DPartition 2 (Finset.univ : Finset Bool) :=
    { parts := fun j ↦ if j = 0 then {false} else {true}
      mem_iff := fun b ↦ by
        cases b
        · exact ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ Finset.mem_univ _⟩
        · exact ⟨fun _ ↦ ⟨1, by simp⟩, fun _ ↦ Finset.mem_univ _⟩
      disjoint := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all }
  have hSopt : IsOptimalUnconstrainedPartition p S := by
    rw [isOptimalUnconstrainedPartition_iff]
    intro R
    rw [partitionEntropy_def, partitionEntropy_def]
    have hS0 : subsetProb p (S.parts 0) = 1 / 2 := by
      simp [S, p, subsetProb_singleton]
    have hS1 : subsetProb p (S.parts 1) = 1 / 2 := by
      simp [S, p, subsetProb_singleton]
    have hsumR : subsetProb p (R.parts 0) + subsetProb p (R.parts 1) = 1 := by
      have hs := sum_subsetProb_parts p R
      rwa [Fin.sum_univ_two, subsetProb_univ] at hs
    have hconc := Real.strictConcaveOn_negMulLog.concaveOn.2
      (subsetProb_nonneg p (R.parts 0)) (subsetProb_nonneg p (R.parts 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid : (1 / 2 : ℝ) • subsetProb p (R.parts 0) + (1 / 2 : ℝ) • subsetProb p (R.parts 1) =
        1 / 2 := by
      simp only [smul_eq_mul]
      linarith
    rw [hmid] at hconc
    simp only [smul_eq_mul] at hconc
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hS0, hS1]
    linarith
  refine ⟨p, S, hSopt, 0, 1, by decide, ?_⟩
  simp [S, p, subsetProb_singleton]

/-- Counterexample showing that for $D = 3$ on a 2-element subset (as in Example 2, Fig. 3),
an optimal partition has an empty part (`S.parts 2 = ∅`) of probability $0$, so the minimal
sibling probability across all $D$ parts is $p_{k+1(1)} = 0$ and fails $1 + p_{k+1(1)} > 1$
(`MIGC.tex:398`) unless restricted to positive-mass parts. -/
theorem erratum_lemma2_empty_sibling_counterexample :
    ∃ (p : PMF Bool) (S : DPartition 3 (Finset.univ : Finset Bool)),
      IsOptimalUnconstrainedPartition p S ∧
        (∃ j : Fin 3, subsetProb p (S.parts j) = 0) ∧
        ¬ (1 : ℝ) < 1 + ⨅ j : Fin 3, subsetProb p (S.parts j) := by
  let p : PMF Bool := PMF.uniformFintype Bool
  let S : DPartition 3 (Finset.univ : Finset Bool) :=
    { parts := fun j ↦ if j = 0 then {false} else if j = 1 then {true} else ∅
      mem_iff := fun b ↦ by
        cases b
        · exact ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ Finset.mem_univ _⟩
        · exact ⟨fun _ ↦ ⟨1, by simp⟩, fun _ ↦ Finset.mem_univ _⟩
      disjoint := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all }
  have hS0 : subsetProb p (S.parts 0) = 1 / 2 := by
    simp [S, p, subsetProb_singleton]
  have hS1 : subsetProb p (S.parts 1) = 1 / 2 := by
    simp [S, p, subsetProb_singleton]
  have hS2 : subsetProb p (S.parts 2) = 0 := by
    simp [S]
  have hSopt : IsOptimalUnconstrainedPartition p S := by
    rw [isOptimalUnconstrainedPartition_iff]
    intro R
    rw [partitionEntropy_def, partitionEntropy_def]
    have hS_ent :
        ∑ j : Fin 3, Real.negMulLog (subsetProb p (S.parts j)) =
          Real.negMulLog (1 / 2) + Real.negMulLog (1 / 2) := by
      rw [Fin.sum_univ_three, hS0, hS1, hS2, Real.negMulLog_zero, add_zero]
    have hbool_part : ∀ (U : Finset Bool),
        subsetProb p U = 0 ∨ subsetProb p U = 1 / 2 ∨ subsetProb p U = 1 := by
      intro U
      by_cases hf : false ∈ U <;> by_cases ht : true ∈ U
      · have hU : U = (Finset.univ : Finset Bool) := by
          ext b; cases b <;> simp [hf, ht]
        right; right; rw [hU, subsetProb_univ]
      · have hU : U = {false} := by
          ext b; cases b <;> simp [hf, ht]
        right; left; rw [hU, subsetProb_singleton]; simp [p, PMF.uniformFintype_apply]
      · have hU : U = {true} := by
          ext b; cases b <;> simp [hf, ht]
        right; left; rw [hU, subsetProb_singleton]; simp [p, PMF.uniformFintype_apply]
      · have hU : U = ∅ := by
          ext b; cases b <;> simp [hf, ht]
        left; rw [hU, subsetProb_empty]
    have hsumR : subsetProb p (R.parts 0) + subsetProb p (R.parts 1) +
        subsetProb p (R.parts 2) = 1 := by
      have hs := sum_subsetProb_parts p R
      rw [Fin.sum_univ_three, subsetProb_univ] at hs
      linarith
    have h2 : Real.negMulLog (1 / 2 : ℝ) + Real.negMulLog (1 / 2 : ℝ) = Real.log 2 := by
      simp only [Real.negMulLog_def, one_div, Real.log_inv]
      ring
    have hnonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [Fin.sum_univ_three, hS_ent]
    rcases hbool_part (R.parts 0) with h0 | h0 | h0 <;>
      rcases hbool_part (R.parts 1) with h1 | h1 | h1 <;>
      rcases hbool_part (R.parts 2) with h2' | h2' | h2' <;>
      simp only [h0, h1, h2', Real.negMulLog_zero, Real.negMulLog_one, add_zero, zero_add]
        at hsumR ⊢
    all_goals linarith
  have hinf : ⨅ j : Fin 3, subsetProb p (S.parts j) ≤ 0 := by
    calc ⨅ j : Fin 3, subsetProb p (S.parts j)
        ≤ subsetProb p (S.parts 2) := ciInf_le (Set.finite_range _).bddBelow 2
      _ = 0 := hS2
  refine ⟨p, S, hSopt, ⟨2, hS2⟩, ?_⟩
  linarith

end Papers.arxiv_2405_16753

end
