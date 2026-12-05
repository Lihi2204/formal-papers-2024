module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linard Hoessly, "Impossibility results for
   equating the Youden Index with average scoring rules and Tjur $R^2$-like metrics",
   arXiv:2411.05391 (v1), https://arxiv.org/abs/2411.05391v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05391.ScoringMetrics
public import PaperLib.Statistics.Classification.Agreement
public import PaperLib.Statistics.GeneralizedLinear.BinaryChoice

import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contingency Tables, Youden's Index, and Logistic Regression Predictions

Formalizes the $2 \times 2$ contingency-table framework, Youden's index, classifier-based
logistic regression maximum-likelihood predictions, and table-expanded scoring evaluations under
standard Lean axioms:

1. **Admissible $2 \times 2$ contingency tables**: the excluded boundary set $\mathcal{C}$ where
   $a + c = 0$ or $b + d = 0$ and its complement $\mathcal{A} = \mathbb{N}^4 \setminus \mathcal{C}$.
2. **Sample contingency counts and realizability**: true positive (`countTP`), false positive
   (`countFP`), false negative (`countFN`), and true negative (`countTN`) counts for binary
   predictions $\hat{y}$ and labels $y$, their partition of $\mathcal{X}_1$, $\mathcal{X}_0$, and
   $[n]$, and realizability of every tuple $(a, b, c, d) \in \mathbb{N}^4$ on `Fin (a + b + c + d)`.
3. **Youden's index and measure-theoretic bridge**: table rates `tableTPR`, `tableTNR`,
   `youdenIndex`, its determinant identity $(ad - bc) / ((a + c)(b + d))$, and exact agreement
   with `ProbabilityTheory.binaryTpr`, `ProbabilityTheory.binaryTnr`, and
   `ProbabilityTheory.youdenJ` on `empiricalConfusionMeasure`.
4. **Logistic regression prediction probabilities and Bernoulli NLL**: cell ratios
   `unitIntervalRatio` and `ratioSimplex` in $\Delta_1$, classifier-based logistic predictions
   `logisticPredProb` and `logisticPredSimplex`, and unique global minimization of the weighted
   cell Bernoulli negative log-likelihood `ProbabilityTheory.bernoulliNLL` at
   $\eta = \log(m / k)$ with $\sigma(\eta) = m / (m + k)$.
5. **Table-expanded scoring formulas and Tjur's $R^2$ factorization**: sample-faithful
   table evaluations `tableAvgScoringRule` and `tableEvalScoringRule`, the verbatim source
   expressions `sourceTableAvgScoringRule` and `sourceTableEvalScoringRule` with exact agreement
   criteria and admissible counterexamples, and the factorization of `tjurRSquared` at
   `logisticPredProb` as `youdenIndex` times $a / (a + b) - c / (c + d)$.

## Main declarations

- Admissible tables: `excludedTables`, `admissibleTables`, `mem_excludedTables_iff`,
  `mem_admissibleTables_iff`, `admissibleTables_total_pos`.
- Sample counts: `countTP`, `countFP`, `countFN`, `countTN`,
  `card_posOutcomeSet_eq_countTP_add_countFN`, `card_negOutcomeSet_eq_countFP_add_countTN`,
  `countTP_add_countFP_add_countFN_add_countTN`, `exists_sample_of_contingencyCounts`.
- Youden index and empirical measure: `tableTPR`, `tableTNR`, `youdenIndex`, `youdenIndex_def`,
  `youdenIndex_eq_tpr_add_tnr_sub_one`, `tableTPR_mem_Icc`, `tableTNR_mem_Icc`,
  `youdenIndex_mem_Icc`, `youdenIndex_eq_det_div`, `empiricalConfusionMeasure`,
  `isProbabilityMeasure_empiricalConfusionMeasure`, `binaryTpr_empiricalConfusionMeasure`,
  `binaryTnr_empiricalConfusionMeasure`, `youdenJ_empiricalConfusionMeasure`.
- Logistic regression predictions and MLE: `unitIntervalRatio`, `coe_unitIntervalRatio`,
  `ratioSimplex`, `simplexHomeomorphUnitIcc_ratioSimplex`, `ratioSimplex_zero_left`,
  `ratioSimplex_zero_right`, `logisticPredProb`, `logisticPredSimplex`,
  `simplexHomeomorphUnitIcc_logisticPredSimplex_coe`, `sigmoid_log_div_eq_ratio`,
  `isMinOn_bernoulliNLL_cell_iff`, `bernoulliNLL_cell_unique_min`,
  `existsUnique_isMinOn_bernoulliNLL_cell`, `sum_bernoulliNLL_classifier_eq`.
- Table scoring evaluations and Tjur factorization: `tableAvgScoringRule`,
  `tableEvalScoringRule`, `avgScoringRule_logisticPredSimplex_eq_tableAvgScoringRule`,
  `evalScoringRule_logisticPredSimplex_eq_tableEvalScoringRule`,
  `sourceTableAvgScoringRule`, `sourceTableEvalScoringRule`,
  `tableAvgScoringRule_eq_sourceTableAvgScoringRule_of_eq`,
  `tableEvalScoringRule_eq_sourceTableEvalScoringRule_of_eq`,
  `exists_counterexample_sourceTableAvgScoringRule_ne`,
  `exists_counterexample_sourceTableEvalScoringRule_ne`, `tjurRSquared_logisticPredProb_eq`.

## Source correspondence

From `arxiv_v14_Impossibility_Tjur_Youden.tex` (`arXiv:2411.05391v1`,
Section 2):

- $2 \times 2$ contingency table (lines 228–236): `countTP`, `countFP`, `countFN`, `countTN`,
  `card_posOutcomeSet_eq_countTP_add_countFN`, `card_negOutcomeSet_eq_countFP_add_countTN`,
  `countTP_add_countFP_add_countFN_add_countTN`, `exists_sample_of_contingencyCounts`.
- `\label{Youden}` and `\label{Youden2}`: `tableTPR`, `tableTNR`, `youdenIndex`,
  `youdenIndex_def`, `youdenIndex_eq_tpr_add_tnr_sub_one`, `youdenIndex_eq_det_div`,
  `empiricalConfusionMeasure`, `youdenJ_empiricalConfusionMeasure`.
- Logistic regression MLE $g_p$ (lines 243–249): `unitIntervalRatio`, `ratioSimplex`,
  `logisticPredProb`, `logisticPredSimplex`, `sigmoid_log_div_eq_ratio`,
  `bernoulliNLL_cell_unique_min`.
- Admissible tables $\mathcal{C}, \mathcal{A}$ (Remark 2.2): `excludedTables`,
  `admissibleTables`, `mem_excludedTables_iff`, `mem_admissibleTables_iff`,
  `admissibleTables_total_pos`.
- `\label{gen_score_applied}` and `\label{gen_Tjur_applied}`: `tableAvgScoringRule`,
  `tableEvalScoringRule`, `avgScoringRule_logisticPredSimplex_eq_tableAvgScoringRule`,
  `evalScoringRule_logisticPredSimplex_eq_tableEvalScoringRule`, `sourceTableAvgScoringRule`,
  `sourceTableEvalScoringRule`, `tjurRSquared_logisticPredProb_eq`.

## Formalization Notes

- Section 2, equations `\label{gen_score_applied}` and `\label{gen_Tjur_applied}` (lines 270–277
  of `arxiv_v14_Impossibility_Tjur_Youden.tex`, `arXiv:2411.05391v1`): in the contingency table
  (lines 230–236), $c$ counts observations with $(f_c(x_i) = 0, y_i = 1)$ and $d$ counts
  observations with $(f_c(x_i) = 0, y_i = 0)$. Consequently, in $Av_S((g_p(x_i), y_i)_{i \in [n]})$
  and $Ev_S((g_p(x_i), y_i)_{i \in [n]})$, the $c$ observations have outcome argument $1$
  ($c \cdot S(c/(c+d), 1)$) and the $d$ observations have outcome argument $0$
  ($d \cdot S(c/(c+d), 0)$), as formalized in `tableAvgScoringRule` and `tableEvalScoringRule`.
  The printed equations transpose the outcome arguments on the $c$ and $d$ terms to
  $c \cdot S(c/(c+d), 0)$ and $d \cdot S(c/(c+d), 1)` (`sourceTableAvgScoringRule` and
  `sourceTableEvalScoringRule`). For scoring rules with $S(q, 0) \neq S(q, 1)$, such as
  `brierScoringRule`, the printed identities fail on admissible contingency tables; see
  `exists_counterexample_sourceTableAvgScoringRule_ne` and
  `exists_counterexample_sourceTableEvalScoringRule_ne`. They agree with the sample averages
  when $S(\mathrm{ratioSimplex}\ c\ d, 0) = S(\mathrm{ratioSimplex}\ c\ d, 1)$ (in particular
  for `tjurIdentityScoringRule`), or when $c = d$ in the case of `sourceTableAvgScoringRule`.
-/

@[expose] public section

namespace Papers.arxiv_2411_05391

open scoped NNReal ENNReal

/-! ### Admissible $2 \times 2$ Contingency Tables -/

/-- Excluded $2 \times 2$ contingency tables $\mathcal{C} = \{(a, b, c, d) \in \mathbb{N}^4 \mid
a + c = 0 \lor b + d = 0\}$, where either the positive-outcome column or the negative-outcome
column has zero total count. -/
def excludedTables : Set (ℕ × ℕ × ℕ × ℕ) :=
  {t | t.1 + t.2.2.1 = 0 ∨ t.2.1 + t.2.2.2 = 0}

/-- Admissible $2 \times 2$ contingency tables $\mathcal{A} = \mathbb{N}^4 \setminus \mathcal{C}$,
where both ground-truth outcome classes have nonzero total count. -/
def admissibleTables : Set (ℕ × ℕ × ℕ × ℕ) :=
  Set.univ \ excludedTables

lemma excludedTables_def :
    excludedTables = {t : ℕ × ℕ × ℕ × ℕ | t.1 + t.2.2.1 = 0 ∨ t.2.1 + t.2.2.2 = 0} := rfl

lemma admissibleTables_def :
    admissibleTables = Set.univ \ excludedTables := rfl

@[simp, grind =]
lemma mem_excludedTables_iff (a b c d : ℕ) :
    (a, b, c, d) ∈ excludedTables ↔ a + c = 0 ∨ b + d = 0 := Iff.rfl

@[simp, grind =]
lemma mem_admissibleTables_iff (a b c d : ℕ) :
    (a, b, c, d) ∈ admissibleTables ↔ a + c ≠ 0 ∧ b + d ≠ 0 := by
  simp [admissibleTables_def, excludedTables_def, not_or]

/-- Every admissible $2 \times 2$ contingency table has strictly positive total count. -/
lemma admissibleTables_total_pos {a b c d : ℕ} (h : (a, b, c, d) ∈ admissibleTables) :
    0 < a + b + c + d := by
  rw [mem_admissibleTables_iff] at h
  omega

/-! ### Sample Contingency Counts and Realizability -/

/-- True positive count $a = |\{i \in [n] \mid \hat{y}_i = 1 \land y_i = 1\}|$. -/
def countTP {n : ℕ} (yhat y : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun i ↦ yhat i = 1 ∧ y i = 1)).card

/-- False positive count $b = |\{i \in [n] \mid \hat{y}_i = 1 \land y_i = 0\}|$. -/
def countFP {n : ℕ} (yhat y : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun i ↦ yhat i = 1 ∧ y i = 0)).card

/-- False negative count $c = |\{i \in [n] \mid \hat{y}_i = 0 \land y_i = 1\}|$. -/
def countFN {n : ℕ} (yhat y : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun i ↦ yhat i = 0 ∧ y i = 1)).card

/-- True negative count $d = |\{i \in [n] \mid \hat{y}_i = 0 \land y_i = 0\}|$. -/
def countTN {n : ℕ} (yhat y : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun i ↦ yhat i = 0 ∧ y i = 0)).card

lemma countTP_def {n : ℕ} (yhat y : Fin n → Fin 2) :
    countTP yhat y = (Finset.univ.filter (fun i ↦ yhat i = 1 ∧ y i = 1)).card := rfl

lemma countFP_def {n : ℕ} (yhat y : Fin n → Fin 2) :
    countFP yhat y = (Finset.univ.filter (fun i ↦ yhat i = 1 ∧ y i = 0)).card := rfl

lemma countFN_def {n : ℕ} (yhat y : Fin n → Fin 2) :
    countFN yhat y = (Finset.univ.filter (fun i ↦ yhat i = 0 ∧ y i = 1)).card := rfl

lemma countTN_def {n : ℕ} (yhat y : Fin n → Fin 2) :
    countTN yhat y = (Finset.univ.filter (fun i ↦ yhat i = 0 ∧ y i = 0)).card := rfl

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma posOutcomeSet_eq_union_filter {n : ℕ} (yhat y : Fin n → Fin 2) :
    posOutcomeSet y =
      Finset.univ.filter (fun i ↦ yhat i = 1 ∧ y i = 1) ∪
        Finset.univ.filter (fun i ↦ yhat i = 0 ∧ y i = 1) := by
  ext i
  simp only [mem_posOutcomeSet_iff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and]
  rcases fin_two_eq_zero_or_one (yhat i) with h | h <;> simp [h]

private lemma disjoint_filter_tp_fn {n : ℕ} (yhat y : Fin n → Fin 2) :
    Disjoint (Finset.univ.filter (fun i ↦ yhat i = 1 ∧ y i = 1))
      (Finset.univ.filter (fun i ↦ yhat i = 0 ∧ y i = 1)) := by
  rw [Finset.disjoint_left]
  intro i h1 h0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h0
  exact absurd (h1.1.symm.trans h0.1) (by decide)

private lemma negOutcomeSet_eq_union_filter {n : ℕ} (yhat y : Fin n → Fin 2) :
    negOutcomeSet y =
      Finset.univ.filter (fun i ↦ yhat i = 1 ∧ y i = 0) ∪
        Finset.univ.filter (fun i ↦ yhat i = 0 ∧ y i = 0) := by
  ext i
  simp only [mem_negOutcomeSet_iff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and]
  rcases fin_two_eq_zero_or_one (yhat i) with h | h <;> simp [h]

private lemma disjoint_filter_fp_tn {n : ℕ} (yhat y : Fin n → Fin 2) :
    Disjoint (Finset.univ.filter (fun i ↦ yhat i = 1 ∧ y i = 0))
      (Finset.univ.filter (fun i ↦ yhat i = 0 ∧ y i = 0)) := by
  rw [Finset.disjoint_left]
  intro i h1 h0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h0
  exact absurd (h1.1.symm.trans h0.1) (by decide)

/-- The positive outcome class $\mathcal{X}_1$ partitions into true positives and false
negatives. -/
lemma card_posOutcomeSet_eq_countTP_add_countFN {n : ℕ} (yhat y : Fin n → Fin 2) :
    (posOutcomeSet y).card = countTP yhat y + countFN yhat y := by
  rw [posOutcomeSet_eq_union_filter yhat y,
    Finset.card_union_of_disjoint (disjoint_filter_tp_fn yhat y), countTP_def, countFN_def]

/-- The negative outcome class $\mathcal{X}_0$ partitions into false positives and true
negatives. -/
lemma card_negOutcomeSet_eq_countFP_add_countTN {n : ℕ} (yhat y : Fin n → Fin 2) :
    (negOutcomeSet y).card = countFP yhat y + countTN yhat y := by
  rw [negOutcomeSet_eq_union_filter yhat y,
    Finset.card_union_of_disjoint (disjoint_filter_fp_tn yhat y), countFP_def, countTN_def]

/-- The four contingency table cell counts sum to the total sample size $n$. -/
lemma countTP_add_countFP_add_countFN_add_countTN {n : ℕ} (yhat y : Fin n → Fin 2) :
    countTP yhat y + countFP yhat y + countFN yhat y + countTN yhat y = n := by
  have htot := card_posOutcomeSet_add_card_negOutcomeSet y
  rw [card_posOutcomeSet_eq_countTP_add_countFN yhat y,
    card_negOutcomeSet_eq_countFP_add_countTN yhat y] at htot
  omega

private lemma card_fin_shift {n : ℕ} (l k : ℕ) (hlk : l + k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ l ≤ i.1 ∧ i.1 < l + k)).card = k := by
  induction k with
  | zero =>
    have hempty : Finset.univ.filter (fun i : Fin n ↦ l ≤ i.1 ∧ i.1 < l + 0) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.card_empty]
  | succ k ih =>
    let idx : Fin n := ⟨l + k, by omega⟩
    have hins : Finset.univ.filter (fun i : Fin n ↦ l ≤ i.1 ∧ i.1 < l + (k + 1)) =
        insert idx (Finset.univ.filter (fun i : Fin n ↦ l ≤ i.1 ∧ i.1 < l + k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]
      omega
    have hnot : idx ∉ Finset.univ.filter (fun i : Fin n ↦ l ≤ i.1 ∧ i.1 < l + k) := by
      simp [idx]
    rw [hins, Finset.card_insert_of_notMem hnot, ih (by omega)]

/-- Every $4$-tuple $(a, b, c, d) \in \mathbb{N}^4$ is realized as the contingency counts of a
binary classifier and outcome vector of length $a + b + c + d$. -/
theorem exists_sample_of_contingencyCounts (a b c d : ℕ) :
    ∃ yhat y : Fin (a + b + c + d) → Fin 2,
      countTP yhat y = a ∧ countFP yhat y = b ∧ countFN yhat y = c ∧ countTN yhat y = d := by
  let yhat : Fin (a + b + c + d) → Fin 2 := fun i ↦ if i.1 < a + b then 1 else 0
  let y : Fin (a + b + c + d) → Fin 2 :=
    fun i ↦ if i.1 < a ∨ (a + b ≤ i.1 ∧ i.1 < a + b + c) then 1 else 0
  refine ⟨yhat, y, ?_, ?_, ?_, ?_⟩
  · refine (countTP_def yhat y).trans (Eq.trans (congr_arg Finset.card ?_)
      (card_fin_shift (n := a + b + c + d) 0 a (by omega)))
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, yhat, y]
    split_ifs <;> simp_all <;> omega
  · refine (countFP_def yhat y).trans (Eq.trans (congr_arg Finset.card ?_)
      (card_fin_shift (n := a + b + c + d) a b (by omega)))
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, yhat, y]
    split_ifs <;> simp_all
    omega
  · refine (countFN_def yhat y).trans (Eq.trans (congr_arg Finset.card ?_)
      (card_fin_shift (n := a + b + c + d) (a + b) c (by omega)))
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, yhat, y]
    split_ifs <;> simp_all
    omega
  · refine (countTN_def yhat y).trans (Eq.trans (congr_arg Finset.card ?_)
      (card_fin_shift (n := a + b + c + d) (a + b + c) d (by omega)))
    ext i
    have hi : i.1 < a + b + c + d := i.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, yhat, y]
    split_ifs <;> simp_all <;> omega

/-! ### Youden's Index and Measure-Theoretic Bridge -/

/-- True positive rate (sensitivity) $\mathrm{TPR} = a / (a + c)$ of a $2 \times 2$
contingency table (`0` when $a + c = 0$ by totalized division). -/
noncomputable def tableTPR (a c : ℕ) : ℝ :=
  (a : ℝ) / ((a : ℝ) + (c : ℝ))

lemma tableTPR_def (a c : ℕ) : tableTPR a c = (a : ℝ) / ((a : ℝ) + (c : ℝ)) := rfl

/-- True negative rate (specificity) $\mathrm{TNR} = d / (b + d)$ of a $2 \times 2$
contingency table (`0` when $b + d = 0$ by totalized division). -/
noncomputable def tableTNR (b d : ℕ) : ℝ :=
  (d : ℝ) / ((b : ℝ) + (d : ℝ))

lemma tableTNR_def (b d : ℕ) : tableTNR b d = (d : ℝ) / ((b : ℝ) + (d : ℝ)) := rfl

/-- Youden's index $J = \mathrm{TPR} + \mathrm{TNR} - 1 = a / (a + c) + d / (b + d) - 1$ for a
$2 \times 2$ contingency table. -/
noncomputable def youdenIndex (a b c d : ℕ) : ℝ :=
  tableTPR a c + tableTNR b d - 1

lemma youdenIndex_def (a b c d : ℕ) :
    youdenIndex a b c d =
      (a : ℝ) / ((a : ℝ) + (c : ℝ)) + (d : ℝ) / ((b : ℝ) + (d : ℝ)) - 1 := rfl

lemma youdenIndex_eq_tpr_add_tnr_sub_one (a b c d : ℕ) :
    youdenIndex a b c d = tableTPR a c + tableTNR b d - 1 := rfl

/-- For any counts `a c : ℕ`, `tableTPR a c` lies in `[0, 1]`. -/
theorem tableTPR_mem_Icc (a c : ℕ) : tableTPR a c ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tableTPR_def, Set.mem_Icc]
  refine ⟨div_nonneg (Nat.cast_nonneg a) (by positivity), ?_⟩
  by_cases hac : a + c = 0
  · have ha : a = 0 := by omega
    simp [ha]
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hac)]
    exact le_add_of_nonneg_right (Nat.cast_nonneg c)

/-- For any counts `b d : ℕ`, `tableTNR b d` lies in `[0, 1]`. -/
theorem tableTNR_mem_Icc (b d : ℕ) : tableTNR b d ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tableTNR_def, Set.mem_Icc]
  refine ⟨div_nonneg (Nat.cast_nonneg d) (by positivity), ?_⟩
  by_cases hbd : b + d = 0
  · have hd : d = 0 := by omega
    simp [hd]
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hbd)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg b)

/-- For any counts `a b c d : ℕ`, `youdenIndex a b c d` lies in `[-1, 1]`. -/
theorem youdenIndex_mem_Icc (a b c d : ℕ) : youdenIndex a b c d ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [youdenIndex_eq_tpr_add_tnr_sub_one, Set.mem_Icc]
  have h1 := tableTPR_mem_Icc a c
  have h2 := tableTNR_mem_Icc b d
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Determinant formula for Youden's index on any contingency table with `a + c ≠ 0` and
`b + d ≠ 0`: `youdenIndex a b c d = (a * d - b * c) / ((a + c) * (b + d))`. -/
theorem youdenIndex_eq_det_div {a b c d : ℕ} (hac : a + c ≠ 0) (hbd : b + d ≠ 0) :
    youdenIndex a b c d =
      ((a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ)) /
        (((a : ℝ) + (c : ℝ)) * ((b : ℝ) + (d : ℝ))) := by
  have hac' : (a : ℝ) + (c : ℝ) ≠ 0 := by exact_mod_cast hac
  have hbd' : (b : ℝ) + (d : ℝ) ≠ 0 := by exact_mod_cast hbd
  rw [youdenIndex_def]
  field_simp [hac', hbd']
  ring

/-- Empirical joint confusion distribution on `Bool × Bool` induced by binary predictions
`yhat` and ground-truth labels `y`, with first coordinate `y i == 1` (ground truth) and second
coordinate `yhat i == 1` (prediction), matching `ProbabilityTheory.binaryTpr`. -/
noncomputable def empiricalConfusionMeasure {n : ℕ} (yhat y : Fin n → Fin 2) :
    MeasureTheory.Measure (Bool × Bool) :=
  (n : ℝ≥0)⁻¹ • ∑ i : Fin n, MeasureTheory.Measure.dirac (y i == 1, yhat i == 1)

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → MeasureTheory.Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private lemma finset_sum_measure_ne_top {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → MeasureTheory.Measure α) (hμ : ∀ i ∈ s, μ i Set.univ ≠ ∞) :
    (∑ i ∈ s, μ i) Set.univ ≠ ∞ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, add_apply]
    exact ENNReal.add_ne_top.mpr ⟨hμ i (Finset.mem_insert_self i s),
      ih fun j hj ↦ hμ j (Finset.mem_insert_of_mem hj)⟩

private lemma measureReal_finset_sum_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → MeasureTheory.Measure α) (hμ : ∀ i ∈ s, μ i Set.univ ≠ ∞) (A : Set α) :
    (∑ i ∈ s, μ i).real A = ∑ i ∈ s, (μ i).real A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have h1 : μ i A ≠ ∞ :=
      ne_top_of_le_ne_top (hμ i (Finset.mem_insert_self i s))
        (MeasureTheory.measure_mono (Set.subset_univ A))
    have h2 : (∑ j ∈ s, μ j) A ≠ ∞ :=
      ne_top_of_le_ne_top
        (finset_sum_measure_ne_top s μ fun j hj ↦ hμ j (Finset.mem_insert_of_mem hj))
        (MeasureTheory.measure_mono (Set.subset_univ A))
    rw [Finset.sum_insert hi, Finset.sum_insert hi, MeasureTheory.measureReal_add_apply h1 h2,
      ih fun j hj ↦ hμ j (Finset.mem_insert_of_mem hj)]

/-- For any positive sample size `0 < n`, `empiricalConfusionMeasure yhat y` is a probability
measure on `Bool × Bool`. -/
theorem isProbabilityMeasure_empiricalConfusionMeasure {n : ℕ} (hn : 0 < n)
    (yhat y : Fin n → Fin 2) :
    MeasureTheory.IsProbabilityMeasure (empiricalConfusionMeasure yhat y) where
  measure_univ := by
    rw [empiricalConfusionMeasure, smul_apply, finset_sum_measure_apply]
    simp only [MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hn0 : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_smul, smul_eq_mul, inv_mul_cancel₀ hn0,
      ENNReal.coe_one]

private lemma empiricalConfusionMeasure_real_singleton {n : ℕ} (yhat y : Fin n → Fin 2)
    (p : Bool × Bool) :
    (empiricalConfusionMeasure yhat y).real {p} =
      ((Finset.univ.filter (fun i : Fin n ↦ (y i == 1, yhat i == 1) = p)).card : ℝ) /
        (n : ℝ) := by
  rw [empiricalConfusionMeasure, MeasureTheory.measureReal_nnreal_smul_apply,
    measureReal_finset_sum_apply _ _ (fun i _ ↦ by simp)]
  simp only [MeasureTheory.Measure.dirac_real_apply, Set.indicator_singleton, Pi.one_apply,
    NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (y i == 1, yhat i == 1) = p <;> simp [h]

private lemma bool_fst_measureReal_singleton (P : MeasureTheory.Measure (Bool × Bool))
    (huniv : P Set.univ ≠ ∞) (b : Bool) :
    P.fst.real {b} = P.real {(b, true)} + P.real {(b, false)} := by
  have hfst : P.fst = P.map Prod.fst := rfl
  rw [hfst, MeasureTheory.map_measureReal_apply measurable_fst (measurableSet_singleton b)]
  have hpre :
      (Prod.fst ⁻¹' ({b} : Set Bool) : Set (Bool × Bool)) = {(b, true)} ∪ {(b, false)} := by
    ext ⟨x, y⟩; cases y <;> simp
  have hfin1 : P {(b, true)} ≠ ∞ :=
    ne_top_of_le_ne_top huniv (MeasureTheory.measure_mono (Set.subset_univ _))
  have hfin2 : P {(b, false)} ≠ ∞ :=
    ne_top_of_le_ne_top huniv (MeasureTheory.measure_mono (Set.subset_univ _))
  rw [hpre, MeasureTheory.measureReal_union (by simp) (measurableSet_singleton (b, false)) hfin1
    hfin2]

private lemma fin_two_beq_one_iff (x : Fin 2) :
    ((x == 1) = true ↔ x = 1) ∧ ((x == 1) = false ↔ x = 0) := by
  fin_cases x <;> decide

/-- For `0 < n`, `ProbabilityTheory.binaryTpr` of `empiricalConfusionMeasure yhat y` equals
`tableTPR (countTP yhat y) (countFN yhat y)`. -/
theorem binaryTpr_empiricalConfusionMeasure {n : ℕ} (hn : 0 < n) (yhat y : Fin n → Fin 2) :
    ProbabilityTheory.binaryTpr (empiricalConfusionMeasure yhat y) =
      tableTPR (countTP yhat y) (countFN yhat y) := by
  have huniv : empiricalConfusionMeasure yhat y Set.univ ≠ ∞ := by
    rw [(isProbabilityMeasure_empiricalConfusionMeasure hn yhat y).measure_univ]
    exact ENNReal.one_ne_top
  have htp : (empiricalConfusionMeasure yhat y).real {(true, true)} =
      (countTP yhat y : ℝ) / (n : ℝ) := by
    rw [empiricalConfusionMeasure_real_singleton, countTP_def]
    congr 3; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
      (fin_two_beq_one_iff (y i)).1, (fin_two_beq_one_iff (yhat i)).1, and_comm]
  have hfn : (empiricalConfusionMeasure yhat y).real {(true, false)} =
      (countFN yhat y : ℝ) / (n : ℝ) := by
    rw [empiricalConfusionMeasure_real_singleton, countFN_def]
    congr 3; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
      (fin_two_beq_one_iff (y i)).1, (fin_two_beq_one_iff (yhat i)).2, and_comm]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [ProbabilityTheory.binaryTpr_def,
    bool_fst_measureReal_singleton (empiricalConfusionMeasure yhat y) huniv true,
    htp, hfn, ← add_div, div_div_div_cancel_right₀ hn', tableTPR_def]

/-- For `0 < n`, `ProbabilityTheory.binaryTnr` of `empiricalConfusionMeasure yhat y` equals
`tableTNR (countFP yhat y) (countTN yhat y)`. -/
theorem binaryTnr_empiricalConfusionMeasure {n : ℕ} (hn : 0 < n) (yhat y : Fin n → Fin 2) :
    ProbabilityTheory.binaryTnr (empiricalConfusionMeasure yhat y) =
      tableTNR (countFP yhat y) (countTN yhat y) := by
  have huniv : empiricalConfusionMeasure yhat y Set.univ ≠ ∞ := by
    rw [(isProbabilityMeasure_empiricalConfusionMeasure hn yhat y).measure_univ]
    exact ENNReal.one_ne_top
  have hfp : (empiricalConfusionMeasure yhat y).real {(false, true)} =
      (countFP yhat y : ℝ) / (n : ℝ) := by
    rw [empiricalConfusionMeasure_real_singleton, countFP_def]
    congr 3; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
      (fin_two_beq_one_iff (y i)).2, (fin_two_beq_one_iff (yhat i)).1, and_comm]
  have htn : (empiricalConfusionMeasure yhat y).real {(false, false)} =
      (countTN yhat y : ℝ) / (n : ℝ) := by
    rw [empiricalConfusionMeasure_real_singleton, countTN_def]
    congr 3; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
      (fin_two_beq_one_iff (y i)).2, (fin_two_beq_one_iff (yhat i)).2, and_comm]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [ProbabilityTheory.binaryTnr_def,
    bool_fst_measureReal_singleton (empiricalConfusionMeasure yhat y) huniv false,
    hfp, htn, ← add_div, div_div_div_cancel_right₀ hn', tableTNR_def]

/-- For `0 < n`, `ProbabilityTheory.youdenJ` of `empiricalConfusionMeasure yhat y` agrees
with `youdenIndex` on the sample contingency counts. -/
theorem youdenJ_empiricalConfusionMeasure {n : ℕ} (hn : 0 < n) (yhat y : Fin n → Fin 2) :
    ProbabilityTheory.youdenJ (empiricalConfusionMeasure yhat y) =
      youdenIndex (countTP yhat y) (countFP yhat y) (countFN yhat y) (countTN yhat y) := by
  rw [ProbabilityTheory.youdenJ_def, youdenIndex_eq_tpr_add_tnr_sub_one,
    binaryTpr_empiricalConfusionMeasure hn yhat y, binaryTnr_empiricalConfusionMeasure hn yhat y]

/-! ### Logistic Regression Predictions and Bernoulli Negative Log-Likelihood -/

/-- The empirical positive rate $u / (u + v) \in [0, 1]$ as an element of `unitInterval`
(`0` when $u + v = 0$ by totalized division). -/
noncomputable def unitIntervalRatio (u v : ℕ) : unitInterval :=
  ⟨(u : ℝ) / ((u : ℝ) + (v : ℝ)), tableTPR_mem_Icc u v⟩

lemma unitIntervalRatio_def (u v : ℕ) :
    unitIntervalRatio u v = ⟨(u : ℝ) / ((u : ℝ) + (v : ℝ)), tableTPR_mem_Icc u v⟩ := rfl

@[simp, grind =]
lemma coe_unitIntervalRatio (u v : ℕ) :
    (unitIntervalRatio u v : ℝ) = (u : ℝ) / ((u : ℝ) + (v : ℝ)) := rfl

@[simp, grind =]
lemma unitIntervalRatio_zero_left (v : ℕ) : unitIntervalRatio 0 v = 0 := by
  ext
  simp

@[simp, grind =]
lemma unitIntervalRatio_zero_right {u : ℕ} (hu : 0 < u) : unitIntervalRatio u 0 = 1 := by
  ext
  simp [Nat.cast_ne_zero.mpr hu.ne']

/-- The binary probability distribution $((v / (u + v)), (u / (u + v))) \in \Delta_1$
corresponding to $u$ positive and $v$ negative outcomes. -/
noncomputable def ratioSimplex (u v : ℕ) : Convexity.StdSimplex ℝ (Fin 2) :=
  simplexHomeomorphUnitIcc.symm (unitIntervalRatio u v)

lemma ratioSimplex_def (u v : ℕ) :
    ratioSimplex u v = simplexHomeomorphUnitIcc.symm (unitIntervalRatio u v) := rfl

@[simp, grind =]
lemma simplexHomeomorphUnitIcc_ratioSimplex (u v : ℕ) :
    simplexHomeomorphUnitIcc (ratioSimplex u v) = unitIntervalRatio u v :=
  simplexHomeomorphUnitIcc.apply_symm_apply _

@[simp, grind =]
lemma ratioSimplex_zero_left (v : ℕ) :
    ratioSimplex 0 v = Convexity.StdSimplex.single 0 := by
  rw [ratioSimplex_def, unitIntervalRatio_zero_left v, simplexHomeomorphUnitIcc_symm_apply_zero]

@[simp, grind =]
lemma ratioSimplex_zero_right {u : ℕ} (hu : 0 < u) :
    ratioSimplex u 0 = Convexity.StdSimplex.single 1 := by
  rw [ratioSimplex_def, unitIntervalRatio_zero_right hu, simplexHomeomorphUnitIcc_symm_apply_one]

/-- Predicted probability $g_p$ of $Y = 1$ from logistic regression on the binary classifier
outcome $\hat{y} \in \{0, 1\}$, equal to $a / (a + b)$ when $\hat{y} = 1$ and $c / (c + d)$
when $\hat{y} = 0$. -/
noncomputable def logisticPredProb (a b c d : ℕ) (yhat : Fin 2) : ℝ :=
  if yhat = 1 then (a : ℝ) / ((a : ℝ) + (b : ℝ)) else (c : ℝ) / ((c : ℝ) + (d : ℝ))

lemma logisticPredProb_def (a b c d : ℕ) (yhat : Fin 2) :
    logisticPredProb a b c d yhat =
      if yhat = 1 then (a : ℝ) / ((a : ℝ) + (b : ℝ)) else (c : ℝ) / ((c : ℝ) + (d : ℝ)) := rfl

@[simp, grind =]
lemma logisticPredProb_one (a b c d : ℕ) :
    logisticPredProb a b c d 1 = (a : ℝ) / ((a : ℝ) + (b : ℝ)) := rfl

@[simp, grind =]
lemma logisticPredProb_zero (a b c d : ℕ) :
    logisticPredProb a b c d 0 = (c : ℝ) / ((c : ℝ) + (d : ℝ)) := rfl

/-- Predicted probability distribution $g_p \in \Delta_1$ on $\{0, 1\}$ from logistic regression
on the binary classifier outcome $\hat{y} \in \{0, 1\}$. -/
noncomputable def logisticPredSimplex (a b c d : ℕ) (yhat : Fin 2) :
    Convexity.StdSimplex ℝ (Fin 2) :=
  if yhat = 1 then ratioSimplex a b else ratioSimplex c d

lemma logisticPredSimplex_def (a b c d : ℕ) (yhat : Fin 2) :
    logisticPredSimplex a b c d yhat =
      if yhat = 1 then ratioSimplex a b else ratioSimplex c d := rfl

@[simp, grind =]
lemma logisticPredSimplex_one (a b c d : ℕ) :
    logisticPredSimplex a b c d 1 = ratioSimplex a b := rfl

@[simp, grind =]
lemma logisticPredSimplex_zero (a b c d : ℕ) :
    logisticPredSimplex a b c d 0 = ratioSimplex c d := rfl

lemma simplexHomeomorphUnitIcc_logisticPredSimplex_coe (a b c d : ℕ) (yhat : Fin 2) :
    (simplexHomeomorphUnitIcc (logisticPredSimplex a b c d yhat) : ℝ) =
      logisticPredProb a b c d yhat := by
  fin_cases yhat <;> simp

@[simp, grind =]
lemma logisticPredSimplex_weights_one (a b c d : ℕ) (yhat : Fin 2) :
    (logisticPredSimplex a b c d yhat).weights 1 = logisticPredProb a b c d yhat := by
  rw [← simplexHomeomorphUnitIcc_apply_coe, simplexHomeomorphUnitIcc_logisticPredSimplex_coe]

/-- For positive cell counts `0 < m` and `0 < k`, evaluating `Real.sigmoid` at the log-odds
`Real.log ((m : ℝ) / (k : ℝ))` yields `(m : ℝ) / ((m : ℝ) + (k : ℝ))`. -/
theorem sigmoid_log_div_eq_ratio {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    Real.sigmoid (Real.log ((m : ℝ) / (k : ℝ))) = (m : ℝ) / ((m : ℝ) + (k : ℝ)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmk : (0 : ℝ) < (m : ℝ) + (k : ℝ) := add_pos hm' hk'
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos hm' hk')]
  field_simp [hm'.ne', hk'.ne', hmk.ne']

/-- For counts `m k : ℕ` with `0 < m + k`, the weighted cell Bernoulli negative log-likelihood
`(m : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 1 η +`
`(k : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 0 η` equals
`((m : ℝ) + (k : ℝ)) * PaperLib.ProbabilityTheory.bernoulliNLL ((m : ℝ) / ((m : ℝ) + (k : ℝ))) η`.
-/
lemma weighted_bernoulliNLL_eq {m k : ℕ} (hmk : 0 < m + k) (η : ℝ) :
    (m : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 1 η +
        (k : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 0 η =
      ((m : ℝ) + (k : ℝ)) *
        PaperLib.ProbabilityTheory.bernoulliNLL ((m : ℝ) / ((m : ℝ) + (k : ℝ))) η := by
  have hpos : (0 : ℝ) < (m : ℝ) + (k : ℝ) := by exact_mod_cast hmk
  have h1 : ((m : ℝ) + (k : ℝ)) * ((m : ℝ) / ((m : ℝ) + (k : ℝ))) = (m : ℝ) :=
    mul_div_cancel₀ _ hpos.ne'
  have h0 : ((m : ℝ) + (k : ℝ)) * (1 - (m : ℝ) / ((m : ℝ) + (k : ℝ))) = (k : ℝ) := by
    rw [one_sub_div hpos.ne', add_sub_cancel_left, mul_div_cancel₀ _ hpos.ne']
  simp only [PaperLib.ProbabilityTheory.bernoulliNLL_def]
  calc
    (m : ℝ) * (-1 * Real.log (Real.sigmoid η) - (1 - 1) * Real.log (1 - Real.sigmoid η)) +
        (k : ℝ) * (-0 * Real.log (Real.sigmoid η) - (1 - 0) * Real.log (1 - Real.sigmoid η))
      = -(m : ℝ) * Real.log (Real.sigmoid η) - (k : ℝ) * Real.log (1 - Real.sigmoid η) := by ring
    _ = -(((m : ℝ) + (k : ℝ)) * ((m : ℝ) / ((m : ℝ) + (k : ℝ)))) * Real.log (Real.sigmoid η) -
          (((m : ℝ) + (k : ℝ)) * (1 - (m : ℝ) / ((m : ℝ) + (k : ℝ)))) *
            Real.log (1 - Real.sigmoid η) := by rw [h1, h0]
    _ = ((m : ℝ) + (k : ℝ)) *
          (-((m : ℝ) / ((m : ℝ) + (k : ℝ))) * Real.log (Real.sigmoid η) -
            (1 - (m : ℝ) / ((m : ℝ) + (k : ℝ))) * Real.log (1 - Real.sigmoid η)) := by ring

/-- Characterization of global minimizers of the weighted cell Bernoulli negative
log-likelihood for positive cell counts `0 < m` and `0 < k`. -/
theorem isMinOn_bernoulliNLL_cell_iff {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (η : ℝ) :
    IsMinOn (fun t ↦ (m : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 1 t +
        (k : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 0 t) Set.univ η ↔
      η = Real.log ((m : ℝ) / (k : ℝ)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmk : (0 : ℝ) < (m : ℝ) + (k : ℝ) := add_pos hm' hk'
  let p : ℝ := (m : ℝ) / ((m : ℝ) + (k : ℝ))
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hm' hmk, (div_lt_one hmk).mpr (lt_add_of_pos_right _ hk')⟩
  have hdiv : p / (1 - p) = (m : ℝ) / (k : ℝ) := by
    have h1mp : 1 - p = (k : ℝ) / ((m : ℝ) + (k : ℝ)) := by
      dsimp only [p]
      rw [one_sub_div hmk.ne', add_sub_cancel_left]
    rw [h1mp]
    exact div_div_div_cancel_right₀ hmk.ne' (m : ℝ) (k : ℝ)
  have hfun : (fun t ↦ (m : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 1 t +
      (k : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 0 t) =
      fun t ↦ ((m : ℝ) + (k : ℝ)) * PaperLib.ProbabilityTheory.bernoulliNLL p t :=
    funext fun t ↦ weighted_bernoulliNLL_eq (Nat.add_pos_left hm k) t
  rw [hfun]
  have hscale :
      IsMinOn (fun t ↦ ((m : ℝ) + (k : ℝ)) * PaperLib.ProbabilityTheory.bernoulliNLL p t)
        Set.univ η ↔ IsMinOn (PaperLib.ProbabilityTheory.bernoulliNLL p) Set.univ η := by
    simp only [isMinOn_iff, Set.mem_univ, forall_true_left]
    exact ⟨fun h t ↦ (mul_le_mul_iff_of_pos_left hmk).mp (h t),
      fun h t ↦ mul_le_mul_of_nonneg_left (h t) hmk.le⟩
  rw [hscale, PaperLib.ProbabilityTheory.isMinOn_bernoulliNLL_iff hp η, hdiv]

/-- For positive cell counts `0 < m` and `0 < k`, the weighted cell Bernoulli negative
log-likelihood has unique global minimum on `ℝ` at `η = Real.log ((m : ℝ) / (k : ℝ))`. -/
theorem bernoulliNLL_cell_unique_min {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    IsMinOn (fun η ↦ (m : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 1 η +
        (k : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 0 η) Set.univ
      (Real.log ((m : ℝ) / (k : ℝ))) ∧
    ∀ η : ℝ, IsMinOn (fun η ↦ (m : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 1 η +
        (k : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 0 η) Set.univ η →
      η = Real.log ((m : ℝ) / (k : ℝ)) :=
  ⟨(isMinOn_bernoulliNLL_cell_iff hm hk _).mpr rfl,
    fun η hη ↦ (isMinOn_bernoulliNLL_cell_iff hm hk η).mp hη⟩

/-- Existence and uniqueness of the global minimizer of the weighted cell Bernoulli negative
log-likelihood for positive cell counts `0 < m` and `0 < k`. -/
theorem existsUnique_isMinOn_bernoulliNLL_cell {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    ∃! η : ℝ, IsMinOn (fun t ↦ (m : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 1 t +
        (k : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 0 t) Set.univ η :=
  ⟨Real.log ((m : ℝ) / (k : ℝ)), bernoulliNLL_cell_unique_min hm hk⟩

/-- Sample Bernoulli negative log-likelihood decomposition for a binary classifier predictor
taking log-odds `η₁` when `yhat i = 1` and `η₀` when `yhat i = 0`. -/
theorem sum_bernoulliNLL_classifier_eq {n : ℕ} (yhat y : Fin n → Fin 2) (η₁ η₀ : ℝ) :
    (∑ i : Fin n,
        PaperLib.ProbabilityTheory.bernoulliNLL ((y i : ℕ) : ℝ)
          (if yhat i = 1 then η₁ else η₀)) =
      ((countTP yhat y : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 1 η₁ +
        (countFP yhat y : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 0 η₁) +
      ((countFN yhat y : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 1 η₀ +
        (countTN yhat y : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 0 η₀) := by
  let f : Fin n → ℝ :=
    fun i ↦ PaperLib.ProbabilityTheory.bernoulliNLL ((y i : ℕ) : ℝ)
      (if yhat i = 1 then η₁ else η₀)
  have hpos : (∑ i ∈ posOutcomeSet y, f i) =
      (∑ i ∈ Finset.univ.filter (fun i ↦ yhat i = 1 ∧ y i = 1), f i) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ yhat i = 0 ∧ y i = 1), f i) := by
    rw [posOutcomeSet_eq_union_filter yhat y,
      Finset.sum_union (disjoint_filter_tp_fn yhat y)]
  have hneg : (∑ i ∈ negOutcomeSet y, f i) =
      (∑ i ∈ Finset.univ.filter (fun i ↦ yhat i = 1 ∧ y i = 0), f i) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ yhat i = 0 ∧ y i = 0), f i) := by
    rw [negOutcomeSet_eq_union_filter yhat y,
      Finset.sum_union (disjoint_filter_fp_tn yhat y)]
  have htp : (∑ i ∈ Finset.univ.filter (fun i ↦ yhat i = 1 ∧ y i = 1), f i) =
      (countTP yhat y : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 1 η₁ := by
    rw [countTP_def, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [f, hi.1, hi.2]
  have hfp : (∑ i ∈ Finset.univ.filter (fun i ↦ yhat i = 1 ∧ y i = 0), f i) =
      (countFP yhat y : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 0 η₁ := by
    rw [countFP_def, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [f, hi.1, hi.2]
  have hfn : (∑ i ∈ Finset.univ.filter (fun i ↦ yhat i = 0 ∧ y i = 1), f i) =
      (countFN yhat y : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 1 η₀ := by
    rw [countFN_def, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hne : yhat i ≠ 1 := by rw [hi.1]; decide
    simp [f, hne, hi.2]
  have htn : (∑ i ∈ Finset.univ.filter (fun i ↦ yhat i = 0 ∧ y i = 0), f i) =
      (countTN yhat y : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL 0 η₀ := by
    rw [countTN_def, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hne : yhat i ≠ 1 := by rw [hi.1]; decide
    simp [f, hne, hi.2]
  change (∑ i : Fin n, f i) = _
  rw [← sum_pos_add_sum_neg y f, hpos, hneg, htp, hfp, hfn, htn]
  ring

/-! ### Expanded Table Scoring Formulas and Tjur's $R^2$ Factorization -/

/-- Sample-faithful contingency-table expansion of the average scoring rule
$Av_S((g_p(x_i), y_i)_{i \in [n]})$, pairing $(a, b)$ with `ratioSimplex a b` and $(c, d)$ with
`ratioSimplex c d` (`0` when $a + b + c + d = 0$ by totalized division). -/
noncomputable def tableAvgScoringRule (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ)
    (a b c d : ℕ) : ℝ :=
  (1 / ((a : ℝ) + (b : ℝ) + (c : ℝ) + (d : ℝ))) *
    ((a : ℝ) * S (ratioSimplex a b) 1 + (c : ℝ) * S (ratioSimplex c d) 1 +
      (b : ℝ) * S (ratioSimplex a b) 0 + (d : ℝ) * S (ratioSimplex c d) 0)

lemma tableAvgScoringRule_def (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ)
    (a b c d : ℕ) :
    tableAvgScoringRule S a b c d =
      (1 / ((a : ℝ) + (b : ℝ) + (c : ℝ) + (d : ℝ))) *
        ((a : ℝ) * S (ratioSimplex a b) 1 + (c : ℝ) * S (ratioSimplex c d) 1 +
          (b : ℝ) * S (ratioSimplex a b) 0 + (d : ℝ) * S (ratioSimplex c d) 0) := rfl

/-- Sample-faithful contingency-table expansion of the generalized Tjur-type evaluation
$Ev_S((g_p(x_i), y_i)_{i \in [n]})$, averaging $S(\cdot, 1)$ over the $a + c$ positive outcomes
and subtracting the average of $S(\cdot, 0)$ over the $b + d$ negative outcomes. -/
noncomputable def tableEvalScoringRule (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ)
    (a b c d : ℕ) : ℝ :=
  (1 / ((a : ℝ) + (c : ℝ))) *
      ((a : ℝ) * S (ratioSimplex a b) 1 + (c : ℝ) * S (ratioSimplex c d) 1) -
    (1 / ((b : ℝ) + (d : ℝ))) *
      ((b : ℝ) * S (ratioSimplex a b) 0 + (d : ℝ) * S (ratioSimplex c d) 0)

lemma tableEvalScoringRule_def (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ)
    (a b c d : ℕ) :
    tableEvalScoringRule S a b c d =
      (1 / ((a : ℝ) + (c : ℝ))) *
          ((a : ℝ) * S (ratioSimplex a b) 1 + (c : ℝ) * S (ratioSimplex c d) 1) -
        (1 / ((b : ℝ) + (d : ℝ))) *
          ((b : ℝ) * S (ratioSimplex a b) 0 + (d : ℝ) * S (ratioSimplex c d) 0) := rfl

private lemma sum_posOutcomeSet_logisticPredSimplex {n : ℕ}
    (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ) (yhat y : Fin n → Fin 2) :
    (∑ i ∈ posOutcomeSet y,
        S (logisticPredSimplex (countTP yhat y) (countFP yhat y)
          (countFN yhat y) (countTN yhat y) (yhat i)) 1) =
      (countTP yhat y : ℝ) * S (ratioSimplex (countTP yhat y) (countFP yhat y)) 1 +
        (countFN yhat y : ℝ) * S (ratioSimplex (countFN yhat y) (countTN yhat y)) 1 := by
  rw [posOutcomeSet_eq_union_filter yhat y, Finset.sum_union (disjoint_filter_tp_fn yhat y)]
  congr 1
  · rw [countTP_def, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi.1]
  · rw [countFN_def, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hne : yhat i ≠ 1 := by rw [hi.1]; decide
    simp [logisticPredSimplex_def, hne]

private lemma sum_negOutcomeSet_logisticPredSimplex {n : ℕ}
    (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ) (yhat y : Fin n → Fin 2) :
    (∑ i ∈ negOutcomeSet y,
        S (logisticPredSimplex (countTP yhat y) (countFP yhat y)
          (countFN yhat y) (countTN yhat y) (yhat i)) 0) =
      (countFP yhat y : ℝ) * S (ratioSimplex (countTP yhat y) (countFP yhat y)) 0 +
        (countTN yhat y : ℝ) * S (ratioSimplex (countFN yhat y) (countTN yhat y)) 0 := by
  rw [negOutcomeSet_eq_union_filter yhat y, Finset.sum_union (disjoint_filter_fp_tn yhat y)]
  congr 1
  · rw [countFP_def, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi.1]
  · rw [countTN_def, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hne : yhat i ≠ 1 := by rw [hi.1]; decide
    simp [logisticPredSimplex_def, hne]

/-- For any sample `(yhat, y)` and binary scoring rule `S`, evaluating `avgScoringRule` at the
logistic regression predictions `logisticPredSimplex` equals `tableAvgScoringRule` on the sample
contingency counts. -/
theorem avgScoringRule_logisticPredSimplex_eq_tableAvgScoringRule {n : ℕ}
    (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ) (yhat y : Fin n → Fin 2) :
    avgScoringRule S
        (fun i ↦ logisticPredSimplex (countTP yhat y) (countFP yhat y)
          (countFN yhat y) (countTN yhat y) (yhat i)) y =
      tableAvgScoringRule S
        (countTP yhat y) (countFP yhat y) (countFN yhat y) (countTN yhat y) := by
  have hn : (n : ℝ) = (countTP yhat y : ℝ) + (countFP yhat y : ℝ) +
      (countFN yhat y : ℝ) + (countTN yhat y : ℝ) := by
    exact_mod_cast (countTP_add_countFP_add_countFN_add_countTN yhat y).symm
  rw [avgScoringRule_eq_sum_pos_add_sum_neg, sum_posOutcomeSet_logisticPredSimplex,
    sum_negOutcomeSet_logisticPredSimplex, tableAvgScoringRule_def, hn, ← one_div_mul_eq_div]
  ring

/-- For any sample `(yhat, y)` and binary scoring rule `S`, evaluating `evalScoringRule` at the
logistic regression predictions `logisticPredSimplex` equals `tableEvalScoringRule` on the sample
contingency counts. -/
theorem evalScoringRule_logisticPredSimplex_eq_tableEvalScoringRule {n : ℕ}
    (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ) (yhat y : Fin n → Fin 2) :
    evalScoringRule S
        (fun i ↦ logisticPredSimplex (countTP yhat y) (countFP yhat y)
          (countFN yhat y) (countTN yhat y) (yhat i)) y =
      tableEvalScoringRule S
        (countTP yhat y) (countFP yhat y) (countFN yhat y) (countTN yhat y) := by
  have hpos : ((posOutcomeSet y).card : ℝ) = (countTP yhat y : ℝ) + (countFN yhat y : ℝ) := by
    exact_mod_cast card_posOutcomeSet_eq_countTP_add_countFN yhat y
  have hneg : ((negOutcomeSet y).card : ℝ) = (countFP yhat y : ℝ) + (countTN yhat y : ℝ) := by
    exact_mod_cast card_negOutcomeSet_eq_countFP_add_countTN yhat y
  rw [evalScoringRule_def, sum_posOutcomeSet_logisticPredSimplex,
    sum_negOutcomeSet_logisticPredSimplex, tableEvalScoringRule_def, hpos, hneg]
  ring

/-- Verbatim printed contingency-table average scoring expression from the source paper, which
transposes the outcome labels `0` and `1` on the $c$ and $d$ cells. -/
noncomputable def sourceTableAvgScoringRule (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ)
    (a b c d : ℕ) : ℝ :=
  (1 / ((a : ℝ) + (b : ℝ) + (c : ℝ) + (d : ℝ))) *
    ((a : ℝ) * S (ratioSimplex a b) 1 + (c : ℝ) * S (ratioSimplex c d) 0 +
      (b : ℝ) * S (ratioSimplex a b) 0 + (d : ℝ) * S (ratioSimplex c d) 1)

lemma sourceTableAvgScoringRule_def (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ)
    (a b c d : ℕ) :
    sourceTableAvgScoringRule S a b c d =
      (1 / ((a : ℝ) + (b : ℝ) + (c : ℝ) + (d : ℝ))) *
        ((a : ℝ) * S (ratioSimplex a b) 1 + (c : ℝ) * S (ratioSimplex c d) 0 +
          (b : ℝ) * S (ratioSimplex a b) 0 + (d : ℝ) * S (ratioSimplex c d) 1) := rfl

/-- Verbatim printed contingency-table generalized Tjur evaluation from the source paper, which
transposes the outcome labels `0` and `1` on the $c$ and $d$ cells. -/
noncomputable def sourceTableEvalScoringRule (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ)
    (a b c d : ℕ) : ℝ :=
  (1 / ((a : ℝ) + (c : ℝ))) *
      ((a : ℝ) * S (ratioSimplex a b) 1 + (c : ℝ) * S (ratioSimplex c d) 0) -
    (1 / ((b : ℝ) + (d : ℝ))) *
      ((b : ℝ) * S (ratioSimplex a b) 0 + (d : ℝ) * S (ratioSimplex c d) 1)

lemma sourceTableEvalScoringRule_def (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ)
    (a b c d : ℕ) :
    sourceTableEvalScoringRule S a b c d =
      (1 / ((a : ℝ) + (c : ℝ))) *
          ((a : ℝ) * S (ratioSimplex a b) 1 + (c : ℝ) * S (ratioSimplex c d) 0) -
        (1 / ((b : ℝ) + (d : ℝ))) *
          ((b : ℝ) * S (ratioSimplex a b) 0 + (d : ℝ) * S (ratioSimplex c d) 1) := rfl

/-- `tableAvgScoringRule` and `sourceTableAvgScoringRule` agree whenever `S` assigns equal
scores to outcomes `0` and `1` at `ratioSimplex c d`. -/
lemma tableAvgScoringRule_eq_sourceTableAvgScoringRule_of_eq
    {S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ} {a b c d : ℕ}
    (hS : S (ratioSimplex c d) 0 = S (ratioSimplex c d) 1) :
    tableAvgScoringRule S a b c d = sourceTableAvgScoringRule S a b c d := by
  simp only [tableAvgScoringRule_def, sourceTableAvgScoringRule_def, hS]

/-- `tableAvgScoringRule` and `sourceTableAvgScoringRule` agree whenever `c = d`. -/
lemma tableAvgScoringRule_eq_sourceTableAvgScoringRule_of_count_eq
    (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ) {a b c d : ℕ} (hcd : c = d) :
    tableAvgScoringRule S a b c d = sourceTableAvgScoringRule S a b c d := by
  subst hcd
  simp only [tableAvgScoringRule_def, sourceTableAvgScoringRule_def]
  ring

/-- `tableEvalScoringRule` and `sourceTableEvalScoringRule` agree whenever `S` assigns equal
scores to outcomes `0` and `1` at `ratioSimplex c d`. -/
lemma tableEvalScoringRule_eq_sourceTableEvalScoringRule_of_eq
    {S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ} {a b c d : ℕ}
    (hS : S (ratioSimplex c d) 0 = S (ratioSimplex c d) 1) :
    tableEvalScoringRule S a b c d = sourceTableEvalScoringRule S a b c d := by
  simp only [tableEvalScoringRule_def, sourceTableEvalScoringRule_def, hS]

/-- On `tjurIdentityScoringRule`, `tableAvgScoringRule` and `sourceTableAvgScoringRule` agree
unconditionally. -/
lemma tableAvgScoringRule_tjurIdentityScoringRule_eq_source (a b c d : ℕ) :
    tableAvgScoringRule tjurIdentityScoringRule a b c d =
      sourceTableAvgScoringRule tjurIdentityScoringRule a b c d :=
  tableAvgScoringRule_eq_sourceTableAvgScoringRule_of_eq rfl

/-- On `tjurIdentityScoringRule`, `tableEvalScoringRule` and `sourceTableEvalScoringRule` agree
unconditionally. -/
lemma tableEvalScoringRule_tjurIdentityScoringRule_eq_source (a b c d : ℕ) :
    tableEvalScoringRule tjurIdentityScoringRule a b c d =
      sourceTableEvalScoringRule tjurIdentityScoringRule a b c d :=
  tableEvalScoringRule_eq_sourceTableEvalScoringRule_of_eq rfl

private lemma brier_ratioSimplex_two_one :
    brierScoringRule (ratioSimplex 2 1) 1 = 1 / 9 ∧
      brierScoringRule (ratioSimplex 2 1) 0 = 4 / 9 := by
  have hw1 : (ratioSimplex 2 1).weights 1 = 2 / 3 := by
    rw [← simplexHomeomorphUnitIcc_apply_coe, simplexHomeomorphUnitIcc_ratioSimplex,
      coe_unitIntervalRatio]
    norm_num
  have hw0 : (ratioSimplex 2 1).weights 0 = 1 / 3 := by
    linarith [(ratioSimplex 2 1).total_fin_two, hw1]
  simp only [brierScoringRule_def, hw1, hw0]
  constructor <;> norm_num

/-- Concrete counterexample on an admissible sample (`(1, 1, 2, 1) ∈ admissibleTables`) with
`brierScoringRule` showing that the verbatim printed formula `sourceTableAvgScoringRule`
does not equal the sample average `avgScoringRule` at `logisticPredSimplex`. -/
theorem exists_counterexample_sourceTableAvgScoringRule_ne :
    ∃ (n : ℕ) (yhat y : Fin n → Fin 2),
      (countTP yhat y, countFP yhat y, countFN yhat y, countTN yhat y) ∈ admissibleTables ∧
      avgScoringRule brierScoringRule
          (fun i ↦ logisticPredSimplex (countTP yhat y) (countFP yhat y)
            (countFN yhat y) (countTN yhat y) (yhat i)) y ≠
        sourceTableAvgScoringRule brierScoringRule
          (countTP yhat y) (countFP yhat y) (countFN yhat y) (countTN yhat y) := by
  obtain ⟨yhat, y, ha, hb, hc, hd⟩ := exists_sample_of_contingencyCounts 1 1 2 1
  refine ⟨1 + 1 + 2 + 1, yhat, y, ?_, ?_⟩
  · simp [ha, hb, hc, hd]
  · rw [avgScoringRule_logisticPredSimplex_eq_tableAvgScoringRule, ha, hb, hc, hd]
    obtain ⟨hb1, hb0⟩ := brier_ratioSimplex_two_one
    intro heq
    have hdiff : tableAvgScoringRule brierScoringRule 1 1 2 1 -
        sourceTableAvgScoringRule brierScoringRule 1 1 2 1 = 0 := sub_eq_zero.mpr heq
    rw [tableAvgScoringRule_def, sourceTableAvgScoringRule_def, hb1, hb0] at hdiff
    ring_nf at hdiff
    norm_num at hdiff

/-- Concrete counterexample on an admissible sample (`(1, 1, 2, 1) ∈ admissibleTables`) with
`brierScoringRule` showing that the verbatim printed formula `sourceTableEvalScoringRule`
does not equal the sample evaluation `evalScoringRule` at `logisticPredSimplex`. -/
theorem exists_counterexample_sourceTableEvalScoringRule_ne :
    ∃ (n : ℕ) (yhat y : Fin n → Fin 2),
      (countTP yhat y, countFP yhat y, countFN yhat y, countTN yhat y) ∈ admissibleTables ∧
      evalScoringRule brierScoringRule
          (fun i ↦ logisticPredSimplex (countTP yhat y) (countFP yhat y)
            (countFN yhat y) (countTN yhat y) (yhat i)) y ≠
        sourceTableEvalScoringRule brierScoringRule
          (countTP yhat y) (countFP yhat y) (countFN yhat y) (countTN yhat y) := by
  obtain ⟨yhat, y, ha, hb, hc, hd⟩ := exists_sample_of_contingencyCounts 1 1 2 1
  refine ⟨1 + 1 + 2 + 1, yhat, y, ?_, ?_⟩
  · simp [ha, hb, hc, hd]
  · rw [evalScoringRule_logisticPredSimplex_eq_tableEvalScoringRule, ha, hb, hc, hd]
    obtain ⟨hb1, hb0⟩ := brier_ratioSimplex_two_one
    intro heq
    have hdiff : tableEvalScoringRule brierScoringRule 1 1 2 1 -
        sourceTableEvalScoringRule brierScoringRule 1 1 2 1 = 0 := sub_eq_zero.mpr heq
    rw [tableEvalScoringRule_def, sourceTableEvalScoringRule_def, hb1, hb0] at hdiff
    ring_nf at hdiff
    norm_num at hdiff

/-- For any sample `(yhat, y)` whose contingency counts lie in `admissibleTables`, Tjur's $R^2$
evaluated at `logisticPredProb` factors as the Youden index times the difference of predicted
probabilities $a / (a + b) - c / (c + d)$. -/
theorem tjurRSquared_logisticPredProb_eq {n : ℕ} (yhat y : Fin n → Fin 2)
    (hadm : (countTP yhat y, countFP yhat y, countFN yhat y, countTN yhat y) ∈
      admissibleTables) :
    tjurRSquared
        (fun i ↦ logisticPredProb (countTP yhat y) (countFP yhat y)
          (countFN yhat y) (countTN yhat y) (yhat i)) y =
      youdenIndex (countTP yhat y) (countFP yhat y) (countFN yhat y) (countTN yhat y) *
        ((countTP yhat y : ℝ) / ((countTP yhat y : ℝ) + countFP yhat y) -
          (countFN yhat y : ℝ) / ((countFN yhat y : ℝ) + countTN yhat y)) := by
  let a := countTP yhat y
  let b := countFP yhat y
  let c := countFN yhat y
  let d := countTN yhat y
  obtain ⟨hac, hbd⟩ := (mem_admissibleTables_iff a b c d).mp hadm
  have hac' : (a : ℝ) + (c : ℝ) ≠ 0 := by exact_mod_cast hac
  have hbd' : (b : ℝ) + (d : ℝ) ≠ 0 := by exact_mod_cast hbd
  have hfun : (fun i ↦ logisticPredProb a b c d (yhat i)) =
      fun i ↦ (simplexHomeomorphUnitIcc (logisticPredSimplex a b c d (yhat i)) : ℝ) :=
    funext fun i ↦ (simplexHomeomorphUnitIcc_logisticPredSimplex_coe a b c d (yhat i)).symm
  change tjurRSquared (fun i ↦ logisticPredProb a b c d (yhat i)) y =
    youdenIndex a b c d *
      ((a : ℝ) / ((a : ℝ) + (b : ℝ)) - (c : ℝ) / ((c : ℝ) + (d : ℝ)))
  rw [hfun, ← evalScoringRule_tjurIdentityScoringRule,
    evalScoringRule_logisticPredSimplex_eq_tableEvalScoringRule]
  change tableEvalScoringRule tjurIdentityScoringRule a b c d = _
  rw [tableEvalScoringRule_def, youdenIndex_eq_det_div hac hbd]
  simp only [tjurIdentityScoringRule_def, simplexHomeomorphUnitIcc_ratioSimplex,
    coe_unitIntervalRatio]
  generalize (a : ℝ) / ((a : ℝ) + (b : ℝ)) = p₁
  generalize (c : ℝ) / ((c : ℝ) + (d : ℝ)) = p₀
  field_simp [hac', hbd']
  ring

end Papers.arxiv_2411_05391
