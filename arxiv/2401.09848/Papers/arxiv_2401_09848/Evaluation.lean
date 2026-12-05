module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jan
Pablo Burgard, Maria Eduarda Pinheiro, Martin Schmidt, "Mixed-Integer Linear Optimization for
Semi-Supervised Optimal Classification Trees", arXiv:2401.09848, https://arxiv.org/abs/2401.09848.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2401.09848/README.md. -/

public import PaperLib.Statistics.Classification.ConfusionMetrics
public import Papers.arxiv_2401_09848.MILPModel

/-!
# Evaluation Criteria, Scaling, and Parameter Rules for Semi-Supervised OCT

Formalizes the mathematical definitions and properties from Section 4 (`numerical-results.tex`,
`\label{sec:numerical-results}`) and Appendix A (`further-numerical-results.tex`,
`\label{sec:furth-numer-results}`) of Jan Pablo Burgard, Maria Eduarda Pinheiro, and Martin
Schmidt, *Mixed-Integer Linear Optimization for Semi-Supervised Optimal Classification Trees*
(`arXiv:2401.09848`):

- **Coordinate centering and rescaling (`\label{subsection-test-sets}`)**:
  coordinate bounds $l_j = \min_i x_j^i$, $u_j = \max_i x_j^i$, midpoint $m_j = \frac{1}{2}(l_j +
  u_j)$, centered coordinates $\bar{x}_j^i = x_j^i - m_j$ (`coordMin`, `coordMax`,
  `coordMidpoint`, `centerCoord`), symmetric interval containment
  (`coordMin_sub_midpoint_eq_neg`, `centerCoord_mem_Icc`), and affine rescaling (`rescaleCoord`,
  `rescaleCoord_mem_Icc`, `centerCoord_rescale_mem_Icc`) mapping $[\tilde{l}, \tilde{u}]$ into
  $[\underline{v}, \bar{v}]$ (such as $[-100, 100]$ or $[0, 1]$), whereas adding $+\bar{v}$ (as
  printed in `numerical-results.tex` line 45) maps $[\tilde{l}, \tilde{u}]$ onto
  $[\bar{v}, 2\bar{v} - \underline{v}] = [100, 300]$.
- **Big-$M$ and depth parameter rules (`\label{subsection-comp-setup}`)**:
  the sample-size-dependent box bound $s = \max\{s_0(N), 499 / (\eta \sqrt{p})\}$
  (`chosenBoxBound`) guarantees $M = \eta s \sqrt{p} + 1 \ge 500$ whenever $\eta > 0$ and
  $p \ge 1$ (`five_hundred_le_bigMValue`), and the tree depth selection rule
  `chosenTreeDepth` ($2$ for $N < 1000$, $3$ otherwise) satisfies `1 ≤ chosenTreeDepth N`.
- **Runtime ECDF performance profiles (`\label{comparsions-OCT}`)**:
  $\gamma_s(\sigma) = \frac{1}{|\bar{P}|} |\{\bar{p} \in \bar{P} : t_{\bar{p}, s} \le \sigma\}|$
  (`performanceProfile`), with `[0, 1]` range (`performanceProfile_mem_Icc`) and monotonicity in
  $\sigma$ (`performanceProfile_mono`).
- **Tree predictions, confusion-matrix counts, and classification metrics (`\eqref{AC}`,
  `\eqref{MCC}`, `\eqref{comparOCTH}`, `\eqref{prec}`, `\eqref{recall}`, `\eqref{comparOCTH2}`)**:
  predicted class label `predictLabel` (verified against `IsCorrectlyClassified` outside the
  margin band), confusion-matrix counts `truePosCount`, `trueNegCount`, `falsePosCount`,
  `falseNegCount` summing to the population size (`sum_confusion_counts`), induced dataset metrics
  `evalAccuracy`, `evalPrecision`, `evalRecall`, `evalMCC` via
  `PaperLib.Statistics.Classification.ConfusionMetrics` with range bounds
  (`eval_metrics_mem_Icc`), instance-wise differences (`metricDiff`), and an explicit finite
  classification tree evaluation witness (`tree_confusion_evaluation_witness`).

## Main declarations

- `Papers.arxiv_2401_09848.coordMin`, `Papers.arxiv_2401_09848.coordMax`,
  `Papers.arxiv_2401_09848.coordMidpoint`, `Papers.arxiv_2401_09848.centerCoord`,
  `Papers.arxiv_2401_09848.centerCoord_mem_Icc`,
  `Papers.arxiv_2401_09848.centerCoord_rescale_mem_Icc`,
  `Papers.arxiv_2401_09848.rescaleCoord`, `Papers.arxiv_2401_09848.rescaleCoord_mem_Icc`,
  `Papers.arxiv_2401_09848.rescaleCoord_printed_endpoint_exceeds`.
- `Papers.arxiv_2401_09848.chosenBoxBound`, `Papers.arxiv_2401_09848.five_hundred_le_bigMValue`,
  `Papers.arxiv_2401_09848.chosenTreeDepth`, `Papers.arxiv_2401_09848.one_le_chosenTreeDepth`.
- `Papers.arxiv_2401_09848.performanceProfile`,
  `Papers.arxiv_2401_09848.performanceProfile_mem_Icc`,
  `Papers.arxiv_2401_09848.performanceProfile_mono`.
- `Papers.arxiv_2401_09848.predictLabel`,
  `Papers.arxiv_2401_09848.predictLabel_eq_iff_isCorrectlyClassified`,
  `Papers.arxiv_2401_09848.truePosCount`, `Papers.arxiv_2401_09848.trueNegCount`,
  `Papers.arxiv_2401_09848.falsePosCount`, `Papers.arxiv_2401_09848.falseNegCount`,
  `Papers.arxiv_2401_09848.sum_confusion_counts`, `Papers.arxiv_2401_09848.evalAccuracy`,
  `Papers.arxiv_2401_09848.evalPrecision`, `Papers.arxiv_2401_09848.evalRecall`,
  `Papers.arxiv_2401_09848.evalMCC`, `Papers.arxiv_2401_09848.eval_metrics_mem_Icc`,
  `Papers.arxiv_2401_09848.metricDiff`, `Papers.arxiv_2401_09848.metricDiff_pos_iff`,
  `Papers.arxiv_2401_09848.classification_metrics_ranges`,
  `Papers.arxiv_2401_09848.tree_confusion_evaluation_witness`.

## Source correspondence

Corresponds to `numerical-results.tex`
(`\label{subsection-test-sets}`, `\label{subsection-comp-setup}`, `\label{comparsions-OCT}`,
`\eqref{AC}`–`\eqref{comparOCTH}`) and `further-numerical-results.tex`
(`\eqref{prec}`–`\eqref{comparOCTH2}`). See `README.md#formalization-notes` for the Section 4.1
rescaling offset note.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2401_09848

/-! ### Runtime ECDF performance profiles -/

section PerformanceProfile

variable {P : Type*} [Fintype P]

/-- Empirical cumulative distribution function (ECDF) runtime performance profile
$\gamma_s(\sigma) = \frac{1}{|\bar{P}|} |\{\bar{p} \in \bar{P} : t_{\bar{p}, s} \le \sigma\}|$. -/
noncomputable def performanceProfile (runtime : P → ℝ) (σ : ℝ) : ℝ :=
  ((Finset.univ.filter fun p : P ↦ runtime p ≤ σ).card : ℝ) / (Fintype.card P : ℝ)

/-- Definitional equality for `performanceProfile`. -/
lemma performanceProfile_def (runtime : P → ℝ) (σ : ℝ) :
    performanceProfile runtime σ =
      ((Finset.univ.filter fun p : P ↦ runtime p ≤ σ).card : ℝ) / (Fintype.card P : ℝ) := rfl

/-- The runtime performance profile takes values in `[0, 1]`. -/
theorem performanceProfile_mem_Icc (runtime : P → ℝ) (σ : ℝ) :
    performanceProfile runtime σ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [performanceProfile_def]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  by_cases hcard : Fintype.card P = 0
  · simp [hcard]
  · have hpos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    refine (div_le_one hpos).mpr ?_
    exact_mod_cast Finset.card_filter_le Finset.univ (fun p : P ↦ runtime p ≤ σ)

/-- The runtime performance profile is monotone nondecreasing in $\sigma$. -/
theorem performanceProfile_mono (runtime : P → ℝ) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    performanceProfile runtime σ₁ ≤ performanceProfile runtime σ₂ := by
  rw [performanceProfile_def, performanceProfile_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter (fun p : P ↦ runtime p ≤ σ₁) ⊆
      Finset.univ.filter (fun p : P ↦ runtime p ≤ σ₂) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.trans hσ⟩
  exact_mod_cast Finset.card_le_card hsub

end PerformanceProfile

/-! ### Tree predictions, confusion-matrix counts, and metric comparisons -/

section MetricComparison

variable {p : ℕ}

/-- Predicted class label induced by a classification tree $(\omega, \gamma)$ of depth $D$:
`.A` if `IsClassifiedAsA D ω γ x` holds, and `.B` otherwise. -/
noncomputable def predictLabel (D : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ClassLabel := by
  classical
  exact if IsClassifiedAsA D ω γ x then .A else .B

/-- Definitional equality for `predictLabel`. -/
lemma predictLabel_def (D : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    predictLabel D ω γ x =
      @ite ClassLabel (IsClassifiedAsA D ω γ x) (Classical.propDecidable _) .A .B := by
  classical
  rfl

/-- `predictLabel D ω γ x = .A` if and only if `IsClassifiedAsA D ω γ x` holds. -/
@[simp]
lemma predictLabel_eq_A_iff {D : ℕ} {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {x : EuclideanSpace ℝ (Fin p)} :
    predictLabel D ω γ x = .A ↔ IsClassifiedAsA D ω γ x := by
  classical
  simp [predictLabel]

/-- For every point $x$ outside all branch margin bands $(-1, 1)$, `predictLabel D ω γ x` matches
`IsCorrectlyClassified D ω γ x`. -/
theorem predictLabel_eq_iff_isCorrectlyClassified {D : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ} {x : EuclideanSpace ℝ (Fin p)}
    (hgap : ∀ b ∈ branchNodes1 D, 1 ≤ |margin (ω b) (γ b) x|) (y : ClassLabel) :
    predictLabel D ω γ x = y ↔ IsCorrectlyClassified D ω γ x y := by
  cases y with
  | A => rw [predictLabel_eq_A_iff, isClassifiedAsA_def]
  | B =>
    have hAB := isClassifiedAsA_iff_not_classifiedAsB hgap
    cases hp : predictLabel D ω γ x
    · have hA : IsClassifiedAsA D ω γ x := predictLabel_eq_A_iff.mp hp
      exact ⟨by simp, fun hB ↦ (hAB.mp hA hB).elim⟩
    · have hnA : ¬ IsClassifiedAsA D ω γ x := fun hA ↦ by
        have := predictLabel_eq_A_iff.mpr hA
        rw [hp] at this
        cases this
      exact ⟨fun _ ↦ not_not.mp fun hnB ↦ hnA (hAB.mpr hnB), by simp⟩

section ConfusionCounts

variable {ι : Type*} [Fintype ι]

/-- Number of true positives ($\mathrm{TP}$): items with true label $\mathcal{A}$ and predicted
label $\mathcal{A}$. -/
def truePosCount (cTrue cPred : ι → ClassLabel) : ℕ :=
  (Finset.univ.filter fun i ↦ cTrue i = .A ∧ cPred i = .A).card

/-- Definitional equality for `truePosCount`. -/
lemma truePosCount_def (cTrue cPred : ι → ClassLabel) :
    truePosCount cTrue cPred =
      (Finset.univ.filter fun i ↦ cTrue i = .A ∧ cPred i = .A).card := rfl

/-- Number of true negatives ($\mathrm{TN}$): items with true label $\mathcal{B}$ and predicted
label $\mathcal{B}$. -/
def trueNegCount (cTrue cPred : ι → ClassLabel) : ℕ :=
  (Finset.univ.filter fun i ↦ cTrue i = .B ∧ cPred i = .B).card

/-- Definitional equality for `trueNegCount`. -/
lemma trueNegCount_def (cTrue cPred : ι → ClassLabel) :
    trueNegCount cTrue cPred =
      (Finset.univ.filter fun i ↦ cTrue i = .B ∧ cPred i = .B).card := rfl

/-- Number of false positives ($\mathrm{FP}$): items with true label $\mathcal{B}$ and predicted
label $\mathcal{A}$. -/
def falsePosCount (cTrue cPred : ι → ClassLabel) : ℕ :=
  (Finset.univ.filter fun i ↦ cTrue i = .B ∧ cPred i = .A).card

/-- Definitional equality for `falsePosCount`. -/
lemma falsePosCount_def (cTrue cPred : ι → ClassLabel) :
    falsePosCount cTrue cPred =
      (Finset.univ.filter fun i ↦ cTrue i = .B ∧ cPred i = .A).card := rfl

/-- Number of false negatives ($\mathrm{FN}$): items with true label $\mathcal{A}$ and predicted
label $\mathcal{B}$. -/
def falseNegCount (cTrue cPred : ι → ClassLabel) : ℕ :=
  (Finset.univ.filter fun i ↦ cTrue i = .A ∧ cPred i = .B).card

/-- Definitional equality for `falseNegCount`. -/
lemma falseNegCount_def (cTrue cPred : ι → ClassLabel) :
    falseNegCount cTrue cPred =
      (Finset.univ.filter fun i ↦ cTrue i = .A ∧ cPred i = .B).card := rfl

/-- The four confusion-matrix counts partition the dataset:
$\mathrm{TP} + \mathrm{TN} + \mathrm{FP} + \mathrm{FN} = |\iota|$. -/
theorem sum_confusion_counts (cTrue cPred : ι → ClassLabel) :
    truePosCount cTrue cPred + trueNegCount cTrue cPred +
      falsePosCount cTrue cPred + falseNegCount cTrue cPred = Fintype.card ι := by
  rw [truePosCount_def, trueNegCount_def, falsePosCount_def, falseNegCount_def]
  simp only [Finset.card_filter, Fintype.card]
  rw [Finset.card_eq_sum_ones]
  have hsum :
      ∑ i : ι, (if cTrue i = .A ∧ cPred i = .A then (1 : ℕ) else 0) +
        ∑ i : ι, (if cTrue i = .B ∧ cPred i = .B then 1 else 0) +
        ∑ i : ι, (if cTrue i = .B ∧ cPred i = .A then 1 else 0) +
        ∑ i : ι, (if cTrue i = .A ∧ cPred i = .B then 1 else 0) =
      ∑ i : ι, ((if cTrue i = .A ∧ cPred i = .A then (1 : ℕ) else 0) +
        (if cTrue i = .B ∧ cPred i = .B then 1 else 0) +
        (if cTrue i = .B ∧ cPred i = .A then 1 else 0) +
        (if cTrue i = .A ∧ cPred i = .B then 1 else 0)) := by
    simp only [Finset.sum_add_distrib]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases cTrue i <;> cases cPred i <;> simp

/-- Classification accuracy evaluated from true and predicted `ClassLabel` vectors. -/
noncomputable def evalAccuracy (cTrue cPred : ι → ClassLabel) : ℝ :=
  Statistics.binaryAccuracy (truePosCount cTrue cPred) (trueNegCount cTrue cPred)
    (falsePosCount cTrue cPred) (falseNegCount cTrue cPred)

/-- Definitional equality for `evalAccuracy`. -/
lemma evalAccuracy_def (cTrue cPred : ι → ClassLabel) :
    evalAccuracy cTrue cPred =
      Statistics.binaryAccuracy (truePosCount cTrue cPred) (trueNegCount cTrue cPred)
        (falsePosCount cTrue cPred) (falseNegCount cTrue cPred) := rfl

/-- Classification precision evaluated from true and predicted `ClassLabel` vectors. -/
noncomputable def evalPrecision (cTrue cPred : ι → ClassLabel) : ℝ :=
  Statistics.binaryPrecision (truePosCount cTrue cPred) (falsePosCount cTrue cPred)

/-- Definitional equality for `evalPrecision`. -/
lemma evalPrecision_def (cTrue cPred : ι → ClassLabel) :
    evalPrecision cTrue cPred =
      Statistics.binaryPrecision (truePosCount cTrue cPred) (falsePosCount cTrue cPred) := rfl

/-- Classification recall evaluated from true and predicted `ClassLabel` vectors. -/
noncomputable def evalRecall (cTrue cPred : ι → ClassLabel) : ℝ :=
  Statistics.binaryRecall (truePosCount cTrue cPred) (falseNegCount cTrue cPred)

/-- Definitional equality for `evalRecall`. -/
lemma evalRecall_def (cTrue cPred : ι → ClassLabel) :
    evalRecall cTrue cPred =
      Statistics.binaryRecall (truePosCount cTrue cPred) (falseNegCount cTrue cPred) := rfl

/-- Matthews correlation coefficient evaluated from true and predicted `ClassLabel` vectors. -/
noncomputable def evalMCC (cTrue cPred : ι → ClassLabel) : ℝ :=
  Statistics.matthewsCorrCoeff (truePosCount cTrue cPred) (trueNegCount cTrue cPred)
    (falsePosCount cTrue cPred) (falseNegCount cTrue cPred)

/-- Definitional equality for `evalMCC`. -/
lemma evalMCC_def (cTrue cPred : ι → ClassLabel) :
    evalMCC cTrue cPred =
      Statistics.matthewsCorrCoeff (truePosCount cTrue cPred) (trueNegCount cTrue cPred)
        (falsePosCount cTrue cPred) (falseNegCount cTrue cPred) := rfl

private lemma binaryAccuracy_mem_Icc {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    Statistics.binaryAccuracy tp tn fp fn ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Statistics.binaryAccuracy_def]
  refine ⟨div_nonneg (add_nonneg htp htn) (by linarith), ?_⟩
  rcases eq_or_lt_of_le (by linarith : 0 ≤ tp + tn + fp + fn) with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).mpr (by linarith)

private lemma binaryPrecision_mem_Icc {tp fp : ℝ} (htp : 0 ≤ tp) (hfp : 0 ≤ fp) :
    Statistics.binaryPrecision tp fp ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Statistics.binaryPrecision_def]
  refine ⟨div_nonneg htp (add_nonneg htp hfp), ?_⟩
  rcases eq_or_lt_of_le (add_nonneg htp hfp) with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).mpr (by linarith)

private lemma binaryRecall_mem_Icc {tp fn : ℝ} (htp : 0 ≤ tp) (hfn : 0 ≤ fn) :
    Statistics.binaryRecall tp fn ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Statistics.binaryRecall_def]
  refine ⟨div_nonneg htp (add_nonneg htp hfn), ?_⟩
  rcases eq_or_lt_of_le (add_nonneg htp hfn) with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).mpr (by linarith)

private lemma matthewsCorrCoeff_mem_Icc {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    Statistics.matthewsCorrCoeff tp tn fp fn ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Statistics.matthewsCorrCoeff_def]
  set denom := Real.sqrt ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))
  have hdiff :
      (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) - (tp * tn - fp * fn) ^ 2 =
        4 * tp * tn * fp * fn +
          (tp * tn + fp * fn) * (tp * fn + fp * tn + tp * fp + fn * tn) +
          (tp * fn + fp * tn) * (tp * fp + fn * tn) := by ring
  have hdiff_nn :
      0 ≤ (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) - (tp * tn - fp * fn) ^ 2 := by
    rw [hdiff]
    positivity
  have hsq_le : (tp * tn - fp * fn) ^ 2 ≤ (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) :=
    sub_nonneg.mp hdiff_nn
  have hle : tp * tn - fp * fn ≤ denom := Real.le_sqrt_of_sq_le hsq_le
  have hge : -denom ≤ tp * tn - fp * fn := by
    have hsq_neg :
        (-(tp * tn - fp * fn)) ^ 2 ≤ (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) := by
      simpa only [neg_sq] using hsq_le
    linarith [Real.le_sqrt_of_sq_le hsq_neg]
  have hdenom_nn : 0 ≤ denom :=
    Real.sqrt_nonneg ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))
  rcases eq_or_lt_of_le hdenom_nn with h0 | hs
  · rw [← h0, div_zero]
    exact ⟨by norm_num, by norm_num⟩
  · exact ⟨(le_div_iff₀ hs).mpr (by linarith), (div_le_one hs).mpr hle⟩

/-- Range bounds for `evalAccuracy`, `evalMCC`, `evalPrecision`, and `evalRecall` on any true and
predicted `ClassLabel` vectors. -/
theorem eval_metrics_mem_Icc (cTrue cPred : ι → ClassLabel) :
    evalAccuracy cTrue cPred ∈ Set.Icc (0 : ℝ) 1 ∧
    evalMCC cTrue cPred ∈ Set.Icc (-1 : ℝ) 1 ∧
    evalPrecision cTrue cPred ∈ Set.Icc (0 : ℝ) 1 ∧
    evalRecall cTrue cPred ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨binaryAccuracy_mem_Icc (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    matthewsCorrCoeff_mem_Icc (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    binaryPrecision_mem_Icc (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    binaryRecall_mem_Icc (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

end ConfusionCounts

/-- Instance-wise metric difference $\overline{m} = m_{\mathrm{S}^2\mathrm{OCT}} -
m_{\mathrm{OCT\text{-}H}}$. -/
def metricDiff (mS2OCT mOCTH : ℝ) : ℝ :=
  mS2OCT - mOCTH

/-- Definitional equality for `metricDiff`. -/
lemma metricDiff_def (mS2OCT mOCTH : ℝ) :
    metricDiff mS2OCT mOCTH = mS2OCT - mOCTH := rfl

/-- $\overline{m} > 0$ if and only if $\mathrm{S}^2\mathrm{OCT}$ achieves a strictly higher
metric value than $\mathrm{OCT\text{-}H}$. -/
@[simp, grind =]
lemma metricDiff_pos_iff (mS2OCT mOCTH : ℝ) :
    0 < metricDiff mS2OCT mOCTH ↔ mOCTH < mS2OCT := by
  rw [metricDiff_def, sub_pos]

/-- Range bounds for accuracy, Matthews correlation coefficient, precision, and recall on
nonnegative confusion counts. -/
theorem classification_metrics_ranges {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    Statistics.binaryAccuracy tp tn fp fn ∈ Set.Icc (0 : ℝ) 1 ∧
    Statistics.matthewsCorrCoeff tp tn fp fn ∈ Set.Icc (-1 : ℝ) 1 ∧
    Statistics.binaryPrecision tp fp ∈ Set.Icc (0 : ℝ) 1 ∧
    Statistics.binaryRecall tp fn ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨binaryAccuracy_mem_Icc htp htn hfp hfn,
    matthewsCorrCoeff_mem_Icc htp htn hfp hfn,
    binaryPrecision_mem_Icc htp hfp,
    binaryRecall_mem_Icc htp hfn⟩

/-- Concrete 6-point depth-$1$ tree confusion-matrix evaluation witness yielding
$(\mathrm{TP}, \mathrm{TN}, \mathrm{FP}, \mathrm{FN}) = (2, 2, 1, 1)$, hence
$\mathrm{AC} = \mathrm{PR} = \mathrm{RE} = 2/3$ and $\mathrm{MCC} = 1/3$. -/
theorem tree_confusion_evaluation_witness :
    let mk2 : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun a b ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]
    let x : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
      ![mk2 (-1) 0, mk2 (-2) 1, mk2 1 0, mk2 2 (-1), mk2 (-3) 2, mk2 3 1]
    let cTrue : Fin 6 → ClassLabel := ![.A, .A, .B, .B, .B, .A]
    let ω : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ mk2 1 0
    let γ : ℕ → ℝ := fun _ ↦ 0
    let cPred : Fin 6 → ClassLabel := fun i ↦ predictLabel 1 ω γ (x i)
    truePosCount cTrue cPred = 2 ∧
      trueNegCount cTrue cPred = 2 ∧
      falsePosCount cTrue cPred = 1 ∧
      falseNegCount cTrue cPred = 1 ∧
      evalAccuracy cTrue cPred = 2 / 3 ∧
      evalPrecision cTrue cPred = 2 / 3 ∧
      evalRecall cTrue cPred = 2 / 3 ∧
      evalMCC cTrue cPred = 1 / 3 := by
  intro mk2 x cTrue ω γ cPred
  have hmargin_mk2 : ∀ w1 w2 g a b : ℝ, margin (mk2 w1 w2) g (mk2 a b) = w1 * a + w2 * b - g := by
    intro w1 w2 g a b
    rw [margin_eq_sum, Fin.sum_univ_two]
    simp [mk2]
  obtain ⟨hbranch1, hleafA, hleafB⟩ := depth1_node_sets
  obtain ⟨hancL2, hancR2⟩ := ancestors_two
  obtain ⟨hancL3, hancR3⟩ := ancestors_three
  have hcPred : cPred = ![.A, .A, .B, .B, .A, .B] := by
    ext i
    have hA_of_neg : ∀ {u : EuclideanSpace ℝ (Fin 2)}, margin (ω 1) (γ 1) u ≤ -1 →
        predictLabel 1 ω γ u = .A := by
      intro u hu
      rw [predictLabel_eq_A_iff, isClassifiedAsA_def, isCorrectlyClassified_def]
      refine ⟨2, hleafA ▸ Finset.mem_singleton_self 2, ?_⟩
      rw [satisfiesLeafPath_def, hancR2, hancL2]
      refine ⟨by simp, fun b hb ↦ ?_⟩
      rw [Finset.mem_singleton] at hb; subst hb; exact hu
    have hB_of_pos : ∀ {u : EuclideanSpace ℝ (Fin 2)}, 1 ≤ margin (ω 1) (γ 1) u →
        predictLabel 1 ω γ u = .B := by
      intro u hu
      have hgap : ∀ b ∈ branchNodes1 1, 1 ≤ |margin (ω b) (γ b) u| := by
        intro b hb
        rw [hbranch1, Finset.mem_singleton] at hb; subst hb
        rw [abs_of_nonneg (by linarith)]
        exact hu
      rw [predictLabel_eq_iff_isCorrectlyClassified hgap .B, isCorrectlyClassified_def]
      refine ⟨3, hleafB ▸ Finset.mem_singleton_self 3, ?_⟩
      rw [satisfiesLeafPath_def, hancR3, hancL3]
      refine ⟨fun b hb ↦ ?_, by simp⟩
      rw [Finset.mem_singleton] at hb; subst hb; exact hu
    fin_cases i
    · exact hA_of_neg (by change margin (mk2 1 0) 0 (mk2 (-1) 0) ≤ -1; rw [hmargin_mk2]; norm_num)
    · exact hA_of_neg (by change margin (mk2 1 0) 0 (mk2 (-2) 1) ≤ -1; rw [hmargin_mk2]; norm_num)
    · exact hB_of_pos (by change 1 ≤ margin (mk2 1 0) 0 (mk2 1 0); rw [hmargin_mk2]; norm_num)
    · exact hB_of_pos (by change 1 ≤ margin (mk2 1 0) 0 (mk2 2 (-1)); rw [hmargin_mk2]; norm_num)
    · exact hA_of_neg (by change margin (mk2 1 0) 0 (mk2 (-3) 2) ≤ -1; rw [hmargin_mk2]; norm_num)
    · exact hB_of_pos (by change 1 ≤ margin (mk2 1 0) 0 (mk2 3 1); rw [hmargin_mk2]; norm_num)
  have htp : truePosCount cTrue cPred = 2 := by
    rw [truePosCount_def, hcPred]; decide
  have htn : trueNegCount cTrue cPred = 2 := by
    rw [trueNegCount_def, hcPred]; decide
  have hfp : falsePosCount cTrue cPred = 1 := by
    rw [falsePosCount_def, hcPred]; decide
  have hfn : falseNegCount cTrue cPred = 1 := by
    rw [falseNegCount_def, hcPred]; decide
  refine ⟨htp, htn, hfp, hfn, ?_, ?_, ?_, ?_⟩
  · rw [evalAccuracy_def, htp, htn, hfp, hfn, Statistics.binaryAccuracy_def]; norm_num
  · rw [evalPrecision_def, htp, hfp, Statistics.binaryPrecision_def]; norm_num
  · rw [evalRecall_def, htp, hfn, Statistics.binaryRecall_def]; norm_num
  · rw [evalMCC_def, htp, htn, hfp, hfn, Statistics.matthewsCorrCoeff_def]
    push_cast
    have hsq : ((2 : ℝ) + 1) * (2 + 1) * (2 + 1) * (2 + 1) = (9 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
    norm_num

end MetricComparison

/-! ### Big-$M$ box-bound and depth calibration (`\label{subsection-comp-setup}`) -/

section BoxBoundRule

/-- The paper's sample-size-dependent box bound choice
$s(N, p, \eta) = \max\{s_0(N), 499 / (\eta \sqrt{p})\}$ with $s_0(N) = 10$ for $N < 650$,
$s_0(N) = 20$ for $650 \le N < 1500$, and $s_0(N) = 40$ otherwise. -/
noncomputable def chosenBoxBound (N p : ℕ) (η : ℝ) : ℝ :=
  let s₀ : ℝ := if N < 650 then 10 else if N < 1500 then 20 else 40
  max s₀ (499 / (η * Real.sqrt (p : ℝ)))

/-- Definitional equality for `chosenBoxBound`. -/
lemma chosenBoxBound_def (N p : ℕ) (η : ℝ) :
    chosenBoxBound N p η =
      max (if N < 650 then (10 : ℝ) else if N < 1500 then 20 else 40)
        (499 / (η * Real.sqrt (p : ℝ))) := rfl

/-- With `s = chosenBoxBound N p η`, the big-$M$ constant `M = η * s * √p + 1` is at least `500`
whenever `0 < η` and `1 ≤ p`. -/
theorem five_hundred_le_bigMValue {N p : ℕ} {η : ℝ} (hp : 1 ≤ p) (hη : 0 < η) :
    500 ≤ bigMValue p η (chosenBoxBound N p η) := by
  rw [bigMValue_def, chosenBoxBound_def]
  have hsqrt : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hdenom : 0 < η * Real.sqrt (p : ℝ) := mul_pos hη hsqrt
  have hle : 499 / (η * Real.sqrt (p : ℝ)) ≤
      max (if N < 650 then (10 : ℝ) else if N < 1500 then 20 else 40)
        (499 / (η * Real.sqrt (p : ℝ))) := le_max_right _ _
  have hmul : 499 ≤
      η * max (if N < 650 then (10 : ℝ) else if N < 1500 then 20 else 40)
        (499 / (η * Real.sqrt (p : ℝ))) * Real.sqrt (p : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hle (le_of_lt hdenom)
    have hcancel : (η * Real.sqrt (p : ℝ)) * (499 / (η * Real.sqrt (p : ℝ))) = 499 :=
      mul_div_cancel₀ 499 (ne_of_gt hdenom)
    linarith
  linarith

/-- Sample-size-dependent tree depth selection rule: $D = 2$ for $N < 1000$ and $D = 3$
otherwise. -/
def chosenTreeDepth (N : ℕ) : ℕ :=
  if N < 1000 then 2 else 3

/-- Definitional equality for `chosenTreeDepth`. -/
lemma chosenTreeDepth_def (N : ℕ) :
    chosenTreeDepth N = if N < 1000 then 2 else 3 := rfl

/-- The chosen tree depth is always at least `1`. -/
lemma one_le_chosenTreeDepth (N : ℕ) : 1 ≤ chosenTreeDepth N := by
  rw [chosenTreeDepth_def]
  split_ifs <;> omega

end BoxBoundRule

/-! ### Coordinate centering and affine rescaling (`\label{subsection-test-sets}`) -/

section Rescaling

variable {p N : ℕ}

/-- Minimum coordinate value $l_j = \min_{i \in [1, N]} x_j^i$ for feature $j$. -/
noncomputable def coordMin [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin p)) (j : Fin p) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ x i j

/-- Definitional equality for `coordMin`. -/
lemma coordMin_def [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    coordMin x j = Finset.univ.inf' Finset.univ_nonempty fun i ↦ x i j := rfl

/-- Maximum coordinate value $u_j = \max_{i \in [1, N]} x_j^i$ for feature $j$. -/
noncomputable def coordMax [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin p)) (j : Fin p) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i j

/-- Definitional equality for `coordMax`. -/
lemma coordMax_def [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    coordMax x j = Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i j := rfl

/-- Midpoint shift $m_j = \frac{1}{2}(l_j + u_j)$ for feature $j$. -/
noncomputable def coordMidpoint [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin p))
    (j : Fin p) : ℝ :=
  (coordMin x j + coordMax x j) / 2

/-- Definitional equality for `coordMidpoint`. -/
lemma coordMidpoint_def [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    coordMidpoint x j = (coordMin x j + coordMax x j) / 2 := rfl

/-- Centered feature coordinate $\bar{x}_j^i = x_j^i - m_j$. -/
noncomputable def centerCoord [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin p))
    (i : Fin N) (j : Fin p) : ℝ :=
  x i j - coordMidpoint x j

/-- Definitional equality for `centerCoord`. -/
lemma centerCoord_def [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin p))
    (i : Fin N) (j : Fin p) :
    centerCoord x i j = x i j - coordMidpoint x j := rfl

/-- Lower bound `coordMin x j ≤ x i j` for every sample `i`. -/
lemma coordMin_le [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin p)) (i : Fin N) (j : Fin p) :
    coordMin x j ≤ x i j :=
  Finset.inf'_le (fun k ↦ x k j) (Finset.mem_univ i)

/-- Upper bound `x i j ≤ coordMax x j` for every sample `i`. -/
lemma le_coordMax [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin p)) (i : Fin N) (j : Fin p) :
    x i j ≤ coordMax x j :=
  Finset.le_sup' (f := fun k ↦ x k j) (Finset.mem_univ i)

/-- Symmetry around zero of centered bounds: $\tilde{l}_j = -\tilde{u}_j$ where
$\tilde{l}_j = l_j - m_j$ and $\tilde{u}_j = u_j - m_j$. -/
lemma coordMin_sub_midpoint_eq_neg [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin p))
    (j : Fin p) :
    coordMin x j - coordMidpoint x j = -(coordMax x j - coordMidpoint x j) := by
  rw [coordMidpoint_def]
  linarith

/-- Every centered coordinate lies in $[\tilde{l}_j, \tilde{u}_j]$. -/
theorem centerCoord_mem_Icc [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin p))
    (i : Fin N) (j : Fin p) :
    centerCoord x i j ∈
      Set.Icc (coordMin x j - coordMidpoint x j) (coordMax x j - coordMidpoint x j) := by
  rw [centerCoord_def]
  exact ⟨sub_le_sub_right (coordMin_le x i j) _, sub_le_sub_right (le_coordMax x i j) _⟩

/-- Affine rescaling of a coordinate $x \in [l, u]$ onto $[v_{\mathrm{lo}}, v_{\mathrm{hi}}]$:
$(v_{\mathrm{hi}} - v_{\mathrm{lo}}) \frac{x - l}{u - l} + v_{\mathrm{lo}}$. -/
noncomputable def rescaleCoord (vLo vHi l u x : ℝ) : ℝ :=
  (vHi - vLo) * ((x - l) / (u - l)) + vLo

/-- Definitional equality for `rescaleCoord`. -/
lemma rescaleCoord_def (vLo vHi l u x : ℝ) :
    rescaleCoord vLo vHi l u x = (vHi - vLo) * ((x - l) / (u - l)) + vLo := rfl

/-- If $l < u$ and $v_{\mathrm{lo}} \le v_{\mathrm{hi}}$, then `rescaleCoord` maps
$[l, u]$ into $[v_{\mathrm{lo}}, v_{\mathrm{hi}}]$ (covering both $[-100, 100]$ and $[0, 1]$). -/
theorem rescaleCoord_mem_Icc {vLo vHi l u x : ℝ}
    (hlu : l < u) (hv : vLo ≤ vHi) (hx : x ∈ Set.Icc l u) :
    rescaleCoord vLo vHi l u x ∈ Set.Icc vLo vHi := by
  rw [rescaleCoord_def]
  have hden : 0 < u - l := sub_pos.mpr hlu
  have ht0 : 0 ≤ (x - l) / (u - l) := div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hden)
  have ht1 : (x - l) / (u - l) ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hx.2 l)
  have hdv : 0 ≤ vHi - vLo := sub_nonneg.mpr hv
  refine ⟨by nlinarith, by nlinarith⟩

/-- Whenever the centered feature bounds exceed $[-100, 100]$ (i.e. $\tilde{l}_j < -10^2$ or
$\tilde{u}_j > 10^2$), rescaling `centerCoord x i j` onto $[-100, 100]$ maps every point into
$[-100, 100]$. -/
theorem centerCoord_rescale_mem_Icc [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin p))
    (i : Fin N) (j : Fin p)
    (hlarge : coordMin x j - coordMidpoint x j < -100 ∨
      100 < coordMax x j - coordMidpoint x j) :
    rescaleCoord (-100) 100 (coordMin x j - coordMidpoint x j)
      (coordMax x j - coordMidpoint x j) (centerCoord x i j) ∈ Set.Icc (-100 : ℝ) 100 := by
  have hsym := coordMin_sub_midpoint_eq_neg x j
  have hlt : coordMin x j - coordMidpoint x j < coordMax x j - coordMidpoint x j := by
    rcases hlarge with h | h <;> linarith
  exact rescaleCoord_mem_Icc hlt (by norm_num) (centerCoord_mem_Icc x i j)

/-- Witness that adding $+\bar{v}$ instead of $+\underline{v}$ in the affine coordinate rescaling
with $\bar{v} = 100$ and $\underline{v} = -100$ evaluates to $300 \notin [-100, 100]$ at
$x = \tilde{u}$. -/
theorem rescaleCoord_printed_endpoint_exceeds :
    let vHi : ℝ := 100
    let vLo : ℝ := -100
    let l : ℝ := -200
    let u : ℝ := 200
    (vHi - vLo) * ((u - l) / (u - l)) + vHi = 300 := by
  norm_num

end Rescaling

end Papers.arxiv_2401_09848
