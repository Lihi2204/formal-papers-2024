module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Ghandwani, Neeraj Sarna, Yuanyuan Li,
   Yang Lin, "An In-Depth Examination of Risk Assessment in Multi-Class Classification
   Algorithms", arXiv:2412.04166 (v1), https://arxiv.org/abs/2412.04166v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.AdaptivePredictionSets
public import PaperLib.Statistics.Nonparametric.ConformalOrderStatistic
public import Papers.arxiv_2412_04166.CalibrationRisk

import Mathlib.Data.Nat.Log
import Mathlib.Probability.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Split Conformal Prediction, Adaptive Prediction Sets, and Inverse Conformal Prediction

Formalization under standard Lean axioms of the split conformal prediction framework, Adaptive
Prediction Sets ($\mathrm{APS}$) and Least Ambiguous Set-valued Classifier ($\mathrm{LAC}$)
nonconformity scores, and the Inverse Conformal Prediction ($\mathrm{InvCP}$) risk-assessment
algorithm from Disha Ghandwani, Neeraj Sarna, Yuanyuan Li, and Yang Lin, *"An In-Depth
Examination of Risk Assessment in Multi-Class Classification Algorithms"* (`arXiv:2412.04166v1`).

## Main declarations

- `Papers.arxiv_2412_04166.apsNonconformityScore`,
  `Papers.arxiv_2412_04166.lacNonconformityScore`,
  `Papers.arxiv_2412_04166.apsNonconformityScore_top1_eq_sup'`,
  `Papers.arxiv_2412_04166.apsNonconformityScore_nonneg_of_nonneg`,
  `Papers.arxiv_2412_04166.apsNonconformityScore_le_one_of_prob`,
  `Papers.arxiv_2412_04166.apsNonconformityScore_add_lacNonconformityScore`,
  `Papers.arxiv_2412_04166.topKPredictionInterval`,
  `Papers.arxiv_2412_04166.topKPredictionInterval_nonempty`,
  `Papers.arxiv_2412_04166.apsIntervalScore_topK_eq_of_antitone`: $\mathrm{APS}$ and
  $\mathrm{LAC}$ nonconformity scores, unit-interval bounds on probability simplices, score
  comparison identity, top-$k$ prediction intervals, and tie-invariance across nonincreasing
  class-probability permutations.
- `Papers.arxiv_2412_04166.cpPredictionSet`,
  `Papers.arxiv_2412_04166.cpPredictionInterval`,
  `Papers.arxiv_2412_04166.cpPredictionSet_coverage_of_exchangeable`,
  `Papers.arxiv_2412_04166.cpPredictionSet_coverage_of_iid`,
  `Papers.arxiv_2412_04166.cpPredictionInterval_coverage_of_exchangeable`,
  `Papers.arxiv_2412_04166.cpPredictionInterval_coverage_of_iid`,
  `Papers.arxiv_2412_04166.miscoverageProb_cpPredictionInterval_le_of_exchangeable`,
  `Papers.arxiv_2412_04166.miscoverageProb_cpPredictionInterval_le_of_iid`: split conformal
  prediction sets and finite-sample coverage guarantees under exchangeability and i.i.d.
  sampling.
- `Papers.arxiv_2412_04166.intervalScore`,
  `Papers.arxiv_2412_04166.invCPQuantileRank`,
  `Papers.arxiv_2412_04166.invCPPointMiscoverage`,
  `Papers.arxiv_2412_04166.invCPThreshold`,
  `Papers.arxiv_2412_04166.invCPAlgEstimate`,
  `Papers.arxiv_2412_04166.invCPAlgEstimate_eq_calibratedRiskEstimate`,
  `Papers.arxiv_2412_04166.invCPAlgEstimate_mem_Icc`,
  `Papers.arxiv_2412_04166.invCPAlgEstimate_comp_perm`,
  `Papers.arxiv_2412_04166.invCP_eq_orderStatistic_of_le`,
  `Papers.arxiv_2412_04166.invCP_satisfies_P1`,
  `Papers.arxiv_2412_04166.invCP_finset_satisfies_P1`,
  `Papers.arxiv_2412_04166.invCP_subset_of_feasible`,
  `Papers.arxiv_2412_04166.invCP_card_le_of_feasible`,
  `Papers.arxiv_2412_04166.invCP_eq_max_feasible_grid`: the $\mathrm{InvCP}$ risk-assessment
  algorithm, equivalence to calibrated risk estimation with $r(x) = 1 - \alpha(x)$, $[0, 1]$
  range bounds, calibration-permutation invariance, least-rank order-statistic characterization,
  containment property `(P1)`, minimum-set and minimum-cardinality optimality `(P2)`, and
  conformal grid maximality.
- `Papers.arxiv_2412_04166.invCPSortingOps`,
  `Papers.arxiv_2412_04166.invCPCalibrationOps`,
  `Papers.arxiv_2412_04166.invCPInferenceOps`,
  `Papers.arxiv_2412_04166.invCPTotalOps`,
  `Papers.arxiv_2412_04166.invCPTotalOps_eq`,
  `Papers.arxiv_2412_04166.exists_invCP_aps_witness`: operation counts for $\mathrm{InvCP}$
  calibration, sorting, and inference and a concrete finite witness.

## Source correspondence

From `final_version.tex` (`arXiv:2412.04166v1`), Section 3:

- Subsection 3.1 (split conformal prediction, `\label{coverage CP}`–`\label{def:score}`):
  `apsNonconformityScore`, `lacNonconformityScore`, `apsNonconformityScore_top1_eq_sup'`,
  `apsNonconformityScore_nonneg_of_nonneg`, `apsNonconformityScore_le_one_of_prob`,
  `apsNonconformityScore_add_lacNonconformityScore`, `topKPredictionInterval`,
  `apsIntervalScore_topK_eq_of_antitone`, `cpPredictionSet`, `cpPredictionInterval`,
  `cpPredictionSet_coverage_of_exchangeable`, `cpPredictionSet_coverage_of_iid`,
  `cpPredictionInterval_coverage_of_exchangeable`, `cpPredictionInterval_coverage_of_iid`.
- Subsection 3.2 and Subsubsection 3.2.1 (`\label{sec: invcp}`, Algorithm `\ref{alg: invcp}`):
  `intervalScore`, `invCPQuantileRank`,
  `invCPPointMiscoverage`, `invCPThreshold`, `invCPAlgEstimate`,
  `invCPAlgEstimate_eq_calibratedRiskEstimate`, `invCPAlgEstimate_mem_Icc`,
  `invCPAlgEstimate_comp_perm`, `invCP_eq_orderStatistic_of_le`, `invCP_satisfies_P1`,
  `invCP_finset_satisfies_P1`, `invCP_subset_of_feasible`, `invCP_card_le_of_feasible`,
  `invCP_eq_max_feasible_grid`.
- Complexity Analysis remark (Subsection 3.2.1): `invCPSortingOps`, `invCPCalibrationOps`,
  `invCPInferenceOps`, `invCPTotalOps`, `invCPTotalOps_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2412_04166

/-! ### Adaptive Prediction Sets (APS) and LAC nonconformity scores -/

section NonconformityScores

/-- Adaptive Prediction Sets ($\mathrm{APS}$) nonconformity score of class $y \in \mathrm{Fin}\ K$
at input $x \in \alpha$ under class-probability estimator $\hat{p} : \alpha \to \mathrm{Fin}\ K
\to \mathbb{R}$, summing the descending-sorted class probabilities up to $y$. -/
noncomputable def apsNonconformityScore {α : Type*} {K : ℕ}
    (pHat : α → Fin K → ℝ) (x : α) (y : Fin K) : ℝ :=
  ProbabilityTheory.apsScore (pHat x) (ProbabilityTheory.descendingSortPerm (pHat x)) y

/-- Unfolding formula for `apsNonconformityScore`. -/
theorem apsNonconformityScore_def {α : Type*} {K : ℕ}
    (pHat : α → Fin K → ℝ) (x : α) (y : Fin K) :
    apsNonconformityScore pHat x y =
      ProbabilityTheory.apsScore (pHat x) (ProbabilityTheory.descendingSortPerm (pHat x)) y :=
  rfl

/-- Least Ambiguous Set-valued Classifier ($\mathrm{LAC}$) nonconformity score $1 - \hat{p}_y(x)$
of class $y \in \mathrm{Fin}\ K$ at input $x \in \alpha$. -/
def lacNonconformityScore {α : Type*} {K : ℕ}
    (pHat : α → Fin K → ℝ) (x : α) (y : Fin K) : ℝ :=
  1 - pHat x y

/-- Unfolding formula for `lacNonconformityScore`. -/
theorem lacNonconformityScore_def {α : Type*} {K : ℕ}
    (pHat : α → Fin K → ℝ) (x : α) (y : Fin K) :
    lacNonconformityScore pHat x y = 1 - pHat x y :=
  rfl

/-- For a non-empty label space ($K \ge 1$), the $\mathrm{APS}$ nonconformity score at the top-1
predicted class equals the maximum predicted class probability $\max_c \hat{p}_c(x)$. -/
theorem apsNonconformityScore_top1_eq_sup' {α : Type*} {K : ℕ} [NeZero K]
    (pHat : α → Fin K → ℝ) (x : α) :
    apsNonconformityScore pHat x (ProbabilityTheory.descendingSortPerm (pHat x) 0) =
      Finset.univ.sup' Finset.univ_nonempty (pHat x) := by
  rw [apsNonconformityScore_def, ProbabilityTheory.apsScore_apply_perm_zero]
  exact ProbabilityTheory.apply_descendingSortPerm_zero_eq_sup' (pHat x)

/-- When all predicted class scores $\hat{p}_c(x)$ are non-negative, the $\mathrm{APS}$
nonconformity score is non-negative. -/
theorem apsNonconformityScore_nonneg_of_nonneg {α : Type*} {K : ℕ}
    {pHat : α → Fin K → ℝ} {x : α} (hp : ∀ c, 0 ≤ pHat x c) (y : Fin K) :
    0 ≤ apsNonconformityScore pHat x y :=
  ProbabilityTheory.apsScore_nonneg_of_nonneg hp _ y

/-- When $\hat{p}(x)$ is a probability vector on $\mathrm{Fin}\ K$ ($\hat{p}_c(x) \ge 0$ and
$\sum_c \hat{p}_c(x) = 1$), the $\mathrm{APS}$ nonconformity score is at most $1$. -/
theorem apsNonconformityScore_le_one_of_prob {α : Type*} {K : ℕ}
    {pHat : α → Fin K → ℝ} {x : α}
    (hp_nonneg : ∀ c, 0 ≤ pHat x c) (hp_sum : ∑ c : Fin K, pHat x c = 1) (y : Fin K) :
    apsNonconformityScore pHat x y ≤ 1 := by
  rw [apsNonconformityScore_def, ← hp_sum]
  exact ProbabilityTheory.apsScore_le_sum_of_nonneg hp_nonneg _ y

/-- Relation between the $\mathrm{APS}$ and $\mathrm{LAC}$ nonconformity scores at $(x, y)$:
their sum equals $1$ plus the cumulative probability of classes strictly preceding $y$ in the
descending probability order. -/
theorem apsNonconformityScore_add_lacNonconformityScore {α : Type*} {K : ℕ}
    (pHat : α → Fin K → ℝ) (x : α) (y : Fin K) :
    apsNonconformityScore pHat x y + lacNonconformityScore pHat x y =
      1 + ∑ i ∈ Finset.Iio ((ProbabilityTheory.descendingSortPerm (pHat x)).symm y),
        pHat x (ProbabilityTheory.descendingSortPerm (pHat x) i) := by
  set π := ProbabilityTheory.descendingSortPerm (pHat x)
  set k := π.symm y
  have hy : y = π k := (π.apply_symm_apply y).symm
  have hIic : Finset.Iic k = insert k (Finset.Iio k) := by
    ext i
    simp [le_iff_eq_or_lt]
  have hk_not : k ∉ Finset.Iio k := by simp
  rw [apsNonconformityScore_def, lacNonconformityScore_def, hy,
    ProbabilityTheory.apsScore_apply_perm, hIic, Finset.sum_insert hk_not]
  ring

/-- Top-$k$ prediction interval $\mathcal{I}_k(x) \subseteq \mathrm{Fin}\ K$ collecting the $k$
classes with highest predicted probabilities under $\hat{p}(x)$. -/
noncomputable def topKPredictionInterval {α : Type*} {K : ℕ}
    (pHat : α → Fin K → ℝ) (k : ℕ) (x : α) : Finset (Fin K) :=
  ProbabilityTheory.topKClassFinset (ProbabilityTheory.descendingSortPerm (pHat x)) k

/-- Unfolding formula for `topKPredictionInterval`. -/
theorem topKPredictionInterval_def {α : Type*} {K : ℕ}
    (pHat : α → Fin K → ℝ) (k : ℕ) (x : α) :
    topKPredictionInterval pHat k x =
      ProbabilityTheory.topKClassFinset (ProbabilityTheory.descendingSortPerm (pHat x)) k :=
  rfl

/-- Membership characterization for `topKPredictionInterval`. -/
@[simp, grind =]
theorem mem_topKPredictionInterval_iff {α : Type*} {K : ℕ}
    (pHat : α → Fin K → ℝ) (k : ℕ) (x : α) (y : Fin K) :
    y ∈ topKPredictionInterval pHat k x ↔
      ((ProbabilityTheory.descendingSortPerm (pHat x)).symm y : ℕ) < k :=
  ProbabilityTheory.mem_topKClassFinset_iff _ k y

/-- For $0 < k \le K$, the top-$k$ prediction interval `topKPredictionInterval pHat k x` is
non-empty. -/
theorem topKPredictionInterval_nonempty {α : Type*} {K k : ℕ}
    (hk : 0 < k) (hkK : k ≤ K) (pHat : α → Fin K → ℝ) (x : α) :
    (topKPredictionInterval pHat k x).Nonempty :=
  ProbabilityTheory.topKClassFinset_nonempty hk hkK _

/-- Tie-invariance of the top-$k$ $\mathrm{APS}$ interval score: for $0 < k \le K$, non-negative
class scores $\hat{p}(x)$, and any permutation $\pi$ sorting $\hat{p}(x)$ in non-increasing order,
the maximum $\mathrm{APS}$ score over the top-$k$ prediction interval equals the sum of the top-$k$
sorted probabilities $\sum_{j=0}^{k-1} \hat{p}_{\pi(j)}(x)$. -/
theorem apsIntervalScore_topK_eq_of_antitone {α : Type*} {K k : ℕ}
    (hk : 0 < k) (hkK : k ≤ K) {pHat : α → Fin K → ℝ} {x : α}
    (hp : ∀ c, 0 ≤ pHat x c) {π : Equiv.Perm (Fin K)} (hπ : Antitone (pHat x ∘ π)) :
    (topKPredictionInterval pHat k x).sup' (topKPredictionInterval_nonempty hk hkK pHat x)
      (apsNonconformityScore pHat x) =
      ∑ j : Fin k, pHat x (π ⟨j.1, lt_of_lt_of_le j.2 hkK⟩) := by
  have hpi0 : Antitone (pHat x ∘ ProbabilityTheory.descendingSortPerm (pHat x)) :=
    ProbabilityTheory.antitone_comp_descendingSortPerm (pHat x)
  have htie := ProbabilityTheory.sup'_apsScore_topKClassFinset_eq_of_antitone hk hkK hp hpi0 hπ
  have hset : topKPredictionInterval pHat k x =
      ProbabilityTheory.topKClassFinset (ProbabilityTheory.descendingSortPerm (pHat x)) k :=
    topKPredictionInterval_def pHat k x
  have hfun : apsNonconformityScore pHat x =
      ProbabilityTheory.apsScore (pHat x) (ProbabilityTheory.descendingSortPerm (pHat x)) :=
    funext fun y ↦ apsNonconformityScore_def pHat x y
  simp_rw [hset, hfun]
  exact htie.trans (ProbabilityTheory.sup'_apsScore_topKClassFinset hk hkK hp π)

end NonconformityScores

/-! ### Split conformal prediction sets and finite-sample coverage -/

section SplitConformal

/-- Split conformal prediction set $\mathcal{T}(x; u) = \{y : s(x, y) \le \hat{q}_u\}$ at test
input $x \in \alpha$ and target miscoverage level $u \in \mathbb{R}$. -/
noncomputable def cpPredictionSet {α β : Type*} {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (u : ℝ) (x : α) : Set β :=
  ProbabilityTheory.splitConformalPredSet score cal u x

/-- Unfolding formula for `cpPredictionSet`. -/
theorem cpPredictionSet_def {α β : Type*} {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (u : ℝ) (x : α) :
    cpPredictionSet score cal u x = ProbabilityTheory.splitConformalPredSet score cal u x :=
  rfl

/-- Membership characterization for `cpPredictionSet`. -/
@[simp, grind =]
theorem mem_cpPredictionSet_iff {α β : Type*} {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (u : ℝ) (x : α) (y : β) :
    y ∈ cpPredictionSet score cal u x ↔
      (score x y : EReal) ≤
        ProbabilityTheory.splitConformalThreshold (fun i ↦ score (cal i).1 (cal i).2) u :=
  ProbabilityTheory.mem_splitConformalPredSet_iff score cal u x y

/-- Split conformal prediction interval packaged as a `Finset β` when the label space $\beta$ is
finite. -/
noncomputable def cpPredictionInterval {α β : Type*} [Fintype β] {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (u : ℝ) (x : α) : Finset β :=
  ProbabilityTheory.splitConformalFinset score cal u x

/-- Unfolding formula for `cpPredictionInterval`. -/
theorem cpPredictionInterval_def {α β : Type*} [Fintype β] {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (u : ℝ) (x : α) :
    cpPredictionInterval score cal u x = ProbabilityTheory.splitConformalFinset score cal u x :=
  rfl

/-- Membership characterization for `cpPredictionInterval`. -/
@[simp, grind =]
theorem mem_cpPredictionInterval_iff {α β : Type*} [Fintype β] {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (u : ℝ) (x : α) (y : β) :
    y ∈ cpPredictionInterval score cal u x ↔
      (score x y : EReal) ≤
        ProbabilityTheory.splitConformalThreshold (fun i ↦ score (cal i).1 (cal i).2) u :=
  ProbabilityTheory.mem_splitConformalFinset_iff score cal u x y

/-- Coercing `cpPredictionInterval` to `Set β` recovers `cpPredictionSet`. -/
@[simp, grind =]
theorem coe_cpPredictionInterval {α β : Type*} [Fintype β] {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (u : ℝ) (x : α) :
    (cpPredictionInterval score cal u x : Set β) = cpPredictionSet score cal u x :=
  ProbabilityTheory.coe_splitConformalFinset score cal u x

/-- Split conformal prediction sets are antitone in the miscoverage level $u$. -/
theorem cpPredictionSet_antitone {α β : Type*} {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (x : α) :
    Antitone (fun u ↦ cpPredictionSet score cal u x) :=
  ProbabilityTheory.splitConformalPredSet_antitone score cal x

/-- Whenever $u_1 \le u_2$, `cpPredictionInterval score cal u₂ x` is a subset of
`cpPredictionInterval score cal u₁ x`. -/
theorem cpPredictionInterval_subset_of_le {α β : Type*} [Fintype β] {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (x : α) {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    cpPredictionInterval score cal u₂ x ⊆ cpPredictionInterval score cal u₁ x :=
  ProbabilityTheory.splitConformalFinset_subset_of_le score cal x hu

/-- Finite-sample split conformal coverage lower bound under exchangeability: for $n \ge 1$ and
$u \in [0, 1]$, the prediction set $\mathcal{T}(X_n; u)$ contains $Y_n$ with probability at
least $1 - u$. -/
theorem cpPredictionSet_coverage_of_exchangeable {Ω α β : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    [MeasurableSpace α] [MeasurableSpace β] {n : ℕ} (hn : 0 < n)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin (n + 1) → α × β} (hZ_meas : Measurable Z)
    (hZ_exch : ProbabilityTheory.IsExchangeable Z (ℙ : Measure Ω)) :
    1 - u ≤ (ℙ : Measure Ω).real
      {ω | (Z ω (Fin.last n)).2 ∈
        cpPredictionSet score (fun i : Fin n ↦ Z ω i.castSucc) u (Z ω (Fin.last n)).1} :=
  ProbabilityTheory.splitConformalPredSet_coverage_of_exchangeable hn hu hscore hZ_meas hZ_exch

/-- Finite-sample split conformal coverage lower bound under i.i.d. sampling: for $n \ge 1$ and
$u \in [0, 1]$, when $Z_0, \dots, Z_n$ are independent and identically distributed, the prediction
set $\mathcal{T}(X_n; u)$ contains $Y_n$ with probability at least $1 - u$. -/
theorem cpPredictionSet_coverage_of_iid {Ω α β : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    [MeasurableSpace α] [MeasurableSpace β] {n : ℕ} (hn : 0 < n)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin (n + 1) → α × β} (hZ_meas : Measurable Z)
    (hZ_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ Z ω i) (ℙ : Measure Ω))
    (hZ_ident : ∀ i j : Fin (n + 1),
      ProbabilityTheory.IdentDistrib (fun ω ↦ Z ω i) (fun ω ↦ Z ω j)
        (ℙ : Measure Ω) (ℙ : Measure Ω)) :
    1 - u ≤ (ℙ : Measure Ω).real
      {ω | (Z ω (Fin.last n)).2 ∈
        cpPredictionSet score (fun i : Fin n ↦ Z ω i.castSucc) u (Z ω (Fin.last n)).1} :=
  ProbabilityTheory.splitConformalPredSet_coverage_of_iid hn hu hscore hZ_meas hZ_indep hZ_ident

/-- Finite-sample split conformal coverage lower bound in terms of `coverageProb` for finite label
spaces under exchangeability. -/
theorem cpPredictionInterval_coverage_of_exchangeable {Ω α β : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    [MeasurableSpace α] [MeasurableSpace β] [Fintype β] {n : ℕ} (hn : 0 < n)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin (n + 1) → α × β} (hZ_meas : Measurable Z)
    (hZ_exch : ProbabilityTheory.IsExchangeable Z (ℙ : Measure Ω)) :
    1 - u ≤ coverageProb (ℙ : Measure Ω) (fun ω ↦ (Z ω (Fin.last n)).2)
      (fun ω ↦ cpPredictionInterval score (fun i : Fin n ↦ Z ω i.castSucc) u
        (Z ω (Fin.last n)).1) := by
  rw [coverageProb_def]
  simp only [← Finset.mem_coe, coe_cpPredictionInterval]
  exact cpPredictionSet_coverage_of_exchangeable hn hu hscore hZ_meas hZ_exch

/-- Finite-sample split conformal coverage lower bound in terms of `coverageProb` for finite label
spaces under i.i.d. sampling. -/
theorem cpPredictionInterval_coverage_of_iid {Ω α β : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    [MeasurableSpace α] [MeasurableSpace β] [Fintype β] {n : ℕ} (hn : 0 < n)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin (n + 1) → α × β} (hZ_meas : Measurable Z)
    (hZ_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ Z ω i) (ℙ : Measure Ω))
    (hZ_ident : ∀ i j : Fin (n + 1),
      ProbabilityTheory.IdentDistrib (fun ω ↦ Z ω i) (fun ω ↦ Z ω j)
        (ℙ : Measure Ω) (ℙ : Measure Ω)) :
    1 - u ≤ coverageProb (ℙ : Measure Ω) (fun ω ↦ (Z ω (Fin.last n)).2)
      (fun ω ↦ cpPredictionInterval score (fun i : Fin n ↦ Z ω i.castSucc) u
        (Z ω (Fin.last n)).1) :=
  cpPredictionInterval_coverage_of_exchangeable hn hu hscore hZ_meas
    (ProbabilityTheory.IsExchangeable.of_iIndepFun_of_identDistrib hZ_indep hZ_ident)

private lemma measurableSet_mem_cpPredictionInterval {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [Fintype β] {n : ℕ}
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin (n + 1) → α × β} (hZ_meas : Measurable Z) (u : ℝ) :
    MeasurableSet {ω | (Z ω (Fin.last n)).2 ∈
      cpPredictionInterval score (fun i : Fin n ↦ Z ω i.castSucc) u (Z ω (Fin.last n)).1} := by
  simp_rw [mem_cpPredictionInterval_iff]
  have h1 : Measurable (fun ω ↦ (score (Z ω (Fin.last n)).1 (Z ω (Fin.last n)).2 : EReal)) :=
    continuous_coe_real_ereal.measurable.comp
      (hscore.comp ((measurable_pi_apply (Fin.last n)).comp hZ_meas))
  have h2 : Measurable (fun ω ↦ ProbabilityTheory.splitConformalThreshold
      (fun i : Fin n ↦ score (Z ω i.castSucc).1 (Z ω i.castSucc).2) u) :=
    (ProbabilityTheory.measurable_splitConformalThreshold u).comp
      (measurable_pi_iff.mpr fun i ↦ hscore.comp ((measurable_pi_apply i.castSucc).comp hZ_meas))
  exact measurableSet_le h1 h2

/-- Finite-sample split conformal miscoverage upper bound
$\mathbb{P}(Y_n \notin \mathcal{T}(X_n; u)) \le u$ under exchangeability. -/
theorem miscoverageProb_cpPredictionInterval_le_of_exchangeable {Ω α β : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    [MeasurableSpace α] [MeasurableSpace β] [Fintype β] {n : ℕ} (hn : 0 < n)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin (n + 1) → α × β} (hZ_meas : Measurable Z)
    (hZ_exch : ProbabilityTheory.IsExchangeable Z (ℙ : Measure Ω)) :
    miscoverageProb (ℙ : Measure Ω) (fun ω ↦ (Z ω (Fin.last n)).2)
      (fun ω ↦ cpPredictionInterval score (fun i : Fin n ↦ Z ω i.castSucc) u
        (Z ω (Fin.last n)).1) ≤ u := by
  rw [miscoverageProb_eq_one_sub_coverageProb _ _ _
    (measurableSet_mem_cpPredictionInterval hscore hZ_meas u)]
  linarith [cpPredictionInterval_coverage_of_exchangeable hn hu hscore hZ_meas hZ_exch]

/-- Finite-sample split conformal miscoverage upper bound
$\mathbb{P}(Y_n \notin \mathcal{T}(X_n; u)) \le u$ under i.i.d. sampling. -/
theorem miscoverageProb_cpPredictionInterval_le_of_iid {Ω α β : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    [MeasurableSpace α] [MeasurableSpace β] [Fintype β] {n : ℕ} (hn : 0 < n)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin (n + 1) → α × β} (hZ_meas : Measurable Z)
    (hZ_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ Z ω i) (ℙ : Measure Ω))
    (hZ_ident : ∀ i j : Fin (n + 1),
      ProbabilityTheory.IdentDistrib (fun ω ↦ Z ω i) (fun ω ↦ Z ω j)
        (ℙ : Measure Ω) (ℙ : Measure Ω)) :
    miscoverageProb (ℙ : Measure Ω) (fun ω ↦ (Z ω (Fin.last n)).2)
      (fun ω ↦ cpPredictionInterval score (fun i : Fin n ↦ Z ω i.castSucc) u
        (Z ω (Fin.last n)).1) ≤ u :=
  miscoverageProb_cpPredictionInterval_le_of_exchangeable hn hu hscore hZ_meas
    (ProbabilityTheory.IsExchangeable.of_iIndepFun_of_identDistrib hZ_indep hZ_ident)

end SplitConformal

/-! ### Inverse Conformal Prediction (InvCP) algorithm and optimality -/

section InverseConformalPrediction

/-- Interval nonconformity score $s(x, I) := \max_{y \in I} s(x, y)$ of a non-empty prediction
interval $I \subseteq \beta$ at input $x \in \alpha$. -/
def intervalScore {α β : Type*} (score : α → β → ℝ) (x : α) (I : Finset β)
    (hI : I.Nonempty) : ℝ :=
  I.sup' hI (score x)

/-- Unfolding formula for `intervalScore`. -/
theorem intervalScore_def {α β : Type*} (score : α → β → ℝ) (x : α) (I : Finset β)
    (hI : I.Nonempty) :
    intervalScore score x I hI = I.sup' hI (score x) :=
  rfl

/-- For the $\mathrm{APS}$ nonconformity score and a top-$k$ prediction interval ($0 < k \le K$)
with non-negative class scores, the interval score equals the cumulative probability of the top-$k$
classes under any non-increasing permutation $\pi$. -/
theorem intervalScore_aps_topK {α : Type*} {K k : ℕ}
    (hk : 0 < k) (hkK : k ≤ K) {pHat : α → Fin K → ℝ} {x : α}
    (hp : ∀ c, 0 ≤ pHat x c) {π : Equiv.Perm (Fin K)} (hπ : Antitone (pHat x ∘ π)) :
    intervalScore (apsNonconformityScore pHat) x (topKPredictionInterval pHat k x)
        (topKPredictionInterval_nonempty hk hkK pHat x) =
      ∑ j : Fin k, pHat x (π ⟨j.1, lt_of_lt_of_le j.2 hkK⟩) := by
  rw [intervalScore_def]
  exact apsIntervalScore_topK_eq_of_antitone hk hkK hp hπ

/-- Inverse conformal quantile rank $\gamma(x) = \#\{i \in \mathrm{Fin}\ n \mid s_i < s^*\} + 1$
for calibration scores `calScores` and target interval score $s^*$. -/
noncomputable def invCPQuantileRank {n : ℕ} (calScores : Fin n → ℝ) (sStar : ℝ) : ℕ :=
  #{i : Fin n | calScores i < sStar} + 1

/-- Unfolding formula for `invCPQuantileRank`. -/
theorem invCPQuantileRank_def {n : ℕ} (calScores : Fin n → ℝ) (sStar : ℝ) :
    invCPQuantileRank calScores sStar = #{i : Fin n | calScores i < sStar} + 1 :=
  rfl

/-- Inverse conformal pointwise miscoverage estimate
$\alpha(x) = 1 - \frac{\gamma(x)}{n + 1}$ for calibration sample size $n$, calibration scores
`calScores`, and target interval score $s^*$. -/
noncomputable def invCPPointMiscoverage (n : ℕ) (calScores : Fin n → ℝ) (sStar : ℝ) : ℝ :=
  1 - (invCPQuantileRank calScores sStar : ℝ) / ((n : ℝ) + 1)

/-- Unfolding formula for `invCPPointMiscoverage`. -/
theorem invCPPointMiscoverage_def (n : ℕ) (calScores : Fin n → ℝ) (sStar : ℝ) :
    invCPPointMiscoverage n calScores sStar =
      1 - (invCPQuantileRank calScores sStar : ℝ) / ((n : ℝ) + 1) :=
  rfl

/-- Inverse conformal split quantile threshold $\hat{q}(x)$ associated with the miscoverage level
$\alpha(x) = \mathrm{invCPPointMiscoverage}\ n\ \mathrm{calScores}\ s^*$. -/
noncomputable def invCPThreshold {n : ℕ} (calScores : Fin n → ℝ) (sStar : ℝ) : EReal :=
  ProbabilityTheory.splitConformalThreshold calScores (invCPPointMiscoverage n calScores sStar)

/-- Unfolding formula for `invCPThreshold`. -/
theorem invCPThreshold_def {n : ℕ} (calScores : Fin n → ℝ) (sStar : ℝ) :
    invCPThreshold calScores sStar =
      ProbabilityTheory.splitConformalThreshold calScores
        (invCPPointMiscoverage n calScores sStar) :=
  rfl

/-- Test-set $\mathrm{InvCP}$ risk-assessment estimate
$\hat{\alpha} = \frac{1}{m} \sum_{j=1}^m \alpha(x^*_j)$ averaging pointwise inverse conformal
miscoverage levels over $m$ test inputs with non-empty model prediction intervals $I_j$. -/
noncomputable def invCPAlgEstimate {α β : Type*} {n m : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (test : Fin m → α)
    (I : Fin m → Finset β) (hI : ∀ j, (I j).Nonempty) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m,
    invCPPointMiscoverage n (fun i ↦ score (cal i).1 (cal i).2)
      (intervalScore score (test j) (I j) (hI j))

/-- Unfolding formula for `invCPAlgEstimate`. -/
theorem invCPAlgEstimate_def {α β : Type*} {n m : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (test : Fin m → α)
    (I : Fin m → Finset β) (hI : ∀ j, (I j).Nonempty) :
    invCPAlgEstimate score cal test I hI =
      (m : ℝ)⁻¹ * ∑ j : Fin m,
        invCPPointMiscoverage n (fun i ↦ score (cal i).1 (cal i).2)
          (intervalScore score (test j) (I j) (hI j)) :=
  rfl

/-- Pointwise inverse conformal rank satisfies $1 \le \gamma(x)$. -/
theorem invCPQuantileRank_pos {n : ℕ} (calScores : Fin n → ℝ) (sStar : ℝ) :
    1 ≤ invCPQuantileRank calScores sStar := by
  rw [invCPQuantileRank_def]
  omega

/-- Pointwise inverse conformal rank satisfies $\gamma(x) \le n + 1$. -/
theorem invCPQuantileRank_le {n : ℕ} (calScores : Fin n → ℝ) (sStar : ℝ) :
    invCPQuantileRank calScores sStar ≤ n + 1 := by
  rw [invCPQuantileRank_def]
  have hle : #{i : Fin n | calScores i < sStar} ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ calScores i < sStar)
  omega

/-- Pointwise inverse conformal miscoverage is non-negative. -/
theorem invCPPointMiscoverage_nonneg (n : ℕ) (calScores : Fin n → ℝ) (sStar : ℝ) :
    0 ≤ invCPPointMiscoverage n calScores sStar := by
  rw [invCPPointMiscoverage_def, sub_nonneg]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_one hn1]
  exact_mod_cast invCPQuantileRank_le calScores sStar

/-- Pointwise inverse conformal miscoverage is at most $n / (n + 1)$. -/
theorem invCPPointMiscoverage_le (n : ℕ) (calScores : Fin n → ℝ) (sStar : ℝ) :
    invCPPointMiscoverage n calScores sStar ≤ (n : ℝ) / ((n : ℝ) + 1) := by
  rw [invCPPointMiscoverage_def]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hr : (1 : ℝ) ≤ (invCPQuantileRank calScores sStar : ℝ) := by
    exact_mod_cast invCPQuantileRank_pos calScores sStar
  have hdiv : 1 / ((n : ℝ) + 1) ≤ (invCPQuantileRank calScores sStar : ℝ) / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_right hr hn1.le
  have hsub : 1 - 1 / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1) := by
    field_simp [hn1.ne']
    ring
  linarith

/-- Pointwise inverse conformal miscoverage is at most $1$. -/
theorem invCPPointMiscoverage_le_one (n : ℕ) (calScores : Fin n → ℝ) (sStar : ℝ) :
    invCPPointMiscoverage n calScores sStar ≤ 1 := by
  rw [invCPPointMiscoverage_def, sub_le_self_iff]
  positivity

/-- Pointwise inverse conformal miscoverage lies in $[0, 1]$. -/
theorem invCPPointMiscoverage_mem_Icc (n : ℕ) (calScores : Fin n → ℝ) (sStar : ℝ) :
    invCPPointMiscoverage n calScores sStar ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨invCPPointMiscoverage_nonneg n calScores sStar, invCPPointMiscoverage_le_one n calScores sStar⟩

/-- Counting identity for pointwise inverse conformal miscoverage:
$\alpha(x) = \frac{\#\{i \in \mathrm{Fin}\ n \mid s^* \le s_i\}}{n + 1}$. -/
theorem invCPPointMiscoverage_eq_count_ge_div (n : ℕ) (calScores : Fin n → ℝ) (sStar : ℝ) :
    invCPPointMiscoverage n calScores sStar =
      (#{i : Fin n | sStar ≤ calScores i} : ℝ) / ((n : ℝ) + 1) := by
  have hpart := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not
    (fun i ↦ calScores i < sStar)
  have hnot : (Finset.univ.filter fun i : Fin n ↦ ¬ (calScores i < sStar)) =
      Finset.univ.filter fun i : Fin n ↦ sStar ≤ calScores i :=
    Finset.filter_congr fun _ _ ↦ not_lt
  rw [hnot, Finset.card_univ, Fintype.card_fin] at hpart
  have hsum : (invCPQuantileRank calScores sStar : ℝ) +
      (#{i : Fin n | sStar ≤ calScores i} : ℝ) = (n : ℝ) + 1 := by
    rw [invCPQuantileRank_def]
    exact_mod_cast
      (by omega : #{i : Fin n | calScores i < sStar} + 1 +
        #{i : Fin n | sStar ≤ calScores i} = n + 1)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [invCPPointMiscoverage_def]
  field_simp [hn1.ne']
  linarith

/-- The $\mathrm{InvCP}$ risk-assessment estimate coincides with `calibratedRiskEstimate` evaluated
at the pointwise conformal confidence $r(x^*_j) = 1 - \alpha(x^*_j)$. -/
theorem invCPAlgEstimate_eq_calibratedRiskEstimate {α β : Type*} {n m : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (test : Fin m → α)
    (I : Fin m → Finset β) (hI : ∀ j, (I j).Nonempty) :
    invCPAlgEstimate score cal test I hI =
      calibratedRiskEstimate (fun j ↦ 1 -
        invCPPointMiscoverage n (fun i ↦ score (cal i).1 (cal i).2)
          (intervalScore score (test j) (I j) (hI j))) := by
  rw [invCPAlgEstimate_def, calibratedRiskEstimate_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The $\mathrm{InvCP}$ risk-assessment estimate always lies in $[0, 1]$. -/
theorem invCPAlgEstimate_mem_Icc {α β : Type*} {n m : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (test : Fin m → α)
    (I : Fin m → Finset β) (hI : ∀ j, (I j).Nonempty) :
    invCPAlgEstimate score cal test I hI ∈ Set.Icc (0 : ℝ) 1 := by
  rw [invCPAlgEstimate_eq_calibratedRiskEstimate]
  refine calibratedRiskEstimate_mem_Icc fun j ↦ ?_
  have hmem := invCPPointMiscoverage_mem_Icc n (fun i ↦ score (cal i).1 (cal i).2)
    (intervalScore score (test j) (I j) (hI j))
  exact ⟨sub_nonneg.mpr hmem.2, sub_le_self 1 hmem.1⟩

/-- Pointwise inverse conformal rank is invariant under permutations of calibration scores. -/
@[simp, grind =]
theorem invCPQuantileRank_comp_perm {n : ℕ} (calScores : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (sStar : ℝ) :
    invCPQuantileRank (calScores ∘ σ) sStar = invCPQuantileRank calScores sStar := by
  rw [invCPQuantileRank_def, invCPQuantileRank_def]
  congr 1
  exact Finset.card_equiv σ (by simp)

/-- Pointwise inverse conformal miscoverage is invariant under permutations of calibration
scores. -/
@[simp, grind =]
theorem invCPPointMiscoverage_comp_perm (n : ℕ) (calScores : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (sStar : ℝ) :
    invCPPointMiscoverage n (calScores ∘ σ) sStar = invCPPointMiscoverage n calScores sStar := by
  rw [invCPPointMiscoverage_def, invCPPointMiscoverage_def, invCPQuantileRank_comp_perm]

/-- The $\mathrm{InvCP}$ risk-assessment estimate is invariant under any permutation $\sigma$ of
the calibration sample, establishing independence of sorting tie-breaking. -/
@[simp, grind =]
theorem invCPAlgEstimate_comp_perm {α β : Type*} {n m : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (σ : Equiv.Perm (Fin n))
    (test : Fin m → α) (I : Fin m → Finset β) (hI : ∀ j, (I j).Nonempty) :
    invCPAlgEstimate score (cal ∘ σ) test I hI = invCPAlgEstimate score cal test I hI := by
  rw [invCPAlgEstimate_def, invCPAlgEstimate_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact invCPPointMiscoverage_comp_perm n (fun i ↦ score (cal i).1 (cal i).2) σ
    (intervalScore score (test j) (I j) (hI j))

private theorem isLeast_invCPQuantileRank {n : ℕ} (calScores : Fin n → ℝ) (sStar : ℝ)
    (h : ∃ i : Fin n, sStar ≤ calScores i) :
    IsLeast
      {k : ℕ | ∃ hk : 1 ≤ k ∧ k ≤ n,
        sStar ≤ TauCeti.orderStatistic ⟨k - 1, by omega⟩ calScores}
      (invCPQuantileRank calScores sStar) := by
  refine ⟨⟨⟨invCPQuantileRank_pos calScores sStar, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨i₀, hi₀⟩ := h
    have hsub : (Finset.univ.filter fun i : Fin n ↦ calScores i < sStar) ⊆
        Finset.univ.erase i₀ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ i⟩
      subst heq
      exact not_lt_of_ge hi₀ hi
    have hcard : #{i : Fin n | calScores i < sStar} ≤ n - 1 := by
      calc
        #{i : Fin n | calScores i < sStar} ≤ (Finset.univ.erase i₀).card :=
          Finset.card_le_card hsub
        _ = n - 1 := by simp
    have hn : 0 < n := i₀.pos
    rw [invCPQuantileRank_def]
    omega
  · rw [← not_lt, TauCeti.orderStatistic_lt_iff]
    change ¬ (invCPQuantileRank calScores sStar - 1 < #{i : Fin n | calScores i < sStar})
    rw [invCPQuantileRank_def]
    omega
  · rintro k ⟨⟨hk1, _⟩, hk_le⟩
    rw [← not_lt, TauCeti.orderStatistic_lt_iff] at hk_le
    change ¬ (k - 1 < #{i : Fin n | calScores i < sStar}) at hk_le
    rw [invCPQuantileRank_def]
    omega

private theorem conformalQuantileIndex_invCPPointMiscoverage (n : ℕ) (calScores : Fin n → ℝ)
    (sStar : ℝ) :
    ProbabilityTheory.conformalQuantileIndex n
        (invCPPointMiscoverage n calScores sStar) =
      (invCPQuantileRank calScores sStar : ℤ) := by
  rw [ProbabilityTheory.conformalQuantileIndex_def, invCPPointMiscoverage_def]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul : ((n : ℝ) + 1) * (1 - (1 - (invCPQuantileRank calScores sStar : ℝ) / ((n : ℝ) + 1))) =
      (((invCPQuantileRank calScores sStar : ℤ) : ℝ)) := by
    push_cast
    field_simp [hn1.ne']
    ring
  rw [hmul, Int.ceil_intCast]

private theorem le_invCPThreshold {n : ℕ} (calScores : Fin n → ℝ) (sStar : ℝ) :
    (sStar : EReal) ≤ invCPThreshold calScores sStar := by
  rw [invCPThreshold_def]
  have hk_eq := conformalQuantileIndex_invCPPointMiscoverage n calScores sStar
  have hr_pos := invCPQuantileRank_pos calScores sStar
  have hr_le := invCPQuantileRank_le calScores sStar
  rcases Nat.lt_or_eq_of_le hr_le with hr_lt | hr_top
  · have h1 : 1 ≤ ProbabilityTheory.conformalQuantileIndex n
        (invCPPointMiscoverage n calScores sStar) := by omega
    have h2 : ProbabilityTheory.conformalQuantileIndex n
        (invCPPointMiscoverage n calScores sStar) ≤ n := by omega
    rw [ProbabilityTheory.splitConformalThreshold_eq_orderStatistic calScores h1 h2,
      EReal.coe_le_coe_iff, ← not_lt, TauCeti.orderStatistic_lt_iff]
    change ¬ ((ProbabilityTheory.conformalQuantileIndex n
      (invCPPointMiscoverage n calScores sStar) - 1).toNat <
      #{i : Fin n | calScores i < sStar})
    have hidx : (ProbabilityTheory.conformalQuantileIndex n
        (invCPPointMiscoverage n calScores sStar) - 1).toNat =
        #{i : Fin n | calScores i < sStar} := by
      rw [invCPQuantileRank_def] at hk_eq
      omega
    omega
  · have htop : (n : ℤ) < ProbabilityTheory.conformalQuantileIndex n
        (invCPPointMiscoverage n calScores sStar) := by omega
    rw [ProbabilityTheory.splitConformalThreshold_eq_top_of_lt calScores htop]
    exact le_top

private theorem invCPThreshold_le_of_le {n : ℕ} (calScores : Fin n → ℝ) (sStar : ℝ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hsu : (sStar : EReal) ≤ ProbabilityTheory.splitConformalThreshold calScores u) :
    invCPThreshold calScores sStar ≤ ProbabilityTheory.splitConformalThreshold calScores u := by
  rw [invCPThreshold_def]
  have hk0 : 0 ≤ ProbabilityTheory.conformalQuantileIndex n u :=
    ProbabilityTheory.conformalQuantileIndex_nonneg_of_le_one n hu.2
  have hkn1 : ProbabilityTheory.conformalQuantileIndex n u ≤ (n : ℤ) + 1 :=
    ProbabilityTheory.conformalQuantileIndex_le_add_one_of_nonneg n hu.1
  have hk_cases : ProbabilityTheory.conformalQuantileIndex n u = 0 ∨
      (1 ≤ ProbabilityTheory.conformalQuantileIndex n u ∧
        ProbabilityTheory.conformalQuantileIndex n u ≤ n) ∨
      ProbabilityTheory.conformalQuantileIndex n u = (n : ℤ) + 1 := by omega
  rcases hk_cases with hzero | ⟨h1, h2⟩ | htop
  · rw [ProbabilityTheory.splitConformalThreshold_eq_bot_of_le calScores hzero.le] at hsu
    exact absurd hsu (not_le_of_gt (EReal.bot_lt_coe sStar))
  · rw [ProbabilityTheory.splitConformalThreshold_eq_orderStatistic calScores h1 h2] at hsu ⊢
    rw [EReal.coe_le_coe_iff, ← not_lt, TauCeti.orderStatistic_lt_iff] at hsu
    have hk_eq := conformalQuantileIndex_invCPPointMiscoverage n calScores sStar
    have hr_pos := invCPQuantileRank_pos calScores sStar
    have hr_le : invCPQuantileRank calScores sStar ≤
        (ProbabilityTheory.conformalQuantileIndex n u).toNat := by
      change ¬ ((ProbabilityTheory.conformalQuantileIndex n u - 1).toNat <
        #{i : Fin n | calScores i < sStar}) at hsu
      rw [invCPQuantileRank_def]
      omega
    have h1' : 1 ≤ ProbabilityTheory.conformalQuantileIndex n
        (invCPPointMiscoverage n calScores sStar) := by omega
    have h2' : ProbabilityTheory.conformalQuantileIndex n
        (invCPPointMiscoverage n calScores sStar) ≤ n := by omega
    rw [ProbabilityTheory.splitConformalThreshold_eq_orderStatistic calScores h1' h2',
      EReal.coe_le_coe_iff, TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    refine Tuple.monotone_sort calScores ?_
    change (ProbabilityTheory.conformalQuantileIndex n
      (invCPPointMiscoverage n calScores sStar) - 1).toNat ≤
      (ProbabilityTheory.conformalQuantileIndex n u - 1).toNat
    omega
  · have hu_top : ProbabilityTheory.splitConformalThreshold calScores u = ⊤ :=
      ProbabilityTheory.splitConformalThreshold_eq_top_of_lt calScores (by omega)
    rw [hu_top]
    exact le_top

/-- Order-statistic and least-rank characterization of $\mathrm{InvCP}$: whenever at least one
calibration score satisfies $s^* \le s_i$, the threshold `invCPThreshold calScores sStar` equals
the $(\gamma - 1)$-th order statistic of `calScores`, and $\gamma = \mathrm{invCPQuantileRank}\
\mathrm{calScores}\ s^*$ is the least $k \in \{1, \dots, n\}$ such that $s^*$ is at most the
$(k - 1)$-th order statistic of `calScores`. -/
theorem invCP_eq_orderStatistic_of_le {n : ℕ} (calScores : Fin n → ℝ) (sStar : ℝ)
    (h : ∃ i : Fin n, sStar ≤ calScores i) :
    invCPThreshold calScores sStar =
      ((TauCeti.orderStatistic
        ⟨invCPQuantileRank calScores sStar - 1,
          by
            obtain ⟨⟨hr1, hrn⟩, _⟩ := (isLeast_invCPQuantileRank calScores sStar h).1
            omega⟩
        calScores : ℝ) : EReal) ∧
    IsLeast
      {k : ℕ | ∃ hk : 1 ≤ k ∧ k ≤ n,
        sStar ≤ TauCeti.orderStatistic ⟨k - 1, by omega⟩ calScores}
      (invCPQuantileRank calScores sStar) := by
  have hLeast := isLeast_invCPQuantileRank calScores sStar h
  have hr1 : 1 ≤ invCPQuantileRank calScores sStar := hLeast.1.1.1
  have hrn : invCPQuantileRank calScores sStar ≤ n := hLeast.1.1.2
  refine ⟨?_, hLeast⟩
  rw [invCPThreshold_def]
  have hk_eq := conformalQuantileIndex_invCPPointMiscoverage n calScores sStar
  have h1 : 1 ≤ ProbabilityTheory.conformalQuantileIndex n
      (invCPPointMiscoverage n calScores sStar) := by
    rw [hk_eq]
    exact_mod_cast hr1
  have h2 : ProbabilityTheory.conformalQuantileIndex n
      (invCPPointMiscoverage n calScores sStar) ≤ n := by
    rw [hk_eq]
    exact_mod_cast hrn
  rw [ProbabilityTheory.splitConformalThreshold_eq_orderStatistic calScores h1 h2]
  congr 2
  ext
  change (ProbabilityTheory.conformalQuantileIndex n
    (invCPPointMiscoverage n calScores sStar) - 1).toNat =
    invCPQuantileRank calScores sStar - 1
  rw [hk_eq]
  omega

/-- Containment property `(P1)`: for every non-empty prediction interval $I \subseteq \beta$,
the split conformal prediction set at level $\alpha(x) = \mathrm{invCPPointMiscoverage}$ contains
$I$. -/
theorem invCP_satisfies_P1 {α β : Type*} {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (x : α)
    {I : Finset β} (hI : I.Nonempty) :
    (I : Set β) ⊆ cpPredictionSet score cal
      (invCPPointMiscoverage n (fun i ↦ score (cal i).1 (cal i).2)
        (intervalScore score x I hI)) x := by
  intro y hy
  rw [Finset.mem_coe] at hy
  rw [mem_cpPredictionSet_iff]
  have hle : (score x y : EReal) ≤ (intervalScore score x I hI : EReal) :=
    EReal.coe_le_coe_iff.mpr (Finset.le_sup' (score x) hy)
  exact hle.trans (le_invCPThreshold
    (fun i ↦ score (cal i).1 (cal i).2) (intervalScore score x I hI))

/-- Finite-set containment property `(P1)`: over a finite label space $\beta$, the split conformal
prediction interval at level $\alpha(x) = \mathrm{invCPPointMiscoverage}$ contains $I$. -/
theorem invCP_finset_satisfies_P1 {α β : Type*} [Fintype β] {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (x : α)
    {I : Finset β} (hI : I.Nonempty) :
    I ⊆ cpPredictionInterval score cal
      (invCPPointMiscoverage n (fun i ↦ score (cal i).1 (cal i).2)
        (intervalScore score x I hI)) x := by
  rw [← Finset.coe_subset, coe_cpPredictionInterval]
  exact invCP_satisfies_P1 score cal x hI

/-- Minimum-set optimality `(P2)`: for any miscoverage level $u \in [0, 1]$ whose split conformal
prediction interval covers $I$, the $\mathrm{InvCP}$ prediction interval is contained in
`cpPredictionInterval score cal u x`. -/
theorem invCP_subset_of_feasible {α β : Type*} [Fintype β] {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (x : α)
    {I : Finset β} (hI : I.Nonempty) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hsub : I ⊆ cpPredictionInterval score cal u x) :
    cpPredictionInterval score cal
      (invCPPointMiscoverage n (fun i ↦ score (cal i).1 (cal i).2)
        (intervalScore score x I hI)) x ⊆
      cpPredictionInterval score cal u x := by
  let s : Fin n → ℝ := fun i ↦ score (cal i).1 (cal i).2
  let sStar : ℝ := intervalScore score x I hI
  obtain ⟨y₀, hy₀, hsup⟩ := I.exists_mem_eq_sup' hI (score x)
  have hsu : (sStar : EReal) ≤ ProbabilityTheory.splitConformalThreshold s u := by
    have hy₀_mem : y₀ ∈ cpPredictionInterval score cal u x := hsub hy₀
    rw [mem_cpPredictionInterval_iff] at hy₀_mem
    simpa [s, sStar, intervalScore_def, hsup] using hy₀_mem
  have hthresh : invCPThreshold s sStar ≤ ProbabilityTheory.splitConformalThreshold s u :=
    invCPThreshold_le_of_le s sStar hu hsu
  intro y hy
  rw [mem_cpPredictionInterval_iff] at hy ⊢
  exact hy.trans hthresh

/-- Minimum-cardinality optimality `(P2)`: for any miscoverage level $u \in [0, 1]$ whose split
conformal prediction interval covers $I$, the $\mathrm{InvCP}$ prediction interval has cardinality
at most `#(cpPredictionInterval score cal u x)`. -/
theorem invCP_card_le_of_feasible {α β : Type*} [Fintype β] {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (x : α)
    {I : Finset β} (hI : I.Nonempty) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hsub : I ⊆ cpPredictionInterval score cal u x) :
    (cpPredictionInterval score cal
      (invCPPointMiscoverage n (fun i ↦ score (cal i).1 (cal i).2)
        (intervalScore score x I hI)) x).card ≤
      (cpPredictionInterval score cal u x).card :=
  Finset.card_le_card (invCP_subset_of_feasible score cal x hI hu hsub)

/-- Grid feasibility characterization: a conformal grid level $u_k = 1 - \frac{k}{n + 1}$
($k \le n + 1$) covers $I$ if and only if $u_k \le \mathrm{invCPPointMiscoverage}$. -/
theorem cpPredictionSet_grid_subset_iff {α β : Type*} {n k : ℕ} (hk : k ≤ n + 1)
    (score : α → β → ℝ) (cal : Fin n → α × β) (x : α)
    {I : Finset β} (hI : I.Nonempty) :
    (I : Set β) ⊆ cpPredictionSet score cal (1 - (k : ℝ) / ((n : ℝ) + 1)) x ↔
      1 - (k : ℝ) / ((n : ℝ) + 1) ≤
        invCPPointMiscoverage n (fun i ↦ score (cal i).1 (cal i).2)
          (intervalScore score x I hI) := by
  let s : Fin n → ℝ := fun i ↦ score (cal i).1 (cal i).2
  let sStar : ℝ := intervalScore score x I hI
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hk_idx : ProbabilityTheory.conformalQuantileIndex n (1 - (k : ℝ) / ((n : ℝ) + 1)) =
      (k : ℤ) := by
    rw [ProbabilityTheory.conformalQuantileIndex_def]
    have hmul : ((n : ℝ) + 1) * (1 - (1 - (k : ℝ) / ((n : ℝ) + 1))) = ((k : ℤ) : ℝ) := by
      push_cast
      field_simp [hn1.ne']
      ring
    rw [hmul, Int.ceil_intCast]
  have hrhs : 1 - (k : ℝ) / ((n : ℝ) + 1) ≤ invCPPointMiscoverage n s sStar ↔
      invCPQuantileRank s sStar ≤ k := by
    rw [invCPPointMiscoverage_def]
    constructor <;> intro h
    · have hdiv : (invCPQuantileRank s sStar : ℝ) / ((n : ℝ) + 1) ≤ (k : ℝ) / ((n : ℝ) + 1) := by
        linarith
      exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right hn1).mp hdiv)
    · have hcast : (invCPQuantileRank s sStar : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr h
      have hdiv : (invCPQuantileRank s sStar : ℝ) / ((n : ℝ) + 1) ≤ (k : ℝ) / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right hcast hn1.le
      linarith
  have hthresh_iff :
      (sStar : EReal) ≤
        ProbabilityTheory.splitConformalThreshold s (1 - (k : ℝ) / ((n : ℝ) + 1)) ↔
      invCPQuantileRank s sStar ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hle0 : ProbabilityTheory.conformalQuantileIndex n
          (1 - ((0 : ℕ) : ℝ) / ((n : ℝ) + 1)) ≤ 0 := by
        rw [hk_idx]
        omega
      rw [ProbabilityTheory.splitConformalThreshold_eq_bot_of_le s hle0]
      have hr_pos := invCPQuantileRank_pos s sStar
      constructor <;> intro h
      · exact absurd h (not_le_of_gt (EReal.bot_lt_coe sStar))
      · omega
    · rcases Nat.lt_or_eq_of_le hk with hk_lt | rfl
      · have h1 : 1 ≤ ProbabilityTheory.conformalQuantileIndex n
            (1 - (k : ℝ) / ((n : ℝ) + 1)) := by
          rw [hk_idx]
          omega
        have h2 : ProbabilityTheory.conformalQuantileIndex n
            (1 - (k : ℝ) / ((n : ℝ) + 1)) ≤ n := by
          rw [hk_idx]
          omega
        rw [ProbabilityTheory.splitConformalThreshold_eq_orderStatistic s h1 h2,
          EReal.coe_le_coe_iff, ← not_lt, TauCeti.orderStatistic_lt_iff]
        change ¬ ((ProbabilityTheory.conformalQuantileIndex n
          (1 - (k : ℝ) / ((n : ℝ) + 1)) - 1).toNat <
          #{i : Fin n | s i < sStar}) ↔ invCPQuantileRank s sStar ≤ k
        have hsub : (ProbabilityTheory.conformalQuantileIndex n
            (1 - (k : ℝ) / ((n : ℝ) + 1)) - 1).toNat = k - 1 := by
          rw [hk_idx]
          omega
        rw [hsub, invCPQuantileRank_def]
        omega
      · have htop : (n : ℤ) < ProbabilityTheory.conformalQuantileIndex n
            (1 - ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) := by
          rw [hk_idx]
          omega
        rw [ProbabilityTheory.splitConformalThreshold_eq_top_of_lt s htop]
        exact ⟨fun _ ↦ invCPQuantileRank_le s sStar, fun _ ↦ le_top⟩
  rw [hrhs, ← hthresh_iff]
  constructor
  · intro hsub
    obtain ⟨y₀, hy₀, hsup⟩ := I.exists_mem_eq_sup' hI (score x)
    have hy₀_mem : y₀ ∈ cpPredictionSet score cal (1 - (k : ℝ) / ((n : ℝ) + 1)) x :=
      hsub (Finset.mem_coe.mpr hy₀)
    rw [mem_cpPredictionSet_iff] at hy₀_mem
    have hscore_eq : score x y₀ = sStar := hsup.symm.trans (intervalScore_def score x I hI).symm
    simpa [s, hscore_eq] using hy₀_mem
  · intro hthresh y hy
    rw [Finset.mem_coe] at hy
    rw [mem_cpPredictionSet_iff]
    have hle : (score x y : EReal) ≤ (sStar : EReal) :=
      EReal.coe_le_coe_iff.mpr (Finset.le_sup' (score x) hy)
    exact hle.trans hthresh

/-- Conformal grid maximality: among all conformal grid levels $1 - \frac{k}{n + 1}$
($k \le n + 1$) whose split conformal prediction set covers $I$, `invCPPointMiscoverage` is the
unique maximum. -/
theorem invCP_eq_max_feasible_grid {α β : Type*} {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (x : α)
    {I : Finset β} (hI : I.Nonempty) :
    IsGreatest
      {u : ℝ | ∃ k ≤ n + 1,
        u = 1 - (k : ℝ) / ((n : ℝ) + 1) ∧
        (I : Set β) ⊆ cpPredictionSet score cal u x}
      (invCPPointMiscoverage n (fun i ↦ score (cal i).1 (cal i).2)
        (intervalScore score x I hI)) := by
  let s : Fin n → ℝ := fun i ↦ score (cal i).1 (cal i).2
  let sStar : ℝ := intervalScore score x I hI
  refine ⟨⟨invCPQuantileRank s sStar, invCPQuantileRank_le s sStar, ?_,
    invCP_satisfies_P1 score cal x hI⟩, ?_⟩
  · rw [invCPPointMiscoverage_def]
  · rintro u ⟨k, hk, rfl, hsub⟩
    exact (cpPredictionSet_grid_subset_iff hk score cal x hI).mp hsub

end InverseConformalPrediction

/-! ### Complexity analysis and concrete finite witness -/

section ComplexityAndWitness

/-- Calibration score sorting comparison bound $n \lceil \log_2 n \rceil$ for $n$ calibration
scores. -/
def invCPSortingOps (n : ℕ) : ℕ :=
  n * Nat.clog 2 n

/-- Unfolding formula for `invCPSortingOps`. -/
theorem invCPSortingOps_def (n : ℕ) :
    invCPSortingOps n = n * Nat.clog 2 n :=
  rfl

/-- Calibration score evaluation and sorting operation count $n K + n \lceil \log_2 n \rceil$ for
$n$ calibration points and $K$ classes. -/
def invCPCalibrationOps (n K : ℕ) : ℕ :=
  n * K + invCPSortingOps n

/-- Unfolding formula for `invCPCalibrationOps`. -/
theorem invCPCalibrationOps_def (n K : ℕ) :
    invCPCalibrationOps n K = n * K + invCPSortingOps n :=
  rfl

/-- Test-set inference operation count $m (1 + n)$ across $m$ test inputs and $n$ calibration
points. -/
def invCPInferenceOps (n m : ℕ) : ℕ :=
  m * (1 + n)

/-- Unfolding formula for `invCPInferenceOps`. -/
theorem invCPInferenceOps_def (n m : ℕ) :
    invCPInferenceOps n m = m * (1 + n) :=
  rfl

/-- Total operation count combining calibration score evaluation, sorting, and test-set rank
search. -/
def invCPTotalOps (n m K : ℕ) : ℕ :=
  invCPCalibrationOps n K + invCPInferenceOps n m

/-- Unfolding formula for `invCPTotalOps`. -/
theorem invCPTotalOps_def (n m K : ℕ) :
    invCPTotalOps n m K = invCPCalibrationOps n K + invCPInferenceOps n m :=
  rfl

/-- Closed-form expansion of `invCPTotalOps n m K` matching
$O(n K + n \log n + n m)$. -/
theorem invCPTotalOps_eq (n m K : ℕ) :
    invCPTotalOps n m K = n * K + n * Nat.clog 2 n + n * m + m := by
  rw [invCPTotalOps_def, invCPCalibrationOps_def, invCPSortingOps_def, invCPInferenceOps_def]
  ring

/-- Concrete witness on $K = 3$ classes with tied probabilities $(1/2, 1/4, 1/4)$ and $n = 3$
calibration samples: distinct non-increasing permutations yield the same top-$2$ $\mathrm{APS}$
interval score $3/4$, and on a $2$-point test set with top-$2$ and top-$1$ intervals, the
$\mathrm{InvCP}$ estimate equals $5/8 \in [0, 1]$. -/
theorem exists_invCP_aps_witness :
    ∃ (pHat : Fin 2 → Fin 3 → ℝ) (cal : Fin 3 → Fin 2 × Fin 3)
      (π₁ π₂ : Equiv.Perm (Fin 3)),
      (∀ x c, 0 ≤ pHat x c) ∧ (∀ x, ∑ c : Fin 3, pHat x c = 1) ∧
      π₁ ≠ π₂ ∧ Antitone (pHat 0 ∘ π₁) ∧ Antitone (pHat 0 ∘ π₂) ∧
      intervalScore (apsNonconformityScore pHat) 0 (topKPredictionInterval pHat 2 0)
        (topKPredictionInterval_nonempty (by norm_num) (by norm_num) pHat 0) = (3 / 4 : ℝ) ∧
      (topKPredictionInterval pHat 2 0).sup'
        (topKPredictionInterval_nonempty (by norm_num) (by norm_num) pHat 0)
        (apsNonconformityScore pHat 0) =
        ∑ j : Fin 2, pHat 0 (π₂ ⟨j.1, lt_of_lt_of_le j.2 (by norm_num)⟩) ∧
      invCPAlgEstimate (apsNonconformityScore pHat) cal (fun j : Fin 2 ↦ j)
        (fun j : Fin 2 ↦ topKPredictionInterval pHat (if j = 0 then 2 else 1) j)
        (fun j : Fin 2 ↦ by
          fin_cases j
          · exact topKPredictionInterval_nonempty (by norm_num) (by norm_num) pHat 0
          · exact topKPredictionInterval_nonempty (by norm_num) (by norm_num) pHat 1) =
        (5 / 8 : ℝ) := by
  let p0 : Fin 3 → ℝ := fun c ↦ if c = 0 then (1 / 2 : ℝ) else 1 / 4
  let p1 : Fin 3 → ℝ := fun c ↦ if c = 0 then (1 / 2 : ℝ) else if c = 1 then 3 / 8 else 1 / 8
  let pHat : Fin 2 → Fin 3 → ℝ := fun x ↦ if x = 0 then p0 else p1
  let cal : Fin 3 → Fin 2 × Fin 3 := fun i ↦
    if i = 0 then (0, 0) else if i = 1 then (0, 1) else (0, 2)
  let π₁ : Equiv.Perm (Fin 3) := ProbabilityTheory.descendingSortPerm p0
  let π₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hp0_nonneg : ∀ c, 0 ≤ p0 c := fun c ↦ by fin_cases c <;> norm_num [p0]
  have hp1_nonneg : ∀ c, 0 ≤ p1 c := fun c ↦ by fin_cases c <;> norm_num [p1]
  have hp_nonneg : ∀ x c, 0 ≤ pHat x c := fun x ↦ by
    fin_cases x
    · exact hp0_nonneg
    · exact hp1_nonneg
  have hp0_sum : ∑ c : Fin 3, p0 c = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [p0]
  have hp1_sum : ∑ c : Fin 3, p1 c = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [p1]
  have hp_sum : ∀ x, ∑ c : Fin 3, pHat x c = 1 := fun x ↦ by
    fin_cases x
    · exact hp0_sum
    · exact hp1_sum
  have hp0_anti : Antitone p0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p0] <;> norm_num
  have hp1_anti : Antitone p1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p1] <;> norm_num
  have hπ₁_eq : π₁ = 1 :=
    (Tuple.eq_sortDesc_iff.mpr ⟨by simpa using hp0_anti, fun _ _ hij _ ↦ hij⟩).symm
  have hπ_ne : π₁ ≠ π₂ := by
    rw [hπ₁_eq]
    decide
  have hπ₁_anti : Antitone (pHat 0 ∘ π₁) :=
    ProbabilityTheory.antitone_comp_descendingSortPerm (pHat 0)
  have hπ₂_anti : Antitone (pHat 0 ∘ π₂) := by
    have hp_eq : pHat 0 ∘ π₂ = p0 := by
      ext i
      fin_cases i <;> rfl
    rw [hp_eq]
    exact hp0_anti
  have hint0 :
      intervalScore (apsNonconformityScore pHat) 0 (topKPredictionInterval pHat 2 0)
        (topKPredictionInterval_nonempty (by norm_num) (by norm_num) pHat 0) = (3 / 4 : ℝ) := by
    rw [intervalScore_aps_topK (by norm_num) (by norm_num) (hp_nonneg 0) hπ₁_anti]
    have hp0_eq : pHat 0 = p0 := rfl
    simp_rw [hp0_eq, hπ₁_eq]
    rw [Fin.sum_univ_two]
    norm_num [p0]
  have htie0 :
      (topKPredictionInterval pHat 2 0).sup'
        (topKPredictionInterval_nonempty (by norm_num) (by norm_num) pHat 0)
        (apsNonconformityScore pHat 0) =
        ∑ j : Fin 2, pHat 0 (π₂ ⟨j.1, lt_of_lt_of_le j.2 (by norm_num)⟩) :=
    apsIntervalScore_topK_eq_of_antitone (by norm_num) (by norm_num) (hp_nonneg 0) hπ₂_anti
  have hπ_p1 : ProbabilityTheory.descendingSortPerm p1 = 1 :=
    (Tuple.eq_sortDesc_iff.mpr ⟨by simpa using hp1_anti, fun _ _ hij _ ↦ hij⟩).symm
  have hint1 :
      intervalScore (apsNonconformityScore pHat) 1 (topKPredictionInterval pHat 1 1)
        (topKPredictionInterval_nonempty (by norm_num) (by norm_num) pHat 1) = (1 / 2 : ℝ) := by
    have hπ1_anti : Antitone (pHat 1 ∘ ProbabilityTheory.descendingSortPerm (pHat 1)) :=
      ProbabilityTheory.antitone_comp_descendingSortPerm (pHat 1)
    rw [intervalScore_aps_topK (by norm_num) (by norm_num) (hp_nonneg 1) hπ1_anti]
    have hp1_eq : pHat 1 = p1 := rfl
    simp_rw [hp1_eq, hπ_p1]
    simp [p1]
  have hcal_scores : (fun i : Fin 3 ↦ apsNonconformityScore pHat (cal i).1 (cal i).2) =
      fun i : Fin 3 ↦ if i = 0 then (1 / 2 : ℝ) else if i = 1 then 3 / 4 else 1 := by
    ext i
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · have h0 : apsNonconformityScore pHat (cal 0).1 (cal 0).2 = 1 / 2 := by
        rw [apsNonconformityScore_def]
        change ProbabilityTheory.apsScore p0 π₁ 0 = 1 / 2
        rw [hπ₁_eq]
        simpa [p0] using ProbabilityTheory.apsScore_apply_perm_zero p0 1
      exact h0
    · have h1 : apsNonconformityScore pHat (cal 1).1 (cal 1).2 = 3 / 4 := by
        rw [apsNonconformityScore_def]
        change ProbabilityTheory.apsScore p0 π₁ 1 = 3 / 4
        rw [hπ₁_eq]
        have h1_eq : (1 : Fin 3) = (1 : Equiv.Perm (Fin 3)) 1 := rfl
        rw [h1_eq, ProbabilityTheory.apsScore_apply_perm]
        have hIic : Finset.Iic (1 : Fin 3) = {0, 1} := by decide
        rw [hIic, Finset.sum_pair (by decide)]
        norm_num [p0]
      exact h1
    · have h2 : apsNonconformityScore pHat (cal 2).1 (cal 2).2 = 1 := by
        rw [apsNonconformityScore_def]
        change ProbabilityTheory.apsScore p0 π₁ 2 = 1
        rw [hπ₁_eq]
        have h2_eq : (2 : Fin 3) = (1 : Equiv.Perm (Fin 3)) (Fin.last 2) := rfl
        rw [h2_eq, ProbabilityTheory.apsScore_apply_perm_last]
        exact hp0_sum
      exact h2
    · omega
  let I_test : Fin 2 → Finset (Fin 3) :=
    fun j ↦ topKPredictionInterval pHat (if j = 0 then 2 else 1) j
  let hI_test : ∀ j, (I_test j).Nonempty := fun j ↦ by
    rcases j with ⟨_ | _ | _, hj⟩
    · exact topKPredictionInterval_nonempty (by norm_num) (by norm_num) pHat 0
    · exact topKPredictionInterval_nonempty (by norm_num) (by norm_num) pHat 1
    · omega
  have hest :
      invCPAlgEstimate (apsNonconformityScore pHat) cal (fun j : Fin 2 ↦ j) I_test hI_test =
        (5 / 8 : ℝ) := by
    rw [invCPAlgEstimate_def, Fin.sum_univ_two]
    have hj0 :
        intervalScore (apsNonconformityScore pHat) ((fun j : Fin 2 ↦ j) 0)
          (I_test 0) (hI_test 0) = 3 / 4 :=
      hint0
    have hj1 :
        intervalScore (apsNonconformityScore pHat) ((fun j : Fin 2 ↦ j) 1)
          (I_test 1) (hI_test 1) = 1 / 2 :=
      hint1
    rw [hj0, hj1, hcal_scores]
    have hfilt0 :
        (Finset.univ.filter fun i : Fin 3 ↦
          (if i = 0 then (1 / 2 : ℝ) else if i = 1 then 3 / 4 else 1) < 3 / 4) = {0} := by
      ext i
      fin_cases i <;> simp <;> norm_num
    have hfilt1 :
        (Finset.univ.filter fun i : Fin 3 ↦
          (if i = 0 then (1 / 2 : ℝ) else if i = 1 then 3 / 4 else 1) < 1 / 2) = ∅ := by
      ext i
      fin_cases i <;> simp <;> norm_num
    have hmisc0 :
        invCPPointMiscoverage 3
          (fun i : Fin 3 ↦ if i = 0 then (1 / 2 : ℝ) else if i = 1 then 3 / 4 else 1)
          (3 / 4 : ℝ) = (1 / 2 : ℝ) := by
      rw [invCPPointMiscoverage_def, invCPQuantileRank_def, hfilt0, Finset.card_singleton]
      norm_num
    have hmisc1 :
        invCPPointMiscoverage 3
          (fun i : Fin 3 ↦ if i = 0 then (1 / 2 : ℝ) else if i = 1 then 3 / 4 else 1)
          (1 / 2 : ℝ) = (3 / 4 : ℝ) := by
      rw [invCPPointMiscoverage_def, invCPQuantileRank_def, hfilt1, Finset.card_empty]
      norm_num
    rw [hmisc0, hmisc1]
    norm_num
  exact ⟨pHat, cal, π₁, π₂, hp_nonneg, hp_sum, hπ_ne, hπ₁_anti, hπ₂_anti, hint0, htie0, hest⟩

end ComplexityAndWitness

end Papers.arxiv_2412_04166
