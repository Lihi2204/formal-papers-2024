module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Henderson, Yuta Nagano, Martina
   Milighetti, Andreas Tiffeau-Mayer, "Limits on Inferring T-cell Specificity from Partial
   Information", arXiv:2404.12565 (v1), https://arxiv.org/abs/2404.12565v1, DOI:
   https://doi.org/10.1073/pnas.2408696121. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.InformationTheory.Renyi.Coincidence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairwise Classification Odds and Fuzzy Match Bounds

Formalizes Section 2, Section 4.2, and Appendices C.1–C.3 and C.5 of Henderson, Nagano,
Milighetti, and Tiffeau-Mayer, *Limits on Inferring T-cell Specificity from Partial Information*
(`arXiv:2404.12565v1`), linking one-shot pairwise feature matching to second-order Rényi
coincidence mutual information and near-coincidence mutual information.

## Main declarations

- `Papers.arxiv_2404_12565.mixtureSeqProb`,
  `Papers.arxiv_2404_12565.exactMatchProbSpecific`,
  `Papers.arxiv_2404_12565.exactMatchProbBackground`,
  `Papers.arxiv_2404_12565.exactMatchProbBackground_eq_coincidence`,
  `Papers.arxiv_2404_12565.single_epitope_posterior_odds`.
- `Papers.arxiv_2404_12565.avgPriorOdds`,
  `Papers.arxiv_2404_12565.avgPosteriorOdds`,
  `Papers.arxiv_2404_12565.multi_epitope_avg_posterior_odds_eq_cond`,
  `Papers.arxiv_2404_12565.multi_epitope_avg_posterior_odds_eq_rpow_mi`.
- `Papers.arxiv_2404_12565.criticalPriorOdds`,
  `Papers.arxiv_2404_12565.criticalPriorProb`,
  `Papers.arxiv_2404_12565.critical_prior_threshold_iff`.
- `Papers.arxiv_2404_12565.totalSpecificityProb`,
  `Papers.arxiv_2404_12565.posteriorSpecificityProb`,
  `Papers.arxiv_2404_12565.totalSpecificityProb_sub_bounds`,
  `Papers.arxiv_2404_12565.specificity_odds_eq_of_zero_bg_specificity`.
- `Papers.arxiv_2404_12565.neighbourhoodDensity`,
  `Papers.arxiv_2404_12565.fuzzyMatchProbSpecific`,
  `Papers.arxiv_2404_12565.fuzzyMatchProbBackground`,
  `Papers.arxiv_2404_12565.fuzzyMatchProbBackground_eq_nearCoincidence`,
  `Papers.arxiv_2404_12565.multi_epitope_avg_fuzzy_posterior_odds_eq_rpow_mi`.

## Source correspondence

In `main.tex` (`arXiv:2404.12565v1`):
- Section 2.1 & Appendix C.1 (`main.tex:173-191`, `main.tex:416-447`, Eqs. 12–14, C1–C10):
  `mixtureSeqProb`, `exactMatchProbSpecific`, `exactMatchProbBackground`,
  `exactMatchProbBackground_eq_coincidence`, `single_epitope_posterior_odds_of_eq`,
  `single_epitope_posterior_odds`.
- Section 2.1 & Appendix C.2 (`main.tex:192-202`, `main.tex:448-473`, Eqs. 15–16, C11–C15):
  `avgPriorOdds`, `avgPosteriorOdds`, `sum_epitope_prior_eq`,
  `multi_epitope_avg_posterior_odds_eq_cond`, `multi_epitope_avg_posterior_odds_eq_rpow_mi`.
- Section 2.2 (`main.tex:210-221`, Eq. 17):
  `criticalPriorOdds`, `criticalPriorProb`, `posterior_odds_ge_iff_prior_odds_ge`,
  `prior_odds_ge_iff_prior_prob_ge`, `critical_prior_threshold_iff`.
- Section 2.2 & Appendix C.3 (`main.tex:222-223`, `main.tex:474-512`, Eqs. C16–C23):
  `totalSpecificityProb`, `posteriorSpecificityProb`, `totalSpecificityProb_sub_bounds`,
  `posteriorSpecificityProb_sub_bounds`, `specificity_odds_eq_of_zero_bg_specificity`.
- Section 4.2 & Appendix C.5 (`main.tex:305-314`, `main.tex:530-561`, Eq. 21, Eqs. C24–C29):
  `neighbourhoodDensity`, `fuzzyMatchProbSpecific`, `fuzzyMatchProbBackground`,
  `mean_neighbourhoodDensity_eq_nearCoincidence`,
  `fuzzyMatchProbBackground_eq_nearCoincidence`, `single_epitope_fuzzy_posterior_odds`,
  `multi_epitope_avg_fuzzy_posterior_odds_eq_cond`,
  `multi_epitope_avg_fuzzy_posterior_odds_eq_rpow_mi`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory

namespace Papers.arxiv_2404_12565

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ x : α, (p x).toReal = 1 := by
  have h1 := congrArg ENNReal.toReal p.tsum_coe
  rw [tsum_fintype, ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), ENNReal.toReal_one] at h1
  exact h1

section ExactMatchOdds

variable {α : Type*}

/-- Spiked-in generative mixture probability
$P(\sigma) = P(\pi) P(\sigma \mid \pi) + P(B) P(\sigma \mid B)$ of observing sequence $\sigma$
from an epitope-specific component `pSpec` with weight `pPi` or background `pBg` with weight
`pB`. -/
@[expose] def mixtureSeqProb (pPi pB : ℝ) (pSpec pBg : PMF α) (σ : α) : ℝ :=
  pPi * (pSpec σ).toReal + pB * (pBg σ).toReal

/-- Definitional unfolding of `mixtureSeqProb pPi pB pSpec pBg σ`. -/
lemma mixtureSeqProb_def (pPi pB : ℝ) (pSpec pBg : PMF α) (σ : α) :
    mixtureSeqProb pPi pB pSpec pBg σ = pPi * (pSpec σ).toReal + pB * (pBg σ).toReal := rfl

/-- On a finite sequence space, when $P(\pi) + P(B) = 1$, the mixture probabilities sum to `1`. -/
theorem sum_mixtureSeqProb [Fintype α] (pPi pB : ℝ) (pSpec pBg : PMF α) (hsum : pPi + pB = 1) :
    ∑ σ : α, mixtureSeqProb pPi pB pSpec pBg σ = 1 := by
  simp only [mixtureSeqProb_def, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_pmf_toReal_eq_one, mul_one]
  exact hsum

/-- Exact feature match probability $P(x = x' \mid \pi) = p_C[P(X \mid \pi)]$ when both query and
reference sequences are drawn from the epitope-specific distribution `pXSpec`. -/
@[expose] def exactMatchProbSpecific (pXSpec : PMF α) : ℝ :=
  pmfCoincidenceProb pXSpec

/-- Definitional unfolding of `exactMatchProbSpecific pXSpec`. -/
lemma exactMatchProbSpecific_def (pXSpec : PMF α) :
    exactMatchProbSpecific pXSpec = pmfCoincidenceProb pXSpec := rfl

/-- Finite-alphabet sum formula for `exactMatchProbSpecific pXSpec`. -/
lemma exactMatchProbSpecific_fintype [Fintype α] (pXSpec : PMF α) :
    exactMatchProbSpecific pXSpec = ∑ x : α, (pXSpec x).toReal ^ 2 := by
  rw [exactMatchProbSpecific_def, pmfCoincidenceProb_fintype]

/-- Double-sum Kronecker-delta representation of `exactMatchProbSpecific pXSpec` on finite
alphabets. -/
theorem exactMatchProbSpecific_eq_double_sum [Fintype α] [DecidableEq α] (pXSpec : PMF α) :
    exactMatchProbSpecific pXSpec =
      ∑ x : α, ∑ x' : α, if x = x' then (pXSpec x).toReal * (pXSpec x').toReal else 0 := by
  rw [exactMatchProbSpecific_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hinner : (∑ x' : α, if x = x' then (pXSpec x).toReal * (pXSpec x').toReal else 0) =
      ∑ x' : α, if x' = x then (pXSpec x).toReal * (pXSpec x').toReal else 0 := by
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    simp [eq_comm]
  rw [hinner, Finset.sum_ite_eq']
  simp [sq]

/-- Exact feature match probability $P(x = x' \mid B) = \sum_x P(x \mid \pi) P(x \mid B)$ when
the query is drawn from background `pXBg` and the reference is drawn from `pXSpec`. -/
@[expose] def exactMatchProbBackground (pXSpec pXBg : PMF α) : ℝ :=
  ∑' x, (pXSpec x).toReal * (pXBg x).toReal

/-- Definitional unfolding of `exactMatchProbBackground pXSpec pXBg`. -/
lemma exactMatchProbBackground_def (pXSpec pXBg : PMF α) :
    exactMatchProbBackground pXSpec pXBg = ∑' x, (pXSpec x).toReal * (pXBg x).toReal := rfl

/-- Finite-alphabet sum formula for `exactMatchProbBackground pXSpec pXBg`. -/
lemma exactMatchProbBackground_fintype [Fintype α] (pXSpec pXBg : PMF α) :
    exactMatchProbBackground pXSpec pXBg = ∑ x : α, (pXSpec x).toReal * (pXBg x).toReal := by
  rw [exactMatchProbBackground_def, tsum_fintype]

/-- Equivalence between `exactMatchProbBackground` and `pmfCrossCoincidenceProb`. -/
theorem exactMatchProbBackground_eq_cross (pXSpec pXBg : PMF α) :
    exactMatchProbBackground pXSpec pXBg = pmfCrossCoincidenceProb pXSpec pXBg := rfl

/-- Double-sum Kronecker-delta representation of `exactMatchProbBackground pXSpec pXBg` on finite
alphabets. -/
theorem exactMatchProbBackground_eq_double_sum [Fintype α] [DecidableEq α]
    (pXSpec pXBg : PMF α) :
    exactMatchProbBackground pXSpec pXBg =
      ∑ x : α, ∑ x' : α, if x = x' then (pXSpec x).toReal * (pXBg x').toReal else 0 := by
  rw [exactMatchProbBackground_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hinner : (∑ x' : α, if x = x' then (pXSpec x).toReal * (pXBg x').toReal else 0) =
      ∑ x' : α, if x' = x then (pXSpec x).toReal * (pXBg x').toReal else 0 := by
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    simp [eq_comm]
  rw [hinner, Finset.sum_ite_eq']
  simp

/-- Normalization $\langle Q^\pi(x) \rangle_{P(x \mid B)} = 1$ of a selection factor `Q` relating
specific feature probabilities $P(x \mid \pi) = Q^\pi(x) P(x \mid B)$ to background `pXBg`. -/
theorem sum_selectionFactor_mul_bg [Fintype α] (pXSpec pXBg : PMF α) (Q : α → ℝ)
    (hQ : ∀ x, (pXSpec x).toReal = Q x * (pXBg x).toReal) :
    ∑ x : α, Q x * (pXBg x).toReal = 1 := by
  have hsum : ∑ x : α, Q x * (pXBg x).toReal = ∑ x : α, (pXSpec x).toReal :=
    Finset.sum_congr rfl fun x _ ↦ (hQ x).symm
  rw [hsum, sum_pmf_toReal_eq_one]

/-- When the selection factor $Q^\pi(x)$ is uncorrelated with the background probability
$P(x \mid B)$ under $P(x \mid B)$, the background match probability $P(x = x' \mid B)$ equals
the background coincidence probability $p_C[P(X)]$. -/
theorem exactMatchProbBackground_eq_coincidence [Fintype α]
    (pXSpec pXBg : PMF α) (Q : α → ℝ)
    (hQ : ∀ x, (pXSpec x).toReal = Q x * (pXBg x).toReal)
    (huncorr : ∑ x : α, Q x * (pXBg x).toReal ^ 2 =
      (∑ x : α, Q x * (pXBg x).toReal) * pmfCoincidenceProb pXBg) :
    exactMatchProbBackground pXSpec pXBg = pmfCoincidenceProb pXBg := by
  rw [exactMatchProbBackground_fintype]
  have hrew : ∑ x : α, (pXSpec x).toReal * (pXBg x).toReal =
      ∑ x : α, Q x * (pXBg x).toReal ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hQ x]
    ring
  rw [hrew, huncorr, sum_selectionFactor_mul_bg pXSpec pXBg Q hQ, one_mul]

/-- Factored single-epitope posterior classification odds ratio once
`exactMatchProbBackground pXSpec pXBg = pmfCoincidenceProb pXBg` is established. -/
theorem single_epitope_posterior_odds_of_eq (pXSpec pXBg : PMF α) (pPi pB : ℝ)
    (hBg : exactMatchProbBackground pXSpec pXBg = pmfCoincidenceProb pXBg) :
    (pPi / pB) * (exactMatchProbSpecific pXSpec / exactMatchProbBackground pXSpec pXBg) =
      (pmfCoincidenceProb pXSpec / pmfCoincidenceProb pXBg) * (pPi / pB) := by
  rw [exactMatchProbSpecific_def, hBg, mul_comm]

/-- Single-epitope posterior classification odds under selection-background uncorrelation:
$\frac{P(\pi \mid x = x')}{P(B \mid x = x')} =
\frac{p_C[P(X \mid \pi)]}{p_C[P(X)]} \frac{P(\pi)}{P(B)}$. -/
theorem single_epitope_posterior_odds [Fintype α]
    (pXSpec pXBg : PMF α) (Q : α → ℝ) (pPi pB : ℝ)
    (hQ : ∀ x, (pXSpec x).toReal = Q x * (pXBg x).toReal)
    (huncorr : ∑ x : α, Q x * (pXBg x).toReal ^ 2 =
      (∑ x : α, Q x * (pXBg x).toReal) * pmfCoincidenceProb pXBg) :
    (pPi / pB) * (exactMatchProbSpecific pXSpec / exactMatchProbBackground pXSpec pXBg) =
      (pmfCoincidenceProb pXSpec / pmfCoincidenceProb pXBg) * (pPi / pB) :=
  single_epitope_posterior_odds_of_eq pXSpec pXBg pPi pB
    (exactMatchProbBackground_eq_coincidence pXSpec pXBg Q hQ huncorr)

end ExactMatchOdds

section MultiEpitopeOdds

variable {α κ : Type*}

/-- Average prior odds $\mathbb{O}_{\mathrm{prior}} = \sum_\pi \frac{P(\pi)}{P(B)}
\frac{P(\pi)}{1 - P(B)}$ weighted by the normalized epitope distribution $P(\pi) / (1 - P(B))$. -/
@[expose] def avgPriorOdds [Fintype κ] (pPi : κ → ℝ) (pB : ℝ) : ℝ :=
  ∑ π : κ, (pPi π / pB) * (pPi π / (1 - pB))

/-- Definitional unfolding of `avgPriorOdds pPi pB`. -/
lemma avgPriorOdds_def [Fintype κ] (pPi : κ → ℝ) (pB : ℝ) :
    avgPriorOdds pPi pB = ∑ π : κ, (pPi π / pB) * (pPi π / (1 - pB)) := rfl

/-- Closed-form sum-of-squares expression for `avgPriorOdds pPi pB`. -/
theorem avgPriorOdds_eq [Fintype κ] (pPi : κ → ℝ) (pB : ℝ) :
    avgPriorOdds pPi pB = (∑ π : κ, pPi π ^ 2) / (pB * (1 - pB)) := by
  rw [avgPriorOdds_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [div_mul_div_comm, sq]

/-- Average posterior odds $\mathbb{O}_{\mathrm{post}} = \sum_\pi
\left(\frac{p_C[P(X \mid \pi)]}{p_C[P(X)]} \frac{P(\pi)}{P(B)}\right) \frac{P(\pi)}{1 - P(B)}$
weighted by the normalized epitope distribution $P(\pi) / (1 - P(B))$. -/
@[expose] def avgPosteriorOdds [Fintype κ]
    (pXSpec : κ → PMF α) (pXBg : PMF α) (pPi : κ → ℝ) (pB : ℝ) : ℝ :=
  ∑ π : κ, ((pmfCoincidenceProb (pXSpec π) / pmfCoincidenceProb pXBg) * (pPi π / pB)) *
    (pPi π / (1 - pB))

/-- Definitional unfolding of `avgPosteriorOdds pXSpec pXBg pPi pB`. -/
lemma avgPosteriorOdds_def [Fintype κ]
    (pXSpec : κ → PMF α) (pXBg : PMF α) (pPi : κ → ℝ) (pB : ℝ) :
    avgPosteriorOdds pXSpec pXBg pPi pB =
      ∑ π : κ, ((pmfCoincidenceProb (pXSpec π) / pmfCoincidenceProb pXBg) * (pPi π / pB)) *
        (pPi π / (1 - pB)) := rfl

/-- Normalization of `pEpi π = pPi π / (1 - pB)` implies $1 - P(B) = \sum_\pi P(\pi)$. -/
theorem sum_epitope_prior_eq [Fintype κ] (pEpi : PMF κ) (pPi : κ → ℝ) (pB : ℝ)
    (hpB : pB < 1) (hpEpi : ∀ π, (pEpi π).toReal = pPi π / (1 - pB)) :
    1 - pB = ∑ π : κ, pPi π := by
  have hne : 1 - pB ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpB)
  have h1 : ∑ π : κ, (pEpi π).toReal = 1 := sum_pmf_toReal_eq_one pEpi
  simp_rw [hpEpi] at h1
  rw [← Finset.sum_div, div_eq_one_iff_eq hne] at h1
  exact h1.symm

/-- Multi-epitope average posterior classification odds expressed via conditional coincidence
probability $p_C[P(X \mid \Pi)]$:
$\mathbb{O}_{\mathrm{post}} = \frac{p_C[P(X \mid \Pi)]}{p_C[P(X)]}
\frac{\sum_{\pi'} P(\pi')^2}{P(B)(1 - P(B))}$. -/
theorem multi_epitope_avg_posterior_odds_eq_cond [Fintype κ]
    (pXBg : PMF α) (pEpi : PMF κ) (pXSpec : κ → PMF α) (pPi : κ → ℝ) (pB : ℝ)
    (hpB : pB < 1) (hpEpi : ∀ π, (pEpi π).toReal = pPi π / (1 - pB)) :
    ∑ π : κ, ((pmfCoincidenceProb (pXSpec π) / pmfCoincidenceProb pXBg) * (pPi π / pB)) *
        (pPi π / (1 - pB)) =
      (pmfCondCoincidenceProb pEpi pXSpec / pmfCoincidenceProb pXBg) *
        ((∑ π : κ, pPi π ^ 2) / (pB * (1 - pB))) := by
  have hne : 1 - pB ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpB)
  have hsq_ne : (1 - pB) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hcoinEpi : pmfCoincidenceProb pEpi = (∑ π : κ, pPi π ^ 2) / (1 - pB) ^ 2 := by
    rw [pmfCoincidenceProb_fintype, Finset.sum_div]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [hpEpi π, div_pow]
  have hsumSq_ne : (∑ π : κ, pPi π ^ 2) ≠ 0 := by
    intro hzero
    rw [hzero, zero_div] at hcoinEpi
    exact (pmfCoincidenceProb_pos pEpi).ne' hcoinEpi
  have hw : ∀ π : κ, renyiTwoWeight pEpi π = pPi π ^ 2 / ∑ π' : κ, pPi π' ^ 2 := by
    intro π
    rw [renyiTwoWeight_def, hpEpi π, hcoinEpi, div_pow]
    exact div_div_div_cancel_right₀ hsq_ne _ _
  have hcond : pmfCondCoincidenceProb pEpi pXSpec * (∑ π' : κ, pPi π' ^ 2) =
      ∑ π : κ, pPi π ^ 2 * pmfCoincidenceProb (pXSpec π) := by
    rw [pmfCondCoincidenceProb_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [hw π]
    field_simp [hsumSq_ne]
  have hlhs :
      (∑ π : κ, ((pmfCoincidenceProb (pXSpec π) / pmfCoincidenceProb pXBg) * (pPi π / pB)) *
        (pPi π / (1 - pB))) =
      (∑ π : κ, pPi π ^ 2 * pmfCoincidenceProb (pXSpec π)) /
        (pmfCoincidenceProb pXBg * (pB * (1 - pB))) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [div_mul_div_comm, div_mul_div_comm]
    congr 1 <;> ring
  rw [hlhs, ← hcond, div_mul_div_comm]

/-- Multi-epitope average posterior classification odds expressed via coincidence mutual
information $I_2(X, \Pi)$:
$\mathbb{O}_{\mathrm{post}} = 2^{I_2(X, \Pi)} \, \mathbb{O}_{\mathrm{prior}}$. -/
theorem multi_epitope_avg_posterior_odds_eq_rpow_mi [Finite α] [Fintype κ]
    (pXBg : PMF α) (pEpi : PMF κ) (pXSpec : κ → PMF α) (pPi : κ → ℝ) (pB : ℝ)
    (hpB : pB < 1) (hpEpi : ∀ π, (pEpi π).toReal = pPi π / (1 - pB)) :
    ∑ π : κ, ((pmfCoincidenceProb (pXSpec π) / pmfCoincidenceProb pXBg) * (pPi π / pB)) *
        (pPi π / (1 - pB)) =
      (2 : ℝ) ^ pmfCoincidenceMutualInfo pXBg pEpi pXSpec *
        ((∑ π : κ, pPi π ^ 2) / (pB * (1 - pB))) := by
  rw [multi_epitope_avg_posterior_odds_eq_cond pXBg pEpi pXSpec pPi pB hpB hpEpi]
  have hratio_pos : 0 < pmfCondCoincidenceProb pEpi pXSpec / pmfCoincidenceProb pXBg :=
    div_pos (pmfCondCoincidenceProb_pos pEpi pXSpec) (pmfCoincidenceProb_pos pXBg)
  rw [pmfCoincidenceMutualInfo_def,
    Real.rpow_logb (by norm_num) (by norm_num) hratio_pos]

/-- Compact odds-factor form $\mathbb{O}_{\mathrm{post}} = 2^{I_2(X, \Pi)}
\mathbb{O}_{\mathrm{prior}}$ in terms of `avgPosteriorOdds` and `avgPriorOdds`. -/
theorem avgPosteriorOdds_eq_rpow_mi_mul_avgPriorOdds [Finite α] [Fintype κ]
    (pXBg : PMF α) (pEpi : PMF κ) (pXSpec : κ → PMF α) (pPi : κ → ℝ) (pB : ℝ)
    (hpB : pB < 1) (hpEpi : ∀ π, (pEpi π).toReal = pPi π / (1 - pB)) :
    avgPosteriorOdds pXSpec pXBg pPi pB =
      (2 : ℝ) ^ pmfCoincidenceMutualInfo pXBg pEpi pXSpec * avgPriorOdds pPi pB := by
  rw [avgPosteriorOdds_def, avgPriorOdds_eq]
  exact multi_epitope_avg_posterior_odds_eq_rpow_mi pXBg pEpi pXSpec pPi pB hpB hpEpi

end MultiEpitopeOdds

section CriticalPriorThreshold

/-- Minimal prior odds $2^{-I_2} T$ required to achieve target posterior odds $T$ with $I_2$ bits
of coincidence mutual information. -/
@[expose] def criticalPriorOdds (I2 T : ℝ) : ℝ :=
  (2 : ℝ) ^ (-I2) * T

/-- Definitional unfolding of `criticalPriorOdds I2 T`. -/
lemma criticalPriorOdds_def (I2 T : ℝ) :
    criticalPriorOdds I2 T = (2 : ℝ) ^ (-I2) * T := rfl

/-- For positive target posterior odds $T > 0$, `criticalPriorOdds I2 T` is strictly positive. -/
theorem criticalPriorOdds_pos (I2 : ℝ) {T : ℝ} (hT : 0 < T) :
    0 < criticalPriorOdds I2 T :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) (-I2)) hT

/-- Minimal prior probability $P_{\mathrm{prior}}(I_2) = \frac{T\, 2^{-I_2}}{1 + T\, 2^{-I_2}}$
required to achieve target posterior odds $T$ with $I_2$ bits of coincidence mutual
information. -/
@[expose] def criticalPriorProb (I2 T : ℝ) : ℝ :=
  (T * (2 : ℝ) ^ (-I2)) / (1 + T * (2 : ℝ) ^ (-I2))

/-- Definitional unfolding of `criticalPriorProb I2 T`. -/
lemma criticalPriorProb_def (I2 T : ℝ) :
    criticalPriorProb I2 T = (T * (2 : ℝ) ^ (-I2)) / (1 + T * (2 : ℝ) ^ (-I2)) := rfl

/-- For positive target posterior odds $T > 0$, `criticalPriorProb I2 T` is strictly positive. -/
theorem criticalPriorProb_pos (I2 : ℝ) {T : ℝ} (hT : 0 < T) :
    0 < criticalPriorProb I2 T := by
  rw [criticalPriorProb_def]
  have hc : 0 < T * (2 : ℝ) ^ (-I2) := mul_pos hT (Real.rpow_pos_of_pos (by norm_num) (-I2))
  exact div_pos hc (by linarith)

/-- For positive target posterior odds $T > 0$, `criticalPriorProb I2 T` is strictly less than
`1`. -/
theorem criticalPriorProb_lt_one (I2 : ℝ) {T : ℝ} (hT : 0 < T) :
    criticalPriorProb I2 T < 1 := by
  rw [criticalPriorProb_def]
  have hc : 0 < T * (2 : ℝ) ^ (-I2) := mul_pos hT (Real.rpow_pos_of_pos (by norm_num) (-I2))
  rw [div_lt_one (by linarith)]
  linarith

/-- Posterior odds achieve threshold $T$ if and only if prior odds are at least
`criticalPriorOdds I2 T`. -/
theorem posterior_odds_ge_iff_prior_odds_ge (I2 T pPrior : ℝ) :
    (2 : ℝ) ^ I2 * (pPrior / (1 - pPrior)) ≥ T ↔
      pPrior / (1 - pPrior) ≥ criticalPriorOdds I2 T := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ I2 := Real.rpow_pos_of_pos (by norm_num) I2
  rw [ge_iff_le, ge_iff_le, criticalPriorOdds_def, Real.rpow_neg (by norm_num),
    inv_mul_le_iff₀ hpow]

/-- Prior odds are at least `criticalPriorOdds I2 T` if and only if the prior probability is at
least `criticalPriorProb I2 T`. -/
theorem prior_odds_ge_iff_prior_prob_ge {I2 T pPrior : ℝ}
    (hp0 : 0 ≤ pPrior) (hp1 : pPrior < 1) (hT : 0 < T) :
    pPrior / (1 - pPrior) ≥ criticalPriorOdds I2 T ↔
      pPrior ≥ criticalPriorProb I2 T := by
  have h1mp : 0 < 1 - pPrior := sub_pos.mpr hp1
  have hodd_nonneg : 0 ≤ pPrior / (1 - pPrior) := div_nonneg hp0 h1mp.le
  have hc_pos : 0 < T * (2 : ℝ) ^ (-I2) :=
    mul_pos hT (Real.rpow_pos_of_pos (by norm_num) (-I2))
  have h1c_pos : 0 < 1 + T * (2 : ℝ) ^ (-I2) := by linarith
  rw [ge_iff_le, ge_iff_le, criticalPriorOdds_def, criticalPriorProb_def,
    le_div_iff₀ h1mp, div_le_iff₀ h1c_pos]
  have hcomm : (2 : ℝ) ^ (-I2) * T = T * (2 : ℝ) ^ (-I2) := mul_comm _ _
  rw [hcomm]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Chained equivalence between achieving posterior odds threshold $T$, exceeding the critical
prior odds $2^{-I_2} T$, and exceeding the critical prior probability
$P_{\mathrm{prior}}(I_2) = \frac{T\, 2^{-I_2}}{1 + T\, 2^{-I_2}}$. -/
theorem critical_prior_threshold_iff {I2 T pPrior : ℝ}
    (hp0 : 0 ≤ pPrior) (hp1 : pPrior < 1) (hT : 0 < T) :
    ((2 : ℝ) ^ I2 * (pPrior / (1 - pPrior)) ≥ T ↔
      pPrior / (1 - pPrior) ≥ criticalPriorOdds I2 T) ∧
    (pPrior / (1 - pPrior) ≥ criticalPriorOdds I2 T ↔
      pPrior ≥ criticalPriorProb I2 T) :=
  ⟨posterior_odds_ge_iff_prior_odds_ge I2 T pPrior,
    prior_odds_ge_iff_prior_prob_ge hp0 hp1 hT⟩

end CriticalPriorThreshold

section SpecificityVsDrawProb

variable {α : Type*}

/-- Total prior fraction $P(S^\pi) = P(\pi) + (1 - P(\pi)) P(S^\pi \mid B)$ of sequences in the
mixture that are genuinely specific to epitope $\pi$, accounting for cross-reactive specific
sequences present in the background component at rate `pSpecGivenBg`. -/
@[expose] def totalSpecificityProb (pPi pSpecGivenBg : ℝ) : ℝ :=
  pPi + (1 - pPi) * pSpecGivenBg

/-- Definitional unfolding of `totalSpecificityProb pPi pSpecGivenBg`. -/
lemma totalSpecificityProb_def (pPi pSpecGivenBg : ℝ) :
    totalSpecificityProb pPi pSpecGivenBg = pPi + (1 - pPi) * pSpecGivenBg := rfl

/-- Mixture decomposition $P(S^\pi) = P(\pi) \cdot 1 + P(B) P(S^\pi \mid B)$ when
$P(\pi) + P(B) = 1$. -/
theorem totalSpecificityProb_eq_mixture (pPi pB pSpecGivenBg : ℝ) (hsum : pPi + pB = 1) :
    totalSpecificityProb pPi pSpecGivenBg = pPi * 1 + pB * pSpecGivenBg := by
  have hpB : pB = 1 - pPi := by linarith
  rw [totalSpecificityProb_def, hpB, mul_one]

/-- Posterior specificity probability
$P(S^\pi \mid x = x') = P(\pi \mid x = x') + (1 - P(\pi \mid x = x')) P(S^\pi \mid B, x = x')$
accounting for background sequences matching the reference sequence. -/
@[expose] def posteriorSpecificityProb (pPiPost pSpecGivenBgPost : ℝ) : ℝ :=
  pPiPost + (1 - pPiPost) * pSpecGivenBgPost

/-- Definitional unfolding of `posteriorSpecificityProb pPiPost pSpecGivenBgPost`. -/
lemma posteriorSpecificityProb_def (pPiPost pSpecGivenBgPost : ℝ) :
    posteriorSpecificityProb pPiPost pSpecGivenBgPost =
      pPiPost + (1 - pPiPost) * pSpecGivenBgPost := rfl

/-- Mixture decomposition $P(S^\pi \mid x = x') = P(\pi \mid x = x') \cdot 1 +
P(B \mid x = x') P(S^\pi \mid B, x = x')$ when $P(\pi \mid x = x') + P(B \mid x = x') = 1$. -/
theorem posteriorSpecificityProb_eq_mixture (pPiPost pBPost pSpecGivenBgPost : ℝ)
    (hsum : pPiPost + pBPost = 1) :
    posteriorSpecificityProb pPiPost pSpecGivenBgPost =
      pPiPost * 1 + pBPost * pSpecGivenBgPost := by
  have hpB : pBPost = 1 - pPiPost := by linarith
  rw [posteriorSpecificityProb_def, hpB, mul_one]

/-- The discrepancy $P(S^\pi) - P(\pi)$ between total prior specificity probability and spiked-in
fraction lies in $[0, P(S^\pi \mid B)]$. -/
theorem totalSpecificityProb_sub_bounds {pPi pSpecGivenBg : ℝ}
    (hp0 : 0 ≤ pPi) (hp1 : pPi ≤ 1) (hbg : 0 ≤ pSpecGivenBg) :
    0 ≤ totalSpecificityProb pPi pSpecGivenBg - pPi ∧
      totalSpecificityProb pPi pSpecGivenBg - pPi ≤ pSpecGivenBg := by
  rw [totalSpecificityProb_def]
  have hdiff : pPi + (1 - pPi) * pSpecGivenBg - pPi = (1 - pPi) * pSpecGivenBg := by ring
  rw [hdiff]
  refine ⟨mul_nonneg (by linarith) hbg, ?_⟩
  nlinarith

/-- The discrepancy $P(S^\pi \mid x = x') - P(\pi \mid x = x')$ between posterior specificity
probability and posterior spiked-in draw probability lies in $[0, P(S^\pi \mid B, x = x')]$. -/
theorem posteriorSpecificityProb_sub_bounds {pPiPost pSpecGivenBgPost : ℝ}
    (hp0 : 0 ≤ pPiPost) (hp1 : pPiPost ≤ 1) (hbg : 0 ≤ pSpecGivenBgPost) :
    0 ≤ posteriorSpecificityProb pPiPost pSpecGivenBgPost - pPiPost ∧
      posteriorSpecificityProb pPiPost pSpecGivenBgPost - pPiPost ≤ pSpecGivenBgPost := by
  rw [posteriorSpecificityProb_def]
  have hdiff :
      pPiPost + (1 - pPiPost) * pSpecGivenBgPost - pPiPost =
        (1 - pPiPost) * pSpecGivenBgPost := by ring
  rw [hdiff]
  refine ⟨mul_nonneg (by linarith) hbg, ?_⟩
  nlinarith

/-- When background sequences have negligible specificity to $\pi$ ($P(S^\pi \mid B) = 0$ and
$P(S^\pi \mid B, x = x') = 0$), the posterior specificity odds equal the draw posterior odds
$\frac{p_C[P(X \mid \pi)]}{p_C[P(X)]} \frac{P(S^\pi)}{1 - P(S^\pi)}$. -/
theorem specificity_odds_eq_of_zero_bg_specificity
    (pXSpec pXBg : PMF α) (pPi pPiPost pSpecGivenBg pSpecGivenBgPost : ℝ)
    (hBg0 : pSpecGivenBg = 0) (hPost0 : pSpecGivenBgPost = 0)
    (hodds : pPiPost / (1 - pPiPost) =
      (pmfCoincidenceProb pXSpec / pmfCoincidenceProb pXBg) * (pPi / (1 - pPi))) :
    posteriorSpecificityProb pPiPost pSpecGivenBgPost /
        (1 - posteriorSpecificityProb pPiPost pSpecGivenBgPost) =
      (pmfCoincidenceProb pXSpec / pmfCoincidenceProb pXBg) *
        (totalSpecificityProb pPi pSpecGivenBg /
          (1 - totalSpecificityProb pPi pSpecGivenBg)) := by
  simp only [posteriorSpecificityProb_def, totalSpecificityProb_def, hBg0, hPost0,
    mul_zero, add_zero]
  exact hodds

end SpecificityVsDrawProb

section FuzzyMatchOdds

variable {α κ D : Type*}

/-- Neighbourhood density $n_\Delta(x') = \sum_x \delta_{d(x, x'), \Delta} P(x \mid B)$ around
reference outcome $x'$ at distance $\Delta$ under background distribution `pXBg`. -/
@[expose] def neighbourhoodDensity [DecidableEq D]
    (pXBg : PMF α) (d : α → α → D) (Δ : D) (x' : α) : ℝ :=
  ∑' x, if d x x' = Δ then (pXBg x).toReal else 0

/-- Definitional unfolding of `neighbourhoodDensity pXBg d Δ x'`. -/
lemma neighbourhoodDensity_def [DecidableEq D]
    (pXBg : PMF α) (d : α → α → D) (Δ : D) (x' : α) :
    neighbourhoodDensity pXBg d Δ x' =
      ∑' x, if d x x' = Δ then (pXBg x).toReal else 0 := rfl

/-- Finite-alphabet sum formula for `neighbourhoodDensity pXBg d Δ x'`. -/
lemma neighbourhoodDensity_fintype [Fintype α] [DecidableEq D]
    (pXBg : PMF α) (d : α → α → D) (Δ : D) (x' : α) :
    neighbourhoodDensity pXBg d Δ x' =
      ∑ x : α, if d x x' = Δ then (pXBg x).toReal else 0 := by
  rw [neighbourhoodDensity_def, tsum_fintype]

/-- The background expectation $\langle n_\Delta(x') \rangle_{P(x' \mid B)}$ of the neighbourhood
density equals the background near-coincidence probability $p_C[P(X \mid B)](\Delta)$. -/
theorem mean_neighbourhoodDensity_eq_nearCoincidence [Fintype α] [DecidableEq D]
    (pXBg : PMF α) (d : α → α → D) (Δ : D) :
    ∑ x' : α, neighbourhoodDensity pXBg d Δ x' * (pXBg x').toReal =
      pmfNearCoincidenceProb pXBg d Δ := by
  simp only [neighbourhoodDensity_fintype, pmfNearCoincidenceProb_fintype, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
  split_ifs <;> ring

/-- Fuzzy feature match probability $P(d(x, x') = \Delta \mid \pi) = p_C[P(X \mid \pi)](\Delta)$
when both query and reference sequences are drawn from `pXSpec`. -/
@[expose] def fuzzyMatchProbSpecific [DecidableEq D]
    (pXSpec : PMF α) (d : α → α → D) (Δ : D) : ℝ :=
  pmfNearCoincidenceProb pXSpec d Δ

/-- Definitional unfolding of `fuzzyMatchProbSpecific pXSpec d Δ`. -/
lemma fuzzyMatchProbSpecific_def [DecidableEq D]
    (pXSpec : PMF α) (d : α → α → D) (Δ : D) :
    fuzzyMatchProbSpecific pXSpec d Δ = pmfNearCoincidenceProb pXSpec d Δ := rfl

/-- Finite-alphabet sum formula for `fuzzyMatchProbSpecific pXSpec d Δ`. -/
lemma fuzzyMatchProbSpecific_fintype [Fintype α] [DecidableEq D]
    (pXSpec : PMF α) (d : α → α → D) (Δ : D) :
    fuzzyMatchProbSpecific pXSpec d Δ =
      ∑ x : α, ∑ x' : α, if d x x' = Δ then (pXSpec x).toReal * (pXSpec x').toReal else 0 := by
  rw [fuzzyMatchProbSpecific_def, pmfNearCoincidenceProb_fintype]

/-- Fuzzy feature match probability
$P(d(x, x') = \Delta \mid B) = \sum_{x, x'} \delta_{d(x, x'), \Delta} P(x \mid B) P(x' \mid \pi)$
when the query is drawn from background `pXBg` and the reference from `pXSpec`. -/
@[expose] def fuzzyMatchProbBackground [DecidableEq D]
    (pXSpec pXBg : PMF α) (d : α → α → D) (Δ : D) : ℝ :=
  ∑' x, ∑' x', if d x x' = Δ then (pXBg x).toReal * (pXSpec x').toReal else 0

/-- Definitional unfolding of `fuzzyMatchProbBackground pXSpec pXBg d Δ`. -/
lemma fuzzyMatchProbBackground_def [DecidableEq D]
    (pXSpec pXBg : PMF α) (d : α → α → D) (Δ : D) :
    fuzzyMatchProbBackground pXSpec pXBg d Δ =
      ∑' x, ∑' x', if d x x' = Δ then (pXBg x).toReal * (pXSpec x').toReal else 0 := rfl

/-- Finite-alphabet sum formula for `fuzzyMatchProbBackground pXSpec pXBg d Δ`. -/
lemma fuzzyMatchProbBackground_fintype [Fintype α] [DecidableEq D]
    (pXSpec pXBg : PMF α) (d : α → α → D) (Δ : D) :
    fuzzyMatchProbBackground pXSpec pXBg d Δ =
      ∑ x : α, ∑ x' : α, if d x x' = Δ then (pXBg x).toReal * (pXSpec x').toReal else 0 := by
  rw [fuzzyMatchProbBackground_def, tsum_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ tsum_fintype _

/-- When the selection factor $Q^\pi(x')$ is uncorrelated with the neighbourhood density
$n_\Delta(x')$ under $P(x' \mid B)$, the background fuzzy match probability
$P(d(x, x') = \Delta \mid B)$ equals the background near-coincidence probability
$p_C[P(X \mid B)](\Delta)$. -/
theorem fuzzyMatchProbBackground_eq_nearCoincidence [Fintype α] [DecidableEq D]
    (pXSpec pXBg : PMF α) (d : α → α → D) (Δ : D) (Q : α → ℝ)
    (hQ : ∀ x', (pXSpec x').toReal = Q x' * (pXBg x').toReal)
    (huncorr :
      ∑ x' : α, Q x' * neighbourhoodDensity pXBg d Δ x' * (pXBg x').toReal =
        (∑ x' : α, Q x' * (pXBg x').toReal) *
          (∑ x' : α, neighbourhoodDensity pXBg d Δ x' * (pXBg x').toReal)) :
    fuzzyMatchProbBackground pXSpec pXBg d Δ = pmfNearCoincidenceProb pXBg d Δ := by
  rw [fuzzyMatchProbBackground_fintype, Finset.sum_comm]
  have hrew :
      (∑ x' : α, ∑ x : α, if d x x' = Δ then (pXBg x).toReal * (pXSpec x').toReal else 0) =
      ∑ x' : α, Q x' * neighbourhoodDensity pXBg d Δ x' * (pXBg x').toReal := by
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [neighbourhoodDensity_fintype, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hQ x']
    split_ifs <;> ring
  rw [hrew, huncorr, sum_selectionFactor_mul_bg pXSpec pXBg Q hQ, one_mul,
    mean_neighbourhoodDensity_eq_nearCoincidence]

/-- Single-epitope posterior classification odds for a fuzzy match at distance $\Delta$:
$\frac{P(\pi \mid d(x, x') = \Delta)}{P(B \mid d(x, x') = \Delta)} =
\frac{p_C[P(X \mid \pi)](\Delta)}{p_C[P(X)](\Delta)} \frac{P(\pi)}{P(B)}$. -/
theorem single_epitope_fuzzy_posterior_odds [Fintype α] [DecidableEq D]
    (pXSpec pXBg : PMF α) (d : α → α → D) (Δ : D) (Q : α → ℝ) (pPi pB : ℝ)
    (hQ : ∀ x', (pXSpec x').toReal = Q x' * (pXBg x').toReal)
    (huncorr :
      ∑ x' : α, Q x' * neighbourhoodDensity pXBg d Δ x' * (pXBg x').toReal =
        (∑ x' : α, Q x' * (pXBg x').toReal) *
          (∑ x' : α, neighbourhoodDensity pXBg d Δ x' * (pXBg x').toReal)) :
    (pPi / pB) *
        (fuzzyMatchProbSpecific pXSpec d Δ / fuzzyMatchProbBackground pXSpec pXBg d Δ) =
      (pmfNearCoincidenceProb pXSpec d Δ / pmfNearCoincidenceProb pXBg d Δ) * (pPi / pB) := by
  rw [fuzzyMatchProbSpecific_def,
    fuzzyMatchProbBackground_eq_nearCoincidence pXSpec pXBg d Δ Q hQ huncorr, mul_comm]

/-- Multi-epitope average fuzzy posterior classification odds expressed via conditional
near-coincidence probability $p_C[P(X \mid \Pi)](\Delta)$. -/
theorem multi_epitope_avg_fuzzy_posterior_odds_eq_cond [Fintype κ] [DecidableEq D]
    (pXBg : PMF α) (pEpi : PMF κ) (pXSpec : κ → PMF α) (d : α → α → D) (Δ : D)
    (pPi : κ → ℝ) (pB : ℝ)
    (hpB : pB < 1) (hpEpi : ∀ π, (pEpi π).toReal = pPi π / (1 - pB)) :
    ∑ π : κ, ((pmfNearCoincidenceProb (pXSpec π) d Δ / pmfNearCoincidenceProb pXBg d Δ) *
        (pPi π / pB)) * (pPi π / (1 - pB)) =
      (pmfCondNearCoincidenceProb pEpi pXSpec d Δ / pmfNearCoincidenceProb pXBg d Δ) *
        ((∑ π : κ, pPi π ^ 2) / (pB * (1 - pB))) := by
  have hne : 1 - pB ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpB)
  have hsq_ne : (1 - pB) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hcoinEpi : pmfCoincidenceProb pEpi = (∑ π : κ, pPi π ^ 2) / (1 - pB) ^ 2 := by
    rw [pmfCoincidenceProb_fintype, Finset.sum_div]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [hpEpi π, div_pow]
  have hsumSq_ne : (∑ π : κ, pPi π ^ 2) ≠ 0 := by
    intro hzero
    rw [hzero, zero_div] at hcoinEpi
    exact (pmfCoincidenceProb_pos pEpi).ne' hcoinEpi
  have hw : ∀ π : κ, renyiTwoWeight pEpi π = pPi π ^ 2 / ∑ π' : κ, pPi π' ^ 2 := by
    intro π
    rw [renyiTwoWeight_def, hpEpi π, hcoinEpi, div_pow]
    exact div_div_div_cancel_right₀ hsq_ne _ _
  have hcond : pmfCondNearCoincidenceProb pEpi pXSpec d Δ * (∑ π' : κ, pPi π' ^ 2) =
      ∑ π : κ, pPi π ^ 2 * pmfNearCoincidenceProb (pXSpec π) d Δ := by
    rw [pmfCondNearCoincidenceProb_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [hw π]
    field_simp [hsumSq_ne]
  have hlhs :
      (∑ π : κ, ((pmfNearCoincidenceProb (pXSpec π) d Δ / pmfNearCoincidenceProb pXBg d Δ) *
        (pPi π / pB)) * (pPi π / (1 - pB))) =
      (∑ π : κ, pPi π ^ 2 * pmfNearCoincidenceProb (pXSpec π) d Δ) /
        (pmfNearCoincidenceProb pXBg d Δ * (pB * (1 - pB))) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [div_mul_div_comm, div_mul_div_comm]
    congr 1 <;> ring
  rw [hlhs, ← hcond, div_mul_div_comm]

/-- Multi-epitope average fuzzy posterior classification odds expressed via near-coincidence
mutual information $I_2(\Delta_{X, X'}, \Pi)$:
$\mathbb{O}_{\mathrm{post}} = 2^{I_2(\Delta_{X, X'}, \Pi)} \, \mathbb{O}_{\mathrm{prior}}$. -/
theorem multi_epitope_avg_fuzzy_posterior_odds_eq_rpow_mi
    [Fintype κ] [DecidableEq D]
    (pXBg : PMF α) (pEpi : PMF κ) (pXSpec : κ → PMF α) (d : α → α → D) (Δ : D)
    (pPi : κ → ℝ) (pB : ℝ)
    (hpB : pB < 1) (hpEpi : ∀ π, (pEpi π).toReal = pPi π / (1 - pB))
    (hBgPos : 0 < pmfNearCoincidenceProb pXBg d Δ)
    (hCondPos : 0 < pmfCondNearCoincidenceProb pEpi pXSpec d Δ) :
    ∑ π : κ, ((pmfNearCoincidenceProb (pXSpec π) d Δ / pmfNearCoincidenceProb pXBg d Δ) *
        (pPi π / pB)) * (pPi π / (1 - pB)) =
      (2 : ℝ) ^ pmfNearCoincidenceMutualInfo pXBg pEpi pXSpec d Δ *
        ((∑ π : κ, pPi π ^ 2) / (pB * (1 - pB))) := by
  rw [multi_epitope_avg_fuzzy_posterior_odds_eq_cond pXBg pEpi pXSpec d Δ pPi pB hpB hpEpi]
  have hratio_pos :
      0 < pmfCondNearCoincidenceProb pEpi pXSpec d Δ / pmfNearCoincidenceProb pXBg d Δ :=
    div_pos hCondPos hBgPos
  rw [pmfNearCoincidenceMutualInfo_eq_logb_div pXBg pEpi pXSpec d Δ hBgPos hCondPos,
    Real.rpow_logb (by norm_num) (by norm_num) hratio_pos]

end FuzzyMatchOdds

end Papers.arxiv_2404_12565
