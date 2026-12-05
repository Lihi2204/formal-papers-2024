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
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.InformationTheory.Renyi.Coincidence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Local Information Measures, Motif Mixtures, and False-Positive Scaling

Formalizes Section 3.1, Section 3.4, and Appendices D.1–D.2 of Henderson, Nagano, Milighetti,
and Tiffeau-Mayer, *Limits on Inferring T-cell Specificity from Partial Information*
(`arXiv:2404.12565v1`), under standard Lean axioms:
- Epitope-specific local relevancy $i_2(X, \pi) = \log_2(p_C[P(X \mid \pi)] / p_C[P(X)])$ (Eq. 18),
  local conditional mutual information $i_2(X, \pi \mid Y)$, and local interaction information
  $i_{2,\mathrm{int}}(X, Y \mid \pi)$ (Section 3.4).
- Exact decomposition of the coincidence probability of a motif mixture into a within-motif
  conditional coincidence term and a cross-motif coincidence term, together with the idealized
  $M$-motif linear scaling laws of slopes $+1$ and $-1$ (Appendix D.1, Eqs. D1–D13).
- Exact two-component expansion of the coincidence probability under false-positive contamination
  and the resulting scaling laws with slopes $+1$ and $-1$ across varying true-positive
  fractions (Appendix D.2, Eqs. D14–D19).

## Main declarations

- `Papers.arxiv_2404_12565.localRelevancy`,
  `Papers.arxiv_2404_12565.localCondMutualInfo`,
  `Papers.arxiv_2404_12565.localInteractionInfo`.
- `Papers.arxiv_2404_12565.motifMixtureCoincidenceProb_eq`,
  `Papers.arxiv_2404_12565.offDiagMotifCrossCoincidence_eq_mul`,
  `Papers.arxiv_2404_12565.motifMixtureCoincidenceProb_eq_weighted`.
- `Papers.arxiv_2404_12565.motifScaling_localRelevancy`,
  `Papers.arxiv_2404_12565.motifScaling_featureRelevancy_linear`,
  `Papers.arxiv_2404_12565.motifScaling_localInteractionInfo`,
  `Papers.arxiv_2404_12565.motifScaling_interaction_left_linear`,
  `Papers.arxiv_2404_12565.motifScaling_interaction_right_linear`.
- `Papers.arxiv_2404_12565.falsePositiveCoincidenceProb_eq`,
  `Papers.arxiv_2404_12565.falsePositive_localRelevancy`,
  `Papers.arxiv_2404_12565.falsePositive_localInteractionInfo`,
  `Papers.arxiv_2404_12565.falsePositive_featureRelevancy_linear`,
  `Papers.arxiv_2404_12565.falsePositive_interaction_left_linear`,
  `Papers.arxiv_2404_12565.falsePositive_interaction_right_linear`.

## Source correspondence

In `main.tex` (`arXiv:2404.12565v1`):
- Section 3.1 (`main.tex:234-240`, Eq. 18): `localRelevancy`, `localRelevancy_eq_sub_entropy`,
  `localRelevancy_self`.
- Section 3.4 (`main.tex:275-283`): `localCondMutualInfo`, `localInteractionInfo`,
  `localCondMutualInfo_eq_sub_cond_entropy`, `localCondMutualInfo_eq_relevancy_sub`,
  `localInteractionInfo_eq_cond_sub_left`, `localInteractionInfo_eq_cond_sub_right`,
  `localInteractionInfo_swap`, `localInteractionInfo_eq_sub_entropy`,
  `localInteractionInfo_of_prod_bg`.
- Appendix D.1 (`main.tex:566-631`, Eqs. D1–D13): `bind_toReal_eq_sum`,
  `motifMixtureCoincidenceProb_eq`, `offDiagMotifCrossCoincidence_eq_mul`,
  `motifMixtureCoincidenceProb_eq_weighted`, `sum_offDiagMotifWeights`,
  `motifWithinTerm_eq_div`, `motifScaling_localRelevancy`, `motifScaling_localRelevancy_lt`,
  `motifScaling_featureRelevancy_linear`, `motifScaling_localInteractionInfo`,
  `motifScaling_interaction_left_linear`, `motifScaling_interaction_right_linear`.
- Appendix D.2 (`main.tex:633-661`, Eqs. D14–D19): `falsePositiveCoincidenceProb_eq`,
  `falsePositiveCoincidenceProb_eq_one_sub`, `falsePositive_localRelevancy`,
  `falsePositive_localRelevancy_lt`, `falsePositive_localInteractionInfo`,
  `falsePositive_localInteractionInfo_gt`, `falsePositive_featureRelevancy_linear`,
  `falsePositive_interaction_left_linear`, `falsePositive_interaction_right_linear`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory

namespace Papers.arxiv_2404_12565

section LocalInformation

variable {α β : Type*}

/-- Epitope-specific local relevancy $i_2(X, \pi) = \log_2(p_C[P(X \mid \pi)] / p_C[P(X)])$ in
bits for epitope-specific distribution `pSpec` against background `pBg` (Eq. 18). -/
def localRelevancy (pSpec pBg : PMF α) : ℝ :=
  Real.logb 2 (pmfCoincidenceProb pSpec / pmfCoincidenceProb pBg)

/-- Definitional unfolding of `localRelevancy pSpec pBg`. -/
lemma localRelevancy_def (pSpec pBg : PMF α) :
    localRelevancy pSpec pBg = Real.logb 2 (pmfCoincidenceProb pSpec / pmfCoincidenceProb pBg) := by
  unfold localRelevancy; rfl

/-- Local relevancy expressed as the difference between background and epitope-specific
coincidence entropies, $i_2(X, \pi) = H_2[P(X)] - H_2[P(X \mid \pi)]$ (Section 3.1). -/
theorem localRelevancy_eq_sub_entropy [Finite α] (pSpec pBg : PMF α) :
    localRelevancy pSpec pBg = pmfCoincidenceEntropy pBg - pmfCoincidenceEntropy pSpec := by
  rw [localRelevancy_def, pmfCoincidenceEntropy_def, pmfCoincidenceEntropy_def,
    Real.logb_div (pmfCoincidenceProb_pos pSpec).ne' (pmfCoincidenceProb_pos pBg).ne']
  ring

/-- Local relevancy vanishes when the epitope-specific and background distributions agree. -/
theorem localRelevancy_self [Finite α] (p : PMF α) : localRelevancy p p = 0 := by
  rw [localRelevancy_def, div_self (pmfCoincidenceProb_pos p).ne', Real.logb_one]

/-- Local conditional mutual information
$i_2(X, \pi \mid Y) = H_2[P(X \mid Y)] - H_2[P(X \mid \pi, Y)]$ in bits, expressed via joint and
marginal coincidence entropies (Section 3.4). -/
def localCondMutualInfo (pXYGivenPi : PMF (α × β)) (pYGivenPi : PMF β)
    (pXY : PMF (α × β)) (pY : PMF β) : ℝ :=
  (pmfCoincidenceEntropy pXY - pmfCoincidenceEntropy pY) -
    (pmfCoincidenceEntropy pXYGivenPi - pmfCoincidenceEntropy pYGivenPi)

/-- Definitional unfolding of `localCondMutualInfo pXYGivenPi pYGivenPi pXY pY`. -/
lemma localCondMutualInfo_def (pXYGivenPi : PMF (α × β)) (pYGivenPi : PMF β)
    (pXY : PMF (α × β)) (pY : PMF β) :
    localCondMutualInfo pXYGivenPi pYGivenPi pXY pY =
      (pmfCoincidenceEntropy pXY - pmfCoincidenceEntropy pY) -
        (pmfCoincidenceEntropy pXYGivenPi - pmfCoincidenceEntropy pYGivenPi) := by
  unfold localCondMutualInfo; rfl

/-- Under conditional disintegrations `pXgYPi` and `pXgY`, local conditional mutual information
equals $H_2[P(X \mid Y)] - H_2[P(X \mid \pi, Y)]$ (Section 3.4). -/
theorem localCondMutualInfo_eq_sub_cond_entropy [Finite α] [Finite β]
    (pXYGivenPi : PMF (α × β)) (pXY : PMF (α × β)) (pXgYPi pXgY : β → PMF α)
    (hcondPi : ∀ x y,
      (pXYGivenPi (x, y)).toReal = (pXYGivenPi.map Prod.snd y).toReal * (pXgYPi y x).toReal)
    (hcondBg : ∀ x y,
      (pXY (x, y)).toReal = (pXY.map Prod.snd y).toReal * (pXgY y x).toReal) :
    localCondMutualInfo pXYGivenPi (pXYGivenPi.map Prod.snd) pXY (pXY.map Prod.snd) =
      pmfCondCoincidenceEntropy (pXY.map Prod.snd) pXgY -
        pmfCondCoincidenceEntropy (pXYGivenPi.map Prod.snd) pXgYPi := by
  rw [localCondMutualInfo_def,
    pmfCoincidenceEntropy_eq_add_cond pXY pXgY hcondBg,
    pmfCoincidenceEntropy_eq_add_cond pXYGivenPi pXgYPi hcondPi]
  ring

/-- Local conditional mutual information equals the difference between joint relevancy and
conditioning-feature relevancy, $i_2(X, \pi \mid Y) = i_2([X, Y], \pi) - i_2(Y, \pi)$. -/
theorem localCondMutualInfo_eq_relevancy_sub [Finite α] [Finite β]
    (pXYGivenPi : PMF (α × β)) (pYGivenPi : PMF β) (pXY : PMF (α × β)) (pY : PMF β) :
    localCondMutualInfo pXYGivenPi pYGivenPi pXY pY =
      localRelevancy pXYGivenPi pXY - localRelevancy pYGivenPi pY := by
  rw [localCondMutualInfo_def, localRelevancy_eq_sub_entropy, localRelevancy_eq_sub_entropy]
  ring

/-- Local interaction information
$i_{2,\mathrm{int}}(X, Y \mid \pi) = i_2([X, Y], \pi) - i_2(X, \pi) - i_2(Y, \pi)$ in bits
(Section 3.4). -/
def localInteractionInfo (pXYSpec : PMF (α × β)) (pXSpec : PMF α) (pYSpec : PMF β)
    (pXYBg : PMF (α × β)) (pXBg : PMF α) (pYBg : PMF β) : ℝ :=
  localRelevancy pXYSpec pXYBg - localRelevancy pXSpec pXBg - localRelevancy pYSpec pYBg

/-- Definitional unfolding of `localInteractionInfo`. -/
lemma localInteractionInfo_def (pXYSpec : PMF (α × β)) (pXSpec : PMF α) (pYSpec : PMF β)
    (pXYBg : PMF (α × β)) (pXBg : PMF α) (pYBg : PMF β) :
    localInteractionInfo pXYSpec pXSpec pYSpec pXYBg pXBg pYBg =
      localRelevancy pXYSpec pXYBg - localRelevancy pXSpec pXBg - localRelevancy pYSpec pYBg := by
  unfold localInteractionInfo; rfl

/-- Local interaction information expressed via local conditional mutual information given $Y$:
$i_{2,\mathrm{int}}(X, Y \mid \pi) = i_2(X, \pi \mid Y) - i_2(X, \pi)$ (Section 3.4). -/
theorem localInteractionInfo_eq_cond_sub_left [Finite α] [Finite β]
    (pXYSpec : PMF (α × β)) (pXSpec : PMF α) (pYSpec : PMF β)
    (pXYBg : PMF (α × β)) (pXBg : PMF α) (pYBg : PMF β) :
    localInteractionInfo pXYSpec pXSpec pYSpec pXYBg pXBg pYBg =
      localCondMutualInfo pXYSpec pYSpec pXYBg pYBg - localRelevancy pXSpec pXBg := by
  rw [localInteractionInfo_def, localCondMutualInfo_eq_relevancy_sub]
  ring

/-- Symmetry of local interaction information under swapping $X$ and $Y$. -/
theorem localInteractionInfo_swap
    (pXYSpec : PMF (α × β)) (pXSpec : PMF α) (pYSpec : PMF β)
    (pXYBg : PMF (α × β)) (pXBg : PMF α) (pYBg : PMF β) :
    localInteractionInfo (pXYSpec.map Prod.swap) pYSpec pXSpec
      (pXYBg.map Prod.swap) pYBg pXBg =
      localInteractionInfo pXYSpec pXSpec pYSpec pXYBg pXBg pYBg := by
  have hSpec : pmfCoincidenceProb (pXYSpec.map Prod.swap) = pmfCoincidenceProb pXYSpec :=
    pmfCoincidenceProb_map_equiv (Equiv.prodComm α β) pXYSpec
  have hBg : pmfCoincidenceProb (pXYBg.map Prod.swap) = pmfCoincidenceProb pXYBg :=
    pmfCoincidenceProb_map_equiv (Equiv.prodComm α β) pXYBg
  simp only [localInteractionInfo_def, localRelevancy_def, hSpec, hBg]
  ring

/-- Local interaction information expressed via local conditional mutual information given $X$:
$i_{2,\mathrm{int}}(X, Y \mid \pi) = i_2(Y, \pi \mid X) - i_2(Y, \pi)$ (Section 3.4). -/
theorem localInteractionInfo_eq_cond_sub_right [Finite α] [Finite β]
    (pXYSpec : PMF (α × β)) (pXSpec : PMF α) (pYSpec : PMF β)
    (pXYBg : PMF (α × β)) (pXBg : PMF α) (pYBg : PMF β) :
    localInteractionInfo pXYSpec pXSpec pYSpec pXYBg pXBg pYBg =
      localCondMutualInfo (pXYSpec.map Prod.swap) pXSpec (pXYBg.map Prod.swap) pXBg -
        localRelevancy pYSpec pYBg := by
  rw [← localInteractionInfo_swap, localInteractionInfo_eq_cond_sub_left]

/-- Entropy expansion of local interaction information on finite alphabets (Section 3.4). -/
theorem localInteractionInfo_eq_sub_entropy [Finite α] [Finite β]
    (pXYSpec : PMF (α × β)) (pXSpec : PMF α) (pYSpec : PMF β)
    (pXYBg : PMF (α × β)) (pXBg : PMF α) (pYBg : PMF β) :
    localInteractionInfo pXYSpec pXSpec pYSpec pXYBg pXBg pYBg =
      (pmfCoincidenceEntropy pXSpec + pmfCoincidenceEntropy pYSpec -
        pmfCoincidenceEntropy pXYSpec) -
      (pmfCoincidenceEntropy pXBg + pmfCoincidenceEntropy pYBg -
        pmfCoincidenceEntropy pXYBg) := by
  rw [localInteractionInfo_def, localRelevancy_eq_sub_entropy, localRelevancy_eq_sub_entropy,
    localRelevancy_eq_sub_entropy]
  ring

/-- When background features are independent (`pXYBg = pXBg.prod pYBg`), local interaction
information reduces to $H_2[P(X \mid \pi)] + H_2[P(Y \mid \pi)] - H_2[P(X, Y \mid \pi)]$. -/
theorem localInteractionInfo_of_prod_bg [Finite α] [Finite β]
    (pXYSpec : PMF (α × β)) (pXSpec : PMF α) (pYSpec : PMF β)
    (pXBg : PMF α) (pYBg : PMF β) :
    localInteractionInfo pXYSpec pXSpec pYSpec (pXBg.prod pYBg) pXBg pYBg =
      pmfCoincidenceEntropy pXSpec + pmfCoincidenceEntropy pYSpec -
        pmfCoincidenceEntropy pXYSpec := by
  rw [localInteractionInfo_eq_sub_entropy, pmfCoincidenceEntropy_prod]
  ring

end LocalInformation

section MotifMixture

variable {α β Φ : Type*}

private lemma logb_two_div_scale {c pC1 pCBg : ℝ}
    (hc : 0 < c) (hpC1 : 0 < pC1) (hpCBg : 0 < pCBg) :
    Real.logb 2 ((c * pC1) / pCBg) = Real.logb 2 (pC1 / pCBg) + Real.logb 2 c := by
  rw [Real.logb_div (mul_pos hc hpC1).ne' hpCBg.ne',
    Real.logb_div hpC1.ne' hpCBg.ne',
    Real.logb_mul hc.ne' hpC1.ne']
  ring

/-- Exact within-motif and cross-motif coincidence decomposition for a finite mixture of motifs
$P(x \mid \pi) = \sum_\phi P(x \mid \phi, \pi) P(\phi)$ (Appendix D.1, Eqs. D1–D5). -/
theorem motifMixtureCoincidenceProb_eq [Finite α] [Fintype Φ] [DecidableEq Φ]
    (pPhi : PMF Φ) (pXGivenPhi : Φ → PMF α) (pXMix : PMF α)
    (hmix : ∀ x, (pXMix x).toReal = ∑ φ, (pXGivenPhi φ x).toReal * (pPhi φ).toReal) :
    pmfCoincidenceProb pXMix =
      pmfCoincidenceProb pPhi * pmfCondCoincidenceProb pPhi pXGivenPhi +
        ∑ φ₁, ∑ φ₂,
          if φ₁ ≠ φ₂ then
            (pPhi φ₁).toReal * (pPhi φ₂).toReal *
              pmfCrossCoincidenceProb (pXGivenPhi φ₁) (pXGivenPhi φ₂)
          else 0 := by
  have := Fintype.ofFinite α
  have hprod : pmfCoincidenceProb pXMix =
      ∑ φ₁ : Φ, ∑ φ₂ : Φ,
        (pPhi φ₁).toReal * (pPhi φ₂).toReal *
          pmfCrossCoincidenceProb (pXGivenPhi φ₁) (pXGivenPhi φ₂) := by
    rw [pmfCoincidenceProb_fintype]
    simp_rw [hmix, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ₂ _ ↦ ?_
    rw [pmfCrossCoincidenceProb_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have hsplit : (∑ φ₁ : Φ, ∑ φ₂ : Φ,
      (pPhi φ₁).toReal * (pPhi φ₂).toReal *
        pmfCrossCoincidenceProb (pXGivenPhi φ₁) (pXGivenPhi φ₂)) =
      (∑ φ₁ : Φ, ∑ φ₂ : Φ,
        if φ₁ = φ₂ then
          (pPhi φ₁).toReal * (pPhi φ₂).toReal *
            pmfCrossCoincidenceProb (pXGivenPhi φ₁) (pXGivenPhi φ₂)
        else 0) +
      (∑ φ₁ : Φ, ∑ φ₂ : Φ,
        if φ₁ ≠ φ₂ then
          (pPhi φ₁).toReal * (pPhi φ₂).toReal *
            pmfCrossCoincidenceProb (pXGivenPhi φ₁) (pXGivenPhi φ₂)
        else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ₁ _ ↦ Finset.sum_congr rfl fun φ₂ _ ↦ ?_
    by_cases h : φ₁ = φ₂ <;> simp [h]
  have hdiag : (∑ φ₁ : Φ, ∑ φ₂ : Φ,
      if φ₁ = φ₂ then
        (pPhi φ₁).toReal * (pPhi φ₂).toReal *
          pmfCrossCoincidenceProb (pXGivenPhi φ₁) (pXGivenPhi φ₂)
      else 0) =
      pmfCoincidenceProb pPhi * pmfCondCoincidenceProb pPhi pXGivenPhi := by
    have hinner : ∀ φ₁ : Φ,
        (∑ φ₂ : Φ, if φ₁ = φ₂ then
          (pPhi φ₁).toReal * (pPhi φ₂).toReal *
            pmfCrossCoincidenceProb (pXGivenPhi φ₁) (pXGivenPhi φ₂)
        else 0) =
        (pPhi φ₁).toReal ^ 2 * pmfCoincidenceProb (pXGivenPhi φ₁) := by
      intro φ₁
      have hcomm : ∀ φ₂ : Φ, (φ₁ = φ₂) ↔ (φ₂ = φ₁) := fun _ ↦ eq_comm
      simp_rw [hcomm]
      simp [sq]
    simp_rw [hinner]
    rw [pmfCondCoincidenceProb_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ₁ _ ↦ ?_
    rw [renyiTwoWeight_def]
    have hpos : pmfCoincidenceProb pPhi ≠ 0 := (pmfCoincidenceProb_pos pPhi).ne'
    calc
      (pPhi φ₁).toReal ^ 2 * pmfCoincidenceProb (pXGivenPhi φ₁) =
          (pmfCoincidenceProb pPhi * ((pPhi φ₁).toReal ^ 2 / pmfCoincidenceProb pPhi)) *
            pmfCoincidenceProb (pXGivenPhi φ₁) := by
        rw [mul_div_cancel₀ _ hpos]
      _ = pmfCoincidenceProb pPhi *
            (((pPhi φ₁).toReal ^ 2 / pmfCoincidenceProb pPhi) *
              pmfCoincidenceProb (pXGivenPhi φ₁)) := by
        ring
  rw [hprod, hsplit, hdiag]

/-- Normalization rewrite of the off-diagonal cross-motif sum using the conditional weight
$P(\phi_1, \phi_2 \mid \phi_1 \neq \phi_2) = P(\phi_1) P(\phi_2) / (1 - p_C[P(\phi)])$
whenever $p_C[P(\phi)] < 1$ (Appendix D.1, Eqs. D3 & D5). -/
theorem offDiagMotifCrossCoincidence_eq_mul [Fintype Φ] [DecidableEq Φ]
    (pPhi : PMF Φ) (pXGivenPhi : Φ → PMF α) (hlt : pmfCoincidenceProb pPhi < 1) :
    (∑ φ₁, ∑ φ₂,
      if φ₁ ≠ φ₂ then
        (pPhi φ₁).toReal * (pPhi φ₂).toReal *
          pmfCrossCoincidenceProb (pXGivenPhi φ₁) (pXGivenPhi φ₂)
      else 0) =
    (1 - pmfCoincidenceProb pPhi) *
      ∑ φ₁, ∑ φ₂,
        if φ₁ ≠ φ₂ then
          ((pPhi φ₁).toReal * (pPhi φ₂).toReal / (1 - pmfCoincidenceProb pPhi)) *
            pmfCrossCoincidenceProb (pXGivenPhi φ₁) (pXGivenPhi φ₂)
        else 0 := by
  have hne : 1 - pmfCoincidenceProb pPhi ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ₂ _ ↦ ?_
  split_ifs with h
  · calc
      (pPhi φ₁).toReal * (pPhi φ₂).toReal *
          pmfCrossCoincidenceProb (pXGivenPhi φ₁) (pXGivenPhi φ₂) =
        ((1 - pmfCoincidenceProb pPhi) *
          ((pPhi φ₁).toReal * (pPhi φ₂).toReal / (1 - pmfCoincidenceProb pPhi))) *
          pmfCrossCoincidenceProb (pXGivenPhi φ₁) (pXGivenPhi φ₂) := by
        rw [mul_div_cancel₀ _ hne]
      _ = (1 - pmfCoincidenceProb pPhi) *
          (((pPhi φ₁).toReal * (pPhi φ₂).toReal / (1 - pmfCoincidenceProb pPhi)) *
            pmfCrossCoincidenceProb (pXGivenPhi φ₁) (pXGivenPhi φ₂)) := by
        ring
  · ring

/-- Full normalized decomposition of mixture coincidence probability into within-motif and
off-diagonal cross-motif expectations when $p_C[P(\phi)] < 1$ (Appendix D.1, Eq. D3). -/
theorem motifMixtureCoincidenceProb_eq_weighted [Finite α] [Fintype Φ] [DecidableEq Φ]
    (pPhi : PMF Φ) (pXGivenPhi : Φ → PMF α) (pXMix : PMF α)
    (hlt : pmfCoincidenceProb pPhi < 1)
    (hmix : ∀ x, (pXMix x).toReal = ∑ φ, (pXGivenPhi φ x).toReal * (pPhi φ).toReal) :
    pmfCoincidenceProb pXMix =
      pmfCoincidenceProb pPhi * pmfCondCoincidenceProb pPhi pXGivenPhi +
        (1 - pmfCoincidenceProb pPhi) *
          ∑ φ₁, ∑ φ₂,
            if φ₁ ≠ φ₂ then
              ((pPhi φ₁).toReal * (pPhi φ₂).toReal / (1 - pmfCoincidenceProb pPhi)) *
                pmfCrossCoincidenceProb (pXGivenPhi φ₁) (pXGivenPhi φ₂)
            else 0 := by
  rw [motifMixtureCoincidenceProb_eq pPhi pXGivenPhi pXMix hmix,
    offDiagMotifCrossCoincidence_eq_mul pPhi pXGivenPhi hlt]

/-- The off-diagonal conditioning weights $P(\phi_1, \phi_2 \mid \phi_1 \neq \phi_2)$ sum to `1`
whenever $p_C[P(\phi)] < 1$ (Appendix D.1, Eq. D5). -/
theorem sum_offDiagMotifWeights [Fintype Φ] [DecidableEq Φ]
    (pPhi : PMF Φ) (hlt : pmfCoincidenceProb pPhi < 1) :
    (∑ φ₁, ∑ φ₂,
      if φ₁ ≠ φ₂ then
        (pPhi φ₁).toReal * (pPhi φ₂).toReal / (1 - pmfCoincidenceProb pPhi)
      else 0) = 1 := by
  have hne : 1 - pmfCoincidenceProb pPhi ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hsum1 : ∑ φ : Φ, (pPhi φ).toReal = 1 := by
    have h1 := congrArg ENNReal.toReal pPhi.tsum_coe
    rw [tsum_fintype, ENNReal.toReal_sum (fun φ _ ↦ pPhi.apply_ne_top φ), ENNReal.toReal_one] at h1
    exact h1
  have hsplit : (∑ φ₁ : Φ, ∑ φ₂ : Φ, (pPhi φ₁).toReal * (pPhi φ₂).toReal) =
      (∑ φ₁ : Φ, ∑ φ₂ : Φ, if φ₁ = φ₂ then (pPhi φ₁).toReal * (pPhi φ₂).toReal else 0) +
      (∑ φ₁ : Φ, ∑ φ₂ : Φ, if φ₁ ≠ φ₂ then (pPhi φ₁).toReal * (pPhi φ₂).toReal else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ₁ _ ↦ Finset.sum_congr rfl fun φ₂ _ ↦ ?_
    by_cases h : φ₁ = φ₂ <;> simp [h]
  have htot : (∑ φ₁ : Φ, ∑ φ₂ : Φ, (pPhi φ₁).toReal * (pPhi φ₂).toReal) = 1 := by
    rw [← Finset.sum_mul_sum, hsum1, mul_one]
  have hdiag : (∑ φ₁ : Φ, ∑ φ₂ : Φ,
      if φ₁ = φ₂ then (pPhi φ₁).toReal * (pPhi φ₂).toReal else 0) =
      pmfCoincidenceProb pPhi := by
    have hinner : ∀ φ₁ : Φ,
        (∑ φ₂ : Φ, if φ₁ = φ₂ then (pPhi φ₁).toReal * (pPhi φ₂).toReal else 0) =
        (pPhi φ₁).toReal ^ 2 := by
      intro φ₁
      have hcomm : ∀ φ₂ : Φ, (φ₁ = φ₂) ↔ (φ₂ = φ₁) := fun _ ↦ eq_comm
      simp_rw [hcomm]
      simp [sq]
    simp_rw [hinner]
    rw [← pmfCoincidenceProb_fintype]
  have hoff : (∑ φ₁ : Φ, ∑ φ₂ : Φ,
      if φ₁ ≠ φ₂ then (pPhi φ₁).toReal * (pPhi φ₂).toReal else 0) =
      1 - pmfCoincidenceProb pPhi := by
    linarith
  have hpull : (∑ φ₁ : Φ, ∑ φ₂ : Φ,
      if φ₁ ≠ φ₂ then
        (pPhi φ₁).toReal * (pPhi φ₂).toReal / (1 - pmfCoincidenceProb pPhi)
      else 0) =
      (∑ φ₁ : Φ, ∑ φ₂ : Φ,
        if φ₁ ≠ φ₂ then (pPhi φ₁).toReal * (pPhi φ₂).toReal else 0) /
        (1 - pmfCoincidenceProb pPhi) := by
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun φ₁ _ ↦ Finset.sum_congr rfl fun φ₂ _ ↦ ?_
    by_cases h : φ₁ ≠ φ₂ <;> simp [h]
  rw [hpull, hoff, div_self hne]

/-- A canonical finite motif mixture `pPhi.bind pXGivenPhi` satisfies the mixture marginal law
$P(x \mid \pi) = \sum_\phi P(x \mid \phi, \pi) P(\phi)$ (Appendix D.1, Eq. D1). -/
theorem bind_toReal_eq_sum [Fintype Φ] (pPhi : PMF Φ) (pXGivenPhi : Φ → PMF α) (x : α) :
    ((pPhi.bind pXGivenPhi) x).toReal =
      ∑ φ, (pXGivenPhi φ x).toReal * (pPhi φ).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun φ _ ↦ ENNReal.mul_ne_top (pPhi.apply_ne_top φ)
      ((pXGivenPhi φ).apply_ne_top x))]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [ENNReal.toReal_mul, mul_comm]

/-- Under $p_C[P(\phi)] = 1 / M$ and $p_C[P(X \mid \pi, \Phi)] = p_C[P(X \mid \Pi_1)]$, the
within-motif coincidence term equals $(1 / M) p_C[P(X \mid \Pi_1)]$ (Appendix D.1, Eqs. D6–D7). -/
theorem motifWithinTerm_eq_div (pPhi : PMF Φ) (pXGivenPhi : Φ → PMF α) (pSpec1 : PMF α) (M : ℝ)
    (hPhi : pmfCoincidenceProb pPhi = 1 / M)
    (hCond : pmfCondCoincidenceProb pPhi pXGivenPhi = pmfCoincidenceProb pSpec1) :
    pmfCoincidenceProb pPhi * pmfCondCoincidenceProb pPhi pXGivenPhi =
      (1 / M) * pmfCoincidenceProb pSpec1 := by
  rw [hPhi, hCond]

/-- Idealized $M$-motif local relevancy scaling law $i_2(X, \Pi_M) = i_2(X, \Pi_1) - \log_2 M$
under $p_C[P(X \mid \Pi_M)] = (1 / M) p_C[P(X \mid \Pi_1)]$ (Appendix D.1, Eq. D8). -/
theorem motifScaling_localRelevancy [Finite α]
    (pSpecM pSpec1 pBg : PMF α) (M : ℝ) (hM : 0 < M)
    (hscale : pmfCoincidenceProb pSpecM = (1 / M) * pmfCoincidenceProb pSpec1) :
    localRelevancy pSpecM pBg = localRelevancy pSpec1 pBg - Real.logb 2 M := by
  rw [localRelevancy_def, localRelevancy_def, hscale,
    logb_two_div_scale (one_div_pos.mpr hM)
      (pmfCoincidenceProb_pos pSpec1) (pmfCoincidenceProb_pos pBg),
    one_div, Real.logb_inv]
  ring

/-- When $M > 1$, an epitope with $M$ motifs has strictly lower single-feature local relevancy
than a single-motif epitope (Appendix D.1). -/
theorem motifScaling_localRelevancy_lt [Finite α]
    (pSpecM pSpec1 pBg : PMF α) (M : ℝ) (hM : 1 < M)
    (hscale : pmfCoincidenceProb pSpecM = (1 / M) * pmfCoincidenceProb pSpec1) :
    localRelevancy pSpecM pBg < localRelevancy pSpec1 pBg := by
  have hlog : 0 < Real.logb 2 M := Real.logb_pos (by norm_num) hM
  rw [motifScaling_localRelevancy pSpecM pSpec1 pBg M (zero_lt_one.trans hM) hscale]
  linarith

/-- Slope `$+1$` linear relation between single-feature local relevancies $i_2(X, \Pi_M)$ and
$i_2(Y, \Pi_M)$ across varying motif count $M$:
$i_2(X, \Pi_M) = i_2(Y, \Pi_M) + i_2(X, \Pi_1) - i_2(Y, \Pi_1)$ (Appendix D.1, Eqs. D9–D10). -/
theorem motifScaling_featureRelevancy_linear [Finite α] [Finite β]
    (pXM pX1 pXBg : PMF α) (pYM pY1 pYBg : PMF β) (M : ℝ) (hM : 0 < M)
    (hscaleX : pmfCoincidenceProb pXM = (1 / M) * pmfCoincidenceProb pX1)
    (hscaleY : pmfCoincidenceProb pYM = (1 / M) * pmfCoincidenceProb pY1) :
    localRelevancy pXM pXBg =
      localRelevancy pYM pYBg + localRelevancy pX1 pXBg - localRelevancy pY1 pYBg := by
  rw [motifScaling_localRelevancy pXM pX1 pXBg M hM hscaleX,
    motifScaling_localRelevancy pYM pY1 pYBg M hM hscaleY]
  ring

/-- Idealized $M$-motif local interaction information scaling law
$i_{2,\mathrm{int}}(X, Y \mid \Pi_M) = i_{2,\mathrm{int}}(X, Y \mid \Pi_1) + \log_2 M$
(Appendix D.1, Eq. D11). -/
theorem motifScaling_localInteractionInfo [Finite α] [Finite β]
    (pXYM pXY1 pXYBg : PMF (α × β)) (pXM pX1 pXBg : PMF α) (pYM pY1 pYBg : PMF β)
    (M : ℝ) (hM : 0 < M)
    (hscaleXY : pmfCoincidenceProb pXYM = (1 / M) * pmfCoincidenceProb pXY1)
    (hscaleX : pmfCoincidenceProb pXM = (1 / M) * pmfCoincidenceProb pX1)
    (hscaleY : pmfCoincidenceProb pYM = (1 / M) * pmfCoincidenceProb pY1) :
    localInteractionInfo pXYM pXM pYM pXYBg pXBg pYBg =
      localInteractionInfo pXY1 pX1 pY1 pXYBg pXBg pYBg + Real.logb 2 M := by
  rw [localInteractionInfo_def, localInteractionInfo_def,
    motifScaling_localRelevancy pXYM pXY1 pXYBg M hM hscaleXY,
    motifScaling_localRelevancy pXM pX1 pXBg M hM hscaleX,
    motifScaling_localRelevancy pYM pY1 pYBg M hM hscaleY]
  ring

/-- Slope `$-1$` linear relation between local interaction information
$i_{2,\mathrm{int}}(X, Y \mid \Pi_M)$ and single-feature relevancy $i_2(X, \Pi_M)$
(Appendix D.1, Eqs. D12–D13). -/
theorem motifScaling_interaction_left_linear [Finite α] [Finite β]
    (pXYM pXY1 pXYBg : PMF (α × β)) (pXM pX1 pXBg : PMF α) (pYM pY1 pYBg : PMF β)
    (M : ℝ) (hM : 0 < M)
    (hscaleXY : pmfCoincidenceProb pXYM = (1 / M) * pmfCoincidenceProb pXY1)
    (hscaleX : pmfCoincidenceProb pXM = (1 / M) * pmfCoincidenceProb pX1)
    (hscaleY : pmfCoincidenceProb pYM = (1 / M) * pmfCoincidenceProb pY1) :
    localInteractionInfo pXYM pXM pYM pXYBg pXBg pYBg =
      -localRelevancy pXM pXBg + localRelevancy pX1 pXBg +
        localInteractionInfo pXY1 pX1 pY1 pXYBg pXBg pYBg := by
  rw [motifScaling_localInteractionInfo pXYM pXY1 pXYBg pXM pX1 pXBg pYM pY1 pYBg M hM
      hscaleXY hscaleX hscaleY,
    motifScaling_localRelevancy pXM pX1 pXBg M hM hscaleX]
  ring

/-- Slope `$-1$` linear relation between local interaction information
$i_{2,\mathrm{int}}(X, Y \mid \Pi_M)$ and single-feature relevancy $i_2(Y, \Pi_M)$
(Appendix D.1, Eqs. D12–D13). -/
theorem motifScaling_interaction_right_linear [Finite α] [Finite β]
    (pXYM pXY1 pXYBg : PMF (α × β)) (pXM pX1 pXBg : PMF α) (pYM pY1 pYBg : PMF β)
    (M : ℝ) (hM : 0 < M)
    (hscaleXY : pmfCoincidenceProb pXYM = (1 / M) * pmfCoincidenceProb pXY1)
    (hscaleX : pmfCoincidenceProb pXM = (1 / M) * pmfCoincidenceProb pX1)
    (hscaleY : pmfCoincidenceProb pYM = (1 / M) * pmfCoincidenceProb pY1) :
    localInteractionInfo pXYM pXM pYM pXYBg pXBg pYBg =
      -localRelevancy pYM pYBg + localRelevancy pY1 pYBg +
        localInteractionInfo pXY1 pX1 pY1 pXYBg pXBg pYBg := by
  rw [motifScaling_localInteractionInfo pXYM pXY1 pXYBg pXM pX1 pXBg pYM pY1 pYBg M hM
      hscaleXY hscaleX hscaleY,
    motifScaling_localRelevancy pYM pY1 pYBg M hM hscaleY]
  ring

end MotifMixture

section FalsePositives

variable {α β : Type*}

/-- Exact two-component coincidence probability expansion for an observed mixture
$P(x \mid \tilde{\pi}) = P(\pi) P(x \mid \pi) + P(\neg\pi) P(x \mid \neg\pi)$
containing false positives (Appendix D.2, Eqs. D14–D15). -/
theorem falsePositiveCoincidenceProb_eq [Finite α]
    (pObs pSpec pNonSpec : PMF α) (pTrue pFalse : ℝ)
    (hmix : ∀ x, (pObs x).toReal = pTrue * (pSpec x).toReal + pFalse * (pNonSpec x).toReal) :
    pmfCoincidenceProb pObs =
      pTrue ^ 2 * pmfCoincidenceProb pSpec +
        pFalse ^ 2 * pmfCoincidenceProb pNonSpec +
        2 * pTrue * pFalse * pmfCrossCoincidenceProb pSpec pNonSpec := by
  have := Fintype.ofFinite α
  rw [pmfCoincidenceProb_fintype, pmfCoincidenceProb_fintype, pmfCoincidenceProb_fintype,
    pmfCrossCoincidenceProb_fintype]
  have hterm : ∀ x : α,
      (pObs x).toReal ^ 2 =
        pTrue ^ 2 * (pSpec x).toReal ^ 2 +
          pFalse ^ 2 * (pNonSpec x).toReal ^ 2 +
          2 * pTrue * pFalse * ((pSpec x).toReal * (pNonSpec x).toReal) := by
    intro x
    rw [hmix x]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Two-component coincidence probability expansion parameterized by true-positive fraction
`pTrue` and false-positive fraction `1 - pTrue` (Appendix D.2, Eq. D15). -/
theorem falsePositiveCoincidenceProb_eq_one_sub [Finite α]
    (pObs pSpec pNonSpec : PMF α) (pTrue : ℝ)
    (hmix : ∀ x, (pObs x).toReal =
      pTrue * (pSpec x).toReal + (1 - pTrue) * (pNonSpec x).toReal) :
    pmfCoincidenceProb pObs =
      pTrue ^ 2 * pmfCoincidenceProb pSpec +
        (1 - pTrue) ^ 2 * pmfCoincidenceProb pNonSpec +
        2 * pTrue * (1 - pTrue) * pmfCrossCoincidenceProb pSpec pNonSpec :=
  falsePositiveCoincidenceProb_eq pObs pSpec pNonSpec pTrue (1 - pTrue) hmix

/-- Idealized false-positive local relevancy scaling law
$i_2(X, \tilde{\pi}) = i_2(X, \pi) + 2 \log_2 P(\pi)$ under
$p_C[P(X \mid \tilde{\pi})] = P(\pi)^2 p_C[P(X \mid \pi)]$ (Appendix D.2, Eq. D17). -/
theorem falsePositive_localRelevancy [Finite α]
    (pObs pSpec pBg : PMF α) (pTrue : ℝ) (hpTrue : 0 < pTrue)
    (hscale : pmfCoincidenceProb pObs = pTrue ^ 2 * pmfCoincidenceProb pSpec) :
    localRelevancy pObs pBg = localRelevancy pSpec pBg + 2 * Real.logb 2 pTrue := by
  rw [localRelevancy_def, localRelevancy_def, hscale,
    logb_two_div_scale (sq_pos_of_pos hpTrue)
      (pmfCoincidenceProb_pos pSpec) (pmfCoincidenceProb_pos pBg),
    Real.logb_pow]
  norm_num

/-- Whenever the true-positive fraction satisfies $0 < P(\pi) < 1$, false positives strictly
reduce observed single-feature local relevancy (Appendix D.2). -/
theorem falsePositive_localRelevancy_lt [Finite α]
    (pObs pSpec pBg : PMF α) (pTrue : ℝ) (hp0 : 0 < pTrue) (hp1 : pTrue < 1)
    (hscale : pmfCoincidenceProb pObs = pTrue ^ 2 * pmfCoincidenceProb pSpec) :
    localRelevancy pObs pBg < localRelevancy pSpec pBg := by
  have hlog : Real.logb 2 pTrue < 0 := Real.logb_neg (by norm_num) hp0 hp1
  rw [falsePositive_localRelevancy pObs pSpec pBg pTrue hp0 hscale]
  linarith

/-- Idealized false-positive local interaction information scaling law
$i_{2,\mathrm{int}}(X, Y \mid \tilde{\pi}) = i_{2,\mathrm{int}}(X, Y \mid \pi) - 2 \log_2 P(\pi)$
(Appendix D.2, Eqs. D18–D19). -/
theorem falsePositive_localInteractionInfo [Finite α] [Finite β]
    (pXYObs pXYSpec pXYBg : PMF (α × β)) (pXObs pXSpec pXBg : PMF α) (pYObs pYSpec pYBg : PMF β)
    (pTrue : ℝ) (hpTrue : 0 < pTrue)
    (hscaleXY : pmfCoincidenceProb pXYObs = pTrue ^ 2 * pmfCoincidenceProb pXYSpec)
    (hscaleX : pmfCoincidenceProb pXObs = pTrue ^ 2 * pmfCoincidenceProb pXSpec)
    (hscaleY : pmfCoincidenceProb pYObs = pTrue ^ 2 * pmfCoincidenceProb pYSpec) :
    localInteractionInfo pXYObs pXObs pYObs pXYBg pXBg pYBg =
      localInteractionInfo pXYSpec pXSpec pYSpec pXYBg pXBg pYBg - 2 * Real.logb 2 pTrue := by
  rw [localInteractionInfo_def, localInteractionInfo_def,
    falsePositive_localRelevancy pXYObs pXYSpec pXYBg pTrue hpTrue hscaleXY,
    falsePositive_localRelevancy pXObs pXSpec pXBg pTrue hpTrue hscaleX,
    falsePositive_localRelevancy pYObs pYSpec pYBg pTrue hpTrue hscaleY]
  ring

/-- Whenever the true-positive fraction satisfies $0 < P(\pi) < 1$, false positives strictly
inflate observed local interaction information (Appendix D.2). -/
theorem falsePositive_localInteractionInfo_gt [Finite α] [Finite β]
    (pXYObs pXYSpec pXYBg : PMF (α × β)) (pXObs pXSpec pXBg : PMF α) (pYObs pYSpec pYBg : PMF β)
    (pTrue : ℝ) (hp0 : 0 < pTrue) (hp1 : pTrue < 1)
    (hscaleXY : pmfCoincidenceProb pXYObs = pTrue ^ 2 * pmfCoincidenceProb pXYSpec)
    (hscaleX : pmfCoincidenceProb pXObs = pTrue ^ 2 * pmfCoincidenceProb pXSpec)
    (hscaleY : pmfCoincidenceProb pYObs = pTrue ^ 2 * pmfCoincidenceProb pYSpec) :
    localInteractionInfo pXYSpec pXSpec pYSpec pXYBg pXBg pYBg <
      localInteractionInfo pXYObs pXObs pYObs pXYBg pXBg pYBg := by
  have hlog : Real.logb 2 pTrue < 0 := Real.logb_neg (by norm_num) hp0 hp1
  rw [falsePositive_localInteractionInfo pXYObs pXYSpec pXYBg pXObs pXSpec pXBg pYObs pYSpec pYBg
    pTrue hp0 hscaleXY hscaleX hscaleY]
  linarith

/-- Slope `$+1$` linear relation between observed single-feature relevancies
$i_2(X, \tilde{\pi})$ and $i_2(Y, \tilde{\pi})$ across varying true-positive fraction $P(\pi)$
(Appendix D.2). -/
theorem falsePositive_featureRelevancy_linear [Finite α] [Finite β]
    (pXObs pXSpec pXBg : PMF α) (pYObs pYSpec pYBg : PMF β)
    (pTrue : ℝ) (hpTrue : 0 < pTrue)
    (hscaleX : pmfCoincidenceProb pXObs = pTrue ^ 2 * pmfCoincidenceProb pXSpec)
    (hscaleY : pmfCoincidenceProb pYObs = pTrue ^ 2 * pmfCoincidenceProb pYSpec) :
    localRelevancy pXObs pXBg =
      localRelevancy pYObs pYBg + localRelevancy pXSpec pXBg - localRelevancy pYSpec pYBg := by
  rw [falsePositive_localRelevancy pXObs pXSpec pXBg pTrue hpTrue hscaleX,
    falsePositive_localRelevancy pYObs pYSpec pYBg pTrue hpTrue hscaleY]
  ring

/-- Slope `$-1$` linear relation between observed local interaction information
$i_{2,\mathrm{int}}(X, Y \mid \tilde{\pi})$ and observed single-feature relevancy
$i_2(X, \tilde{\pi})$ across varying true-positive fraction $P(\pi)$ (Appendix D.2). -/
theorem falsePositive_interaction_left_linear [Finite α] [Finite β]
    (pXYObs pXYSpec pXYBg : PMF (α × β)) (pXObs pXSpec pXBg : PMF α) (pYObs pYSpec pYBg : PMF β)
    (pTrue : ℝ) (hpTrue : 0 < pTrue)
    (hscaleXY : pmfCoincidenceProb pXYObs = pTrue ^ 2 * pmfCoincidenceProb pXYSpec)
    (hscaleX : pmfCoincidenceProb pXObs = pTrue ^ 2 * pmfCoincidenceProb pXSpec)
    (hscaleY : pmfCoincidenceProb pYObs = pTrue ^ 2 * pmfCoincidenceProb pYSpec) :
    localInteractionInfo pXYObs pXObs pYObs pXYBg pXBg pYBg =
      -localRelevancy pXObs pXBg + localRelevancy pXSpec pXBg +
        localInteractionInfo pXYSpec pXSpec pYSpec pXYBg pXBg pYBg := by
  rw [falsePositive_localInteractionInfo pXYObs pXYSpec pXYBg pXObs pXSpec pXBg pYObs pYSpec pYBg
      pTrue hpTrue hscaleXY hscaleX hscaleY,
    falsePositive_localRelevancy pXObs pXSpec pXBg pTrue hpTrue hscaleX]
  ring

/-- Slope `$-1$` linear relation between observed local interaction information
$i_{2,\mathrm{int}}(X, Y \mid \tilde{\pi})$ and observed single-feature relevancy
$i_2(Y, \tilde{\pi})$ across varying true-positive fraction $P(\pi)$ (Appendix D.2). -/
theorem falsePositive_interaction_right_linear [Finite α] [Finite β]
    (pXYObs pXYSpec pXYBg : PMF (α × β)) (pXObs pXSpec pXBg : PMF α) (pYObs pYSpec pYBg : PMF β)
    (pTrue : ℝ) (hpTrue : 0 < pTrue)
    (hscaleXY : pmfCoincidenceProb pXYObs = pTrue ^ 2 * pmfCoincidenceProb pXYSpec)
    (hscaleX : pmfCoincidenceProb pXObs = pTrue ^ 2 * pmfCoincidenceProb pXSpec)
    (hscaleY : pmfCoincidenceProb pYObs = pTrue ^ 2 * pmfCoincidenceProb pYSpec) :
    localInteractionInfo pXYObs pXObs pYObs pXYBg pXBg pYBg =
      -localRelevancy pYObs pYBg + localRelevancy pYSpec pYBg +
        localInteractionInfo pXYSpec pXSpec pYSpec pXYBg pXBg pYBg := by
  rw [falsePositive_localInteractionInfo pXYObs pXYSpec pXYBg pXObs pXSpec pXBg pYObs pYSpec pYBg
      pTrue hpTrue hscaleXY hscaleX hscaleY,
    falsePositive_localRelevancy pYObs pYSpec pYBg pTrue hpTrue hscaleY]
  ring

end FalsePositives

end Papers.arxiv_2404_12565
