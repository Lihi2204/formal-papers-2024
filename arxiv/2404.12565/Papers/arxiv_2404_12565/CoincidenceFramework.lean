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
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Coincidence Information-Theoretic Framework for Sequence Features

Formalizes Section 1 and Appendices A–B of Henderson, Nagano, Milighetti, and Tiffeau-Mayer,
*Limits on Inferring T-cell Specificity from Partial Information* (`arXiv:2404.12565v1`),
including discrete feature pushforwards `P.map X`, Simpson's effective diversity
$D(X) = 1 / p_C[P(X)]$, general order-$\alpha$ Rényi entropy and Jizba–Arimitsu conditional
Rényi entropy, specialization at $\alpha = 2$ to coincidence entropy, conditional coincidence
entropy, coincidence mutual information (relevancy), conditional mutual information, and
interaction information (redundancy and synergy identities).

## Main declarations

- `Papers.arxiv_2404_12565.featureCoincidenceProb`,
  `Papers.arxiv_2404_12565.effectiveSpeciesCount`.
- `Papers.arxiv_2404_12565.renyiEntropyBits`,
  `Papers.arxiv_2404_12565.renyiEscortWeight`,
  `Papers.arxiv_2404_12565.condRenyiEntropyBits`,
  `Papers.arxiv_2404_12565.condRenyiEntropyBits_two_eq`.
- `Papers.arxiv_2404_12565.featureCoincidenceEntropy`,
  `Papers.arxiv_2404_12565.featureCondCoincidenceEntropy`,
  `Papers.arxiv_2404_12565.featureRelevancy`,
  `Papers.arxiv_2404_12565.featureCondMutualInfo`,
  `Papers.arxiv_2404_12565.featureInteractionInfo`.
- `Papers.arxiv_2404_12565.featureInteractionInfo_eq_cond_sub_left`,
  `Papers.arxiv_2404_12565.featureInteractionInfo_eq_cond_sub_right`,
  `Papers.arxiv_2404_12565.featureInteractionInfo_eq_cond_xy_sub_xy`,
  `Papers.arxiv_2404_12565.featureInteractionInfo_of_full_redundancy`.

## Source correspondence

In `main.tex` (`arXiv:2404.12565v1`):
- Section 1.1 (`main.tex:95-105`, Eq. 1): `featureCoincidenceProb`, `effectiveSpeciesCount`,
  `featureCoincidenceProb_mul_effectiveSpeciesCount`.
- Section 1.2 & Appendix A (`main.tex:106-126`, `main.tex:347-371`, Eqs. 3–4, A1–A4):
  `renyiEntropyBits`, `renyiEscortWeight`, `condRenyiEntropyBits`,
  `condRenyiEntropyBits_two_eq`, `featureCoincidenceEntropy`.
- Section 1.3 & Appendix A (`main.tex:127-155`, `main.tex:372-393`, Eqs. 5–8, A5–A9):
  `featureCondCoincidenceProb`, `featureCondCoincidenceEntropy`, `featureRelevancy`,
  `featureRelevancy_eq_sub_cond_entropy`, `featureRelevancy_symm`,
  `featureCoincidenceEntropy_chain`, `featureCondCoincidenceProb_bayes`.
- Section 1.4 & Appendix B (`main.tex:156-172`, `main.tex:394-415`, Eqs. 9–10, B1–B5):
  `featureCondMutualInfo`, `featureInteractionInfo`,
  `featureInteractionInfo_eq_cond_sub_left`, `featureInteractionInfo_eq_cond_sub_right`,
  `featureInteractionInfo_eq_cond_xy_sub_xy`, `featureCondMutualInfo_eq_add_interaction`,
  `featureInteractionInfo_of_full_redundancy`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory

namespace Papers.arxiv_2404_12565

section GeneralRenyi

variable {X Y : Type*}

/-- Rényi entropy of order $\alpha \neq 1$ in bits,
$H_\alpha[P(X)] = \frac{1}{1 - \alpha} \log_2 \sum_x P(x)^\alpha$ (Eq. 3). -/
def renyiEntropyBits (α : ℝ) (p : PMF X) : ℝ :=
  (1 / (1 - α)) * Real.logb 2 (∑' x, (p x).toReal ^ α)

/-- Definitional unfolding of `renyiEntropyBits α p`. -/
lemma renyiEntropyBits_def (α : ℝ) (p : PMF X) :
    renyiEntropyBits α p = (1 / (1 - α)) * Real.logb 2 (∑' x, (p x).toReal ^ α) := rfl

/-- At order $\alpha = 2$, `renyiEntropyBits 2 p` coincides with `pmfCoincidenceEntropy p`
(Eq. 4). -/
theorem renyiEntropyBits_two_eq (p : PMF X) :
    renyiEntropyBits 2 p = pmfCoincidenceEntropy p := by
  rw [renyiEntropyBits_def, pmfCoincidenceEntropy_def, pmfCoincidenceProb_def]
  have hsum : (∑' x, (p x).toReal ^ (2 : ℝ)) = ∑' x, (p x).toReal ^ (2 : ℕ) :=
    tsum_congr fun x ↦ Real.rpow_two (p x).toReal
  rw [hsum]
  norm_num

/-- Generalized Rényi escort weighting factor
$\rho_\alpha(y) = P(y)^\alpha / \sum_{y'} P(y')^\alpha$ (Eq. A2). -/
def renyiEscortWeight (α : ℝ) (p : PMF Y) (y : Y) : ℝ :=
  (p y).toReal ^ α / ∑' y', (p y').toReal ^ α

/-- Definitional unfolding of `renyiEscortWeight α p y`. -/
lemma renyiEscortWeight_def (α : ℝ) (p : PMF Y) (y : Y) :
    renyiEscortWeight α p y = (p y).toReal ^ α / ∑' y', (p y').toReal ^ α := rfl

/-- At order $\alpha = 2$, `renyiEscortWeight 2 p y` equals `renyiTwoWeight p y` (Eq. 7). -/
theorem renyiEscortWeight_two_eq (p : PMF Y) (y : Y) :
    renyiEscortWeight 2 p y = renyiTwoWeight p y := by
  rw [renyiEscortWeight_def, renyiTwoWeight_def, pmfCoincidenceProb_def, Real.rpow_two]
  have hsum : (∑' y', (p y').toReal ^ (2 : ℝ)) = ∑' y', (p y').toReal ^ (2 : ℕ) :=
    tsum_congr fun y' ↦ Real.rpow_two (p y').toReal
  rw [hsum]

/-- Jizba–Arimitsu / Ilić–Stanković conditional Rényi entropy of order $\alpha \neq 1$ in bits
with exponential link $f(x) = 2^{(1 - \alpha)x}$ (Eqs. A1–A3, A5). -/
def condRenyiEntropyBits (α : ℝ) (pY : PMF Y) (pXgY : Y → PMF X) : ℝ :=
  (1 / (1 - α)) *
    Real.logb 2 (∑' y, renyiEscortWeight α pY y * (2 : ℝ) ^ ((1 - α) * renyiEntropyBits α (pXgY y)))

/-- Definitional unfolding of `condRenyiEntropyBits α pY pXgY`. -/
lemma condRenyiEntropyBits_def (α : ℝ) (pY : PMF Y) (pXgY : Y → PMF X) :
    condRenyiEntropyBits α pY pXgY =
      (1 / (1 - α)) *
        Real.logb 2
          (∑' y, renyiEscortWeight α pY y * (2 : ℝ) ^ ((1 - α) * renyiEntropyBits α (pXgY y))) :=
  rfl

/-- Specialization of `condRenyiEntropyBits` at $\alpha = 2$ recovers
`pmfCondCoincidenceEntropy pY pXgY` (Eqs. A5–A7). -/
theorem condRenyiEntropyBits_two_eq [Finite X] (pY : PMF Y) (pXgY : Y → PMF X) :
    condRenyiEntropyBits 2 pY pXgY = pmfCondCoincidenceEntropy pY pXgY := by
  rw [condRenyiEntropyBits_def, pmfCondCoincidenceEntropy_def, pmfCondCoincidenceProb_def]
  have hterm : ∀ y : Y,
      renyiEscortWeight 2 pY y * (2 : ℝ) ^ ((1 - (2 : ℝ)) * renyiEntropyBits 2 (pXgY y)) =
      renyiTwoWeight pY y * pmfCoincidenceProb (pXgY y) := by
    intro y
    rw [renyiEscortWeight_two_eq, renyiEntropyBits_two_eq, pmfCoincidenceEntropy_def]
    have hexp : (1 - (2 : ℝ)) * (-Real.logb 2 (pmfCoincidenceProb (pXgY y))) =
        Real.logb 2 (pmfCoincidenceProb (pXgY y)) := by ring
    rw [hexp, Real.rpow_logb (by norm_num) (by norm_num) (pmfCoincidenceProb_pos (pXgY y))]
  simp_rw [hterm]
  norm_num

end GeneralRenyi

section FeatureInformation

variable {Ω α β γ : Type*}

/-- Coincidence probability $p_C[P(X)]$ of a discrete feature random variable
$X : \Omega \to \alpha$ under repertoire distribution $P : \mathrm{PMF}\ \Omega$ (Eq. 1). -/
def featureCoincidenceProb (P : PMF Ω) (X : Ω → α) : ℝ :=
  pmfCoincidenceProb (P.map X)

/-- Definitional unfolding of `featureCoincidenceProb P X`. -/
lemma featureCoincidenceProb_def (P : PMF Ω) (X : Ω → α) :
    featureCoincidenceProb P X = pmfCoincidenceProb (P.map X) := rfl

/-- Simpson's effective number of distinct feature categories $D(X) = 1 / p_C[P(X)]$
(Section 1.1). -/
def effectiveSpeciesCount (P : PMF Ω) (X : Ω → α) : ℝ :=
  1 / featureCoincidenceProb P X

/-- Definitional unfolding of `effectiveSpeciesCount P X`. -/
lemma effectiveSpeciesCount_def (P : PMF Ω) (X : Ω → α) :
    effectiveSpeciesCount P X = 1 / featureCoincidenceProb P X := rfl

/-- Product identity $p_C[P(X)] \cdot D(X) = 1$ on finite feature spaces. -/
theorem featureCoincidenceProb_mul_effectiveSpeciesCount [Finite α] (P : PMF Ω) (X : Ω → α) :
    featureCoincidenceProb P X * effectiveSpeciesCount P X = 1 := by
  rw [effectiveSpeciesCount_def, featureCoincidenceProb_def]
  exact mul_one_div_cancel (pmfCoincidenceProb_pos (P.map X)).ne'

/-- Coincidence entropy $H_2[P(X)] = -\log_2 p_C[P(X)]$ of a feature $X$ (Eq. 4). -/
def featureCoincidenceEntropy (P : PMF Ω) (X : Ω → α) : ℝ :=
  pmfCoincidenceEntropy (P.map X)

/-- Definitional unfolding of `featureCoincidenceEntropy P X`. -/
lemma featureCoincidenceEntropy_def (P : PMF Ω) (X : Ω → α) :
    featureCoincidenceEntropy P X = pmfCoincidenceEntropy (P.map X) := rfl

/-- Conditional coincidence probability $p_C[P(X \mid Y)]$ given a conditional kernel
`pXgY : β → PMF α` (Eq. 6). -/
def featureCondCoincidenceProb (P : PMF Ω) (Y : Ω → β) (pXgY : β → PMF α) : ℝ :=
  pmfCondCoincidenceProb (P.map Y) pXgY

/-- Definitional unfolding of `featureCondCoincidenceProb P Y pXgY`. -/
lemma featureCondCoincidenceProb_def (P : PMF Ω) (Y : Ω → β) (pXgY : β → PMF α) :
    featureCondCoincidenceProb P Y pXgY = pmfCondCoincidenceProb (P.map Y) pXgY := rfl

/-- Conditional coincidence entropy $H_2[P(X \mid Y)] = -\log_2 p_C[P(X \mid Y)]$ (Eq. 5). -/
def featureCondCoincidenceEntropy (P : PMF Ω) (Y : Ω → β) (pXgY : β → PMF α) : ℝ :=
  pmfCondCoincidenceEntropy (P.map Y) pXgY

/-- Definitional unfolding of `featureCondCoincidenceEntropy P Y pXgY`. -/
lemma featureCondCoincidenceEntropy_def (P : PMF Ω) (Y : Ω → β) (pXgY : β → PMF α) :
    featureCondCoincidenceEntropy P Y pXgY = pmfCondCoincidenceEntropy (P.map Y) pXgY := rfl

/-- Additive chain rule for joint feature coincidence entropy
$H_2[P(X, Y)] = H_2[P(Y)] + H_2[P(X \mid Y)]$ (Section 1.3 & Eq. A4). -/
theorem featureCoincidenceEntropy_chain [Finite α] [Finite β] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (pXgY : β → PMF α)
    (hcond : ∀ x y,
      ((P.map (fun ω ↦ (X ω, Y ω))) (x, y)).toReal =
        ((P.map Y) y).toReal * (pXgY y x).toReal) :
    featureCoincidenceEntropy P (fun ω ↦ (X ω, Y ω)) =
      featureCoincidenceEntropy P Y + featureCondCoincidenceEntropy P Y pXgY := by
  have hfst : (P.map (fun ω ↦ (X ω, Y ω))).map Prod.snd = P.map Y := by
    rw [PMF.map_comp]; rfl
  rw [featureCoincidenceEntropy_def, featureCoincidenceEntropy_def,
    featureCondCoincidenceEntropy_def, ← hfst]
  exact pmfCoincidenceEntropy_eq_add_cond (P.map (fun ω ↦ (X ω, Y ω))) pXgY fun x y ↦ by
    rw [hfst]; exact hcond x y

/-- Bayes' theorem for conditional feature coincidence probabilities
$p_C[P(X \mid Y)] = p_C[P(Y \mid X)] p_C[P(X)] / p_C[P(Y)]$ (Eq. A9). -/
theorem featureCondCoincidenceProb_bayes [Finite α] [Finite β] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (pXgY : β → PMF α) (pYgX : α → PMF β)
    (hx : ∀ x y,
      ((P.map (fun ω ↦ (X ω, Y ω))) (x, y)).toReal =
        ((P.map Y) y).toReal * (pXgY y x).toReal)
    (hy : ∀ x y,
      ((P.map (fun ω ↦ (X ω, Y ω))) (x, y)).toReal =
        ((P.map X) x).toReal * (pYgX x y).toReal) :
    featureCondCoincidenceProb P Y pXgY =
      featureCondCoincidenceProb P X pYgX *
        featureCoincidenceProb P X / featureCoincidenceProb P Y := by
  have hfst : (P.map (fun ω ↦ (X ω, Y ω))).map Prod.fst = P.map X := by
    rw [PMF.map_comp]; rfl
  have hsnd : (P.map (fun ω ↦ (X ω, Y ω))).map Prod.snd = P.map Y := by
    rw [PMF.map_comp]; rfl
  rw [featureCondCoincidenceProb_def, featureCondCoincidenceProb_def,
    featureCoincidenceProb_def, featureCoincidenceProb_def, ← hfst, ← hsnd]
  exact pmfCondCoincidenceProb_bayes (P.map (fun ω ↦ (X ω, Y ω))) pXgY pYgX
    (fun x y ↦ by rw [hsnd]; exact hx x y)
    (fun x y ↦ by rw [hfst]; exact hy x y)

/-- Feature relevancy (coincidence mutual information) $I_2(X, Y)$ in bits (Eq. 8). -/
def featureRelevancy (P : PMF Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  pmfJointCoincidenceMutualInfo (P.map (fun ω ↦ (X ω, Y ω)))

/-- Definitional unfolding of `featureRelevancy P X Y`. -/
lemma featureRelevancy_def (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    featureRelevancy P X Y = pmfJointCoincidenceMutualInfo (P.map (fun ω ↦ (X ω, Y ω))) := rfl

/-- Feature relevancy expressed via conditional coincidence entropy
$I_2(X, Y) = H_2[P(X)] - H_2[P(X \mid Y)]$ (Eq. 8). -/
theorem featureRelevancy_eq_sub_cond_entropy [Finite α] [Finite β] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (pXgY : β → PMF α)
    (hcond : ∀ x y,
      ((P.map (fun ω ↦ (X ω, Y ω))) (x, y)).toReal =
        ((P.map Y) y).toReal * (pXgY y x).toReal) :
    featureRelevancy P X Y =
      featureCoincidenceEntropy P X - featureCondCoincidenceEntropy P Y pXgY := by
  have hfst : (P.map (fun ω ↦ (X ω, Y ω))).map Prod.fst = P.map X := by
    rw [PMF.map_comp]; rfl
  have hsnd : (P.map (fun ω ↦ (X ω, Y ω))).map Prod.snd = P.map Y := by
    rw [PMF.map_comp]; rfl
  rw [featureRelevancy_def, featureCoincidenceEntropy_def, featureCondCoincidenceEntropy_def,
    ← hfst, ← hsnd,
    ← pmfCoincidenceMutualInfo_eq_joint _ pXgY (fun x y ↦ by rw [hsnd]; exact hcond x y)]
  exact pmfCoincidenceMutualInfo_eq_sub_entropy _ _ pXgY

/-- Symmetry of coincidence mutual information: $I_2(Y, X) = I_2(X, Y)$ (Section 1.3). -/
theorem featureRelevancy_symm (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    featureRelevancy P Y X = featureRelevancy P X Y := by
  have hswap : P.map (fun ω ↦ (Y ω, X ω)) = (P.map (fun ω ↦ (X ω, Y ω))).map Prod.swap := by
    rw [PMF.map_comp]; rfl
  rw [featureRelevancy_def, featureRelevancy_def, hswap]
  exact pmfJointCoincidenceMutualInfo_swap _

/-- Conditional coincidence mutual information $I_2(X, \Pi \mid Y)$ in bits (Eq. 9). -/
def featureCondMutualInfo (P : PMF Ω) (X : Ω → α) (Pi : Ω → γ) (Y : Ω → β) : ℝ :=
  pmfCondCoincidenceMutualInfo (P.map (fun ω ↦ (X ω, Pi ω, Y ω)))

/-- Definitional unfolding of `featureCondMutualInfo P X Pi Y`. -/
lemma featureCondMutualInfo_def (P : PMF Ω) (X : Ω → α) (Pi : Ω → γ) (Y : Ω → β) :
    featureCondMutualInfo P X Pi Y =
      pmfCondCoincidenceMutualInfo (P.map (fun ω ↦ (X ω, Pi ω, Y ω))) := rfl

/-- Coincidence interaction information $I_{2,\mathrm{int}}(X, Y \mid \Pi)$ in bits (Eq. 10). -/
def featureInteractionInfo (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Pi : Ω → γ) : ℝ :=
  pmfCoincidenceInteractionInfo (P.map (fun ω ↦ (X ω, Y ω, Pi ω)))

/-- Definitional unfolding of `featureInteractionInfo P X Y Pi`. -/
lemma featureInteractionInfo_def (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Pi : Ω → γ) :
    featureInteractionInfo P X Y Pi =
      pmfCoincidenceInteractionInfo (P.map (fun ω ↦ (X ω, Y ω, Pi ω))) := rfl

/-- Interaction information expressed via conditional mutual information given $Y$:
$I_{2,\mathrm{int}}(X, Y \mid \Pi) = I_2(X, \Pi \mid Y) - I_2(X, \Pi)$ (Eq. B1). -/
theorem featureInteractionInfo_eq_cond_sub_left [Finite α] [Finite β] [Finite γ]
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Pi : Ω → γ) :
    featureInteractionInfo P X Y Pi =
      featureCondMutualInfo P X Pi Y - featureRelevancy P X Pi := by
  rw [featureInteractionInfo_def, featureCondMutualInfo_def, featureRelevancy_def,
    pmfCoincidenceInteractionInfo_eq_cond_sub_left]
  simp only [PMF.map_comp, Function.comp_def]

/-- Interaction information expressed via conditional mutual information given $X$:
$I_{2,\mathrm{int}}(X, Y \mid \Pi) = I_2(Y, \Pi \mid X) - I_2(Y, \Pi)$ (Eq. B2). -/
theorem featureInteractionInfo_eq_cond_sub_right [Finite α] [Finite β] [Finite γ]
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Pi : Ω → γ) :
    featureInteractionInfo P X Y Pi =
      featureCondMutualInfo P Y Pi X - featureRelevancy P Y Pi := by
  rw [featureInteractionInfo_def, featureCondMutualInfo_def, featureRelevancy_def,
    pmfCoincidenceInteractionInfo_eq_cond_sub_right]
  simp only [PMF.map_comp, Function.comp_def]

/-- Interaction information expressed as change in mutual information between $X$ and $Y$
when conditioned on $\Pi$:
$I_{2,\mathrm{int}}(X, Y \mid \Pi) = I_2(X, Y \mid \Pi) - I_2(X, Y)$ (Eq. B3). -/
theorem featureInteractionInfo_eq_cond_xy_sub_xy [Finite α] [Finite β] [Finite γ]
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Pi : Ω → γ) :
    featureInteractionInfo P X Y Pi =
      featureCondMutualInfo P X Y Pi - featureRelevancy P X Y := by
  rw [featureInteractionInfo_def, featureCondMutualInfo_def, featureRelevancy_def,
    pmfCoincidenceInteractionInfo_eq_cond_xy_sub_xy]
  simp only [PMF.map_comp, Function.comp_def]

/-- Additive decomposition of conditional mutual information
$I_2(X, \Pi \mid Y) = I_2(X, \Pi) + I_{2,\mathrm{int}}(X, Y \mid \Pi)$ (Eq. B5). -/
theorem featureCondMutualInfo_eq_add_interaction [Finite α] [Finite β] [Finite γ]
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Pi : Ω → γ) :
    featureCondMutualInfo P X Pi Y =
      featureRelevancy P X Pi + featureInteractionInfo P X Y Pi := by
  rw [featureInteractionInfo_eq_cond_sub_left]
  ring

/-- When $X$ is fully redundant in the context of $Y$ ($I_2(X, \Pi \mid Y) = 0$),
interaction information equals $-I_2(X, \Pi)$ (Appendix B). -/
theorem featureInteractionInfo_of_full_redundancy [Finite α] [Finite β] [Finite γ]
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Pi : Ω → γ)
    (hred : featureCondMutualInfo P X Pi Y = 0) :
    featureInteractionInfo P X Y Pi = -featureRelevancy P X Pi := by
  rw [featureInteractionInfo_eq_cond_sub_left, hred, zero_sub]

end FeatureInformation

end Papers.arxiv_2404_12565
