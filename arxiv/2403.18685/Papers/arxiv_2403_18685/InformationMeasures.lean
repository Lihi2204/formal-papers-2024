module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Sosa-Cabrera, "Representatividad
   Muestral en la Incertidumbre Sim\'etrica Multivariada para la Selecci\'on de Atributos",
   arXiv:2403.18685 (v1), https://arxiv.org/abs/2403.18685v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Information Measures, Chain Rules, and Multivariate Symmetrical Uncertainty

Formalization of Chapter 2, Section 2.1 of Gustavo Sosa-Cabrera (`arXiv:2403.18685v1`), developing
base-$b$ and base-$2$ discrete Shannon entropy, joint and conditional entropy, chain rules,
information gain (mutual information), conditional information gain, variation of information,
symmetrical uncertainty ($SU$), total correlation (multi-information), and multivariate symmetrical
uncertainty ($MSU$) with sharp $[0, 1]$ range bounds, equality characterizations, and invariance
under measurable bijections and non-degenerate affine rescalings.

## Main declarations

- `Papers.arxiv_2403_18685.entropyBase`, `Papers.arxiv_2403_18685.entropyBits`,
  `Papers.arxiv_2403_18685.jointEntropyBits`, `Papers.arxiv_2403_18685.condEntropyBits`:
  base-$b$ and base-$2$ Shannon, joint, and conditional entropies of discrete random variables.
- `Papers.arxiv_2403_18685.entropyBits_nonneg`,
  `Papers.arxiv_2403_18685.entropyBase_change_of_base`,
  `Papers.arxiv_2403_18685.condEntropyBits_le_entropyBits`,
  `Papers.arxiv_2403_18685.condEntropyBits_eq_entropyBits_iff_indepFun`,
  `Papers.arxiv_2403_18685.entropyBits_pi_le_sum`,
  `Papers.arxiv_2403_18685.entropyBits_pi_eq_sum_iff_iIndepFun`,
  `Papers.arxiv_2403_18685.entropyBits_le_logb_card`,
  `Papers.arxiv_2403_18685.entropyBits_eq_logb_card_iff`: five fundamental entropy properties.
- `Papers.arxiv_2403_18685.jointEntropyBits_eq_add_condEntropyBits`,
  `Papers.arxiv_2403_18685.condEntropyBits_prod_left`,
  `Papers.arxiv_2403_18685.entropyBits_pi_fin`: binary, conditional, and $n$-variable chain rules.
- `Papers.arxiv_2403_18685.infoGainBits`, `Papers.arxiv_2403_18685.condInfoGainBits`,
  `Papers.arxiv_2403_18685.infoGainBits_pi_fin_chain_rule`,
  `Papers.arxiv_2403_18685.not_infoGainBits_eq_zero_iff_eq`,
  `Papers.arxiv_2403_18685.infoGainBits_eq_zero_iff_indepFun`,
  `Papers.arxiv_2403_18685.variationOfInfoBits`,
  `Papers.arxiv_2403_18685.variationOfInfoBits_triangle`: information gain, its $n$-variable
  chain rule, counterexample to indiscernibility of $IG$, and variation-of-information repair.
- `Papers.arxiv_2403_18685.symUncertainty`, `Papers.arxiv_2403_18685.totalCorrelationBits`,
  `Papers.arxiv_2403_18685.multivariateSymUncertainty`,
  `Papers.arxiv_2403_18685.multivariateSymUncertainty_mem_Icc`,
  `Papers.arxiv_2403_18685.multivariateSymUncertainty_comp_equiv`,
  `Papers.arxiv_2403_18685.multivariateSymUncertainty_affine_invariance`: $SU$, total
  correlation, and $MSU$ with $[0, 1]$ bounds, extreme-value characterizations, and scale-shift
  invariance.

## Source correspondence

In `Capitulo02.tex` (`arXiv:2403.18685v1`, lines 55–202):
- Lines 59–64 (Definition 1): `entropyBase`, `entropyBits`, `entropyBits_eq_neg_sum`,
  `entropyBits_eq_neg_sum_preimage`.
- Lines 67–84 (Definitions 2–3): `jointEntropyBits`, `jointEntropyBits_comm`,
  `jointEntropyBits_eq_neg_sum`, `condEntropyBits`, `condEntropyBits_eq_neg_sum`.
- Lines 86–93 (Entropy properties 1–5): `entropyBits_nonneg`, `entropyBase_change_of_base`,
  `condEntropyBits_le_entropyBits`, `condEntropyBits_eq_entropyBits_iff_indepFun`,
  `entropyBits_pi_le_sum`, `entropyBits_pi_eq_sum_iff_iIndepFun`, `entropyBits_le_logb_card`,
  `entropyBits_eq_logb_card_iff`.
- Lines 95–109 (, Corollary 2.2, Theorem 2.3):
  `jointEntropyBits_eq_add_condEntropyBits`, `jointEntropyBits_eq_add_condEntropyBits_right`,
  `condEntropyBits_prod_left`, `entropyBits_pi_fin`.
- Lines 111–157 (Definition 4, IG properties 1–6, Theorem 2.4, semi-metric remark):
  `infoGainBits`, `condInfoGainBits`, `infoGainBits_nonneg`,
  `infoGainBits_eq_sub_condEntropyBits_swap`, `infoGainBits_eq_add_sub_jointEntropyBits`,
  `infoGainBits_comm`, `infoGainBits_self`, `infoGainBits_eq_zero_of_indepFun`,
  `infoGainBits_eq_entropyBits_of_condEntropyBits_eq_zero`, `infoGainBits_pi_fin_chain_rule`,
  `not_infoGainBits_eq_zero_iff_eq`, `infoGainBits_eq_zero_iff_indepFun`, `variationOfInfoBits`,
  `variationOfInfoBits_triangle`.
- Lines 161–169 (Definition 5): `symUncertainty`, `symUncertainty_mem_Icc`,
  `symUncertainty_eq_zero_iff_indepFun`, `symUncertainty_eq_one_iff`, `symUncertainty_comp_equiv`.
- Lines 172–184 (, Definition 6): `totalCorrelationBits`,
  `entropyBits_pi_eq_neg_sum`, `totalCorrelationBits_eq_multiInfo_div_log_two`,
  `totalCorrelationBits_nonneg`, `totalCorrelationBits_eq_zero_iff_iIndepFun`.
- Lines 189–202 (Definition 7): `multivariateSymUncertainty`, `multivariateSymUncertainty_fin_two`,
  `multivariateSymUncertainty_mem_Icc`, `multivariateSymUncertainty_eq_zero_iff_iIndepFun`,
  `multivariateSymUncertainty_eq_one_iff`, `multivariateSymUncertainty_comp_equiv`,
  `symUncertainty_affine_invariance`, `multivariateSymUncertainty_affine_invariance`.

## Formalization Notes

- Statement discrepancy in `Capitulo02.tex` lines 152–157
  (`arXiv:2403.18685v1`): item 2 asserts that information gain satisfies identity of
  indiscernibles $IG(X; Y) = 0 \iff X = Y$ (citing Kraskov et al. 2003). Both implications fail on
  non-constant independent fair coins (`not_infoGainBits_eq_zero_iff_eq`): $IG(X; X) = H(X) > 0$
  for non-degenerate $X$, and $IG(X; Y) = 0$ for distinct independent $X, Y$. The sharp
  characterization of $IG(X; Y) = 0$ is statistical independence $X \perp Y$
  (`infoGainBits_eq_zero_iff_indepFun`), while the Kraskov et al. (2003) semi-metric is the
  variation of information $VI(X, Y) = H(X \mid Y) + H(Y \mid X) = H(X, Y) - IG(X; Y)$
  (`variationOfInfoBits`, `variationOfInfoBits_triangle`, `variationOfInfoBits_eq_zero_iff`).
-/

public section

namespace Papers.arxiv_2403_18685

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

section EntropyDefinitionsAndProperties

variable {Ω α β α' β' : Type*} [MeasurableSpace Ω]
  [Fintype α] [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
  [Fintype α'] [MeasurableSpace α'] [Fintype β'] [MeasurableSpace β']

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

private lemma log_two_ne_zero : Real.log 2 ≠ 0 := log_two_pos.ne'

/-- Discrete Shannon entropy $H_b(X) = H_e(X) / \ln b$ of a finite-valued random variable
$X : \Omega \to \alpha$ in logarithmic base $b$. -/
noncomputable def entropyBase (b : ℝ) (X : Ω → α) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal X P / Real.log b

/-- Definitional unfolding of `entropyBase`. -/
lemma entropyBase_def (b : ℝ) (X : Ω → α) (P : Measure Ω) :
    entropyBase b X P = shannonEntropyRVReal X P / Real.log b := (rfl)

/-- Discrete Shannon entropy $H(X) = -\sum_x P(X = x) \log_2 P(X = x)$ measured in bits. -/
noncomputable def entropyBits (X : Ω → α) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal X P / Real.log 2

/-- Definitional unfolding of `entropyBits`. -/
lemma entropyBits_def (X : Ω → α) (P : Measure Ω) :
    entropyBits X P = shannonEntropyRVReal X P / Real.log 2 := (rfl)

/-- Base-$2$ entropy `entropyBase 2 X P` coincides with `entropyBits X P`. -/
@[simp] theorem entropyBase_two (X : Ω → α) (P : Measure Ω) :
    entropyBase 2 X P = entropyBits X P := (rfl)

/-- `entropyBits X P` equals `entropyBase 2 X P`. -/
theorem entropyBits_eq_entropyBase_two (X : Ω → α) (P : Measure Ω) :
    entropyBits X P = entropyBase 2 X P := (rfl)

/-- Base-$b$ entropy of a constant random variable under a probability measure vanishes. -/
@[simp] theorem entropyBase_const [MeasurableSingletonClass α] (b : ℝ) (c : α) (P : Measure Ω)
    [IsProbabilityMeasure P] : entropyBase b (fun _ : Ω ↦ c) P = 0 := by
  simp [entropyBase_def]

/-- Shannon entropy in bits of a constant random variable under a probability measure vanishes. -/
@[simp] theorem entropyBits_const [MeasurableSingletonClass α] (c : α) (P : Measure Ω)
    [IsProbabilityMeasure P] : entropyBits (fun _ : Ω ↦ c) P = 0 := by
  simp [entropyBits_def]

/-- Shannon entropy in bits is invariant under post-composition by a measurable equivalence. -/
theorem entropyBits_comp_equiv [MeasurableSingletonClass β] (e : α ≃ᵐ β) {X : Ω → α}
    {P : Measure Ω} (hX : AEMeasurable X P) :
    entropyBits (e ∘ X) P = entropyBits X P := by
  rw [entropyBits_def, entropyBits_def, shannonEntropyRVReal_comp_equiv e hX]

/-- Pushforward-probability sum formula $H(X) = -\sum_{x \in \alpha} P_X(x) \log_2 P_X(x)$. -/
theorem entropyBits_eq_neg_sum (X : Ω → α) (P : Measure Ω) :
    entropyBits X P = -∑ x : α, (P.map X).real {x} * Real.logb 2 ((P.map X).real {x}) := by
  rw [entropyBits_def, shannonEntropyRVReal_def, shannonEntropyReal_def, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.negMulLog, Real.logb]; ring

/-- Event-probability sum formula $H(X) = -\sum_{x \in \alpha} P(X = x) \log_2 P(X = x)$ for an
a.e.-measurable random variable $X$. -/
theorem entropyBits_eq_neg_sum_preimage [MeasurableSingletonClass α] {X : Ω → α} {P : Measure Ω}
    (hX : AEMeasurable X P) :
    entropyBits X P = -∑ x : α, P.real (X ⁻¹' {x}) * Real.logb 2 (P.real (X ⁻¹' {x})) := by
  rw [entropyBits_eq_neg_sum]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hX (measurableSet_singleton x),
      ← Measure.real]

/-- Joint Shannon entropy $H(X, Y)$ in bits of two finite-valued random variables. -/
noncomputable def jointEntropyBits (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  entropyBits (fun ω ↦ (X ω, Y ω)) P

/-- Definitional unfolding of `jointEntropyBits`. -/
lemma jointEntropyBits_def (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    jointEntropyBits X Y P = entropyBits (fun ω ↦ (X ω, Y ω)) P := (rfl)

/-- Joint Shannon entropy is symmetric in its two random-variable arguments. -/
theorem jointEntropyBits_comm [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    jointEntropyBits X Y P = jointEntropyBits Y X P := by
  rw [jointEntropyBits_def, jointEntropyBits_def,
    show (fun ω ↦ (Y ω, X ω)) = ⇑MeasurableEquiv.prodComm ∘ fun ω ↦ (X ω, Y ω) from rfl]
  exact (entropyBits_comp_equiv MeasurableEquiv.prodComm (hX.prodMk hY)).symm

/-- Double-sum formula $H(X, Y) = -\sum_x \sum_y P(X = x, Y = y) \log_2 P(X = x, Y = y)$. -/
theorem jointEntropyBits_eq_neg_sum [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    jointEntropyBits X Y P = -∑ x : α, ∑ y : β,
      P.real {ω | X ω = x ∧ Y ω = y} * Real.logb 2 (P.real {ω | X ω = x ∧ Y ω = y}) := by
  rw [jointEntropyBits_def, entropyBits_eq_neg_sum_preimage (hX.prodMk hY), Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    have hset : (fun ω ↦ (X ω, Y ω)) ⁻¹' {(x, y)} = {ω | X ω = x ∧ Y ω = y} := by
      ext ω; simp
    rw [hset]

/-- Conditional Shannon entropy $H(X \mid Y)$ in bits of $X$ given $Y$. -/
noncomputable def condEntropyBits (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  condEntropyRVReal X Y P / Real.log 2

/-- Definitional unfolding of `condEntropyBits`. -/
lemma condEntropyBits_def (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    condEntropyBits X Y P = condEntropyRVReal X Y P / Real.log 2 := (rfl)

/-- Conditional Shannon entropy in bits is nonnegative under any probability measure. -/
theorem condEntropyBits_nonneg [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ condEntropyBits X Y P :=
  div_nonneg (condEntropyRVReal_nonneg X Y P) log_two_pos.le

/-- Conditional Shannon entropy of a constant given $Y$ vanishes. -/
@[simp] theorem condEntropyBits_const_left [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (c : α) {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) : condEntropyBits (fun _ : Ω ↦ c) Y P = 0 := by
  simp [condEntropyBits_def, hY]

/-- Conditioning $X$ on a constant random variable leaves its entropy in bits unchanged. -/
@[simp] theorem condEntropyBits_const_right [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} (c : β) {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) : condEntropyBits X (fun _ : Ω ↦ c) P = entropyBits X P := by
  simp [condEntropyBits_def, entropyBits_def, hX]

/-- Conditional Shannon entropy of a measurable function of $Y$ given $Y$ vanishes. -/
@[simp] theorem condEntropyBits_comp_self [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {g : β → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hg : Measurable g) (hY : AEMeasurable Y P) : condEntropyBits (g ∘ Y) Y P = 0 := by
  simp [condEntropyBits_def, hg, hY]

/-- Conditional Shannon entropy $H(X \mid X)$ of an a.e.-measurable variable given itself is $0$. -/
@[simp] theorem condEntropyBits_self [MeasurableSingletonClass α] {X : Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) : condEntropyBits X X P = 0 :=
  condEntropyBits_comp_self (g := id) measurable_id hX

/-- Conditional Shannon entropy in bits is invariant under measurable equivalences on the left. -/
theorem condEntropyBits_comp_equiv_left [MeasurableSingletonClass α'] [MeasurableSingletonClass β]
    (e : α ≃ᵐ α') {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condEntropyBits (e ∘ X) Y P = condEntropyBits X Y P := by
  rw [condEntropyBits_def, condEntropyBits_def, condEntropyRVReal_comp_equiv_left e hX hY]

/-- Conditional Shannon entropy in bits is invariant under measurable equivalences on the right. -/
theorem condEntropyBits_comp_equiv_right [MeasurableSingletonClass α] [MeasurableSingletonClass β']
    (e : β ≃ᵐ β') {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condEntropyBits X (e ∘ Y) P = condEntropyBits X Y P := by
  rw [condEntropyBits_def, condEntropyBits_def, condEntropyRVReal_comp_equiv_right e hX hY]

/-- Event-probability characterization of $H(X \mid Y) = 0$: on every positive-mass fiber of $Y$,
$X$ takes a deterministic value with full conditional mass. -/
theorem condEntropyBits_eq_zero_iff_measureReal [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condEntropyBits X Y P = 0 ↔ ∀ y : β, P.real (Y ⁻¹' {y}) ≠ 0 →
      ∃ x : α, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = P.real (Y ⁻¹' {y}) := by
  rw [condEntropyBits_def, div_eq_zero_iff, or_iff_left log_two_ne_zero,
    condEntropyRVReal_eq_zero_iff_measureReal hX hY]

/-- Posterior-probability sum formula
$H(X \mid Y) = -\sum_y P(Y = y) \sum_x P(X = x \mid Y = y) \log_2 P(X = x \mid Y = y)$
with $P(X = x \mid Y = y) = P(X = x, Y = y) / P(Y = y)$. -/
theorem condEntropyBits_eq_neg_sum [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condEntropyBits X Y P = -∑ y : β, P.real (Y ⁻¹' {y}) *
      ∑ x : α, (P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) / P.real (Y ⁻¹' {y})) *
        Real.logb 2 (P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) / P.real (Y ⁻¹' {y})) := by
  rw [condEntropyBits_def, condEntropyRVReal_def, condEntropyReal_def,
    Measure.snd_map_prodMk₀ hX hY, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hVy : (P.map Y).real {y} = P.real (Y ⁻¹' {y}) := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hY (measurableSet_singleton y),
      ← Measure.real]
  have hXY : ∀ x : α, (P.map fun ω ↦ (X ω, Y ω)).real {(x, y)} = P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) :=
    fun x ↦ by
      rw [Measure.real, Measure.map_apply_of_aemeasurable (hX.prodMk hY)
        (measurableSet_singleton (x, y)), ← Set.singleton_prod_singleton, Set.mk_preimage_prod,
        ← Measure.real]
  rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hVy, hXY x]
  by_cases hy : P.real (Y ⁻¹' {y}) = 0
  · have hxy0 : P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = 0 :=
      le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hy) measureReal_nonneg
    simp [hy, hxy0]
  · by_cases hxy : P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = 0
    · simp [hxy]
    · rw [Real.logb, Real.log_div hxy hy, Real.log_div hy hxy]
      field_simp [hy, log_two_ne_zero]; ring

/-- Nonnegativity of discrete Shannon entropy: $H(X) \ge 0$ under a probability measure. -/
theorem entropyBits_nonneg (X : Ω → α) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ entropyBits X P :=
  div_nonneg (shannonEntropyReal_nonneg (P.map X)) log_two_pos.le

/-- Logarithmic change-of-base identity $H_b(X) = (\log_b a)\, H_a(X)$ for valid bases
$a, b > 0$ with $a \ne 1$ and $b \ne 1$. -/
theorem entropyBase_change_of_base {a b : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hb : 0 < b)
    (hb1 : b ≠ 1) (X : Ω → α) (P : Measure Ω) :
    entropyBase b X P = Real.logb b a * entropyBase a X P := by
  have hlog_a : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha ha1
  have hlog_b : Real.log b ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hb hb1
  apply mul_right_cancel₀ hlog_b
  rw [entropyBase_def, entropyBase_def, Real.logb, div_mul_cancel₀ _ hlog_b]
  field_simp [hlog_a, hlog_b]

/-- Conditioning cannot increase entropy: $H(X \mid Y) \le H(X)$. -/
theorem condEntropyBits_le_entropyBits [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condEntropyBits X Y P ≤ entropyBits X P :=
  div_le_div_of_nonneg_right (condEntropyRVReal_le_shannonEntropyRVReal hX hY) log_two_pos.le

/-- Equality $H(X \mid Y) = H(X)$ holds if and only if $X$ and $Y$ are statistically independent. -/
theorem condEntropyBits_eq_entropyBits_iff_indepFun [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condEntropyBits X Y P = entropyBits X P ↔ X ⟂ᵢ[P] Y := by
  rw [condEntropyBits_def, entropyBits_def, div_left_inj₀ log_two_ne_zero,
    condEntropyRVReal_eq_shannonEntropyRVReal_iff hX hY]

/-- Cardinality upper bound $H(X) \le \log_2 |\alpha|$ on a finite nonempty alphabet $\alpha$. -/
theorem entropyBits_le_logb_card [MeasurableSingletonClass α] (X : Ω → α)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    entropyBits X P ≤ Real.logb 2 (Fintype.card α) := by
  rw [entropyBits_def, shannonEntropyRVReal_def, Real.logb]
  exact div_le_div_of_nonneg_right (shannonEntropyReal_le_log_card (P.map X)) log_two_pos.le

/-- Maximum entropy $H(X) = \log_2 |\alpha|$ is attained if and only if the pushforward law of $X$
is the uniform distribution on $\alpha$. -/
theorem entropyBits_eq_logb_card_iff [Nonempty α] [MeasurableSingletonClass α] (X : Ω → α)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    entropyBits X P = Real.logb 2 (Fintype.card α) ↔
      P.map X = (PMF.uniformFintype α).toMeasure := by
  rw [entropyBits_def, shannonEntropyRVReal_def, Real.logb, div_left_inj₀ log_two_ne_zero,
    shannonEntropyReal_eq_log_card_iff (P.map X)]
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · rw [← (P.map X).toPMF_toMeasure, PMF.toMeasure_inj]
    ext x
    rw [Measure.toPMF_apply, PMF.uniformFintype_apply, h x]
  · rw [h, (PMF.uniformFintype α).toMeasure_apply_singleton x (measurableSet_singleton x),
      PMF.uniformFintype_apply]

end EntropyDefinitionsAndProperties

section ChainRules

variable {Ω α β γ : Type*} [MeasurableSpace Ω]
  [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]

/-- Binary chain rule $H(X, Y) = H(X) + H(Y \mid X)$ conditioning on the first variable. -/
theorem jointEntropyBits_eq_add_condEntropyBits {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    jointEntropyBits X Y P = entropyBits X P + condEntropyBits Y X P := by
  rw [jointEntropyBits_def, entropyBits_def, shannonEntropyRVReal_prod_eq_left hX hY, add_div,
    ← entropyBits_def, ← condEntropyBits_def]

/-- Binary chain rule $H(X, Y) = H(Y) + H(X \mid Y)$ conditioning on the second variable. -/
theorem jointEntropyBits_eq_add_condEntropyBits_right {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    jointEntropyBits X Y P = entropyBits Y P + condEntropyBits X Y P := by
  rw [jointEntropyBits_def, entropyBits_def, shannonEntropyRVReal_prod_eq_right hX hY, add_div,
    ← entropyBits_def, ← condEntropyBits_def]

/-- Conditional chain rule $H(X, Y \mid Z) = H(X \mid Z) + H(Y \mid X, Z)$. -/
theorem condEntropyBits_prod_left {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condEntropyBits (fun ω ↦ (X ω, Y ω)) Z P =
      condEntropyBits X Z P + condEntropyBits Y (fun ω ↦ (X ω, Z ω)) P := by
  have hswap : condEntropyBits (fun ω ↦ (X ω, Y ω)) Z P =
      condEntropyBits (fun ω ↦ (Y ω, X ω)) Z P := by
    rw [show (fun ω ↦ (Y ω, X ω)) = ⇑MeasurableEquiv.prodComm ∘ fun ω ↦ (X ω, Y ω) from rfl]
    exact (condEntropyBits_comp_equiv_left MeasurableEquiv.prodComm (hX.prodMk hY) hZ).symm
  rw [hswap, condEntropyBits_def, condEntropyRVReal_prod_left hY hX hZ, add_div,
    ← condEntropyBits_def, ← condEntropyBits_def]

/-- Multivariate chain rule $H(X_1, \dots, X_n) = \sum_{k=0}^{n-1} H(X_k \mid X_0, \dots, X_{k-1})$
in bits. -/
theorem entropyBits_pi_fin {n : ℕ} {α : Fin n → Type*} [∀ k, Fintype (α k)]
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ k : Fin n, Ω → α k} (hX : ∀ k, AEMeasurable (X k) P) :
    entropyBits (fun ω (k : Fin n) ↦ X k ω) P = ∑ k : Fin n,
      condEntropyBits (X k) (fun ω (j : Fin k.val) ↦ X ⟨j.val, j.isLt.trans k.isLt⟩ ω) P := by
  rw [entropyBits_def, shannonEntropyRVReal_pi_fin hX, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ (condEntropyBits_def _ _ _).symm

private lemma condEntropyBits_pi_fin_left {n : ℕ} {α : Fin n → Type*} [∀ k, Fintype (α k)]
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ k : Fin n, Ω → α k} {Y : Ω → β}
    (hX : ∀ k, AEMeasurable (X k) P) (hY : AEMeasurable Y P) :
    condEntropyBits (fun ω (k : Fin n) ↦ X k ω) Y P = ∑ k : Fin n,
      condEntropyBits (X k)
        (fun ω ↦ (Y ω, fun (j : Fin k.val) ↦ X ⟨j.val, j.isLt.trans k.isLt⟩ ω)) P := by
  induction n with
  | zero =>
    have huniq : Unique (∀ k : Fin 0, α k) := inferInstance
    rw [Finset.univ_eq_empty, Finset.sum_empty,
      show (fun ω (k : Fin 0) ↦ X k ω) = fun _ : Ω ↦ (default : ∀ k : Fin 0, α k) by
        funext ω; exact Unique.eq_default _,
      condEntropyBits_const_left _ hY]
  | succ m ih =>
    let e : (∀ k : Fin (m + 1), α k) ≃ᵐ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have heq : condEntropyBits (fun ω (k : Fin (m + 1)) ↦ X k ω) Y P =
        condEntropyBits (fun ω ↦ (X (Fin.last m) ω, fun j : Fin m ↦ X j.castSucc ω)) Y P := by
      rw [show (fun ω ↦ (X (Fin.last m) ω, fun j : Fin m ↦ X j.castSucc ω)) =
          e ∘ fun ω (k : Fin (m + 1)) ↦ X k ω by funext ω; ext1 <;> [rfl; (funext j; rfl)]]
      exact (condEntropyBits_comp_equiv_left e (AEMeasurable.of_eval hX) hY).symm
    have hstep : condEntropyBits
        (fun ω ↦ (X (Fin.last m) ω, fun j : Fin m ↦ X j.castSucc ω)) Y P =
        condEntropyBits (fun ω (j : Fin m) ↦ X j.castSucc ω) Y P +
          condEntropyBits (X (Fin.last m))
            (fun ω ↦ (Y ω, fun j : Fin m ↦ X j.castSucc ω)) P := by
      rw [condEntropyBits_def,
        condEntropyRVReal_prod_left (hX (Fin.last m))
          (AEMeasurable.of_eval fun j : Fin m ↦ hX j.castSucc) hY,
        add_div, ← condEntropyBits_def, ← condEntropyBits_def]
      congr 1
      rw [show (fun ω ↦ (Y ω, fun j : Fin m ↦ X j.castSucc ω)) =
          ⇑MeasurableEquiv.prodComm ∘ fun ω ↦ (fun j : Fin m ↦ X j.castSucc ω, Y ω) from rfl]
      exact (condEntropyBits_comp_equiv_right MeasurableEquiv.prodComm (hX (Fin.last m))
        ((AEMeasurable.of_eval fun j : Fin m ↦ hX j.castSucc).prodMk hY)).symm
    rw [heq, hstep, ih fun j ↦ hX j.castSucc, Fin.sum_univ_castSucc]; rfl

end ChainRules

section InformationGainAndVariationOfInfo

variable {Ω α β γ : Type*} [MeasurableSpace Ω]
  [Fintype α] [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
  [Fintype γ] [MeasurableSpace γ]

/-- Information gain (mutual information in bits) $IG(X \mid Y) = H(X) - H(X \mid Y)$. -/
noncomputable def infoGainBits (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  entropyBits X P - condEntropyBits X Y P

/-- Definitional unfolding of `infoGainBits`. -/
lemma infoGainBits_def (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    infoGainBits X Y P = entropyBits X P - condEntropyBits X Y P := (rfl)

/-- Conditional information gain (conditional mutual information in bits) $I(X; Y \mid Z)$. -/
noncomputable def condInfoGainBits (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) : ℝ :=
  condMutualInfoRVReal X Y Z P / Real.log 2

/-- Definitional unfolding of `condInfoGainBits`. -/
lemma condInfoGainBits_def (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) :
    condInfoGainBits X Y Z P = condMutualInfoRVReal X Y Z P / Real.log 2 := (rfl)

/-- Bridge from `infoGainBits` to `(mutualInfoRV X Y P).toReal / Real.log 2`. -/
theorem infoGainBits_eq_toReal_mutualInfoRV_div_log_two [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    infoGainBits X Y P = (mutualInfoRV X Y P).toReal / Real.log 2 := by
  rw [infoGainBits_def, entropyBits_def, condEntropyBits_def, ← sub_div,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hY]

/-- Conditional entropy-drop identity $I(X; Y \mid Z) = H(X \mid Z) - H(X \mid Y, Z)$. -/
theorem condInfoGainBits_eq_sub [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condInfoGainBits X Y Z P = condEntropyBits X Z P - condEntropyBits X (fun ω ↦ (Y ω, Z ω)) P :=
  by rw [condInfoGainBits_def, condMutualInfoRVReal_eq_cond_sub hX hY hZ, sub_div,
      ← condEntropyBits_def, ← condEntropyBits_def]

/-- Conditional information gain is symmetric in its first two arguments. -/
theorem condInfoGainBits_comm [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condInfoGainBits X Y Z P = condInfoGainBits Y X Z P := by
  rw [condInfoGainBits_def, condInfoGainBits_def, condMutualInfoRVReal_comm hX hY hZ]

/-- Conditional information gain in bits is nonnegative (strong subadditivity). -/
theorem condInfoGainBits_nonneg [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) : 0 ≤ condInfoGainBits X Y Z P :=
  div_nonneg (condMutualInfoRVReal_nonneg hX hY hZ) log_two_pos.le

/-- Characterization of vanishing conditional information gain via fiberwise conditional
independence. -/
theorem condInfoGainBits_eq_zero_iff [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) :
    condInfoGainBits X Y Z P = 0 ↔ ∀ (x : α) (y : β) (z : γ),
      P.real (X ⁻¹' {x} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) * P.real (Z ⁻¹' {z}) =
        P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) * P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) := by
  rw [condInfoGainBits_def, div_eq_zero_iff, or_iff_left log_two_ne_zero,
    condMutualInfoRVReal_eq_zero_iff hX hY hZ]

/-- Information gain is nonnegative: $IG(X; Y) \ge 0$. -/
theorem infoGainBits_nonneg [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    0 ≤ infoGainBits X Y P := by
  rw [infoGainBits_eq_toReal_mutualInfoRV_div_log_two hX hY]
  exact div_nonneg ENNReal.toReal_nonneg log_two_pos.le

/-- Joint-entropy decomposition $IG(X; Y) = H(X) + H(Y) - H(X, Y)$. -/
theorem infoGainBits_eq_add_sub_jointEntropyBits [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    infoGainBits X Y P = entropyBits X P + entropyBits Y P - jointEntropyBits X Y P := by
  rw [infoGainBits_def, jointEntropyBits_eq_add_condEntropyBits_right hX hY]; ring

/-- Reverse conditional-entropy formula $IG(X; Y) = H(Y) - H(Y \mid X)$. -/
theorem infoGainBits_eq_sub_condEntropyBits_swap [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    infoGainBits X Y P = entropyBits Y P - condEntropyBits Y X P := by
  rw [infoGainBits_eq_add_sub_jointEntropyBits hX hY,
    jointEntropyBits_eq_add_condEntropyBits hX hY]; ring

/-- Symmetry of information gain: $IG(X; Y) = IG(Y; X)$. -/
theorem infoGainBits_comm [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    infoGainBits X Y P = infoGainBits Y X P := by
  rw [infoGainBits_eq_sub_condEntropyBits_swap hX hY, infoGainBits_def]

/-- Self-information identity $IG(X; X) = H(X)$. -/
@[simp] theorem infoGainBits_self [MeasurableSingletonClass α] {X : Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) :
    infoGainBits X X P = entropyBits X P := by
  simp [infoGainBits_def, hX]

/-- If $X$ and $Y$ are statistically independent, then $IG(X \mid Y) = 0$. -/
theorem infoGainBits_eq_zero_of_indepFun [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hind : X ⟂ᵢ[P] Y) :
    infoGainBits X Y P = 0 := by
  rw [infoGainBits_def, (condEntropyBits_eq_entropyBits_iff_indepFun hX hY).2 hind, sub_self]

/-- When $X$ is deterministically determined by $Y$ ($H(X \mid Y) = 0$), $IG(X \mid Y) = H(X)$. -/
theorem infoGainBits_eq_entropyBits_of_condEntropyBits_eq_zero {X : Ω → α} {Y : Ω → β}
    {P : Measure Ω} (hcond : condEntropyBits X Y P = 0) :
    infoGainBits X Y P = entropyBits X P := by
  rw [infoGainBits_def, hcond, sub_zero]

/-- Multivariate chain rule for information gain:
$I(X_0, \dots, X_{n-1}; Y) = \sum_{k=0}^{n-1} I(X_k; Y \mid X_0, \dots, X_{k-1})$. -/
theorem infoGainBits_pi_fin_chain_rule {n : ℕ} {α : Fin n → Type*} [∀ k, Fintype (α k)]
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    [MeasurableSingletonClass β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ k : Fin n, Ω → α k} {Y : Ω → β}
    (hX : ∀ k, AEMeasurable (X k) P) (hY : AEMeasurable Y P) :
    infoGainBits (fun ω (k : Fin n) ↦ X k ω) Y P = ∑ k : Fin n,
      condInfoGainBits (X k) Y (fun ω (j : Fin k.val) ↦ X ⟨j.val, j.isLt.trans k.isLt⟩ ω) P := by
  rw [infoGainBits_def, entropyBits_pi_fin hX, condEntropyBits_pi_fin_left hX hY,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (condInfoGainBits_eq_sub (hX k) hY
    (AEMeasurable.of_eval fun j : Fin k.val ↦ hX ⟨j.val, j.isLt.trans k.isLt⟩)).symm

private lemma entropyBits_uniformBoolMeasure_id :
    entropyBits (id : Bool → Bool) uniformBoolMeasure = 1 := by
  rw [entropyBits_eq_neg_sum, Measure.map_id, Fintype.sum_bool]
  have hreal : ∀ b : Bool, uniformBoolMeasure.real {b} = (2 : ℝ)⁻¹ := fun b ↦ by
    rw [Measure.real, uniformBoolMeasure_singleton b, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hlog : Real.logb 2 (2 : ℝ)⁻¹ = -1 := by
    rw [Real.logb_inv, Real.logb, div_self log_two_ne_zero]
  rw [hreal true, hreal false, hlog]; norm_num

/-- Counterexample refuting both directions of $IG(X; Y) = 0 \iff X = Y$ on independent fair coins:
`Prod.fst = Prod.fst` has $IG = 1 \ne 0$, whereas `Prod.fst ≠ Prod.snd` are independent with
$IG = 0$. -/
theorem not_infoGainBits_eq_zero_iff_eq :
    infoGainBits Prod.fst Prod.fst (uniformBoolMeasure.prod uniformBoolMeasure) ≠ 0 ∧
      (infoGainBits Prod.fst Prod.snd (uniformBoolMeasure.prod uniformBoolMeasure) = 0 ∧
        (Prod.fst : Bool × Bool → Bool) ≠ Prod.snd) := by
  let P₀ : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  refine ⟨?_, ?_, fun h ↦ Bool.noConfusion (congrFun h (true, false))⟩
  · rw [infoGainBits_self measurable_fst.aemeasurable, entropyBits_def, shannonEntropyRVReal_def,
      ← Measure.fst, Measure.fst_prod]
    have h1 := entropyBits_uniformBoolMeasure_id
    rw [entropyBits_def, shannonEntropyRVReal_def, Measure.map_id] at h1
    linarith
  · rw [infoGainBits_eq_toReal_mutualInfoRV_div_log_two measurable_fst.aemeasurable
      measurable_snd.aemeasurable, mutualInfoRV_def,
      show P₀.map (fun z : Bool × Bool ↦ (z.1, z.2)) = P₀ from Measure.map_id,
      mutualInfo_prod uniformBoolMeasure uniformBoolMeasure, ENNReal.toReal_zero, zero_div]

/-- Sharp vanishing characterization of information gain: $IG(X; Y) = 0 \iff X \perp_P Y$. -/
theorem infoGainBits_eq_zero_iff_indepFun [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    infoGainBits X Y P = 0 ↔ X ⟂ᵢ[P] Y := by
  rw [infoGainBits_eq_toReal_mutualInfoRV_div_log_two hX hY, div_eq_zero_iff,
    or_iff_left log_two_ne_zero, ENNReal.toReal_eq_zero_iff,
    or_iff_left (mutualInfoRV_ne_top_of_fintype X Y P), mutualInfoRV_eq_zero_iff_indepFun hX hY]

/-- Kraskov–Stögbauer–Grassberger–Grassberger variation of information
$VI(X, Y) = H(X \mid Y) + H(Y \mid X)$ in bits (the true information-theoretic semi-metric). -/
noncomputable def variationOfInfoBits (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  condEntropyBits X Y P + condEntropyBits Y X P

/-- Definitional unfolding of `variationOfInfoBits`. -/
lemma variationOfInfoBits_def (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    variationOfInfoBits X Y P = condEntropyBits X Y P + condEntropyBits Y X P := (rfl)

/-- Joint-entropy minus mutual-information representation $VI(X, Y) = H(X, Y) - IG(X; Y)$. -/
theorem variationOfInfoBits_eq_jointEntropyBits_sub_infoGainBits [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    variationOfInfoBits X Y P = jointEntropyBits X Y P - infoGainBits X Y P := by
  rw [variationOfInfoBits_def, jointEntropyBits_eq_add_condEntropyBits hX hY, infoGainBits_def]
  ring

/-- Variation of information is nonnegative under any probability measure. -/
theorem variationOfInfoBits_nonneg [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ variationOfInfoBits X Y P :=
  add_nonneg (condEntropyBits_nonneg X Y P) (condEntropyBits_nonneg Y X P)

/-- Variation of information is symmetric: $VI(X, Y) = VI(Y, X)$. -/
theorem variationOfInfoBits_comm (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    variationOfInfoBits X Y P = variationOfInfoBits Y X P :=
  add_comm _ _

/-- Variation of information of an a.e.-measurable variable with itself vanishes. -/
@[simp] theorem variationOfInfoBits_self [MeasurableSingletonClass α] {X : Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) :
    variationOfInfoBits X X P = 0 := by
  simp [variationOfInfoBits_def, hX]

private lemma condEntropyBits_triangle [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) :
    condEntropyBits X Z P ≤ condEntropyBits X Y P + condEntropyBits Y Z P := by
  have hswap : condEntropyBits (fun ω ↦ (X ω, Y ω)) Z P =
      condEntropyBits (fun ω ↦ (Y ω, X ω)) Z P := by
    rw [show (fun ω ↦ (Y ω, X ω)) = ⇑MeasurableEquiv.prodComm ∘ fun ω ↦ (X ω, Y ω) from rfl]
    exact (condEntropyBits_comp_equiv_left MeasurableEquiv.prodComm (hX.prodMk hY) hZ).symm
  have hdrop : condEntropyBits X (fun ω ↦ (Y ω, Z ω)) P ≤ condEntropyBits X Y P := by
    have hswapYZ : condEntropyBits X (fun ω ↦ (Y ω, Z ω)) P =
        condEntropyBits X (fun ω ↦ (Z ω, Y ω)) P := by
      rw [show (fun ω ↦ (Z ω, Y ω)) = ⇑MeasurableEquiv.prodComm ∘ fun ω ↦ (Y ω, Z ω) from rfl]
      exact (condEntropyBits_comp_equiv_right MeasurableEquiv.prodComm hX (hY.prodMk hZ)).symm
    rw [hswapYZ, condEntropyBits_def, condEntropyBits_def]
    exact div_le_div_of_nonneg_right
      (condEntropyRVReal_prod_right_le hX hZ hY) log_two_pos.le
  calc condEntropyBits X Z P
      ≤ condEntropyBits X Z P + condEntropyBits Y (fun ω ↦ (X ω, Z ω)) P :=
        le_add_of_nonneg_right (condEntropyBits_nonneg Y (fun ω ↦ (X ω, Z ω)) P)
    _ = condEntropyBits (fun ω ↦ (X ω, Y ω)) Z P := (condEntropyBits_prod_left hX hY hZ).symm
    _ = condEntropyBits (fun ω ↦ (Y ω, X ω)) Z P := hswap
    _ = condEntropyBits Y Z P + condEntropyBits X (fun ω ↦ (Y ω, Z ω)) P :=
        condEntropyBits_prod_left hY hX hZ
    _ ≤ condEntropyBits Y Z P + condEntropyBits X Y P := add_le_add_right hdrop _
    _ = condEntropyBits X Y P + condEntropyBits Y Z P := add_comm _ _

/-- Triangle inequality for variation of information: $VI(X, Z) \le VI(X, Y) + VI(Y, Z)$. -/
theorem variationOfInfoBits_triangle [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) :
    variationOfInfoBits X Z P ≤ variationOfInfoBits X Y P + variationOfInfoBits Y Z P := by
  have h1 := condEntropyBits_triangle hX hY hZ
  have h2 := condEntropyBits_triangle hZ hY hX
  rw [variationOfInfoBits_def, variationOfInfoBits_def, variationOfInfoBits_def]
  calc condEntropyBits X Z P + condEntropyBits Z X P
      ≤ (condEntropyBits X Y P + condEntropyBits Y Z P) +
          (condEntropyBits Z Y P + condEntropyBits Y X P) := add_le_add h1 h2
    _ = (condEntropyBits X Y P + condEntropyBits Y X P) +
          (condEntropyBits Y Z P + condEntropyBits Z Y P) := by ring

/-- Variation of information vanishes if and only if $X$ and $Y$ are mutually deterministic
($H(X \mid Y) = 0$ and $H(Y \mid X) = 0$). -/
theorem variationOfInfoBits_eq_zero_iff [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P] :
    variationOfInfoBits X Y P = 0 ↔ condEntropyBits X Y P = 0 ∧ condEntropyBits Y X P = 0 :=
  add_eq_zero_iff_of_nonneg (condEntropyBits_nonneg X Y P) (condEntropyBits_nonneg Y X P)

end InformationGainAndVariationOfInfo

section SymmetricalUncertainty

variable {Ω α β α' β' : Type*} [MeasurableSpace Ω]
  [Fintype α] [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
  [Fintype α'] [MeasurableSpace α'] [Fintype β'] [MeasurableSpace β']

/-- Symmetrical uncertainty $SU(X, Y) = 2 \, IG(X \mid Y) / (H(X) + H(Y))$ normalizing information
gain by the sum of marginal entropies. -/
noncomputable def symUncertainty (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  2 * (infoGainBits X Y P / (entropyBits X P + entropyBits Y P))

/-- Definitional unfolding of `symUncertainty`. -/
lemma symUncertainty_def (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    symUncertainty X Y P = 2 * (infoGainBits X Y P / (entropyBits X P + entropyBits Y P)) := (rfl)

/-- Symmetrical uncertainty is symmetric: $SU(X, Y) = SU(Y, X)$. -/
theorem symUncertainty_comm [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    symUncertainty X Y P = symUncertainty Y X P := by
  rw [symUncertainty_def, symUncertainty_def, infoGainBits_comm hX hY, add_comm]

/-- Symmetrical uncertainty is nonnegative: $0 \le SU(X, Y)$. -/
theorem symUncertainty_nonneg [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    0 ≤ symUncertainty X Y P := by
  rw [symUncertainty_def]
  exact mul_nonneg zero_le_two (div_nonneg (infoGainBits_nonneg hX hY)
    (add_nonneg (entropyBits_nonneg X P) (entropyBits_nonneg Y P)))

/-- Symmetrical uncertainty never exceeds $1$: $SU(X, Y) \le 1$. -/
theorem symUncertainty_le_one [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    symUncertainty X Y P ≤ 1 := by
  rw [symUncertainty_def, ← mul_div_assoc]
  rcases eq_or_lt_of_le (add_nonneg (entropyBits_nonneg X P) (entropyBits_nonneg Y P)) with h0 | hp
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hp]
    linarith [infoGainBits_def X Y P, infoGainBits_eq_sub_condEntropyBits_swap hX hY,
      condEntropyBits_nonneg X Y P, condEntropyBits_nonneg Y X P]

/-- Symmetrical uncertainty lies in $[0, 1]$. -/
theorem symUncertainty_mem_Icc [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    symUncertainty X Y P ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨symUncertainty_nonneg hX hY, symUncertainty_le_one hX hY⟩

/-- Statistical independence implies $SU(X, Y) = 0$. -/
theorem symUncertainty_eq_zero_of_indepFun [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hind : X ⟂ᵢ[P] Y) :
    symUncertainty X Y P = 0 := by
  rw [symUncertainty_def, infoGainBits_eq_zero_of_indepFun hX hY hind, zero_div, mul_zero]

/-- When $H(X) + H(Y) > 0$, $SU(X, Y) = 0$ if and only if $X$ and $Y$ are independent. -/
theorem symUncertainty_eq_zero_iff_indepFun [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hpos : 0 < entropyBits X P + entropyBits Y P) :
    symUncertainty X Y P = 0 ↔ X ⟂ᵢ[P] Y := by
  rw [symUncertainty_def, mul_eq_zero, or_iff_right two_ne_zero, div_eq_zero_iff,
    or_iff_left hpos.ne', infoGainBits_eq_zero_iff_indepFun hX hY]

/-- Complete correlation with $IG(X \mid Y) = H(X) = H(Y) > 0$ yields $SU(X, Y) = 1$. -/
theorem symUncertainty_eq_one_of_eq_entropyBits {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    (hIG : infoGainBits X Y P = entropyBits X P) (hH : entropyBits X P = entropyBits Y P)
    (hpos : 0 < entropyBits X P) :
    symUncertainty X Y P = 1 := by
  rw [symUncertainty_def, hIG, ← hH]
  have hne : entropyBits X P ≠ 0 := hpos.ne'
  field_simp [hne]; ring

/-- When $H(X) + H(Y) > 0$, $SU(X, Y) = 1$ if and only if $H(X \mid Y) = 0$ and $H(Y \mid X) = 0$.
-/
theorem symUncertainty_eq_one_iff [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hpos : 0 < entropyBits X P + entropyBits Y P) :
    symUncertainty X Y P = 1 ↔ condEntropyBits X Y P = 0 ∧ condEntropyBits Y X P = 0 := by
  rw [symUncertainty_def, ← mul_div_assoc, div_eq_one_iff_eq hpos.ne']
  have h2 : 2 * infoGainBits X Y P =
      (entropyBits X P + entropyBits Y P) - (condEntropyBits X Y P + condEntropyBits Y X P) := by
    linarith [infoGainBits_def X Y P, infoGainBits_eq_sub_condEntropyBits_swap hX hY]
  rw [h2, sub_eq_self, ← variationOfInfoBits_def, variationOfInfoBits_eq_zero_iff]

/-- Symmetrical uncertainty is invariant under coordinatewise measurable equivalences. -/
theorem symUncertainty_comp_equiv [MeasurableSingletonClass α]
    [MeasurableSingletonClass α'] [MeasurableSingletonClass β'] (eX : α ≃ᵐ α') (eY : β ≃ᵐ β')
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    symUncertainty (eX ∘ X) (eY ∘ Y) P = symUncertainty X Y P := by
  rw [symUncertainty_def, symUncertainty_def, infoGainBits_def, infoGainBits_def,
    entropyBits_comp_equiv eX hX, entropyBits_comp_equiv eY hY,
    condEntropyBits_comp_equiv_left eX hX (eY.measurable.comp_aemeasurable hY),
    condEntropyBits_comp_equiv_right eY hX hY]

end SymmetricalUncertainty

section TotalCorrelationAndMSU

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Total correlation (multi-information in bits) $C(X_{1:n}) = \sum_i H(X_i) - H(X_{1:n})$. -/
noncomputable def totalCorrelationBits {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] (X : ∀ i : ι, Ω → α i) (P : Measure Ω) :
    ℝ := by
  classical
  exact (∑ i : ι, entropyBits (X i) P) - entropyBits (fun ω i ↦ X i ω) P

/-- Definitional unfolding of `totalCorrelationBits`. -/
lemma totalCorrelationBits_def {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] (X : ∀ i : ι, Ω → α i) (P : Measure Ω) :
    totalCorrelationBits X P =
      (∑ i : ι, entropyBits (X i) P) - entropyBits (fun ω i ↦ X i ω) P := by
  dsimp only [totalCorrelationBits]
  congr 1; congr 1
  exact Subsingleton.elim _ _

/-- Joint $n$-tuple entropy sum formula
$H(X_{1:n}) = -\sum_x P(\forall i, X_i = x_i) \log_2 P(\forall i, X_i = x_i)$. -/
theorem entropyBits_pi_eq_neg_sum {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i : ι, Ω → α i} {P : Measure Ω} (hX : ∀ i, AEMeasurable (X i) P) :
    entropyBits (fun ω i ↦ X i ω) P = -∑ x : (∀ i : ι, α i),
      P.real {ω | ∀ i : ι, X i ω = x i} * Real.logb 2 (P.real {ω | ∀ i : ι, X i ω = x i}) := by
  rw [entropyBits_eq_neg_sum_preimage (AEMeasurable.of_eval hX)]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by
    have hset : (fun ω i ↦ X i ω) ⁻¹' {x} = {ω | ∀ i : ι, X i ω = x i} := by
      ext ω; simp [funext_iff]
    rw [hset]

private lemma multiInfo_ne_top_of_finite {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (μ : Measure (∀ i : ι, α i)) [IsProbabilityMeasure μ] :
    multiInfo μ ≠ ∞ := by
  let π : Measure (∀ i : ι, α i) := Measure.pi fun i ↦ μ.map (Function.eval i)
  have hpi_sing : ∀ z : (∀ i : ι, α i), π {z} = ∏ i : ι, (μ.map (Function.eval i)) {z i} :=
    fun z ↦ by
      rw [show ({z} : Set (∀ i : ι, α i)) = Set.univ.pi fun i ↦ {z i} by ext w; simp [funext_iff],
        Measure.pi_pi]
  have hac : μ ≪ π := Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hz0 : π {z} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hz)) hs0
    rw [hpi_sing z, Finset.prod_eq_zero_iff] at hz0
    obtain ⟨i, _, hi0⟩ := hz0
    rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton (z i))] at hi0
    exact measure_mono_null (Set.singleton_subset_iff.2 rfl) hi0
  rw [multiInfo_def]
  exact klDiv_ne_top hac Integrable.of_finite

private lemma toReal_multiInfo_eq {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (μ : Measure (∀ i : ι, α i)) [IsProbabilityMeasure μ] :
    (multiInfo μ).toReal =
      (∑ i : ι, shannonEntropyReal (μ.map (Function.eval i))) - shannonEntropyReal μ := by
  classical
  let π : Measure (∀ i : ι, α i) := Measure.pi fun i ↦ μ.map (Function.eval i)
  have hac : μ ≪ π := (klDiv_ne_top_iff.1 (multiInfo_def μ ▸ multiInfo_ne_top_of_finite μ)).1
  have hpi_real : ∀ z : (∀ i : ι, α i),
      π.real {z} = ∏ i : ι, (μ.map (Function.eval i)).real {z i} := fun z ↦ by
    rw [Measure.real, show ({z} : Set (∀ i : ι, α i)) = Set.univ.pi fun i ↦ {z i} by
        ext w; simp [funext_iff],
      Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  have hmarg_sum : ∀ (i : ι) (x : α i),
      (μ.map (Function.eval i)).real {x} = ∑ z with z i = x, μ.real {z} := fun i x ↦ by
    rw [Measure.real, Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton x),
      show Function.eval i ⁻¹' ({x} : Set (α i)) =
        ((Finset.univ.filter (fun z : ∀ j, α j ↦ z i = x) : Finset _) : Set _) by ext z; simp,
      ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
    rfl
  rw [multiInfo_def, toReal_klDiv_of_measure_eq hac (by simp [π]),
    integral_fintype (f := llr μ π) (μ := μ) Integrable.of_finite]
  have hterm : ∀ z : (∀ i : ι, α i), μ.real {z} • llr μ π z =
      (∑ i : ι, μ.real {z} * (-Real.log ((μ.map (Function.eval i)).real {z i}))) -
        Real.negMulLog (μ.real {z}) := fun z ↦ by
    simp only [smul_eq_mul]
    by_cases hz : μ.real {z} = 0
    · simp [hz]
    · have hμz_ne : μ {z} ≠ 0 := fun h0 ↦ hz (by simp [Measure.real, h0])
      have hπz_ne : π {z} ≠ 0 := fun h0 ↦ hμz_ne (hac h0)
      have hπ_real_ne : π.real {z} ≠ 0 := (ENNReal.toReal_pos hπz_ne (measure_ne_top _ _)).ne'
      have hfac_ne : ∀ i : ι, (μ.map (Function.eval i)).real {z i} ≠ 0 := fun i hi0 ↦
        hπ_real_ne ((hpi_real z).trans (Finset.prod_eq_zero (Finset.mem_univ i) hi0))
      rw [Measure.llr_eq_log_real_div_real_singleton μ π z hπz_ne (measure_ne_top _ _),
        Real.log_div hz hπ_real_ne, hpi_real z, Real.log_prod fun i _ ↦ hfac_ne i,
        Real.negMulLog, mul_sub, Finset.mul_sum]
      have hsum_neg : -(∑ i : ι, μ.real {z} * Real.log ((μ.map (Function.eval i)).real {z i})) =
          ∑ i : ι, μ.real {z} * (-Real.log ((μ.map (Function.eval i)).real {z i})) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
  simp_rw [hterm, Finset.sum_sub_distrib, ← shannonEntropyReal_def]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := Function.eval i)
    (fun z _ ↦ Finset.mem_univ (z i)), shannonEntropyReal_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hfib : (∑ z with Function.eval i z = x,
      μ.real {z} * (-Real.log ((μ.map (Function.eval i)).real {z i}))) =
      ∑ z with z i = x, μ.real {z} * (-Real.log ((μ.map (Function.eval i)).real {x})) :=
    Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.1 hz).2]
  rw [hfib, ← Finset.sum_mul, ← hmarg_sum i x, Real.negMulLog]; ring

/-- Bridge from `totalCorrelationBits` to `(multiInfo (P.map fun ω i ↦ X i ω)).toReal / Real.log 2`.
-/
theorem totalCorrelationBits_eq_multiInfo_div_log_two {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i : ι, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) :
    totalCorrelationBits X P = (multiInfo (P.map fun ω i ↦ X i ω)).toReal / Real.log 2 := by
  classical
  have hmarg : ∀ i : ι, (P.map fun ω j ↦ X j ω).map (Function.eval i) = P.map (X i) := fun i ↦ by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
      (AEMeasurable.of_eval hX)]; rfl
  rw [toReal_multiInfo_eq, sub_div, Finset.sum_div, totalCorrelationBits_def, entropyBits_def,
    shannonEntropyRVReal_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hmarg i, ← shannonEntropyRVReal_def, entropyBits_def]

/-- Total correlation in bits is nonnegative: $0 \le C(X_{1:n})$. -/
theorem totalCorrelationBits_nonneg {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i : ι, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) :
    0 ≤ totalCorrelationBits X P := by
  rw [totalCorrelationBits_eq_multiInfo_div_log_two hX]
  exact div_nonneg ENNReal.toReal_nonneg log_two_pos.le

/-- Total correlation vanishes if and only if $(X_i)_{i \in \iota}$ are mutually independent. -/
theorem totalCorrelationBits_eq_zero_iff_iIndepFun {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i : ι, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) :
    totalCorrelationBits X P = 0 ↔ iIndepFun X P := by
  rw [totalCorrelationBits_eq_multiInfo_div_log_two hX, div_eq_zero_iff,
    or_iff_left log_two_ne_zero, ENNReal.toReal_eq_zero_iff,
    or_iff_left (multiInfo_ne_top_of_finite _), multiInfo_map_eq_zero_iff_iIndepFun hX]

/-- Total correlation is invariant under coordinatewise measurable equivalences. -/
theorem totalCorrelationBits_comp_equiv {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    (e : ∀ i : ι, α i ≃ᵐ β i) {X : ∀ i : ι, Ω → α i} {P : Measure Ω}
    (hX : ∀ i, AEMeasurable (X i) P) :
    totalCorrelationBits (fun i ↦ e i ∘ X i) P = totalCorrelationBits X P := by
  classical
  rw [totalCorrelationBits_def, totalCorrelationBits_def]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ entropyBits_comp_equiv (e i) (hX i)
  · rw [show (fun ω i ↦ (e i ∘ X i) ω) =
        ⇑(MeasurableEquiv.piCongrRight e) ∘ fun ω i ↦ X i ω from rfl]
    exact entropyBits_comp_equiv (MeasurableEquiv.piCongrRight e) (AEMeasurable.of_eval hX)

/-- Subadditivity of multivariate Shannon entropy: $H(X_{1:n}) \le \sum_{i} H(X_i)$. -/
theorem entropyBits_pi_le_sum {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i : ι, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) :
    entropyBits (fun ω i ↦ X i ω) P ≤ ∑ i : ι, entropyBits (X i) P := by
  linarith [totalCorrelationBits_def X P, totalCorrelationBits_nonneg hX]

/-- Equality $H(X_{1:n}) = \sum_i H(X_i)$ holds if and only if $(X_i)_{i \in \iota}$ are mutually
independent. -/
theorem entropyBits_pi_eq_sum_iff_iIndepFun {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {X : ∀ i : ι, Ω → α i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    entropyBits (fun ω i ↦ X i ω) P = (∑ i : ι, entropyBits (X i) P) ↔ iIndepFun X P := by
  rw [eq_comm, ← sub_eq_zero, ← totalCorrelationBits_def,
    totalCorrelationBits_eq_zero_iff_iIndepFun hX]

/-- Multivariate symmetrical uncertainty
$MSU(X_{1:n}) = \frac{n}{n - 1} \frac{C(X_{1:n})}{\sum_{i=1}^n H(X_i)}$. -/
noncomputable def multivariateSymUncertainty {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] (X : ∀ i : ι, Ω → α i) (P : Measure Ω) :
    ℝ :=
  ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
    (totalCorrelationBits X P / ∑ i : ι, entropyBits (X i) P)

/-- Definitional unfolding of `multivariateSymUncertainty`. -/
lemma multivariateSymUncertainty_def {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] (X : ∀ i : ι, Ω → α i) (P : Measure Ω) :
    multivariateSymUncertainty X P =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
        (totalCorrelationBits X P / ∑ i : ι, entropyBits (X i) P) := (rfl)

/-- On two variables (`Fin 2`), `multivariateSymUncertainty` reduces to
`symUncertainty (X 0) (X 1)`. -/
theorem multivariateSymUncertainty_fin_two {α : Fin 2 → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] {X : ∀ i : Fin 2, Ω → α i}
    {P : Measure Ω} [IsFiniteMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    multivariateSymUncertainty X P = symUncertainty (X 0) (X 1) P := by
  let e : (∀ i : Fin 2, α i) ≃ᵐ α 0 × α 1 := MeasurableEquiv.piFinTwo α
  have hjoint : entropyBits (fun ω i ↦ X i ω) P = jointEntropyBits (X 0) (X 1) P := by
    rw [jointEntropyBits_def,
      show (fun ω ↦ (X 0 ω, X 1 ω)) = e ∘ fun ω i ↦ X i ω from rfl]
    exact (entropyBits_comp_equiv e (AEMeasurable.of_eval hX)).symm
  rw [multivariateSymUncertainty_def, totalCorrelationBits_def, Fin.sum_univ_two, hjoint,
    Fintype.card_fin, symUncertainty_def, infoGainBits_eq_add_sub_jointEntropyBits (hX 0) (hX 1)]
  norm_num

/-- Nonnegativity of multivariate symmetrical uncertainty for $n \ge 2$ variables. -/
theorem multivariateSymUncertainty_nonneg {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (hcard : 2 ≤ Fintype.card ι) {X : ∀ i : ι, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) :
    0 ≤ multivariateSymUncertainty X P := by
  have hc : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hpref : 0 < (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  rw [multivariateSymUncertainty_def]
  exact mul_nonneg hpref.le (div_nonneg (totalCorrelationBits_nonneg hX)
    (Finset.sum_nonneg fun i _ ↦ entropyBits_nonneg (X i) P))

private lemma entropyBits_coord_le_pi {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i : ι, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (i : ι) :
    entropyBits (X i) P ≤ entropyBits (fun ω j ↦ X j ω) P := by
  rw [entropyBits_def, entropyBits_def,
    show X i = Function.eval i ∘ fun ω j ↦ X j ω from rfl]
  exact div_le_div_of_nonneg_right
    (shannonEntropyRVReal_comp_le (AEMeasurable.of_eval hX) (measurable_pi_apply i)) log_two_pos.le

/-- Upper bound $MSU(X_{1:n}) \le 1$ for $n \ge 2$ variables with positive marginal entropy sum. -/
theorem multivariateSymUncertainty_le_one {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (hcard : 2 ≤ Fintype.card ι) {X : ∀ i : ι, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hpos : 0 < ∑ i : ι, entropyBits (X i) P) :
    multivariateSymUncertainty X P ≤ 1 := by
  classical
  have hc : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hsum_le : (∑ i : ι, entropyBits (X i) P) ≤
      (Fintype.card ι : ℝ) * entropyBits (fun ω j ↦ X j ω) P := by
    calc ∑ i : ι, entropyBits (X i) P
        ≤ ∑ _i : ι, entropyBits (fun ω j ↦ X j ω) P :=
          Finset.sum_le_sum fun i _ ↦ entropyBits_coord_le_pi hX i
      _ = (Fintype.card ι : ℝ) * entropyBits (fun ω j ↦ X j ω) P := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [multivariateSymUncertainty_def, div_mul_div_comm,
    div_le_one (mul_pos (by linarith) hpos), totalCorrelationBits_def]
  nlinarith

/-- For $n \ge 2$ variables with positive marginal entropy sum, $MSU(X_{1:n}) \in [0, 1]$. -/
theorem multivariateSymUncertainty_mem_Icc {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (hcard : 2 ≤ Fintype.card ι) {X : ∀ i : ι, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hpos : 0 < ∑ i : ι, entropyBits (X i) P) :
    multivariateSymUncertainty X P ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨multivariateSymUncertainty_nonneg hcard hX, multivariateSymUncertainty_le_one hcard hX hpos⟩

/-- For $n \ge 2$ and $\sum_i H(X_i) > 0$, $MSU(X_{1:n}) = 0$ iff $(X_i)_i$ are mutually
independent. -/
theorem multivariateSymUncertainty_eq_zero_iff_iIndepFun {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (hcard : 2 ≤ Fintype.card ι) {X : ∀ i : ι, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hpos : 0 < ∑ i : ι, entropyBits (X i) P) :
    multivariateSymUncertainty X P = 0 ↔ iIndepFun X P := by
  have hc : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hpref : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) ≠ 0 :=
    (div_pos (by linarith) (by linarith)).ne'
  rw [multivariateSymUncertainty_def, mul_eq_zero, or_iff_right hpref, div_eq_zero_iff,
    or_iff_left hpos.ne', totalCorrelationBits_eq_zero_iff_iIndepFun hX]

/-- For $n \ge 2$ and $\sum_i H(X_i) > 0$, $MSU(X_{1:n}) = 1$ iff every marginal entropy $H(X_i)$
equals the joint entropy $H(X_{1:n})$. -/
theorem multivariateSymUncertainty_eq_one_iff {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (hcard : 2 ≤ Fintype.card ι) {X : ∀ i : ι, Ω → α i}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P)
    (hpos : 0 < ∑ i : ι, entropyBits (X i) P) :
    multivariateSymUncertainty X P = 1 ↔
      ∀ i : ι, entropyBits (X i) P = entropyBits (fun ω j ↦ X j ω) P := by
  have hc : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hden : (((Fintype.card ι : ℝ) - 1) * ∑ i : ι, entropyBits (X i) P) ≠ 0 :=
    (mul_pos (by linarith) hpos).ne'
  have hsum_const : (Fintype.card ι : ℝ) * entropyBits (fun ω j ↦ X j ω) P =
      ∑ _i : ι, entropyBits (fun ω j ↦ X j ω) P := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [multivariateSymUncertainty_def, div_mul_div_comm, div_eq_one_iff_eq hden,
    totalCorrelationBits_def,
    show (Fintype.card ι : ℝ) * ((∑ i : ι, entropyBits (X i) P) -
        entropyBits (fun ω j ↦ X j ω) P) =
      ((Fintype.card ι : ℝ) - 1) * (∑ i : ι, entropyBits (X i) P) ↔
      (∑ i : ι, entropyBits (X i) P) = ∑ _i : ι, entropyBits (fun ω j ↦ X j ω) P from
      ⟨fun h ↦ by linarith [hsum_const], fun h ↦ by linarith [hsum_const]⟩,
    Finset.sum_eq_sum_iff_of_le fun i _ ↦ entropyBits_coord_le_pi hX i]
  simp

/-- Conditional-entropy characterization of $MSU(X_{1:n}) = 1$: every coordinate $X_i$
deterministically determines the joint tuple $X_{1:n}$ ($H(X_{1:n} \mid X_i) = 0$ for all $i$). -/
theorem multivariateSymUncertainty_eq_one_iff_condEntropyBits_eq_zero {ι : Type*} [DecidableEq ι]
    [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (hcard : 2 ≤ Fintype.card ι) {X : ∀ i : ι, Ω → α i}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P)
    (hpos : 0 < ∑ i : ι, entropyBits (X i) P) :
    multivariateSymUncertainty X P = 1 ↔
      ∀ i : ι, condEntropyBits (fun ω j ↦ X j ω) (X i) P = 0 := by
  rw [multivariateSymUncertainty_eq_one_iff hcard hX hpos]
  refine forall_congr' fun i ↦ ?_
  have h1 := jointEntropyBits_eq_add_condEntropyBits (AEMeasurable.of_eval hX) (hX i)
  have h2 := jointEntropyBits_eq_add_condEntropyBits_right (AEMeasurable.of_eval hX) (hX i)
  have hdet : condEntropyBits (X i) (fun ω j ↦ X j ω) P = 0 :=
    condEntropyBits_comp_self (g := Function.eval i) (Y := fun ω j ↦ X j ω)
      (measurable_pi_apply i) (AEMeasurable.of_eval hX)
  rw [hdet, add_zero] at h1
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Multivariate symmetrical uncertainty is invariant under coordinatewise measurable equivalences.
-/
theorem multivariateSymUncertainty_comp_equiv {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    (e : ∀ i : ι, α i ≃ᵐ β i) {X : ∀ i : ι, Ω → α i} {P : Measure Ω}
    (hX : ∀ i, AEMeasurable (X i) P) :
    multivariateSymUncertainty (fun i ↦ e i ∘ X i) P = multivariateSymUncertainty X P := by
  rw [multivariateSymUncertainty_def, multivariateSymUncertainty_def,
    totalCorrelationBits_comp_equiv e hX]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ entropyBits_comp_equiv (e i) (hX i)

/-- Non-vacuity witness on `Fin 3 → Bool`: independent fair coins attain $MSU = 0$ and the
diagonal coupling attains $MSU = 1$, both with $2 \le |\mathrm{Fin}\,3|$ and
$\sum_i H(X_i) = 3 > 0$. -/
theorem exists_fin_three_msu_zero_and_one :
    let X : ∀ _ : Fin 3, (Fin 3 → Bool) → Bool := fun i ↦ Function.eval i
    (∃ P : Measure (Fin 3 → Bool), IsProbabilityMeasure P ∧
      (0 < ∑ i : Fin 3, entropyBits (X i) P) ∧ multivariateSymUncertainty X P = 0) ∧
    (∃ Q : Measure (Fin 3 → Bool), IsProbabilityMeasure Q ∧
      (0 < ∑ i : Fin 3, entropyBits (X i) Q) ∧ multivariateSymUncertainty X Q = 1) := by
  intro X
  have hent : ∀ (R : Measure (Fin 3 → Bool)),
      (∀ i : Fin 3, R.map (X i) = uniformBoolMeasure) → ∑ i : Fin 3, entropyBits (X i) R = 3 :=
    fun R hR ↦ by
      have h1 : ∀ i : Fin 3, entropyBits (X i) R = 1 := fun i ↦ by
        have hid := entropyBits_uniformBoolMeasure_id
        rw [entropyBits_def, shannonEntropyRVReal_def, Measure.map_id] at hid
        rw [entropyBits_def, shannonEntropyRVReal_def, hR i, hid]
      simp [h1]
  let P : Measure (Fin 3 → Bool) := Measure.pi fun _ : Fin 3 ↦ uniformBoolMeasure
  have hP_sum : ∑ i : Fin 3, entropyBits (X i) P = 3 :=
    hent P fun i ↦ (measurePreserving_eval (fun _ : Fin 3 ↦ uniformBoolMeasure) i).map_eq
  have hQ_sum : ∑ i : Fin 3, entropyBits (X i) diagonalTripleBoolMeasure = 3 :=
    hent diagonalTripleBoolMeasure map_eval_diagonalTripleBoolMeasure
  refine ⟨⟨P, inferInstance, by linarith, ?_⟩,
    ⟨diagonalTripleBoolMeasure, inferInstance, by linarith, ?_⟩⟩
  · rw [multivariateSymUncertainty_def,
      totalCorrelationBits_eq_multiInfo_div_log_two fun i ↦ (measurable_pi_apply i).aemeasurable,
      show P.map (fun ω i ↦ X i ω) = P from Measure.map_id,
      multiInfo_pi fun _ : Fin 3 ↦ uniformBoolMeasure, ENNReal.toReal_zero, zero_div, zero_div,
      mul_zero]
  · rw [multivariateSymUncertainty_def,
      totalCorrelationBits_eq_multiInfo_div_log_two fun i ↦ (measurable_pi_apply i).aemeasurable,
      show diagonalTripleBoolMeasure.map (fun ω i ↦ X i ω) = diagonalTripleBoolMeasure from
        Measure.map_id,
      multiInfo_diagonalTripleBoolMeasure,
      ENNReal.toReal_ofReal (mul_nonneg zero_le_two log_two_pos.le),
      mul_div_cancel_right₀ 2 log_two_ne_zero, hQ_sum, Fintype.card_fin]
    norm_num

end TotalCorrelationAndMSU

section AffineInvariance

/-- Measurable equivalence induced by a non-degenerate affine map $x \mapsto a x + b$ ($a \ne 0$)
between a finite subset $S \subset \mathbb{R}$ and its image $a S + b$. -/
noncomputable def affineFinsetMeasurableEquiv (S : Finset ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    S ≃ᵐ (S.image fun x : ℝ ↦ a * x + b) where
  toFun x := ⟨a * x.1 + b, Finset.mem_image_of_mem _ x.2⟩
  invFun y := ⟨(y.1 - b) / a, by
    obtain ⟨x, hxS, hxy⟩ := Finset.mem_image.1 y.2
    rwa [← hxy, add_sub_cancel_right, mul_div_cancel_left₀ x ha]⟩
  left_inv x := Subtype.ext (by field_simp [ha]; ring)
  right_inv y := Subtype.ext (by field_simp [ha]; ring)
  measurable_toFun := by fun_prop
  measurable_invFun := by fun_prop

/-- Coordinate affine transformation $x \mapsto a x + b$ applied to a finite-support real random
variable $U : \Omega \to S$. -/
noncomputable def affineRescaleRV {Ω : Type*} {S : Finset ℝ} {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (U : Ω → S) : Ω → (S.image fun x : ℝ ↦ a * x + b) :=
  affineFinsetMeasurableEquiv S ha b ∘ U

/-- Pointwise real value of `affineRescaleRV ha b U` is `a * (U ω : ℝ) + b`. -/
@[simp] theorem affineRescaleRV_coe {Ω : Type*} {S : Finset ℝ} {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (U : Ω → S) (ω : Ω) : (affineRescaleRV ha b U ω : ℝ) = a * (U ω : ℝ) + b := (rfl)

/-- Scale-and-translation invariance of symmetrical uncertainty ($SU$) for non-zero scales
$a_1, a_2 \ne 0$ and arbitrary shifts $b_1, b_2 \in \mathbb{R}$. -/
theorem symUncertainty_affine_invariance {Ω : Type*} [MeasurableSpace Ω] {S₁ S₂ : Finset ℝ}
    {a₁ a₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (b₁ b₂ : ℝ) {X : Ω → S₁} {Y : Ω → S₂}
    {P : Measure Ω} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    symUncertainty (affineRescaleRV ha₁ b₁ X) (affineRescaleRV ha₂ b₂ Y) P =
      symUncertainty X Y P :=
  symUncertainty_comp_equiv (affineFinsetMeasurableEquiv S₁ ha₁ b₁)
    (affineFinsetMeasurableEquiv S₂ ha₂ b₂) hX hY

/-- Scale-and-translation invariance of multivariate symmetrical uncertainty ($MSU$) under
coordinatewise transformations $x \mapsto a_i x + b_i$ with $a_i \ne 0$. -/
theorem multivariateSymUncertainty_affine_invariance {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] {S : ι → Finset ℝ} {a b : ι → ℝ} (ha : ∀ i : ι, a i ≠ 0)
    {X : ∀ i : ι, Ω → S i} {P : Measure Ω} (hX : ∀ i : ι, AEMeasurable (X i) P) :
    multivariateSymUncertainty (fun i ↦ affineRescaleRV (ha i) (b i) (X i)) P =
      multivariateSymUncertainty X P :=
  multivariateSymUncertainty_comp_equiv
    (fun i ↦ affineFinsetMeasurableEquiv (S i) (ha i) (b i)) hX

end AffineInvariance

end Papers.arxiv_2403_18685

end
