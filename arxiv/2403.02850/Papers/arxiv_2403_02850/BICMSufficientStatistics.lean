module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gastón De Boni Rovella, Meryem Benammar,
   Tarik Benaddi, Hugo Meric, "Scalable Syndrome-based Neural Decoders for Bit-Interleaved Coded
   Modulations", arXiv:2403.02850 (v1), https://arxiv.org/abs/2403.02850. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2403_02850.QAM16Analysis
public import Papers.arxiv_2403_02850.SufficientStatistics

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General BICM Sufficient Statistics via Bit-LLR Radon–Nikodym Consistency (Theorem 2)

This module proves Theorem 2 (`\label{thm:sufficient_statistic}`, Eq. (15)) from Section III-C of
De Boni Rovella et al. (`arXiv:2403.02850v1`) unconditionally for **every** constellation labeling
(including asymmetric constellations such as 16-QAM where reliabilities $|\boldsymbol{L}|$ depend on
the transmitted codeword $\boldsymbol{C}$), strictly inside `namespace Papers.«arxiv-2403.02850»`:

1. **Exact bit-LLR Radon–Nikodym consistency (`posLLRMeasure_zero_eq_withDensity_exp`,
   `bicmLLRChannelMeasure_llrConsistent`)**: Under `bitLLR C σSq s` and `awgnLLRKernel C σSq`,
   $P_{L|C}(\cdot|0) = P_{L|C}(\cdot|1).\mathrm{withDensity}(l \mapsto e^l)$ for every
   `C : ConstellationLabeling m` and $\sigma^2 > 0$.
2. **Posterior Markov kernel & Theorem 2 (`bicmPosteriorKernel`,
   `llrConsistent_sufficient_statistic`, `bicm_sufficient_statistic`)**: Factorization of the joint
   LLR likelihood into a symmetrized reference product measure times an explicit posterior
   dependent solely on $(|\boldsymbol{l}|, \mathrm{H}\boldsymbol{l}^b)$, yielding both
   `condDistrib` sufficiency and `ProbabilityTheory.CondIndepFun`.
3. **16-QAM instantiations (`qam16_sufficient_statistic`,
   `qam16Normalized_sufficient_statistic`)**: Unconditional Theorem 2 Eq. (15) for parameterized
   and unit-energy normalized 16-QAM Gray BICM.

## Main declarations

- `Papers.«arxiv-2403.02850».posLLRMeasure_zero_eq_withDensity_exp`,
  `Papers.«arxiv-2403.02850».bicmLLRChannelMeasure_llrConsistent`
- `Papers.«arxiv-2403.02850».llrBitDensity`,
  `Papers.«arxiv-2403.02850».bicmPosteriorPMF`,
  `Papers.«arxiv-2403.02850».bicmPosteriorKernel`
- `Papers.«arxiv-2403.02850».llrConsistent_sufficient_statistic`,
  `Papers.«arxiv-2403.02850».bicm_sufficient_statistic`,
  `Papers.«arxiv-2403.02850».qam16_sufficient_statistic`,
  `Papers.«arxiv-2403.02850».qam16Normalized_sufficient_statistic`

## Source correspondence

From `ICMLCN_v2.tex` (`arXiv:2403.02850v1`):
- Section III-C (`\label{sec:SBND-BICM}`), Theorem 2 (`\label{thm:sufficient_statistic}`, Eq. (15))
  for arbitrary higher-order BICM constellations including 16-QAM (Section II-B.2, Appendix A).

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv-2403.02850/SyndromeCounterexample.lean`
regarding Appendix B lines 397–400: while the Appendix B deduction via unconditional independence
fails under codeword-dependent reliabilities, Theorem 2 Eq. (15) holds unconditionally for exact
BICM bit-LLR channels via Radon–Nikodym consistency.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2403_02850

section BICMSufficientStatistics

variable {m n k : ℕ}

private lemma lintegral_finset_sum_fun {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ x ∈ S, Measurable (f x)) :
    (∫⁻ a, ∑ x ∈ S, f x a ∂μ) = ∑ x ∈ S, ∫⁻ a, f x a ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hsum : (fun y ↦ ∑ x ∈ insert a t, f x y) = fun y ↦ f a y + ∑ x ∈ t, f x y := by
      ext y; simp [Finset.sum_insert ha]
    rw [hsum, lintegral_add_left (hf a (Finset.mem_insert_self a t)),
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx), Finset.sum_insert ha]

private lemma ofReal_finset_prod {ι : Type*} (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    ENNReal.ofReal (∏ i ∈ S, f i) = ∏ i ∈ S, ENNReal.ofReal (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.ofReal_mul (hf a (Finset.mem_insert_self a t)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Position-level Radon–Nikodym consistency for bit-LLRs: pushing forward `posChannelMeasure` for
bit `0` along `bitLLR` yields `withDensity (ENNReal.ofReal ∘ Real.exp)` of the bit `1` pushforward.
-/
theorem posLLRMeasure_zero_eq_withDensity_exp (C : ConstellationLabeling m)
    {σSq : ℝ} (hσ : 0 < σSq) (s : Fin m) :
    (posChannelMeasure C σSq s 0).map (bitLLR C σSq s) =
      ((posChannelMeasure C σSq s 1).map (bitLLR C σSq s)).withDensity
        (fun l ↦ ENNReal.ofReal (Real.exp l)) := by
  let f : ℂ → ℝ := bitLLR C σSq s
  have hf : Measurable f := measurable_bitLLR C σSq s
  have hexp_m : Measurable (fun l : ℝ ↦ ENNReal.ofReal (Real.exp l)) :=
    Real.continuous_exp.measurable.ennreal_ofReal
  ext A hA
  rw [Measure.map_apply hf hA, withDensity_apply _ hA,
    setLIntegral_map hA hexp_m hf,
    posChannelMeasure_eq_withDensity C hσ s 0, withDensity_apply _ (hf hA),
    posChannelMeasure_eq_withDensity C hσ s 1]
  have hwd := setLIntegral_withDensity_eq_setLIntegral_mul volume
    (measurable_posChannelPDF C σSq s 1).ennreal_ofReal (hexp_m.comp hf) (hf hA)
  change _ = ∫⁻ y in f ⁻¹' A, ((fun l ↦ ENNReal.ofReal (Real.exp l)) ∘ f) y
    ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (posChannelPDF C σSq s 1 y)))
  rw [hwd]
  refine setLIntegral_congr_fun (hf hA) fun y _ ↦ ?_
  have hp0 : 0 < posChannelPDF C σSq s 0 y := posChannelPDF_pos C hσ s 0 y
  have hp1 : 0 < posChannelPDF C σSq s 1 y := posChannelPDF_pos C hσ s 1 y
  have hpdf : posChannelPDF C σSq s 1 y * Real.exp (f y) = posChannelPDF C σSq s 0 y := by
    change posChannelPDF C σSq s 1 y *
        Real.exp (Real.log (posChannelPDF C σSq s 0 y) - Real.log (posChannelPDF C σSq s 1 y)) =
      posChannelPDF C σSq s 0 y
    rw [Real.exp_sub, Real.exp_log hp0, Real.exp_log hp1]
    field_simp [hp1.ne']
  rw [Pi.mul_apply, Function.comp_apply, ← ENNReal.ofReal_mul (posChannelPDF_nonneg C σSq s 1 y),
    hpdf]

private lemma bicmLLRChannelMeasure_awgn_eq_sum_pos (C : ConstellationLabeling m)
    (σSq : ℝ) (c : ZMod 2) :
    bicmLLRChannelMeasure C (awgnLLRKernel C σSq) c =
      (m : ℝ≥0∞)⁻¹ • Measure.sum (fun s : Fin m ↦
        (posChannelMeasure C σSq s c).map (bitLLR C σSq s)) := by
  ext A hA
  rw [bicmLLRChannelMeasure_def, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  refine congrArg _ (tsum_congr fun s ↦ ?_)
  rw [Measure.map_apply (measurable_bitLLR C σSq s) hA, posChannelMeasure_def,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.sum_apply _ (measurable_bitLLR C σSq s hA), Measure.sum_apply _ hA]
  refine congrArg _ (tsum_congr fun x ↦ ?_)
  rw [awgnLLRKernel_def, Measure.map_apply (measurable_bitLLR C σSq s) hA]

/-- Exact Radon–Nikodym consistency of the single-letter BICM bit-LLR channel for every
`ConstellationLabeling m` and $\sigma^2 > 0$: $P_{L|C}(\cdot|0)$ has density $e^l$ with respect
to $P_{L|C}(\cdot|1)$. -/
theorem bicmLLRChannelMeasure_llrConsistent (C : ConstellationLabeling m)
    {σSq : ℝ} (hσ : 0 < σSq) :
    bicmLLRChannelMeasure C (awgnLLRKernel C σSq) 0 =
      (bicmLLRChannelMeasure C (awgnLLRKernel C σSq) 1).withDensity
        (fun l ↦ ENNReal.ofReal (Real.exp l)) := by
  have hexp_m : Measurable (fun l : ℝ ↦ ENNReal.ofReal (Real.exp l)) :=
    Real.continuous_exp.measurable.ennreal_ofReal
  ext A hA
  rw [bicmLLRChannelMeasure_awgn_eq_sum_pos C σSq 0,
    bicmLLRChannelMeasure_awgn_eq_sum_pos C σSq 1,
    withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_smul_measure, lintegral_sum_measure,
    smul_apply, smul_eq_mul, Measure.sum_apply _ hA]
  refine congrArg ((m : ℝ≥0∞)⁻¹ * ·) (tsum_congr fun s ↦ ?_)
  rw [lintegral_indicator hA, ← withDensity_apply _ hA,
    ← posLLRMeasure_zero_eq_withDensity_exp C hσ s]

/-- Single-letter conditional bit density $(1 + e^{-|l|})^{-1}$ when $c = l^b$ and
$e^{-|l|}(1 + e^{-|l|})^{-1}$ when $c \neq l^b$ with respect to the symmetrized mixture
$P_{L|C}(\cdot|0) + P_{L|C}(\cdot|1)$. -/
noncomputable def llrBitDensity (c : ZMod 2) (l : ℝ) : ℝ :=
  if llrHardDecision l = c then (1 + Real.exp (-|l|))⁻¹
  else Real.exp (-|l|) * (1 + Real.exp (-|l|))⁻¹

@[fun_prop]
theorem measurable_llrBitDensity (c : ZMod 2) : Measurable (llrBitDensity c) := by
  unfold llrBitDensity
  have hexp : Measurable (fun l : ℝ ↦ Real.exp (-|l|)) :=
    Real.continuous_exp.measurable.comp (continuous_abs.measurable.neg)
  have hden : Measurable (fun l : ℝ ↦ (1 + Real.exp (-|l|))⁻¹) :=
    (measurable_const.add hexp).inv
  exact Measurable.ite (measurable_llrHardDecision (measurableSet_singleton c))
    hden (hexp.mul hden)

theorem llrBitDensity_nonneg (c : ZMod 2) (l : ℝ) : 0 ≤ llrBitDensity c l := by
  unfold llrBitDensity
  split_ifs <;> positivity

theorem llrBitDensity_pos (c : ZMod 2) (l : ℝ) : 0 < llrBitDensity c l := by
  unfold llrBitDensity
  split_ifs <;> positivity

theorem llrBitDensity_le_one (c : ZMod 2) (l : ℝ) : llrBitDensity c l ≤ 1 := by
  unfold llrBitDensity
  have hexp : 0 < Real.exp (-|l|) := Real.exp_pos (-|l|)
  have hden : 1 ≤ 1 + Real.exp (-|l|) := by linarith
  split_ifs
  · exact inv_le_one_of_one_le₀ hden
  · rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith

theorem llrBitDensity_zero_eq (l : ℝ) :
    llrBitDensity 0 l = Real.exp l * (1 + Real.exp l)⁻¹ := by
  unfold llrBitDensity
  have hden : 0 < 1 + Real.exp l := by positivity
  by_cases hl : l < 0
  · have hhd : llrHardDecision l = 1 := (llrHardDecision_eq_one_iff l).mpr hl
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [hhd, h10, ↓reduceIte, abs_of_neg hl, neg_neg]
  · have hle : 0 ≤ l := not_lt.mp hl
    have hhd : llrHardDecision l = 0 := (llrHardDecision_eq_zero_iff l).mpr hle
    have hden' : 0 < 1 + Real.exp (-l) := by positivity
    simp only [hhd, ↓reduceIte, abs_of_nonneg hle]
    have hmul : Real.exp l * (1 + Real.exp (-l)) = 1 + Real.exp l := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
    field_simp [hden'.ne', hden.ne']
    linarith

theorem llrBitDensity_one_eq (l : ℝ) :
    llrBitDensity 1 l = (1 + Real.exp l)⁻¹ := by
  unfold llrBitDensity
  have hden : 0 < 1 + Real.exp l := by positivity
  by_cases hl : l < 0
  · have hhd : llrHardDecision l = 1 := (llrHardDecision_eq_one_iff l).mpr hl
    simp only [hhd, ↓reduceIte, abs_of_neg hl, neg_neg]
  · have hle : 0 ≤ l := not_lt.mp hl
    have hhd : llrHardDecision l = 0 := (llrHardDecision_eq_zero_iff l).mpr hle
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have hden' : 0 < 1 + Real.exp (-l) := by positivity
    simp only [hhd, h01, ↓reduceIte, abs_of_nonneg hle]
    have hmul : Real.exp (-l) * (1 + Real.exp l) = 1 + Real.exp (-l) := by
      rw [mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]
    field_simp [hden'.ne', hden.ne']
    linarith

private lemma llrConsistent_eq_withDensity (K : ZMod 2 → Measure ℝ)
    (hRN : K 0 = (K 1).withDensity (fun l ↦ ENNReal.ofReal (Real.exp l))) (c : ZMod 2) :
    let ν : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (K 0 + K 1)
    K c = ν.withDensity (fun l ↦ ENNReal.ofReal (2 * llrBitDensity c l)) := by
  intro ν
  have hν_eq : ν = (K 1).withDensity (fun l ↦ ENNReal.ofReal (2⁻¹ * (Real.exp l + 1))) := by
    have hadd : K 0 + K 1 = (K 1).withDensity (fun l ↦ ENNReal.ofReal (Real.exp l + 1)) := by
      rw [hRN]
      have h1 : (K 1).withDensity (fun _ ↦ (1 : ℝ≥0∞)) = K 1 := withDensity_one
      nth_rw 2 [← h1]
      rw [← withDensity_add_right _ measurable_const]
      congr 1; ext l
      simp [ENNReal.ofReal_add (Real.exp_pos l).le zero_le_one]
    dsimp only [ν]
    rw [hadd,
      ← withDensity_smul (2 : ℝ≥0∞)⁻¹ (Real.continuous_exp.measurable.add_const 1).ennreal_ofReal]
    refine withDensity_congr_ae (ae_of_all _ fun l ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹ : ℝ) by
        rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by norm_num)]
  rw [hν_eq, ← withDensity_mul (K 1)
    ((Real.continuous_exp.measurable.add_const 1).const_mul _).ennreal_ofReal
    ((measurable_llrBitDensity c).const_mul 2).ennreal_ofReal]
  have hprod_eq :
      (fun l : ℝ ↦ ENNReal.ofReal (2⁻¹ * (Real.exp l + 1))) *
        (fun l : ℝ ↦ ENNReal.ofReal (2 * llrBitDensity c l)) =
      fun l ↦ ENNReal.ofReal ((Real.exp l + 1) * llrBitDensity c l) := by
    ext l
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hprod_eq]
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · rw [hRN]
    refine withDensity_congr_ae (ae_of_all _ fun l ↦ ?_)
    simp only [llrBitDensity_zero_eq]
    have hden : Real.exp l + 1 ≠ 0 := by positivity
    have hid : (Real.exp l + 1) * (Real.exp l * (1 + Real.exp l)⁻¹) = Real.exp l := by
      field_simp [hden]; ring
    rw [hid]
  · conv_lhs => rw [← withDensity_one (μ := K 1)]
    refine withDensity_congr_ae (ae_of_all _ fun l ↦ ?_)
    simp only [llrBitDensity_one_eq]
    have hden : Real.exp l + 1 ≠ 0 := by positivity
    have hid : (Real.exp l + 1) * (1 + Real.exp l)⁻¹ = 1 := by
      field_simp [hden]; ring
    rw [hid, Pi.one_apply, ENNReal.ofReal_one]

private lemma measure_pi_llrConsistent_eq_withDensity
    (K : ZMod 2 → Measure ℝ) [∀ c, IsProbabilityMeasure (K c)]
    (hRN : K 0 = (K 1).withDensity (fun l ↦ ENNReal.ofReal (Real.exp l)))
    (c : Fin n → ZMod 2) :
    let ν : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (K 0 + K 1)
    Measure.pi (fun i : Fin n ↦ K (c i)) =
      (Measure.pi fun _ : Fin n ↦ ν).withDensity
        (fun l ↦ ENNReal.ofReal (∏ i : Fin n, 2 * llrBitDensity (c i) (l i))) := by
  intro ν
  classical
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]
    rw [smul_apply, smul_eq_mul, add_apply, measure_univ, measure_univ,
      one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  have hK : ∀ b : ZMod 2, K b = ν.withDensity (fun t ↦ ENNReal.ofReal (2 * llrBitDensity b t)) :=
    fun b ↦ llrConsistent_eq_withDensity K hRN b
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  let g : Fin n → ℝ → ℝ := fun i ↦ (s i).indicator (fun t ↦ 2 * llrBitDensity (c i) t)
  have hg_m : ∀ i, Measurable (g i) := fun i ↦
    ((measurable_llrBitDensity (c i)).const_mul 2).indicator (hs i)
  have hg_nonneg : ∀ i t, 0 ≤ g i t := fun i t ↦ by
    dsimp [g]; rw [Set.indicator_apply]; split_ifs
    · exact mul_nonneg zero_le_two (llrBitDensity_nonneg _ _)
    · exact le_rfl
  have hg_int : ∀ i, Integrable (g i) ν := fun i ↦
    Integrable.of_bound (hg_m i).aestronglyMeasurable 2 (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (hg_nonneg i t)]
      dsimp [g]; rw [Set.indicator_apply]; split_ifs
      · linarith [llrBitDensity_le_one (c i) t]
      · norm_num)
  have hpi_int : Integrable (fun l : Fin n → ℝ ↦ ∏ i : Fin n, g i (l i))
      (Measure.pi fun _ : Fin n ↦ ν) :=
    Integrable.fin_nat_prod hg_int
  have hind_eq :
      (Set.univ.pi s).indicator
          (fun l : Fin n → ℝ ↦ ENNReal.ofReal (∏ i : Fin n, 2 * llrBitDensity (c i) (l i))) =
        fun l ↦ ENNReal.ofReal (∏ i : Fin n, g i (l i)) := by
    ext l
    by_cases hl : l ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hl]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (Set.indicator_of_mem (hl i trivial) (fun t ↦ 2 * llrBitDensity (c i) t)).symm
    · rw [Set.indicator_of_notMem hl]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hl
      obtain ⟨i₀, hi₀⟩ := hl
      have hprod0 : ∏ i : Fin n, g i (l i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
      rw [hprod0, ENNReal.ofReal_zero]
  rw [hind_eq, ← ofReal_integral_eq_lintegral_ofReal hpi_int
      (ae_of_all _ fun l ↦ Finset.prod_nonneg fun i _ ↦ hg_nonneg i (l i)),
    MeasureTheory.integral_fin_nat_prod_eq_prod g,
    ofReal_finset_prod Finset.univ fun i _ ↦ integral_nonneg fun t ↦ hg_nonneg i t]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hg_int i) (ae_of_all _ fun t ↦ hg_nonneg i t)]
  have hg_en : (fun t ↦ ENNReal.ofReal (g i t)) =
      (s i).indicator (fun t ↦ ENNReal.ofReal (2 * llrBitDensity (c i) t)) := by
    ext t; by_cases ht : t ∈ s i <;> simp [g, ht]
  rw [hg_en, lintegral_indicator (hs i), ← withDensity_apply _ (hs i), ← hK (c i)]

/-- Unnormalized bit-LLR likelihood weight of information-bit noise `wU` given reliability
vector `r` and syndrome `s`, independent of the pseudo-inverse bits
$a = \mathrm{A}\boldsymbol{l}^b$. -/
noncomputable def bicmUnnormWeight (bc : BinaryBlockCodeWithPseudoInv n k)
    (r : Fin n → ℝ) (s : Fin (n - k) → ZMod 2) (wU : Fin k → ZMod 2) : ℝ :=
  ∏ i : Fin n,
    if (bc.encode wU + bc.syndromePseudoInvEquiv.symm (s, 0)) i = 0
    then (1 + Real.exp (-r i))⁻¹
    else Real.exp (-r i) * (1 + Real.exp (-r i))⁻¹

theorem bicmUnnormWeight_pos (bc : BinaryBlockCodeWithPseudoInv n k)
    (r : Fin n → ℝ) (s : Fin (n - k) → ZMod 2) (wU : Fin k → ZMod 2) :
    0 < bicmUnnormWeight bc r s wU := by
  unfold bicmUnnormWeight
  refine Finset.prod_pos fun i _ ↦ ?_
  split_ifs <;> positivity

/-- Normalizing partition sum $\sum_{\boldsymbol{w}_u} \mathrm{bicmUnnormWeight}(\boldsymbol{r},
\boldsymbol{s}, \boldsymbol{w}_u)$. -/
noncomputable def bicmPartitionSum (bc : BinaryBlockCodeWithPseudoInv n k)
    (r : Fin n → ℝ) (s : Fin (n - k) → ZMod 2) : ℝ :=
  ∑ wU : Fin k → ZMod 2, bicmUnnormWeight bc r s wU

theorem bicmPartitionSum_pos (bc : BinaryBlockCodeWithPseudoInv n k)
    (r : Fin n → ℝ) (s : Fin (n - k) → ZMod 2) :
    0 < bicmPartitionSum bc r s :=
  Finset.sum_pos (fun wU _ ↦ bicmUnnormWeight_pos bc r s wU) ⟨0, Finset.mem_univ _⟩

/-- Normalized conditional probability mass function of information-bit flip noise
$\boldsymbol{W}_u^b$ given reliability vector $\boldsymbol{r}$ and syndrome $\boldsymbol{s}$. -/
noncomputable def bicmPosteriorPMF (bc : BinaryBlockCodeWithPseudoInv n k)
    (r : Fin n → ℝ) (s : Fin (n - k) → ZMod 2) : PMF (Fin k → ZMod 2) :=
  ⟨fun wU ↦ ENNReal.ofReal (bicmUnnormWeight bc r s wU / bicmPartitionSum bc r s), by
    have hZ : bicmPartitionSum bc r s ≠ 0 := (bicmPartitionSum_pos bc r s).ne'
    have h1 : (∑ wU : Fin k → ZMod 2,
        ENNReal.ofReal (bicmUnnormWeight bc r s wU / bicmPartitionSum bc r s)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun wU _ ↦
          div_nonneg (bicmUnnormWeight_pos bc r s wU).le (bicmPartitionSum_pos bc r s).le,
        ← Finset.sum_div]
      change ENNReal.ofReal (bicmPartitionSum bc r s / bicmPartitionSum bc r s) = 1
      rw [div_self hZ, ENNReal.ofReal_one]
    simpa only [h1] using hasSum_fintype
      (fun wU ↦ ENNReal.ofReal (bicmUnnormWeight bc r s wU / bicmPartitionSum bc r s))⟩

@[simp]
theorem bicmPosteriorPMF_apply (bc : BinaryBlockCodeWithPseudoInv n k)
    (r : Fin n → ℝ) (s : Fin (n - k) → ZMod 2) (wU : Fin k → ZMod 2) :
    bicmPosteriorPMF bc r s wU =
      ENNReal.ofReal (bicmUnnormWeight bc r s wU / bicmPartitionSum bc r s) := rfl

private lemma measurable_bicmUnnormWeight_fst (bc : BinaryBlockCodeWithPseudoInv n k)
    (s : Fin (n - k) → ZMod 2) (wU : Fin k → ZMod 2) :
    Measurable (fun r : Fin n → ℝ ↦ bicmUnnormWeight bc r s wU) := by
  unfold bicmUnnormWeight
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have hexp : Measurable (fun r : Fin n → ℝ ↦ Real.exp (-r i)) :=
    Real.continuous_exp.measurable.comp (measurable_pi_apply i).neg
  have hden : Measurable (fun r : Fin n → ℝ ↦ (1 + Real.exp (-r i))⁻¹) :=
    (measurable_const.add hexp).inv
  split_ifs
  · exact hden
  · exact hexp.mul hden

private lemma measurable_bicmUnnormWeight (bc : BinaryBlockCodeWithPseudoInv n k)
    (wU : Fin k → ZMod 2) :
    Measurable (fun p : (Fin n → ℝ) × (Fin (n - k) → ZMod 2) ↦
      bicmUnnormWeight bc p.1 p.2 wU) := by
  classical
  have hfun : (fun p : (Fin n → ℝ) × (Fin (n - k) → ZMod 2) ↦
      bicmUnnormWeight bc p.1 p.2 wU) =
      fun p ↦ ∑ s : Fin (n - k) → ZMod 2,
        if p.2 = s then bicmUnnormWeight bc p.1 s wU else 0 := by
    ext ⟨r, s⟩; simp
  rw [hfun]
  refine Finset.measurable_sum _ fun s _ ↦ Measurable.ite ?_ ?_ measurable_const
  · exact measurable_snd (measurableSet_singleton s)
  · exact (measurable_bicmUnnormWeight_fst bc s wU).comp measurable_fst

private lemma measurable_bicmPartitionSum (bc : BinaryBlockCodeWithPseudoInv n k) :
    Measurable (fun p : (Fin n → ℝ) × (Fin (n - k) → ZMod 2) ↦
      bicmPartitionSum bc p.1 p.2) :=
  Finset.measurable_sum _ fun wU _ ↦ measurable_bicmUnnormWeight bc wU

/-- Markov kernel mapping $(|\boldsymbol{l}|, \mathrm{H}\boldsymbol{l}^b)$ to the posterior
distribution `bicmPosteriorPMF bc r s` on information-bit flip noise $\boldsymbol{W}_u^b$. -/
noncomputable def bicmPosteriorKernel (bc : BinaryBlockCodeWithPseudoInv n k) :
    Kernel ((Fin n → ℝ) × (Fin (n - k) → ZMod 2)) (Fin k → ZMod 2) where
  toFun p := (bicmPosteriorPMF bc p.1 p.2).toMeasure
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun E _ ↦ ?_
    have hsum : (fun p : (Fin n → ℝ) × (Fin (n - k) → ZMod 2) ↦
        (bicmPosteriorPMF bc p.1 p.2).toMeasure E) =
        fun p ↦ ∑ wU ∈ (Finset.univ.filter (· ∈ E)),
          ENNReal.ofReal (bicmUnnormWeight bc p.1 p.2 wU / bicmPartitionSum bc p.1 p.2) := by
      ext ⟨r, s⟩
      rw [PMF.toMeasure_apply_fintype, Finset.sum_filter]
      refine Finset.sum_congr rfl fun wU _ ↦ ?_
      simp [Set.indicator_apply]
    rw [hsum]
    exact Finset.measurable_sum _ fun wU _ ↦
      ((measurable_bicmUnnormWeight bc wU).div (measurable_bicmPartitionSum bc)).ennreal_ofReal

instance instIsMarkovKernelBicmPosteriorKernel (bc : BinaryBlockCodeWithPseudoInv n k) :
    IsMarkovKernel (bicmPosteriorKernel bc) :=
  ⟨fun p ↦ by
    change IsProbabilityMeasure (bicmPosteriorPMF bc p.1 p.2).toMeasure
    infer_instance⟩

private lemma prod_llrBitDensity_eq_bicmUnnormWeight
    (bc : BinaryBlockCodeWithPseudoInv n k) (l : Fin n → ℝ) (wU : Fin k → ZMod 2) :
    (∏ i : Fin n,
        2 * llrBitDensity (bc.encode (bc.pseudoInv (vecHardDecision l) + wU) i) (l i)) =
      (2 : ℝ) ^ n *
        bicmUnnormWeight bc (vecReliability l) (bc.parityCheck (vecHardDecision l)) wU := by
  have hde : vecHardDecision l =
      bc.encode (bc.pseudoInv (vecHardDecision l)) +
        bc.syndromePseudoInvEquiv.symm (bc.parityCheck (vecHardDecision l), 0) := by
    conv_lhs => rw [← bc.syndromePseudoInvEquiv.symm_apply_apply (vecHardDecision l)]
    exact bc.syndromePseudoInvEquiv_symm_eq_encode_add _ _
  have hterm : ∀ i : Fin n,
      2 * llrBitDensity (bc.encode (bc.pseudoInv (vecHardDecision l) + wU) i) (l i) =
        2 * (if (bc.encode wU +
              bc.syndromePseudoInvEquiv.symm (bc.parityCheck (vecHardDecision l), 0)) i = 0
            then (1 + Real.exp (-(vecReliability l) i))⁻¹
            else Real.exp (-(vecReliability l) i) * (1 + Real.exp (-(vecReliability l) i))⁻¹) := by
    intro i
    congr 1
    simp only [llrBitDensity, vecReliability_apply, llrReliability_def]
    have hiff : llrHardDecision (l i) =
          bc.encode (bc.pseudoInv (vecHardDecision l) + wU) i ↔
        (bc.encode wU +
          bc.syndromePseudoInvEquiv.symm (bc.parityCheck (vecHardDecision l), 0)) i = 0 := by
      have hli : llrHardDecision (l i) =
          bc.encode (bc.pseudoInv (vecHardDecision l)) i +
            bc.syndromePseudoInvEquiv.symm (bc.parityCheck (vecHardDecision l), 0) i := by
        simpa using congrFun hde i
      rw [hli, LinearMap.map_add, Pi.add_apply, add_left_cancel_iff, Pi.add_apply,
        CharTwo.add_eq_zero, eq_comm]
    by_cases h : (bc.encode wU +
        bc.syndromePseudoInvEquiv.symm (bc.parityCheck (vecHardDecision l), 0)) i = 0
    · have h1 := hiff.mpr h
      simp only [h, h1, ↓reduceIte]
    · have h1 := mt hiff.mp h
      simp only [h, h1, ↓reduceIte]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rfl

private lemma lintegral_uniformMessageMeasure {k : ℕ} (g : (Fin k → ZMod 2) → ℝ≥0∞) :
    ∫⁻ u, g u ∂(uniformMessageMeasure k) =
      ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ * ∑ u : Fin k → ZMod 2, g u := by
  rw [lintegral_fintype]
  simp_rw [uniformMessageMeasure_singleton, mul_comm (g _), ← Finset.mul_sum]

/-- Sufficient-statistic theorem for any memoryless product bit-LLR channel satisfying exact
Radon–Nikodym consistency $P_{L|C}(\cdot|0) = P_{L|C}(\cdot|1).\mathrm{withDensity}(e^l)$, without
requiring output symmetry `(K 0).map (-·) = K 1`: both conditional independence and exact
`condDistrib` sufficiency hold unconditionally on `symmLLRJointMeasure bc K`. -/
theorem llrConsistent_sufficient_statistic (bc : BinaryBlockCodeWithPseudoInv n k)
    (K : ZMod 2 → Measure ℝ) [∀ c, IsProbabilityMeasure (K c)]
    (hRN : K 0 = (K 1).withDensity (fun l ↦ ENNReal.ofReal (Real.exp l))) :
    let μ := symmLLRJointMeasure bc K
    let W_u : (Fin k → ZMod 2) × (Fin n → ℝ) → Fin k → ZMod 2 :=
      fun ω ↦ bc.messageBitFlipNoise (vecHardDecision ω.2 + bc.encode ω.1)
    let RS : (Fin k → ZMod 2) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin (n - k) → ZMod 2) :=
      fun ω ↦ (vecReliability ω.2, bc.parityCheck (vecHardDecision ω.2))
    let A : (Fin k → ZMod 2) × (Fin n → ℝ) → Fin k → ZMod 2 :=
      fun ω ↦ bc.pseudoInv (vecHardDecision ω.2)
    (A ⟂ᵢ[RS, measurable_vecReliability.comp measurable_snd |>.prodMk
        ((Measurable.of_discrete.comp measurable_vecHardDecision).comp measurable_snd); μ] W_u) ∧
      ∀ᵐ l ∂(μ.map Prod.snd), condDistrib W_u Prod.snd μ l = condDistrib W_u RS μ
        (vecReliability l, bc.parityCheck (vecHardDecision l)) := by
  classical
  intro μ W_u RS A
  let ν : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (K 0 + K 1)
  let νPi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
  let rsL : (Fin n → ℝ) → (Fin n → ℝ) × (Fin (n - k) → ZMod 2) :=
    fun l ↦ (vecReliability l, bc.parityCheck (vecHardDecision l))
  let κ : Kernel ((Fin n → ℝ) × (Fin (n - k) → ZMod 2)) (Fin k → ZMod 2) :=
    bicmPosteriorKernel bc
  have hrsL : Measurable rsL :=
    measurable_vecReliability.prodMk (Measurable.of_discrete.comp measurable_vecHardDecision)
  have hRS_m : Measurable RS := hrsL.comp measurable_snd
  have hWu_m : Measurable W_u :=
    Measurable.of_discrete.comp
      ((measurable_vecHardDecision.comp measurable_snd).add
        (Measurable.of_discrete.comp measurable_fst))
  have hA_m : Measurable A := Measurable.of_discrete.comp measurable_vecHardDecision |>.comp
    measurable_snd
  have hWu_eq : ∀ (u : Fin k → ZMod 2) (l : Fin n → ℝ),
      W_u (u, l) = bc.pseudoInv (vecHardDecision l) + u := fun u l ↦ by
    change bc.messageBitFlipNoise (vecHardDecision l + bc.encode u) = _
    rw [bc.messageBitFlipNoise_def, LinearMap.map_add, bc.pseudoInv_encode]
  have hpush : ∀ E : Set ((Fin n → ℝ) × (Fin k → ZMod 2)), MeasurableSet E →
      μ.map (fun ω ↦ (ω.2, W_u ω)) E =
        ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ * ∫⁻ l, (κ (rsL l)) (Prod.mk l ⁻¹' E) *
          ENNReal.ofReal ((2 : ℝ) ^ n * bicmPartitionSum bc (rsL l).1 (rsL l).2) ∂νPi := by
    intro E hE
    dsimp only [μ]
    rw [Measure.map_apply (measurable_snd.prodMk hWu_m) hE, symmLLRJointMeasure_def,
      Measure.compProd_apply ((measurable_snd.prodMk hWu_m) hE), lintegral_uniformMessageMeasure]
    congr 1
    have hterm : ∀ u : Fin k → ZMod 2,
        (symmLLRKernel bc K u) (Prod.mk u ⁻¹' ((fun ω ↦ (ω.2, W_u ω)) ⁻¹' E)) =
          ∫⁻ l, ((fun l ↦ (l, bc.pseudoInv (vecHardDecision l) + u)) ⁻¹' E).indicator
              (fun l ↦ ENNReal.ofReal (∏ i : Fin n, 2 * llrBitDensity (bc.encode u i) (l i)))
              l ∂νPi := by
      intro u
      have hpre : Prod.mk u ⁻¹' ((fun ω ↦ (ω.2, W_u ω)) ⁻¹' E) =
          (fun l ↦ (l, bc.pseudoInv (vecHardDecision l) + u)) ⁻¹' E := by
        ext l; simp [hWu_eq u l]
      have hm_set : MeasurableSet
          ((fun l : Fin n → ℝ ↦ (l, bc.pseudoInv (vecHardDecision l) + u)) ⁻¹' E) :=
        (measurable_id.prodMk (Measurable.of_discrete.comp measurable_vecHardDecision |>.add
          measurable_const)) hE
      rw [hpre]
      change (Measure.pi fun i : Fin n ↦ K (bc.encode u i)) _ = _
      rw [measure_pi_llrConsistent_eq_withDensity K hRN (bc.encode u),
        withDensity_apply _ hm_set, lintegral_indicator hm_set]
    simp_rw [hterm]
    have htm : ∀ u ∈ (Finset.univ : Finset (Fin k → ZMod 2)),
        Measurable (fun l : Fin n → ℝ ↦
          ((fun l ↦ (l, bc.pseudoInv (vecHardDecision l) + u)) ⁻¹' E).indicator
            (fun l ↦ ENNReal.ofReal (∏ i : Fin n, 2 * llrBitDensity (bc.encode u i) (l i)))
            l) := fun u _ ↦ by
      have hm_set : MeasurableSet
          ((fun l : Fin n → ℝ ↦ (l, bc.pseudoInv (vecHardDecision l) + u)) ⁻¹' E) :=
        (measurable_id.prodMk (Measurable.of_discrete.comp measurable_vecHardDecision |>.add
          measurable_const)) hE
      have hd_m : Measurable (fun l : Fin n → ℝ ↦
          ENNReal.ofReal (∏ i : Fin n, 2 * llrBitDensity (bc.encode u i) (l i))) :=
        (Finset.measurable_prod _ fun i _ ↦
          ((measurable_llrBitDensity (bc.encode u i)).comp
            (measurable_pi_apply i)).const_mul 2).ennreal_ofReal
      exact hd_m.indicator hm_set
    rw [← lintegral_finset_sum_fun Finset.univ htm]
    refine lintegral_congr_ae (ae_of_all _ fun l ↦ ?_)
    let e : (Fin k → ZMod 2) ≃ (Fin k → ZMod 2) :=
      { toFun := fun wU ↦ bc.pseudoInv (vecHardDecision l) + wU
        invFun := fun u ↦ bc.pseudoInv (vecHardDecision l) + u
        left_inv := fun wU ↦ zmod2_vec_add_cancel_left _ _
        right_inv := fun u ↦ zmod2_vec_add_cancel_left _ _ }
    dsimp only
    rw [← e.sum_comp]
    have hsum_wU :
        (∑ wU : Fin k → ZMod 2,
            ((fun l' ↦ (l', bc.pseudoInv (vecHardDecision l') + e wU)) ⁻¹' E).indicator
              (fun l' ↦
                ENNReal.ofReal (∏ i : Fin n, 2 * llrBitDensity (bc.encode (e wU) i) (l' i)))
              l) =
          (∑ wU : Fin k → ZMod 2,
            if wU ∈ Prod.mk l ⁻¹' E then (bicmPosteriorPMF bc (rsL l).1 (rsL l).2) wU else 0) *
            ENNReal.ofReal ((2 : ℝ) ^ n * bicmPartitionSum bc (rsL l).1 (rsL l).2) := by
      have hmul_sum :
          (∑ wU : Fin k → ZMod 2,
              if wU ∈ Prod.mk l ⁻¹' E
              then (bicmPosteriorPMF bc (rsL l).1 (rsL l).2) wU
              else 0) *
            ENNReal.ofReal ((2 : ℝ) ^ n * bicmPartitionSum bc (rsL l).1 (rsL l).2) =
          ∑ wU : Fin k → ZMod 2,
            (if wU ∈ Prod.mk l ⁻¹' E
              then (bicmPosteriorPMF bc (rsL l).1 (rsL l).2) wU *
                ENNReal.ofReal ((2 : ℝ) ^ n * bicmPartitionSum bc (rsL l).1 (rsL l).2)
              else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun wU _ ↦ ?_
        split_ifs <;> simp
      rw [hmul_sum]
      refine Finset.sum_congr rfl fun wU _ ↦ ?_
      have he_id : bc.pseudoInv (vecHardDecision l) + e wU = wU := e.left_inv wU
      have hprod_w : (∏ i : Fin n, 2 * llrBitDensity (bc.encode (e wU) i) (l i)) =
          (2 : ℝ) ^ n * bicmUnnormWeight bc (rsL l).1 (rsL l).2 wU :=
        prod_llrBitDensity_eq_bicmUnnormWeight bc l wU
      simp only [Set.indicator_apply, Set.mem_preimage, he_id, hprod_w]
      split_ifs with hw
      · rw [bicmPosteriorPMF_apply, ← ENNReal.ofReal_mul (div_nonneg
            (bicmUnnormWeight_pos _ _ _ _).le (bicmPartitionSum_pos _ _ _).le)]
        congr 1
        have hZ : bicmPartitionSum bc (rsL l).1 (rsL l).2 ≠ 0 :=
          (bicmPartitionSum_pos _ _ _).ne'
        field_simp [hZ]
      · rfl
    rw [hsum_wU]
    congr 1
    change _ = (bicmPosteriorPMF bc (rsL l).1 (rsL l).2).toMeasure (Prod.mk l ⁻¹' E)
    rw [PMF.toMeasure_apply_fintype]
    exact Finset.sum_congr rfl fun wU _ ↦ by simp [Set.indicator_apply]
  have hd_base_m : Measurable (fun l : Fin n → ℝ ↦
      ENNReal.ofReal ((2 : ℝ) ^ n * bicmPartitionSum bc (rsL l).1 (rsL l).2)) :=
    (((measurable_bicmPartitionSum bc).comp hrsL).const_mul _).ennreal_ofReal
  have hd_m : Measurable (fun l : Fin n → ℝ ↦ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal ((2 : ℝ) ^ n * bicmPartitionSum bc (rsL l).1 (rsL l).2)) :=
    hd_base_m.const_mul _
  have hmarg : ∀ F : Set (Fin n → ℝ), MeasurableSet F →
      (μ.map Prod.snd) F = ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ * ∫⁻ l in F,
        ENNReal.ofReal ((2 : ℝ) ^ n * bicmPartitionSum bc (rsL l).1 (rsL l).2) ∂νPi := by
    intro F hF
    have hpre : (fun ω : (Fin k → ZMod 2) × (Fin n → ℝ) ↦ (ω.2, W_u ω)) ⁻¹'
        (F ×ˢ Set.univ) = Prod.snd ⁻¹' F := by
      ext ω; simp
    rw [Measure.map_apply measurable_snd hF, ← hpre,
      ← Measure.map_apply (measurable_snd.prodMk hWu_m) (hF.prod MeasurableSet.univ),
      hpush (F ×ˢ Set.univ) (hF.prod MeasurableSet.univ)]
    congr 1
    rw [← lintegral_indicator hF]
    refine lintegral_congr_ae (ae_of_all _ fun l ↦ ?_)
    have hprod_pre : Prod.mk l ⁻¹' (F ×ˢ (Set.univ : Set (Fin k → ZMod 2))) =
        if l ∈ F then Set.univ else ∅ := by
      ext wU; by_cases hl : l ∈ F <;> simp [hl]
    dsimp only
    rw [hprod_pre]
    by_cases hl : l ∈ F
    · simp only [hl, ↓reduceIte, measure_univ, one_mul, Set.indicator_of_mem]
    · simp only [hl, ↓reduceIte, measure_empty, zero_mul, Set.indicator_of_notMem,
        not_false_eq_true]
  have hdens_eq : μ.map Prod.snd = νPi.withDensity (fun l ↦
      ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal ((2 : ℝ) ^ n * bicmPartitionSum bc (rsL l).1 (rsL l).2)) := by
    ext F hF
    rw [hmarg F hF, withDensity_apply _ hF, lintegral_const_mul _ hd_base_m]
  have hcomp_L : μ.map (fun ω ↦ (ω.2, W_u ω)) = (μ.map Prod.snd) ⊗ₘ (κ.comap rsL hrsL) := by
    ext E hE
    rw [hpush E hE, Measure.compProd_apply hE, hdens_eq]
    have hκ_m : Measurable (fun l : Fin n → ℝ ↦ (κ.comap rsL hrsL) l (Prod.mk l ⁻¹' E)) :=
      Kernel.measurable_kernel_prodMk_left hE
    have hκ0_m : Measurable (fun l : Fin n → ℝ ↦ (κ (rsL l)) (Prod.mk l ⁻¹' E)) := by
      simpa [Kernel.comap_apply] using hκ_m
    have hint_m : Measurable (fun l : Fin n → ℝ ↦
        (κ (rsL l)) (Prod.mk l ⁻¹' E) *
          ENNReal.ofReal ((2 : ℝ) ^ n * bicmPartitionSum bc (rsL l).1 (rsL l).2)) :=
      hκ0_m.mul hd_base_m
    rw [lintegral_withDensity_eq_lintegral_mul νPi hd_m hκ_m, ← lintegral_const_mul _ hint_m]
    refine lintegral_congr_ae (ae_of_all _ fun l ↦ ?_)
    rw [Pi.mul_apply, Kernel.comap_apply]
    dsimp only
    ring
  have hcomp_RS : μ.map (fun ω ↦ (RS ω, W_u ω)) = (μ.map RS) ⊗ₘ κ := by
    ext E hE
    have hmap_comp : μ.map (fun ω ↦ (RS ω, W_u ω)) =
        (μ.map (fun ω ↦ (ω.2, W_u ω))).map (Prod.map rsL id) := by
      rw [Measure.map_map (hrsL.prodMap measurable_id) (measurable_snd.prodMk hWu_m)]
      rfl
    rw [hmap_comp, Measure.map_apply (hrsL.prodMap measurable_id) hE, hcomp_L,
      Measure.compProd_apply ((hrsL.prodMap measurable_id) hE), Measure.compProd_apply hE,
      show μ.map RS = (μ.map Prod.snd).map rsL from (Measure.map_map hrsL measurable_snd).symm,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hrsL]
    rfl
  let ψ : (Fin n → ℝ) → ((Fin n → ℝ) × (Fin (n - k) → ZMod 2)) × (Fin k → ZMod 2) :=
    fun l ↦ (rsL l, bc.pseudoInv (vecHardDecision l))
  have hψ : Measurable ψ := hrsL.prodMk (Measurable.of_discrete.comp measurable_vecHardDecision)
  have hcomp_RSA : μ.map (fun ω ↦ ((RS ω, A ω), W_u ω)) =
      (μ.map (fun ω ↦ (RS ω, A ω))) ⊗ₘ (κ.prodMkRight (Fin k → ZMod 2)) := by
    ext E hE
    have hmap_comp : μ.map (fun ω ↦ ((RS ω, A ω), W_u ω)) =
        (μ.map (fun ω ↦ (ω.2, W_u ω))).map (Prod.map ψ id) := by
      rw [Measure.map_map (hψ.prodMap measurable_id) (measurable_snd.prodMk hWu_m)]
      rfl
    have hmap_marg : μ.map (fun ω ↦ (RS ω, A ω)) = (μ.map Prod.snd).map ψ := by
      rw [Measure.map_map hψ measurable_snd]
      rfl
    rw [hmap_comp, Measure.map_apply (hψ.prodMap measurable_id) hE, hcomp_L,
      Measure.compProd_apply ((hψ.prodMap measurable_id) hE), Measure.compProd_apply hE,
      hmap_marg, lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hψ]
    rfl
  have hcd_L := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    measurable_snd hWu_m hcomp_L
  have hcd_RS := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hRS_m hWu_m hcomp_RS
  have hcd_RSA := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (hRS_m.prodMk hA_m) hWu_m hcomp_RSA
  have hRS_map : μ.map RS = (μ.map Prod.snd).map rsL := (Measure.map_map hrsL measurable_snd).symm
  have hcd_RS_L : ∀ᵐ l ∂(μ.map Prod.snd), condDistrib W_u RS μ (rsL l) = κ (rsL l) := by
    refine ae_of_ae_map hrsL.aemeasurable (p := fun y ↦ condDistrib W_u RS μ y = κ y) ?_
    rw [← hRS_map]
    exact hcd_RS
  have hae_eq : ∀ᵐ l ∂(μ.map Prod.snd),
      condDistrib W_u Prod.snd μ l = condDistrib W_u RS μ (rsL l) := by
    filter_upwards [hcd_L, hcd_RS_L] with l hl1 hl2
    change condDistrib W_u Prod.snd μ l = _ at hl1
    rw [hl1, hl2]; rfl
  have hRSA_map : μ.map RS = (μ.map (fun ω ↦ (RS ω, A ω))).map Prod.fst :=
    (Measure.map_map measurable_fst (hRS_m.prodMk hA_m)).symm
  have hcd_RS_lift : ∀ᵐ p ∂(μ.map (fun ω ↦ (RS ω, A ω))),
      condDistrib W_u RS μ p.1 = κ p.1 := by
    refine ae_of_ae_map measurable_fst.aemeasurable
      (p := fun y ↦ condDistrib W_u RS μ y = κ y) ?_
    rw [← hRSA_map]
    exact hcd_RS
  have hcond : A ⟂ᵢ[RS, hRS_m; μ] W_u := by
    rw [sufficient_statistic_condDistrib_iff hRS_m hA_m hWu_m]
    filter_upwards [hcd_RSA, hcd_RS_lift] with p hp1 hp2
    rw [hp1, Kernel.prodMkRight_apply, Kernel.prodMkRight_apply, hp2]
  exact ⟨hcond, hae_eq⟩

/-- Unconditional sufficient-statistic theorem for arbitrary BICM constellations and binary linear
block codes under exact bit-LLR Radon–Nikodym consistency (without requiring output symmetry). -/
theorem bicm_sufficient_statistic (C : ConstellationLabeling m)
    (bc : BinaryBlockCodeWithPseudoInv n k) {σSq : ℝ} (hσ : 0 < σSq) :
    let μ := symmLLRJointMeasure bc (bicmLLRChannelMeasure C (awgnLLRKernel C σSq))
    let W_u : (Fin k → ZMod 2) × (Fin n → ℝ) → Fin k → ZMod 2 :=
      fun ω ↦ bc.messageBitFlipNoise (vecHardDecision ω.2 + bc.encode ω.1)
    let RS : (Fin k → ZMod 2) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin (n - k) → ZMod 2) :=
      fun ω ↦ (vecReliability ω.2, bc.parityCheck (vecHardDecision ω.2))
    let A : (Fin k → ZMod 2) × (Fin n → ℝ) → Fin k → ZMod 2 :=
      fun ω ↦ bc.pseudoInv (vecHardDecision ω.2)
    (A ⟂ᵢ[RS, measurable_vecReliability.comp measurable_snd |>.prodMk
        ((Measurable.of_discrete.comp measurable_vecHardDecision).comp measurable_snd); μ] W_u) ∧
      ∀ᵐ l ∂(μ.map Prod.snd), condDistrib W_u Prod.snd μ l = condDistrib W_u RS μ
        (vecReliability l, bc.parityCheck (vecHardDecision l)) :=
  llrConsistent_sufficient_statistic bc (bicmLLRChannelMeasure C (awgnLLRKernel C σSq))
    (bicmLLRChannelMeasure_llrConsistent C hσ)

/-- Unconditional sufficient-statistic theorem for parameterized 16-QAM Gray BICM. -/
theorem qam16_sufficient_statistic (bc : BinaryBlockCodeWithPseudoInv n k)
    {a : ℝ} (ha : 0 < a) {σSq : ℝ} (hσ : 0 < σSq) :
    let μ := symmLLRJointMeasure bc
      (bicmLLRChannelMeasure (qam16Constellation a ha)
        (awgnLLRKernel (qam16Constellation a ha) σSq))
    let W_u : (Fin k → ZMod 2) × (Fin n → ℝ) → Fin k → ZMod 2 :=
      fun ω ↦ bc.messageBitFlipNoise (vecHardDecision ω.2 + bc.encode ω.1)
    let RS : (Fin k → ZMod 2) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin (n - k) → ZMod 2) :=
      fun ω ↦ (vecReliability ω.2, bc.parityCheck (vecHardDecision ω.2))
    ∀ᵐ l ∂(μ.map Prod.snd),
      condDistrib W_u Prod.snd μ l =
        condDistrib W_u RS μ (vecReliability l, bc.parityCheck (vecHardDecision l)) :=
  (bicm_sufficient_statistic (qam16Constellation a ha) bc hσ).2

/-- Unconditional sufficient-statistic theorem for unit-energy normalized 16-QAM Gray BICM. -/
theorem qam16Normalized_sufficient_statistic (bc : BinaryBlockCodeWithPseudoInv n k)
    {σSq : ℝ} (hσ : 0 < σSq) :
    let μ := symmLLRJointMeasure bc
      (bicmLLRChannelMeasure qam16NormalizedConstellation
        (awgnLLRKernel qam16NormalizedConstellation σSq))
    let W_u : (Fin k → ZMod 2) × (Fin n → ℝ) → Fin k → ZMod 2 :=
      fun ω ↦ bc.messageBitFlipNoise (vecHardDecision ω.2 + bc.encode ω.1)
    let RS : (Fin k → ZMod 2) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin (n - k) → ZMod 2) :=
      fun ω ↦ (vecReliability ω.2, bc.parityCheck (vecHardDecision ω.2))
    ∀ᵐ l ∂(μ.map Prod.snd),
      condDistrib W_u Prod.snd μ l =
        condDistrib W_u RS μ (vecReliability l, bc.parityCheck (vecHardDecision l)) :=
  (bicm_sufficient_statistic qam16NormalizedConstellation bc hσ).2

end BICMSufficientStatistics

end Papers.arxiv_2403_02850
