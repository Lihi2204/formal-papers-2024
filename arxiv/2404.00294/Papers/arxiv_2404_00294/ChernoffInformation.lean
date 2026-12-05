module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, "Information Divergences and
   Likelihood Ratios of Poisson Processes and Point Patterns", arXiv:2404.00294 (v2),
   https://arxiv.org/abs/2404.00294, DOI: https://doi.org/10.1109/tit.2024.3472448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00294.PointPatterns
public import Papers.arxiv_2404_00294.TsallisDivergence

import PaperLib.InformationTheory.Renyi.DataProcessing
import Mathlib.MeasureTheory.Function.Floor

/-!
# Chernoff Information for Binary Hypothesis Tests and Poisson Vectors

This module formalizes binary hypothesis testing Bayes risk, Chernoff information, the
non-asymptotic likelihood-ratio Bayes-risk upper bound, the finite-alphabet point pattern count
bijection, and the Chernoff–Hellinger divergence formula for independent Poisson vectors and
finite-space Poisson point pattern distributions from Section 6.2 of Lasse Leskelä, *Information
divergences and likelihood ratios of Poisson processes and point patterns*
(`MemoWithLeftovers-v2.01-clean.tex`,
`arXiv:2404.00294v2`, lines 1405–1442).

## Main declarations

- **Binary hypothesis testing Bayes risk**:
  - `bayesRisk`, `bayesRisk_def`,
    `bayesRisk_zero_priors`, `bayesRisk_const_false`,
    `bayesRisk_const_true`, `bayesRisk_comp_not`: average
    Bayes error rate $R_\pi(\hat\theta_n) = \pi_0 F_0^{\otimes n}(\hat\theta_n = 1) +
    \pi_1 F_1^{\otimes n}(\hat\theta_n = 0)$ and its prior/label symmetries.
- **Chernoff information and non-asymptotic Bayes-risk bound**:
  - `chernoffInfo`, `chernoffInfo_def`,
    `chernoffInfo_self`, `chernoffInfo_comm`,
    `half_mul_renyiDiv_half_le_chernoffInfo`,
    `chernoffInfo_eq_zero_iff`, `chernoffInfo_map_le`,
    `chernoffInfo_map_measurableEquiv`,
    `chernoffInfo_map_of_comap`, `chernoffInfo_pi_const`:
    Chernoff information $C(F_0 \Vert F_1) = \sup_{\alpha \in (0, 1)} (1 - \alpha)
    D_\alpha(F_0 \Vert F_1)$ in $[0, \infty]$, symmetry, positive definiteness, data processing,
    measurable-equivalence and comap invariance, and product scaling.
  - `exists_measurable_bayesRisk_le_expNeg_chernoffInfo`,
    `iInf_bayesRisk_le_expNeg_chernoffInfo`,
    `iInf_all_bayesRisk_le_expNeg_chernoffInfo`: non-asymptotic likelihood-ratio
    Chernoff bound $\inf_{\hat\theta_n} R_\pi(\hat\theta_n) \le
    \max(\pi_0, \pi_1) e^{-n C(F_0 \Vert F_1)}$.
- **Finite-alphabet point pattern equivalence and Chernoff–Hellinger formula for Poisson vectors**:
  - `finitePointPatterns`, `FinitePointPattern`,
    `measurableSet_finitePointPatterns`,
    `ae_mem_finitePointPatterns_poissonPPLaw`,
    `poissonPPLaw_finitePointPatterns_eq_one`,
    `exists_pointPattern_fin_singleton_eq_top`: measurable subspace of finite
    point patterns carrying full `poissonPPLaw` probability under finite intensities, alongside the
    infinite-multiplicity atom witness on `PointPattern (Fin 1)`.
  - `pointPatternFinCount`, `measurable_pointPatternFinCount`,
    `pointPatternFinEquiv`, `pointPatternFinEquiv_def`,
    `pointPatternFinEquiv_apply`,
    `coe_pointPatternFinEquiv_symm_apply`: singleton-count map and measurable
    bijection `FinitePointPattern ι ≃ᵐ (ι → ℕ)`.
  - `map_pointPatternFinCount_poissonPPLaw_of_isFiniteMeasure`,
    `map_pointPatternFinCount_poissonPPLaw`,
    `map_pointPatternFinEquiv_poissonPPLaw`: pushforward identification of
    finite-alphabet `poissonPPLaw` with $\bigotimes_{k \in \iota} \mathrm{Poi}(\lambda_k)$.
  - `renyiDiv_poissonPPLaw_eq_renyiDiv_pi_poissonMeasure`,
    `renyiDiv_poissonPPLaw_count_withDensity`,
    `chernoffInfo_poissonPPLaw_eq_chernoffInfo_pi_poissonMeasure`,
    `chernoffInfo_poissonPPLaw_eq_iSup_tsallisDiv`,
    `chernoffInfo_pi_poissonMeasure`,
    `chernoffInfo_pi_poissonMeasure_ofReal_sum`,
    `chernoffInfo_pi_poissonMeasure_le_sum_add`,
    `chernoffInfo_pi_poissonMeasure_lt_top`,
    `chernoffInfo_poissonPPLaw_count_withDensity`,
    `chernoffInfo_poissonPPLaw_count_withDensity_ofReal_sum`,
    `chernoffInfo_poissonPPLaw_count_withDensity_lt_top`,
    `chernoffInfo_poissonPPLaw_fin`: Chernoff–Hellinger divergence formulas and
    finiteness bounds for independent Poisson vectors and finite-set Poisson point patterns.
- **Intended-domain non-vacuity witness**:
  - `exists_chernoffInfo_poissonVector_pos`: concrete `Fin 2` Poisson witness
    with rate vectors $(1, 4)$ and $(4, 1)$ attaining exact Chernoff information $1 \in (0, \infty)$
    and exponential Bayes-risk decay $e^{-n}$.

## Source correspondence

- `MemoWithLeftovers-v2.01-clean.tex` (Section 6.2,
  `\label{sec:ChernoffInformation}`, `lines 1405–1442`):
  - `lines 1408–1421`: `bayesRisk`, `chernoffInfo`,
    `chernoffInfo_comm`, `chernoffInfo_map_measurableEquiv`,
    `exists_measurable_bayesRisk_le_expNeg_chernoffInfo`,
    `iInf_bayesRisk_le_expNeg_chernoffInfo`,
    `iInf_all_bayesRisk_le_expNeg_chernoffInfo`.
  - `lines 1423–1435`: `FinitePointPattern`,
    `pointPatternFinCount`, `pointPatternFinEquiv`,
    `map_pointPatternFinCount_poissonPPLaw`,
    `map_pointPatternFinEquiv_poissonPPLaw`,
    `renyiDiv_poissonPPLaw_count_withDensity`,
    `chernoffInfo_poissonPPLaw_eq_iSup_tsallisDiv`.
  - `lines 1436–1441`: `chernoffInfo_pi_poissonMeasure`,
    `chernoffInfo_pi_poissonMeasure_ofReal_sum`,
    `chernoffInfo_poissonPPLaw_count_withDensity`,
    `chernoffInfo_poissonPPLaw_count_withDensity_ofReal_sum`,
    `chernoffInfo_poissonPPLaw_fin`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00294

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal NNReal Topology


/-! ### 1. Binary hypothesis testing Bayes risk -/

section BayesRisk

variable {S : Type*} [MeasurableSpace S]

/-- Average Bayes error rate $R_\pi(\hat\theta_n) = \pi_0 F_0^{\otimes n}(\hat\theta_n = 1) +
\pi_1 F_1^{\otimes n}(\hat\theta_n = 0)$ of an $n$-sample binary decision rule
`θhat : (Fin n → S) → Bool` with prior weights `π₀, π₁ : ℝ≥0`. -/
noncomputable def bayesRisk (π₀ π₁ : ℝ≥0) (F₀ F₁ : Measure S) (n : ℕ)
    (θhat : (Fin n → S) → Bool) : ℝ≥0∞ :=
  (π₀ : ℝ≥0∞) * (Measure.pi fun _ : Fin n ↦ F₀) {xs | θhat xs = true} +
    (π₁ : ℝ≥0∞) * (Measure.pi fun _ : Fin n ↦ F₁) {xs | θhat xs = false}

/-- Definitional unfolding of `bayesRisk`. -/
theorem bayesRisk_def (π₀ π₁ : ℝ≥0) (F₀ F₁ : Measure S) (n : ℕ) (θhat : (Fin n → S) → Bool) :
    bayesRisk π₀ π₁ F₀ F₁ n θhat =
      (π₀ : ℝ≥0∞) * (Measure.pi fun _ : Fin n ↦ F₀) {xs | θhat xs = true} +
        (π₁ : ℝ≥0∞) * (Measure.pi fun _ : Fin n ↦ F₁) {xs | θhat xs = false} := (rfl)

@[simp, grind =]
theorem bayesRisk_zero_priors (F₀ F₁ : Measure S) (n : ℕ) (θhat : (Fin n → S) → Bool) :
    bayesRisk 0 0 F₀ F₁ n θhat = 0 := by simp [bayesRisk_def]

@[simp]
theorem bayesRisk_const_false (π₀ π₁ : ℝ≥0) (F₀ F₁ : Measure S) [IsProbabilityMeasure F₁]
    (n : ℕ) : bayesRisk π₀ π₁ F₀ F₁ n (fun _ ↦ false) = (π₁ : ℝ≥0∞) := by simp [bayesRisk_def]

@[simp]
theorem bayesRisk_const_true (π₀ π₁ : ℝ≥0) (F₀ F₁ : Measure S) [IsProbabilityMeasure F₀]
    (n : ℕ) : bayesRisk π₀ π₁ F₀ F₁ n (fun _ ↦ true) = (π₀ : ℝ≥0∞) := by simp [bayesRisk_def]

/-- Negating a binary decision rule swaps the roles of `(π₀, F₀)` and `(π₁, F₁)` in `bayesRisk`. -/
theorem bayesRisk_comp_not (π₀ π₁ : ℝ≥0) (F₀ F₁ : Measure S) (n : ℕ)
    (θhat : (Fin n → S) → Bool) :
    bayesRisk π₀ π₁ F₀ F₁ n (Bool.not ∘ θhat) = bayesRisk π₁ π₀ F₁ F₀ n θhat := by
  rw [bayesRisk_def, bayesRisk_def, add_comm]
  simp only [Function.comp_apply, Bool.not_eq_true', Bool.not_eq_false']

end BayesRisk

/-! ### 2. Chernoff information and non-asymptotic likelihood-ratio Bayes-risk bound -/

private lemma biSup_congr_Ioo {f g : ℝ≥0 → ℝ≥0∞}
    (h : ∀ α ∈ Set.Ioo (0 : ℝ≥0) 1, f α = g α) :
    (⨆ α ∈ Set.Ioo (0 : ℝ≥0) 1, f α) = ⨆ α ∈ Set.Ioo (0 : ℝ≥0) 1, g α :=
  iSup_congr fun α ↦ iSup_congr fun hα ↦ h α hα

section ChernoffInfo

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- **Chernoff information** $C(F_0 \Vert F_1) = \sup_{\alpha \in (0, 1)} (1 - \alpha)
D_\alpha(F_0 \Vert F_1)$ between measures `F₀` and `F₁` on `S`, valued in `ℝ≥0∞`. -/
noncomputable def chernoffInfo (F₀ F₁ : Measure S) : ℝ≥0∞ :=
  ⨆ α ∈ Set.Ioo (0 : ℝ≥0) 1, ((1 - α : ℝ≥0) : ℝ≥0∞) * renyiDiv (α : ℝ≥0∞) F₀ F₁

/-- Definitional unfolding of `chernoffInfo`. -/
theorem chernoffInfo_def (F₀ F₁ : Measure S) :
    chernoffInfo F₀ F₁ =
      ⨆ α ∈ Set.Ioo (0 : ℝ≥0) 1, ((1 - α : ℝ≥0) : ℝ≥0∞) * renyiDiv (α : ℝ≥0∞) F₀ F₁ := (rfl)

/-- Self-vanishing of Chernoff information for any probability measure `F`. -/
@[simp, grind =]
theorem chernoffInfo_self (F : Measure S) [IsProbabilityMeasure F] :
    chernoffInfo F F = 0 := by simp [chernoffInfo_def]

private lemma coe_one_sub_eq_ofReal {α : ℝ≥0} (hα1 : α < 1) :
    ((1 - α : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - (α : ℝ)) := by
  rw [← NNReal.coe_one, ← NNReal.coe_sub hα1.le, ENNReal.ofReal_coe_nnreal]

private lemma one_sub_mem_Ioo {α : ℝ≥0} (hα : α ∈ Set.Ioo (0 : ℝ≥0) 1) :
    1 - α ∈ Set.Ioo (0 : ℝ≥0) 1 := by
  refine ⟨tsub_pos_iff_lt.mpr hα.2, ?_⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_sub hα.2.le, NNReal.coe_one]
  exact sub_lt_self 1 (NNReal.coe_pos.mpr hα.1)

private lemma expNeg_one_sub_mul_renyiDiv (F₀ F₁ : Measure S)
    [IsProbabilityMeasure F₀] [IsProbabilityMeasure F₁] {α : ℝ≥0} (hα : α ∈ Set.Ioo (0 : ℝ≥0) 1) :
    (ENNReal.expNeg (((1 - α : ℝ≥0) : ℝ≥0∞) * renyiDiv (α : ℝ≥0∞) F₀ F₁) : ℝ≥0∞) =
      hellingerIntegral (α : ℝ) F₀ F₁ := by
  have hα0_r : 0 < (α : ℝ) := NNReal.coe_pos.mpr hα.1
  have hα1_r : (α : ℝ) < 1 := NNReal.coe_lt_coe.mpr hα.2
  have h1α_r : 0 < 1 - (α : ℝ) := sub_pos.mpr hα1_r
  have hterm : ((1 - α : ℝ≥0) : ℝ≥0∞) * renyiDiv (α : ℝ≥0∞) F₀ F₁ =
      (-ENNReal.log (hellingerIntegral (α : ℝ) F₀ F₁)).toENNReal := by
    have hinv : (((α : ℝ) - 1)⁻¹ : ℝ) = -((1 - (α : ℝ))⁻¹ : ℝ) := by rw [← inv_neg, neg_sub]
    rw [coe_one_sub_eq_ofReal hα.2, ← ENNReal.ofReal_coe_nnreal (p := α),
      renyiDiv_ofReal hα0_r hα1_r.ne, hinv, EReal.coe_neg, neg_mul, ← mul_neg,
      EReal.toENNReal_mul (EReal.coe_nonneg.mpr (inv_nonneg.mpr h1α_r.le)),
      EReal.real_coe_toENNReal, ← mul_assoc, ← ENNReal.ofReal_mul h1α_r.le,
      mul_inv_cancel₀ h1α_r.ne', ENNReal.ofReal_one, one_mul]
  have hlog_nonneg : 0 ≤ -ENNReal.log (hellingerIntegral (α : ℝ) F₀ F₁) :=
    EReal.neg_nonneg.mpr (ENNReal.log_le_zero_iff.mpr (hellingerIntegral_le_one hα1_r.le))
  rw [hterm, ENNReal.coe_expNeg, EReal.coe_toENNReal hlog_nonneg, neg_neg, ENNReal.exp_log]

/-- **Symmetry of Chernoff information**: for probability measures `F₀` and `F₁`,
$C(F_0 \Vert F_1) = C(F_1 \Vert F_0)$. -/
theorem chernoffInfo_comm (F₀ F₁ : Measure S) [IsProbabilityMeasure F₀] [IsProbabilityMeasure F₁] :
    chernoffInfo F₀ F₁ = chernoffInfo F₁ F₀ := by
  have hle : ∀ (P Q : Measure S) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      chernoffInfo P Q ≤ chernoffInfo Q P := by
    intro P Q _ _
    rw [chernoffInfo_def, chernoffInfo_def]
    refine iSup₂_le fun α hα ↦ ?_
    have hskew := mul_renyiDiv_one_sub (μ := P) (ν := Q)
      (NNReal.coe_pos.mpr hα.1) (NNReal.coe_lt_coe.mpr hα.2)
    rw [← coe_one_sub_eq_ofReal hα.2, ENNReal.ofReal_coe_nnreal] at hskew
    have hsub : 1 - (1 - α) = α := tsub_tsub_cancel_of_le hα.2.le
    rw [hskew]
    conv_lhs => enter [1, 1]; rw [← hsub]
    exact le_biSup (fun β : ℝ≥0 ↦ ((1 - β : ℝ≥0) : ℝ≥0∞) * renyiDiv (β : ℝ≥0∞) Q P)
      (one_sub_mem_Ioo hα)
  exact le_antisymm (hle F₀ F₁) (hle F₁ F₀)

/-- Bhattacharyya lower bound on Chernoff information:
$\frac{1}{2} D_{1/2}(F_0 \Vert F_1) \le C(F_0 \Vert F_1)$. -/
theorem half_mul_renyiDiv_half_le_chernoffInfo (F₀ F₁ : Measure S) :
    (1 / 2 : ℝ≥0∞) * renyiDiv (1 / 2) F₀ F₁ ≤ chernoffInfo F₀ F₁ := by
  rw [chernoffInfo_def]
  have hmem : (1 / 2 : ℝ≥0) ∈ Set.Ioo (0 : ℝ≥0) 1 := ⟨by norm_num, by norm_num⟩
  refine le_trans ?_ (le_biSup
    (fun α : ℝ≥0 ↦ ((1 - α : ℝ≥0) : ℝ≥0∞) * renyiDiv (α : ℝ≥0∞) F₀ F₁) hmem)
  have h1 : ((1 - (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by norm_num [ENNReal.coe_div]
  have h2 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by norm_num [ENNReal.coe_div]
  rw [h1, h2]

/-- **Positive definiteness of Chernoff information** for probability measures. -/
theorem chernoffInfo_eq_zero_iff {F₀ F₁ : Measure S}
    [IsProbabilityMeasure F₀] [IsProbabilityMeasure F₁] :
    chernoffInfo F₀ F₁ = 0 ↔ F₀ = F₁ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ chernoffInfo_self F₀⟩
  have hle := (half_mul_renyiDiv_half_le_chernoffInfo F₀ F₁).trans_eq h0
  rw [nonpos_iff_eq_zero, mul_eq_zero] at hle
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ 0 := by simp
  exact (renyiDiv_eq_zero_iff hhalf_ne).mp (hle.resolve_left hhalf_ne)

/-- **Data processing inequality for Chernoff information** under measurable maps. -/
theorem chernoffInfo_map_le {F₀ F₁ : Measure S}
    [IsProbabilityMeasure F₀] [IsProbabilityMeasure F₁] {g : S → T} (hg : Measurable g) :
    chernoffInfo (F₀.map g) (F₁.map g) ≤ chernoffInfo F₀ F₁ := by
  rw [chernoffInfo_def, chernoffInfo_def]
  exact iSup₂_mono fun α _ ↦ mul_le_mul_right (renyiDiv_map_le (α : ℝ≥0∞) hg) _

/-- **Invariance of Chernoff information under measurable equivalences**. -/
theorem chernoffInfo_map_measurableEquiv {F₀ F₁ : Measure S}
    [IsProbabilityMeasure F₀] [IsProbabilityMeasure F₁] (e : S ≃ᵐ T) :
    chernoffInfo (F₀.map e) (F₁.map e) = chernoffInfo F₀ F₁ := by
  rw [chernoffInfo_def, chernoffInfo_def]
  refine biSup_congr_Ioo fun α _ ↦ ?_
  rw [renyiDiv_map_measurableEquiv (α : ℝ≥0∞) e]

end ChernoffInfo

/-- **Comap isometry for Chernoff information**: if `mS = mT.comap f`, pushing probability measures
forward along `f` preserves `chernoffInfo`. -/
theorem chernoffInfo_map_of_comap {S T : Type*} {mS : MeasurableSpace S} {mT : MeasurableSpace T}
    {f : S → T} {F₀ F₁ : @Measure S mS}
    [@IsProbabilityMeasure S mS F₀] [@IsProbabilityMeasure S mS F₁]
    (hcomap : mS = mT.comap f) :
    chernoffInfo (F₀.map f) (F₁.map f) = chernoffInfo F₀ F₁ := by
  rw [chernoffInfo_def, chernoffInfo_def]
  refine biSup_congr_Ioo fun α _ ↦ ?_
  rw [renyiDiv_map_of_comap (α : ℝ≥0∞) hcomap]

section ChernoffBayesBound

variable {S : Type*} [MeasurableSpace S]

/-- **IID product scaling of Chernoff information**:
$C(F_0^{\otimes n} \Vert F_1^{\otimes n}) = n C(F_0 \Vert F_1)$. -/
theorem chernoffInfo_pi_const (F₀ F₁ : Measure S)
    [IsProbabilityMeasure F₀] [IsProbabilityMeasure F₁] (n : ℕ) :
    chernoffInfo (Measure.pi fun _ : Fin n ↦ F₀) (Measure.pi fun _ : Fin n ↦ F₁) =
      (n : ℝ≥0∞) * chernoffInfo F₀ F₁ := by
  rw [chernoffInfo_def, chernoffInfo_def, ENNReal.mul_iSup]
  refine iSup_congr fun α ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [renyiDiv_pi]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma ennreal_le_rpow_mul_rpow_of_le {u v : ℝ≥0∞} {r : ℝ}
    (hr1 : r ≤ 1) (hutop : u ≠ ∞) (huv : u ≤ v) :
    u ≤ u ^ r * v ^ (1 - r) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · exact bot_le
  · calc
      u = u ^ (1 : ℝ) := (ENNReal.rpow_one u).symm
      _ = u ^ (r + (1 - r)) := by rw [add_sub_cancel]
      _ = u ^ r * u ^ (1 - r) := ENNReal.rpow_add r (1 - r) hu0 hutop
      _ ≤ u ^ r * v ^ (1 - r) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow huv (sub_nonneg.mpr hr1)) (u ^ r)

private lemma likelihoodRatio_error_sum_le_hellingerIntegral
    (P₀ P₁ : Measure S) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let M := P₀ + P₁
    let A : Set S := {x | P₀.rnDeriv M x ≤ P₁.rnDeriv M x}
    P₀ A + P₁ Aᶜ ≤ hellingerIntegral r P₀ P₁ := by
  intro M A
  have hP₀M : P₀ ≪ M := Measure.AbsolutelyContinuous.rfl.add_right P₁
  have hP₁M : P₁ ≪ M := Measure.AbsolutelyContinuous.rfl.add_right' P₀
  have hA : MeasurableSet A :=
    measurableSet_le (Measure.measurable_rnDeriv P₀ M) (Measure.measurable_rnDeriv P₁ M)
  let h : S → ℝ≥0∞ := fun x ↦ P₀.rnDeriv M x ^ r * P₁.rnDeriv M x ^ (1 - r)
  have hh_meas : Measurable h :=
    ((Measure.measurable_rnDeriv P₀ M).pow_const r).mul
      ((Measure.measurable_rnDeriv P₁ M).pow_const (1 - r))
  have hA_le : ∫⁻ x in A, P₀.rnDeriv M x ∂M ≤ ∫⁻ x in A, h x ∂M := by
    refine setLIntegral_mono_ae hh_meas.aemeasurable ?_
    filter_upwards [Measure.rnDeriv_ne_top P₀ M] with x hp_top hxA
    exact ennreal_le_rpow_mul_rpow_of_le hr1.le hp_top hxA
  have hAc_le : ∫⁻ x in Aᶜ, P₁.rnDeriv M x ∂M ≤ ∫⁻ x in Aᶜ, h x ∂M := by
    refine setLIntegral_mono_ae hh_meas.aemeasurable ?_
    filter_upwards [Measure.rnDeriv_ne_top P₁ M] with x hq_top hxAc
    have hstep := ennreal_le_rpow_mul_rpow_of_le (sub_le_self 1 hr0.le) hq_top (le_of_not_ge hxAc)
    rwa [sub_sub_cancel, mul_comm] at hstep
  rw [← Measure.setLIntegral_rnDeriv' hP₀M hA, ← Measure.setLIntegral_rnDeriv' hP₁M hA.compl,
    hellingerIntegral_eq_lintegral_rnDeriv_mul hP₁M hr0 hr1]
  exact (add_le_add hA_le hAc_le).trans_eq (lintegral_add_compl h hA)

/-- **Non-asymptotic Neyman–Pearson / Chernoff upper bound (explicit measurable rule)**: for any
probability measures `F₀, F₁` on `S`, prior weights `π₀, π₁ : ℝ≥0`, and sample size `n : ℕ`, there
exists a measurable decision rule `θhat : (Fin n → S) → Bool` satisfying
$R_\pi(\hat\theta_n) \le \max(\pi_0, \pi_1) e^{-n C(F_0 \Vert F_1)}$. -/
theorem exists_measurable_bayesRisk_le_expNeg_chernoffInfo
    (π₀ π₁ : ℝ≥0) (F₀ F₁ : Measure S) [IsProbabilityMeasure F₀] [IsProbabilityMeasure F₁]
    (n : ℕ) :
    ∃ θhat : (Fin n → S) → Bool, Measurable θhat ∧
      bayesRisk π₀ π₁ F₀ F₁ n θhat ≤
        ((π₀ ⊔ π₁ : ℝ≥0) : ℝ≥0∞) * (ENNReal.expNeg ((n : ℝ≥0∞) * chernoffInfo F₀ F₁) : ℝ≥0∞) := by
  classical
  let P₀ : Measure (Fin n → S) := Measure.pi fun _ : Fin n ↦ F₀
  let P₁ : Measure (Fin n → S) := Measure.pi fun _ : Fin n ↦ F₁
  let M : Measure (Fin n → S) := P₀ + P₁
  let A : Set (Fin n → S) := {xs | P₀.rnDeriv M xs ≤ P₁.rnDeriv M xs}
  have hA : MeasurableSet A :=
    measurableSet_le (Measure.measurable_rnDeriv P₀ M) (Measure.measurable_rnDeriv P₁ M)
  let θhat : (Fin n → S) → Bool := fun xs ↦ if xs ∈ A then true else false
  refine ⟨θhat, Measurable.ite hA measurable_const measurable_const, ?_⟩
  have hset_true : {xs : Fin n → S | θhat xs = true} = A := by ext xs; simp [θhat]
  have hset_false : {xs : Fin n → S | θhat xs = false} = Aᶜ := by ext xs; simp [θhat]
  let C : ℝ≥0∞ := ((π₀ ⊔ π₁ : ℝ≥0) : ℝ≥0∞)
  have hbr_le_sum : bayesRisk π₀ π₁ F₀ F₁ n θhat ≤ C * (P₀ A + P₁ Aᶜ) := by
    rw [bayesRisk_def, hset_true, hset_false, mul_add]
    exact add_le_add
      (mul_le_mul_left (ENNReal.coe_le_coe.mpr le_sup_left) _)
      (mul_le_mul_left (ENNReal.coe_le_coe.mpr le_sup_right) _)
  let g : ℝ≥0 → ℝ≥0∞ :=
    fun α ↦ (n : ℝ≥0∞) * (((1 - α : ℝ≥0) : ℝ≥0∞) * renyiDiv (α : ℝ≥0∞) F₀ F₁)
  have hbound_α : ∀ α ∈ Set.Ioo (0 : ℝ≥0) 1,
      bayesRisk π₀ π₁ F₀ F₁ n θhat ≤ C * (ENNReal.expNeg (g α) : ℝ≥0∞) := by
    intro α hα
    have hH := likelihoodRatio_error_sum_le_hellingerIntegral P₀ P₁
      (NNReal.coe_pos.mpr hα.1) (NNReal.coe_lt_coe.mpr hα.2)
    have hpi : ((1 - α : ℝ≥0) : ℝ≥0∞) * renyiDiv (α : ℝ≥0∞) P₀ P₁ = g α := by
      dsimp only [P₀, P₁, g]; rw [renyiDiv_pi]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [← hpi, expNeg_one_sub_mul_renyiDiv P₀ P₁ hα]
    exact hbr_le_sum.trans (mul_le_mul_right hH C)
  let Tset : Set ℝ≥0∞ := g '' Set.Ioo (0 : ℝ≥0) 1
  have hT_ne : Tset.Nonempty := ⟨g (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hψ_cont : Continuous (fun z : ℝ≥0∞ ↦ C * (ENNReal.expNeg z : ℝ≥0∞)) :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg)
  have hclosed : IsClosed {z : ℝ≥0∞ |
      bayesRisk π₀ π₁ F₀ F₁ n θhat ≤ C * (ENNReal.expNeg z : ℝ≥0∞)} :=
    isClosed_le continuous_const hψ_cont
  have hsub : Tset ⊆ {z : ℝ≥0∞ |
      bayesRisk π₀ π₁ F₀ F₁ n θhat ≤ C * (ENNReal.expNeg z : ℝ≥0∞)} := by
    rintro _ ⟨α, hα, rfl⟩; exact hbound_α α hα
  have hres := hclosed.closure_subset_iff.mpr hsub (csSup_mem_closure hT_ne (OrderTop.bddAbove _))
  have hsSup_eq : sSup Tset = (n : ℝ≥0∞) * chernoffInfo F₀ F₁ := by
    rw [sSup_image, chernoffInfo_def, ENNReal.mul_iSup]
    refine iSup_congr fun _ ↦ ?_
    rw [ENNReal.mul_iSup]
  rw [Set.mem_ofPred_eq, hsSup_eq] at hres
  exact hres

/-- **Non-asymptotic Chernoff Bayes-risk upper bound (measurable decision rules)**. -/
theorem iInf_bayesRisk_le_expNeg_chernoffInfo
    (π₀ π₁ : ℝ≥0) (F₀ F₁ : Measure S) [IsProbabilityMeasure F₀] [IsProbabilityMeasure F₁]
    (n : ℕ) :
    (⨅ (θhat : (Fin n → S) → Bool) (_ : Measurable θhat), bayesRisk π₀ π₁ F₀ F₁ n θhat) ≤
      ((π₀ ⊔ π₁ : ℝ≥0) : ℝ≥0∞) * (ENNReal.expNeg ((n : ℝ≥0∞) * chernoffInfo F₀ F₁) : ℝ≥0∞) := by
  obtain ⟨θhat, hmeas, hle⟩ := exists_measurable_bayesRisk_le_expNeg_chernoffInfo π₀ π₁ F₀ F₁ n
  exact (iInf₂_le θhat hmeas).trans hle

/-- **Non-asymptotic Chernoff Bayes-risk upper bound (all decision rules)**. -/
theorem iInf_all_bayesRisk_le_expNeg_chernoffInfo
    (π₀ π₁ : ℝ≥0) (F₀ F₁ : Measure S) [IsProbabilityMeasure F₀] [IsProbabilityMeasure F₁]
    (n : ℕ) :
    (⨅ θhat : (Fin n → S) → Bool, bayesRisk π₀ π₁ F₀ F₁ n θhat) ≤
      ((π₀ ⊔ π₁ : ℝ≥0) : ℝ≥0∞) * (ENNReal.expNeg ((n : ℝ≥0∞) * chernoffInfo F₀ F₁) : ℝ≥0∞) := by
  obtain ⟨θhat, _, hle⟩ := exists_measurable_bayesRisk_le_expNeg_chernoffInfo π₀ π₁ F₀ F₁ n
  exact (iInf_le _ θhat).trans hle

end ChernoffBayesBound

/-! ### 3. Finite-alphabet point pattern equivalence and Chernoff–Hellinger formula -/

section FinitePointPatterns

variable {S : Type*} [MeasurableSpace S]

variable (S) in
/-- The measurable subset of point patterns on `S` having finite total mass $\eta(S) < \infty$. -/
def finitePointPatterns : Set (PointPattern S) := {η | η.1 Set.univ < ∞}

variable (S) in
/-- Defining equation for `finitePointPatterns`. -/
theorem finitePointPatterns_def :
    finitePointPatterns S = {η : PointPattern S | η.1 Set.univ < ∞} := (rfl)

@[simp, grind =]
theorem mem_finitePointPatterns_iff {η : PointPattern S} :
    η ∈ finitePointPatterns S ↔ η.1 Set.univ < ∞ := Iff.rfl

/-- `finitePointPatterns S` is a measurable subset of `PointPattern S`. -/
@[measurability]
theorem measurableSet_finitePointPatterns : MeasurableSet (finitePointPatterns S) := by
  simp only [finitePointPatterns_def, ← PointPattern.eval_def]
  exact measurableSet_lt (measurable_eval MeasurableSet.univ) measurable_const

variable (S) in
/-- The subspace of finite-total-mass point patterns on `S`, equipped with the trace evaluation
$\sigma$-algebra. -/
abbrev FinitePointPattern : Type _ := {η : PointPattern S // η ∈ finitePointPatterns S}

variable (S) in
/-- Defining equation for `FinitePointPattern`. -/
theorem finitePointPattern_def :
    FinitePointPattern S = {η : PointPattern S // η ∈ finitePointPatterns S} := (rfl)

/-- Under any finite intensity measure `Λ` on `S`, almost every point pattern sampled from
`poissonPPLaw Λ` belongs to `finitePointPatterns S`. -/
theorem ae_mem_finitePointPatterns_poissonPPLaw (Λ : Measure S) [IsFiniteMeasure Λ] :
    ∀ᵐ η ∂poissonPPLaw Λ, η ∈ finitePointPatterns S := by
  filter_upwards [ae_forall_lt_top_poissonPPLaw Λ
    (B := fun _ : Unit ↦ Set.univ) (fun _ ↦ measure_lt_top Λ Set.univ)] with η hη using hη ()

/-- Under any finite intensity measure `Λ` on `S`, `poissonPPLaw Λ` assigns full probability `1`
to `finitePointPatterns S`. -/
theorem poissonPPLaw_finitePointPatterns_eq_one (Λ : Measure S) [IsFiniteMeasure Λ] :
    poissonPPLaw Λ (finitePointPatterns S) = 1 :=
  (prob_compl_eq_zero_iff measurableSet_finitePointPatterns).mp
    (ae_iff.mp (ae_mem_finitePointPatterns_poissonPPLaw Λ))

private noncomputable def finitePoissonPPLawSub (Λ : Measure S) [IsFiniteMeasure Λ] :
    Measure (FinitePointPattern S) := (poissonPPLaw Λ).comap Subtype.val

private lemma map_val_finitePoissonPPLawSub (Λ : Measure S) [IsFiniteMeasure Λ] :
    (finitePoissonPPLawSub Λ).map Subtype.val = poissonPPLaw Λ := by
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_finitePointPatterns (S := S))
  rw [finitePoissonPPLawSub, hemb.map_comap, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem (ae_mem_finitePointPatterns_poissonPPLaw Λ)

private instance instIsProbabilityMeasureFinitePoissonPPLawSub
    (Λ : Measure S) [IsFiniteMeasure Λ] : IsProbabilityMeasure (finitePoissonPPLawSub Λ) := by
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_finitePointPatterns (S := S))
  refine ⟨?_⟩
  rw [finitePoissonPPLawSub, hemb.comap_apply, Set.image_univ, Subtype.range_coe,
    poissonPPLaw_finitePointPatterns_eq_one]

/-- On `Fin 1`, countable superpositions of Dirac measures produce an element of
`PointPattern (Fin 1)` with infinite singleton multiplicity $\eta(\{0\}) = \infty$, showing that
restriction to `FinitePointPattern` is genuinely required for an $\mathbb{N}$-valued bijection. -/
theorem exists_pointPattern_fin_singleton_eq_top :
    ∃ η : PointPattern (Fin 1), η.1 {0} = ∞ := by
  refine ⟨⟨Measure.sum (fun _ : ℕ ↦ Measure.dirac 0),
    IsPointPattern.sum fun _ ↦ isPointPattern_dirac 0⟩, ?_⟩
  rw [Measure.sum_apply _ (MeasurableSet.singleton 0)]; simp

end FinitePointPatterns

section PointPatternFinCount

variable {ι : Type*} [MeasurableSpace ι]

/-- Singleton-count vector map sending `η : PointPattern ι` to `fun k ↦ ⌊(η.1 {k}).toNNReal⌋₊`. -/
noncomputable def pointPatternFinCount (η : PointPattern ι) (k : ι) : ℕ := ⌊(η.1 {k}).toNNReal⌋₊

/-- Defining equation for `pointPatternFinCount`. -/
theorem pointPatternFinCount_def (η : PointPattern ι) :
    pointPatternFinCount η = fun k ↦ ⌊(η.1 {k}).toNNReal⌋₊ := (rfl)

@[simp, grind =]
theorem pointPatternFinCount_apply (η : PointPattern ι) (k : ι) :
    pointPatternFinCount η k = ⌊(η.1 {k}).toNNReal⌋₊ := (rfl)

/-- `pointPatternFinCount` is measurable from `PointPattern ι` to `ι → ℕ` on discrete `ι`. -/
@[fun_prop]
theorem measurable_pointPatternFinCount [DiscreteMeasurableSpace ι] :
    Measurable (pointPatternFinCount (ι := ι)) := by
  rw [measurable_pi_iff]; intro k
  have hfloor : Measurable (fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊) := by fun_prop
  simpa only [pointPatternFinCount_apply, ← PointPattern.eval_def, Function.comp_def] using
    hfloor.comp (measurable_eval (B := {k}) (MeasurableSet.singleton k))

/-- Whenever `η : PointPattern ι` assigns finite mass to `{k}`, casting `pointPatternFinCount η k`
to `ℝ≥0∞` recovers `η.1 {k}` exactly. -/
theorem coe_pointPatternFinCount_of_lt_top [DiscreteMeasurableSpace ι]
    {η : PointPattern ι} {k : ι} (hfin : η.1 {k} < ∞) :
    (pointPatternFinCount η k : ℝ≥0∞) = η.1 {k} := by
  obtain ⟨n, hn⟩ := η.2.isIntegerValued.exists_eq_natCast (MeasurableSet.singleton k) hfin
  simp [pointPatternFinCount_apply, hn]

end PointPatternFinCount

section PointPatternFinEquiv

private noncomputable def measureOfFinVec {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (v : ι → ℕ) : Measure ι := ∑ k : ι, (v k : ℝ≥0∞) • Measure.dirac k

private lemma measureOfFinVec_apply {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (v : ι → ℕ) {B : Set ι} (hB : MeasurableSet B) :
    measureOfFinVec v B = ∑ k : ι, (v k : ℝ≥0∞) * B.indicator 1 k := by
  classical
  unfold measureOfFinVec
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hB]

private lemma measureOfFinVec_singleton {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (v : ι → ℕ) (k : ι) :
    measureOfFinVec v {k} = (v k : ℝ≥0∞) := by
  classical
  rw [measureOfFinVec_apply v (MeasurableSet.singleton k), Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; rw [Set.indicator_of_notMem (by simpa using hjk), mul_zero]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma measureOfFinVec_univ_lt_top {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (v : ι → ℕ) : measureOfFinVec v Set.univ < ∞ := by
  rw [measureOfFinVec_apply v MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.sum_lt_top.mpr fun k _ ↦ ENNReal.natCast_lt_top (v k)

private lemma isPointPattern_measureOfFinVec {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (v : ι → ℕ) : IsPointPattern (measureOfFinVec v) := by
  refine IsPointPattern.finsetSum Finset.univ fun k _ ↦ ?_
  let _ : IsFiniteMeasure ((v k : ℝ≥0∞) • Measure.dirac k) :=
    ⟨by simp [ENNReal.natCast_lt_top (v k)]⟩
  exact isPointPattern_of_isFiniteMeasure
    ((Measure.isIntegerValued_smul_dirac_iff _ _).mpr (.inl ⟨v k, rfl⟩))

private lemma measurable_measureOfFinVec {ι : Type*} [Fintype ι] [MeasurableSpace ι] :
    Measurable (measureOfFinVec (ι := ι)) :=
  Finset.measurable_sum Finset.univ fun k _ ↦
    (Measurable.of_discrete (f := fun n : ℕ ↦ ((n : ℝ≥0∞) • Measure.dirac k : Measure ι))).comp
      (measurable_pi_apply k)

section EquivAndPushforward

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- Measurable bijection `FinitePointPattern ι ≃ᵐ (ι → ℕ)` sending a finite point pattern `η` on a
finite discrete space `ι` to `fun k ↦ ⌊(η.1.1 {k}).toNNReal⌋₊` with inverse
`v ↦ ∑ k : ι, (v k : ℝ≥0∞) • Measure.dirac k`. -/
noncomputable def pointPatternFinEquiv : FinitePointPattern ι ≃ᵐ (ι → ℕ) where
  toFun η := pointPatternFinCount η.1
  invFun v := ⟨⟨measureOfFinVec v, isPointPattern_measureOfFinVec v⟩, measureOfFinVec_univ_lt_top v⟩
  left_inv η := by
    apply Subtype.ext; apply Subtype.ext
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [measureOfFinVec_singleton]
    exact coe_pointPatternFinCount_of_lt_top ((measure_mono (Set.subset_univ {k})).trans_lt η.2)
  right_inv v := by funext k; simp [pointPatternFinCount_apply, measureOfFinVec_singleton]
  measurable_toFun := measurable_pointPatternFinCount.comp measurable_subtype_coe
  measurable_invFun := measurable_measureOfFinVec.subtype_mk.subtype_mk

/-- Defining forward-map equation for `pointPatternFinEquiv`. -/
theorem pointPatternFinEquiv_def (η : FinitePointPattern ι) :
    pointPatternFinEquiv η = fun k ↦ ⌊(η.1.1 {k}).toNNReal⌋₊ := (rfl)

@[simp, grind =]
theorem pointPatternFinEquiv_apply (η : FinitePointPattern ι) (k : ι) :
    pointPatternFinEquiv η k = ⌊(η.1.1 {k}).toNNReal⌋₊ := (rfl)

@[simp, grind =]
theorem coe_pointPatternFinEquiv_symm_apply (v : ι → ℕ) :
    ((pointPatternFinEquiv.symm v).1 : Measure ι) =
      ∑ k : ι, (v k : ℝ≥0∞) • Measure.dirac k := (rfl)

/-- Pushing `poissonPPLaw Λ` forward along `pointPatternFinCount` for any finite measure `Λ` on `ι`
yields the independent product Poisson law $\bigotimes_{k \in \iota} \mathrm{Poi}(\Lambda(\{k\}))$.
-/
theorem map_pointPatternFinCount_poissonPPLaw_of_isFiniteMeasure
    (Λ : Measure ι) [IsFiniteMeasure Λ] :
    (poissonPPLaw Λ).map pointPatternFinCount =
      Measure.pi fun k : ι ↦ poissonMeasure (Λ {k}).toNNReal := by
  have hP := isPoissonRandomMeasure_poissonPPLaw Λ
  have hA : ∀ k : ι, MeasurableSet ({k} : Set ι) := fun k ↦ MeasurableSet.singleton k
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ι ↦ ({k} : Set ι)) :=
    fun _ _ hij ↦ Set.disjoint_singleton.mpr hij
  have hfloor : Measurable (fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊) := by fun_prop
  have hind : iIndepFun (fun (k : ι) (η : PointPattern ι) ↦ pointPatternFinCount η k)
      (poissonPPLaw Λ) :=
    (hP.iIndepFun_eval hA hdisj).comp (fun _ x ↦ ⌊x.toNNReal⌋₊) (fun _ ↦ hfloor)
  have hlaw : ∀ k : ι, HasLaw (fun η : PointPattern ι ↦ pointPatternFinCount η k)
      (poissonMeasure (Λ {k}).toNNReal) (poissonPPLaw Λ) :=
    fun k ↦ hP.hasLaw_natFloor (hA k) (measure_lt_top Λ {k})
  exact (hind.hasLaw_pi hlaw).map_eq

end EquivAndPushforward

private lemma count_withDensity_singleton_apply {ι : Type*} [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (f : ι → ℝ≥0∞) (k : ι) :
    (Measure.count.withDensity f) {k} = f k := by
  rw [withDensity_apply _ (MeasurableSet.singleton k), Measure.restrict_singleton,
    Measure.count_singleton' (MeasurableSet.singleton k), one_smul,
    lintegral_dirac' k Measurable.of_discrete]

private lemma count_withDensity_singleton_toNNReal {ι : Type*} [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (laVec : ι → ℝ≥0) (k : ι) :
    ((Measure.count.withDensity fun j ↦ (laVec j : ℝ≥0∞)) {k}).toNNReal = laVec k := by
  rw [count_withDensity_singleton_apply, ENNReal.toNNReal_coe]

private instance instIsFiniteMeasureCountWithDensity {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (laVec : ι → ℝ≥0) :
    IsFiniteMeasure (Measure.count.withDensity fun k ↦ (laVec k : ℝ≥0∞)) := by
  cases nonempty_fintype ι
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_fintype]
  exact ENNReal.sum_lt_top.mpr fun k _ ↦ ENNReal.mul_lt_top ENNReal.coe_lt_top (by simp)

section FiniteAlphabetBridges

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- Pushing `poissonPPLaw (Measure.count.withDensity (fun k ↦ (laVec k : ℝ≥0∞)))` forward along
`pointPatternFinCount` yields `Measure.pi (fun k : ι ↦ poissonMeasure (laVec k))`. -/
theorem map_pointPatternFinCount_poissonPPLaw (laVec : ι → ℝ≥0) :
    (poissonPPLaw (Measure.count.withDensity fun k ↦ (laVec k : ℝ≥0∞))).map
        pointPatternFinCount =
      Measure.pi fun k : ι ↦ poissonMeasure (laVec k) := by
  rw [map_pointPatternFinCount_poissonPPLaw_of_isFiniteMeasure]
  simp_rw [count_withDensity_singleton_toNNReal]

/-- Pushing the full-measure pullback of `poissonPPLaw` on `FinitePointPattern ι` forward along
`pointPatternFinEquiv` yields `Measure.pi (fun k : ι ↦ poissonMeasure (laVec k))`. -/
theorem map_pointPatternFinEquiv_poissonPPLaw (laVec : ι → ℝ≥0) :
    let Λ := Measure.count.withDensity fun k ↦ (laVec k : ℝ≥0∞)
    ((poissonPPLaw Λ).comap (Subtype.val : FinitePointPattern ι → PointPattern ι)).map
        pointPatternFinEquiv =
      Measure.pi fun k : ι ↦ poissonMeasure (laVec k) := by
  intro Λ
  change (finitePoissonPPLawSub Λ).map pointPatternFinEquiv = _
  have hcomp : (pointPatternFinEquiv : FinitePointPattern ι → ι → ℕ) =
      pointPatternFinCount ∘ Subtype.val := rfl
  rw [hcomp, ← Measure.map_map measurable_pointPatternFinCount measurable_subtype_coe,
    map_val_finitePoissonPPLawSub, map_pointPatternFinCount_poissonPPLaw]

/-- Rényi divergence equality between finite-space `poissonPPLaw` and the product Poisson law with
singleton rates `(Λ {k}).toNNReal` and `(Μ {k}).toNNReal`. -/
theorem renyiDiv_poissonPPLaw_eq_renyiDiv_pi_poissonMeasure
    (α : ℝ≥0∞) (Λ Μ : Measure ι) [IsFiniteMeasure Λ] [IsFiniteMeasure Μ] :
    renyiDiv α (poissonPPLaw Λ) (poissonPPLaw Μ) =
      renyiDiv α (Measure.pi fun k : ι ↦ poissonMeasure (Λ {k}).toNNReal)
        (Measure.pi fun k : ι ↦ poissonMeasure (Μ {k}).toNNReal) := by
  have hval : (inferInstance : MeasurableSpace (FinitePointPattern ι)) =
      MeasurableSpace.comap (Subtype.val : FinitePointPattern ι → PointPattern ι)
        inferInstance := rfl
  have hmap (Ν : Measure ι) [IsFiniteMeasure Ν] :
      (finitePoissonPPLawSub Ν).map pointPatternFinEquiv =
        Measure.pi fun k : ι ↦ poissonMeasure (Ν {k}).toNNReal := by
    have hcomp : (pointPatternFinEquiv : FinitePointPattern ι → ι → ℕ) =
        pointPatternFinCount ∘ Subtype.val := rfl
    rw [hcomp, ← Measure.map_map measurable_pointPatternFinCount measurable_subtype_coe,
      map_val_finitePoissonPPLawSub, map_pointPatternFinCount_poissonPPLaw_of_isFiniteMeasure]
  rw [← map_val_finitePoissonPPLawSub Λ, ← map_val_finitePoissonPPLawSub Μ,
    renyiDiv_map_of_comap α hval, ← renyiDiv_map_measurableEquiv α pointPatternFinEquiv,
    hmap Λ, hmap Μ]

/-- Rényi divergence equality between finite-space `poissonPPLaw` with counting-measure densities
`laVec, μVec : ι → ℝ≥0` and the independent Poisson vector laws. -/
theorem renyiDiv_poissonPPLaw_count_withDensity (α : ℝ≥0∞) (laVec μVec : ι → ℝ≥0) :
    renyiDiv α (poissonPPLaw (Measure.count.withDensity fun k ↦ (laVec k : ℝ≥0∞)))
        (poissonPPLaw (Measure.count.withDensity fun k ↦ (μVec k : ℝ≥0∞))) =
      renyiDiv α (Measure.pi fun k : ι ↦ poissonMeasure (laVec k))
        (Measure.pi fun k : ι ↦ poissonMeasure (μVec k)) := by
  rw [renyiDiv_poissonPPLaw_eq_renyiDiv_pi_poissonMeasure]
  simp_rw [count_withDensity_singleton_toNNReal]

/-- Chernoff information equality between finite-space `poissonPPLaw` and the product Poisson law
with singleton rates `(Λ {k}).toNNReal` and `(Μ {k}).toNNReal`. -/
theorem chernoffInfo_poissonPPLaw_eq_chernoffInfo_pi_poissonMeasure
    (Λ Μ : Measure ι) [IsFiniteMeasure Λ] [IsFiniteMeasure Μ] :
    chernoffInfo (poissonPPLaw Λ) (poissonPPLaw Μ) =
      chernoffInfo (Measure.pi fun k : ι ↦ poissonMeasure (Λ {k}).toNNReal)
        (Measure.pi fun k : ι ↦ poissonMeasure (Μ {k}).toNNReal) := by
  rw [chernoffInfo_def, chernoffInfo_def]
  refine biSup_congr_Ioo fun α _ ↦ ?_
  rw [renyiDiv_poissonPPLaw_eq_renyiDiv_pi_poissonMeasure]

end FiniteAlphabetBridges

/-- Representation of finite-space Poisson point-pattern Chernoff information via generalized
Tsallis divergence: $C(P_\Lambda \Vert P_\mathrm{M}) = \sup_{\alpha \in (0, 1)} (1 - \alpha)
T_\alpha(\Lambda \Vert \mathrm{M})$. -/
theorem chernoffInfo_poissonPPLaw_eq_iSup_tsallisDiv
    {ι : Type*} [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (Λ Μ : Measure ι) [IsFiniteMeasure Λ] [IsFiniteMeasure Μ] :
    chernoffInfo (poissonPPLaw Λ) (poissonPPLaw Μ) =
      ⨆ α ∈ Set.Ioo (0 : ℝ≥0) 1, ((1 - α : ℝ≥0) : ℝ≥0∞) * tsallisDiv α Λ Μ := by
  cases nonempty_fintype ι
  have hd (Ν : Measure ι) [IsFiniteMeasure Ν] :
      Ν = Measure.count.withDensity (fun k : ι ↦ (((Ν {k}).toNNReal : ℝ≥0) : ℝ≥0∞)) := by
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [count_withDensity_singleton_apply]
    exact (ENNReal.coe_toNNReal (measure_ne_top Ν {k})).symm
  rw [chernoffInfo_def]
  refine biSup_congr_Ioo fun α _ ↦ ?_
  rw [renyiDiv_poissonPPLaw_eq_renyiDiv_pi_poissonMeasure, renyiDiv_pi,
    tsallisDiv_eq_lintegral_of_densities α Measurable.of_discrete Measurable.of_discrete
      (hd Λ) (hd Μ), lintegral_fintype]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [renyiDiv_poissonMeasure, Measure.count_singleton' (MeasurableSet.singleton k), mul_one]

end PointPatternFinEquiv

section ChernoffHellingerFormula

private lemma chernoffHellingerTerm_nonneg {α : ℝ≥0} (hα : α ∈ Set.Ioo (0 : ℝ≥0) 1)
    (s t : ℝ≥0) :
    0 ≤ (α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (t : ℝ) -
      (s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ)) := by
  have h1α : 0 < 1 - (α : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hα.2)
  exact sub_nonneg.mpr (Real.geom_mean_le_arith_mean2_weighted α.coe_nonneg h1α.le
    s.coe_nonneg t.coe_nonneg (add_sub_cancel (α : ℝ) 1))

private lemma one_sub_mul_renyiDiv_poissonMeasure {α : ℝ≥0} (hα : α ∈ Set.Ioo (0 : ℝ≥0) 1)
    (s t : ℝ≥0) :
    ((1 - α : ℝ≥0) : ℝ≥0∞) * renyiDiv (α : ℝ≥0∞) (poissonMeasure s) (poissonMeasure t) =
      ENNReal.ofReal ((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (t : ℝ) -
        (s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ))) := by
  have h1α : 0 < 1 - (α : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hα.2)
  rw [renyiDiv_poissonMeasure, tsallisIntegrand_of_lt_one hα.1 hα.2,
    coe_one_sub_eq_ofReal hα.2, ← ENNReal.ofReal_mul h1α.le, mul_div_cancel₀ _ h1α.ne']

/-- **Chernoff–Hellinger divergence formula for Poisson vectors (coordinatewise `ofReal` form)**. -/
theorem chernoffInfo_pi_poissonMeasure {ι : Type*} [Fintype ι] (laVec μVec : ι → ℝ≥0) :
    chernoffInfo (Measure.pi fun k : ι ↦ poissonMeasure (laVec k))
        (Measure.pi fun k : ι ↦ poissonMeasure (μVec k)) =
      ⨆ α ∈ Set.Ioo (0 : ℝ≥0) 1,
        ∑ k : ι, ENNReal.ofReal
          ((α : ℝ) * (laVec k : ℝ) + (1 - (α : ℝ)) * (μVec k : ℝ) -
            (laVec k : ℝ) ^ (α : ℝ) * (μVec k : ℝ) ^ (1 - (α : ℝ))) := by
  rw [chernoffInfo_def]
  refine biSup_congr_Ioo fun α hα ↦ ?_
  rw [renyiDiv_pi, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ one_sub_mul_renyiDiv_poissonMeasure hα (laVec k) (μVec k)

/-- **Chernoff–Hellinger divergence formula for Poisson vectors (single-`ofReal` sum form)**. -/
theorem chernoffInfo_pi_poissonMeasure_ofReal_sum {ι : Type*} [Fintype ι]
    (laVec μVec : ι → ℝ≥0) :
    chernoffInfo (Measure.pi fun k : ι ↦ poissonMeasure (laVec k))
        (Measure.pi fun k : ι ↦ poissonMeasure (μVec k)) =
      ⨆ α ∈ Set.Ioo (0 : ℝ≥0) 1,
        ENNReal.ofReal (∑ k : ι,
          ((α : ℝ) * (laVec k : ℝ) + (1 - (α : ℝ)) * (μVec k : ℝ) -
            (laVec k : ℝ) ^ (α : ℝ) * (μVec k : ℝ) ^ (1 - (α : ℝ)))) := by
  rw [chernoffInfo_pi_poissonMeasure]
  refine biSup_congr_Ioo fun α hα ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ chernoffHellingerTerm_nonneg hα (laVec k) (μVec k)]

/-- Universal sum upper bound on the Chernoff information of finite Poisson vectors. -/
theorem chernoffInfo_pi_poissonMeasure_le_sum_add {ι : Type*} [Fintype ι]
    (laVec μVec : ι → ℝ≥0) :
    chernoffInfo (Measure.pi fun k : ι ↦ poissonMeasure (laVec k))
        (Measure.pi fun k : ι ↦ poissonMeasure (μVec k)) ≤
      ∑ k : ι, ((laVec k : ℝ≥0∞) + (μVec k : ℝ≥0∞)) := by
  rw [chernoffInfo_pi_poissonMeasure]
  refine iSup₂_le fun α hα ↦ Finset.sum_le_sum fun k _ ↦ ?_
  have hprod : 0 ≤ (laVec k : ℝ) ^ (α : ℝ) * (μVec k : ℝ) ^ (1 - (α : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg (laVec k).coe_nonneg _)
      (Real.rpow_nonneg (μVec k).coe_nonneg _)
  have h1 : (α : ℝ) * (laVec k : ℝ) ≤ 1 * (laVec k : ℝ) :=
    mul_le_mul_of_nonneg_right (NNReal.coe_lt_coe.mpr hα.2).le (laVec k).coe_nonneg
  have h2 : (1 - (α : ℝ)) * (μVec k : ℝ) ≤ 1 * (μVec k : ℝ) :=
    mul_le_mul_of_nonneg_right (sub_le_self 1 α.coe_nonneg) (μVec k).coe_nonneg
  rw [← ENNReal.ofReal_coe_nnreal (p := laVec k), ← ENNReal.ofReal_coe_nnreal (p := μVec k),
    ← ENNReal.ofReal_add (laVec k).coe_nonneg (μVec k).coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Finiteness of Chernoff information between finite-dimensional Poisson vector laws. -/
theorem chernoffInfo_pi_poissonMeasure_lt_top {ι : Type*} [Fintype ι] (laVec μVec : ι → ℝ≥0) :
    chernoffInfo (Measure.pi fun k : ι ↦ poissonMeasure (laVec k))
        (Measure.pi fun k : ι ↦ poissonMeasure (μVec k)) < ∞ :=
  (chernoffInfo_pi_poissonMeasure_le_sum_add laVec μVec).trans_lt
    (ENNReal.sum_lt_top.mpr fun _ _ ↦
      ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩)

/-- **Chernoff–Hellinger divergence formula for finite-space Poisson point patterns
(coordinatewise `ofReal` form)**. -/
theorem chernoffInfo_poissonPPLaw_count_withDensity
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (laVec μVec : ι → ℝ≥0) :
    chernoffInfo (poissonPPLaw (Measure.count.withDensity fun k ↦ (laVec k : ℝ≥0∞)))
        (poissonPPLaw (Measure.count.withDensity fun k ↦ (μVec k : ℝ≥0∞))) =
      ⨆ α ∈ Set.Ioo (0 : ℝ≥0) 1,
        ∑ k : ι, ENNReal.ofReal
          ((α : ℝ) * (laVec k : ℝ) + (1 - (α : ℝ)) * (μVec k : ℝ) -
            (laVec k : ℝ) ^ (α : ℝ) * (μVec k : ℝ) ^ (1 - (α : ℝ))) := by
  rw [chernoffInfo_poissonPPLaw_eq_chernoffInfo_pi_poissonMeasure]
  simp_rw [count_withDensity_singleton_toNNReal]
  exact chernoffInfo_pi_poissonMeasure laVec μVec

/-- **Chernoff–Hellinger divergence formula for finite-space Poisson point patterns
(single-`ofReal` sum form)**. -/
theorem chernoffInfo_poissonPPLaw_count_withDensity_ofReal_sum
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (laVec μVec : ι → ℝ≥0) :
    chernoffInfo (poissonPPLaw (Measure.count.withDensity fun k ↦ (laVec k : ℝ≥0∞)))
        (poissonPPLaw (Measure.count.withDensity fun k ↦ (μVec k : ℝ≥0∞))) =
      ⨆ α ∈ Set.Ioo (0 : ℝ≥0) 1,
        ENNReal.ofReal (∑ k : ι,
          ((α : ℝ) * (laVec k : ℝ) + (1 - (α : ℝ)) * (μVec k : ℝ) -
            (laVec k : ℝ) ^ (α : ℝ) * (μVec k : ℝ) ^ (1 - (α : ℝ)))) := by
  rw [chernoffInfo_poissonPPLaw_count_withDensity]
  refine biSup_congr_Ioo fun α hα ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ chernoffHellingerTerm_nonneg hα (laVec k) (μVec k)]

/-- Finiteness of Chernoff information between finite-space `poissonPPLaw` distributions. -/
theorem chernoffInfo_poissonPPLaw_count_withDensity_lt_top
    {ι : Type*} [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (laVec μVec : ι → ℝ≥0) :
    chernoffInfo (poissonPPLaw (Measure.count.withDensity fun k ↦ (laVec k : ℝ≥0∞)))
        (poissonPPLaw (Measure.count.withDensity fun k ↦ (μVec k : ℝ≥0∞))) < ∞ := by
  cases nonempty_fintype ι
  rw [chernoffInfo_poissonPPLaw_eq_chernoffInfo_pi_poissonMeasure]
  simp_rw [count_withDensity_singleton_toNNReal]
  exact chernoffInfo_pi_poissonMeasure_lt_top laVec μVec

/-- Explicit `Fin K` specialization of the Chernoff–Hellinger divergence formula for Poisson point
pattern distributions on $\{0, \dots, K - 1\}$. -/
theorem chernoffInfo_poissonPPLaw_fin (K : ℕ) (laVec μVec : Fin K → ℝ≥0) :
    chernoffInfo (poissonPPLaw (Measure.count.withDensity fun k ↦ (laVec k : ℝ≥0∞)))
        (poissonPPLaw (Measure.count.withDensity fun k ↦ (μVec k : ℝ≥0∞))) =
      ⨆ α ∈ Set.Ioo (0 : ℝ≥0) 1,
        ∑ k : Fin K, ENNReal.ofReal
          ((α : ℝ) * (laVec k : ℝ) + (1 - (α : ℝ)) * (μVec k : ℝ) -
            (laVec k : ℝ) ^ (α : ℝ) * (μVec k : ℝ) ^ (1 - (α : ℝ))) :=
  chernoffInfo_poissonPPLaw_count_withDensity laVec μVec

end ChernoffHellingerFormula

/-! ### 4. Intended-domain non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness on `Fin 2` with distinct Poisson rate vectors `(1, 4)` and
`(4, 1)`: both the product Poisson vector law and the finite-set `poissonPPLaw` have exact Chernoff
information equal to `1` (hence strictly positive and finite), and the minimum Bayes risk decays
exponentially at rate at least $e^{-n}$ for every sample size `n`. -/
theorem exists_chernoffInfo_poissonVector_pos :
    ∃ laVec μVec : Fin 2 → ℝ≥0,
      laVec ≠ μVec ∧
      let P₀ := Measure.pi fun k : Fin 2 ↦ poissonMeasure (laVec k)
      let P₁ := Measure.pi fun k : Fin 2 ↦ poissonMeasure (μVec k)
      let Q₀ := poissonPPLaw (Measure.count.withDensity fun k ↦ (laVec k : ℝ≥0∞))
      let Q₁ := poissonPPLaw (Measure.count.withDensity fun k ↦ (μVec k : ℝ≥0∞))
      chernoffInfo P₀ P₁ = 1 ∧ chernoffInfo Q₀ Q₁ = 1 ∧
      0 < chernoffInfo P₀ P₁ ∧ chernoffInfo P₀ P₁ < ∞ ∧
      ∀ (π₀ π₁ : ℝ≥0) (n : ℕ),
        (⨅ (θhat : (Fin n → Fin 2 → ℕ) → Bool) (_ : Measurable θhat),
          bayesRisk π₀ π₁ P₀ P₁ n θhat) ≤
            ((π₀ ⊔ π₁ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
  let laVec : Fin 2 → ℝ≥0 := Fin.cases 1 (fun _ ↦ 4)
  let μVec : Fin 2 → ℝ≥0 := Fin.cases 4 (fun _ ↦ 1)
  have hla0 : laVec 0 = 1 := rfl
  have hla1 : laVec 1 = 4 := rfl
  have hμ0 : μVec 0 = 4 := rfl
  have hμ1 : μVec 1 = 1 := rfl
  have hne : laVec ≠ μVec := fun h ↦ by
    have h0 := congrFun h 0; rw [hla0, hμ0] at h0; norm_num at h0
  have hC_pi : chernoffInfo (Measure.pi fun k : Fin 2 ↦ poissonMeasure (laVec k))
      (Measure.pi fun k : Fin 2 ↦ poissonMeasure (μVec k)) = 1 := by
    rw [chernoffInfo_pi_poissonMeasure_ofReal_sum]
    apply le_antisymm
    · refine iSup₂_le fun α _ ↦ ?_
      rw [Fin.sum_univ_two, hla0, hla1, hμ0, hμ1]
      simp only [NNReal.coe_one, NNReal.coe_ofNat, Real.one_rpow, mul_one, one_mul]
      have hprod : (4 : ℝ) ^ (α : ℝ) * (4 : ℝ) ^ (1 - (α : ℝ)) = 4 := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 4), add_sub_cancel, Real.rpow_one]
      have hgm : 4 ≤ (4 : ℝ) ^ (α : ℝ) + (4 : ℝ) ^ (1 - (α : ℝ)) := by
        have hpos1 : 0 < (4 : ℝ) ^ (α : ℝ) := Real.rpow_pos_of_pos (by positivity) _
        have hpos2 : 0 < (4 : ℝ) ^ (1 - (α : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
        have hsq : 0 ≤ (Real.sqrt ((4 : ℝ) ^ (α : ℝ)) -
            Real.sqrt ((4 : ℝ) ^ (1 - (α : ℝ)))) ^ 2 := sq_nonneg _
        rw [sub_sq, Real.sq_sqrt hpos1.le, Real.sq_sqrt hpos2.le, mul_assoc 2,
          ← Real.sqrt_mul hpos1.le, hprod,
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq zero_le_two]] at hsq
        linarith
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · have hmem : (1 / 2 : ℝ≥0) ∈ Set.Ioo (0 : ℝ≥0) 1 := ⟨by norm_num, by norm_num⟩
      refine le_trans ?_ (le_biSup (fun α : ℝ≥0 ↦ ENNReal.ofReal (∑ k : Fin 2,
        ((α : ℝ) * (laVec k : ℝ) + (1 - (α : ℝ)) * (μVec k : ℝ) -
          (laVec k : ℝ) ^ (α : ℝ) * (μVec k : ℝ) ^ (1 - (α : ℝ))))) hmem)
      rw [Fin.sum_univ_two, hla0, hla1, hμ0, hμ1]
      simp only [NNReal.coe_one, NNReal.coe_ofNat, Real.one_rpow, mul_one, one_mul]
      have h4 : (4 : ℝ) ^ ((1 / 2 : ℝ≥0) : ℝ) = 2 := by
        rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have h4' : (4 : ℝ) ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) = 2 := by
        rw [show (1 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [h4, h4', show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]; norm_num
  have hC_pp : chernoffInfo
      (poissonPPLaw (Measure.count.withDensity fun k ↦ (laVec k : ℝ≥0∞)))
      (poissonPPLaw (Measure.count.withDensity fun k ↦ (μVec k : ℝ≥0∞))) = 1 := by
    rw [chernoffInfo_poissonPPLaw_count_withDensity, ← chernoffInfo_pi_poissonMeasure, hC_pi]
  refine ⟨laVec, μVec, hne, hC_pi, hC_pp, by simp [hC_pi], by simp [hC_pi], fun π₀ π₁ n ↦ ?_⟩
  refine (iInf_bayesRisk_le_expNeg_chernoffInfo π₀ π₁ _ _ n).trans_eq ?_
  rw [hC_pi, mul_one]
  have hcoe : (n : ℝ≥0∞) = ((n : ℝ≥0) : ℝ≥0∞) := rfl
  rw [hcoe, ENNReal.expNeg_coe, NNReal.coe_natCast]
  rfl

end Witness

end Papers.arxiv_2404_00294
