module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Shin Huang, Peter Just, Hanyun Yin,
   Krishna Narayanan, Ruihong Huang, Chao Tian, "OD-Stega: LLM-Based Relatively Secure
   Steganography via Optimized Distributions", arXiv:2410.04328 (v1),
   https://arxiv.org/abs/2410.04328v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Distributions, Divergences, Softmax, and Temperature Scaling for OD-Stega

Foundational finite-vocabulary probability definitions and divergence identities for
*OD-Stega: LLM-Based Relatively Secure Steganography via Optimized Distributions*
(`arXiv:2410.04328v1`), built on `PMF`, `InformationTheory.discreteKLDiv`,
`InformationTheory.pmfShannonEntropyReal`, `InformationTheory.klDiv`, and
`ProbabilityTheory.probTvDist`.

## Main declarations

- **Discrete KL divergence on `PMF V`**: `discreteKLDivPMF`, `discreteKLDivPMF_def`,
  `discreteKLDivPMF_eq_sum`, `discreteKLDivPMF_self`, `discreteKLDivPMF_nonneg`,
  `discreteKLDivPMF_eq_zero_iff`, `discreteKLDivPMF_pos_of_ne`, `klDiv_toMeasure_eq_ofReal`,
  `klDiv_toMeasure_eq_top_of_not_support_subset`, `klDiv_toMeasure_le_ofReal_iff`.
- **$\ell^1$ total variation divergence**: `tvDistL1`, `tvDistL1_def`, `tvDistL1_self`,
  `tvDistL1_nonneg`, `tvDistL1_symm`, `tvDistL1_triangle`, `tvDistL1_le_two`,
  `tvDistL1_eq_zero_iff`, `tvDistL1_eq_two_mul_probTvDist`.
- **Support cardinality, uniform distribution on support, and maximum KL budget**: `supportCard`,
  `supportCard_pos`, `supportCard_le_card`, `supportCard_eq_card_of_support_univ`,
  `uniformOnSupport`, `uniformOnSupport_apply_mem`, `uniformOnSupport_apply_notMem`,
  `uniformOnSupport_apply_toReal`, `support_uniformOnSupport`,
  `pmfShannonEntropyReal_uniformOnSupport`, `pmfShannonEntropyReal_le_log_supportCard`,
  `pmfShannonEntropyReal_eq_log_supportCard_iff`, `klMaxBudget`, `klMaxBudget_eq_avg_log`,
  `klMaxBudget_nonneg`, `klMaxBudget_eq_zero_iff`.
- **Exponential tilting, temperature scaling, and softmax**: `tiltedPartition`, `expTilted`,
  `tempScale`, `softmax`, `tempScale_softmax_eq_softmax_div`.
- **Arbitrary-base log invariance**: `pmfShannonEntropyBase`, `discreteKLDivBase`, and base-change
  equivalence lemmas for $1 < b$.
- **Non-vacuity witness**: `exists_softmax_nonuniform_fin_three`.

## Source correspondence

In `ARR2025May_July.tex` (`arXiv:2410.04328v1`):
- Section 3.1 (Eq. (1)–(5)): Shannon entropy objective and KL / total-variation constraints
  (`discreteKLDivPMF`, `tvDistL1`, `pmfShannonEntropyBase`, `discreteKLDivBase`).
- Section 3.2: positive-support count $N_i$ (`supportCard`), uniform distribution on support
  (`uniformOnSupport`), threshold $\delta_{\max}$ (`klMaxBudget`), and temperature-scaled
  distribution (`tiltedPartition`, `expTilted`, `tempScale`).
- Remark 1 and Appendix B:
  logit-scaling equivalence (`softmax`, `tempScale_softmax_eq_softmax_div`).
- Appendix E (`\label{pf:TV_solution}`, line 653): unnormalized $\ell^1$
  total-variation distance $D_{TV}(Q \Vert P) = \sum_j |Q_j - P_j|$ (`tvDistL1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_2410_04328

section DiscreteKLDivPMF

variable {V : Type*} [Fintype V]

/-- Discrete Kullback–Leibler divergence $D_{\mathrm{KL}}(Q \Vert P) =
\sum_{j : Q(j) \ne 0} Q(j) \log(Q(j) / P(j))$ in nats between probability mass functions on a
finite vocabulary `V`. -/
def discreteKLDivPMF (Q P : PMF V) : ℝ :=
  InformationTheory.discreteKLDiv (fun j ↦ (Q j).toReal) (fun j ↦ (P j).toReal)

/-- Definitional unfolding of `discreteKLDivPMF`. -/
lemma discreteKLDivPMF_def (Q P : PMF V) :
    discreteKLDivPMF Q P =
      InformationTheory.discreteKLDiv (fun j ↦ (Q j).toReal) (fun j ↦ (P j).toReal) := by rfl

/-- Unfiltered finite-sum formula for `discreteKLDivPMF` using Mathlib's `0 * log 0 = 0`
convention. -/
lemma discreteKLDivPMF_eq_sum (Q P : PMF V) :
    discreteKLDivPMF Q P = ∑ j : V, (Q j).toReal * Real.log ((Q j).toReal / (P j).toReal) :=
  InformationTheory.discreteKLDiv_eq_sum _ _

/-- The discrete KL divergence from a distribution to itself vanishes. -/
@[simp, grind =]
lemma discreteKLDivPMF_self (P : PMF V) : discreteKLDivPMF P P = 0 :=
  InformationTheory.discreteKLDiv_self _

omit [Fintype V] in
private lemma toReal_eq_zero_of_support_subset {Q P : PMF V} (hsub : Q.support ⊆ P.support)
    {j : V} (hPj : (P j).toReal = 0) : (Q j).toReal = 0 := by
  have hP0 : P j = 0 := ((ENNReal.toReal_eq_zero_iff (P j)).1 hPj).resolve_right (P.apply_ne_top j)
  have hj_not_P : j ∉ P.support := (P.apply_eq_zero_iff j).1 hP0
  have hj_not_Q : j ∉ Q.support := fun hjQ ↦ hj_not_P (hsub hjQ)
  rw [(Q.apply_eq_zero_iff j).2 hj_not_Q, ENNReal.toReal_zero]

/-- **Gibbs' inequality** for `discreteKLDivPMF`: whenever `Q.support ⊆ P.support`,
`0 ≤ discreteKLDivPMF Q P`. -/
theorem discreteKLDivPMF_nonneg {Q P : PMF V} (hsub : Q.support ⊆ P.support) :
    0 ≤ discreteKLDivPMF Q P :=
  InformationTheory.discreteKLDiv_nonneg
    (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ ENNReal.toReal_nonneg)
    Q.sum_toReal_eq_one
    P.sum_toReal_eq_one
    (fun _ ↦ toReal_eq_zero_of_support_subset hsub)

private lemma pmf_toMeasure_ac_iff_support_subset {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] (Q P : PMF V) :
    Q.toMeasure ≪ P.toMeasure ↔ Q.support ⊆ P.support := by
  refine ⟨fun hac j hj ↦ ?_, fun hsub ↦ Measure.AbsolutelyContinuous.mk fun s hs hPs ↦ ?_⟩
  · rw [PMF.mem_support_iff] at hj ⊢
    intro hPj; apply hj
    have hP0 : P.toMeasure {j} = 0 := by
      rw [P.toMeasure_apply_singleton j (measurableSet_singleton j), hPj]
    have hQ0 := hac hP0
    rwa [Q.toMeasure_apply_singleton j (measurableSet_singleton j)] at hQ0
  · rw [Q.toMeasure_apply hs]
    rw [P.toMeasure_apply hs, tsum_eq_zero_iff] at hPs
    refine tsum_eq_zero_iff.mpr fun j ↦ ?_
    by_cases hjs : j ∈ s
    · have hPj : P j = 0 := by simpa [hjs] using hPs j
      have hQj : Q j = 0 := by by_contra hne; exact (hsub ((Q.mem_support_iff j).2 hne)) hPj
      simp [hjs, hQj]
    · simp [hjs]

/-- When `Q.support ⊆ P.support`, the measure-theoretic `InformationTheory.klDiv` between
`Q.toMeasure` and `P.toMeasure` equals `ENNReal.ofReal (discreteKLDivPMF Q P)`. -/
theorem klDiv_toMeasure_eq_ofReal [MeasurableSpace V] [MeasurableSingletonClass V]
    {Q P : PMF V} (hsub : Q.support ⊆ P.support) :
    InformationTheory.klDiv Q.toMeasure P.toMeasure = ENNReal.ofReal (discreteKLDivPMF Q P) := by
  have hac : Q.toMeasure ≪ P.toMeasure := (pmf_toMeasure_ac_iff_support_subset Q P).2 hsub
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr Q.toMeasure P.toMeasure) (μ := Q.toMeasure) Integrable.of_finite,
    probReal_univ, probReal_univ, add_sub_cancel_right, discreteKLDivPMF_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul]
  by_cases hQj : Q j = 0
  · simp [Measure.real, Q.toMeasure_apply_singleton j (measurableSet_singleton j), hQj]
  · have hPj_meas : P.toMeasure {j} ≠ 0 := by
      rw [P.toMeasure_apply_singleton j (measurableSet_singleton j)]
      exact hsub ((Q.mem_support_iff j).2 hQj)
    rw [Measure.llr_eq_log_real_div_real_singleton Q.toMeasure P.toMeasure j hPj_meas
        (measure_ne_top _ _),
      Measure.real, Measure.real, Q.toMeasure_apply_singleton j (measurableSet_singleton j),
      P.toMeasure_apply_singleton j (measurableSet_singleton j)]

omit [Fintype V] in
/-- When `¬ Q.support ⊆ P.support`, `InformationTheory.klDiv Q.toMeasure P.toMeasure = ⊤`. -/
theorem klDiv_toMeasure_eq_top_of_not_support_subset [MeasurableSpace V]
    [MeasurableSingletonClass V] {Q P : PMF V} (hnot : ¬ Q.support ⊆ P.support) :
    InformationTheory.klDiv Q.toMeasure P.toMeasure = ⊤ :=
  klDiv_of_not_ac fun hac ↦ hnot ((pmf_toMeasure_ac_iff_support_subset Q P).1 hac)

/-- Equivalence between the extended-nonnegative KL constraint `klDiv Q.toMeasure P.toMeasure ≤
ENNReal.ofReal δ` and the finite support-plus-real KL condition for `0 ≤ δ`. -/
theorem klDiv_toMeasure_le_ofReal_iff [MeasurableSpace V] [MeasurableSingletonClass V]
    (Q P : PMF V) {δ : ℝ} (hδ : 0 ≤ δ) :
    InformationTheory.klDiv Q.toMeasure P.toMeasure ≤ ENNReal.ofReal δ ↔
      Q.support ⊆ P.support ∧ discreteKLDivPMF Q P ≤ δ := by
  by_cases hsub : Q.support ⊆ P.support
  · rw [klDiv_toMeasure_eq_ofReal hsub, ENNReal.ofReal_le_ofReal_iff hδ, and_iff_right hsub]
  · rw [klDiv_toMeasure_eq_top_of_not_support_subset hsub]
    simp [hsub]

/-- **Definiteness of discrete KL divergence**: when `Q.support ⊆ P.support`,
`discreteKLDivPMF Q P = 0 ↔ Q = P`. -/
theorem discreteKLDivPMF_eq_zero_iff {Q P : PMF V} (hsub : Q.support ⊆ P.support) :
    discreteKLDivPMF Q P = 0 ↔ Q = P := by
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have hnn : 0 ≤ discreteKLDivPMF Q P := discreteKLDivPMF_nonneg hsub
  have h0 : discreteKLDivPMF Q P = 0 ↔ ENNReal.ofReal (discreteKLDivPMF Q P) = 0 := by
    rw [ENNReal.ofReal_eq_zero]
    exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h hnn⟩
  rw [h0, ← klDiv_toMeasure_eq_ofReal hsub, InformationTheory.klDiv_eq_zero_iff,
    PMF.toMeasure_inj]

/-- When `Q.support ⊆ P.support` and `Q ≠ P`, `0 < discreteKLDivPMF Q P`. -/
theorem discreteKLDivPMF_pos_of_ne {Q P : PMF V} (hsub : Q.support ⊆ P.support) (hne : Q ≠ P) :
    0 < discreteKLDivPMF Q P :=
  lt_of_le_of_ne (discreteKLDivPMF_nonneg hsub)
    (Ne.symm (mt (discreteKLDivPMF_eq_zero_iff hsub).1 hne))

end DiscreteKLDivPMF

section TVDistL1

variable {V : Type*} [Fintype V]

/-- Unnormalized $\ell^1$ total variation divergence $D_{\mathrm{TV}}(Q \Vert P) =
\sum_{j \in V} |Q(j) - P(j)|$ between probability mass functions on a finite vocabulary `V`. -/
def tvDistL1 (Q P : PMF V) : ℝ := ∑ j : V, |(Q j).toReal - (P j).toReal|

/-- Definitional unfolding of `tvDistL1`. -/
lemma tvDistL1_def (Q P : PMF V) :
    tvDistL1 Q P = ∑ j : V, |(Q j).toReal - (P j).toReal| := by rfl

/-- The $\ell^1$ total variation divergence from a distribution to itself vanishes. -/
@[simp, grind =]
lemma tvDistL1_self (P : PMF V) : tvDistL1 P P = 0 := by simp [tvDistL1_def]

/-- The $\ell^1$ total variation divergence is always nonnegative. -/
theorem tvDistL1_nonneg (Q P : PMF V) : 0 ≤ tvDistL1 Q P :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Symmetry of `tvDistL1`. -/
theorem tvDistL1_symm (Q P : PMF V) : tvDistL1 Q P = tvDistL1 P Q := by
  rw [tvDistL1_def, tvDistL1_def]
  exact Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _

/-- Triangle inequality for `tvDistL1`. -/
theorem tvDistL1_triangle (Q R P : PMF V) : tvDistL1 Q P ≤ tvDistL1 Q R + tvDistL1 R P := by
  rw [tvDistL1_def, tvDistL1_def, tvDistL1_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ abs_sub_le _ _ _

/-- The $\ell^1$ total variation divergence between two probability mass functions is at most
`2`. -/
theorem tvDistL1_le_two (Q P : PMF V) : tvDistL1 Q P ≤ 2 := by
  calc tvDistL1 Q P
      = ∑ j : V, |(Q j).toReal - (P j).toReal| := rfl
    _ ≤ ∑ j : V, ((Q j).toReal + (P j).toReal) := Finset.sum_le_sum fun j _ ↦ by
        simpa [abs_of_nonneg (ENNReal.toReal_nonneg (a := Q j)),
          abs_of_nonneg (ENNReal.toReal_nonneg (a := P j))] using
          abs_sub (Q j).toReal (P j).toReal
    _ = (∑ j : V, (Q j).toReal) + ∑ j : V, (P j).toReal := Finset.sum_add_distrib
    _ = 2 := by rw [Q.sum_toReal_eq_one, P.sum_toReal_eq_one]; norm_num

/-- `tvDistL1 Q P = 0 ↔ Q = P`. -/
@[simp, grind =]
theorem tvDistL1_eq_zero_iff (Q P : PMF V) : tvDistL1 Q P = 0 ↔ Q = P := by
  refine ⟨fun h ↦ PMF.ext fun j ↦ ?_, fun h ↦ h ▸ tvDistL1_self P⟩
  rw [tvDistL1_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at h
  have hj : (Q j).toReal = (P j).toReal := sub_eq_zero.mp (abs_eq_zero.mp (h j (Finset.mem_univ j)))
  exact (ENNReal.toReal_eq_toReal_iff' (Q.apply_ne_top j) (P.apply_ne_top j)).1 hj

/-- Bridge between the unnormalized $\ell^1$ total variation divergence `tvDistL1` and Mathlib's
normalized `ProbabilityTheory.probTvDist` on `[0, 1]`: `tvDistL1 Q P = 2 * probTvDist Q P`. -/
theorem tvDistL1_eq_two_mul_probTvDist [MeasurableSpace V] [MeasurableSingletonClass V]
    (Q P : PMF V) :
    tvDistL1 Q P = 2 * ProbabilityTheory.probTvDist Q.toMeasure P.toMeasure := by
  rw [InformationTheory.probTvDist_eq_half_sum_abs, tvDistL1_def]
  have hsum : ∑ j : V, |(Q.toMeasure).real {j} - (P.toMeasure).real {j}| =
      ∑ j : V, |(Q j).toReal - (P j).toReal| := Finset.sum_congr rfl fun j _ ↦ by
    rw [Measure.real, Measure.real, Q.toMeasure_apply_singleton j (measurableSet_singleton j),
      P.toMeasure_apply_singleton j (measurableSet_singleton j)]
  rw [hsum]; ring

end TVDistL1

section SupportAndUniform

section

variable {V : Type*}

/-- Number of positive-probability elements in `P : PMF V`. -/
def supportCard (P : PMF V) : ℕ := P.support.ncard

/-- Definitional unfolding of `supportCard`. -/
lemma supportCard_def (P : PMF V) : supportCard P = P.support.ncard := by rfl

/-- Every probability mass function on a finite type has at least one element in its support, so
`0 < supportCard P`. -/
theorem supportCard_pos [Finite V] (P : PMF V) : 0 < supportCard P := by
  rw [supportCard_def, Set.ncard_pos (Set.toFinite _)]
  exact P.support_nonempty

end

variable {V : Type*} [Fintype V]

/-- `supportCard P` is at most `Fintype.card V`. -/
theorem supportCard_le_card (P : PMF V) : supportCard P ≤ Fintype.card V := by
  rw [supportCard_def, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- When `P` has full support `Set.univ`, `supportCard P = Fintype.card V`. -/
theorem supportCard_eq_card_of_support_univ {P : PMF V} (h : P.support = Set.univ) :
    supportCard P = Fintype.card V := by
  rw [supportCard_def, h, Set.ncard_univ, Nat.card_eq_fintype_card]

private lemma card_filter_support (P : PMF V) :
    (Finset.univ.filter (fun j : V ↦ P j ≠ 0)).card = supportCard P := by
  have hcoe : (↑(Finset.univ.filter (fun j : V ↦ P j ≠ 0)) : Set V) = P.support := by
    ext j; simp [PMF.mem_support_iff]
  rw [supportCard_def, ← hcoe, Set.ncard_coe_finset]

/-- Uniform probability mass function supported on `P.support`, assigning mass `(supportCard P)⁻¹`
to each `j ∈ P.support` and `0` elsewhere. -/
def uniformOnSupport (P : PMF V) : PMF V :=
  PMF.ofFintype (fun j ↦ if P j = 0 then 0 else (supportCard P : ℝ≥0∞)⁻¹)
    (by
      classical
      have hite : (∑ j : V, if P j = 0 then (0 : ℝ≥0∞) else (supportCard P : ℝ≥0∞)⁻¹) =
          ∑ j : V, if P j ≠ 0 then (supportCard P : ℝ≥0∞)⁻¹ else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by by_cases hj : P j = 0 <;> simp [hj]
      rw [hite, ← Finset.sum_filter, Finset.sum_const, card_filter_support, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (supportCard_pos P).ne')
          (ENNReal.natCast_ne_top _)])

/-- Definitional unfolding of `uniformOnSupport`. -/
lemma uniformOnSupport_def (P : PMF V) :
    uniformOnSupport P =
      PMF.ofFintype (fun j ↦ if P j = 0 then 0 else (supportCard P : ℝ≥0∞)⁻¹)
        (by
          classical
          have hite : (∑ j : V, if P j = 0 then (0 : ℝ≥0∞) else (supportCard P : ℝ≥0∞)⁻¹) =
              ∑ j : V, if P j ≠ 0 then (supportCard P : ℝ≥0∞)⁻¹ else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by by_cases hj : P j = 0 <;> simp [hj]
          rw [hite, ← Finset.sum_filter, Finset.sum_const, card_filter_support, nsmul_eq_mul,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (supportCard_pos P).ne')
              (ENNReal.natCast_ne_top _)]) := by rfl

/-- On `j ∈ P.support`, `uniformOnSupport P j = (supportCard P : ℝ≥0∞)⁻¹`. -/
theorem uniformOnSupport_apply_mem {P : PMF V} {j : V} (hj : j ∈ P.support) :
    uniformOnSupport P j = (supportCard P : ℝ≥0∞)⁻¹ := by
  have hne : P j ≠ 0 := (P.mem_support_iff j).1 hj
  change (if P j = 0 then (0 : ℝ≥0∞) else (supportCard P : ℝ≥0∞)⁻¹) = _
  rw [ite_eq_right hne]

/-- Outside `P.support`, `uniformOnSupport P j = 0`. -/
theorem uniformOnSupport_apply_notMem {P : PMF V} {j : V} (hj : j ∉ P.support) :
    uniformOnSupport P j = 0 := by
  have h0 : P j = 0 := (P.apply_eq_zero_iff j).2 hj
  change (if P j = 0 then (0 : ℝ≥0∞) else (supportCard P : ℝ≥0∞)⁻¹) = 0
  rw [ite_eq_left h0]

/-- Real-valued pointwise evaluation of `uniformOnSupport P`. -/
theorem uniformOnSupport_apply_toReal (P : PMF V) (j : V) :
    (uniformOnSupport P j).toReal = if P j = 0 then 0 else (supportCard P : ℝ)⁻¹ := by
  by_cases hj : P j = 0
  · have hnot : j ∉ P.support := (P.apply_eq_zero_iff j).1 hj
    rw [uniformOnSupport_apply_notMem hnot, ite_eq_left hj, ENNReal.toReal_zero]
  · have hmem : j ∈ P.support := (P.mem_support_iff j).2 hj
    rw [uniformOnSupport_apply_mem hmem, ite_eq_right hj, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]

/-- The support of `uniformOnSupport P` coincides with `P.support`. -/
@[simp]
theorem support_uniformOnSupport (P : PMF V) : (uniformOnSupport P).support = P.support := by
  ext j
  rw [PMF.mem_support_iff]
  by_cases hj : j ∈ P.support
  · rw [uniformOnSupport_apply_mem hj]
    exact ⟨fun _ ↦ hj, fun _ ↦ ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)⟩
  · rw [uniformOnSupport_apply_notMem hj]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hj⟩

/-- Real-valued Shannon entropy of `uniformOnSupport P` equals `Real.log (supportCard P)`. -/
theorem pmfShannonEntropyReal_uniformOnSupport (P : PMF V) :
    InformationTheory.pmfShannonEntropyReal (uniformOnSupport P) = Real.log (supportCard P) := by
  classical
  rw [pmfShannonEntropyReal_def]
  have hterm : ∀ j : V, Real.negMulLog (uniformOnSupport P j).toReal =
      if P j ≠ 0 then (supportCard P : ℝ)⁻¹ * Real.log (supportCard P) else 0 := fun j ↦ by
    rw [uniformOnSupport_apply_toReal]
    by_cases hj : P j = 0
    · simp [hj]
    · simp [hj, Real.negMulLog, Real.log_inv]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, card_filter_support, nsmul_eq_mul]
  have hsc : (supportCard P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (supportCard_pos P).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hsc, one_mul]

private lemma discreteKLDivPMF_uniformOnSupport {Q P : PMF V} (hsub : Q.support ⊆ P.support) :
    discreteKLDivPMF Q (uniformOnSupport P) =
      Real.log (supportCard P) - InformationTheory.pmfShannonEntropyReal Q := by
  rw [discreteKLDivPMF_eq_sum, pmfShannonEntropyReal_def]
  have hterm : ∀ j : V, (Q j).toReal * Real.log ((Q j).toReal / (uniformOnSupport P j).toReal) =
      (Q j).toReal * Real.log (supportCard P) - Real.negMulLog (Q j).toReal := fun j ↦ by
    by_cases hQj : Q j = 0
    · simp [hQj]
    · have hjP : j ∈ P.support := hsub ((Q.mem_support_iff j).2 hQj)
      have hPj_ne : P j ≠ 0 := (P.mem_support_iff j).1 hjP
      rw [uniformOnSupport_apply_toReal, ite_eq_right hPj_ne, div_inv_eq_mul,
        Real.log_mul (ENNReal.toReal_pos hQj (Q.apply_ne_top j)).ne'
          (Nat.cast_ne_zero.mpr (supportCard_pos P).ne'),
        Real.negMulLog]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Q.sum_toReal_eq_one, one_mul]

/-- Any distribution supported in `P.support` has Shannon entropy at most
`Real.log (supportCard P)`. -/
theorem pmfShannonEntropyReal_le_log_supportCard {Q P : PMF V} (hsub : Q.support ⊆ P.support) :
    InformationTheory.pmfShannonEntropyReal Q ≤ Real.log (supportCard P) := by
  have hsub' : Q.support ⊆ (uniformOnSupport P).support := by
    rwa [support_uniformOnSupport]
  have hnn := discreteKLDivPMF_nonneg hsub'
  rw [discreteKLDivPMF_uniformOnSupport hsub] at hnn
  linarith

/-- Among distributions supported in `P.support`, Shannon entropy attains
`Real.log (supportCard P)` if and only if `Q = uniformOnSupport P`. -/
theorem pmfShannonEntropyReal_eq_log_supportCard_iff {Q P : PMF V} (hsub : Q.support ⊆ P.support) :
    InformationTheory.pmfShannonEntropyReal Q = Real.log (supportCard P) ↔
      Q = uniformOnSupport P := by
  have hsub' : Q.support ⊆ (uniformOnSupport P).support := by
    rwa [support_uniformOnSupport]
  rw [← discreteKLDivPMF_eq_zero_iff hsub', discreteKLDivPMF_uniformOnSupport hsub, sub_eq_zero,
    eq_comm]

/-- Maximum meaningful KL divergence budget $\delta_{\max}(P) =
D_{\mathrm{KL}}(\mathrm{uniformOnSupport}(P) \Vert P)$ in nats. -/
def klMaxBudget (P : PMF V) : ℝ := discreteKLDivPMF (uniformOnSupport P) P

/-- Definitional unfolding of `klMaxBudget`. -/
lemma klMaxBudget_def (P : PMF V) :
    klMaxBudget P = discreteKLDivPMF (uniformOnSupport P) P := by rfl

/-- Average logarithmic formula $\delta_{\max}(P) =
N_P^{-1} \sum_{j \in \mathrm{supp}(P)} \log((N_P P(j))^{-1})$ for `klMaxBudget P`. -/
theorem klMaxBudget_eq_avg_log (P : PMF V) :
    klMaxBudget P = (supportCard P : ℝ)⁻¹ *
      ∑ j : V, if P j = 0 then 0 else Real.log (((supportCard P : ℝ) * (P j).toReal)⁻¹) := by
  rw [klMaxBudget_def, discreteKLDivPMF_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [uniformOnSupport_apply_toReal]
  by_cases hj : P j = 0
  · simp [hj]
  · rw [ite_eq_right hj, ite_eq_right hj, div_eq_mul_inv, mul_inv]

/-- `klMaxBudget P` is always nonnegative. -/
theorem klMaxBudget_nonneg (P : PMF V) : 0 ≤ klMaxBudget P :=
  discreteKLDivPMF_nonneg (support_uniformOnSupport P).subset

/-- `klMaxBudget P = 0` if and only if `P` is already uniform on its support. -/
@[simp, grind =]
theorem klMaxBudget_eq_zero_iff (P : PMF V) : klMaxBudget P = 0 ↔ P = uniformOnSupport P := by
  rw [klMaxBudget_def, discreteKLDivPMF_eq_zero_iff (support_uniformOnSupport P).subset, eq_comm]

/-- When `P ≠ uniformOnSupport P`, `0 < klMaxBudget P`. -/
theorem klMaxBudget_pos_of_ne {P : PMF V} (hne : P ≠ uniformOnSupport P) : 0 < klMaxBudget P :=
  lt_of_le_of_ne (klMaxBudget_nonneg P) (Ne.symm (mt (klMaxBudget_eq_zero_iff P).1 hne))

end SupportAndUniform

section TiltingAndSoftmax

variable {V : Type*} [Fintype V]

/-- Partition function $\sum_{j \in \mathrm{supp}(P)} P(j)^\alpha$ for exponential tilting /
temperature scaling of `P : PMF V` with exponent `α : ℝ`, skipping zero-mass tokens so `α = 0`
yields `supportCard P`. -/
def tiltedPartition (P : PMF V) (α : ℝ) : ℝ :=
  ∑ j : V, if P j = 0 then 0 else (P j).toReal ^ α

/-- Definitional unfolding of `tiltedPartition`. -/
lemma tiltedPartition_def (P : PMF V) (α : ℝ) :
    tiltedPartition P α =
      ∑ j : V, if P j = 0 then 0 else (P j).toReal ^ α := by rfl

omit [Fintype V] in
private lemma tiltedPartition_term_nonneg (P : PMF V) (α : ℝ) (j : V) :
    (0 : ℝ) ≤ if P j = 0 then 0 else (P j).toReal ^ α := by
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg ENNReal.toReal_nonneg α

/-- `tiltedPartition P α` is strictly positive for all `P : PMF V` and `α : ℝ`. -/
theorem tiltedPartition_pos (P : PMF V) (α : ℝ) : 0 < tiltedPartition P α := by
  obtain ⟨j₀, hj₀⟩ := P.support_nonempty
  have hPj₀ : P j₀ ≠ 0 := (P.mem_support_iff j₀).1 hj₀
  have hterm_pos : 0 < (if P j₀ = 0 then (0 : ℝ) else (P j₀).toReal ^ α) := by
    rw [ite_eq_right hPj₀]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hPj₀ (P.apply_ne_top j₀)) α
  exact hterm_pos.trans_le
    (Finset.single_le_sum (fun j _ ↦ tiltedPartition_term_nonneg P α j) (Finset.mem_univ j₀))

/-- At exponent `α = 1`, `tiltedPartition P 1 = 1`. -/
@[simp, grind =]
theorem tiltedPartition_one (P : PMF V) : tiltedPartition P 1 = 1 := by
  rw [tiltedPartition_def]
  have hsum : (∑ j : V, if P j = 0 then (0 : ℝ) else (P j).toReal ^ (1 : ℝ)) =
      ∑ j : V, (P j).toReal := Finset.sum_congr rfl fun j _ ↦ by
    by_cases hj : P j = 0 <;> simp [hj]
  rw [hsum, P.sum_toReal_eq_one]

/-- At exponent `α = 0`, `tiltedPartition P 0 = supportCard P`. -/
@[simp, grind =]
theorem tiltedPartition_zero (P : PMF V) : tiltedPartition P 0 = supportCard P := by
  classical
  rw [tiltedPartition_def]
  have hsum : (∑ j : V, if P j = 0 then (0 : ℝ) else (P j).toReal ^ (0 : ℝ)) =
      ∑ j : V, if P j ≠ 0 then (1 : ℝ) else 0 := Finset.sum_congr rfl fun j _ ↦ by
    by_cases hj : P j = 0 <;> simp [hj]
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, card_filter_support, nsmul_eq_mul, mul_one]

/-- Exponentially tilted probability mass function proportional to `P(j)^α` on `P.support` and
`0` outside `P.support`. -/
def expTilted (P : PMF V) (α : ℝ) : PMF V :=
  PMF.ofFintype
    (fun j ↦ ENNReal.ofReal ((if P j = 0 then 0 else (P j).toReal ^ α) / tiltedPartition P α))
    (by
      have hnn : ∀ j : V,
          0 ≤ (if P j = 0 then (0 : ℝ) else (P j).toReal ^ α) / tiltedPartition P α :=
        fun j ↦ div_nonneg (tiltedPartition_term_nonneg P α j) (tiltedPartition_pos P α).le
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn j, ← Finset.sum_div, ← tiltedPartition_def,
        div_self (tiltedPartition_pos P α).ne', ENNReal.ofReal_one])

/-- Definitional unfolding of `expTilted`. -/
lemma expTilted_def (P : PMF V) (α : ℝ) :
    expTilted P α = PMF.ofFintype
      (fun j ↦ ENNReal.ofReal ((if P j = 0 then 0 else (P j).toReal ^ α) / tiltedPartition P α))
      (by
        have hnn : ∀ j : V,
            0 ≤ (if P j = 0 then (0 : ℝ) else (P j).toReal ^ α) / tiltedPartition P α :=
          fun j ↦ div_nonneg (tiltedPartition_term_nonneg P α j) (tiltedPartition_pos P α).le
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn j, ← Finset.sum_div,
          ← tiltedPartition_def, div_self (tiltedPartition_pos P α).ne', ENNReal.ofReal_one]) := by
  rfl

/-- Real-valued pointwise evaluation of `expTilted P α`. -/
theorem expTilted_apply_toReal (P : PMF V) (α : ℝ) (j : V) :
    (expTilted P α j).toReal =
      (if P j = 0 then 0 else (P j).toReal ^ α) / tiltedPartition P α := by
  change (ENNReal.ofReal
    ((if P j = 0 then 0 else (P j).toReal ^ α) / tiltedPartition P α)).toReal = _
  exact ENNReal.toReal_ofReal
    (div_nonneg (tiltedPartition_term_nonneg P α j) (tiltedPartition_pos P α).le)

/-- Outside `P.support`, `expTilted P α j = 0`. -/
theorem expTilted_apply_notMem {P : PMF V} {α : ℝ} {j : V} (hj : j ∉ P.support) :
    expTilted P α j = 0 := by
  have h0 : P j = 0 := (P.apply_eq_zero_iff j).2 hj
  change ENNReal.ofReal ((if P j = 0 then 0 else (P j).toReal ^ α) / tiltedPartition P α) = 0
  simp [h0]

/-- Exponential tilting preserves the support of `P`. -/
@[simp]
theorem support_expTilted (P : PMF V) (α : ℝ) : (expTilted P α).support = P.support := by
  ext j
  rw [PMF.mem_support_iff, PMF.mem_support_iff]
  change ENNReal.ofReal ((if P j = 0 then 0 else (P j).toReal ^ α) / tiltedPartition P α) ≠ 0 ↔ _
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le, div_pos_iff_of_pos_right (tiltedPartition_pos P α)]
  by_cases hj : P j = 0
  · simp [hj]
  · simp [hj, Real.rpow_pos_of_pos (ENNReal.toReal_pos hj (P.apply_ne_top j)) α]

/-- At exponent `α = 1`, `expTilted P 1 = P`. -/
@[simp]
theorem expTilted_one (P : PMF V) : expTilted P 1 = P := by
  ext j
  change ENNReal.ofReal ((if P j = 0 then 0 else (P j).toReal ^ (1 : ℝ)) / tiltedPartition P 1) =
    P j
  rw [tiltedPartition_one, div_one]
  by_cases hj : P j = 0
  · simp [hj]
  · simp [hj, ENNReal.ofReal_toReal (P.apply_ne_top j)]

/-- At exponent `α = 0`, `expTilted P 0 = uniformOnSupport P`. -/
@[simp]
theorem expTilted_zero (P : PMF V) : expTilted P 0 = uniformOnSupport P := by
  ext j
  by_cases hj : j ∈ P.support
  · have hPj : P j ≠ 0 := (P.mem_support_iff j).1 hj
    rw [uniformOnSupport_apply_mem hj]
    change ENNReal.ofReal
      ((if P j = 0 then 0 else (P j).toReal ^ (0 : ℝ)) / tiltedPartition P 0) = _
    rw [ite_eq_right hPj, Real.rpow_zero, tiltedPartition_zero, one_div,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (supportCard_pos P)), ENNReal.ofReal_natCast]
  · rw [expTilted_apply_notMem hj, uniformOnSupport_apply_notMem hj]

/-- Temperature-scaled distribution with temperature `T : ℝ`, defined as `expTilted P (1 / T)`. -/
def tempScale (P : PMF V) (T : ℝ) : PMF V := expTilted P (1 / T)

/-- Definitional unfolding of `tempScale`. -/
lemma tempScale_def (P : PMF V) (T : ℝ) : tempScale P T = expTilted P (1 / T) := by rfl

/-- Real-valued pointwise evaluation of `tempScale P T`. -/
theorem tempScale_apply_toReal (P : PMF V) (T : ℝ) (j : V) :
    (tempScale P T j).toReal =
      (if P j = 0 then 0 else (P j).toReal ^ (1 / T)) / tiltedPartition P (1 / T) :=
  expTilted_apply_toReal P (1 / T) j

/-- Temperature scaling preserves the support of `P`. -/
@[simp]
theorem support_tempScale (P : PMF V) (T : ℝ) : (tempScale P T).support = P.support :=
  support_expTilted P (1 / T)

/-- Temperature scaling at `T = 1` returns `P`. -/
@[simp]
theorem tempScale_one (P : PMF V) : tempScale P 1 = P := by
  rw [tempScale_def, div_one, expTilted_one]

/-- Softmax probability mass function over a nonempty finite vocabulary `V` for logits
`Z : V → ℝ`. -/
def softmax [Nonempty V] (Z : V → ℝ) : PMF V :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (Real.exp (Z j) / ∑ k : V, Real.exp (Z k))) (by
    have hden : 0 < ∑ k : V, Real.exp (Z k) :=
      Finset.sum_pos (fun k _ ↦ Real.exp_pos (Z k)) Finset.univ_nonempty
    have hnn : ∀ j : V, 0 ≤ Real.exp (Z j) / ∑ k : V, Real.exp (Z k) :=
      fun j ↦ div_nonneg (Real.exp_pos (Z j)).le hden.le
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn j, ← Finset.sum_div, div_self hden.ne',
      ENNReal.ofReal_one])

/-- Definitional unfolding of `softmax`. -/
lemma softmax_def [Nonempty V] (Z : V → ℝ) :
    softmax Z = PMF.ofFintype (fun j ↦ ENNReal.ofReal (Real.exp (Z j) / ∑ k : V, Real.exp (Z k)))
      (by
        have hden : 0 < ∑ k : V, Real.exp (Z k) :=
          Finset.sum_pos (fun k _ ↦ Real.exp_pos (Z k)) Finset.univ_nonempty
        have hnn : ∀ j : V, 0 ≤ Real.exp (Z j) / ∑ k : V, Real.exp (Z k) :=
          fun j ↦ div_nonneg (Real.exp_pos (Z j)).le hden.le
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn j, ← Finset.sum_div, div_self hden.ne',
          ENNReal.ofReal_one]) := by rfl

/-- Real-valued pointwise evaluation of `softmax Z`. -/
theorem softmax_apply_toReal [Nonempty V] (Z : V → ℝ) (j : V) :
    (softmax Z j).toReal = Real.exp (Z j) / ∑ k : V, Real.exp (Z k) := by
  have hden : 0 < ∑ k : V, Real.exp (Z k) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos (Z k)) Finset.univ_nonempty
  change (ENNReal.ofReal (Real.exp (Z j) / ∑ k : V, Real.exp (Z k))).toReal = _
  exact ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos (Z j)).le hden.le)

/-- Every token receives strictly positive mass under `softmax Z`. -/
theorem softmax_pos [Nonempty V] (Z : V → ℝ) (j : V) :
    0 < softmax Z j := by
  have hden : 0 < ∑ k : V, Real.exp (Z k) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos (Z k)) Finset.univ_nonempty
  change 0 < ENNReal.ofReal (Real.exp (Z j) / ∑ k : V, Real.exp (Z k))
  exact ENNReal.ofReal_pos.2 (div_pos (Real.exp_pos (Z j)) hden)

/-- The support of `softmax Z` is `Set.univ`. -/
@[simp]
theorem support_softmax [Nonempty V] (Z : V → ℝ) :
    (softmax Z).support = Set.univ := by
  ext j
  simp [(softmax_pos Z j).ne']

/-- **Temperature-scaling logit equivalence**: applying temperature scaling `T ≠ 0` to `softmax Z`
yields the softmax of the scaled logits `j ↦ Z j / T`. -/
theorem tempScale_softmax_eq_softmax_div [Nonempty V]
    (Z : V → ℝ) (T : ℝ) (hT : T ≠ 0) :
    tempScale (softmax Z) T = softmax (fun j ↦ Z j / T) := by
  ext j
  refine (ENNReal.toReal_eq_toReal_iff' ((tempScale (softmax Z) T).apply_ne_top j)
    ((softmax (fun j ↦ Z j / T)).apply_ne_top j)).1 ?_
  set S : ℝ := ∑ k : V, Real.exp (Z k)
  have hS : 0 < S := Finset.sum_pos (fun k _ ↦ Real.exp_pos (Z k)) Finset.univ_nonempty
  have hpow : ∀ k : V,
      (if softmax Z k = 0 then (0 : ℝ) else (softmax Z k).toReal ^ (1 / T)) =
        Real.exp (Z k / T) / S ^ (1 / T) := fun k ↦ by
    have hk : softmax Z k ≠ 0 := (softmax_pos Z k).ne'
    have hexp_scale : Real.exp (Z k) ^ (1 / T) = Real.exp (Z k / T) := by
      calc Real.exp (Z k) ^ (1 / T)
          = Real.exp (Z k / T * T) ^ (1 / T) := by rw [div_mul_cancel₀ (Z k) hT]
        _ = (Real.exp (Z k / T) ^ T) ^ (1 / T) := by rw [Real.exp_mul]
        _ = Real.exp (Z k / T) ^ (T * (1 / T)) := by
            rw [← Real.rpow_mul (Real.exp_pos _).le]
        _ = Real.exp (Z k / T) := by rw [mul_one_div, div_self hT, Real.rpow_one]
    rw [ite_eq_right hk, softmax_apply_toReal,
      Real.div_rpow (Real.exp_pos (Z k)).le hS.le, hexp_scale]
  have hZ : tiltedPartition (softmax Z) (1 / T) = (∑ k : V, Real.exp (Z k / T)) / S ^ (1 / T) := by
    rw [tiltedPartition_def]
    simp_rw [hpow, ← Finset.sum_div]
  have hST_ne : S ^ (1 / T) ≠ 0 := (Real.rpow_pos_of_pos hS (1 / T)).ne'
  rw [tempScale_apply_toReal, hpow j, softmax_apply_toReal, hZ, div_div_div_cancel_right₀ hST_ne]

end TiltingAndSoftmax

section LogBaseInvariance

variable {V : Type*} [Fintype V]

/-- Discrete Shannon entropy of `P : PMF V` in logarithm base `b : ℝ`. -/
def pmfShannonEntropyBase (b : ℝ) (P : PMF V) : ℝ :=
  (Real.log b)⁻¹ * InformationTheory.pmfShannonEntropyReal P

/-- Definitional unfolding of `pmfShannonEntropyBase`. -/
lemma pmfShannonEntropyBase_def (b : ℝ) (P : PMF V) :
    pmfShannonEntropyBase b P =
      (Real.log b)⁻¹ * InformationTheory.pmfShannonEntropyReal P := by rfl

/-- Sum formula for `pmfShannonEntropyBase` in terms of `Real.logb b`. -/
theorem pmfShannonEntropyBase_eq_sum (b : ℝ) (P : PMF V) :
    pmfShannonEntropyBase b P = ∑ j : V, -(P j).toReal * Real.logb b (P j).toReal := by
  rw [pmfShannonEntropyBase_def, pmfShannonEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.negMulLog, Real.logb]
  ring

/-- Discrete Kullback–Leibler divergence `discreteKLDivBase b Q P` in logarithm base `b : ℝ`. -/
def discreteKLDivBase (b : ℝ) (Q P : PMF V) : ℝ :=
  (Real.log b)⁻¹ * discreteKLDivPMF Q P

/-- Definitional unfolding of `discreteKLDivBase`. -/
lemma discreteKLDivBase_def (b : ℝ) (Q P : PMF V) :
    discreteKLDivBase b Q P = (Real.log b)⁻¹ * discreteKLDivPMF Q P := by rfl

/-- Sum formula for `discreteKLDivBase` in terms of `Real.logb b`. -/
theorem discreteKLDivBase_eq_sum (b : ℝ) (Q P : PMF V) :
    discreteKLDivBase b Q P =
      ∑ j : V, (Q j).toReal * Real.logb b ((Q j).toReal / (P j).toReal) := by
  rw [discreteKLDivBase_def, discreteKLDivPMF_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.logb]
  ring

/-- At natural base `b = Real.exp 1`, `pmfShannonEntropyBase` equals `pmfShannonEntropyReal`. -/
@[simp]
lemma pmfShannonEntropyBase_exp (P : PMF V) :
    pmfShannonEntropyBase (Real.exp 1) P = InformationTheory.pmfShannonEntropyReal P := by
  simp [pmfShannonEntropyBase_def]

/-- At natural base `b = Real.exp 1`, `discreteKLDivBase` equals `discreteKLDivPMF`. -/
@[simp]
lemma discreteKLDivBase_exp (Q P : PMF V) :
    discreteKLDivBase (Real.exp 1) Q P = discreteKLDivPMF Q P := by
  simp [discreteKLDivBase_def]

/-- For `1 < b`, base-`b` Shannon entropy is nonnegative. -/
theorem pmfShannonEntropyBase_nonneg {b : ℝ} (hb : 1 < b) (P : PMF V) :
    0 ≤ pmfShannonEntropyBase b P :=
  mul_nonneg (inv_nonneg.mpr (Real.log_pos hb).le) (pmfShannonEntropyReal_nonneg P)

/-- **Base-invariance of entropy ordering**: for `1 < b`, comparing `pmfShannonEntropyBase b` is
equivalent to comparing natural-log Shannon entropy. -/
theorem pmfShannonEntropyBase_le_iff {b : ℝ} (hb : 1 < b) (Q R : PMF V) :
    pmfShannonEntropyBase b Q ≤ pmfShannonEntropyBase b R ↔
      InformationTheory.pmfShannonEntropyReal Q ≤ InformationTheory.pmfShannonEntropyReal R := by
  have hinv : 0 < (Real.log b)⁻¹ := inv_pos.mpr (Real.log_pos hb)
  rw [pmfShannonEntropyBase_def, pmfShannonEntropyBase_def, mul_le_mul_iff_right₀ hinv]

/-- Strict base-invariance of entropy ordering for `1 < b`. -/
theorem pmfShannonEntropyBase_lt_iff {b : ℝ} (hb : 1 < b) (Q R : PMF V) :
    pmfShannonEntropyBase b Q < pmfShannonEntropyBase b R ↔
      InformationTheory.pmfShannonEntropyReal Q < InformationTheory.pmfShannonEntropyReal R := by
  have hinv : 0 < (Real.log b)⁻¹ := inv_pos.mpr (Real.log_pos hb)
  rw [pmfShannonEntropyBase_def, pmfShannonEntropyBase_def, mul_lt_mul_iff_right₀ hinv]

/-- Base-invariance of entropy equality for `1 < b`. -/
theorem pmfShannonEntropyBase_eq_iff {b : ℝ} (hb : 1 < b) (Q R : PMF V) :
    pmfShannonEntropyBase b Q = pmfShannonEntropyBase b R ↔
      InformationTheory.pmfShannonEntropyReal Q = InformationTheory.pmfShannonEntropyReal R := by
  have hinv : (Real.log b)⁻¹ ≠ 0 := (inv_pos.mpr (Real.log_pos hb)).ne'
  rw [pmfShannonEntropyBase_def, pmfShannonEntropyBase_def, mul_right_inj' hinv]

/-- For `1 < b` and `Q.support ⊆ P.support`, base-`b` KL divergence is nonnegative. -/
theorem discreteKLDivBase_nonneg {b : ℝ} (hb : 1 < b) {Q P : PMF V}
    (hsub : Q.support ⊆ P.support) : 0 ≤ discreteKLDivBase b Q P :=
  mul_nonneg (inv_nonneg.mpr (Real.log_pos hb).le) (discreteKLDivPMF_nonneg hsub)

/-- For `1 < b` and `Q.support ⊆ P.support`, `discreteKLDivBase b Q P = 0 ↔ Q = P`. -/
theorem discreteKLDivBase_eq_zero_iff {b : ℝ} (hb : 1 < b) {Q P : PMF V}
    (hsub : Q.support ⊆ P.support) : discreteKLDivBase b Q P = 0 ↔ Q = P := by
  have hinv : (Real.log b)⁻¹ ≠ 0 := (inv_pos.mpr (Real.log_pos hb)).ne'
  rw [discreteKLDivBase_def, mul_eq_zero, or_iff_right hinv, discreteKLDivPMF_eq_zero_iff hsub]

/-- **Base-invariance of KL divergence constraints**: for `1 < b`, a base-`b` KL constraint with
rescaled budget `(Real.log b)⁻¹ * δ` is equivalent to the natural-log KL constraint with `δ`. -/
theorem discreteKLDivBase_le_iff {b : ℝ} (hb : 1 < b) (Q P : PMF V) (δ : ℝ) :
    discreteKLDivBase b Q P ≤ (Real.log b)⁻¹ * δ ↔ discreteKLDivPMF Q P ≤ δ := by
  have hinv : 0 < (Real.log b)⁻¹ := inv_pos.mpr (Real.log_pos hb)
  rw [discreteKLDivBase_def, mul_le_mul_iff_right₀ hinv]

/-- Equivalent form of base-`b` KL constraint scaling: for `1 < b`,
`discreteKLDivBase b Q P ≤ δ ↔ discreteKLDivPMF Q P ≤ Real.log b * δ`. -/
theorem discreteKLDivBase_le_iff_le_mul {b : ℝ} (hb : 1 < b) (Q P : PMF V) (δ : ℝ) :
    discreteKLDivBase b Q P ≤ δ ↔ discreteKLDivPMF Q P ≤ Real.log b * δ := by
  have hlog : 0 < Real.log b := Real.log_pos hb
  rw [discreteKLDivBase_def, inv_mul_le_iff₀ hlog]

/-- For `1 < b`, comparing `discreteKLDivBase b Q P` against `discreteKLDivBase b
(uniformOnSupport P) P` is equivalent to comparing `discreteKLDivPMF Q P` against `klMaxBudget P`.
-/
theorem discreteKLDivBase_le_uniformOnSupport_iff {b : ℝ} (hb : 1 < b) (Q P : PMF V) :
    discreteKLDivBase b Q P ≤ discreteKLDivBase b (uniformOnSupport P) P ↔
      discreteKLDivPMF Q P ≤ klMaxBudget P := by
  have hinv : 0 < (Real.log b)⁻¹ := inv_pos.mpr (Real.log_pos hb)
  rw [discreteKLDivBase_def, discreteKLDivBase_def, klMaxBudget_def, mul_le_mul_iff_right₀ hinv]

end LogBaseInvariance

section Witnesses

/-- Non-vacuity witness on `Fin 3`: for logits `![1, 0, -1]`, the softmax distribution `P` is not
uniform on its support and has strictly positive maximum KL budget `0 < klMaxBudget P`. -/
theorem exists_softmax_nonuniform_fin_three :
    ∃ P : PMF (Fin 3), P = softmax (![1, 0, -1] : Fin 3 → ℝ) ∧
      P ≠ uniformOnSupport P ∧ 0 < klMaxBudget P := by
  let Z : Fin 3 → ℝ := ![1, 0, -1]
  let P : PMF (Fin 3) := softmax Z
  have hne : P ≠ uniformOnSupport P := by
    intro heq
    have h01 : (P 0).toReal = (P 1).toReal := by
      have h0 := congrArg (fun R : PMF (Fin 3) ↦ (R 0).toReal) heq
      have h1 := congrArg (fun R : PMF (Fin 3) ↦ (R 1).toReal) heq
      have hu0 : (uniformOnSupport P 0).toReal = (supportCard P : ℝ)⁻¹ := by
        rw [uniformOnSupport_apply_mem (by simp [P]), ENNReal.toReal_inv, ENNReal.toReal_natCast]
      have hu1 : (uniformOnSupport P 1).toReal = (supportCard P : ℝ)⁻¹ := by
        rw [uniformOnSupport_apply_mem (by simp [P]), ENNReal.toReal_inv, ENNReal.toReal_natCast]
      linarith
    rw [softmax_apply_toReal, softmax_apply_toReal] at h01
    have hden : ∑ k : Fin 3, Real.exp (Z k) ≠ 0 :=
      (Finset.sum_pos (fun k _ ↦ Real.exp_pos (Z k)) Finset.univ_nonempty).ne'
    have hexp : Real.exp (Z 0) = Real.exp (Z 1) := (div_left_inj₀ hden).1 h01
    have hZ01 : Z 0 = Z 1 := Real.exp_injective hexp
    norm_num [Z] at hZ01
  exact ⟨P, rfl, hne, klMaxBudget_pos_of_ne hne⟩

end Witnesses

end Papers.arxiv_2410_04328

end
