module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Allen Minch, Hung Anh Vu, Anne Marie Warren, "Fast & Fair: Efficient Second-Order Robust
Optimization for Fairness in Machine Learning", arXiv:2401.02012 (v1),
https://arxiv.org/abs/2401.02012. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import PaperLib.Probability.Independence.Tuplewise
import Mathlib.Tactic

/-!
# Probabilistic Fairness Metrics, Equivalences, and Trade-Offs (`arXiv:2401.02012v1`)

Formalization of the probabilistic fairness criteria in Section 2.3 (`02_03_fairness.tex`) and the
fairness difference metrics in Section 4 (`main.tex` line 95, `04_01_synthetic_redone.tex`) of
Minch, Vu, and Warren, *Fast & Fair: Efficient Second-Order Robust Optimization for Fairness in
Machine Learning* (`arXiv:2401.02012v1`):

1. **Real-valued conditional probability**: `condProbReal` (`P.real (B ∩ A) / P.real B`),
   non-negativity, unit upper bound, agreement with `(P[A | B]).toReal`, and `Set.univ` reduction.
2. **Group fairness criteria (`02_03_fairness.tex`, eqs. (2.6)–(2.8))**:
   `SatisfiesIndependence`, `SatisfiesSeparation`, and `SatisfiesSufficiency`.
3. **Fairness difference metrics (`main.tex` §4, line 95)**: `independenceGap`, `separationGap`,
   and `sufficiencyGap` measuring absolute group disparities.
4. **Law of total probability & probabilistic equivalences** (`02_03_fairness.tex` prose and
   `\cite{barocas-hardt-narayanan}`): `prob_eq_weighted_condProbReal`,
   `satisfiesIndependence_iff_rate_eq`, `satisfiesIndependence_iff_indepFun`, zero-gap
   equivalences, `satisfiesSeparation_iff_condIndep`, and `satisfiesSufficiency_iff_condIndep`.
5. **Supplementary impossibility & trade-off theorems** (from cited reference
   `\cite{barocas-hardt-narayanan}`, not stated directly in `02_03_fairness.tex`):
   `independence_and_sufficiency_implies_equal_base_rates`, `chouldechova_group_identity`, and
   `separation_and_sufficiency_tradeoff`.
6. **Concrete `PMF.toMeasure` witnesses on `Bool × Bool × Bool`**:
   `fairEnsemblePMF` / `fairEnsemble_satisfies_all_three` (balanced noisy classifier satisfying
   all three criteria with zero gaps) and `thresholdEnsemblePMF` /
   `unfairThreshold_gap_reduction_witness` (Section 4.1 score-shifted cohort threshold reduction).

## Main declarations (in `Papers.arxiv_2401_02012.ProbabilityTheory`)

- `condProbReal`, `condProbReal_def`, `condProbReal_nonneg`, `condProbReal_le_one`,
  `condProbReal_eq_cond_toReal`, `condProbReal_univ`.
- `SatisfiesIndependence`, `satisfiesIndependence_def`, `satisfiesIndependence_iff`,
  `SatisfiesSeparation`, `satisfiesSeparation_def`, `satisfiesSeparation_iff`,
  `SatisfiesSufficiency`, `satisfiesSufficiency_def`, `satisfiesSufficiency_iff`.
- `independenceGap`, `independenceGap_def`, `independenceGap_nonneg`, `separationGap`,
  `separationGap_def`, `separationGap_nonneg`, `sufficiencyGap`, `sufficiencyGap_def`,
  `sufficiencyGap_nonneg`.
- `prob_eq_weighted_condProbReal`, `satisfiesIndependence_iff_rate_eq`,
  `satisfiesIndependence_iff_indepFun`, `independenceGap_eq_zero_iff`,
  `separationGap_eq_zero_iff`, `satisfiesSeparation_iff_separationGap_eq_zero`,
  `sufficiencyGap_eq_zero_iff`, `satisfiesSufficiency_iff_sufficiencyGap_eq_zero`,
  `satisfiesSeparation_iff_condIndep`, `satisfiesSufficiency_iff_condIndep`.
- `independence_and_sufficiency_implies_equal_base_rates`, `chouldechova_group_identity`,
  `separation_and_sufficiency_tradeoff`.
- `fairEnsemblePMF`, `fairEnsemble_satisfies_all_three`, `thresholdEnsemblePMF`,
  `unfairThreshold_gap_reduction_witness`.

## Source correspondence

- `02_03_fairness.tex` (Section 2.3): Independence
  (Eq. (2.6)), Separation (Eq. (2.7)), Sufficiency
  (Eq. (2.8)), and uncorrelatedness / conditional-independence characterizations;
  impossibility/trade-off identities are supplementary background from cited
  `\cite{barocas-hardt-narayanan}`.
- `main.tex` (Section 4, line 95) and
  `04_01_synthetic_redone.tex` (Section 4.1): absolute fairness
  difference metrics and score-shift threshold witness.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_02012
namespace ProbabilityTheory

/-! ### Real-valued conditional probability (`condProbReal`) -/

section ConditionalProbabilityReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Real-valued conditional probability `P(A ∣ B) := P.real (B ∩ A) / P.real B` on a measurable
space `(Ω, P)` (totalized to `0` when `P.real B = 0`). -/
@[expose] noncomputable def condProbReal (P : Measure Ω) (A B : Set Ω) : ℝ :=
  P.real (B ∩ A) / P.real B

/-- Definitional expansion of `ProbabilityTheory.condProbReal`. -/
theorem condProbReal_def (P : Measure Ω) (A B : Set Ω) :
    condProbReal P A B = P.real (B ∩ A) / P.real B := rfl

/-- Real-valued conditional probability is non-negative. -/
@[simp]
theorem condProbReal_nonneg (P : Measure Ω) (A B : Set Ω) :
    0 ≤ condProbReal P A B :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- Real-valued conditional probability is bounded above by `1`. -/
theorem condProbReal_le_one (P : Measure Ω) (A B : Set Ω) :
    condProbReal P A B ≤ 1 := by
  rw [condProbReal_def]
  by_cases hB : P B = ⊤
  · simp [Measure.real, hB]
  · exact div_le_one_of_le₀ (measureReal_mono Set.inter_subset_left hB) measureReal_nonneg

/-- Real-valued conditional probability agrees with `(P[A | B]).toReal` whenever the
conditioning event `B` is measurable. -/
theorem condProbReal_eq_cond_toReal (P : Measure Ω) (A : Set Ω) {B : Set Ω}
    (hB : MeasurableSet B) :
    condProbReal P A B = (P[A | B]).toReal := by
  rw [condProbReal_def, cond_apply hB, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_mul_inv, mul_comm]
  rfl

/-- Conditioning a probability measure on `Set.univ` recovers `P.real A`. -/
@[simp]
theorem condProbReal_univ (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) :
    condProbReal P A Set.univ = P.real A := by
  simp [condProbReal_def, Measure.real]

private lemma measureReal_inter_eq_zero_left {P : Measure Ω} [IsFiniteMeasure P]
    {A B : Set Ω} (hA : P.real A = 0) : P.real (A ∩ B) = 0 := by
  have hA0 : P A = 0 := (measureReal_eq_zero_iff (measure_ne_top P A)).1 hA
  exact (measureReal_eq_zero_iff (measure_ne_top P (A ∩ B))).2
    (measure_mono_null Set.inter_subset_left hA0)

private lemma condProbReal_mul_eq_inter (P : Measure Ω) [IsFiniteMeasure P] (A B : Set Ω) :
    P.real B * condProbReal P A B = P.real (B ∩ A) := by
  rw [condProbReal_def]
  by_cases hB : P.real B = 0
  · rw [hB, measureReal_inter_eq_zero_left hB, zero_mul]
  · exact mul_div_cancel₀ _ hB

private lemma condProbReal_inter (P : Measure Ω) [IsFiniteMeasure P] (A B C : Set Ω) :
    condProbReal P (B ∩ A) C = condProbReal P B C * condProbReal P A (C ∩ B) := by
  rw [condProbReal_def, condProbReal_def, condProbReal_def, ← Set.inter_assoc]
  by_cases hCB : P.real (C ∩ B) = 0
  · rw [hCB, measureReal_inter_eq_zero_left hCB, zero_div, zero_mul]
  · rw [mul_comm, div_mul_div_cancel₀ hCB]

private lemma measureReal_inter_bool_split (P : Measure Ω) [IsFiniteMeasure P]
    (C : Set Ω) {f : Ω → Bool} (hf : Measurable f) :
    P.real (C ∩ {ω | f ω = false}) + P.real (C ∩ {ω | f ω = true}) = P.real C := by
  have hmeas : MeasurableSet {ω | f ω = false} := hf (measurableSet_singleton false)
  have hdiff : C \ {ω | f ω = false} = C ∩ {ω | f ω = true} := by
    ext ω; cases f ω <;> simp
  have hsum := measure_inter_add_sdiff (μ := P) C hmeas
  rw [hdiff] at hsum
  have htoReal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at htoReal
  exact htoReal

private lemma condProbReal_bool_false (P : Measure Ω) [IsFiniteMeasure P]
    {f : Ω → Bool} (hf : Measurable f) {C : Set Ω} (hC : 0 < P.real C) :
    condProbReal P {ω | f ω = false} C = 1 - condProbReal P {ω | f ω = true} C := by
  have hsplit := measureReal_inter_bool_split P C hf
  rw [condProbReal_def, condProbReal_def, eq_sub_iff_add_eq, ← add_div, hsplit,
    div_self hC.ne']

end ConditionalProbabilityReal

/-! ### Fairness Definitions and Gap Metrics (`02_03_fairness.tex` & `main.tex` §4) -/

section FairnessDefinitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A binary predictor `Yhat : Ω → Bool` satisfies **Independence** with respect to a binary
sensitive attribute `s : Ω → Bool` under `P` when
`P(Ŷ = 1 ∣ s = 0) = P(Ŷ = 1 ∣ s = 1) = P(Ŷ = 1)` (`02_03_fairness.tex`, eq. (2.6)). -/
@[expose] def SatisfiesIndependence (P : Measure Ω) (s Yhat : Ω → Bool) : Prop :=
  condProbReal P {ω | Yhat ω = true} {ω | s ω = false} =
    condProbReal P {ω | Yhat ω = true} {ω | s ω = true} ∧
  condProbReal P {ω | Yhat ω = true} {ω | s ω = true} =
    P.real {ω | Yhat ω = true}

/-- Definitional expansion of `ProbabilityTheory.SatisfiesIndependence`. -/
theorem satisfiesIndependence_def (P : Measure Ω) (s Yhat : Ω → Bool) :
    SatisfiesIndependence P s Yhat =
      (condProbReal P {ω | Yhat ω = true} {ω | s ω = false} =
        condProbReal P {ω | Yhat ω = true} {ω | s ω = true} ∧
      condProbReal P {ω | Yhat ω = true} {ω | s ω = true} =
        P.real {ω | Yhat ω = true}) := rfl

/-- Characterization of `ProbabilityTheory.SatisfiesIndependence`. -/
@[grind =]
theorem satisfiesIndependence_iff (P : Measure Ω) (s Yhat : Ω → Bool) :
    SatisfiesIndependence P s Yhat ↔
      condProbReal P {ω | Yhat ω = true} {ω | s ω = false} =
        condProbReal P {ω | Yhat ω = true} {ω | s ω = true} ∧
      condProbReal P {ω | Yhat ω = true} {ω | s ω = true} =
        P.real {ω | Yhat ω = true} := Iff.rfl

/-- A binary predictor `Yhat : Ω → Bool` satisfies **Separation** with respect to sensitive
attribute `s` and true label `Y` under `P` when
`P(Ŷ = 1 ∣ Y = y, s = 0) = P(Ŷ = 1 ∣ Y = y, s = 1)` for all `y : Bool`
(`02_03_fairness.tex`, eq. (2.7)). -/
@[expose] def SatisfiesSeparation (P : Measure Ω) (s Y Yhat : Ω → Bool) : Prop :=
  ∀ y : Bool,
    condProbReal P {ω | Yhat ω = true} ({ω | Y ω = y} ∩ {ω | s ω = false}) =
      condProbReal P {ω | Yhat ω = true} ({ω | Y ω = y} ∩ {ω | s ω = true})

/-- Definitional expansion of `ProbabilityTheory.SatisfiesSeparation`. -/
theorem satisfiesSeparation_def (P : Measure Ω) (s Y Yhat : Ω → Bool) :
    SatisfiesSeparation P s Y Yhat =
      (∀ y : Bool,
        condProbReal P {ω | Yhat ω = true} ({ω | Y ω = y} ∩ {ω | s ω = false}) =
          condProbReal P {ω | Yhat ω = true} ({ω | Y ω = y} ∩ {ω | s ω = true})) := rfl

/-- Characterization of `ProbabilityTheory.SatisfiesSeparation`. -/
@[simp, grind =]
theorem satisfiesSeparation_iff (P : Measure Ω) (s Y Yhat : Ω → Bool) :
    SatisfiesSeparation P s Y Yhat ↔
      ∀ y : Bool,
        condProbReal P {ω | Yhat ω = true} ({ω | Y ω = y} ∩ {ω | s ω = false}) =
          condProbReal P {ω | Yhat ω = true} ({ω | Y ω = y} ∩ {ω | s ω = true}) := Iff.rfl

/-- A binary predictor `Yhat : Ω → Bool` satisfies **Sufficiency** with respect to sensitive
attribute `s` and true label `Y` under `P` when
`P(Y = 1 ∣ Ŷ = ŷ, s = 0) = P(Y = 1 ∣ Ŷ = ŷ, s = 1)` for all `ŷ : Bool`
(`02_03_fairness.tex`, eq. (2.8)). -/
@[expose] def SatisfiesSufficiency (P : Measure Ω) (s Y Yhat : Ω → Bool) : Prop :=
  ∀ yhat : Bool,
    condProbReal P {ω | Y ω = true} ({ω | Yhat ω = yhat} ∩ {ω | s ω = false}) =
      condProbReal P {ω | Y ω = true} ({ω | Yhat ω = yhat} ∩ {ω | s ω = true})

/-- Definitional expansion of `ProbabilityTheory.SatisfiesSufficiency`. -/
theorem satisfiesSufficiency_def (P : Measure Ω) (s Y Yhat : Ω → Bool) :
    SatisfiesSufficiency P s Y Yhat =
      (∀ yhat : Bool,
        condProbReal P {ω | Y ω = true} ({ω | Yhat ω = yhat} ∩ {ω | s ω = false}) =
          condProbReal P {ω | Y ω = true} ({ω | Yhat ω = yhat} ∩ {ω | s ω = true})) := rfl

/-- Characterization of `ProbabilityTheory.SatisfiesSufficiency`. -/
@[simp, grind =]
theorem satisfiesSufficiency_iff (P : Measure Ω) (s Y Yhat : Ω → Bool) :
    SatisfiesSufficiency P s Y Yhat ↔
      ∀ yhat : Bool,
        condProbReal P {ω | Y ω = true} ({ω | Yhat ω = yhat} ∩ {ω | s ω = false}) =
          condProbReal P {ω | Y ω = true} ({ω | Yhat ω = yhat} ∩ {ω | s ω = true}) := Iff.rfl

/-- Absolute Independence difference `|P(Ŷ = 1 ∣ s = 0) - P(Ŷ = 1 ∣ s = 1)|`
(`main.tex` §4, line 95). -/
@[expose] noncomputable def independenceGap (P : Measure Ω) (s Yhat : Ω → Bool) : ℝ :=
  |condProbReal P {ω | Yhat ω = true} {ω | s ω = false} -
    condProbReal P {ω | Yhat ω = true} {ω | s ω = true}|

/-- Definitional expansion of `ProbabilityTheory.independenceGap`. -/
theorem independenceGap_def (P : Measure Ω) (s Yhat : Ω → Bool) :
    independenceGap P s Yhat =
      |condProbReal P {ω | Yhat ω = true} {ω | s ω = false} -
        condProbReal P {ω | Yhat ω = true} {ω | s ω = true}| := rfl

/-- The Independence difference metric is non-negative. -/
@[simp]
theorem independenceGap_nonneg (P : Measure Ω) (s Yhat : Ω → Bool) :
    0 ≤ independenceGap P s Yhat :=
  abs_nonneg _

/-- Absolute Separation difference `|P(Ŷ = 1 ∣ Y = y, s = 0) - P(Ŷ = 1 ∣ Y = y, s = 1)|` at
true label `y : Bool` (`main.tex` §4, line 95; `04_01_synthetic_redone.tex`, Table in Fig. 2). -/
@[expose] noncomputable def separationGap (P : Measure Ω) (s Y Yhat : Ω → Bool) (y : Bool) : ℝ :=
  |condProbReal P {ω | Yhat ω = true} ({ω | Y ω = y} ∩ {ω | s ω = false}) -
    condProbReal P {ω | Yhat ω = true} ({ω | Y ω = y} ∩ {ω | s ω = true})|

/-- Definitional expansion of `ProbabilityTheory.separationGap`. -/
theorem separationGap_def (P : Measure Ω) (s Y Yhat : Ω → Bool) (y : Bool) :
    separationGap P s Y Yhat y =
      |condProbReal P {ω | Yhat ω = true} ({ω | Y ω = y} ∩ {ω | s ω = false}) -
        condProbReal P {ω | Yhat ω = true} ({ω | Y ω = y} ∩ {ω | s ω = true})| := rfl

/-- The Separation difference metric is non-negative. -/
@[simp]
theorem separationGap_nonneg (P : Measure Ω) (s Y Yhat : Ω → Bool) (y : Bool) :
    0 ≤ separationGap P s Y Yhat y :=
  abs_nonneg _

/-- Absolute Sufficiency difference `|P(Y = 1 ∣ Ŷ = ŷ, s = 0) - P(Y = 1 ∣ Ŷ = ŷ, s = 1)|` at
predicted label `yhat : Bool` (`main.tex` §4, line 95). -/
@[expose]
noncomputable def sufficiencyGap (P : Measure Ω) (s Y Yhat : Ω → Bool) (yhat : Bool) : ℝ :=
  |condProbReal P {ω | Y ω = true} ({ω | Yhat ω = yhat} ∩ {ω | s ω = false}) -
    condProbReal P {ω | Y ω = true} ({ω | Yhat ω = yhat} ∩ {ω | s ω = true})|

/-- Definitional expansion of `ProbabilityTheory.sufficiencyGap`. -/
theorem sufficiencyGap_def (P : Measure Ω) (s Y Yhat : Ω → Bool) (yhat : Bool) :
    sufficiencyGap P s Y Yhat yhat =
      |condProbReal P {ω | Y ω = true} ({ω | Yhat ω = yhat} ∩ {ω | s ω = false}) -
        condProbReal P {ω | Y ω = true} ({ω | Yhat ω = yhat} ∩ {ω | s ω = true})| := rfl

/-- The Sufficiency difference metric is non-negative. -/
@[simp]
theorem sufficiencyGap_nonneg (P : Measure Ω) (s Y Yhat : Ω → Bool) (yhat : Bool) :
    0 ≤ sufficiencyGap P s Y Yhat yhat :=
  abs_nonneg _

end FairnessDefinitions

/-! ### Law of Total Probability and Probabilistic Equivalences -/

section ProbabilisticEquivalences

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Law of total probability** over a measurable binary random variable `s : Ω → Bool`:
`P.real A = P.real {s = false} * P(A ∣ s = false) + P.real {s = true} * P(A ∣ s = true)`. -/
theorem prob_eq_weighted_condProbReal (P : Measure Ω) [IsFiniteMeasure P]
    (A : Set Ω) {s : Ω → Bool} (hs : Measurable s) :
    P.real A =
      P.real {ω | s ω = false} * condProbReal P A {ω | s ω = false} +
      P.real {ω | s ω = true} * condProbReal P A {ω | s ω = true} := by
  rw [condProbReal_mul_eq_inter, condProbReal_mul_eq_inter, Set.inter_comm {ω | s ω = false} A,
    Set.inter_comm {ω | s ω = true} A, measureReal_inter_bool_split P A hs]

private lemma condProbReal_eq_weighted_bool (P : Measure Ω) [IsFiniteMeasure P]
    (A C : Set Ω) {s : Ω → Bool} (hs : Measurable s) :
    condProbReal P A C =
      condProbReal P {ω | s ω = false} C * condProbReal P A (C ∩ {ω | s ω = false}) +
      condProbReal P {ω | s ω = true} C * condProbReal P A (C ∩ {ω | s ω = true}) := by
  rw [← condProbReal_inter, ← condProbReal_inter, condProbReal_def, condProbReal_def,
    condProbReal_def, ← add_div]
  congr 1
  have hinter : C ∩ ({ω | s ω = false} ∩ A) = (C ∩ A) ∩ {ω | s ω = false} := by
    ext ω; simp only [Set.mem_inter_iff]; tauto
  have hinter' : C ∩ ({ω | s ω = true} ∩ A) = (C ∩ A) ∩ {ω | s ω = true} := by
    ext ω; simp only [Set.mem_inter_iff]; tauto
  rw [hinter, hinter', measureReal_inter_bool_split P (C ∩ A) hs]

private lemma prob_bool_add_eq_one (P : Measure Ω) [IsProbabilityMeasure P]
    {s : Ω → Bool} (hs : Measurable s) :
    P.real {ω | s ω = false} + P.real {ω | s ω = true} = 1 := by
  have h := measureReal_inter_bool_split P Set.univ hs
  simpa only [Set.univ_inter, Measure.real_def, measure_univ, ENNReal.toReal_one] using h

private lemma rate_eq_implies_marginal (P : Measure Ω) [IsProbabilityMeasure P]
    {s Yhat : Ω → Bool} (hs : Measurable s)
    (hrate : condProbReal P {ω | Yhat ω = true} {ω | s ω = false} =
      condProbReal P {ω | Yhat ω = true} {ω | s ω = true}) :
    condProbReal P {ω | Yhat ω = true} {ω | s ω = true} = P.real {ω | Yhat ω = true} := by
  have htot := prob_eq_weighted_condProbReal P {ω | Yhat ω = true} hs
  have hsum := prob_bool_add_eq_one P hs
  rw [htot, hrate, ← add_mul, hsum, one_mul]

/-- `SatisfiesIndependence` holds if and only if the conditional positive prediction rates
`P(Ŷ = 1 ∣ s = 0)` and `P(Ŷ = 1 ∣ s = 1)` coincide (`02_03_fairness.tex`, eq. (2.6)). -/
theorem satisfiesIndependence_iff_rate_eq (P : Measure Ω) [IsProbabilityMeasure P]
    {s : Ω → Bool} (Yhat : Ω → Bool) (hs : Measurable s) :
    SatisfiesIndependence P s Yhat ↔
      condProbReal P {ω | Yhat ω = true} {ω | s ω = false} =
        condProbReal P {ω | Yhat ω = true} {ω | s ω = true} := by
  rw [satisfiesIndependence_iff]
  exact ⟨fun h ↦ h.1, fun hrate ↦ ⟨hrate, rate_eq_implies_marginal P hs hrate⟩⟩

/-- The Independence difference metric vanishes if and only if `SatisfiesIndependence` holds. -/
theorem independenceGap_eq_zero_iff (P : Measure Ω) [IsProbabilityMeasure P]
    {s : Ω → Bool} (Yhat : Ω → Bool) (hs : Measurable s) :
    independenceGap P s Yhat = 0 ↔ SatisfiesIndependence P s Yhat := by
  rw [independenceGap_def, abs_eq_zero, sub_eq_zero, satisfiesIndependence_iff]
  exact ⟨fun hrate ↦ ⟨hrate, rate_eq_implies_marginal P hs hrate⟩, fun h ↦ h.1⟩

/-- On a probability space where both groups have positive probability, `SatisfiesIndependence`
is equivalent to `ProbabilityTheory.IndepFun Yhat s P` (`02_03_fairness.tex`, line 4). -/
theorem satisfiesIndependence_iff_indepFun (P : Measure Ω) [IsProbabilityMeasure P]
    {s Yhat : Ω → Bool} (hs : Measurable s) (hYhat : Measurable Yhat)
    (hs0 : 0 < P.real {ω | s ω = false}) (hs1 : 0 < P.real {ω | s ω = true}) :
    SatisfiesIndependence P s Yhat ↔ IndepFun Yhat s P := by
  rw [satisfiesIndependence_iff_rate_eq P Yhat hs, indepFun_bool_iff_singleton]
  have hiff : ∀ b₁ b₂ : Bool,
      (P (Yhat ⁻¹' {b₁} ∩ s ⁻¹' {b₂}) = P (Yhat ⁻¹' {b₁}) * P (s ⁻¹' {b₂})) ↔
        (P.real ({ω | Yhat ω = b₁} ∩ {ω | s ω = b₂}) =
          P.real {ω | Yhat ω = b₁} * P.real {ω | s ω = b₂}) := by
    intro b₁ b₂
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _)
      (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)), ENNReal.toReal_mul]
    rfl
  simp_rw [hiff]
  constructor
  · intro hrate b₁ b₂
    have h1 := rate_eq_implies_marginal P hs hrate
    have h0 : condProbReal P {ω | Yhat ω = true} {ω | s ω = false} =
        P.real {ω | Yhat ω = true} := hrate.trans h1
    have htrue : ∀ b : Bool,
        P.real ({ω | Yhat ω = true} ∩ {ω | s ω = b}) =
          P.real {ω | Yhat ω = true} * P.real {ω | s ω = b} := by
      intro b
      rw [Set.inter_comm, ← condProbReal_mul_eq_inter]
      cases b
      · rw [h0, mul_comm]
      · rw [h1, mul_comm]
    cases b₁
    · have hsplit := measureReal_inter_bool_split P {ω | s ω = b₂} hYhat
      have hsplit_u := prob_bool_add_eq_one P hYhat
      rw [Set.inter_comm, Set.inter_comm {ω | s ω = b₂} {ω | Yhat ω = true}, htrue b₂] at hsplit
      linear_combination hsplit - P.real {ω | s ω = b₂} * hsplit_u
    · exact htrue b₂
  · intro hind
    have hf := hind true false
    have ht := hind true true
    rw [condProbReal_def, condProbReal_def, Set.inter_comm {ω | s ω = false},
      Set.inter_comm {ω | s ω = true}, hf, ht, mul_div_cancel_right₀ _ hs0.ne',
      mul_div_cancel_right₀ _ hs1.ne']

/-- The Separation difference at `y` vanishes if and only if the group positive prediction rates
conditioned on `Y = y` agree. -/
theorem separationGap_eq_zero_iff (P : Measure Ω) (s Y Yhat : Ω → Bool) (y : Bool) :
    separationGap P s Y Yhat y = 0 ↔
      condProbReal P {ω | Yhat ω = true} ({ω | Y ω = y} ∩ {ω | s ω = false}) =
        condProbReal P {ω | Yhat ω = true} ({ω | Y ω = y} ∩ {ω | s ω = true}) :=
  abs_eq_zero.trans sub_eq_zero

/-- `SatisfiesSeparation` holds if and only if `separationGap` vanishes for every `y : Bool`. -/
theorem satisfiesSeparation_iff_separationGap_eq_zero (P : Measure Ω) (s Y Yhat : Ω → Bool) :
    SatisfiesSeparation P s Y Yhat ↔ ∀ y : Bool, separationGap P s Y Yhat y = 0 := by
  simp only [satisfiesSeparation_iff, separationGap_eq_zero_iff]

/-- The Sufficiency difference at `ŷ` vanishes if and only if the group positive label rates
conditioned on `Ŷ = ŷ` agree. -/
theorem sufficiencyGap_eq_zero_iff (P : Measure Ω) (s Y Yhat : Ω → Bool) (yhat : Bool) :
    sufficiencyGap P s Y Yhat yhat = 0 ↔
      condProbReal P {ω | Y ω = true} ({ω | Yhat ω = yhat} ∩ {ω | s ω = false}) =
        condProbReal P {ω | Y ω = true} ({ω | Yhat ω = yhat} ∩ {ω | s ω = true}) :=
  abs_eq_zero.trans sub_eq_zero

/-- `SatisfiesSufficiency` holds if and only if `sufficiencyGap` vanishes for every `ŷ : Bool`. -/
theorem satisfiesSufficiency_iff_sufficiencyGap_eq_zero (P : Measure Ω) (s Y Yhat : Ω → Bool) :
    SatisfiesSufficiency P s Y Yhat ↔ ∀ yhat : Bool, sufficiencyGap P s Y Yhat yhat = 0 := by
  simp only [satisfiesSufficiency_iff, sufficiencyGap_eq_zero_iff]

/-- When all `(Y = y, s = b)` cells have positive probability, `SatisfiesSeparation` is
equivalent to conditional event factorization of `(Ŷ, s)` given `Y = y`
(`02_03_fairness.tex`, line 12). -/
theorem satisfiesSeparation_iff_condIndep (P : Measure Ω) [IsFiniteMeasure P]
    {s : Ω → Bool} (Y : Ω → Bool) {Yhat : Ω → Bool} (hs : Measurable s) (hYhat : Measurable Yhat)
    (hcells : ∀ y b : Bool, 0 < P.real ({ω | Y ω = y} ∩ {ω | s ω = b})) :
    SatisfiesSeparation P s Y Yhat ↔
      ∀ a b y : Bool,
        condProbReal P ({ω | Yhat ω = a} ∩ {ω | s ω = b}) {ω | Y ω = y} =
          condProbReal P {ω | Yhat ω = a} {ω | Y ω = y} *
            condProbReal P {ω | s ω = b} {ω | Y ω = y} := by
  have hYpos : ∀ y : Bool, 0 < P.real {ω | Y ω = y} := fun y ↦
    lt_of_lt_of_le (hcells y false) (measureReal_mono Set.inter_subset_left (measure_ne_top P _))
  constructor
  · intro hSep a b y
    have hsplit_s := condProbReal_bool_false P hs (hYpos y)
    have hmarg : ∀ b' : Bool,
        condProbReal P {ω | Yhat ω = true} ({ω | Y ω = y} ∩ {ω | s ω = b'}) =
          condProbReal P {ω | Yhat ω = true} {ω | Y ω = y} := by
      have htot := condProbReal_eq_weighted_bool P {ω | Yhat ω = true} {ω | Y ω = y} hs
      have hEq := hSep y
      intro b'
      cases b'
      · rw [htot, hEq, ← add_mul, hsplit_s, sub_add_cancel, one_mul]
      · rw [htot, ← hEq, ← add_mul, hsplit_s, sub_add_cancel, one_mul]
    rw [Set.inter_comm {ω | Yhat ω = a} {ω | s ω = b}, condProbReal_inter, mul_comm]
    congr 1
    cases a
    · rw [condProbReal_bool_false P hYhat (hcells y b),
        condProbReal_bool_false P hYhat (hYpos y), hmarg b]
    · exact hmarg b
  · intro hfact y
    have hf := hfact true false y
    have ht := hfact true true y
    rw [Set.inter_comm {ω | Yhat ω = true} _, condProbReal_inter, mul_comm] at hf ht
    have hs_pos : ∀ b : Bool, 0 < condProbReal P {ω | s ω = b} {ω | Y ω = y} := fun b ↦
      div_pos (hcells y b) (hYpos y)
    have hf' : condProbReal P {ω | Yhat ω = true} ({ω | Y ω = y} ∩ {ω | s ω = false}) =
        condProbReal P {ω | Yhat ω = true} {ω | Y ω = y} :=
      mul_right_cancel₀ (hs_pos false).ne' hf
    have ht' : condProbReal P {ω | Yhat ω = true} ({ω | Y ω = y} ∩ {ω | s ω = true}) =
        condProbReal P {ω | Yhat ω = true} {ω | Y ω = y} :=
      mul_right_cancel₀ (hs_pos true).ne' ht
    exact hf'.trans ht'.symm

/-- When all `(Ŷ = ŷ, s = b)` cells have positive probability, `SatisfiesSufficiency` is
equivalent to conditional event factorization of `(Y, s)` given `Ŷ = ŷ`
(`02_03_fairness.tex`, line 21). -/
theorem satisfiesSufficiency_iff_condIndep (P : Measure Ω) [IsFiniteMeasure P]
    {s Y : Ω → Bool} (Yhat : Ω → Bool) (hs : Measurable s) (hY : Measurable Y)
    (hcells : ∀ yhat b : Bool, 0 < P.real ({ω | Yhat ω = yhat} ∩ {ω | s ω = b})) :
    SatisfiesSufficiency P s Y Yhat ↔
      ∀ a b yhat : Bool,
        condProbReal P ({ω | Y ω = a} ∩ {ω | s ω = b}) {ω | Yhat ω = yhat} =
          condProbReal P {ω | Y ω = a} {ω | Yhat ω = yhat} *
            condProbReal P {ω | s ω = b} {ω | Yhat ω = yhat} :=
  satisfiesSeparation_iff_condIndep P Yhat hs hY hcells

end ProbabilisticEquivalences

/-! ### Impossibility and Calibration-versus-Error-Rate Trade-Off Theorems -/

section TradeOffTheorems

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private lemma inter_comm_assoc3 (A B C : Set Ω) : A ∩ B ∩ C = C ∩ B ∩ A := by
  ext ω; simp only [Set.mem_inter_iff]; tauto

/-- **Independence and Sufficiency imply equal base rates** (`\cite{barocas-hardt-narayanan}`):
when all `(Ŷ = ŷ, s = b)` cells have positive probability, any predictor satisfying both
Independence and Sufficiency forces equal true-label base rates across sensitive groups:
`P(Y = 1 ∣ s = 0) = P(Y = 1 ∣ s = 1)`. -/
theorem independence_and_sufficiency_implies_equal_base_rates (P : Measure Ω) [IsFiniteMeasure P]
    (s Y : Ω → Bool) {Yhat : Ω → Bool} (hYhat : Measurable Yhat)
    (hcells : ∀ yhat b : Bool, 0 < P.real ({ω | Yhat ω = yhat} ∩ {ω | s ω = b}))
    (hInd : SatisfiesIndependence P s Yhat) (hSuff : SatisfiesSufficiency P s Y Yhat) :
    condProbReal P {ω | Y ω = true} {ω | s ω = false} =
      condProbReal P {ω | Y ω = true} {ω | s ω = true} := by
  have hs_pos : ∀ b : Bool, 0 < P.real {ω | s ω = b} := fun b ↦
    lt_of_lt_of_le (hcells true b) (measureReal_mono Set.inter_subset_right (measure_ne_top P _))
  have htot : ∀ b : Bool,
      condProbReal P {ω | Y ω = true} {ω | s ω = b} =
        condProbReal P {ω | Yhat ω = false} {ω | s ω = b} *
          condProbReal P {ω | Y ω = true} ({ω | Yhat ω = false} ∩ {ω | s ω = b}) +
        condProbReal P {ω | Yhat ω = true} {ω | s ω = b} *
          condProbReal P {ω | Y ω = true} ({ω | Yhat ω = true} ∩ {ω | s ω = b}) := by
    intro b
    have hw := condProbReal_eq_weighted_bool P {ω | Y ω = true} {ω | s ω = b} hYhat
    rw [Set.inter_comm {ω | s ω = b} {ω | Yhat ω = false},
      Set.inter_comm {ω | s ω = b} {ω | Yhat ω = true}] at hw
    exact hw
  have hYh1 : condProbReal P {ω | Yhat ω = true} {ω | s ω = false} =
      condProbReal P {ω | Yhat ω = true} {ω | s ω = true} := hInd.1
  have hYh0 : condProbReal P {ω | Yhat ω = false} {ω | s ω = false} =
      condProbReal P {ω | Yhat ω = false} {ω | s ω = true} := by
    rw [condProbReal_bool_false P hYhat (hs_pos false),
      condProbReal_bool_false P hYhat (hs_pos true), hYh1]
  rw [htot false, htot true, hYh0, hYh1, hSuff false, hSuff true]

/-- **Chouldechova's calibration-versus-error-rate identity** (`\cite{barocas-hardt-narayanan}`):
within each sensitive group `b : Bool`, the base rate `μ_b = P(Y = 1 ∣ s = b)`, positive
predictive value `PPV_b = P(Y = 1 ∣ Ŷ = 1, s = b)`, true positive rate
`TPR_b = P(Ŷ = 1 ∣ Y = 1, s = b)`, and false positive rate
`FPR_b = P(Ŷ = 1 ∣ Y = 0, s = b)` satisfy
`(1 - μ_b) * PPV_b * FPR_b = μ_b * (1 - PPV_b) * TPR_b`. -/
theorem chouldechova_group_identity (P : Measure Ω) [IsFiniteMeasure P]
    (s : Ω → Bool) {Y : Ω → Bool} (hY : Measurable Y) (Yhat : Ω → Bool) (b : Bool) :
    let mu := condProbReal P {ω | Y ω = true} {ω | s ω = b}
    let ppv := condProbReal P {ω | Y ω = true} ({ω | Yhat ω = true} ∩ {ω | s ω = b})
    let tpr := condProbReal P {ω | Yhat ω = true} ({ω | Y ω = true} ∩ {ω | s ω = b})
    let fpr := condProbReal P {ω | Yhat ω = true} ({ω | Y ω = false} ∩ {ω | s ω = b})
    (1 - mu) * ppv * fpr = mu * (1 - ppv) * tpr := by
  intro mu ppv tpr fpr
  set ps := P.real {ω | s ω = b}
  set p11 := P.real ({ω | Yhat ω = true} ∩ {ω | s ω = b} ∩ {ω | Y ω = true})
  set p10 := P.real ({ω | Yhat ω = true} ∩ {ω | s ω = b} ∩ {ω | Y ω = false})
  set pY1 := P.real ({ω | Y ω = true} ∩ {ω | s ω = b})
  set pY0 := P.real ({ω | Y ω = false} ∩ {ω | s ω = b})
  set pYh1 := P.real ({ω | Yhat ω = true} ∩ {ω | s ω = b})
  have hps : pY0 + pY1 = ps := by
    have h := measureReal_inter_bool_split P {ω | s ω = b} hY
    rw [Set.inter_comm {ω | s ω = b} {ω | Y ω = false},
      Set.inter_comm {ω | s ω = b} {ω | Y ω = true}] at h
    exact h
  have hpYh : p10 + p11 = pYh1 :=
    measureReal_inter_bool_split P ({ω | Yhat ω = true} ∩ {ω | s ω = b}) hY
  have h11_eq : P.real ({ω | Y ω = true} ∩ {ω | s ω = b} ∩ {ω | Yhat ω = true}) = p11 := by
    rw [inter_comm_assoc3]
  have h10_eq : P.real ({ω | Y ω = false} ∩ {ω | s ω = b} ∩ {ω | Yhat ω = true}) = p10 := by
    rw [inter_comm_assoc3]
  have hmu_def : mu = pY1 / ps := by
    dsimp [mu, condProbReal]; rw [Set.inter_comm {ω | s ω = b} {ω | Y ω = true}]
  have hppv_def : ppv = p11 / pYh1 := rfl
  have htpr_def : tpr = p11 / pY1 := by dsimp [tpr, condProbReal]; rw [h11_eq]
  have hfpr_def : fpr = p10 / pY0 := by dsimp [fpr, condProbReal]; rw [h10_eq]
  rw [hmu_def, hppv_def, htpr_def, hfpr_def]
  by_cases hps0 : ps = 0
  · have hY1_sub : P.real ({ω | s ω = b} ∩ {ω | Y ω = true}) = 0 :=
      measureReal_inter_eq_zero_left hps0
    have hY0_sub : P.real ({ω | s ω = b} ∩ {ω | Y ω = false}) = 0 :=
      measureReal_inter_eq_zero_left hps0
    rw [Set.inter_comm] at hY1_sub hY0_sub
    simp [hps0, show pY1 = 0 from hY1_sub, show pY0 = 0 from hY0_sub]
  · rw [show 1 - pY1 / ps = pY0 / ps by
        rw [sub_eq_iff_eq_add, eq_comm, ← add_div, hps, div_self hps0]]
    by_cases hpYh0 : pYh1 = 0
    · have hp11_0 : p11 = 0 := measureReal_inter_eq_zero_left hpYh0
      have hp10_0 : p10 = 0 := measureReal_inter_eq_zero_left hpYh0
      simp [hpYh0, hp11_0, hp10_0]
    · rw [show 1 - p11 / pYh1 = p10 / pYh1 by
        rw [sub_eq_iff_eq_add, eq_comm, ← add_div, hpYh, div_self hpYh0]]
      by_cases hpY1_0 : pY1 = 0
      · have hp11_0 : p11 = 0 := by rw [← h11_eq]; exact measureReal_inter_eq_zero_left hpY1_0
        simp [hpY1_0, hp11_0]
      · by_cases hpY0_0 : pY0 = 0
        · have hp10_0 : p10 = 0 := by rw [← h10_eq]; exact measureReal_inter_eq_zero_left hpY0_0
          simp [hpY0_0, hp10_0]
        · field_simp

private lemma negPredValue_of_fpr_eq_zero (P : Measure Ω) [IsFiniteMeasure P]
    {s Y Yhat : Ω → Bool} (hY : Measurable Y) (hYhat : Measurable Yhat) {b : Bool}
    (hs_pos : 0 < P.real {ω | s ω = b})
    (hYh_pos : 0 < P.real ({ω | Yhat ω = false} ∩ {ω | s ω = b}))
    (hfpr : condProbReal P {ω | Yhat ω = true} ({ω | Y ω = false} ∩ {ω | s ω = b}) = 0) :
    let mu := condProbReal P {ω | Y ω = true} {ω | s ω = b}
    let tpr := condProbReal P {ω | Yhat ω = true} ({ω | Y ω = true} ∩ {ω | s ω = b})
    condProbReal P {ω | Y ω = true} ({ω | Yhat ω = false} ∩ {ω | s ω = b}) =
      ((1 - tpr) * mu) / ((1 - tpr) * mu + (1 - mu)) ∧
    0 < (1 - tpr) * mu + (1 - mu) := by
  intro mu tpr
  set ps := P.real {ω | s ω = b}
  have hpY1 : P.real ({ω | Y ω = true} ∩ {ω | s ω = b}) = mu * ps := by
    rw [Set.inter_comm, ← condProbReal_mul_eq_inter, mul_comm]
  have hpY0 : P.real ({ω | Y ω = false} ∩ {ω | s ω = b}) = (1 - mu) * ps := by
    have h := measureReal_inter_bool_split P {ω | s ω = b} hY
    rw [Set.inter_comm {ω | s ω = b} {ω | Y ω = false},
      Set.inter_comm {ω | s ω = b} {ω | Y ω = true}, hpY1] at h
    linarith
  have hp11 : P.real ({ω | Yhat ω = false} ∩ {ω | s ω = b} ∩ {ω | Y ω = true}) =
      (1 - tpr) * mu * ps := by
    have h1 := measureReal_inter_bool_split P ({ω | Y ω = true} ∩ {ω | s ω = b}) hYhat
    have h2 : P.real ({ω | Y ω = true} ∩ {ω | s ω = b} ∩ {ω | Yhat ω = true}) =
        tpr * (mu * ps) := by
      rw [← condProbReal_mul_eq_inter, hpY1, mul_comm]
    rw [inter_comm_assoc3, h2, hpY1] at h1
    linarith
  have hp10 : P.real ({ω | Yhat ω = false} ∩ {ω | s ω = b} ∩ {ω | Y ω = false}) =
      (1 - mu) * ps := by
    have h1 := measureReal_inter_bool_split P ({ω | Y ω = false} ∩ {ω | s ω = b}) hYhat
    have h2 : P.real ({ω | Y ω = false} ∩ {ω | s ω = b} ∩ {ω | Yhat ω = true}) = 0 := by
      rw [← condProbReal_mul_eq_inter, hfpr, mul_zero]
    rw [inter_comm_assoc3, h2, hpY0, add_zero] at h1
    exact h1
  have hpYh0 : P.real ({ω | Yhat ω = false} ∩ {ω | s ω = b}) =
      ((1 - tpr) * mu + (1 - mu)) * ps := by
    have h1 := measureReal_inter_bool_split P ({ω | Yhat ω = false} ∩ {ω | s ω = b}) hY
    rw [hp10, hp11] at h1
    linarith
  have hden_pos : 0 < (1 - tpr) * mu + (1 - mu) :=
    (mul_pos_iff_of_pos_right hs_pos).1 (hpYh0 ▸ hYh_pos)
  refine ⟨?_, hden_pos⟩
  rw [condProbReal_def, hp11, hpYh0, mul_div_mul_right _ _ hs_pos.ne']

/-- **Separation–Sufficiency trade-off under unequal base rates**
(`\cite{barocas-hardt-narayanan}`): if sensitive groups have unequal base rates (`μ_false ≠ μ_true`)
and positive cell probabilities, then any predictor satisfying both Separation and Sufficiency
must be either a perfect classifier (`PPV = 1 ∧ TPR = 1 ∧ FPR = 0`) or an exact anti-classifier
(`PPV = 0 ∧ TPR = 0`). -/
theorem separation_and_sufficiency_tradeoff (P : Measure Ω) [IsFiniteMeasure P]
    (s : Ω → Bool) {Y Yhat : Ω → Bool} (hY : Measurable Y) (hYhat : Measurable Yhat)
    (hYcells : ∀ y b : Bool, 0 < P.real ({ω | Y ω = y} ∩ {ω | s ω = b}))
    (hYhcells : ∀ yhat b : Bool, 0 < P.real ({ω | Yhat ω = yhat} ∩ {ω | s ω = b}))
    (hbase : condProbReal P {ω | Y ω = true} {ω | s ω = false} ≠
      condProbReal P {ω | Y ω = true} {ω | s ω = true})
    (hSep : SatisfiesSeparation P s Y Yhat) (hSuff : SatisfiesSufficiency P s Y Yhat) :
    ∀ b : Bool,
      let ppv := condProbReal P {ω | Y ω = true} ({ω | Yhat ω = true} ∩ {ω | s ω = b})
      let tpr := condProbReal P {ω | Yhat ω = true} ({ω | Y ω = true} ∩ {ω | s ω = b})
      let fpr := condProbReal P {ω | Yhat ω = true} ({ω | Y ω = false} ∩ {ω | s ω = b})
      (ppv = 1 ∧ tpr = 1 ∧ fpr = 0) ∨ (ppv = 0 ∧ tpr = 0) := by
  set mu0 := condProbReal P {ω | Y ω = true} {ω | s ω = false}
  set mu1 := condProbReal P {ω | Y ω = true} {ω | s ω = true}
  set ppv := condProbReal P {ω | Y ω = true} ({ω | Yhat ω = true} ∩ {ω | s ω = false})
  set tpr := condProbReal P {ω | Yhat ω = true} ({ω | Y ω = true} ∩ {ω | s ω = false})
  set fpr := condProbReal P {ω | Yhat ω = true} ({ω | Y ω = false} ∩ {ω | s ω = false})
  have hppv_eq :
      condProbReal P {ω | Y ω = true} ({ω | Yhat ω = true} ∩ {ω | s ω = true}) = ppv :=
    (hSuff true).symm
  have htpr_eq :
      condProbReal P {ω | Yhat ω = true} ({ω | Y ω = true} ∩ {ω | s ω = true}) = tpr :=
    (hSep true).symm
  have hfpr_eq :
      condProbReal P {ω | Yhat ω = true} ({ω | Y ω = false} ∩ {ω | s ω = true}) = fpr :=
    (hSep false).symm
  have hid0 := chouldechova_group_identity P s hY Yhat false
  have hid1 := chouldechova_group_identity P s hY Yhat true
  dsimp only at hid0 hid1
  rw [hppv_eq, htpr_eq, hfpr_eq] at hid1
  have hprod_sum : (1 - ppv) * tpr + ppv * fpr = 0 := by
    have hdiff : (mu0 - mu1) * ((1 - ppv) * tpr + ppv * fpr) = 0 := by
      linear_combination hid1 - hid0
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hbase)
  have hppv_nonneg : 0 ≤ ppv := condProbReal_nonneg _ _ _
  have hppv_le_one : ppv ≤ 1 := condProbReal_le_one _ _ _
  have htpr_nonneg : 0 ≤ tpr := condProbReal_nonneg _ _ _
  have hfpr_nonneg : 0 ≤ fpr := condProbReal_nonneg _ _ _
  have hterm1 : (1 - ppv) * tpr = 0 := by nlinarith
  have hterm2 : ppv * fpr = 0 := by nlinarith
  have hmain : (ppv = 1 ∧ tpr = 1 ∧ fpr = 0) ∨ (ppv = 0 ∧ tpr = 0) := by
    rcases mul_eq_zero.mp hterm2 with hppv0 | hfpr0
    · exact Or.inr ⟨hppv0, (mul_eq_zero.mp hterm1).resolve_left (by rw [hppv0]; norm_num)⟩
    · rcases mul_eq_zero.mp hterm1 with h1ppv | htpr0
      · have hppv1 : ppv = 1 := (sub_eq_zero.mp h1ppv).symm
        have hs_pos : ∀ b : Bool, 0 < P.real {ω | s ω = b} := fun b ↦
          lt_of_lt_of_le (hYcells true b)
            (measureReal_mono Set.inter_subset_right (measure_ne_top P _))
        have h0 := negPredValue_of_fpr_eq_zero P hY hYhat (hs_pos false)
          (hYhcells false false) hfpr0
        have h1 := negPredValue_of_fpr_eq_zero P hY hYhat (hs_pos true)
          (hYhcells false true) (hfpr_eq.trans hfpr0)
        dsimp only at h0 h1
        rw [htpr_eq] at h1
        have hsuff0 :
            ((1 - tpr) * mu0) / ((1 - tpr) * mu0 + (1 - mu0)) =
              ((1 - tpr) * mu1) / ((1 - tpr) * mu1 + (1 - mu1)) := by
          rw [← h0.1, ← h1.1, hSuff false]
        rw [div_eq_div_iff h0.2.ne' h1.2.ne'] at hsuff0
        have h1tpr : (1 - tpr) * (mu0 - mu1) = 0 := by linear_combination hsuff0
        have htpr1 : tpr = 1 :=
          (sub_eq_zero.mp ((mul_eq_zero.mp h1tpr).resolve_right (sub_ne_zero.mpr hbase))).symm
        exact Or.inl ⟨hppv1, htpr1, hfpr0⟩
      · have hp11_0 :
            P.real ({ω | Y ω = true} ∩ {ω | s ω = false} ∩ {ω | Yhat ω = true}) = 0 := by
          have h := condProbReal_mul_eq_inter P {ω | Yhat ω = true}
            ({ω | Y ω = true} ∩ {ω | s ω = false})
          change P.real ({ω | Y ω = true} ∩ {ω | s ω = false}) * tpr = _ at h
          rw [htpr0, mul_zero] at h
          exact h.symm
        have hppv0 : ppv = 0 := by
          dsimp [ppv, condProbReal]
          rw [inter_comm_assoc3, hp11_0, zero_div]
        exact Or.inr ⟨hppv0, htpr0⟩
  intro b
  cases b
  · exact hmain
  · dsimp only
    rw [hppv_eq, htpr_eq, hfpr_eq]
    exact hmain

end TradeOffTheorems

end ProbabilityTheory
end Papers.arxiv_2401_02012

end

/-! ### Concrete Finite Probability Space Witnesses (`PMF.toMeasure`) -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_02012
namespace ProbabilityTheory

section ConcreteWitnesses

private noncomputable def fairEnsembleWeights : Bool × Bool × Bool → ℝ≥0∞
  | (_, true, true) => 3 * (16 : ℝ≥0∞)⁻¹
  | (_, true, false) => (16 : ℝ≥0∞)⁻¹
  | (_, false, true) => (16 : ℝ≥0∞)⁻¹
  | (_, false, false) => 3 * (16 : ℝ≥0∞)⁻¹

private lemma fairEnsembleWeights_sum : ∑ ω : Bool × Bool × Bool, fairEnsembleWeights ω = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, fairEnsembleWeights]
  rw [show (3 * (16 : ℝ≥0∞)⁻¹ + (16 : ℝ≥0∞)⁻¹ + ((16 : ℝ≥0∞)⁻¹ + 3 * (16 : ℝ≥0∞)⁻¹)) +
      (3 * (16 : ℝ≥0∞)⁻¹ + (16 : ℝ≥0∞)⁻¹ + ((16 : ℝ≥0∞)⁻¹ + 3 * (16 : ℝ≥0∞)⁻¹)) =
      16 * (16 : ℝ≥0∞)⁻¹ by ring]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- Non-trivial finite probability distribution `PMF (Bool × Bool × Bool)` on `(s, Y, Ŷ)` with
balanced base rates (`μ₀ = μ₁ = 1/2`) and noisy predictions (`TPR = 3/4`, `FPR = 1/4`) that
simultaneously satisfies Independence, Separation, and Sufficiency (`02_03_fairness.tex`). -/
noncomputable def fairEnsemblePMF : PMF (Bool × Bool × Bool) :=
  PMF.ofFintype fairEnsembleWeights fairEnsembleWeights_sum

private lemma real_pmf_pred (p : PMF (Bool × Bool × Bool))
    (q : Bool × Bool × Bool → Prop) [DecidablePred q] :
    p.toMeasure.real {ω | q ω} =
      ∑ ω : Bool × Bool × Bool, if q ω then (p ω).toReal else 0 := by
  rw [Measure.real, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun ω _ ↦ ne_top_of_le_ne_top (PMF.apply_ne_top p ω)
      (Set.indicator_apply_le fun _ ↦ le_rfl))]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hq : q ω <;> simp [hq]

private lemma condProbReal_pmf_pred (p : PMF (Bool × Bool × Bool))
    (num den : Bool × Bool × Bool → Prop) [DecidablePred num] [DecidablePred den] :
    condProbReal p.toMeasure {ω | num ω} {ω | den ω} =
      (∑ ω : Bool × Bool × Bool, if den ω ∧ num ω then (p ω).toReal else 0) /
        (∑ ω : Bool × Bool × Bool, if den ω then (p ω).toReal else 0) := by
  rw [condProbReal_def, show {ω | den ω} ∩ {ω | num ω} = {ω | den ω ∧ num ω} from rfl,
    real_pmf_pred p (fun ω ↦ den ω ∧ num ω), real_pmf_pred p den]

/-- Under `fairEnsemblePMF.toMeasure`, all three fairness criteria (`SatisfiesIndependence`,
`SatisfiesSeparation`, `SatisfiesSufficiency`) hold simultaneously with zero fairness gaps, and
all conditional cells are strictly positive. -/
theorem fairEnsemble_satisfies_all_three :
    let P := fairEnsemblePMF.toMeasure
    let s : Bool × Bool × Bool → Bool := fun ω ↦ ω.1
    let Y : Bool × Bool × Bool → Bool := fun ω ↦ ω.2.1
    let Yhat : Bool × Bool × Bool → Bool := fun ω ↦ ω.2.2
    SatisfiesIndependence P s Yhat ∧
    SatisfiesSeparation P s Y Yhat ∧
    SatisfiesSufficiency P s Y Yhat ∧
    IndepFun Yhat s P ∧
    independenceGap P s Yhat = 0 ∧
    (∀ y : Bool, separationGap P s Y Yhat y = 0) ∧
    (∀ yhat : Bool, sufficiencyGap P s Y Yhat yhat = 0) ∧
    (∀ y b : Bool, 0 < P.real ({ω | Y ω = y} ∩ {ω | s ω = b})) ∧
    (∀ yhat b : Bool, 0 < P.real ({ω | Yhat ω = yhat} ∩ {ω | s ω = b})) := by
  intro P s Y Yhat
  have hs : Measurable s := measurable_of_countable s
  have hYhat : Measurable Yhat := measurable_of_countable Yhat
  have hind_pred : SatisfiesIndependence P s Yhat := by
    rw [satisfiesIndependence_iff]
    simp only [P, s, Yhat, condProbReal_pmf_pred, real_pmf_pred, fairEnsemblePMF,
      PMF.ofFintype_apply, fairEnsembleWeights, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  have hsep_pred : SatisfiesSeparation P s Y Yhat := by
    rw [satisfiesSeparation_iff]
    intro y
    change condProbReal P {ω | Yhat ω = true} {ω | Y ω = y ∧ s ω = false} =
      condProbReal P {ω | Yhat ω = true} {ω | Y ω = y ∧ s ω = true}
    cases y <;>
    · simp only [P, s, Y, Yhat, condProbReal_pmf_pred, fairEnsemblePMF, PMF.ofFintype_apply,
        fairEnsembleWeights, Fintype.sum_prod_type, Fintype.sum_bool]
      norm_num
  have hsuff_pred : SatisfiesSufficiency P s Y Yhat := by
    rw [satisfiesSufficiency_iff]
    intro yhat
    change condProbReal P {ω | Y ω = true} {ω | Yhat ω = yhat ∧ s ω = false} =
      condProbReal P {ω | Y ω = true} {ω | Yhat ω = yhat ∧ s ω = true}
    cases yhat <;>
    · simp only [P, s, Y, Yhat, condProbReal_pmf_pred, fairEnsemblePMF, PMF.ofFintype_apply,
        fairEnsembleWeights, Fintype.sum_prod_type, Fintype.sum_bool]
      norm_num
  have hs0 : 0 < P.real {ω | s ω = false} := by
    rw [real_pmf_pred]
    simp only [s, fairEnsemblePMF, PMF.ofFintype_apply, fairEnsembleWeights,
      Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  have hs1 : 0 < P.real {ω | s ω = true} := by
    rw [real_pmf_pred]
    simp only [s, fairEnsemblePMF, PMF.ofFintype_apply, fairEnsembleWeights,
      Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  refine ⟨hind_pred, hsep_pred, hsuff_pred,
    (satisfiesIndependence_iff_indepFun P hs hYhat hs0 hs1).1 hind_pred,
    (independenceGap_eq_zero_iff P Yhat hs).2 hind_pred,
    (satisfiesSeparation_iff_separationGap_eq_zero P s Y Yhat).1 hsep_pred,
    (satisfiesSufficiency_iff_sufficiencyGap_eq_zero P s Y Yhat).1 hsuff_pred, ?_, ?_⟩
  · intro y b
    change 0 < P.real {ω | Y ω = y ∧ s ω = b}
    cases y <;> cases b <;>
    · simp only [P, s, Y, real_pmf_pred, fairEnsemblePMF, PMF.ofFintype_apply,
        fairEnsembleWeights, Fintype.sum_prod_type, Fintype.sum_bool]
      norm_num
  · intro yhat b
    change 0 < P.real {ω | Yhat ω = yhat ∧ s ω = b}
    cases yhat <;> cases b <;>
    · simp only [P, s, Yhat, real_pmf_pred, fairEnsemblePMF, PMF.ofFintype_apply,
        fairEnsembleWeights, Fintype.sum_prod_type, Fintype.sum_bool]
      norm_num

private def cohortGroup : Fin 8 → Bool :=
  ![false, false, false, false, true, true, true, true]

private def cohortLabel : Fin 8 → Bool :=
  ![true, true, false, false, true, true, false, false]

private def cohortPostShiftScore : Fin 8 → ℝ :=
  ![1.30, 0.80, 0.50, 0.30, 1.60, 1.22, 1.16, 0.80]

private lemma uniformFin8_sum :
    ∑ i : Fin 8, Function.const (Fin 8) ((8 : ℝ≥0∞)⁻¹) i = 1 := by
  simp only [Function.const_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- Joint distribution on `(s, Y, Ŷ) : Bool × Bool × Bool` induced by thresholding the 8-point
score-shifted synthetic cohort (`04_01_synthetic_redone.tex`) at threshold `τ : ℝ`. -/
noncomputable def thresholdEnsemblePMF (τ : ℝ) : PMF (Bool × Bool × Bool) :=
  (PMF.ofFintype (Function.const (Fin 8) ((8 : ℝ≥0∞)⁻¹)) uniformFin8_sum).map
    fun i ↦ (cohortGroup i, cohortLabel i, decide (τ ≤ cohortPostShiftScore i))

private lemma thresholdEnsemble_real (τ : ℝ) (q : Bool × Bool × Bool → Prop) [DecidablePred q] :
    (thresholdEnsemblePMF τ).toMeasure.real {ω | q ω} =
      ∑ i : Fin 8,
        if q (cohortGroup i, cohortLabel i, decide (τ ≤ cohortPostShiftScore i))
        then (1 / 8 : ℝ) else 0 := by
  set g : Fin 8 → Bool × Bool × Bool :=
    fun i ↦ (cohortGroup i, cohortLabel i, decide (τ ≤ cohortPostShiftScore i))
  have hg : Measurable g := measurable_of_countable g
  have hmeas : MeasurableSet {ω : Bool × Bool × Bool | q ω} := MeasurableSet.of_discrete
  rw [thresholdEnsemblePMF,
    ← PMF.toMeasure_map g
      (PMF.ofFintype (Function.const (Fin 8) ((8 : ℝ≥0∞)⁻¹)) uniformFin8_sum) hg,
    Measure.real, Measure.map_apply hg hmeas, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun i _ ↦ ne_top_of_le_ne_top (PMF.apply_ne_top _ i)
      (Set.indicator_apply_le fun _ ↦ le_rfl))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hqi : q (g i) <;> simp [g, hqi]

private lemma thresholdEnsemble_condProbReal (τ : ℝ)
    (num den : Bool × Bool × Bool → Prop) [DecidablePred num] [DecidablePred den] :
    condProbReal (thresholdEnsemblePMF τ).toMeasure {ω | num ω} {ω | den ω} =
      (∑ i : Fin 8,
        if den (cohortGroup i, cohortLabel i, decide (τ ≤ cohortPostShiftScore i)) ∧
            num (cohortGroup i, cohortLabel i, decide (τ ≤ cohortPostShiftScore i))
        then (1 / 8 : ℝ) else 0) /
      (∑ i : Fin 8,
        if den (cohortGroup i, cohortLabel i, decide (τ ≤ cohortPostShiftScore i))
        then (1 / 8 : ℝ) else 0) := by
  rw [condProbReal_def, show {ω | den ω} ∩ {ω | num ω} = {ω | den ω ∧ num ω} from rfl,
    thresholdEnsemble_real, thresholdEnsemble_real]

/-- **Section 4.1 threshold-shift fairness witness** (`04_01_synthetic_redone.tex`, lines 1 &
82–85): on the 8-individual ensemble with group-shifted scores (`thresholdEnsemblePMF`), the
initial threshold `τ = 1` exhibits strictly positive Independence, Separation, and Sufficiency
gaps, while raising the decision threshold to `τ = 5 / 4` (`1.25`) strictly reduces both the
Independence gap and the Separation gaps (as well as the Sufficiency gaps). -/
theorem unfairThreshold_gap_reduction_witness :
    let P1 := (thresholdEnsemblePMF 1).toMeasure
    let P2 := (thresholdEnsemblePMF (5 / 4)).toMeasure
    let s : Bool × Bool × Bool → Bool := fun ω ↦ ω.1
    let Y : Bool × Bool × Bool → Bool := fun ω ↦ ω.2.1
    let Yhat : Bool × Bool × Bool → Bool := fun ω ↦ ω.2.2
    0 < independenceGap P1 s Yhat ∧
    0 < separationGap P1 s Y Yhat true ∧
    0 < separationGap P1 s Y Yhat false ∧
    0 < sufficiencyGap P1 s Y Yhat true ∧
    0 < sufficiencyGap P1 s Y Yhat false ∧
    independenceGap P2 s Yhat < independenceGap P1 s Yhat ∧
    separationGap P2 s Y Yhat true < separationGap P1 s Y Yhat true ∧
    separationGap P2 s Y Yhat false < separationGap P1 s Y Yhat false ∧
    sufficiencyGap P2 s Y Yhat true < sufficiencyGap P1 s Y Yhat true ∧
    sufficiencyGap P2 s Y Yhat false < sufficiencyGap P1 s Y Yhat false := by
  intro P1 P2 s Y Yhat
  dsimp only [P1, P2, s, Y, Yhat]
  simp only [independenceGap_def, separationGap_def, sufficiencyGap_def,
    ← Set.ofPred_and, thresholdEnsemble_condProbReal, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, cohortGroup, cohortLabel, cohortPostShiftScore]
  norm_num

end ConcreteWitnesses

end ProbabilityTheory
end Papers.arxiv_2401_02012

end
