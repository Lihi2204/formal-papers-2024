module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Lanchier, Max Mercer, "Limiting
   behavior of a kindness model", arXiv:2402.02579, https://arxiv.org/abs/2402.02579. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Renewal.Exponential.Basic
public import TauCeti.Probability.Renewal.History

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Canonical Poisson Graphical Probability Space and Rate-One Thinning

This module constructs the canonical product probability space underlying the continuous-time
kindness model on a finite simple graph `G : SimpleGraph V`, together with its rate-one oriented
edge Poisson thinning and clamped uniform initial beliefs and initial moment-generating identity,
all proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2402.02579».DartChoice`, `KindnessMarks`, `KindnessSample`: discrete optional
  dart wrapper and canonical product sample space separating initial beliefs, discrete dart/mark
  streams, and exponential inter-arrival clock streams.
* `Papers.«arxiv-2402.02579».uniformNegOneOne`, `initConfigMeasure`, `dartChoiceMeasure`,
  `unitMarkMeasure`, `kindnessMarksMeasure`, `clockStreamMeasure`, `kindnessMeasure`: canonical
  probability measures for the graphical construction.
* `Papers.«arxiv-2402.02579».initialKindness` and `integral_rpow_neg_sum_initialKindness`:
  clamped uniform initial kindness configuration in `[-1, 1]` and exact initial MGF identity.
* `Papers.«arxiv-2402.02579».networkJumpCount`, `edgeActivationCount`,
  `hasLaw_networkJumpCount_poissonMeasure`, `hasLaw_edgeActivationCount_poissonMeasure`:
  total network arrival count of rate `|G.Dart|` and rate-one Poisson thinning per oriented edge.

## Source correspondence

* `kindness.tex`, Section 1 (lines 71–94): finite graph `G = (V, E)`,
  independent `Uniform(-1, 1)` initial beliefs, and rate-one oriented edge Poisson clocks.
* `kindness.tex`, Section 2 (lines 255–261): exact moment-generating
  evaluation of the initial sum `X_0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2402_02579

/-! ### Section 1: Discrete Dart Wrapper and Canonical Product Sample Space -/

/-- Discrete-measurable wrapper around an optional oriented edge `Option G.Dart` of a simple
graph `G`, avoiding any `MeasurableSpace V` or `DecidableEq V` assumptions on vertices. -/
@[ext]
structure DartChoice {V : Type*} (G : SimpleGraph V) where
  /-- Underlying optional oriented edge (`some d` for an active dart `d`, `none` on empty edge
  sets). -/
  val : Option G.Dart

/-- Every `DartChoice G` carrier has the fallback element `⟨none⟩`. -/
instance instNonemptyDartChoice {V : Type*} (G : SimpleGraph V) : Nonempty (DartChoice G) :=
  ⟨⟨none⟩⟩

/-- Discrete measurable space structure on `DartChoice G`. -/
instance instMeasurableSpaceDartChoice {V : Type*} (G : SimpleGraph V) :
    MeasurableSpace (DartChoice G) := ⊤

/-- Every subset of `DartChoice G` is measurable. -/
instance instDiscreteMeasurableSpaceDartChoice {V : Type*} (G : SimpleGraph V) :
    DiscreteMeasurableSpace (DartChoice G) := ⟨fun _ ↦ trivial⟩

/-- On a finite vertex type `V`, the oriented edge type `G.Dart` is finite. -/
local instance instFiniteDart {V : Type*} [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective _ SimpleGraph.Dart.toProd_injective

/-- On a finite vertex type `V`, `DartChoice G` is finite. -/
instance instFiniteDartChoice {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite (DartChoice G) := by
  have : Finite (Option G.Dart) := inferInstance
  exact Finite.of_injective (fun c : DartChoice G ↦ c.val) fun a b h ↦ DartChoice.ext h

/-- On a finite vertex type `V`, `DartChoice G` is countable. -/
instance instCountableDartChoice {V : Type*} [Finite V] (G : SimpleGraph V) :
    Countable (DartChoice G) := inferInstance

/-- Product space of discrete randomness `(initial beliefs, dart choices, uniform [0, 1] marks)`
driving the embedded discrete-time transitions on `G`. -/
abbrev KindnessMarks {V : Type*} (G : SimpleGraph V) : Type _ :=
  (V → ℝ) × (ℕ → DartChoice G) × (ℕ → ℝ)

/-- Canonical product sample space `KindnessMarks G × (ℕ → ℝ)` pairing the discrete graphical marks
with the stream of exponential inter-arrival clock variables. -/
abbrev KindnessSample {V : Type*} (G : SimpleGraph V) : Type _ :=
  KindnessMarks G × (ℕ → ℝ)

/-- Raw initial coordinate `ω.1.1 : V → ℝ` on `KindnessSample G`. -/
def sampleInit {V : Type*} {G : SimpleGraph V} (ω : KindnessSample G) : V → ℝ :=
  ω.1.1

/-- `n`-th wrapped dart choice `ω.1.2.1 n : DartChoice G` on `KindnessSample G`. -/
def sampleDartChoice {V : Type*} {G : SimpleGraph V} (ω : KindnessSample G) (n : ℕ) :
    DartChoice G :=
  ω.1.2.1 n

/-- `n`-th optional oriented edge `(ω.1.2.1 n).val : Option G.Dart` on `KindnessSample G`. -/
def sampleDart {V : Type*} {G : SimpleGraph V} (ω : KindnessSample G) (n : ℕ) :
    Option G.Dart :=
  (ω.1.2.1 n).val

/-- `n`-th uniform mark `ω.1.2.2 n : ℝ` on `KindnessSample G`. -/
def sampleMark {V : Type*} {G : SimpleGraph V} (ω : KindnessSample G) (n : ℕ) : ℝ :=
  ω.1.2.2 n

/-- `n`-th raw clock coordinate `ω.2 n : ℝ` on `KindnessSample G`. -/
def sampleClock {V : Type*} {G : SimpleGraph V} (ω : KindnessSample G) (n : ℕ) : ℝ :=
  ω.2 n

/-- Unfolding simp lemma for `sampleInit` on explicit sample pairs. -/
@[simp]
theorem sampleInit_mk {V : Type*} {G : SimpleGraph V}
    (ω_m : KindnessMarks G) (ω_c : ℕ → ℝ) :
    sampleInit (ω_m, ω_c) = ω_m.1 := rfl

/-- Unfolding simp lemma for `sampleDartChoice` on explicit sample pairs. -/
@[simp]
theorem sampleDartChoice_mk {V : Type*} {G : SimpleGraph V}
    (ω_m : KindnessMarks G) (ω_c : ℕ → ℝ) (n : ℕ) :
    sampleDartChoice (ω_m, ω_c) n = ω_m.2.1 n := rfl

/-- Unfolding simp lemma for `sampleDart` on explicit sample pairs. -/
@[simp]
theorem sampleDart_mk {V : Type*} {G : SimpleGraph V}
    (ω_m : KindnessMarks G) (ω_c : ℕ → ℝ) (n : ℕ) :
    sampleDart (ω_m, ω_c) n = (ω_m.2.1 n).val := rfl

/-- Relationship between `sampleDart` and `sampleDartChoice`. -/
@[simp]
theorem sampleDartChoice_val {V : Type*} {G : SimpleGraph V}
    (ω : KindnessSample G) (n : ℕ) :
    (sampleDartChoice ω n).val = sampleDart ω n := rfl

/-- Unfolding simp lemma for `sampleMark` on explicit sample pairs. -/
@[simp]
theorem sampleMark_mk {V : Type*} {G : SimpleGraph V}
    (ω_m : KindnessMarks G) (ω_c : ℕ → ℝ) (n : ℕ) :
    sampleMark (ω_m, ω_c) n = ω_m.2.2 n := rfl

/-- Unfolding simp lemma for `sampleClock` on explicit sample pairs. -/
@[simp]
theorem sampleClock_mk {V : Type*} {G : SimpleGraph V}
    (ω_m : KindnessMarks G) (ω_c : ℕ → ℝ) (n : ℕ) :
    sampleClock (ω_m, ω_c) n = ω_c n := rfl

/-- Measurability of the initial-state vector projection `sampleInit`. -/
@[fun_prop]
theorem measurable_sampleInit {V : Type*} {G : SimpleGraph V} :
    Measurable (sampleInit (G := G)) :=
  measurable_fst.fst

/-- Measurability of coordinate evaluation of `sampleInit` at vertex `x`. -/
@[fun_prop]
theorem measurable_sampleInit_apply {V : Type*} {G : SimpleGraph V} (x : V) :
    Measurable (fun ω : KindnessSample G ↦ sampleInit ω x) :=
  (measurable_pi_apply x).comp measurable_sampleInit

/-- Measurability of `sampleDartChoice` at step `n`. -/
@[fun_prop]
theorem measurable_sampleDartChoice {V : Type*} {G : SimpleGraph V} (n : ℕ) :
    Measurable (fun ω : KindnessSample G ↦ sampleDartChoice ω n) :=
  (measurable_pi_apply n).comp measurable_fst.snd.fst

/-- Measurability of `sampleMark` at step `n`. -/
@[fun_prop]
theorem measurable_sampleMark {V : Type*} {G : SimpleGraph V} (n : ℕ) :
    Measurable (fun ω : KindnessSample G ↦ sampleMark ω n) :=
  (measurable_pi_apply n).comp measurable_fst.snd.snd

/-- Measurability of `sampleClock` at step `n`. -/
@[fun_prop]
theorem measurable_sampleClock {V : Type*} {G : SimpleGraph V} (n : ℕ) :
    Measurable (fun ω : KindnessSample G ↦ sampleClock ω n) :=
  (measurable_pi_apply n).comp measurable_snd

/-! ### Section 2: Canonical Component and Product Probability Measures -/

/-- Uniform probability measure on `(-1, 1) ⊆ ℝ`. -/
def uniformNegOneOne : Measure ℝ :=
  volume[|Set.Ioo (-1 : ℝ) 1]

private theorem volume_Ioo_neg_one_one : volume (Set.Ioo (-1 : ℝ) 1) = 2 := by
  rw [Real.volume_Ioo]
  norm_num

private theorem volume_Icc_neg_one_one : volume (Set.Icc (-1 : ℝ) 1) = 2 := by
  rw [Real.volume_Icc]
  norm_num

/-- `uniformNegOneOne` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUniformNegOneOne : IsProbabilityMeasure uniformNegOneOne := by
  rw [uniformNegOneOne]
  refine cond_isProbabilityMeasure_of_finite ?_ ?_ <;> rw [volume_Ioo_neg_one_one] <;> norm_num

/-- `uniformNegOneOne` agrees with Lebesgue measure conditioned on the closed interval `[-1, 1]`
since the endpoints have Lebesgue measure zero. -/
theorem uniformNegOneOne_eq_cond_Icc :
    uniformNegOneOne = volume[|Set.Icc (-1 : ℝ) 1] := by
  rw [uniformNegOneOne, ProbabilityTheory.cond, ProbabilityTheory.cond,
    volume_Ioo_neg_one_one, volume_Icc_neg_one_one, Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- Product uniform measure on `(V → ℝ)` giving independent `Uniform(-1, 1)` coordinates. -/
def initConfigMeasure (V : Type*) : Measure (V → ℝ) :=
  Measure.infinitePi fun _ : V ↦ uniformNegOneOne

/-- `initConfigMeasure V` is a probability measure. -/
instance instIsProbabilityMeasureInitConfigMeasure (V : Type*) :
    IsProbabilityMeasure (initConfigMeasure V) := by
  unfold initConfigMeasure
  infer_instance

/-- Uniform single-step measure over oriented edges `G.Dart` wrapped in `DartChoice G`, falling
back to the point mass at `⟨none⟩` when `G` has no edges. -/
def dartChoiceMeasure {V : Type*} (G : SimpleGraph V) : Measure (DartChoice G) := by
  classical
  exact if Nonempty G.Dart then
    Measure.sum (fun d : G.Dart ↦ ((Nat.card G.Dart : ℝ≥0∞)⁻¹) • Measure.dirac ⟨some d⟩)
  else
    Measure.dirac ⟨none⟩

private theorem dartChoiceMeasure_eq_sum_of_nonempty {V : Type*} (G : SimpleGraph V)
    (h : Nonempty G.Dart) :
    dartChoiceMeasure G =
      Measure.sum (fun d : G.Dart ↦ ((Nat.card G.Dart : ℝ≥0∞)⁻¹) • Measure.dirac ⟨some d⟩) := by
  unfold dartChoiceMeasure
  rw [ite_eq_left h]

/-- `dartChoiceMeasure G` is unconditionally a probability measure. -/
instance instIsProbabilityMeasureDartChoiceMeasure {V : Type*} [Finite V] (G : SimpleGraph V) :
    IsProbabilityMeasure (dartChoiceMeasure G) := by
  classical
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  by_cases h : Nonempty G.Dart
  · rw [dartChoiceMeasure_eq_sum_of_nonempty G h]
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    have hpos : (Fintype.card G.Dart : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    exact ENNReal.mul_inv_cancel hpos (ENNReal.natCast_ne_top _)
  · have hdir : dartChoiceMeasure G = Measure.dirac ⟨none⟩ := by
      unfold dartChoiceMeasure
      rw [ite_eq_right h]
    rw [hdir]
    infer_instance

/-- Exact singleton mass of `dartChoiceMeasure G` at `⟨some d⟩`. -/
theorem dartChoiceMeasure_singleton_some {V : Type*} [Finite V] (G : SimpleGraph V)
    (d : G.Dart) :
    dartChoiceMeasure G {⟨some d⟩} = (Nat.card G.Dart : ℝ≥0∞)⁻¹ := by
  classical
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have hne : Nonempty G.Dart := ⟨d⟩
  rw [dartChoiceMeasure_eq_sum_of_nonempty G hne,
    Measure.sum_apply _ (measurableSet_singleton _), tsum_fintype]
  rw [Finset.sum_eq_single d]
  · simp
  · intro d' _ hd'
    have hne_choice : (⟨some d⟩ : DartChoice G) ≠ ⟨some d'⟩ := by
      intro heq
      apply hd'
      cases heq
      rfl
    simp [hne_choice]
  · intro hd
    exact absurd (Finset.mem_univ d) hd

/-- Real singleton mass of `dartChoiceMeasure G` at `⟨some d⟩`. -/
theorem dartChoiceMeasure_real_singleton_some {V : Type*} [Finite V] (G : SimpleGraph V)
    (d : G.Dart) :
    (dartChoiceMeasure G).real {⟨some d⟩} = (Nat.card G.Dart : ℝ)⁻¹ := by
  rw [measureReal_def, dartChoiceMeasure_singleton_some, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Integral against `dartChoiceMeasure G` when `G.Dart` is nonempty: uniform average over all
oriented edges `d : G.Dart`. -/
theorem integral_dartChoiceMeasure_of_nonempty {V : Type*} [Finite V] (G : SimpleGraph V)
    (h : Nonempty G.Dart) (f : DartChoice G → ℝ) :
    ∫ c, f c ∂dartChoiceMeasure G = (Nat.card G.Dart : ℝ)⁻¹ * ∑' d : G.Dart, f ⟨some d⟩ := by
  classical
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  rw [dartChoiceMeasure_eq_sum_of_nonempty G h,
    integral_sum_dirac (fun _ ↦ by simp)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, tsum_mul_left]

/-- Integral against `dartChoiceMeasure G` when `G.Dart` is empty. -/
theorem integral_dartChoiceMeasure_of_isEmpty {V : Type*} (G : SimpleGraph V)
    (h : IsEmpty G.Dart) (f : DartChoice G → ℝ) :
    ∫ c, f c ∂dartChoiceMeasure G = f ⟨none⟩ := by
  have hnot : ¬ Nonempty G.Dart := not_nonempty_iff.mpr h
  have hdir : dartChoiceMeasure G = Measure.dirac ⟨none⟩ := by
    unfold dartChoiceMeasure
    rw [ite_eq_right hnot]
  rw [hdir, integral_dirac]

/-- Uniform probability measure on `[0, 1] ⊆ ℝ` for random update marks. -/
def unitMarkMeasure : Measure ℝ :=
  volume[|Set.Icc (0 : ℝ) 1]

private theorem volume_Icc_zero_one : volume (Set.Icc (0 : ℝ) 1) = 1 := by
  rw [Real.volume_Icc]
  norm_num

/-- `unitMarkMeasure` equals restricted Lebesgue measure on `[0, 1]`. -/
theorem unitMarkMeasure_eq_restrict :
    unitMarkMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [unitMarkMeasure, ProbabilityTheory.cond, volume_Icc_zero_one, inv_one, one_smul]

/-- `unitMarkMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitMarkMeasure : IsProbabilityMeasure unitMarkMeasure := by
  rw [unitMarkMeasure]
  refine cond_isProbabilityMeasure_of_finite ?_ ?_ <;> rw [volume_Icc_zero_one] <;> norm_num

/-- Cumulative probability `unitMarkMeasure.real (Set.Iic p) = p` for `p ∈ [0, 1]`. -/
theorem unitMarkMeasure_real_Iic {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    unitMarkMeasure.real (Set.Iic p) = p := by
  have hinter : Set.Iic p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 p := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨hx1, hx0, _⟩ ↦ ⟨hx0, hx1⟩, fun ⟨hx0, hx1⟩ ↦ ⟨hx1, hx0, hx1.trans hp.2⟩⟩
  rw [measureReal_def, unitMarkMeasure_eq_restrict, Measure.restrict_apply measurableSet_Iic,
    hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hp.1]

/-- Complementary tail probability `unitMarkMeasure.real (Set.Ioi p) = 1 - p` for `p ∈ [0, 1]`. -/
theorem unitMarkMeasure_real_Ioi {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    unitMarkMeasure.real (Set.Ioi p) = 1 - p := by
  have hcompl : (Set.Ioi p : Set ℝ) = (Set.Iic p)ᶜ := Set.compl_Iic.symm
  have hsum := measureReal_add_measureReal_compl (μ := unitMarkMeasure) (s := Set.Iic p)
    measurableSet_Iic
  have huniv : unitMarkMeasure.real Set.univ = 1 := by simp [measureReal_def]
  rw [huniv, unitMarkMeasure_real_Iic hp, ← hcompl] at hsum
  linarith

/-- Two-point Bernoulli-threshold integral identity under `unitMarkMeasure` for `p ∈ [0, 1]`. -/
theorem integral_ite_le_unitMarkMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (a b : ℝ) :
    (∫ u, (if u ≤ p then a else b) ∂unitMarkMeasure) = p * a + (1 - p) * b := by
  have hfun : ∀ u : ℝ, (if u ≤ p then a else b) =
      (Set.Iic p).indicator (fun _ ↦ a) u + (Set.Ioi p).indicator (fun _ ↦ b) u := by
    intro u
    by_cases hle : u ≤ p
    · have hnot : u ∉ Set.Ioi p := not_lt.mpr hle
      simp [hle, Set.mem_Iic, hnot]
    · have hgt : u ∈ Set.Ioi p := lt_of_not_ge hle
      simp [hle, Set.mem_Iic, hgt]
  simp_rw [hfun]
  rw [integral_add
    ((integrable_const a).indicator measurableSet_Iic)
    ((integrable_const b).indicator measurableSet_Ioi),
    integral_indicator_const a measurableSet_Iic,
    integral_indicator_const b measurableSet_Ioi,
    smul_eq_mul, smul_eq_mul, unitMarkMeasure_real_Iic hp, unitMarkMeasure_real_Ioi hp]

/-- Product probability measure on `KindnessMarks G` combining independent initial beliefs,
i.i.d. uniform dart choices, and i.i.d. uniform `[0, 1]` marks. -/
def kindnessMarksMeasure {V : Type*} (G : SimpleGraph V) :
    Measure (KindnessMarks G) :=
  (initConfigMeasure V).prod
    ((Measure.infinitePi fun _ : ℕ ↦ dartChoiceMeasure G).prod
      (Measure.infinitePi fun _ : ℕ ↦ unitMarkMeasure))

/-- Unfolding lemma for `kindnessMarksMeasure G`. -/
theorem kindnessMarksMeasure_def {V : Type*} (G : SimpleGraph V) :
    kindnessMarksMeasure G =
      (initConfigMeasure V).prod
        ((Measure.infinitePi fun _ : ℕ ↦ dartChoiceMeasure G).prod
          (Measure.infinitePi fun _ : ℕ ↦ unitMarkMeasure)) := rfl

/-- `kindnessMarksMeasure G` is a probability measure. -/
instance instIsProbabilityMeasureKindnessMarksMeasure {V : Type*} [Finite V]
    (G : SimpleGraph V) : IsProbabilityMeasure (kindnessMarksMeasure G) := by
  unfold kindnessMarksMeasure
  infer_instance

/-- Total Poisson jump rate `Nat.card G.Dart` of the oriented edge clocks on `G`. -/
def clockRate {V : Type*} (G : SimpleGraph V) : ℝ≥0 :=
  Nat.card G.Dart

/-- Unfolding lemma for `clockRate G`. -/
theorem clockRate_def {V : Type*} (G : SimpleGraph V) :
    clockRate G = (Nat.card G.Dart : ℝ≥0) := rfl

/-- Real coercion of `clockRate G`. -/
@[simp]
theorem coe_clockRate {V : Type*} (G : SimpleGraph V) :
    ((clockRate G : ℝ≥0) : ℝ) = (Nat.card G.Dart : ℝ) := rfl

/-- Product exponential clock-stream measure on `ℕ → ℝ`: i.i.d. `Exp(clockRate G)` when `G.Dart`
is nonempty, and i.i.d. `Exp(1)` when `G` has no edges. -/
def clockStreamMeasure {V : Type*} (G : SimpleGraph V) : Measure (ℕ → ℝ) := by
  classical
  exact Measure.infinitePi fun _ : ℕ ↦
    ProbabilityTheory.expMeasure (if Nonempty G.Dart then (clockRate G : ℝ) else 1)

private theorem clockStreamRate_pos {V : Type*} [Finite V] (G : SimpleGraph V) :
    0 < (by classical exact if Nonempty G.Dart then (clockRate G : ℝ) else 1 : ℝ) := by
  classical
  split_ifs with h
  · rw [coe_clockRate]
    exact Nat.cast_pos.mpr Nat.card_pos
  · exact zero_lt_one

/-- `clockStreamMeasure G` is a probability measure. -/
instance instIsProbabilityMeasureClockStreamMeasure {V : Type*} [Finite V]
    (G : SimpleGraph V) : IsProbabilityMeasure (clockStreamMeasure G) := by
  classical
  unfold clockStreamMeasure
  have : IsProbabilityMeasure
      (ProbabilityTheory.expMeasure (if Nonempty G.Dart then (clockRate G : ℝ) else 1)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (clockStreamRate_pos G)
  infer_instance

/-- Canonical product probability measure `kindnessMarksMeasure G × clockStreamMeasure G` on
`KindnessSample G`. -/
def kindnessMeasure {V : Type*} (G : SimpleGraph V) : Measure (KindnessSample G) :=
  (kindnessMarksMeasure G).prod (clockStreamMeasure G)

/-- Unfolding lemma for `kindnessMeasure G`. -/
theorem kindnessMeasure_def {V : Type*} (G : SimpleGraph V) :
    kindnessMeasure G = (kindnessMarksMeasure G).prod (clockStreamMeasure G) := rfl

/-- `kindnessMeasure G` is a probability measure. -/
instance instIsProbabilityMeasureKindnessMeasure {V : Type*} [Finite V]
    (G : SimpleGraph V) : IsProbabilityMeasure (kindnessMeasure G) := by
  unfold kindnessMeasure
  infer_instance

/-! ### Section 3: Clamped Initial Configuration and Exact Initial MGF -/

/-- Clamped initial kindness configuration `max (-1) (min 1 (sampleInit ω x)) ∈ [-1, 1]`. -/
def initialKindness {V : Type*} (G : SimpleGraph V) (ω : KindnessSample G) (x : V) : ℝ :=
  max (-1) (min 1 (sampleInit ω x))

/-- Unfolding lemma for `initialKindness`. -/
theorem initialKindness_def {V : Type*} (G : SimpleGraph V) (ω : KindnessSample G) (x : V) :
    initialKindness G ω x = max (-1) (min 1 (sampleInit ω x)) := rfl

/-- `initialKindness G ω x` belongs to `[-1, 1]` for every sample point `ω` and vertex `x`. -/
theorem initialKindness_mem_Icc {V : Type*} (G : SimpleGraph V) (ω : KindnessSample G) (x : V) :
    initialKindness G ω x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [initialKindness_def, Set.mem_Icc]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Pointwise absolute-value bound `|initialKindness G ω x| ≤ 1`. -/
theorem abs_initialKindness_le_one {V : Type*} (G : SimpleGraph V) (ω : KindnessSample G)
    (x : V) :
    |initialKindness G ω x| ≤ 1 :=
  abs_le.mpr (initialKindness_mem_Icc G ω x)

/-- Measurability of `initialKindness G · x`. -/
@[fun_prop]
theorem measurable_initialKindness {V : Type*} (G : SimpleGraph V) (x : V) :
    Measurable (fun ω : KindnessSample G ↦ initialKindness G ω x) := by
  unfold initialKindness
  exact measurable_const.max (measurable_const.min (measurable_sampleInit_apply x))

private theorem measurePreserving_sampleInit {V : Type*} [Finite V] (G : SimpleGraph V) :
    MeasurePreserving (sampleInit (G := G)) (kindnessMeasure G) (initConfigMeasure V) := by
  unfold kindnessMeasure kindnessMarksMeasure sampleInit
  exact measurePreserving_fst.comp measurePreserving_fst

private theorem hasLaw_sampleInit_apply {V : Type*} [Finite V] (G : SimpleGraph V) (x : V) :
    HasLaw (fun ω : KindnessSample G ↦ sampleInit ω x) uniformNegOneOne (kindnessMeasure G) :=
  (measurePreserving_eval_infinitePi (fun _ : V ↦ uniformNegOneOne) x).comp_hasLaw
    (measurePreserving_sampleInit G).hasLaw

private theorem ae_sampleInit_mem_Ioo {V : Type*} [Finite V] (G : SimpleGraph V) (x : V) :
    ∀ᵐ ω ∂kindnessMeasure G, sampleInit ω x ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [(hasLaw_sampleInit_apply G x).ae_iff (measurableSet_Ioo.mem)]
  exact ProbabilityTheory.ae_cond_mem measurableSet_Ioo

/-- Almost surely under `kindnessMeasure G`, `initialKindness G ω x = sampleInit ω x`
simultaneously at all vertices `x : V`. -/
theorem ae_initialKindness_eq_sampleInit {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∀ᵐ ω ∂kindnessMeasure G, ∀ x : V, initialKindness G ω x = sampleInit ω x := by
  rw [ae_all_iff]
  intro x
  filter_upwards [ae_sampleInit_mem_Ioo G x] with ω hω
  rw [initialKindness_def, min_eq_right hω.2.le, max_eq_right hω.1.le]

private theorem hasLaw_initialKindness {V : Type*} [Finite V] (G : SimpleGraph V) (x : V) :
    HasLaw (fun ω : KindnessSample G ↦ initialKindness G ω x) uniformNegOneOne
      (kindnessMeasure G) := by
  refine (hasLaw_sampleInit_apply G x).congr ?_
  filter_upwards [ae_initialKindness_eq_sampleInit G] with ω hω using hω x

/-- Under `kindnessMeasure G`, `initialKindness G · x` is uniformly distributed on `(-1, 1)`. -/
theorem isUniform_initialKindness_Ioo {V : Type*} [Finite V] (G : SimpleGraph V) (x : V) :
    MeasureTheory.pdf.IsUniform (fun ω ↦ initialKindness G ω x) (Set.Ioo (-1 : ℝ) 1)
      (kindnessMeasure G) :=
  hasLaw_initialKindness G x

/-- Under `kindnessMeasure G`, `initialKindness G · x` is uniformly distributed on `[-1, 1]`. -/
theorem isUniform_initialKindness_Icc {V : Type*} [Finite V] (G : SimpleGraph V) (x : V) :
    MeasureTheory.pdf.IsUniform (fun ω ↦ initialKindness G ω x) (Set.Icc (-1 : ℝ) 1)
      (kindnessMeasure G) := by
  rw [MeasureTheory.pdf.IsUniform, ← uniformNegOneOne_eq_cond_Icc]
  exact hasLaw_initialKindness G x

/-- Across vertices `x : V`, the clamped initial beliefs `initialKindness G · x` are mutually
independent under `kindnessMeasure G`. -/
theorem iIndepFun_initialKindness {V : Type*} [Finite V] (G : SimpleGraph V) :
    ProbabilityTheory.iIndepFun (fun x ω ↦ initialKindness G ω x) (kindnessMeasure G) := by
  let clamp : ℝ → ℝ := fun u ↦ max (-1) (min 1 u)
  have hclamp : Measurable clamp := measurable_const.max (measurable_const.min measurable_id)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun x ↦ measurable_initialKindness G x)]
  have hcomp : (fun (ω : KindnessSample G) (x : V) ↦ initialKindness G ω x) =
      (fun (f : V → ℝ) (x : V) ↦ clamp (f x)) ∘ sampleInit := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_sampleInit,
    (measurePreserving_sampleInit G).map_eq, initConfigMeasure,
    Measure.infinitePi_map_pi _ (fun _ ↦ hclamp)]
  congrm Measure.infinitePi fun x ↦ ?_
  have heval : (fun ω : KindnessSample G ↦ initialKindness G ω x) =
      (clamp ∘ fun f : V → ℝ ↦ f x) ∘ sampleInit := rfl
  rw [heval, ← Measure.map_map (hclamp.comp (measurable_pi_apply x)) measurable_sampleInit,
    (measurePreserving_sampleInit G).map_eq, ← Measure.map_map hclamp (measurable_pi_apply x),
    initConfigMeasure, Measure.infinitePi_map_eval]

private theorem rpow_neg_sum_eq_prod {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 < c)
    (f : ι → ℝ) :
    c ^ (- ∑ i ∈ s, f i) = ∏ i ∈ s, c ^ (- f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, neg_add, Real.rpow_add hc, ih, Finset.prod_insert ha]

private theorem continuous_const_rpow_neg {c : ℝ} (hc : 0 < c) :
    Continuous (fun u : ℝ ↦ c ^ (-u)) :=
  Continuous.rpow continuous_const continuous_id.neg (fun _ ↦ Or.inl hc.ne')

private theorem integral_rpow_neg_uniformNegOneOne {c : ℝ} (hc : 1 < c) :
    (∫ u, c ^ (-u) ∂uniformNegOneOne) = (c ^ 2 - 1) / (2 * c * Real.log c) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hlog : Real.log c ≠ 0 := (Real.log_pos hc).ne'
  rw [uniformNegOneOne, ProbabilityTheory.cond, volume_Ioo_neg_one_one, integral_smul_measure,
    smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    Measure.restrict_congr_set Ioo_ae_eq_Icc,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let F : ℝ → ℝ := fun u ↦ - (c ^ (-u)) / Real.log c
  have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (c ^ (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ ↦ c ^ (-u)) (Real.log c * (-1) * c ^ (-u)) u :=
      HasDerivAt.const_rpow hc0 (hasDerivAt_neg u)
    convert h1.neg.div_const (Real.log c) using 1
    field_simp
  have hint : IntervalIntegrable (fun u : ℝ ↦ c ^ (-u)) volume (-1) 1 :=
    (continuous_const_rpow_neg hc0).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [neg_neg, Real.rpow_one, Real.rpow_neg hc0.le, Real.rpow_one]
  field_simp
  ring

/-- Exact initial moment-generating identity: for `c > 1`, the expectation of
`c ^ (- ∑ x, initialKindness G ω x)` under `kindnessMeasure G` equals
`((c ^ 2 - 1) / (2 * c * Real.log c)) ^ Fintype.card V`. -/
theorem integral_rpow_neg_sum_initialKindness {V : Type*} [Fintype V] (G : SimpleGraph V)
    {c : ℝ} (hc : 1 < c) :
    (∫ ω, c ^ (- ∑ x : V, initialKindness G ω x) ∂kindnessMeasure G) =
      ((c ^ 2 - 1) / (2 * c * Real.log c)) ^ Fintype.card V := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hcont : Continuous (fun u : ℝ ↦ c ^ (-u)) := continuous_const_rpow_neg hc0
  have hrew : ∀ ω : KindnessSample G,
      c ^ (- ∑ x : V, initialKindness G ω x) = ∏ x : V, c ^ (- initialKindness G ω x) :=
    fun ω ↦ rpow_neg_sum_eq_prod Finset.univ hc0 (fun x ↦ initialKindness G ω x)
  simp_rw [hrew]
  have hindep : ProbabilityTheory.iIndepFun
      (fun x (ω : KindnessSample G) ↦ c ^ (- initialKindness G ω x)) (kindnessMeasure G) :=
    (iIndepFun_initialKindness G).comp (fun _ u ↦ c ^ (-u)) (fun _ ↦ hcont.measurable)
  rw [hindep.integral_fun_prod_eq_prod_integral
    (fun x ↦ (hcont.measurable.comp (measurable_initialKindness G x)).aestronglyMeasurable)]
  have hterm : ∀ x : V,
      (∫ ω, c ^ (- initialKindness G ω x) ∂kindnessMeasure G) =
        (c ^ 2 - 1) / (2 * c * Real.log c) := by
    intro x
    have hcomp := (hasLaw_initialKindness G x).integral_comp (f := fun u : ℝ ↦ c ^ (-u))
      hcont.measurable.aestronglyMeasurable
    simpa only [Function.comp_def] using hcomp.trans (integral_rpow_neg_uniformNegOneOne hc)
  simp_rw [hterm, Finset.prod_const, Finset.card_univ]

/-! ### Section 4: Poisson Clock, Jump Counts, and Rate-One Oriented-Edge Thinning -/

/-- Strictly positive sanitized `n`-th inter-arrival gap on a raw clock stream `w : ℕ → ℝ`. -/
def clockGapOnStream (w : ℕ → ℝ) (n : ℕ) : ℝ≥0 :=
  if 0 < w n then Real.toNNReal (w n) else 1

/-- Strictly positive `n`-th network inter-arrival gap on `KindnessSample G`. -/
def jumpGap {V : Type*} (G : SimpleGraph V) (n : ℕ) (ω : KindnessSample G) : ℝ≥0 :=
  clockGapOnStream ω.2 n

/-- Every `clockGapOnStream w n` is strictly positive, for every path `w` and index `n`. -/
theorem clockGapOnStream_pos (w : ℕ → ℝ) (n : ℕ) : 0 < clockGapOnStream w n := by
  unfold clockGapOnStream
  split_ifs with h
  · exact Real.toNNReal_pos.mpr h
  · exact zero_lt_one

/-- Every `jumpGap G n ω` is strictly positive, for every sample point `ω` and index `n`. -/
theorem jumpGap_pos {V : Type*} (G : SimpleGraph V) (n : ℕ) (ω : KindnessSample G) :
    0 < jumpGap G n ω :=
  clockGapOnStream_pos ω.2 n

/-- Arrival times of `jumpGap G` are strictly increasing on every sample path `ω`. -/
theorem strictMono_arrival_jumpGap {V : Type*} (G : SimpleGraph V) (ω : KindnessSample G) :
    StrictMono (fun n ↦ TauCeti.Probability.arrival (jumpGap G) n ω) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [TauCeti.Probability.arrival_succ]
    exact lt_add_of_pos_right _ (jumpGap_pos G n ω)

/-- Measurability of `clockGapOnStream · n`. -/
@[fun_prop]
theorem measurable_clockGapOnStream (n : ℕ) :
    Measurable (fun w : ℕ → ℝ ↦ clockGapOnStream w n) := by
  unfold clockGapOnStream
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply n))
    (measurable_real_toNNReal.comp (measurable_pi_apply n)) measurable_const

/-- Measurability of `jumpGap G n`. -/
@[fun_prop]
theorem measurable_jumpGap {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    Measurable (jumpGap G n) :=
  (measurable_clockGapOnStream n).comp measurable_snd

/-- Natural-valued Poisson arrival count on the clock stream `w : ℕ → ℝ`: equal to the renewal
count of `clockGapOnStream` when `G.Dart` is nonempty, and `0` when `G` has no edges. -/
def clockCountOnStream {V : Type*} (G : SimpleGraph V) (t : ℝ≥0) (w : ℕ → ℝ) : ℕ := by
  classical
  exact if Nonempty G.Dart then
    TauCeti.Probability.renewalCountNat (fun n w' ↦ clockGapOnStream w' n) t w
  else 0

/-- Total number of network interaction arrivals in `[0, t]` on `KindnessSample G`. -/
def networkJumpCount {V : Type*} (G : SimpleGraph V) (t : ℝ≥0)
    (ω : KindnessSample G) : ℕ :=
  clockCountOnStream G t ω.2

/-- Unfolding lemma for `networkJumpCount`. -/
theorem networkJumpCount_def {V : Type*} (G : SimpleGraph V) (t : ℝ≥0)
    (ω : KindnessSample G) :
    networkJumpCount G t ω = clockCountOnStream G t ω.2 := rfl

/-- Unfolding simp lemma for `networkJumpCount` on explicit sample pairs. -/
@[simp]
theorem networkJumpCount_mk {V : Type*} (G : SimpleGraph V) (t : ℝ≥0)
    (ω_m : KindnessMarks G) (ω_c : ℕ → ℝ) :
    networkJumpCount G t (ω_m, ω_c) = clockCountOnStream G t ω_c := rfl

/-- When `G.Dart` is nonempty, `networkJumpCount G t ω` equals the renewal count of
`clockGapOnStream`. -/
theorem networkJumpCount_eq_renewalCountNat {V : Type*} (G : SimpleGraph V)
    (h : Nonempty G.Dart) (t : ℝ≥0) (ω : KindnessSample G) :
    networkJumpCount G t ω =
      TauCeti.Probability.renewalCountNat (fun n w' ↦ clockGapOnStream w' n) t ω.2 := by
  classical
  unfold networkJumpCount clockCountOnStream
  rw [ite_eq_left h]

/-- When `G.Dart` is empty, `networkJumpCount G t ω = 0`. -/
theorem networkJumpCount_eq_zero {V : Type*} (G : SimpleGraph V)
    (h : ¬ Nonempty G.Dart) (t : ℝ≥0) (ω : KindnessSample G) :
    networkJumpCount G t ω = 0 := by
  classical
  unfold networkJumpCount clockCountOnStream
  rw [ite_eq_right h]

/-- Right-local constancy of `networkJumpCount G · ω` at every time `t` and sample `ω`. -/
theorem eventually_networkJumpCount_eq_nhdsGE {V : Type*} (G : SimpleGraph V)
    (t : ℝ≥0) (ω : KindnessSample G) :
    ∀ᶠ s in 𝓝[≥] t, networkJumpCount G s ω = networkJumpCount G t ω := by
  classical
  unfold networkJumpCount clockCountOnStream
  split_ifs with h
  · exact TauCeti.Probability.eventually_renewalCountNat_eq_nhdsGE _ t ω.2
  · exact Eventually.of_forall fun _ ↦ rfl

/-- At time `0`, `clockCountOnStream G 0 w = 0` on every path `w`. -/
@[simp]
theorem clockCountOnStream_zero {V : Type*} (G : SimpleGraph V) (w : ℕ → ℝ) :
    clockCountOnStream G 0 w = 0 := by
  classical
  unfold clockCountOnStream
  split_ifs with h
  · by_cases hlim : Tendsto
        (fun n ↦ TauCeti.Probability.arrival (fun n w' ↦ clockGapOnStream w' n) n w) atTop atTop
    · rw [TauCeti.Probability.renewalCountNat_eq_iff hlim]
      simp only [TauCeti.Probability.arrival_zero, le_rfl, true_and,
        TauCeti.Probability.arrival_succ, zero_add]
      exact clockGapOnStream_pos w 0
    · exact TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _ hlim 0
  · rfl

/-- At time `0`, `networkJumpCount G 0 ω = 0` for every sample point `ω`. -/
@[simp]
theorem networkJumpCount_zero {V : Type*} (G : SimpleGraph V)
    (ω : KindnessSample G) :
    networkJumpCount G 0 ω = 0 :=
  clockCountOnStream_zero G ω.2

/-- `clockCountOnStream G · w` is monotone in time for every path `w`. -/
theorem monotone_clockCountOnStream {V : Type*} (G : SimpleGraph V) (w : ℕ → ℝ) :
    Monotone (fun t ↦ clockCountOnStream G t w) := by
  classical
  unfold clockCountOnStream
  split_ifs with h
  · exact TauCeti.Probability.monotone_renewalCountNat _ w
  · exact monotone_const

/-- `networkJumpCount G · ω` is monotone in time for every sample point `ω`. -/
theorem monotone_networkJumpCount {V : Type*} (G : SimpleGraph V)
    (ω : KindnessSample G) :
    Monotone (fun t ↦ networkJumpCount G t ω) :=
  monotone_clockCountOnStream G ω.2

/-- Right-continuity of `networkJumpCount G · ω` at every time `t : ℝ≥0` and sample point `ω`. -/
theorem continuousWithinAt_networkJumpCount_Ici {V : Type*} (G : SimpleGraph V)
    (t : ℝ≥0) (ω : KindnessSample G) :
    ContinuousWithinAt (fun s ↦ networkJumpCount G s ω) (Set.Ici t) t := by
  classical
  unfold networkJumpCount clockCountOnStream
  split_ifs with h
  · exact TauCeti.Probability.continuousWithinAt_renewalCountNat_Ici _ t ω.2
  · exact continuousWithinAt_const

/-- Measurability of `clockCountOnStream G t`. -/
@[fun_prop]
theorem measurable_clockCountOnStream {V : Type*} (G : SimpleGraph V) (t : ℝ≥0) :
    Measurable (clockCountOnStream G t) := by
  classical
  unfold clockCountOnStream
  split_ifs with h
  · exact TauCeti.Probability.measurable_renewalCountNat measurable_clockGapOnStream t
  · exact measurable_const

/-- Measurability of `networkJumpCount G t`. -/
@[fun_prop]
theorem measurable_networkJumpCount {V : Type*} (G : SimpleGraph V) (t : ℝ≥0) :
    Measurable (networkJumpCount G t) :=
  (measurable_clockCountOnStream G t).comp measurable_snd

private theorem iIndepFun_clockGapOnStream {V : Type*} [Finite V] (G : SimpleGraph V) :
    ProbabilityTheory.iIndepFun (fun n w ↦ clockGapOnStream w n) (clockStreamMeasure G) := by
  classical
  unfold clockStreamMeasure
  have : IsProbabilityMeasure
      (ProbabilityTheory.expMeasure (if Nonempty G.Dart then (clockRate G : ℝ) else 1)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (clockStreamRate_pos G)
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ if 0 < x then Real.toNNReal x else 1)
    fun _ ↦ Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_real_toNNReal measurable_const

private theorem hasLaw_clockGapOnStream_of_nonempty {V : Type*} [Finite V] (G : SimpleGraph V)
    (h : Nonempty G.Dart) (n : ℕ) :
    HasLaw (fun w : ℕ → ℝ ↦ (clockGapOnStream w n : ℝ))
      (ProbabilityTheory.expMeasure (clockRate G)) (clockStreamMeasure G) := by
  classical
  have hpos : 0 < (clockRate G : ℝ) := by
    rw [coe_clockRate]
    exact Nat.cast_pos.mpr Nat.card_pos
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (clockRate G : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hpos
  have hraw : HasLaw (fun w : ℕ → ℝ ↦ w n)
      (ProbabilityTheory.expMeasure (clockRate G)) (clockStreamMeasure G) := by
    unfold clockStreamMeasure
    simp only [ite_eq_left h]
    exact (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ ProbabilityTheory.expMeasure (clockRate G : ℝ)) n).hasLaw
  refine hraw.congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hraw] with w hw
  unfold clockGapOnStream
  rw [ite_eq_left hw, Real.coe_toNNReal _ hw.le]

/-- `clockCountOnStream G t` has the Poisson law of mean `clockRate G * t` under
`clockStreamMeasure G`. -/
theorem hasLaw_clockCountOnStream_poissonMeasure {V : Type*} [Finite V]
    (G : SimpleGraph V) (t : ℝ≥0) :
    HasLaw (clockCountOnStream G t) (ProbabilityTheory.poissonMeasure (clockRate G * t))
      (clockStreamMeasure G) := by
  classical
  by_cases h : Nonempty G.Dart
  · have heq : clockCountOnStream G t =
        TauCeti.Probability.renewalCountNat (fun n w' ↦ clockGapOnStream w' n) t := by
      funext w
      unfold clockCountOnStream
      rw [ite_eq_left h]
    rw [heq]
    exact TauCeti.Probability.hasLaw_renewalCountNat_poissonMeasure
      (iIndepFun_clockGapOnStream G)
      (hasLaw_clockGapOnStream_of_nonempty G h) t
  · have hisEmpty : IsEmpty G.Dart := not_nonempty_iff.mp h
    have hrate : clockRate G = 0 := by
      rw [clockRate_def, Nat.card_eq_zero.mpr (Or.inl hisEmpty), Nat.cast_zero]
    have hconst : clockCountOnStream G t = fun _ ↦ 0 := by
      funext w
      unfold clockCountOnStream
      rw [ite_eq_right h]
    rw [hrate, zero_mul, TauCeti.Probability.poissonMeasure_zero, hconst]
    exact ⟨measurable_const.aemeasurable, by simp⟩

/-- `networkJumpCount G t` has the Poisson law of mean `clockRate G * t` under `kindnessMeasure G`,
both when `G.Dart` is nonempty and when `G` has no edges. -/
theorem hasLaw_networkJumpCount_poissonMeasure {V : Type*} [Finite V] (G : SimpleGraph V)
    (t : ℝ≥0) :
    HasLaw (networkJumpCount G t) (ProbabilityTheory.poissonMeasure (clockRate G * t))
      (kindnessMeasure G) :=
  (hasLaw_clockCountOnStream_poissonMeasure G t).comp
    (measurePreserving_snd (μ := kindnessMarksMeasure G) (ν := clockStreamMeasure G)).hasLaw

/-- When `G.Dart` is nonempty, `networkJumpCount G t ω → ∞` as `t → ∞` almost surely under
`kindnessMeasure G`. -/
theorem ae_tendsto_networkJumpCount_atTop {V : Type*} [Finite V] (G : SimpleGraph V)
    (h : Nonempty G.Dart) :
    ∀ᵐ ω ∂kindnessMeasure G,
      Tendsto (fun t ↦ networkJumpCount G t ω) atTop atTop := by
  classical
  have hae_clock : ∀ᵐ w ∂clockStreamMeasure G,
      Tendsto (fun t ↦ clockCountOnStream G t w) atTop atTop := by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure
      (iIndepFun_clockGapOnStream G) (hasLaw_clockGapOnStream_of_nonempty G h)] with w hw
    have heq : (fun t ↦ clockCountOnStream G t w) =
        fun t ↦ TauCeti.Probability.renewalCountNat (fun n w' ↦ clockGapOnStream w' n) t w := by
      funext t
      unfold clockCountOnStream
      rw [ite_eq_left h]
    rw [heq]
    exact TauCeti.Probability.tendsto_renewalCountNat_atTop hw
  have hsnd : HasLaw (Prod.snd : KindnessSample G → (ℕ → ℝ)) (clockStreamMeasure G)
      (kindnessMeasure G) :=
    (measurePreserving_snd (μ := kindnessMarksMeasure G) (ν := clockStreamMeasure G)).hasLaw
  have hm : MeasurableSet {w : ℕ → ℝ |
      Tendsto (fun t : ℝ≥0 ↦ clockCountOnStream G t w) atTop atTop} := by
    have hset : {w : ℕ → ℝ | Tendsto (fun t : ℝ≥0 ↦ clockCountOnStream G t w) atTop atTop} =
        ⋂ k : ℕ, ⋃ m : ℕ, {w : ℕ → ℝ | k ≤ clockCountOnStream G (m : ℝ≥0) w} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
      constructor
      · intro ht k
        rcases (tendsto_atTop.mp ht k).exists_forall_of_atTop with ⟨t₀, ht₀⟩
        obtain ⟨m, hm⟩ := exists_nat_ge t₀
        exact ⟨m, ht₀ m hm⟩
      · intro hall
        refine tendsto_atTop.mpr fun k ↦ ?_
        obtain ⟨m, hm⟩ := hall k
        filter_upwards [eventually_ge_atTop (m : ℝ≥0)] with t ht
        exact hm.trans (monotone_clockCountOnStream G w ht)
    rw [hset]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦
      (measurable_clockCountOnStream G (m : ℝ≥0)) measurableSet_Ici
  exact (hsnd.ae_iff hm.mem).mpr hae_clock

/-- Number of activations of a specific oriented edge `d : G.Dart` in `[0, t]` on
`KindnessSample G`. -/
def edgeActivationCount {V : Type*} (G : SimpleGraph V) (d : G.Dart) (t : ℝ≥0)
    (ω : KindnessSample G) : ℕ := by
  classical
  exact ((Finset.range (networkJumpCount G t ω)).filter
    (fun k ↦ sampleDart ω k = some d)).card

private def discreteEdgeCount {V : Type*} (G : SimpleGraph V) (d : G.Dart) (n : ℕ)
    (u : ℕ → DartChoice G) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun k ↦ u k = ⟨some d⟩)).card

private theorem edgeActivationCount_eq_discreteEdgeCount {V : Type*}
    (G : SimpleGraph V) (d : G.Dart) (t : ℝ≥0) (ω : KindnessSample G) :
    edgeActivationCount G d t ω = discreteEdgeCount G d (networkJumpCount G t ω) ω.1.2.1 := by
  classical
  unfold edgeActivationCount discreteEdgeCount sampleDart
  congr 2 with k
  constructor
  · intro hk
    exact DartChoice.ext hk
  · intro hk
    exact congrArg DartChoice.val hk

private theorem measurable_discreteEdgeCount {V : Type*} (G : SimpleGraph V) (d : G.Dart)
    (n : ℕ) :
    Measurable (discreteEdgeCount G d n) := by
  classical
  have hsum : discreteEdgeCount G d n =
      fun u : ℕ → DartChoice G ↦
        ∑ k ∈ Finset.range n, if u k = ⟨some d⟩ then (1 : ℕ) else 0 := by
    funext u
    unfold discreteEdgeCount
    rw [Finset.card_filter]
  rw [hsum]
  refine Finset.measurable_fun_sum _ fun k _ ↦ ?_
  exact Measurable.ite ((measurable_pi_apply k) (measurableSet_singleton _))
    measurable_const measurable_const

/-- Measurability of `edgeActivationCount G d t`. -/
@[fun_prop]
theorem measurable_edgeActivationCount {V : Type*} (G : SimpleGraph V)
    (d : G.Dart) (t : ℝ≥0) :
    Measurable (edgeActivationCount G d t) := by
  refine measurable_to_countable' fun j ↦ ?_
  have hpre : edgeActivationCount G d t ⁻¹' {j} =
      ⋃ n : ℕ, {ω : KindnessSample G | networkJumpCount G t ω = n} ∩
        {ω : KindnessSample G | discreteEdgeCount G d n ω.1.2.1 = j} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, edgeActivationCount_eq_discreteEdgeCount]
    exact ⟨fun h ↦ ⟨networkJumpCount G t ω, rfl, h⟩, fun ⟨n, hn, hj⟩ ↦ hn ▸ hj⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.inter ?_ ?_
  · exact (measurable_networkJumpCount G t) (measurableSet_singleton n)
  · exact ((measurable_discreteEdgeCount G d n).comp measurable_fst.snd.fst)
      (measurableSet_singleton j)

private theorem discreteEdgeCount_succ {V : Type*} (G : SimpleGraph V) (d : G.Dart) (n : ℕ)
    (u : ℕ → DartChoice G) :
    discreteEdgeCount G d (n + 1) u =
      discreteEdgeCount G d n u + (by classical exact if u n = ⟨some d⟩ then 1 else 0) := by
  classical
  simp [discreteEdgeCount, Finset.range_add_one, Finset.filter_insert, apply_ite]

private theorem measureReal_discreteEdgeCount_eq {V : Type*} [Finite V] (G : SimpleGraph V)
    (d : G.Dart) (n j : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ dartChoiceMeasure G).real
        {u | discreteEdgeCount G d n u = j} =
      (n.choose j : ℝ) * ((Nat.card G.Dart : ℝ)⁻¹) ^ j *
        (1 - (Nat.card G.Dart : ℝ)⁻¹) ^ (n - j) := by
  classical
  let μ := Measure.infinitePi fun _ : ℕ ↦ dartChoiceMeasure G
  let p : ℝ := (Nat.card G.Dart : ℝ)⁻¹
  change μ.real {u | discreteEdgeCount G d n u = j} = (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
  induction n generalizing j with
  | zero =>
    have hzero : ∀ u, discreteEdgeCount G d 0 u = 0 := fun _ ↦ by simp [discreteEdgeCount]
    cases j with
    | zero =>
      simp only [hzero, Set.ofPred_true, Nat.choose_self, Nat.cast_one, pow_zero, mul_one,
        Nat.sub_zero]
      simp [measureReal_def]
    | succ j =>
      simp [hzero, Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ j)]
  | succ n ih =>
    have hp_curr : μ.real {u | u n = ⟨some d⟩} = p := by
      have hl := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ dartChoiceMeasure G) n).hasLaw
      rw [hl.measureReal_eq (p := fun c ↦ c = ⟨some d⟩) .of_discrete]
      simpa [p, Set.ofPred_eq_eq_singleton] using dartChoiceMeasure_real_singleton_some G d
    have hp_compl : μ.real {u | u n ≠ ⟨some d⟩} = 1 - p := by
      have hc : {u : ℕ → DartChoice G | u n ≠ ⟨some d⟩} = {u | u n = ⟨some d⟩}ᶜ := by ext; simp
      have hsum := measureReal_add_measureReal_compl (μ := μ)
        (s := {u | u n = ⟨some d⟩}) ((measurable_pi_apply n) (measurableSet_singleton _))
      have huniv : μ.real Set.univ = 1 := by simp [measureReal_def]
      rw [huniv, hp_curr, ← hc] at hsum
      linarith
    have hindep_coord : ProbabilityTheory.IndepFun
        (discreteEdgeCount G d n) (fun u : ℕ → DartChoice G ↦ u n) μ := by
      have hiid : ProbabilityTheory.iIndepFun (fun k (u : ℕ → DartChoice G) ↦ u k) μ :=
        iIndepFun_infinitePi (fun _ ↦ measurable_id)
      have hdisj : Disjoint (Finset.range n) ({n} : Finset ℕ) := by simp
      have hfin := hiid.indepFun_finset (Finset.range n) {n} hdisj
        (fun k ↦ measurable_pi_apply k)
      let f_cnt : (Finset.range n → DartChoice G) → ℕ := fun v ↦
        ∑ k : Finset.range n, if v k = ⟨some d⟩ then 1 else 0
      let g_eval : (({n} : Finset ℕ) → DartChoice G) → DartChoice G :=
        fun v ↦ v ⟨n, Finset.mem_singleton_self n⟩
      have hf_cnt : Measurable f_cnt :=
        Finset.measurable_fun_sum _ fun k _ ↦
          Measurable.ite ((measurable_pi_apply k) (measurableSet_singleton _))
            measurable_const measurable_const
      have hg_eval : Measurable g_eval := measurable_pi_apply _
      have hcomp := hfin.comp hf_cnt hg_eval
      have heq₁ : f_cnt ∘ (fun (u : ℕ → DartChoice G) (k : Finset.range n) ↦ u k) =
          discreteEdgeCount G d n := by
        funext u
        simp only [Function.comp_apply, f_cnt]
        unfold discreteEdgeCount
        rw [Finset.card_filter]
        exact Finset.sum_attach (Finset.range n) (fun k ↦ if u k = ⟨some d⟩ then 1 else 0)
      have heq₂ : g_eval ∘ (fun (u : ℕ → DartChoice G) (k : ({n} : Finset ℕ)) ↦ u k) =
          fun u ↦ u n := rfl
      rwa [heq₁, heq₂] at hcomp
    have hfactor : ∀ (k : ℕ) (S : Set (DartChoice G)), MeasurableSet S →
        μ.real ({u | discreteEdgeCount G d n u = k} ∩ {u | u n ∈ S}) =
          μ.real {u | discreteEdgeCount G d n u = k} * μ.real {u | u n ∈ S} := by
      intro k S hS
      have hmul : μ (discreteEdgeCount G d n ⁻¹' {k} ∩ (fun u ↦ u n) ⁻¹' S) =
          μ (discreteEdgeCount G d n ⁻¹' {k}) * μ ((fun u ↦ u n) ⁻¹' S) :=
        hindep_coord.measure_inter_preimage_eq_mul {k} S (measurableSet_singleton k) hS
      change μ.real (discreteEdgeCount G d n ⁻¹' {k} ∩ (fun u ↦ u n) ⁻¹' S) =
        μ.real (discreteEdgeCount G d n ⁻¹' {k}) * μ.real ((fun u ↦ u n) ⁻¹' S)
      rw [measureReal_def, measureReal_def, measureReal_def, hmul, ENNReal.toReal_mul]
    cases j with
    | zero =>
      have hset : {u | discreteEdgeCount G d (n + 1) u = 0} =
          {u | discreteEdgeCount G d n u = 0} ∩ {u | u n ∈ ({⟨some d⟩}ᶜ : Set (DartChoice G))} := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
          Set.mem_singleton_iff, discreteEdgeCount_succ]
        by_cases hu : u n = ⟨some d⟩ <;> simp [hu]
      rw [hset, hfactor 0 _ .of_discrete]
      have hcompl' : {u : ℕ → DartChoice G | u n ∈ ({⟨some d⟩}ᶜ : Set (DartChoice G))} =
          {u | u n ≠ ⟨some d⟩} := rfl
      rw [hcompl', ih 0, hp_compl]
      simp [pow_succ]
    | succ j =>
      have hset : {u | discreteEdgeCount G d (n + 1) u = j + 1} =
          ({u | discreteEdgeCount G d n u = j} ∩ {u | u n ∈ ({⟨some d⟩} : Set (DartChoice G))}) ∪
            ({u | discreteEdgeCount G d n u = j + 1} ∩
              {u | u n ∈ ({⟨some d⟩}ᶜ : Set (DartChoice G))}) := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff,
          Set.mem_compl_iff, discreteEdgeCount_succ]
        by_cases hu : u n = ⟨some d⟩
        · simp [hu]
        · simp [hu]
      have hdisj : Disjoint
          ({u | discreteEdgeCount G d n u = j} ∩ {u | u n ∈ ({⟨some d⟩} : Set (DartChoice G))})
          ({u | discreteEdgeCount G d n u = j + 1} ∩
            {u | u n ∈ ({⟨some d⟩}ᶜ : Set (DartChoice G))}) :=
        Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ hu₂.2 hu₁.2
      have hm₂ : MeasurableSet ({u | discreteEdgeCount G d n u = j + 1} ∩
          {u | u n ∈ ({⟨some d⟩}ᶜ : Set (DartChoice G))}) :=
        ((measurable_discreteEdgeCount G d n) (measurableSet_singleton _)).inter
          ((measurable_pi_apply n) .of_discrete)
      rw [hset, measureReal_union hdisj hm₂, hfactor j _ .of_discrete,
        hfactor (j + 1) _ .of_discrete]
      have hs₁ : {u : ℕ → DartChoice G | u n ∈ ({⟨some d⟩} : Set (DartChoice G))} =
          {u | u n = ⟨some d⟩} := rfl
      have hs₂ : {u : ℕ → DartChoice G | u n ∈ ({⟨some d⟩}ᶜ : Set (DartChoice G))} =
          {u | u n ≠ ⟨some d⟩} := rfl
      rw [hs₁, hs₂, ih j, ih (j + 1), hp_curr, hp_compl]
      by_cases hjn : j ≤ n
      · have hsub : n + 1 - (j + 1) = n - j := Nat.succ_sub_succ_eq_sub n j
        by_cases hlt : j < n
        · have hsub' : n - j = (n - (j + 1)) + 1 := by omega
          rw [hsub, hsub', pow_succ (1 - p) (n - (j + 1)), Nat.choose_succ_succ, Nat.cast_add]
          ring
        · have hjeq : j = n := le_antisymm hjn (not_lt.mp hlt)
          subst hjeq
          simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
            Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, hsub, pow_succ]
          ring
      · have hgt1 : n < j := not_le.mp hjn
        have hgt2 : n < j + 1 := Nat.lt_succ_of_lt hgt1
        have hgt3 : n + 1 < j + 1 := Nat.succ_lt_succ hgt1
        simp [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2,
          Nat.choose_eq_zero_of_lt hgt3]

/-- **Rate-one Poisson thinning per oriented edge.** For each oriented edge `d : G.Dart` and time
`t : ℝ≥0`, the activation count `edgeActivationCount G d t` has the rate-one Poisson law
`poissonMeasure t` under `kindnessMeasure G`. -/
theorem hasLaw_edgeActivationCount_poissonMeasure {V : Type*} [Finite V] (G : SimpleGraph V)
    (d : G.Dart) (t : ℝ≥0) :
    HasLaw (edgeActivationCount G d t) (ProbabilityTheory.poissonMeasure t)
      (kindnessMeasure G) := by
  refine ⟨(measurable_edgeActivationCount G d t).aemeasurable, Measure.ext_of_singleton fun j ↦ ?_⟩
  rw [Measure.map_apply (measurable_edgeActivationCount G d t) (measurableSet_singleton j)]
  have hne : Nonempty G.Dart := ⟨d⟩
  set M : ℕ := Nat.card G.Dart
  have hM_pos : 0 < M := Nat.card_pos
  have hM_real : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hpre : edgeActivationCount G d t ⁻¹' {j} =
      ⋃ n : ℕ, ({ω_m : KindnessMarks G | discreteEdgeCount G d n ω_m.2.1 = j} ×ˢ
        {ω_c : ℕ → ℝ | clockCountOnStream G t ω_c = n}) := by
    ext ⟨ω_m, ω_c⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_prod,
      Set.mem_ofPred_eq, edgeActivationCount_eq_discreteEdgeCount, networkJumpCount_mk]
    exact ⟨fun h ↦ ⟨clockCountOnStream G t ω_c, h, rfl⟩, fun ⟨n, hj, hn⟩ ↦ hn ▸ hj⟩
  let D : ℕ → Set (KindnessSample G) := fun n ↦
    {ω_m : KindnessMarks G | discreteEdgeCount G d n ω_m.2.1 = j} ×ˢ
      {ω_c : ℕ → ℝ | clockCountOnStream G t ω_c = n}
  have hD_disj : Pairwise (Function.onFun Disjoint D) := by
    intro n₁ n₂ hn
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hn (h₁.2.symm.trans h₂.2)
  have hD_meas : ∀ n, MeasurableSet (D n) := fun n ↦
    (((measurable_discreteEdgeCount G d n).comp measurable_snd.fst)
      (measurableSet_singleton j)).prod
      ((measurable_clockCountOnStream G t) (measurableSet_singleton n))
  rw [hpre, ← ofReal_measureReal, measureReal_def,
    show kindnessMeasure G (⋃ n, D n) = ∑' n, kindnessMeasure G (D n) from
      measure_iUnion hD_disj hD_meas]
  have hterm : ∀ n : ℕ, (kindnessMeasure G (D n)).toReal =
      (Real.exp (-((M : ℝ) * (t : ℝ))) * ((M : ℝ) * (t : ℝ)) ^ n / n.factorial) *
        ((n.choose j : ℝ) * ((M : ℝ)⁻¹) ^ j * (1 - (M : ℝ)⁻¹) ^ (n - j)) := by
    intro n
    dsimp only [D]
    rw [kindnessMeasure, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
    have hclock_n : (clockStreamMeasure G).real {ω_c | clockCountOnStream G t ω_c = n} =
        Real.exp (-((M : ℝ) * (t : ℝ))) * ((M : ℝ) * (t : ℝ)) ^ n / n.factorial := by
      rw [(hasLaw_clockCountOnStream_poissonMeasure G t).measureReal_eq
        (p := fun k ↦ k = n) .of_discrete, Set.ofPred_eq_eq_singleton,
        poissonMeasure_real_singleton]
      simp [clockRate_def, M]
    have hmarks_n : (kindnessMarksMeasure G).real
        {ω_m : KindnessMarks G | discreteEdgeCount G d n ω_m.2.1 = j} =
        (n.choose j : ℝ) * ((M : ℝ)⁻¹) ^ j * (1 - (M : ℝ)⁻¹) ^ (n - j) := by
      have hl : HasLaw (fun ω_m : KindnessMarks G ↦ ω_m.2.1)
          (Measure.infinitePi fun _ : ℕ ↦ dartChoiceMeasure G) (kindnessMarksMeasure G) := by
        unfold kindnessMarksMeasure
        exact (measurePreserving_fst.comp measurePreserving_snd).hasLaw
      rw [hl.measureReal_eq (p := fun u ↦ discreteEdgeCount G d n u = j)
        ((measurable_discreteEdgeCount G d n) (measurableSet_singleton j))]
      exact measureReal_discreteEdgeCount_eq G d n j
    rw [hclock_n, hmarks_n, mul_comm]
  have hsum_enn : (∑' n, kindnessMeasure G (D n)).toReal =
      ∑' n, (kindnessMeasure G (D n)).toReal := by
    refine ENNReal.tsum_toReal_eq fun n ↦ ?_
    finiteness
  rw [hsum_enn]
  simp_rw [hterm]
  have hhasSum : HasSum
      (fun n : ℕ ↦
        (Real.exp (-((M : ℝ) * (t : ℝ))) * ((M : ℝ) * (t : ℝ)) ^ n / n.factorial) *
          ((n.choose j : ℝ) * ((M : ℝ)⁻¹) ^ j * (1 - (M : ℝ)⁻¹) ^ (n - j)))
      (Real.exp (-(t : ℝ)) * (t : ℝ) ^ j / j.factorial) := by
    rw [← hasSum_nat_add_iff' j]
    have hlow : ∑ n ∈ Finset.range j,
        (Real.exp (-((M : ℝ) * (t : ℝ))) * ((M : ℝ) * (t : ℝ)) ^ n / n.factorial) *
          ((n.choose j : ℝ) * ((M : ℝ)⁻¹) ^ j * (1 - (M : ℝ)⁻¹) ^ (n - j)) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hn)]
        simp
    rw [hlow, sub_zero]
    have h1mp : 1 - (M : ℝ)⁻¹ = ((M : ℝ) - 1) / (M : ℝ) := by field_simp
    have hshift : (fun m : ℕ ↦
        (Real.exp (-((M : ℝ) * (t : ℝ))) * ((M : ℝ) * (t : ℝ)) ^ (m + j) / (m + j).factorial) *
          (((m + j).choose j : ℝ) * ((M : ℝ)⁻¹) ^ j * (1 - (M : ℝ)⁻¹) ^ (m + j - j))) =
        fun m : ℕ ↦
          (Real.exp (-(t : ℝ)) * (t : ℝ) ^ j / j.factorial) *
            (Real.exp (-(((M : ℝ) - 1) * (t : ℝ))) *
              (((M : ℝ) - 1) * (t : ℝ)) ^ m / m.factorial) := by
      funext m
      rw [Nat.add_sub_cancel, h1mp]
      have hchoose_nat : (m + j).choose j * j.factorial * m.factorial = (m + j).factorial := by
        simpa [Nat.add_sub_cancel] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j m)
      have hchoose : ((m + j).choose j : ℝ) * (j.factorial : ℝ) * (m.factorial : ℝ) =
          ((m + j).factorial : ℝ) := by exact_mod_cast hchoose_nat
      have hc_ne : ((m + j).choose j : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left j m)).ne'
      have hexp : Real.exp (-((M : ℝ) * (t : ℝ))) =
          Real.exp (-(t : ℝ)) * Real.exp (-(((M : ℝ) - 1) * (t : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hfj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [hexp, pow_add ((M : ℝ) * (t : ℝ)) m j, mul_pow (M : ℝ) (t : ℝ) m,
        mul_pow (M : ℝ) (t : ℝ) j, inv_pow (M : ℝ) j, div_pow ((M : ℝ) - 1) (M : ℝ) m,
        mul_pow ((M : ℝ) - 1) (t : ℝ) m, ← hchoose]
      field_simp
    rw [hshift]
    let r' : ℝ≥0 := ⟨(M : ℝ) - 1, by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      linarith⟩
    have hr' : ((r' * t : ℝ≥0) : ℝ) = ((M : ℝ) - 1) * (t : ℝ) := rfl
    have hpois := ProbabilityTheory.hasSum_one_poissonMeasure (r' * t)
    simp only [hr'] at hpois
    simpa only [mul_one] using hpois.mul_left (Real.exp (-(t : ℝ)) * (t : ℝ) ^ j / j.factorial)
  rw [hhasSum.tsum_eq, poissonMeasure_singleton]

end Papers.arxiv_2402_02579
