module

/- Source paper attribution (adapted work):
   Adapted from: Fabián Crocce and Ernesto Mordecki, "Optimal stopping for Markov processes with
   positive jumps", arXiv:2411.08796 (v1), https://arxiv.org/abs/2411.08796. Copyright (c) 2024
   Fabián Crocce and Ernesto Mordecki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.StochasticProcess.BorelDebut
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Process.Progressive

/-!
# Standard Markov Processes, α-Green Measures, and Resolvents

This module formalizes the foundational layer (Sections 1–3 of Preliminaries, lines 322–396) of
Fabián Crocce and Ernesto Mordecki, *"Optimal stopping for Markov processes with positive jumps"*
(`arXiv:2411.08796v1`):

1. **Right-continuous stopping times, discount factors, and left-quasi-continuity** (lines 338–355):
   `isStoppingTime_iff_measurableSet_lt`, `expNegDiscount`, and `IsLeftQuasiContinuous`.
2. **Standard Markov processes** (`Definition 2.1`, lines 357–361):
   `IsStandardMarkovProcess`, Borel début bridge `isStoppingTime_hittingAfter`, transition
   expectation measurability, and strong Markov post-shift disintegration `lintegral_mul_postShift`.
3. **α-Green kernel and resolvent** (lines 380–396, `Eq. (5)`, `Eq. (6)`):
   `discountTimeMeasure`, `greenMeasure`, `resolvent`, `greenMeasure_univ`,
   `measurable_greenMeasure`, and `resolvent_eq_integral_greenMeasure`.

## Source correspondence

* `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`, Section 2,
  lines 322–396).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_08796

/-! ### 1. Right-continuous stopping times, discount factors, and left-quasi-continuity -/

section StoppingAndLeftQuasiContinuity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- On a right-continuous filtration indexed by `ℝ≥0`, `τ` is a stopping time iff `{τ < t} ∈ ℱ t`
for every `t : ℝ≥0`. -/
theorem isStoppingTime_iff_measurableSet_lt (ℱ : Filtration ℝ≥0 mΩ) [ℱ.IsRightContinuous]
    (τ : Ω → WithTop ℝ≥0) :
    IsStoppingTime ℱ τ ↔ ∀ t : ℝ≥0, MeasurableSet[ℱ t] {ω | τ ω < (t : WithTop ℝ≥0)} :=
  ⟨fun hτ t ↦ hτ.measurableSet_lt t, isStoppingTime_of_measurableSet_lt_of_isRightContinuous⟩

/-- For any stopping time `τ : Ω → WithTop ℝ≥0`, `{ω | τ ω = ⊤}` belongs to `hτ.measurableSpace`. -/
theorem isStoppingTime_measurableSet_eq_top_measurableSpace
    {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet[hτ.measurableSpace] {ω | τ ω = ⊤} := by
  let : MeasurableSpace Ω := hτ.measurableSpace
  have heq : {ω | τ ω = ⊤} = (⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)})ᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
    cases τ ω with
    | top => simp
    | coe u =>
      simp only [WithTop.coe_ne_top, WithTop.coe_le_coe, false_iff, not_forall, not_not]
      exact exists_nat_ge u
  rw [heq]
  exact (MeasurableSet.iUnion fun n : ℕ ↦ hτ.measurableSet_le' (n : ℝ≥0)).compl

/-- For any stopping time `τ : Ω → WithTop ℝ≥0`, `{ω | τ ω ≠ ⊤}` belongs to `hτ.measurableSpace`. -/
theorem isStoppingTime_measurableSet_ne_top {ℱ : Filtration ℝ≥0 mΩ}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤} :=
  @MeasurableSet.compl Ω {ω | τ ω = ⊤} hτ.measurableSpace
    (isStoppingTime_measurableSet_eq_top_measurableSpace hτ)

/-- For any stopping time `τ : Ω → WithTop ℝ≥0`, `ω ↦ (τ ω).untopA` is `hτ.measurableSpace`-
measurable. -/
theorem isStoppingTime_measurable_untopA {ℱ : Filtration ℝ≥0 mΩ}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Measurable[hτ.measurableSpace] (fun ω ↦ (τ ω).untopA) := by
  let : MeasurableSpace Ω := hτ.measurableSpace
  refine measurable_of_Iic fun r ↦ ?_
  have heq : (fun ω ↦ (τ ω).untopA) ⁻¹' Iic r =
      {ω | τ ω ≤ (r : WithTop ℝ≥0)} ∪
        if Classical.arbitrary ℝ≥0 ≤ r then {ω | τ ω = ⊤} else ∅ := by
    ext ω
    cases h : τ ω with
    | top =>
      have htop : (⊤ : WithTop ℝ≥0).untopA = Classical.arbitrary ℝ≥0 := rfl
      simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq, h]
      rw [htop]
      by_cases hc : Classical.arbitrary ℝ≥0 ≤ r
      · rw [ite_eq_left hc]; simp [h, hc]
      · rw [ite_eq_right hc]
        simpa [hc] using (not_le.mpr (WithTop.coe_lt_top r))
    | coe u =>
      have hu : ((u : WithTop ℝ≥0).untopA) = u := rfl
      simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq, h]
      rw [hu]
      by_cases hc : Classical.arbitrary ℝ≥0 ≤ r
      · rw [ite_eq_left hc, mem_ofPred_eq, h, WithTop.coe_le_coe]
        exact ⟨Or.inl, fun ho ↦ ho.elim id fun htop ↦ absurd htop WithTop.coe_ne_top⟩
      · rw [ite_eq_right hc]
        simp only [mem_empty_iff_false, or_false, WithTop.coe_le_coe]
  rw [heq]
  refine (hτ.measurableSet_le' r).union ?_
  split_ifs
  · exact isStoppingTime_measurableSet_eq_top_measurableSpace hτ
  · exact MeasurableSet.empty

/-- Exponential discount factor `e^{-α t}` on `WithTop ℝ≥0`, vanishing at `⊤` (`e^{-α · ∞} = 0`). -/
noncomputable def expNegDiscount (α : ℝ) (t : WithTop ℝ≥0) : ℝ :=
  match t with | ⊤ => 0 | (s : ℝ≥0) => Real.exp (-α * (s : ℝ))

theorem expNegDiscount_def (α : ℝ) (t : WithTop ℝ≥0) :
    expNegDiscount α t = match t with | ⊤ => 0 | (s : ℝ≥0) => Real.exp (-α * (s : ℝ)) := by
  unfold expNegDiscount; rfl

@[simp, grind =] theorem expNegDiscount_top (α : ℝ) : expNegDiscount α ⊤ = 0 := by
  unfold expNegDiscount; rfl
@[grind =] theorem expNegDiscount_coe (α : ℝ) (s : ℝ≥0) :
    expNegDiscount α (s : WithTop ℝ≥0) = Real.exp (-α * (s : ℝ)) := by
  unfold expNegDiscount; rfl

@[simp, grind =] theorem expNegDiscount_coe_ennreal (α : ℝ) (s : ℝ≥0) :
    expNegDiscount α (s : ℝ≥0∞) = Real.exp (-α * (s : ℝ)) := by
  unfold expNegDiscount; rfl

@[simp] theorem expNegDiscount_zero (α : ℝ) : expNegDiscount α 0 = 1 := by
  have hz : (0 : WithTop ℝ≥0) = ((0 : ℝ≥0) : WithTop ℝ≥0) := rfl
  rw [hz, expNegDiscount_coe, NNReal.coe_zero, mul_zero, Real.exp_zero]

theorem expNegDiscount_nonneg (α : ℝ) (t : WithTop ℝ≥0) : 0 ≤ expNegDiscount α t := by
  cases t with | top => simp | coe s => exact (Real.exp_pos _).le

theorem expNegDiscount_le_one {α : ℝ} (hα : 0 ≤ α) (t : WithTop ℝ≥0) :
    expNegDiscount α t ≤ 1 := by
  cases t with
  | top => simp
  | coe s => rw [expNegDiscount_coe, Real.exp_le_one_iff]; nlinarith [s.coe_nonneg]

theorem expNegDiscount_add (α : ℝ) (s t : WithTop ℝ≥0) :
    expNegDiscount α (s + t) = expNegDiscount α s * expNegDiscount α t := by
  cases s with
  | top => simp
  | coe u =>
    cases t with
    | top => rw [WithTop.add_top, expNegDiscount_top, mul_zero]
    | coe v =>
      rw [← WithTop.coe_add, expNegDiscount_coe, expNegDiscount_coe, expNegDiscount_coe,
        NNReal.coe_add, ← Real.exp_add]
      congr 1; ring

theorem isStoppingTime_measurable_expNegDiscount {ℱ : Filtration ℝ≥0 mΩ}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (α : ℝ) :
    Measurable[hτ.measurableSpace] (fun ω ↦ expNegDiscount α (τ ω)) := by
  let : MeasurableSpace Ω := hτ.measurableSpace
  have heq : (fun ω ↦ expNegDiscount α (τ ω)) =
      {ω | τ ω ≠ ⊤}.indicator (fun ω ↦ Real.exp (-α * ((τ ω).untopA : ℝ))) := by
    ext ω
    cases h : τ ω with
    | top => rw [expNegDiscount_top, indicator_of_notMem]; simp [h]
    | coe s =>
      rw [indicator_of_mem (by rw [mem_ofPred_eq, h]; exact WithTop.coe_ne_top), h,
        expNegDiscount_coe]
      rfl
  rw [heq]
  have hlin : Continuous (fun s : ℝ≥0 ↦ -α * (s : ℝ)) :=
    (continuous_const (y := -α)).mul NNReal.continuous_coe
  exact (Real.continuous_exp.measurable.comp
    (hlin.measurable.comp (isStoppingTime_measurable_untopA hτ))).indicator
    (isStoppingTime_measurableSet_ne_top hτ)

/-- A process `X : ℝ≥0 → Ω → ℝ` is **left-quasi-continuous** with respect to `(ℱ, P)` if `X_τ` is
`ℱ_τ`-measurable for every stopping time `τ`, and for every nondecreasing sequence `τ_n ↑ τ` of
stopping times and every `x : ℝ`, `X_{τ_n} → X_τ` `(P x)`-a.s. on `{τ < ∞}`. -/
def IsLeftQuasiContinuous (ℱ : Filtration ℝ≥0 mΩ) (P : ℝ → Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ),
    Measurable[hτ.measurableSpace] (stoppedValue X τ)) ∧
  ∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ τ →
    ∀ (τSeq : ℕ → Ω → WithTop ℝ≥0), (∀ n, IsStoppingTime ℱ (τSeq n)) →
      Monotone τSeq → (∀ ω, Tendsto (fun n ↦ τSeq n ω) atTop (𝓝 (τ ω))) →
      ∀ x : ℝ, ∀ᵐ ω ∂(P x), τ ω ≠ ⊤ →
        Tendsto (fun n ↦ stoppedValue X (τSeq n) ω) atTop (𝓝 (stoppedValue X τ ω))

theorem isLeftQuasiContinuous_def (ℱ : Filtration ℝ≥0 mΩ) (P : ℝ → Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) :
    IsLeftQuasiContinuous ℱ P X ↔
      (∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ),
        Measurable[hτ.measurableSpace] (stoppedValue X τ)) ∧
      ∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ τ →
        ∀ (τSeq : ℕ → Ω → WithTop ℝ≥0), (∀ n, IsStoppingTime ℱ (τSeq n)) →
          Monotone τSeq → (∀ ω, Tendsto (fun n ↦ τSeq n ω) atTop (𝓝 (τ ω))) →
          ∀ x : ℝ, ∀ᵐ ω ∂(P x), τ ω ≠ ⊤ →
            Tendsto (fun n ↦ stoppedValue X (τSeq n) ω) atTop (𝓝 (stoppedValue X τ ω)) := Iff.rfl

@[grind =] theorem isLeftQuasiContinuous_iff {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} :
    IsLeftQuasiContinuous ℱ P X ↔
      (∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ),
        Measurable[hτ.measurableSpace] (stoppedValue X τ)) ∧
      ∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ τ →
        ∀ (τSeq : ℕ → Ω → WithTop ℝ≥0), (∀ n, IsStoppingTime ℱ (τSeq n)) →
          Monotone τSeq → (∀ ω, Tendsto (fun n ↦ τSeq n ω) atTop (𝓝 (τ ω))) →
          ∀ x : ℝ, ∀ᵐ ω ∂(P x), τ ω ≠ ⊤ →
            Tendsto (fun n ↦ stoppedValue X (τSeq n) ω) atTop (𝓝 (stoppedValue X τ ω)) := Iff.rfl

theorem IsLeftQuasiContinuous.measurable_stoppedValue {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {X : ℝ≥0 → Ω → ℝ} (h : IsLeftQuasiContinuous ℱ P X)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Measurable[hτ.measurableSpace] (stoppedValue X τ) := h.1 τ hτ

theorem IsLeftQuasiContinuous.ae_tendsto_stoppedValue {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {X : ℝ≥0 → Ω → ℝ} (h : IsLeftQuasiContinuous ℱ P X)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {τSeq : ℕ → Ω → WithTop ℝ≥0} (hτSeq : ∀ n, IsStoppingTime ℱ (τSeq n))
    (hmono : Monotone τSeq) (htend : ∀ ω, Tendsto (fun n ↦ τSeq n ω) atTop (𝓝 (τ ω))) (x : ℝ) :
    ∀ᵐ ω ∂(P x), τ ω ≠ ⊤ →
      Tendsto (fun n ↦ stoppedValue X (τSeq n) ω) atTop (𝓝 (stoppedValue X τ ω)) :=
  h.2 τ hτ τSeq hτSeq hmono htend x

theorem IsLeftQuasiContinuous.of_stronglyAdapted_isRightContinuous {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    (hrc : ∀ ω, IsRightContinuous (fun t ↦ X t ω))
    (hseq : ∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ τ →
      ∀ (τSeq : ℕ → Ω → WithTop ℝ≥0), (∀ n, IsStoppingTime ℱ (τSeq n)) →
        Monotone τSeq → (∀ ω, Tendsto (fun n ↦ τSeq n ω) atTop (𝓝 (τ ω))) →
        ∀ x : ℝ, ∀ᵐ ω ∂(P x), τ ω ≠ ⊤ →
          Tendsto (fun n ↦ stoppedValue X (τSeq n) ω) atTop (𝓝 (stoppedValue X τ ω))) :
    IsLeftQuasiContinuous ℱ P X :=
  ⟨fun _ hτ ↦ MeasureTheory.measurable_stoppedValue
    (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous hX hrc) hτ, hseq⟩

end StoppingAndLeftQuasiContinuity

/-! ### 2. Standard Markov processes, Borel début bridge, and strong Markov disintegration -/

section StandardMarkovProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private noncomputable def rightDyadicGrid (k m : ℕ) : ℝ≥0 := ((m : ℝ≥0) + 1) / (2 : ℝ≥0) ^ k
private noncomputable def rightDyadicSlice {α : Type*} (φ : ℝ≥0 → α → ℝ) (k : ℕ) (p : ℝ≥0 × α) :
    ℝ :=
  φ (rightDyadicGrid k ⌊(2 : ℝ) ^ k * (p.1 : ℝ)⌋₊) p.2

private lemma measurable_uncurry_of_isRightContinuous_measurable {α : Type*} [MeasurableSpace α]
    {φ : ℝ≥0 → α → ℝ} (hrc : ∀ x : α, IsRightContinuous (fun t : ℝ≥0 ↦ φ t x))
    (hm : ∀ t : ℝ≥0, Measurable (φ t)) :
    Measurable (Function.uncurry φ) := by
  have happrox_m (k : ℕ) : Measurable (rightDyadicSlice φ k) := by
    have hmul : Continuous (fun s : ℝ≥0 ↦ (2 : ℝ) ^ k * (s : ℝ)) :=
      (continuous_const (y := (2 : ℝ) ^ k)).mul NNReal.continuous_coe
    have hfl : Measurable (fun p : ℝ≥0 × α ↦ ⌊(2 : ℝ) ^ k * (p.1 : ℝ)⌋₊) :=
      hmul.measurable.nat_floor.comp measurable_fst
    intro S hS
    have hpre : rightDyadicSlice φ k ⁻¹' S =
        ⋃ m : ℕ, (fun p : ℝ≥0 × α ↦ ⌊(2 : ℝ) ^ k * (p.1 : ℝ)⌋₊) ⁻¹' {m} ∩
          Prod.snd ⁻¹' (φ (rightDyadicGrid k m) ⁻¹' S) := by
      ext ⟨t, x⟩
      simp only [mem_preimage, rightDyadicSlice, mem_iUnion, mem_inter_iff, mem_singleton_iff,
        exists_eq_left']
    rw [hpre]
    exact .iUnion fun m ↦ (hfl (measurableSet_singleton m)).inter (measurable_snd (hm _ hS))
  refine measurable_of_tendsto_metrizable happrox_m (tendsto_pi_nhds.mpr fun ⟨t, x⟩ ↦ ?_)
  have hqt_gt : Tendsto (fun k : ℕ ↦ rightDyadicGrid k ⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊)
      atTop (𝓝[>] t) := by
    have hbounds (k : ℕ) : t < rightDyadicGrid k ⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ ∧
        (rightDyadicGrid k ⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) ≤ (t : ℝ) + 1 / (2 : ℝ) ^ k := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hnonneg : 0 ≤ (2 : ℝ) ^ k * (t : ℝ) := mul_nonneg h2pos.le t.coe_nonneg
      have hcoe (m : ℕ) : (rightDyadicGrid k m : ℝ) = ((m : ℝ) + 1) / (2 : ℝ) ^ k := by
        simp [rightDyadicGrid]
      constructor
      · rw [← NNReal.coe_lt_coe, hcoe, lt_div_iff₀ h2pos, mul_comm]
        exact Nat.lt_floor_add_one _
      · rw [hcoe, add_div]; gcongr; rw [div_le_iff₀ h2pos]
        exact (Nat.floor_le hnonneg).trans_eq (mul_comm _ _)
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun k ↦ (hbounds k).1⟩
    apply NNReal.tendsto_coe.mp
    have hpow : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).congr
        fun k ↦ by rw [inv_pow, one_div]
    have hsum : Tendsto (fun k : ℕ ↦ (t : ℝ) + 1 / (2 : ℝ) ^ k) atTop (𝓝 (t : ℝ)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (t : ℝ))).add hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun k ↦ NNReal.coe_le_coe.mpr (hbounds k).1.le) (fun k ↦ (hbounds k).2)
  exact (hrc x t).tendsto.comp hqt_gt

private lemma measurable_integral_of_measurable_lintegral {κ : ℝ → Measure ℝ}
    (hκ : ∀ ⦃g : ℝ → ℝ≥0∞⦄, Measurable g → Measurable (fun x : ℝ ↦ ∫⁻ y, g y ∂(κ x)))
    {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun x : ℝ ↦ ∫ y, f y ∂(κ x)) := by
  have hnorm : Measurable (fun x : ℝ ↦ ∫⁻ y, ENNReal.ofReal |f y| ∂(κ x)) :=
    hκ (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf))
  have hpos : Measurable (fun x : ℝ ↦ (∫⁻ y, ENNReal.ofReal (f y) ∂(κ x)).toReal) :=
    ENNReal.measurable_toReal.comp (hκ (ENNReal.measurable_ofReal.comp hf))
  have hneg : Measurable (fun x : ℝ ↦ (∫⁻ y, ENNReal.ofReal (-f y) ∂(κ x)).toReal) :=
    ENNReal.measurable_toReal.comp (hκ (ENNReal.measurable_ofReal.comp hf.neg))
  let S : Set ℝ := {x : ℝ | ∫⁻ y, ENNReal.ofReal |f y| ∂(κ x) < ⊤}
  have heq : (fun x : ℝ ↦ ∫ y, f y ∂(κ x)) =
      S.indicator (fun x : ℝ ↦ (∫⁻ y, ENNReal.ofReal (f y) ∂(κ x)).toReal -
        (∫⁻ y, ENNReal.ofReal (-f y) ∂(κ x)).toReal) := by
    ext x
    have hfin : Integrable f (κ x) ↔ x ∈ S := by
      rw [Integrable, and_iff_right hf.aestronglyMeasurable, hasFiniteIntegral_iff_norm]
      simp [S, Real.norm_eq_abs]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,
        integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hfin.mpr hx)]
    · rw [indicator_of_notMem hx, integral_undef (mt hfin.mp hx)]
  rw [heq]
  exact (hpos.sub hneg).indicator (measurableSet_lt hnorm measurable_const)

/-- Joint measurability of `{(t, ω) | (t : WithTop ℝ≥0) < τ ω}` for any stopping time `τ`. -/
theorem isStoppingTime_measurableSet_lt_stopping {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) < τ p.2} := by
  have heq : {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) < τ p.2} =
      {p : ℝ≥0 × Ω | τ p.2 = ⊤} ∪
        {p : ℝ≥0 × Ω | τ p.2 ≠ ⊤ ∧ p.1 < (τ p.2).untopA} := by
    ext ⟨s, ω⟩
    cases h : τ ω with
    | top =>
      simp only [mem_ofPred_eq, mem_union, h, WithTop.coe_lt_top, true_or]
    | coe u =>
      have hu : (u : WithTop ℝ≥0).untopA = u := rfl
      simp only [mem_ofPred_eq, mem_union, h, hu, WithTop.coe_lt_coe,
        WithTop.coe_ne_top, ne_eq, not_false_eq_true, true_and, false_or]
  rw [heq]
  exact ((hτ.measurableSpace_le _
    (isStoppingTime_measurableSet_eq_top_measurableSpace hτ)).preimage
    measurable_snd).union (((hτ.measurableSpace_le _
      (isStoppingTime_measurableSet_ne_top hτ)).preimage
      measurable_snd).inter (measurableSet_lt measurable_fst
        (((isStoppingTime_measurable_untopA hτ).mono hτ.measurableSpace_le le_rfl).comp
          measurable_snd)))

/-- Slice measurability of `{s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}` for any stopping time `τ`. -/
theorem isStoppingTime_measurableSet_lt_stopping_slice {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (ω : Ω) :
    MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω} :=
  (isStoppingTime_measurableSet_lt_stopping hτ).preimage (measurable_id.prodMk measurable_const)

/-- **Standard Markov process** (`Definition 2.1`): a real-valued non-terminating time-homogeneous
strong Markov process `(X_t)_{t ≥ 0}` adapted to a right-continuous, universally `{P x}`-complete
filtration `ℱ` with càdlàg, left-quasi-continuous paths, starting `(P x)`-a.s. at `x` and having
Borel-measurable transition probabilities `x ↦ P x (X_t ∈ H)`. -/
def IsStandardMarkovProcess (ℱ : Filtration ℝ≥0 mΩ) (P : ℝ → Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ x : ℝ, IsProbabilityMeasure (P x)) ∧ StronglyAdapted ℱ X ∧ ℱ.IsRightContinuous ∧
  (∀ (t : ℝ≥0) (A : Set Ω),
    (∀ x : ℝ, @NullMeasurableSet Ω (ℱ t) A ((P x).trim (ℱ.le t))) → MeasurableSet[ℱ t] A) ∧
  (∀ x : ℝ, ∀ᵐ ω ∂(P x), X 0 ω = x) ∧ (∀ ω : Ω, IsCadlag (fun t : ℝ≥0 ↦ X t ω)) ∧
  IsLeftQuasiContinuous ℱ P X ∧
  (∀ (t : ℝ≥0) ⦃H : Set ℝ⦄, MeasurableSet H → Measurable (fun x : ℝ ↦ P x (X t ⁻¹' H))) ∧
  ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) (s : ℝ≥0) ⦃H : Set ℝ⦄,
    MeasurableSet H → ∀ (x : ℝ) ⦃A : Set Ω⦄, MeasurableSet[hτ.measurableSpace] A →
    P x (A ∩ {ω | τ ω ≠ ⊤ ∧ X ((τ ω).untopA + s) ω ∈ H}) =
      ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤}, P (stoppedValue X τ ω) (X s ⁻¹' H) ∂(P x)

theorem isStandardMarkovProcess_def (ℱ : Filtration ℝ≥0 mΩ) (P : ℝ → Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) :
    IsStandardMarkovProcess ℱ P X ↔
      (∀ x : ℝ, IsProbabilityMeasure (P x)) ∧ StronglyAdapted ℱ X ∧ ℱ.IsRightContinuous ∧
      (∀ (t : ℝ≥0) (A : Set Ω),
        (∀ x : ℝ, @NullMeasurableSet Ω (ℱ t) A ((P x).trim (ℱ.le t))) → MeasurableSet[ℱ t] A) ∧
      (∀ x : ℝ, ∀ᵐ ω ∂(P x), X 0 ω = x) ∧ (∀ ω : Ω, IsCadlag (fun t : ℝ≥0 ↦ X t ω)) ∧
      IsLeftQuasiContinuous ℱ P X ∧
      (∀ (t : ℝ≥0) ⦃H : Set ℝ⦄, MeasurableSet H → Measurable (fun x : ℝ ↦ P x (X t ⁻¹' H))) ∧
      ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) (s : ℝ≥0) ⦃H : Set ℝ⦄,
        MeasurableSet H → ∀ (x : ℝ) ⦃A : Set Ω⦄, MeasurableSet[hτ.measurableSpace] A →
        P x (A ∩ {ω | τ ω ≠ ⊤ ∧ X ((τ ω).untopA + s) ω ∈ H}) =
          ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤}, P (stoppedValue X τ ω) (X s ⁻¹' H) ∂(P x) := Iff.rfl

@[grind =] theorem isStandardMarkovProcess_iff {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} :
    IsStandardMarkovProcess ℱ P X ↔
      (∀ x : ℝ, IsProbabilityMeasure (P x)) ∧ StronglyAdapted ℱ X ∧ ℱ.IsRightContinuous ∧
      (∀ (t : ℝ≥0) (A : Set Ω),
        (∀ x : ℝ, @NullMeasurableSet Ω (ℱ t) A ((P x).trim (ℱ.le t))) → MeasurableSet[ℱ t] A) ∧
      (∀ x : ℝ, ∀ᵐ ω ∂(P x), X 0 ω = x) ∧ (∀ ω : Ω, IsCadlag (fun t : ℝ≥0 ↦ X t ω)) ∧
      IsLeftQuasiContinuous ℱ P X ∧
      (∀ (t : ℝ≥0) ⦃H : Set ℝ⦄, MeasurableSet H → Measurable (fun x : ℝ ↦ P x (X t ⁻¹' H))) ∧
      ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) (s : ℝ≥0) ⦃H : Set ℝ⦄,
        MeasurableSet H → ∀ (x : ℝ) ⦃A : Set Ω⦄, MeasurableSet[hτ.measurableSpace] A →
        P x (A ∩ {ω | τ ω ≠ ⊤ ∧ X ((τ ω).untopA + s) ω ∈ H}) =
          ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤}, P (stoppedValue X τ ω) (X s ⁻¹' H) ∂(P x) := Iff.rfl

namespace IsStandardMarkovProcess

variable {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {X : ℝ≥0 → Ω → ℝ}

theorem isProbabilityMeasure (hM : IsStandardMarkovProcess ℱ P X) (x : ℝ) :
    IsProbabilityMeasure (P x) := hM.1 x
theorem stronglyAdapted (hM : IsStandardMarkovProcess ℱ P X) : StronglyAdapted ℱ X := hM.2.1
theorem adapted (hM : IsStandardMarkovProcess ℱ P X) : Adapted ℱ X :=
  fun t ↦ (hM.stronglyAdapted t).measurable
theorem measurable_eval (hM : IsStandardMarkovProcess ℱ P X) (t : ℝ≥0) : Measurable (X t) :=
  (hM.adapted t).mono (ℱ.le t) le_rfl
theorem isRightContinuous (hM : IsStandardMarkovProcess ℱ P X) : ℱ.IsRightContinuous := hM.2.2.1
theorem univComplete (hM : IsStandardMarkovProcess ℱ P X) (t : ℝ≥0) (A : Set Ω)
    (hA : ∀ x : ℝ, @NullMeasurableSet Ω (ℱ t) A ((P x).trim (ℱ.le t))) :
    MeasurableSet[ℱ t] A := hM.2.2.2.1 t A hA
theorem init_ae (hM : IsStandardMarkovProcess ℱ P X) (x : ℝ) : ∀ᵐ ω ∂(P x), X 0 ω = x :=
  hM.2.2.2.2.1 x
theorem isCadlag (hM : IsStandardMarkovProcess ℱ P X) (ω : Ω) :
    IsCadlag (fun t : ℝ≥0 ↦ X t ω) := hM.2.2.2.2.2.1 ω
theorem isRightContinuous_path (hM : IsStandardMarkovProcess ℱ P X) (ω : Ω) :
    IsRightContinuous (fun t : ℝ≥0 ↦ X t ω) := (hM.isCadlag ω).isRightContinuous
theorem isStronglyProgressive (hM : IsStandardMarkovProcess ℱ P X) :
    IsStronglyProgressive ℱ X :=
  MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
    hM.stronglyAdapted hM.isRightContinuous_path
theorem isProgressive (hM : IsStandardMarkovProcess ℱ P X) : IsProgressive ℱ X :=
  hM.isStronglyProgressive.isProgressive
theorem measurable_uncurry (hM : IsStandardMarkovProcess ℱ P X) :
    Measurable (Function.uncurry X) :=
  measurable_uncurry_of_isRightContinuous_measurable hM.isRightContinuous_path hM.measurable_eval
theorem isLeftQuasiContinuous (hM : IsStandardMarkovProcess ℱ P X) :
    IsLeftQuasiContinuous ℱ P X := hM.2.2.2.2.2.2.1
theorem measurable_prob (hM : IsStandardMarkovProcess ℱ P X) (t : ℝ≥0) {H : Set ℝ}
    (hH : MeasurableSet H) : Measurable (fun x : ℝ ↦ P x (X t ⁻¹' H)) :=
  hM.2.2.2.2.2.2.2.1 t hH
theorem strongMarkov (hM : IsStandardMarkovProcess ℱ P X) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (s : ℝ≥0) {H : Set ℝ} (hH : MeasurableSet H) (x : ℝ) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    P x (A ∩ {ω | τ ω ≠ ⊤ ∧ X ((τ ω).untopA + s) ω ∈ H}) =
      ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤}, P (stoppedValue X τ ω) (X s ⁻¹' H) ∂(P x) :=
  hM.2.2.2.2.2.2.2.2 τ hτ s hH x hA
theorem measurable_stoppedValue (hM : IsStandardMarkovProcess ℱ P X) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) : Measurable[hτ.measurableSpace] (stoppedValue X τ) :=
  hM.isLeftQuasiContinuous.measurable_stoppedValue hτ

/-- **Borel début bridge**: for any standard Markov process `X`, any Borel set `B ⊆ ℝ`, and any
starting time `a : ℝ≥0`, `hittingAfter X B a` is an `ℱ`-stopping time. -/
theorem isStoppingTime_hittingAfter (hM : IsStandardMarkovProcess ℱ P X) {B : Set ℝ}
    (hB : MeasurableSet B) (a : ℝ≥0) : IsStoppingTime ℱ (hittingAfter X B a) := by
  have := hM.isProbabilityMeasure
  have := hM.isRightContinuous
  exact hM.adapted.isStoppingTime_hittingAfter_of_measurableSet_family
    hM.univComplete hM.isRightContinuous_path hB a

theorem measurable_lintegral_eval (hM : IsStandardMarkovProcess ℱ P X) (t : ℝ≥0)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun x : ℝ ↦ ∫⁻ ω, g (X t ω) ∂(P x)) := by
  have heq (x : ℝ) : (∫⁻ ω, g (X t ω) ∂(P x)) =
      ⨆ n : ℕ, ∑ r ∈ (SimpleFunc.eapprox g n).range,
        r * P x (X t ⁻¹' ((SimpleFunc.eapprox g n) ⁻¹' {r})) := by
    rw [← lintegral_map hg (hM.measurable_eval t), lintegral_eq_iSup_eapprox_lintegral hg]
    congr 1; ext n; rw [SimpleFunc.lintegral]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Measure.map_apply (hM.measurable_eval t)
      ((SimpleFunc.eapprox g n).measurableSet_preimage _)]
  simp_rw [heq]
  refine Measurable.iSup fun n ↦ Finset.measurable_fun_sum _ fun r _ ↦ ?_
  exact Measurable.const_mul
    (hM.measurable_prob t ((SimpleFunc.eapprox g n).measurableSet_preimage _)) r

theorem measurable_integral_eval (hM : IsStandardMarkovProcess ℱ P X) (t : ℝ≥0)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun x : ℝ ↦ ∫ ω, f (X t ω) ∂(P x)) := by
  have hmap (x : ℝ) : ∫ ω, f (X t ω) ∂(P x) = ∫ y, f y ∂(Measure.map (X t) (P x)) :=
    (integral_map (hM.measurable_eval t).aemeasurable hf.aestronglyMeasurable).symm
  simp_rw [hmap]
  refine measurable_integral_of_measurable_lintegral (fun g hg ↦ ?_) hf
  simp_rw [lintegral_map hg (hM.measurable_eval t)]
  exact hM.measurable_lintegral_eval t hg

theorem measurable_postShift (hM : IsStandardMarkovProcess ℱ P X) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (s : ℝ≥0) :
    Measurable (fun ω ↦ X ((τ ω).untopA + s) ω) :=
  hM.measurable_uncurry.comp
    ((((isStoppingTime_measurable_untopA hτ).mono hτ.measurableSpace_le le_rfl).add_const s).prodMk
      measurable_id)

private lemma setLIntegral_postShift_eq (hM : IsStandardMarkovProcess ℱ P X)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (s : ℝ≥0) (x : ℝ) :
    ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤}, g (X ((τ ω).untopA + s) ω) ∂(P x) =
      ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤}, (∫⁻ ω', g (X s ω') ∂(P (stoppedValue X τ ω))) ∂(P x) := by
  have hpost : Measurable (fun ω ↦ X ((τ ω).untopA + s) ω) := hM.measurable_postShift hτ s
  have hstop_m : Measurable (stoppedValue X τ) :=
    (hM.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
  rw [← lintegral_map hg hpost, lintegral_eq_iSup_eapprox_lintegral hg]
  have hrhs_sup : ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤},
      (∫⁻ ω', g (X s ω') ∂(P (stoppedValue X τ ω))) ∂(P x) =
      ⨆ n : ℕ, ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤},
        (SimpleFunc.eapprox g n).lintegral (Measure.map (X s) (P (stoppedValue X τ ω))) ∂(P x) := by
    have hin (ω : Ω) : (∫⁻ ω', g (X s ω') ∂(P (stoppedValue X τ ω))) =
        ⨆ n : ℕ, (SimpleFunc.eapprox g n).lintegral
          (Measure.map (X s) (P (stoppedValue X τ ω))) := by
      rw [← lintegral_map hg (hM.measurable_eval s), lintegral_eq_iSup_eapprox_lintegral hg]
    simp_rw [hin]
    refine lintegral_iSup (fun n ↦ ?_) (fun m n hmn ω ↦
      SimpleFunc.lintegral_mono (SimpleFunc.monotone_eapprox g hmn) le_rfl)
    simp only [SimpleFunc.lintegral]
    refine Finset.measurable_fun_sum _ fun r _ ↦ ?_
    have hm_r : Measurable (fun ω ↦
        (Measure.map (X s) (P (stoppedValue X τ ω))) ((SimpleFunc.eapprox g n) ⁻¹' {r})) := by
      simp_rw [Measure.map_apply (hM.measurable_eval s)
        ((SimpleFunc.eapprox g n).measurableSet_preimage _)]
      exact (hM.measurable_prob s ((SimpleFunc.eapprox g n).measurableSet_preimage _)).comp hstop_m
    exact hm_r.const_mul r
  rw [hrhs_sup]; refine iSup_congr fun n ↦ ?_
  let φ := SimpleFunc.eapprox g n
  simp only [SimpleFunc.lintegral]
  have hrhs_sum : ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤},
      (∑ r ∈ φ.range, r * (Measure.map (X s) (P (stoppedValue X τ ω))) (φ ⁻¹' {r})) ∂(P x) =
      ∑ r ∈ φ.range, r * ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤},
        P (stoppedValue X τ ω) (X s ⁻¹' (φ ⁻¹' {r})) ∂(P x) := by
    have hmap (ω : Ω) (r : ℝ≥0∞) :
        (Measure.map (X s) (P (stoppedValue X τ ω))) (φ ⁻¹' {r}) =
          P (stoppedValue X τ ω) (X s ⁻¹' (φ ⁻¹' {r})) :=
      Measure.map_apply (hM.measurable_eval s) (φ.measurableSet_preimage _)
    simp_rw [hmap]
    rw [lintegral_finsetSum φ.range
      (f := fun r ω ↦ r * P (stoppedValue X τ ω) (X s ⁻¹' (φ ⁻¹' {r})))
      (fun r _ ↦ ((hM.measurable_prob s (φ.measurableSet_preimage _)).comp hstop_m).const_mul r)]
    exact Finset.sum_congr rfl fun r _ ↦
      lintegral_const_mul r ((hM.measurable_prob s (φ.measurableSet_preimage _)).comp hstop_m)
  rw [hrhs_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1
  rw [Measure.map_apply hpost (φ.measurableSet_preimage _),
    Measure.restrict_apply (hpost (φ.measurableSet_preimage _)),
    ← hM.strongMarkov hτ s (φ.measurableSet_preimage _) x hA]
  congr 1; ext ω; simp [and_assoc, and_comm]

private lemma lintegral_mul_eq_of_forall_measurableSet_eq {α : Type*} {m₁ m₀ : MeasurableSpace α}
    (hm : m₁ ≤ m₀) (μ : @Measure α m₀) {F G : α → ℝ≥0∞}
    (hF : Measurable[m₀] F) (hG : Measurable[m₀] G)
    (heq : ∀ A : Set α, MeasurableSet[m₁] A → ∫⁻ ω in A, F ω ∂μ = ∫⁻ ω in A, G ω ∂μ)
    {Z : α → ℝ≥0∞} (hZ : Measurable[m₁] Z) :
    ∫⁻ ω, Z ω * F ω ∂μ = ∫⁻ ω, Z ω * G ω ∂μ := by
  let : MeasurableSpace α := m₀
  have hsf (ψ : @SimpleFunc α m₁ ℝ≥0∞) :
      ∫⁻ ω, ψ ω * F ω ∂μ = ∫⁻ ω, ψ ω * G ω ∂μ := by
    induction ψ using SimpleFunc.induction with
    | @const c A hA =>
      have hAm : MeasurableSet A := hm A hA
      have hL : (fun ω ↦ (@SimpleFunc.piecewise α ℝ≥0∞ m₁ A hA
          (@SimpleFunc.const α ℝ≥0∞ m₁ c) (@SimpleFunc.const α ℝ≥0∞ m₁ 0)) ω * F ω) =
          A.indicator (fun ω ↦ c * F ω) := by
        ext ω; by_cases hω : ω ∈ A <;> simp [SimpleFunc.piecewise_apply, hω]
      have hR : (fun ω ↦ (@SimpleFunc.piecewise α ℝ≥0∞ m₁ A hA
          (@SimpleFunc.const α ℝ≥0∞ m₁ c) (@SimpleFunc.const α ℝ≥0∞ m₁ 0)) ω * G ω) =
          A.indicator (fun ω ↦ c * G ω) := by
        ext ω; by_cases hω : ω ∈ A <;> simp [SimpleFunc.piecewise_apply, hω]
      rw [hL, hR, lintegral_indicator hAm, lintegral_indicator hAm,
        lintegral_const_mul c hF, lintegral_const_mul c hG, heq A hA]
    | @add ψ₁ ψ₂ _ ih₁ ih₂ =>
      have hψ₁ : Measurable (fun ω ↦ ψ₁ ω) :=
        (@SimpleFunc.measurable α ℝ≥0∞ m₁ _ ψ₁).mono hm le_rfl
      have hψ₁' : Measurable (fun ω ↦ ψ₁ ω * F ω) := hψ₁.mul hF
      have hψ₁'' : Measurable (fun ω ↦ ψ₁ ω * G ω) := hψ₁.mul hG
      have haddL : (fun ω ↦ (ψ₁ + ψ₂) ω * F ω) = fun ω ↦ ψ₁ ω * F ω + ψ₂ ω * F ω := by
        ext ω; simp [add_mul]
      have haddR : (fun ω ↦ (ψ₁ + ψ₂) ω * G ω) = fun ω ↦ ψ₁ ω * G ω + ψ₂ ω * G ω := by
        ext ω; simp [add_mul]
      rw [haddL, haddR, lintegral_add_left hψ₁', lintegral_add_left hψ₁'', ih₁, ih₂]
  have hZ_sup (ω : α) : Z ω = ⨆ n : ℕ, (@SimpleFunc.eapprox α m₁ Z n) ω :=
    (@SimpleFunc.iSup_eapprox_apply α m₁ Z hZ ω).symm
  have hsup (H : α → ℝ≥0∞) (hH : Measurable H) :
      ∫⁻ ω, Z ω * H ω ∂μ = ⨆ n : ℕ, ∫⁻ ω, (@SimpleFunc.eapprox α m₁ Z n) ω * H ω ∂μ := by
    have hpt (ω : α) : Z ω * H ω = ⨆ n : ℕ, (@SimpleFunc.eapprox α m₁ Z n) ω * H ω := by
      rw [hZ_sup ω, ENNReal.iSup_mul]
    simp_rw [hpt]
    refine lintegral_iSup
      (fun n ↦ ((@SimpleFunc.measurable α ℝ≥0∞ m₁ _
        (@SimpleFunc.eapprox α m₁ Z n)).mono hm le_rfl).mul hH)
      fun j k hjk ω ↦ ?_
    have hle : (@SimpleFunc.eapprox α m₁ Z j) ω ≤ (@SimpleFunc.eapprox α m₁ Z k) ω :=
      @SimpleFunc.monotone_eapprox α m₁ Z j k hjk ω
    gcongr
  rw [hsup F hF, hsup G hG]
  exact iSup_congr fun n ↦ hsf (@SimpleFunc.eapprox α m₁ Z n)

/-- **Strong Markov post-shift `lintegral` disintegration (evaluation form)**. -/
theorem lintegral_mul_postShift_eval (hM : IsStandardMarkovProcess ℱ P X) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) {Z : Ω → ℝ≥0∞} (hZ : Measurable[hτ.measurableSpace] Z)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (s : ℝ≥0) (x : ℝ) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, Z ω * g (X ((τ ω).untopA + s) ω) ∂(P x) =
      ∫⁻ ω in {ω | τ ω ≠ ⊤},
        Z ω * (∫⁻ ω', g (X s ω') ∂(P (stoppedValue X τ ω))) ∂(P x) := by
  have hpost : Measurable (fun ω ↦ g (X ((τ ω).untopA + s) ω)) :=
    hg.comp (hM.measurable_postShift hτ s)
  have hstop_m : Measurable (stoppedValue X τ) :=
    (hM.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
  have hrhs_m : Measurable (fun ω ↦ ∫⁻ ω', g (X s ω') ∂(P (stoppedValue X τ ω))) :=
    (hM.measurable_lintegral_eval s hg).comp hstop_m
  refine lintegral_mul_eq_of_forall_measurableSet_eq hτ.measurableSpace_le
    ((P x).restrict {ω | τ ω ≠ ⊤}) hpost hrhs_m (fun A hA ↦ ?_) hZ
  rw [Measure.restrict_restrict (hτ.measurableSpace_le A hA),
    hM.setLIntegral_postShift_eq hτ hA hg s x]

/-- **Strong Markov post-shift `lintegral` disintegration (pushforward law form)**. -/
theorem lintegral_mul_postShift (hM : IsStandardMarkovProcess ℱ P X) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) {Z : Ω → ℝ≥0∞} (hZ : Measurable[hτ.measurableSpace] Z)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (s : ℝ≥0) (x : ℝ) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, Z ω * g (X ((τ ω).untopA + s) ω) ∂(P x) =
      ∫⁻ ω in {ω | τ ω ≠ ⊤},
        Z ω * (∫⁻ y, g y ∂(Measure.map (X s) (P (stoppedValue X τ ω)))) ∂(P x) := by
  rw [hM.lintegral_mul_postShift_eval hτ hZ hg s x]
  refine setLIntegral_congr_fun (hτ.measurableSpace_le _ (isStoppingTime_measurableSet_ne_top hτ))
    fun ω _ ↦ ?_
  rw [lintegral_map hg (hM.measurable_eval s)]

end IsStandardMarkovProcess

end StandardMarkovProcess

/-! ### 3. The α-Green measure, resolvent operator, and Fubini identity -/

section GreenMeasureAndResolvent

/-- Discounted half-line Lebesgue measure `e^{-α t} dt` on `ℝ≥0`. -/
noncomputable def discountTimeMeasure (α : ℝ) : Measure ℝ≥0 :=
  TauCeti.nnvolume.withDensity (fun t : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-α * (t : ℝ))))

theorem discountTimeMeasure_def (α : ℝ) :
    discountTimeMeasure α =
      TauCeti.nnvolume.withDensity (fun t : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-α * (t : ℝ)))) := by
  rw [discountTimeMeasure]

private lemma measurable_exp_neg_mul_nnreal (α : ℝ) :
    Measurable (fun t : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-α * (t : ℝ)))) :=
  ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp ((continuous_const (y := -α)).mul NNReal.continuous_coe)).measurable

instance instSigmaFiniteDiscountTimeMeasure (α : ℝ) : SigmaFinite (discountTimeMeasure α) := by
  refine ⟨⟨{
    set := fun n : ℕ ↦ Iic (n : ℝ≥0)
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [discountTimeMeasure, withDensity_apply _ measurableSet_Iic]
      let C : ℝ := max 1 (Real.exp (-α * (n : ℝ)))
      calc
        ∫⁻ t in Iic (n : ℝ≥0), ENNReal.ofReal (Real.exp (-α * (t : ℝ))) ∂TauCeti.nnvolume
          ≤ ∫⁻ _ in Iic (n : ℝ≥0), ENNReal.ofReal C ∂TauCeti.nnvolume := by
            refine setLIntegral_mono measurable_const fun t (ht : t ≤ (n : ℝ≥0)) ↦ ?_
            refine ENNReal.ofReal_le_ofReal ?_
            have ht_real : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht
            by_cases hα : 0 ≤ α
            · exact (Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])).trans (le_max_left _ _)
            · exact (Real.exp_le_exp.mpr (by nlinarith [t.coe_nonneg])).trans (le_max_right _ _)
        _ = ENNReal.ofReal C * TauCeti.nnvolume (Iic (n : ℝ≥0)) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ < ⊤ := by
            rw [TauCeti.nnvolume_Iic]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top
    spanning := by
      ext t; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]; exact exists_nat_ge t }⟩⟩

/-- Total mass `∫_0^∞ e^{-α t} dt = 1 / α` for `α > 0`. -/
theorem discountTimeMeasure_univ {α : ℝ} (hα : 0 < α) :
    discountTimeMeasure α univ = ENNReal.ofReal (1 / α) := by
  have hprob : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  have h1 : expMeasure α univ = 1 := measure_univ
  rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hexp_m : Measurable (fun r : ℝ ↦ ENNReal.ofReal (Real.exp (-α * r))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp ((continuous_const (y := -α)).mul continuous_id)).measurable
  have hpdf : ∫⁻ r in Ioi (0 : ℝ), exponentialPDF α r ∂volume =
      ENNReal.ofReal α * ∫⁻ r in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-α * r)) ∂volume := by
    rw [setLIntegral_congr Ioi_ae_eq_Ici]
    have hcongr : ∀ r ∈ Ici (0 : ℝ),
        exponentialPDF α r = ENNReal.ofReal α * ENNReal.ofReal (Real.exp (-α * r)) := by
      intro r (hr : 0 ≤ r)
      rw [exponentialPDF_eq, ite_eq_left hr, ← ENNReal.ofReal_mul hα.le, neg_mul]
    rw [setLIntegral_congr_fun measurableSet_Ici hcongr, lintegral_const_mul _ hexp_m]
  have hpull : ∫⁻ r in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-α * r)) ∂volume =
      discountTimeMeasure α univ := by
    rw [discountTimeMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← TauCeti.map_coe_nnvolume]
    exact lintegral_map hexp_m NNReal.continuous_coe.measurable
  rw [hpdf, hpull] at h1
  calc
    discountTimeMeasure α univ
      = (ENNReal.ofReal (1 / α) * ENNReal.ofReal α) * discountTimeMeasure α univ := by
          rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hα.ne',
            ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (1 / α) * (ENNReal.ofReal α * discountTimeMeasure α univ) := mul_assoc _ _ _
    _ = ENNReal.ofReal (1 / α) := by rw [h1, mul_one]

/-- **α-Green measure** `G_α(x, ·)` pushed forward from `(e^{-α t} dt) ⊗ P_x` along `X`. -/
noncomputable def greenMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : ℝ → Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (α : ℝ) (x : ℝ) : Measure ℝ :=
  Measure.map (Function.uncurry X) ((discountTimeMeasure α).prod (P x))

theorem greenMeasure_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : ℝ → Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (α : ℝ) (x : ℝ) :
    greenMeasure P X α x =
      Measure.map (Function.uncurry X) ((discountTimeMeasure α).prod (P x)) := by
  rw [greenMeasure]

/-- **α-resolvent operator** `R_α f(x) = ∫_0^∞ e^{-α t} E_x[f(X_t)] dt` (`Eq. (5)`). -/
noncomputable def resolvent {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : ℝ → Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ≥0, Real.exp (-α * (t : ℝ)) * (∫ ω, f (X t ω) ∂(P x)) ∂TauCeti.nnvolume

theorem resolvent_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : ℝ → Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    resolvent P X α f x =
      ∫ t : ℝ≥0, Real.exp (-α * (t : ℝ)) * (∫ ω, f (X t ω) ∂(P x)) ∂TauCeti.nnvolume := by
  rw [resolvent]

namespace IsStandardMarkovProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : ℝ → Measure Ω} {X : ℝ≥0 → Ω → ℝ}

theorem greenMeasure_apply (hM : IsStandardMarkovProcess ℱ P X) (α : ℝ) (x : ℝ) {H : Set ℝ}
    (hH : MeasurableSet H) :
    greenMeasure P X α x H =
      ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (t : ℝ))) * P x (X t ⁻¹' H) ∂TauCeti.nnvolume := by
  have := hM.isProbabilityMeasure x
  rw [greenMeasure, Measure.map_apply hM.measurable_uncurry hH,
    Measure.prod_apply (hM.measurable_uncurry hH), discountTimeMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_exp_neg_mul_nnreal α)
      (measurable_measure_prodMk_left (hM.measurable_uncurry hH))]
  rfl

theorem lintegral_greenMeasure (hM : IsStandardMarkovProcess ℱ P X) (α : ℝ) (x : ℝ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(greenMeasure P X α x) =
      ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (t : ℝ))) *
        (∫⁻ ω, g (X t ω) ∂(P x)) ∂TauCeti.nnvolume := by
  have := hM.isProbabilityMeasure x
  rw [greenMeasure, lintegral_map hg hM.measurable_uncurry,
    lintegral_prod (fun p ↦ g (Function.uncurry X p)) (hg.comp hM.measurable_uncurry).aemeasurable,
    discountTimeMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_exp_neg_mul_nnreal α)
      (Measurable.lintegral_prod_right' (f := fun p : ℝ≥0 × Ω ↦ g (Function.uncurry X p))
        (hg.comp hM.measurable_uncurry))]
  rfl

theorem greenMeasure_univ (hM : IsStandardMarkovProcess ℱ P X) {α : ℝ} (hα : 0 < α) (x : ℝ) :
    greenMeasure P X α x univ = ENNReal.ofReal (1 / α) := by
  have := hM.isProbabilityMeasure x
  rw [hM.greenMeasure_apply α x MeasurableSet.univ]
  simp only [preimage_univ, measure_univ, mul_one]
  rw [← discountTimeMeasure_univ hα, discountTimeMeasure,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

theorem isFiniteMeasure_greenMeasure (hM : IsStandardMarkovProcess ℱ P X) {α : ℝ} (hα : 0 < α)
    (x : ℝ) : IsFiniteMeasure (greenMeasure P X α x) :=
  ⟨by rw [hM.greenMeasure_univ hα x]; exact ENNReal.ofReal_lt_top⟩

/-- Joint measurability of the transition law `(t, x) ↦ Measure.map (X t) (P x)`. -/
theorem measurable_transition_kernel (hM : IsStandardMarkovProcess ℱ P X) :
    Measurable (fun q : ℝ≥0 × ℝ ↦ Measure.map (X q.1) (P q.2)) := by
  have hprob_q : ∀ q : ℝ≥0 × ℝ, IsProbabilityMeasure (Measure.map (X q.1) (P q.2)) := fun q ↦
    have := hM.isProbabilityMeasure q.2
    (Measure.isProbabilityMeasure_map_iff (hM.measurable_eval q.1).aemeasurable).mpr inferInstance
  have hcb_q {u : ℝ → ℝ} (hu_cont : Continuous u) (hu_nn : ∀ y, 0 ≤ u y)
      {C : ℝ} (hu_bdd : ∀ y, u y ≤ C) :
      Measurable (fun q : ℝ≥0 × ℝ ↦
        ∫⁻ y, ENNReal.ofReal (u y) ∂(Measure.map (X q.1) (P q.2))) := by
    let φ : ℝ≥0 → ℝ → ℝ := fun t y ↦ ∫ ω', u (X t ω') ∂(P y)
    have hφ_rc (y : ℝ) : IsRightContinuous (fun t : ℝ≥0 ↦ φ t y) := by
      have := hM.isProbabilityMeasure y
      intro t
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
        (Eventually.of_forall fun s ↦
          (hu_cont.measurable.comp (hM.measurable_eval s)).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg (hu_nn _)]; exact hu_bdd _)
        (integrable_const C)
        (ae_of_all _ fun ω' ↦ (hu_cont.tendsto _).comp (hM.isRightContinuous_path ω' t))
    have hφ_m : Measurable (Function.uncurry φ) :=
      measurable_uncurry_of_isRightContinuous_measurable hφ_rc
        (fun t ↦ hM.measurable_integral_eval t hu_cont.measurable)
    have heq (q : ℝ≥0 × ℝ) :
        (∫⁻ y, ENNReal.ofReal (u y) ∂(Measure.map (X q.1) (P q.2))) =
          ENNReal.ofReal (φ q.1 q.2) := by
      have := hM.isProbabilityMeasure q.2
      have hmap_u : (∫⁻ y, ENNReal.ofReal (u y) ∂(Measure.map (X q.1) (P q.2))) =
          ∫⁻ ω', ENNReal.ofReal (u (X q.1 ω')) ∂(P q.2) :=
        lintegral_map (ENNReal.measurable_ofReal.comp hu_cont.measurable) (hM.measurable_eval q.1)
      have hint_u : Integrable (fun ω' ↦ u (X q.1 ω')) (P q.2) :=
        Integrable.of_bound
          (hu_cont.measurable.comp (hM.measurable_eval q.1)).aestronglyMeasurable C
          (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg (hu_nn _)]; exact hu_bdd _)
      rw [hmap_u]
      exact (ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ fun _ ↦ hu_nn _)).symm
    simp_rw [heq]; exact ENNReal.measurable_ofReal.comp hφ_m
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure BorelSpace.measurable_eq
    isPiSystem_isOpen fun U hU ↦ ?_
  by_cases hU_univ : U = univ
  · subst hU_univ; simp only [measure_univ]; exact measurable_const
  · let gn : ℕ → ℝ → ℝ := fun n y ↦ min 1 ((n : ℝ) * Metric.infDist y Uᶜ)
    have hgn_cont (n : ℕ) : Continuous (gn n) :=
      continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))
    have hgn_nn (n : ℕ) (y : ℝ) : 0 ≤ gn n y :=
      le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg)
    have hgn_bdd (n : ℕ) (y : ℝ) : gn n y ≤ 1 := min_le_left _ _
    have hgn_mono : Monotone gn := fun m n hmn y ↦
      min_le_min_left 1 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) Metric.infDist_nonneg)
    have hne_compl : Uᶜ.Nonempty := nonempty_compl.mpr hU_univ
    have hpt (y : ℝ) : (⨆ n : ℕ, ENNReal.ofReal (gn n y)) = U.indicator 1 y := by
      by_cases hy : y ∈ U
      · rw [indicator_of_mem hy, Pi.one_apply]
        have hd_pos : 0 < Metric.infDist y Uᶜ :=
          (hU.isClosed_compl.notMem_iff_infDist_pos hne_compl).mp (not_notMem.mpr hy)
        refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_one.mpr (hgn_bdd n y)) ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist y Uᶜ)
        have hval : gn N y = 1 := min_eq_left ((div_lt_iff₀ hd_pos).mp hN).le
        exact le_iSup_of_le N (by simp [hval])
      · rw [indicator_of_notMem hy]
        have hd0 : Metric.infDist y Uᶜ = 0 := Metric.infDist_zero_of_mem (hy : y ∈ Uᶜ)
        simp [gn, hd0]
    have heq (q : ℝ≥0 × ℝ) : (Measure.map (X q.1) (P q.2)) U =
        ⨆ n : ℕ, ∫⁻ y, ENNReal.ofReal (gn n y) ∂(Measure.map (X q.1) (P q.2)) := by
      rw [← lintegral_indicator_one hU.measurableSet]
      simp_rw [← hpt]
      exact lintegral_iSup (fun n ↦ ENNReal.measurable_ofReal.comp (hgn_cont n).measurable)
        (fun m n hmn y ↦ ENNReal.ofReal_le_ofReal (hgn_mono hmn y))
    simp_rw [heq]
    exact Measurable.iSup fun n ↦ hcb_q (hgn_cont n) (hgn_nn n) (hgn_bdd n)

theorem measurable_greenMeasure (hM : IsStandardMarkovProcess ℱ P X) {α : ℝ} (hα : 0 < α) :
    Measurable (greenMeasure P X α) := by
  have hfin : ∀ x : ℝ, IsFiniteMeasure (greenMeasure P X α x) := hM.isFiniteMeasure_greenMeasure hα
  have hjoint_m (U : Set ℝ) (hU : MeasurableSet U) :
      Measurable (fun q : ℝ≥0 × ℝ ↦
        ENNReal.ofReal (Real.exp (-α * (q.1 : ℝ))) * P q.2 (X q.1 ⁻¹' U)) := by
    have hp : Measurable (fun q : ℝ≥0 × ℝ ↦ (Measure.map (X q.1) (P q.2)) U) :=
      (Measure.measurable_coe hU).comp hM.measurable_transition_kernel
    have hp' : Measurable (fun q : ℝ≥0 × ℝ ↦ P q.2 (X q.1 ⁻¹' U)) := by
      have heq : (fun q : ℝ≥0 × ℝ ↦ P q.2 (X q.1 ⁻¹' U)) =
          fun q : ℝ≥0 × ℝ ↦ (Measure.map (X q.1) (P q.2)) U :=
        funext fun q ↦ (Measure.map_apply (hM.measurable_eval q.1) hU).symm
      rw [heq]; exact hp
    exact ((measurable_exp_neg_mul_nnreal α).comp measurable_fst).mul hp'
  refine Measurable.measure_of_isPiSystem BorelSpace.measurable_eq isPiSystem_isOpen
    (fun U hU ↦ ?_) (by simp_rw [hM.greenMeasure_univ hα]; exact measurable_const)
  have heq (x : ℝ) : greenMeasure P X α x U =
      ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (t : ℝ))) * P x (X t ⁻¹' U) ∂TauCeti.nnvolume :=
    hM.greenMeasure_apply α x hU.measurableSet
  simp_rw [heq]
  exact (hjoint_m U hU.measurableSet).lintegral_prod_left'

theorem measurable_greenMeasure_apply (hM : IsStandardMarkovProcess ℱ P X) {α : ℝ} (hα : 0 < α)
    {H : Set ℝ} (hH : MeasurableSet H) :
    Measurable (fun x : ℝ ↦ greenMeasure P X α x H) :=
  (Measure.measurable_coe hH).comp (hM.measurable_greenMeasure hα)

theorem measurable_lintegral_greenMeasure (hM : IsStandardMarkovProcess ℱ P X) {α : ℝ}
    (hα : 0 < α) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun x : ℝ ↦ ∫⁻ y, g y ∂(greenMeasure P X α x)) :=
  (Measure.measurable_lintegral hg).comp (hM.measurable_greenMeasure hα)

theorem measurable_integral_greenMeasure (hM : IsStandardMarkovProcess ℱ P X) {α : ℝ}
    (hα : 0 < α) {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable (fun x : ℝ ↦ ∫ y, h y ∂(greenMeasure P X α x)) :=
  measurable_integral_of_measurable_lintegral
    (fun _ hg ↦ hM.measurable_lintegral_greenMeasure hα hg) hh

theorem integrable_greenMeasure_iff (hM : IsStandardMarkovProcess ℱ P X) (α : ℝ) (x : ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable f (greenMeasure P X α x) ↔
      ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (t : ℝ))) *
        (∫⁻ ω, ENNReal.ofReal |f (X t ω)| ∂(P x)) ∂TauCeti.nnvolume < ⊤ := by
  rw [Integrable, and_iff_right hf.aestronglyMeasurable, hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_eq_abs]
  rw [hM.lintegral_greenMeasure α x (g := fun y ↦ ENNReal.ofReal |f y|)
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf))]

/-- **Fubini resolvent–Green measure identity (`Eq. (6)`)**: for any Borel function
`f : ℝ → ℝ` integrable against `greenMeasure P X α x`, `resolvent P X α f x` coincides with
`∫ y, f y ∂(greenMeasure P X α x)`. -/
theorem resolvent_eq_integral_greenMeasure (hM : IsStandardMarkovProcess ℱ P X) (α : ℝ) (x : ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f (greenMeasure P X α x)) :
    resolvent P X α f x = ∫ y, f y ∂(greenMeasure P X α x) := by
  have := hM.isProbabilityMeasure x
  have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦ f (Function.uncurry X p))
      ((discountTimeMeasure α).prod (P x)) :=
    (integrable_map_measure hf.aestronglyMeasurable hM.measurable_uncurry.aemeasurable).mp hint
  rw [greenMeasure, integral_map hM.measurable_uncurry.aemeasurable hf.aestronglyMeasurable,
    integral_prod (fun p : ℝ≥0 × Ω ↦ f (Function.uncurry X p)) hprod_int, discountTimeMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_exp_neg_mul_nnreal α)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [resolvent_def, smul_eq_mul, Function.uncurry_apply_pair]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- `discountTimeMeasure α`-weighted time integrability induced by `greenMeasure P X α x`-
integrability of a Borel function `f : ℝ → ℝ`. -/
theorem integrable_time_integral_of_integrable_greenMeasure (hM : IsStandardMarkovProcess ℱ P X)
    (α : ℝ) (x : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f (greenMeasure P X α x)) :
    Integrable (fun s : ℝ≥0 ↦ Real.exp (-α * (s : ℝ)) * ∫ ω, f (X s ω) ∂(P x))
      TauCeti.nnvolume := by
  have := hM.isProbabilityMeasure x
  have hprod : Integrable (fun p : ℝ≥0 × Ω ↦ f (Function.uncurry X p))
      ((discountTimeMeasure α).prod (P x)) :=
    (integrable_map_measure hf.aestronglyMeasurable hM.measurable_uncurry.aemeasurable).mp hint
  have hd := hprod.integral_prod_left
  rw [discountTimeMeasure_def, integrable_withDensity_iff (measurable_exp_neg_mul_nnreal α)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hd
  refine hd.congr (ae_of_all _ fun s ↦ ?_)
  simp only [Function.uncurry_apply_pair, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact mul_comm _ _

end IsStandardMarkovProcess

end GreenMeasureAndResolvent

end Papers.arxiv_2411_08796
