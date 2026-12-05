module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipayan Banerjee, Alan Erera, Alejandro
   Toriello, "On Linear Threshold Policies for Continuous-Time Dynamic Yield Management",
   arXiv:2403.11443, https://arxiv.org/abs/2403.11443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2403_11443.SamplePath

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Continuous-Time Excursion Root, Crossing Durations, and Pathwise Regularity

This module formalizes Hodge's transcendental excursion root and rate parameter together with the
continuous-time excursion duration random variables above and below the `β`-line, their pathwise
overshoot and zero-overshoot characterizations, and their almost-sure measurability in Banerjee,
Erera, and Toriello (`arXiv:2403.11443`, Sections 2.2 and 2.5):

- **Hodge's excursion root and rate**: existence and uniqueness of the root `ν ∈ (0, 1)` of
  `ν * exp(-ν) = ((lam₁ + lam₂) / β) * exp(-(lam₁ + lam₂) / β)` (`existsUnique_excursionRoot`,
  `excursionRoot`) and the excursion rate `κ = lam₁ + lam₂ - β * ν` (`excursionRate`).
- **Excursion durations and pathwise characterizations**: first crossing time above the `β`-line
  (`excursionAboveTime`, `coe_lt_excursionAboveTime_iff`, `excursionAboveTime_overshoot_mem_Ioo`),
  recovery duration below the `β`-line (`excursionBelowTimeFrom`, `excursionBelowTimeFrom_spec`,
  `excursionBelowTime`), and almost-sure measurability on `canonicalTwoClassMeasure`
  (`aemeasurable_excursionAboveTime`, `aemeasurable_excursionBelowTimeFrom`,
  `aemeasurable_excursionBelowTime`).

## Main declarations

- `Papers.«arxiv-2403.11443».existsUnique_excursionRoot`,
  `Papers.«arxiv-2403.11443».excursionRoot`, `Papers.«arxiv-2403.11443».excursionRate`.
- `Papers.«arxiv-2403.11443».excursionAboveTime`,
  `Papers.«arxiv-2403.11443».excursionBelowTimeFrom`,
  `Papers.«arxiv-2403.11443».excursionBelowTime`.
- `Papers.«arxiv-2403.11443».coe_lt_excursionAboveTime_iff`,
  `Papers.«arxiv-2403.11443».excursionAboveTime_overshoot_mem_Ioo`,
  `Papers.«arxiv-2403.11443».excursionBelowTimeFrom_spec`,
  `Papers.«arxiv-2403.11443».aemeasurable_excursionAboveTime`,
  `Papers.«arxiv-2403.11443».aemeasurable_excursionBelowTimeFrom`,
  `Papers.«arxiv-2403.11443».aemeasurable_excursionBelowTime`.

## Source correspondence

- `_main.tex`:
  - Section 2.2 (`_main.tex` lines 251–265, 307–310): `excursionAboveTime`,
    `excursionBelowTimeFrom`, `excursionBelowTime`.
  - Section 2.5, Theorem of Hodge (2008), p. 69 (`_main.tex` lines 432–435):
    `existsUnique_excursionRoot`, `excursionRoot`, `excursionRate`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2403_11443

/-! ### 1. Hodge's Excursion Root and Excursion Rate -/

private theorem hasDerivAt_mul_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t)) ((1 - x) * Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_neg x).exp
  convert h1.mul h2 using 1
  ring

private theorem strictMonoOn_mul_exp_neg :
    StrictMonoOn (fun t : ℝ ↦ t * Real.exp (-t)) (Set.Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
    (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_mul_exp_neg x).deriv]
  exact mul_pos (sub_pos.mpr hx.2) (Real.exp_pos _)

/-- Existence and uniqueness of Hodge's excursion root `ν ∈ (0, 1)` solving
`ν * exp(-ν) = ((lam₁ + lam₂) / β) * exp(-(lam₁ + lam₂) / β)` when `0 ≤ lam₁ < β < lam₁ + lam₂`.
-/
theorem existsUnique_excursionRoot {lam₁ lam₂ β : ℝ}
    (h0 : 0 ≤ lam₁) (h1 : lam₁ < β) (h2 : β < lam₁ + lam₂) :
    ∃! ν : ℝ, ν ∈ Set.Ioo (0 : ℝ) 1 ∧
      ν * Real.exp (-ν) = ((lam₁ + lam₂) / β) * Real.exp (-((lam₁ + lam₂) / β)) := by
  have hβ : 0 < β := h0.trans_lt h1
  set r : ℝ := (lam₁ + lam₂) / β
  have hr : 1 < r := (one_lt_div hβ).mpr h2
  set f : ℝ → ℝ := fun t ↦ t * Real.exp (-t)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  have h0_lt : f 0 < f r := by
    simp only [f, zero_mul]
    exact mul_pos (zero_lt_one.trans hr) (Real.exp_pos _)
  have hlt_1 : f r < f 1 := by
    simp only [f, one_mul]
    have hexp : r < Real.exp (r - 1) := by
      simpa using Real.add_one_lt_exp (sub_ne_zero.mpr hr.ne')
    calc
      r * Real.exp (-r) < Real.exp (r - 1) * Real.exp (-r) :=
        mul_lt_mul_of_pos_right hexp (Real.exp_pos _)
      _ = Real.exp (-1) := by
        rw [← Real.exp_add]
        ring_nf
  obtain ⟨ν, hν_mem, hν_eq⟩ := intermediate_value_Ioo (zero_le_one : (0 : ℝ) ≤ 1)
    hf_cont ⟨h0_lt, hlt_1⟩
  refine ⟨ν, ⟨hν_mem, hν_eq⟩, fun μ ⟨hμ_mem, hμ_eq⟩ ↦ ?_⟩
  exact strictMonoOn_mul_exp_neg.injOn (Ioo_subset_Icc_self hμ_mem)
    (Ioo_subset_Icc_self hν_mem) (hμ_eq.trans hν_eq.symm)

/-- Hodge's excursion root `ν ∈ (0, 1)` solving
`ν * exp(-ν) = ((lam₁ + lam₂) / β) * exp(-(lam₁ + lam₂) / β)`. -/
noncomputable def excursionRoot (lam₁ lam₂ β : ℝ) : ℝ :=
  if h : 0 ≤ lam₁ ∧ lam₁ < β ∧ β < lam₁ + lam₂ then
    (existsUnique_excursionRoot h.1 h.2.1 h.2.2).exists.choose
  else 0

/-- Definitional unfolding of `excursionRoot`. -/
theorem excursionRoot_def (lam₁ lam₂ β : ℝ) :
    excursionRoot lam₁ lam₂ β =
      if h : 0 ≤ lam₁ ∧ lam₁ < β ∧ β < lam₁ + lam₂ then
        (existsUnique_excursionRoot h.1 h.2.1 h.2.2).exists.choose
      else 0 :=
  rfl

/-- Hodge's excursion root lies strictly between `0` and `1`. -/
theorem excursionRoot_mem_Ioo {lam₁ lam₂ β : ℝ}
    (h0 : 0 ≤ lam₁) (h1 : lam₁ < β) (h2 : β < lam₁ + lam₂) :
    excursionRoot lam₁ lam₂ β ∈ Set.Ioo (0 : ℝ) 1 := by
  have h : 0 ≤ lam₁ ∧ lam₁ < β ∧ β < lam₁ + lam₂ := ⟨h0, h1, h2⟩
  rw [excursionRoot_def, dite_eq_left h]
  exact (existsUnique_excursionRoot h0 h1 h2).exists.choose_spec.1

/-- Defining transcendental equation of Hodge's excursion root `ν`. -/
theorem excursionRoot_spec {lam₁ lam₂ β : ℝ}
    (h0 : 0 ≤ lam₁) (h1 : lam₁ < β) (h2 : β < lam₁ + lam₂) :
    excursionRoot lam₁ lam₂ β * Real.exp (-excursionRoot lam₁ lam₂ β) =
      ((lam₁ + lam₂) / β) * Real.exp (-((lam₁ + lam₂) / β)) := by
  have h : 0 ≤ lam₁ ∧ lam₁ < β ∧ β < lam₁ + lam₂ := ⟨h0, h1, h2⟩
  rw [excursionRoot_def, dite_eq_left h]
  exact (existsUnique_excursionRoot h0 h1 h2).exists.choose_spec.2

/-- Uniqueness characterization of `excursionRoot`: any `ν ∈ (0, 1)` solving the defining
equation equals `excursionRoot lam₁ lam₂ β`. -/
theorem excursionRoot_eq_of {lam₁ lam₂ β ν : ℝ}
    (h0 : 0 ≤ lam₁) (h1 : lam₁ < β) (h2 : β < lam₁ + lam₂)
    (hmem : ν ∈ Set.Ioo (0 : ℝ) 1)
    (heq : ν * Real.exp (-ν) = ((lam₁ + lam₂) / β) * Real.exp (-((lam₁ + lam₂) / β))) :
    ν = excursionRoot lam₁ lam₂ β :=
  (existsUnique_excursionRoot h0 h1 h2).unique ⟨hmem, heq⟩
    ⟨excursionRoot_mem_Ioo h0 h1 h2, excursionRoot_spec h0 h1 h2⟩

/-- Hodge's excursion rate parameter `κ = lam₁ + lam₂ - β * ν`. -/
noncomputable def excursionRate (lam₁ lam₂ β : ℝ) : ℝ :=
  lam₁ + lam₂ - β * excursionRoot lam₁ lam₂ β

/-- Definitional unfolding of `excursionRate`. -/
theorem excursionRate_def (lam₁ lam₂ β : ℝ) :
    excursionRate lam₁ lam₂ β = lam₁ + lam₂ - β * excursionRoot lam₁ lam₂ β :=
  rfl

/-- Hodge's excursion rate parameter `κ` is strictly positive when `0 ≤ lam₁ < β < lam₁ + lam₂`. -/
theorem excursionRate_pos {lam₁ lam₂ β : ℝ}
    (h0 : 0 ≤ lam₁) (h1 : lam₁ < β) (h2 : β < lam₁ + lam₂) :
    0 < excursionRate lam₁ lam₂ β := by
  have hβ : 0 < β := h0.trans_lt h1
  have hν : excursionRoot lam₁ lam₂ β < 1 := (excursionRoot_mem_Ioo h0 h1 h2).2
  rw [excursionRate_def]
  nlinarith

/-! ### 2. Continuous-Time Excursion Duration Random Variables -/

/-- First crossing duration `A` above the `β`-line starting on the `β`-line. -/
noncomputable def excursionAboveTime (β : ℝ) (μ₁ μ₂ : Measure ℝ≥0) : ℝ≥0∞ :=
  sInf ((↑) '' {u : ℝ≥0 | 0 < u ∧
    β * (u : ℝ) < ((arrivalCount μ₁ u + arrivalCount μ₂ u : ℕ) : ℝ)})

/-- Definitional unfolding of `excursionAboveTime`. -/
theorem excursionAboveTime_def (β : ℝ) (μ₁ μ₂ : Measure ℝ≥0) :
    excursionAboveTime β μ₁ μ₂ =
      sInf ((↑) '' {u : ℝ≥0 | 0 < u ∧
        β * (u : ℝ) < ((arrivalCount μ₁ u + arrivalCount μ₂ u : ℕ) : ℝ)}) :=
  rfl

/-- Recovery duration `B_y` below the `β`-line from overshoot `y` back to the `β`-line. -/
noncomputable def excursionBelowTimeFrom (β y : ℝ) (μ₁ : Measure ℝ≥0) : ℝ≥0∞ :=
  sInf ((↑) '' {v : ℝ≥0 | y ≤ β * (v : ℝ) - (arrivalCount μ₁ v : ℝ)})

/-- Definitional unfolding of `excursionBelowTimeFrom`. -/
theorem excursionBelowTimeFrom_def (β y : ℝ) (μ₁ : Measure ℝ≥0) :
    excursionBelowTimeFrom β y μ₁ =
      sInf ((↑) '' {v : ℝ≥0 | y ≤ β * (v : ℝ) - (arrivalCount μ₁ v : ℝ)}) :=
  rfl

/-- Full excursion recovery duration `B` below the `β`-line after crossing above at `A`. -/
noncomputable def excursionBelowTime (β : ℝ) (μ₁ μ₂ : Measure ℝ≥0) : ℝ≥0∞ :=
  if excursionAboveTime β μ₁ μ₂ = ⊤ then ⊤
  else
    let a := (excursionAboveTime β μ₁ μ₂).toNNReal
    let y : ℝ := ((arrivalCount μ₁ a + arrivalCount μ₂ a : ℕ) : ℝ) - β * (a : ℝ)
    excursionBelowTimeFrom β y (shiftMeasure μ₁ a)

/-- Definitional unfolding of `excursionBelowTime`. -/
theorem excursionBelowTime_def (β : ℝ) (μ₁ μ₂ : Measure ℝ≥0) :
    excursionBelowTime β μ₁ μ₂ =
      if excursionAboveTime β μ₁ μ₂ = ⊤ then ⊤
      else
        let a := (excursionAboveTime β μ₁ μ₂).toNNReal
        let y : ℝ := ((arrivalCount μ₁ a + arrivalCount μ₂ a : ℕ) : ℝ) - β * (a : ℝ)
        excursionBelowTimeFrom β y (shiftMeasure μ₁ a) :=
  rfl

private theorem measure_eq_zero_of_iInter_empty {μ : Measure ℝ≥0}
    (hint : μ.IsIntegerValued) {s : ℕ → Set ℝ≥0}
    (hm : ∀ n, MeasurableSet (s n)) (hanti : Antitone s) (hfin : μ (s 0) ≠ ∞)
    (hempty : (⋂ n, s n) = ∅) : ∃ N, μ (s N) = 0 := by
  have htend := tendsto_measure_iInter_atTop (fun n ↦ (hm n).nullMeasurableSet) hanti ⟨0, hfin⟩
  rw [hempty, measure_empty] at htend
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp htend) (1 / 2) (by norm_num)
  have hN' : μ (s N) ≤ 1 / 2 := hN N le_rfl
  obtain ⟨m, hm_eq⟩ := hint.exists_eq_natCast (hm N) (hN'.trans_lt (by norm_num))
  have hm0 : m = 0 := by
    by_cases h0 : m = 0
    · exact h0
    · exfalso
      have h1 : (1 : ℝ≥0∞) ≤ m := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h0)
      rw [← hm_eq] at h1
      exact (h1.trans hN').not_gt (by norm_num)
  exact ⟨N, by rw [hm_eq, hm0, Nat.cast_zero]⟩

private theorem exists_right_const_arrivalCount {μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure μ] (hint : μ.IsIntegerValued) (u : ℝ≥0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t ∈ Set.Icc u (u + δ), arrivalCount μ t = arrivalCount μ u := by
  let s : ℕ → Set ℝ≥0 := fun n ↦ Set.Ioc u (u + 1 / ((n : ℝ≥0) + 1))
  have hs_anti : Antitone s := fun _ _ hmn ↦ Set.Ioc_subset_Ioc_right
    (add_le_add_right (one_div_le_one_div_of_le (by positivity) (by gcongr)) u)
  have hinter : (⋂ n, s n) = ∅ := by
    ext x
    simp only [s, Set.mem_iInter, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hux : u < x
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (NNReal.coe_lt_coe.mpr hux))
      exact ⟨n, fun h ↦ by
        have hle : (x : ℝ) ≤ (u : ℝ) + 1 / ((n : ℝ) + 1) := by simpa using NNReal.coe_le_coe.mpr h.2
        linarith⟩
    · exact ⟨0, fun h ↦ hux h.1⟩
  have hfin : μ (s 0) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top).ne
  obtain ⟨N, hzero⟩ :=
    measure_eq_zero_of_iInter_empty hint (fun _ ↦ measurableSet_Ioc) hs_anti hfin hinter
  refine ⟨1 / ((N : ℝ≥0) + 1), by positivity, fun t ht ↦ ?_⟩
  have hle0 : μ (Set.Ioc u t) = 0 :=
    le_antisymm ((measure_mono (Set.Ioc_subset_Ioc_right ht.2)).trans hzero.le) bot_le
  have hsplit : Set.Ioc 0 t = Set.Ioc 0 u ∪ Set.Ioc u t :=
    (Set.Ioc_union_Ioc_eq_Ioc (bot_le : (0 : ℝ≥0) ≤ u) ht.1 :
      Set.Ioc 0 u ∪ Set.Ioc u t = Set.Ioc 0 t).symm
  rw [arrivalCount_def, arrivalCount_def, hsplit,
    measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, hle0, add_zero]

private theorem exists_left_const_arrivalCount {μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure μ] (hint : μ.IsIntegerValued) {u : ℝ≥0} (hu : 0 < u) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ u ∧
      ∀ t ∈ Set.Ico (u - δ) u, (arrivalCount μ t : ℝ≥0∞) + μ {u} = arrivalCount μ u := by
  let s : ℕ → Set ℝ≥0 := fun n ↦ Set.Ico (u - 1 / ((n : ℝ≥0) + 1)) u
  have hs_anti : Antitone s := fun _ _ hmn ↦ Set.Ico_subset_Ico_left
    (tsub_le_tsub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) u)
  have hinter : (⋂ n, s n) = ∅ := by
    ext x
    simp only [s, Set.mem_iInter, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hxu : x < u
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (NNReal.coe_lt_coe.mpr hxu))
      refine ⟨n, fun h ↦ ?_⟩
      have h1 : ((u - 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) ≤ x := NNReal.coe_le_coe.mpr h.1
      rcases le_total (1 / ((n : ℝ≥0) + 1)) u with hdu | hdu
      · have hsub : ((u - 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) = (u : ℝ) - 1 / ((n : ℝ) + 1) := by
          simpa using NNReal.coe_sub hdu
        linarith
      · have h1' : (u : ℝ) ≤ 1 / ((n : ℝ) + 1) := by simpa using NNReal.coe_le_coe.mpr hdu
        linarith [x.coe_nonneg]
    · exact ⟨0, fun h ↦ hxu h.2⟩
  have hfin : μ (s 0) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (Set.Ico_subset_Icc_self.trans Set.Icc_subset_Iic_self))
      measure_Iic_lt_top).ne
  obtain ⟨N, hzero⟩ :=
    measure_eq_zero_of_iInter_empty hint (fun _ ↦ measurableSet_Ico) hs_anti hfin hinter
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hu)
  let K := max N M
  have hK_le : 1 / ((K : ℝ≥0) + 1) ≤ u := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have hM' : (1 : ℝ) / ((K : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_right N M) 1)
    exact hM'.trans hM.le
  refine ⟨1 / ((K : ℝ≥0) + 1), by positivity, hK_le, fun t ht ↦ ?_⟩
  have hIoo_sub : Set.Ioo t u ⊆ s N := fun x hx ↦ ⟨(tsub_le_tsub_left
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (le_max_left N M) 1)) u).trans
    (ht.1.trans hx.1.le), hx.2⟩
  have hIoo_zero : μ (Set.Ioo t u) = 0 :=
    le_antisymm ((measure_mono hIoo_sub).trans hzero.le) bot_le
  have hsplit1 : Set.Ioc 0 u = Set.Ioc 0 t ∪ Set.Ioc t u :=
    (Set.Ioc_union_Ioc_eq_Ioc (bot_le : (0 : ℝ≥0) ≤ t) ht.2.le :
      Set.Ioc 0 t ∪ Set.Ioc t u = Set.Ioc 0 u).symm
  rw [natCast_arrivalCount_eq hint u, natCast_arrivalCount_eq hint t, hsplit1,
    measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    (Set.Ioo_union_right ht.2).symm,
    measure_union (by simp) (measurableSet_singleton u), hIoo_zero, zero_add]

/-- Pathwise characterization of survival `(u : ℝ≥0∞) < excursionAboveTime β μ₁ μ₂` on simple
disjoint point configurations. -/
theorem coe_lt_excursionAboveTime_iff {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {β : ℝ} (hβ : 0 ≤ β) {u : ℝ≥0} (hu : 0 < u) :
    (u : ℝ≥0∞) < excursionAboveTime β μ₁ μ₂ ↔
      ∀ t ∈ Set.Ioc 0 u, ((arrivalCount μ₁ t + arrivalCount μ₂ t : ℕ) : ℝ) ≤ β * (t : ℝ) := by
  rcases hcfg with ⟨hlf₁, hlf₂, hint₁, hint₂, _, _, _, _, _⟩
  let S : Set ℝ≥0 := {t : ℝ≥0 | 0 < t ∧
    β * (t : ℝ) < ((arrivalCount μ₁ t + arrivalCount μ₂ t : ℕ) : ℝ)}
  change (u : ℝ≥0∞) < sInf ((↑) '' S) ↔ _
  constructor
  · intro hlt t ht
    by_contra! hgt
    have htS : t ∈ S := ⟨ht.1, hgt⟩
    have hle : sInf ((↑) '' S) ≤ (t : ℝ≥0∞) := sInf_le ⟨t, htS, rfl⟩
    have hut : (u : ℝ≥0∞) < (t : ℝ≥0∞) := hlt.trans_le hle
    exact (ENNReal.coe_lt_coe.mp hut).not_ge ht.2
  · intro hle
    obtain ⟨δ₁, hδ₁, hc₁⟩ := exists_right_const_arrivalCount hint₁ u
    obtain ⟨δ₂, hδ₂, hc₂⟩ := exists_right_const_arrivalCount hint₂ u
    let δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hsub : ((u + δ : ℝ≥0) : ℝ≥0∞) ≤ sInf ((↑) '' S) := by
      refine le_sInf ?_
      rintro x ⟨t, htS, rfl⟩
      rw [ENNReal.coe_le_coe]
      by_contra! htu
      rcases le_or_gt t u with htu' | hut
      · exact (hle t ⟨htS.1, htu'⟩).not_gt htS.2
      · have ht1 : t ∈ Set.Icc u (u + δ₁) :=
          ⟨hut.le, htu.le.trans (add_le_add_right (min_le_left _ _) u)⟩
        have ht2 : t ∈ Set.Icc u (u + δ₂) :=
          ⟨hut.le, htu.le.trans (add_le_add_right (min_le_right _ _) u)⟩
        have hcnt_eq : arrivalCount μ₁ t + arrivalCount μ₂ t =
            arrivalCount μ₁ u + arrivalCount μ₂ u := by
          rw [hc₁ t ht1, hc₂ t ht2]
        have hu_le := hle u ⟨hu, le_rfl⟩
        have hβ_le : β * (u : ℝ) ≤ β * (t : ℝ) :=
          mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hut.le) hβ
        have hlt_S : β * (t : ℝ) < ((arrivalCount μ₁ t + arrivalCount μ₂ t : ℕ) : ℝ) := htS.2
        rw [hcnt_eq] at hlt_S
        linarith
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right u hδ)) hsub

/-- Every simple disjoint configuration stays above the `β`-line for a strictly positive
duration. -/
theorem excursionAboveTime_pos {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {β : ℝ} (hβ : 0 ≤ β) :
    0 < excursionAboveTime β μ₁ μ₂ := by
  rcases hcfg with ⟨hlf₁, hlf₂, hint₁, hint₂, _, _, _, _, _⟩
  obtain ⟨δ₁, hδ₁, hc₁⟩ := exists_right_const_arrivalCount hint₁ 0
  obtain ⟨δ₂, hδ₂, hc₂⟩ := exists_right_const_arrivalCount hint₂ 0
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsub : (δ : ℝ≥0∞) ≤ excursionAboveTime β μ₁ μ₂ := by
    refine le_sInf ?_
    rintro x ⟨t, htS, rfl⟩
    rw [ENNReal.coe_le_coe]
    by_contra! htδ
    have ht1 : t ∈ Set.Icc 0 (0 + δ₁) :=
      ⟨bot_le, by simpa using htδ.le.trans (min_le_left _ _)⟩
    have ht2 : t ∈ Set.Icc 0 (0 + δ₂) :=
      ⟨bot_le, by simpa using htδ.le.trans (min_le_right _ _)⟩
    have hcnt0 : arrivalCount μ₁ t + arrivalCount μ₂ t = 0 := by
      rw [hc₁ t ht1, hc₂ t ht2, arrivalCount_zero, arrivalCount_zero]
    have hlt_S : β * (t : ℝ) < ((arrivalCount μ₁ t + arrivalCount μ₂ t : ℕ) : ℝ) := htS.2
    rw [hcnt0, Nat.cast_zero] at hlt_S
    have h0le : 0 ≤ β * (t : ℝ) := mul_nonneg hβ t.coe_nonneg
    linarith
  exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hδ) hsub

/-- When `excursionAboveTime β μ₁ μ₂ < ⊤` on a simple disjoint configuration with `0 < β`, the
overshoot `N₁(A) + N₂(A) - β * A` lies strictly in `(0, 1)`. -/
theorem excursionAboveTime_overshoot_mem_Ioo {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {β : ℝ} (hβ : 0 < β)
    (hne : excursionAboveTime β μ₁ μ₂ ≠ ⊤) :
    let a := (excursionAboveTime β μ₁ μ₂).toNNReal
    0 < a ∧
      ((arrivalCount μ₁ a + arrivalCount μ₂ a : ℕ) : ℝ) - β * (a : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpos := excursionAboveTime_pos hcfg hβ.le
  set a : ℝ≥0 := (excursionAboveTime β μ₁ μ₂).toNNReal
  have ha_eq : (a : ℝ≥0∞) = excursionAboveTime β μ₁ μ₂ := ENNReal.coe_toNNReal hne
  have ha_pos : 0 < a := ENNReal.coe_pos.mp (ha_eq ▸ hpos)
  refine ⟨ha_pos, ?_⟩
  have hle_below : ∀ t ∈ Set.Ioo 0 a,
      ((arrivalCount μ₁ t + arrivalCount μ₂ t : ℕ) : ℝ) ≤ β * (t : ℝ) := by
    intro t ht
    have ht_lt : (t : ℝ≥0∞) < excursionAboveTime β μ₁ μ₂ :=
      ha_eq ▸ ENNReal.coe_lt_coe.mpr ht.2
    exact (coe_lt_excursionAboveTime_iff hcfg hβ.le ht.1).mp ht_lt t ⟨ht.1, le_rfl⟩
  have hgt_a : β * (a : ℝ) < ((arrivalCount μ₁ a + arrivalCount μ₂ a : ℕ) : ℝ) := by
    by_contra! hle_a
    have hle_Ioc : ∀ t ∈ Set.Ioc 0 a,
        ((arrivalCount μ₁ t + arrivalCount μ₂ t : ℕ) : ℝ) ≤ β * (t : ℝ) := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hta
      · exact hle_a
      · exact hle_below t ⟨ht.1, hta⟩
    have hlt_a := (coe_lt_excursionAboveTime_iff hcfg hβ.le ha_pos).mpr hle_Ioc
    exact lt_irrefl (a : ℝ≥0∞) (ha_eq ▸ hlt_a)
  rcases hcfg with ⟨hlf₁, hlf₂, hint₁, hint₂, _, _, hs₁, hs₂, hdisj⟩
  obtain ⟨δ₁, hδ₁, hδ₁a, hl₁⟩ := exists_left_const_arrivalCount hint₁ ha_pos
  obtain ⟨δ₂, hδ₂, hδ₂a, hl₂⟩ := exists_left_const_arrivalCount hint₂ ha_pos
  let δ := min (min δ₁ δ₂) (a / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (half_pos ha_pos)
  have hδ_lt : δ < a := (min_le_right _ _).trans_lt (half_lt_self ha_pos)
  let t : ℝ≥0 := a - δ
  have ht_pos : 0 < t := tsub_pos_of_lt hδ_lt
  have ht_lt : t < a := tsub_lt_self ha_pos hδ_pos
  have ht1 : t ∈ Set.Ico (a - δ₁) a :=
    ⟨tsub_le_tsub_left ((min_le_left _ _).trans (min_le_left _ _)) a, ht_lt⟩
  have ht2 : t ∈ Set.Ico (a - δ₂) a :=
    ⟨tsub_le_tsub_left ((min_le_left _ _).trans (min_le_right _ _)) a, ht_lt⟩
  have h1 := hl₁ t ht1
  have h2 := hl₂ t ht2
  have hsum_le : (arrivalCount μ₁ a : ℝ≥0∞) + arrivalCount μ₂ a ≤
      (arrivalCount μ₁ t : ℝ≥0∞) + arrivalCount μ₂ t + 1 := by
    rw [← h1, ← h2]
    have hatom : μ₁ {a} + μ₂ {a} ≤ 1 := by
      rcases hdisj a with ha0 | ha0
      · rw [ha0, zero_add]; exact hs₂ a
      · rw [ha0, add_zero]; exact hs₁ a
    calc
      ((arrivalCount μ₁ t : ℝ≥0∞) + μ₁ {a}) + ((arrivalCount μ₂ t : ℝ≥0∞) + μ₂ {a})
        = (arrivalCount μ₁ t : ℝ≥0∞) + arrivalCount μ₂ t + (μ₁ {a} + μ₂ {a}) := by ring
      _ ≤ (arrivalCount μ₁ t : ℝ≥0∞) + arrivalCount μ₂ t + 1 := add_le_add_right hatom _
  have hsum_nat :
      arrivalCount μ₁ a + arrivalCount μ₂ a ≤ arrivalCount μ₁ t + arrivalCount μ₂ t + 1 := by
    exact_mod_cast hsum_le
  have hsum_R : ((arrivalCount μ₁ a + arrivalCount μ₂ a : ℕ) : ℝ) ≤
      ((arrivalCount μ₁ t + arrivalCount μ₂ t : ℕ) : ℝ) + 1 := by
    exact_mod_cast hsum_nat
  have ht_below := hle_below t ⟨ht_pos, ht_lt⟩
  have hβ_lt : β * (t : ℝ) < β * (a : ℝ) :=
    mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.mpr ht_lt) hβ
  refine ⟨sub_pos.mpr hgt_a, ?_⟩
  linarith

/-- Nonpositive overshoot `y ≤ 0` requires zero recovery time below the `β`-line. -/
theorem excursionBelowTimeFrom_nonpos {μ₁ : Measure ℝ≥0} {β y : ℝ} (hy : y ≤ 0) :
    excursionBelowTimeFrom β y μ₁ = 0 := by
  rw [excursionBelowTimeFrom_def, ← ENNReal.bot_eq_zero, ← le_bot_iff]
  refine sInf_le ⟨0, ?_, rfl⟩
  simpa using hy

/-- Strictly positive overshoot `0 < y` requires strictly positive recovery time below the
`β`-line. -/
theorem excursionBelowTimeFrom_pos {μ₁ : Measure ℝ≥0} {β y : ℝ} (hy : 0 < y) :
    0 < excursionBelowTimeFrom β y μ₁ := by
  by_cases hβ : β ≤ 0
  · have hempty : {v : ℝ≥0 | y ≤ β * (v : ℝ) - (arrivalCount μ₁ v : ℝ)} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have h1 : β * (v : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβ v.coe_nonneg
      have h2 : (0 : ℝ) ≤ arrivalCount μ₁ v := Nat.cast_nonneg _
      linarith
    rw [excursionBelowTimeFrom_def, hempty, Set.image_empty, sInf_empty]
    exact ENNReal.zero_lt_top
  · push Not at hβ
    have hδ_nonneg : 0 ≤ y / (2 * β) := div_nonneg hy.le (mul_pos zero_lt_two hβ).le
    let δ : ℝ≥0 := ⟨y / (2 * β), hδ_nonneg⟩
    have hδ : 0 < δ := NNReal.coe_pos.mp (div_pos hy (mul_pos zero_lt_two hβ))
    have hsub : (δ : ℝ≥0∞) ≤ excursionBelowTimeFrom β y μ₁ := by
      refine le_sInf ?_
      rintro x ⟨v, hv, rfl⟩
      rw [ENNReal.coe_le_coe]
      by_contra! hvδ
      have h1 : β * (v : ℝ) < y / 2 := by
        have h1' : (v : ℝ) < y / (2 * β) := NNReal.coe_lt_coe.mpr hvδ
        rw [← lt_div_iff₀' hβ]
        exact h1'.trans_eq (by ring)
      have h2 : (0 : ℝ) ≤ arrivalCount μ₁ v := Nat.cast_nonneg _
      have hv' : y ≤ β * (v : ℝ) - (arrivalCount μ₁ v : ℝ) := hv
      linarith
    exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hδ) hsub

/-- Zero-overshoot exact hitting property at `v = (excursionBelowTimeFrom β y μ₁).toNNReal`:
when `0 < β`, `0 < y`, and `excursionBelowTimeFrom β y μ₁ ≠ ⊤`, `μ₁ {v} = 0` and
`β * v - N₁(v) = y` with equality. -/
theorem excursionBelowTimeFrom_spec {μ₁ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure μ₁] (hint₁ : μ₁.IsIntegerValued)
    {β y : ℝ} (hβ : 0 < β) (hy : 0 < y)
    (hne : excursionBelowTimeFrom β y μ₁ ≠ ⊤) :
    let v := (excursionBelowTimeFrom β y μ₁).toNNReal
    0 < v ∧ μ₁ {v} = 0 ∧ β * (v : ℝ) - (arrivalCount μ₁ v : ℝ) = y := by
  have hpos := excursionBelowTimeFrom_pos (μ₁ := μ₁) (β := β) hy
  set v : ℝ≥0 := (excursionBelowTimeFrom β y μ₁).toNNReal
  have hv_eq : (v : ℝ≥0∞) = excursionBelowTimeFrom β y μ₁ := ENNReal.coe_toNNReal hne
  have hv_pos : 0 < v := ENNReal.coe_pos.mp (hv_eq ▸ hpos)
  have hlt_below : ∀ s < v, β * (s : ℝ) - (arrivalCount μ₁ s : ℝ) < y := by
    intro s hsv
    by_contra! hle
    have hs_ge : excursionBelowTimeFrom β y μ₁ ≤ (s : ℝ≥0∞) := sInf_le ⟨s, hle, rfl⟩
    have hsv' : (v : ℝ≥0∞) ≤ (s : ℝ≥0∞) := hv_eq ▸ hs_ge
    exact hsv.not_ge (ENNReal.coe_le_coe.mp hsv')
  have hge_v : y ≤ β * (v : ℝ) - (arrivalCount μ₁ v : ℝ) := by
    obtain ⟨δ, hδ, hc⟩ := exists_right_const_arrivalCount hint₁ v
    by_contra! hlt_v
    have hgap_nonneg : 0 ≤ (y - (β * (v : ℝ) - (arrivalCount μ₁ v : ℝ))) / (2 * β) :=
      div_nonneg (sub_pos.mpr hlt_v).le (mul_pos zero_lt_two hβ).le
    let ε : ℝ≥0 := min δ ⟨(y - (β * (v : ℝ) - (arrivalCount μ₁ v : ℝ))) / (2 * β), hgap_nonneg⟩
    have hε : 0 < ε :=
      lt_min hδ (NNReal.coe_pos.mp (div_pos (sub_pos.mpr hlt_v) (mul_pos zero_lt_two hβ)))
    have hex : ∃ w ∈ {w : ℝ≥0 | y ≤ β * (w : ℝ) - (arrivalCount μ₁ w : ℝ)}, w < v + ε := by
      by_contra! hall
      have hsub : ((v + ε : ℝ≥0) : ℝ≥0∞) ≤ excursionBelowTimeFrom β y μ₁ :=
        le_sInf fun x ⟨w, hw, hwx⟩ ↦ hwx ▸ ENNReal.coe_le_coe.mpr (hall w hw)
      have hv_lt : (v : ℝ≥0∞) < ((v + ε : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right v hε)
      exact lt_irrefl (v : ℝ≥0∞) (hv_lt.trans_le (hsub.trans_eq hv_eq.symm))
    obtain ⟨w, hw, hwv⟩ := hex
    rcases le_or_gt w v with hwv' | hvw
    · rcases eq_or_lt_of_le hwv' with hw_eq | hlt_wv
      · subst hw_eq
        have hw' : y ≤ β * (v : ℝ) - (arrivalCount μ₁ v : ℝ) := hw
        linarith
      · exact (hlt_below w hlt_wv).not_ge hw
    · have hw_mem : w ∈ Set.Icc v (v + δ) :=
        ⟨hvw.le, hwv.le.trans (add_le_add_right (min_le_left _ _) v)⟩
      have hcnt_eq : arrivalCount μ₁ w = arrivalCount μ₁ v := hc w hw_mem
      have hw' : y ≤ β * (w : ℝ) - (arrivalCount μ₁ w : ℝ) := hw
      rw [hcnt_eq] at hw'
      have hβw : β * (w : ℝ) < β * ((v : ℝ) + (ε : ℝ)) :=
        mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.mpr hwv) hβ
      have hε_le : (ε : ℝ) ≤ (y - (β * (v : ℝ) - (arrivalCount μ₁ v : ℝ))) / (2 * β) :=
        min_le_right _ _
      have hβε : β * (ε : ℝ) ≤ (y - (β * (v : ℝ) - (arrivalCount μ₁ v : ℝ))) / 2 := by
        calc
          β * (ε : ℝ) ≤ β * ((y - (β * (v : ℝ) - (arrivalCount μ₁ v : ℝ))) / (2 * β)) :=
            mul_le_mul_of_nonneg_left hε_le hβ.le
          _ = (y - (β * (v : ℝ) - (arrivalCount μ₁ v : ℝ))) / 2 := by field_simp [hβ.ne']
      linarith
  obtain ⟨δ, hδ, hδv, hl⟩ := exists_left_const_arrivalCount hint₁ hv_pos
  have hinv_nonneg : 0 ≤ 1 / (2 * β) := div_nonneg zero_le_one (mul_pos zero_lt_two hβ).le
  let step : ℝ≥0 := min (min δ (v / 2)) ⟨1 / (2 * β), hinv_nonneg⟩
  have hstep_pos : 0 < step := lt_min (lt_min hδ (half_pos hv_pos))
    (NNReal.coe_pos.mp (div_pos zero_lt_one (mul_pos zero_lt_two hβ)))
  let t : ℝ≥0 := v - step
  have ht_lt : t < v := tsub_lt_self hv_pos hstep_pos
  have ht_mem : t ∈ Set.Ico (v - δ) v :=
    ⟨tsub_le_tsub_left ((min_le_left _ _).trans (min_le_left _ _)) v, ht_lt⟩
  have hcnt_left := hl t ht_mem
  have hv_zero : μ₁ {v} = 0 := by
    by_contra hne0
    have hlt_fin : μ₁ {v} < ∞ := lt_of_le_of_lt (measure_mono (Set.singleton_subset_iff.mpr
      (Set.mem_Iic.mpr le_rfl))) measure_Iic_lt_top
    obtain ⟨m, hm⟩ := hint₁.exists_eq_natCast (measurableSet_singleton v) hlt_fin
    have hm_pos : 1 ≤ m := by
      by_contra! hm0
      have hm0' : m = 0 := by omega
      rw [hm0', Nat.cast_zero] at hm
      exact hne0 hm
    rw [hm] at hcnt_left
    have hcnt_nat : arrivalCount μ₁ t + m = arrivalCount μ₁ v := by exact_mod_cast hcnt_left
    have hcnt_R : (arrivalCount μ₁ t : ℝ) + 1 ≤ (arrivalCount μ₁ v : ℝ) := by
      exact_mod_cast (by omega : arrivalCount μ₁ t + 1 ≤ arrivalCount μ₁ v)
    have ht_lt_y := hlt_below t ht_lt
    have hstep_lt_v : step < v :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hv_pos)
    have ht_coe : (t : ℝ) = (v : ℝ) - (step : ℝ) := NNReal.coe_sub hstep_lt_v.le
    have hstep_le : (step : ℝ) ≤ 1 / (2 * β) := min_le_right _ _
    have hβstep : β * (step : ℝ) ≤ 1 / 2 := by
      calc
        β * (step : ℝ) ≤ β * (1 / (2 * β)) := mul_le_mul_of_nonneg_left hstep_le hβ.le
        _ = 1 / 2 := by field_simp [hβ.ne']
    rw [ht_coe] at ht_lt_y
    linarith
  have hle_v : β * (v : ℝ) - (arrivalCount μ₁ v : ℝ) ≤ y := by
    rw [hv_zero, add_zero] at hcnt_left
    have hcnt_eq : arrivalCount μ₁ t = arrivalCount μ₁ v := by exact_mod_cast hcnt_left
    have ht_lt_y := hlt_below t ht_lt
    rw [hcnt_eq] at ht_lt_y
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let η : ℝ≥0 := min step ⟨ε / β, div_nonneg hε.le hβ.le⟩
    have hη_pos : 0 < η := lt_min hstep_pos (NNReal.coe_pos.mp (div_pos hε hβ))
    let s : ℝ≥0 := v - η
    have hs_lt : s < v := tsub_lt_self hv_pos hη_pos
    have hts : t ≤ s := tsub_le_tsub_left (min_le_left _ _) v
    have hs_cnt : arrivalCount μ₁ s = arrivalCount μ₁ v :=
      le_antisymm (arrivalCount_mono hs_lt.le) (hcnt_eq ▸ arrivalCount_mono hts)
    have hs_lt_y := hlt_below s hs_lt
    rw [hs_cnt] at hs_lt_y
    have hη_lt_v : η < v :=
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt
        (half_lt_self hv_pos)
    have hs_coe : (s : ℝ) = (v : ℝ) - (η : ℝ) := NNReal.coe_sub hη_lt_v.le
    have hβη : β * (η : ℝ) ≤ ε := by
      calc
        β * (η : ℝ) ≤ β * (ε / β) := mul_le_mul_of_nonneg_left (min_le_right _ _) hβ.le
        _ = ε := by field_simp [hβ.ne']
    rw [hs_coe] at hs_lt_y
    linarith
  exact ⟨hv_pos, hv_zero, le_antisymm hle_v hge_v⟩

private theorem excursionBelowTimeFrom_eq_coe_iff {μ₁ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure μ₁] (hint₁ : μ₁.IsIntegerValued)
    {β y : ℝ} (hβ : 0 < β) (hy : 0 < y) (m : ℕ) :
    let v : ℝ≥0 := ⟨(m + y) / β, by positivity⟩
    excursionBelowTimeFrom β y μ₁ = (v : ℝ≥0∞) ↔
      arrivalCount μ₁ v = m ∧
        ∀ s ∈ Set.Ioo 0 v, β * (s : ℝ) - (arrivalCount μ₁ s : ℝ) < y := by
  intro v
  have hv_R : (v : ℝ) = (m + y) / β := rfl
  constructor
  · intro heq
    have hne : excursionBelowTimeFrom β y μ₁ ≠ ⊤ := heq ▸ ENNReal.coe_ne_top
    have hv_eq : (excursionBelowTimeFrom β y μ₁).toNNReal = v := by
      rw [heq, ENNReal.toNNReal_coe]
    obtain ⟨_, _, hspec⟩ := excursionBelowTimeFrom_spec hint₁ hβ hy hne
    rw [hv_eq] at hspec
    have hm_eq : (arrivalCount μ₁ v : ℝ) = (m : ℝ) := by
      have hβv : β * (v : ℝ) = m + y := by rw [hv_R]; field_simp [hβ.ne']
      linarith
    refine ⟨by exact_mod_cast hm_eq, fun s hs ↦ ?_⟩
    by_contra! hle
    have hs_ge : excursionBelowTimeFrom β y μ₁ ≤ (s : ℝ≥0∞) := sInf_le ⟨s, hle, rfl⟩
    rw [heq, ENNReal.coe_le_coe] at hs_ge
    exact hs.2.not_ge hs_ge
  · rintro ⟨hm_eq, hbelow⟩
    have hv_mem : y ≤ β * (v : ℝ) - (arrivalCount μ₁ v : ℝ) := by
      rw [hm_eq, hv_R]
      have hβv : β * ((m + y) / β) = m + y := by field_simp [hβ.ne']
      linarith
    refine le_antisymm (sInf_le ⟨v, hv_mem, rfl⟩) (le_sInf ?_)
    rintro x ⟨s, hs, rfl⟩
    rw [ENNReal.coe_le_coe]
    by_contra! hsv
    rcases eq_or_lt_of_le (bot_le : 0 ≤ s) with rfl | hs0
    · have hs' : y ≤ β * ((0 : ℝ≥0) : ℝ) - (arrivalCount μ₁ 0 : ℝ) := hs
      simp only [NNReal.coe_zero, mul_zero, arrivalCount_zero, Nat.cast_zero, sub_zero] at hs'
      linarith
    · exact (hbelow s ⟨hs0, hsv⟩).not_ge hs

private theorem measurable_arrivalCount (t : ℝ≥0) :
    Measurable (fun μ : Measure ℝ≥0 ↦ arrivalCount μ t) :=
  ((Measure.measurable_coe (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := t))).comp
    measurable_id).ennreal_toNNReal.nat_floor

/-- Almost-sure measurability of `excursionAboveTime β` under `canonicalTwoClassMeasure`. -/
theorem aemeasurable_excursionAboveTime (lam₁ lam₂ : ℝ≥0) {β : ℝ} (hβ : 0 ≤ β) :
    AEMeasurable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ excursionAboveTime β ω.1 ω.2)
      (canonicalTwoClassMeasure lam₁ lam₂) := by
  let g : Measure ℝ≥0 × Measure ℝ≥0 → ℝ≥0∞ := fun p ↦
    ⨅ q : {q : ℚ // 0 < q},
      if β * (q.1 : ℝ) <
        ((arrivalCount p.1 (Real.toNNReal (q.1 : ℝ)) +
          arrivalCount p.2 (Real.toNNReal (q.1 : ℝ)) : ℕ) : ℝ)
      then (Real.toNNReal (q.1 : ℝ) : ℝ≥0∞) else ⊤
  have hg_meas : Measurable g := by
    refine Measurable.iInf fun q ↦ ?_
    have hm1 : Measurable (fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦
        ((arrivalCount p.1 (Real.toNNReal (q.1 : ℝ)) +
          arrivalCount p.2 (Real.toNNReal (q.1 : ℝ)) : ℕ) : ℝ)) :=
      Measurable.of_discrete.comp
        ((measurable_arrivalCount (Real.toNNReal (q.1 : ℝ))).comp measurable_fst |>.add
          ((measurable_arrivalCount (Real.toNNReal (q.1 : ℝ))).comp measurable_snd))
    exact Measurable.ite (measurableSet_lt measurable_const hm1) measurable_const measurable_const
  refine ⟨g, hg_meas, ?_⟩
  filter_upwards [ae_isSimpleDisjointConfig
    (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂)
    (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂)
    (indepFun_canonicalTwoClass lam₁ lam₂)] with ω hcfg
  refine le_antisymm ?_ ?_
  · refine le_iInf fun q ↦ ?_
    split_ifs with hq
    · refine sInf_le ⟨Real.toNNReal (q.1 : ℝ), ⟨?_, ?_⟩, rfl⟩
      · exact Real.toNNReal_pos.mpr (Rat.cast_pos.mpr q.2)
      · rwa [Real.coe_toNNReal _ (Rat.cast_nonneg.mpr q.2.le)]
    · exact le_top
  · refine le_sInf ?_
    rintro x ⟨u, hu, rfl⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rcases hcfg with ⟨hlf₁, hlf₂, hint₁, hint₂, _, _, _, _, _⟩
    obtain ⟨δ₁, hδ₁, hc₁⟩ := exists_right_const_arrivalCount hint₁ u
    obtain ⟨δ₂, hδ₂, hc₂⟩ := exists_right_const_arrivalCount hint₂ u
    let gap : ℝ := ((arrivalCount ω.1 u + arrivalCount ω.2 u : ℕ) : ℝ) - β * (u : ℝ)
    have hgap : 0 < gap := sub_pos.mpr hu.2
    let bound : ℝ := min ((u : ℝ) + min (min (δ₁ : ℝ) (δ₂ : ℝ)) (ε : ℝ))
      ((u : ℝ) + gap / (2 * (β + 1)))
    have hub : (u : ℝ) < bound := by
      refine lt_min ?_ ?_
      · have hmin_pos : 0 < min (min (δ₁ : ℝ) (δ₂ : ℝ)) (ε : ℝ) :=
          lt_min (lt_min (NNReal.coe_pos.mpr hδ₁) (NNReal.coe_pos.mpr hδ₂)) (NNReal.coe_pos.mpr hε)
        linarith
      · have h2 : 0 < gap / (2 * (β + 1)) := by positivity
        linarith
    obtain ⟨q, huq, hqb⟩ := exists_rat_btwn hub
    have hq_pos : (0 : ℚ) < q := by
      have : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt u.coe_nonneg huq
      exact_mod_cast this
    let qnn : ℝ≥0 := Real.toNNReal (q : ℝ)
    have hq_nn_ge : u ≤ qnn := (Real.le_toNNReal_iff_coe_le (by positivity)).mpr huq.le
    have hq_nn_le1 : qnn ≤ u + δ₁ := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_add]
      have h1 := hqb.trans_le (min_le_left _ _)
      linarith [min_le_left (min (δ₁ : ℝ) (δ₂ : ℝ)) (ε : ℝ), min_le_left (δ₁ : ℝ) (δ₂ : ℝ)]
    have hq_nn_le2 : qnn ≤ u + δ₂ := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_add]
      have h1 := hqb.trans_le (min_le_left _ _)
      linarith [min_le_left (min (δ₁ : ℝ) (δ₂ : ℝ)) (ε : ℝ), min_le_right (δ₁ : ℝ) (δ₂ : ℝ)]
    have hcnt_eq : arrivalCount ω.1 qnn + arrivalCount ω.2 qnn =
        arrivalCount ω.1 u + arrivalCount ω.2 u := by
      rw [hc₁ qnn ⟨hq_nn_ge, hq_nn_le1⟩, hc₂ qnn ⟨hq_nn_ge, hq_nn_le2⟩]
    have hq_cond : β * (q : ℝ) <
        ((arrivalCount ω.1 qnn + arrivalCount ω.2 qnn : ℕ) : ℝ) := by
      rw [hcnt_eq]
      have h2 := hqb.trans_le (min_le_right _ _)
      have hβ_mul : β * (q : ℝ) ≤ β * ((u : ℝ) + gap / (2 * (β + 1))) :=
        mul_le_mul_of_nonneg_left h2.le hβ
      have hβ_div : β * (gap / (2 * (β + 1))) ≤ gap / 2 := by
        have hle1 : β / (β + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have heq_div : β * (gap / (2 * (β + 1))) = (β / (β + 1)) * (gap / 2) := by
          field_simp
        rw [heq_div]
        calc
          (β / (β + 1)) * (gap / 2) ≤ 1 * (gap / 2) :=
            mul_le_mul_of_nonneg_right hle1 (by positivity)
          _ = gap / 2 := one_mul _
      linarith
    have hgi : g ω ≤ (qnn : ℝ≥0∞) := by
      refine (iInf_le _ ⟨q, hq_pos⟩).trans ?_
      rw [ite_eq_left hq_cond]
    have hq_le_eps : (qnn : ℝ≥0∞) ≤ (u : ℝ≥0∞) + (ε : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
        Real.coe_toNNReal _ (by positivity), NNReal.coe_add]
      have h1 := hqb.trans_le (min_le_left _ _)
      linarith [min_le_right (min (δ₁ : ℝ) (δ₂ : ℝ)) (ε : ℝ)]
    exact hgi.trans hq_le_eps

private theorem rat_iInf_eq_excursionBelowTimeFrom {μ₁ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure μ₁] (hint₁ : μ₁.IsIntegerValued) {β y : ℝ} (hβ : 0 < β) :
    (iInf (α := ℝ≥0∞) fun q : {q : ℚ // 0 ≤ q} ↦
      if y < β * (q.1 : ℝ) - (arrivalCount μ₁ (Real.toNNReal (q.1 : ℝ)) : ℝ)
      then (Real.toNNReal (q.1 : ℝ) : ℝ≥0∞) else ⊤) =
      excursionBelowTimeFrom β y μ₁ := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro x ⟨v, hv, rfl⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨δ, hδ, hc⟩ := exists_right_const_arrivalCount hint₁ v
    obtain ⟨q, hvq, hqb⟩ := exists_rat_btwn (show (v : ℝ) < (v : ℝ) + min (δ : ℝ) (ε : ℝ) by
      linarith [lt_min (NNReal.coe_pos.mpr hδ) (NNReal.coe_pos.mpr hε)])
    have hq_nonneg : (0 : ℚ) ≤ q := by
      have : (0 : ℝ) ≤ (q : ℝ) := v.coe_nonneg.trans hvq.le
      exact_mod_cast this
    let qnn : ℝ≥0 := Real.toNNReal (q : ℝ)
    have hq_nn_ge : v ≤ qnn := (Real.le_toNNReal_iff_coe_le (by positivity)).mpr hvq.le
    have hq_nn_le : qnn ≤ v + δ := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_add]
      linarith [min_le_left (δ : ℝ) (ε : ℝ)]
    have hq_cond : y < β * (q : ℝ) - (arrivalCount μ₁ qnn : ℝ) := by
      rw [hc qnn ⟨hq_nn_ge, hq_nn_le⟩]
      have hv' : y ≤ β * (v : ℝ) - (arrivalCount μ₁ v : ℝ) := hv
      have hβ_lt : β * (v : ℝ) < β * (q : ℝ) := mul_lt_mul_of_pos_left hvq hβ
      linarith
    have hhi : (iInf (α := ℝ≥0∞) fun q : {q : ℚ // 0 ≤ q} ↦
        if y < β * (q.1 : ℝ) - (arrivalCount μ₁ (Real.toNNReal (q.1 : ℝ)) : ℝ)
        then (Real.toNNReal (q.1 : ℝ) : ℝ≥0∞) else ⊤) ≤ (qnn : ℝ≥0∞) :=
      (iInf_le _ ⟨q, hq_nonneg⟩).trans (by rw [ite_eq_left hq_cond])
    have hq_le_eps : (qnn : ℝ≥0∞) ≤ (v : ℝ≥0∞) + (ε : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
        Real.coe_toNNReal _ (by positivity), NNReal.coe_add]
      linarith [min_le_right (δ : ℝ) (ε : ℝ)]
    exact hhi.trans hq_le_eps
  · refine le_iInf fun q ↦ ?_
    split_ifs with hq
    · refine sInf_le ⟨Real.toNNReal (q.1 : ℝ), ?_, rfl⟩
      change y ≤ β * (Real.toNNReal (q.1 : ℝ) : ℝ) -
        (arrivalCount μ₁ (Real.toNNReal (q.1 : ℝ)) : ℝ)
      rw [Real.coe_toNNReal _ (Rat.cast_nonneg.mpr q.2)]
      exact hq.le
    · exact le_top

/-- Almost-sure measurability of `excursionBelowTimeFrom β y` under `canonicalTwoClassMeasure`. -/
theorem aemeasurable_excursionBelowTimeFrom (lam₁ lam₂ : ℝ≥0)
    {β y : ℝ} (hβ : 0 < β) (hy : 0 ≤ y) :
    AEMeasurable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ excursionBelowTimeFrom β y ω.1)
      (canonicalTwoClassMeasure lam₁ lam₂) := by
  rcases eq_or_lt_of_le hy with rfl | _
  · have hconst : (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ excursionBelowTimeFrom β 0 ω.1) =
        fun _ ↦ 0 := funext fun ω ↦ excursionBelowTimeFrom_nonpos le_rfl
    rw [hconst]
    exact aemeasurable_const
  · let h : Measure ℝ≥0 × Measure ℝ≥0 → ℝ≥0∞ := fun p ↦
      ⨅ q : {q : ℚ // 0 ≤ q},
        if y < β * (q.1 : ℝ) - (arrivalCount p.1 (Real.toNNReal (q.1 : ℝ)) : ℝ)
        then (Real.toNNReal (q.1 : ℝ) : ℝ≥0∞) else ⊤
    have hh_meas : Measurable h := by
      refine Measurable.iInf fun q ↦ ?_
      have hm1 : Measurable (fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦
          β * (q.1 : ℝ) - (arrivalCount p.1 (Real.toNNReal (q.1 : ℝ)) : ℝ)) :=
        measurable_const.sub (Measurable.of_discrete.comp
          ((measurable_arrivalCount (Real.toNNReal (q.1 : ℝ))).comp measurable_fst))
      exact Measurable.ite (measurableSet_lt measurable_const hm1) measurable_const measurable_const
    refine ⟨h, hh_meas, ?_⟩
    filter_upwards [ae_isSimpleDisjointConfig
      (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂)
      (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂)
      (indepFun_canonicalTwoClass lam₁ lam₂)] with ω hcfg
    rcases hcfg with ⟨hlf₁, _, hint₁, _, _, _, _, _, _⟩
    exact (rat_iInf_eq_excursionBelowTimeFrom hint₁ hβ).symm

private theorem excursionBelowTimeFrom_shift_add {μ₁ : Measure ℝ≥0}
    {β y : ℝ} (hβ : 0 < β) {a ε : ℝ≥0} (hβε : β * (ε : ℝ) < y)
    (hzero : μ₁ (Set.Ioc a (a + ε)) = 0) :
    excursionBelowTimeFrom β (y - β * (ε : ℝ)) (shiftMeasure μ₁ (a + ε)) + (ε : ℝ≥0∞) =
      excursionBelowTimeFrom β y (shiftMeasure μ₁ a) := by
  have hcnt_shift (w : ℝ≥0) :
      arrivalCount (shiftMeasure μ₁ (a + ε)) w = arrivalCount (shiftMeasure μ₁ a) (ε + w) := by
    rw [arrivalCount_def, arrivalCount_def, shiftMeasure_Ioc, shiftMeasure_Ioc]
    have hsplit : Set.Ioc a (a + (ε + w)) = Set.Ioc a (a + ε) ∪ Set.Ioc (a + ε) (a + ε + w) := by
      rw [← add_assoc]
      exact (Set.Ioc_union_Ioc_eq_Ioc (le_add_of_nonneg_right ε.coe_nonneg)
        (le_add_of_nonneg_right w.coe_nonneg) :
          Set.Ioc a (a + ε) ∪ Set.Ioc (a + ε) (a + ε + w) = Set.Ioc a (a + ε + w)).symm
    have hs1 : Set.Ioc (0 + (a + ε)) (w + (a + ε)) = Set.Ioc (a + ε) (a + ε + w) := by
      rw [zero_add, add_comm w (a + ε)]
    have hs2 : Set.Ioc (0 + a) (ε + w + a) = Set.Ioc a (a + (ε + w)) := by
      rw [zero_add, add_comm (ε + w) a]
    rw [hs1, hs2, hsplit, measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      hzero, zero_add]
  simp only [excursionBelowTimeFrom_def]
  apply le_antisymm
  · rw [ENNReal.sInf_add]
    refine le_sInf ?_
    rintro z ⟨u, hu, rfl⟩
    by_cases hεu : ε ≤ u
    · let w : ℝ≥0 := u - ε
      have hw_eq : ε + w = u := add_tsub_cancel_of_le hεu
      have hw_mem : y - β * (ε : ℝ) ≤ β * (w : ℝ) -
          (arrivalCount (shiftMeasure μ₁ (a + ε)) w : ℝ) := by
        rw [hcnt_shift w, hw_eq, NNReal.coe_sub hεu]
        have hu' : y ≤ β * (u : ℝ) - (arrivalCount (shiftMeasure μ₁ a) u : ℝ) := hu
        linarith
      calc
        (⨅ b ∈ (↑) '' {w : ℝ≥0 | y - β * (ε : ℝ) ≤ β * (w : ℝ) -
            (arrivalCount (shiftMeasure μ₁ (a + ε)) w : ℝ)}, b + (ε : ℝ≥0∞))
          ≤ (w : ℝ≥0∞) + (ε : ℝ≥0∞) := iInf₂_le (w : ℝ≥0∞) ⟨w, hw_mem, rfl⟩
        _ = (u : ℝ≥0∞) := by rw [← ENNReal.coe_add, add_comm, hw_eq]
    · push Not at hεu
      have hu' : y ≤ β * (u : ℝ) - (arrivalCount (shiftMeasure μ₁ a) u : ℝ) := hu
      have h0le : (0 : ℝ) ≤ arrivalCount (shiftMeasure μ₁ a) u := Nat.cast_nonneg _
      have hβu : β * (u : ℝ) < β * (ε : ℝ) :=
        mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.mpr hεu) hβ
      linarith
  · rw [ENNReal.sInf_add]
    refine le_iInf₂ ?_
    rintro x ⟨w, hw, rfl⟩
    have hu_mem : y ≤ β * ((ε + w : ℝ≥0) : ℝ) -
        (arrivalCount (shiftMeasure μ₁ a) (ε + w) : ℝ) := by
      rw [← hcnt_shift w, NNReal.coe_add]
      have hw' : y - β * (ε : ℝ) ≤ β * (w : ℝ) -
          (arrivalCount (shiftMeasure μ₁ (a + ε)) w : ℝ) := hw
      linarith
    calc
      sInf ((↑) '' {u : ℝ≥0 | y ≤ β * (u : ℝ) - (arrivalCount (shiftMeasure μ₁ a) u : ℝ)})
        ≤ ((ε + w : ℝ≥0) : ℝ≥0∞) := sInf_le ⟨ε + w, hu_mem, rfl⟩
      _ = (w : ℝ≥0∞) + (ε : ℝ≥0∞) := by rw [ENNReal.coe_add, add_comm]

private theorem measurable_comp_nat {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {k : Ω → ℕ} (hk : Measurable k) {f : ℕ → Ω → α} (hf : ∀ m, Measurable (f m)) :
    Measurable (fun ω ↦ f (k ω) ω) := by
  intro s hs
  have heq : (fun ω ↦ f (k ω) ω) ⁻¹' s = ⋃ m : ℕ, {ω | k ω = m} ∩ (f m ⁻¹' s) := by
    ext ω; simp [eq_comm]
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦ (hk (measurableSet_singleton m)).inter (hf m hs)

/-- Almost-sure measurability of `excursionBelowTime β` under `canonicalTwoClassMeasure`. -/
theorem aemeasurable_excursionBelowTime (lam₁ lam₂ : ℝ≥0) {β : ℝ} (hβ : 0 < β) :
    AEMeasurable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ excursionBelowTime β ω.1 ω.2)
      (canonicalTwoClassMeasure lam₁ lam₂) := by
  obtain ⟨g, hg_meas, hg_ae⟩ := aemeasurable_excursionAboveTime lam₁ lam₂ hβ.le
  let F : ℕ → ℕ → Measure ℝ≥0 × Measure ℝ≥0 → ℝ≥0∞ := fun n k p ↦
    let t : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0) ^ n
    let y : ℝ := ((arrivalCount p.1 t + arrivalCount p.2 t : ℕ) : ℝ) - β * (t : ℝ)
    if y ≤ 0 then 0
    else ⨅ q : {q : ℚ // 0 ≤ q},
      if y < β * (q.1 : ℝ) -
        (arrivalCount (shiftMeasure p.1 t) (Real.toNNReal (q.1 : ℝ)) : ℝ)
      then (Real.toNNReal (q.1 : ℝ) : ℝ≥0∞) else ⊤
  have hF_meas (n k : ℕ) : Measurable (F n k) := by
    let t : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0) ^ n
    have hy_meas : Measurable (fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦
        ((arrivalCount p.1 t + arrivalCount p.2 t : ℕ) : ℝ) - β * (t : ℝ)) :=
      (Measurable.of_discrete.comp
        ((measurable_arrivalCount t).comp measurable_fst |>.add
          ((measurable_arrivalCount t).comp measurable_snd))).sub measurable_const
    refine Measurable.ite (hy_meas measurableSet_Iic) measurable_const (Measurable.iInf fun q ↦ ?_)
    have hshift_meas : Measurable (fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦
        (arrivalCount (shiftMeasure p.1 t) (Real.toNNReal (q.1 : ℝ)) : ℝ)) := by
      have heq : (fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦
          (arrivalCount (shiftMeasure p.1 t) (Real.toNNReal (q.1 : ℝ)) : ℝ)) =
          fun p ↦ (⌊(p.1 (Set.Ioc t (Real.toNNReal (q.1 : ℝ) + t))).toNNReal⌋₊ : ℝ) := by
        ext p
        rw [arrivalCount_def, shiftMeasure_Ioc, zero_add]
      rw [heq]
      have hm_ioc := Measure.measurable_coe
        (measurableSet_Ioc (a := t) (b := Real.toNNReal (q.1 : ℝ) + t))
      exact Measurable.of_discrete.comp ((hm_ioc.comp measurable_fst).ennreal_toNNReal.nat_floor)
    exact Measurable.ite (measurableSet_lt hy_meas (measurable_const.sub hshift_meas))
      measurable_const measurable_const
  let B : ℕ → Measure ℝ≥0 × Measure ℝ≥0 → ℝ≥0∞ := fun n p ↦
    if g p = ⊤ then ⊤ else F n ⌈(g p).toReal * (2 : ℝ) ^ n⌉₊ p
  have hB_meas (n : ℕ) : Measurable (B n) := by
    have hk_meas : Measurable (fun p ↦ ⌈(g p).toReal * (2 : ℝ) ^ n⌉₊) :=
      (hg_meas.ennreal_toReal.mul (measurable_const : Measurable fun _ ↦ (2 : ℝ) ^ n)).nat_ceil
    exact Measurable.ite (hg_meas (measurableSet_singleton ⊤)) measurable_const
      (measurable_comp_nat hk_meas (hF_meas n))
  refine aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ (hB_meas n).aemeasurable) ?_
  filter_upwards [hg_ae, ae_isSimpleDisjointConfig
    (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂)
    (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂)
    (indepFun_canonicalTwoClass lam₁ lam₂)] with ω hgω hcfg
  rcases hcfg with ⟨hlf₁, hlf₂, hint₁, hint₂, h0₁, h0₂, hs₁, hs₂, hdisj⟩
  by_cases htop : excursionAboveTime β ω.1 ω.2 = ⊤
  · have hgtop : g ω = ⊤ := hgω.symm ▸ htop
    have hBtop : ∀ n, B n ω = ⊤ := fun n ↦ by simp [B, hgtop]
    simp_rw [hBtop, excursionBelowTime_def, ite_eq_left htop]
    exact tendsto_const_nhds
  · have hgne : g ω ≠ ⊤ := hgω.symm ▸ htop
    set a : ℝ≥0 := (excursionAboveTime β ω.1 ω.2).toNNReal
    have ha_eq : (a : ℝ≥0∞) = excursionAboveTime β ω.1 ω.2 := ENNReal.coe_toNNReal htop
    have hga : (g ω).toReal = (a : ℝ) := by rw [← hgω, ← ha_eq, ENNReal.coe_toReal]
    obtain ⟨ha_pos, hy_mem⟩ := excursionAboveTime_overshoot_mem_Ioo
      ⟨hlf₁, hlf₂, hint₁, hint₂, h0₁, h0₂, hs₁, hs₂, hdisj⟩ hβ htop
    set y : ℝ := ((arrivalCount ω.1 a + arrivalCount ω.2 a : ℕ) : ℝ) - β * (a : ℝ)
    have hy_pos : 0 < y := hy_mem.1
    obtain ⟨δ₁, hδ₁, hc₁⟩ := exists_right_const_arrivalCount hint₁ a
    obtain ⟨δ₂, hδ₂, hc₂⟩ := exists_right_const_arrivalCount hint₂ a
    let δ : ℝ := min (min (δ₁ : ℝ) (δ₂ : ℝ)) (y / (2 * β))
    have hδ_pos : 0 < δ := lt_min (lt_min (NNReal.coe_pos.mpr hδ₁) (NNReal.coe_pos.mpr hδ₂))
      (div_pos hy_pos (mul_pos zero_lt_two hβ))
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
    have h_ev : ∀ n ≥ N, ∃ ε : ℝ≥0, (ε : ℝ) ≤ 1 / ((2 : ℝ) ^ n) ∧
        B n ω + (ε : ℝ≥0∞) = excursionBelowTime β ω.1 ω.2 := by
      intro n hn
      let k : ℕ := ⌈(g ω).toReal * (2 : ℝ) ^ n⌉₊
      let t : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0) ^ n
      have hat : a ≤ t := by
        rw [← NNReal.coe_le_coe]
        push_cast [t]
        rw [le_div_iff₀ (by positivity), ← hga]
        exact Nat.le_ceil _
      let ε : ℝ≥0 := t - a
      have ht_eq : t = a + ε := (add_tsub_cancel_of_le hat).symm
      have hε_bound : (ε : ℝ) ≤ 1 / ((2 : ℝ) ^ n) := by
        rw [NNReal.coe_sub hat]
        have hlt_ceil : (k : ℝ) < (g ω).toReal * (2 : ℝ) ^ n + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg (by rw [hga]; exact a.coe_nonneg) (by positivity))
        have ht_lt : (t : ℝ) < (a : ℝ) + 1 / ((2 : ℝ) ^ n) := by
          push_cast [t]
          rw [div_lt_iff₀ (by positivity), add_mul, one_div_mul_cancel (by positivity), ← hga]
          exact hlt_ceil
        linarith
      have h1_div_le : (1 : ℝ) / ((2 : ℝ) ^ n) < δ := by
        have h1 : n + 1 ≤ 2 ^ n := Nat.lt_pow_self (n := n) (by decide : 1 < 2)
        have h1' : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast h1
        have h2n : (N : ℝ) + 1 ≤ (2 : ℝ) ^ n :=
          le_trans (by exact_mod_cast Nat.add_le_add_right hn 1) h1'
        exact (one_div_le_one_div_of_le (by positivity) h2n).trans_lt hN
      have hε_lt_δ : (ε : ℝ) < δ := hε_bound.trans_lt h1_div_le
      have ht_mem1 : t ∈ Set.Icc a (a + δ₁) := by
        refine ⟨hat, ?_⟩
        rw [← NNReal.coe_le_coe, NNReal.coe_add, ht_eq, NNReal.coe_add]
        linarith [hε_lt_δ.trans_le ((min_le_left _ _).trans (min_le_left _ _))]
      have ht_mem2 : t ∈ Set.Icc a (a + δ₂) := by
        refine ⟨hat, ?_⟩
        rw [← NNReal.coe_le_coe, NNReal.coe_add, ht_eq, NNReal.coe_add]
        linarith [hε_lt_δ.trans_le ((min_le_left _ _).trans (min_le_right _ _))]
      have hcnt1 : arrivalCount ω.1 t = arrivalCount ω.1 a := hc₁ t ht_mem1
      have hcnt2 : arrivalCount ω.2 t = arrivalCount ω.2 a := hc₂ t ht_mem2
      let yn : ℝ := ((arrivalCount ω.1 t + arrivalCount ω.2 t : ℕ) : ℝ) - β * (t : ℝ)
      have hyn_eq : yn = y - β * (ε : ℝ) := by
        dsimp [yn, y]
        rw [hcnt1, hcnt2, NNReal.coe_sub hat]
        ring
      have hβε_lt : β * (ε : ℝ) < y / 2 := by
        have h1 : (ε : ℝ) < y / (2 * β) := hε_lt_δ.trans_le (min_le_right _ _)
        rw [← lt_div_iff₀' hβ]
        exact h1.trans_eq (by ring)
      have hyn_pos : 0 < yn := by linarith
      have hB_eq : B n ω = excursionBelowTimeFrom β yn (shiftMeasure ω.1 t) := by
        dsimp [B]
        rw [ite_eq_right hgne]
        dsimp [F]
        change (if yn ≤ 0 then 0 else _) = _
        rw [ite_eq_right (not_le.mpr hyn_pos)]
        have hcfg_t := isSimpleDisjointConfig_shiftMeasure
          ⟨hlf₁, hlf₂, hint₁, hint₂, h0₁, h0₂, hs₁, hs₂, hdisj⟩ t
        let _ : IsLocallyFiniteMeasure (shiftMeasure ω.1 t) := hcfg_t.1
        exact rat_iInf_eq_excursionBelowTimeFrom hcfg_t.2.2.1 hβ
      have hzero1 : ω.1 (Set.Ioc a (a + ε)) = 0 := by
        have h1 : (arrivalCount ω.1 (a + ε) : ℝ≥0∞) = arrivalCount ω.1 a :=
          congrArg Nat.cast (hc₁ (a + ε) (ht_eq ▸ ht_mem1))
        have hsplit0 : Set.Ioc 0 (a + ε) = Set.Ioc 0 a ∪ Set.Ioc a (a + ε) :=
          (Set.Ioc_union_Ioc_eq_Ioc (bot_le : (0 : ℝ≥0) ≤ a) (le_add_of_nonneg_right ε.coe_nonneg) :
            Set.Ioc 0 a ∪ Set.Ioc a (a + ε) = Set.Ioc 0 (a + ε)).symm
        rw [natCast_arrivalCount_eq hint₁ (a + ε), natCast_arrivalCount_eq hint₁ a, hsplit0,
          measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc] at h1
        have hfin1 : ω.1 (Set.Ioc 0 a) ≠ ∞ :=
          (lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top).ne
        rw [add_comm] at h1
        have hsub := ENNReal.eq_sub_of_add_eq hfin1 h1
        rw [tsub_self] at hsub
        exact hsub
      have hbelow_eq : excursionBelowTime β ω.1 ω.2 =
          excursionBelowTimeFrom β y (shiftMeasure ω.1 a) := by
        rw [excursionBelowTime_def, ite_eq_right htop]
      have hadd_eq : excursionBelowTimeFrom β yn (shiftMeasure ω.1 t) + (ε : ℝ≥0∞) =
          excursionBelowTimeFrom β y (shiftMeasure ω.1 a) := by
        rw [ht_eq, hyn_eq]
        exact excursionBelowTimeFrom_shift_add hβ (by linarith) hzero1
      exact ⟨ε, hε_bound, by rw [hB_eq, hbelow_eq, hadd_eq]⟩
    by_cases hBtop : excursionBelowTime β ω.1 ω.2 = ⊤
    · rw [hBtop]
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      obtain ⟨ε, _, hadd⟩ := h_ev n hn
      rw [hBtop, ENNReal.add_eq_top] at hadd
      exact hadd.resolve_right ENNReal.coe_ne_top
    · set v : ℝ≥0 := (excursionBelowTime β ω.1 ω.2).toNNReal
      have hv_eq : (v : ℝ≥0∞) = excursionBelowTime β ω.1 ω.2 := ENNReal.coe_toNNReal hBtop
      rw [← hv_eq]
      have h_ev' : ∀ᶠ n in atTop,
          (v : ℝ≥0∞) - ENNReal.ofReal (1 / (2 : ℝ) ^ n) ≤ B n ω ∧ B n ω ≤ (v : ℝ≥0∞) := by
        refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        obtain ⟨ε, hεb, hadd⟩ := h_ev n hn
        rw [← hv_eq] at hadd
        have hB_le : B n ω ≤ (v : ℝ≥0∞) := hadd ▸ le_self_add
        have hε_le : (ε : ℝ≥0∞) ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ n) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hεb
        have hB_sub : B n ω = (v : ℝ≥0∞) - (ε : ℝ≥0∞) :=
          ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top hadd
        exact ⟨hB_sub ▸ tsub_le_tsub_left hε_le (v : ℝ≥0∞), hB_le⟩
      have htend_pow : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num) (by norm_num : (1 : ℝ) / 2 < 1)
      have htend_sub : Tendsto (fun n : ℕ ↦ (v : ℝ≥0∞) - ENNReal.ofReal (1 / (2 : ℝ) ^ n))
          atTop (𝓝 (v : ℝ≥0∞)) := by
        simpa using ENNReal.Tendsto.sub tendsto_const_nhds (ENNReal.tendsto_ofReal htend_pow)
          (Or.inl ENNReal.coe_ne_top)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_sub tendsto_const_nhds
        (h_ev'.mono fun _ h ↦ h.1) (h_ev'.mono fun _ h ↦ h.2)

end Papers.arxiv_2403_11443

