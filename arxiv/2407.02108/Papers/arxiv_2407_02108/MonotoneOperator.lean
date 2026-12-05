module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, "Numerical Simulation of
   Polarized Light and Temperature with a Refractive Interface", arXiv:2407.02108,
   https://arxiv.org/abs/2407.02108. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02108.FresnelMonotonicity
public import Papers.arxiv_2407_02108.MomentEquations
public import Papers.arxiv_2407_02108.TempSolverAndNewton

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FinCases

/-!
# Coupled Source-Iteration Operator and Borel Measurability (Section 9.1)

Formalization of the Section 9.1 source-iteration algorithm (`\eqref{lllr}`, `\eqref{getT}`,
"Important Observation") and Borel measurability of the coupled step (`NotesVRRTE3.tex:960-993`)
of Olivier Pironneau, *"Numerical Simulation of Polarized Light and Temperature with a Refractive
Interface"* (`arXiv:2407.02108`), using standard Lean axioms:

1. Coupled operators `sourceFromState`, `sourceFromStateSplit`, `nextIntensity`, `nextTempIoi`,
   `nextTempBand`, `vrrteStep`, and `vrrteIterate`.
2. Equivalence `halfMoment_nextIntensity_eq` (Section 9.1 "Important Observation") and Planck
   equations `nextTempIoi_eq_tildePlanck` / `nextTempBand_eq_tildePlanck`.
3. Joint Borel measurability (`measurable_sourceFromState`, `measurable_nextIntensity`,
   `measurable_nextTempIoi`, and `vrrteStep_measurable`).
-/

public section

namespace Papers.arxiv_2407_02108
noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology Interval

/-! ### 1. Private Measurability Helpers -/

private lemma measurable_rescaledPlanck : Measurable fun p : ℝ × ℝ ↦ rescaledPlanck p.1 p.2 := by
  have heq : (fun p : ℝ × ℝ ↦ rescaledPlanck p.1 p.2) =
      fun p ↦ if 0 < p.2 ∧ 0 < p.1 then p.1 ^ 3 / (Real.exp (p.1 / p.2) - 1) else 0 :=
    funext fun p ↦ rescaledPlanck_apply p.1 p.2
  rw [heq]
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_const measurable_fst))
    ((measurable_fst.pow_const 3).div
      ((Real.continuous_exp.measurable.comp (measurable_fst.div measurable_snd)).sub
        measurable_const)) measurable_const

private lemma measurable_snellCos (r : ℝ) : Measurable (snellCos r) := by
  have heq : snellCos r = fun μ ↦ Real.sqrt (1 - r ^ 2 * (1 - μ ^ 2)) :=
    funext (snellCos_apply r)
  rw [heq]; fun_prop

private lemma measurable_piecewise_index {n : ℝ → ℝ} {nMinus nPlus Y : ℝ}
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus)) :
    Measurable n := by
  have heq : n = fun y ↦ if y < Y then nMinus else if Y < y then nPlus else n Y := by
    ext y; rcases lt_trichotomy y Y with hlt | rfl | hgt
    · simp [hlt, hn.1 y hlt]
    · simp
    · simp [not_lt.mpr hgt.le, hgt, hn.2 y hgt]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private lemma measurable_intervalIntegral_Icc {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {a b : α → ℝ} {f : α → ℝ → E} {Z : ℝ}
    (ha : Measurable a) (hb : Measurable b) (hf : Measurable fun p : α × ℝ ↦ f p.1 p.2) :
    Measurable fun x ↦ if a x ∈ Set.Icc 0 Z ∧ b x ∈ Set.Icc 0 Z ∧ a x ≤ b x then
      ∫ y in (a x)..(b x), f x y else 0 := by
  have hIcc : MeasurableSet (Set.Icc (0 : ℝ) Z) := measurableSet_Icc
  have hint : StronglyMeasurable fun x ↦ ∫ y in Set.Ioc 0 Z,
      (if a x < y ∧ y ≤ b x then f x y else 0) :=
    StronglyMeasurable.integral_prod_right <| Measurable.stronglyMeasurable <|
      Measurable.ite ((measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hb.comp measurable_fst))) hf measurable_const
  have hite : Measurable fun x ↦ if a x ∈ Set.Icc 0 Z ∧ b x ∈ Set.Icc 0 Z ∧ a x ≤ b x then
      ∫ y in Set.Ioc 0 Z, (if a x < y ∧ y ≤ b x then f x y else 0) else 0 :=
    Measurable.ite ((ha hIcc).inter ((hb hIcc).inter (measurableSet_le ha hb)))
      hint.measurable measurable_const
  have heq : (fun x ↦ if a x ∈ Set.Icc 0 Z ∧ b x ∈ Set.Icc 0 Z ∧ a x ≤ b x then
        ∫ y in (a x)..(b x), f x y else 0) =
      fun x ↦ if a x ∈ Set.Icc 0 Z ∧ b x ∈ Set.Icc 0 Z ∧ a x ≤ b x then
        ∫ y in Set.Ioc 0 Z, (if a x < y ∧ y ≤ b x then f x y else 0) else 0 := by
    funext x; split_ifs with h
    · have hsub : Set.Ioc 0 Z ∩ Set.Ioc (a x) (b x) = Set.Ioc (a x) (b x) :=
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc h.1.1 h.2.1.2)
      rw [intervalIntegral.integral_of_le h.2.2, ← hsub, ← setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
      simp [Set.indicator_apply, Set.mem_Ioc]
    · rfl
  rw [heq]; exact hite

private lemma measurable_intervalIntegral_fixed {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {c d : ℝ} (hcd : c ≤ d) {f : α → ℝ → E}
    (hf : Measurable fun p : α × ℝ ↦ f p.1 p.2) :
    Measurable fun x ↦ ∫ y in c..d, f x y := by
  simp_rw [intervalIntegral.integral_of_le hcd]
  exact hf.stronglyMeasurable.integral_prod_right.measurable

private lemma measurable_setIntegral_Ioi {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : α → ℝ → E}
    (hf : Measurable fun p : α × ℝ ↦ f p.1 p.2) :
    Measurable fun x ↦ ∫ y in Set.Ioi (0 : ℝ), f x y :=
  hf.stronglyMeasurable.integral_prod_right.measurable

private lemma measurable_halfMoment_apply {I : ℝ → ℝ → ℝ → Fin 2 → ℝ}
    (hI : Measurable fun p : ℝ × ℝ × ℝ ↦ I p.1 p.2.1 p.2.2) (k : ℕ) :
    Measurable fun p : ℝ × ℝ ↦ halfMoment (I p.1 p.2) k := by
  have hint : Measurable fun p : ℝ × ℝ ↦ ∫ μ' in (-1 : ℝ)..1, μ' ^ k • I p.1 p.2 μ' :=
    measurable_intervalIntegral_fixed (by norm_num : (-1 : ℝ) ≤ 1)
      ((measurable_snd.pow_const k).smul
        (hI.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))))
  have heq : (fun p : ℝ × ℝ ↦ halfMoment (I p.1 p.2) k) =
      fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) • ∫ μ' in (-1 : ℝ)..1, μ' ^ k • I p.1 p.2 μ' :=
    funext fun p ↦ halfMoment_apply (I p.1 p.2) k
  rw [heq]; exact (measurable_const (a := (1 / 2 : ℝ))).smul hint

private lemma measurable_mulVec {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin 2) (Fin 2) ℝ} {v : α → Fin 2 → ℝ}
    (hM : ∀ i j, Measurable fun x ↦ M x i j) (hv : Measurable v) :
    Measurable fun x ↦ M x *ᵥ v x := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ((hM i 0).mul ((measurable_pi_apply 0).comp hv)).add
    ((hM i 1).mul ((measurable_pi_apply 1).comp hv))

/-! ### 2. Coupled Source, Intensity, and Temperature Step Operators (Section 9.1) -/

/-- Source vector `S'(ν, z, μ) = ilIrSource (κ ν z) (a_s ν z) (β ν z) (tildePlanck (n z) ν (T z))
(fun μ' ↦ I ν z μ' 0) (fun μ' ↦ I ν z μ' 1) μ` from the state `(T, I)`. -/
def sourceFromState (κ a_s β : ℝ → ℝ → ℝ) (n T : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → Fin 2 → ℝ) (ν z μ : ℝ) : Fin 2 → ℝ :=
  ilIrSource (κ ν z) (a_s ν z) (β ν z) (tildePlanck (n z) ν (T z))
    (fun μ' ↦ I ν z μ' 0) (fun μ' ↦ I ν z μ' 1) μ

/-- Definitional unfolding of `sourceFromState`. -/
theorem sourceFromState_def : sourceFromState = fun κ a_s β n T I ν z μ ↦
    ilIrSource (κ ν z) (a_s ν z) (β ν z) (tildePlanck (n z) ν (T z))
      (fun μ' ↦ I ν z μ' 0) (fun μ' ↦ I ν z μ' 1) μ := (rfl)

/-- Evaluation formula for `sourceFromState`. -/
@[simp, grind =] theorem sourceFromState_apply (κ a_s β : ℝ → ℝ → ℝ) (n T : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → Fin 2 → ℝ) (ν z μ : ℝ) :
    sourceFromState κ a_s β n T I ν z μ =
      ilIrSource (κ ν z) (a_s ν z) (β ν z) (tildePlanck (n z) ν (T z))
        (fun μ' ↦ I ν z μ' 0) (fun μ' ↦ I ν z μ' 1) μ := (rfl)

/-- Quadratic split `(S'_0(ν, z), S'_2(ν, z))` of `sourceFromState` in `[I_l, I_r]^T` coordinates.
-/
def sourceFromStateSplit (κ a_s β : ℝ → ℝ → ℝ) (n T : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → Fin 2 → ℝ) (ν z : ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  ilIrSourceSplit (κ ν z) (a_s ν z) (β ν z) (tildePlanck (n z) ν (T z))
    (halfMoment (I ν z) 0 0) (halfMoment (I ν z) 2 0) (halfMoment (I ν z) 0 1)

/-- Definitional unfolding of `sourceFromStateSplit`. -/
theorem sourceFromStateSplit_def : sourceFromStateSplit = fun κ a_s β n T I ν z ↦
    ilIrSourceSplit (κ ν z) (a_s ν z) (β ν z) (tildePlanck (n z) ν (T z))
      (halfMoment (I ν z) 0 0) (halfMoment (I ν z) 2 0) (halfMoment (I ν z) 0 1) := (rfl)

/-- Evaluation formula for `sourceFromStateSplit`. -/
@[simp, grind =] theorem sourceFromStateSplit_apply (κ a_s β : ℝ → ℝ → ℝ) (n T : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → Fin 2 → ℝ) (ν z : ℝ) :
    sourceFromStateSplit κ a_s β n T I ν z =
      ilIrSourceSplit (κ ν z) (a_s ν z) (β ν z) (tildePlanck (n z) ν (T z))
        (halfMoment (I ν z) 0 0) (halfMoment (I ν z) 2 0) (halfMoment (I ν z) 0 1) := (rfl)

/-- Equivalence between `sourceFromStateSplit` and `sourceFromState`. -/
theorem sourceFromStateSplit_eq (κ a_s β : ℝ → ℝ → ℝ) (n T : ℝ → ℝ)
    {I : ℝ → ℝ → ℝ → Fin 2 → ℝ} {ν z : ℝ} (hI : IntervalIntegrable (I ν z) volume (-1) 1)
    (μ : ℝ) :
    let sp := sourceFromStateSplit κ a_s β n T I ν z
    sp.1 + (μ ^ 2) • sp.2 = sourceFromState κ a_s β n T I ν z μ :=
  ilIrSourceSplit_eq_ilIrSource (κ ν z) (a_s ν z) (β ν z) (tildePlanck (n z) ν (T z)) hI μ

/-- One radiative-transfer update `\eqref{lllr}` for `[I_l, I_r]^T` gated on
`0 < ν ∧ z ∈ (0, Y) ∪ (Y, Z) ∧ μ ∈ [-1, 1]`. -/
def nextIntensity (nMinus nPlus Y Z : ℝ) (κ a_s β : ℝ → ℝ → ℝ) (n : ℝ → ℝ)
    (I0 IZ : ℝ → ℝ → Fin 2 → ℝ) (T : ℝ → ℝ) (I : ℝ → ℝ → ℝ → Fin 2 → ℝ)
    (ν z μ : ℝ) : Fin 2 → ℝ :=
  if 0 < ν ∧ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z ∧ μ ∈ Set.Icc (-1 : ℝ) 1 then
    let S := sourceFromState κ a_s β n T I ν
    gensolCombined (κ ν) n (I0 ν) (IZ ν) S
      (fresnelJumpIlIr nMinus nPlus (κ ν) (I0 ν) (IZ ν) S Y Z) Y Z z μ
  else 0

/-- Definitional unfolding of `nextIntensity`. -/
theorem nextIntensity_def : nextIntensity = fun nMinus nPlus Y Z κ a_s β n I0 IZ T I ν z μ ↦
    if 0 < ν ∧ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z ∧ μ ∈ Set.Icc (-1 : ℝ) 1 then
      let S := sourceFromState κ a_s β n T I ν
      gensolCombined (κ ν) n (I0 ν) (IZ ν) S
        (fresnelJumpIlIr nMinus nPlus (κ ν) (I0 ν) (IZ ν) S Y Z) Y Z z μ
    else 0 := (rfl)

/-- Evaluation formula for `nextIntensity`. -/
@[simp, grind =] theorem nextIntensity_apply (nMinus nPlus Y Z : ℝ) (κ a_s β : ℝ → ℝ → ℝ)
    (n : ℝ → ℝ) (I0 IZ : ℝ → ℝ → Fin 2 → ℝ) (T : ℝ → ℝ) (I : ℝ → ℝ → ℝ → Fin 2 → ℝ)
    (ν z μ : ℝ) :
    nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T I ν z μ =
      if 0 < ν ∧ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z ∧ μ ∈ Set.Icc (-1 : ℝ) 1 then
        let S := sourceFromState κ a_s β n T I ν
        gensolCombined (κ ν) n (I0 ν) (IZ ν) S
          (fresnelJumpIlIr nMinus nPlus (κ ν) (I0 ν) (IZ ν) S Y Z) Y Z z μ
      else 0 := (rfl)

/-- Half-line temperature update solving `\eqref{getT}` for `T(z)` in `(0, Y) ∪ (Y, Z)`. -/
def nextTempIoi (Y Z : ℝ) (κ a_s : ℝ → ℝ → ℝ) (n : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → Fin 2 → ℝ) (z : ℝ) : ℝ :=
  if z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z then
    solveTempEqIoi (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2)
      (∫ ν in Set.Ioi (0 : ℝ), absorptionCoeff (κ ν z) (a_s ν z) *
        (halfMoment (I ν z) 0 0 + halfMoment (I ν z) 0 1))
  else 0

/-- Definitional unfolding of `nextTempIoi`. -/
theorem nextTempIoi_def : nextTempIoi = fun _Y _Z κ a_s n I z ↦
    if z ∈ Set.Ioo 0 _Y ∪ Set.Ioo _Y _Z then
      solveTempEqIoi (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2)
        (∫ ν in Set.Ioi (0 : ℝ), absorptionCoeff (κ ν z) (a_s ν z) *
          (halfMoment (I ν z) 0 0 + halfMoment (I ν z) 0 1))
    else 0 := (rfl)

/-- Evaluation formula for `nextTempIoi`. -/
@[simp, grind =] theorem nextTempIoi_apply (Y Z : ℝ) (κ a_s : ℝ → ℝ → ℝ) (n : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → Fin 2 → ℝ) (z : ℝ) :
    nextTempIoi Y Z κ a_s n I z =
      if z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z then
        solveTempEqIoi (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2)
          (∫ ν in Set.Ioi (0 : ℝ), absorptionCoeff (κ ν z) (a_s ν z) *
            (halfMoment (I ν z) 0 0 + halfMoment (I ν z) 0 1))
      else 0 := (rfl)

/-- Bounded-band temperature update solving `\eqref{getT}` over `[ν_m, ν_M]`. -/
def nextTempBand (Y Z ν_m ν_M : ℝ) (κ a_s : ℝ → ℝ → ℝ) (n : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → Fin 2 → ℝ) (z : ℝ) : ℝ :=
  if z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z then
    solveTempEq (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2) ν_m ν_M
      (∫ ν in ν_m..ν_M, absorptionCoeff (κ ν z) (a_s ν z) *
        (halfMoment (I ν z) 0 0 + halfMoment (I ν z) 0 1))
  else 0

/-- Definitional unfolding of `nextTempBand`. -/
theorem nextTempBand_def : nextTempBand = fun _Y _Z ν_m ν_M κ a_s n I z ↦
    if z ∈ Set.Ioo 0 _Y ∪ Set.Ioo _Y _Z then
      solveTempEq (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2) ν_m ν_M
        (∫ ν in ν_m..ν_M, absorptionCoeff (κ ν z) (a_s ν z) *
          (halfMoment (I ν z) 0 0 + halfMoment (I ν z) 0 1))
    else 0 := (rfl)

/-- Evaluation formula for `nextTempBand`. -/
@[simp, grind =] theorem nextTempBand_apply (Y Z ν_m ν_M : ℝ) (κ a_s : ℝ → ℝ → ℝ) (n : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → Fin 2 → ℝ) (z : ℝ) :
    nextTempBand Y Z ν_m ν_M κ a_s n I z =
      if z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z then
        solveTempEq (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2) ν_m ν_M
          (∫ ν in ν_m..ν_M, absorptionCoeff (κ ν z) (a_s ν z) *
            (halfMoment (I ν z) 0 0 + halfMoment (I ν z) 0 1))
      else 0 := (rfl)

/-- Coupled one-step source-iteration map `(T, I') ↦ (T_next, I'_next)` of Section 9.1. -/
def vrrteStep (nMinus nPlus Y Z : ℝ) (κ a_s β : ℝ → ℝ → ℝ) (n : ℝ → ℝ)
    (I0 IZ : ℝ → ℝ → Fin 2 → ℝ) (T : ℝ → ℝ) (I : ℝ → ℝ → ℝ → Fin 2 → ℝ) :
    (ℝ → ℝ) × (ℝ → ℝ → ℝ → Fin 2 → ℝ) :=
  let I_next := nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T I
  (nextTempIoi Y Z κ a_s n I_next, I_next)

/-- Definitional unfolding of `vrrteStep`. -/
theorem vrrteStep_def : vrrteStep = fun nMinus nPlus Y Z κ a_s β n I0 IZ T I ↦
    let I_next := nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T I
    (nextTempIoi Y Z κ a_s n I_next, I_next) := (rfl)

/-- Evaluation formula for `vrrteStep`. -/
@[simp, grind =] theorem vrrteStep_apply (nMinus nPlus Y Z : ℝ) (κ a_s β : ℝ → ℝ → ℝ)
    (n : ℝ → ℝ) (I0 IZ : ℝ → ℝ → Fin 2 → ℝ) (T : ℝ → ℝ) (I : ℝ → ℝ → ℝ → Fin 2 → ℝ) :
    vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ T I =
      (nextTempIoi Y Z κ a_s n (nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T I),
        nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T I) := (rfl)

/-- `m`-th iterate of `vrrteStep` starting from `(T₀, I₀)`. -/
def vrrteIterate (nMinus nPlus Y Z : ℝ) (κ a_s β : ℝ → ℝ → ℝ) (n : ℝ → ℝ)
    (I0 IZ : ℝ → ℝ → Fin 2 → ℝ) (T₀ : ℝ → ℝ) (I₀ : ℝ → ℝ → ℝ → Fin 2 → ℝ) :
    ℕ → (ℝ → ℝ) × (ℝ → ℝ → ℝ → Fin 2 → ℝ)
  | 0 => (T₀, I₀)
  | m + 1 =>
    let st := vrrteIterate nMinus nPlus Y Z κ a_s β n I0 IZ T₀ I₀ m
    vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ st.1 st.2

/-- Zeroth iterate of `vrrteIterate`. -/
@[simp, grind =] theorem vrrteIterate_zero (nMinus nPlus Y Z : ℝ) (κ a_s β : ℝ → ℝ → ℝ)
    (n : ℝ → ℝ) (I0 IZ : ℝ → ℝ → Fin 2 → ℝ) (T₀ : ℝ → ℝ) (I₀ : ℝ → ℝ → ℝ → Fin 2 → ℝ) :
    vrrteIterate nMinus nPlus Y Z κ a_s β n I0 IZ T₀ I₀ 0 = (T₀, I₀) := (rfl)

/-- Successor step of `vrrteIterate`. -/
@[simp, grind =] theorem vrrteIterate_succ (nMinus nPlus Y Z : ℝ) (κ a_s β : ℝ → ℝ → ℝ)
    (n : ℝ → ℝ) (I0 IZ : ℝ → ℝ → Fin 2 → ℝ) (T₀ : ℝ → ℝ) (I₀ : ℝ → ℝ → ℝ → Fin 2 → ℝ)
    (m : ℕ) :
    vrrteIterate nMinus nPlus Y Z κ a_s β n I0 IZ T₀ I₀ (m + 1) =
      vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ
        (vrrteIterate nMinus nPlus Y Z κ a_s β n I0 IZ T₀ I₀ m).1
        (vrrteIterate nMinus nPlus Y Z κ a_s β n I0 IZ T₀ I₀ m).2 := (rfl)

/-- Half-line temperature equation `\eqref{getT}` satisfied by `nextTempIoi` in terms of
`tildePlanck`. -/
theorem nextTempIoi_eq_tildePlanck {Y Z : ℝ} {κ a_s : ℝ → ℝ → ℝ} {n : ℝ → ℝ}
    {I : ℝ → ℝ → ℝ → Fin 2 → ℝ} {z : ℝ} (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z)
    (hnz : n z ≠ 0) (hκ_nn : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ absorptionCoeff (κ ν z) (a_s ν z))
    (hκ_pos : 0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)}))
    (h_int : ∀ T : ℝ, 0 ≤ T → IntegrableOn
      (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) * rescaledPlanck ν T) (Set.Ioi (0 : ℝ)))
    (hrhs : 0 ≤ ∫ ν in Set.Ioi (0 : ℝ), absorptionCoeff (κ ν z) (a_s ν z) *
      (halfMoment (I ν z) 0 0 + halfMoment (I ν z) 0 1)) :
    0 ≤ nextTempIoi Y Z κ a_s n I z ∧
      ∫ ν in Set.Ioi (0 : ℝ), absorptionCoeff (κ ν z) (a_s ν z) *
          tildePlanck (n z) ν (nextTempIoi Y Z κ a_s n I z) =
        ∫ ν in Set.Ioi (0 : ℝ), absorptionCoeff (κ ν z) (a_s ν z) *
          (halfMoment (I ν z) 0 0 + halfMoment (I ν z) 0 1) := by
  have hn2_pos : 0 < (n z) ^ 2 := sq_pos_of_ne_zero hnz
  have hsup : {ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2} =
      {ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)} := by
    ext ν; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, div_pos_iff_of_pos_right hn2_pos]
  have hint_div : ∀ T : ℝ, 0 ≤ T → IntegrableOn
      (fun ν ↦ (absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2) * rescaledPlanck ν T)
      (Set.Ioi (0 : ℝ)) := fun T hT ↦ by
    have hdiv := (h_int T hT).div_const ((n z) ^ 2)
    simpa only [IntegrableOn, div_eq_mul_inv, mul_assoc, mul_comm (rescaledPlanck _ T)] using hdiv
  set rhs := ∫ ν in Set.Ioi (0 : ℝ), absorptionCoeff (κ ν z) (a_s ν z) *
    (halfMoment (I ν z) 0 0 + halfMoment (I ν z) 0 1)
  have hspec := solveTempEqIoi_spec
    (κ_a := fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2)
    (fun ν hν ↦ div_nonneg (hκ_nn ν hν) hn2_pos.le) (hsup ▸ hκ_pos) hint_div hrhs
  set T := solveTempEqIoi (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2) rhs
  have hTeq : nextTempIoi Y Z κ a_s n I z = T := by
    rw [nextTempIoi_apply]; simp only [hz, ↓reduceIte]; rfl
  rw [hTeq]; refine ⟨hspec.1, ?_⟩
  rw [planckEmissionIoi_tildePlanck, ← hspec.2, planckEmissionIoi_apply, planckEmissionIoi_apply,
    ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun ν _ ↦ ?_
  rw [mul_div_right_comm]

/-- Bounded-band temperature equation `\eqref{getT}` satisfied by `nextTempBand` in terms of
`tildePlanck`. -/
theorem nextTempBand_eq_tildePlanck {Y Z ν_m ν_M : ℝ} {κ a_s : ℝ → ℝ → ℝ} {n : ℝ → ℝ}
    {I : ℝ → ℝ → ℝ → Fin 2 → ℝ} {z : ℝ} (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z)
    (hνm : 0 < ν_m) (hν : ν_m < ν_M) (hnz : n z ≠ 0)
    (hκ_int : IntervalIntegrable (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z)) volume ν_m ν_M)
    (hκ_nn : ∀ ν ∈ Set.Icc ν_m ν_M, 0 ≤ absorptionCoeff (κ ν z) (a_s ν z))
    (hκ_pos : 0 < ∫ ν in ν_m..ν_M, absorptionCoeff (κ ν z) (a_s ν z))
    (hrhs : 0 ≤ ∫ ν in ν_m..ν_M, absorptionCoeff (κ ν z) (a_s ν z) *
      (halfMoment (I ν z) 0 0 + halfMoment (I ν z) 0 1)) :
    0 ≤ nextTempBand Y Z ν_m ν_M κ a_s n I z ∧
      ∫ ν in ν_m..ν_M, absorptionCoeff (κ ν z) (a_s ν z) *
          tildePlanck (n z) ν (nextTempBand Y Z ν_m ν_M κ a_s n I z) =
        ∫ ν in ν_m..ν_M, absorptionCoeff (κ ν z) (a_s ν z) *
          (halfMoment (I ν z) 0 0 + halfMoment (I ν z) 0 1) := by
  have hn2_pos : 0 < (n z) ^ 2 := sq_pos_of_ne_zero hnz
  set rhs := ∫ ν in ν_m..ν_M, absorptionCoeff (κ ν z) (a_s ν z) *
    (halfMoment (I ν z) 0 0 + halfMoment (I ν z) 0 1)
  have hspec := solveTempEq_spec hνm hν (hκ_int.div_const ((n z) ^ 2))
    (fun ν hν_mem ↦ div_nonneg (hκ_nn ν hν_mem) hn2_pos.le)
    (by rw [intervalIntegral.integral_div]; exact div_pos hκ_pos hn2_pos) hrhs
  set T := solveTempEq (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2) ν_m ν_M rhs
  have hTeq : nextTempBand Y Z ν_m ν_M κ a_s n I z = T := by
    rw [nextTempBand_apply]; simp only [hz, ↓reduceIte]; rfl
  rw [hTeq]; refine ⟨hspec.1, ?_⟩
  rw [planckEmissionIntegral_tildePlanck, ← hspec.2, planckEmissionIntegral_apply,
    planckEmissionIntegral_apply, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun ν _ ↦ ?_
  rw [mul_div_right_comm]

/-- Section 9.1 "Important Observation" (`NotesVRRTE3.tex:987-989`): taking `halfMoment` of
`nextIntensity` equals evaluating `\eqref{JKp}` directly on `sourceFromStateSplit`. -/
theorem halfMoment_nextIntensity_eq {nMinus nPlus Y Z κ₀ CB CS : ℝ}
    {κ a_s β : ℝ → ℝ → ℝ} {n T : ℝ → ℝ} {I0 IZ : ℝ → ℝ → Fin 2 → ℝ}
    {I : ℝ → ℝ → ℝ → Fin 2 → ℝ} {k : ℕ} {ν z : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hν : 0 < ν) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z)
    (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus)) (hk : Even k)
    (hκ₀ : 0 < κ₀) (hκ_lb : ∀ y ∈ Set.Icc 0 Z, κ₀ ≤ κ ν y)
    (hκ_int : IntervalIntegrable (κ ν) volume 0 Z)
    (hI0_m : ∀ i, Measurable (fun μ ↦ I0 ν μ i)) (hIZ_m : ∀ i, Measurable (fun μ ↦ IZ ν μ i))
    (hI0_b : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 ν μ i| ≤ CB)
    (hIZ_b : ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ ν μ i| ≤ CB)
    (hI_int : ∀ z' ∈ Set.Icc 0 Z, IntervalIntegrable (I ν z') volume (-1) 1)
    (hS0_m : ∀ j, AEStronglyMeasurable (fun z' ↦ (sourceFromStateSplit κ a_s β n T I ν z').1 j)
      (volume.restrict (Set.Ioc 0 Z)))
    (hS2_m : ∀ j, AEStronglyMeasurable (fun z' ↦ (sourceFromStateSplit κ a_s β n T I ν z').2 j)
      (volume.restrict (Set.Ioc 0 Z)))
    (hS_b : ∀ z' ∈ Set.Ioc 0 Z, ∀ j,
      |(sourceFromStateSplit κ a_s β n T I ν z').1 j| ≤ CS ∧
        |(sourceFromStateSplit κ a_s β n T I ν z').2 j| ≤ CS) :
    let Xpm := fresnelXDiag (nPlus / nMinus); let Ypm := fresnelYDiag (nPlus / nMinus)
    let Xmp := fresnelXDiag (nMinus / nPlus); let Ymp := fresnelYDiag (nMinus / nPlus)
    let Zk' := fresnelMomentKernel Xpm Ypm Xmp Ymp nMinus nPlus (κ ν) Y Z k
    let α' := fresnelBoundaryMoment Xpm Ypm Xmp Ymp nMinus nPlus (κ ν) (I0 ν) (IZ ν) Y Z k z
    let d0 := directBoundaryMoment (κ ν) n (I0 ν) (IZ ν) Z k z
    let sp := sourceFromStateSplit κ a_s β n T I ν
    ∀ i : Fin 2, halfMoment (nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T I ν z) k i =
      (1 / 2 : ℝ) * (d0 i + α' i) + (1 / 2 : ℝ) * ∫ z' in (0 : ℝ)..Z,
        ((directKernel (κ ν) n k (-1) z z' + Zk' (-1) z z' i i) * (sp z').1 i +
         (directKernel (κ ν) n k 1 z z' + Zk' 1 z z' i i) * (sp z').2 i) := by
  intro Xpm Ypm Xmp Ymp Zk' α' d0 sp i
  have hm : halfMoment (nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T I ν z) k =
      halfMoment (gensolCombined (κ ν) n (I0 ν) (IZ ν) (sourceFromState κ a_s β n T I ν)
        (fresnelJumpIlIr nMinus nPlus (κ ν) (I0 ν) (IZ ν)
          (sourceFromState κ a_s β n T I ν) Y Z) Y Z z) k := by
    simp only [halfMoment_apply]; congr 1
    refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
    simp only [nextIntensity_apply, hν, hz, hμ, and_self, ↓reduceIte]
  rw [hm]
  exact halfMoment_gensolCombined_ilIr_eq hY hYZ hz hnMinus hnPlus hn hk hκ₀ hκ_lb hκ_int
    hI0_m hIZ_m hI0_b hIZ_b (fun z' hz' μ' ↦ (sourceFromStateSplit_eq κ a_s β n T
      (hI_int z' hz') μ').symm) hS0_m hS2_m hS_b i

/-! ### 3. Joint Borel Measurability of the Coupled Operators -/

/-- Joint Borel measurability of `sourceFromState` in `(ν, z, μ)`. -/
theorem measurable_sourceFromState {κ a_s β : ℝ → ℝ → ℝ} {n T : ℝ → ℝ}
    {I : ℝ → ℝ → ℝ → Fin 2 → ℝ}
    (hκ_m : Measurable (Function.uncurry κ)) (ha_m : Measurable (Function.uncurry a_s))
    (hβ_m : Measurable (Function.uncurry β)) (hn_m : Measurable n) (hT_m : Measurable T)
    (hI_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I p.1 p.2.1 p.2.2)) :
    Measurable fun p : ℝ × ℝ × ℝ ↦ sourceFromState κ a_s β n T I p.1 p.2.1 p.2.2 := by
  have hmIl : Measurable (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ I q.1.1 q.1.2.1 q.2 0) :=
    (measurable_pi_apply 0).comp (hI_m.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk measurable_snd)))
  have hmIr : Measurable (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ I q.1.1 q.1.2.1 q.2 1) :=
    (measurable_pi_apply 1).comp (hI_m.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk measurable_snd)))
  have hμ : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ ↦ q.1.2.2 := measurable_fst.snd.snd
  have hμ' : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ ↦ q.2 := measurable_snd
  have hint1 : Measurable fun p : ℝ × ℝ × ℝ ↦ ∫ μ' in (-1 : ℝ)..1,
      ((2 * (1 - μ' ^ 2) * (1 - p.2.2 ^ 2) + μ' ^ 2 * p.2.2 ^ 2) * I p.1 p.2.1 μ' 0 +
        p.2.2 ^ 2 * I p.1 p.2.1 μ' 1) :=
    measurable_intervalIntegral_fixed (by norm_num : (-1 : ℝ) ≤ 1)
      (((measurable_const.mul (measurable_const.sub (hμ'.pow_const 2))).mul
        (measurable_const.sub (hμ.pow_const 2)) |>.add
        ((hμ'.pow_const 2).mul (hμ.pow_const 2)) |>.mul hmIl).add
        ((hμ.pow_const 2).mul hmIr))
  have hint2 : Measurable fun p : ℝ × ℝ × ℝ ↦
      ∫ μ' in (-1 : ℝ)..1, (I p.1 p.2.1 μ' 0 + I p.1 p.2.1 μ' 1) :=
    measurable_intervalIntegral_fixed (by norm_num : (-1 : ℝ) ≤ 1) (hmIl.add hmIr)
  have hint3 : Measurable fun p : ℝ × ℝ × ℝ ↦
      ∫ μ' in (-1 : ℝ)..1, (μ' ^ 2 * I p.1 p.2.1 μ' 0 + I p.1 p.2.1 μ' 1) :=
    measurable_intervalIntegral_fixed (by norm_num : (-1 : ℝ) ≤ 1)
      (((hμ'.pow_const 2).mul hmIl).add hmIr)
  have hκp : Measurable fun p : ℝ × ℝ × ℝ ↦ κ p.1 p.2.1 :=
    hκ_m.comp (measurable_fst.prodMk measurable_snd.fst)
  have hap : Measurable fun p : ℝ × ℝ × ℝ ↦ a_s p.1 p.2.1 :=
    ha_m.comp (measurable_fst.prodMk measurable_snd.fst)
  have hβp : Measurable fun p : ℝ × ℝ × ℝ ↦ β p.1 p.2.1 :=
    hβ_m.comp (measurable_fst.prodMk measurable_snd.fst)
  have hks : Measurable fun p : ℝ × ℝ × ℝ ↦ scatteringCoeff (κ p.1 p.2.1) (a_s p.1 p.2.1) := by
    simp only [scatteringCoeff_def]; exact hκp.mul hap
  have hka : Measurable fun p : ℝ × ℝ × ℝ ↦ absorptionCoeff (κ p.1 p.2.1) (a_s p.1 p.2.1) := by
    simp only [absorptionCoeff_def]; exact hκp.mul (measurable_const.sub hap)
  have hB : Measurable fun p : ℝ × ℝ × ℝ ↦ tildePlanck (n p.2.1) p.1 (T p.2.1) := by
    simp only [tildePlanck_def]
    exact (measurable_rescaledPlanck.comp (measurable_fst.prodMk
      (hT_m.comp measurable_snd.fst))).div ((hn_m.comp measurable_snd.fst).pow_const 2)
  refine measurable_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · simp only [sourceFromState_apply, ilIrSource_apply]
    exact (((measurable_const.mul hβp |>.mul hks).div_const 8).mul hint1 |>.add
      ((((measurable_const.sub hβp).mul hks).div_const 4).mul hint2)).add
      ((hka.div_const 2).mul hB)
  · simp only [sourceFromState_apply, ilIrSource_apply]
    exact (((measurable_const.mul hβp |>.mul hks).div_const 8).mul hint3 |>.add
      ((((measurable_const.sub hβp).mul hks).div_const 4).mul hint2)).add
      ((hka.div_const 2).mul hB)

private lemma measurable_pcBranch {κ a_s β : ℝ → ℝ → ℝ} {n T : ℝ → ℝ}
    {B : ℝ → ℝ → Fin 2 → ℝ} {I : ℝ → ℝ → ℝ → Fin 2 → ℝ}
    (left? : Bool) {Z a b : ℝ} (ha : a ∈ Set.Icc 0 Z) (hab : a ≤ b) (hb : b ∈ Set.Icc 0 Z)
    (hκ_m : Measurable (Function.uncurry κ)) (hS_m : Measurable fun p : ℝ × ℝ × ℝ ↦
      sourceFromState κ a_s β n T I p.1 p.2.1 p.2.2)
    (hB_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ B p.1 p.2 i))
    {η : (ℝ × ℝ × ℝ) → ℝ} (hη_m : Measurable η) :
    Measurable fun p : ℝ × ℝ × ℝ ↦
      if left? then pcBranchBackward (κ p.1) (B p.1)
        (sourceFromState κ a_s β n T I p.1) a b (η p)
      else pcBranchForward (κ p.1) (B p.1)
        (sourceFromState κ a_s β n T I p.1) a b (η p) := by
  have hB' : Measurable fun q : ℝ × ℝ ↦ B q.1 q.2 := measurable_pi_iff.mpr hB_m
  have hdiv : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ ↦ κ q.1.1 q.2 / η q.1 :=
    (hκ_m.comp (measurable_fst.fst.prodMk measurable_snd)).div (hη_m.comp measurable_fst)
  have hdiv' : Measurable fun r : ((ℝ × ℝ × ℝ) × ℝ) × ℝ ↦ κ r.1.1.1 r.2 / η r.1.1 :=
    (hκ_m.comp (measurable_fst.fst.fst.prodMk measurable_snd)).div
      (hη_m.comp measurable_fst.fst)
  have hseg : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ ↦
      if (if left? then a else q.2) ∈ Set.Icc 0 Z ∧
          (if left? then q.2 else b) ∈ Set.Icc 0 Z ∧
          (if left? then a else q.2) ≤ (if left? then q.2 else b) then
        ∫ y in (if left? then a else q.2)..(if left? then q.2 else b),
          κ q.1.1 y / η q.1 else 0 :=
    measurable_intervalIntegral_Icc
      (by cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        first | exact measurable_const | exact measurable_snd)
      (by cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        first | exact measurable_snd | exact measurable_const) hdiv'
  have hint_src : Measurable fun p : ℝ × ℝ × ℝ ↦ ∫ z' in a..b,
      Real.exp (-(if left? then ∫ y in a..z', κ p.1 y / η p
        else ∫ y in z'..b, κ p.1 y / η p)) •
        (if 0 < η p then (η p)⁻¹ • sourceFromState κ a_s β n T I p.1 z' (η p) else 0) := by
    have hfix : Measurable fun p : ℝ × ℝ × ℝ ↦ ∫ z' in a..b,
        Real.exp (-(if (if left? then a else z') ∈ Set.Icc 0 Z ∧
            (if left? then z' else b) ∈ Set.Icc 0 Z ∧
            (if left? then a else z') ≤ (if left? then z' else b) then
          ∫ y in (if left? then a else z')..(if left? then z' else b),
            κ p.1 y / η p else 0)) •
          (if 0 < η p then (η p)⁻¹ • sourceFromState κ a_s β n T I p.1 z' (η p) else 0) :=
      measurable_intervalIntegral_fixed hab <|
        (Real.continuous_exp.measurable.comp hseg.neg).smul <|
          Measurable.ite (measurableSet_lt measurable_const (hη_m.comp measurable_fst))
            ((hη_m.comp measurable_fst).inv.smul
              (hS_m.comp (measurable_fst.fst.prodMk
                (measurable_snd.prodMk (hη_m.comp measurable_fst)))))
            measurable_const
    have heq : (fun p : ℝ × ℝ × ℝ ↦ ∫ z' in a..b,
          Real.exp (-(if left? then ∫ y in a..z', κ p.1 y / η p
            else ∫ y in z'..b, κ p.1 y / η p)) •
            (if 0 < η p then (η p)⁻¹ • sourceFromState κ a_s β n T I p.1 z' (η p) else 0)) =
        fun p : ℝ × ℝ × ℝ ↦ ∫ z' in a..b,
          Real.exp (-(if (if left? then a else z') ∈ Set.Icc 0 Z ∧
              (if left? then z' else b) ∈ Set.Icc 0 Z ∧
              (if left? then a else z') ≤ (if left? then z' else b) then
            ∫ y in (if left? then a else z')..(if left? then z' else b),
              κ p.1 y / η p else 0)) •
            (if 0 < η p then (η p)⁻¹ • sourceFromState κ a_s β n T I p.1 z' (η p) else 0) := by
      funext p; rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      refine setIntegral_congr_fun measurableSet_Ioc fun z' hz' ↦ ?_
      have hzI : z' ∈ Set.Icc 0 Z := ⟨ha.1.trans hz'.1.le, hz'.2.trans hb.2⟩
      cases left?
      · simp only [Bool.false_eq_true, ↓reduceIte, hzI, hb, hz'.2, and_self]
      · simp only [↓reduceIte, hzI, ha, hz'.1.le, and_self]
    rw [heq]; exact hfix
  have hexp_ab : Measurable fun p : ℝ × ℝ × ℝ ↦ Real.exp (-∫ y in a..b, κ p.1 y / η p) :=
    Real.continuous_exp.measurable.comp <| (measurable_intervalIntegral_fixed hab hdiv).neg
  cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte, pcBranchBackward_def,
    pcBranchForward_def]
  · exact (hexp_ab.smul (hB'.comp (measurable_fst.prodMk hη_m))).add hint_src
  · exact (hexp_ab.smul (hB'.comp (measurable_fst.prodMk hη_m.neg))).add hint_src

private lemma measurable_charSnellCos {n : ℝ → ℝ} (hn_m : Measurable n) :
    Measurable fun q : (ℝ × ℝ × ℝ) × ℝ ↦ charSnellCos n q.1.2.1 q.1.2.2 q.2 := by
  have heq : (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ charSnellCos n q.1.2.1 q.1.2.2 q.2) =
      fun q ↦ Real.sqrt (1 - (n q.1.2.1 / n q.2) ^ 2 * (1 - q.1.2.2 ^ 2)) :=
    funext fun q ↦ by simp only [charSnellCos_apply, snellCos_apply]
  rw [heq]
  exact Real.continuous_sqrt.measurable.comp <| measurable_const.sub <|
    (((hn_m.comp measurable_fst.snd.fst).div (hn_m.comp measurable_snd)).pow_const 2).mul
      (measurable_const.sub (measurable_fst.snd.snd.pow_const 2))

private lemma measurable_att_gated {κ : ℝ → ℝ → ℝ} {n : ℝ → ℝ} (Z : ℝ)
    (hκ_m : Measurable (Function.uncurry κ))
    (hn_m : Measurable n) {a b : (ℝ × ℝ × ℝ) → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun p : ℝ × ℝ × ℝ ↦
      if a p ∈ Set.Icc 0 Z ∧ b p ∈ Set.Icc 0 Z ∧ a p ≤ b p then
        attenuation (κ p.1) n p.2.1 p.2.2 (a p) (b p) else 0 := by
  have hcs := measurable_charSnellCos hn_m
  have hdiv : Measurable (Function.uncurry fun (p : ℝ × ℝ × ℝ) (y : ℝ) ↦
      κ p.1 y / charSnellCos n p.2.1 p.2.2 y) :=
    (hκ_m.comp (measurable_fst.fst.prodMk measurable_snd)).div hcs
  have hIcc : MeasurableSet (Set.Icc (0 : ℝ) Z) := measurableSet_Icc
  have hint := Real.continuous_exp.measurable.comp
    (measurable_intervalIntegral_Icc (Z := Z)
      (f := fun (p : ℝ × ℝ × ℝ) (y : ℝ) ↦ κ p.1 y / charSnellCos n p.2.1 p.2.2 y)
      ha hb hdiv).neg
  have hite : Measurable fun p : ℝ × ℝ × ℝ ↦
      if a p ∈ Set.Icc 0 Z ∧ b p ∈ Set.Icc 0 Z ∧ a p ≤ b p then
        Real.exp (-if a p ∈ Set.Icc 0 Z ∧ b p ∈ Set.Icc 0 Z ∧ a p ≤ b p then
          ∫ y in (a p)..(b p), κ p.1 y / charSnellCos n p.2.1 p.2.2 y else 0) else 0 :=
    Measurable.ite ((ha hIcc).inter ((hb hIcc).inter (measurableSet_le ha hb))) hint
      measurable_const
  have heq : (fun p : ℝ × ℝ × ℝ ↦
        if a p ∈ Set.Icc 0 Z ∧ b p ∈ Set.Icc 0 Z ∧ a p ≤ b p then
          attenuation (κ p.1) n p.2.1 p.2.2 (a p) (b p) else 0) =
      fun p : ℝ × ℝ × ℝ ↦
        if a p ∈ Set.Icc 0 Z ∧ b p ∈ Set.Icc 0 Z ∧ a p ≤ b p then
          Real.exp (-if a p ∈ Set.Icc 0 Z ∧ b p ∈ Set.Icc 0 Z ∧ a p ≤ b p then
            ∫ y in (a p)..(b p), κ p.1 y / charSnellCos n p.2.1 p.2.2 y else 0) else 0 := by
    funext p; by_cases h : a p ∈ Set.Icc 0 Z ∧ b p ∈ Set.Icc 0 Z ∧ a p ≤ b p
    · simp only [h, and_self, ↓reduceIte, attenuation_apply]
    · simp only [h, ↓reduceIte]
  rw [heq]; exact hite

private lemma measurable_att_src_integral {κ a_s β : ℝ → ℝ → ℝ} {n T : ℝ → ℝ}
    {I : ℝ → ℝ → ℝ → Fin 2 → ℝ} (left? : Bool) (Z : ℝ)
    (hκ_m : Measurable (Function.uncurry κ)) (hn_m : Measurable n)
    (hS_m : Measurable fun p : ℝ × ℝ × ℝ ↦ sourceFromState κ a_s β n T I p.1 p.2.1 p.2.2) :
    Measurable fun p : ℝ × ℝ × ℝ ↦
      if p.2.1 ∈ Set.Icc 0 Z then
        ∫ z' in (if left? then 0 else p.2.1)..(if left? then p.2.1 else Z),
          attenuation (κ p.1) n p.2.1 p.2.2 (if left? then z' else p.2.1)
            (if left? then p.2.1 else z') •
            charSource n (sourceFromState κ a_s β n T I p.1) p.2.1 p.2.2 z'
      else 0 := by
  have hcs := measurable_charSnellCos hn_m
  have hdiv : Measurable fun r : ((ℝ × ℝ × ℝ) × ℝ) × ℝ ↦
      κ r.1.1.1 r.2 / charSnellCos n r.1.1.2.1 r.1.1.2.2 r.2 :=
    (hκ_m.comp (measurable_fst.fst.fst.prodMk measurable_snd)).div
      (hcs.comp (measurable_fst.fst.prodMk measurable_snd))
  have ha_in : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ ↦ if left? then q.2 else q.1.2.1 := by
    cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact measurable_fst.snd.fst
    · exact measurable_snd
  have hb_in : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ ↦ if left? then q.1.2.1 else q.2 := by
    cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact measurable_snd
    · exact measurable_fst.snd.fst
  have hatt_in : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ ↦
      Real.exp (-(if (if left? then q.2 else q.1.2.1) ∈ Set.Icc 0 Z ∧
          (if left? then q.1.2.1 else q.2) ∈ Set.Icc 0 Z ∧
          (if left? then q.2 else q.1.2.1) ≤ (if left? then q.1.2.1 else q.2) then
        ∫ y in (if left? then q.2 else q.1.2.1)..(if left? then q.1.2.1 else q.2),
          κ q.1.1 y / charSnellCos n q.1.2.1 q.1.2.2 y else 0)) :=
    Real.continuous_exp.measurable.comp (measurable_intervalIntegral_Icc ha_in hb_in hdiv).neg
  have hcsrc : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ ↦
      charSource n (sourceFromState κ a_s β n T I q.1.1) q.1.2.1 q.1.2.2 q.2 := by
    have heq : (fun q : (ℝ × ℝ × ℝ) × ℝ ↦
          charSource n (sourceFromState κ a_s β n T I q.1.1) q.1.2.1 q.1.2.2 q.2) =
        fun q ↦ if 0 < charSnellCos n q.1.2.1 q.1.2.2 q.2 then
          (charSnellCos n q.1.2.1 q.1.2.2 q.2)⁻¹ •
            sourceFromState κ a_s β n T I q.1.1 q.2 (charSnellCos n q.1.2.1 q.1.2.2 q.2) else 0 :=
      funext fun q ↦ charSource_apply _ _ _ _ _
    rw [heq]
    exact Measurable.ite (measurableSet_lt measurable_const hcs)
      (hcs.inv.smul (hS_m.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk hcs))))
      measurable_const
  have ha_out : Measurable fun p : ℝ × ℝ × ℝ ↦ if left? then (0 : ℝ) else p.2.1 := by
    cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact measurable_snd.fst
    · exact measurable_const
  have hb_out : Measurable fun p : ℝ × ℝ × ℝ ↦ if left? then p.2.1 else Z := by
    cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact measurable_const
    · exact measurable_snd.fst
  let G : (ℝ × ℝ × ℝ) → ℝ → Fin 2 → ℝ := fun p z' ↦
    Real.exp (-(if (if left? then z' else p.2.1) ∈ Set.Icc 0 Z ∧
        (if left? then p.2.1 else z') ∈ Set.Icc 0 Z ∧
        (if left? then z' else p.2.1) ≤ (if left? then p.2.1 else z') then
      ∫ y in (if left? then z' else p.2.1)..(if left? then p.2.1 else z'),
        κ p.1 y / charSnellCos n p.2.1 p.2.2 y else 0)) •
      charSource n (sourceFromState κ a_s β n T I p.1) p.2.1 p.2.2 z'
  have hG : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ ↦ G q.1 q.2 := hatt_in.smul hcsrc
  have hout := measurable_intervalIntegral_Icc (Z := Z) (f := G) ha_out hb_out hG
  have hite : Measurable fun p : ℝ × ℝ × ℝ ↦
      if p.2.1 ∈ Set.Icc 0 Z then
        if (if left? then 0 else p.2.1) ∈ Set.Icc 0 Z ∧
            (if left? then p.2.1 else Z) ∈ Set.Icc 0 Z ∧
            (if left? then 0 else p.2.1) ≤ (if left? then p.2.1 else Z) then
          ∫ z' in (if left? then 0 else p.2.1)..(if left? then p.2.1 else Z),
            Real.exp (-(if (if left? then z' else p.2.1) ∈ Set.Icc 0 Z ∧
                (if left? then p.2.1 else z') ∈ Set.Icc 0 Z ∧
                (if left? then z' else p.2.1) ≤ (if left? then p.2.1 else z') then
              ∫ y in (if left? then z' else p.2.1)..(if left? then p.2.1 else z'),
                κ p.1 y / charSnellCos n p.2.1 p.2.2 y else 0)) •
              charSource n (sourceFromState κ a_s β n T I p.1) p.2.1 p.2.2 z' else 0
      else 0 :=
    Measurable.ite (measurable_snd.fst measurableSet_Icc) hout measurable_const
  have heq : (fun p : ℝ × ℝ × ℝ ↦
        if p.2.1 ∈ Set.Icc 0 Z then
          ∫ z' in (if left? then 0 else p.2.1)..(if left? then p.2.1 else Z),
            attenuation (κ p.1) n p.2.1 p.2.2 (if left? then z' else p.2.1)
              (if left? then p.2.1 else z') •
              charSource n (sourceFromState κ a_s β n T I p.1) p.2.1 p.2.2 z'
        else 0) =
      fun p : ℝ × ℝ × ℝ ↦
        if p.2.1 ∈ Set.Icc 0 Z then
          if (if left? then 0 else p.2.1) ∈ Set.Icc 0 Z ∧
              (if left? then p.2.1 else Z) ∈ Set.Icc 0 Z ∧
              (if left? then 0 else p.2.1) ≤ (if left? then p.2.1 else Z) then
            ∫ z' in (if left? then 0 else p.2.1)..(if left? then p.2.1 else Z),
              Real.exp (-(if (if left? then z' else p.2.1) ∈ Set.Icc 0 Z ∧
                  (if left? then p.2.1 else z') ∈ Set.Icc 0 Z ∧
                  (if left? then z' else p.2.1) ≤ (if left? then p.2.1 else z') then
                ∫ y in (if left? then z' else p.2.1)..(if left? then p.2.1 else z'),
                  κ p.1 y / charSnellCos n p.2.1 p.2.2 y else 0)) •
                charSource n (sourceFromState κ a_s β n T I p.1) p.2.1 p.2.2 z' else 0
        else 0 := by
    funext p; by_cases hp : p.2.1 ∈ Set.Icc 0 Z
    · have h0Z : (0 : ℝ) ≤ Z := hp.1.trans hp.2
      have hcond : (if left? then (0 : ℝ) else p.2.1) ∈ Set.Icc 0 Z ∧
          (if left? then p.2.1 else Z) ∈ Set.Icc 0 Z ∧
          (if left? then (0 : ℝ) else p.2.1) ≤ (if left? then p.2.1 else Z) := by
        cases left?
        · exact ⟨hp, ⟨h0Z, le_rfl⟩, hp.2⟩
        · exact ⟨⟨le_rfl, h0Z⟩, hp, hp.1⟩
      simp only [hp, hcond, and_self, ↓reduceIte]
      rw [intervalIntegral.integral_of_le hcond.2.2, intervalIntegral.integral_of_le hcond.2.2]
      refine setIntegral_congr_fun measurableSet_Ioc fun z' hz' ↦ ?_
      have hzI : z' ∈ Set.Icc 0 Z := by
        cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz'
        · exact ⟨hp.1.trans hz'.1.le, hz'.2⟩
        · exact ⟨hz'.1.le, hz'.2.trans hp.2⟩
      have hin : (if left? then z' else p.2.1) ∈ Set.Icc 0 Z ∧
          (if left? then p.2.1 else z') ∈ Set.Icc 0 Z ∧
          (if left? then z' else p.2.1) ≤ (if left? then p.2.1 else z') := by
        cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz' ⊢
        · exact ⟨hp, hzI, hz'.1.le⟩
        · exact ⟨hzI, hp, hz'.2⟩
      simp only [attenuation_apply, hin, and_self, ↓reduceIte]
    · simp only [hp, ↓reduceIte]
  rw [heq]; exact hite

/-- Joint Borel measurability of `nextIntensity` in `(ν, z, μ)`. -/
theorem measurable_nextIntensity {nMinus nPlus Y Z : ℝ}
    {κ a_s β : ℝ → ℝ → ℝ} {n T : ℝ → ℝ} {I0 IZ : ℝ → ℝ → Fin 2 → ℝ}
    {I : ℝ → ℝ → ℝ → Fin 2 → ℝ}
    (hY : 0 < Y) (hYZ : Y < Z)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ_m : Measurable (Function.uncurry κ)) (ha_m : Measurable (Function.uncurry a_s))
    (hβ_m : Measurable (Function.uncurry β))
    (hI0_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ I0 p.1 p.2 i))
    (hIZ_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ IZ p.1 p.2 i))
    (hT_m : Measurable T) (hI_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I p.1 p.2.1 p.2.2)) :
    Measurable fun p : ℝ × ℝ × ℝ ↦
      nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T I p.1 p.2.1 p.2.2 := by
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
  have hm0 : (0 : ℝ) ∈ Set.Icc 0 Z := ⟨le_rfl, h0Z⟩
  have hmY : Y ∈ Set.Icc 0 Z := ⟨hY.le, hYZ.le⟩
  have hmZ : Z ∈ Set.Icc 0 Z := ⟨h0Z, le_rfl⟩
  have hn_m : Measurable n := measurable_piecewise_index hn
  have hS_m := measurable_sourceFromState hκ_m ha_m hβ_m hn_m hT_m hI_m
  have hI0' : Measurable fun q : ℝ × ℝ ↦ I0 q.1 q.2 := measurable_pi_iff.mpr hI0_m
  have hIZ' : Measurable fun q : ℝ × ℝ ↦ IZ q.1 q.2 := measurable_pi_iff.mpr hIZ_m
  have hcs (c : ℝ) : Measurable fun p : ℝ × ℝ × ℝ ↦ charSnellCos n p.2.1 p.2.2 c :=
    (measurable_charSnellCos hn_m).comp (measurable_id.prodMk measurable_const)
  have hca (c : ℝ) : Measurable fun p : ℝ × ℝ × ℝ ↦ charAngle n p.2.1 p.2.2 c := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ charAngle n p.2.1 p.2.2 c) =
        fun p ↦ (if 0 ≤ p.2.2 then (1 : ℝ) else -1) * charSnellCos n p.2.1 p.2.2 c :=
      funext fun p ↦ by simp only [charAngle_apply, charSnellCos_apply]
    rw [heq]
    exact (Measurable.ite (measurableSet_le measurable_const measurable_snd.snd)
      measurable_const measurable_const).mul (hcs c)
  have hηpm : Measurable fun p : ℝ × ℝ × ℝ ↦ snellCos (nPlus / nMinus) p.2.2 :=
    (measurable_snellCos _).comp measurable_snd.snd
  have hηmp : Measurable fun p : ℝ × ℝ × ℝ ↦ snellCos (nMinus / nPlus) (-p.2.2) :=
    (measurable_snellCos _).comp measurable_snd.snd.neg
  have hjump : Measurable fun p : ℝ × ℝ × ℝ ↦ fresnelJumpIlIr nMinus nPlus (κ p.1)
      (I0 p.1) (IZ p.1) (sourceFromState κ a_s β n T I p.1) Y Z p.2.1 p.2.2 := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ fresnelJumpIlIr nMinus nPlus (κ p.1) (I0 p.1) (IZ p.1)
          (sourceFromState κ a_s β n T I p.1) Y Z p.2.1 p.2.2) =
        fun p ↦ if 0 < p.2.2 then
          fresnelXDiag (nPlus / nMinus) p.2.2 *ᵥ
            pcBranchBackward (κ p.1) (IZ p.1) (sourceFromState κ a_s β n T I p.1) Y Z p.2.2 +
          fresnelYDiag (nPlus / nMinus) p.2.2 *ᵥ
            pcBranchForward (κ p.1) (I0 p.1) (sourceFromState κ a_s β n T I p.1) 0 Y
              (snellCos (nPlus / nMinus) p.2.2) -
          pcBranchForward (κ p.1) (I0 p.1) (sourceFromState κ a_s β n T I p.1) 0 Y
            (snellCos (nPlus / nMinus) p.2.2)
        else if p.2.2 < 0 then
          pcBranchBackward (κ p.1) (IZ p.1) (sourceFromState κ a_s β n T I p.1) Y Z
            (snellCos (nMinus / nPlus) (-p.2.2)) -
          fresnelXDiag (nMinus / nPlus) (-p.2.2) *ᵥ
            pcBranchForward (κ p.1) (I0 p.1) (sourceFromState κ a_s β n T I p.1) 0 Y (-p.2.2) -
          fresnelYDiag (nMinus / nPlus) (-p.2.2) *ᵥ
            pcBranchBackward (κ p.1) (IZ p.1) (sourceFromState κ a_s β n T I p.1) Y Z
              (snellCos (nMinus / nPlus) (-p.2.2))
        else 0 := funext fun p ↦ fresnelJumpIlIr_apply _ _ _ _ _ _ _ _ _ _
    rw [heq]
    have hpb1 := measurable_pcBranch true hmY hYZ.le hmZ hκ_m hS_m hIZ_m measurable_snd.snd
    have hpf1 := measurable_pcBranch false hm0 hY.le hmY hκ_m hS_m hI0_m hηpm
    have hpb2 := measurable_pcBranch true hmY hYZ.le hmZ hκ_m hS_m hIZ_m hηmp
    have hpf2 := measurable_pcBranch false hm0 hY.le hmY hκ_m hS_m hI0_m measurable_snd.snd.neg
    simp only [Bool.false_eq_true, ↓reduceIte] at hpb1 hpf1 hpb2 hpf2
    have hpos : Measurable fun p : ℝ × ℝ × ℝ ↦
        fresnelXDiag (nPlus / nMinus) p.2.2 *ᵥ
          pcBranchBackward (κ p.1) (IZ p.1) (sourceFromState κ a_s β n T I p.1) Y Z p.2.2 +
        fresnelYDiag (nPlus / nMinus) p.2.2 *ᵥ
          pcBranchForward (κ p.1) (I0 p.1) (sourceFromState κ a_s β n T I p.1) 0 Y
            (snellCos (nPlus / nMinus) p.2.2) -
        pcBranchForward (κ p.1) (I0 p.1) (sourceFromState κ a_s β n T I p.1) 0 Y
          (snellCos (nPlus / nMinus) p.2.2) :=
      ((measurable_mulVec
          (fun i j ↦ (measurable_fresnelXDiag _ i j).comp measurable_snd.snd) hpb1).add
        (measurable_mulVec (fun i j ↦ (measurable_fresnelYDiag _ i j).comp measurable_snd.snd)
          hpf1)).sub hpf1
    have hneg : Measurable fun p : ℝ × ℝ × ℝ ↦
        pcBranchBackward (κ p.1) (IZ p.1) (sourceFromState κ a_s β n T I p.1) Y Z
          (snellCos (nMinus / nPlus) (-p.2.2)) -
        fresnelXDiag (nMinus / nPlus) (-p.2.2) *ᵥ
          pcBranchForward (κ p.1) (I0 p.1) (sourceFromState κ a_s β n T I p.1) 0 Y (-p.2.2) -
        fresnelYDiag (nMinus / nPlus) (-p.2.2) *ᵥ
          pcBranchBackward (κ p.1) (IZ p.1) (sourceFromState κ a_s β n T I p.1) Y Z
            (snellCos (nMinus / nPlus) (-p.2.2)) :=
      (hpb2.sub (measurable_mulVec
        (fun i j ↦ (measurable_fresnelXDiag _ i j).comp measurable_snd.snd.neg) hpf2)).sub
        (measurable_mulVec (fun i j ↦ (measurable_fresnelYDiag _ i j).comp measurable_snd.snd.neg)
          hpb2)
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd.snd) hpos
      (Measurable.ite (measurableSet_lt measurable_snd.snd measurable_const) hneg measurable_const)
  have ha0z := measurable_att_gated Z hκ_m hn_m (measurable_const (a := (0 : ℝ)))
    measurable_snd.fst
  have hazZ := measurable_att_gated Z hκ_m hn_m measurable_snd.fst (measurable_const (a := Z))
  have haYz := measurable_att_gated Z hκ_m hn_m (measurable_const (a := Y))
    measurable_snd.fst
  have hazY := measurable_att_gated Z hκ_m hn_m measurable_snd.fst (measurable_const (a := Y))
  have hi_pos := measurable_att_src_integral true Z hκ_m hn_m hS_m
  have hi_neg := measurable_att_src_integral false Z hκ_m hn_m hS_m
  simp only [Bool.false_eq_true, ↓reduceIte] at hi_pos hi_neg
  have hS_set : MeasurableSet (Set.Ioo 0 Y ∪ Set.Ioo Y Z) :=
    measurableSet_Ioo.union measurableSet_Ioo
  have hDom : MeasurableSet {p : ℝ × ℝ × ℝ |
      0 < p.1 ∧ p.2.1 ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z ∧ p.2.2 ∈ Set.Icc (-1 : ℝ) 1} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurable_snd.fst hS_set).inter (measurable_snd.snd measurableSet_Icc))
  have hbody : Measurable fun p : ℝ × ℝ × ℝ ↦
      if 0 < p.2.2 then
        (if (0 : ℝ) ∈ Set.Icc 0 Z ∧ p.2.1 ∈ Set.Icc 0 Z ∧ 0 ≤ p.2.1 then
          attenuation (κ p.1) n p.2.1 p.2.2 0 p.2.1 else 0) •
          I0 p.1 (charAngle n p.2.1 p.2.2 0) +
        (if p.2.1 ∈ Set.Icc 0 Z then ∫ z' in (0 : ℝ)..p.2.1,
          attenuation (κ p.1) n p.2.1 p.2.2 z' p.2.1 •
            charSource n (sourceFromState κ a_s β n T I p.1) p.2.1 p.2.2 z' else 0) +
        if Y < p.2.1 then
          (if Y ∈ Set.Icc 0 Z ∧ p.2.1 ∈ Set.Icc 0 Z ∧ Y ≤ p.2.1 then
            attenuation (κ p.1) n p.2.1 p.2.2 Y p.2.1 else 0) •
            fresnelJumpIlIr nMinus nPlus (κ p.1) (I0 p.1) (IZ p.1)
              (sourceFromState κ a_s β n T I p.1) Y Z p.2.1 p.2.2 else 0
      else if p.2.2 < 0 then
        (if p.2.1 ∈ Set.Icc 0 Z ∧ Z ∈ Set.Icc 0 Z ∧ p.2.1 ≤ Z then
          attenuation (κ p.1) n p.2.1 p.2.2 p.2.1 Z else 0) •
          IZ p.1 (charAngle n p.2.1 p.2.2 Z) +
        (if p.2.1 ∈ Set.Icc 0 Z then ∫ z' in p.2.1..Z,
          attenuation (κ p.1) n p.2.1 p.2.2 p.2.1 z' •
            charSource n (sourceFromState κ a_s β n T I p.1) p.2.1 p.2.2 z' else 0) -
        if p.2.1 < Y then
          (if p.2.1 ∈ Set.Icc 0 Z ∧ Y ∈ Set.Icc 0 Z ∧ p.2.1 ≤ Y then
            attenuation (κ p.1) n p.2.1 p.2.2 p.2.1 Y else 0) •
            fresnelJumpIlIr nMinus nPlus (κ p.1) (I0 p.1) (IZ p.1)
              (sourceFromState κ a_s β n T I p.1) Y Z p.2.1 p.2.2 else 0
      else 0 := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_snd.snd) ?_
      (Measurable.ite (measurableSet_lt measurable_snd.snd measurable_const) ?_ measurable_const)
    · exact ((ha0z.smul (hI0'.comp (measurable_fst.prodMk (hca 0)))).add hi_pos).add
        (Measurable.ite (measurableSet_lt measurable_const measurable_snd.fst)
          (haYz.smul hjump) measurable_const)
    · exact ((hazZ.smul (hIZ'.comp (measurable_fst.prodMk (hca Z)))).add hi_neg).sub
        (Measurable.ite (measurableSet_lt measurable_snd.fst measurable_const)
          (hazY.smul hjump) measurable_const)
  have heq : (fun p : ℝ × ℝ × ℝ ↦
        nextIntensity nMinus nPlus Y Z κ a_s β n I0 IZ T I p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦
        if 0 < p.1 ∧ p.2.1 ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z ∧ p.2.2 ∈ Set.Icc (-1 : ℝ) 1 then
          (if 0 < p.2.2 then
            (if (0 : ℝ) ∈ Set.Icc 0 Z ∧ p.2.1 ∈ Set.Icc 0 Z ∧ 0 ≤ p.2.1 then
              attenuation (κ p.1) n p.2.1 p.2.2 0 p.2.1 else 0) •
              I0 p.1 (charAngle n p.2.1 p.2.2 0) +
            (if p.2.1 ∈ Set.Icc 0 Z then ∫ z' in (0 : ℝ)..p.2.1,
              attenuation (κ p.1) n p.2.1 p.2.2 z' p.2.1 •
                charSource n (sourceFromState κ a_s β n T I p.1) p.2.1 p.2.2 z' else 0) +
            if Y < p.2.1 then
              (if Y ∈ Set.Icc 0 Z ∧ p.2.1 ∈ Set.Icc 0 Z ∧ Y ≤ p.2.1 then
                attenuation (κ p.1) n p.2.1 p.2.2 Y p.2.1 else 0) •
                fresnelJumpIlIr nMinus nPlus (κ p.1) (I0 p.1) (IZ p.1)
                  (sourceFromState κ a_s β n T I p.1) Y Z p.2.1 p.2.2 else 0
          else if p.2.2 < 0 then
            (if p.2.1 ∈ Set.Icc 0 Z ∧ Z ∈ Set.Icc 0 Z ∧ p.2.1 ≤ Z then
              attenuation (κ p.1) n p.2.1 p.2.2 p.2.1 Z else 0) •
              IZ p.1 (charAngle n p.2.1 p.2.2 Z) +
            (if p.2.1 ∈ Set.Icc 0 Z then ∫ z' in p.2.1..Z,
              attenuation (κ p.1) n p.2.1 p.2.2 p.2.1 z' •
                charSource n (sourceFromState κ a_s β n T I p.1) p.2.1 p.2.2 z' else 0) -
            if p.2.1 < Y then
              (if p.2.1 ∈ Set.Icc 0 Z ∧ Y ∈ Set.Icc 0 Z ∧ p.2.1 ≤ Y then
                attenuation (κ p.1) n p.2.1 p.2.2 p.2.1 Y else 0) •
                fresnelJumpIlIr nMinus nPlus (κ p.1) (I0 p.1) (IZ p.1)
                  (sourceFromState κ a_s β n T I p.1) Y Z p.2.1 p.2.2 else 0
          else 0) else 0 := by
    funext p; simp only [nextIntensity_apply]
    by_cases hp : 0 < p.1 ∧ p.2.1 ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z ∧ p.2.2 ∈ Set.Icc (-1 : ℝ) 1
    · have hzI : p.2.1 ∈ Set.Icc 0 Z := by
        rcases hp.2.1 with hlt | hgt
        · exact ⟨hlt.1.le, (hlt.2.trans hYZ).le⟩
        · exact ⟨(hY.trans hgt.1).le, hgt.2.le⟩
      simp only [hp, gensolCombined_apply]
      rcases lt_trichotomy p.2.2 0 with hneg | h0 | hpos
      · simp only [not_lt.mpr hneg.le, hneg, ↓reduceIte, hzI, hmZ, hzI.2, hmY, and_self,
          true_and]
        by_cases hlt : p.2.1 < Y
        · simp [hlt, hlt.le]
        · simp [hlt]
      · simp [h0]
      · simp only [hpos, ↓reduceIte, hm0, hzI, hzI.1, hmY, and_self, true_and]
        by_cases hgt : Y < p.2.1
        · simp [hgt, hgt.le]
        · simp [hgt]
    · simp only [hp, ↓reduceIte]
  rw [heq]; exact Measurable.ite hDom hbody measurable_const

/-- Borel measurability of `nextTempIoi` in `z`. -/
theorem measurable_nextTempIoi {nMinus nPlus Y Z : ℝ} {κ a_s : ℝ → ℝ → ℝ} {n : ℝ → ℝ}
    {I : ℝ → ℝ → ℝ → Fin 2 → ℝ}
    (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ_m : Measurable (Function.uncurry κ)) (ha_m : Measurable (Function.uncurry a_s))
    (hκa_nn : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ absorptionCoeff (κ ν z) (a_s ν z))
    (hκa_pos : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)}))
    (h_int : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) * rescaledPlanck ν T)
        (Set.Ioi (0 : ℝ)))
    (hI_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I p.1 p.2.1 p.2.2)) :
    Measurable (nextTempIoi Y Z κ a_s n I) := by
  have hn_m : Measurable n := measurable_piecewise_index hn
  have hS : MeasurableSet (Set.Ioo 0 Y ∪ Set.Ioo Y Z) :=
    measurableSet_Ioo.union measurableSet_Ioo
  have hhm0 : Measurable fun p : ℝ × ℝ ↦ halfMoment (I p.1 p.2) 0 0 + halfMoment (I p.1 p.2) 0 1 :=
    ((measurable_pi_apply 0).comp (measurable_halfMoment_apply hI_m 0)).add
      ((measurable_pi_apply 1).comp (measurable_halfMoment_apply hI_m 0))
  have hka : Measurable fun q : ℝ × ℝ ↦ absorptionCoeff (κ q.2 q.1) (a_s q.2 q.1) := by
    simp only [absorptionCoeff_def]
    exact (hκ_m.comp (measurable_snd.prodMk measurable_fst)).mul
      (measurable_const.sub (ha_m.comp (measurable_snd.prodMk measurable_fst)))
  let rhs : ℝ → ℝ := fun z ↦ ∫ ν in Set.Ioi (0 : ℝ),
    absorptionCoeff (κ ν z) (a_s ν z) * (halfMoment (I ν z) 0 0 + halfMoment (I ν z) 0 1)
  have hrhs_m : Measurable rhs :=
    measurable_setIntegral_Ioi (hka.mul (hhm0.comp (measurable_snd.prodMk measurable_fst)))
  refine measurable_of_Iic fun c ↦ ?_
  change MeasurableSet {z | nextTempIoi Y Z κ a_s n I z ≤ c}
  by_cases hc : c < 0
  · have hemp : {z | nextTempIoi Y Z κ a_s n I z ≤ c} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [nextTempIoi_apply]
      split_ifs
      · exact hc.trans_le (solveTempEqIoi_nonneg _ _)
      · exact hc
    rw [hemp]; exact MeasurableSet.empty
  · have hc0 : 0 ≤ c := le_of_not_gt hc
    let pl : ℝ → ℝ := fun z ↦
      planckEmissionIoi (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2) c
    have hpl_m : Measurable pl := by
      have heq : pl = fun z ↦ ∫ ν in Set.Ioi (0 : ℝ),
          (absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2) * rescaledPlanck ν c :=
        funext fun z ↦ planckEmissionIoi_apply _ _
      rw [heq]
      exact measurable_setIntegral_Ioi <|
        (hka.div ((hn_m.comp measurable_fst).pow_const 2)).mul
          (measurable_rescaledPlanck.comp (measurable_snd.prodMk measurable_const))
    have hset : {z | nextTempIoi Y Z κ a_s n I z ≤ c} =
        (Set.Ioo 0 Y ∪ Set.Ioo Y Z)ᶜ ∪
          ((Set.Ioo 0 Y ∪ Set.Ioo Y Z) ∩ {z | rhs z ≤ pl z}) := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
      by_cases hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z
      · have hnz : n z ≠ 0 := by
          rcases hz with hlt | hgt
          · rw [hn.1 z hlt.2]; exact hnMinus.ne'
          · rw [hn.2 z hgt.1]; exact hnPlus.ne'
        have hn2 : 0 < (n z) ^ 2 := sq_pos_of_ne_zero hnz
        have hsup : {ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2} =
            {ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)} := by
          ext ν; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, div_pos_iff_of_pos_right hn2]
        have hint_div : ∀ T : ℝ, 0 ≤ T → IntegrableOn
            (fun ν ↦ (absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2) * rescaledPlanck ν T)
            (Set.Ioi (0 : ℝ)) := fun T hT ↦ by
          have hdiv := (h_int z hz T hT).div_const ((n z) ^ 2)
          simpa only [IntegrableOn, div_eq_mul_inv, mul_assoc, mul_comm (rescaledPlanck _ T)]
            using hdiv
        have hiff : solveTempEqIoi (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2)
            (rhs z) ≤ c ↔ rhs z ≤ pl z := by
          by_cases hrhs0 : rhs z < 0
          · have hemp : {T : ℝ | 0 ≤ T ∧
                planckEmissionIoi (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2) T =
                  rhs z} = ∅ := by
              ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              intro _ heq
              have hnn := planckEmissionIoi_nonneg
                (fun ν hν ↦ div_nonneg (hκa_nn z hz ν hν) hn2.le) T
              linarith
            have hpl0 : 0 ≤ pl z := planckEmissionIoi_nonneg
              (fun ν hν ↦ div_nonneg (hκa_nn z hz ν hν) hn2.le) c
            rw [solveTempEqIoi_apply, hemp, Real.sInf_empty]
            exact ⟨fun _ ↦ hrhs0.le.trans hpl0, fun _ ↦ hc0⟩
          · have hrhs_nn : 0 ≤ rhs z := le_of_not_gt hrhs0
            have hspec := solveTempEqIoi_spec
              (fun ν hν ↦ div_nonneg (hκa_nn z hz ν hν) hn2.le)
              (hsup ▸ hκa_pos z hz) hint_div hrhs_nn
            have hsm := strictMonoOn_planckEmissionIoi
              (fun ν hν ↦ div_nonneg (hκa_nn z hz ν hν) hn2.le)
              (hsup ▸ hκa_pos z hz) hint_div
            have hle := (hsm.le_iff_le hspec.1 hc0).symm
            rwa [hspec.2] at hle
        have hite : nextTempIoi Y Z κ a_s n I z =
            solveTempEqIoi (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) / (n z) ^ 2) (rhs z) := by
          simp only [nextTempIoi_apply, hz, ↓reduceIte, rhs]
        rw [hite]
        exact ⟨fun h ↦ Or.inr ⟨hz, hiff.mp h⟩,
          fun h ↦ hiff.mpr (h.resolve_left fun hns ↦ hns hz).2⟩
      · have hite : nextTempIoi Y Z κ a_s n I z = 0 := by
          simp only [nextTempIoi_apply, hz, ↓reduceIte]
        rw [hite]
        exact ⟨fun _ ↦ Or.inl hz, fun _ ↦ hc0⟩
    rw [hset]
    exact hS.compl.union (hS.inter (measurableSet_le hrhs_m hpl_m))

/-- Joint Borel measurability of both components of `vrrteStep`. -/
theorem vrrteStep_measurable {nMinus nPlus Y Z : ℝ} {κ a_s β : ℝ → ℝ → ℝ} {n T : ℝ → ℝ}
    {I0 IZ : ℝ → ℝ → Fin 2 → ℝ} {I : ℝ → ℝ → ℝ → Fin 2 → ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ_m : Measurable (Function.uncurry κ)) (ha_m : Measurable (Function.uncurry a_s))
    (hβ_m : Measurable (Function.uncurry β))
    (hI0_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ I0 p.1 p.2 i))
    (hIZ_m : ∀ i, Measurable (fun p : ℝ × ℝ ↦ IZ p.1 p.2 i))
    (hκa_nn : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ absorptionCoeff (κ ν z) (a_s ν z))
    (hκa_pos : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z,
      0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < absorptionCoeff (κ ν z) (a_s ν z)}))
    (h_int : ∀ z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z, ∀ T' : ℝ, 0 ≤ T' →
      IntegrableOn (fun ν ↦ absorptionCoeff (κ ν z) (a_s ν z) * rescaledPlanck ν T')
        (Set.Ioi (0 : ℝ)))
    (hT_m : Measurable T) (hI_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ I p.1 p.2.1 p.2.2)) :
    let st := vrrteStep nMinus nPlus Y Z κ a_s β n I0 IZ T I
    Measurable st.1 ∧ Measurable (fun p : ℝ × ℝ × ℝ ↦ st.2 p.1 p.2.1 p.2.2) := by
  have hInext := measurable_nextIntensity hY hYZ hn hκ_m ha_m hβ_m hI0_m hIZ_m hT_m hI_m
  exact ⟨measurable_nextTempIoi hnMinus hnPlus hn hκ_m ha_m hκa_nn hκa_pos h_int hInext, hInext⟩

end
end Papers.arxiv_2407_02108
