module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Holden, "Some properties of Euler
   capital allocation", arXiv:2405.00606 (v1), https://arxiv.org/abs/2405.00606. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00606.ExpectedShortfallAndCombining
public import Papers.arxiv_2405_00606.EulerAllocation
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Example 3 (Part 2): Discrete Heavy-vs-Light Tail Conflict-of-Interest Witness

This module formalizes a concrete two-asset discrete heavy-vs-light tail witness capturing the
regimes of Section 5, Example 3 of Lars Holden, *Some properties of Euler capital allocation*
(`arXiv:2405.00606v1`), with equal expected return `E[X₁] = E[X₂] = 0.2` and `0.9` probability
of `+0.5`, instantiates `mixedVaRES_conflict_of_interest` at confidence level `α = 0.95` and
portfolio weight `u = 1/2`, and establishes joint non-vacuity of Tasche's RORAC-compatibility
uniqueness theorem `euler_unique_of_rorac_compatible` on `cashFlowES`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_00606

private lemma cdf_map_neg_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (z : ℝ) :
    cdf (P.map (-X)) z = P.real {ω | -X ω ≤ z} := by
  rw [Measure.cdf_map P (-X) hX.neg z]
  rfl

private lemma cashFlowVaR_eq_quantile_neg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    cashFlowVaR P α X = (P.map (-X)).quantile α := by
  rw [cashFlowVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply]

/-! ### Concrete Heavy-vs-Light Tail Witness for Mixed VaR--ES Conflict of Interest -/

section ConflictWitness

/-- Sample space `Fin 2 × Fin 3` for a discrete two-asset heavy-vs-light tail model capturing
the two regimes of Example 3 (`E[X₁] = E[X₂] = 0.2`, `0.9` probability of `+0.5`). -/
abbrev Ex3DiscreteOmega := Fin 2 × Fin 3

/-- Marginal probability measure on `Fin 2` (`0.9` at `0`, `0.1` at `1`). -/
noncomputable def ex3DiscMarg1 : Measure (Fin 2) :=
  (9 / 10 : ℝ≥0∞) • Measure.dirac 0 + (1 / 10 : ℝ≥0∞) • Measure.dirac 1

/-- Definitional equality for `ex3DiscMarg1`. -/
lemma ex3DiscMarg1_def :
    ex3DiscMarg1 = (9 / 10 : ℝ≥0∞) • Measure.dirac 0 + (1 / 10 : ℝ≥0∞) • Measure.dirac 1 := by
  unfold ex3DiscMarg1; rfl

/-- `ex3DiscMarg1` is a probability measure on `Fin 2`. -/
local instance isProbabilityMeasure_ex3DiscMarg1 : IsProbabilityMeasure ex3DiscMarg1 where
  measure_univ := by
    rw [ex3DiscMarg1_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.add_div]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Marginal probability measure on `Fin 3` (`0.90` at `0`, `0.07` at `1`, `0.03` at `2`). -/
noncomputable def ex3DiscMarg2 : Measure (Fin 3) :=
  (9 / 10 : ℝ≥0∞) • Measure.dirac 0 + (7 / 100 : ℝ≥0∞) • Measure.dirac 1 +
    (3 / 100 : ℝ≥0∞) • Measure.dirac 2

/-- Definitional equality for `ex3DiscMarg2`. -/
lemma ex3DiscMarg2_def :
    ex3DiscMarg2 =
      (9 / 10 : ℝ≥0∞) • Measure.dirac 0 + (7 / 100 : ℝ≥0∞) • Measure.dirac 1 +
        (3 / 100 : ℝ≥0∞) • Measure.dirac 2 := by
  unfold ex3DiscMarg2; rfl

/-- `ex3DiscMarg2` is a probability measure on `Fin 3`. -/
local instance isProbabilityMeasure_ex3DiscMarg2 : IsProbabilityMeasure ex3DiscMarg2 where
  measure_univ := by
    rw [ex3DiscMarg2_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    have h1 : (9 / 10 : ℝ≥0∞) + 7 / 100 = 97 / 100 := by
      have h90 : (9 / 10 : ℝ≥0∞) = 90 / 100 := by
        rw [← ENNReal.mul_div_mul_left (9 : ℝ≥0∞) 10 (c := (10 : ℝ≥0∞))
          (by norm_num) (by norm_num)]
        norm_num
      rw [h90, ← ENNReal.add_div]
      norm_num
    rw [h1, ← ENNReal.add_div]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Product probability measure on `Fin 2 × Fin 3` for the Example 3 discrete witness. -/
noncomputable def ex3DiscMeasure : Measure Ex3DiscreteOmega :=
  ex3DiscMarg1.prod ex3DiscMarg2

/-- Definitional equality for `ex3DiscMeasure`. -/
lemma ex3DiscMeasure_def : ex3DiscMeasure = ex3DiscMarg1.prod ex3DiscMarg2 := by
  unfold ex3DiscMeasure; rfl

/-- `ex3DiscMeasure` is a probability measure on `Ex3DiscreteOmega`. -/
local instance isProbabilityMeasure_ex3DiscMeasure : IsProbabilityMeasure ex3DiscMeasure := by
  rw [ex3DiscMeasure_def]
  infer_instance

/-- Light-tailed first asset: `+1/2` with probability `9/10`, `-5/2` with probability `1/10`,
so `E[X₁] = 1/5 = 0.2`. -/
noncomputable def ex3DiscX1 (ω : Ex3DiscreteOmega) : ℝ :=
  if ω.1 = 0 then 1 / 2 else -5 / 2

/-- Definitional equality for `ex3DiscX1`. -/
lemma ex3DiscX1_def : ex3DiscX1 = fun ω : Ex3DiscreteOmega ↦ if ω.1 = 0 then 1 / 2 else -5 / 2 := by
  unfold ex3DiscX1; rfl

/-- Pointwise evaluation of `ex3DiscX1`. -/
@[simp] lemma ex3DiscX1_apply (ω : Ex3DiscreteOmega) :
    ex3DiscX1 ω = if ω.1 = 0 then 1 / 2 else -5 / 2 := by
  unfold ex3DiscX1; rfl

/-- Heavy-tailed second asset: `+1/2` w.p. `9/10`, `0` w.p. `7/100`, `-25/3` w.p. `3/100`,
so `E[X₂] = 1/5 = 0.2`. -/
noncomputable def ex3DiscX2 (ω : Ex3DiscreteOmega) : ℝ :=
  if ω.2 = 0 then 1 / 2 else if ω.2 = 1 then 0 else -25 / 3

/-- Definitional equality for `ex3DiscX2`. -/
lemma ex3DiscX2_def :
    ex3DiscX2 =
      fun ω : Ex3DiscreteOmega ↦ if ω.2 = 0 then 1 / 2 else if ω.2 = 1 then 0 else -25 / 3 := by
  unfold ex3DiscX2; rfl

/-- Pointwise evaluation of `ex3DiscX2`. -/
@[simp] lemma ex3DiscX2_apply (ω : Ex3DiscreteOmega) :
    ex3DiscX2 ω = if ω.2 = 0 then 1 / 2 else if ω.2 = 1 then 0 else -25 / 3 := by
  unfold ex3DiscX2; rfl

/-- `ex3DiscX1` and `ex3DiscX2` are independent under `ex3DiscMeasure`. -/
theorem ex3Disc_indep : ProbabilityTheory.IndepFun ex3DiscX1 ex3DiscX2 ex3DiscMeasure := by
  rw [ex3DiscMeasure_def]
  exact ProbabilityTheory.indepFun_prod
    (X := fun a : Fin 2 ↦ if a = 0 then (1 / 2 : ℝ) else -5 / 2)
    (Y := fun b : Fin 3 ↦ if b = 0 then (1 / 2 : ℝ) else if b = 1 then 0 else -25 / 3)
    Measurable.of_discrete Measurable.of_discrete

private lemma ex3DiscMarg1_singleton (a : Fin 2) :
    ex3DiscMarg1 {a} = if a = 0 then (9 / 10 : ℝ≥0∞) else (1 / 10 : ℝ≥0∞) := by
  rw [ex3DiscMarg1_def]
  fin_cases a <;> simp

private lemma ex3DiscMarg2_singleton (b : Fin 3) :
    ex3DiscMarg2 {b} =
      if b = 0 then (9 / 10 : ℝ≥0∞) else if b = 1 then (7 / 100 : ℝ≥0∞) else (3 / 100 : ℝ≥0∞) := by
  rw [ex3DiscMarg2_def]
  fin_cases b <;> simp

private lemma ex3DiscMeasure_real_singleton (a : Fin 2) (b : Fin 3) :
    ex3DiscMeasure.real {(a, b)} =
      (if a = 0 then (9 / 10 : ℝ) else 1 / 10) *
        (if b = 0 then (9 / 10 : ℝ) else if b = 1 then 7 / 100 else 3 / 100) := by
  have hprod : ({(a, b)} : Set Ex3DiscreteOmega) = ({a} : Set (Fin 2)) ×ˢ ({b} : Set (Fin 3)) := by
    ext ⟨x, y⟩; simp
  rw [measureReal_def, ex3DiscMeasure_def, hprod,
    Measure.prod_prod (s := ({a} : Set (Fin 2))) (t := ({b} : Set (Fin 3))),
    ENNReal.toReal_mul, ex3DiscMarg1_singleton, ex3DiscMarg2_singleton]
  fin_cases a <;> fin_cases b <;> simp [ENNReal.toReal_div]

private lemma ex3DiscMeasure_real_set (s : Set Ex3DiscreteOmega) [DecidablePred (· ∈ s)] :
    ex3DiscMeasure.real s =
      (if (0, 0) ∈ s then 81 / 100 else 0) +
      (if (0, 1) ∈ s then 63 / 1000 else 0) +
      (if (0, 2) ∈ s then 27 / 1000 else 0) +
      (if (1, 0) ∈ s then 9 / 100 else 0) +
      (if (1, 1) ∈ s then 7 / 1000 else 0) +
      (if (1, 2) ∈ s then 3 / 1000 else 0) := by
  have huniv : s = ⋃ ω ∈ Finset.univ.filter (· ∈ s), ({ω} : Set Ex3DiscreteOmega) := by
    ext ω; simp
  have hdisj : (Finset.univ.filter (· ∈ s) : Set Ex3DiscreteOmega).PairwiseDisjoint
      (fun ω : Ex3DiscreteOmega ↦ ({ω} : Set Ex3DiscreteOmega)) := by
    intro x _ y _ hxy; simp [hxy]
  rw [measureReal_def]
  conv_lhs => rw [huniv]
  rw [measure_biUnion_finset hdisj (fun ω _ ↦ measurableSet_singleton ω),
    ENNReal.toReal_sum (fun ω _ ↦ measure_ne_top ex3DiscMeasure {ω}),
    Finset.sum_filter, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, ← measureReal_def,
    ex3DiscMeasure_real_singleton]
  ring

/-- Expected return of `ex3DiscX1` equals `1/5 = 0.2`. -/
theorem ex3Disc_integral_X1 : (∫ ω, ex3DiscX1 ω ∂ex3DiscMeasure) = 1 / 5 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.sum_univ_three, smul_eq_mul, ex3DiscMeasure_real_singleton, ex3DiscX1_apply]
  norm_num

/-- Expected return of `ex3DiscX2` equals `1/5 = 0.2`. -/
theorem ex3Disc_integral_X2 : (∫ ω, ex3DiscX2 ω ∂ex3DiscMeasure) = 1 / 5 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.sum_univ_three, smul_eq_mul, ex3DiscMeasure_real_singleton, ex3DiscX2_apply]
  norm_num

private lemma ex3Disc_sum_ge_iff {c₀₀ c₀₁ c₀₂ c₁₀ c₁₁ c₁₂ τ z : ℝ}
    (h1 : c₀₀ ≤ c₁₀) (h2 : c₀₁ ≤ c₁₀) (h3 : c₁₀ ≤ c₁₁) (h4 : c₁₁ ≤ c₀₂) (h5 : c₀₂ ≤ c₁₂)
    (hτ0 : 95 / 100 ≤ τ) (hτ1 : τ ≤ 1) :
    τ ≤
      (if c₀₀ ≤ z then (81 / 100 : ℝ) else 0) +
      (if c₀₁ ≤ z then (63 / 1000 : ℝ) else 0) +
      (if c₀₂ ≤ z then (27 / 1000 : ℝ) else 0) +
      (if c₁₀ ≤ z then (9 / 100 : ℝ) else 0) +
      (if c₁₁ ≤ z then (7 / 1000 : ℝ) else 0) +
      (if c₁₂ ≤ z then (3 / 1000 : ℝ) else 0) ↔
      (if τ ≤ 963 / 1000 then c₁₀
       else if τ ≤ 970 / 1000 then c₁₁
       else if τ ≤ 997 / 1000 then c₀₂
       else c₁₂) ≤ z := by
  by_cases hz10 : c₁₀ ≤ z
  · have hz00 : c₀₀ ≤ z := h1.trans hz10
    have hz01 : c₀₁ ≤ z := h2.trans hz10
    simp only [hz00, hz01, hz10, ↓reduceIte]
    by_cases hz11 : c₁₁ ≤ z
    · simp only [hz11, ↓reduceIte]
      by_cases hz02 : c₀₂ ≤ z
      · simp only [hz02, ↓reduceIte]
        by_cases hz12 : c₁₂ ≤ z <;> simp only [hz12, ↓reduceIte] <;>
          split_ifs <;> constructor <;> intro h <;> linarith
      · have hz12 : ¬ (c₁₂ ≤ z) := fun h ↦ hz02 (h5.trans h)
        simp only [hz02, hz12, ↓reduceIte]
        split_ifs <;> constructor <;> intro h <;> linarith
    · have hz02 : ¬ (c₀₂ ≤ z) := fun h ↦ hz11 (h4.trans h)
      have hz12 : ¬ (c₁₂ ≤ z) := fun h ↦ hz02 (h5.trans h)
      simp only [hz11, hz02, hz12, ↓reduceIte]
      split_ifs <;> constructor <;> intro h <;> linarith
  · have hz11 : ¬ (c₁₁ ≤ z) := fun h ↦ hz10 (h3.trans h)
    have hz02 : ¬ (c₀₂ ≤ z) := fun h ↦ hz11 (h4.trans h)
    have hz12 : ¬ (c₁₂ ≤ z) := fun h ↦ hz02 (h5.trans h)
    simp only [hz10, hz11, hz02, hz12, ↓reduceIte]
    have h00_le : (if c₀₀ ≤ z then (81 / 100 : ℝ) else 0) ≤ 81 / 100 := by split_ifs <;> norm_num
    have h01_le : (if c₀₁ ≤ z then (63 / 1000 : ℝ) else 0) ≤ 63 / 1000 := by
      split_ifs <;> norm_num
    constructor
    · intro hτ
      linarith
    · intro hle
      exfalso
      split_ifs at hle <;> linarith

private lemma ex3Disc_cdf_le_iff {u : Fin 2 → ℝ}
    (hu0 : |u 0 - 1 / 2| < 1 / 20) (hu1 : |u 1 - 1 / 2| < 1 / 20)
    {τ z : ℝ} (hτ : τ ∈ Set.Icc (95 / 100 : ℝ) 1) :
    τ ≤ cdf (ex3DiscMeasure.map (-(fun ω ↦ u 0 * ex3DiscX1 ω + u 1 * ex3DiscX2 ω))) z ↔
      (if τ ≤ 963 / 1000 then (5 / 2) * u 0 - (1 / 2) * u 1
       else if τ ≤ 970 / 1000 then (5 / 2) * u 0
       else if τ ≤ 997 / 1000 then -(1 / 2) * u 0 + (25 / 3) * u 1
       else (5 / 2) * u 0 + (25 / 3) * u 1) ≤ z := by
  rcases abs_lt.mp hu0 with ⟨hu0_lo, hu0_hi⟩
  rcases abs_lt.mp hu1 with ⟨hu1_lo, hu1_hi⟩
  rcases hτ with ⟨hτ_lo, hτ_hi⟩
  rw [cdf_map_neg_eq Measurable.of_discrete.aemeasurable z, ex3DiscMeasure_real_set]
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [mem_ofPred_eq, ex3DiscX1_apply, ex3DiscX2_apply, ↓reduceIte,
    Fin.isValue, one_ne_zero, h20, h21, add_zero, mul_zero]
  have h10 : -(u 0 * (-5 / 2) + u 1 * (1 / 2)) = (5 / 2) * u 0 - (1 / 2) * u 1 := by ring
  have h11 : -(u 0 * (-5 / 2)) = (5 / 2) * u 0 := by ring
  have h02 : -(u 0 * (1 / 2) + u 1 * (-25 / 3)) = -(1 / 2) * u 0 + (25 / 3) * u 1 := by ring
  have h12 : -(u 0 * (-5 / 2) + u 1 * (-25 / 3)) = (5 / 2) * u 0 + (25 / 3) * u 1 := by ring
  rw [h10, h11, h02, h12]
  exact ex3Disc_sum_ge_iff (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    hτ_lo hτ_hi

private lemma ex3Disc_var_tau_nbhd {u : Fin 2 → ℝ}
    (hu0 : |u 0 - 1 / 2| < 1 / 20) (hu1 : |u 1 - 1 / 2| < 1 / 20)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (95 / 100 : ℝ) 1) :
    portfolioRisk (cashFlowVaR ex3DiscMeasure τ) ![ex3DiscX1, ex3DiscX2] u =
      if τ ≤ 963 / 1000 then (5 / 2) * u 0 - (1 / 2) * u 1
      else if τ ≤ 970 / 1000 then (5 / 2) * u 0
      else if τ ≤ 997 / 1000 then -(1 / 2) * u 0 + (25 / 3) * u 1
      else (5 / 2) * u 0 + (25 / 3) * u 1 := by
  simp only [portfolioRisk_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [cashFlowVaR_eq_quantile_neg, Measure.quantile_def]
  have hset : {z : ℝ | τ ≤
      cdf (ex3DiscMeasure.map (-(fun ω ↦ u 0 * ex3DiscX1 ω + u 1 * ex3DiscX2 ω))) z} =
      Set.Ici
        (if τ ≤ 963 / 1000 then (5 / 2) * u 0 - (1 / 2) * u 1
         else if τ ≤ 970 / 1000 then (5 / 2) * u 0
         else if τ ≤ 997 / 1000 then -(1 / 2) * u 0 + (25 / 3) * u 1
         else (5 / 2) * u 0 + (25 / 3) * u 1) := by
    ext z
    simp only [mem_ofPred_eq, mem_Ici]
    exact ex3Disc_cdf_le_iff hu0 hu1 hτ
  rw [hset, csInf_Ici]

private lemma ex3Disc_var_nbhd {u : Fin 2 → ℝ}
    (hu0 : |u 0 - 1 / 2| < 1 / 20) (hu1 : |u 1 - 1 / 2| < 1 / 20) :
    portfolioRisk (cashFlowVaR ex3DiscMeasure (95 / 100)) ![ex3DiscX1, ex3DiscX2] u =
      (5 / 2) * u 0 - (1 / 2) * u 1 := by
  rw [ex3Disc_var_tau_nbhd hu0 hu1 ⟨le_rfl, by norm_num⟩, ite_eq_left (by norm_num)]

private lemma setIntegral_Ioo_indicator_const {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Ioo (95 / 100 : ℝ) 1) (c : ℝ) :
    (∫ τ in Set.Ioo (95 / 100 : ℝ) 1, s.indicator (fun _ ↦ c) τ) = (volume.real s) * c := by
  rw [setIntegral_indicator hs, Set.inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul]

private lemma ex3Disc_es_nbhd {u : Fin 2 → ℝ}
    (hu0 : |u 0 - 1 / 2| < 1 / 20) (hu1 : |u 1 - 1 / 2| < 1 / 20) :
    portfolioRisk (cashFlowES ex3DiscMeasure (95 / 100)) ![ex3DiscX1, ex3DiscX2] u =
      (22 / 25) * u 0 + (487 / 100) * u 1 := by
  rw [portfolioRisk_apply,
    cashFlowES_eq_integral ex3DiscMeasure ⟨by norm_num, by norm_num⟩ _]
  set c1 : ℝ := (5 / 2) * u 0 - (1 / 2) * u 1
  set c2 : ℝ := (5 / 2) * u 0
  set c3 : ℝ := -(1 / 2) * u 0 + (25 / 3) * u 1
  set c4 : ℝ := (5 / 2) * u 0 + (25 / 3) * u 1
  set s1 : Set ℝ := Set.Ioc (95 / 100) (963 / 1000)
  set s2 : Set ℝ := Set.Ioc (963 / 1000) (970 / 1000)
  set s3 : Set ℝ := Set.Ioc (970 / 1000) (997 / 1000)
  set s4 : Set ℝ := Set.Ioo (997 / 1000) 1
  have hs1_sub : s1 ⊆ Set.Ioo (95 / 100 : ℝ) 1 := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hs2_sub : s2 ⊆ Set.Ioo (95 / 100 : ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hs3_sub : s3 ⊆ Set.Ioo (95 / 100 : ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hs4_sub : s4 ⊆ Set.Ioo (95 / 100 : ℝ) 1 := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  let g : ℝ → ℝ := fun τ ↦
    s1.indicator (fun _ ↦ c1) τ + s2.indicator (fun _ ↦ c2) τ +
      s3.indicator (fun _ ↦ c3) τ + s4.indicator (fun _ ↦ c4) τ
  have hcongr : Set.EqOn
      (fun τ ↦ cashFlowVaR ex3DiscMeasure τ (fun ω ↦ ∑ i, u i * ![ex3DiscX1, ex3DiscX2] i ω))
      g (Set.Ioo (95 / 100 : ℝ) 1) := by
    intro τ hτ
    dsimp only
    have hvar := ex3Disc_var_tau_nbhd hu0 hu1 ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩
    rw [portfolioRisk_apply] at hvar
    rw [hvar]
    simp only [g, s1, s2, s3, s4, Set.indicator_apply, Set.mem_Ioc, Set.mem_Ioo]
    rcases hτ with ⟨hτ1, hτ2⟩
    by_cases h1 : τ ≤ 963 / 1000
    · have h2 : ¬ (963 / 1000 < τ) := not_lt.mpr h1
      have h3 : ¬ (970 / 1000 < τ) := by linarith
      have h4 : ¬ (997 / 1000 < τ) := by linarith
      simp [hτ1, h1, h2, h3, h4]
      dsimp only [c1]; ring
    · have h1' : 963 / 1000 < τ := lt_of_not_ge h1
      by_cases h2 : τ ≤ 970 / 1000
      · have h3 : ¬ (970 / 1000 < τ) := not_lt.mpr h2
        have h4 : ¬ (997 / 1000 < τ) := by linarith
        simp [h1, h1', h2, h3, h4, c2]
      · have h2' : 970 / 1000 < τ := lt_of_not_ge h2
        by_cases h3 : τ ≤ 997 / 1000
        · have h4 : ¬ (997 / 1000 < τ) := not_lt.mpr h3
          simp [h1, h2, h2', h3, h4]
          dsimp only [c3]; ring
        · have h3' : 997 / 1000 < τ := lt_of_not_ge h3
          simp [h1, h2, h3, h3', hτ2, c4]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  have hi1 : IntegrableOn (s1.indicator (fun _ ↦ c1)) (Set.Ioo (95 / 100 : ℝ) 1) :=
    (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).indicator
      measurableSet_Ioc
  have hi2 : IntegrableOn (s2.indicator (fun _ ↦ c2)) (Set.Ioo (95 / 100 : ℝ) 1) :=
    (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).indicator
      measurableSet_Ioc
  have hi3 : IntegrableOn (s3.indicator (fun _ ↦ c3)) (Set.Ioo (95 / 100 : ℝ) 1) :=
    (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).indicator
      measurableSet_Ioc
  have hi4 : IntegrableOn (s4.indicator (fun _ ↦ c4)) (Set.Ioo (95 / 100 : ℝ) 1) :=
    (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).indicator
      measurableSet_Ioo
  have h12 := integral_add hi1 hi2
  have h123 := integral_add (hi1.add hi2) hi3
  have h1234 := integral_add ((hi1.add hi2).add hi3) hi4
  simp only [Pi.add_apply] at h12 h123 h1234
  have hsum : (∫ τ in Set.Ioo (95 / 100 : ℝ) 1, g τ) =
      (∫ τ in Set.Ioo (95 / 100 : ℝ) 1, s1.indicator (fun _ ↦ c1) τ) +
      (∫ τ in Set.Ioo (95 / 100 : ℝ) 1, s2.indicator (fun _ ↦ c2) τ) +
      (∫ τ in Set.Ioo (95 / 100 : ℝ) 1, s3.indicator (fun _ ↦ c3) τ) +
      (∫ τ in Set.Ioo (95 / 100 : ℝ) 1, s4.indicator (fun _ ↦ c4) τ) := by
    dsimp only [g]
    rw [h1234, h123, h12]
  rw [hsum, setIntegral_Ioo_indicator_const measurableSet_Ioc hs1_sub,
    setIntegral_Ioo_indicator_const measurableSet_Ioc hs2_sub,
    setIntegral_Ioo_indicator_const measurableSet_Ioc hs3_sub,
    setIntegral_Ioo_indicator_const measurableSet_Ioo hs4_sub]
  simp only [Real.volume_real_Ioc, Real.volume_real_Ioo, c1, c2, c3, c4]
  norm_num
  ring

private noncomputable def ex3DiscVaRDeriv : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (5 / 2 : ℝ) • ContinuousLinearMap.proj (0 : Fin 2) -
    (1 / 2 : ℝ) • ContinuousLinearMap.proj (1 : Fin 2)

private noncomputable def ex3DiscESDeriv : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (22 / 25 : ℝ) • ContinuousLinearMap.proj (0 : Fin 2) +
    (487 / 100 : ℝ) • ContinuousLinearMap.proj (1 : Fin 2)

private lemma ex3Disc_open_nbhd :
    {u : Fin 2 → ℝ | |u 0 - 1 / 2| < 1 / 20 ∧ |u 1 - 1 / 2| < 1 / 20} ∈
      nhds (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  have hopen : IsOpen {u : Fin 2 → ℝ | |u 0 - 1 / 2| < 1 / 20 ∧ |u 1 - 1 / 2| < 1 / 20} :=
    (isOpen_lt ((continuous_apply 0).sub continuous_const).abs continuous_const).inter
      (isOpen_lt ((continuous_apply 1).sub continuous_const).abs continuous_const)
  refine hopen.mem_nhds ?_
  simp only [mem_ofPred_eq]
  norm_num

private lemma ex3Disc_var_hasFDerivAt :
    HasFDerivAt (portfolioRisk (cashFlowVaR ex3DiscMeasure (95 / 100)) ![ex3DiscX1, ex3DiscX2])
      ex3DiscVaRDeriv (fun _ ↦ 1 / 2) := by
  refine ex3DiscVaRDeriv.hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [ex3Disc_open_nbhd] with u hu
  simp only [ex3DiscVaRDeriv, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact ex3Disc_var_nbhd hu.1 hu.2

private lemma ex3Disc_es_hasFDerivAt :
    HasFDerivAt (portfolioRisk (cashFlowES ex3DiscMeasure (95 / 100)) ![ex3DiscX1, ex3DiscX2])
      ex3DiscESDeriv (fun _ ↦ 1 / 2) := by
  refine ex3DiscESDeriv.hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [ex3Disc_open_nbhd] with u hu
  simp only [ex3DiscESDeriv, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact ex3Disc_es_nbhd hu.1 hu.2

private lemma ex3Disc_portfolioRisk_scale (ρ : (Ex3DiscreteOmega → ℝ) → ℝ) :
    portfolioRisk ρ ![(1 / 2 : ℝ) • ex3DiscX1, (1 / 2 : ℝ) • ex3DiscX2] =
      fun u ↦ portfolioRisk ρ ![ex3DiscX1, ex3DiscX2] (fun i ↦ u i * (1 / 2)) := by
  ext u
  simp only [portfolioRisk_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  congr 1
  ext ω
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private noncomputable def ex3DiscScaleMap : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)

private lemma ex3DiscScaleMap_ones :
    ex3DiscScaleMap (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  ext i
  simp [ex3DiscScaleMap]

private lemma ex3Disc_var_W_hasFDerivAt :
    HasFDerivAt
      (portfolioRisk (cashFlowVaR ex3DiscMeasure (95 / 100))
        ![(1 / 2 : ℝ) • ex3DiscX1, (1 / 2 : ℝ) • ex3DiscX2])
      (ex3DiscVaRDeriv.comp ex3DiscScaleMap) (fun _ ↦ 1) := by
  rw [ex3Disc_portfolioRisk_scale]
  have hbase := ex3Disc_var_hasFDerivAt
  rw [← ex3DiscScaleMap_ones] at hbase
  have hcomp := hbase.comp (fun _ : Fin 2 ↦ (1 : ℝ)) ex3DiscScaleMap.hasFDerivAt
  convert hcomp using 1
  ext u
  simp [ex3DiscScaleMap, mul_comm]

private lemma ex3Disc_es_W_hasFDerivAt :
    HasFDerivAt
      (portfolioRisk (cashFlowES ex3DiscMeasure (95 / 100))
        ![(1 / 2 : ℝ) • ex3DiscX1, (1 / 2 : ℝ) • ex3DiscX2])
      (ex3DiscESDeriv.comp ex3DiscScaleMap) (fun _ ↦ 1) := by
  rw [ex3Disc_portfolioRisk_scale]
  have hbase := ex3Disc_es_hasFDerivAt
  rw [← ex3DiscScaleMap_ones] at hbase
  have hcomp := hbase.comp (fun _ : Fin 2 ↦ (1 : ℝ)) ex3DiscScaleMap.hasFDerivAt
  convert hcomp using 1
  ext u
  simp [ex3DiscScaleMap, mul_comm]

/-- Portfolio `95%`-VaR at equal weights `(1/2, 1/2)` in the Example 3 witness equals `1`. -/
theorem ex3Disc_var_W :
    cashFlowVaR ex3DiscMeasure (95 / 100)
        (portfolio ![(1 / 2 : ℝ) • ex3DiscX1, (1 / 2 : ℝ) • ex3DiscX2]) = 1 := by
  have h := ex3Disc_var_nbhd (u := fun _ ↦ 1 / 2) (by norm_num) (by norm_num)
  rw [portfolioRisk_apply] at h
  convert h using 2
  · ext ω
    simp [portfolio_apply, Fin.sum_univ_two]
  · norm_num

/-- Portfolio `95%`-ES at equal weights `(1/2, 1/2)` in the Example 3 witness equals `23/8`. -/
theorem ex3Disc_es_W :
    cashFlowES ex3DiscMeasure (95 / 100)
        (portfolio ![(1 / 2 : ℝ) • ex3DiscX1, (1 / 2 : ℝ) • ex3DiscX2]) = 23 / 8 := by
  have h := ex3Disc_es_nbhd (u := fun _ ↦ 1 / 2) (by norm_num) (by norm_num)
  rw [portfolioRisk_apply] at h
  convert h using 2
  · ext ω
    simp [portfolio_apply, Fin.sum_univ_two]
  · norm_num

/-- VaR Euler allocation to asset `0` at `(1/2, 1/2)` equals `5/4`. -/
theorem ex3Disc_euler_var_0 :
    eulerAllocation (cashFlowVaR ex3DiscMeasure (95 / 100))
        ![(1 / 2 : ℝ) • ex3DiscX1, (1 / 2 : ℝ) • ex3DiscX2] 0 = 5 / 4 := by
  rw [eulerAllocation_apply, ex3Disc_var_W_hasFDerivAt.fderiv]
  simp [ex3DiscVaRDeriv, ex3DiscScaleMap]
  norm_num

/-- VaR Euler allocation to asset `1` at `(1/2, 1/2)` equals `-1/4`. -/
theorem ex3Disc_euler_var_1 :
    eulerAllocation (cashFlowVaR ex3DiscMeasure (95 / 100))
        ![(1 / 2 : ℝ) • ex3DiscX1, (1 / 2 : ℝ) • ex3DiscX2] 1 = -1 / 4 := by
  rw [eulerAllocation_apply, ex3Disc_var_W_hasFDerivAt.fderiv]
  simp [ex3DiscVaRDeriv, ex3DiscScaleMap]
  norm_num

/-- ES Euler allocation to asset `0` at `(1/2, 1/2)` equals `11/25`. -/
theorem ex3Disc_euler_es_0 :
    eulerAllocation (cashFlowES ex3DiscMeasure (95 / 100))
        ![(1 / 2 : ℝ) • ex3DiscX1, (1 / 2 : ℝ) • ex3DiscX2] 0 = 11 / 25 := by
  rw [eulerAllocation_apply, ex3Disc_es_W_hasFDerivAt.fderiv]
  simp [ex3DiscESDeriv, ex3DiscScaleMap]
  norm_num

/-- ES Euler allocation to asset `1` at `(1/2, 1/2)` equals `487/200`. -/
theorem ex3Disc_euler_es_1 :
    eulerAllocation (cashFlowES ex3DiscMeasure (95 / 100))
        ![(1 / 2 : ℝ) • ex3DiscX1, (1 / 2 : ℝ) • ex3DiscX2] 1 = 487 / 200 := by
  rw [eulerAllocation_apply, ex3Disc_es_W_hasFDerivAt.fderiv]
  simp [ex3DiscESDeriv, ex3DiscScaleMap]
  norm_num

/-- Concrete instantiation of `mixedVaRES_conflict_of_interest` on the heavy-vs-light tail
Example 3 witness: under `mixedVaRESAllocation`, asset 1 has strictly lower allocated RORAC than
the portfolio and asset 0 has strictly higher allocated RORAC than the portfolio, yet RORAC
compatibility fails for asset 0. -/
theorem ex3Disc_conflict_of_interest :
    let W : Fin 2 → Ex3DiscreteOmega → ℝ :=
      ![(1 / 2 : ℝ) • ex3DiscX1, (1 / 2 : ℝ) • ex3DiscX2]
    allocatedRorac ex3DiscMeasure (mixedVaRESAllocation ex3DiscMeasure (95 / 100)) W 1 <
        portfolioRorac ex3DiscMeasure (cashFlowVaR ex3DiscMeasure (95 / 100)) (portfolio W) ∧
      portfolioRorac ex3DiscMeasure (cashFlowVaR ex3DiscMeasure (95 / 100)) (portfolio W) <
        allocatedRorac ex3DiscMeasure (mixedVaRESAllocation ex3DiscMeasure (95 / 100)) W 0 ∧
      ¬ IsRoracCompatible ex3DiscMeasure (cashFlowVaR ex3DiscMeasure (95 / 100))
        (mixedVaRESAllocation ex3DiscMeasure (95 / 100)) W 0 := by
  have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have h := mixedVaRES_conflict_of_interest (P := ex3DiscMeasure) (α := 95 / 100) (u := 1 / 2)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    Integrable.of_finite Integrable.of_finite
    (ex3Disc_integral_X1.trans ex3Disc_integral_X2.symm)
    (by rw [ex3Disc_integral_X1]; norm_num)
    (by rw [hhalf]; exact ex3Disc_var_W_hasFDerivAt.differentiableAt)
    (by rw [hhalf]; exact ex3Disc_es_W_hasFDerivAt.differentiableAt)
    (by rw [hhalf, ex3Disc_var_W]; norm_num)
    (by rw [hhalf, ex3Disc_es_W]; norm_num)
    (by rw [hhalf, ex3Disc_euler_es_0]; norm_num)
    (by rw [hhalf, ex3Disc_euler_es_0, ex3Disc_euler_es_1]; norm_num)
    (by rw [hhalf, ex3Disc_euler_var_1, ex3Disc_euler_var_0]; norm_num)
  simpa only [hhalf] using h

/-- Joint non-vacuity and concrete instantiation of `euler_unique_of_rorac_compatible` on
nonlinear coherent `cashFlowES ex3DiscMeasure (95 / 100)`: verifies that `eulerAllocation`
satisfies all shift and bidirectional RORAC-compatibility hypotheses jointly on `W`, and that any
allocation satisfying those hypotheses must assign `11 / 25` to asset `0`. -/
theorem ex3Disc_rorac_uniqueness_witness :
    let W : Fin 2 → Ex3DiscreteOmega → ℝ :=
      ![(1 / 2 : ℝ) • ex3DiscX1, (1 / 2 : ℝ) • ex3DiscX2]
    let ρ : (Ex3DiscreteOmega → ℝ) → ℝ := cashFlowES ex3DiscMeasure (95 / 100)
    (0 < eulerAllocation ρ W 0 ∧ 0 < ρ (portfolio W) ∧
      0 < (∫ ω, W 0 ω ∂ex3DiscMeasure) + eulerAllocation ρ W 0 ∧
      0 < (∫ ω, portfolio W ω ∂ex3DiscMeasure) + ρ (portfolio W)) ∧
      (∀ alloc : (Fin 2 → Ex3DiscreteOmega → ℝ) → Fin 2 → ℝ,
        0 < alloc W 0 → 0 < (∫ ω, W 0 ω ∂ex3DiscMeasure) + alloc W 0 →
        (∀ c₁ : ℝ, 0 ≤ c₁ →
          c₁ < min (eulerAllocation ρ W 0) (min (alloc W 0) (ρ (portfolio W))) →
          alloc (Function.update W 0 (fun ω ↦ W 0 ω + c₁)) 0 = alloc W 0 - c₁) →
        (∀ c₁ : ℝ, 0 ≤ c₁ →
          c₁ < min (eulerAllocation ρ W 0) (min (alloc W 0) (ρ (portfolio W))) →
          let X₁ := Function.update W 0 (fun ω ↦ W 0 ω + c₁)
          ∀ c₂ : ℝ, c₂ < ρ (portfolio X₁) →
            alloc (Function.update X₁ 1 (fun ω ↦ X₁ 1 ω + c₂)) 0 = alloc X₁ 0) →
        (∀ c₁ : ℝ, 0 ≤ c₁ →
          c₁ < min (eulerAllocation ρ W 0) (min (alloc W 0) (ρ (portfolio W))) →
          let X₁ := Function.update W 0 (fun ω ↦ W 0 ω + c₁)
          ∀ c₂ : ℝ, c₂ < ρ (portfolio X₁) →
            IsBidirectionalRoracCompatible ex3DiscMeasure ρ alloc
              (Function.update X₁ 1 (fun ω ↦ X₁ 1 ω + c₂)) 0) →
        alloc W 0 = 11 / 25) ∧
      (∃ alloc : (Fin 2 → Ex3DiscreteOmega → ℝ) → Fin 2 → ℝ,
        0 < alloc W 0 ∧ 0 < (∫ ω, W 0 ω ∂ex3DiscMeasure) + alloc W 0 ∧
        (∀ c₁ : ℝ, 0 ≤ c₁ →
          c₁ < min (eulerAllocation ρ W 0) (min (alloc W 0) (ρ (portfolio W))) →
          alloc (Function.update W 0 (fun ω ↦ W 0 ω + c₁)) 0 = alloc W 0 - c₁) ∧
        (∀ c₁ : ℝ, 0 ≤ c₁ →
          c₁ < min (eulerAllocation ρ W 0) (min (alloc W 0) (ρ (portfolio W))) →
          let X₁ := Function.update W 0 (fun ω ↦ W 0 ω + c₁)
          ∀ c₂ : ℝ, c₂ < ρ (portfolio X₁) →
            alloc (Function.update X₁ 1 (fun ω ↦ X₁ 1 ω + c₂)) 0 = alloc X₁ 0) ∧
        (∀ c₁ : ℝ, 0 ≤ c₁ →
          c₁ < min (eulerAllocation ρ W 0) (min (alloc W 0) (ρ (portfolio W))) →
          let X₁ := Function.update W 0 (fun ω ↦ W 0 ω + c₁)
          ∀ c₂ : ℝ, c₂ < ρ (portfolio X₁) →
            IsBidirectionalRoracCompatible ex3DiscMeasure ρ alloc
              (Function.update X₁ 1 (fun ω ↦ X₁ 1 ω + c₂)) 0) ∧
        alloc W 0 = 11 / 25) := by
  dsimp only
  let W : Fin 2 → Ex3DiscreteOmega → ℝ :=
    ![(1 / 2 : ℝ) • ex3DiscX1, (1 / 2 : ℝ) • ex3DiscX2]
  let ρ : (Ex3DiscreteOmega → ℝ) → ℝ := cashFlowES ex3DiscMeasure (95 / 100)
  let V : Set (Ex3DiscreteOmega → ℝ) := {Y | Integrable Y ex3DiscMeasure}
  have hcoh := cashFlowES_isCashFlowCoherent (P := ex3DiscMeasure) (α := 95 / 100)
    ⟨by norm_num, by norm_num⟩
  have htrans : IsCashFlowTranslationInvariant V ρ :=
    (isCashFlowCoherent_iff.mp hcoh).2.2.2
  have hV_const : ∀ Z ∈ V, ∀ c : ℝ, (fun ω ↦ Z ω + c) ∈ V := fun _ _ _ ↦ Integrable.of_finite
  have hspan : ∀ u : Fin 2 → ℝ, (fun ω ↦ ∑ k : Fin 2, u k * W k ω) ∈ V :=
    fun _ ↦ Integrable.of_finite
  have hInt : ∀ k : Fin 2, Integrable (W k) ex3DiscMeasure := fun _ ↦ Integrable.of_finite
  have hdiff : DifferentiableAt ℝ (portfolioRisk ρ W) (fun _ ↦ 1) :=
    ex3Disc_es_W_hasFDerivAt.differentiableAt
  have he_eq : eulerAllocation ρ W 0 = 11 / 25 := ex3Disc_euler_es_0
  have hρ_eq : ρ (portfolio W) = 23 / 8 := ex3Disc_es_W
  have he_pos : 0 < eulerAllocation ρ W 0 := by rw [he_eq]; norm_num
  have hρ_pos : 0 < ρ (portfolio W) := by rw [hρ_eq]; norm_num
  have hEW0 : (∫ ω, W 0 ω ∂ex3DiscMeasure) = 1 / 10 := by
    have h0 : W 0 = fun ω ↦ (1 / 2 : ℝ) * ex3DiscX1 ω := rfl
    rw [h0, integral_const_mul, ex3Disc_integral_X1]
    norm_num
  have hEW : (∫ ω, portfolio W ω ∂ex3DiscMeasure) = 1 / 5 := by
    have hp : portfolio W = fun ω ↦ (1 / 2 : ℝ) * ex3DiscX1 ω + (1 / 2 : ℝ) * ex3DiscX2 ω := by
      ext ω; simp [W, portfolio_apply, Fin.sum_univ_two]
    rw [hp, integral_add (Integrable.const_mul Integrable.of_finite _)
        (Integrable.const_mul Integrable.of_finite _),
      integral_const_mul, integral_const_mul, ex3Disc_integral_X1, ex3Disc_integral_X2]
    norm_num
  have hμe_pos : 0 < (∫ ω, W 0 ω ∂ex3DiscMeasure) + eulerAllocation ρ W 0 := by
    rw [hEW0, he_eq]; norm_num
  have hμρ_pos : 0 < (∫ ω, portfolio W ω ∂ex3DiscMeasure) + ρ (portfolio W) := by
    rw [hEW, hρ_eq]; norm_num
  refine ⟨⟨he_pos, hρ_pos, hμe_pos, hμρ_pos⟩, ?_, ?_⟩
  · intro alloc ha_pos hμa_pos hshift_self hshift_other hcompat
    have heq := euler_unique_of_rorac_compatible htrans hV_const hspan hInt hdiff
      (by decide : (1 : Fin 2) ≠ 0) he_pos hρ_pos hμe_pos hμρ_pos ha_pos hμa_pos
      hshift_self hshift_other hcompat
    exact heq.trans he_eq
  · refine ⟨eulerAllocation ρ, he_pos, hμe_pos, ?_, ?_, ?_, he_eq⟩
    · intro c₁ _ _
      exact eulerAllocation_update_add_const_self htrans hspan hdiff 0 c₁
    · intro c₁ _ _ c₂ _
      have hdiff₁ := differentiableAt_portfolioRisk_update_add_const htrans hspan hdiff 0 c₁
      have hspan₁ : ∀ u : Fin 2 → ℝ,
          (fun ω ↦ ∑ k : Fin 2, u k * Function.update W 0 (fun ω ↦ W 0 ω + c₁) k ω) ∈ V :=
        fun _ ↦ Integrable.of_finite
      exact eulerAllocation_update_add_const_ne htrans hspan₁ hdiff₁
        (by decide : (1 : Fin 2) ≠ 0) c₂
    · intro c₁ _ hc₁_lt c₂ hc₂_lt
      let X₁ := Function.update W 0 (fun ω ↦ W 0 ω + c₁)
      let X₂ := Function.update X₁ 1 (fun ω ↦ X₁ 1 ω + c₂)
      have hdiff₁ := differentiableAt_portfolioRisk_update_add_const htrans hspan hdiff 0 c₁
      have hspan₁ : ∀ u : Fin 2 → ℝ, (fun ω ↦ ∑ k : Fin 2, u k * X₁ k ω) ∈ V :=
        fun _ ↦ Integrable.of_finite
      have hdiff₂ := differentiableAt_portfolioRisk_update_add_const htrans hspan₁ hdiff₁ 1 c₂
      have he₁ : eulerAllocation ρ X₁ 0 = eulerAllocation ρ W 0 - c₁ :=
        eulerAllocation_update_add_const_self htrans hspan hdiff 0 c₁
      have he₂ : eulerAllocation ρ X₂ 0 = eulerAllocation ρ X₁ 0 :=
        eulerAllocation_update_add_const_ne htrans hspan₁ hdiff₁
          (by decide : (1 : Fin 2) ≠ 0) c₂
      have he₂_pos : 0 < eulerAllocation ρ X₂ 0 := by
        rw [he₂, he₁]
        have : c₁ < eulerAllocation ρ W 0 := lt_of_lt_of_le hc₁_lt (min_le_left _ _)
        linarith
      have hport₂ : portfolio X₂ = fun ω ↦ portfolio X₁ ω + c₂ := by
        ext ω
        simp only [X₂, portfolio_apply, Fin.sum_univ_two, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        ring
      have hρ₂ : ρ (portfolio X₂) = ρ (portfolio X₁) - c₂ := by
        rw [hport₂]
        exact (isCashFlowTranslationInvariant_iff.mp htrans) (portfolio X₁)
          Integrable.of_finite c₂
      have hc₂_lt' : c₂ < ρ (portfolio X₁) := hc₂_lt
      have hρ₂_pos : 0 < ρ (portfolio X₂) := by rw [hρ₂]; linarith
      exact euler_rorac_compatible_bidirectional hdiff₂ Integrable.of_finite Integrable.of_finite
        he₂_pos hρ₂_pos

/-- Refutation of uniqueness under Section 2's literal one-directional `IsRoracCompatible`
(`capital-allocation-2024.tex:205–215`): on `(ex3DiscMeasure, W)` under nonlinear coherent
`ρ = cashFlowES ex3DiscMeasure (95 / 100)`, the shifted allocation
`alloc Y k := eulerAllocation ρ Y k + 1` satisfies every positivity, self/other shift invariance,
and one-directional `IsRoracCompatible` hypothesis of `euler_unique_of_rorac_compatible` across all
shifts `(c₁, c₂)`, yet assigns `alloc W 0 = 36 / 25 ≠ 11 / 25 = eulerAllocation ρ W 0`. -/
theorem ex3Disc_one_directional_rorac_not_unique :
    let W : Fin 2 → Ex3DiscreteOmega → ℝ :=
      ![(1 / 2 : ℝ) • ex3DiscX1, (1 / 2 : ℝ) • ex3DiscX2]
    let ρ : (Ex3DiscreteOmega → ℝ) → ℝ := cashFlowES ex3DiscMeasure (95 / 100)
    (0 < eulerAllocation ρ W 0 ∧ 0 < ρ (portfolio W) ∧
      0 < (∫ ω, W 0 ω ∂ex3DiscMeasure) + eulerAllocation ρ W 0 ∧
      0 < (∫ ω, portfolio W ω ∂ex3DiscMeasure) + ρ (portfolio W)) ∧
      ∃ alloc : (Fin 2 → Ex3DiscreteOmega → ℝ) → Fin 2 → ℝ,
        0 < alloc W 0 ∧ 0 < (∫ ω, W 0 ω ∂ex3DiscMeasure) + alloc W 0 ∧
        (∀ c₁ : ℝ, 0 ≤ c₁ →
          c₁ < min (eulerAllocation ρ W 0) (min (alloc W 0) (ρ (portfolio W))) →
          alloc (Function.update W 0 (fun ω ↦ W 0 ω + c₁)) 0 = alloc W 0 - c₁) ∧
        (∀ c₁ : ℝ, 0 ≤ c₁ →
          c₁ < min (eulerAllocation ρ W 0) (min (alloc W 0) (ρ (portfolio W))) →
          let X₁ := Function.update W 0 (fun ω ↦ W 0 ω + c₁)
          ∀ c₂ : ℝ, c₂ < ρ (portfolio X₁) →
            alloc (Function.update X₁ 1 (fun ω ↦ X₁ 1 ω + c₂)) 0 = alloc X₁ 0) ∧
        (∀ c₁ : ℝ, 0 ≤ c₁ →
          c₁ < min (eulerAllocation ρ W 0) (min (alloc W 0) (ρ (portfolio W))) →
          let X₁ := Function.update W 0 (fun ω ↦ W 0 ω + c₁)
          ∀ c₂ : ℝ, c₂ < ρ (portfolio X₁) →
            IsRoracCompatible ex3DiscMeasure ρ alloc
              (Function.update X₁ 1 (fun ω ↦ X₁ 1 ω + c₂)) 0) ∧
        alloc W 0 = 36 / 25 ∧ eulerAllocation ρ W 0 = 11 / 25 ∧
        alloc W 0 ≠ eulerAllocation ρ W 0 := by
  dsimp only
  let W : Fin 2 → Ex3DiscreteOmega → ℝ :=
    ![(1 / 2 : ℝ) • ex3DiscX1, (1 / 2 : ℝ) • ex3DiscX2]
  let ρ : (Ex3DiscreteOmega → ℝ) → ℝ := cashFlowES ex3DiscMeasure (95 / 100)
  let V : Set (Ex3DiscreteOmega → ℝ) := {Y | Integrable Y ex3DiscMeasure}
  have hcoh := cashFlowES_isCashFlowCoherent (P := ex3DiscMeasure) (α := 95 / 100)
    ⟨by norm_num, by norm_num⟩
  have htrans : IsCashFlowTranslationInvariant V ρ :=
    (isCashFlowCoherent_iff.mp hcoh).2.2.2
  have hspan : ∀ u : Fin 2 → ℝ, (fun ω ↦ ∑ k : Fin 2, u k * W k ω) ∈ V :=
    fun _ ↦ Integrable.of_finite
  have hdiff : DifferentiableAt ℝ (portfolioRisk ρ W) (fun _ ↦ 1) :=
    ex3Disc_es_W_hasFDerivAt.differentiableAt
  have he_eq : eulerAllocation ρ W 0 = 11 / 25 := ex3Disc_euler_es_0
  have hρ_eq : ρ (portfolio W) = 23 / 8 := ex3Disc_es_W
  have he_pos : 0 < eulerAllocation ρ W 0 := by rw [he_eq]; norm_num
  have hρ_pos : 0 < ρ (portfolio W) := by rw [hρ_eq]; norm_num
  have hEW0 : (∫ ω, W 0 ω ∂ex3DiscMeasure) = 1 / 10 := by
    have h0 : W 0 = fun ω ↦ (1 / 2 : ℝ) * ex3DiscX1 ω := rfl
    rw [h0, integral_const_mul, ex3Disc_integral_X1]
    norm_num
  have hEW : (∫ ω, portfolio W ω ∂ex3DiscMeasure) = 1 / 5 := by
    have hp : portfolio W = fun ω ↦ (1 / 2 : ℝ) * ex3DiscX1 ω + (1 / 2 : ℝ) * ex3DiscX2 ω := by
      ext ω; simp [W, portfolio_apply, Fin.sum_univ_two]
    rw [hp, integral_add (Integrable.const_mul Integrable.of_finite _)
        (Integrable.const_mul Integrable.of_finite _),
      integral_const_mul, integral_const_mul, ex3Disc_integral_X1, ex3Disc_integral_X2]
    norm_num
  have hμe_pos : 0 < (∫ ω, W 0 ω ∂ex3DiscMeasure) + eulerAllocation ρ W 0 := by
    rw [hEW0, he_eq]; norm_num
  have hμρ_pos : 0 < (∫ ω, portfolio W ω ∂ex3DiscMeasure) + ρ (portfolio W) := by
    rw [hEW, hρ_eq]; norm_num
  let alloc : (Fin 2 → Ex3DiscreteOmega → ℝ) → Fin 2 → ℝ := fun Y k ↦ eulerAllocation ρ Y k + 1
  have halloc0 : alloc W 0 = 36 / 25 := by
    dsimp [alloc]; rw [he_eq]; norm_num
  have ha_pos : 0 < alloc W 0 := by rw [halloc0]; norm_num
  have hμa_pos : 0 < (∫ ω, W 0 ω ∂ex3DiscMeasure) + alloc W 0 := by
    rw [hEW0, halloc0]; norm_num
  refine ⟨⟨he_pos, hρ_pos, hμe_pos, hμρ_pos⟩,
    ⟨alloc, ha_pos, hμa_pos, ?_, ?_, ?_, halloc0, he_eq, ?_⟩⟩
  · intro c₁ _ _
    dsimp [alloc]
    have h := eulerAllocation_update_add_const_self htrans hspan hdiff 0 c₁
    change eulerAllocation ρ (Function.update W 0 (fun ω ↦ W 0 ω + c₁)) 0 + 1 =
      eulerAllocation ρ W 0 + 1 - c₁
    rw [h]
    ring
  · intro c₁ _ _ c₂ _
    have hdiff₁ := differentiableAt_portfolioRisk_update_add_const htrans hspan hdiff 0 c₁
    have hspan₁ : ∀ u : Fin 2 → ℝ,
        (fun ω ↦ ∑ k : Fin 2, u k * Function.update W 0 (fun ω ↦ W 0 ω + c₁) k ω) ∈ V :=
      fun _ ↦ Integrable.of_finite
    dsimp [alloc]
    congr 1
    exact eulerAllocation_update_add_const_ne htrans hspan₁ hdiff₁
      (by decide : (1 : Fin 2) ≠ 0) c₂
  · intro c₁ hc₁_nn hc₁_lt c₂ hc₂_lt
    let X₁ := Function.update W 0 (fun ω ↦ W 0 ω + c₁)
    let X₂ := Function.update X₁ 1 (fun ω ↦ X₁ 1 ω + c₂)
    have hdiff₁ := differentiableAt_portfolioRisk_update_add_const htrans hspan hdiff 0 c₁
    have hspan₁ : ∀ u : Fin 2 → ℝ, (fun ω ↦ ∑ k : Fin 2, u k * X₁ k ω) ∈ V :=
      fun _ ↦ Integrable.of_finite
    have hdiff₂ := differentiableAt_portfolioRisk_update_add_const htrans hspan₁ hdiff₁ 1 c₂
    have he₁ : eulerAllocation ρ X₁ 0 = eulerAllocation ρ W 0 - c₁ :=
      eulerAllocation_update_add_const_self htrans hspan hdiff 0 c₁
    have he₂ : eulerAllocation ρ X₂ 0 = eulerAllocation ρ X₁ 0 :=
      eulerAllocation_update_add_const_ne htrans hspan₁ hdiff₁
        (by decide : (1 : Fin 2) ≠ 0) c₂
    have he₂_pos : 0 < eulerAllocation ρ X₂ 0 := by
      rw [he₂, he₁]
      have : c₁ < eulerAllocation ρ W 0 := lt_of_lt_of_le hc₁_lt (min_le_left _ _)
      linarith
    have hport₂ : portfolio X₂ = fun ω ↦ portfolio X₁ ω + c₂ := by
      ext ω
      simp only [X₂, portfolio_apply, Fin.sum_univ_two, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
    have hρ₂ : ρ (portfolio X₂) = ρ (portfolio X₁) - c₂ := by
      rw [hport₂]
      exact (isCashFlowTranslationInvariant_iff.mp htrans) (portfolio X₁)
        Integrable.of_finite c₂
    have hc₂_lt' : c₂ < ρ (portfolio X₁) := hc₂_lt
    have hρ₂_pos : 0 < ρ (portfolio X₂) := by rw [hρ₂]; linarith
    have hX2_0 : X₂ 0 = fun ω ↦ W 0 ω + c₁ := by
      ext ω
      simp [X₂, X₁]
    have hmean₂ : (∫ ω, X₂ 0 ω ∂ex3DiscMeasure) = (∫ ω, W 0 ω ∂ex3DiscMeasure) + c₁ := by
      rw [hX2_0, integral_add Integrable.of_finite (integrable_const c₁), integral_const,
        probReal_univ, one_smul]
    have hmean₂_pos : 0 < ∫ ω, X₂ 0 ω ∂ex3DiscMeasure := by
      rw [hmean₂, hEW0]; linarith
    exact euler_add_const_rorac_compatible_of_pos hdiff₂ Integrable.of_finite
      Integrable.of_finite he₂_pos hρ₂_pos hmean₂_pos zero_le_one
  · rw [halloc0, he_eq]
    norm_num

end ConflictWitness

end Papers.arxiv_2405_00606
