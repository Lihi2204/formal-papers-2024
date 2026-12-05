/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Vilkas, "Left-continuous random walk
   on $\mathbb{Z}$ and the parity of its hitting times", arXiv:2407.06903,
   https://arxiv.org/abs/2407.06903, DOI: https://doi.org/10.1007/s10959-025-01440-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06903.SeparableWalk
public import TauCeti.Probability.Distributions.Poisson.Basic

import Papers.arxiv_2407_06903.Drift
import Papers.arxiv_2407_06903.HittingRecurrence
import Papers.arxiv_2407_06903.SkipFreeParity

/-!
# Poisson Random-Walk Examples and Joint Non-Vacuity (`arXiv:2407.06903`)

Formalization of the two Poisson random-walk examples from Timo Vilkas,
*Left-continuous random walk on $\mathbb{Z}$ and the parity of its hitting times*
(`left-continuous_RW.tex`, `arXiv:2407.06903`), establishing joint
intended-domain non-vacuity of every main theorem in the paper:

1. **Canonical Poisson walk setup** (`poissonInfinitePi`, `poissonShiftedStep`,
   `poissonTwoShiftedStep`, `poissonShiftedMeasure`) on the infinite product space `ℕ → ℕ`.
2. **Shifted Poisson example** (`X_n = Y_n - 1` with `Y_n ~ Poi(r)` i.i.d. and `1 < r`,
   instantiated explicitly at `r = 3 / 2`): verifies `IsLeftContinuous`, exact step masses `p_k`,
   exact generating function `g(x) = x⁻¹ * exp (r * (x - 1))`, non-monotonicity, mean `r - 1 > 0`,
   the exact transcendental equations for `ρ` and `ρ_odd`, strict bounds `0 < ρ < 1`,
   `1 / 2 < ρ_odd < 1`, `0 < σ < 1`, `0 < τ < 1`, `0 < τ_odd`, and specializes `lemma_drift_int`,
   `lemma_rhorec`, `lemma_calc`, `theorem_skipfree`, `theorem_even`, `corollary_odd`, and
   `corollary_generalstart`.
3. **Doubly-shifted Poisson example** (`X_n + 2 ~ Poi(r)` with `2 < r`, instantiated at `r = 3`):
   proves separability via `poissonShiftedMeasure (r / 2) ∗ poissonShiftedMeasure (r / 2)`,
   `X_n ≥ -2`, positive drift `r - 2 > 0`, and specializes `corollary_asf_of_iid` and
   `corollary_asf` to connect `r = 3` directly to the `r = 3 / 2` shifted Poisson walk.

## Main declarations

* Canonical Poisson setup: `poissonInfinitePi`, `poissonInfinitePi_def`,
  `instIsProbabilityMeasurePoissonInfinitePi`, `poissonShiftedStep`, `poissonShiftedStep_def`,
  `poissonShiftedStep_apply`, `poissonTwoShiftedStep`, `poissonTwoShiftedStep_def`,
  `poissonTwoShiftedStep_apply`, `poissonShiftedMeasure`, `poissonShiftedMeasure_def`,
  `instIsProbabilityMeasurePoissonShiftedMeasure`, `iIndepFun_eval_poissonInfinitePi`,
  `hasLaw_eval_poissonInfinitePi`, `measurable_poissonShiftedStep`, `iIndepFun_poissonShiftedStep`,
  `hasLaw_poissonShiftedStep`, `measurable_poissonTwoShiftedStep`,
  `iIndepFun_poissonTwoShiftedStep`, `identDistrib_poissonTwoShiftedStep`.
* Shifted Poisson walk (`Y_n - 1`): `isLeftContinuous_poissonShifted`,
  `stepProb_poissonShifted_of_neg_one_le`, `stepProb_poissonShifted_of_lt_neg_one`,
  `stepProb_poissonShifted_neg_one`, `stepGenFun_poissonShifted`, `nonmono_poissonShifted`,
  `integrable_poissonShifted`, `integral_poissonShifted`, `rhoProb_poissonShifted_eq_exp`,
  `rhoOddProb_poissonShifted_eq_neg_exp`, `poissonShifted_joint_theorems`,
  `isLeftContinuous_poissonShiftedStep`, `stepProb_poissonShiftedStep_neg_one`,
  `stepProb_poissonShiftedStep_of_neg_one_le`, `stepProb_poissonShiftedStep_of_lt_neg_one`,
  `stepGenFun_poissonShiftedStep`, `nonmono_poissonShiftedStep`, `integral_poissonShiftedStep`,
  `poissonShiftedStep_joint_theorems`, `poissonShiftedStep_three_halves`,
  `rhoProb_poissonShiftedStep_three_halves_bounds`,
  `rhoOddProb_poissonShiftedStep_three_halves_bounds`.
* Doubly-shifted Poisson walk (`Y_n - 2`): `poissonShiftedMeasure_conv_poissonShiftedMeasure`,
  `map_poissonTwoShifted_eq_conv`, `isSeparable_poissonTwoShifted`,
  `ae_neg_two_le_poissonTwoShifted`, `integrable_poissonTwoShifted`, `integral_poissonTwoShifted`,
  `corollary_asf_poissonTwoShifted`, `corollary_asf_poissonTwoShiftedStep`,
  `poissonTwoShiftedStep_three`.

## Source correspondence

* Section 3 Example (`left-continuous_RW.tex`, lines 276–283): `isLeftContinuous_poissonShifted`,
  `stepProb_poissonShifted_neg_one`, `stepProb_poissonShifted_of_neg_one_le`,
  `stepGenFun_poissonShifted`, `nonmono_poissonShifted`, `integral_poissonShifted`,
  `poissonShifted_joint_theorems`, `poissonShiftedStep_joint_theorems`,
  `poissonShiftedStep_three_halves`.
* Section 4 Example (`left-continuous_RW.tex`, lines 435–440): `poissonShiftedMeasure`,
  `isSeparable_poissonTwoShifted`, `ae_neg_two_le_poissonTwoShifted`,
  `integral_poissonTwoShifted`, `corollary_asf_poissonTwoShifted`,
  `corollary_asf_poissonTwoShiftedStep`, `poissonTwoShiftedStep_three`.
-/

public section

namespace Papers.arxiv_2407_06903

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat ProbabilityTheory

section CanonicalPoissonWalk

/-- Canonical infinite product measure on `ℕ → ℕ` with i.i.d. `poissonMeasure r` coordinates. -/
noncomputable def poissonInfinitePi (r : ℝ≥0) : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ : ℕ ↦ poissonMeasure r

/-- Definitional expansion of `poissonInfinitePi`. -/
theorem poissonInfinitePi_def (r : ℝ≥0) :
    poissonInfinitePi r = Measure.infinitePi fun _ : ℕ ↦ poissonMeasure r := (rfl)

/-- `poissonInfinitePi r` is a probability measure for every `r : ℝ≥0`. -/
instance instIsProbabilityMeasurePoissonInfinitePi (r : ℝ≥0) :
    IsProbabilityMeasure (poissonInfinitePi r) := by
  rw [poissonInfinitePi_def]
  infer_instance

/-- Canonical shifted Poisson walk increment `ω n - 1` on `ℕ → ℕ`. -/
def poissonShiftedStep : ℕ → (ℕ → ℕ) → ℤ := fun n ω ↦ (ω n : ℤ) - 1

/-- Definitional expansion of `poissonShiftedStep`. -/
theorem poissonShiftedStep_def : poissonShiftedStep = fun n ω ↦ (ω n : ℤ) - 1 := (rfl)

/-- Pointwise evaluation of `poissonShiftedStep`. -/
@[simp, grind =]
theorem poissonShiftedStep_apply (n : ℕ) (ω : ℕ → ℕ) :
    poissonShiftedStep n ω = (ω n : ℤ) - 1 := (rfl)

/-- Canonical doubly-shifted Poisson walk increment `ω n - 2` on `ℕ → ℕ`. -/
def poissonTwoShiftedStep : ℕ → (ℕ → ℕ) → ℤ := fun n ω ↦ (ω n : ℤ) - 2

/-- Definitional expansion of `poissonTwoShiftedStep`. -/
theorem poissonTwoShiftedStep_def : poissonTwoShiftedStep = fun n ω ↦ (ω n : ℤ) - 2 := (rfl)

/-- Pointwise evaluation of `poissonTwoShiftedStep`. -/
@[simp, grind =]
theorem poissonTwoShiftedStep_apply (n : ℕ) (ω : ℕ → ℕ) :
    poissonTwoShiftedStep n ω = (ω n : ℤ) - 2 := (rfl)

/-- The shifted Poisson distribution on `ℤ`, i.e. the law of `Y - 1` for `Y ~ poissonMeasure r`. -/
noncomputable def poissonShiftedMeasure (r : ℝ≥0) : Measure ℤ :=
  (poissonMeasure r).map (fun m : ℕ ↦ (m : ℤ) - 1)

/-- Definitional expansion of `poissonShiftedMeasure`. -/
theorem poissonShiftedMeasure_def (r : ℝ≥0) :
    poissonShiftedMeasure r = (poissonMeasure r).map (fun m : ℕ ↦ (m : ℤ) - 1) := (rfl)

/-- `poissonShiftedMeasure r` is a probability measure for every `r : ℝ≥0`. -/
instance instIsProbabilityMeasurePoissonShiftedMeasure (r : ℝ≥0) :
    IsProbabilityMeasure (poissonShiftedMeasure r) := by
  rw [poissonShiftedMeasure_def]
  infer_instance

/-- Coordinate projections on `ℕ → ℕ` are mutually independent under `poissonInfinitePi r`. -/
theorem iIndepFun_eval_poissonInfinitePi (r : ℝ≥0) :
    iIndepFun (fun n (ω : ℕ → ℕ) ↦ ω n) (poissonInfinitePi r) := by
  rw [poissonInfinitePi_def]
  exact iIndepFun_infinitePi (X := fun _ (m : ℕ) ↦ m) (fun _ ↦ measurable_id)

/-- Each coordinate projection `ω ↦ ω n` has law `poissonMeasure r` under `poissonInfinitePi r`. -/
theorem hasLaw_eval_poissonInfinitePi (r : ℝ≥0) (n : ℕ) :
    HasLaw (fun ω : ℕ → ℕ ↦ ω n) (poissonMeasure r) (poissonInfinitePi r) where
  aemeasurable := (measurable_pi_apply n).aemeasurable
  map_eq := by
    rw [poissonInfinitePi_def]
    exact Measure.infinitePi_map_eval _ n

/-- Each increment `poissonShiftedStep n` is measurable. -/
theorem measurable_poissonShiftedStep (n : ℕ) : Measurable (poissonShiftedStep n) := by
  rw [poissonShiftedStep_def]
  exact (Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℤ) - 1)).comp (measurable_pi_apply n)

/-- The increments `poissonShiftedStep` are mutually independent under `poissonInfinitePi r`. -/
theorem iIndepFun_poissonShiftedStep (r : ℝ≥0) :
    iIndepFun poissonShiftedStep (poissonInfinitePi r) := by
  rw [poissonShiftedStep_def]
  exact (iIndepFun_eval_poissonInfinitePi r).comp
    (fun _ m ↦ (m : ℤ) - 1) (fun _ ↦ Measurable.of_discrete)

/-- Each increment `poissonShiftedStep n` has law `poissonShiftedMeasure r` under
`poissonInfinitePi r`. -/
theorem hasLaw_poissonShiftedStep (r : ℝ≥0) (n : ℕ) :
    HasLaw (poissonShiftedStep n) (poissonShiftedMeasure r) (poissonInfinitePi r) := by
  rw [poissonShiftedStep_def, poissonShiftedMeasure_def]
  have hsub : HasLaw (fun m : ℕ ↦ (m : ℤ) - 1)
      ((poissonMeasure r).map (fun m : ℕ ↦ (m : ℤ) - 1)) (poissonMeasure r) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  exact hsub.comp (hasLaw_eval_poissonInfinitePi r n)

/-- Each increment `poissonTwoShiftedStep n` is measurable. -/
theorem measurable_poissonTwoShiftedStep (n : ℕ) : Measurable (poissonTwoShiftedStep n) := by
  rw [poissonTwoShiftedStep_def]
  exact (Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℤ) - 2)).comp (measurable_pi_apply n)

/-- The increments `poissonTwoShiftedStep` are mutually independent under `poissonInfinitePi r`.
-/
theorem iIndepFun_poissonTwoShiftedStep (r : ℝ≥0) :
    iIndepFun poissonTwoShiftedStep (poissonInfinitePi r) := by
  rw [poissonTwoShiftedStep_def]
  exact (iIndepFun_eval_poissonInfinitePi r).comp
    (fun _ m ↦ (m : ℤ) - 2) (fun _ ↦ Measurable.of_discrete)

/-- All increments `poissonTwoShiftedStep n` have the same distribution as
`poissonTwoShiftedStep 0` under `poissonInfinitePi r`. -/
theorem identDistrib_poissonTwoShiftedStep (r : ℝ≥0) (n : ℕ) :
    IdentDistrib (poissonTwoShiftedStep n) (poissonTwoShiftedStep 0)
      (poissonInfinitePi r) (poissonInfinitePi r) := by
  rw [poissonTwoShiftedStep_def]
  exact ((hasLaw_eval_poissonInfinitePi r n).identDistrib
    (hasLaw_eval_poissonInfinitePi r 0)).comp
    (Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℤ) - 2))

end CanonicalPoissonWalk

section Section3Example

/-! ### Section 3 Example: `X_n = Y_n - 1` with `Y_n ~ Poi(r)` -/

/-- An i.i.d. sequence `Y_n ~ poissonMeasure r` yields a left-continuous integer increment sequence
`X_n = Y_n - 1`. -/
theorem isLeftContinuous_poissonShifted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ≥0} {Y : ℕ → Ω → ℕ}
    (hYm : ∀ n, Measurable (Y n)) (hYindep : iIndepFun Y P)
    (hYlaw : ∀ n, HasLaw (Y n) (poissonMeasure r) P) :
    IsLeftContinuous P (fun n ω ↦ (Y n ω : ℤ) - 1) := by
  rw [isLeftContinuous_def]
  refine ⟨fun n ↦ (Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℤ) - 1)).comp (hYm n),
    hYindep.comp (fun _ m ↦ (m : ℤ) - 1) (fun _ ↦ Measurable.of_discrete),
    fun n ↦ ((hYlaw n).identDistrib (hYlaw 0)).comp
      (Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℤ) - 1)),
    Eventually.of_forall fun ω ↦ by omega⟩

/-- Exact step probability `P(Y - 1 = k) = exp (-r) * r ^ (k + 1).toNat / (k + 1).toNat !` for
`Y ~ poissonMeasure r` and `-1 ≤ k`. -/
theorem stepProb_poissonShifted_of_neg_one_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ≥0} {Y : Ω → ℕ} (hY : HasLaw Y (poissonMeasure r) P) {k : ℤ} (hk : (-1 : ℤ) ≤ k) :
    stepProb P (fun ω ↦ (Y ω : ℤ) - 1) k =
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + 1).toNat / ((k + 1).toNat)! := by
  have hset : {ω | (Y ω : ℤ) - 1 = k} = {ω | Y ω = (k + 1).toNat} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    omega
  rw [stepProb_def, hset, hY.measureReal_eq (measurableSet_singleton (k + 1).toNat),
    Set.ofPred_eq_eq_singleton, poissonMeasure_real_singleton]

/-- Step probability `P(Y - 1 = k)` vanishes for every `k < -1`. -/
theorem stepProb_poissonShifted_of_lt_neg_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℕ) {k : ℤ} (hk : k < -1) :
    stepProb P (fun ω ↦ (Y ω : ℤ) - 1) k = 0 := by
  have hset : {ω | (Y ω : ℤ) - 1 = k} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega
  rw [stepProb_def, hset, measureReal_empty]

/-- Step probability `P(Y - 1 = -1) = exp (-r)` for `Y ~ poissonMeasure r`. -/
theorem stepProb_poissonShifted_neg_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ≥0} {Y : Ω → ℕ} (hY : HasLaw Y (poissonMeasure r) P) :
    stepProb P (fun ω ↦ (Y ω : ℤ) - 1) (-1) = Real.exp (-(r : ℝ)) := by
  rw [stepProb_poissonShifted_of_neg_one_le hY (le_refl (-1))]
  simp

/-- Exact step-increment probability generating function `g(x) = x⁻¹ * exp (r * (x - 1))` for
`Y - 1` when `Y ~ poissonMeasure r`, `x ≠ 0`, and `|x| ≤ 1`. -/
theorem stepGenFun_poissonShifted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ≥0} {Y : Ω → ℕ} (hY : HasLaw Y (poissonMeasure r) P)
    {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| ≤ 1) :
    stepGenFun P (fun ω ↦ (Y ω : ℤ) - 1) x = x⁻¹ * Real.exp ((r : ℝ) * (x - 1)) := by
  have hident : IdentDistrib (fun ω ↦ (Y ω : ℤ) - 1) (fun m : ℕ ↦ (m : ℤ) - 1) P
      (poissonMeasure r) :=
    (hY.identDistrib HasLaw.id).comp
      (Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℤ) - 1))
  have hgen_eq : stepGenFun P (fun ω ↦ (Y ω : ℤ) - 1) x =
      stepGenFun (poissonMeasure r) (fun m : ℕ ↦ (m : ℤ) - 1) x := by
    rw [stepGenFun_def, stepGenFun_def]
    refine tsum_congr fun k ↦ ?_
    rw [stepProb_eq_of_identDistrib hident ((k : ℤ) - 1)]
  rw [hgen_eq, stepGenFun_eq_pgf_div (poissonMeasure r) Measurable.of_discrete
    (Eventually.of_forall fun m ↦ by omega) hx0 hx1]
  have hid : (fun m : ℕ ↦ (((m : ℤ) - 1 : ℤ) + 1).toNat) = id := by
    funext m
    simp
  rw [hid, TauCeti.Probability.pgf_poissonMeasure, div_eq_inv_mul]

/-- Non-monotonicity `P(Y - 1 ≥ 0) < 1` for `Y ~ poissonMeasure r`. -/
theorem nonmono_poissonShifted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ≥0} {Y : Ω → ℕ} (hY : HasLaw Y (poissonMeasure r) P) :
    P {ω | (0 : ℤ) ≤ (Y ω : ℤ) - 1} < 1 := by
  have heq : P {ω | (0 : ℤ) ≤ (Y ω : ℤ) - 1} =
      (poissonMeasure r) {m : ℕ | (0 : ℤ) ≤ (m : ℤ) - 1} :=
    hY.measure_eq (p := fun m : ℕ ↦ (0 : ℤ) ≤ (m : ℤ) - 1) MeasurableSet.of_discrete
  have hpos : 0 < stepProb (poissonMeasure r) (fun m : ℕ ↦ (m : ℤ) - 1) (-1) := by
    have hneg := stepProb_poissonShifted_neg_one (HasLaw.id (μ := poissonMeasure r))
    dsimp only [id_eq] at hneg
    rw [hneg]
    exact Real.exp_pos _
  have hlt := (stepProb_neg_one_pos_iff (P := poissonMeasure r)
    (Y := fun m : ℕ ↦ (m : ℤ) - 1) Measurable.of_discrete
    (Eventually.of_forall fun m ↦ by omega)).1 hpos
  exact heq ▸ hlt

/-- Integrability of `((Y ω : ℤ) - 1 : ℝ)` for `Y ~ poissonMeasure r`. -/
theorem integrable_poissonShifted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ≥0} {Y : Ω → ℕ} (hY : HasLaw Y (poissonMeasure r) P) :
    Integrable (fun ω ↦ (((Y ω : ℤ) - 1 : ℤ) : ℝ)) P := by
  have hint_nat : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 1) zero_le_one
  have hint_sub : Integrable (fun n : ℕ ↦ (((n : ℤ) - 1 : ℤ) : ℝ)) (poissonMeasure r) := by
    simpa [Pi.sub_def, Int.cast_sub] using hint_nat.sub (integrable_const (1 : ℝ))
  have hcomp : (fun ω ↦ (((Y ω : ℤ) - 1 : ℤ) : ℝ)) =
      (fun n : ℕ ↦ (((n : ℤ) - 1 : ℤ) : ℝ)) ∘ Y := rfl
  rw [hcomp]
  exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    hY.aemeasurable).1 (hY.map_eq.symm ▸ hint_sub)

/-- Mean increment `∫ ω, ((Y ω : ℤ) - 1 : ℝ) ∂P = r - 1` for `Y ~ poissonMeasure r`. -/
theorem integral_poissonShifted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ≥0} {Y : Ω → ℕ} (hY : HasLaw Y (poissonMeasure r) P) :
    ∫ ω, (((Y ω : ℤ) - 1 : ℤ) : ℝ) ∂P = (r : ℝ) - 1 := by
  have hint_nat : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 1) zero_le_one
  have hcomp : ∫ ω, (((Y ω : ℤ) - 1 : ℤ) : ℝ) ∂P =
      ∫ n : ℕ, (((n : ℤ) - 1 : ℤ) : ℝ) ∂(P.map Y) :=
    (integral_map (f := fun n : ℕ ↦ (((n : ℤ) - 1 : ℤ) : ℝ))
      hY.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
  rw [hcomp, hY.map_eq]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [integral_sub hint_nat (integrable_const (1 : ℝ)),
    TauCeti.Probability.integral_natCast_poissonMeasure, integral_const, probReal_univ,
    smul_eq_mul, one_mul]

/-- Exact bounds, uniqueness, and transcendental equation `ρ = exp (r * (ρ - 1))` for `rhoProb`
of the shifted Poisson walk `Y_n - 1` when `1 < r`. -/
theorem rhoProb_poissonShifted_eq_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ≥0} {Y : ℕ → Ω → ℕ}
    (hYm : ∀ n, Measurable (Y n)) (hYindep : iIndepFun Y P)
    (hYlaw : ∀ n, HasLaw (Y n) (poissonMeasure r) P) (hr : 1 < (r : ℝ)) :
    0 < rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) ∧
      rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) < 1 ∧
      rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) =
        Real.exp ((r : ℝ) * (rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) - 1)) ∧
      (∃! x ∈ Set.Ioo (0 : ℝ) 1,
        stepGenFun P (fun ω ↦ (Y 0 ω : ℤ) - 1) x = 1) ∧
      (∃! x ∈ Set.Ioo (0 : ℝ) 1, x = Real.exp ((r : ℝ) * (x - 1))) := by
  have hlc := isLeftContinuous_poissonShifted hYm hYindep hYlaw
  have hnm := nonmono_poissonShifted (hYlaw 0)
  have hdrift : 0 < ∫ ω, (((Y 0 ω : ℤ) - 1 : ℤ) : ℝ) ∂P := by
    rw [integral_poissonShifted (hYlaw 0)]
    linarith
  have hrec := lemma_rhorec (fun n ↦ hlc.measurable n) hlc.iIndepFun
    (fun n ↦ hlc.identDistrib n) (Eventually.of_forall fun ω ↦ by omega) hnm hdrift
  obtain ⟨hρ_pos, hρ_lt, huniq_gen, hg_rho⟩ := hrec
  have hρ_abs : |rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)| ≤ 1 :=
    abs_le.2 ⟨by linarith, hρ_lt.le⟩
  have hgen_rho := stepGenFun_poissonShifted (hYlaw 0) hρ_pos.ne' hρ_abs
  have hρ_eq : rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) =
      Real.exp ((r : ℝ) * (rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) - 1)) := by
    have hmul : rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
          ((rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1))⁻¹ *
            Real.exp ((r : ℝ) * (rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) - 1))) =
        rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) * 1 := by
      rw [← hgen_rho, hg_rho]
    rw [← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul, mul_one] at hmul
    exact hmul.symm
  refine ⟨hρ_pos, hρ_lt, hρ_eq, huniq_gen, ?_⟩
  refine ⟨rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1), ⟨⟨hρ_pos, hρ_lt⟩, hρ_eq⟩, ?_⟩
  intro x ⟨hx, hx_exp⟩
  have hx_abs : |x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2.le⟩
  have hx_gen : stepGenFun P (fun ω ↦ (Y 0 ω : ℤ) - 1) x = 1 := by
    rw [stepGenFun_poissonShifted (hYlaw 0) hx.1.ne' hx_abs, ← hx_exp, inv_mul_cancel₀ hx.1.ne']
  exact huniq_gen.unique ⟨hx, hx_gen⟩ ⟨⟨hρ_pos, hρ_lt⟩, hg_rho⟩

/-- Strict bounds `1 / 2 < ρ_odd < 1` and exact transcendental equation
`ρ * (1 - 2 * ρ_odd) = -exp (r * (ρ * (1 - 2 * ρ_odd) - 1))` for the shifted Poisson walk
`Y_n - 1` when `1 < r`. -/
theorem rhoOddProb_poissonShifted_eq_neg_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ≥0} {Y : ℕ → Ω → ℕ}
    (hYm : ∀ n, Measurable (Y n)) (hYindep : iIndepFun Y P)
    (hYlaw : ∀ n, HasLaw (Y n) (poissonMeasure r) P) (hr : 1 < (r : ℝ)) :
    1 / 2 < rhoOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) ∧
      rhoOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) < 1 ∧
      rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
          (1 - 2 * rhoOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)) =
        -Real.exp ((r : ℝ) * (rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
          (1 - 2 * rhoOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)) - 1)) := by
  have hlc := isLeftContinuous_poissonShifted hYm hYindep hYlaw
  have hnm := nonmono_poissonShifted (hYlaw 0)
  have hdrift : 0 < ∫ ω, (((Y 0 ω : ℤ) - 1 : ℤ) : ℝ) ∂P := by
    rw [integral_poissonShifted (hYlaw 0)]
    linarith
  obtain ⟨hρ_pos, hρ_lt, hρ_eq, _, _⟩ := rhoProb_poissonShifted_eq_exp hYm hYindep hYlaw hr
  obtain ⟨hodd_gt, hgen_odd, _⟩ := theorem_skipfree (fun n ↦ hlc.measurable n) hlc.iIndepFun
    (fun n ↦ hlc.identDistrib n) (Eventually.of_forall fun ω ↦ by omega) hnm hdrift
  have hodd_le : rhoOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) ≤ 1 :=
    rhoOddProb_le_one P _
  let ρ := rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)
  let ρ_odd := rhoOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)
  let x := ρ * (1 - 2 * ρ_odd)
  have hq_neg : 1 - 2 * ρ_odd < 0 := by dsimp [ρ_odd]; linarith
  have hq_abs : |1 - 2 * ρ_odd| ≤ 1 := abs_le.2 ⟨by dsimp [ρ_odd]; linarith, by linarith⟩
  have hx_ne : x ≠ 0 := mul_ne_zero hρ_pos.ne' hq_neg.ne
  have hx_abs : |x| ≤ 1 := by
    dsimp [x]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, hρ_lt.le⟩)
      (abs_nonneg _)).trans (by simpa using hq_abs)
  have hgen_x := stepGenFun_poissonShifted (hYlaw 0) hx_ne hx_abs
  have hx_eq : x = -Real.exp ((r : ℝ) * (x - 1)) := by
    have hmul : x * (x⁻¹ * Real.exp ((r : ℝ) * (x - 1))) = x * (-1) := by
      rw [← hgen_x]
      exact congrArg (x * ·) hgen_odd
    rw [← mul_assoc, mul_inv_cancel₀ hx_ne, one_mul] at hmul
    linarith
  have hodd_lt : ρ_odd < 1 := by
    refine lt_of_le_of_ne hodd_le fun heq ↦ ?_
    have hx_neg_rho : x = -ρ := by
      dsimp [x]
      rw [heq]
      ring
    have hcontra : ρ = Real.exp ((r : ℝ) * (-ρ - 1)) := by
      have hx1 := hx_eq
      rw [hx_neg_rho] at hx1
      linarith
    have hexp_lt : (r : ℝ) * (-ρ - 1) < (r : ℝ) * (ρ - 1) := by nlinarith
    have hlt := Real.exp_lt_exp.2 hexp_lt
    rw [← hcontra, ← hρ_eq] at hlt
    exact lt_irrefl ρ hlt
  exact ⟨hodd_gt, hodd_lt, hx_eq⟩

/-- Joint specialization of every main theorem (`lemma_drift_int`, `lemma_rhorec`, `lemma_calc`,
`theorem_skipfree`, `theorem_even`, `corollary_odd`, `corollary_generalstart`) to any i.i.d.
shifted Poisson increment sequence `X_n = Y_n - 1` with `Y_n ~ poissonMeasure r` and `1 < r`,
establishing simultaneous intended-domain non-vacuity and the exact Poisson formulas. -/
theorem poissonShifted_joint_theorems {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ≥0} {Y : ℕ → Ω → ℕ}
    (hYm : ∀ n, Measurable (Y n)) (hYindep : iIndepFun Y P)
    (hYlaw : ∀ n, HasLaw (Y n) (poissonMeasure r) P) (hr : 1 < (r : ℝ)) :
    IsLeftContinuous P (fun n ω ↦ (Y n ω : ℤ) - 1) ∧
      P {ω | (0 : ℤ) ≤ (Y 0 ω : ℤ) - 1} < 1 ∧
      ∫ ω, (((Y 0 ω : ℤ) - 1 : ℤ) : ℝ) ∂P = (r : ℝ) - 1 ∧
      0 < ∫ ω, (((Y 0 ω : ℤ) - 1 : ℤ) : ℝ) ∂P ∧
      0 < P.real {ω | ∀ n : ℕ, (0 : ℤ) ≤ ∑ j ∈ Finset.range n, ((Y j ω : ℤ) - 1)} ∧
      (0 < rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) ∧
        rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) < 1 ∧
        rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) =
          Real.exp ((r : ℝ) * (rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) - 1)) ∧
        (∃! x ∈ Set.Ioo (0 : ℝ) 1,
          stepGenFun P (fun ω ↦ (Y 0 ω : ℤ) - 1) x = 1) ∧
        (∃! x ∈ Set.Ioo (0 : ℝ) 1, x = Real.exp ((r : ℝ) * (x - 1)))) ∧
      (0 < sigmaProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) ∧
        sigmaProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) < 1 ∧
        0 < tauProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) ∧
        tauProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) < 1 ∧
        Real.exp (-(r : ℝ)) + tauProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) +
          sigmaProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) = 1 ∧
        sigmaProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) =
          Real.exp (-(r : ℝ)) *
            ((1 - rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)) /
              rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)) ∧
        tauProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) =
          1 - Real.exp (-(r : ℝ)) / rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)) ∧
      (1 / 2 < rhoOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) ∧
        rhoOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) < 1 ∧
        rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
            (1 - 2 * rhoOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)) =
          -Real.exp ((r : ℝ) * (rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
            (1 - 2 * rhoOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)) - 1)) ∧
        0 < tauOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) ∧
        tauOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) ≤ 1 ∧
        tauOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) =
          (Real.exp (-(r : ℝ)) *
              (1 - rhoOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1))) /
            (rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
              tauProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
              (2 * rhoOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) - 1))) ∧
      P.real (evenNegEvent (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)) =
        rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
          (1 - (sigmaProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
              rhoOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)) /
            (1 - tauProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
              (1 - tauOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)))) ∧
      P.real (oddNegEvent (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)) =
        rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
          (1 - (sigmaProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
              (1 - rhoOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1))) /
            (1 - tauProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
              (1 - tauOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)))) ∧
      P.real (evenNegEvent (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) ∩
          oddNegEvent (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)) =
        rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
          (1 - sigmaProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) /
            (1 - tauProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
              (1 - tauOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)))) ∧
      P.real (evenNegEvent (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) ∩
          oddNegEvent (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)) =
        rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
          ((Real.exp (-(r : ℝ)) + tauProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
              tauOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)) /
            (1 - tauProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
              (1 - tauOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)))) ∧
      ∀ k : ℕ,
        P.real (evenNegEvent (walkFrom (fun n ω ↦ (Y n ω : ℤ) - 1) (k : ℤ))) =
          rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) ^ (k + 1) *
            (1 - (sigmaProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) / 2) *
              ((1 - (1 - 2 * rhoOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)) ^ (k + 1)) /
                (1 - tauProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
                  (1 - tauOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1))))) ∧
        P.real (oddNegEvent (walkFrom (fun n ω ↦ (Y n ω : ℤ) - 1) (k : ℤ))) =
          rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) ^ (k + 1) *
            (1 - (sigmaProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) / 2) *
              ((1 + (1 - 2 * rhoOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)) ^ (k + 1)) /
                (1 - tauProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
                  (1 - tauOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1))))) ∧
        P.real (evenNegEvent (walkFrom (fun n ω ↦ (Y n ω : ℤ) - 1) (k : ℤ)) ∩
            oddNegEvent (walkFrom (fun n ω ↦ (Y n ω : ℤ) - 1) (k : ℤ))) =
          rhoProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) ^ (k + 1) *
            (1 - sigmaProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) /
              (1 - tauProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) *
                (1 - tauOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1)))) := by
  have hlc := isLeftContinuous_poissonShifted hYm hYindep hYlaw
  have hXm := fun n ↦ hlc.measurable n
  have hind := hlc.iIndepFun
  have hident := fun n ↦ hlc.identDistrib n
  have hae : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ (Y 0 ω : ℤ) - 1 := Eventually.of_forall fun ω ↦ by omega
  have hnm := nonmono_poissonShifted (hYlaw 0)
  have hint := integral_poissonShifted (hYlaw 0)
  have hdrift : 0 < ∫ ω, (((Y 0 ω : ℤ) - 1 : ℤ) : ℝ) ∂P := by
    rw [hint]
    linarith
  have hp_eq := stepProb_poissonShifted_neg_one (hYlaw 0)
  have hdrift_int := lemma_drift_int (fun n ω ↦ (Y n ω : ℤ) - 1) hXm hind hident hdrift
  obtain ⟨hρ_pos, hρ_lt, hρ_exp, huniq_gen, huniq_exp⟩ :=
    rhoProb_poissonShifted_eq_exp hYm hYindep hYlaw hr
  obtain ⟨hpart, hσ_eq, hτ_eq⟩ := lemma_calc hXm hind hident hae hnm hdrift
  have hσ_pos := sigmaProb_pos hXm hind hident hae hnm hdrift
  have hτ_pos := tauProb_pos hXm hind hident hae hnm hdrift
  have hτ_lt := tauProb_lt_one hXm hind hident hae hnm hdrift
  have hexp_pos : 0 < Real.exp (-(r : ℝ)) := Real.exp_pos _
  have hσ_lt : sigmaProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) < 1 := by
    rw [hp_eq] at hpart
    linarith
  obtain ⟨hodd_gt, hodd_lt, hodd_exp⟩ := rhoOddProb_poissonShifted_eq_neg_exp hYm hYindep hYlaw hr
  obtain ⟨_, _, hτodd_eq⟩ := theorem_skipfree hXm hind hident hae hnm hdrift
  rw [hp_eq] at hpart hσ_eq hτ_eq hτodd_eq
  have hτodd_pos : 0 < tauOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) := by
    rw [hτodd_eq]
    refine div_pos (mul_pos hexp_pos (by linarith)) ?_
    exact mul_pos (mul_pos hρ_pos hτ_pos) (by linarith)
  have hτodd_le : tauOddProb P (walkSum fun n ω ↦ (Y n ω : ℤ) - 1) ≤ 1 := tauOddProb_le_one P _
  have heven := theorem_even hXm hind hident hae hnm hdrift
  obtain ⟨hodd1, hodd2, hodd3⟩ := corollary_odd hXm hind hident hae hnm hdrift
  rw [hp_eq] at hodd3
  refine ⟨hlc, hnm, hint, hdrift, hdrift_int,
    ⟨hρ_pos, hρ_lt, hρ_exp, huniq_gen, huniq_exp⟩,
    ⟨hσ_pos, hσ_lt, hτ_pos, hτ_lt, hpart, hσ_eq, hτ_eq⟩,
    ⟨hodd_gt, hodd_lt, hodd_exp, hτodd_pos, hτodd_le, hτodd_eq⟩,
    heven, hodd1, hodd2, hodd3, fun k ↦ corollary_generalstart hXm hind hident hae hnm hdrift k⟩

/-- Canonical specialization of `isLeftContinuous_poissonShifted` to `(poissonInfinitePi r,
poissonShiftedStep)`. -/
theorem isLeftContinuous_poissonShiftedStep (r : ℝ≥0) :
    IsLeftContinuous (poissonInfinitePi r) poissonShiftedStep := by
  rw [poissonShiftedStep_def]
  exact isLeftContinuous_poissonShifted (fun n ↦ measurable_pi_apply n)
    (iIndepFun_eval_poissonInfinitePi r) (hasLaw_eval_poissonInfinitePi r)

/-- Canonical specialization of `stepProb_poissonShifted_of_neg_one_le` to
`poissonShiftedStep 0`. -/
theorem stepProb_poissonShiftedStep_of_neg_one_le (r : ℝ≥0) {k : ℤ} (hk : (-1 : ℤ) ≤ k) :
    stepProb (poissonInfinitePi r) (poissonShiftedStep 0) k =
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + 1).toNat / ((k + 1).toNat)! := by
  rw [poissonShiftedStep_def]
  exact stepProb_poissonShifted_of_neg_one_le (hasLaw_eval_poissonInfinitePi r 0) hk

/-- Canonical specialization of `stepProb_poissonShifted_of_lt_neg_one` to
`poissonShiftedStep 0`. -/
theorem stepProb_poissonShiftedStep_of_lt_neg_one (r : ℝ≥0) {k : ℤ} (hk : k < -1) :
    stepProb (poissonInfinitePi r) (poissonShiftedStep 0) k = 0 := by
  rw [poissonShiftedStep_def]
  exact stepProb_poissonShifted_of_lt_neg_one (poissonInfinitePi r) (fun ω ↦ ω 0) hk

/-- Canonical specialization of `stepProb_poissonShifted_neg_one` to `poissonShiftedStep 0`. -/
theorem stepProb_poissonShiftedStep_neg_one (r : ℝ≥0) :
    stepProb (poissonInfinitePi r) (poissonShiftedStep 0) (-1) = Real.exp (-(r : ℝ)) := by
  rw [poissonShiftedStep_def]
  exact stepProb_poissonShifted_neg_one (hasLaw_eval_poissonInfinitePi r 0)

/-- Canonical specialization of `stepGenFun_poissonShifted` to `poissonShiftedStep 0`. -/
theorem stepGenFun_poissonShiftedStep (r : ℝ≥0) {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| ≤ 1) :
    stepGenFun (poissonInfinitePi r) (poissonShiftedStep 0) x =
      x⁻¹ * Real.exp ((r : ℝ) * (x - 1)) := by
  rw [poissonShiftedStep_def]
  exact stepGenFun_poissonShifted (hasLaw_eval_poissonInfinitePi r 0) hx0 hx1

/-- Canonical specialization of `nonmono_poissonShifted` to `poissonShiftedStep 0`. -/
theorem nonmono_poissonShiftedStep (r : ℝ≥0) :
    (poissonInfinitePi r) {ω | (0 : ℤ) ≤ poissonShiftedStep 0 ω} < 1 := by
  rw [poissonShiftedStep_def]
  exact nonmono_poissonShifted (hasLaw_eval_poissonInfinitePi r 0)

/-- Canonical specialization of `integral_poissonShifted` to `poissonShiftedStep 0`. -/
theorem integral_poissonShiftedStep (r : ℝ≥0) :
    ∫ ω, (poissonShiftedStep 0 ω : ℝ) ∂(poissonInfinitePi r) = (r : ℝ) - 1 := by
  rw [poissonShiftedStep_def]
  exact integral_poissonShifted (hasLaw_eval_poissonInfinitePi r 0)

/-- Joint specialization of every main theorem to the canonical Poisson walk
`(poissonInfinitePi r, poissonShiftedStep)` for every rate `r : ℝ≥0` with `1 < (r : ℝ)`. -/
theorem poissonShiftedStep_joint_theorems (r : ℝ≥0) (hr : 1 < (r : ℝ)) :
    IsLeftContinuous (poissonInfinitePi r) poissonShiftedStep ∧
      (poissonInfinitePi r) {ω | (0 : ℤ) ≤ poissonShiftedStep 0 ω} < 1 ∧
      ∫ ω, (poissonShiftedStep 0 ω : ℝ) ∂(poissonInfinitePi r) = (r : ℝ) - 1 ∧
      0 < ∫ ω, (poissonShiftedStep 0 ω : ℝ) ∂(poissonInfinitePi r) ∧
      0 < (poissonInfinitePi r).real
        {ω | ∀ n : ℕ, (0 : ℤ) ≤ ∑ j ∈ Finset.range n, poissonShiftedStep j ω} ∧
      (0 < rhoProb (poissonInfinitePi r) (walkSum poissonShiftedStep) ∧
        rhoProb (poissonInfinitePi r) (walkSum poissonShiftedStep) < 1 ∧
        rhoProb (poissonInfinitePi r) (walkSum poissonShiftedStep) =
          Real.exp ((r : ℝ) * (rhoProb (poissonInfinitePi r) (walkSum poissonShiftedStep) - 1)) ∧
        (∃! x ∈ Set.Ioo (0 : ℝ) 1,
          stepGenFun (poissonInfinitePi r) (poissonShiftedStep 0) x = 1) ∧
        (∃! x ∈ Set.Ioo (0 : ℝ) 1, x = Real.exp ((r : ℝ) * (x - 1)))) ∧
      (0 < sigmaProb (poissonInfinitePi r) (walkSum poissonShiftedStep) ∧
        sigmaProb (poissonInfinitePi r) (walkSum poissonShiftedStep) < 1 ∧
        0 < tauProb (poissonInfinitePi r) (walkSum poissonShiftedStep) ∧
        tauProb (poissonInfinitePi r) (walkSum poissonShiftedStep) < 1 ∧
        Real.exp (-(r : ℝ)) + tauProb (poissonInfinitePi r) (walkSum poissonShiftedStep) +
          sigmaProb (poissonInfinitePi r) (walkSum poissonShiftedStep) = 1 ∧
        sigmaProb (poissonInfinitePi r) (walkSum poissonShiftedStep) =
          Real.exp (-(r : ℝ)) *
            ((1 - rhoProb (poissonInfinitePi r) (walkSum poissonShiftedStep)) /
              rhoProb (poissonInfinitePi r) (walkSum poissonShiftedStep)) ∧
        tauProb (poissonInfinitePi r) (walkSum poissonShiftedStep) =
          1 - Real.exp (-(r : ℝ)) /
            rhoProb (poissonInfinitePi r) (walkSum poissonShiftedStep)) ∧
      (1 / 2 < rhoOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep) ∧
        rhoOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep) < 1 ∧
        rhoProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
            (1 - 2 * rhoOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep)) =
          -Real.exp ((r : ℝ) * (rhoProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
            (1 - 2 * rhoOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep)) - 1)) ∧
        0 < tauOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep) ∧
        tauOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep) ≤ 1 ∧
        tauOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep) =
          (Real.exp (-(r : ℝ)) *
              (1 - rhoOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep))) /
            (rhoProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
              tauProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
              (2 * rhoOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep) - 1))) ∧
      (poissonInfinitePi r).real (evenNegEvent (walkSum poissonShiftedStep)) =
        rhoProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
          (1 - (sigmaProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
              rhoOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep)) /
            (1 - tauProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
              (1 - tauOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep)))) ∧
      (poissonInfinitePi r).real (oddNegEvent (walkSum poissonShiftedStep)) =
        rhoProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
          (1 - (sigmaProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
              (1 - rhoOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep))) /
            (1 - tauProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
              (1 - tauOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep)))) ∧
      (poissonInfinitePi r).real (evenNegEvent (walkSum poissonShiftedStep) ∩
          oddNegEvent (walkSum poissonShiftedStep)) =
        rhoProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
          (1 - sigmaProb (poissonInfinitePi r) (walkSum poissonShiftedStep) /
            (1 - tauProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
              (1 - tauOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep)))) ∧
      (poissonInfinitePi r).real (evenNegEvent (walkSum poissonShiftedStep) ∩
          oddNegEvent (walkSum poissonShiftedStep)) =
        rhoProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
          ((Real.exp (-(r : ℝ)) + tauProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
              tauOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep)) /
            (1 - tauProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
              (1 - tauOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep)))) ∧
      ∀ k : ℕ,
        (poissonInfinitePi r).real (evenNegEvent (walkFrom poissonShiftedStep (k : ℤ))) =
          rhoProb (poissonInfinitePi r) (walkSum poissonShiftedStep) ^ (k + 1) *
            (1 - (sigmaProb (poissonInfinitePi r) (walkSum poissonShiftedStep) / 2) *
              ((1 - (1 - 2 * rhoOddProb (poissonInfinitePi r)
                  (walkSum poissonShiftedStep)) ^ (k + 1)) /
                (1 - tauProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
                  (1 - tauOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep))))) ∧
        (poissonInfinitePi r).real (oddNegEvent (walkFrom poissonShiftedStep (k : ℤ))) =
          rhoProb (poissonInfinitePi r) (walkSum poissonShiftedStep) ^ (k + 1) *
            (1 - (sigmaProb (poissonInfinitePi r) (walkSum poissonShiftedStep) / 2) *
              ((1 + (1 - 2 * rhoOddProb (poissonInfinitePi r)
                  (walkSum poissonShiftedStep)) ^ (k + 1)) /
                (1 - tauProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
                  (1 - tauOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep))))) ∧
        (poissonInfinitePi r).real (evenNegEvent (walkFrom poissonShiftedStep (k : ℤ)) ∩
            oddNegEvent (walkFrom poissonShiftedStep (k : ℤ))) =
          rhoProb (poissonInfinitePi r) (walkSum poissonShiftedStep) ^ (k + 1) *
            (1 - sigmaProb (poissonInfinitePi r) (walkSum poissonShiftedStep) /
              (1 - tauProb (poissonInfinitePi r) (walkSum poissonShiftedStep) *
                (1 - tauOddProb (poissonInfinitePi r) (walkSum poissonShiftedStep)))) := by
  rw [poissonShiftedStep_def]
  exact poissonShifted_joint_theorems (fun n ↦ measurable_pi_apply n)
    (iIndepFun_eval_poissonInfinitePi r) (hasLaw_eval_poissonInfinitePi r) hr

/-- Concrete instantiation of `poissonShiftedStep_joint_theorems` for the shifted Poisson walk
at rate `r = 3 / 2`. -/
theorem poissonShiftedStep_three_halves :
    IsLeftContinuous (poissonInfinitePi (3 / 2)) poissonShiftedStep ∧
      (poissonInfinitePi (3 / 2)) {ω | (0 : ℤ) ≤ poissonShiftedStep 0 ω} < 1 ∧
      ∫ ω, (poissonShiftedStep 0 ω : ℝ) ∂(poissonInfinitePi (3 / 2)) = (1 / 2 : ℝ) ∧
      0 < (poissonInfinitePi (3 / 2)).real
        {ω | ∀ n : ℕ, (0 : ℤ) ≤ ∑ j ∈ Finset.range n, poissonShiftedStep j ω} ∧
      (0 < rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) ∧
        rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) < 1 ∧
        rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) =
          Real.exp ((3 / 2 : ℝ) *
            (rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) - 1))) ∧
      (0 < sigmaProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) ∧
        sigmaProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) < 1 ∧
        0 < tauProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) ∧
        tauProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) < 1 ∧
        Real.exp (-(3 / 2 : ℝ)) +
            tauProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) +
            sigmaProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) = 1 ∧
        sigmaProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) =
          Real.exp (-(3 / 2 : ℝ)) *
            ((1 - rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep)) /
              rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep)) ∧
        tauProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) =
          1 - Real.exp (-(3 / 2 : ℝ)) /
            rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep)) ∧
      (1 / 2 < rhoOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) ∧
        rhoOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) < 1 ∧
        rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
            (1 - 2 * rhoOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep)) =
          -Real.exp ((3 / 2 : ℝ) *
            (rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
              (1 - 2 * rhoOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep)) -
              1)) ∧
        0 < tauOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) ∧
        tauOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) ≤ 1 ∧
        tauOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) =
          (Real.exp (-(3 / 2 : ℝ)) *
              (1 - rhoOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep))) /
            (rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
              tauProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
              (2 * rhoOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) - 1))) ∧
      (poissonInfinitePi (3 / 2)).real (evenNegEvent (walkSum poissonShiftedStep)) =
        rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
          (1 - (sigmaProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
              rhoOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep)) /
            (1 - tauProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
              (1 - tauOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep)))) ∧
      (poissonInfinitePi (3 / 2)).real (oddNegEvent (walkSum poissonShiftedStep)) =
        rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
          (1 - (sigmaProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
              (1 - rhoOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep))) /
            (1 - tauProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
              (1 - tauOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep)))) ∧
      (poissonInfinitePi (3 / 2)).real (evenNegEvent (walkSum poissonShiftedStep) ∩
          oddNegEvent (walkSum poissonShiftedStep)) =
        rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
          (1 - sigmaProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) /
            (1 - tauProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
              (1 - tauOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep)))) ∧
      (poissonInfinitePi (3 / 2)).real (evenNegEvent (walkSum poissonShiftedStep) ∩
          oddNegEvent (walkSum poissonShiftedStep)) =
        rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
          ((Real.exp (-(3 / 2 : ℝ)) +
              tauProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
                tauOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep)) /
            (1 - tauProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
              (1 - tauOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep)))) ∧
      ∀ k : ℕ,
        (poissonInfinitePi (3 / 2)).real (evenNegEvent (walkFrom poissonShiftedStep (k : ℤ))) =
          rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) ^ (k + 1) *
            (1 - (sigmaProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) / 2) *
              ((1 - (1 - 2 * rhoOddProb (poissonInfinitePi (3 / 2))
                  (walkSum poissonShiftedStep)) ^ (k + 1)) /
                (1 - tauProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
                  (1 - tauOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep))))) ∧
        (poissonInfinitePi (3 / 2)).real (oddNegEvent (walkFrom poissonShiftedStep (k : ℤ))) =
          rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) ^ (k + 1) *
            (1 - (sigmaProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) / 2) *
              ((1 + (1 - 2 * rhoOddProb (poissonInfinitePi (3 / 2))
                  (walkSum poissonShiftedStep)) ^ (k + 1)) /
                (1 - tauProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
                  (1 - tauOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep))))) ∧
        (poissonInfinitePi (3 / 2)).real (evenNegEvent (walkFrom poissonShiftedStep (k : ℤ)) ∩
            oddNegEvent (walkFrom poissonShiftedStep (k : ℤ))) =
          rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) ^ (k + 1) *
            (1 - sigmaProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) /
              (1 - tauProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
                (1 - tauOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep)))) := by
  have hr : 1 < ((3 / 2 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat]
    norm_num
  obtain ⟨hlc, hnm, hint, _, hdrift_int, ⟨hρ_pos, hρ_lt, hρ_exp, _⟩,
    hσ_part, hodd_part, heven, hodd1, hodd2, hodd3, hgen⟩ :=
    poissonShiftedStep_joint_theorems (3 / 2) hr
  have hcoe : ((3 / 2 : ℝ≥0) : ℝ) = (3 / 2 : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat]
  rw [hcoe] at hint hρ_exp hσ_part hodd_part hodd3
  refine ⟨hlc, hnm, ?_, hdrift_int, ⟨hρ_pos, hρ_lt, hρ_exp⟩, hσ_part, hodd_part, heven, hodd1,
    hodd2, hodd3, hgen⟩
  linarith

private lemma exp_sub_lt_of_gt {x y : ℝ} (hxy : |y| ≤ 1) (n : ℕ) (hn : 0 < n)
    (hbound : ∑ m ∈ Finset.range n, y ^ m / (m ! : ℝ) +
      |y| ^ n * ((n.succ : ℝ) / (n ! * (n : ℝ))) < x) : Real.exp y < x := by
  have hb := (abs_sub_le_iff.1 (Real.exp_bound hxy hn)).1
  linarith

private lemma lt_exp_of_sub_gt {x y : ℝ} (hxy : |y| ≤ 1) (n : ℕ) (hn : 0 < n)
    (hbound : x < ∑ m ∈ Finset.range n, y ^ m / (m ! : ℝ) -
      |y| ^ n * ((n.succ : ℝ) / (n ! * (n : ℝ)))) : x < Real.exp y := by
  have hb := (abs_sub_le_iff.1 (Real.exp_bound hxy hn)).2
  linarith

/-- Strict numerical enclosure `2 / 5 < ρ < 9 / 20` for the hitting probability `ρ` of the shifted
Poisson walk at rate `r = 3 / 2`. -/
theorem rhoProb_poissonShiftedStep_three_halves_bounds :
    (2 / 5 : ℝ) < rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) ∧
      rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) < (9 / 20 : ℝ) := by
  have hst := poissonShiftedStep_three_halves
  obtain ⟨hρ_pos, hρ_lt, hρ_exp⟩ := hst.2.2.2.2.1
  let ρ := rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep)
  have hρ_mem : ρ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hρ_pos, hρ_lt.le⟩
  have hp : 0 < stepProb (poissonInfinitePi (3 / 2)) (poissonShiftedStep 0) (-1) := by
    rw [stepProb_poissonShiftedStep_neg_one]
    exact Real.exp_pos _
  have hsc := strictConvexOn_stepGenFun (measurable_poissonShiftedStep 0) hp
  have hg1 : stepGenFun (poissonInfinitePi (3 / 2)) (poissonShiftedStep 0) 1 = 1 :=
    stepGenFun_one_eq_one _ (measurable_poissonShiftedStep 0)
      (Eventually.of_forall fun ω ↦ by simp [poissonShiftedStep_apply]; omega)
  have hgrho : stepGenFun (poissonInfinitePi (3 / 2)) (poissonShiftedStep 0) ρ = 1 := by
    rw [stepGenFun_poissonShiftedStep (3 / 2) hρ_pos.ne' (abs_le.2 ⟨by linarith, hρ_lt.le⟩)]
    have hcoe : ((3 / 2 : ℝ≥0) : ℝ) = (3 / 2 : ℝ) := by
      rw [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat]
    rw [hcoe, ← hρ_exp, inv_mul_cancel₀ hρ_pos.ne']
  have hcoe : ((3 / 2 : ℝ≥0) : ℝ) = (3 / 2 : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat]
  constructor
  · by_contra hle
    rw [not_lt] at hle
    have hga : 1 < stepGenFun (poissonInfinitePi (3 / 2)) (poissonShiftedStep 0) (2 / 5 : ℝ) := by
      rw [stepGenFun_poissonShiftedStep (3 / 2) (by norm_num) (by norm_num), hcoe]
      have hexp : (2 / 5 : ℝ) < Real.exp ((3 / 2 : ℝ) * (2 / 5 - 1)) := by
        refine lt_exp_of_sub_gt (by norm_num) 5 (by norm_num) ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
      rw [← div_eq_inv_mul, one_lt_div (by norm_num)]
      exact hexp
    rcases eq_or_lt_of_le hle with hρ_eq_a | hρ_lt_a
    · rw [← hρ_eq_a, hgrho] at hga
      exact lt_irrefl 1 hga
    · have ha_mem : (2 / 5 : ℝ) ∈ openSegment ℝ ρ 1 := Ioo_subset_openSegment ⟨hρ_lt_a, by norm_num⟩
      have hconv := hsc.lt_on_openSegment hρ_mem ⟨zero_lt_one, le_rfl⟩ hρ_lt.ne ha_mem
      rw [hgrho, hg1, max_self] at hconv
      exact lt_irrefl 1 (hga.trans hconv)
  · by_contra hle
    rw [not_lt] at hle
    have hgb : stepGenFun (poissonInfinitePi (3 / 2)) (poissonShiftedStep 0) (9 / 20 : ℝ) < 1 := by
      rw [stepGenFun_poissonShiftedStep (3 / 2) (by norm_num) (by norm_num), hcoe]
      have hexp : Real.exp ((3 / 2 : ℝ) * (9 / 20 - 1)) < (9 / 20 : ℝ) := by
        refine exp_sub_lt_of_gt (by norm_num) 5 (by norm_num) ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
      rw [← div_eq_inv_mul, div_lt_one (by norm_num)]
      exact hexp
    rcases eq_or_lt_of_le hle with hρ_eq_b | hρ_gt_b
    · rw [hρ_eq_b, hgrho] at hgb
      exact lt_irrefl 1 hgb
    · have hρ_seg : ρ ∈ openSegment ℝ (9 / 20 : ℝ) 1 :=
        Ioo_subset_openSegment ⟨hρ_gt_b, hρ_lt⟩
      have hconv := hsc.lt_on_openSegment ⟨by norm_num, by norm_num⟩ ⟨zero_lt_one, le_rfl⟩
        (by norm_num) hρ_seg
      rw [hgrho, hg1] at hconv
      rcases lt_max_iff.1 hconv with h1 | h1
      · exact lt_irrefl 1 (h1.trans hgb)
      · exact lt_irrefl 1 h1

/-- Strict numerical enclosure `2 / 3 < ρ_odd < 3 / 4` for the conditional odd hitting probability
`ρ_odd` of the shifted Poisson walk at rate `r = 3 / 2`. -/
theorem rhoOddProb_poissonShiftedStep_three_halves_bounds :
    (2 / 3 : ℝ) < rhoOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) ∧
      rhoOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) < (3 / 4 : ℝ) := by
  obtain ⟨hρ_lb, hρ_ub⟩ := rhoProb_poissonShiftedStep_three_halves_bounds
  have hx_eq := poissonShiftedStep_three_halves.2.2.2.2.2.2.1.2.2.1
  let ρ := rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep)
  let ρ_odd := rhoOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep)
  let x := ρ * (1 - 2 * ρ_odd)
  have hx_lb : (-1 / 5 : ℝ) < x := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : Real.exp ((3 / 2 : ℝ) * (x - 1)) ≤ Real.exp (-9 / 5 : ℝ) :=
      Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-9 / 5 : ℝ) < (1 / 5 : ℝ) := by
      have hsq : Real.exp (-9 / 5 : ℝ) = Real.exp (-9 / 10 : ℝ) * Real.exp (-9 / 10 : ℝ) := by
        rw [← Real.exp_add]
        ring_nf
      have hhalf : Real.exp (-9 / 10 : ℝ) < (21 / 50 : ℝ) := by
        refine exp_sub_lt_of_gt (by norm_num) 5 (by norm_num) ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
      have hpos := Real.exp_pos (-9 / 10 : ℝ)
      rw [hsq]
      nlinarith
    have hx_val : x = -Real.exp ((3 / 2 : ℝ) * (x - 1)) := hx_eq
    linarith
  have hx_ub : x < (-3 / 20 : ℝ) := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : Real.exp (-69 / 40 : ℝ) ≤ Real.exp ((3 / 2 : ℝ) * (x - 1)) :=
      Real.exp_le_exp.2 (by linarith)
    have h2 : (3 / 20 : ℝ) < Real.exp (-69 / 40 : ℝ) := by
      have hsq : Real.exp (-69 / 40 : ℝ) =
          Real.exp (-69 / 80 : ℝ) * Real.exp (-69 / 80 : ℝ) := by
        rw [← Real.exp_add]
        ring_nf
      have hhalf : (2 / 5 : ℝ) < Real.exp (-69 / 80 : ℝ) := by
        refine lt_exp_of_sub_gt (by norm_num) 5 (by norm_num) ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
      rw [hsq]
      nlinarith
    have hx_val : x = -Real.exp ((3 / 2 : ℝ) * (x - 1)) := hx_eq
    linarith
  have hq_neg : 1 - 2 * ρ_odd < 0 := by
    have hgt := poissonShiftedStep_three_halves.2.2.2.2.2.2.1.1
    dsimp [ρ_odd]
    linarith
  constructor <;> nlinarith

end Section3Example

section Section4Example

/-! ### Section 4 Example: `X_n + 2 ~ Poi(r)` with `2 < r` -/

/-- Convolution of two shifted Poisson measures adds their rates and shifts by `-2`. -/
theorem poissonShiftedMeasure_conv_poissonShiftedMeasure (r₁ r₂ : ℝ≥0) :
    poissonShiftedMeasure r₁ ∗ poissonShiftedMeasure r₂ =
      (poissonMeasure (r₁ + r₂)).map (fun m : ℕ ↦ (m : ℤ) - 2) := by
  have hf : Measurable (fun m : ℕ ↦ (m : ℤ) - 1) := Measurable.of_discrete
  have hcomp : (fun p : ℕ × ℕ ↦ ((p.1 : ℤ) - 1) + ((p.2 : ℤ) - 1)) =
      (fun m : ℕ ↦ (m : ℤ) - 2) ∘ (fun p : ℕ × ℕ ↦ p.1 + p.2) := by
    ext p
    simp only [Function.comp_apply, Nat.cast_add]
    ring
  rw [poissonShiftedMeasure_def, poissonShiftedMeasure_def, Measure.conv,
    Measure.map_prod_map (poissonMeasure r₁) (poissonMeasure r₂) hf hf,
    Measure.map_map measurable_add (hf.prodMap hf)]
  change ((poissonMeasure r₁).prod (poissonMeasure r₂)).map
      (fun p : ℕ × ℕ ↦ ((p.1 : ℤ) - 1) + ((p.2 : ℤ) - 1)) = _
  rw [hcomp, ← Measure.map_map Measurable.of_discrete measurable_add]
  change ((poissonMeasure r₁) ∗ (poissonMeasure r₂)).map (fun m : ℕ ↦ (m : ℤ) - 2) = _
  rw [poissonMeasure_conv_poissonMeasure r₁ r₂]

/-- The law of `Y - 2` for `Y ~ poissonMeasure r` is the convolution square
`poissonShiftedMeasure (r / 2) ∗ poissonShiftedMeasure (r / 2)`. -/
theorem map_poissonTwoShifted_eq_conv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ≥0} {Y : Ω → ℕ} (hY : HasLaw Y (poissonMeasure r) P) :
    P.map (fun ω ↦ (Y ω : ℤ) - 2) =
      poissonShiftedMeasure (r / 2) ∗ poissonShiftedMeasure (r / 2) := by
  have hhalf : r / 2 + r / 2 = r := Subtype.ext (add_halves (r : ℝ))
  rw [poissonShiftedMeasure_conv_poissonShiftedMeasure, hhalf]
  have hcomp : (fun ω ↦ (Y ω : ℤ) - 2) = (fun m : ℕ ↦ (m : ℤ) - 2) ∘ Y := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable
    hY.aemeasurable, hY.map_eq]

/-- For `Y ~ poissonMeasure r`, the doubly-shifted increment `Y - 2` has a separable distribution
on `ℤ`. -/
theorem isSeparable_poissonTwoShifted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ≥0} {Y : Ω → ℕ} (hY : HasLaw Y (poissonMeasure r) P) :
    IsSeparable P (fun ω ↦ (Y ω : ℤ) - 2) := by
  rw [isSeparable_iff]
  exact ⟨poissonShiftedMeasure (r / 2), inferInstance, (map_poissonTwoShifted_eq_conv hY).symm⟩

/-- Almost surely (in fact everywhere), `(-2 : ℤ) ≤ (Y ω : ℤ) - 2`. -/
theorem ae_neg_two_le_poissonTwoShifted {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℕ) : ∀ᵐ ω ∂P, (-2 : ℤ) ≤ (Y ω : ℤ) - 2 :=
  Eventually.of_forall fun ω ↦ by omega

/-- Integrability of `((Y ω : ℤ) - 2 : ℝ)` for `Y ~ poissonMeasure r`. -/
theorem integrable_poissonTwoShifted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ≥0} {Y : Ω → ℕ} (hY : HasLaw Y (poissonMeasure r) P) :
    Integrable (fun ω ↦ (((Y ω : ℤ) - 2 : ℤ) : ℝ)) P := by
  have hint_nat : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 1) zero_le_one
  have hint_sub : Integrable (fun n : ℕ ↦ (((n : ℤ) - 2 : ℤ) : ℝ)) (poissonMeasure r) := by
    simpa [Pi.sub_def, Int.cast_sub] using hint_nat.sub (integrable_const (2 : ℝ))
  have hcomp : (fun ω ↦ (((Y ω : ℤ) - 2 : ℤ) : ℝ)) =
      (fun n : ℕ ↦ (((n : ℤ) - 2 : ℤ) : ℝ)) ∘ Y := rfl
  rw [hcomp]
  exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    hY.aemeasurable).1 (hY.map_eq.symm ▸ hint_sub)

/-- Mean increment `∫ ω, ((Y ω : ℤ) - 2 : ℝ) ∂P = r - 2` for `Y ~ poissonMeasure r`. -/
theorem integral_poissonTwoShifted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ≥0} {Y : Ω → ℕ} (hY : HasLaw Y (poissonMeasure r) P) :
    ∫ ω, (((Y ω : ℤ) - 2 : ℤ) : ℝ) ∂P = (r : ℝ) - 2 := by
  have hint_nat : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 1) zero_le_one
  have hcomp : ∫ ω, (((Y ω : ℤ) - 2 : ℤ) : ℝ) ∂P =
      ∫ n : ℕ, (((n : ℤ) - 2 : ℤ) : ℝ) ∂(P.map Y) :=
    (integral_map (f := fun n : ℕ ↦ (((n : ℤ) - 2 : ℤ) : ℝ))
      hY.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
  rw [hcomp, hY.map_eq]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_two]
  rw [integral_sub hint_nat (integrable_const (2 : ℝ)),
    TauCeti.Probability.integral_natCast_poissonMeasure, integral_const, probReal_univ,
    smul_eq_mul, one_mul]

/-- Joint specialization of `corollary_asf_of_iid` and `corollary_asf` to any i.i.d. doubly-shifted
Poisson increment sequence `X_n = Y_n - 2` with `Y_n ~ poissonMeasure r` and `2 < r`, connecting
the negativity probability starting at `k : ℕ` directly to the left-continuous
`poissonShiftedStep` walk on `poissonInfinitePi (r / 2)` and verifying
`poissonShiftedMeasure (r / 2)` as the unique left-continuous convolution square root. -/
theorem corollary_asf_poissonTwoShifted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ≥0} {Y : ℕ → Ω → ℕ}
    (hYm : ∀ n, Measurable (Y n)) (hYindep : iIndepFun Y P)
    (hYlaw : ∀ n, HasLaw (Y n) (poissonMeasure r) P) (hr : 2 < (r : ℝ)) (k : ℕ) :
    IsSeparable P (fun ω ↦ (Y 0 ω : ℤ) - 2) ∧
      (∀ᵐ ω ∂P, (-2 : ℤ) ≤ (Y 0 ω : ℤ) - 2) ∧
      ∫ ω, (((Y 0 ω : ℤ) - 2 : ℤ) : ℝ) ∂P = (r : ℝ) - 2 ∧
      0 < ∫ ω, (((Y 0 ω : ℤ) - 2 : ℤ) : ℝ) ∂P ∧
      P.real (negEvent (walkFrom (fun n ω ↦ (Y n ω : ℤ) - 2) (k : ℤ))) =
        rhoProb (poissonInfinitePi (r / 2)) (walkSum poissonShiftedStep) ^ (k + 1) *
          (1 - (sigmaProb (poissonInfinitePi (r / 2)) (walkSum poissonShiftedStep) / 2) *
            ((1 - (1 - 2 * rhoOddProb (poissonInfinitePi (r / 2))
                (walkSum poissonShiftedStep)) ^ (k + 1)) /
              (1 - tauProb (poissonInfinitePi (r / 2)) (walkSum poissonShiftedStep) *
                (1 - tauOddProb (poissonInfinitePi (r / 2)) (walkSum poissonShiftedStep))))) ∧
      (∃! ν : Measure ℤ,
        IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, (-1 : ℤ) ≤ y) ∧
          ν ∗ ν = P.map (fun ω ↦ (Y 0 ω : ℤ) - 2) ∧
          ∀ [IsProbabilityMeasure ν],
            P.real (negEvent (walkFrom (fun n ω ↦ (Y n ω : ℤ) - 2) (k : ℤ))) =
              rhoProb (walkLaw ν 0) (fun n w ↦ w n) ^ (k + 1) *
                (1 - (sigmaProb (walkLaw ν 0) (fun n w ↦ w n) / 2) *
                  ((1 - (1 - 2 * rhoOddProb (walkLaw ν 0) (fun n w ↦ w n)) ^ (k + 1)) /
                    (1 - tauProb (walkLaw ν 0) (fun n w ↦ w n) *
                      (1 - tauOddProb (walkLaw ν 0) (fun n w ↦ w n)))))) := by
  have hXm : ∀ n, Measurable (fun ω ↦ (Y n ω : ℤ) - 2) :=
    fun n ↦ (Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℤ) - 2)).comp (hYm n)
  have hind : iIndepFun (fun n ω ↦ (Y n ω : ℤ) - 2) P :=
    hYindep.comp (fun _ m ↦ (m : ℤ) - 2) (fun _ ↦ Measurable.of_discrete)
  have hident : ∀ n, IdentDistrib (fun ω ↦ (Y n ω : ℤ) - 2) (fun ω ↦ (Y 0 ω : ℤ) - 2) P P :=
    fun n ↦ ((hYlaw n).identDistrib (hYlaw 0)).comp
      (Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℤ) - 2))
  have hge2 := ae_neg_two_le_poissonTwoShifted P (Y 0)
  have hint := integral_poissonTwoShifted (hYlaw 0)
  have hdrift : 0 < ∫ ω, (((Y 0 ω : ℤ) - 2 : ℤ) : ℝ) ∂P := by
    rw [hint]
    linarith
  have hsep := isSeparable_poissonTwoShifted (hYlaw 0)
  have hYident_aux : ∀ n, IdentDistrib (poissonShiftedStep n) (poissonShiftedStep 0)
      (poissonInfinitePi (r / 2)) (poissonInfinitePi (r / 2)) :=
    fun n ↦ ((hasLaw_poissonShiftedStep (r / 2) n).identDistrib
      (hasLaw_poissonShiftedStep (r / 2) 0))
  have hind01 : IndepFun (poissonShiftedStep 0) (poissonShiftedStep 1)
      (poissonInfinitePi (r / 2)) :=
    (iIndepFun_poissonShiftedStep (r / 2)).indepFun (by decide : (0 : ℕ) ≠ 1)
  have hsum : IdentDistrib (poissonShiftedStep 0 + poissonShiftedStep 1)
      (fun ω ↦ (Y 0 ω : ℤ) - 2) (poissonInfinitePi (r / 2)) P := by
    refine ⟨((measurable_poissonShiftedStep 0).add (measurable_poissonShiftedStep 1)).aemeasurable,
      (hXm 0).aemeasurable, ?_⟩
    rw [hind01.map_add_eq_map_conv_map (measurable_poissonShiftedStep 0)
        (measurable_poissonShiftedStep 1),
      (hasLaw_poissonShiftedStep (r / 2) 0).map_eq,
      (hasLaw_poissonShiftedStep (r / 2) 1).map_eq,
      map_poissonTwoShifted_eq_conv (hYlaw 0)]
  exact ⟨hsep, hge2, hint, hdrift,
    corollary_asf_of_iid hXm hind hident hge2 hdrift measurable_poissonShiftedStep
      (iIndepFun_poissonShiftedStep (r / 2)) hYident_aux hsum k,
    corollary_asf hXm hind hident hge2 hdrift hsep k⟩

/-- Canonical specialization of `corollary_asf_poissonTwoShifted` to `(poissonInfinitePi r,
poissonTwoShiftedStep)` for every rate `r : ℝ≥0` with `2 < (r : ℝ)` and `k : ℕ`. -/
theorem corollary_asf_poissonTwoShiftedStep (r : ℝ≥0) (hr : 2 < (r : ℝ)) (k : ℕ) :
    IsSeparable (poissonInfinitePi r) (poissonTwoShiftedStep 0) ∧
      (∀ᵐ ω ∂(poissonInfinitePi r), (-2 : ℤ) ≤ poissonTwoShiftedStep 0 ω) ∧
      ∫ ω, (poissonTwoShiftedStep 0 ω : ℝ) ∂(poissonInfinitePi r) = (r : ℝ) - 2 ∧
      0 < ∫ ω, (poissonTwoShiftedStep 0 ω : ℝ) ∂(poissonInfinitePi r) ∧
      (poissonInfinitePi r).real (negEvent (walkFrom poissonTwoShiftedStep (k : ℤ))) =
        rhoProb (poissonInfinitePi (r / 2)) (walkSum poissonShiftedStep) ^ (k + 1) *
          (1 - (sigmaProb (poissonInfinitePi (r / 2)) (walkSum poissonShiftedStep) / 2) *
            ((1 - (1 - 2 * rhoOddProb (poissonInfinitePi (r / 2))
                (walkSum poissonShiftedStep)) ^ (k + 1)) /
              (1 - tauProb (poissonInfinitePi (r / 2)) (walkSum poissonShiftedStep) *
                (1 - tauOddProb (poissonInfinitePi (r / 2)) (walkSum poissonShiftedStep))))) ∧
      (∃! ν : Measure ℤ,
        IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, (-1 : ℤ) ≤ y) ∧
          ν ∗ ν = (poissonInfinitePi r).map (poissonTwoShiftedStep 0) ∧
          ∀ [IsProbabilityMeasure ν],
            (poissonInfinitePi r).real (negEvent (walkFrom poissonTwoShiftedStep (k : ℤ))) =
              rhoProb (walkLaw ν 0) (fun n w ↦ w n) ^ (k + 1) *
                (1 - (sigmaProb (walkLaw ν 0) (fun n w ↦ w n) / 2) *
                  ((1 - (1 - 2 * rhoOddProb (walkLaw ν 0) (fun n w ↦ w n)) ^ (k + 1)) /
                    (1 - tauProb (walkLaw ν 0) (fun n w ↦ w n) *
                      (1 - tauOddProb (walkLaw ν 0) (fun n w ↦ w n)))))) := by
  rw [poissonTwoShiftedStep_def]
  exact corollary_asf_poissonTwoShifted (fun n ↦ measurable_pi_apply n)
    (iIndepFun_eval_poissonInfinitePi r) (hasLaw_eval_poissonInfinitePi r) hr k

/-- Concrete instantiation of `corollary_asf_poissonTwoShiftedStep` at rate `r = 3`, verifying
joint non-vacuity of `corollary_asf` and expressing the negativity probability of
`poissonTwoShiftedStep` starting at `k : ℕ` directly via the left-continuous `poissonShiftedStep`
walk on `poissonInfinitePi (3 / 2)` (`r / 2 = 3 / 2`). -/
theorem poissonTwoShiftedStep_three (k : ℕ) :
    IsSeparable (poissonInfinitePi 3) (poissonTwoShiftedStep 0) ∧
      (∀ᵐ ω ∂(poissonInfinitePi 3), (-2 : ℤ) ≤ poissonTwoShiftedStep 0 ω) ∧
      ∫ ω, (poissonTwoShiftedStep 0 ω : ℝ) ∂(poissonInfinitePi 3) = 1 ∧
      (poissonInfinitePi 3).real (negEvent (walkFrom poissonTwoShiftedStep (k : ℤ))) =
        rhoProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) ^ (k + 1) *
          (1 - (sigmaProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) / 2) *
            ((1 - (1 - 2 * rhoOddProb (poissonInfinitePi (3 / 2))
                (walkSum poissonShiftedStep)) ^ (k + 1)) /
              (1 - tauProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep) *
                (1 - tauOddProb (poissonInfinitePi (3 / 2)) (walkSum poissonShiftedStep))))) ∧
      (∃! ν : Measure ℤ,
        IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, (-1 : ℤ) ≤ y) ∧
          ν ∗ ν = (poissonInfinitePi 3).map (poissonTwoShiftedStep 0) ∧
          ∀ [IsProbabilityMeasure ν],
            (poissonInfinitePi 3).real (negEvent (walkFrom poissonTwoShiftedStep (k : ℤ))) =
              rhoProb (walkLaw ν 0) (fun n w ↦ w n) ^ (k + 1) *
                (1 - (sigmaProb (walkLaw ν 0) (fun n w ↦ w n) / 2) *
                  ((1 - (1 - 2 * rhoOddProb (walkLaw ν 0) (fun n w ↦ w n)) ^ (k + 1)) /
                    (1 - tauProb (walkLaw ν 0) (fun n w ↦ w n) *
                      (1 - tauOddProb (walkLaw ν 0) (fun n w ↦ w n)))))) := by
  have hr : 2 < ((3 : ℝ≥0) : ℝ) := by norm_num
  obtain ⟨hsep, hge2, hint, _, hprob, huniq⟩ := corollary_asf_poissonTwoShiftedStep 3 hr k
  have hhalf : (3 : ℝ≥0) / 2 = (3 / 2 : ℝ≥0) := rfl
  rw [hhalf] at hprob
  refine ⟨hsep, hge2, ?_, hprob, huniq⟩
  rw [hint, NNReal.coe_ofNat]
  norm_num

end Section4Example

end Papers.arxiv_2407_06903
