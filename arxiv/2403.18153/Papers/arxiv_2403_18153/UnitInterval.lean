/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Aldous, Madelyn Cruz, Shi Feng,
   "Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures",
   arXiv:2403.18153, https://arxiv.org/abs/2403.18153. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2403_18153.Binomial
public import Papers.arxiv_2403_18153.Feller
public import Papers.arxiv_2403_18153.SymmetryFixedPoints

import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The Unit Interval $[0, 1]$: Densities, $\{0, 1\}$-Uniqueness, and Support Endpoints

Formalizes unit-interval reflection symmetry, tilted density distributions, $k = 4$ uniqueness on
$\{0, 1\}$, and compact support-endpoint lemmas for `nearestKernel` and `nearestStationary`
($\pi_{j,k}$) on `unitInterval` ($[0, 1]$) under standard Lean axioms:

* **Reflection and densities**: reflection isometry `unitIntervalReflect`, the uniform measure
  `unitIntervalUniformProb` ($U[0,1]$) with reflection symmetry along iterates and limits, and the
  tilted distributions `unitIntervalTiltedProb` ($T[0,1]$, density $\frac{1}{2} + u$) and
  `unitIntervalMoreTiltedProb` ($TT[0,1]$, density $2u$), all with full support,
  `NullSingletonClass`, and tie-free distance laws (`HasAEDistTiesFree`).
* **$\{0, 1\}$-supported uniqueness for $k = 4$**: any $\pi_{j,4}$-invariant measure supported on
  $\{0, 1\}$ with positive mass at both endpoints equals `twoPointProb 0 1`.
* **Support-endpoint helpers**: `sInf_mem_support`, `sSup_mem_support`,
  `measure_Ico_pos_of_sInf_lt`, `measure_Ioc_pos_of_lt_sSup`, `eq_diracProb_of_sInf_eq_sSup`, and
  transformation laws under `unitIntervalReflect`.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 1 (line 232),
  Section 3.3 (lines 461–466, Fig. `\ref{Fig:U122}`), Section 7.1–7.2 (lines 884–1108), and
  preliminaries for Section 7.3.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18153

open MeasureTheory Set Filter Topology ProbabilityTheory Finset
open scoped ENNReal NNReal ProbabilityTheory

section UnitIntervalReflectionAndDensities

/-- Reflection `x ↦ 1 - x` on `unitInterval`. -/
def unitIntervalReflect (x : unitInterval) : unitInterval :=
  ⟨1 - (x : ℝ), unitInterval.one_sub_nonneg x, unitInterval.one_sub_le_one x⟩

/-- Definitional unfolding of `unitIntervalReflect`. -/
theorem unitIntervalReflect_def (x : unitInterval) :
    unitIntervalReflect x =
      ⟨1 - (x : ℝ), unitInterval.one_sub_nonneg x, unitInterval.one_sub_le_one x⟩ := by rfl

/-- Real value of `unitIntervalReflect x`. -/
@[simp]
theorem coe_unitIntervalReflect (x : unitInterval) :
    (unitIntervalReflect x : ℝ) = 1 - (x : ℝ) := by rfl

/-- `unitIntervalReflect` coincides with Mathlib's `unitInterval.symm`. -/
theorem unitIntervalReflect_eq_symm : unitIntervalReflect = unitInterval.symm := by
  funext x
  exact Subtype.ext (unitInterval.coe_symm_eq x).symm

/-- Reflection sends `0` to `1`. -/
@[simp]
theorem unitIntervalReflect_zero : unitIntervalReflect 0 = 1 := by
  apply Subtype.ext; norm_num

/-- Reflection sends `1` to `0`. -/
@[simp]
theorem unitIntervalReflect_one : unitIntervalReflect 1 = 0 := by
  apply Subtype.ext; norm_num

/-- `unitIntervalReflect` is an involution. -/
@[simp]
theorem unitIntervalReflect_symm (x : unitInterval) :
    unitIntervalReflect (unitIntervalReflect x) = x := by
  apply Subtype.ext; simp

/-- `unitIntervalReflect` is an isometry of `unitInterval`. -/
theorem isometry_unitIntervalReflect : Isometry unitIntervalReflect :=
  Isometry.of_dist_eq fun x y ↦ by
    simp only [Subtype.dist_eq, Real.dist_eq, coe_unitIntervalReflect]
    rw [show (1 - (x : ℝ)) - (1 - (y : ℝ)) = -((x : ℝ) - (y : ℝ)) by ring, abs_neg]

/-- `unitIntervalReflect` preserves Lebesgue volume on `unitInterval`. -/
theorem measurePreserving_unitIntervalReflect :
    MeasurePreserving unitIntervalReflect (volume : Measure unitInterval) volume := by
  rw [unitIntervalReflect_eq_symm]
  exact unitInterval.measurePreserving_symm

private lemma lintegral_reflect_add_eq_one {f : unitInterval → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u : unitInterval, 0 ≤ f u)
    (hf_symm : ∀ u : unitInterval, f u + f (unitIntervalReflect u) = 2) :
    ∫⁻ u : unitInterval, ENNReal.ofReal (f u) ∂volume = 1 := by
  have hcomp : ∫⁻ u : unitInterval, ENNReal.ofReal (f (unitIntervalReflect u)) ∂volume =
      ∫⁻ u : unitInterval, ENNReal.ofReal (f u) ∂volume := by
    conv_rhs => rw [← measurePreserving_unitIntervalReflect.map_eq]
    exact (lintegral_map hf_meas.ennreal_ofReal
      isometry_unitIntervalReflect.continuous.measurable).symm
  have hadd : ∫⁻ u : unitInterval, ENNReal.ofReal (f u) ∂volume +
      ∫⁻ u : unitInterval, ENNReal.ofReal (f (unitIntervalReflect u)) ∂volume = 2 := by
    rw [← lintegral_add_left hf_meas.ennreal_ofReal]
    have hpt : ∀ u : unitInterval,
        ENNReal.ofReal (f u) + ENNReal.ofReal (f (unitIntervalReflect u)) = 2 := fun u ↦ by
      rw [← ENNReal.ofReal_add (hf_nonneg u) (hf_nonneg _), hf_symm u, ENNReal.ofReal_ofNat]
    simp_rw [hpt, lintegral_const, measure_univ, mul_one]
  rw [hcomp, ← two_mul] at hadd
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp (by simpa using hadd)

/-- The uniform probability distribution $U[0, 1]$ on `unitInterval`. -/
def unitIntervalUniformProb : ProbabilityMeasure unitInterval :=
  ⟨volume, inferInstance⟩

/-- Definitional unfolding of `unitIntervalUniformProb`. -/
theorem unitIntervalUniformProb_def :
    unitIntervalUniformProb = ⟨volume, inferInstance⟩ := by rfl

/-- Underlying measure of `unitIntervalUniformProb`. -/
@[simp]
theorem coe_unitIntervalUniformProb :
    (unitIntervalUniformProb : Measure unitInterval) = volume := by rfl

/-- `unitIntervalUniformProb` has zero mass on every singleton. -/
theorem nullSingletonClass_unitIntervalUniformProb :
    NullSingletonClass (unitIntervalUniformProb : Measure unitInterval) :=
  ⟨fun x ↦ by rw [coe_unitIntervalUniformProb, measure_singleton]⟩

/-- `unitIntervalUniformProb` is invariant under `unitIntervalReflect`. -/
theorem unitIntervalUniformProb_map_reflect :
    unitIntervalUniformProb.map unitIntervalReflect = unitIntervalUniformProb := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, coe_unitIntervalUniformProb]
  exact measurePreserving_unitIntervalReflect.map_eq

/-- Every iterate `(nearestStationary · j k)^[n] unitIntervalUniformProb` is symmetric under
reflection. -/
theorem iterate_unitIntervalUniformProb_map_reflect (j k n : ℕ) :
    ((fun μ ↦ nearestStationary μ j k)^[n] unitIntervalUniformProb).map unitIntervalReflect =
      (fun μ ↦ nearestStationary μ j k)^[n] unitIntervalUniformProb :=
  iterate_nearestStationary_map_of_isometry isometry_unitIntervalReflect
    unitIntervalUniformProb_map_reflect j k n

/-- Any weak limit of iterates from `unitIntervalUniformProb` inherits reflection symmetry. -/
theorem tendsto_unitIntervalUniformProb_map_reflect
    {φ : ProbabilityMeasure unitInterval} {j k : ℕ}
    (htend : Tendsto
      (fun n ↦ (fun μ ↦ nearestStationary μ j k)^[n] unitIntervalUniformProb) atTop (𝓝 φ)) :
    φ.map unitIntervalReflect = φ :=
  tendsto_nearestStationary_iterate_map_of_isometry isometry_unitIntervalReflect
    unitIntervalUniformProb_map_reflect htend

/-- Density $f(u) = \frac{1}{2} + u$ of the slightly tilted distribution $T[0, 1]$. -/
def unitIntervalTiltedDensity (u : unitInterval) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 2 + (u : ℝ))

/-- Definitional unfolding of `unitIntervalTiltedDensity`. -/
theorem unitIntervalTiltedDensity_def :
    unitIntervalTiltedDensity = fun u : unitInterval ↦ ENNReal.ofReal (1 / 2 + (u : ℝ)) := by rfl

/-- Evaluation of `unitIntervalTiltedDensity`. -/
@[simp, grind =]
theorem unitIntervalTiltedDensity_apply (u : unitInterval) :
    unitIntervalTiltedDensity u = ENNReal.ofReal (1 / 2 + (u : ℝ)) := by rfl

/-- `volume.withDensity unitIntervalTiltedDensity` is a probability measure on `unitInterval`. -/
theorem isProbabilityMeasure_unitIntervalTiltedProb :
    IsProbabilityMeasure (volume.withDensity unitIntervalTiltedDensity) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_reflect_add_eq_one
    (continuous_const.add continuous_subtype_val).measurable
    (fun u ↦ by have := u.2.1; linarith)
    (fun u ↦ by simp only [coe_unitIntervalReflect]; ring)⟩

/-- Slightly tilted probability distribution $T[0, 1]$ with density $f(u) = \frac{1}{2} + u$. -/
def unitIntervalTiltedProb : ProbabilityMeasure unitInterval :=
  ⟨volume.withDensity unitIntervalTiltedDensity, isProbabilityMeasure_unitIntervalTiltedProb⟩

/-- Definitional unfolding of `unitIntervalTiltedProb`. -/
theorem unitIntervalTiltedProb_def :
    unitIntervalTiltedProb =
      ⟨volume.withDensity unitIntervalTiltedDensity, isProbabilityMeasure_unitIntervalTiltedProb⟩ :=
  by rfl

/-- Underlying measure of `unitIntervalTiltedProb`. -/
@[simp]
theorem coe_unitIntervalTiltedProb :
    (unitIntervalTiltedProb : Measure unitInterval) =
      volume.withDensity unitIntervalTiltedDensity := by rfl

/-- `unitIntervalTiltedProb` has zero mass on every singleton. -/
theorem nullSingletonClass_unitIntervalTiltedProb :
    NullSingletonClass (unitIntervalTiltedProb : Measure unitInterval) :=
  ⟨fun x ↦ by
    rw [coe_unitIntervalTiltedProb]
    exact withDensity_absolutelyContinuous volume unitIntervalTiltedDensity
      (measure_singleton x)⟩

/-- Density $f(u) = 2u$ of the more tilted distribution $TT[0, 1]$. -/
def unitIntervalMoreTiltedDensity (u : unitInterval) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (u : ℝ))

/-- Definitional unfolding of `unitIntervalMoreTiltedDensity`. -/
theorem unitIntervalMoreTiltedDensity_def :
    unitIntervalMoreTiltedDensity = fun u : unitInterval ↦ ENNReal.ofReal (2 * (u : ℝ)) := by rfl

/-- Evaluation of `unitIntervalMoreTiltedDensity`. -/
@[simp, grind =]
theorem unitIntervalMoreTiltedDensity_apply (u : unitInterval) :
    unitIntervalMoreTiltedDensity u = ENNReal.ofReal (2 * (u : ℝ)) := by rfl

/-- `volume.withDensity unitIntervalMoreTiltedDensity` is a probability measure on `unitInterval`.
-/
theorem isProbabilityMeasure_unitIntervalMoreTiltedProb :
    IsProbabilityMeasure (volume.withDensity unitIntervalMoreTiltedDensity) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_reflect_add_eq_one
    (continuous_const.mul continuous_subtype_val).measurable
    (fun u ↦ by have := u.2.1; linarith)
    (fun u ↦ by simp only [coe_unitIntervalReflect]; ring)⟩

/-- More tilted probability distribution $TT[0, 1]$ with density $f(u) = 2u$. -/
def unitIntervalMoreTiltedProb : ProbabilityMeasure unitInterval :=
  ⟨volume.withDensity unitIntervalMoreTiltedDensity,
    isProbabilityMeasure_unitIntervalMoreTiltedProb⟩

/-- Definitional unfolding of `unitIntervalMoreTiltedProb`. -/
theorem unitIntervalMoreTiltedProb_def :
    unitIntervalMoreTiltedProb =
      ⟨volume.withDensity unitIntervalMoreTiltedDensity,
        isProbabilityMeasure_unitIntervalMoreTiltedProb⟩ := by rfl

/-- Underlying measure of `unitIntervalMoreTiltedProb`. -/
@[simp]
theorem coe_unitIntervalMoreTiltedProb :
    (unitIntervalMoreTiltedProb : Measure unitInterval) =
      volume.withDensity unitIntervalMoreTiltedDensity := by rfl

/-- `unitIntervalMoreTiltedProb` has zero mass on every singleton. -/
theorem nullSingletonClass_unitIntervalMoreTiltedProb :
    NullSingletonClass (unitIntervalMoreTiltedProb : Measure unitInterval) :=
  ⟨fun x ↦ by
    rw [coe_unitIntervalMoreTiltedProb]
    exact withDensity_absolutelyContinuous volume unitIntervalMoreTiltedDensity
      (measure_singleton x)⟩

/-- Lebesgue volume on `unitInterval` has full topological support `Set.univ`. -/
theorem support_volume_unitInterval :
    Measure.support (volume : Measure unitInterval) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true, Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  let a : unitInterval := ⟨max 0 ((x : ℝ) - r / 2), le_max_left 0 _,
    max_le zero_le_one (by linarith [x.2.2])⟩
  let b : unitInterval := ⟨min 1 ((x : ℝ) + r / 2), le_min zero_le_one (by linarith [x.2.1, hr.le]),
    min_le_left 1 _⟩
  have hab : a < b := by
    change (a : ℝ) < (b : ℝ)
    exact max_lt (lt_min zero_lt_one (by linarith [x.2.1, hr]))
      (lt_min (by linarith [x.2.2, hr]) (by linarith [hr]))
  have hsub : Set.Ioo a b ⊆ U := fun y hy ↦ hrU (by
    change dist y x < r
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    have ha : max 0 ((x : ℝ) - r / 2) < (y : ℝ) := hy.1
    have hb : (y : ℝ) < min 1 ((x : ℝ) + r / 2) := hy.2
    constructor <;> linarith [le_max_right 0 ((x : ℝ) - r / 2),
      min_le_right 1 ((x : ℝ) + r / 2)])
  have hvol : 0 < (volume : Measure unitInterval) (Set.Ioo a b) := by
    rw [unitInterval.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr hab
  exact hvol.trans_le (measure_mono hsub)

/-- `unitIntervalUniformProb` has full topological support `Set.univ`. -/
theorem support_unitIntervalUniformProb :
    Measure.support (unitIntervalUniformProb : Measure unitInterval) = Set.univ :=
  support_volume_unitInterval

/-- `unitIntervalTiltedProb` has full topological support `Set.univ`. -/
theorem support_unitIntervalTiltedProb :
    Measure.support (unitIntervalTiltedProb : Measure unitInterval) = Set.univ := by
  have hac : (volume : Measure unitInterval) ≪ volume.withDensity unitIntervalTiltedDensity :=
    withDensity_absolutelyContinuous'
      (continuous_const.add continuous_subtype_val).measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun u ↦ by
        rw [unitIntervalTiltedDensity_apply, ne_eq, ENNReal.ofReal_eq_zero]
        linarith [u.2.1])
  exact Set.eq_univ_of_univ_subset (support_volume_unitInterval ▸ hac.support_mono)

/-- `unitIntervalMoreTiltedProb` has full topological support `Set.univ`. -/
theorem support_unitIntervalMoreTiltedProb :
    Measure.support (unitIntervalMoreTiltedProb : Measure unitInterval) = Set.univ := by
  have hnull : (volume : Measure unitInterval) {0} = 0 := measure_singleton 0
  have hae : ∀ᵐ u ∂(volume : Measure unitInterval), unitIntervalMoreTiltedDensity u ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun u hu ↦ ?_) hnull
    simp only [Set.mem_ofPred_eq, not_not, unitIntervalMoreTiltedDensity_apply,
      ENNReal.ofReal_eq_zero, Set.mem_singleton_iff] at hu ⊢
    exact Subtype.ext (show (u : ℝ) = 0 by linarith [u.2.1])
  have hac : (volume : Measure unitInterval) ≪ volume.withDensity unitIntervalMoreTiltedDensity :=
    withDensity_absolutelyContinuous'
      (continuous_const.mul continuous_subtype_val).measurable.ennreal_ofReal.aemeasurable hae
  exact Set.eq_univ_of_univ_subset (support_volume_unitInterval ▸ hac.support_mono)

/-- Any non-atomic probability measure on `unitInterval` has non-atomic distance distributions from
every point `s : unitInterval`. -/
theorem hasNonatomicDist_of_nullSingletonClass_unitInterval
    (θ : ProbabilityMeasure unitInterval) [NullSingletonClass (θ : Measure unitInterval)]
    (s : unitInterval) : HasNonatomicDist θ s := by
  rw [hasNonatomicDist_iff]
  refine ⟨fun r ↦ ?_⟩
  have hmeas : Measurable (dist s) := (continuous_const.dist continuous_id).measurable
  rw [Measure.map_apply hmeas (measurableSet_singleton r)]
  have hsub : dist s ⁻¹' {r} ⊆
      Subtype.val ⁻¹' ({(s : ℝ) - r, (s : ℝ) + r} : Set ℝ) := fun y hy ↦ by
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.dist_eq,
      Real.dist_eq] at hy ⊢
    rcases (abs_eq (abs_nonneg _ |>.trans_eq hy)).mp hy with h | h
    · left; linarith
    · right; linarith
  have hfin : (Subtype.val ⁻¹' ({(s : ℝ) - r, (s : ℝ) + r} : Set ℝ) : Set unitInterval).Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn (Set.toFinite _)
  exact measure_mono_null hsub (hfin.measure_zero _)

/-- Any non-atomic probability measure on `unitInterval` has no distance ties at any `s`. -/
theorem hasNoDistTiesAt_of_nullSingletonClass_unitInterval
    (θ : ProbabilityMeasure unitInterval) [NullSingletonClass (θ : Measure unitInterval)]
    (s : unitInterval) : HasNoDistTiesAt θ s :=
  (hasNonatomicDist_iff_hasNoDistTiesAt θ s).mp
    (hasNonatomicDist_of_nullSingletonClass_unitInterval θ s)

/-- Any non-atomic probability measure on `unitInterval` satisfies `HasAEDistTiesFree`. -/
theorem hasAEDistTiesFree_of_nullSingletonClass_unitInterval
    (θ : ProbabilityMeasure unitInterval) [NullSingletonClass (θ : Measure unitInterval)] :
    HasAEDistTiesFree θ :=
  hasAEDistTiesFree_iff.mpr
    (Eventually.of_forall (hasNonatomicDist_of_nullSingletonClass_unitInterval θ))

/-- For any non-atomic probability measure `θ` on `unitInterval`, `nearestKernel θ j k` is a
Feller transition kernel. -/
theorem isFellerKernel_nearestKernel_of_nullSingletonClass_unitInterval
    (θ : ProbabilityMeasure unitInterval) [NullSingletonClass (θ : Measure unitInterval)]
    (j k : ℕ) : IsFellerKernel (nearestKernel θ j k) :=
  isFellerKernel_nearestKernel_of_forall (hasNoDistTiesAt_of_nullSingletonClass_unitInterval θ) j k

/-- `unitIntervalUniformProb` has a.e. tie-free distances. -/
theorem hasAEDistTiesFree_unitIntervalUniformProb :
    HasAEDistTiesFree unitIntervalUniformProb :=
  have _ := nullSingletonClass_unitIntervalUniformProb
  hasAEDistTiesFree_of_nullSingletonClass_unitInterval unitIntervalUniformProb

/-- `unitIntervalTiltedProb` has a.e. tie-free distances. -/
theorem hasAEDistTiesFree_unitIntervalTiltedProb :
    HasAEDistTiesFree unitIntervalTiltedProb :=
  have _ := nullSingletonClass_unitIntervalTiltedProb
  hasAEDistTiesFree_of_nullSingletonClass_unitInterval unitIntervalTiltedProb

/-- `unitIntervalMoreTiltedProb` has a.e. tie-free distances. -/
theorem hasAEDistTiesFree_unitIntervalMoreTiltedProb :
    HasAEDistTiesFree unitIntervalMoreTiltedProb :=
  have _ := nullSingletonClass_unitIntervalMoreTiltedProb
  hasAEDistTiesFree_of_nullSingletonClass_unitInterval unitIntervalMoreTiltedProb

end UnitIntervalReflectionAndDensities

section ZeroOneFourUniqueness

open scoped Papers.arxiv_2403_18153

private def boolToUnitInterval (b : Bool) : unitInterval :=
  if b then 1 else 0

private lemma isometry_boolToUnitInterval : Isometry boolToUnitInterval :=
  Isometry.of_dist_eq fun a b ↦ by
    change dist (boolToUnitInterval a) (boolToUnitInterval b) = if a = b then 0 else 1
    cases a <;> cases b <;> norm_num [boolToUnitInterval, Subtype.dist_eq, Real.dist_eq]

/-- Any $\pi_{j,4}$-invariant probability measure on `unitInterval` supported on $\{0, 1\}$ with
positive mass at both endpoints equals `twoPointProb 0 1`. -/
theorem unitInterval_zero_one_invariant_four_eq_twoPointProb
    (θ : ProbabilityMeasure unitInterval) {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4)
    (hinv : nearestStationary θ j 4 = θ)
    (hsupp : Measure.support (θ : Measure unitInterval) ⊆ {0, 1})
    (h0 : 0 < (θ : Measure unitInterval) {0})
    (h1 : 0 < (θ : Measure unitInterval) {1}) :
    θ = twoPointProb 0 1 := by
  have hcompl : (θ : Measure unitInterval) ({0, 1} : Set unitInterval)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsupp) Measure.measure_compl_support
  have hpair : (θ : Measure unitInterval) {0} + (θ : Measure unitInterval) {1} = 1 := by
    have huniv : (θ : Measure unitInterval) ({0, 1} : Set unitInterval) = 1 := by
      have hadd := measure_add_measure_compl (μ := (θ : Measure unitInterval))
        (Set.toFinite ({0, 1} : Set unitInterval)).measurableSet
      rwa [hcompl, add_zero, measure_univ] at hadd
    have hdisj : Disjoint ({0} : Set unitInterval) {1} :=
      Set.disjoint_singleton.mpr (by simp)
    rw [show ({0, 1} : Set unitInterval) = {0} ∪ {1} by rfl,
      measure_union hdisj (measurableSet_singleton 1)] at huniv
    exact huniv
  let p : ℝ := (θ : Measure unitInterval).real {1}
  have hp0 : 0 < p := ENNReal.toReal_pos h1.ne' (measure_ne_top _ _)
  have hp1_sub : 0 < (θ : Measure unitInterval).real {0} :=
    ENNReal.toReal_pos h0.ne' (measure_ne_top _ _)
  have hsum_real : (θ : Measure unitInterval).real {0} + p = 1 := by
    have hr := congrArg ENNReal.toReal hpair
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hr
  have hp1 : p < 1 := by linarith
  let θ' : ProbabilityMeasure Bool := twoElemProb p hp0.le hp1.le
  have hmap : θ'.map boolToUnitInterval = θ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    ext A hA
    rw [Measure.map_apply isometry_boolToUnitInterval.continuous.measurable hA]
    dsimp [θ']
    rw [coe_twoElemProb p hp0.le hp1.le]
    simp only [smul_apply, add_apply, smul_eq_mul,
      Measure.dirac_apply' _ (isometry_boolToUnitInterval.continuous.measurable hA)]
    have hpre : ∀ b : Bool,
        (boolToUnitInterval ⁻¹' A).indicator (1 : Bool → ℝ≥0∞) b =
          A.indicator 1 (boolToUnitInterval b) := fun _ ↦ rfl
    have h1eq : ENNReal.ofReal p = (θ : Measure unitInterval) {1} := by simp [p]
    have h0eq : ENNReal.ofReal (1 - p) = (θ : Measure unitInterval) {0} := by
      rw [show 1 - p = (θ : Measure unitInterval).real {0} by linarith, ofReal_measureReal]
    simp_rw [hpre, boolToUnitInterval, h1eq, h0eq]
    have hA_split : (θ : Measure unitInterval) A =
        (θ : Measure unitInterval) (A ∩ {0, 1}) := by
      have h := measure_inter_add_sdiff A (Set.toFinite ({0, 1} : Set unitInterval)).measurableSet
        (μ := (θ : Measure unitInterval))
      have hd : (θ : Measure unitInterval) (A \ {0, 1}) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hcompl
      rw [← h, hd, add_zero]
    rw [hA_split,
      show A ∩ {0, 1} = (A ∩ {1}) ∪ (A ∩ {0}) by
        ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff]; tauto,
      measure_union (Set.disjoint_singleton.mpr (by simp : (1 : unitInterval) ≠ 0) |>.mono
        Set.inter_subset_right Set.inter_subset_right) (hA.inter (measurableSet_singleton 0))]
    by_cases h1A : (1 : unitInterval) ∈ A <;> by_cases h0A : (0 : unitInterval) ∈ A <;>
      simp [h1A, h0A]
  have hinv_bool : nearestStationary θ' j 4 = θ' := by
    refine (eq_nearestStationary_of_invariant θ' hj1 hj4 (by decide) ?_).symm
    rw [Kernel.Invariant, Measure.ext_iff_singleton]
    intro c
    rw [Measure.bind_apply (measurableSet_singleton c) (Kernel.aemeasurable _), lintegral_fintype]
    have hker : ∀ b : Bool, nearestKernel θ' j 4 b {c} =
        nearestKernel θ j 4 (boolToUnitInterval b) {boolToUnitInterval c} := fun b ↦ by
      have hpre : boolToUnitInterval ⁻¹' {boolToUnitInterval c} = {c} := by
        ext x; cases x <;> cases c <;> simp [boolToUnitInterval]
      rw [← hpre, ← Measure.map_apply isometry_boolToUnitInterval.continuous.measurable
        (measurableSet_singleton _), nearestKernel_map_of_isometry_to isometry_boolToUnitInterval
        hmap j 4 b]
    simp_rw [hker]
    have h1eq : ENNReal.ofReal p = (θ : Measure unitInterval) {1} := by simp [p]
    have h0eq : ENNReal.ofReal (1 - p) = (θ : Measure unitInterval) {0} := by
      rw [show 1 - p = (θ : Measure unitInterval).real {0} by linarith, ofReal_measureReal]
    have hbind_u : ∑ b : Bool,
        nearestKernel θ j 4 (boolToUnitInterval b) {boolToUnitInterval c} *
          (θ' : Measure Bool) {b} =
        ∫⁻ x : unitInterval, nearestKernel θ j 4 x {boolToUnitInterval c}
          ∂(θ : Measure unitInterval) := by
      have hsub_compl : ∫⁻ x in ({0, 1} : Set unitInterval)ᶜ,
          nearestKernel θ j 4 x {boolToUnitInterval c} ∂(θ : Measure unitInterval) = 0 :=
        setLIntegral_measure_zero _ _ hcompl
      rw [← lintegral_add_compl _ (Set.toFinite ({0, 1} : Set unitInterval)).measurableSet,
        hsub_compl, add_zero, Set.pair_comm (0 : unitInterval) 1,
        lintegral_insert (by simp : (1 : unitInterval) ∉ ({0} : Set unitInterval)),
        lintegral_singleton, Fintype.sum_bool]
      simp only [boolToUnitInterval, ↓reduceIte, Bool.false_eq_true, θ', coe_twoElemProb,
        smul_apply, add_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton _),
        Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)),
        Set.indicator_of_notMem (by decide : true ∉ ({false} : Set Bool)),
        Pi.one_apply, smul_eq_mul, mul_one]
      rw [h1eq, h0eq]
      ring
    rw [hbind_u, ← Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _)]
    have hinv_u :
        (θ : Measure unitInterval).bind (nearestKernel θ j 4) = (θ : Measure unitInterval) := by
      simpa only [hinv] using (nearestStationary_invariant θ hj1 hj4 (by decide)).def
    rw [hinv_u]
    cases c <;> simp [θ', boolToUnitInterval, h0eq, h1eq]
  have hp_fix : binomialStationaryMap j 4 p = p := by
    have heq := congrArg (fun μ : ProbabilityMeasure Bool ↦ (μ : Measure Bool).real {true})
      (hinv_bool.symm.trans (nearestStationary_twoElemProb hj1 hj4 (by decide) hp0.le hp1.le))
    simp only [twoElemProb_real_true, θ'] at heq
    exact heq.symm
  have hp_iter : ∀ n : ℕ, (binomialStationaryMap j 4)^[n] p = p := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hp_fix]
  have hconst : (fun n ↦ (binomialStationaryMap j 4)^[n] p) = fun _ ↦ p := funext hp_iter
  have hclass := binomial_table_one_classification (j := j) (k := 4) (by decide) (by decide)
    hj1 hj4
  have hp_half : p = 1 / 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : p ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hp0, hlt⟩
      by_cases hj3 : j ≤ 3
      · have hI : IsBinomialTypeI j 4 := hclass.1.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hj3⟩)))
        have ht := isBinomialTypeI_iff.mp hI p hmem
        rw [hconst] at ht
        exact hp0.ne' (tendsto_nhds_unique (tendsto_const_nhds (x := p)) ht)
      · have hj4eq : j = 4 := by omega
        subst hj4eq
        have hII : IsBinomialTypeII 4 4 := hclass.2.1.mpr rfl
        have ht := isBinomialTypeII_iff.mp hII p hmem
        rw [hconst] at ht
        exact hlt.ne (tendsto_nhds_unique (tendsto_const_nhds (x := p)) ht)
    · have hmem : 1 - p ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
      have hiter_sub : ∀ n : ℕ, (binomialStationaryMap j 4)^[n] (1 - p) = 1 - p := fun n ↦ by
        rw [binomialStationaryMap_iterate_one_sub hj1 hj4 hp0.le hp1.le n, hp_iter n]
      have hconst_sub :
          (fun n ↦ (binomialStationaryMap j 4)^[n] (1 - p)) = fun _ ↦ 1 - p :=
        funext hiter_sub
      by_cases hj3 : j ≤ 3
      · have hI : IsBinomialTypeI j 4 := hclass.1.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hj3⟩)))
        have ht := isBinomialTypeI_iff.mp hI (1 - p) hmem
        rw [hconst_sub] at ht
        have h1p : 1 - p = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := 1 - p)) ht
        linarith
      · have hj4eq : j = 4 := by omega
        subst hj4eq
        have hII : IsBinomialTypeII 4 4 := hclass.2.1.mpr rfl
        have ht := isBinomialTypeII_iff.mp hII (1 - p) hmem
        rw [hconst_sub] at ht
        have h1p : 1 - p = 1 / 2 := tendsto_nhds_unique (tendsto_const_nhds (x := 1 - p)) ht
        linarith
  have hθ'_half : θ' = twoPointProb true false := by
    dsimp [θ']
    simp_rw [hp_half]
    exact twoElemProb_half (by norm_num) (by norm_num)
  rw [← hmap, hθ'_half]
  apply ProbabilityMeasure.toMeasure_injective
  have hmeas : Measurable boolToUnitInterval := isometry_boolToUnitInterval.continuous.measurable
  rw [ProbabilityMeasure.toMeasure_map, coe_twoPointProb, coe_twoPointProb,
    Measure.map_smul _ hmeas.aemeasurable, Measure.map_add _ _ hmeas,
    Measure.map_dirac' hmeas, Measure.map_dirac' hmeas]
  simp [boolToUnitInterval, add_comm]

end ZeroOneFourUniqueness

section UnitIntervalSupportEndpoints

/-- The infimum of the support of a probability measure on `unitInterval` lies in the support. -/
theorem sInf_mem_support (θ : ProbabilityMeasure unitInterval) :
    sInf (Measure.support (θ : Measure unitInterval)) ∈
      Measure.support (θ : Measure unitInterval) :=
  Measure.isClosed_support.csInf_mem (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _))
    (OrderBot.bddBelow _)

/-- The supremum of the support of a probability measure on `unitInterval` lies in the support. -/
theorem sSup_mem_support (θ : ProbabilityMeasure unitInterval) :
    sSup (Measure.support (θ : Measure unitInterval)) ∈
      Measure.support (θ : Measure unitInterval) :=
  Measure.isClosed_support.csSup_mem (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _))
    (OrderTop.bddAbove _)

/-- `sInf (support θ) ≤ sSup (support θ)` for any probability measure on `unitInterval`. -/
theorem sInf_le_sSup_support (θ : ProbabilityMeasure unitInterval) :
    sInf (Measure.support (θ : Measure unitInterval)) ≤
      sSup (Measure.support (θ : Measure unitInterval)) :=
  le_csSup (OrderTop.bddAbove _) (sInf_mem_support θ)

/-- The support of a probability measure on `unitInterval` is contained in `[sInf, sSup]`. -/
theorem support_subset_Icc_sInf_sSup (θ : ProbabilityMeasure unitInterval) :
    Measure.support (θ : Measure unitInterval) ⊆
      Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
        (sSup (Measure.support (θ : Measure unitInterval))) :=
  fun _ hx ↦ ⟨csInf_le (OrderBot.bddBelow _) hx, le_csSup (OrderTop.bddAbove _) hx⟩

/-- Complement of `[sInf (support), sSup (support)]` has measure zero. -/
theorem measure_Icc_compl_sInf_sSup_eq_zero (θ : ProbabilityMeasure unitInterval) :
    (θ : Measure unitInterval)
        (Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
          (sSup (Measure.support (θ : Measure unitInterval))))ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr (support_subset_Icc_sInf_sSup θ))
    Measure.measure_compl_support

/-- Every probability measure on `unitInterval` assigns mass `1` to `[sInf (support), sSup]`. -/
theorem measure_Icc_sInf_sSup_eq_one (θ : ProbabilityMeasure unitInterval) :
    (θ : Measure unitInterval)
        (Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
          (sSup (Measure.support (θ : Measure unitInterval)))) = 1 := by
  have hadd := measure_add_measure_compl (μ := (θ : Measure unitInterval))
    (s := Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
      (sSup (Measure.support (θ : Measure unitInterval)))) measurableSet_Icc
  rwa [measure_Icc_compl_sInf_sSup_eq_zero θ, add_zero, measure_univ] at hadd

/-- Real mass of `[sInf (support), sSup (support)]` is `1`. -/
theorem measureReal_Icc_sInf_sSup_eq_one (θ : ProbabilityMeasure unitInterval) :
    (θ : Measure unitInterval).real
        (Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
          (sSup (Measure.support (θ : Measure unitInterval)))) = 1 := by
  rw [measureReal_def, measure_Icc_sInf_sSup_eq_one, ENNReal.toReal_one]

/-- Every right-neighborhood `[sInf, x)` with `sInf < x` carries strictly positive mass. -/
theorem measure_Ico_pos_of_sInf_lt (θ : ProbabilityMeasure unitInterval) {x : unitInterval}
    (hx : sInf (Measure.support (θ : Measure unitInterval)) < x) :
    0 < (θ : Measure unitInterval)
      (Set.Ico (sInf (Measure.support (θ : Measure unitInterval))) x) := by
  have hopen : 0 < (θ : Measure unitInterval) (Set.Iio x) :=
    (Measure.mem_support_iff_forall _).mp (sInf_mem_support θ) _ (isOpen_Iio.mem_nhds hx)
  have hsub : Set.Iio x ⊆ Set.Ico (sInf (Measure.support (θ : Measure unitInterval))) x ∪
      (Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
        (sSup (Measure.support (θ : Measure unitInterval))))ᶜ := fun y hy ↦ by
    by_cases hc : y ∈ Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
        (sSup (Measure.support (θ : Measure unitInterval)))
    · exact Or.inl ⟨hc.1, hy⟩
    · exact Or.inr hc
  have hle := (measure_mono (μ := (θ : Measure unitInterval)) hsub).trans (measure_union_le _ _)
  rw [measure_Icc_compl_sInf_sSup_eq_zero θ, add_zero] at hle
  exact hopen.trans_le hle

/-- Every left-neighborhood `(x, sSup]` with `x < sSup` carries strictly positive mass. -/
theorem measure_Ioc_pos_of_lt_sSup (θ : ProbabilityMeasure unitInterval) {x : unitInterval}
    (hx : x < sSup (Measure.support (θ : Measure unitInterval))) :
    0 < (θ : Measure unitInterval)
      (Set.Ioc x (sSup (Measure.support (θ : Measure unitInterval)))) := by
  have hopen : 0 < (θ : Measure unitInterval) (Set.Ioi x) :=
    (Measure.mem_support_iff_forall _).mp (sSup_mem_support θ) _ (isOpen_Ioi.mem_nhds hx)
  have hsub : Set.Ioi x ⊆ Set.Ioc x (sSup (Measure.support (θ : Measure unitInterval))) ∪
      (Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
        (sSup (Measure.support (θ : Measure unitInterval))))ᶜ := fun y hy ↦ by
    by_cases hc : y ∈ Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
        (sSup (Measure.support (θ : Measure unitInterval)))
    · exact Or.inl ⟨hy, hc.2⟩
    · exact Or.inr hc
  have hle := (measure_mono (μ := (θ : Measure unitInterval)) hsub).trans (measure_union_le _ _)
  rw [measure_Icc_compl_sInf_sSup_eq_zero θ, add_zero] at hle
  exact hopen.trans_le hle

/-- If `sInf (support θ) = sSup (support θ)`, then `θ` is the Dirac measure at that point. -/
theorem eq_diracProb_of_sInf_eq_sSup (θ : ProbabilityMeasure unitInterval)
    (hab : sInf (Measure.support (θ : Measure unitInterval)) =
      sSup (Measure.support (θ : Measure unitInterval))) :
    θ = diracProb (sInf (Measure.support (θ : Measure unitInterval))) := by
  have h1 : (θ : Measure unitInterval) {sInf (Measure.support (θ : Measure unitInterval))} = 1 := by
    have heq : ({sInf (Measure.support (θ : Measure unitInterval))} : Set unitInterval) =
        Set.Icc (sInf (Measure.support (θ : Measure unitInterval)))
          (sSup (Measure.support (θ : Measure unitInterval))) := by
      rw [← hab, Set.Icc_self]
    rw [heq]
    exact measure_Icc_sInf_sSup_eq_one θ
  apply ProbabilityMeasure.toMeasure_injective
  ext A hA
  rw [coe_diracProb, Measure.dirac_apply' _ hA]
  by_cases ha : sInf (Measure.support (θ : Measure unitInterval)) ∈ A
  · rw [Set.indicator_of_mem ha, Pi.one_apply]
    exact le_antisymm prob_le_one (h1 ▸ measure_mono (Set.singleton_subset_iff.mpr ha))
  · rw [Set.indicator_of_notMem ha]
    have hcompl : (θ : Measure unitInterval)
        ({sInf (Measure.support (θ : Measure unitInterval))} : Set unitInterval)ᶜ = 0 := by
      have hadd := measure_add_measure_compl (μ := (θ : Measure unitInterval))
        (s := {sInf (Measure.support (θ : Measure unitInterval))}) (measurableSet_singleton _)
      rw [h1, measure_univ] at hadd
      conv_rhs at hadd => rw [← add_zero (1 : ℝ≥0∞)]
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp hadd
    exact measure_mono_null (Set.subset_compl_singleton_iff.mpr ha) hcompl

/-- Reflection maps the support of `θ` to the support of `θ.map unitIntervalReflect`. -/
theorem support_map_unitIntervalReflect (θ : ProbabilityMeasure unitInterval) :
    Measure.support ((θ.map unitIntervalReflect : ProbabilityMeasure unitInterval) :
        Measure unitInterval) =
      unitIntervalReflect '' Measure.support (θ : Measure unitInterval) := by
  have hr_cont : Continuous unitIntervalReflect := isometry_unitIntervalReflect.continuous
  ext y
  rw [ProbabilityMeasure.toMeasure_map, Measure.support_eq_forall_isOpen,
    Measure.support_eq_forall_isOpen]
  constructor
  · intro hy
    refine ⟨unitIntervalReflect y, ?_, unitIntervalReflect_symm y⟩
    intro U hUy hUo
    have hV : IsOpen (unitIntervalReflect ⁻¹' U) := hUo.preimage hr_cont
    have hyV : y ∈ unitIntervalReflect ⁻¹' U := by
      simpa [Set.mem_preimage] using hUy
    have hpos := hy (unitIntervalReflect ⁻¹' U) hyV hV
    rw [Measure.map_apply hr_cont.measurable hV.measurableSet] at hpos
    have hpre : unitIntervalReflect ⁻¹' (unitIntervalReflect ⁻¹' U) = U := by
      ext z; simp
    rwa [hpre] at hpos
  · rintro ⟨x, hx, rfl⟩ V hxV hVo
    rw [Measure.map_apply hr_cont.measurable hVo.measurableSet]
    exact hx (unitIntervalReflect ⁻¹' V) hxV (hVo.preimage hr_cont)

/-- Infimum of the support of `θ.map unitIntervalReflect`. -/
theorem sInf_support_map_unitIntervalReflect (θ : ProbabilityMeasure unitInterval) :
    sInf (Measure.support ((θ.map unitIntervalReflect : ProbabilityMeasure unitInterval) :
      Measure unitInterval)) =
      unitIntervalReflect (sSup (Measure.support (θ : Measure unitInterval))) := by
  rw [support_map_unitIntervalReflect]
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) ⟨_, sSup_mem_support θ, rfl⟩
  · refine le_csInf ⟨_, ⟨_, sSup_mem_support θ, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    change 1 - ((sSup (Measure.support (θ : Measure unitInterval)) : unitInterval) : ℝ) ≤
      1 - (x : ℝ)
    have hle : x ≤ sSup (Measure.support (θ : Measure unitInterval)) :=
      le_csSup (OrderTop.bddAbove _) hx
    linarith [Subtype.coe_le_coe.mpr hle]

/-- Supremum of the support of `θ.map unitIntervalReflect`. -/
theorem sSup_support_map_unitIntervalReflect (θ : ProbabilityMeasure unitInterval) :
    sSup (Measure.support ((θ.map unitIntervalReflect : ProbabilityMeasure unitInterval) :
      Measure unitInterval)) =
      unitIntervalReflect (sInf (Measure.support (θ : Measure unitInterval))) := by
  rw [support_map_unitIntervalReflect]
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨_, sInf_mem_support θ, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    change 1 - (x : ℝ) ≤
      1 - ((sInf (Measure.support (θ : Measure unitInterval)) : unitInterval) : ℝ)
    have hle : sInf (Measure.support (θ : Measure unitInterval)) ≤ x :=
      csInf_le (OrderBot.bddBelow _) hx
    linarith [Subtype.coe_le_coe.mpr hle]
  · exact le_csSup (OrderTop.bddAbove _) ⟨_, sInf_mem_support θ, rfl⟩

end UnitIntervalSupportEndpoints

end Papers.arxiv_2403_18153
