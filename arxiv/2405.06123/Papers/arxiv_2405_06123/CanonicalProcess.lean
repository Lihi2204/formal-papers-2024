module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06123.KolmogorovKernel
public import Papers.arxiv_2405_06123.Model
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Moment Integrability and Canonical Product-Space Process Realization (`arXiv:2405.06123v1`)

This module establishes discrete expectation summation (`hasSum_integral_stateProb`) and all-order
`MemLp` integrability (`memLp_spreaders`, `memLp_inactives`) for any
`IsTwoDimBirthDeathProcess`, and constructs a concrete non-degenerate probability space and
coordinate process `(canonicalMeasure, canonicalSpreaders, canonicalInactives)` via
`MeasureTheory.Measure.infinitePi` and `PMF.toMeasure` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_06123.hasSum_integral_stateProb`:
  discrete `HasSum` expectation formula against `stateProb`.
* `Papers.arxiv_2405_06123.memLp_spreaders` and `Papers.arxiv_2405_06123.memLp_inactives`:
  finite-`Lp` integrability of `X(t)` and `Y(t)` for every `p : ℝ≥0`.
* `Papers.arxiv_2405_06123.CanonicalSpace`, `canonicalMeasure`,
  `canonicalSpreaders`, `canonicalInactives`, `instIsTwoDimBirthDeathProcessCanonical`:
  canonical realization of `IsTwoDimBirthDeathProcess` for all continuous nonnegative rates.

## Source correspondence

* `Paper-MMAS-arXiv.tex`, Section 2 (`\label{Section2}`),
  existence and moment integrability of `(X(t), Y(t))` governed by Eq. `\label{trans-rates}` and
  Eqs. `\label{probeqdiff}`–`\label{condini}`.
-/

public section

open MeasureTheory Filter
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal

namespace Papers.arxiv_2405_06123

section MomentIntegrability

/-- Discrete expectation representation for functions of `(X(t), Y(t))` that are summable
against `stateProb`. -/
theorem hasSum_integral_stateProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) {t : ℝ}
    (hX : Measurable (X t)) (hY : Measurable (Y t)) (f : ℕ × ℕ → ℝ)
    (hf : Summable (fun p : ℕ × ℕ ↦ |f p| * stateProb P X Y t p.1 p.2)) :
    Integrable (fun ω ↦ f (X t ω, Y t ω)) P ∧
      HasSum (fun p : ℕ × ℕ ↦ f p * stateProb P X Y t p.1 p.2)
        (∫ ω, f (X t ω, Y t ω) ∂P) := by
  have hXY : Measurable (fun ω ↦ (X t ω, Y t ω)) := hX.prodMk hY
  let ν : Measure (ℕ × ℕ) := P.map fun ω ↦ (X t ω, Y t ω)
  have hmass : ∀ p : ℕ × ℕ, ν {p} = ENNReal.ofReal (stateProb P X Y t p.1 p.2) := fun p ↦ by
    rw [Measure.map_apply hXY (measurableSet_singleton p), stateProb_def,
      MeasureTheory.ofReal_measureReal]
    congr 1; ext ω; simp [Prod.ext_iff]
  have hint_ν : Integrable f ν := by
    refine ⟨AEStronglyMeasurable.of_discrete, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_countable']
    have hle : (∑' p : ℕ × ℕ, (‖f p‖ₑ : ℝ≥0∞) * ν {p}) =
        ∑' p : ℕ × ℕ, ENNReal.ofReal (|f p| * stateProb P X Y t p.1 p.2) :=
      tsum_congr fun p ↦ by
        rw [hmass p, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
    have htsum_eq :
        (∑' p : ℕ × ℕ, ENNReal.ofReal (|f p| * stateProb P X Y t p.1 p.2)) =
          ENNReal.ofReal (∑' p : ℕ × ℕ, |f p| * stateProb P X Y t p.1 p.2) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun p : ℕ × ℕ ↦ mul_nonneg (abs_nonneg _) (stateProb_nonneg P X Y t p.1 p.2)) hf).symm
    rw [hle, htsum_eq]
    exact ENNReal.ofReal_lt_top
  have hint_P : Integrable (fun ω ↦ f (X t ω, Y t ω)) P :=
    (integrable_map_measure hint_ν.aestronglyMeasurable hXY.aemeasurable).mp hint_ν
  refine ⟨hint_P, ?_⟩
  have hsum_f : Summable (fun p : ℕ × ℕ ↦ f p * stateProb P X Y t p.1 p.2) :=
    Summable.of_norm_bounded hf fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stateProb_nonneg P X Y t p.1 p.2)]
  have hint_eq : ∫ ω, f (X t ω, Y t ω) ∂P =
      ∑' p : ℕ × ℕ, f p * stateProb P X Y t p.1 p.2 := by
    rw [← integral_map hXY.aemeasurable hint_ν.aestronglyMeasurable, integral_countable hint_ν]
    exact tsum_congr fun p ↦ by
      rw [smul_eq_mul, mul_comm, measureReal_def, hmass p,
        ENNReal.toReal_ofReal (stateProb_nonneg P X Y t p.1 p.2)]
  simpa [hint_eq] using hsum_f.hasSum

private lemma memLp_coord_of_le_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    (coord : ℕ × ℕ → ℕ) (hcoord : ∀ q : ℕ × ℕ, coord q ≤ q.1 + q.2)
    (p : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω ↦ (coord (X t ω, Y t ω) : ℝ)) (p : ℝ≥0∞) P := by
  have hX := IsTwoDimBirthDeathProcess.measurable_X (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht
  have hY := IsTwoDimBirthDeathProcess.measurable_Y (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht
  let r : ℕ := max 1 ⌈(p : ℝ)⌉₊
  have hp_le_r : (p : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by
    have hpr : (p : ℝ) ≤ (r : ℝ) :=
      (Nat.le_ceil (p : ℝ)).trans (by exact_mod_cast le_max_right 1 ⌈(p : ℝ)⌉₊)
    exact ENNReal.coe_le_coe.mpr (by exact_mod_cast hpr)
  suffices hmem_r : MemLp (fun ω ↦ (coord (X t ω, Y t ω) : ℝ)) (r : ℝ≥0∞) P from
    hmem_r.mono_exponent hp_le_r
  obtain ⟨_, _, hmom⟩ := uniform_moment_bound_stateProb P X Y hlam hmu hlam_nn hmu_nn j r ht
  obtain ⟨hsum, _⟩ := hmom t ⟨ht, le_rfl⟩
  have hsum_c : Summable (fun q : ℕ × ℕ ↦ |(coord q : ℝ) ^ r| * stateProb P X Y t q.1 q.2) := by
    refine Summable.of_nonneg_of_le (fun q ↦ mul_nonneg (abs_nonneg _)
      (stateProb_nonneg P X Y t q.1 q.2)) (fun q ↦ ?_) hsum
    rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) r)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcoord q) r)
      (stateProb_nonneg P X Y t q.1 q.2)
  have hint := (hasSum_integral_stateProb P X Y hX hY (fun q ↦ (coord q : ℝ) ^ r) hsum_c).1
  have hr0 : (r : ℝ≥0∞) ≠ 0 := mod_cast (show r ≠ 0 by positivity)
  have hmeas : Measurable (fun ω ↦ (coord (X t ω, Y t ω) : ℝ)) :=
    (Measurable.of_discrete (f := fun q : ℕ × ℕ ↦ (coord q : ℝ))).comp (hX.prodMk hY)
  rw [← integrable_norm_rpow_iff hmeas.aestronglyMeasurable hr0 (ENNReal.natCast_ne_top r)]
  refine hint.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), ENNReal.toReal_natCast, Real.rpow_natCast]

/-- Finite-`Lp` integrability `MemLp (fun ω ↦ (X t ω : ℝ)) p P` of the spreader count for every
finite exponent `p : ℝ≥0` and `t ≥ 0`. -/
theorem memLp_spreaders {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    (p : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω ↦ (X t ω : ℝ)) (p : ℝ≥0∞) P :=
  memLp_coord_of_le_add P X Y hlam hmu hlam_nn hmu_nn j Prod.fst (fun q ↦ Nat.le_add_right q.1 q.2)
    p ht

/-- Finite-`Lp` integrability `MemLp (fun ω ↦ (Y t ω : ℝ)) p P` of the inactive count for every
finite exponent `p : ℝ≥0` and `t ≥ 0`. -/
theorem memLp_inactives {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    (p : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω ↦ (Y t ω : ℝ)) (p : ℝ≥0∞) P :=
  memLp_coord_of_le_add P X Y hlam hmu hlam_nn hmu_nn j Prod.snd (fun q ↦ Nat.le_add_left q.2 q.1)
    p ht

end MomentIntegrability

/-! ### Concrete probability-space realization via `Measure.infinitePi` and `PMF.toMeasure` -/

section CanonicalRealization

/-- Canonical path space `ℝ → ℕ × ℕ` for the concrete Kolmogorov product-measure realization. -/
abbrev CanonicalSpace : Type := ℝ → ℕ × ℕ

private noncomputable def kolmogorovPMFNonneg (lam mu : ℝ → ℝ)
    (hlam_cont : ContinuousOn lam (Set.Ici 0)) (hmu_cont : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : PMF (ℕ × ℕ) :=
  ⟨fun p ↦ ENNReal.ofReal (kolmogorovKernel lam mu j t p.1 p.2), by
    have htsum_eq :
        (∑' p : ℕ × ℕ, ENNReal.ofReal (kolmogorovKernel lam mu j t p.1 p.2)) =
          ENNReal.ofReal (∑' p : ℕ × ℕ, kolmogorovKernel lam mu j t p.1 p.2) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun p : ℕ × ℕ ↦ kolmogorovKernel_nonneg hlam_nn hmu_nn j p.1 p.2 ht)
        (summable_kolmogorovKernel hlam_cont hmu_cont hlam_nn hmu_nn j ht)).symm
    have htsum : (∑' p : ℕ × ℕ, ENNReal.ofReal (kolmogorovKernel lam mu j t p.1 p.2)) = 1 := by
      rw [htsum_eq, tsum_kolmogorovKernel_eq_one hlam_cont hmu_cont hlam_nn hmu_nn j ht,
        ENNReal.ofReal_one]
    rw [← htsum]
    exact CompleteLattice.summable.hasSum⟩

private noncomputable def kolmogorovPMF (lam mu : ℝ → ℝ)
    (hlam_cont : ContinuousOn lam (Set.Ici 0)) (hmu_cont : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) (t : ℝ) : PMF (ℕ × ℕ) :=
  if ht : 0 ≤ t then kolmogorovPMFNonneg lam mu hlam_cont hmu_cont hlam_nn hmu_nn j ht
  else PMF.pure (j, 0)

private lemma kolmogorovPMF_apply_of_nonneg (lam mu : ℝ → ℝ)
    (hlam_cont : ContinuousOn lam (Set.Ici 0)) (hmu_cont : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (p : ℕ × ℕ) :
    kolmogorovPMF lam mu hlam_cont hmu_cont hlam_nn hmu_nn j t p =
      ENNReal.ofReal (kolmogorovKernel lam mu j t p.1 p.2) := by
  rw [kolmogorovPMF, dite_eq_left_of_eq_true (eq_true ht)]
  rfl

/-- Canonical probability measure on `CanonicalSpace = (ℝ → ℕ × ℕ)` constructed as the infinite
product `Measure.infinitePi` of the marginal Kolmogorov probability mass functions. -/
noncomputable def canonicalMeasure (lam mu : ℝ → ℝ)
    (hlam_cont : ContinuousOn lam (Set.Ici 0)) (hmu_cont : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) : Measure CanonicalSpace :=
  Measure.infinitePi fun t : ℝ ↦
    (kolmogorovPMF lam mu hlam_cont hmu_cont hlam_nn hmu_nn j t).toMeasure

/-- `canonicalMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalMeasure (lam mu : ℝ → ℝ)
    (hlam_cont : ContinuousOn lam (Set.Ici 0)) (hmu_cont : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) :
    IsProbabilityMeasure (canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j) := by
  rw [canonicalMeasure]; infer_instance

/-- Canonical spreader coordinate process `X(t, ω) = (ω t).1` on `CanonicalSpace`. -/
def canonicalSpreaders (t : ℝ) (ω : CanonicalSpace) : ℕ := (ω t).1

/-- Unapplied definitional unfolding of `canonicalSpreaders`. -/
theorem canonicalSpreaders_def :
    canonicalSpreaders = fun (t : ℝ) (ω : CanonicalSpace) ↦ (ω t).1 := by rfl

/-- Pointwise evaluation of `canonicalSpreaders`. -/
@[simp, grind =]
theorem canonicalSpreaders_apply (t : ℝ) (ω : CanonicalSpace) :
    canonicalSpreaders t ω = (ω t).1 := by rfl

/-- Canonical inactive coordinate process `Y(t, ω) = (ω t).2` on `CanonicalSpace`. -/
def canonicalInactives (t : ℝ) (ω : CanonicalSpace) : ℕ := (ω t).2

/-- Unapplied definitional unfolding of `canonicalInactives`. -/
theorem canonicalInactives_def :
    canonicalInactives = fun (t : ℝ) (ω : CanonicalSpace) ↦ (ω t).2 := by rfl

/-- Pointwise evaluation of `canonicalInactives`. -/
@[simp, grind =]
theorem canonicalInactives_apply (t : ℝ) (ω : CanonicalSpace) :
    canonicalInactives t ω = (ω t).2 := by rfl

private lemma canonicalMeasure_preimage_eval (lam mu : ℝ → ℝ)
    (hlam_cont : ContinuousOn lam (Set.Ici 0)) (hmu_cont : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) (t : ℝ) (S : Set (ℕ × ℕ)) :
    canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j
        ((fun ω : CanonicalSpace ↦ ω t) ⁻¹' S) =
      (kolmogorovPMF lam mu hlam_cont hmu_cont hlam_nn hmu_nn j t).toMeasure S := by
  rw [← Measure.map_apply (measurable_pi_apply t) MeasurableSet.of_discrete, canonicalMeasure,
    Measure.infinitePi_map_eval]

private lemma stateProb_canonicalMeasure (lam mu : ℝ → ℝ)
    (hlam_cont : ContinuousOn lam (Set.Ici 0)) (hmu_cont : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (n k : ℕ) :
    stateProb (canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j)
        canonicalSpreaders canonicalInactives t n k =
      kolmogorovKernel lam mu j t n k := by
  rw [stateProb_def, measureReal_def]
  have hset : {ω : CanonicalSpace | canonicalSpreaders t ω = n ∧ canonicalInactives t ω = k} =
      (fun ω : CanonicalSpace ↦ ω t) ⁻¹' {(n, k)} := by
    ext ω; simp [Prod.ext_iff]
  rw [hset, canonicalMeasure_preimage_eval,
    (kolmogorovPMF lam mu hlam_cont hmu_cont hlam_nn hmu_nn j t).toMeasure_apply_singleton
      (n, k) (measurableSet_singleton _),
    kolmogorovPMF_apply_of_nonneg lam mu hlam_cont hmu_cont hlam_nn hmu_nn j ht (n, k)]
  exact ENNReal.toReal_ofReal (kolmogorovKernel_nonneg hlam_nn hmu_nn j n k ht)

private lemma ae_canonicalMeasure_zero_eq (lam mu : ℝ → ℝ)
    (hlam_cont : ContinuousOn lam (Set.Ici 0)) (hmu_cont : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ) :
    ∀ᵐ ω ∂canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j, ω 0 = (j, 0) := by
  rw [ae_iff]
  have hset : {ω : CanonicalSpace | ¬ ω 0 = (j, 0)} =
      (fun ω : CanonicalSpace ↦ ω 0) ⁻¹' {(j, 0)}ᶜ := rfl
  rw [hset, canonicalMeasure_preimage_eval,
    (kolmogorovPMF lam mu hlam_cont hmu_cont hlam_nn hmu_nn j 0).toMeasure_apply
      MeasurableSet.of_discrete]
  simp only [tsum_eq_zero_iff, Set.indicator_apply_eq_zero]
  intro p hp
  rw [kolmogorovPMF_apply_of_nonneg lam mu hlam_cont hmu_cont hlam_nn hmu_nn j le_rfl p]
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Prod.ext_iff] at hp
  simp [hp]

/-- Concrete instantiation of `IsTwoDimBirthDeathProcess` on `CanonicalSpace` for any continuous
nonnegative rate functions `lam` and `mu` on `[0, ∞)` and any initial spreader count `j : ℕ`. -/
instance instIsTwoDimBirthDeathProcessCanonical (lam mu : ℝ → ℝ)
    (hlam_cont : ContinuousOn lam (Set.Ici 0)) (hmu_cont : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) :
    IsTwoDimBirthDeathProcess
      (canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j)
      canonicalSpreaders canonicalInactives lam mu j where
  measurable_X := fun t _ ↦ (measurable_pi_apply t).fst
  measurable_Y := fun t _ ↦ (measurable_pi_apply t).snd
  ae_mem_reachable := by
    intro t ht
    rw [ae_iff]
    have hset : {ω : CanonicalSpace |
        (canonicalSpreaders t ω, canonicalInactives t ω) ∉ reachableStateSpace j} =
        (fun ω : CanonicalSpace ↦ ω t) ⁻¹' (reachableStateSpace j)ᶜ := by ext ω; simp
    rw [hset, canonicalMeasure_preimage_eval,
      (kolmogorovPMF lam mu hlam_cont hmu_cont hlam_nn hmu_nn j t).toMeasure_apply
        MeasurableSet.of_discrete]
    simp only [tsum_eq_zero_iff, Set.indicator_apply_eq_zero]
    intro p hp
    rw [kolmogorovPMF_apply_of_nonneg lam mu hlam_cont hmu_cont hlam_nn hmu_nn j ht p,
      kolmogorovKernel_eq_zero_of_not_mem_reachable lam mu j t hp, ENNReal.ofReal_zero]
  init_X := by
    filter_upwards [ae_canonicalMeasure_zero_eq lam mu hlam_cont hmu_cont hlam_nn hmu_nn j]
      with ω hω
    simp [hω]
  init_Y := by
    filter_upwards [ae_canonicalMeasure_zero_eq lam mu hlam_cont hmu_cont hlam_nn hmu_nn j]
      with ω hω
    simp [hω]
  kolmogorov_forward := by
    intro t ht n k
    let P₀ := canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j
    have hd := hasDerivWithinAt_kolmogorovKernel hlam_cont hmu_cont j n k ht
    have hrhs :
        ((if 1 ≤ n then
            ((n - 1 : ℕ) : ℝ) * lam t *
              stateProb P₀ canonicalSpreaders canonicalInactives t (n - 1) k
          else 0) +
         (if 1 ≤ k then
            ((n + 1 : ℕ) : ℝ) * mu t *
              stateProb P₀ canonicalSpreaders canonicalInactives t (n + 1) (k - 1)
          else 0) -
         (n : ℝ) * (lam t + mu t) * stateProb P₀ canonicalSpreaders canonicalInactives t n k) =
        ((if 1 ≤ n then ((n - 1 : ℕ) : ℝ) * lam t * kolmogorovKernel lam mu j t (n - 1) k else 0) +
         (if 1 ≤ k then
            ((n + 1 : ℕ) : ℝ) * mu t * kolmogorovKernel lam mu j t (n + 1) (k - 1) else 0) -
         (n : ℝ) * (lam t + mu t) * kolmogorovKernel lam mu j t n k) := by
      simp only [P₀, stateProb_canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j ht]
    rw [hrhs]
    exact hd.congr
      (fun s hs ↦ stateProb_canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j hs n k)
      (stateProb_canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j ht n k)

end CanonicalRealization

end Papers.arxiv_2405_06123
