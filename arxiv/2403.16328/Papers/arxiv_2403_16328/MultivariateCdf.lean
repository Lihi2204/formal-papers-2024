module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.CDF

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Multivariate Cumulative Distribution Functions on Euclidean Space

This module defines the multivariate cumulative distribution function `multivariateCdf` of a
measure on `EuclideanSpace ℝ (Fin d)` and establishes its core properties: bounds, dimension-`0`
and dimension-`1` specializations, coordinatewise monotonicity, right-continuity, null-frontier and
continuity-point criteria, and the inclusion–exclusion formula for coordinate rectangles.

## Main declarations

* `Papers.arxiv_2403_16328.multivariateCdf`: multivariate cumulative distribution function of a
  measure on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2403_16328.multivariateCdf_nonneg`,
  `Papers.arxiv_2403_16328.multivariateCdf_le_one`,
  `Papers.arxiv_2403_16328.multivariateCdf_fin_zero`,
  `Papers.arxiv_2403_16328.monotone_multivariateCdf`: basic bounds and monotonicity.
* `Papers.arxiv_2403_16328.multivariateCdf_fin_one_eq_cdf`: comparison with
  `ProbabilityTheory.cdf` in dimension `1`.
* `Papers.arxiv_2403_16328.continuousWithinAt_multivariateCdf_Ici`: right-continuity for finite
  measures.
* `Papers.arxiv_2403_16328.measure_frontier_orthant_eq_zero_of_continuousAt` and
  `Papers.arxiv_2403_16328.continuousAt_multivariateCdf_of_measure_coord_eq_zero`: null-frontier
  and continuity-point criteria.
* `Papers.arxiv_2403_16328.measureReal_rect_eq_sum_multivariateCdf`: inclusion–exclusion formula
  for the measure of a half-open coordinate rectangle.

## Source correspondence

Formalizes the multivariate CDF definition, continuity-point criteria, and rectangular
inclusion–exclusion step used in Theorem of `arXiv:2403.16328`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2403_16328

/-! ### Multivariate cumulative distribution function -/

section MultivariateCdf

/-- Multivariate cumulative distribution function `F(x) = ρ({y | ∀ i, y i ≤ x i})` of a measure
`ρ` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def multivariateCdf {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ρ.real {y | ∀ i : Fin d, y i ≤ x i}

/-- Definitional unfolding of `multivariateCdf`. -/
theorem multivariateCdf_def {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    multivariateCdf ρ x = ρ.real {y | ∀ i : Fin d, y i ≤ x i} := by
  rfl

private lemma isClosed_orthant {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    IsClosed {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ≤ x i} := by
  rw [show {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ≤ x i} =
      ⋂ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹' Iic (x i) by ext y; simp]
  exact isClosed_iInter fun i ↦ isClosed_Iic.preimage (EuclideanSpace.proj i).continuous

/-- A multivariate CDF is always nonnegative. -/
theorem multivariateCdf_nonneg {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ multivariateCdf ρ x := by
  rw [multivariateCdf_def]; exact measureReal_nonneg

/-- For a probability measure, the multivariate CDF takes values at most `1`. -/
theorem multivariateCdf_le_one {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (x : EuclideanSpace ℝ (Fin d)) : multivariateCdf ρ x ≤ 1 := by
  rw [multivariateCdf_def]; exact measureReal_le_one

/-- In dimension `0`, the multivariate CDF of a probability measure is identically `1`. -/
@[simp]
theorem multivariateCdf_fin_zero (ρ : Measure (EuclideanSpace ℝ (Fin 0)))
    [IsProbabilityMeasure ρ] (x : EuclideanSpace ℝ (Fin 0)) : multivariateCdf ρ x = 1 := by
  rw [multivariateCdf_def,
    show {y : EuclideanSpace ℝ (Fin 0) | ∀ i : Fin 0, y i ≤ x i} = univ by ext y; simp,
    probReal_univ]

/-- Coordinatewise monotonicity of `multivariateCdf` for a finite measure. -/
theorem multivariateCdf_mono_of_forall_le {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ρ] {x z : EuclideanSpace ℝ (Fin d)} (hxz : ∀ i : Fin d, x i ≤ z i) :
    multivariateCdf ρ x ≤ multivariateCdf ρ z := by
  rw [multivariateCdf_def, multivariateCdf_def]
  exact measureReal_mono fun _ hy i ↦ (hy i).trans (hxz i)

/-- Monotonicity of `multivariateCdf` for a finite measure. -/
theorem monotone_multivariateCdf {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ρ] : Monotone (multivariateCdf ρ) :=
  fun _ _ hxz ↦ multivariateCdf_mono_of_forall_le ρ hxz

/-- In dimension `1`, `multivariateCdf ρ x` coincides with `ProbabilityTheory.cdf` of the
coordinate pushforward measure at `x 0`. -/
theorem multivariateCdf_fin_one_eq_cdf (ρ : Measure (EuclideanSpace ℝ (Fin 1)))
    [IsProbabilityMeasure ρ] (x : EuclideanSpace ℝ (Fin 1)) :
    multivariateCdf ρ x = ProbabilityTheory.cdf (ρ.map (fun y ↦ y 0)) (x 0) := by
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0).continuous.measurable
  rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply hmeas measurableSet_Iic,
    multivariateCdf_def]
  congr 1; ext y; simp [Fin.forall_fin_one]

/-- Right-continuity of `multivariateCdf` for a finite measure. -/
theorem continuousWithinAt_multivariateCdf_Ici {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ]
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousWithinAt (multivariateCdf ρ) (Ici x) x := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let z : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    WithLp.toLp 2 (fun i ↦ x i + 1 / ((k + 1 : ℕ) : ℝ))
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ {y | ∀ i : Fin d, y i ≤ z k i}
  have hS_anti : Antitone S := fun m n hmn y hy i ↦ by
    have hle : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact (hy i).trans (by dsimp [z]; linarith)
  have hS_iInter : (⋂ k, S k) = {y | ∀ i : Fin d, y i ≤ x i} := by
    ext y; simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun hk i ↦ le_of_forall_pos_le_add fun r hr ↦ ?_, fun hy k i ↦ ?_⟩
    · obtain ⟨k, hk_lt⟩ := exists_nat_one_div_lt hr
      have hk' := hk k i
      dsimp [z] at hk'
      have hkr : 1 / ((k + 1 : ℕ) : ℝ) < r := by
        simpa [Nat.cast_add, Nat.cast_one] using hk_lt
      linarith
    · dsimp [z]; linarith [hy i, show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity]
  have hρ_tend : Tendsto (fun k ↦ ρ (S k)) atTop (𝓝 (ρ {y | ∀ i : Fin d, y i ≤ x i})) := by
    rw [← hS_iInter]
    exact tendsto_measure_iInter_atTop
      (fun k ↦ (isClosed_orthant (z k)).measurableSet.nullMeasurableSet) hS_anti
      ⟨0, measure_ne_top ρ _⟩
  have hρ_real : Tendsto (fun k ↦ multivariateCdf ρ (z k)) atTop (𝓝 (multivariateCdf ρ x)) := by
    have h := (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp hρ_tend
    simpa [Function.comp_def, multivariateCdf_def, Measure.real] using h
  obtain ⟨k, hk⟩ :=
    (hρ_real.eventually (Iio_mem_nhds (lt_add_of_pos_right (multivariateCdf ρ x) hε))).exists
  refine ⟨1 / ((k + 1 : ℕ) : ℝ), by positivity, fun y hy_mem hy_dist ↦ ?_⟩
  have hy_le : ∀ i : Fin d, y i ≤ z k i := fun i ↦ by
    have hcoord : |y i - x i| ≤ dist y x := by
      simpa [Real.dist_eq] using PiLp.dist_apply_le y x i
    dsimp [z]; linarith [(le_abs_self _).trans_lt (hcoord.trans_lt hy_dist)]
  have hlow := multivariateCdf_mono_of_forall_le ρ hy_mem
  have hhigh := multivariateCdf_mono_of_forall_le ρ hy_le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith

/-- If `x` is a continuity point of `multivariateCdf ρ`, then the closed orthant
`{y | ∀ i, y i ≤ x i}` has `ρ`-null frontier. -/
theorem measure_frontier_orthant_eq_zero_of_continuousAt {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ]
    {x : EuclideanSpace ℝ (Fin d)} (hx : ContinuousAt (multivariateCdf ρ) x) :
    ρ (frontier {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ≤ x i}) = 0 := by
  set A : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i : Fin d, y i ≤ x i}
  set U : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i : Fin d, y i < x i}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹' Iio (x i) by
      ext y; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage (EuclideanSpace.proj i).continuous
  have hU_sub : U ⊆ interior A := interior_maximal (fun _ hy i ↦ (hy i).le) hU_open
  let w : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    WithLp.toLp 2 (fun i ↦ x i - 1 / ((k + 1 : ℕ) : ℝ))
  have hw_tend : Tendsto w atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    have hinv : Tendsto (fun k : ℕ ↦ (Real.sqrt d + 1) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    obtain ⟨N, hN⟩ := (hinv.eventually (Iio_mem_nhds hδ)).exists_forall_of_atTop
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdist : dist (w k) x = Real.sqrt d / ((k + 1 : ℕ) : ℝ) := by
      rw [EuclideanSpace.dist_eq]
      have hterm : ∀ i : Fin d, dist ((w k) i) (x i) ^ 2 = (1 / ((k + 1 : ℕ) : ℝ)) ^ 2 :=
        fun i ↦ by
          rw [Real.dist_eq]; dsimp [w]
          rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.sqrt_mul (Nat.cast_nonneg d),
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ)), mul_one_div]
    have hle : Real.sqrt d / ((k + 1 : ℕ) : ℝ) ≤ (Real.sqrt d + 1) / ((k + 1 : ℕ) : ℝ) := by
      gcongr; linarith
    exact hdist ▸ hle.trans_lt (hN k hk)
  have hfr_le : ∀ k : ℕ, ρ.real (frontier A) ≤ multivariateCdf ρ x - multivariateCdf ρ (w k) :=
    fun k ↦ by
      let Ak : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i : Fin d, y i ≤ w k i}
      have hAk_sub_U : Ak ⊆ U := fun _ hy i ↦ by
        have hyi := hy i; dsimp [w] at hyi
        linarith [show (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) by positivity]
      have hfr_sub : frontier A ⊆ A \ Ak := fun y hy ↦ by
        rw [frontier_eq_closure_inter_closure, (isClosed_orthant x).closure_eq] at hy
        have hy_not_int : y ∉ interior A := by rw [← mem_compl_iff, ← closure_compl]; exact hy.2
        exact ⟨hy.1, fun hm ↦ hy_not_int (hU_sub (hAk_sub_U hm))⟩
      calc ρ.real (frontier A) ≤ ρ.real (A \ Ak) := measureReal_mono hfr_sub
        _ = ρ.real A - ρ.real Ak :=
          measureReal_sdiff (hAk_sub_U.trans (fun _ hy i ↦ (hy i).le))
            (isClosed_orthant (w k)).measurableSet
        _ = multivariateCdf ρ x - multivariateCdf ρ (w k) := by
          rw [multivariateCdf_def, multivariateCdf_def]
  have hdiff_tend :
      Tendsto (fun k ↦ multivariateCdf ρ x - multivariateCdf ρ (w k)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := multivariateCdf ρ x)).sub (hx.tendsto.comp hw_tend)
  have hreal_nonpos : ρ.real (frontier A) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hdiff_tend (Eventually.of_forall hfr_le)
  exact (measureReal_eq_zero_iff (measure_ne_top ρ (frontier A))).mp
    (le_antisymm hreal_nonpos measureReal_nonneg)

/-- If every coordinate hyperplane through `x` has `ρ`-measure `0`, then `multivariateCdf ρ` is
continuous at `x`. -/
theorem continuousAt_multivariateCdf_of_measure_coord_eq_zero {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ]
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, ρ {y | y i = x i} = 0) :
    ContinuousAt (multivariateCdf ρ) x := by
  let xm : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    WithLp.toLp 2 (fun i ↦ x i - 1 / ((k + 1 : ℕ) : ℝ))
  let xp : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    WithLp.toLp 2 (fun i ↦ x i + 1 / ((k + 1 : ℕ) : ℝ))
  let D : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
    {y | ∀ i : Fin d, y i ≤ xp k i} \ {y | ∀ i : Fin d, y i ≤ xm k i}
  have hD_meas : ∀ k, MeasurableSet (D k) := fun k ↦
    (isClosed_orthant (xp k)).measurableSet.diff (isClosed_orthant (xm k)).measurableSet
  have hD_anti : Antitone D := fun m n hmn ↦ by
    have hle : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact sdiff_subset_sdiff (fun _ hy i ↦ (hy i).trans (by dsimp [xp]; linarith))
      (fun _ hy i ↦ (hy i).trans (by dsimp [xm]; linarith))
  have hiInter_sub : (⋂ k, D k) ⊆ ⋃ i : Fin d, {y | y i = x i} := by
    intro y hy
    simp only [mem_iInter, Set.mem_sdiff, mem_ofPred_eq, D] at hy
    have hle : ∀ i : Fin d, y i ≤ x i := fun i ↦ le_of_forall_pos_le_add fun r hr ↦ by
      obtain ⟨k, hk_lt⟩ := exists_nat_one_div_lt hr
      have hk := (hy k).1 i; dsimp [xp] at hk
      have hkr : 1 / ((k + 1 : ℕ) : ℝ) < r := by
        simpa [Nat.cast_add, Nat.cast_one] using hk_lt
      linarith
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnot
    have hlt : ∀ i : Fin d, y i < x i := fun i ↦ lt_of_le_of_ne (hle i) (hnot i)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact (hy 0).2 (fun i ↦ Fin.elim0 i)
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i)
      have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ ↦ by linarith [hlt i]
      obtain ⟨k, hk_lt⟩ := exists_nat_one_div_lt hm_pos
      have hk_le : 1 / ((k + 1 : ℕ) : ℝ) ≤ m := by
        simpa [Nat.cast_add, Nat.cast_one] using hk_lt.le
      apply (hy k).2
      intro i
      have hi_le : m ≤ x i - y i := Finset.inf'_le (fun j ↦ x j - y j) (Finset.mem_univ i)
      dsimp [xm]; linarith
  have hiInter_zero : ρ (⋂ k, D k) = 0 :=
    measure_mono_null hiInter_sub (measure_iUnion_null hx)
  have hD_tend : Tendsto (fun k ↦ ρ (D k)) atTop (𝓝 0) := by
    simpa [Function.comp_def, hiInter_zero] using
      tendsto_measure_iInter_atTop (fun k ↦ (hD_meas k).nullMeasurableSet) hD_anti
        ⟨0, measure_ne_top ρ _⟩
  have hD_real : Tendsto (fun k ↦ ρ.real (D k)) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hD_tend
    simpa [Function.comp_def, Measure.real] using h
  have hD_eq : ∀ k, ρ.real (D k) = multivariateCdf ρ (xp k) - multivariateCdf ρ (xm k) := by
    intro k
    have hsub : {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ≤ xm k i} ⊆
        {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ≤ xp k i} := fun y hy i ↦ by
      have hyi := hy i; dsimp [xm, xp] at hyi ⊢
      linarith [show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity]
    rw [multivariateCdf_def, multivariateCdf_def]
    exact measureReal_sdiff hsub (isClosed_orthant (xm k)).measurableSet
  simp_rw [hD_eq] at hD_real
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := (hD_real.eventually (Iio_mem_nhds hε)).exists
  refine ⟨1 / ((k + 1 : ℕ) : ℝ), by positivity, fun y hy ↦ ?_⟩
  have hbox : ∀ z : EuclideanSpace ℝ (Fin d), dist z x ≤ 1 / ((k + 1 : ℕ) : ℝ) →
      (∀ i : Fin d, xm k i ≤ z i) ∧ (∀ i : Fin d, z i ≤ xp k i) := fun z hz ↦ by
    have hci : ∀ i : Fin d, |z i - x i| ≤ 1 / ((k + 1 : ℕ) : ℝ) := fun i ↦ by
      have hd : |z i - x i| ≤ dist z x := by simpa [Real.dist_eq] using PiLp.dist_apply_le z x i
      exact hd.trans hz
    exact ⟨fun i ↦ by dsimp [xm]; linarith [(abs_le.mp (hci i)).1],
      fun i ↦ by dsimp [xp]; linarith [(abs_le.mp (hci i)).2]⟩
  have hyb := hbox y hy.le
  have hxb := hbox x (by simp only [dist_self]; positivity)
  have hmy1 := multivariateCdf_mono_of_forall_le ρ hyb.1
  have hmy2 := multivariateCdf_mono_of_forall_le ρ hyb.2
  have hmx1 := multivariateCdf_mono_of_forall_le ρ hxb.1
  have hmx2 := multivariateCdf_mono_of_forall_le ρ hxb.2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma measurableSet_rect {d : ℕ} (a b : Fin d → ℝ) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ∈ Ioc (a i) (b i)} := by
  have heq : {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ∈ Ioc (a i) (b i)} =
      ⋂ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹' Ioc (a i) (b i) := by
    ext y; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioc.preimage (EuclideanSpace.proj i).continuous.measurable

private lemma indicator_pi_eq_prod_indicator {d : ℕ} (P : Fin d → Set ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ({z : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, z i ∈ P i}).indicator
        (fun _ ↦ (1 : ℝ)) y =
      ∏ i : Fin d, (P i).indicator (fun _ ↦ (1 : ℝ)) (y i) := by
  by_cases hy : ∀ i : Fin d, y i ∈ P i
  · rw [indicator_of_mem hy]; exact (Finset.prod_eq_one fun i _ ↦ by simp [hy i]).symm
  · rw [indicator_of_notMem hy]; push Not at hy; obtain ⟨i₀, hi₀⟩ := hy
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm

/-- Inclusion–exclusion formula expressing the real measure of a half-open coordinate rectangle
`{y | ∀ i, y i ∈ Ioc (a i) (b i)}` as an alternating sum of `multivariateCdf` values at its
`2 ^ d` corners. -/
theorem measureReal_rect_eq_sum_multivariateCdf {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ]
    {a b : Fin d → ℝ} (hab : ∀ i : Fin d, a i < b i) :
    ρ.real {y | ∀ i : Fin d, y i ∈ Ioc (a i) (b i)} =
      ∑ s : Finset (Fin d), (-1 : ℝ) ^ s.card *
        multivariateCdf ρ (WithLp.toLp 2 (fun i ↦ if i ∈ s then a i else b i)) := by
  let corner : Finset (Fin d) → EuclideanSpace ℝ (Fin d) := fun s ↦
    WithLp.toLp 2 (fun i ↦ if i ∈ s then a i else b i)
  have hioc_sub : ∀ (y : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      (Ioc (a i) (b i)).indicator (fun _ ↦ (1 : ℝ)) (y i) =
        (-(Iic (a i)).indicator (fun _ ↦ (1 : ℝ)) (y i)) +
          (Iic (b i)).indicator (fun _ ↦ (1 : ℝ)) (y i) := fun y i ↦ by
    by_cases h1 : y i ≤ a i
    · have h2 := h1.trans (hab i).le
      have hnot : y i ∉ Ioc (a i) (b i) := fun hm ↦ not_le.mpr hm.1 h1
      simp [h1, h2, hnot]
    · by_cases h2 : y i ≤ b i
      · have hm : y i ∈ Ioc (a i) (b i) := ⟨lt_of_not_ge h1, h2⟩; simp [h1, h2, hm]
      · have hnot : y i ∉ Ioc (a i) (b i) := fun hm ↦ h2 hm.2; simp [h1, h2, hnot]
  have hind_eq : ∀ y : EuclideanSpace ℝ (Fin d),
      ({z : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, z i ∈ Ioc (a i) (b i)}).indicator
          (fun _ ↦ (1 : ℝ)) y =
        ∑ s : Finset (Fin d), (-1 : ℝ) ^ s.card *
          ({z : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, z i ≤ corner s i}).indicator
            (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
    rw [indicator_pi_eq_prod_indicator (fun i ↦ Ioc (a i) (b i)) y]
    simp_rw [hioc_sub y, Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show ∏ i ∈ s, -(Iic (a i)).indicator (fun _ ↦ (1 : ℝ)) (y i) =
        (-1 : ℝ) ^ s.card * ∏ i ∈ s, (Iic (a i)).indicator (fun _ ↦ (1 : ℝ)) (y i) by
      simp [Finset.prod_neg], mul_assoc]
    congr 1
    have hite := Finset.prod_ite (s := Finset.univ) (p := (· ∈ s))
      (fun i ↦ (Iic (a i)).indicator (fun _ ↦ (1 : ℝ)) (y i))
      (fun i ↦ (Iic (b i)).indicator (fun _ ↦ (1 : ℝ)) (y i))
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter,
      show (Finset.univ.filter fun i : Fin d ↦ i ∉ s) = Finset.univ \ s by ext; simp] at hite
    change _ =
      ({z : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, z i ∈ Iic (corner s i)}).indicator
        (fun _ ↦ (1 : ℝ)) y
    rw [← hite, indicator_pi_eq_prod_indicator (fun i ↦ Iic (corner s i)) y]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases his : i ∈ s <;> simp [corner, his]
  have hint_orth : ∀ s : Finset (Fin d), Integrable (fun y ↦ (-1 : ℝ) ^ s.card *
      ({z : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, z i ≤ corner s i}).indicator
        (fun _ ↦ (1 : ℝ)) y) ρ := fun s ↦
    ((integrable_const (1 : ℝ)).indicator (isClosed_orthant (corner s)).measurableSet).const_mul _
  have hint_eq :
      ∫ y, ({z : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, z i ∈ Ioc (a i) (b i)}).indicator
          (fun _ ↦ (1 : ℝ)) y ∂ρ =
        ∑ s : Finset (Fin d), (-1 : ℝ) ^ s.card *
          ∫ y, ({z : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, z i ≤ corner s i}).indicator
            (fun _ ↦ (1 : ℝ)) y ∂ρ := by
    rw [integral_congr_ae (Eventually.of_forall hind_eq),
      integral_finsetSum _ fun s _ ↦ hint_orth s]
    exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
  rw [integral_indicator (measurableSet_rect a b), setIntegral_const, smul_eq_mul,
    mul_one] at hint_eq
  rw [hint_eq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_indicator (isClosed_orthant (corner s)).measurableSet, setIntegral_const,
    smul_eq_mul, mul_one, multivariateCdf_def]

end MultivariateCdf

/-! ### Non-vacuity witnesses -/

section NonVacuity

private example (x : EuclideanSpace ℝ (Fin 1)) :
    let e : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ t)
    let ρ : Measure (EuclideanSpace ℝ (Fin 1)) := (ProbabilityTheory.gaussianReal 0 1).map e
    ContinuousAt (multivariateCdf ρ) x ∧
      ρ (frontier {y : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, y i ≤ x i}) = 0 ∧
      multivariateCdf ρ x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (x 0) := by
  let e : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ t)
  have he_cont : Continuous e :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)
  let ρ : Measure (EuclideanSpace ℝ (Fin 1)) := (ProbabilityTheory.gaussianReal 0 1).map e
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff he_cont.measurable.aemeasurable).mpr inferInstance
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hcoord : ∀ i : Fin 1, ρ {y | y i = x i} = 0 := fun i ↦ by
    have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin 1) | y i = x i} :=
      (isClosed_eq (EuclideanSpace.proj i).continuous continuous_const).measurableSet
    rw [Measure.map_apply he_cont.measurable hmeas]
    have hpre : e ⁻¹' {y : EuclideanSpace ℝ (Fin 1) | y i = x i} = {x i} := by
      ext t; simp [e]
    rw [hpre]
    exact measure_singleton (x i)
  have hcont : ContinuousAt (multivariateCdf ρ) x :=
    continuousAt_multivariateCdf_of_measure_coord_eq_zero hcoord
  have hfr : ρ (frontier {y : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, y i ≤ x i}) = 0 :=
    measure_frontier_orthant_eq_zero_of_continuousAt hcont
  have hmap : ρ.map (fun y ↦ y 0) = ProbabilityTheory.gaussianReal 0 1 := by
    have hmeas0 : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
      (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0).continuous.measurable
    rw [Measure.map_map hmeas0 he_cont.measurable]
    have hcomp : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ∘ e = id := by
      ext t; simp [e]
    rw [hcomp, Measure.map_id]
  exact ⟨hcont, hfr, by rw [multivariateCdf_fin_one_eq_cdf, hmap]⟩

private example :
    let ρ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    let a : Fin 2 → ℝ := fun _ ↦ -1
    let b : Fin 2 → ℝ := fun _ ↦ 1
    ρ.real {y | ∀ i : Fin 2, y i ∈ Ioc (a i) (b i)} =
      ∑ s : Finset (Fin 2), (-1 : ℝ) ^ s.card *
        multivariateCdf ρ (WithLp.toLp 2 (fun i ↦ if i ∈ s then a i else b i)) ∧
      ρ.real {y | ∀ i : Fin 2, y i ∈ Ioc (a i) (b i)} = 1 := by
  let ρ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
  let a : Fin 2 → ℝ := fun _ ↦ -1
  let b : Fin 2 → ℝ := fun _ ↦ 1
  have hab : ∀ i : Fin 2, a i < b i := fun _ ↦ by norm_num
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, y i ∈ Ioc (a i) (b i)} := fun _ ↦ by
    simp only [PiLp.zero_apply, a, b, mem_Ioc]; norm_num
  have hval : ρ.real {y | ∀ i : Fin 2, y i ∈ Ioc (a i) (b i)} = 1 := by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_rect a b), indicator_of_mem h0_mem]
    simp
  exact ⟨measureReal_rect_eq_sum_multivariateCdf ρ hab, hval⟩

end NonVacuity

end Papers.arxiv_2403_16328
