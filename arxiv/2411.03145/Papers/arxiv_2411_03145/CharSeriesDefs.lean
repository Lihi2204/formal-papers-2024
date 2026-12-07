module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Absolutely Continuous
   Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
   Densities", arXiv:2411.03145v2, https://arxiv.org/abs/2411.03145. Original paper copyright (c)
   2024 Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2411_03145.Defs

import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Entire Moment Characteristic Series and Euclidean Moment Determinacy

This module establishes the Section 4 complex-analytic characteristic power series and Euclidean
moment representation/determinacy definitions and APIs for Philipp J. di Dio, *"Absolutely
Continuous Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
Densities"* (`arXiv:2411.03145v2`), proved under standard Lean axioms:

1. **Entire multivariate moment characteristic series**: coordinatewise embedding
   `Papers.arxiv_2411_03145.euclideanToComplexVec`, multi-index series terms
   `Papers.arxiv_2411_03145.mvCharSeriesTerm`, complex and Euclidean series
   `Papers.arxiv_2411_03145.mvCharSeries` and `Papers.arxiv_2411_03145.mvCharSeriesReal`, and
   entire summability `Papers.arxiv_2411_03145.IsEntireMvCharSeries` implying unconditional norm
   summability, complex analyticity on `ℂⁿ`, complex differentiability, and continuity.
2. **Distributional-derivative Fourier multiplier and odd/even Hermitian symmetries**:
   `Papers.arxiv_2411_03145.isEntireMvCharSeries_mvComplexMomentDeriv`,
   `Papers.arxiv_2411_03145.mvCharSeries_mvComplexMomentDeriv`,
   `Papers.arxiv_2411_03145.mvCharSeriesReal_mvMomentDeriv`, and the odd/even split
   (`Papers.arxiv_2411_03145.mvCharSeriesOdd`, `Papers.arxiv_2411_03145.mvCharSeriesEven`) with
   parity and complex-conjugation identities for real moment sequences.
3. **Positive-measure Euclidean moment representation and determinacy**:
   `Papers.arxiv_2411_03145.RepresentsMvMoments` and
   `Papers.arxiv_2411_03145.IsDeterminateMvMomentSeq`.

## Main declarations

* `Papers.arxiv_2411_03145.euclideanToComplexVec`,
  `Papers.arxiv_2411_03145.mvCharSeriesTerm`,
  `Papers.arxiv_2411_03145.mvCharSeries`,
  `Papers.arxiv_2411_03145.mvCharSeriesReal`,
  `Papers.arxiv_2411_03145.IsEntireMvCharSeries`.
* `Papers.arxiv_2411_03145.summable_norm_mvCharSeriesTerm`,
  `Papers.arxiv_2411_03145.analyticOnNhd_mvCharSeries`,
  `Papers.arxiv_2411_03145.differentiable_mvCharSeries`,
  `Papers.arxiv_2411_03145.continuous_mvCharSeries`,
  `Papers.arxiv_2411_03145.continuous_mvCharSeriesReal`.
* `Papers.arxiv_2411_03145.isEntireMvCharSeries_mvComplexMomentDeriv`,
  `Papers.arxiv_2411_03145.mvCharSeries_mvComplexMomentDeriv`,
  `Papers.arxiv_2411_03145.mvCharSeriesReal_mvComplexMomentDeriv`,
  `Papers.arxiv_2411_03145.mvCharSeriesReal_mvMomentDeriv`.
* `Papers.arxiv_2411_03145.mvCharSeriesOdd`,
  `Papers.arxiv_2411_03145.mvCharSeriesEven`,
  `Papers.arxiv_2411_03145.mvCharSeries_eq_odd_add_even`,
  `Papers.arxiv_2411_03145.star_mvCharSeriesOdd_ofRealSeq`,
  `Papers.arxiv_2411_03145.star_mvCharSeriesEven_ofRealSeq`,
  `Papers.arxiv_2411_03145.star_mvCharSeriesReal_ofRealSeq`.
* `Papers.arxiv_2411_03145.RepresentsMvMoments`,
  `Papers.arxiv_2411_03145.IsDeterminateMvMomentSeq`,
  `Papers.arxiv_2411_03145.isDeterminateMvMomentSeq_iff_existsUnique`.

## Source correspondence

In `main.tex`:

* Section 4:
  `Papers.arxiv_2411_03145.euclideanToComplexVec`,
  `Papers.arxiv_2411_03145.mvCharSeriesTerm`,
  `Papers.arxiv_2411_03145.mvCharSeries`,
  `Papers.arxiv_2411_03145.mvCharSeriesReal`,
  `Papers.arxiv_2411_03145.IsEntireMvCharSeries`,
  `Papers.arxiv_2411_03145.mvCharSeriesOdd`,
  `Papers.arxiv_2411_03145.mvCharSeriesEven`,
  `Papers.arxiv_2411_03145.RepresentsMvMoments`,
  `Papers.arxiv_2411_03145.IsDeterminateMvMomentSeq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_03145

open MeasureTheory Filter Function Metric Set Topology
open scoped ENNReal NNReal ContDiff

/-! ### Entire Moment Characteristic Series -/

section MvCharSeries

/-- Coordinatewise embedding of `EuclideanSpace ℝ (Fin n)` into `Fin n → ℂ`. -/
def euclideanToComplexVec {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : Fin n → ℂ := fun j ↦ (z j : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2411_03145.euclideanToComplexVec`. -/
theorem euclideanToComplexVec_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    euclideanToComplexVec z = fun j ↦ (z j : ℂ) := by rfl

@[simp, grind =]
theorem euclideanToComplexVec_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    euclideanToComplexVec z j = (z j : ℂ) := by rfl

@[simp, grind =]
theorem euclideanToComplexVec_zero {n : ℕ} :
    euclideanToComplexVec (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext j; simp

@[simp, grind =]
theorem euclideanToComplexVec_neg {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    euclideanToComplexVec (-z) = -euclideanToComplexVec z := by ext j; simp

@[simp, grind =]
theorem euclideanToComplexVec_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    euclideanToComplexVec (x + y) = euclideanToComplexVec x + euclideanToComplexVec y := by
  ext j; simp

@[simp, grind =]
theorem euclideanToComplexVec_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    euclideanToComplexVec (x - y) = euclideanToComplexVec x - euclideanToComplexVec y := by
  ext j; simp

@[simp, grind =]
theorem euclideanToComplexVec_smul {n : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    euclideanToComplexVec (c • z) = c • euclideanToComplexVec z := by
  ext j; simp [Complex.real_smul]

/-- `euclideanToComplexVec` is continuous from `EuclideanSpace ℝ (Fin n)` to `Fin n → ℂ`. -/
theorem continuous_euclideanToComplexVec {n : ℕ} :
    Continuous (euclideanToComplexVec (n := n)) :=
  continuous_pi fun j ↦ Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)

/-- Multi-index `α`-term `(i^{|α|} s_α / α!) z^α` of the multivariate moment characteristic
series. -/
noncomputable def mvCharSeriesTerm {n : ℕ} (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ)
    (α : Fin n → ℕ) : ℂ :=
  (Complex.I ^ (∑ j, α j) * s α / (∏ j, ((α j).factorial : ℂ))) * ∏ j, z j ^ α j

/-- Definitional unfolding of `Papers.arxiv_2411_03145.mvCharSeriesTerm`. -/
theorem mvCharSeriesTerm_def {n : ℕ} (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ) :
    mvCharSeriesTerm s z = fun α ↦
      (Complex.I ^ (∑ j, α j) * s α / (∏ j, ((α j).factorial : ℂ))) * ∏ j, z j ^ α j := by rfl

theorem mvCharSeriesTerm_apply {n : ℕ} (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ) (α : Fin n → ℕ) :
    mvCharSeriesTerm s z α =
      (Complex.I ^ (∑ j, α j) * s α / (∏ j, ((α j).factorial : ℂ))) * ∏ j, z j ^ α j := by rfl

@[simp, grind =]
theorem mvCharSeriesTerm_zero_index {n : ℕ} (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ) :
    mvCharSeriesTerm s z 0 = s 0 := by simp [mvCharSeriesTerm]

@[simp, grind =]
theorem mvCharSeriesTerm_zero_point {n : ℕ} (s : (Fin n → ℕ) → ℂ) (α : Fin n → ℕ) :
    mvCharSeriesTerm s 0 α = if α = 0 then s 0 else 0 := by
  by_cases hα : α = 0
  · subst hα; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hα
    have hprod : (∏ k : Fin n, (0 : ℂ) ^ α k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
    simp [mvCharSeriesTerm, hα, hprod]

@[simp, grind =]
theorem mvCharSeriesTerm_zero_seq {n : ℕ} (z : Fin n → ℂ) (α : Fin n → ℕ) :
    mvCharSeriesTerm (0 : (Fin n → ℕ) → ℂ) z α = 0 := by simp [mvCharSeriesTerm]

@[simp, grind =]
theorem mvCharSeriesTerm_add {n : ℕ} (s₁ s₂ : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ)
    (α : Fin n → ℕ) :
    mvCharSeriesTerm (s₁ + s₂) z α = mvCharSeriesTerm s₁ z α + mvCharSeriesTerm s₂ z α := by
  simp only [mvCharSeriesTerm, Pi.add_apply]; ring

@[simp, grind =]
theorem mvCharSeriesTerm_smul {n : ℕ} (c : ℂ) (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ)
    (α : Fin n → ℕ) :
    mvCharSeriesTerm (c • s) z α = c * mvCharSeriesTerm s z α := by
  simp only [mvCharSeriesTerm, Pi.smul_apply, smul_eq_mul]; ring

/-- Parity transformation of `mvCharSeriesTerm` under `z ↦ -z`:
`mvCharSeriesTerm s (-z) α = (-1)^{|α|} * mvCharSeriesTerm s z α`. -/
theorem mvCharSeriesTerm_neg {n : ℕ} (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ) (α : Fin n → ℕ) :
    mvCharSeriesTerm s (-z) α = (-1 : ℂ) ^ (∑ j, α j) * mvCharSeriesTerm s z α := by
  rw [mvCharSeriesTerm, mvCharSeriesTerm]
  have hneg : (∏ j : Fin n, (-z j) ^ α j) = (-1 : ℂ) ^ (∑ j, α j) * ∏ j, z j ^ α j := by
    calc
      (∏ j : Fin n, (-z j) ^ α j) = ∏ j : Fin n, ((-1 : ℂ) ^ α j * z j ^ α j) :=
            Finset.prod_congr rfl fun j _ ↦ by rw [neg_eq_neg_one_mul, mul_pow]
      _ = (∏ j : Fin n, (-1 : ℂ) ^ α j) * ∏ j, z j ^ α j := Finset.prod_mul_distrib
      _ = (-1 : ℂ) ^ (∑ j, α j) * ∏ j, z j ^ α j := by rw [Finset.prod_pow_eq_pow_sum]
  simp only [Pi.neg_apply, hneg]; ring

/-- Complex conjugation of `mvCharSeriesTerm (ofRealSeq s)` on `euclideanToComplexVec z`. -/
theorem star_mvCharSeriesTerm_ofRealSeq {n : ℕ} (s : (Fin n → ℕ) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (α : Fin n → ℕ) :
    star (mvCharSeriesTerm (ofRealSeq s) (euclideanToComplexVec z) α) =
      (-1 : ℂ) ^ (∑ j, α j) * mvCharSeriesTerm (ofRealSeq s) (euclideanToComplexVec z) α := by
  rw [mvCharSeriesTerm]
  simp only [ofRealSeq_apply, euclideanToComplexVec_apply, Complex.star_def, map_mul, map_div₀,
    map_pow, Complex.conj_I, Complex.conj_ofReal, map_prod, Complex.conj_natCast]
  have hnegI : (-Complex.I) ^ (∑ j, α j) = (-1 : ℂ) ^ (∑ j, α j) * Complex.I ^ (∑ j, α j) := by
    rw [← mul_pow, neg_one_mul]
  rw [hnegI]; ring

/-- Multivariate moment characteristic power series
`f(z) = ∑'_{α ∈ ℕ₀ⁿ} (i^{|α|} s_α / α!) z^α` on `Fin n → ℂ`. -/
noncomputable def mvCharSeries {n : ℕ} (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∑' α : Fin n → ℕ, mvCharSeriesTerm s z α

/-- Definitional unfolding of `Papers.arxiv_2411_03145.mvCharSeries`. -/
theorem mvCharSeries_def {n : ℕ} (s : (Fin n → ℕ) → ℂ) :
    mvCharSeries s = fun z ↦ ∑' α : Fin n → ℕ, mvCharSeriesTerm s z α := by rfl

theorem mvCharSeries_apply {n : ℕ} (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ) :
    mvCharSeries s z = ∑' α : Fin n → ℕ, mvCharSeriesTerm s z α := by rfl

/-- Restriction of `mvCharSeries s` to `EuclideanSpace ℝ (Fin n)` via `euclideanToComplexVec`. -/
noncomputable def mvCharSeriesReal {n : ℕ} (s : (Fin n → ℕ) → ℂ)
    (z : EuclideanSpace ℝ (Fin n)) : ℂ := mvCharSeries s (euclideanToComplexVec z)

/-- Definitional unfolding of `Papers.arxiv_2411_03145.mvCharSeriesReal`. -/
theorem mvCharSeriesReal_def {n : ℕ} (s : (Fin n → ℕ) → ℂ) :
    mvCharSeriesReal s = fun z ↦ mvCharSeries s (euclideanToComplexVec z) := by rfl

theorem mvCharSeriesReal_apply {n : ℕ} (s : (Fin n → ℕ) → ℂ) (z : EuclideanSpace ℝ (Fin n)) :
    mvCharSeriesReal s z = mvCharSeries s (euclideanToComplexVec z) := by rfl

@[simp, grind =]
theorem mvCharSeries_zero {n : ℕ} (s : (Fin n → ℕ) → ℂ) : mvCharSeries s 0 = s 0 := by
  rw [mvCharSeries]; simp_rw [mvCharSeriesTerm_zero_point]
  exact tsum_ite_eq (0 : Fin n → ℕ) (fun _ ↦ s 0)

@[simp, grind =]
theorem mvCharSeriesReal_zero {n : ℕ} (s : (Fin n → ℕ) → ℂ) : mvCharSeriesReal s 0 = s 0 := by
  rw [mvCharSeriesReal, euclideanToComplexVec_zero, mvCharSeries_zero]

@[simp, grind =]
theorem mvCharSeries_zero_seq {n : ℕ} (z : Fin n → ℂ) :
    mvCharSeries (0 : (Fin n → ℕ) → ℂ) z = 0 := by simp [mvCharSeries]

@[simp, grind =]
theorem mvCharSeriesReal_zero_seq {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    mvCharSeriesReal (0 : (Fin n → ℕ) → ℂ) z = 0 := by simp [mvCharSeriesReal]

@[simp, grind =]
theorem mvCharSeries_smul {n : ℕ} (c : ℂ) (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ) :
    mvCharSeries (c • s) z = c * mvCharSeries s z := by
  simp_rw [mvCharSeries_apply, mvCharSeriesTerm_smul, tsum_mul_left]

/-- `s : (Fin n → ℕ) → ℂ` has an *entire moment characteristic series* if `mvCharSeriesTerm s z`
is unconditionally summable at every `z : Fin n → ℂ`. -/
def IsEntireMvCharSeries {n : ℕ} (s : (Fin n → ℕ) → ℂ) : Prop :=
  ∀ z : Fin n → ℂ, Summable (mvCharSeriesTerm s z)

/-- Definitional unfolding of `Papers.arxiv_2411_03145.IsEntireMvCharSeries`. -/
theorem isEntireMvCharSeries_def {n : ℕ} (s : (Fin n → ℕ) → ℂ) :
    IsEntireMvCharSeries s = ∀ z : Fin n → ℂ, Summable (mvCharSeriesTerm s z) := by rfl

@[simp, grind =]
theorem isEntireMvCharSeries_iff {n : ℕ} {s : (Fin n → ℕ) → ℂ} :
    IsEntireMvCharSeries s ↔ ∀ z : Fin n → ℂ, Summable (mvCharSeriesTerm s z) := Iff.rfl

/-- The zero moment sequence has an entire characteristic series. -/
theorem isEntireMvCharSeries_zero {n : ℕ} : IsEntireMvCharSeries (0 : (Fin n → ℕ) → ℂ) := by
  intro z
  have h : mvCharSeriesTerm (0 : (Fin n → ℕ) → ℂ) z = 0 := by ext α; simp
  rw [h]; exact summable_zero

/-- Closure of `IsEntireMvCharSeries` under addition of sequences. -/
theorem IsEntireMvCharSeries.add {n : ℕ} {s₁ s₂ : (Fin n → ℕ) → ℂ}
    (h₁ : IsEntireMvCharSeries s₁) (h₂ : IsEntireMvCharSeries s₂) :
    IsEntireMvCharSeries (s₁ + s₂) := fun z ↦ by
  have h : mvCharSeriesTerm (s₁ + s₂) z = mvCharSeriesTerm s₁ z + mvCharSeriesTerm s₂ z := by
    ext α; exact mvCharSeriesTerm_add s₁ s₂ z α
  rw [h]; exact (h₁ z).add (h₂ z)

/-- Closure of `IsEntireMvCharSeries` under scalar multiplication. -/
theorem IsEntireMvCharSeries.smul {n : ℕ} {s : (Fin n → ℕ) → ℂ} (c : ℂ)
    (hs : IsEntireMvCharSeries s) : IsEntireMvCharSeries (c • s) := fun z ↦ by
  have h : mvCharSeriesTerm (c • s) z = fun α ↦ c * mvCharSeriesTerm s z α := by
    ext α; exact mvCharSeriesTerm_smul c s z α
  rw [h]; exact (hs z).mul_left c

/-- Linearity of `mvCharSeries` across addition of entire moment sequences. -/
theorem mvCharSeries_add {n : ℕ} {s₁ s₂ : (Fin n → ℕ) → ℂ}
    (h₁ : IsEntireMvCharSeries s₁) (h₂ : IsEntireMvCharSeries s₂) (z : Fin n → ℂ) :
    mvCharSeries (s₁ + s₂) z = mvCharSeries s₁ z + mvCharSeries s₂ z := by
  simp_rw [mvCharSeries_apply, mvCharSeriesTerm_add]
  exact (h₁ z).tsum_add (h₂ z)

private noncomputable def mvCharCoeff {n : ℕ} (s : (Fin n → ℕ) → ℂ) (α : Fin n → ℕ) : ℂ :=
  Complex.I ^ (∑ j, α j) * s α / (∏ j, ((α j).factorial : ℂ))

private lemma mvCharSeriesTerm_eq_smul {n : ℕ} (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ)
    (α : Fin n → ℕ) : mvCharSeriesTerm s z α = (∏ j, z j ^ α j) • mvCharCoeff s α := by
  rw [mvCharSeriesTerm, mvCharCoeff, smul_eq_mul, mul_comm]

private lemma exists_dominating_polydisc_bound {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hs : IsEntireMvCharSeries s) (z : Fin n → ℂ) :
    ∃ (w : Fin n → ℂ) (M : ℝ), (∀ j : Fin n, ‖z j‖ < ‖w j‖) ∧
      ∀ α : Fin n → ℕ, ‖(∏ j, w j ^ α j) • mvCharCoeff s α‖ ≤ M := by
  let w : Fin n → ℂ := fun j ↦ ((2 * ‖z j‖ + 1 : ℝ) : ℂ)
  have hzw (j : Fin n) : ‖z j‖ < ‖w j‖ := by
    dsimp [w]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [norm_nonneg (z j)]
  have hsum : Summable (fun α : Fin n → ℕ ↦ (∏ j, w j ^ α j) • mvCharCoeff s α) := by
    simpa only [← mvCharSeriesTerm_eq_smul] using hs w
  obtain ⟨M, hM⟩ := hsum.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
  exact ⟨w, M, hzw, fun α ↦ hM ⟨α, rfl⟩⟩

/-- Under `IsEntireMvCharSeries s`, `mvCharSeriesTerm s z` is norm-summable at every `z`. -/
theorem summable_norm_mvCharSeriesTerm {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hs : IsEntireMvCharSeries s) (z : Fin n → ℂ) :
    Summable (fun α : Fin n → ℕ ↦ ‖mvCharSeriesTerm s z α‖) := by
  obtain ⟨w, M, hzw, hM⟩ := exists_dominating_polydisc_bound hs z
  simpa only [mvCharSeriesTerm_eq_smul] using
    Complex.summable_norm_monomial_of_norm_smul_le hM hzw

/-- Under `IsEntireMvCharSeries s`, `mvCharSeries s` is complex-analytic on all of `Fin n → ℂ`. -/
theorem analyticOnNhd_mvCharSeries {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hs : IsEntireMvCharSeries s) : AnalyticOnNhd ℂ (mvCharSeries s) Set.univ := by
  intro z _
  obtain ⟨w, M, hzw, hM⟩ := exists_dominating_polydisc_bound hs z
  have h_eq : mvCharSeries s =
      fun y : Fin n → ℂ ↦ ∑' α : Fin n → ℕ, (∏ j, y j ^ α j) • mvCharCoeff s α := by
    ext y; rw [mvCharSeries]; simp_rw [mvCharSeriesTerm_eq_smul]
  rw [h_eq]
  exact Complex.analyticOnNhd_monomial_tsum_of_norm_smul_le hM z fun j _ ↦
    mem_ball_zero_iff.mpr (hzw j)

/-- Under `IsEntireMvCharSeries s`, `mvCharSeries s` is complex-differentiable on `Fin n → ℂ`. -/
theorem differentiable_mvCharSeries {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hs : IsEntireMvCharSeries s) : Differentiable ℂ (mvCharSeries s) :=
  differentiableOn_univ.mp (analyticOnNhd_mvCharSeries hs).differentiableOn

/-- Under `IsEntireMvCharSeries s`, `mvCharSeries s` is continuous on `Fin n → ℂ`. -/
theorem continuous_mvCharSeries {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hs : IsEntireMvCharSeries s) : Continuous (mvCharSeries s) :=
  (differentiable_mvCharSeries hs).continuous

/-- Under `IsEntireMvCharSeries s`, `mvCharSeriesReal s` is continuous on `ℝⁿ`. -/
theorem continuous_mvCharSeriesReal {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hs : IsEntireMvCharSeries s) : Continuous (mvCharSeriesReal s) :=
  (continuous_mvCharSeries hs).comp continuous_euclideanToComplexVec

/-! #### Distributional-derivative multiplier identity for `mvCharSeries` -/

/-- Termwise algebraic identity:
`mvCharSeriesTerm (∂^β s) z (γ + β) = (-i)^{|β|} z^β mvCharSeriesTerm s z γ`. -/
theorem mvCharSeriesTerm_mvComplexMomentDeriv_add {n : ℕ} (β : Fin n → ℕ)
    (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ) (γ : Fin n → ℕ) :
    mvCharSeriesTerm (mvComplexMomentDeriv β s) z (γ + β) =
      (-Complex.I) ^ (∑ j, β j) * (∏ j, z j ^ β j) * mvCharSeriesTerm s z γ := by
  have hle : β ≤ γ + β := fun j ↦ Nat.le_add_left (β j) (γ j)
  have hsub : γ + β - β = γ := by ext j; exact Nat.add_sub_cancel_right (γ j) (β j)
  rw [mvCharSeriesTerm, mvComplexMomentDeriv_of_le hle, hsub, mvCharSeriesTerm]
  have hfac_ne : (∏ j : Fin n, ((γ j + β j).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hγfac_ne : (∏ j : Fin n, ((γ j).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcancel :
      (∏ j : Fin n, ((β j).factorial * (γ j + β j).choose (β j) : ℂ)) *
          (∏ j : Fin n, ((γ j).factorial : ℂ)) = ∏ j : Fin n, ((γ j + β j).factorial : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h_cast : ((γ j + β j).choose (β j) : ℂ) * (γ j).factorial * (β j).factorial =
        (γ j + β j).factorial := by
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (γ j) (β j)
    linear_combination h_cast
  have hpowI : Complex.I ^ (∑ j : Fin n, (γ j + β j)) * (-1 : ℂ) ^ (∑ j, β j) =
      (-Complex.I) ^ (∑ j, β j) * Complex.I ^ (∑ j, γ j) := by
    rw [Finset.sum_add_distrib, pow_add]
    have hneg : (-Complex.I) ^ (∑ j, β j) = (-1 : ℂ) ^ (∑ j, β j) * Complex.I ^ (∑ j, β j) := by
      rw [← mul_pow, neg_one_mul]
    rw [hneg]; ring
  have hpowZ : (∏ j : Fin n, z j ^ (γ j + β j)) = (∏ j, z j ^ γ j) * ∏ j, z j ^ β j := by
    simp_rw [pow_add]; exact Finset.prod_mul_distrib
  simp only [Pi.add_apply]
  rw [hpowZ, div_mul_eq_mul_div, div_eq_iff hfac_ne]
  have hrhs :
      (-Complex.I) ^ (∑ j, β j) * (∏ j, z j ^ β j) *
          (Complex.I ^ (∑ j, γ j) * s γ / (∏ j, ((γ j).factorial : ℂ)) * ∏ j, z j ^ γ j) *
          (∏ j, ((γ j + β j).factorial : ℂ)) =
        (-Complex.I) ^ (∑ j, β j) * Complex.I ^ (∑ j, γ j) *
          (∏ j, ((β j).factorial * (γ j + β j).choose (β j) : ℂ)) * s γ *
          ((∏ j, z j ^ γ j) * ∏ j, z j ^ β j) := by
    rw [← hcancel]; field_simp [hγfac_ne]
  rw [hrhs]
  linear_combination (∏ j, ((β j).factorial * (γ j + β j).choose (β j) : ℂ)) * s γ *
    ((∏ j, z j ^ γ j) * ∏ j, z j ^ β j) * hpowI

@[simp, grind =]
theorem mvCharSeriesTerm_mvComplexMomentDeriv_of_not_le {n : ℕ} {β α : Fin n → ℕ}
    (h : ¬ β ≤ α) (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ) :
    mvCharSeriesTerm (mvComplexMomentDeriv β s) z α = 0 := by
  rw [mvCharSeriesTerm, mvComplexMomentDeriv_of_not_le h]; simp

private def shiftAddEquiv {n : ℕ} (β : Fin n → ℕ) :
    (Fin n → ℕ) ≃ ({α : Fin n → ℕ | β ≤ α} : Set (Fin n → ℕ)) where
  toFun γ := ⟨γ + β, fun j ↦ Nat.le_add_left (β j) (γ j)⟩
  invFun α := α.1 - β
  left_inv γ := by ext j; exact Nat.add_sub_cancel_right (γ j) (β j)
  right_inv α := by ext j; exact Nat.sub_add_cancel (α.2 j)

/-- If `s` has an entire moment characteristic series, so does `mvComplexMomentDeriv β s`. -/
theorem isEntireMvCharSeries_mvComplexMomentDeriv {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hs : IsEntireMvCharSeries s) (β : Fin n → ℕ) :
    IsEntireMvCharSeries (mvComplexMomentDeriv β s) := by
  intro z
  have hcomp : Summable (mvCharSeriesTerm (mvComplexMomentDeriv β s) z ∘
      (Subtype.val : ({α : Fin n → ℕ | β ≤ α} : Set (Fin n → ℕ)) → Fin n → ℕ)) := by
    rw [← (shiftAddEquiv β).summable_iff]
    change Summable (fun γ : Fin n → ℕ ↦ mvCharSeriesTerm (mvComplexMomentDeriv β s) z (γ + β))
    simp_rw [mvCharSeriesTerm_mvComplexMomentDeriv_add]
    exact (hs z).mul_left _
  refine (summable_subtype_iff_indicator.mp hcomp).congr fun α ↦ ?_
  by_cases h : β ≤ α
  · exact Set.indicator_of_mem h _
  · rw [Set.indicator_of_notMem h, mvCharSeriesTerm_mvComplexMomentDeriv_of_not_le h]

/-- If `ofRealSeq s` has an entire moment characteristic series, so does
`ofRealSeq (mvMomentDeriv β s)`. -/
theorem isEntireMvCharSeries_mvMomentDeriv {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s)) (β : Fin n → ℕ) :
    IsEntireMvCharSeries (ofRealSeq (mvMomentDeriv β s)) := by
  rw [← mvComplexMomentDeriv_ofRealSeq]
  exact isEntireMvCharSeries_mvComplexMomentDeriv hs β

/-- Algebraic Fourier-multiplier identity for the characteristic series of `mvComplexMomentDeriv`:
`mvCharSeries (mvComplexMomentDeriv β s) z = (-i)^{|β|} * (∏ j, z j ^ β j) * mvCharSeries s z`. -/
theorem mvCharSeries_mvComplexMomentDeriv {n : ℕ} (s : (Fin n → ℕ) → ℂ) (β : Fin n → ℕ)
    (z : Fin n → ℂ) :
    mvCharSeries (mvComplexMomentDeriv β s) z =
      (-Complex.I) ^ (∑ j, β j) * (∏ j, z j ^ β j) * mvCharSeries s z := by
  rw [mvCharSeries]
  have hsupp : Function.support (mvCharSeriesTerm (mvComplexMomentDeriv β s) z) ⊆
      {α : Fin n → ℕ | β ≤ α} := fun α hα ↦ by
    by_contra hnot; exact hα (mvCharSeriesTerm_mvComplexMomentDeriv_of_not_le hnot s z)
  rw [← tsum_subtype_eq_of_support_subset hsupp, ← (shiftAddEquiv β).tsum_eq]
  change (∑' γ : Fin n → ℕ, mvCharSeriesTerm (mvComplexMomentDeriv β s) z (γ + β)) = _
  simp_rw [mvCharSeriesTerm_mvComplexMomentDeriv_add]
  rw [tsum_mul_left, ← mvCharSeries]

/-- Algebraic Fourier-multiplier identity for `mvCharSeriesReal` of `mvComplexMomentDeriv`. -/
theorem mvCharSeriesReal_mvComplexMomentDeriv {n : ℕ} (s : (Fin n → ℕ) → ℂ)
    (β : Fin n → ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    mvCharSeriesReal (mvComplexMomentDeriv β s) z =
      (-Complex.I) ^ (∑ j, β j) * (∏ j, (z j : ℂ) ^ β j) * mvCharSeriesReal s z := by
  simp only [mvCharSeriesReal_apply, mvCharSeries_mvComplexMomentDeriv,
    euclideanToComplexVec_apply]

/-- Algebraic Fourier-multiplier identity for `mvCharSeriesReal` of `ofRealSeq ∘ mvMomentDeriv`. -/
theorem mvCharSeriesReal_mvMomentDeriv {n : ℕ} (s : (Fin n → ℕ) → ℝ)
    (β : Fin n → ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    mvCharSeriesReal (ofRealSeq (mvMomentDeriv β s)) z =
      (-Complex.I) ^ (∑ j, β j) * (∏ j, (z j : ℂ) ^ β j) * mvCharSeriesReal (ofRealSeq s) z := by
  rw [← mvComplexMomentDeriv_ofRealSeq, mvCharSeriesReal_mvComplexMomentDeriv]

/-! #### Odd/even decomposition and Hermitian symmetries for the Bochner test -/

/-- Odd-degree part `f₁(z) = ∑'_{Odd |α|} (i^{|α|} s_α / α!) z^α` of `mvCharSeries s`. -/
noncomputable def mvCharSeriesOdd {n : ℕ} (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∑' α : {α : Fin n → ℕ // Odd (∑ j, α j)}, mvCharSeriesTerm s z α.1

/-- Definitional unfolding of `Papers.arxiv_2411_03145.mvCharSeriesOdd`. -/
theorem mvCharSeriesOdd_def {n : ℕ} (s : (Fin n → ℕ) → ℂ) :
    mvCharSeriesOdd s =
      fun z ↦ ∑' α : {α : Fin n → ℕ // Odd (∑ j, α j)}, mvCharSeriesTerm s z α.1 := by rfl

theorem mvCharSeriesOdd_apply {n : ℕ} (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ) :
    mvCharSeriesOdd s z =
      ∑' α : {α : Fin n → ℕ // Odd (∑ j, α j)}, mvCharSeriesTerm s z α.1 := by rfl

/-- Even-degree part `f₂(z) = ∑'_{Even |α|} (i^{|α|} s_α / α!) z^α` of `mvCharSeries s`. -/
noncomputable def mvCharSeriesEven {n : ℕ} (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∑' α : {α : Fin n → ℕ // Even (∑ j, α j)}, mvCharSeriesTerm s z α.1

/-- Definitional unfolding of `Papers.arxiv_2411_03145.mvCharSeriesEven`. -/
theorem mvCharSeriesEven_def {n : ℕ} (s : (Fin n → ℕ) → ℂ) :
    mvCharSeriesEven s =
      fun z ↦ ∑' α : {α : Fin n → ℕ // Even (∑ j, α j)}, mvCharSeriesTerm s z α.1 := by rfl

theorem mvCharSeriesEven_apply {n : ℕ} (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ) :
    mvCharSeriesEven s z =
      ∑' α : {α : Fin n → ℕ // Even (∑ j, α j)}, mvCharSeriesTerm s z α.1 := by rfl

@[simp, grind =]
theorem mvCharSeriesOdd_zero {n : ℕ} (s : (Fin n → ℕ) → ℂ) : mvCharSeriesOdd s 0 = 0 := by
  rw [mvCharSeriesOdd]
  have heq (α : {α : Fin n → ℕ // Odd (∑ j, α j)}) : mvCharSeriesTerm s 0 α.1 = 0 := by
    have hne : α.1 ≠ 0 := fun h0 ↦ by
      have hα := α.2; rw [h0] at hα; simp only [Pi.zero_apply, Finset.sum_const_zero] at hα
      exact Nat.not_odd_zero hα
    simp [hne]
  simp_rw [heq, tsum_zero]

@[simp, grind =]
theorem mvCharSeriesEven_zero {n : ℕ} (s : (Fin n → ℕ) → ℂ) : mvCharSeriesEven s 0 = s 0 := by
  rw [mvCharSeriesEven]
  let zeroSub : {α : Fin n → ℕ // Even (∑ j, α j)} := ⟨0, by simp⟩
  have heq : (fun α : {α : Fin n → ℕ // Even (∑ j, α j)} ↦ mvCharSeriesTerm s 0 α.1) =
      fun α ↦ if α = zeroSub then s 0 else 0 := by
    ext ⟨α, hα⟩; rw [mvCharSeriesTerm_zero_point]
    by_cases h0 : α = 0
    · subst h0; simp [zeroSub]
    · simp [h0, show (⟨α, hα⟩ : {α : Fin n → ℕ // Even (∑ j, α j)}) ≠ zeroSub from
        fun h ↦ h0 (congrArg Subtype.val h)]
  rw [heq]; exact tsum_ite_eq zeroSub (fun _ ↦ s 0)

/-- Under `IsEntireMvCharSeries s`, `mvCharSeries s` splits into its odd and even parts:
`mvCharSeries s z = mvCharSeriesOdd s z + mvCharSeriesEven s z`. -/
theorem mvCharSeries_eq_odd_add_even {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hs : IsEntireMvCharSeries s) (z : Fin n → ℂ) :
    mvCharSeries s z = mvCharSeriesOdd s z + mvCharSeriesEven s z := by
  have hcompl : ({α : Fin n → ℕ | Odd (∑ j, α j)}ᶜ : Set (Fin n → ℕ)) =
      {α : Fin n → ℕ | Even (∑ j, α j)} := by ext α; simp [Nat.not_odd_iff_even]
  rw [mvCharSeries, ← (hs z).tsum_subtype_add_tsum_subtype_compl {α : Fin n → ℕ | Odd (∑ j, α j)},
    hcompl]
  rfl

/-- Oddness of `mvCharSeriesOdd`: `mvCharSeriesOdd s (-z) = -mvCharSeriesOdd s z`. -/
@[simp, grind =]
theorem mvCharSeriesOdd_neg {n : ℕ} (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ) :
    mvCharSeriesOdd s (-z) = -mvCharSeriesOdd s z := by
  rw [mvCharSeriesOdd, mvCharSeriesOdd, ← tsum_neg]
  exact tsum_congr fun ⟨α, hα⟩ ↦ by rw [mvCharSeriesTerm_neg, hα.neg_one_pow, neg_one_mul]

/-- Evenness of `mvCharSeriesEven`: `mvCharSeriesEven s (-z) = mvCharSeriesEven s z`. -/
@[simp, grind =]
theorem mvCharSeriesEven_neg {n : ℕ} (s : (Fin n → ℕ) → ℂ) (z : Fin n → ℂ) :
    mvCharSeriesEven s (-z) = mvCharSeriesEven s z := by
  rw [mvCharSeriesEven, mvCharSeriesEven]
  exact tsum_congr fun ⟨α, hα⟩ ↦ by rw [mvCharSeriesTerm_neg, hα.neg_one_pow, one_mul]

/-- Polarization formula expressing `mvCharSeriesOdd s z` via `mvCharSeries s`. -/
theorem mvCharSeriesOdd_eq_sub_div_two {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hs : IsEntireMvCharSeries s) (z : Fin n → ℂ) :
    mvCharSeriesOdd s z = (mvCharSeries s z - mvCharSeries s (-z)) / 2 := by
  rw [mvCharSeries_eq_odd_add_even hs z, mvCharSeries_eq_odd_add_even hs (-z),
    mvCharSeriesOdd_neg, mvCharSeriesEven_neg]
  ring

/-- Polarization formula expressing `mvCharSeriesEven s z` via `mvCharSeries s`. -/
theorem mvCharSeriesEven_eq_add_div_two {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hs : IsEntireMvCharSeries s) (z : Fin n → ℂ) :
    mvCharSeriesEven s z = (mvCharSeries s z + mvCharSeries s (-z)) / 2 := by
  rw [mvCharSeries_eq_odd_add_even hs z, mvCharSeries_eq_odd_add_even hs (-z),
    mvCharSeriesOdd_neg, mvCharSeriesEven_neg]
  ring

/-- Under `IsEntireMvCharSeries s`, `mvCharSeriesOdd s` is continuous on `Fin n → ℂ`. -/
theorem continuous_mvCharSeriesOdd {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hs : IsEntireMvCharSeries s) : Continuous (mvCharSeriesOdd s) := by
  have h : mvCharSeriesOdd s = fun z ↦ (mvCharSeries s z - mvCharSeries s (-z)) / 2 := by
    ext z; exact mvCharSeriesOdd_eq_sub_div_two hs z
  rw [h]
  exact ((continuous_mvCharSeries hs).sub
    ((continuous_mvCharSeries hs).comp continuous_neg)).div_const 2

/-- Under `IsEntireMvCharSeries s`, `mvCharSeriesEven s` is continuous on `Fin n → ℂ`. -/
theorem continuous_mvCharSeriesEven {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hs : IsEntireMvCharSeries s) : Continuous (mvCharSeriesEven s) := by
  have h : mvCharSeriesEven s = fun z ↦ (mvCharSeries s z + mvCharSeries s (-z)) / 2 := by
    ext z; exact mvCharSeriesEven_eq_add_div_two hs z
  rw [h]
  exact ((continuous_mvCharSeries hs).add
    ((continuous_mvCharSeries hs).comp continuous_neg)).div_const 2

/-- For real `s` and `z : EuclideanSpace ℝ (Fin n)`, `mvCharSeriesOdd (ofRealSeq s)` is purely
imaginary (`star f₁(z) = -f₁(z)`). -/
@[simp, grind =]
theorem star_mvCharSeriesOdd_ofRealSeq {n : ℕ} (s : (Fin n → ℕ) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    star (mvCharSeriesOdd (ofRealSeq s) (euclideanToComplexVec z)) =
      -mvCharSeriesOdd (ofRealSeq s) (euclideanToComplexVec z) := by
  rw [mvCharSeriesOdd_apply, Complex.star_def, Complex.conj_tsum, ← tsum_neg]
  refine tsum_congr fun ⟨α, hα⟩ ↦ ?_
  change star (mvCharSeriesTerm (ofRealSeq s) (euclideanToComplexVec z) α) = _
  rw [star_mvCharSeriesTerm_ofRealSeq, hα.neg_one_pow, neg_one_mul]

/-- For real `s` and `z : EuclideanSpace ℝ (Fin n)`, `mvCharSeriesEven (ofRealSeq s)` is
real-valued (`star f₂(z) = f₂(z)`). -/
@[simp, grind =]
theorem star_mvCharSeriesEven_ofRealSeq {n : ℕ} (s : (Fin n → ℕ) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    star (mvCharSeriesEven (ofRealSeq s) (euclideanToComplexVec z)) =
      mvCharSeriesEven (ofRealSeq s) (euclideanToComplexVec z) := by
  rw [mvCharSeriesEven_apply, Complex.star_def, Complex.conj_tsum]
  refine tsum_congr fun ⟨α, hα⟩ ↦ ?_
  change star (mvCharSeriesTerm (ofRealSeq s) (euclideanToComplexVec z) α) = _
  rw [star_mvCharSeriesTerm_ofRealSeq, hα.neg_one_pow, one_mul]

/-- Hermitian symmetry `star (f z) = f (-z)` for `mvCharSeriesReal (ofRealSeq s)` under
`IsEntireMvCharSeries (ofRealSeq s)`. -/
theorem star_mvCharSeriesReal_ofRealSeq {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s)) (z : EuclideanSpace ℝ (Fin n)) :
    star (mvCharSeriesReal (ofRealSeq s) z) = mvCharSeriesReal (ofRealSeq s) (-z) := by
  rw [mvCharSeriesReal, mvCharSeriesReal, euclideanToComplexVec_neg,
    mvCharSeries_eq_odd_add_even hs, mvCharSeries_eq_odd_add_even hs, star_add,
    star_mvCharSeriesOdd_ofRealSeq, star_mvCharSeriesEven_ofRealSeq,
    mvCharSeriesOdd_neg, mvCharSeriesEven_neg]

end MvCharSeries

/-! ### Positive-Measure Multivariate Moment Representation and Determinacy -/

section MomentRepresentation

/-- A positive Borel measure `μ` on `EuclideanSpace ℝ (Fin n)` *represents* the moment sequence
`s : (Fin n → ℕ) → ℝ` if `μ` is finite and every monomial `x ↦ ∏ j, x j ^ α j` is Bochner
`μ`-integrable with integral `s α`. -/
def RepresentsMvMoments {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (s : (Fin n → ℕ) → ℝ) : Prop :=
  IsFiniteMeasure μ ∧
    (∀ α : Fin n → ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ j, x j ^ α j) μ) ∧
    ∀ α : Fin n → ℕ, (∫ x : EuclideanSpace ℝ (Fin n), (∏ j, x j ^ α j) ∂μ) = s α

/-- Definitional unfolding of `Papers.arxiv_2411_03145.RepresentsMvMoments`. -/
theorem representsMvMoments_def {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (s : (Fin n → ℕ) → ℝ) : RepresentsMvMoments μ s = (IsFiniteMeasure μ ∧
      (∀ α : Fin n → ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ j, x j ^ α j) μ) ∧
      ∀ α : Fin n → ℕ, (∫ x : EuclideanSpace ℝ (Fin n), (∏ j, x j ^ α j) ∂μ) = s α) := by rfl

@[simp, grind =]
theorem representsMvMoments_iff {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {s : (Fin n → ℕ) → ℝ} : RepresentsMvMoments μ s ↔ IsFiniteMeasure μ ∧
      (∀ α : Fin n → ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ j, x j ^ α j) μ) ∧
      ∀ α : Fin n → ℕ, (∫ x : EuclideanSpace ℝ (Fin n), (∏ j, x j ^ α j) ∂μ) = s α := Iff.rfl

theorem RepresentsMvMoments.isFiniteMeasure {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {s : (Fin n → ℕ) → ℝ} (h : RepresentsMvMoments μ s) : IsFiniteMeasure μ := h.1

theorem RepresentsMvMoments.integrable_monomial {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {s : (Fin n → ℕ) → ℝ} (h : RepresentsMvMoments μ s) (α : Fin n → ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ j, x j ^ α j) μ := h.2.1 α

theorem RepresentsMvMoments.integral_monomial {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {s : (Fin n → ℕ) → ℝ} (h : RepresentsMvMoments μ s) (α : Fin n → ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin n), (∏ j, x j ^ α j) ∂μ) = s α := h.2.2 α

/-- The zero measure represents the zero moment sequence on `EuclideanSpace ℝ (Fin n)`. -/
theorem representsMvMoments_zero {n : ℕ} :
    RepresentsMvMoments (0 : Measure (EuclideanSpace ℝ (Fin n))) 0 :=
  ⟨inferInstance, fun _ ↦ integrable_zero_measure, fun _ ↦ by simp⟩

/-- Conic addition of representing measures adds their moment sequences. -/
theorem RepresentsMvMoments.add {n : ℕ} {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    {s₁ s₂ : (Fin n → ℕ) → ℝ} (h₁ : RepresentsMvMoments μ₁ s₁)
    (h₂ : RepresentsMvMoments μ₂ s₂) : RepresentsMvMoments (μ₁ + μ₂) (s₁ + s₂) := by
  have := h₁.isFiniteMeasure; have := h₂.isFiniteMeasure
  refine ⟨inferInstance,
    fun α ↦ (h₁.integrable_monomial α).add_measure (h₂.integrable_monomial α), fun α ↦ ?_⟩
  rw [integral_add_measure (h₁.integrable_monomial α) (h₂.integrable_monomial α),
    h₁.integral_monomial α, h₂.integral_monomial α, Pi.add_apply]

/-- Nonnegative scalar multiplication of a representing measure scales its moment sequence. -/
theorem RepresentsMvMoments.smul {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {s : (Fin n → ℕ) → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : RepresentsMvMoments μ s) :
    RepresentsMvMoments (ENNReal.ofReal c • μ) (c • s) := by
  have := h.isFiniteMeasure
  refine ⟨⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)]⟩,
    fun α ↦ (h.integrable_monomial α).smul_measure ENNReal.ofReal_ne_top, fun α ↦ ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul,
    h.integral_monomial α, Pi.smul_apply, smul_eq_mul]

/-- Under `RepresentsMvMoments μ s`, the zeroth moment `s 0` equals `μ.real Set.univ`. -/
theorem RepresentsMvMoments.zero_eq_measureReal_univ {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {s : (Fin n → ℕ) → ℝ}
    (h : RepresentsMvMoments μ s) : s 0 = μ.real Set.univ := by
  have h0 := h.integral_monomial 0
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, integral_const, smul_eq_mul,
    mul_one] at h0
  exact h0.symm

/-- If `RepresentsMvMoments μ s` and `s 0 = 1`, then `μ` is a probability measure. -/
theorem RepresentsMvMoments.isProbabilityMeasure_of_zero_eq_one {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {s : (Fin n → ℕ) → ℝ}
    (h : RepresentsMvMoments μ s) (hs₀ : s 0 = 1) : IsProbabilityMeasure μ := by
  have hfin := h.isFiniteMeasure
  refine ⟨?_⟩
  have hreal : μ.real Set.univ = 1 := by rw [← h.zero_eq_measureReal_univ, hs₀]
  rwa [Measure.real, ENNReal.toReal_eq_one_iff] at hreal

/-- `s : (Fin n → ℕ) → ℝ` is a *determinate moment sequence* on `EuclideanSpace ℝ (Fin n)` if
there exists a unique positive finite representing measure `μ`. -/
def IsDeterminateMvMomentSeq {n : ℕ} (s : (Fin n → ℕ) → ℝ) : Prop :=
  (∃ μ : Measure (EuclideanSpace ℝ (Fin n)), RepresentsMvMoments μ s) ∧
    ∀ μ ν : Measure (EuclideanSpace ℝ (Fin n)),
      RepresentsMvMoments μ s → RepresentsMvMoments ν s → μ = ν

/-- Definitional unfolding of `Papers.arxiv_2411_03145.IsDeterminateMvMomentSeq`. -/
theorem isDeterminateMvMomentSeq_def {n : ℕ} (s : (Fin n → ℕ) → ℝ) :
    IsDeterminateMvMomentSeq s =
      ((∃ μ : Measure (EuclideanSpace ℝ (Fin n)), RepresentsMvMoments μ s) ∧
        ∀ μ ν : Measure (EuclideanSpace ℝ (Fin n)),
          RepresentsMvMoments μ s → RepresentsMvMoments ν s → μ = ν) := by rfl

@[simp, grind =]
theorem isDeterminateMvMomentSeq_iff {n : ℕ} {s : (Fin n → ℕ) → ℝ} :
    IsDeterminateMvMomentSeq s ↔
      (∃ μ : Measure (EuclideanSpace ℝ (Fin n)), RepresentsMvMoments μ s) ∧
        ∀ μ ν : Measure (EuclideanSpace ℝ (Fin n)),
          RepresentsMvMoments μ s → RepresentsMvMoments ν s → μ = ν := Iff.rfl

/-- Equivalence of `IsDeterminateMvMomentSeq s` with `∃! μ, RepresentsMvMoments μ s`. -/
theorem isDeterminateMvMomentSeq_iff_existsUnique {n : ℕ} {s : (Fin n → ℕ) → ℝ} :
    IsDeterminateMvMomentSeq s ↔
      ∃! μ : Measure (EuclideanSpace ℝ (Fin n)), RepresentsMvMoments μ s :=
  ⟨fun ⟨⟨μ, hμ⟩, huniq⟩ ↦ ⟨μ, hμ, fun ν hν ↦ huniq ν μ hν hμ⟩,
   fun ⟨μ, hμ, huniq⟩ ↦ ⟨⟨μ, hμ⟩, fun μ₁ μ₂ h₁ h₂ ↦ (huniq μ₁ h₁).trans (huniq μ₂ h₂).symm⟩⟩

end MomentRepresentation

end Papers.arxiv_2411_03145
