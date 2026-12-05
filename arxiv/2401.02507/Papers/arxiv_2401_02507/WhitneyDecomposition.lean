module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Bergman Metric, $\delta$-Lattice, and Whitney Decomposition of the Upper Half-Plane

Formalization of Section 4.3.1 (the Bergman metric, $\delta$-lattice, Whitney intervals,
covering/disjointness/finite-overlap properties, and Bergman ball inclusions) of
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba,
*Boundedness of the Bergman projection on some weighted mixed norm Lebesgue spaces of the
upper-half space* (`arXiv:2401.02507v1`, `main.tex`, ll. 590–637).

## Main declarations

* Bergman metric and balls on `UpperHalfPlane.upperHalfPlaneSet`:
  `bergmanDist`, `bergmanDist_def`, `bergmanDist_eq_half_dist`,
  `bergmanDist_symm`, `bergmanDist_nonneg`, `bergmanDist_self`,
  `bergmanDist_triangle`, `bergmanDist_eq_zero_iff`, `bergmanDist_pos`,
  `norm_sub_le_im_mul_exp_two_mul_bergmanDist`, `bergmanBall`,
  `bergmanBall_def`, `mem_bergmanBall_iff`, `bergmanBall_eq_ball`,
  `isOpen_bergmanBall`, `measurableSet_bergmanBall`.
* $\delta$-lattice and Whitney intervals:
  `gammaMin`, `gammaMin_def`, `gammaMax`, `gammaMax_def`,
  `gammaMin_pos`, `gammaMin_lt_gammaMax`, `gammaMax_pos`,
  `gammaMax_lt_seven_mul_gammaMin`,
  `whitneyX`, `whitneyX_def`, `whitneyY`, `whitneyY_def`,
  `whitneyLattice`, `whitneyLattice_def`,
  `whitneyIntervalI`, `whitneyIntervalI'`,
  `whitneyIntervalJ`, `whitneyIntervalJ'`, together with `_def`,
  `mem_*_iff`, `_eq_Ioo`, `isOpen_*`, and `measurableSet_*` APIs.
* Source erratum counterexample and repaired `lem:intervals`:
  `exists_counterexample_whitneyIntervalJ'_not_pairwise_disjoint`,
  `iUnion_whitneyIntervalJ`, `iUnion_whitneyIntervalI`,
  `pairwise_disjoint_whitneyIntervalI'`,
  `pairwise_disjoint_whitneyIntervalJ'`,
  `finite_and_ncard_whitneyIntervalI_le`, `toFinset_card_whitneyIntervalI_le`,
  `finite_and_ncard_whitneyIntervalJ_le`, `toFinset_card_whitneyIntervalJ_le`,
  `exists_uniform_bound_whitneyIntervalJ`,
  `finite_and_ncard_scaled_whitneyIntervalJ_le`,
  `pairwise_disjoint_scaled_whitneyIntervalJ'`.
* Bergman ball / Whitney box inclusions:
  `whitneyBox_subset_bergmanBall`, `bergmanBall_subset_whitneyBox'`.

## Source correspondence

* `main.tex`, Subsection 4.3.1 (`\label{eq:lattice}`, ll. 593–637):
  - ll. 593–596: `bergmanDist`, `bergmanBall`.
  - ll. 597–609: `gammaMin`, `gammaMax`, `whitneyX`, `whitneyY`,
    `whitneyLattice`, `whitneyIntervalI`, `whitneyIntervalI'`,
    `whitneyIntervalJ`, `whitneyIntervalJ'`.
  - `\label{lem:intervals}` (i)–(v): `iUnion_whitneyIntervalJ`,
    `iUnion_whitneyIntervalI`, `pairwise_disjoint_whitneyIntervalI'`,
    `pairwise_disjoint_whitneyIntervalJ'`, `finite_and_ncard_whitneyIntervalI_le`,
    `finite_and_ncard_whitneyIntervalJ_le`, `exists_uniform_bound_whitneyIntervalJ`.
  - ll. 635–636: `whitneyBox_subset_bergmanBall`, `bergmanBall_subset_whitneyBox'`.

## Formalization Notes

In `main.tex` (arXiv:2401.02507v1, line 598), the parameter
constraint on $\gamma$ has `4 \log 2` in both denominators, i.e.
$$\frac{\log\left(\frac{1+\delta^2/20}{1-\delta^2/20}\right)}{4 \log 2} < \gamma
  < \frac{\log\left(\frac{1+\delta^2/4}{1-\delta^2/4}\right)}{4 \log 2}.$$
Because the lower bound has `4 \log 2` instead of `\log 2` (`gammaMin`), values of
$\gamma$ satisfying line 598 can fail to make $J'_j$ pairwise disjoint (`lem:intervals` (iii));
`exists_counterexample_whitneyIntervalJ'_not_pairwise_disjoint` exhibits $\delta = 1/2$
and $\gamma = \log((1+\delta^2/20)/(1-\delta^2/20)) / (2 \log 2)$ with $1 \in J'_0 \cap J'_1$.
Replacing the interval condition by `gammaMin δ < γ` and `γ < gammaMax δ` (with `\log 2` in the
denominators) restores all parts of `lem:intervals`.
-/

@[expose] public section

namespace Papers.arxiv_2401_02507

open Complex Real Set
open UpperHalfPlane (upperHalfPlaneSet)
open scoped UpperHalfPlane Function

/-! ### Part 1: Bergman Distance and Bergman Balls on the Upper Half-Plane -/

section BergmanMetric

/-- The Bergman distance on the upper half-plane, given on `ℂ` by
`d_{Berg}(z, w) = (1 / 2) * log ((1 + ‖(z - w) / (star z - w)‖) / (1 - ‖(z - w) / (star z - w)‖))`.
-/
noncomputable def bergmanDist (z w : ℂ) : ℝ :=
  (1 / 2) * Real.log ((1 + ‖(z - w) / (star z - w)‖) / (1 - ‖(z - w) / (star z - w)‖))

/-- Unfolding lemma for `bergmanDist`. -/
theorem bergmanDist_def (z w : ℂ) :
    bergmanDist z w =
      (1 / 2) * Real.log ((1 + ‖(z - w) / (star z - w)‖) / (1 - ‖(z - w) / (star z - w)‖)) :=
  rfl

private lemma norm_sub_div_star_sub_eq_tanh {z w : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) :
    ‖(z - w) / (star z - w)‖ = Real.tanh (dist (⟨z, hz⟩ : ℍ) ⟨w, hw⟩ / 2) := by
  have hconj : ‖star z - w‖ = dist z (star w) := by
    rw [Complex.dist_eq, ← Complex.norm_conj]
    simp
  rw [norm_div, ← Complex.dist_eq, hconj]
  exact (UpperHalfPlane.tanh_half_dist ⟨z, hz⟩ ⟨w, hw⟩).symm

/-- On `upperHalfPlaneSet`, `bergmanDist z w` equals half the hyperbolic Poincaré distance
`dist (⟨z, hz⟩ : ℍ) ⟨w, hw⟩`. -/
theorem bergmanDist_eq_half_dist {z w : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) :
    bergmanDist z w = dist (⟨z, hz⟩ : ℍ) ⟨w, hw⟩ / 2 := by
  rw [bergmanDist_def, norm_sub_div_star_sub_eq_tanh hz hw]
  set d : ℝ := dist (⟨z, hz⟩ : ℍ) ⟨w, hw⟩ / 2
  have hmem : Real.tanh d ∈ Icc (-1 : ℝ) 1 :=
    ⟨(Real.neg_one_lt_tanh d).le, (Real.tanh_lt_one d).le⟩
  rw [← Real.artanh_eq_half_log hmem, Real.artanh_tanh]

/-- Symmetry of `bergmanDist`. -/
theorem bergmanDist_symm (z w : ℂ) : bergmanDist z w = bergmanDist w z := by
  have hnum : ‖z - w‖ = ‖w - z‖ := norm_sub_rev z w
  have hden : ‖star z - w‖ = ‖star w - z‖ := by
    rw [← Complex.norm_conj]
    simp [norm_sub_rev]
  simp only [bergmanDist_def, norm_div, hnum, hden]

/-- Nonnegativity of `bergmanDist`. -/
theorem bergmanDist_nonneg (z w : ℂ) : 0 ≤ bergmanDist z w := by
  rw [bergmanDist_def]
  set r : ℝ := ‖(z - w) / (star z - w)‖
  have hr₀ : 0 ≤ r := norm_nonneg _
  refine mul_nonneg (by positivity) ?_
  rcases lt_trichotomy r 1 with hr1 | hr1 | hr1
  · refine Real.log_nonneg ?_
    rw [one_le_div (by linarith)]
    linarith
  · simp [hr1]
  · rw [← Real.log_abs, abs_of_neg (div_neg_of_pos_of_neg (by linarith) (by linarith))]
    refine Real.log_nonneg ?_
    rw [← div_neg, neg_sub, one_le_div (by linarith)]
    linarith

/-- Self-distance vanishes for `bergmanDist`. -/
@[simp, grind =]
theorem bergmanDist_self (z : ℂ) : bergmanDist z z = 0 := by
  simp [bergmanDist_def]

/-- Triangle inequality for `bergmanDist` on `upperHalfPlaneSet`. -/
theorem bergmanDist_triangle {z u w : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hu : u ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) :
    bergmanDist z w ≤ bergmanDist z u + bergmanDist u w := by
  rw [bergmanDist_eq_half_dist hz hw, bergmanDist_eq_half_dist hz hu,
    bergmanDist_eq_half_dist hu hw, ← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle (⟨z, hz⟩ : ℍ) ⟨u, hu⟩ ⟨w, hw⟩) zero_le_two

/-- Definiteness of `bergmanDist` on `upperHalfPlaneSet`. -/
theorem bergmanDist_eq_zero_iff {z w : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) :
    bergmanDist z w = 0 ↔ z = w := by
  rw [bergmanDist_eq_half_dist hz hw, div_eq_zero_iff]
  simp [UpperHalfPlane.ext_iff]

/-- Strict positivity of `bergmanDist` for distinct points in `upperHalfPlaneSet`. -/
theorem bergmanDist_pos {z w : ℂ} (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet)
    (hne : z ≠ w) : 0 < bergmanDist z w :=
  lt_of_le_of_ne (bergmanDist_nonneg z w)
    (Ne.symm ((bergmanDist_eq_zero_iff hz hw).not.mpr hne))

/-- Euclidean separation bound in terms of `bergmanDist` and `w.im` on `upperHalfPlaneSet`. -/
theorem norm_sub_le_im_mul_exp_two_mul_bergmanDist {z w : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) :
    ‖z - w‖ ≤ w.im * (Real.exp (2 * bergmanDist z w) - 1) := by
  rw [bergmanDist_eq_half_dist hz hw, mul_div_cancel₀ _ two_ne_zero]
  simpa [Complex.dist_eq] using UpperHalfPlane.dist_coe_le ⟨z, hz⟩ ⟨w, hw⟩

/-- The Bergman ball of radius `ρ` centered at `z₀` in the upper half-plane. -/
def bergmanBall (ρ : ℝ) (z₀ : ℂ) : Set ℂ :=
  {z : ℂ | 0 < z.im ∧ bergmanDist z z₀ < ρ}

/-- Unfolding lemma for `bergmanBall`. -/
theorem bergmanBall_def (ρ : ℝ) (z₀ : ℂ) :
    bergmanBall ρ z₀ = {z : ℂ | 0 < z.im ∧ bergmanDist z z₀ < ρ} :=
  rfl

/-- Membership characterization for `bergmanBall`. -/
@[simp, grind =]
theorem mem_bergmanBall_iff (ρ : ℝ) (z₀ z : ℂ) :
    z ∈ bergmanBall ρ z₀ ↔ 0 < z.im ∧ bergmanDist z z₀ < ρ :=
  Iff.rfl

/-- Every Bergman ball is contained in `upperHalfPlaneSet`. -/
theorem bergmanBall_subset_upperHalfPlaneSet (ρ : ℝ) (z₀ : ℂ) :
    bergmanBall ρ z₀ ⊆ upperHalfPlaneSet :=
  fun _ hz ↦ hz.1

/-- The center `z₀ ∈ upperHalfPlaneSet` belongs to `bergmanBall ρ z₀` whenever `0 < ρ`. -/
theorem mem_bergmanBall_self {ρ : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (hρ : 0 < ρ) :
    z₀ ∈ bergmanBall ρ z₀ :=
  ⟨hz₀, by simpa using hρ⟩

/-- On `upperHalfPlaneSet`, a Bergman ball coincides with a Euclidean open ball. -/
theorem bergmanBall_eq_ball {ρ : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    bergmanBall ρ z₀ =
      Metric.ball ((UpperHalfPlane.center ⟨z₀, hz₀⟩ (2 * ρ) : ℍ) : ℂ)
        (z₀.im * Real.sinh (2 * ρ)) := by
  rw [show z₀.im = (⟨z₀, hz₀⟩ : ℍ).im from rfl,
    ← UpperHalfPlane.image_coe_ball ⟨z₀, hz₀⟩ (2 * ρ)]
  ext z
  simp only [mem_bergmanBall_iff, mem_image, Metric.mem_ball]
  constructor
  · rintro ⟨hz, hdist⟩
    refine ⟨⟨z, hz⟩, ?_, rfl⟩
    rw [bergmanDist_eq_half_dist hz hz₀] at hdist
    linarith
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w.im_pos, ?_⟩
    rw [bergmanDist_eq_half_dist w.im_pos hz₀]
    linarith

/-- Every Bergman ball centered in `upperHalfPlaneSet` is open in `ℂ`. -/
theorem isOpen_bergmanBall {ρ : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    IsOpen (bergmanBall ρ z₀) := by
  rw [bergmanBall_eq_ball hz₀]
  exact Metric.isOpen_ball

/-- Every Bergman ball centered in `upperHalfPlaneSet` is measurable in `ℂ`. -/
theorem measurableSet_bergmanBall {ρ : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    MeasurableSet (bergmanBall ρ z₀) :=
  (isOpen_bergmanBall hz₀).measurableSet

end BergmanMetric

/-! ### Part 2: The $\delta$-Lattice and Whitney Intervals -/

section WhitneyLattice

/-- Repaired strict lower bound for the scaling exponent `γ` ensuring disjointness of `J'_j`. -/
noncomputable def gammaMin (δ : ℝ) : ℝ :=
  Real.log ((1 + δ ^ 2 / 20) / (1 - δ ^ 2 / 20)) / Real.log 2

/-- Unfolding lemma for `gammaMin`. -/
theorem gammaMin_def (δ : ℝ) :
    gammaMin δ = Real.log ((1 + δ ^ 2 / 20) / (1 - δ ^ 2 / 20)) / Real.log 2 :=
  rfl

/-- Repaired strict upper bound for the scaling exponent `γ` ensuring `J_j` cover `(0, ∞)`. -/
noncomputable def gammaMax (δ : ℝ) : ℝ :=
  Real.log ((1 + δ ^ 2 / 4) / (1 - δ ^ 2 / 4)) / Real.log 2

/-- Unfolding lemma for `gammaMax`. -/
theorem gammaMax_def (δ : ℝ) :
    gammaMax δ = Real.log ((1 + δ ^ 2 / 4) / (1 - δ ^ 2 / 4)) / Real.log 2 :=
  rfl

private lemma sq_lt_one_of_pos_lt_one {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    0 < δ ^ 2 ∧ δ ^ 2 < 1 :=
  ⟨sq_pos_of_pos hδ₀, by nlinarith⟩

/-- Positivity of `gammaMin δ` for `0 < δ < 1`. -/
theorem gammaMin_pos {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) : 0 < gammaMin δ := by
  obtain ⟨hd₂₀, hd₂₁⟩ := sq_lt_one_of_pos_lt_one hδ₀ hδ₁
  have hratio : 1 < (1 + δ ^ 2 / 20) / (1 - δ ^ 2 / 20) := by
    rw [one_lt_div (by linarith)]
    linarith
  exact div_pos (Real.log_pos hratio) (Real.log_pos one_lt_two)

/-- Strict ordering `gammaMin δ < gammaMax δ` for `0 < δ < 1`. -/
theorem gammaMin_lt_gammaMax {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) : gammaMin δ < gammaMax δ := by
  obtain ⟨hd₂₀, hd₂₁⟩ := sq_lt_one_of_pos_lt_one hδ₀ hδ₁
  rw [gammaMin_def, gammaMax_def, div_lt_div_iff_of_pos_right (Real.log_pos one_lt_two)]
  refine Real.log_lt_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Positivity of `gammaMax δ` for `0 < δ < 1`. -/
theorem gammaMax_pos {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) : 0 < gammaMax δ :=
  (gammaMin_pos hδ₀ hδ₁).trans (gammaMin_lt_gammaMax hδ₀ hδ₁)

/-- Quantitative ratio bound `gammaMax δ < 7 * gammaMin δ` for `0 < δ < 1`. -/
theorem gammaMax_lt_seven_mul_gammaMin {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    gammaMax δ < 7 * gammaMin δ := by
  obtain ⟨hd₂₀, hd₂₁⟩ := sq_lt_one_of_pos_lt_one hδ₀ hδ₁
  set a : ℝ := δ ^ 2 / 4
  set b : ℝ := δ ^ 2 / 20
  have ha₀ : 0 < a := by positivity
  have ha₁ : a < 1 / 4 := by dsimp [a]; linarith
  have hb₀ : 0 < b := by positivity
  have hb₁ : b < 1 / 20 := by dsimp [b]; linarith
  have hupper : Real.log ((1 + a) / (1 - a)) < 8 / 3 * a := by
    have ha_pos : 0 < (1 + a) / (1 - a) := div_pos (by linarith) (by linarith)
    have h1 := Real.log_le_sub_one_of_pos ha_pos
    have h2 : (1 + a) / (1 - a) - 1 = 2 * a / (1 - a) := by
      field_simp [show 1 - a ≠ 0 by linarith]; ring
    have h3 : 2 * a / (1 - a) < 8 / 3 * a := by rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  have hlower : 8 / 21 * a < Real.log ((1 + b) / (1 - b)) := by
    have hb_pos : 0 < (1 - b) / (1 + b) := div_pos (by linarith) (by linarith)
    have h1 := Real.log_le_sub_one_of_pos hb_pos
    have hinv : Real.log ((1 - b) / (1 + b)) = -Real.log ((1 + b) / (1 - b)) := by
      rw [← inv_div (1 + b) (1 - b), Real.log_inv]
    have h2 : (1 - b) / (1 + b) - 1 = -(2 * b / (1 + b)) := by
      field_simp [show 1 + b ≠ 0 by linarith]; ring
    have hba : a = 5 * b := by dsimp [a, b]; ring
    have h3 : 8 / 21 * a < 2 * b / (1 + b) := by
      rw [hba, lt_div_iff₀ (by linarith)]; nlinarith
    linarith
  rw [gammaMax_def, gammaMin_def, mul_div_assoc',
    div_lt_div_iff_of_pos_right (Real.log_pos one_lt_two)]
  change Real.log ((1 + a) / (1 - a)) < 7 * Real.log ((1 + b) / (1 - b))
  linarith

/-- Horizontal lattice coordinate `x_{l,j} = (δ^2 / 4) * l * 2^{γ j - 1}`. -/
noncomputable def whitneyX (δ γ : ℝ) (l j : ℤ) : ℝ :=
  (δ ^ 2 / 4) * (l : ℝ) * (2 : ℝ) ^ (γ * (j : ℝ) - 1)

/-- Unfolding lemma for `whitneyX`. -/
theorem whitneyX_def (δ γ : ℝ) (l j : ℤ) :
    whitneyX δ γ l j = (δ ^ 2 / 4) * (l : ℝ) * (2 : ℝ) ^ (γ * (j : ℝ) - 1) :=
  rfl

/-- Vertical lattice coordinate `y_j = 2^{γ j}`. -/
noncomputable def whitneyY (γ : ℝ) (j : ℤ) : ℝ :=
  (2 : ℝ) ^ (γ * (j : ℝ))

/-- Unfolding lemma for `whitneyY`. -/
theorem whitneyY_def (γ : ℝ) (j : ℤ) :
    whitneyY γ j = (2 : ℝ) ^ (γ * (j : ℝ)) :=
  rfl

/-- Positivity of `whitneyY γ j`. -/
theorem whitneyY_pos (γ : ℝ) (j : ℤ) : 0 < whitneyY γ j :=
  Real.rpow_pos_of_pos zero_lt_two _

/-- Multiplicative step identity `whitneyY γ (j + 1) = 2 ^ γ * whitneyY γ j`. -/
theorem whitneyY_add_one (γ : ℝ) (j : ℤ) :
    whitneyY γ (j + 1) = (2 : ℝ) ^ γ * whitneyY γ j := by
  rw [whitneyY_def, whitneyY_def, Int.cast_add, Int.cast_one, mul_add, mul_one, add_comm,
    Real.rpow_add zero_lt_two]

/-- Expression for `whitneyX δ γ l j` in terms of `whitneyY γ j`. -/
theorem whitneyX_eq_mul_whitneyY (δ γ : ℝ) (l j : ℤ) :
    whitneyX δ γ l j = (δ ^ 2 / 8) * (l : ℝ) * whitneyY γ j := by
  rw [whitneyX_def, whitneyY_def, Real.rpow_sub zero_lt_two, Real.rpow_one]
  ring

/-- The `(l, j)` point of the `δ`-lattice in the upper half-plane. -/
noncomputable def whitneyLattice (δ γ : ℝ) (l j : ℤ) : ℂ :=
  (whitneyX δ γ l j : ℂ) + (whitneyY γ j : ℂ) * I

/-- Unfolding lemma for `whitneyLattice`. -/
theorem whitneyLattice_def (δ γ : ℝ) (l j : ℤ) :
    whitneyLattice δ γ l j = (whitneyX δ γ l j : ℂ) + (whitneyY γ j : ℂ) * I :=
  rfl

/-- Real part of `whitneyLattice`. -/
@[simp, grind =]
theorem whitneyLattice_re (δ γ : ℝ) (l j : ℤ) :
    (whitneyLattice δ γ l j).re = whitneyX δ γ l j := by
  simp [whitneyLattice_def]

/-- Imaginary part of `whitneyLattice`. -/
@[simp, grind =]
theorem whitneyLattice_im (δ γ : ℝ) (l j : ℤ) :
    (whitneyLattice δ γ l j).im = whitneyY γ j := by
  simp [whitneyLattice_def]

/-- Every lattice point lies in `upperHalfPlaneSet`. -/
theorem whitneyLattice_mem_upperHalfPlaneSet (δ γ : ℝ) (l j : ℤ) :
    whitneyLattice δ γ l j ∈ upperHalfPlaneSet := by
  change 0 < (whitneyLattice δ γ l j).im
  rw [whitneyLattice_im]
  exact whitneyY_pos γ j

/-- The horizontal Whitney interval `I_{l,j}`. -/
def whitneyIntervalI (δ γ : ℝ) (l j : ℤ) : Set ℝ :=
  {x : ℝ | |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (x - whitneyX δ γ l j)| < δ ^ 2 / 4}

/-- Unfolding lemma for `whitneyIntervalI`. -/
theorem whitneyIntervalI_def (δ γ : ℝ) (l j : ℤ) :
    whitneyIntervalI δ γ l j =
      {x : ℝ | |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (x - whitneyX δ γ l j)| < δ ^ 2 / 4} :=
  rfl

/-- Membership characterization for `whitneyIntervalI`. -/
@[simp, grind =]
theorem mem_whitneyIntervalI_iff (δ γ : ℝ) (l j : ℤ) (x : ℝ) :
    x ∈ whitneyIntervalI δ γ l j ↔
      |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (x - whitneyX δ γ l j)| < δ ^ 2 / 4 :=
  Iff.rfl

/-- The shrunk horizontal Whitney interval `I'_{l,j}`. -/
def whitneyIntervalI' (δ γ : ℝ) (l j : ℤ) : Set ℝ :=
  {x : ℝ | |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (x - whitneyX δ γ l j)| < δ ^ 2 / 20}

/-- Unfolding lemma for `whitneyIntervalI'`. -/
theorem whitneyIntervalI'_def (δ γ : ℝ) (l j : ℤ) :
    whitneyIntervalI' δ γ l j =
      {x : ℝ | |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (x - whitneyX δ γ l j)| < δ ^ 2 / 20} :=
  rfl

/-- Membership characterization for `whitneyIntervalI'`. -/
@[simp, grind =]
theorem mem_whitneyIntervalI'_iff (δ γ : ℝ) (l j : ℤ) (x : ℝ) :
    x ∈ whitneyIntervalI' δ γ l j ↔
      |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (x - whitneyX δ γ l j)| < δ ^ 2 / 20 :=
  Iff.rfl

/-- The vertical Whitney interval `J_j ⊆ (0, ∞)`. -/
def whitneyIntervalJ (δ γ : ℝ) (j : ℤ) : Set ℝ :=
  {y : ℝ | y ∈ Set.Ioi 0 ∧ |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (y - whitneyY γ j)| < δ ^ 2 / 4}

/-- Unfolding lemma for `whitneyIntervalJ`. -/
theorem whitneyIntervalJ_def (δ γ : ℝ) (j : ℤ) :
    whitneyIntervalJ δ γ j =
      {y : ℝ | y ∈ Set.Ioi 0 ∧ |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (y - whitneyY γ j)| < δ ^ 2 / 4} :=
  rfl

/-- Membership characterization for `whitneyIntervalJ`. -/
@[simp, grind =]
theorem mem_whitneyIntervalJ_iff (δ γ : ℝ) (j : ℤ) (y : ℝ) :
    y ∈ whitneyIntervalJ δ γ j ↔
      y ∈ Set.Ioi 0 ∧ |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (y - whitneyY γ j)| < δ ^ 2 / 4 :=
  Iff.rfl

/-- The shrunk vertical Whitney interval `J'_j ⊆ (0, ∞)`. -/
def whitneyIntervalJ' (δ γ : ℝ) (j : ℤ) : Set ℝ :=
  {y : ℝ | y ∈ Set.Ioi 0 ∧ |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (y - whitneyY γ j)| < δ ^ 2 / 20}

/-- Unfolding lemma for `whitneyIntervalJ'`. -/
theorem whitneyIntervalJ'_def (δ γ : ℝ) (j : ℤ) :
    whitneyIntervalJ' δ γ j =
      {y : ℝ | y ∈ Set.Ioi 0 ∧ |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (y - whitneyY γ j)| < δ ^ 2 / 20} :=
  rfl

/-- Membership characterization for `whitneyIntervalJ'`. -/
@[simp, grind =]
theorem mem_whitneyIntervalJ'_iff (δ γ : ℝ) (j : ℤ) (y : ℝ) :
    y ∈ whitneyIntervalJ' δ γ j ↔
      y ∈ Set.Ioi 0 ∧ |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (y - whitneyY γ j)| < δ ^ 2 / 20 :=
  Iff.rfl

private lemma abs_rpow_neg_mul_lt_iff {γ : ℝ} {j : ℤ} {c r x : ℝ} :
    |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (x - c)| < r ↔
      c - r * whitneyY γ j < x ∧ x < c + r * whitneyY γ j := by
  have hy : 0 < whitneyY γ j := whitneyY_pos γ j
  have hinv : (2 : ℝ) ^ (-(γ * (j : ℝ))) = (whitneyY γ j)⁻¹ := by
    rw [whitneyY_def, Real.rpow_neg zero_le_two]
  rw [hinv, abs_mul, abs_of_pos (inv_pos.mpr hy), inv_mul_lt_iff₀ hy, abs_sub_lt_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Open-interval characterization of `whitneyIntervalI`. -/
theorem whitneyIntervalI_eq_Ioo (δ γ : ℝ) (l j : ℤ) :
    whitneyIntervalI δ γ l j =
      Set.Ioo (whitneyX δ γ l j - (δ ^ 2 / 4) * whitneyY γ j)
        (whitneyX δ γ l j + (δ ^ 2 / 4) * whitneyY γ j) := by
  ext x
  exact abs_rpow_neg_mul_lt_iff

/-- Open-interval characterization of `whitneyIntervalI'`. -/
theorem whitneyIntervalI'_eq_Ioo (δ γ : ℝ) (l j : ℤ) :
    whitneyIntervalI' δ γ l j =
      Set.Ioo (whitneyX δ γ l j - (δ ^ 2 / 20) * whitneyY γ j)
        (whitneyX δ γ l j + (δ ^ 2 / 20) * whitneyY γ j) := by
  ext x
  exact abs_rpow_neg_mul_lt_iff

private lemma vertical_interval_eq_Ioo {γ r : ℝ} (hr : r ≤ 1) (j : ℤ) :
    {y : ℝ | y ∈ Set.Ioi 0 ∧ |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (y - whitneyY γ j)| < r} =
      Set.Ioo ((1 - r) * whitneyY γ j) ((1 + r) * whitneyY γ j) := by
  ext y
  rw [Set.mem_ofPred_eq, abs_rpow_neg_mul_lt_iff, Set.mem_Ioo, Set.mem_Ioi]
  have hy : 0 < whitneyY γ j := whitneyY_pos γ j
  rw [show whitneyY γ j - r * whitneyY γ j = (1 - r) * whitneyY γ j by ring,
    show whitneyY γ j + r * whitneyY γ j = (1 + r) * whitneyY γ j by ring]
  have hnonneg : 0 ≤ (1 - r) * whitneyY γ j := mul_nonneg (by linarith) hy.le
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hnonneg.trans_lt h.1, h⟩⟩

/-- Open-interval characterization of `whitneyIntervalJ` when `δ ^ 2 ≤ 4`. -/
theorem whitneyIntervalJ_eq_Ioo {δ γ : ℝ} (hδ : δ ^ 2 ≤ 4) (j : ℤ) :
    whitneyIntervalJ δ γ j =
      Set.Ioo ((1 - δ ^ 2 / 4) * whitneyY γ j) ((1 + δ ^ 2 / 4) * whitneyY γ j) :=
  vertical_interval_eq_Ioo (by linarith) j

/-- Open-interval characterization of `whitneyIntervalJ'` when `δ ^ 2 ≤ 20`. -/
theorem whitneyIntervalJ'_eq_Ioo {δ γ : ℝ} (hδ : δ ^ 2 ≤ 20) (j : ℤ) :
    whitneyIntervalJ' δ γ j =
      Set.Ioo ((1 - δ ^ 2 / 20) * whitneyY γ j) ((1 + δ ^ 2 / 20) * whitneyY γ j) :=
  vertical_interval_eq_Ioo (by linarith) j

/-- Inclusion `I'_{l,j} ⊆ I_{l,j}`. -/
theorem whitneyIntervalI'_subset_whitneyIntervalI (δ γ : ℝ) (l j : ℤ) :
    whitneyIntervalI' δ γ l j ⊆ whitneyIntervalI δ γ l j := fun _ hx ↦ by
  rw [mem_whitneyIntervalI'_iff] at hx
  rw [mem_whitneyIntervalI_iff]
  linarith [sq_nonneg δ]

/-- Inclusion `J'_j ⊆ J_j`. -/
theorem whitneyIntervalJ'_subset_whitneyIntervalJ (δ γ : ℝ) (j : ℤ) :
    whitneyIntervalJ' δ γ j ⊆ whitneyIntervalJ δ γ j := fun _ hy ↦ by
  rw [mem_whitneyIntervalJ'_iff] at hy
  rw [mem_whitneyIntervalJ_iff]
  exact ⟨hy.1, by linarith [hy.2, sq_nonneg δ]⟩

/-- Every `whitneyIntervalJ` lies in `(0, ∞)`. -/
theorem whitneyIntervalJ_subset_Ioi (δ γ : ℝ) (j : ℤ) :
    whitneyIntervalJ δ γ j ⊆ Set.Ioi 0 :=
  fun _ hy ↦ hy.1

/-- Every `whitneyIntervalJ'` lies in `(0, ∞)`. -/
theorem whitneyIntervalJ'_subset_Ioi (δ γ : ℝ) (j : ℤ) :
    whitneyIntervalJ' δ γ j ⊆ Set.Ioi 0 :=
  fun _ hy ↦ hy.1

/-- Openness of `whitneyIntervalI`. -/
theorem isOpen_whitneyIntervalI (δ γ : ℝ) (l j : ℤ) :
    IsOpen (whitneyIntervalI δ γ l j) := by
  rw [whitneyIntervalI_eq_Ioo]; exact isOpen_Ioo

/-- Openness of `whitneyIntervalI'`. -/
theorem isOpen_whitneyIntervalI' (δ γ : ℝ) (l j : ℤ) :
    IsOpen (whitneyIntervalI' δ γ l j) := by
  rw [whitneyIntervalI'_eq_Ioo]; exact isOpen_Ioo

private lemma isOpen_vertical_interval (γ r : ℝ) (j : ℤ) :
    IsOpen {y : ℝ | y ∈ Set.Ioi 0 ∧ |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (y - whitneyY γ j)| < r} := by
  have h : {y : ℝ | y ∈ Set.Ioi 0 ∧ |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (y - whitneyY γ j)| < r} =
      Set.Ioi 0 ∩ Set.Ioo (whitneyY γ j - r * whitneyY γ j)
        (whitneyY γ j + r * whitneyY γ j) := by
    ext y
    rw [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo, abs_rpow_neg_mul_lt_iff]
  rw [h]; exact isOpen_Ioi.inter isOpen_Ioo

/-- Openness of `whitneyIntervalJ`. -/
theorem isOpen_whitneyIntervalJ (δ γ : ℝ) (j : ℤ) :
    IsOpen (whitneyIntervalJ δ γ j) :=
  isOpen_vertical_interval γ (δ ^ 2 / 4) j

/-- Openness of `whitneyIntervalJ'`. -/
theorem isOpen_whitneyIntervalJ' (δ γ : ℝ) (j : ℤ) :
    IsOpen (whitneyIntervalJ' δ γ j) :=
  isOpen_vertical_interval γ (δ ^ 2 / 20) j

/-- Measurability of `whitneyIntervalI`. -/
theorem measurableSet_whitneyIntervalI (δ γ : ℝ) (l j : ℤ) :
    MeasurableSet (whitneyIntervalI δ γ l j) :=
  (isOpen_whitneyIntervalI δ γ l j).measurableSet

/-- Measurability of `whitneyIntervalI'`. -/
theorem measurableSet_whitneyIntervalI' (δ γ : ℝ) (l j : ℤ) :
    MeasurableSet (whitneyIntervalI' δ γ l j) :=
  (isOpen_whitneyIntervalI' δ γ l j).measurableSet

/-- Measurability of `whitneyIntervalJ`. -/
theorem measurableSet_whitneyIntervalJ (δ γ : ℝ) (j : ℤ) :
    MeasurableSet (whitneyIntervalJ δ γ j) :=
  (isOpen_whitneyIntervalJ δ γ j).measurableSet

/-- Measurability of `whitneyIntervalJ'`. -/
theorem measurableSet_whitneyIntervalJ' (δ γ : ℝ) (j : ℤ) :
    MeasurableSet (whitneyIntervalJ' δ γ j) :=
  (isOpen_whitneyIntervalJ' δ γ j).measurableSet

/-- Lower endpoint inequality `(1 - δ ^ 2 / 20) * whitneyY γ j < y` for `y ∈ J'_j`. -/
theorem one_sub_sq_div_20_mul_whitneyY_lt_of_mem_whitneyIntervalJ' {δ γ : ℝ} (hδ : δ ^ 2 ≤ 20)
    {j : ℤ} {y : ℝ} (hy : y ∈ whitneyIntervalJ' δ γ j) :
    (1 - δ ^ 2 / 20) * whitneyY γ j < y := by
  rw [whitneyIntervalJ'_eq_Ioo hδ j] at hy
  exact hy.1

/-- Upper endpoint inequality `y < (1 + δ ^ 2 / 20) * whitneyY γ j` for `y ∈ J'_j`. -/
theorem lt_one_add_sq_div_20_mul_whitneyY_of_mem_whitneyIntervalJ' {δ γ : ℝ} (hδ : δ ^ 2 ≤ 20)
    {j : ℤ} {y : ℝ} (hy : y ∈ whitneyIntervalJ' δ γ j) :
    y < (1 + δ ^ 2 / 20) * whitneyY γ j := by
  rw [whitneyIntervalJ'_eq_Ioo hδ j] at hy
  exact hy.2

end WhitneyLattice

/-! ### Part 3: Source Erratum Counterexample for Line 598 & `lem:intervals` (iii) -/

section SourceErratum

private lemma one_mem_whitneyIntervalJ'_zero_half (γ : ℝ) :
    (1 : ℝ) ∈ whitneyIntervalJ' (1 / 2) γ 0 := by
  simp only [mem_whitneyIntervalJ'_iff, Set.mem_Ioi, zero_lt_one, true_and, whitneyY_def,
    Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero, sub_self, abs_zero]
  norm_num

private lemma one_mem_whitneyIntervalJ'_one_counterexample :
    (1 : ℝ) ∈ whitneyIntervalJ' (1 / 2)
      (Real.log ((1 + (1 / 2 : ℝ) ^ 2 / 20) / (1 - (1 / 2 : ℝ) ^ 2 / 20)) /
        (2 * Real.log 2)) 1 := by
  set r : ℝ := Real.log (81 / 79) / (2 * Real.log 2)
  have hrat : (1 + (1 / 2 : ℝ) ^ 2 / 20) / (1 - (1 / 2 : ℝ) ^ 2 / 20) = 81 / 79 := by norm_num
  rw [show Real.log ((1 + (1 / 2 : ℝ) ^ 2 / 20) / (1 - (1 / 2 : ℝ) ^ 2 / 20)) /
      (2 * Real.log 2) = r from by rw [hrat]]
  have h2r : (2 : ℝ) ^ r = Real.sqrt (81 / 79) := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    have harg : Real.log 2 * r = Real.log (Real.sqrt (81 / 79)) := by
      dsimp [r]
      rw [Real.log_sqrt (by norm_num)]
      field_simp [(Real.log_pos one_lt_two).ne']
    rw [harg, Real.exp_log (Real.sqrt_pos.mpr (by norm_num))]
  have h2neg : (2 : ℝ) ^ (-r) = Real.sqrt (79 / 81) := by
    rw [Real.rpow_neg zero_le_two, h2r, ← Real.sqrt_inv, inv_div]
  rw [mem_whitneyIntervalJ'_iff, whitneyY_def, Int.cast_one, mul_one, h2r, h2neg]
  refine ⟨zero_lt_one, ?_⟩
  have hmul : Real.sqrt (79 / 81) * (1 - Real.sqrt (81 / 79)) = Real.sqrt (79 / 81) - 1 := by
    rw [mul_sub, mul_one, ← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [hmul, abs_sub_lt_iff]
  have hsq1 : Real.sqrt (79 / 81) < 1 := (Real.sqrt_lt' one_pos).mpr (by norm_num)
  have hsq2 : (79 : ℝ) / 80 < Real.sqrt (79 / 81) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

/-- Refutation of the compiled line 598 parameter constraint and `lem:intervals` (iii):
at `δ = 1 / 2` and `γ = log ((1 + δ^2 / 20) / (1 - δ^2 / 20)) / (2 * log 2)`, the paper's
two-sided inequality (with `4 * log 2` in both denominators) holds strictly, yet `1 ∈ J'_0 ∩ J'_1`,
so the intervals `J'_j` are not pairwise disjoint. -/
theorem exists_counterexample_whitneyIntervalJ'_not_pairwise_disjoint :
    ∃ δ γ : ℝ, 0 < δ ∧ δ < 1 ∧
      Real.log ((1 + δ ^ 2 / 20) / (1 - δ ^ 2 / 20)) / (4 * Real.log 2) < γ ∧
      γ < Real.log ((1 + δ ^ 2 / 4) / (1 - δ ^ 2 / 4)) / (4 * Real.log 2) ∧
      (1 : ℝ) ∈ whitneyIntervalJ' δ γ 0 ∩ whitneyIntervalJ' δ γ 1 ∧
      ¬ Pairwise (Disjoint on fun j : ℤ ↦ whitneyIntervalJ' δ γ j) := by
  set γ₀ : ℝ := Real.log ((1 + (1 / 2 : ℝ) ^ 2 / 20) / (1 - (1 / 2 : ℝ) ^ 2 / 20)) /
    (2 * Real.log 2)
  refine ⟨1 / 2, γ₀, by norm_num, by norm_num, ?_, ?_,
    ⟨one_mem_whitneyIntervalJ'_zero_half γ₀, one_mem_whitneyIntervalJ'_one_counterexample⟩, ?_⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hnum : 0 < Real.log ((1 + (1 / 2 : ℝ) ^ 2 / 20) / (1 - (1 / 2 : ℝ) ^ 2 / 20)) :=
      Real.log_pos (by norm_num)
    exact div_lt_div_of_pos_left hnum (by positivity) (by linarith)
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hrat1 : (1 + (1 / 2 : ℝ) ^ 2 / 20) / (1 - (1 / 2 : ℝ) ^ 2 / 20) = 81 / 79 := by norm_num
    have hrat2 : (1 + (1 / 2 : ℝ) ^ 2 / 4) / (1 - (1 / 2 : ℝ) ^ 2 / 4) = 17 / 15 := by norm_num
    dsimp [γ₀]
    rw [hrat1, hrat2, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpow : 2 * Real.log (81 / 79) < Real.log (17 / 15) := by
      rw [← Real.log_rpow (by norm_num), Real.rpow_two]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    nlinarith
  · intro hpair
    exact Set.disjoint_left.mp (hpair (by decide : (0 : ℤ) ≠ 1))
      (one_mem_whitneyIntervalJ'_zero_half γ₀) one_mem_whitneyIntervalJ'_one_counterexample

end SourceErratum

/-! ### Part 4: Repaired `lem:intervals` (Covering, Disjointness, and Finite Overlap) -/

section WhitneyIntervals

private lemma int_finite_and_ncard_le_of_Ioo {S : Set ℤ} {L R : ℝ} {N : ℕ}
    (hsub : ∀ k ∈ S, L < (k : ℝ) ∧ (k : ℝ) < R) (hwidth : R - L ≤ (N : ℝ)) :
    S.Finite ∧ S.ncard ≤ N := by
  let box : Finset ℤ := Finset.Icc (⌊L⌋ + 1) (⌊L⌋ + (N : ℤ))
  have hS_sub : S ⊆ (box : Set ℤ) := by
    intro k hk
    obtain ⟨hLk, hkR⟩ := hsub k hk
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨by have := Int.floor_lt.mpr hLk; omega, ?_⟩
    have hfloor : L < (⌊L⌋ : ℝ) + 1 := Int.lt_floor_add_one L
    have hk_lt : (k : ℝ) < ((⌊L⌋ + (N : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have := Int.cast_lt.mp hk_lt
    omega
  have hcard : box.card = N := by
    dsimp [box]; rw [Int.card_Icc]; omega
  refine ⟨box.finite_toSet.subset hS_sub, ?_⟩
  exact (Set.ncard_le_ncard hS_sub box.finite_toSet).trans_eq
    ((Set.ncard_coe_finset box).trans hcard)

private lemma mem_whitneyIntervalI_iff_int_bounds {δ γ : ℝ} (hδ₀ : 0 < δ) (l j : ℤ) (x : ℝ) :
    x ∈ whitneyIntervalI δ γ l j ↔
      2 * x / ((δ ^ 2 / 4) * whitneyY γ j) - 2 < (l : ℝ) ∧
        (l : ℝ) < 2 * x / ((δ ^ 2 / 4) * whitneyY γ j) + 2 := by
  rw [whitneyIntervalI_eq_Ioo, Set.mem_Ioo, whitneyX_eq_mul_whitneyY]
  have hy : 0 < whitneyY γ j := whitneyY_pos γ j
  have hden : 0 < (δ ^ 2 / 4) * whitneyY γ j := by positivity
  have h1 : (δ ^ 2 / 8) * (l : ℝ) * whitneyY γ j - (δ ^ 2 / 4) * whitneyY γ j =
      ((l : ℝ) - 2) * ((δ ^ 2 / 4) * whitneyY γ j) / 2 := by ring
  have h2 : (δ ^ 2 / 8) * (l : ℝ) * whitneyY γ j + (δ ^ 2 / 4) * whitneyY γ j =
      ((l : ℝ) + 2) * ((δ ^ 2 / 4) * whitneyY γ j) / 2 := by ring
  rw [h1, h2, div_lt_iff₀ zero_lt_two, lt_div_iff₀ zero_lt_two,
    ← div_lt_iff₀ hden, ← lt_div_iff₀ hden, mul_comm x 2]
  exact ⟨fun ⟨hl, hu⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hl, hu⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma mem_whitneyIntervalJ_iff_int_bounds {δ γ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ : 0 < γ) (j : ℤ) {y : ℝ} (hy : 0 < y) :
    y ∈ whitneyIntervalJ δ γ j ↔
      (Real.log y - Real.log (1 + δ ^ 2 / 4)) / (γ * Real.log 2) < (j : ℝ) ∧
        (j : ℝ) < (Real.log y - Real.log (1 - δ ^ 2 / 4)) / (γ * Real.log 2) := by
  obtain ⟨_, hd₂₁⟩ := sq_lt_one_of_pos_lt_one hδ₀ hδ₁
  rw [whitneyIntervalJ_eq_Ioo (by linarith) j, Set.mem_Ioo, whitneyY_def]
  have hγlog : 0 < γ * Real.log 2 := mul_pos hγ (Real.log_pos one_lt_two)
  have ha_sub : 0 < 1 - δ ^ 2 / 4 := by linarith
  have ha_add : 0 < 1 + δ ^ 2 / 4 := by positivity
  rw [Real.rpow_def_of_pos zero_lt_two]
  have hleft : (1 - δ ^ 2 / 4) * Real.exp (Real.log 2 * (γ * (j : ℝ))) < y ↔
      (j : ℝ) < (Real.log y - Real.log (1 - δ ^ 2 / 4)) / (γ * Real.log 2) := by
    nth_rw 1 [← Real.exp_log ha_sub]
    rw [← Real.exp_add, ← Real.lt_log_iff_exp_lt hy, lt_div_iff₀ hγlog]
    constructor <;> intro h <;> linarith
  have hright : y < (1 + δ ^ 2 / 4) * Real.exp (Real.log 2 * (γ * (j : ℝ))) ↔
      (Real.log y - Real.log (1 + δ ^ 2 / 4)) / (γ * Real.log 2) < (j : ℝ) := by
    nth_rw 1 [← Real.exp_log ha_add]
    rw [← Real.exp_add, ← Real.log_lt_iff_lt_exp hy, div_lt_iff₀ hγlog]
    constructor <;> intro h <;> linarith
  rw [hleft, hright, and_comm]

private lemma log_J_interval_width_eq {δ γ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ : 0 < γ) (y : ℝ) :
    (Real.log y - Real.log (1 - δ ^ 2 / 4)) / (γ * Real.log 2) -
      (Real.log y - Real.log (1 + δ ^ 2 / 4)) / (γ * Real.log 2) = gammaMax δ / γ := by
  obtain ⟨_, hd₂₁⟩ := sq_lt_one_of_pos_lt_one hδ₀ hδ₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [gammaMax_def, ← sub_div, sub_sub_sub_cancel_left, ← Real.log_div (by linarith) (by linarith)]
  field_simp [hγ.ne', hlog2.ne']

/-- Part (i) of `lem:intervals` (vertical covering): `(0, ∞) = ⋃ j, J_j`. -/
theorem iUnion_whitneyIntervalJ {δ γ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ_pos : 0 < γ) (hγ_max : γ < gammaMax δ) :
    (⋃ j : ℤ, whitneyIntervalJ δ γ j) = Set.Ioi 0 := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun j ↦ whitneyIntervalJ_subset_Ioi δ γ j) ?_
  intro y hy
  rw [Set.mem_iUnion]
  set L : ℝ := (Real.log y - Real.log (1 + δ ^ 2 / 4)) / (γ * Real.log 2)
  set R : ℝ := (Real.log y - Real.log (1 - δ ^ 2 / 4)) / (γ * Real.log 2)
  have hwidth : 1 < R - L :=
    (log_J_interval_width_eq hδ₀ hδ₁ hγ_pos y).symm ▸ (one_lt_div hγ_pos).mpr hγ_max
  refine ⟨⌊L⌋ + 1, (mem_whitneyIntervalJ_iff_int_bounds hδ₀ hδ₁ hγ_pos _ hy).mpr
    ⟨by push_cast; exact Int.lt_floor_add_one L, by have := Int.floor_le L; push_cast; linarith⟩⟩

/-- Part (i) of `lem:intervals` (horizontal covering): `ℝ = ⋃ l, I_{l,j}` for fixed `j`. -/
theorem iUnion_whitneyIntervalI {δ : ℝ} (hδ₀ : 0 < δ) (γ : ℝ) (j : ℤ) :
    (⋃ l : ℤ, whitneyIntervalI δ γ l j) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  rw [Set.mem_iUnion]
  have hy : 0 < whitneyY γ j := whitneyY_pos γ j
  set u : ℝ := 2 * x / ((δ ^ 2 / 4) * whitneyY γ j)
  refine ⟨⌊u⌋, (mem_whitneyIntervalI_iff_int_bounds hδ₀ ⌊u⌋ j x).mpr
    ⟨by linarith [Int.lt_floor_add_one u], by linarith [Int.floor_le u]⟩⟩

private lemma disjoint_whitneyIntervalI'_of_lt {δ γ : ℝ} {j l₁ l₂ : ℤ} (hlt : l₁ < l₂) :
    Disjoint (whitneyIntervalI' δ γ l₁ j) (whitneyIntervalI' δ γ l₂ j) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [whitneyIntervalI'_eq_Ioo, Set.mem_Ioo, whitneyX_eq_mul_whitneyY] at hx₁ hx₂
  have hy : 0 < whitneyY γ j := whitneyY_pos γ j
  have hl : (l₁ : ℝ) + 1 ≤ (l₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
  have hmul : (δ ^ 2 / 8) * ((l₁ : ℝ) + 1) * whitneyY γ j ≤
      (δ ^ 2 / 8) * (l₂ : ℝ) * whitneyY γ j := by
    nlinarith [sq_nonneg δ]
  have hpos : 0 ≤ (δ ^ 2 / 40) * whitneyY γ j := by positivity
  linarith [hx₁.2, hx₂.1]

/-- Part (ii) of `lem:intervals`: for fixed `j`, the shrunk intervals `I'_{l,j}` are pairwise
disjoint. -/
theorem pairwise_disjoint_whitneyIntervalI' (δ γ : ℝ) (j : ℤ) :
    Pairwise (Disjoint on fun l : ℤ ↦ whitneyIntervalI' δ γ l j) := by
  intro l₁ l₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact disjoint_whitneyIntervalI'_of_lt hlt
  · exact (disjoint_whitneyIntervalI'_of_lt hlt).symm

/-- Part (iii) of `lem:intervals`: under the repaired constraint `gammaMin δ < γ`, the shrunk
intervals `J'_j` are pairwise disjoint. -/
theorem pairwise_disjoint_whitneyIntervalJ' {δ γ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ_min : gammaMin δ < γ) :
    Pairwise (Disjoint on fun j : ℤ ↦ whitneyIntervalJ' δ γ j) := by
  obtain ⟨_, hd₂₁⟩ := sq_lt_one_of_pos_lt_one hδ₀ hδ₁
  have hδsq : δ ^ 2 ≤ 20 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hstep : (1 + δ ^ 2 / 20) / (1 - δ ^ 2 / 20) < (2 : ℝ) ^ γ := by
    rw [Real.rpow_def_of_pos zero_lt_two,
      ← Real.log_lt_iff_lt_exp (div_pos (by linarith) (by linarith))]
    rw [gammaMin_def, div_lt_iff₀ hlog2] at hγ_min; linarith
  have hsep : ∀ j : ℤ,
      (1 + δ ^ 2 / 20) * whitneyY γ j < (1 - δ ^ 2 / 20) * whitneyY γ (j + 1) := by
    intro j
    rw [whitneyY_add_one, ← mul_assoc, mul_comm (1 - δ ^ 2 / 20 : ℝ) ((2 : ℝ) ^ γ)]
    refine mul_lt_mul_of_pos_right ?_ (whitneyY_pos γ j)
    rw [div_lt_iff₀ (by linarith)] at hstep
    linarith
  have hmono : StrictMono (fun j : ℤ ↦ (1 - δ ^ 2 / 20) * whitneyY γ j) :=
    strictMono_int_of_lt_succ fun j ↦
      (mul_lt_mul_of_pos_right (by linarith [sq_pos_of_pos hδ₀]) (whitneyY_pos γ j)).trans (hsep j)
  have hdisj_lt : ∀ {j₁ j₂ : ℤ}, j₁ < j₂ →
      Disjoint (whitneyIntervalJ' δ γ j₁) (whitneyIntervalJ' δ γ j₂) := by
    intro j₁ j₂ hlt
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rw [whitneyIntervalJ'_eq_Ioo hδsq] at hy₁ hy₂
    have hbound := (hsep j₁).trans_le (hmono.monotone (Int.add_one_le_iff.mpr hlt))
    linarith [hy₁.2, hy₂.1]
  intro j₁ j₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hdisj_lt hlt
  · exact (hdisj_lt hlt).symm

/-- Part (iv) of `lem:intervals`: for fixed `j`, any `x ∈ ℝ` belongs to at most four intervals
`I_{l,j}`. -/
theorem finite_and_ncard_whitneyIntervalI_le {δ γ : ℝ} (hδ₀ : 0 < δ) (j : ℤ) (x : ℝ) :
    {l : ℤ | x ∈ whitneyIntervalI δ γ l j}.Finite ∧
      {l : ℤ | x ∈ whitneyIntervalI δ γ l j}.ncard ≤ 4 := by
  set u : ℝ := 2 * x / ((δ ^ 2 / 4) * whitneyY γ j)
  exact int_finite_and_ncard_le_of_Ioo (L := u - 2) (R := u + 2) (N := 4)
    (fun l hl ↦ (mem_whitneyIntervalI_iff_int_bounds hδ₀ l j x).mp hl) (by norm_num)

/-- `Finset` cardinality corollary of `finite_and_ncard_whitneyIntervalI_le`. -/
theorem toFinset_card_whitneyIntervalI_le {δ γ : ℝ} (hδ₀ : 0 < δ) (j : ℤ) (x : ℝ)
    (hfin : {l : ℤ | x ∈ whitneyIntervalI δ γ l j}.Finite :=
      (finite_and_ncard_whitneyIntervalI_le hδ₀ j x).1) :
    hfin.toFinset.card ≤ 4 := by
  rw [← Set.ncard_eq_toFinset_card _ hfin]
  exact (finite_and_ncard_whitneyIntervalI_le hδ₀ j x).2

/-- Part (v) of `lem:intervals` (quantitative uniform bound): under `0 < δ < 1` and
`gammaMin δ < γ`, any `y ∈ (0, ∞)` belongs to at most `7` intervals `J_j`. -/
theorem finite_and_ncard_whitneyIntervalJ_le {δ γ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ_min : gammaMin δ < γ) {y : ℝ} (hy : y ∈ Set.Ioi 0) :
    {j : ℤ | y ∈ whitneyIntervalJ δ γ j}.Finite ∧
      {j : ℤ | y ∈ whitneyIntervalJ δ γ j}.ncard ≤ 7 := by
  have hγ_pos : 0 < γ := (gammaMin_pos hδ₀ hδ₁).trans hγ_min
  set L : ℝ := (Real.log y - Real.log (1 + δ ^ 2 / 4)) / (γ * Real.log 2)
  set R : ℝ := (Real.log y - Real.log (1 - δ ^ 2 / 4)) / (γ * Real.log 2)
  have hwidth : R - L ≤ (7 : ℕ) := by
    have hratio : gammaMax δ / γ < 7 := (div_lt_iff₀ hγ_pos).mpr
      ((gammaMax_lt_seven_mul_gammaMin hδ₀ hδ₁).trans
        (mul_lt_mul_of_pos_left hγ_min (by norm_num)))
    push_cast
    exact (log_J_interval_width_eq hδ₀ hδ₁ hγ_pos y).symm ▸ hratio.le
  exact int_finite_and_ncard_le_of_Ioo
    (fun j hj ↦ (mem_whitneyIntervalJ_iff_int_bounds hδ₀ hδ₁ hγ_pos j hy).mp hj) hwidth

/-- `Finset` cardinality corollary of `finite_and_ncard_whitneyIntervalJ_le`. -/
theorem toFinset_card_whitneyIntervalJ_le {δ γ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ_min : gammaMin δ < γ) {y : ℝ} (hy : y ∈ Set.Ioi 0)
    (hfin : {j : ℤ | y ∈ whitneyIntervalJ δ γ j}.Finite :=
      (finite_and_ncard_whitneyIntervalJ_le hδ₀ hδ₁ hγ_min hy).1) :
    hfin.toFinset.card ≤ 7 := by
  rw [← Set.ncard_eq_toFinset_card _ hfin]
  exact (finite_and_ncard_whitneyIntervalJ_le hδ₀ hδ₁ hγ_min hy).2

/-- Existential uniform overlap form of `lem:intervals` (v). -/
theorem exists_uniform_bound_whitneyIntervalJ {δ γ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ_min : gammaMin δ < γ) :
    ∃ N : ℕ, ∀ y ∈ Set.Ioi 0,
      {j : ℤ | y ∈ whitneyIntervalJ δ γ j}.Finite ∧
        {j : ℤ | y ∈ whitneyIntervalJ δ γ j}.ncard ≤ N :=
  ⟨7, fun _ hy ↦ finite_and_ncard_whitneyIntervalJ_le hδ₀ hδ₁ hγ_min hy⟩

/-- Scaled finite-overlap bound for `{j : ℤ | y ∈ (c * ·) '' whitneyIntervalJ δ γ j}` (`c > 0`),
needed when shifting `J_j` by a fixed factor such as `1 - δ ^ 2 / 20`. -/
theorem finite_and_ncard_scaled_whitneyIntervalJ_le {δ γ c : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ_min : gammaMin δ < γ) (hc : 0 < c) {y : ℝ} (hy : y ∈ Set.Ioi 0) :
    {j : ℤ | y ∈ (c * ·) '' whitneyIntervalJ δ γ j}.Finite ∧
      {j : ℤ | y ∈ (c * ·) '' whitneyIntervalJ δ γ j}.ncard ≤ 7 := by
  have heq : {j : ℤ | y ∈ (c * ·) '' whitneyIntervalJ δ γ j} =
      {j : ℤ | c⁻¹ * y ∈ whitneyIntervalJ δ γ j} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨v, hv, hcv⟩ ↦ by rwa [show c⁻¹ * y = v by rw [← hcv, inv_mul_cancel_left₀ hc.ne']],
      fun h ↦ ⟨c⁻¹ * y, h, mul_inv_cancel_left₀ hc.ne' y⟩⟩
  rw [heq]
  exact finite_and_ncard_whitneyIntervalJ_le hδ₀ hδ₁ hγ_min (mul_pos (inv_pos.mpr hc) hy)

/-- Scaled pairwise disjointness of `(c * ·) '' whitneyIntervalJ' δ γ j` for any `c > 0`. -/
theorem pairwise_disjoint_scaled_whitneyIntervalJ' {δ γ c : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ_min : gammaMin δ < γ) (hc : 0 < c) :
    Pairwise (Disjoint on fun j : ℤ ↦ (c * ·) '' whitneyIntervalJ' δ γ j) :=
  fun _ _ hne ↦ Set.disjoint_image_of_injective (mul_right_injective₀ hc.ne')
    (pairwise_disjoint_whitneyIntervalJ' hδ₀ hδ₁ hγ_min hne)

end WhitneyIntervals

/-! ### Part 5: Bergman Ball / Whitney Box Inclusions (ll. 635–636) -/

section BallBoxInclusions

/-- Whitney box inclusion into the Bergman ball: `I_{l,j} + i J_j ⊆ B_{δ^2}(z_{l,j})`. -/
theorem whitneyBox_subset_bergmanBall {δ γ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (l j : ℤ) :
    {z : ℂ | z.re ∈ whitneyIntervalI δ γ l j ∧ z.im ∈ whitneyIntervalJ δ γ j} ⊆
      bergmanBall (δ ^ 2) (whitneyLattice δ γ l j) := by
  intro z ⟨hx, hy⟩
  rw [whitneyIntervalI_eq_Ioo, Set.mem_Ioo] at hx
  obtain ⟨_, hd₂₁⟩ := sq_lt_one_of_pos_lt_one hδ₀ hδ₁
  have hy_pos : 0 < z.im := hy.1
  rw [whitneyIntervalJ_eq_Ioo (by linarith) j, Set.mem_Ioo] at hy
  set y₀ : ℝ := whitneyY γ j
  have hy₀ : 0 < y₀ := whitneyY_pos γ j
  have hre : |z.re - (whitneyLattice δ γ l j).re| < (δ ^ 2 / 4) * y₀ := by
    rw [whitneyLattice_re, abs_sub_lt_iff]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have him : |z.im - (whitneyLattice δ γ l j).im| < (δ ^ 2 / 4) * y₀ := by
    rw [whitneyLattice_im, abs_sub_lt_iff]; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hnum : ‖z - whitneyLattice δ γ l j‖ < (δ ^ 2 / 2) * y₀ := by
    have hsplit : z - whitneyLattice δ γ l j =
        ((z.re - (whitneyLattice δ γ l j).re : ℝ) : ℂ) +
          ((z.im - (whitneyLattice δ γ l j).im : ℝ) : ℂ) * I := by apply Complex.ext <;> simp
    calc ‖z - whitneyLattice δ γ l j‖
        ≤ ‖((z.re - (whitneyLattice δ γ l j).re : ℝ) : ℂ)‖ +
          ‖((z.im - (whitneyLattice δ γ l j).im : ℝ) : ℂ) * I‖ := hsplit ▸ norm_add_le _ _
      _ = |z.re - (whitneyLattice δ γ l j).re| + |z.im - (whitneyLattice δ γ l j).im| := by
        simp only [norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, mul_one]
      _ < (δ ^ 2 / 4) * y₀ + (δ ^ 2 / 4) * y₀ := add_lt_add hre him
      _ = (δ ^ 2 / 2) * y₀ := by ring
  have hden : (7 / 4 : ℝ) * y₀ < ‖star z - whitneyLattice δ γ l j‖ := by
    have him_neg : (star z - whitneyLattice δ γ l j).im = -(z.im + y₀) := by
      simp [whitneyLattice_im, y₀]; ring
    have him_le : |-(z.im + y₀)| ≤ ‖star z - whitneyLattice δ γ l j‖ :=
      him_neg ▸ Complex.abs_im_le_norm _
    have hy_lower : (3 / 4 : ℝ) * y₀ < z.im := by nlinarith [hy.1]
    have habs : z.im + y₀ ≤ |-(z.im + y₀)| := by rw [abs_neg, abs_of_pos (by linarith)]
    linarith
  set r : ℝ := ‖(z - whitneyLattice δ γ l j) / (star z - whitneyLattice δ γ l j)‖
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hr_bound : r < 2 / 7 * δ ^ 2 := by
    rw [show r = ‖z - whitneyLattice δ γ l j‖ / ‖star z - whitneyLattice δ γ l j‖ from
      norm_div _ _, div_lt_iff₀ (by linarith)]
    calc ‖z - whitneyLattice δ γ l j‖ < (δ ^ 2 / 2) * y₀ := hnum
      _ = (2 / 7 * δ ^ 2) * ((7 / 4 : ℝ) * y₀) := by ring
      _ < (2 / 7 * δ ^ 2) * ‖star z - whitneyLattice δ γ l j‖ :=
        mul_lt_mul_of_pos_left hden (by positivity)
  have hr_lt : r < 2 / 7 := by nlinarith
  have h1mr : (5 / 7 : ℝ) < 1 - r := by linarith
  have hlog : Real.log ((1 + r) / (1 - r)) ≤ 2 * r / (1 - r) := by
    have hpos : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (by linarith)
    have h1 := Real.log_le_sub_one_of_pos hpos
    have h2 : (1 + r) / (1 - r) - 1 = 2 * r / (1 - r) := by
      field_simp [show 1 - r ≠ 0 by linarith]; ring
    linarith
  have hhalf : (1 / 2 : ℝ) * (2 * r / (1 - r)) = r / (1 - r) := by ring
  refine ⟨hy_pos, ?_⟩
  rw [bergmanDist_def]
  calc (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) ≤ r / (1 - r) := by linarith
    _ < (2 / 7 * δ ^ 2) / (5 / 7 : ℝ) := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    _ = 2 / 5 * δ ^ 2 := by ring
    _ < δ ^ 2 := by linarith

/-- Bergman ball inclusion into the shrunk Whitney box:
`B_{δ^2 / 80}(z_{l,j}) ⊆ I'_{l,j} + i J'_j`. -/
theorem bergmanBall_subset_whitneyBox' {δ γ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (l j : ℤ) :
    bergmanBall (δ ^ 2 / 80) (whitneyLattice δ γ l j) ⊆
      {z : ℂ | z.re ∈ whitneyIntervalI' δ γ l j ∧ z.im ∈ whitneyIntervalJ' δ γ j} := by
  intro z ⟨hz_im, hdist⟩
  obtain ⟨hd₂₀, hd₂₁⟩ := sq_lt_one_of_pos_lt_one hδ₀ hδ₁
  set z₀ : ℂ := whitneyLattice δ γ l j
  have hz₀ : z₀ ∈ upperHalfPlaneSet := whitneyLattice_mem_upperHalfPlaneSet δ γ l j
  have hnorm_le := norm_sub_le_im_mul_exp_two_mul_bergmanDist hz_im hz₀
  have h2d : 2 * bergmanDist z z₀ < δ ^ 2 / 40 := by linarith
  have hexp_lt : Real.exp (2 * bergmanDist z z₀) < Real.exp (δ ^ 2 / 40) := Real.exp_lt_exp.mpr h2d
  have hexp_neg : 1 - δ ^ 2 / 40 ≤ Real.exp (-(δ ^ 2 / 40)) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(δ ^ 2 / 40))
  have hexp_upper : Real.exp (δ ^ 2 / 40) ≤ (1 - δ ^ 2 / 40)⁻¹ :=
    (Real.exp_neg _ ▸ hexp_neg) |> le_inv_of_le_inv₀ (by linarith)
  have hexp_sub : Real.exp (δ ^ 2 / 40) - 1 < δ ^ 2 / 20 := by
    have hne : (40 : ℝ) - δ ^ 2 ≠ 0 := by linarith
    have hfrac : (1 - δ ^ 2 / 40)⁻¹ - 1 = (δ ^ 2 / 40) / (1 - δ ^ 2 / 40) := by
      field_simp [hne]; ring
    have hcmp : (δ ^ 2 / 40) / (1 - δ ^ 2 / 40) < δ ^ 2 / 20 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  have hy₀ : 0 < whitneyY γ j := whitneyY_pos γ j
  have hnorm_lt : ‖z - z₀‖ < whitneyY γ j * (δ ^ 2 / 20) := by
    calc ‖z - z₀‖ ≤ z₀.im * (Real.exp (2 * bergmanDist z z₀) - 1) := hnorm_le
      _ < z₀.im * (Real.exp (δ ^ 2 / 40) - 1) := mul_lt_mul_of_pos_left (by linarith) hz₀
      _ < z₀.im * (δ ^ 2 / 20) := mul_lt_mul_of_pos_left hexp_sub hz₀
      _ = whitneyY γ j * (δ ^ 2 / 20) := by simp [z₀]
  have hinv : (2 : ℝ) ^ (-(γ * (j : ℝ))) = (whitneyY γ j)⁻¹ := by
    rw [whitneyY_def, Real.rpow_neg zero_le_two]
  have hre : |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (z.re - whitneyX δ γ l j)| < δ ^ 2 / 20 := by
    rw [hinv, abs_mul, abs_of_pos (inv_pos.mpr hy₀), inv_mul_lt_iff₀ hy₀]
    exact (by simpa [z₀, Complex.sub_re, whitneyLattice_re] using
      Complex.abs_re_le_norm (z - z₀) : |z.re - whitneyX δ γ l j| ≤ ‖z - z₀‖).trans_lt hnorm_lt
  have him : |(2 : ℝ) ^ (-(γ * (j : ℝ))) * (z.im - whitneyY γ j)| < δ ^ 2 / 20 := by
    rw [hinv, abs_mul, abs_of_pos (inv_pos.mpr hy₀), inv_mul_lt_iff₀ hy₀]
    exact (by simpa [z₀, Complex.sub_im, whitneyLattice_im] using
      Complex.abs_im_le_norm (z - z₀) : |z.im - whitneyY γ j| ≤ ‖z - z₀‖).trans_lt hnorm_lt
  exact ⟨hre, hz_im, him⟩

end BallBoxInclusions

end Papers.arxiv_2401_02507
