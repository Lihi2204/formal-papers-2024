module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhandari, S. D. Pathak, Manabendra
   Sharma, Maxim Yu Khlopov, "Quantum Gravity Corrections to Hawking Radiation via GUP",
   arXiv:2407.19268 (v1), https://arxiv.org/abs/2407.19268. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19268.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Thermodynamics, Remnant Profile, and Pair Correlations for the GUP-Corrected Black Hole

Thermodynamic analysis of the GUP-corrected Schwarzschild black hole under standard Lean axioms,
covering surface gravity, the classical Schwarzschild evaporation divergence, the exact
Reissner-Nordström correspondence at `alpha = 4 * Q ^ 2`, existence of a remnant mass and unique
temperature maximum, quantitative checks on the Fig. 1 profile, convexity/concavity of the entropy
primitive, and the sign of the Parikh-Wilczek non-thermal pair correlation function `chi`.

## Main declarations

* `Papers.«arxiv-2407.19268».surfaceGravity`,
  `Papers.«arxiv-2407.19268».hawkingTemp_eq_surfaceGravity_div_two_pi`,
  `Papers.«arxiv-2407.19268».hawkingTemp_zero_alpha`,
  `Papers.«arxiv-2407.19268».tendsto_hawkingTemp_zero_alpha_atTop`.
* `Papers.«arxiv-2407.19268».rnLapse`, `Papers.«arxiv-2407.19268».rnInnerHorizon`,
  `Papers.«arxiv-2407.19268».rnOuterHorizon`, `Papers.«arxiv-2407.19268».rnHawkingTemp`,
  `Papers.«arxiv-2407.19268».gupLapse_four_mul_sq_eq_rnLapse`,
  `Papers.«arxiv-2407.19268».outerHorizon_four_mul_sq_eq_rnOuterHorizon`,
  `Papers.«arxiv-2407.19268».hawkingTemp_four_mul_sq_eq_rnHawkingTemp`.
* `Papers.«arxiv-2407.19268».remnantMass`, `Papers.«arxiv-2407.19268».peakTempMass`,
  `Papers.«arxiv-2407.19268».maxHawkingTemp`, `Papers.«arxiv-2407.19268».maxHawkingTempPaper`,
  `Papers.«arxiv-2407.19268».hasDerivAt_hawkingTemp`,
  `Papers.«arxiv-2407.19268».strictMonoOn_hawkingTemp`,
  `Papers.«arxiv-2407.19268».strictAntiOn_hawkingTemp`,
  `Papers.«arxiv-2407.19268».hawkingTemp_le_maxHawkingTemp`,
  `Papers.«arxiv-2407.19268».hawkingTemp_lt_classical`.
* `Papers.«arxiv-2407.19268».chiCorrected`, `Papers.«arxiv-2407.19268».chiPaper`,
  `Papers.«arxiv-2407.19268».strictConvexOn_entropyPrimitive`,
  `Papers.«arxiv-2407.19268».strictConcaveOn_entropyPrimitive`,
  `Papers.«arxiv-2407.19268».chiCorrected_pos_of_superPeak`,
  `Papers.«arxiv-2407.19268».chiCorrected_neg_of_subPeak`.

## Source correspondence

* `main.tex` (`arXiv:2407.19268v1`):
  - Section `\ref{1}` & `\ref{2}`, lines 130, 194--201 (`\label{haw}`, `\label{eq}`):
    `surfaceGravity`, `rnLapse`, `rnOuterHorizon`, `rnHawkingTemp`, and the `alpha = 4 * Q^2`
    identities.
  - Section `\ref{2}` & `\ref{3}`, lines 204--220 (`\label{fi1}`, `bt.jpeg`):
    `remnantMass`, `peakTempMass`, `maxHawkingTemp`, `maxHawkingTempPaper`, monotonicity and
    maximum temperature results, and `alpha = 3 / 2` Fig. 1 checks.
  - Section `\ref{3}`, lines 221--234: `chiCorrected`, `chiPaper`, `chiPaper_eq`, entropy
    convexity/concavity, and non-thermal pair correlation sign theorems.

## Formalization notes

* Line 199 (`\label{eq}`) writes `\alpha = Q^2`, whereas matching `gupLapse`, `outerHorizon`, and
  the surface-gravity temperature `hawkingTemp` to the Reissner-Nordström black hole of charge
  `Q` requires `\alpha = 4 Q^2` (so `\alpha = Q^2` corresponds to effective charge `Q / 2`).
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2407_19268

/-! ### 1. Surface Gravity and Classical Schwarzschild Limit -/

/-- Surface gravity `kappa = g'(r_outer) / 2` at the outer event horizon of the GUP-corrected
Schwarzschild black hole. -/
def surfaceGravity (M alpha : ℝ) : ℝ :=
  (2 * M / outerHorizon M alpha ^ 2 - alpha / (2 * outerHorizon M alpha ^ 3)) / 2

/-- Definitional equation for `surfaceGravity`. -/
theorem surfaceGravity_def (M alpha : ℝ) :
    surfaceGravity M alpha =
      (2 * M / outerHorizon M alpha ^ 2 - alpha / (2 * outerHorizon M alpha ^ 3)) / 2 := by
  rfl

/-- At `r = outerHorizon M alpha` (with `0 < M`), the radial derivative of `gupLapse M alpha`
equals `2 * surfaceGravity M alpha`. -/
theorem hasDerivAt_gupLapse_outerHorizon {M alpha : ℝ} (hM : 0 < M) :
    HasDerivAt (gupLapse M alpha) (2 * surfaceGravity M alpha) (outerHorizon M alpha) := by
  have hr : outerHorizon M alpha ≠ 0 := (outerHorizon_pos hM alpha).ne'
  refine (hasDerivAt_gupLapse M alpha hr).congr_deriv ?_
  rw [surfaceGravity_def]
  ring

/-- Closed-form expression for `surfaceGravity M alpha` when `0 < M` and `alpha ≤ 4 M^2`. -/
theorem surfaceGravity_eq {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2) :
    surfaceGravity M alpha =
      2 * Real.sqrt (4 * M ^ 2 - alpha) /
        (2 * M + Real.sqrt (4 * M ^ 2 - alpha)) ^ 2 := by
  rw [surfaceGravity_def, deriv_gupLapse_outerHorizon hM h]
  ring

/-- Classical (`alpha = 0`) surface gravity `kappa = 1 / (4 M)` for `0 < M`. -/
@[simp, grind =]
theorem surfaceGravity_zero_alpha {M : ℝ} (hM : 0 < M) :
    surfaceGravity M 0 = 1 / (4 * M) := by
  rw [surfaceGravity_def, outerHorizon_zero_alpha hM.le]
  field_simp [hM.ne']
  ring

/-- The corrected Hawking temperature satisfies the surface-gravity law `T_H = kappa / (2 pi)`
for `0 < M` and `alpha ≤ 4 M^2`. -/
theorem hawkingTemp_eq_surfaceGravity_div_two_pi {M alpha : ℝ} (hM : 0 < M)
    (h : alpha ≤ 4 * M ^ 2) :
    hawkingTemp M alpha = surfaceGravity M alpha / (2 * Real.pi) := by
  rw [hawkingTemp_def, surfaceGravity_eq hM h]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- Classical (`alpha = 0`) Hawking temperature `T_H = 1 / (8 pi M)` for `0 < M`. -/
@[simp, grind =]
theorem hawkingTemp_zero_alpha {M : ℝ} (hM : 0 < M) :
    hawkingTemp M 0 = 1 / (8 * Real.pi * M) := by
  rw [hawkingTemp_eq_surfaceGravity_div_two_pi hM (by positivity), surfaceGravity_zero_alpha hM]
  field_simp [hM.ne', Real.pi_ne_zero]
  ring

/-- Classical (`alpha = 0`) value of the paper's Hawking temperature expression `1 / (16 pi M)`
for `0 < M`. -/
@[simp, grind =]
theorem hawkingTempPaper_zero_alpha {M : ℝ} (hM : 0 < M) :
    hawkingTempPaper M 0 = 1 / (16 * Real.pi * M) := by
  rw [hawkingTempPaper_eq_half_hawkingTemp, hawkingTemp_zero_alpha hM]
  ring

private theorem tendsto_one_div_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun M : ℝ ↦ 1 / (c * M)) (𝓝[>] 0) atTop := by
  have hlim : Tendsto (fun M : ℝ ↦ c * M) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun M : ℝ ↦ c * M) := continuous_const.mul continuous_id
      exact tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto)
    · filter_upwards [self_mem_nhdsWithin] with M (hM : 0 < M)
      exact mul_pos hc hM
  exact (hlim.inv_tendsto_nhdsGT_zero).congr fun M ↦ (one_div (c * M)).symm

/-- In the classical (`alpha = 0`) Schwarzschild evaporation process, the Hawking temperature
diverges to `+infty` as `M → 0+`. -/
theorem tendsto_hawkingTemp_zero_alpha_atTop :
    Tendsto (fun M : ℝ ↦ hawkingTemp M 0) (𝓝[>] 0) atTop := by
  refine (tendsto_one_div_mul_atTop (c := 8 * Real.pi) (by positivity)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M (hM : 0 < M)
  rw [hawkingTemp_zero_alpha hM]

/-- In the classical (`alpha = 0`) limit, the paper's temperature expression also diverges to
`+infty` as `M → 0+`. -/
theorem tendsto_hawkingTempPaper_zero_alpha_atTop :
    Tendsto (fun M : ℝ ↦ hawkingTempPaper M 0) (𝓝[>] 0) atTop := by
  refine (tendsto_one_div_mul_atTop (c := 16 * Real.pi) (by positivity)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M (hM : 0 < M)
  rw [hawkingTempPaper_zero_alpha hM]

/-- The classical (`alpha = 0`) Hawking temperature is strictly decreasing on `(0, infty)`. -/
theorem strictAntiOn_hawkingTemp_zero_alpha :
    StrictAntiOn (fun M : ℝ ↦ hawkingTemp M 0) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [hawkingTemp_zero_alpha hx, hawkingTemp_zero_alpha hy]
  exact one_div_lt_one_div_of_lt (mul_pos (by positivity) hx)
    (mul_lt_mul_of_pos_left hxy (by positivity))

/-! ### 2. Reissner-Nordström Analogy -/

/-- Reissner-Nordström lapse function `1 - 2 M / r + Q^2 / r^2` for mass `M` and charge `Q`. -/
def rnLapse (M Q r : ℝ) : ℝ := 1 - 2 * M / r + Q ^ 2 / r ^ 2

/-- Definitional equation for `rnLapse`. -/
theorem rnLapse_def (M Q r : ℝ) : rnLapse M Q r = 1 - 2 * M / r + Q ^ 2 / r ^ 2 := by rfl

/-- Inner Cauchy horizon `M - sqrt (M^2 - Q^2)` of the Reissner-Nordström black hole. -/
def rnInnerHorizon (M Q : ℝ) : ℝ := M - Real.sqrt (M ^ 2 - Q ^ 2)

/-- Definitional equation for `rnInnerHorizon`. -/
theorem rnInnerHorizon_def (M Q : ℝ) :
    rnInnerHorizon M Q = M - Real.sqrt (M ^ 2 - Q ^ 2) := by rfl

/-- Outer event horizon `M + sqrt (M^2 - Q^2)` of the Reissner-Nordström black hole. -/
def rnOuterHorizon (M Q : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - Q ^ 2)

/-- Definitional equation for `rnOuterHorizon`. -/
theorem rnOuterHorizon_def (M Q : ℝ) :
    rnOuterHorizon M Q = M + Real.sqrt (M ^ 2 - Q ^ 2) := by rfl

/-- Hawking temperature `sqrt (M^2 - Q^2) / (2 pi (M + sqrt (M^2 - Q^2))^2)` of the
Reissner-Nordström black hole. -/
def rnHawkingTemp (M Q : ℝ) : ℝ :=
  Real.sqrt (M ^ 2 - Q ^ 2) / (2 * Real.pi * (M + Real.sqrt (M ^ 2 - Q ^ 2)) ^ 2)

/-- Definitional equation for `rnHawkingTemp`. -/
theorem rnHawkingTemp_def (M Q : ℝ) :
    rnHawkingTemp M Q =
      Real.sqrt (M ^ 2 - Q ^ 2) / (2 * Real.pi * (M + Real.sqrt (M ^ 2 - Q ^ 2)) ^ 2) := by rfl

private theorem sqrt_four_mul_sq_sub (M Q : ℝ) :
    Real.sqrt (4 * M ^ 2 - 4 * Q ^ 2) = 2 * Real.sqrt (M ^ 2 - Q ^ 2) := by
  rw [show 4 * M ^ 2 - 4 * Q ^ 2 = 2 ^ 2 * (M ^ 2 - Q ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- Under `alpha = 4 Q^2`, the GUP-corrected lapse function coincides identically with the
Reissner-Nordström lapse function `rnLapse M Q r`. -/
theorem gupLapse_four_mul_sq_eq_rnLapse (M Q r : ℝ) :
    gupLapse M (4 * Q ^ 2) r = rnLapse M Q r := by
  rw [gupLapse_def, rnLapse_def]
  have heq : (4 * Q ^ 2) / (4 * r ^ 2) = Q ^ 2 / r ^ 2 := by ring
  rw [heq]

/-- Under `alpha = 4 Q^2`, `innerHorizon` coincides with `rnInnerHorizon`. -/
theorem innerHorizon_four_mul_sq_eq_rnInnerHorizon (M Q : ℝ) :
    innerHorizon M (4 * Q ^ 2) = rnInnerHorizon M Q := by
  rw [innerHorizon_def, rnInnerHorizon_def, sqrt_four_mul_sq_sub]
  ring

/-- Under `alpha = 4 Q^2`, `outerHorizon` coincides with `rnOuterHorizon`. -/
theorem outerHorizon_four_mul_sq_eq_rnOuterHorizon (M Q : ℝ) :
    outerHorizon M (4 * Q ^ 2) = rnOuterHorizon M Q := by
  rw [outerHorizon_def, rnOuterHorizon_def, sqrt_four_mul_sq_sub]
  ring

/-- Under `alpha = 4 Q^2`, the corrected Hawking temperature `hawkingTemp` coincides identically
with `rnHawkingTemp M Q`. -/
theorem hawkingTemp_four_mul_sq_eq_rnHawkingTemp (M Q : ℝ) :
    hawkingTemp M (4 * Q ^ 2) = rnHawkingTemp M Q := by
  rw [hawkingTemp_def, rnHawkingTemp_def, sqrt_four_mul_sq_sub]
  have hden :
      Real.pi * (2 * M + 2 * Real.sqrt (M ^ 2 - Q ^ 2)) ^ 2 =
        2 * (2 * Real.pi * (M + Real.sqrt (M ^ 2 - Q ^ 2)) ^ 2) := by
    ring
  rw [hden, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Under `alpha = 4 Q^2`, `hawkingTempPaper` equals `rnHawkingTemp / 2`. -/
theorem hawkingTempPaper_four_mul_sq_eq_half_rnHawkingTemp (M Q : ℝ) :
    hawkingTempPaper M (4 * Q ^ 2) = rnHawkingTemp M Q / 2 := by
  rw [hawkingTempPaper_eq_half_hawkingTemp, hawkingTemp_four_mul_sq_eq_rnHawkingTemp]

/-- At `alpha = Q^2`, `gupLapse` matches the Reissner-Nordström lapse of charge `Q / 2`. -/
theorem gupLapse_sq_eq_rnLapse_half (M Q r : ℝ) :
    gupLapse M (Q ^ 2) r = rnLapse M (Q / 2) r := by
  have h := gupLapse_four_mul_sq_eq_rnLapse M (Q / 2) r
  rwa [show 4 * (Q / 2) ^ 2 = Q ^ 2 by ring] at h

/-- At `alpha = Q^2`, `hawkingTemp` matches the Reissner-Nordström temperature of charge
`Q / 2`. -/
theorem hawkingTemp_sq_eq_rnHawkingTemp_half (M Q : ℝ) :
    hawkingTemp M (Q ^ 2) = rnHawkingTemp M (Q / 2) := by
  have h := hawkingTemp_four_mul_sq_eq_rnHawkingTemp M (Q / 2)
  rwa [show 4 * (Q / 2) ^ 2 = Q ^ 2 by ring] at h

/-! ### 3. Remnant Mass, Unique Temperature Maximum, and Evaporation Profile -/

/-- Minimum horizon-bearing mass (remnant mass) `M_min = sqrt alpha / 2`. -/
def remnantMass (alpha : ℝ) : ℝ := Real.sqrt alpha / 2

/-- Definitional equation for `remnantMass`. -/
theorem remnantMass_def (alpha : ℝ) : remnantMass alpha = Real.sqrt alpha / 2 := by rfl

/-- Mass `M_* = sqrt (alpha / 3)` where the GUP-corrected Hawking temperature peaks. -/
def peakTempMass (alpha : ℝ) : ℝ := Real.sqrt (alpha / 3)

/-- Definitional equation for `peakTempMass`. -/
theorem peakTempMass_def (alpha : ℝ) : peakTempMass alpha = Real.sqrt (alpha / 3) := by rfl

/-- Maximum corrected Hawking temperature `1 / (3 sqrt 3 pi sqrt alpha)`. -/
def maxHawkingTemp (alpha : ℝ) : ℝ := 1 / (3 * Real.sqrt 3 * Real.pi * Real.sqrt alpha)

/-- Definitional equation for `maxHawkingTemp`. -/
theorem maxHawkingTemp_def (alpha : ℝ) :
    maxHawkingTemp alpha = 1 / (3 * Real.sqrt 3 * Real.pi * Real.sqrt alpha) := by rfl

/-- Maximum value of `hawkingTempPaper`, equal to `maxHawkingTemp alpha / 2`. -/
def maxHawkingTempPaper (alpha : ℝ) : ℝ := maxHawkingTemp alpha / 2

/-- Definitional equation for `maxHawkingTempPaper`. -/
theorem maxHawkingTempPaper_def (alpha : ℝ) :
    maxHawkingTempPaper alpha = maxHawkingTemp alpha / 2 := by rfl

/-- Positivity of `remnantMass` for `0 < alpha`. -/
theorem remnantMass_pos {alpha : ℝ} (ha : 0 < alpha) : 0 < remnantMass alpha := by
  rw [remnantMass_def]; exact div_pos (Real.sqrt_pos.mpr ha) (by norm_num)

/-- Positivity of `peakTempMass` for `0 < alpha`. -/
theorem peakTempMass_pos {alpha : ℝ} (ha : 0 < alpha) : 0 < peakTempMass alpha := by
  rw [peakTempMass_def]; exact Real.sqrt_pos.mpr (div_pos ha (by norm_num))

/-- Strict ordering `remnantMass alpha < peakTempMass alpha` for `0 < alpha`. -/
theorem remnantMass_lt_peakTempMass {alpha : ℝ} (ha : 0 < alpha) :
    remnantMass alpha < peakTempMass alpha := by
  rw [remnantMass_def, peakTempMass_def]
  have h1 : Real.sqrt alpha / 2 = Real.sqrt (alpha / 4) := by
    rw [Real.sqrt_div ha.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

/-- At `M = remnantMass alpha` (with `0 ≤ alpha`), the discriminant `4 M^2 - alpha` vanishes. -/
theorem four_mul_sq_remnantMass_sub {alpha : ℝ} (ha : 0 ≤ alpha) :
    4 * remnantMass alpha ^ 2 - alpha = 0 := by
  rw [remnantMass_def]; nlinarith [Real.sq_sqrt ha]

/-- At the remnant mass, the outer and inner horizons coalesce. -/
theorem outerHorizon_remnantMass_eq_innerHorizon {alpha : ℝ} (ha : 0 ≤ alpha) :
    outerHorizon (remnantMass alpha) alpha = innerHorizon (remnantMass alpha) alpha := by
  rw [outerHorizon_def, innerHorizon_def, four_mul_sq_remnantMass_sub ha, Real.sqrt_zero]; ring

/-- The outer horizon radius of the extremal remnant equals `remnantMass alpha`. -/
theorem outerHorizon_remnantMass {alpha : ℝ} (ha : 0 ≤ alpha) :
    outerHorizon (remnantMass alpha) alpha = remnantMass alpha := by
  rw [outerHorizon_def, four_mul_sq_remnantMass_sub ha, Real.sqrt_zero]; ring

/-- The Hawking temperature vanishes at the remnant mass (`hawkingTemp = 0`). -/
theorem hawkingTemp_remnantMass {alpha : ℝ} (ha : 0 ≤ alpha) :
    hawkingTemp (remnantMass alpha) alpha = 0 := by
  rw [hawkingTemp_def, four_mul_sq_remnantMass_sub ha, Real.sqrt_zero, zero_div]

/-- The paper's Hawking temperature expression also vanishes at the remnant mass. -/
theorem hawkingTempPaper_remnantMass {alpha : ℝ} (ha : 0 ≤ alpha) :
    hawkingTempPaper (remnantMass alpha) alpha = 0 := by
  rw [hawkingTempPaper_eq_half_hawkingTemp, hawkingTemp_remnantMass ha, zero_div]

/-- Below the remnant mass (`0 ≤ M < remnantMass alpha`), `4 M^2 - alpha < 0`, so no real
horizons exist. -/
theorem four_mul_sq_sub_lt_zero_of_lt_remnantMass {M alpha : ℝ} (hM0 : 0 ≤ M)
    (hM : M < remnantMass alpha) : 4 * M ^ 2 - alpha < 0 := by
  rw [remnantMass_def] at hM
  have ha_pos : 0 < alpha := Real.sqrt_pos.mp (by linarith)
  have hsq : (2 * M) ^ 2 < Real.sqrt alpha ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  rw [Real.sq_sqrt ha_pos.le] at hsq
  linarith

/-- For `0 ≤ alpha` and `remnantMass alpha ≤ M`, the horizon condition `alpha ≤ 4 M^2` holds. -/
theorem alpha_le_four_mul_sq_of_remnantMass_le {M alpha : ℝ} (ha : 0 ≤ alpha)
    (hM : remnantMass alpha ≤ M) : alpha ≤ 4 * M ^ 2 := by
  rw [remnantMass_def] at hM
  have hsq : Real.sqrt alpha ^ 2 ≤ (2 * M) ^ 2 :=
    sq_le_sq' (by linarith [Real.sqrt_nonneg alpha]) (by linarith)
  rw [Real.sq_sqrt ha] at hsq
  linarith

/-- For `0 ≤ alpha` and `remnantMass alpha < M`, `alpha < 4 M^2` holds strictly. -/
theorem alpha_lt_four_mul_sq_of_remnantMass_lt {M alpha : ℝ} (ha : 0 ≤ alpha)
    (hM : remnantMass alpha < M) : alpha < 4 * M ^ 2 := by
  rw [remnantMass_def] at hM
  have hsq : Real.sqrt alpha ^ 2 < (2 * M) ^ 2 :=
    sq_lt_sq' (by linarith [Real.sqrt_nonneg alpha]) (by linarith)
  rw [Real.sq_sqrt ha] at hsq
  linarith

/-- Nonnegativity of `hawkingTemp M alpha` for all real `M` and `alpha`. -/
theorem hawkingTemp_nonneg (M alpha : ℝ) : 0 ≤ hawkingTemp M alpha := by
  rw [hawkingTemp_def]; positivity

/-- Exact mass derivative of `hawkingTemp · alpha` for `0 < M` and `alpha < 4 M^2`, whose
numerator has the sign of `alpha - 3 M^2`. -/
theorem hasDerivAt_hawkingTemp {M alpha : ℝ} (hM : 0 < M) (h : alpha < 4 * M ^ 2) :
    HasDerivAt (fun x : ℝ ↦ hawkingTemp x alpha)
      (4 * (alpha - 3 * M ^ 2) /
        (Real.pi * Real.sqrt (4 * M ^ 2 - alpha) *
          (2 * M + Real.sqrt (4 * M ^ 2 - alpha)) ^ 2 *
          (M + Real.sqrt (4 * M ^ 2 - alpha)))) M := by
  have hpos : 0 < 4 * M ^ 2 - alpha := sub_pos.mpr h
  set s := Real.sqrt (4 * M ^ 2 - alpha)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  set D := 2 * M + s
  have hD_pos : 0 < D := by positivity
  have hMs_pos : 0 < M + s := by positivity
  have hinner : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2 - alpha) (8 * M) M := by
    convert ((hasDerivAt_pow 2 M).const_mul (4 : ℝ)).sub (hasDerivAt_const M alpha) using 1
    ring
  have hs_deriv : HasDerivAt (fun x : ℝ ↦ Real.sqrt (4 * x ^ 2 - alpha)) ((8 * M) / (2 * s)) M :=
    hinner.sqrt hpos.ne'
  have hD_deriv : HasDerivAt (fun x : ℝ ↦ 2 * x + Real.sqrt (4 * x ^ 2 - alpha))
      (2 + (8 * M) / (2 * s)) M := by
    have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 M := by
      simpa using (hasDerivAt_id M).const_mul 2
    exact h2x.add hs_deriv
  have hden_deriv :
      HasDerivAt (fun x : ℝ ↦ Real.pi * (2 * x + Real.sqrt (4 * x ^ 2 - alpha)) ^ 2)
        (Real.pi * (2 * D * (2 + (8 * M) / (2 * s)))) M := by
    have hD2 : HasDerivAt (fun x : ℝ ↦ (2 * x + Real.sqrt (4 * x ^ 2 - alpha)) ^ 2)
        (2 * D * (2 + (8 * M) / (2 * s))) M := by
      convert hD_deriv.pow 2 using 1; dsimp [D]; ring
    exact hD2.const_mul Real.pi
  have hquot := hs_deriv.div hden_deriv (by positivity : Real.pi * D ^ 2 ≠ 0)
  have hfun : (fun x : ℝ ↦ hawkingTemp x alpha) =ᶠ[𝓝 M]
      (fun x : ℝ ↦ Real.sqrt (4 * x ^ 2 - alpha) /
        (Real.pi * (2 * x + Real.sqrt (4 * x ^ 2 - alpha)) ^ 2)) :=
    Filter.Eventually.of_forall fun x ↦ hawkingTemp_def x alpha
  refine (hquot.congr_of_eventuallyEq hfun).congr_deriv ?_
  have hsq : s ^ 2 = 4 * M ^ 2 - alpha := Real.sq_sqrt hpos.le
  change ((8 * M / (2 * s) * (Real.pi * D ^ 2) -
      s * (Real.pi * (2 * D * (2 + 8 * M / (2 * s))))) / (Real.pi * D ^ 2) ^ 2) =
    4 * (alpha - 3 * M ^ 2) / (Real.pi * s * D ^ 2 * (M + s))
  field_simp [Real.pi_ne_zero, hs_pos.ne', hD_pos.ne', hMs_pos.ne']
  nlinarith [hsq, show D = 2 * M + s by rfl]

/-- Continuity of `fun M ↦ hawkingTemp M alpha` on `[remnantMass alpha, infty)` for
`0 < alpha`. -/
theorem continuousOn_hawkingTemp_Ici_remnantMass {alpha : ℝ} (ha : 0 < alpha) :
    ContinuousOn (fun M : ℝ ↦ hawkingTemp M alpha) (Set.Ici (remnantMass alpha)) := by
  intro M hM
  have hM_pos : 0 < M := (remnantMass_pos ha).trans_le hM
  have hcont_s : Continuous (fun x : ℝ ↦ Real.sqrt (4 * x ^ 2 - alpha)) :=
    ((continuous_const.mul (continuous_pow 2)).sub continuous_const).sqrt
  have hcont_den : Continuous (fun x : ℝ ↦
      Real.pi * (2 * x + Real.sqrt (4 * x ^ 2 - alpha)) ^ 2) :=
    continuous_const.mul (((continuous_const.mul continuous_id).add hcont_s).pow 2)
  have hden_ne : Real.pi * (2 * M + Real.sqrt (4 * M ^ 2 - alpha)) ^ 2 ≠ 0 := by
    have hsum : 0 < 2 * M + Real.sqrt (4 * M ^ 2 - alpha) := by
      linarith [Real.sqrt_nonneg (4 * M ^ 2 - alpha)]
    positivity
  have hdiv := hcont_s.continuousAt.div hcont_den.continuousAt hden_ne
  exact (hdiv.congr (Filter.Eventually.of_forall fun x ↦
    (hawkingTemp_def x alpha).symm)).continuousWithinAt

/-- For `0 < alpha`, `hawkingTemp · alpha` is strictly increasing on
`[remnantMass alpha, peakTempMass alpha]`. -/
theorem strictMonoOn_hawkingTemp {alpha : ℝ} (ha : 0 < alpha) :
    StrictMonoOn (fun M : ℝ ↦ hawkingTemp M alpha)
      (Set.Icc (remnantMass alpha) (peakTempMass alpha)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((continuousOn_hawkingTemp_Ici_remnantMass ha).mono Set.Icc_subset_Ici_self) ?_
  intro M hM
  rw [interior_Icc] at hM
  have hM_pos : 0 < M := (remnantMass_pos ha).trans hM.1
  have hdisc : alpha < 4 * M ^ 2 := alpha_lt_four_mul_sq_of_remnantMass_lt ha.le hM.1
  rw [(hasDerivAt_hawkingTemp hM_pos hdisc).deriv]
  have hs : 0 < Real.sqrt (4 * M ^ 2 - alpha) := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have hM_lt : M ^ 2 < peakTempMass alpha ^ 2 :=
    sq_lt_sq' (by linarith [peakTempMass_pos ha]) hM.2
  rw [peakTempMass_def, Real.sq_sqrt (by positivity)] at hM_lt
  have hnum : 0 < 4 * (alpha - 3 * M ^ 2) := by linarith
  positivity

/-- For `0 < alpha`, `hawkingTemp · alpha` is strictly decreasing on
`[peakTempMass alpha, infty)`. -/
theorem strictAntiOn_hawkingTemp {alpha : ℝ} (ha : 0 < alpha) :
    StrictAntiOn (fun M : ℝ ↦ hawkingTemp M alpha) (Set.Ici (peakTempMass alpha)) := by
  have hsub : Set.Ici (peakTempMass alpha) ⊆ Set.Ici (remnantMass alpha) :=
    Set.Ici_subset_Ici.mpr (remnantMass_lt_peakTempMass ha).le
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    ((continuousOn_hawkingTemp_Ici_remnantMass ha).mono hsub) ?_
  intro M hM
  rw [interior_Ici] at hM
  have hM_pos : 0 < M := (peakTempMass_pos ha).trans hM
  have hdisc : alpha < 4 * M ^ 2 :=
    alpha_lt_four_mul_sq_of_remnantMass_lt ha.le ((remnantMass_lt_peakTempMass ha).trans hM)
  rw [(hasDerivAt_hawkingTemp hM_pos hdisc).deriv]
  have hs : 0 < Real.sqrt (4 * M ^ 2 - alpha) := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have hM_gt : peakTempMass alpha ^ 2 < M ^ 2 :=
    sq_lt_sq' (by linarith [peakTempMass_pos ha]) hM
  rw [peakTempMass_def, Real.sq_sqrt (by positivity)] at hM_gt
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Value of `hawkingTemp` at the peak-temperature mass `peakTempMass alpha`. -/
theorem hawkingTemp_peakTempMass {alpha : ℝ} (ha : 0 < alpha) :
    hawkingTemp (peakTempMass alpha) alpha = maxHawkingTemp alpha := by
  rw [hawkingTemp_def, peakTempMass_def, maxHawkingTemp_def]
  have hsq : Real.sqrt (alpha / 3) ^ 2 = alpha / 3 := Real.sq_sqrt (by positivity)
  rw [show 4 * Real.sqrt (alpha / 3) ^ 2 - alpha = alpha / 3 by rw [hsq]; ring]
  have hden :
      Real.pi * (2 * Real.sqrt (alpha / 3) + Real.sqrt (alpha / 3)) ^ 2 =
        3 * Real.pi * alpha := by
    rw [show 2 * Real.sqrt (alpha / 3) + Real.sqrt (alpha / 3) =
      3 * Real.sqrt (alpha / 3) by ring, mul_pow, hsq]; ring
  rw [hden, Real.sqrt_div ha.le 3]
  have hsa : Real.sqrt alpha ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [Real.pi_ne_zero, hsa, hs3]
  nlinarith [Real.mul_self_sqrt ha.le]

/-- Value of `hawkingTempPaper` at `peakTempMass alpha`. -/
theorem hawkingTempPaper_peakTempMass {alpha : ℝ} (ha : 0 < alpha) :
    hawkingTempPaper (peakTempMass alpha) alpha = maxHawkingTempPaper alpha := by
  rw [hawkingTempPaper_eq_half_hawkingTemp, maxHawkingTempPaper_def, hawkingTemp_peakTempMass ha]

/-- Global maximum bound: for `0 < alpha` and `remnantMass alpha ≤ M`,
`hawkingTemp M alpha ≤ maxHawkingTemp alpha`. -/
theorem hawkingTemp_le_maxHawkingTemp {M alpha : ℝ} (ha : 0 < alpha)
    (hM : remnantMass alpha ≤ M) : hawkingTemp M alpha ≤ maxHawkingTemp alpha := by
  rw [← hawkingTemp_peakTempMass ha]
  rcases le_total M (peakTempMass alpha) with hle | hge
  · exact (strictMonoOn_hawkingTemp ha).monotoneOn
      ⟨hM, hle⟩ ⟨(remnantMass_lt_peakTempMass ha).le, le_rfl⟩ hle
  · exact (strictAntiOn_hawkingTemp ha).antitoneOn le_rfl hge hge

/-- Strict global maximum bound away from `peakTempMass alpha`. -/
theorem hawkingTemp_lt_maxHawkingTemp {M alpha : ℝ} (ha : 0 < alpha)
    (hM : remnantMass alpha ≤ M) (hne : M ≠ peakTempMass alpha) :
    hawkingTemp M alpha < maxHawkingTemp alpha := by
  rw [← hawkingTemp_peakTempMass ha]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (strictMonoOn_hawkingTemp ha)
      ⟨hM, hlt.le⟩ ⟨(remnantMass_lt_peakTempMass ha).le, le_rfl⟩ hlt
  · exact (strictAntiOn_hawkingTemp ha) le_rfl hgt.le hgt

/-- Global maximum bound for `hawkingTempPaper`. -/
theorem hawkingTempPaper_le_maxHawkingTempPaper {M alpha : ℝ} (ha : 0 < alpha)
    (hM : remnantMass alpha ≤ M) : hawkingTempPaper M alpha ≤ maxHawkingTempPaper alpha := by
  rw [hawkingTempPaper_eq_half_hawkingTemp, maxHawkingTempPaper_def]
  exact div_le_div_of_nonneg_right (hawkingTemp_le_maxHawkingTemp ha hM) (by norm_num)

/-- GUP suppression of Hawking temperature: for `0 < alpha` and `remnantMass alpha ≤ M`,
`hawkingTemp M alpha < hawkingTemp M 0`. -/
theorem hawkingTemp_lt_classical {M alpha : ℝ} (ha : 0 < alpha)
    (hM : remnantMass alpha ≤ M) : hawkingTemp M alpha < hawkingTemp M 0 := by
  have hM_pos : 0 < M := (remnantMass_pos ha).trans_le hM
  rw [hawkingTemp_def, hawkingTemp_zero_alpha hM_pos]
  set s := Real.sqrt (4 * M ^ 2 - alpha)
  have hs_lt : s < 2 * M := (Real.sqrt_lt' (by linarith)).mpr (by linarith)
  have hsq_pos : 0 < (2 * M - s) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hcmp : 8 * M * s < (2 * M + s) ^ 2 := by linarith
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos]

/-- Comparison of the paper's GUP-modified temperature curve against the classical Hawking
temperature curve: `hawkingTempPaper M alpha < hawkingTemp M 0`. -/
theorem hawkingTempPaper_lt_classical {M alpha : ℝ} (ha : 0 < alpha)
    (hM : remnantMass alpha ≤ M) : hawkingTempPaper M alpha < hawkingTemp M 0 := by
  have hle : hawkingTempPaper M alpha ≤ hawkingTemp M alpha := by
    rw [hawkingTempPaper_eq_half_hawkingTemp]
    linarith [hawkingTemp_nonneg M alpha]
  exact hle.trans_lt (hawkingTemp_lt_classical ha hM)

/-- Comparison of `hawkingTempPaper M alpha` against its own `alpha = 0` limit. -/
theorem hawkingTempPaper_lt_paper_classical {M alpha : ℝ} (ha : 0 < alpha)
    (hM : remnantMass alpha ≤ M) : hawkingTempPaper M alpha < hawkingTempPaper M 0 := by
  rw [hawkingTempPaper_eq_half_hawkingTemp, hawkingTempPaper_eq_half_hawkingTemp]
  exact div_lt_div_of_pos_right (hawkingTemp_lt_classical ha hM) (by norm_num)

/-- Quantitative location of the peak mass at the benchmark parameter `alpha = 3 / 2`. -/
theorem peakTempMass_three_halves_mem :
    peakTempMass (3 / 2 : ℝ) ∈ Set.Ioo (7 / 10 : ℝ) (3 / 4) := by
  rw [peakTempMass_def, show (3 / 2 : ℝ) / 3 = 1 / 2 by norm_num]
  exact ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Quantitative peak value of the paper's GUP temperature curve at `alpha = 3 / 2`. -/
theorem maxHawkingTempPaper_three_halves_mem :
    maxHawkingTempPaper (3 / 2 : ℝ) ∈ Set.Ioo (24 / 1000 : ℝ) (26 / 1000) := by
  rw [maxHawkingTempPaper_def, maxHawkingTemp_def]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have heq :
      1 / (3 * Real.sqrt 3 * Real.pi * Real.sqrt (3 / 2 : ℝ)) / 2 =
        1 / (9 * Real.sqrt 2 * Real.pi) := by
    rw [Real.sqrt_div (by norm_num) 2]
    field_simp [Real.pi_ne_zero, hs3_pos.ne', hs2_pos.ne']
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [heq]
  have hs2_lo : (14 / 10 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2_hi : Real.sqrt 2 < 145 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hden_lo : (1000 / 26 : ℝ) < 9 * Real.sqrt 2 * Real.pi := by
    have := mul_lt_mul'' (mul_lt_mul_of_pos_left hs2_lo (by norm_num : (0 : ℝ) < 9))
      (Real.pi_gt_d2 : (3.14 : ℝ) < Real.pi) (by norm_num) (by norm_num)
    linarith
  have hden_hi : 9 * Real.sqrt 2 * Real.pi < 1000 / 24 := by
    have := mul_lt_mul'' (mul_lt_mul_of_pos_left hs2_hi (by norm_num : (0 : ℝ) < 9))
      (Real.pi_lt_d2 : Real.pi < 3.15) (by positivity) Real.pi_pos.le
    linarith
  exact ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith),
    (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

/-- Quantitative check of the classical Hawking temperature at `M = 2`. -/
theorem hawkingTemp_two_zero_mem :
    hawkingTemp 2 0 ∈ Set.Ioo (19 / 1000 : ℝ) (21 / 1000) := by
  rw [hawkingTemp_zero_alpha (by norm_num)]
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  exact ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith),
    (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

/-- Quantitative check of the paper's GUP temperature curve at `M = 2`, `alpha = 3 / 2`. -/
theorem hawkingTempPaper_two_three_halves_mem :
    hawkingTempPaper 2 (3 / 2 : ℝ) ∈ Set.Ioo (9 / 1000 : ℝ) (11 / 1000) := by
  rw [hawkingTempPaper_def, show 4 * (2 : ℝ) ^ 2 - 3 / 2 = 29 / 2 by norm_num]
  set s := Real.sqrt (29 / 2 : ℝ)
  have hs_lo : (38 / 10 : ℝ) < s := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs_hi : s < 39 / 10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h4s_sq_lo : (78 / 10 : ℝ) ^ 2 < (2 * 2 + s) ^ 2 := by nlinarith
  have h4s_sq_hi : (2 * 2 + s) ^ 2 < (79 / 10 : ℝ) ^ 2 := by nlinarith
  have hden_lo : 2 * (3.14 : ℝ) * (78 / 10 : ℝ) ^ 2 < 2 * Real.pi * (2 * 2 + s) ^ 2 :=
    mul_lt_mul'' (mul_lt_mul_of_pos_left Real.pi_gt_d2 (by norm_num)) h4s_sq_lo
      (by norm_num) (by norm_num)
  have hden_hi : 2 * Real.pi * (2 * 2 + s) ^ 2 < 2 * (3.15 : ℝ) * (79 / 10 : ℝ) ^ 2 :=
    mul_lt_mul'' (mul_lt_mul_of_pos_left Real.pi_lt_d2 (by norm_num)) h4s_sq_hi
      (by positivity) (by positivity)
  have hden_pos : 0 < 2 * Real.pi * (2 * 2 + s) ^ 2 := by positivity
  exact ⟨(lt_div_iff₀ hden_pos).mpr (by nlinarith),
    (div_lt_iff₀ hden_pos).mpr (by nlinarith)⟩

/-! ### 4. Non-Thermal Pair Correlation Function `chi` -/

/-- Corrected Parikh-Wilczek pair correlation function
`chi(w1 + w2; w1, w2) = log (Gamma(w1 + w2)) - log (Gamma(w1) * Gamma(w2))`. -/
def chiCorrected (M alpha w1 w2 : ℝ) : ℝ :=
  Real.log (tunnelingProbCorrected M alpha (w1 + w2)) -
    Real.log (tunnelingProbCorrected M alpha w1 * tunnelingProbCorrected M alpha w2)

/-- Definitional equation for `chiCorrected`. -/
theorem chiCorrected_def (M alpha w1 w2 : ℝ) :
    chiCorrected M alpha w1 w2 =
      Real.log (tunnelingProbCorrected M alpha (w1 + w2)) -
        Real.log (tunnelingProbCorrected M alpha w1 * tunnelingProbCorrected M alpha w2) := by
  rfl

/-- Paper's pair correlation function `chi` built from `tunnelingProbPaper`. -/
def chiPaper (M alpha w1 w2 : ℝ) : ℝ :=
  Real.log (tunnelingProbPaper M alpha (w1 + w2)) -
    Real.log (tunnelingProbPaper M alpha w1 * tunnelingProbPaper M alpha w2)

/-- Definitional equation for `chiPaper`. -/
theorem chiPaper_def (M alpha w1 w2 : ℝ) :
    chiPaper M alpha w1 w2 =
      Real.log (tunnelingProbPaper M alpha (w1 + w2)) -
        Real.log (tunnelingProbPaper M alpha w1 * tunnelingProbPaper M alpha w2) := by
  rfl

private theorem chiCorrected_eq_imAction (M alpha w1 w2 : ℝ) :
    chiCorrected M alpha w1 w2 =
      2 * (imActionCorrected M alpha w1 + imActionCorrected M alpha w2 -
        imActionCorrected M alpha (w1 + w2)) := by
  rw [chiCorrected_def, tunnelingProbCorrected_def, tunnelingProbCorrected_def,
    tunnelingProbCorrected_def, ← Real.exp_add, Real.log_exp, Real.log_exp]
  ring

/-- Exact factor-of-2 relation `chiPaper = 2 * chiCorrected`. -/
theorem chiPaper_eq_two_mul_chiCorrected (M alpha w1 w2 : ℝ) :
    chiPaper M alpha w1 w2 = 2 * chiCorrected M alpha w1 w2 := by
  rw [chiPaper_def, tunnelingProbPaper_def, tunnelingProbPaper_def, tunnelingProbPaper_def,
    imActionPaper_def, imActionPaper_def, imActionPaper_def, ← Real.exp_add, Real.log_exp,
    Real.log_exp, chiCorrected_eq_imAction]
  ring

/-- Second-difference expression for `chiCorrected` in terms of `entropyPrimitive alpha`:
`chiCorrected = 2 pi (F(M) - F(M - w1) - F(M - w2) + F(M - w1 - w2))`. -/
theorem chiCorrected_eq_entropyPrimitive (M alpha w1 w2 : ℝ) :
    chiCorrected M alpha w1 w2 =
      2 * Real.pi *
        (entropyPrimitive alpha M - entropyPrimitive alpha (M - w1) -
          entropyPrimitive alpha (M - w2) + entropyPrimitive alpha (M - w1 - w2)) := by
  rw [chiCorrected_eq_imAction, imActionCorrected_eq_sub_entropyPrimitive,
    imActionCorrected_eq_sub_entropyPrimitive, imActionCorrected_eq_sub_entropyPrimitive,
    ← sub_sub]
  ring

/-- Explicit 7-term formula for `chiCorrected`, matching half of the paper's `chi` display. -/
theorem chiCorrected_eq (M alpha w1 w2 : ℝ) :
    chiCorrected M alpha w1 w2 =
      2 * Real.pi *
        (2 * w1 * (M - w1 / 2) + 2 * w2 * (M - w2 / 2) -
          2 * (w1 + w2) * (M - (w1 + w2) / 2) -
          ((M - w1) / 2) * Real.sqrt (4 * (M - w1) ^ 2 - alpha) -
          ((M - w2) / 2) * Real.sqrt (4 * (M - w2) ^ 2 - alpha) +
          ((M - (w1 + w2)) / 2) * Real.sqrt (4 * (M - (w1 + w2)) ^ 2 - alpha) +
          (M / 2) * Real.sqrt (4 * M ^ 2 - alpha)) := by
  rw [chiCorrected_eq_imAction, imActionCorrected_def, imActionCorrected_def,
    imActionCorrected_def]
  ring

/-- Exact 7-term formula for `chiPaper`, matching the paper's pair correlation identity. -/
theorem chiPaper_eq (M alpha w1 w2 : ℝ) :
    chiPaper M alpha w1 w2 =
      4 * Real.pi *
        (2 * w1 * (M - w1 / 2) + 2 * w2 * (M - w2 / 2) -
          2 * (w1 + w2) * (M - (w1 + w2) / 2) -
          ((M - w1) / 2) * Real.sqrt (4 * (M - w1) ^ 2 - alpha) -
          ((M - w2) / 2) * Real.sqrt (4 * (M - w2) ^ 2 - alpha) +
          ((M - (w1 + w2)) / 2) * Real.sqrt (4 * (M - (w1 + w2)) ^ 2 - alpha) +
          (M / 2) * Real.sqrt (4 * M ^ 2 - alpha)) := by
  rw [chiPaper_eq_two_mul_chiCorrected, chiCorrected_eq]
  ring

private theorem entropyPrimitive_zero_alpha {m : ℝ} (hm : 0 ≤ m) :
    entropyPrimitive 0 m = 2 * m ^ 2 := by
  rw [entropyPrimitive_def, sub_zero, show 4 * m ^ 2 = (2 * m) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]
  ring

/-- Classical (`alpha = 0`) Parikh-Wilczek correlation `chiCorrected M 0 w1 w2 = 8 pi w1 w2`
for `0 ≤ w1`, `0 ≤ w2`, and `w1 + w2 ≤ M`. -/
theorem chiCorrected_zero_alpha {M w1 w2 : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hle : w1 + w2 ≤ M) : chiCorrected M 0 w1 w2 = 8 * Real.pi * w1 * w2 := by
  rw [chiCorrected_eq_entropyPrimitive,
    entropyPrimitive_zero_alpha (by linarith),
    entropyPrimitive_zero_alpha (by linarith),
    entropyPrimitive_zero_alpha (by linarith),
    entropyPrimitive_zero_alpha (by linarith)]
  ring

/-- Classical (`alpha = 0`) value `chiPaper M 0 w1 w2 = 16 pi w1 w2` for `0 ≤ w1`, `0 ≤ w2`,
and `w1 + w2 ≤ M`. -/
theorem chiPaper_zero_alpha {M w1 w2 : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hle : w1 + w2 ≤ M) : chiPaper M 0 w1 w2 = 16 * Real.pi * w1 * w2 := by
  rw [chiPaper_eq_two_mul_chiCorrected, chiCorrected_zero_alpha hw1 hw2 hle]
  ring

/-- First-law thermodynamic derivative identity `F'(m) = 1 / (2 pi T_H(m, alpha))` for
`0 < m` and `alpha < 4 m^2`. -/
theorem hasDerivAt_entropyPrimitive_eq_inv_hawkingTemp {m alpha : ℝ} (hm : 0 < m)
    (h : alpha < 4 * m ^ 2) :
    HasDerivAt (entropyPrimitive alpha) (1 / (2 * Real.pi * hawkingTemp m alpha)) m := by
  refine (hasDerivAt_entropyPrimitive h).congr_deriv ?_
  rw [hawkingTemp_def, outerHorizon_def]
  have hs : Real.sqrt (4 * m ^ 2 - alpha) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr h)).ne'
  have hden : 2 * m + Real.sqrt (4 * m ^ 2 - alpha) ≠ 0 := by
    have := Real.sqrt_nonneg (4 * m ^ 2 - alpha)
    linarith
  field_simp [Real.pi_ne_zero, hs, hden]

/-- Continuity of `entropyPrimitive alpha` on `ℝ`. -/
theorem continuous_entropyPrimitive (alpha : ℝ) : Continuous (entropyPrimitive alpha) := by
  have heq : entropyPrimitive alpha =
      fun m : ℝ ↦ m ^ 2 + (m / 2) * Real.sqrt (4 * m ^ 2 - alpha) :=
    funext (entropyPrimitive_def alpha)
  rw [heq]
  exact (continuous_pow 2).add ((continuous_id.div_const 2).mul
    (((continuous_const.mul (continuous_pow 2)).sub continuous_const).sqrt))

/-- For `0 < alpha`, `entropyPrimitive alpha` is strictly convex on
`[peakTempMass alpha, infty)`. -/
theorem strictConvexOn_entropyPrimitive {alpha : ℝ} (ha : 0 < alpha) :
    StrictConvexOn ℝ (Set.Ici (peakTempMass alpha)) (entropyPrimitive alpha) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici _)
    (continuous_entropyPrimitive alpha).continuousOn ?_
  intro x hx y hy hxy
  rw [interior_Ici] at hx hy
  have hx_pos : 0 < x := (peakTempMass_pos ha).trans hx
  have hy_pos : 0 < y := (peakTempMass_pos ha).trans hy
  have hx_disc : alpha < 4 * x ^ 2 :=
    alpha_lt_four_mul_sq_of_remnantMass_lt ha.le ((remnantMass_lt_peakTempMass ha).trans hx)
  have hy_disc : alpha < 4 * y ^ 2 :=
    alpha_lt_four_mul_sq_of_remnantMass_lt ha.le ((remnantMass_lt_peakTempMass ha).trans hy)
  rw [(hasDerivAt_entropyPrimitive_eq_inv_hawkingTemp hx_pos hx_disc).deriv,
    (hasDerivAt_entropyPrimitive_eq_inv_hawkingTemp hy_pos hy_disc).deriv]
  have hTy_pos : 0 < hawkingTemp y alpha := hawkingTemp_pos hy_pos hy_disc
  have hT_lt : hawkingTemp y alpha < hawkingTemp x alpha :=
    strictAntiOn_hawkingTemp ha hx.le hy.le hxy
  exact one_div_lt_one_div_of_lt (mul_pos (by positivity) hTy_pos)
    (mul_lt_mul_of_pos_left hT_lt (by positivity))

/-- For `0 < alpha`, `entropyPrimitive alpha` is strictly concave on
`[remnantMass alpha, peakTempMass alpha]`. -/
theorem strictConcaveOn_entropyPrimitive {alpha : ℝ} (ha : 0 < alpha) :
    StrictConcaveOn ℝ (Set.Icc (remnantMass alpha) (peakTempMass alpha))
      (entropyPrimitive alpha) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _)
    (continuous_entropyPrimitive alpha).continuousOn ?_
  intro x hx y hy hxy
  rw [interior_Icc] at hx hy
  have hx_pos : 0 < x := (remnantMass_pos ha).trans hx.1
  have hy_pos : 0 < y := (remnantMass_pos ha).trans hy.1
  have hx_disc : alpha < 4 * x ^ 2 := alpha_lt_four_mul_sq_of_remnantMass_lt ha.le hx.1
  have hy_disc : alpha < 4 * y ^ 2 := alpha_lt_four_mul_sq_of_remnantMass_lt ha.le hy.1
  rw [(hasDerivAt_entropyPrimitive_eq_inv_hawkingTemp hx_pos hx_disc).deriv,
    (hasDerivAt_entropyPrimitive_eq_inv_hawkingTemp hy_pos hy_disc).deriv]
  have hTx_pos : 0 < hawkingTemp x alpha := hawkingTemp_pos hx_pos hx_disc
  have hT_lt : hawkingTemp x alpha < hawkingTemp y alpha :=
    strictMonoOn_hawkingTemp ha ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy
  exact one_div_lt_one_div_of_lt (mul_pos (by positivity) hTx_pos)
    (mul_lt_mul_of_pos_left hT_lt (by positivity))

private theorem secondDiff_pos_of_strictConvexOn {s : Set ℝ} {F : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ s F) {M w1 w2 : ℝ} (hlo : M - w1 - w2 ∈ s) (hhi : M ∈ s)
    (hw1 : 0 < w1) (hw2 : 0 < w2) :
    0 < F M - F (M - w1) - F (M - w2) + F (M - w1 - w2) := by
  have hne : M ≠ M - w1 - w2 := by linarith
  let a : ℝ := w2 / (w1 + w2)
  let b : ℝ := w1 / (w1 + w2)
  have hw12 : 0 < w1 + w2 := by linarith
  have ha_pos : 0 < a := div_pos hw2 hw12
  have hb_pos : 0 < b := div_pos hw1 hw12
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hw12.ne']; ring
  have hpt1 : a * M + b * (M - w1 - w2) = M - w1 := by
    dsimp [a, b]; field_simp [hw12.ne']; ring
  have hpt2 : b * M + a * (M - w1 - w2) = M - w2 := by
    dsimp [a, b]; field_simp [hw12.ne']; ring
  have hlt1 := hconv.2 hhi hlo hne ha_pos hb_pos hab
  have hlt2 := hconv.2 hhi hlo hne hb_pos ha_pos (by linarith)
  simp only [smul_eq_mul] at hlt1 hlt2
  rw [hpt1] at hlt1
  rw [hpt2] at hlt2
  have hsum1 : a * F M + b * F M = F M := by rw [← add_mul, hab, one_mul]
  have hsum2 : b * F (M - w1 - w2) + a * F (M - w1 - w2) = F (M - w1 - w2) := by
    rw [← add_mul, add_comm b a, hab, one_mul]
  linarith

private theorem secondDiff_neg_of_strictConcaveOn {s : Set ℝ} {F : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ s F) {M w1 w2 : ℝ} (hlo : M - w1 - w2 ∈ s) (hhi : M ∈ s)
    (hw1 : 0 < w1) (hw2 : 0 < w2) :
    F M - F (M - w1) - F (M - w2) + F (M - w1 - w2) < 0 := by
  have h := secondDiff_pos_of_strictConvexOn hconc.neg hlo hhi hw1 hw2
  simp only [Pi.neg_apply] at h
  linarith

/-- In the super-peak negative-heat-capacity regime `peakTempMass alpha ≤ M - w1 - w2`,
emitted particles with `0 < w1`, `0 < w2` are positively correlated (`chiCorrected > 0`),
demonstrating non-thermal radiation. -/
theorem chiCorrected_pos_of_superPeak {M alpha w1 w2 : ℝ} (ha : 0 < alpha)
    (hlo : peakTempMass alpha ≤ M - w1 - w2) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    0 < chiCorrected M alpha w1 w2 := by
  rw [chiCorrected_eq_entropyPrimitive]
  have hmem_hi : M ∈ Set.Ici (peakTempMass alpha) := by
    change peakTempMass alpha ≤ M
    linarith
  exact mul_pos (by positivity)
    (secondDiff_pos_of_strictConvexOn (strictConvexOn_entropyPrimitive ha) hlo hmem_hi hw1 hw2)

/-- Positive pair correlation `0 < chiPaper` in the super-peak regime
`peakTempMass alpha ≤ M - w1 - w2`. -/
theorem chiPaper_pos_of_superPeak {M alpha w1 w2 : ℝ} (ha : 0 < alpha)
    (hlo : peakTempMass alpha ≤ M - w1 - w2) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    0 < chiPaper M alpha w1 w2 := by
  rw [chiPaper_eq_two_mul_chiCorrected]
  exact mul_pos (by norm_num) (chiCorrected_pos_of_superPeak ha hlo hw1 hw2)

/-- In the sub-peak positive-heat-capacity regime `remnantMass alpha ≤ M - w1 - w2` and
`M ≤ peakTempMass alpha`, emitted particles with `0 < w1`, `0 < w2` are negatively correlated
(`chiCorrected < 0`), still proving non-thermal emission. -/
theorem chiCorrected_neg_of_subPeak {M alpha w1 w2 : ℝ} (ha : 0 < alpha)
    (hlo : remnantMass alpha ≤ M - w1 - w2) (hhi : M ≤ peakTempMass alpha)
    (hw1 : 0 < w1) (hw2 : 0 < w2) : chiCorrected M alpha w1 w2 < 0 := by
  rw [chiCorrected_eq_entropyPrimitive]
  have hmem_lo : M - w1 - w2 ∈ Set.Icc (remnantMass alpha) (peakTempMass alpha) :=
    ⟨hlo, by linarith⟩
  have hmem_hi : M ∈ Set.Icc (remnantMass alpha) (peakTempMass alpha) :=
    ⟨by linarith, hhi⟩
  exact mul_neg_of_pos_of_neg (by positivity)
    (secondDiff_neg_of_strictConcaveOn (strictConcaveOn_entropyPrimitive ha)
      hmem_lo hmem_hi hw1 hw2)

/-- Negative pair correlation `chiPaper < 0` in the sub-peak regime
`remnantMass alpha ≤ M - w1 - w2` and `M ≤ peakTempMass alpha`. -/
theorem chiPaper_neg_of_subPeak {M alpha w1 w2 : ℝ} (ha : 0 < alpha)
    (hlo : remnantMass alpha ≤ M - w1 - w2) (hhi : M ≤ peakTempMass alpha)
    (hw1 : 0 < w1) (hw2 : 0 < w2) : chiPaper M alpha w1 w2 < 0 := by
  rw [chiPaper_eq_two_mul_chiCorrected]
  exact mul_neg_of_pos_of_neg (by norm_num) (chiCorrected_neg_of_subPeak ha hlo hhi hw1 hw2)

end Papers.arxiv_2407_19268

end

end
