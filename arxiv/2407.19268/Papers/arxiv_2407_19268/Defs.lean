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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Shared Definitions for GUP-Corrected Schwarzschild Black Hole and Hawking Tunneling

Core definitions and basic algebraic and analytic APIs for the Generalized Uncertainty Principle
(GUP) inequality, the GUP-corrected Schwarzschild lapse function, inner and outer horizons,
Bekenstein-Hawking horizon entropy, Parikh-Wilczek tunneling action and probability, and Hawking
temperature.

## Main declarations

* `Papers.«arxiv-2407.19268».gupLowerBound`, `Papers.«arxiv-2407.19268».SatisfiesGUP`,
  `Papers.«arxiv-2407.19268».gup_min_uncertainty`,
  `Papers.«arxiv-2407.19268».gup_min_uncertainty_attained`,
  `Papers.«arxiv-2407.19268».gup_sInf_uncertainty`.
* `Papers.«arxiv-2407.19268».schwarzschildLapse`, `Papers.«arxiv-2407.19268».gupFullLapse`,
  `Papers.«arxiv-2407.19268».gupLapse`,
  `Papers.«arxiv-2407.19268».gupFullLapse_sub_gupLapse_isBigO`.
* `Papers.«arxiv-2407.19268».innerHorizon`, `Papers.«arxiv-2407.19268».outerHorizon`,
  `Papers.«arxiv-2407.19268».gupLapse_eq_zero_iff`,
  `Papers.«arxiv-2407.19268».gupLapse_factorization`,
  `Papers.«arxiv-2407.19268».hasDerivAt_gupLapse`,
  `Papers.«arxiv-2407.19268».hasDerivAt_outerHorizon`.
* `Papers.«arxiv-2407.19268».entropyPrimitive`,
  `Papers.«arxiv-2407.19268».bekensteinHawkingEntropy`, `Papers.«arxiv-2407.19268».deltaSBH`,
  `Papers.«arxiv-2407.19268».imActionCorrected`, `Papers.«arxiv-2407.19268».imActionPaper`,
  `Papers.«arxiv-2407.19268».tunnelingProbCorrected`,
  `Papers.«arxiv-2407.19268».tunnelingProbPaper`, `Papers.«arxiv-2407.19268».hawkingTemp`,
  `Papers.«arxiv-2407.19268».hawkingTempPaper`.

## Source correspondence

* `main.tex` (`arXiv:2407.19268v1`):
  - Section `\ref{1}`, lines 92--99: `gupLowerBound`, `SatisfiesGUP`, `gup_min_uncertainty`,
    `gup_sInf_uncertainty`.
  - Section `\ref{1}`, lines 103--125 (`\label{gup}`, `\label{event}`, `\label{eq:inner}`,
    `\label{eq:outer}`): `schwarzschildLapse`, `gupFullLapse`, `gupLapse`, `innerHorizon`,
    `outerHorizon`, `gupLapse_eq_zero_iff`.
  - Section `\ref{2}`, lines 167--196 (`\label{proba}`, `\label{Im}`, `\label{final}`,
    `\label{haw}`): `bekensteinHawkingEntropy`, `deltaSBH`, `imActionCorrected`, `imActionPaper`,
    `tunnelingProbCorrected`, `tunnelingProbPaper`, `hawkingTemp`, `hawkingTempPaper`.

## Formalization notes

* `\label{eq:inner}` and `\label{eq:outer}` write `\sqrt{4M - \alpha}` in place of
  `\sqrt{4M^2 - \alpha}`; `innerHorizon` and `outerHorizon` use `\sqrt{4M^2 - \alpha}` in
  agreement with all subsequent sections and the roots of `gupLapse`.
* `\label{Im}`, `\label{final}`, and `\label{haw}` carry an extra factor of `2` in `Im S`
  (and hence `1/2` in `T_H`), breaking `\Gamma = e^{\Delta S_{BH}}`; both the corrected
  half-contour expressions (`imActionCorrected`, `tunnelingProbCorrected`, `hawkingTemp`) and
  the paper's expressions (`imActionPaper`, `tunnelingProbPaper`, `hawkingTempPaper`) are
  recorded here with explicit comparison lemmas.
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2407_19268

/-! ### 1. Generalized Uncertainty Principle and Minimal Length -/

/-- Right-hand side of the quadratic Generalized Uncertainty Principle (GUP):
`(hbar / 2) * (1 + alpha * lP ^ 2 * (dp ^ 2 / hbar ^ 2))`. -/
def gupLowerBound (hbar lP alpha dp : ℝ) : ℝ :=
  (hbar / 2) * (1 + alpha * lP ^ 2 * (dp ^ 2 / hbar ^ 2))

/-- Definitional equation for `gupLowerBound`. -/
theorem gupLowerBound_def (hbar lP alpha dp : ℝ) :
    gupLowerBound hbar lP alpha dp =
      (hbar / 2) * (1 + alpha * lP ^ 2 * (dp ^ 2 / hbar ^ 2)) := by
  rfl

/-- At `alpha = 0`, the GUP lower bound reduces to the Heisenberg bound `hbar / 2`. -/
@[simp, grind =]
theorem gupLowerBound_zero_alpha (hbar lP dp : ℝ) :
    gupLowerBound hbar lP 0 dp = hbar / 2 := by
  simp [gupLowerBound]

/-- Predicate expressing that uncertainties `(dx, dp)` satisfy the GUP inequality
`gupLowerBound hbar lP alpha dp ≤ dx * dp`. -/
def SatisfiesGUP (hbar lP alpha dx dp : ℝ) : Prop :=
  gupLowerBound hbar lP alpha dp ≤ dx * dp

/-- Equivalence characterizing `SatisfiesGUP`. -/
@[simp, grind =]
theorem satisfiesGUP_iff (hbar lP alpha dx dp : ℝ) :
    SatisfiesGUP hbar lP alpha dx dp ↔ gupLowerBound hbar lP alpha dp ≤ dx * dp :=
  Iff.rfl

/-- Any position uncertainty `dx` paired with positive momentum uncertainty `dp > 0` satisfying
the GUP inequality for `hbar > 0`, `lP > 0`, `alpha > 0` satisfies `sqrt alpha * lP ≤ dx`. -/
theorem gup_min_uncertainty {hbar lP alpha dx dp : ℝ} (hh : 0 < hbar) (hl : 0 < lP)
    (ha : 0 < alpha) (hp : 0 < dp) (hgup : SatisfiesGUP hbar lP alpha dx dp) :
    Real.sqrt alpha * lP ≤ dx := by
  rw [satisfiesGUP_iff, gupLowerBound_def] at hgup
  have hsq : 0 ≤ (hbar - Real.sqrt alpha * lP * dp) ^ 2 := sq_nonneg _
  have h_alpha : Real.sqrt alpha ^ 2 = alpha := Real.sq_sqrt ha.le
  have h_sq_prod : (Real.sqrt alpha * lP * dp) ^ 2 = alpha * lP ^ 2 * dp ^ 2 := by
    rw [mul_pow, mul_pow, h_alpha]
  have h_diff :
      Real.sqrt alpha * lP * dp ≤
        (hbar / 2) * (1 + alpha * lP ^ 2 * (dp ^ 2 / hbar ^ 2)) := by
    have hmul : 2 * hbar * (Real.sqrt alpha * lP * dp) ≤
        hbar ^ 2 + alpha * lP ^ 2 * dp ^ 2 := by
      nlinarith [hsq, h_sq_prod]
    have hpos : 0 < 2 * hbar := by positivity
    calc
      Real.sqrt alpha * lP * dp
          = (2 * hbar * (Real.sqrt alpha * lP * dp)) / (2 * hbar) := by
            field_simp [hh.ne']
      _ ≤ (hbar ^ 2 + alpha * lP ^ 2 * dp ^ 2) / (2 * hbar) := by
            gcongr
      _ = (hbar / 2) * (1 + alpha * lP ^ 2 * (dp ^ 2 / hbar ^ 2)) := by
            field_simp [hh.ne']
  have hle : Real.sqrt alpha * lP * dp ≤ dx * dp := h_diff.trans hgup
  exact le_of_mul_le_mul_right hle hp

/-- The minimal position uncertainty `sqrt alpha * lP` is attained at
`dp = hbar / (sqrt alpha * lP)`. -/
theorem gup_min_uncertainty_attained {hbar lP alpha : ℝ} (hh : 0 < hbar) (hl : 0 < lP)
    (ha : 0 < alpha) :
    SatisfiesGUP hbar lP alpha (Real.sqrt alpha * lP) (hbar / (Real.sqrt alpha * lP)) ∧
      gupLowerBound hbar lP alpha (hbar / (Real.sqrt alpha * lP)) =
        (Real.sqrt alpha * lP) * (hbar / (Real.sqrt alpha * lP)) := by
  have hsa : 0 < Real.sqrt alpha := Real.sqrt_pos.mpr ha
  have hden : Real.sqrt alpha * lP ≠ 0 := mul_ne_zero hsa.ne' hl.ne'
  have h_alpha : Real.sqrt alpha ^ 2 = alpha := Real.sq_sqrt ha.le
  have heq :
      gupLowerBound hbar lP alpha (hbar / (Real.sqrt alpha * lP)) =
        (Real.sqrt alpha * lP) * (hbar / (Real.sqrt alpha * lP)) := by
    rw [gupLowerBound_def]
    field_simp [hh.ne', hden]
    nlinarith [h_alpha]
  exact ⟨by rw [satisfiesGUP_iff, heq], heq⟩

/-- The infimum of all GUP-admissible position uncertainties `dx` over `dp > 0` equals
`sqrt alpha * lP`. -/
theorem gup_sInf_uncertainty {hbar lP alpha : ℝ} (hh : 0 < hbar) (hl : 0 < lP)
    (ha : 0 < alpha) :
    sInf {dx : ℝ | ∃ dp : ℝ, 0 < dp ∧ SatisfiesGUP hbar lP alpha dx dp} =
      Real.sqrt alpha * lP := by
  have hsa : 0 < Real.sqrt alpha := Real.sqrt_pos.mpr ha
  have hmem : Real.sqrt alpha * lP ∈
      {dx : ℝ | ∃ dp : ℝ, 0 < dp ∧ SatisfiesGUP hbar lP alpha dx dp} :=
    ⟨hbar / (Real.sqrt alpha * lP), by positivity,
      (gup_min_uncertainty_attained hh hl ha).1⟩
  have hlb : ∀ dx ∈ {dx : ℝ | ∃ dp : ℝ, 0 < dp ∧ SatisfiesGUP hbar lP alpha dx dp},
      Real.sqrt alpha * lP ≤ dx := by
    rintro dx ⟨dp, hdp, hgup⟩
    exact gup_min_uncertainty hh hl ha hdp hgup
  exact le_antisymm (csInf_le ⟨Real.sqrt alpha * lP, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-- Natural-units (`hbar = 1`, `lP = 1`) specialization of the minimal position uncertainty. -/
theorem gup_naturalUnits_min {alpha dx dp : ℝ} (ha : 0 < alpha) (hp : 0 < dp)
    (hgup : SatisfiesGUP 1 1 alpha dx dp) : Real.sqrt alpha ≤ dx := by
  simpa using gup_min_uncertainty one_pos one_pos ha hp hgup

/-! ### 2. Schwarzschild and GUP-Corrected Lapse Functions -/

/-- Classical Schwarzschild lapse function `f(r) = 1 - 2 G M / r`. -/
def schwarzschildLapse (G M r : ℝ) : ℝ :=
  1 - 2 * G * M / r

/-- Definitional equation for `schwarzschildLapse`. -/
theorem schwarzschildLapse_def (G M r : ℝ) :
    schwarzschildLapse G M r = 1 - 2 * G * M / r := by
  rfl

/-- Full GUP-corrected Schwarzschild lapse function prior to `O(r^-3)` truncation:
`(1 - 2 G M / r) * (1 + alpha / (4 r^2) + alpha^2 / (8 r^4))`. -/
def gupFullLapse (G M alpha r : ℝ) : ℝ :=
  (1 - 2 * G * M / r) * (1 + alpha / (4 * r ^ 2) + alpha ^ 2 / (8 * r ^ 4))

/-- Definitional equation for `gupFullLapse`. -/
theorem gupFullLapse_def (G M alpha r : ℝ) :
    gupFullLapse G M alpha r =
      (1 - 2 * G * M / r) * (1 + alpha / (4 * r ^ 2) + alpha ^ 2 / (8 * r ^ 4)) := by
  rfl

/-- Truncated GUP-corrected Schwarzschild lapse function in natural units (`G = 1`):
`g(r) = 1 - 2 M / r + alpha / (4 r^2)`. -/
def gupLapse (M alpha r : ℝ) : ℝ :=
  1 - 2 * M / r + alpha / (4 * r ^ 2)

/-- Definitional equation for `gupLapse`. -/
theorem gupLapse_def (M alpha r : ℝ) :
    gupLapse M alpha r = 1 - 2 * M / r + alpha / (4 * r ^ 2) := by
  rfl

/-- At `alpha = 0`, `gupLapse` reduces to the classical Schwarzschild lapse `1 - 2 M / r`. -/
@[simp, grind =]
theorem gupLapse_zero_alpha (M r : ℝ) :
    gupLapse M 0 r = schwarzschildLapse 1 M r := by
  simp [gupLapse, schwarzschildLapse]

/-- Exact algebraic remainder between the full Hong-Kim-Park GUP lapse and the truncated
metric coefficient `gupLapse`. -/
theorem gupFullLapse_sub_gupLapse_eq (M alpha r : ℝ) (hr : r ≠ 0) :
    gupFullLapse 1 M alpha r - gupLapse M alpha r =
      -(M * alpha) / (2 * r ^ 3) + alpha ^ 2 / (8 * r ^ 4) -
        M * alpha ^ 2 / (4 * r ^ 5) := by
  rw [gupFullLapse_def, gupLapse_def]
  field_simp [hr]
  ring

/-- The truncation difference `gupFullLapse 1 M alpha r - gupLapse M alpha r` is `O(r^-3)`
as `r → ∞`. -/
theorem gupFullLapse_sub_gupLapse_isBigO (M alpha : ℝ) :
    (fun r : ℝ ↦ gupFullLapse 1 M alpha r - gupLapse M alpha r) =O[atTop]
      (fun r : ℝ ↦ r ^ (-3 : ℤ)) := by
  let C : ℝ := |-(M * alpha) / 2| + |alpha ^ 2 / 8| + |M * alpha ^ 2 / 4|
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hr_ne : r ≠ 0 := hr_pos.ne'
  rw [gupFullLapse_sub_gupLapse_eq M alpha r hr_ne]
  have hz3 : r ^ (-3 : ℤ) = (r ^ 3)⁻¹ := by simp [zpow_neg]
  have hnorm3 : ‖r ^ (-3 : ℤ)‖ = (r ^ 3)⁻¹ := by
    rw [hz3, Real.norm_of_nonneg (by positivity)]
  rw [hnorm3, Real.norm_eq_abs]
  have h4 : (r ^ 4)⁻¹ ≤ (r ^ 3)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hr (by norm_num))
  have h5 : (r ^ 5)⁻¹ ≤ (r ^ 3)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hr (by norm_num))
  calc
    |-(M * alpha) / (2 * r ^ 3) + alpha ^ 2 / (8 * r ^ 4) - M * alpha ^ 2 / (4 * r ^ 5)|
        ≤ |-(M * alpha) / (2 * r ^ 3) + alpha ^ 2 / (8 * r ^ 4)| +
          |M * alpha ^ 2 / (4 * r ^ 5)| := abs_sub _ _
    _ ≤ |-(M * alpha) / (2 * r ^ 3)| + |alpha ^ 2 / (8 * r ^ 4)| +
          |M * alpha ^ 2 / (4 * r ^ 5)| := by
        gcongr; exact abs_add_le _ _
    _ = |-(M * alpha) / 2| * (r ^ 3)⁻¹ + |alpha ^ 2 / 8| * (r ^ 4)⁻¹ +
          |M * alpha ^ 2 / 4| * (r ^ 5)⁻¹ := by
        simp [div_eq_mul_inv, abs_mul, abs_of_pos hr_pos]
        ring_nf
    _ ≤ |-(M * alpha) / 2| * (r ^ 3)⁻¹ + |alpha ^ 2 / 8| * (r ^ 3)⁻¹ +
          |M * alpha ^ 2 / 4| * (r ^ 3)⁻¹ := by
        gcongr
    _ = C * (r ^ 3)⁻¹ := by dsimp [C]; ring

/-! ### 3. Inner and Outer Event Horizons -/

/-- Inner event horizon radius `r_inner = (2 M - sqrt (4 M^2 - alpha)) / 2`. -/
def innerHorizon (M alpha : ℝ) : ℝ :=
  (2 * M - Real.sqrt (4 * M ^ 2 - alpha)) / 2

/-- Outer event horizon radius `r_outer = (2 M + sqrt (4 M^2 - alpha)) / 2`. -/
def outerHorizon (M alpha : ℝ) : ℝ :=
  (2 * M + Real.sqrt (4 * M ^ 2 - alpha)) / 2

/-- Definitional equation for `innerHorizon`. -/
theorem innerHorizon_def (M alpha : ℝ) :
    innerHorizon M alpha = (2 * M - Real.sqrt (4 * M ^ 2 - alpha)) / 2 := by
  rfl

/-- Definitional equation for `outerHorizon`. -/
theorem outerHorizon_def (M alpha : ℝ) :
    outerHorizon M alpha = (2 * M + Real.sqrt (4 * M ^ 2 - alpha)) / 2 := by
  rfl

/-- At `alpha = 0` and `0 ≤ M`, `innerHorizon M 0 = 0`. -/
@[simp, grind =]
theorem innerHorizon_zero_alpha {M : ℝ} (hM : 0 ≤ M) :
    innerHorizon M 0 = 0 := by
  rw [innerHorizon_def, sub_zero, show 4 * M ^ 2 = (2 * M) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]
  ring

/-- At `alpha = 0` and `0 ≤ M`, `outerHorizon M 0 = 2 * M`. -/
@[simp, grind =]
theorem outerHorizon_zero_alpha {M : ℝ} (hM : 0 ≤ M) :
    outerHorizon M 0 = 2 * M := by
  rw [outerHorizon_def, sub_zero, show 4 * M ^ 2 = (2 * M) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]
  ring

/-- Vieta sum identity `r_inner + r_outer = 2 M`. -/
theorem innerHorizon_add_outerHorizon (M alpha : ℝ) :
    innerHorizon M alpha + outerHorizon M alpha = 2 * M := by
  rw [innerHorizon_def, outerHorizon_def]; ring

/-- Horizon separation `r_outer - r_inner = sqrt (4 M^2 - alpha)`. -/
theorem outerHorizon_sub_innerHorizon (M alpha : ℝ) :
    outerHorizon M alpha - innerHorizon M alpha = Real.sqrt (4 * M ^ 2 - alpha) := by
  rw [outerHorizon_def, innerHorizon_def]; ring

/-- Vieta product identity `r_inner * r_outer = alpha / 4` when `alpha ≤ 4 M^2`. -/
theorem innerHorizon_mul_outerHorizon {M alpha : ℝ} (h : alpha ≤ 4 * M ^ 2) :
    innerHorizon M alpha * outerHorizon M alpha = alpha / 4 := by
  rw [innerHorizon_def, outerHorizon_def]
  have hsq : Real.sqrt (4 * M ^ 2 - alpha) ^ 2 = 4 * M ^ 2 - alpha :=
    Real.sq_sqrt (sub_nonneg.mpr h)
  linarith [hsq, show (2 * M - Real.sqrt (4 * M ^ 2 - alpha)) / 2 *
    ((2 * M + Real.sqrt (4 * M ^ 2 - alpha)) / 2) =
    (4 * M ^ 2 - Real.sqrt (4 * M ^ 2 - alpha) ^ 2) / 4 by ring]

/-- Weak ordering `innerHorizon M alpha ≤ outerHorizon M alpha`. -/
theorem innerHorizon_le_outerHorizon (M alpha : ℝ) :
    innerHorizon M alpha ≤ outerHorizon M alpha := by
  rw [innerHorizon_def, outerHorizon_def]
  have hnn : 0 ≤ Real.sqrt (4 * M ^ 2 - alpha) := Real.sqrt_nonneg _
  linarith

/-- Strict ordering `innerHorizon M alpha < outerHorizon M alpha` for `alpha < 4 M^2`. -/
theorem innerHorizon_lt_outerHorizon {M alpha : ℝ} (h : alpha < 4 * M ^ 2) :
    innerHorizon M alpha < outerHorizon M alpha := by
  rw [innerHorizon_def, outerHorizon_def]
  have hpos : 0 < Real.sqrt (4 * M ^ 2 - alpha) := Real.sqrt_pos.mpr (sub_pos.mpr h)
  linarith

/-- Lower bound `M ≤ outerHorizon M alpha`. -/
theorem le_outerHorizon (M alpha : ℝ) : M ≤ outerHorizon M alpha := by
  rw [outerHorizon_def]
  have hnn : 0 ≤ Real.sqrt (4 * M ^ 2 - alpha) := Real.sqrt_nonneg _
  linarith

/-- Positivity of `outerHorizon` whenever `0 < M`. -/
theorem outerHorizon_pos {M : ℝ} (hM : 0 < M) (alpha : ℝ) :
    0 < outerHorizon M alpha :=
  hM.trans_le (le_outerHorizon M alpha)

/-- Positivity of `innerHorizon` when `0 < M`, `0 < alpha`, and `alpha ≤ 4 M^2`. -/
theorem innerHorizon_pos {M alpha : ℝ} (hM : 0 < M) (ha : 0 < alpha)
    (h : alpha ≤ 4 * M ^ 2) : 0 < innerHorizon M alpha := by
  have hmul : innerHorizon M alpha * outerHorizon M alpha = alpha / 4 :=
    innerHorizon_mul_outerHorizon h
  have hout : 0 < outerHorizon M alpha := outerHorizon_pos hM alpha
  nlinarith [div_pos ha (by norm_num : (0 : ℝ) < 4)]

/-- Factorization of `gupLapse M alpha r` in terms of `innerHorizon` and `outerHorizon`. -/
theorem gupLapse_factorization {M alpha r : ℝ} (hr : r ≠ 0) (h : alpha ≤ 4 * M ^ 2) :
    gupLapse M alpha r =
      (r - innerHorizon M alpha) * (r - outerHorizon M alpha) / r ^ 2 := by
  rw [gupLapse_def]
  have hsum : innerHorizon M alpha + outerHorizon M alpha = 2 * M :=
    innerHorizon_add_outerHorizon M alpha
  have hmul : innerHorizon M alpha * outerHorizon M alpha = alpha / 4 :=
    innerHorizon_mul_outerHorizon h
  calc
    1 - 2 * M / r + alpha / (4 * r ^ 2)
        = (r ^ 2 - (2 * M) * r + alpha / 4) / r ^ 2 := by
          field_simp [hr]
    _ = (r ^ 2 - (innerHorizon M alpha + outerHorizon M alpha) * r +
          innerHorizon M alpha * outerHorizon M alpha) / r ^ 2 := by
          rw [hsum, hmul]
    _ = (r - innerHorizon M alpha) * (r - outerHorizon M alpha) / r ^ 2 := by ring

/-- Exact horizon equation: for `r ≠ 0` and `alpha ≤ 4 M^2`, `gupLapse M alpha r = 0` iff
`r = innerHorizon M alpha` or `r = outerHorizon M alpha`. -/
theorem gupLapse_eq_zero_iff {M alpha r : ℝ} (hr : r ≠ 0) (h : alpha ≤ 4 * M ^ 2) :
    gupLapse M alpha r = 0 ↔ r = innerHorizon M alpha ∨ r = outerHorizon M alpha := by
  rw [gupLapse_factorization hr h, div_eq_zero_iff]
  simp [pow_eq_zero_iff (by norm_num : 2 ≠ 0), hr, mul_eq_zero, sub_eq_zero]

/-- `gupLapse` vanishes at the outer horizon when `0 < M` and `alpha ≤ 4 M^2`. -/
theorem gupLapse_outerHorizon {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2) :
    gupLapse M alpha (outerHorizon M alpha) = 0 :=
  (gupLapse_eq_zero_iff (outerHorizon_pos hM alpha).ne' h).mpr (Or.inr rfl)

/-- `gupLapse` vanishes at the inner horizon when `0 < M`, `0 < alpha`, and `alpha ≤ 4 M^2`. -/
theorem gupLapse_innerHorizon {M alpha : ℝ} (hM : 0 < M) (ha : 0 < alpha)
    (h : alpha ≤ 4 * M ^ 2) : gupLapse M alpha (innerHorizon M alpha) = 0 :=
  (gupLapse_eq_zero_iff (innerHorizon_pos hM ha h).ne' h).mpr (Or.inl rfl)

/-- Positivity of `gupLapse M alpha r` in the exterior region `outerHorizon M alpha < r`. -/
theorem gupLapse_pos_of_gt_outerHorizon {M alpha r : ℝ} (hM : 0 < M)
    (h : alpha ≤ 4 * M ^ 2) (hr : outerHorizon M alpha < r) :
    0 < gupLapse M alpha r := by
  have hr_pos : 0 < r := (outerHorizon_pos hM alpha).trans hr
  rw [gupLapse_factorization hr_pos.ne' h]
  have h1 : 0 < r - innerHorizon M alpha :=
    sub_pos.mpr ((innerHorizon_le_outerHorizon M alpha).trans_lt hr)
  have h2 : 0 < r - outerHorizon M alpha := sub_pos.mpr hr
  exact div_pos (mul_pos h1 h2) (pow_pos hr_pos 2)

/-- Negativity of `gupLapse M alpha r` in the inter-horizon region
`innerHorizon M alpha < r < outerHorizon M alpha` (when `0 < innerHorizon` or `0 ≤ r`). -/
theorem gupLapse_neg_of_mem_Ioo {M alpha r : ℝ} (hr_ne : r ≠ 0) (h : alpha ≤ 4 * M ^ 2)
    (hlo : innerHorizon M alpha < r) (hhi : r < outerHorizon M alpha) :
    gupLapse M alpha r < 0 := by
  rw [gupLapse_factorization hr_ne h]
  have h1 : 0 < r - innerHorizon M alpha := sub_pos.mpr hlo
  have h2 : r - outerHorizon M alpha < 0 := sub_neg.mpr hhi
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) (sq_pos_of_ne_zero hr_ne)

/-- Exact formula `1 - gupLapse M alpha r = 2 M / r - alpha / (4 r^2)`. -/
theorem one_sub_gupLapse_eq (M alpha r : ℝ) :
    1 - gupLapse M alpha r = 2 * M / r - alpha / (4 * r ^ 2) := by
  rw [gupLapse_def]; ring

/-- Positivity of `1 - gupLapse M alpha r` for `0 < M` and `alpha / (8 M) < r` (with `0 < r`). -/
theorem one_sub_gupLapse_pos_of_gt {M alpha r : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hgt : alpha / (8 * M) < r) : 0 < 1 - gupLapse M alpha r := by
  rw [one_sub_gupLapse_eq]
  have h1 : alpha < 8 * M * r := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * M)).mp hgt
    linarith
  have heq : 2 * M / r - alpha / (4 * r ^ 2) = (8 * M * r - alpha) / (4 * r ^ 2) := by
    field_simp [hr.ne']; ring
  rw [heq]
  exact div_pos (sub_pos.mpr h1) (by positivity)

/-- In the sub-extremal or extremal regime `alpha ≤ 4 M^2` with `0 < M`, the strict inequality
`alpha / (8 M) < outerHorizon M alpha` holds, so `1 - gupLapse M alpha r > 0` across the entire
region `outerHorizon M alpha ≤ r` (and in a neighborhood of the outer horizon). -/
theorem alpha_div_eight_mul_lt_outerHorizon {M alpha : ℝ} (hM : 0 < M)
    (h : alpha ≤ 4 * M ^ 2) : alpha / (8 * M) < outerHorizon M alpha := by
  have h1 : alpha / (8 * M) ≤ M / 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * M)]
    linarith
  have h2 : M / 2 < M := by linarith
  exact h1.trans_lt (h2.trans_le (le_outerHorizon M alpha))

/-- Derivative of `gupLapse M alpha` with respect to `r` for `r ≠ 0`. -/
theorem hasDerivAt_gupLapse (M alpha : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (gupLapse M alpha) (2 * M / r ^ 2 - alpha / (2 * r ^ 3)) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ)) 0 r := hasDerivAt_const r 1
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * M * x⁻¹) (2 * M * (-1 * (r ^ 2)⁻¹)) r := by
    simpa using (hasDerivAt_inv hr).const_mul (2 * M)
  have h3 : HasDerivAt (fun x : ℝ ↦ (alpha / 4) * (x ^ 2)⁻¹)
      ((alpha / 4) * (-(2 * r * 1) / (r ^ 2) ^ 2)) r := by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r * 1) r := by
      simpa using (hasDerivAt_pow 2 r)
    exact (hsq.inv (pow_ne_zero 2 hr)).const_mul (alpha / 4)
  have hcomb := (h1.sub h2).add h3
  have hfun : gupLapse M alpha =ᶠ[𝓝 r]
      (((fun _ : ℝ ↦ (1 : ℝ)) - (fun x : ℝ ↦ 2 * M * x⁻¹)) +
        (fun x : ℝ ↦ (alpha / 4) * (x ^ 2)⁻¹)) :=
    Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, gupLapse_def]; ring
  refine (hcomb.congr_of_eventuallyEq hfun).congr_deriv ?_
  field_simp [hr]
  ring

/-- Value of the radial derivative of `gupLapse M alpha` at the outer horizon `outerHorizon M alpha`
when `0 < M` and `alpha ≤ 4 M^2`. -/
theorem deriv_gupLapse_outerHorizon {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2) :
    2 * M / outerHorizon M alpha ^ 2 - alpha / (2 * outerHorizon M alpha ^ 3) =
      4 * Real.sqrt (4 * M ^ 2 - alpha) /
        (2 * M + Real.sqrt (4 * M ^ 2 - alpha)) ^ 2 := by
  set r := outerHorizon M alpha with hr_def
  have hr : r ≠ 0 := (outerHorizon_pos hM alpha).ne'
  have hzero : 4 * r ^ 2 - 8 * M * r + alpha = 0 := by
    have hz := gupLapse_outerHorizon hM h
    rw [← hr_def, gupLapse_def] at hz
    have hmul : 4 * r ^ 2 - 8 * M * r + alpha =
        4 * r ^ 2 * (1 - 2 * M / r + alpha / (4 * r ^ 2)) := by
      field_simp [hr]; ring
    rw [hmul, hz, mul_zero]
  have hsqrt : Real.sqrt (4 * M ^ 2 - alpha) = 2 * r - 2 * M := by
    rw [hr_def, outerHorizon_def]; ring
  rw [hsqrt]
  have hden : 2 * M + (2 * r - 2 * M) = 2 * r := by ring
  rw [hden]
  have hdiff : 2 * M / r ^ 2 - alpha / (2 * r ^ 3) - 4 * (2 * r - 2 * M) / (2 * r) ^ 2 =
      (4 * r ^ 2 - 8 * M * r + alpha) / (-2 * r ^ 3) := by
    field_simp [hr]; ring
  exact sub_eq_zero.mp (by rw [hdiff, hzero, zero_div])

/-! ### 4. Horizon Entropy, Parikh-Wilczek Tunneling Action, and Hawking Temperature -/

/-- Antiderivative primitive `F(m) = m^2 + (m / 2) * sqrt (4 m^2 - alpha)` appearing in the
Bekenstein-Hawking entropy and Parikh-Wilczek tunneling integral. -/
def entropyPrimitive (alpha m : ℝ) : ℝ :=
  m ^ 2 + (m / 2) * Real.sqrt (4 * m ^ 2 - alpha)

/-- Definitional equation for `entropyPrimitive`. -/
theorem entropyPrimitive_def (alpha m : ℝ) :
    entropyPrimitive alpha m = m ^ 2 + (m / 2) * Real.sqrt (4 * m ^ 2 - alpha) := by
  rfl

/-- Bekenstein-Hawking horizon entropy `S_BH = pi * r_outer^2` of the GUP-corrected black hole. -/
def bekensteinHawkingEntropy (M alpha : ℝ) : ℝ :=
  Real.pi * outerHorizon M alpha ^ 2

/-- Definitional equation for `bekensteinHawkingEntropy`. -/
theorem bekensteinHawkingEntropy_def (M alpha : ℝ) :
    bekensteinHawkingEntropy M alpha = Real.pi * outerHorizon M alpha ^ 2 := by
  rfl

/-- Change in Bekenstein-Hawking entropy upon emitting a shell of energy `omega`:
`Delta S_BH = S_BH(M - omega) - S_BH(M)`. -/
def deltaSBH (M alpha omega : ℝ) : ℝ :=
  bekensteinHawkingEntropy (M - omega) alpha - bekensteinHawkingEntropy M alpha

/-- Definitional equation for `deltaSBH`. -/
theorem deltaSBH_def (M alpha omega : ℝ) :
    deltaSBH M alpha omega =
      bekensteinHawkingEntropy (M - omega) alpha - bekensteinHawkingEntropy M alpha := by
  rfl

/-- Identity expressing `bekensteinHawkingEntropy M alpha` via `entropyPrimitive` for
`alpha ≤ 4 M^2`. -/
theorem bekensteinHawkingEntropy_eq_entropyPrimitive {M alpha : ℝ} (h : alpha ≤ 4 * M ^ 2) :
    bekensteinHawkingEntropy M alpha = Real.pi * (2 * entropyPrimitive alpha M - alpha / 4) := by
  rw [bekensteinHawkingEntropy_def, outerHorizon_def, entropyPrimitive_def]
  have hsq : Real.sqrt (4 * M ^ 2 - alpha) ^ 2 = 4 * M ^ 2 - alpha :=
    Real.sq_sqrt (sub_nonneg.mpr h)
  congr 1
  linarith [hsq, show ((2 * M + Real.sqrt (4 * M ^ 2 - alpha)) / 2) ^ 2 =
    (4 * M ^ 2 + 4 * M * Real.sqrt (4 * M ^ 2 - alpha) +
      Real.sqrt (4 * M ^ 2 - alpha) ^ 2) / 4 by ring]

/-- Derivative of `outerHorizon m alpha` with respect to `m` for `alpha < 4 m^2`. -/
theorem hasDerivAt_outerHorizon {m alpha : ℝ} (h : alpha < 4 * m ^ 2) :
    HasDerivAt (fun x : ℝ ↦ outerHorizon x alpha)
      ((2 * outerHorizon m alpha) / Real.sqrt (4 * m ^ 2 - alpha)) m := by
  have hpos : 0 < 4 * m ^ 2 - alpha := sub_pos.mpr h
  have hinner : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2 - alpha) (8 * m) m := by
    have h1 := ((hasDerivAt_pow 2 m).const_mul (4 : ℝ)).sub (hasDerivAt_const m alpha)
    convert h1 using 1; ring
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (4 * x ^ 2 - alpha))
      ((8 * m) / (2 * Real.sqrt (4 * m ^ 2 - alpha))) m :=
    hinner.sqrt hpos.ne'
  have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 m := by
    simpa using (hasDerivAt_id m).const_mul 2
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x + Real.sqrt (4 * x ^ 2 - alpha))
      (2 + (8 * m) / (2 * Real.sqrt (4 * m ^ 2 - alpha))) m :=
    h2x.add hsqrt
  have hdiv : HasDerivAt (fun x : ℝ ↦ (2 * x + Real.sqrt (4 * x ^ 2 - alpha)) / 2)
      ((2 + (8 * m) / (2 * Real.sqrt (4 * m ^ 2 - alpha))) / 2) m :=
    hnum.div_const 2
  have hfun : (fun x : ℝ ↦ outerHorizon x alpha) =ᶠ[𝓝 m]
      fun x : ℝ ↦ (2 * x + Real.sqrt (4 * x ^ 2 - alpha)) / 2 :=
    Filter.Eventually.of_forall fun x ↦ outerHorizon_def x alpha
  refine (hdiv.congr_of_eventuallyEq hfun).congr_deriv ?_
  have hne : Real.sqrt (4 * m ^ 2 - alpha) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hmul : Real.sqrt (4 * m ^ 2 - alpha) * (Real.sqrt (4 * m ^ 2 - alpha))⁻¹ = 1 :=
    mul_inv_cancel₀ hne
  rw [outerHorizon_def]
  simp only [div_eq_mul_inv, mul_inv]
  set s := Real.sqrt (4 * m ^ 2 - alpha)
  have hdiff : (2 + 8 * m * (2⁻¹ * s⁻¹)) * 2⁻¹ -
      2 * ((2 * m + s) * 2⁻¹) * s⁻¹ = 1 - s * s⁻¹ := by ring
  exact sub_eq_zero.mp (by rw [hdiff, hmul, sub_self])

/-- Derivative of `entropyPrimitive alpha m` with respect to `m` for `alpha < 4 m^2`,
matching the Parikh-Wilczek radial residue integrand divided by `2 * pi`. -/
theorem hasDerivAt_entropyPrimitive {m alpha : ℝ} (h : alpha < 4 * m ^ 2) :
    HasDerivAt (entropyPrimitive alpha)
      (2 * outerHorizon m alpha ^ 2 / Real.sqrt (4 * m ^ 2 - alpha)) m := by
  have hpos : 0 < 4 * m ^ 2 - alpha := sub_pos.mpr h
  have hne : Real.sqrt (4 * m ^ 2 - alpha) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hinner : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2 - alpha) (8 * m) m := by
    have h1 := ((hasDerivAt_pow 2 m).const_mul (4 : ℝ)).sub (hasDerivAt_const m alpha)
    convert h1 using 1; ring
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (4 * x ^ 2 - alpha))
      ((8 * m) / (2 * Real.sqrt (4 * m ^ 2 - alpha))) m :=
    hinner.sqrt hpos.ne'
  have hhalf : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) m := (hasDerivAt_id m).div_const 2
  have hprod := hhalf.mul hsqrt
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * m) m := by
    simpa using hasDerivAt_pow 2 m
  have htot := hsq.add hprod
  have hfun : entropyPrimitive alpha =ᶠ[𝓝 m]
      ((fun x : ℝ ↦ x ^ 2) + (fun x : ℝ ↦ x / 2) *
        fun x : ℝ ↦ Real.sqrt (4 * x ^ 2 - alpha)) :=
    Filter.Eventually.of_forall fun x ↦ entropyPrimitive_def alpha x
  refine (htot.congr_of_eventuallyEq hfun).congr_deriv ?_
  have hmul : Real.sqrt (4 * m ^ 2 - alpha) * (Real.sqrt (4 * m ^ 2 - alpha))⁻¹ = 1 :=
    mul_inv_cancel₀ hne
  rw [outerHorizon_def]
  simp only [div_eq_mul_inv, mul_inv]
  set s := Real.sqrt (4 * m ^ 2 - alpha)
  have hdiff :
      2 * m + (1 * 2⁻¹ * s + m * 2⁻¹ * (8 * m * (2⁻¹ * s⁻¹))) -
        2 * ((2 * m + s) * 2⁻¹) ^ 2 * s⁻¹ =
      (2 * m + s * 2⁻¹) * (1 - s * s⁻¹) := by ring
  exact sub_eq_zero.mp (by rw [hdiff, hmul, sub_self, mul_zero])

/-- Corrected imaginary part of the Parikh-Wilczek tunneling action (using the half-contour
semicircle residue `pi * Res`):
`Im S_corr = pi * [2 omega (M - omega/2) + (M/2) sqrt(4M^2 - alpha) - ((M-omega)/2) sqrt(...)]`. -/
def imActionCorrected (M alpha omega : ℝ) : ℝ :=
  Real.pi * (2 * omega * (M - omega / 2) + (M / 2) * Real.sqrt (4 * M ^ 2 - alpha) -
    ((M - omega) / 2) * Real.sqrt (4 * (M - omega) ^ 2 - alpha))

/-- Definitional equation for `imActionCorrected`. -/
theorem imActionCorrected_def (M alpha omega : ℝ) :
    imActionCorrected M alpha omega =
      Real.pi * (2 * omega * (M - omega / 2) + (M / 2) * Real.sqrt (4 * M ^ 2 - alpha) -
        ((M - omega) / 2) * Real.sqrt (4 * (M - omega) ^ 2 - alpha)) := by
  rfl

/-- Paper's unadjusted imaginary part of the tunneling action, equal to `2 * imActionCorrected`. -/
def imActionPaper (M alpha omega : ℝ) : ℝ :=
  2 * imActionCorrected M alpha omega

/-- Definitional equation for `imActionPaper`. -/
theorem imActionPaper_def (M alpha omega : ℝ) :
    imActionPaper M alpha omega = 2 * imActionCorrected M alpha omega := by
  rfl

/-- Explicit square-root formula for `imActionPaper` matching the doubled action formula in the
source derivation. -/
theorem imActionPaper_eq (M alpha omega : ℝ) :
    imActionPaper M alpha omega =
      2 * Real.pi * (2 * omega * (M - omega / 2) + (M / 2) * Real.sqrt (4 * M ^ 2 - alpha) -
        ((M - omega) / 2) * Real.sqrt (4 * (M - omega) ^ 2 - alpha)) := by
  rw [imActionPaper_def, imActionCorrected_def]; ring

/-- Exact identity `imActionCorrected M alpha omega = pi * (F(M) - F(M - omega))`. -/
theorem imActionCorrected_eq_sub_entropyPrimitive (M alpha omega : ℝ) :
    imActionCorrected M alpha omega =
      Real.pi * (entropyPrimitive alpha M - entropyPrimitive alpha (M - omega)) := by
  rw [imActionCorrected_def, entropyPrimitive_def, entropyPrimitive_def]
  ring

/-- Exact Bekenstein-Hawking relation
`-2 * imActionCorrected M alpha omega = deltaSBH M alpha omega`
for `alpha ≤ 4 M^2` and `alpha ≤ 4 (M - omega)^2`. -/
theorem neg_two_mul_imActionCorrected_eq_deltaSBH {M alpha omega : ℝ}
    (h1 : alpha ≤ 4 * M ^ 2) (h2 : alpha ≤ 4 * (M - omega) ^ 2) :
    -2 * imActionCorrected M alpha omega = deltaSBH M alpha omega := by
  rw [deltaSBH_def, bekensteinHawkingEntropy_eq_entropyPrimitive h1,
    bekensteinHawkingEntropy_eq_entropyPrimitive h2, imActionCorrected_eq_sub_entropyPrimitive]
  ring

/-- Corrected Parikh-Wilczek tunneling probability `Gamma = exp (-2 * imActionCorrected)`. -/
def tunnelingProbCorrected (M alpha omega : ℝ) : ℝ :=
  Real.exp (-2 * imActionCorrected M alpha omega)

/-- Definitional equation for `tunnelingProbCorrected`. -/
theorem tunnelingProbCorrected_def (M alpha omega : ℝ) :
    tunnelingProbCorrected M alpha omega = Real.exp (-2 * imActionCorrected M alpha omega) := by
  rfl

/-- Exact Bekenstein-Hawking exponential law `tunnelingProbCorrected = exp (deltaSBH)`. -/
theorem tunnelingProbCorrected_eq_exp_deltaSBH {M alpha omega : ℝ}
    (h1 : alpha ≤ 4 * M ^ 2) (h2 : alpha ≤ 4 * (M - omega) ^ 2) :
    tunnelingProbCorrected M alpha omega = Real.exp (deltaSBH M alpha omega) := by
  rw [tunnelingProbCorrected_def, neg_two_mul_imActionCorrected_eq_deltaSBH h1 h2]

/-- Paper's tunneling probability expression `exp (-2 * imActionPaper)`. -/
def tunnelingProbPaper (M alpha omega : ℝ) : ℝ :=
  Real.exp (-2 * imActionPaper M alpha omega)

/-- Definitional equation for `tunnelingProbPaper`. -/
theorem tunnelingProbPaper_def (M alpha omega : ℝ) :
    tunnelingProbPaper M alpha omega = Real.exp (-2 * imActionPaper M alpha omega) := by
  rfl

/-- Paper's stated `tunnelingProbPaper` equals `exp (2 * deltaSBH)` rather than `exp (deltaSBH)`. -/
theorem tunnelingProbPaper_eq_exp_two_deltaSBH {M alpha omega : ℝ}
    (h1 : alpha ≤ 4 * M ^ 2) (h2 : alpha ≤ 4 * (M - omega) ^ 2) :
    tunnelingProbPaper M alpha omega = Real.exp (2 * deltaSBH M alpha omega) := by
  rw [tunnelingProbPaper_def, imActionPaper_def,
    show -2 * (2 * imActionCorrected M alpha omega) =
      2 * (-2 * imActionCorrected M alpha omega) by ring,
    neg_two_mul_imActionCorrected_eq_deltaSBH h1 h2]

/-- Corrected GUP-modified Hawking temperature matching surface gravity `g'(r_outer) / (4 pi)`
and the classical limit `1 / (8 pi M)`:
`T_H(M, alpha) = sqrt (4 M^2 - alpha) / (pi * (2 M + sqrt (4 M^2 - alpha))^2)`. -/
def hawkingTemp (M alpha : ℝ) : ℝ :=
  Real.sqrt (4 * M ^ 2 - alpha) / (Real.pi * (2 * M + Real.sqrt (4 * M ^ 2 - alpha)) ^ 2)

/-- Definitional equation for `hawkingTemp`. -/
theorem hawkingTemp_def (M alpha : ℝ) :
    hawkingTemp M alpha =
      Real.sqrt (4 * M ^ 2 - alpha) /
        (Real.pi * (2 * M + Real.sqrt (4 * M ^ 2 - alpha)) ^ 2) := by
  rfl

/-- Paper's Hawking temperature expression, equal to `(1 / 2) * hawkingTemp`. -/
def hawkingTempPaper (M alpha : ℝ) : ℝ :=
  Real.sqrt (4 * M ^ 2 - alpha) /
    (2 * Real.pi * (2 * M + Real.sqrt (4 * M ^ 2 - alpha)) ^ 2)

/-- Definitional equation for `hawkingTempPaper`. -/
theorem hawkingTempPaper_def (M alpha : ℝ) :
    hawkingTempPaper M alpha =
      Real.sqrt (4 * M ^ 2 - alpha) /
        (2 * Real.pi * (2 * M + Real.sqrt (4 * M ^ 2 - alpha)) ^ 2) := by
  rfl

/-- Exact factor-of-2 relation `hawkingTempPaper M alpha = hawkingTemp M alpha / 2`. -/
theorem hawkingTempPaper_eq_half_hawkingTemp (M alpha : ℝ) :
    hawkingTempPaper M alpha = hawkingTemp M alpha / 2 := by
  rw [hawkingTempPaper_def, hawkingTemp_def, mul_assoc (2 : ℝ) Real.pi, div_mul_eq_div_div]
  ring

/-- Strict positivity of `hawkingTemp M alpha` whenever `0 < M` and `alpha < 4 M^2`. -/
theorem hawkingTemp_pos {M alpha : ℝ} (hM : 0 < M) (h : alpha < 4 * M ^ 2) :
    0 < hawkingTemp M alpha := by
  rw [hawkingTemp_def]
  have hs : 0 < Real.sqrt (4 * M ^ 2 - alpha) := Real.sqrt_pos.mpr (sub_pos.mpr h)
  exact div_pos hs (mul_pos Real.pi_pos (sq_pos_of_pos (by linarith)))

/-- Radial outgoing null coordinate velocity in Painlevé-Gullstrand coordinates:
`rdot_+(m, alpha, r) = 1 - sqrt (2 m / r - alpha / (4 r^2))`. -/
def radialOutgoingVel (m alpha r : ℝ) : ℝ :=
  1 - Real.sqrt (2 * m / r - alpha / (4 * r ^ 2))

/-- Definitional equation for `radialOutgoingVel`. -/
theorem radialOutgoingVel_def (m alpha r : ℝ) :
    radialOutgoingVel m alpha r = 1 - Real.sqrt (2 * m / r - alpha / (4 * r ^ 2)) := by
  rfl

/-- Radial ingoing null coordinate velocity in Painlevé-Gullstrand coordinates:
`rdot_-(m, alpha, r) = -1 - sqrt (2 m / r - alpha / (4 r^2))`. -/
def radialIngoingVel (m alpha r : ℝ) : ℝ :=
  -1 - Real.sqrt (2 * m / r - alpha / (4 * r ^ 2))

/-- Definitional equation for `radialIngoingVel`. -/
theorem radialIngoingVel_def (m alpha r : ℝ) :
    radialIngoingVel m alpha r = -1 - Real.sqrt (2 * m / r - alpha / (4 * r ^ 2)) := by
  rfl

/-- Rewrite `radialOutgoingVel` in terms of `1 - gupLapse m alpha r`. -/
theorem radialOutgoingVel_eq_one_sub_sqrt (m alpha r : ℝ) :
    radialOutgoingVel m alpha r = 1 - Real.sqrt (1 - gupLapse m alpha r) := by
  rw [radialOutgoingVel_def, one_sub_gupLapse_eq]

/-- Rewrite `radialIngoingVel` in terms of `1 - gupLapse m alpha r`. -/
theorem radialIngoingVel_eq_neg_one_sub_sqrt (m alpha r : ℝ) :
    radialIngoingVel m alpha r = -1 - Real.sqrt (1 - gupLapse m alpha r) := by
  rw [radialIngoingVel_def, one_sub_gupLapse_eq]

/-- The outgoing radial null velocity vanishes at the outer horizon `outerHorizon m alpha`. -/
theorem radialOutgoingVel_outerHorizon {m alpha : ℝ} (hm : 0 < m) (h : alpha ≤ 4 * m ^ 2) :
    radialOutgoingVel m alpha (outerHorizon m alpha) = 0 := by
  rw [radialOutgoingVel_eq_one_sub_sqrt, gupLapse_outerHorizon hm h, sub_zero, Real.sqrt_one,
    sub_self]

end Papers.arxiv_2407_19268

end

end
