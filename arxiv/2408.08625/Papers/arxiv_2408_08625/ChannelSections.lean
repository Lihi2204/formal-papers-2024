module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Gavrilyuk, Mario Ricchiuto, "A
   geometrical Green-Naghdi type system for dispersive-like waves in prismatic channels",
   arXiv:2408.08625 (v3), https://arxiv.org/abs/2408.08625v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08625.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-!
# Triangular and Trapezoidal Channel Cross-Sections and Dispersion Optimization

Explicit piecewise-linear bathymetry functions, transverse averages, geometrical primitives,
exact dispersion coefficients $\chi$, symmetry/asymmetry comparisons, global dimensionless maxima,
and wet-section depth inversion formulas for triangular and trapezoidal prismatic channels in
`arXiv:2408.08625v3` (*A geometrical Green-Naghdi type system for dispersive-like waves in
prismatic channels*, Sergey Gavrilyuk and Mario Ricchiuto), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_08625.triangularBathymetry`,
  `Papers.arxiv_2408_08625.triangularChiFormula`,
  `Papers.arxiv_2408_08625.dispersionChi_triangularBathymetry`: triangular bottom topography and
  integral evaluation $\chi = b_0^2 (l_1^2 + 4 l_1 l_2 + l_2^2) / 720$.
* `Papers.arxiv_2408_08625.trapezoidalBathymetry`,
  `Papers.arxiv_2408_08625.trapezoidalChiFormula`,
  `Papers.arxiv_2408_08625.dispersionChi_trapezoidalBathymetry`: trapezoidal bottom topography,
  submerged-bank denominator positivity, and integral evaluation of $\chi$.
* `Papers.arxiv_2408_08625.triangularChiFormula_div_bounds`,
  `Papers.arxiv_2408_08625.trapezoidalChiFormula_div_max`: mirror symmetry, strict asymmetry
  sub-optimality, sharp global maxima $1 / 480$ and $(3373 + 287 \sqrt{41}) / 1920000$, and
  decimal approximations $0.0020833$ and $0.0027139$.
* `Papers.arxiv_2408_08625.transverseAvg_trapezoidal_wet_depth`,
  `Papers.arxiv_2408_08625.bijOn_trapezoidalWetAvgDepth`,
  `Papers.arxiv_2408_08625.transverseAvg_parabolic_amplitude`: wet-section average depth
  $\overline{h} = \frac{\beta w + h}{\beta w + 2 h} h$, explicit positive inverse, and parabolic
  transverse amplitude average $A_{\mathrm{banks}} / 3 + 2 A_{\mathrm{axis}} / 3$.

## Source correspondence

* Figure 1b–1c, Section 2.2 (line 403), Section 2.3, `\eqref{eq:chi_tri}`, `\eqref{eq:chi_trap}`
  (lines 236–238, 509–523): Sections 1–3.
* Figure 2a, Section 3.3 (lines 611–614), Section 5.4 (lines 1693–1700, 1737–1739): Section 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08625

open MeasureTheory Set

/-! ### Internal Polynomial Integration Helpers -/

private lemma hasDerivAt_shift (a x : ℝ) : HasDerivAt (fun y ↦ y - a) 1 x := by
  simpa using (hasDerivAt_id x).sub_const a

private lemma integral_quad (a d A B C : ℝ) :
    ∫ y in a..(a + d), (A + B * (y - a) + C * (y - a) ^ 2) =
      A * d + B * d ^ 2 / 2 + C * d ^ 3 / 3 := by
  set P : ℝ → ℝ := fun y ↦ A * (y - a) + B * (y - a) ^ 2 / 2 + C * (y - a) ^ 3 / 3
  have hderiv : ∀ y ∈ uIcc a (a + d), HasDerivAt P (A + B * (y - a) + C * (y - a) ^ 2) y :=
    fun y _ ↦ by
      convert (((hasDerivAt_shift a y).const_mul A).add
        (((hasDerivAt_shift a y).pow 2).const_mul (B / 2))).add
        (((hasDerivAt_shift a y).pow 3).const_mul (C / 3)) using 1
      · ext s; simp [P]; ring
      · push_cast; ring
  have hcont : Continuous (fun y ↦ A + B * (y - a) + C * (y - a) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a (a + d))]
  simp [P]

private lemma integral_affine (a b A B : ℝ) :
    ∫ y in a..b, (A + B * (y - a)) = A * (b - a) + B * (b - a) ^ 2 / 2 := by
  simpa only [add_sub_cancel, zero_mul, zero_div, add_zero] using integral_quad a (b - a) A B 0

private lemma integral_quad0 (d A B C : ℝ) :
    ∫ y in (0 : ℝ)..d, (A + B * (y - 0) + C * (y - 0) ^ 2) =
      A * d + B * d ^ 2 / 2 + C * d ^ 3 / 3 := by
  simpa only [zero_add] using integral_quad 0 d A B C

private lemma integral_quad_sq (a d A B C : ℝ) :
    ∫ y in a..(a + d), (A + B * (y - a) + C * (y - a) ^ 2) ^ 2 =
      A ^ 2 * d + A * B * d ^ 2 + (B ^ 2 + 2 * A * C) * d ^ 3 / 3 +
        B * C * d ^ 4 / 2 + C ^ 2 * d ^ 5 / 5 := by
  set P : ℝ → ℝ := fun y ↦
    A ^ 2 * (y - a) + A * B * (y - a) ^ 2 + ((B ^ 2 + 2 * A * C) / 3) * (y - a) ^ 3 +
      (B * C / 2) * (y - a) ^ 4 + (C ^ 2 / 5) * (y - a) ^ 5
  have hderiv : ∀ y ∈ uIcc a (a + d),
      HasDerivAt P ((A + B * (y - a) + C * (y - a) ^ 2) ^ 2) y := fun y _ ↦ by
    convert (((((hasDerivAt_shift a y).const_mul (A ^ 2)).add
      (((hasDerivAt_shift a y).pow 2).const_mul (A * B))).add
      (((hasDerivAt_shift a y).pow 3).const_mul ((B ^ 2 + 2 * A * C) / 3))).add
      (((hasDerivAt_shift a y).pow 4).const_mul (B * C / 2))).add
      (((hasDerivAt_shift a y).pow 5).const_mul (C ^ 2 / 5)) using 1
    · push_cast; ring
  have hcont : Continuous (fun y ↦ (A + B * (y - a) + C * (y - a) ^ 2) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a (a + d))]
  simp only [P, add_sub_cancel_left, sub_self]; ring

private lemma integral_quad_sq0 (d A B C : ℝ) :
    ∫ y in (0 : ℝ)..d, (A + B * (y - 0) + C * (y - 0) ^ 2) ^ 2 =
      A ^ 2 * d + A * B * d ^ 2 + (B ^ 2 + 2 * A * C) * d ^ 3 / 3 +
        B * C * d ^ 4 / 2 + C ^ 2 * d ^ 5 / 5 := by
  simpa only [zero_add] using integral_quad_sq 0 d A B C

private lemma integral_split3 {f : ℝ → ℝ} (hf : Continuous f) (l₁ l₂ l₃ : ℝ) :
    ∫ y in (0 : ℝ)..(l₁ + l₂ + l₃), f y = (∫ y in (0 : ℝ)..l₁, f y) +
      (∫ y in l₁..(l₁ + l₂), f y) + (∫ y in (l₁ + l₂)..(l₁ + l₂ + l₃), f y) := by
  rw [intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 l₁) (hf.intervalIntegrable l₁ (l₁ + l₂)),
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (l₁ + l₂)) (hf.intervalIntegrable (l₁ + l₂) (l₁ + l₂ + l₃))]

/-! ### 1. Triangular and Trapezoidal Bathymetry Profiles & Basic Geometry -/

/-- Piecewise-linear bathymetry profile of a triangular channel cross-section of bank height $b_0$
with vertex at $y = l_1$ and total width $l = l_1 + l_2$. -/
noncomputable def triangularBathymetry (b₀ l₁ l₂ y : ℝ) : ℝ :=
  if y ≤ l₁ then b₀ * (1 - y / l₁) else b₀ * (y - l₁) / l₂
theorem triangularBathymetry_def (b₀ l₁ l₂ : ℝ) :
    triangularBathymetry b₀ l₁ l₂ =
      fun y ↦ if y ≤ l₁ then b₀ * (1 - y / l₁) else b₀ * (y - l₁) / l₂ := by rfl
@[simp] theorem triangularBathymetry_apply (b₀ l₁ l₂ y : ℝ) :
    triangularBathymetry b₀ l₁ l₂ y =
      if y ≤ l₁ then b₀ * (1 - y / l₁) else b₀ * (y - l₁) / l₂ := by rfl

/-- Closed-form rational expression $b_0^2 (l_1^2 + 4 l_1 l_2 + l_2^2) / 720$ for the dispersion
coefficient $\chi$ of a triangular channel cross-section. -/
noncomputable def triangularChiFormula (b₀ l₁ l₂ : ℝ) : ℝ :=
  b₀ ^ 2 * (l₁ ^ 2 + 4 * l₁ * l₂ + l₂ ^ 2) / 720
theorem triangularChiFormula_def :
    triangularChiFormula = fun b₀ l₁ l₂ ↦ b₀ ^ 2 * (l₁ ^ 2 + 4 * l₁ * l₂ + l₂ ^ 2) / 720 := by rfl
@[simp] theorem triangularChiFormula_apply (b₀ l₁ l₂ : ℝ) :
    triangularChiFormula b₀ l₁ l₂ = b₀ ^ 2 * (l₁ ^ 2 + 4 * l₁ * l₂ + l₂ ^ 2) / 720 := by rfl

/-- Piecewise-linear bathymetry profile of a trapezoidal channel cross-section of bank height
$b_0$, left bank width $l_1$, flat bottom width $l_2$, and right bank width $l_3$. -/
noncomputable def trapezoidalBathymetry (b₀ l₁ l₂ l₃ y : ℝ) : ℝ :=
  if y ≤ l₁ then b₀ * (1 - y / l₁) else if y ≤ l₁ + l₂ then 0 else b₀ * (y - l₁ - l₂) / l₃
theorem trapezoidalBathymetry_def (b₀ l₁ l₂ l₃ : ℝ) :
    trapezoidalBathymetry b₀ l₁ l₂ l₃ = fun y ↦
      if y ≤ l₁ then b₀ * (1 - y / l₁)
      else if y ≤ l₁ + l₂ then 0 else b₀ * (y - l₁ - l₂) / l₃ := by rfl
@[simp] theorem trapezoidalBathymetry_apply (b₀ l₁ l₂ l₃ y : ℝ) :
    trapezoidalBathymetry b₀ l₁ l₂ l₃ y =
      if y ≤ l₁ then b₀ * (1 - y / l₁)
      else if y ≤ l₁ + l₂ then 0 else b₀ * (y - l₁ - l₂) / l₃ := by rfl

/-- Closed-form rational expression for the dispersion coefficient $\chi$ of a trapezoidal channel
cross-section with widths $l_1, l_2, l_3$ and bank height $b_0$. -/
noncomputable def trapezoidalChiFormula (b₀ l₁ l₂ l₃ : ℝ) : ℝ :=
  b₀ ^ 2 * (l₁ + l₃) *
    (l₁ ^ 3 + l₁ ^ 2 * (6 * l₂ + 5 * l₃) + l₃ * (15 * l₂ ^ 2 + 6 * l₂ * l₃ + l₃ ^ 2) +
      l₁ * (15 * l₂ ^ 2 + 24 * l₂ * l₃ + 5 * l₃ ^ 2)) / (720 * (l₁ + l₂ + l₃) ^ 2)
theorem trapezoidalChiFormula_def :
    trapezoidalChiFormula = fun b₀ l₁ l₂ l₃ ↦ b₀ ^ 2 * (l₁ + l₃) *
      (l₁ ^ 3 + l₁ ^ 2 * (6 * l₂ + 5 * l₃) + l₃ * (15 * l₂ ^ 2 + 6 * l₂ * l₃ + l₃ ^ 2) +
        l₁ * (15 * l₂ ^ 2 + 24 * l₂ * l₃ + 5 * l₃ ^ 2)) / (720 * (l₁ + l₂ + l₃) ^ 2) := by rfl
@[simp] theorem trapezoidalChiFormula_apply (b₀ l₁ l₂ l₃ : ℝ) :
    trapezoidalChiFormula b₀ l₁ l₂ l₃ = b₀ ^ 2 * (l₁ + l₃) *
      (l₁ ^ 3 + l₁ ^ 2 * (6 * l₂ + 5 * l₃) + l₃ * (15 * l₂ ^ 2 + 6 * l₂ * l₃ + l₃ ^ 2) +
        l₁ * (15 * l₂ ^ 2 + 24 * l₂ * l₃ + 5 * l₃ ^ 2)) / (720 * (l₁ + l₂ + l₃) ^ 2) := by rfl

/-- Degeneration of the trapezoidal bathymetry profile to the triangular profile at $l_2 = 0$. -/
theorem trapezoidalBathymetry_zero_flat_eq_triangular (b₀ l₁ l₂ : ℝ) :
    trapezoidalBathymetry b₀ l₁ 0 l₂ = triangularBathymetry b₀ l₁ l₂ := by
  ext y; simp only [trapezoidalBathymetry_apply, triangularBathymetry_apply, add_zero, sub_zero]
  split_ifs <;> rfl

/-- Continuity of the piecewise-linear trapezoidal bathymetry profile when $l_1 \ne 0$ and
$0 \le l_2$. -/
theorem continuous_trapezoidalBathymetry (b₀ : ℝ) {l₁ l₂ : ℝ} (hl₁ : l₁ ≠ 0) (hl₂ : 0 ≤ l₂)
    (l₃ : ℝ) : Continuous (trapezoidalBathymetry b₀ l₁ l₂ l₃) := by
  rw [trapezoidalBathymetry_def]
  have hinner : Continuous (fun y ↦ if y ≤ l₁ + l₂ then (0 : ℝ) else b₀ * (y - l₁ - l₂) / l₃) :=
    Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const fun y hy ↦ by
      rw [hy]; ring
  refine Continuous.if_le (by fun_prop) hinner continuous_id continuous_const fun y hy ↦ ?_
  rw [hy]; split_ifs <;> [simp [div_self hl₁]; linarith]

/-- Continuity of the piecewise-linear triangular bathymetry profile when $l_1 \ne 0$. -/
theorem continuous_triangularBathymetry (b₀ : ℝ) {l₁ : ℝ} (hl₁ : l₁ ≠ 0) (l₂ : ℝ) :
    Continuous (triangularBathymetry b₀ l₁ l₂) := by
  rw [← trapezoidalBathymetry_zero_flat_eq_triangular]
  exact continuous_trapezoidalBathymetry b₀ hl₁ le_rfl l₂

/-- Left-bank value $b(0) = b_0$ of the triangular bathymetry for $0 \le l_1$. -/
theorem triangularBathymetry_zero (b₀ : ℝ) {l₁ : ℝ} (hl₁ : 0 ≤ l₁) (l₂ : ℝ) :
    triangularBathymetry b₀ l₁ l₂ 0 = b₀ := by simp [hl₁]

/-- Vertex value $b(l_1) = 0$ of the triangular bathymetry for $l_1 \ne 0$. -/
theorem triangularBathymetry_vertex (b₀ : ℝ) {l₁ : ℝ} (hl₁ : l₁ ≠ 0) (l₂ : ℝ) :
    triangularBathymetry b₀ l₁ l₂ l₁ = 0 := by simp [div_self hl₁]

/-- Right-bank value $b(l_1 + l_2) = b_0$ of the triangular bathymetry for $0 < l_2$. -/
theorem triangularBathymetry_right (b₀ l₁ : ℝ) {l₂ : ℝ} (hl₂ : 0 < l₂) :
    triangularBathymetry b₀ l₁ l₂ (l₁ + l₂) = b₀ := by
  rw [triangularBathymetry_apply]; split_ifs <;> [linarith; (field_simp [hl₂.ne']; ring)]

/-- Equal-slope triangular bathymetry ($l_2 = l_1$) is symmetric across $[0, 2 l_1]$. -/
theorem isSymmetricBathymetry_triangular (b₀ l₁ : ℝ) :
    IsSymmetricBathymetry (l₁ + l₁) (triangularBathymetry b₀ l₁ l₁) := by
  rw [isSymmetricBathymetry_iff]; intro y hy
  rcases eq_or_ne l₁ 0 with rfl | hl₁
  · obtain rfl : y = 0 := by linarith [hy.1, hy.2]
    ring_nf
  · simp only [triangularBathymetry_apply]
    rcases lt_trichotomy y l₁ with hlt | rfl | hgt <;> split_ifs <;>
      first | linarith | (field_simp [hl₁]; ring)

/-- Left-bank value $b(0) = b_0$ of the trapezoidal bathymetry for $0 \le l_1$. -/
theorem trapezoidalBathymetry_zero (b₀ : ℝ) {l₁ : ℝ} (hl₁ : 0 ≤ l₁) (l₂ l₃ : ℝ) :
    trapezoidalBathymetry b₀ l₁ l₂ l₃ 0 = b₀ := by simp [hl₁]

/-- Flat-bottom vanishing $b(y) = 0$ on $[l_1, l_1 + l_2]$ when $l_1 \ne 0$. -/
theorem trapezoidalBathymetry_flat (b₀ : ℝ) {l₁ l₂ l₃ y : ℝ} (hl₁ : l₁ ≠ 0)
    (hy : y ∈ Icc l₁ (l₁ + l₂)) : trapezoidalBathymetry b₀ l₁ l₂ l₃ y = 0 := by
  rw [trapezoidalBathymetry_apply]; split_ifs with h1
  · simp [le_antisymm h1 hy.1, div_self hl₁]
  · rfl
  · linarith [hy.2]

/-- Right-bank value $b(l_1 + l_2 + l_3) = b_0$ of the trapezoidal bathymetry for $0 \le l_2$ and
$0 < l_3$. -/
theorem trapezoidalBathymetry_right (b₀ l₁ : ℝ) {l₂ l₃ : ℝ} (hl₂ : 0 ≤ l₂) (hl₃ : 0 < l₃) :
    trapezoidalBathymetry b₀ l₁ l₂ l₃ (l₁ + l₂ + l₃) = b₀ := by
  rw [trapezoidalBathymetry_apply]
  split_ifs <;> [linarith; linarith; (field_simp [hl₃.ne']; ring)]

/-- Equal-bank-width trapezoidal bathymetry ($l_3 = l_1$) is symmetric across
$[0, 2 l_1 + l_2]$. -/
theorem isSymmetricBathymetry_trapezoidal (b₀ : ℝ) {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 ≤ l₂) :
    IsSymmetricBathymetry (l₁ + l₂ + l₁) (trapezoidalBathymetry b₀ l₁ l₂ l₁) := by
  rw [isSymmetricBathymetry_iff]; intro y hy
  by_cases hy1 : y < l₁
  · simp only [trapezoidalBathymetry_apply]; split_ifs <;> try linarith
    field_simp [hl₁.ne']; ring
  · push Not at hy1
    by_cases hy2 : y ≤ l₁ + l₂
    · rw [trapezoidalBathymetry_flat b₀ hl₁.ne' ⟨hy1, hy2⟩,
        trapezoidalBathymetry_flat b₀ hl₁.ne' ⟨by linarith, by linarith⟩]
    · push Not at hy2
      simp only [trapezoidalBathymetry_apply]; split_ifs <;> try linarith
      field_simp [hl₁.ne']; ring

/-- Pointwise bounds $0 \le b(y) \le b_0$ across $[0, l_1 + l_2 + l_3]$ for a trapezoidal channel
with $b_0 \ge 0$, $l_1 > 0$, and $l_3 > 0$. -/
theorem trapezoidalBathymetry_bounds {b₀ l₁ l₂ l₃ y : ℝ} (hb₀ : 0 ≤ b₀) (hl₁ : 0 < l₁)
    (hl₃ : 0 < l₃) (hy : y ∈ Icc 0 (l₁ + l₂ + l₃)) :
    0 ≤ trapezoidalBathymetry b₀ l₁ l₂ l₃ y ∧ trapezoidalBathymetry b₀ l₁ l₂ l₃ y ≤ b₀ := by
  rw [trapezoidalBathymetry_apply]; split_ifs with h1 h2
  · have hdiv0 : 0 ≤ y / l₁ := div_nonneg hy.1 hl₁.le
    have hdiv1 : y / l₁ ≤ 1 := (div_le_one hl₁).mpr h1
    exact ⟨mul_nonneg hb₀ (by linarith), mul_le_of_le_one_right hb₀ (by linarith)⟩
  · exact ⟨le_rfl, hb₀⟩
  · rw [mul_div_assoc]
    have hdiv0 : 0 ≤ (y - l₁ - l₂) / l₃ := div_nonneg (by linarith) hl₃.le
    have hdiv1 : (y - l₁ - l₂) / l₃ ≤ 1 := (div_le_one hl₃).mpr (by linarith [hy.2])
    exact ⟨mul_nonneg hb₀ hdiv0, mul_le_of_le_one_right hb₀ hdiv1⟩

/-! ### 2. Integral Evaluation of Averages, Primitives, and Dispersion Coefficients -/

/-- Transverse average $\overline{b} = \frac{b_0 (l_1 + l_3)}{2 (l_1 + l_2 + l_3)}$ of a
trapezoidal channel cross-section. -/
theorem transverseAvg_trapezoidalBathymetry (b₀ : ℝ) {l₁ l₂ l₃ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 ≤ l₂) (hl₃ : 0 < l₃) :
    transverseAvg (l₁ + l₂ + l₃) (trapezoidalBathymetry b₀ l₁ l₂ l₃) =
      b₀ * (l₁ + l₃) / (2 * (l₁ + l₂ + l₃)) := by
  rw [transverseAvg_def, integral_split3 (continuous_trapezoidalBathymetry b₀ hl₁.ne' hl₂ l₃)]
  have h1 : ∫ y in (0 : ℝ)..l₁, trapezoidalBathymetry b₀ l₁ l₂ l₃ y =
      ∫ y in (0 : ℝ)..l₁, (b₀ + (-b₀ / l₁) * (y - 0) + 0 * (y - 0) ^ 2) :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hl₁.le] at hy; rw [trapezoidalBathymetry_apply]
      split_ifs <;> [ring; linarith [hy.2]; linarith [hy.2]]
  have h2 : ∫ y in l₁..(l₁ + l₂), trapezoidalBathymetry b₀ l₁ l₂ l₃ y =
      ∫ _ in l₁..(l₁ + l₂), (0 : ℝ) :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le (by linarith)] at hy; exact trapezoidalBathymetry_flat b₀ hl₁.ne' hy
  have h3 : ∫ y in (l₁ + l₂)..(l₁ + l₂ + l₃), trapezoidalBathymetry b₀ l₁ l₂ l₃ y =
      ∫ y in (l₁ + l₂)..((l₁ + l₂) + l₃),
        (0 + (b₀ / l₃) * (y - (l₁ + l₂)) + 0 * (y - (l₁ + l₂)) ^ 2) :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le (by linarith)] at hy
      rcases eq_or_lt_of_le hy.1 with rfl | hgt
      · rw [trapezoidalBathymetry_flat b₀ hl₁.ne' ⟨by linarith, le_rfl⟩]; ring
      · rw [trapezoidalBathymetry_apply]; split_ifs <;> [linarith; linarith; ring]
  rw [h1, h2, h3, integral_quad0, intervalIntegral.integral_zero, integral_quad]
  have hl_ne : l₁ + l₂ + l₃ ≠ 0 := by linarith
  field_simp [hl₁.ne', hl₃.ne', hl_ne]; ring

/-- Strict positivity of the denominator $1 - \overline{h}^{-1} (b(y) - \overline{b})$ across a
trapezoidal channel section whenever $\overline{h} > b_0 - \overline{b}$. -/
theorem trapezoidalBathymetry_denom_pos {b₀ l₁ l₂ l₃ hbar y : ℝ}
    (hb₀ : 0 ≤ b₀) (hl₁ : 0 < l₁) (hl₂ : 0 ≤ l₂) (hl₃ : 0 < l₃)
    (hhbar : b₀ - transverseAvg (l₁ + l₂ + l₃) (trapezoidalBathymetry b₀ l₁ l₂ l₃) < hbar)
    (hy : y ∈ Icc 0 (l₁ + l₂ + l₃)) :
    0 < 1 - hbar⁻¹ *
      (trapezoidalBathymetry b₀ l₁ l₂ l₃ y -
        transverseAvg (l₁ + l₂ + l₃) (trapezoidalBathymetry b₀ l₁ l₂ l₃)) := by
  have hb_le := (trapezoidalBathymetry_bounds hb₀ hl₁ hl₃ hy).2
  have hbbar_le : transverseAvg (l₁ + l₂ + l₃) (trapezoidalBathymetry b₀ l₁ l₂ l₃) ≤ b₀ := by
    rw [transverseAvg_trapezoidalBathymetry b₀ hl₁ hl₂ hl₃, div_le_iff₀ (by positivity)]
    nlinarith
  have hhbar_pos : 0 < hbar := by linarith
  have hlt : hbar⁻¹ * (trapezoidalBathymetry b₀ l₁ l₂ l₃ y -
      transverseAvg (l₁ + l₂ + l₃) (trapezoidalBathymetry b₀ l₁ l₂ l₃)) < 1 := by
    rw [inv_mul_lt_iff₀ hhbar_pos, mul_one]; linarith
  linarith

private lemma trap_S_pieces (b₀ : ℝ) {l₁ l₂ l₃ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 ≤ l₂) (hl₃ : 0 < l₃) :
    let l := l₁ + l₂ + l₃
    let bbar := b₀ * (l₁ + l₃) / (2 * l)
    (∀ y ∈ uIcc 0 l₁, bathyPrimitiveS l (trapezoidalBathymetry b₀ l₁ l₂ l₃) y =
      0 + (bbar - b₀) * (y - 0) + (b₀ / (2 * l₁)) * (y - 0) ^ 2) ∧
    (∀ y ∈ uIcc l₁ (l₁ + l₂), bathyPrimitiveS l (trapezoidalBathymetry b₀ l₁ l₂ l₃) y =
      (-b₀ * l₁ * l₂ / (2 * l)) + bbar * (y - l₁) + 0 * (y - l₁) ^ 2) ∧
    (∀ y ∈ uIcc (l₁ + l₂) l, bathyPrimitiveS l (trapezoidalBathymetry b₀ l₁ l₂ l₃) y =
      (b₀ * l₂ * l₃ / (2 * l)) + bbar * (y - (l₁ + l₂)) +
        (-b₀ / (2 * l₃)) * (y - (l₁ + l₂)) ^ 2) := by
  dsimp only
  set l := l₁ + l₂ + l₃
  set bbar := b₀ * (l₁ + l₃) / (2 * l)
  have hl_ne : l ≠ 0 := by linarith
  have hcont : Continuous (fun s ↦ bbar - trapezoidalBathymetry b₀ l₁ l₂ l₃ s) :=
    continuous_const.sub (continuous_trapezoidalBathymetry b₀ hl₁.ne' hl₂ l₃)
  have hleft : ∀ y ∈ uIcc 0 l₁,
      ∫ s in (0 : ℝ)..y, (bbar - trapezoidalBathymetry b₀ l₁ l₂ l₃ s) =
        0 + (bbar - b₀) * (y - 0) + (b₀ / (2 * l₁)) * (y - 0) ^ 2 := fun y hy ↦ by
    rw [uIcc_of_le hl₁.le] at hy
    have hc : ∫ s in (0 : ℝ)..y, (bbar - trapezoidalBathymetry b₀ l₁ l₂ l₃ s) =
        ∫ s in (0 : ℝ)..y, ((bbar - b₀) + (b₀ / l₁) * (s - 0)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hy.1] at hs; rw [trapezoidalBathymetry_apply]
        split_ifs <;> [ring; linarith [hs.2, hy.2]; linarith [hs.2, hy.2]]
    rw [hc, integral_affine]; ring
  have hmid : ∀ y ∈ uIcc l₁ (l₁ + l₂),
      ∫ s in l₁..y, (bbar - trapezoidalBathymetry b₀ l₁ l₂ l₃ s) = bbar * (y - l₁) :=
    fun y hy ↦ by
      rw [uIcc_of_le (by linarith)] at hy
      have hc : ∫ s in l₁..y, (bbar - trapezoidalBathymetry b₀ l₁ l₂ l₃ s) =
          ∫ s in l₁..y, (bbar + 0 * (s - l₁)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hy.1] at hs
          rw [trapezoidalBathymetry_flat b₀ hl₁.ne' ⟨hs.1, hs.2.trans hy.2⟩]; ring
      rw [hc, integral_affine]; ring
  have hSl1 : 0 + (bbar - b₀) * (l₁ - 0) + (b₀ / (2 * l₁)) * (l₁ - 0) ^ 2 =
      -b₀ * l₁ * l₂ / (2 * l) := by dsimp [bbar, l]; field_simp [hl₁.ne', hl_ne]; ring
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [bathyPrimitiveS_apply, transverseAvg_trapezoidalBathymetry b₀ hl₁ hl₂ hl₃]
    exact hleft y hy
  · rw [bathyPrimitiveS_apply, transverseAvg_trapezoidalBathymetry b₀ hl₁ hl₂ hl₃]
    change ∫ s in (0 : ℝ)..y, (bbar - trapezoidalBathymetry b₀ l₁ l₂ l₃ s) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 l₁) (hcont.intervalIntegrable l₁ y),
      hleft l₁ right_mem_uIcc, hSl1, hmid y hy]; ring
  · rw [bathyPrimitiveS_apply, transverseAvg_trapezoidalBathymetry b₀ hl₁ hl₂ hl₃]
    change ∫ s in (0 : ℝ)..y, (bbar - trapezoidalBathymetry b₀ l₁ l₂ l₃ s) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 l₁) (hcont.intervalIntegrable l₁ y),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable l₁ (l₁ + l₂)) (hcont.intervalIntegrable (l₁ + l₂) y),
      hleft l₁ right_mem_uIcc, hSl1, hmid (l₁ + l₂) right_mem_uIcc]
    rw [uIcc_of_le (by linarith)] at hy
    have hc : ∫ s in (l₁ + l₂)..y, (bbar - trapezoidalBathymetry b₀ l₁ l₂ l₃ s) =
        ∫ s in (l₁ + l₂)..y, (bbar + (-b₀ / l₃) * (s - (l₁ + l₂))) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hy.1] at hs
        rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · rw [trapezoidalBathymetry_flat b₀ hl₁.ne' ⟨by linarith, le_rfl⟩]; ring
        · rw [trapezoidalBathymetry_apply]; split_ifs <;> [linarith; linarith; ring]
    rw [hc, integral_affine]; dsimp [bbar, l]; field_simp [hl_ne]; ring

/-- Transverse average of $S(y)$ on a trapezoidal channel cross-section:
$\overline{S} = \frac{b_0 (l_3 - l_1) (l_1 + 3 l_2 + l_3)}{12 (l_1 + l_2 + l_3)}$. -/
theorem transverseAvg_bathyPrimitiveS_trapezoidal (b₀ : ℝ) {l₁ l₂ l₃ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 ≤ l₂) (hl₃ : 0 < l₃) :
    transverseAvg (l₁ + l₂ + l₃)
      (bathyPrimitiveS (l₁ + l₂ + l₃) (trapezoidalBathymetry b₀ l₁ l₂ l₃)) =
      b₀ * (l₃ - l₁) * (l₁ + 3 * l₂ + l₃) / (12 * (l₁ + l₂ + l₃)) := by
  have hS := continuous_bathyPrimitiveS (l := l₁ + l₂ + l₃)
    (continuous_trapezoidalBathymetry b₀ hl₁.ne' hl₂ l₃)
  obtain ⟨h1, h2, h3⟩ := trap_S_pieces b₀ hl₁ hl₂ hl₃
  rw [transverseAvg_def, integral_split3 hS l₁ l₂ l₃,
    intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2,
    intervalIntegral.integral_congr h3, integral_quad0, integral_quad, integral_quad]
  have hl_ne : l₁ + l₂ + l₃ ≠ 0 := by linarith
  field_simp [hl₁.ne', hl₃.ne', hl_ne]; ring

/-- Exact geometrical dispersion coefficient $\chi$ computed from the integral definition
$\chi = \overline{S^2} - \overline{S}^2$ for a trapezoidal channel cross-section. -/
theorem dispersionChi_trapezoidalBathymetry (b₀ : ℝ) {l₁ l₂ l₃ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 ≤ l₂) (hl₃ : 0 < l₃) :
    dispersionChi (l₁ + l₂ + l₃) (trapezoidalBathymetry b₀ l₁ l₂ l₃) =
      b₀ ^ 2 * (l₁ + l₃) *
        (l₁ ^ 3 + l₁ ^ 2 * (6 * l₂ + 5 * l₃) + l₃ * (15 * l₂ ^ 2 + 6 * l₂ * l₃ + l₃ ^ 2) +
          l₁ * (15 * l₂ ^ 2 + 24 * l₂ * l₃ + 5 * l₃ ^ 2)) /
        (720 * (l₁ + l₂ + l₃) ^ 2) := by
  have hS2 : Continuous
      (fun y ↦ (bathyPrimitiveS (l₁ + l₂ + l₃) (trapezoidalBathymetry b₀ l₁ l₂ l₃) y) ^ 2) :=
    (continuous_bathyPrimitiveS (continuous_trapezoidalBathymetry b₀ hl₁.ne' hl₂ l₃)).pow 2
  obtain ⟨h1, h2, h3⟩ := trap_S_pieces b₀ hl₁ hl₂ hl₃
  rw [dispersionChi_def, transverseAvg_bathyPrimitiveS_trapezoidal b₀ hl₁ hl₂ hl₃,
    transverseAvg_def, integral_split3 hS2 l₁ l₂ l₃,
    intervalIntegral.integral_congr (fun y hy ↦ congrArg (· ^ 2) (h1 y hy)),
    intervalIntegral.integral_congr (fun y hy ↦ congrArg (· ^ 2) (h2 y hy)),
    intervalIntegral.integral_congr (fun y hy ↦ congrArg (· ^ 2) (h3 y hy)),
    integral_quad_sq0, integral_quad_sq, integral_quad_sq]
  have hl_ne : l₁ + l₂ + l₃ ≠ 0 := by linarith
  field_simp [hl₁.ne', hl₃.ne', hl_ne]; ring

/-- Transverse average $\overline{b} = b_0 / 2$ of a triangular channel cross-section. -/
theorem transverseAvg_triangularBathymetry (b₀ : ℝ) {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    transverseAvg (l₁ + l₂) (triangularBathymetry b₀ l₁ l₂) = b₀ / 2 := by
  rw [← trapezoidalBathymetry_zero_flat_eq_triangular, show l₁ + l₂ = l₁ + 0 + l₂ by ring,
    transverseAvg_trapezoidalBathymetry b₀ hl₁ le_rfl hl₂]
  have hl_ne : l₁ + l₂ ≠ 0 := by linarith
  field_simp [hl_ne]; ring

/-- Transverse average $\overline{S} = b_0 (l_2 - l_1) / 12$ on a triangular channel section. -/
theorem transverseAvg_bathyPrimitiveS_triangular (b₀ : ℝ) {l₁ l₂ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    transverseAvg (l₁ + l₂) (bathyPrimitiveS (l₁ + l₂) (triangularBathymetry b₀ l₁ l₂)) =
      b₀ * (l₂ - l₁) / 12 := by
  rw [← trapezoidalBathymetry_zero_flat_eq_triangular, show l₁ + l₂ = l₁ + 0 + l₂ by ring,
    transverseAvg_bathyPrimitiveS_trapezoidal b₀ hl₁ le_rfl hl₂]
  have hl_ne : l₁ + l₂ ≠ 0 := by linarith
  field_simp [hl_ne]; ring

/-- Exact geometrical dispersion coefficient $\chi = b_0^2 (l_1^2 + 4 l_1 l_2 + l_2^2) / 720$
computed from the integral definition $\chi = \overline{S^2} - \overline{S}^2$ for a triangular
channel cross-section. -/
theorem dispersionChi_triangularBathymetry (b₀ : ℝ) {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    dispersionChi (l₁ + l₂) (triangularBathymetry b₀ l₁ l₂) =
      b₀ ^ 2 * (l₁ ^ 2 + 4 * l₁ * l₂ + l₂ ^ 2) / 720 := by
  rw [← trapezoidalBathymetry_zero_flat_eq_triangular, show l₁ + l₂ = l₁ + 0 + l₂ by ring,
    dispersionChi_trapezoidalBathymetry b₀ hl₁ le_rfl hl₂]
  have hl_ne : l₁ + l₂ ≠ 0 := by linarith
  field_simp [hl_ne]; ring

/-! ### 3. Degeneration, Mirror Symmetry, Asymmetry Sub-Optimality & Global Maxima -/

/-- Degeneration of the trapezoidal dispersion formula to the triangular dispersion formula when
$l_2 = 0$ and $l_1, l_3 \ge 0$. -/
theorem trapezoidalChiFormula_zero_flat_eq_triangular (b₀ : ℝ) {l₁ l₂ : ℝ}
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    trapezoidalChiFormula b₀ l₁ 0 l₂ = triangularChiFormula b₀ l₁ l₂ := by
  rcases eq_or_lt_of_le (add_nonneg hl₁ hl₂) with hzero | hpos
  · obtain ⟨rfl, rfl⟩ : l₁ = 0 ∧ l₂ = 0 := ⟨by linarith, by linarith⟩; simp
  · rw [trapezoidalChiFormula_apply, triangularChiFormula_apply]; field_simp [hpos.ne']; ring

/-- Mirror symmetry of the triangular dispersion formula under exchanging $(l_1, l_2)$. -/
theorem triangularChiFormula_symm (b₀ l₁ l₂ : ℝ) :
    triangularChiFormula b₀ l₁ l₂ = triangularChiFormula b₀ l₂ l₁ := by
  simp only [triangularChiFormula_apply]; ring

/-- Mirror symmetry of the trapezoidal dispersion formula under exchanging $(l_1, l_3)$. -/
theorem trapezoidalChiFormula_symm (b₀ l₁ l₂ l₃ : ℝ) :
    trapezoidalChiFormula b₀ l₁ l₂ l₃ = trapezoidalChiFormula b₀ l₃ l₂ l₁ := by
  simp only [trapezoidalChiFormula_apply]; ring

/-- Mirror symmetry of `dispersionChi` for triangular channel cross-sections. -/
theorem dispersionChi_triangular_symm (b₀ : ℝ) {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    dispersionChi (l₁ + l₂) (triangularBathymetry b₀ l₁ l₂) =
      dispersionChi (l₂ + l₁) (triangularBathymetry b₀ l₂ l₁) := by
  rw [dispersionChi_triangularBathymetry b₀ hl₁ hl₂,
    dispersionChi_triangularBathymetry b₀ hl₂ hl₁]; ring

/-- Mirror symmetry of `dispersionChi` for trapezoidal channel cross-sections. -/
theorem dispersionChi_trapezoidal_symm (b₀ : ℝ) {l₁ l₂ l₃ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 ≤ l₂) (hl₃ : 0 < l₃) :
    dispersionChi (l₁ + l₂ + l₃) (trapezoidalBathymetry b₀ l₁ l₂ l₃) =
      dispersionChi (l₃ + l₂ + l₁) (trapezoidalBathymetry b₀ l₃ l₂ l₁) := by
  rw [dispersionChi_trapezoidalBathymetry b₀ hl₁ hl₂ hl₃,
    dispersionChi_trapezoidalBathymetry b₀ hl₃ hl₂ hl₁]; ring

private lemma triangularChiFormula_symm_sub (b₀ l₁ l₂ : ℝ) :
    triangularChiFormula b₀ ((l₁ + l₂) / 2) ((l₁ + l₂) / 2) - triangularChiFormula b₀ l₁ l₂ =
      b₀ ^ 2 * (l₁ - l₂) ^ 2 / 1440 := by
  simp only [triangularChiFormula_apply]; ring

/-- Asymmetric triangular cross-sections have strictly smaller dispersion coefficient $\chi$ than
the symmetric cross-section of the same total width $l = l_1 + l_2$. -/
theorem triangularChiFormula_lt_symm {b₀ l₁ l₂ l : ℝ} (hb₀ : b₀ ≠ 0) (hsum : l₁ + l₂ = l)
    (hne : l₁ ≠ l₂) :
    triangularChiFormula b₀ l₁ l₂ < triangularChiFormula b₀ (l / 2) (l / 2) := by
  subst hsum
  have hdiff := triangularChiFormula_symm_sub b₀ l₁ l₂
  have hsub_ne : l₁ - l₂ ≠ 0 := sub_ne_zero.mpr hne
  linarith [show 0 < b₀ ^ 2 * (l₁ - l₂) ^ 2 / 1440 by positivity]

private lemma trapezoidalChiFormula_symm_sub (b₀ : ℝ) {l₁ l₂ l₃ : ℝ}
    (hl : l₁ + l₂ + l₃ ≠ 0) :
    trapezoidalChiFormula b₀ ((l₁ + l₃) / 2) l₂ ((l₁ + l₃) / 2) -
      trapezoidalChiFormula b₀ l₁ l₂ l₃ =
      b₀ ^ 2 * (l₁ + l₃) * (l₁ + 6 * l₂ + l₃) * (l₁ - l₃) ^ 2 /
        (1440 * (l₁ + l₂ + l₃) ^ 2) := by
  simp only [trapezoidalChiFormula_apply]
  rw [show (l₁ + l₃) / 2 + l₂ + (l₁ + l₃) / 2 = l₁ + l₂ + l₃ by ring]
  field_simp [hl]; ring

/-- Asymmetric trapezoidal cross-sections ($l_1 \ne l_3$) have strictly smaller dispersion
coefficient $\chi$ than the symmetric trapezoidal cross-section with the same flat width $l_2$ and
total width $l_1 + l_2 + l_3$. -/
theorem trapezoidalChiFormula_lt_symm {b₀ l₁ l₂ l₃ : ℝ} (hb₀ : b₀ ≠ 0)
    (hl₁₃ : 0 < l₁ + l₃) (hl₂ : 0 ≤ l₂) (hne : l₁ ≠ l₃) :
    trapezoidalChiFormula b₀ l₁ l₂ l₃ <
      trapezoidalChiFormula b₀ ((l₁ + l₃) / 2) l₂ ((l₁ + l₃) / 2) := by
  have hl : l₁ + l₂ + l₃ ≠ 0 := by linarith
  have hdiff := trapezoidalChiFormula_symm_sub b₀ hl
  have hsub_ne : l₁ - l₃ ≠ 0 := sub_ne_zero.mpr hne
  have h6 : 0 < l₁ + 6 * l₂ + l₃ := by linarith
  linarith [show 0 < b₀ ^ 2 * (l₁ + l₃) * (l₁ + 6 * l₂ + l₃) * (l₁ - l₃) ^ 2 /
    (1440 * (l₁ + l₂ + l₃) ^ 2) by positivity]

/-- Sharp dimensionless bounds $1 / 720 \le \chi / (b_0^2 l^2) \le 1 / 480$ for triangular channel
sections with $l_1, l_2 \ge 0$ and $l_1 + l_2 = l > 0$, with lower equality iff $l_1 = 0$ or
$l_2 = 0$ and upper equality iff $l_1 = l_2 = l / 2$. -/
theorem triangularChiFormula_div_bounds {b₀ l₁ l₂ l : ℝ} (hb₀ : b₀ ≠ 0) (hl : 0 < l)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hsum : l₁ + l₂ = l) :
    1 / 720 ≤ triangularChiFormula b₀ l₁ l₂ / (b₀ ^ 2 * l ^ 2) ∧
      (triangularChiFormula b₀ l₁ l₂ / (b₀ ^ 2 * l ^ 2) = 1 / 720 ↔ l₁ = 0 ∨ l₂ = 0) ∧
      triangularChiFormula b₀ l₁ l₂ / (b₀ ^ 2 * l ^ 2) ≤ 1 / 480 ∧
      (triangularChiFormula b₀ l₁ l₂ / (b₀ ^ 2 * l ^ 2) = 1 / 480 ↔
        l₁ = l / 2 ∧ l₂ = l / 2) := by
  subst hsum; have hl_ne : l₁ + l₂ ≠ 0 := hl.ne'
  have hlow_id : triangularChiFormula b₀ l₁ l₂ / (b₀ ^ 2 * (l₁ + l₂) ^ 2) - 1 / 720 =
      l₁ * l₂ / (360 * (l₁ + l₂) ^ 2) := by
    rw [triangularChiFormula_apply]; field_simp [hb₀, hl_ne]; ring
  have hhigh_id : 1 / 480 - triangularChiFormula b₀ l₁ l₂ / (b₀ ^ 2 * (l₁ + l₂) ^ 2) =
      (l₁ - l₂) ^ 2 / (1440 * (l₁ + l₂) ^ 2) := by
    rw [triangularChiFormula_apply]; field_simp [hb₀, hl_ne]; ring
  refine ⟨by linarith [show 0 ≤ l₁ * l₂ / (360 * (l₁ + l₂) ^ 2) by positivity],
    ⟨fun heq ↦ ?_, ?_⟩,
    by linarith [show 0 ≤ (l₁ - l₂) ^ 2 / (1440 * (l₁ + l₂) ^ 2) by positivity],
    ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩⟩
  · exact mul_eq_zero.mp ((div_eq_zero_iff.mp (by linarith :
      l₁ * l₂ / (360 * (l₁ + l₂) ^ 2) = 0)).resolve_right (by positivity))
  · rintro (rfl | rfl)
    · linarith [hlow_id, show (0 : ℝ) * l₂ / (360 * (0 + l₂) ^ 2) = 0 by ring]
    · linarith [hlow_id, show l₁ * 0 / (360 * (l₁ + 0) ^ 2) = 0 by ring]
  · have hsub : l₁ - l₂ = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp
      (by linarith : (l₁ - l₂) ^ 2 / (1440 * (l₁ + l₂) ^ 2) = 0)).resolve_right (by positivity))
    exact ⟨by linarith, by linarith⟩
  · linarith [hhigh_id, show (l₁ - l₂) ^ 2 / (1440 * (l₁ + l₂) ^ 2) = 0 by
      rw [show l₁ - l₂ = 0 by linarith]; ring]

/-- Numerical approximation $|1 / 480 - 0.0020833| < 10^{-6}$ for the maximal dimensionless
triangular dispersion coefficient. -/
theorem triangularChiFormula_max_approx : |(1 : ℝ) / 480 - 0.0020833| < 1 / 1000000 := by norm_num

private lemma symmetric_trapezoidal_quartic_factor (x : ℝ) :
    (3373 + 287 * Real.sqrt 41) / 1920000 - x ^ 2 * (10 * x ^ 2 - 14 * x + 5) / 60 =
      (40 * x - (21 - Real.sqrt 41)) ^ 2 *
        ((40 * x) * (20 - 40 * x) + (2 * Real.sqrt 41 - 6) * (40 * x) +
          (106 + 14 * Real.sqrt 41)) / 15360000 := by
  set r := Real.sqrt 41; have hr2 : r ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  have hsq : (40 * x - (21 - r)) ^ 2 = ((40 * x - 21) ^ 2 + 41) + 2 * (40 * x - 21) * r := by
    linear_combination hr2
  have hmul : (((40 * x - 21) ^ 2 + 41) + 2 * (40 * x - 21) * r) *
      ((40 * x) * (20 - 40 * x) + (2 * r - 6) * (40 * x) + (106 + 14 * r)) =
      ((40 * x - 21) ^ 2 + 41) * ((40 * x) * (20 - 40 * x) - 6 * (40 * x) + 106) +
        41 * (2 * (40 * x - 21)) * (2 * (40 * x) + 14) +
        (((40 * x - 21) ^ 2 + 41) * (2 * (40 * x) + 14) +
          2 * (40 * x - 21) * ((40 * x) * (20 - 40 * x) - 6 * (40 * x) + 106)) * r := by
    linear_combination 2 * (40 * x - 21) * (2 * (40 * x) + 14) * hr2
  rw [hsq, hmul]; ring

/-- Exact global maximum $(3373 + 287 \sqrt{41}) / 1920000$ of $\chi / (b_0^2 l^2)$ over all
trapezoidal channel sections with $l_1, l_2, l_3 \ge 0$ and $l_1 + l_2 + l_3 = l > 0$, achieved
uniquely at $l_1 = l_3 = (21 - \sqrt{41}) l / 40$ and $l_2 = (\sqrt{41} - 1) l / 20$. -/
theorem trapezoidalChiFormula_div_max {b₀ l₁ l₂ l₃ l : ℝ} (hb₀ : b₀ ≠ 0) (hl : 0 < l)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hl₃ : 0 ≤ l₃) (hsum : l₁ + l₂ + l₃ = l) :
    trapezoidalChiFormula b₀ l₁ l₂ l₃ / (b₀ ^ 2 * l ^ 2) ≤ (3373 + 287 * Real.sqrt 41) / 1920000 ∧
      (trapezoidalChiFormula b₀ l₁ l₂ l₃ / (b₀ ^ 2 * l ^ 2) =
        (3373 + 287 * Real.sqrt 41) / 1920000 ↔
          l₁ = (21 - Real.sqrt 41) * l / 40 ∧ l₃ = (21 - Real.sqrt 41) * l / 40 ∧
            l₂ = (Real.sqrt 41 - 1) * l / 20) := by
  have hl_ne : l ≠ 0 := hl.ne'
  have hr_gt6 : (6 : ℝ) < Real.sqrt 41 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  set x := (l₁ + l₃) / (2 * l)
  have hx0 : 0 ≤ 40 * x := by dsimp [x]; positivity
  have hx20 : 40 * x ≤ 20 := by
    dsimp [x]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  set Q := (40 * x) * (20 - 40 * x) + (2 * Real.sqrt 41 - 6) * (40 * x) +
    (106 + 14 * Real.sqrt 41)
  have hQ_pos : 0 < Q := by
    dsimp [Q]; linarith [mul_nonneg hx0 (show 0 ≤ 20 - 40 * x by linarith),
      mul_nonneg (show 0 ≤ 2 * Real.sqrt 41 - 6 by linarith) hx0]
  have hsym_val : trapezoidalChiFormula b₀ ((l₁ + l₃) / 2) l₂ ((l₁ + l₃) / 2) /
      (b₀ ^ 2 * l ^ 2) = x ^ 2 * (10 * x ^ 2 - 14 * x + 5) / 60 := by
    rw [trapezoidalChiFormula_apply, show (l₁ + l₃) / 2 + l₂ + (l₁ + l₃) / 2 = l by linarith,
      show l₂ = l - (l₁ + l₃) by linarith]; dsimp [x]; field_simp [hb₀, hl_ne]; ring
  have hasym_id : trapezoidalChiFormula b₀ ((l₁ + l₃) / 2) l₂ ((l₁ + l₃) / 2) /
      (b₀ ^ 2 * l ^ 2) - trapezoidalChiFormula b₀ l₁ l₂ l₃ / (b₀ ^ 2 * l ^ 2) =
      (l₁ + l₃) * (l₁ + 6 * l₂ + l₃) * (l₁ - l₃) ^ 2 / (1440 * l ^ 4) := by
    rw [← sub_div, trapezoidalChiFormula_symm_sub b₀ (by linarith), hsum]; field_simp [hb₀, hl_ne]
  have htot := symmetric_trapezoidal_quartic_factor x
  have hasym_nn : 0 ≤ (l₁ + l₃) * (l₁ + 6 * l₂ + l₃) * (l₁ - l₃) ^ 2 / (1440 * l ^ 4) := by
    have h13 : 0 ≤ l₁ + l₃ := add_nonneg hl₁ hl₃
    have h6 : 0 ≤ l₁ + 6 * l₂ + l₃ := by linarith
    positivity
  have hsym_nn : 0 ≤ (40 * x - (21 - Real.sqrt 41)) ^ 2 * Q / 15360000 :=
    div_nonneg (mul_nonneg (sq_nonneg _) hQ_pos.le) (by norm_num)
  refine ⟨by linarith [hsym_val, hasym_id, htot, hasym_nn, hsym_nn], ⟨fun heq ↦ ?_, ?_⟩⟩
  · have hsym_z : (40 * x - (21 - Real.sqrt 41)) ^ 2 * Q / 15360000 = 0 := by linarith
    have hasym_z : (l₁ + l₃) * (l₁ + 6 * l₂ + l₃) * (l₁ - l₃) ^ 2 / (1440 * l ^ 4) = 0 := by
      linarith
    have hx_eq : 40 * x = 21 - Real.sqrt 41 := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp ((div_eq_zero_iff.mp hsym_z).resolve_right (by norm_num))).resolve_right
        hQ_pos.ne'))
    have hl13_eq : l₁ + l₃ = (21 - Real.sqrt 41) * l / 20 := by
      dsimp [x] at hx_eq; field_simp [hl_ne] at hx_eq ⊢; linarith
    have hr_lt7 : Real.sqrt 41 < 7 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hl13_pos : 0 < l₁ + l₃ := by
      rw [hl13_eq]; exact div_pos (mul_pos (by linarith) hl) (by norm_num)
    have hprod_pos : 0 < (l₁ + l₃) * (l₁ + 6 * l₂ + l₃) := mul_pos hl13_pos (by linarith)
    have hl1_eq_l3 : l₁ = l₃ := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp ((div_eq_zero_iff.mp hasym_z).resolve_right (by positivity))).resolve_left
        hprod_pos.ne'))
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hl1_eq, hl3_eq, _⟩
    have hx_eq : 40 * x - (21 - Real.sqrt 41) = 0 := by
      dsimp [x]; rw [hl1_eq, hl3_eq]; field_simp [hl_ne]; ring
    linarith [hsym_val, hasym_id, htot,
      show (40 * x - (21 - Real.sqrt 41)) ^ 2 * Q / 15360000 = 0 by rw [hx_eq]; ring,
      show (l₁ + l₃) * (l₁ + 6 * l₂ + l₃) * (l₁ - l₃) ^ 2 / (1440 * l ^ 4) = 0 by
        rw [hl1_eq, hl3_eq, sub_self]; ring]

/-- Global dimensionless maximum of `dispersionChi` over open trapezoidal channel sections. -/
theorem dispersionChi_trapezoidal_div_max {b₀ l₁ l₂ l₃ l : ℝ} (hb₀ : b₀ ≠ 0)
    (hl₁ : 0 < l₁) (hl₂ : 0 ≤ l₂) (hl₃ : 0 < l₃) (hsum : l₁ + l₂ + l₃ = l) :
    dispersionChi l (trapezoidalBathymetry b₀ l₁ l₂ l₃) / (b₀ ^ 2 * l ^ 2) ≤
      (3373 + 287 * Real.sqrt 41) / 1920000 ∧
      (dispersionChi l (trapezoidalBathymetry b₀ l₁ l₂ l₃) / (b₀ ^ 2 * l ^ 2) =
        (3373 + 287 * Real.sqrt 41) / 1920000 ↔
          l₁ = (21 - Real.sqrt 41) * l / 40 ∧ l₃ = (21 - Real.sqrt 41) * l / 40 ∧
            l₂ = (Real.sqrt 41 - 1) * l / 20) := by
  have hl : 0 < l := by linarith
  have hchi : dispersionChi l (trapezoidalBathymetry b₀ l₁ l₂ l₃) =
      trapezoidalChiFormula b₀ l₁ l₂ l₃ := by
    rw [← hsum, dispersionChi_trapezoidalBathymetry b₀ hl₁ hl₂ hl₃, trapezoidalChiFormula_apply]
  rw [hchi]; exact trapezoidalChiFormula_div_max hb₀ hl hl₁.le hl₂ hl₃.le hsum

/-- Numerical approximation $|(3373 + 287 \sqrt{41}) / 1920000 - 0.0027139| < 10^{-7}$ for the
maximal dimensionless trapezoidal dispersion coefficient. -/
theorem trapezoidalChiFormula_max_approx :
    |(3373 + 287 * Real.sqrt 41) / 1920000 - 0.0027139| < 1 / 10000000 := by
  have hlow : (1837496 / 1000 : ℝ) / 287 < Real.sqrt 41 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhigh : Real.sqrt 41 < (1837880 / 1000 : ℝ) / 287 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [abs_lt]; constructor <;> linarith

/-! ### 4. Symmetric Trapezoidal Wet-Section Average Depth & Parabolic Amplitude Average -/

/-- Transverse average water depth $\overline{h} = \frac{\beta w + h}{\beta w + 2 h} h$ of a
symmetric trapezoidal wet cross-section with flat width $w$, bank slope $\beta$, and depth $h$. -/
noncomputable def trapezoidalWetAvgDepth (β w h : ℝ) : ℝ := (β * w + h) / (β * w + 2 * h) * h
theorem trapezoidalWetAvgDepth_def :
    trapezoidalWetAvgDepth = fun β w h ↦ (β * w + h) / (β * w + 2 * h) * h := by rfl
@[simp] theorem trapezoidalWetAvgDepth_apply (β w h : ℝ) :
    trapezoidalWetAvgDepth β w h = (β * w + h) / (β * w + 2 * h) * h := by rfl

/-- Explicit positive inverse recovering the centerline depth $h > 0$ of a symmetric trapezoidal
channel from the section-averaged depth $\overline{h} > 0$. -/
noncomputable def trapezoidalCenterDepth (β w hbar : ℝ) : ℝ :=
  (-(β * w - 2 * hbar) + Real.sqrt ((β * w - 2 * hbar) ^ 2 + 4 * β * w * hbar)) / 2
theorem trapezoidalCenterDepth_def :
    trapezoidalCenterDepth = fun β w hbar ↦
      (-(β * w - 2 * hbar) + Real.sqrt ((β * w - 2 * hbar) ^ 2 + 4 * β * w * hbar)) / 2 := by rfl
@[simp] theorem trapezoidalCenterDepth_apply (β w hbar : ℝ) :
    trapezoidalCenterDepth β w hbar =
      (-(β * w - 2 * hbar) + Real.sqrt ((β * w - 2 * hbar) ^ 2 + 4 * β * w * hbar)) / 2 := by rfl

/-- Shifting a symmetric trapezoidal channel of bank height $b_0 > 0$ and slope $\beta > 0$ to
$[(b_0 - h) / \beta, (b_0 - h) / \beta + w + 2 h / \beta]$ yields bank height $h > 0$. -/
theorem trapezoidalBathymetry_wet_shift {b₀ β w h : ℝ} (hb₀ : 0 < b₀) (hβ : 0 < β)
    (hh : 0 < h) (y : ℝ) :
    trapezoidalBathymetry b₀ (b₀ / β) w (b₀ / β) ((b₀ - h) / β + y) =
      trapezoidalBathymetry h (h / β) w (h / β) y := by
  have h1 : (b₀ - h) / β + y ≤ b₀ / β ↔ y ≤ h / β := by
    rw [← le_sub_iff_add_le', show b₀ / β - (b₀ - h) / β = h / β by field_simp [hβ.ne']; ring]
  have h2 : (b₀ - h) / β + y ≤ b₀ / β + w ↔ y ≤ h / β + w := by
    rw [← le_sub_iff_add_le',
      show b₀ / β + w - (b₀ - h) / β = h / β + w by field_simp [hβ.ne']; ring]
  simp only [trapezoidalBathymetry_apply, h1, h2]
  split_ifs <;> [(field_simp [hb₀.ne', hh.ne', hβ.ne']; ring); rfl;
    (field_simp [hb₀.ne', hh.ne', hβ.ne']; ring)]

/-- Wet-section average water depth $\overline{h} = \frac{\beta w + h}{\beta w + 2 h} h$ for a
symmetric trapezoidal channel. -/
theorem transverseAvg_trapezoidal_wet_depth {β w h : ℝ} (hβ : 0 < β) (hw : 0 < w) (hh : 0 < h) :
    transverseAvg (w + 2 * h / β) (fun y ↦ h - trapezoidalBathymetry h (h / β) w (h / β) y) =
      (β * w + h) / (β * w + 2 * h) * h := by
  have hside : 0 < h / β := div_pos hh hβ
  have hcont := continuous_trapezoidalBathymetry h hside.ne' hw.le (h / β)
  have hl_pos : 0 < w + 2 * h / β := by positivity
  rw [transverseAvg_sub intervalIntegrable_const (hcont.intervalIntegrable 0 (w + 2 * h / β)),
    transverseAvg_const hl_pos.ne', show w + 2 * h / β = h / β + w + h / β by ring,
    transverseAvg_trapezoidalBathymetry h hside hw.le hside]
  field_simp [hβ.ne']; ring

/-- Strict monotonicity of $h \mapsto \frac{\beta w + h}{\beta w + 2 h} h$ on $(0, \infty)$. -/
theorem strictMonoOn_trapezoidalWetAvgDepth {β w : ℝ} (hβ : 0 < β) (hw : 0 < w) :
    StrictMonoOn (trapezoidalWetAvgDepth β w) (Ioi 0) := by
  intro h₁ hh₁ h₂ hh₂ hlt; rw [mem_Ioi] at hh₁ hh₂; simp only [trapezoidalWetAvgDepth_apply]
  have hd1 : 0 < β * w + 2 * h₁ := by positivity
  have hd2 : 0 < β * w + 2 * h₂ := by positivity
  have hdiff : (β * w + h₂) / (β * w + 2 * h₂) * h₂ - (β * w + h₁) / (β * w + 2 * h₁) * h₁ =
      (h₂ - h₁) * ((β * w) ^ 2 + β * w * (h₁ + h₂) + 2 * h₁ * h₂) /
        ((β * w + 2 * h₁) * (β * w + 2 * h₂)) := by field_simp [hd1.ne', hd2.ne']; ring
  have hsub : 0 < h₂ - h₁ := sub_pos.mpr hlt
  linarith [show 0 < (h₂ - h₁) * ((β * w) ^ 2 + β * w * (h₁ + h₂) + 2 * h₁ * h₂) /
    ((β * w + 2 * h₁) * (β * w + 2 * h₂)) by positivity]

/-- Strict positivity of `trapezoidalCenterDepth β w hbar` when $\beta, w, \overline{h} > 0$. -/
theorem trapezoidalCenterDepth_pos {β w hbar : ℝ} (hβ : 0 < β) (hw : 0 < w)
    (hhbar : 0 < hbar) : 0 < trapezoidalCenterDepth β w hbar := by
  rw [trapezoidalCenterDepth_apply]
  have hlt : β * w - 2 * hbar < Real.sqrt ((β * w - 2 * hbar) ^ 2 + 4 * β * w * hbar) := by
    by_cases hle : β * w - 2 * hbar ≤ 0
    · linarith [Real.sqrt_pos.mpr (show 0 < (β * w - 2 * hbar) ^ 2 + 4 * β * w * hbar by
        positivity)]
    · push Not at hle; rw [Real.lt_sqrt hle.le]
      linarith [show 0 < 4 * β * w * hbar by positivity]
  linarith

/-- Right-inverse property: `trapezoidalWetAvgDepth` of `trapezoidalCenterDepth` recovers
$\overline{h} > 0$. -/
theorem trapezoidalWetAvgDepth_centerDepth {β w hbar : ℝ} (hβ : 0 < β) (hw : 0 < w)
    (hhbar : 0 < hbar) : trapezoidalWetAvgDepth β w (trapezoidalCenterDepth β w hbar) = hbar := by
  set h := trapezoidalCenterDepth β w hbar
  have hh : 0 < h := trapezoidalCenterDepth_pos hβ hw hhbar
  have hdef : 2 * h + (β * w - 2 * hbar) =
      Real.sqrt ((β * w - 2 * hbar) ^ 2 + 4 * β * w * hbar) := by
    dsimp [h, trapezoidalCenterDepth]; ring
  have hsq : (2 * h + (β * w - 2 * hbar)) ^ 2 = (β * w - 2 * hbar) ^ 2 + 4 * β * w * hbar := by
    rw [hdef, Real.sq_sqrt (by positivity)]
  have hquad : h ^ 2 + (β * w - 2 * hbar) * h - β * w * hbar = 0 := by linear_combination hsq / 4
  rw [trapezoidalWetAvgDepth_apply]
  have hden : 0 < β * w + 2 * h := by positivity
  field_simp [hden.ne']; linarith

/-- Left-inverse property: `trapezoidalCenterDepth` of `trapezoidalWetAvgDepth` recovers
$h > 0$. -/
theorem trapezoidalCenterDepth_wetAvgDepth {β w h : ℝ} (hβ : 0 < β) (hw : 0 < w) (hh : 0 < h) :
    trapezoidalCenterDepth β w (trapezoidalWetAvgDepth β w h) = h := by
  set hbar := trapezoidalWetAvgDepth β w h
  have hhbar : 0 < hbar := by dsimp [hbar, trapezoidalWetAvgDepth]; positivity
  exact (strictMonoOn_trapezoidalWetAvgDepth hβ hw).injOn
    (trapezoidalCenterDepth_pos hβ hw hhbar) hh
    (trapezoidalWetAvgDepth_centerDepth hβ hw hhbar)

/-- The symmetric trapezoidal wet-section average depth maps $(0, \infty)$ bijectively onto
$(0, \infty)$ for $\beta > 0$ and $w > 0$. -/
theorem bijOn_trapezoidalWetAvgDepth {β w : ℝ} (hβ : 0 < β) (hw : 0 < w) :
    BijOn (trapezoidalWetAvgDepth β w) (Ioi 0) (Ioi 0) := by
  refine ⟨fun h hh ↦ ?_, (strictMonoOn_trapezoidalWetAvgDepth hβ hw).injOn, fun hbar hhbar ↦ ?_⟩
  · rw [mem_Ioi] at hh ⊢; rw [trapezoidalWetAvgDepth_apply]; positivity
  · rw [mem_Ioi] at hhbar
    exact ⟨trapezoidalCenterDepth β w hbar, trapezoidalCenterDepth_pos hβ hw hhbar,
      trapezoidalWetAvgDepth_centerDepth hβ hw hhbar⟩

/-- Transverse average $A_{\mathrm{banks}} / 3 + 2 A_{\mathrm{axis}} / 3$ of a symmetric parabolic
wave amplitude profile across $[0, l]$. -/
theorem transverseAvg_parabolic_amplitude (A_axis A_banks : ℝ) {l : ℝ} (hl : 0 < l) :
    transverseAvg l (fun y ↦ A_axis + (A_banks - A_axis) * ((2 * y - l) / l) ^ 2) =
      A_banks / 3 + 2 * A_axis / 3 := by
  have hcongr : ∫ y in (0 : ℝ)..l, (A_axis + (A_banks - A_axis) * ((2 * y - l) / l) ^ 2) =
      ∫ y in (0 : ℝ)..l,
        (A_banks + (-4 * (A_banks - A_axis) / l) * (y - 0) +
          (4 * (A_banks - A_axis) / l ^ 2) * (y - 0) ^ 2) :=
    intervalIntegral.integral_congr fun y _ ↦ by field_simp [hl.ne']; ring
  rw [transverseAvg_def, hcongr, integral_quad0]; field_simp [hl.ne']; ring

end Papers.arxiv_2408_08625
