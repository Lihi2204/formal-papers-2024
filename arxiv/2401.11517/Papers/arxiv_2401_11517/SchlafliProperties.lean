module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey A. Shoom, "Computation of the
   Schläfli Function", arXiv:2401.11517, https://arxiv.org/abs/2401.11517, DOI:
   https://doi.org/10.1109/tit.2024.3511134. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11517.Defs
public import PaperLib.Geometry.Sphere.Girard
import PaperLib.Analysis.SpecialFunctions.LogCosine
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Analytical and Geometric Properties of the Schläfli Function

This module formalizes the geometric normalizations, low-dimensional closed forms, Girard
spherical-excess bridge, branch-endpoint non-differentiability disproofs, continuity, Schläfli
differential recurrence, special values, Ruben Gaussian integral identity, left orthant limit,
strict positivity, and recursive integral representations from Sections 1 and 2 of A. A. Shoom,
*Computation of the Schläfli Function* (`arXiv:2401.11517`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_11517.unitSphereArea_eq_two_mul_pi_rpow_div_Gamma`,
  `Papers.arxiv_2401_11517.unitBallVolume_eq_pi_rpow_div_Gamma`: Gamma-function formulas for unit
  sphere surface area $S_n$ and unit ball volume $V_n$.
* `Papers.arxiv_2401_11517.schlafliFn_two_of_one_le_abs`,
  `Papers.arxiv_2401_11517.schlafliFn_three_of_one_le_abs`,
  `Papers.arxiv_2401_11517.schlafliAngleFn_two`,
  `Papers.arxiv_2401_11517.schlafliAngleFn_three`,
  `Papers.arxiv_2401_11517.toSphere_volume_equilateral_sphericalTriangle`: closed forms for
  $n \in \{2, 3\}$ and Girard's spherical-excess identity for equilateral spherical triangles.
* `Papers.arxiv_2401_11517.hasDerivAt_schlafliFn_two`,
  `Papers.arxiv_2401_11517.not_differentiableWithinAt_schlafliFn_two_Ici_one`,
  `Papers.arxiv_2401_11517.not_differentiableWithinAt_schlafliFn_two_Iic_neg_one`: derivative of
  $f_2$ on $|x| > 1$ and one-sided non-differentiability at $x = \pm 1$.
* `Papers.arxiv_2401_11517.hasDerivAt_schlafliFn_of_gt`,
  `Papers.arxiv_2401_11517.hasDerivAt_schlafliFn_of_lt_neg_one`,
  `Papers.arxiv_2401_11517.deriv_schlafliFn`: Schläfli differential recurrence
  $f'_n(x) = f_{n-2}(x - 2) f'_2(x)$ on $(n - 1, +\infty)$ and $(-\infty, -1)$.
* `Papers.arxiv_2401_11517.schlafliFn_self_sub_one`,
  `Papers.arxiv_2401_11517.schlafliFn_neg_one`,
  `Papers.arxiv_2401_11517.schlafliFn_neg_two`,
  `Papers.arxiv_2401_11517.tendsto_schlafliFn_atBot`,
  `Papers.arxiv_2401_11517.schlafliFn_pos_of_le_neg_one`,
  `Papers.arxiv_2401_11517.schlafliFn_pos_of_gt`: special values at $n - 1$, $-1$, $-2$, left
  orthant limit $1 / n!$, and strict positivity on both branches.
* `Papers.arxiv_2401_11517.schlafliFn_eq_integral_from_sub_one`,
  `Papers.arxiv_2401_11517.schlafliFn_eq_self_add_integral`,
  `Papers.arxiv_2401_11517.schlafliFn_eq_inv_factorial_add_integral_Iic`: integral
  representations on $[n - 1, +\infty)$ and $(-\infty, -1]$.

## Source correspondence

* `main.tex` (`arXiv:2401.11517`, Sections 1--2):
  - `\label{0.0}`--`\label{0.4}` (`main.tex:46-68`):
    `unitSphereArea_eq_two_mul_pi_rpow_div_Gamma`, `unitBallVolume_eq_pi_rpow_div_Gamma`,
    `schlafliAngleFn_two`, `schlafliAngleFn_three`, `regularSphericalSimplexVolume_two`,
    `regularSphericalSimplexVolume_three`, `toSphere_volume_equilateral_sphericalTriangle`,
    `schlafliFn_two_of_one_le_abs`, `schlafliFn_three_of_one_le_abs`,
    `schlafliFn_eq_schlafliAngleFn_arcsec_div_two`.
  - `\label{1.1}`, `\label{1.2}` (`main.tex:110-120`):
    `hasDerivAt_schlafliFn_two`, `deriv_schlafliFn_two`, `hasDerivAt_schlafliFn_of_gt`,
    `hasDerivAt_schlafliFn_of_lt_neg_one`, `deriv_schlafliFn`.
  - `\label{1.3}`, `\label{1.4}` (`main.tex:123-130`): `schlafliFn_neg_two`, `schlafliFn_neg_one`,
    `schlafliFn_self_sub_one`, `tendsto_schlafliFn_atBot`.
  - `\label{1.5}`, `\label{1.6}` (`main.tex:133-140`): `schlafliFn_eq_integral_from_sub_one`,
    `schlafliFn_eq_self_add_integral`, `integrableOn_schlafliLeftKernel_Iic`,
    `schlafliFn_eq_inv_factorial_add_integral_Iic`.

## Formalization Notes

* In `\label{1.2}` (`main.tex:115` in `arXiv:2401.11517`), the domain of the derivative formula
  $f'_2(x) = \frac{1}{\pi |x| \sqrt{x^2 - 1}}$ is printed with the non-strict inequality
  $|x| \ge 1$. At the branch endpoints $x = \pm 1$ the denominator vanishes and $f_2$ is not
  differentiable even one-sidedly; `hasDerivAt_schlafliFn_two` states the derivative on $1 < |x|$,
  and `not_differentiableWithinAt_schlafliFn_two_Ici_one` and
  `not_differentiableWithinAt_schlafliFn_two_Iic_neg_one` verify non-differentiability at $\pm 1$.
* In `\label{1.3}` (`main.tex:124` in `arXiv:2401.11517`), matching Section 1.1's geometric scope,
  $f_n(-1) = 2^{n - 1} / n!$ requires $n \ge 1$ (`schlafliFn_neg_one`) and $f_n(n - 1) = 0$
  requires $n \ge 2$ (`schlafliFn_self_sub_one`), since $f_0 \equiv f_1 \equiv 1$ by `\label{1.1a}`.
-/

public section

namespace Papers.arxiv_2401_11517

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### Unit sphere area, low-dimensional closed forms, and Girard's theorem -/

/-- Gamma-function formula $S_n = 2 \pi^{n / 2} / \Gamma(n / 2)$ for $n \ge 1$. -/
theorem unitSphereArea_eq_two_mul_pi_rpow_div_Gamma {n : ℕ} (hn : 1 ≤ n) :
    Metric.unitSphereArea n = 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
  have hn0 : ((n : ℝ) / 2) ≠ 0 := by positivity
  rw [Metric.unitSphereArea_def, Metric.unitBallVolume_def, Real.Gamma_add_one hn0]
  field_simp [hn0, (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 2)).ne']

/-- Gamma-function formula $V_n = \pi^{n / 2} / \Gamma(n / 2 + 1)$ for the volume of the unit ball
in $\mathbb{R}^n$. -/
theorem unitBallVolume_eq_pi_rpow_div_Gamma (n : ℕ) :
    Metric.unitBallVolume n = Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) :=
  Metric.unitBallVolume_def n

/-- Circumference $S_2 = 2 \pi$ of the unit circle in $\mathbb{R}^2$. -/
theorem unitSphereArea_two : Metric.unitSphereArea 2 = 2 * Real.pi := by
  rw [Metric.unitSphereArea_def, Metric.unitBallVolume_two]; push_cast; ring

/-- Surface area $S_3 = 4 \pi$ of the unit $2$-sphere in $\mathbb{R}^3$. -/
theorem unitSphereArea_three : Metric.unitSphereArea 3 = 4 * Real.pi := by
  rw [unitSphereArea_eq_two_mul_pi_rpow_div_Gamma (by omega)]; push_cast
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, show (1 / 2 : ℝ) + 1 = 1 + 1 / 2 by ring, Real.rpow_add Real.pi_pos,
    Real.rpow_one, Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

private lemma intervalIntegrable_arcsec_deriv_right {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (fun z : ℝ ↦ 1 / (z * Real.sqrt (z ^ 2 - 1))) volume a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (le_of_not_ge hab)).symm
  have hdom : IntervalIntegrable (fun z : ℝ ↦ (z - 1) ^ (-1 / 2 : ℝ)) volume a b := by
    simpa only [sub_add_cancel] using (intervalIntegral.intervalIntegrable_rpow'
      (a := a - 1) (b := b - 1) (by norm_num : (-1 : ℝ) < -1 / 2)).comp_sub_right 1 (by simp)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hdom ⊢
  refine hdom.mono' ((continuousOn_const.div (by fun_prop) fun z hz ↦ mul_ne_zero
    (by linarith [hz.1]) (Real.sqrt_pos.mpr (by nlinarith [hz.1])).ne').aestronglyMeasurable
    measurableSet_Ioo) ((ae_restrict_mem measurableSet_Ioo).mono fun z hz ↦ ?_)
  have hpos : 0 < z * Real.sqrt (z ^ 2 - 1) :=
    mul_pos (by linarith [hz.1]) (Real.sqrt_pos.mpr (by nlinarith [hz.1]))
  rw [Real.norm_of_nonneg (one_div_nonneg.mpr hpos.le), one_div,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by linarith [hz.1]),
    inv_le_inv₀ hpos (Real.rpow_pos_of_pos (by linarith [hz.1]) _), ← Real.sqrt_eq_rpow]
  simpa using mul_le_mul (by linarith [hz.1] : (1 : ℝ) ≤ z)
    (Real.sqrt_le_sqrt (by nlinarith [hz.1])) (Real.sqrt_nonneg _) (by linarith [hz.1])

private lemma intervalIntegrable_arcsec_deriv_left {a b : ℝ} (ha : a ≤ -1) (hb : b ≤ -1) :
    IntervalIntegrable (fun z : ℝ ↦ 1 / (|z| * Real.sqrt (z ^ 2 - 1))) volume a b := by
  have h := IntervalIntegrable.comp_mul_left (c := -1)
    (intervalIntegrable_arcsec_deriv_right (a := -b) (b := -a) (by linarith) (by linarith))
  refine IntervalIntegrable.congr_uIoo (f := fun z : ℝ ↦ 1 / ((-z) * Real.sqrt ((-z) ^ 2 - 1)))
    (by simpa [div_neg, div_one, neg_neg, neg_one_mul] using h.symm) fun z hz ↦ ?_
  dsimp only; rw [abs_of_neg (by linarith [hz.2, max_le ha hb] : z < 0), neg_sq]

private lemma integral_arcsec_deriv_right {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∫ z in a..b, 1 / (z * Real.sqrt (z ^ 2 - 1)) = Real.arcsec b - Real.arcsec a := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this hb ha (le_of_not_ge hab)]; ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (Real.continuousOn_arcsec_Ici.mono fun _ hz ↦ mem_Ici.mpr (ha.trans hz.1))
    (fun _ hz ↦ Real.hasDerivAt_arcsec_of_one_lt (lt_of_le_of_lt ha hz.1))
    (intervalIntegrable_arcsec_deriv_right ha hb)

private lemma integral_arcsec_deriv_left {x : ℝ} (hx : x ≤ -1) :
    ∫ z in x..(-1 : ℝ), 1 / (|z| * Real.sqrt (z ^ 2 - 1)) = Real.pi - Real.arcsec x := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (Real.continuousOn_arcsec_Iic.mono Icc_subset_Iic_self)
    (fun _ hz ↦ Real.hasDerivAt_arcsec (by rw [abs_of_neg (by linarith [hz.2])]; linarith [hz.2]))
    (intervalIntegrable_arcsec_deriv_left hx le_rfl), Real.arcsec_neg_one]

/-- Closed form $f_2(x) = \frac{1}{\pi} \mathrm{arcsec}(x)$ on $x \ge 1$. -/
theorem schlafliFn_two_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    schlafliFn 2 x = (1 / Real.pi) * Real.arcsec x := by
  rw [schlafliFn_add_two_of_gt_neg_one 0 (by linarith)]
  simp only [Nat.zero_add, Nat.cast_one, schlafliFn_zero]
  rw [integral_arcsec_deriv_right le_rfl hx, Real.arcsec_one, sub_zero]

/-- Closed form $f_2(x) = \frac{1}{\pi} \mathrm{arcsec}(x)$ on $x \le -1$. -/
theorem schlafliFn_two_of_le_neg_one {x : ℝ} (hx : x ≤ -1) :
    schlafliFn 2 x = (1 / Real.pi) * Real.arcsec x := by
  rw [schlafliFn_add_two_of_le_neg_one 0 hx]
  simp only [Nat.zero_add, pow_one, Nat.factorial_two, Nat.cast_ofNat, schlafliFn_zero]
  rw [integral_arcsec_deriv_left hx]; field_simp [Real.pi_ne_zero]; ring

/-- Closed form $f_2(x) = \frac{1}{\pi} \mathrm{arcsec}(x)$ for all $|x| \ge 1$. -/
theorem schlafliFn_two_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    schlafliFn 2 x = (1 / Real.pi) * Real.arcsec x :=
  (le_abs.mp hx).elim schlafliFn_two_of_one_le (fun h ↦ schlafliFn_two_of_le_neg_one (by linarith))

/-- Closed form $f_3(x) = \frac{1}{\pi} \mathrm{arcsec}(x) - \frac{1}{3}$ on $x \ge 1$. -/
theorem schlafliFn_three_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    schlafliFn 3 x = (1 / Real.pi) * Real.arcsec x - 1 / 3 := by
  rw [schlafliFn_add_two_of_gt_neg_one 1 (by linarith)]
  simp only [Nat.reduceAdd, Nat.cast_ofNat, schlafliFn_one]
  rw [integral_arcsec_deriv_right (by norm_num) hx, Real.arcsec_two]; field_simp [Real.pi_ne_zero]

/-- Closed form $f_3(x) = \frac{1}{\pi} \mathrm{arcsec}(x) - \frac{1}{3}$ on $x \le -1$. -/
theorem schlafliFn_three_of_le_neg_one {x : ℝ} (hx : x ≤ -1) :
    schlafliFn 3 x = (1 / Real.pi) * Real.arcsec x - 1 / 3 := by
  rw [schlafliFn_add_two_of_le_neg_one 1 hx]; simp only [Nat.reduceAdd, schlafliFn_one]
  rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial],
    integral_arcsec_deriv_left hx]; field_simp [Real.pi_ne_zero]; ring

/-- Closed form $f_3(x) = \frac{1}{\pi} \mathrm{arcsec}(x) - \frac{1}{3}$ for all $|x| \ge 1$. -/
theorem schlafliFn_three_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    schlafliFn 3 x = (1 / Real.pi) * Real.arcsec x - 1 / 3 :=
  (le_abs.mp hx).elim schlafliFn_three_of_one_le
    (fun h ↦ schlafliFn_three_of_le_neg_one (by linarith))

/-- Angular substitution identity $f_n(x) = F_n(\mathrm{arcsec}(x) / 2)$ for $|x| \ge 1$. -/
theorem schlafliFn_eq_schlafliAngleFn_arcsec_div_two {n : ℕ} {x : ℝ} (hx : 1 ≤ |x|) :
    schlafliFn n x = schlafliAngleFn n (Real.arcsec x / 2) := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have h2 : 2 * (Real.arcsec x / 2) = Real.arcsec x := by ring
  rw [schlafliAngleFn_of_cos_ne_zero n (by rw [h2, Real.cos_arcsec hx]; exact inv_ne_zero hx0), h2,
    Real.sec_arcsec hx]

private lemma eq_pi_div_two_of_cos_eq_zero {t : ℝ} (ht : t ∈ Icc 0 Real.pi)
    (hcos : Real.cos t = 0) : t = Real.pi / 2 := by
  rcases lt_trichotomy t (Real.pi / 2) with hlt | rfl | hgt
  · exact absurd hcos (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], hlt⟩).ne'
  · rfl
  · have h := Real.cos_pos_of_mem_Ioo (x := Real.pi - t)
      ⟨by linarith [ht.2, Real.pi_pos], by linarith⟩
    rw [Real.cos_pi_sub] at h; linarith

private lemma one_le_abs_sec {t : ℝ} (hcos : Real.cos t ≠ 0) : 1 ≤ |Real.sec t| := by
  rw [Real.sec_def, abs_inv]; exact (one_le_inv₀ (abs_pos.mpr hcos)).mpr (Real.abs_cos_le_one t)

/-- Angular Schläfli closed form $F_2(\alpha) = 2 \alpha / \pi$ on $[0, \pi / 2]$. -/
theorem schlafliAngleFn_two {α : ℝ} (hα : α ∈ Icc 0 (Real.pi / 2)) :
    schlafliAngleFn 2 α = 2 * α / Real.pi := by
  by_cases hcos : Real.cos (2 * α) = 0
  · rw [schlafliAngleFn_of_cos_eq_zero 2 hcos,
      eq_pi_div_two_of_cos_eq_zero ⟨by linarith [hα.1], by linarith [hα.2]⟩ hcos]
    norm_num [Nat.factorial]; field_simp [Real.pi_ne_zero]
  · rw [schlafliAngleFn_of_cos_ne_zero 2 hcos, schlafliFn_two_of_one_le_abs (one_le_abs_sec hcos),
      Real.arcsec_sec (by linarith [hα.1]) (by linarith [hα.2])
        (fun h ↦ hcos (by rw [h, Real.cos_pi_div_two]))]; ring

/-- Angular Schläfli closed form $F_3(\alpha) = 2 \alpha / \pi - 1 / 3$ on $[0, \pi / 2]$. -/
theorem schlafliAngleFn_three {α : ℝ} (hα : α ∈ Icc 0 (Real.pi / 2)) :
    schlafliAngleFn 3 α = 2 * α / Real.pi - 1 / 3 := by
  by_cases hcos : Real.cos (2 * α) = 0
  · rw [schlafliAngleFn_of_cos_eq_zero 3 hcos,
      eq_pi_div_two_of_cos_eq_zero ⟨by linarith [hα.1], by linarith [hα.2]⟩ hcos]
    norm_num [Nat.factorial]; field_simp [Real.pi_ne_zero]; ring
  · rw [schlafliAngleFn_of_cos_ne_zero 3 hcos, schlafliFn_three_of_one_le_abs (one_le_abs_sec hcos),
      Real.arcsec_sec (by linarith [hα.1]) (by linarith [hα.2])
        (fun h ↦ hcos (by rw [h, Real.cos_pi_div_two]))]; ring

/-- Circular-arc length $V_2(\alpha) = 2 \alpha$ for $\alpha \in [0, \pi / 2]$. -/
theorem regularSphericalSimplexVolume_two {α : ℝ} (hα : α ∈ Icc 0 (Real.pi / 2)) :
    regularSphericalSimplexVolume 2 α = 2 * α := by
  rw [regularSphericalSimplexVolume_apply, unitSphereArea_two, schlafliAngleFn_two hα]
  norm_num [Nat.factorial]; field_simp [Real.pi_ne_zero]

/-- Regular spherical triangle area $V_3(\alpha) = 6 \alpha - \pi$ for $\alpha \in [0, \pi / 2]$. -/
theorem regularSphericalSimplexVolume_three {α : ℝ} (hα : α ∈ Icc 0 (Real.pi / 2)) :
    regularSphericalSimplexVolume 3 α = 6 * α - Real.pi := by
  rw [regularSphericalSimplexVolume_apply, unitSphereArea_three, schlafliAngleFn_three hα]
  norm_num [Nat.factorial]; field_simp [Real.pi_ne_zero]; ring

/-- Girard's theorem for an equilateral spherical triangle of vertex angle $2 \alpha$ on $S^2$. -/
theorem toSphere_volume_equilateral_sphericalTriangle
    {a b c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![a.1, b.1, c.1]) {α : ℝ}
    (habc : InnerProductGeometry.sphericalAngle a b c = 2 * α)
    (hbca : InnerProductGeometry.sphericalAngle b c a = 2 * α)
    (hcab : InnerProductGeometry.sphericalAngle c a b = 2 * α) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (InnerProductGeometry.sphericalTriangle a b c) = ENNReal.ofReal (6 * α - Real.pi) := by
  rw [InnerProductGeometry.toSphere_volume_sphericalTriangle hli,
    InnerProductGeometry.sphericalTriangleExcess_apply, habc, hbca, hcab]; ring_nf

/-- Direct bridge between equilateral spherical triangle `toSphere` volume and
`regularSphericalSimplexVolume 3 α`. -/
theorem toSphere_volume_equilateral_sphericalTriangle_eq_regularSphericalSimplexVolume
    {a b c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![a.1, b.1, c.1]) {α : ℝ} (hα : α ∈ Icc 0 (Real.pi / 2))
    (habc : InnerProductGeometry.sphericalAngle a b c = 2 * α)
    (hbca : InnerProductGeometry.sphericalAngle b c a = 2 * α)
    (hcab : InnerProductGeometry.sphericalAngle c a b = 2 * α) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (InnerProductGeometry.sphericalTriangle a b c) =
      ENNReal.ofReal (regularSphericalSimplexVolume 3 α) := by
  rw [toSphere_volume_equilateral_sphericalTriangle hli habc hbca hcab,
    regularSphericalSimplexVolume_three hα]

/-! ### Derivative of $f_2$, branch-point non-differentiability, and Schläfli recurrence -/

/-- Derivative formula $f'_2(x) = \frac{1}{\pi |x| \sqrt{x^2 - 1}}$ on $|x| > 1$. -/
theorem hasDerivAt_schlafliFn_two {x : ℝ} (hx : 1 < |x|) :
    HasDerivAt (schlafliFn 2) (1 / (Real.pi * |x| * Real.sqrt (x ^ 2 - 1))) x :=
  (((Real.hasDerivAt_arcsec hx).const_mul (1 / Real.pi)).congr_of_eventuallyEq <| by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    exact schlafliFn_two_of_one_le_abs hy.le).congr_deriv (by ring)

/-- Pointwise `deriv` formula for $f_2(x)$ when $|x| > 1$. -/
theorem deriv_schlafliFn_two {x : ℝ} (hx : 1 < |x|) :
    deriv (schlafliFn 2) x = 1 / (Real.pi * |x| * Real.sqrt (x ^ 2 - 1)) :=
  (hasDerivAt_schlafliFn_two hx).deriv

/-- Right branch point: $f_2$ is not differentiable within $[1, +\infty)$ at $x = 1$. -/
theorem not_differentiableWithinAt_schlafliFn_two_Ici_one :
    ¬ DifferentiableWithinAt ℝ (schlafliFn 2) (Ici 1) 1 := fun h ↦ by
  have heq : EqOn Real.arcsec (fun y ↦ Real.pi * schlafliFn 2 y) (Ici 1) := fun _ hy ↦ by
    dsimp only; rw [schlafliFn_two_of_one_le hy]; field_simp [Real.pi_ne_zero]
  exact Real.not_differentiableWithinAt_arcsec_Ici_one
    ((h.const_mul Real.pi).congr heq (heq self_mem_Ici))

/-- Right branch point: $f_2$ is not differentiable at $x = 1$. -/
theorem not_differentiableAt_schlafliFn_two_one : ¬ DifferentiableAt ℝ (schlafliFn 2) 1 :=
  fun h ↦ not_differentiableWithinAt_schlafliFn_two_Ici_one h.differentiableWithinAt

/-- Left branch point: $f_2$ is not differentiable within $(-\infty, -1]$ at $x = -1$. -/
theorem not_differentiableWithinAt_schlafliFn_two_Iic_neg_one :
    ¬ DifferentiableWithinAt ℝ (schlafliFn 2) (Iic (-1)) (-1) := fun h ↦ by
  have heq : EqOn Real.arcsec (fun y ↦ Real.pi * schlafliFn 2 y) (Iic (-1)) := fun _ hy ↦ by
    dsimp only; rw [schlafliFn_two_of_le_neg_one hy]; field_simp [Real.pi_ne_zero]
  exact Real.not_differentiableWithinAt_arcsec_Iic_neg_one
    ((h.const_mul Real.pi).congr heq (heq self_mem_Iic))

/-- Left branch point: $f_2$ is not differentiable at $x = -1$. -/
theorem not_differentiableAt_schlafliFn_two_neg_one : ¬ DifferentiableAt ℝ (schlafliFn 2) (-1) :=
  fun h ↦ not_differentiableWithinAt_schlafliFn_two_Iic_neg_one h.differentiableWithinAt

/-- Continuity of `schlafliFn 0` on all of $\mathbb{R}$. -/
theorem continuous_schlafliFn_zero : Continuous (schlafliFn 0) := by
  rw [schlafliFn_zero_def]; exact continuous_const

/-- Continuity of `schlafliFn 1` on all of $\mathbb{R}$. -/
theorem continuous_schlafliFn_one : Continuous (schlafliFn 1) := by
  rw [schlafliFn_one_def]; exact continuous_const

private lemma continuousOn_schlafliRightKernel_of_prev {n : ℕ} (hn : 3 ≤ n)
    (hprev : ContinuousOn (schlafliFn (n - 2)) (Ici (((n - 2 : ℕ) : ℝ) - 1))) :
    ContinuousOn (fun z : ℝ ↦ schlafliFn (n - 2) (z - 2) / (z * Real.sqrt (z ^ 2 - 1)))
      (Ici ((n : ℝ) - 1)) :=
  (hprev.comp (by fun_prop) fun z hz ↦ by
    change (((n - 2 : ℕ) : ℝ) - 1) ≤ z - 2
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; linarith [mem_Ici.mp hz]).div (by fun_prop)
    fun z hz ↦ by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact mul_ne_zero (by linarith [mem_Ici.mp hz])
        (Real.sqrt_pos.mpr (by nlinarith [mem_Ici.mp hz])).ne'

/-- Continuity of `schlafliFn n` on $[n - 1, +\infty)$ for $n \ge 2$. -/
theorem continuousOn_schlafliFn_Ici {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (schlafliFn n) (Ici ((n : ℝ) - 1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn3
    · rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num]
      exact (continuousOn_const.mul Real.continuousOn_arcsec_Ici).congr fun _ hx ↦
        schlafliFn_two_of_one_le hx
    · have hker := continuousOn_schlafliRightKernel_of_prev hn3 <| by
        rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
        · exact continuous_schlafliFn_one.continuousOn
        · exact ih (n - 2) (by omega) (by omega)
      intro x hx
      have hle : (n : ℝ) - 1 ≤ x + 1 := by linarith [mem_Ici.mp hx]
      refine ContinuousWithinAt.mono_of_mem_nhdsWithin (t := Icc ((n : ℝ) - 1) (x + 1)) ?_
        (mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, mem_Iio.mpr (by linarith),
          fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩)
      have hprim := (intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (a := (n : ℝ) - 1) (b := x + 1)
        (by rw [uIcc_of_le hle]; exact (hker.mono Icc_subset_Ici_self).integrableOn_Icc)
        ).const_mul (1 / Real.pi)
      rw [uIcc_of_le hle] at hprim
      refine (hprim.congr fun y hy ↦ ?_) x ⟨hx, by linarith⟩
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [schlafliFn_of_ge_two_of_gt_neg_one hn (by linarith [hy.1]),
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

private lemma continuousOn_schlafliRightKernel {n : ℕ} (hn : 3 ≤ n) :
    ContinuousOn (fun z : ℝ ↦ schlafliFn (n - 2) (z - 2) / (z * Real.sqrt (z ^ 2 - 1)))
      (Ici ((n : ℝ) - 1)) :=
  continuousOn_schlafliRightKernel_of_prev hn <|
    (eq_or_lt_of_le hn).elim (fun h ↦ h ▸ continuous_schlafliFn_one.continuousOn)
      (fun h ↦ continuousOn_schlafliFn_Ici (by omega))

private lemma integrableOn_left_kernel_Icc {n : ℕ} (hcont : ContinuousOn (schlafliFn n) (Iic (-1)))
    {a : ℝ} (ha : a ≤ -1) :
    IntegrableOn (fun z : ℝ ↦ schlafliFn n (z - 2) / (|z| * Real.sqrt (z ^ 2 - 1)))
      (Icc a (-1)) volume := by
  have hshift : ContinuousOn (fun z : ℝ ↦ schlafliFn n (z - 2)) (Icc a (-1)) :=
    hcont.comp (by fun_prop) fun _ hz ↦ mem_Iic.mpr (by linarith [hz.2])
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hshift
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mp
    (intervalIntegrable_arcsec_deriv_left ha le_rfl)).const_mul (max C 0)).mono'
    (((hshift.mono Ioo_subset_Icc_self).div (by fun_prop) fun _ hz ↦ mul_ne_zero
      (abs_ne_zero.mpr (by linarith [hz.2])) (Real.sqrt_pos.mpr
        (by nlinarith [hz.2])).ne').aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun z hz ↦ ?_)
  have hden : 0 < |z| * Real.sqrt (z ^ 2 - 1) :=
    mul_pos (abs_pos.mpr (by linarith [hz.2])) (Real.sqrt_pos.mpr (by nlinarith [hz.2]))
  rw [norm_div, Real.norm_of_nonneg hden.le, mul_one_div]
  exact div_le_div_of_nonneg_right ((hC z ⟨hz.1.le, hz.2.le⟩).trans (le_max_left C 0)) hden.le

/-- Continuity of `schlafliFn n` on $(-\infty, -1]$ for every $n \in \mathbb{N}$. -/
theorem continuousOn_schlafliFn_Iic (n : ℕ) : ContinuousOn (schlafliFn n) (Iic (-1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact continuous_schlafliFn_zero.continuousOn
    · exact continuous_schlafliFn_one.continuousOn
    · intro x hx
      have ha : x - 1 ≤ -1 := by linarith [mem_Iic.mp hx]
      refine ContinuousWithinAt.mono_of_mem_nhdsWithin (t := Icc (x - 1) (-1)) ?_
        (mem_nhdsWithin.mpr ⟨Ioi (x - 1), isOpen_Ioi, mem_Ioi.mpr (by linarith),
          fun _ hy ↦ ⟨hy.1.le, hy.2⟩⟩)
      have hprim := (continuousOn_const
        (c := (2 : ℝ) ^ (m + 1) / ((m + 2).factorial : ℝ))).sub
        ((intervalIntegral.continuousOn_primitive_interval_left (a := x - 1) (b := -1)
          (by rw [uIcc_of_le ha]; exact integrableOn_left_kernel_Icc (ih m (by omega)) ha))
          |>.const_mul (1 / Real.pi))
      rw [uIcc_of_le ha] at hprim
      exact (hprim.congr fun _ hy ↦ schlafliFn_add_two_of_le_neg_one m hy.2) x ⟨by linarith, hx⟩

/-- Interval integrability of the right Schläfli kernel on $[n - 1, +\infty)$ for $n \ge 2$. -/
theorem intervalIntegrable_schlafliRightKernel {n : ℕ} (hn : 2 ≤ n) {a b : ℝ}
    (ha : (n : ℝ) - 1 ≤ a) (hb : (n : ℝ) - 1 ≤ b) :
    IntervalIntegrable
      (fun z : ℝ ↦ schlafliFn (n - 2) (z - 2) / (z * Real.sqrt (z ^ 2 - 1))) volume a b := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp only [Nat.sub_self, schlafliFn_zero]; push_cast at ha hb
    exact intervalIntegrable_arcsec_deriv_right (by linarith) (by linarith)
  · have hsub : uIcc a b ⊆ Ici ((n : ℝ) - 1) := fun _ hz ↦
      mem_Ici.mpr ((le_min ha hb).trans hz.1)
    exact ((continuousOn_schlafliRightKernel hn3).mono hsub).intervalIntegrable

/-- Schläfli differential recurrence $f'_n(x) = f_{n-2}(x - 2) f'_2(x)$ on $x > n - 1$. -/
theorem hasDerivAt_schlafliFn_of_gt {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : (n : ℝ) - 1 < x) :
    HasDerivAt (schlafliFn n) (schlafliFn (n - 2) (x - 2) * deriv (schlafliFn 2) x) x := by
  have hx1 : 1 < x := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hxabs : 1 < |x| := by rw [abs_of_pos (by linarith)]; exact hx1
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp only [Nat.sub_self, schlafliFn_zero, one_mul, deriv_schlafliFn_two hxabs]
    exact hasDerivAt_schlafliFn_two hxabs
  · have hker := continuousOn_schlafliRightKernel hn3
    refine (((intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_schlafliRightKernel hn le_rfl hx.le)
      ((hker.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter (μ := volume) isOpen_Ioi x hx)
      (hker.continuousAt (Ici_mem_nhds hx))).const_mul (1 / Real.pi)).congr_of_eventuallyEq ?_
      ).congr_deriv (by rw [deriv_schlafliFn_two hxabs, abs_of_pos (by linarith : 0 < x)]; ring)
    filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < x)] with u hu
    rw [schlafliFn_of_ge_two_of_gt_neg_one hn hu, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

/-- Schläfli differential recurrence $f'_n(x) = f_{n-2}(x - 2) f'_2(x)$ on $x < -1$. -/
theorem hasDerivAt_schlafliFn_of_lt_neg_one {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x < -1) :
    HasDerivAt (schlafliFn n) (schlafliFn (n - 2) (x - 2) * deriv (schlafliFn 2) x) x := by
  have hxabs : 1 < |x| := by rw [abs_of_neg (by linarith)]; linarith
  set a : ℝ := x - 1
  have ha : a ≤ -1 := by dsimp [a]; linarith
  have hker : ContinuousOn
      (fun z : ℝ ↦ schlafliFn (n - 2) (z - 2) / (|z| * Real.sqrt (z ^ 2 - 1))) (Iio (-1)) :=
    ((continuousOn_schlafliFn_Iic (n - 2)).comp (by fun_prop) fun _ hz ↦
      mem_Iic.mpr (by linarith [mem_Iio.mp hz])).div (by fun_prop) fun _ hz ↦
      mul_ne_zero (abs_ne_zero.mpr (by linarith [mem_Iio.mp hz]))
        (Real.sqrt_pos.mpr (by nlinarith [mem_Iio.mp hz])).ne'
  have hint : IntervalIntegrable
      (fun z : ℝ ↦ schlafliFn (n - 2) (z - 2) / (|z| * Real.sqrt (z ^ 2 - 1))) volume a (-1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
      (integrableOn_left_kernel_Icc (continuousOn_schlafliFn_Iic (n - 2)) ha)
  have hftc := (hasDerivAt_const x ((2 : ℝ) ^ (n - 1) / (n.factorial : ℝ) - (1 / Real.pi) *
      ∫ z in a..(-1 : ℝ), schlafliFn (n - 2) (z - 2) / (|z| * Real.sqrt (z ^ 2 - 1)))).add
    ((intervalIntegral.integral_hasDerivAt_right
      (hint.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ha]; exact ⟨by linarith, hx.le⟩)))
      (hker.stronglyMeasurableAtFilter (μ := volume) isOpen_Iio x hx)
      (hker.continuousAt (Iio_mem_nhds hx))).const_mul (1 / Real.pi))
  refine (hftc.congr_of_eventuallyEq ?_).congr_deriv (by rw [deriv_schlafliFn_two hxabs]; ring)
  filter_upwards [Ioo_mem_nhds (by dsimp [a]; linarith : a < x) hx] with u hu
  have hmem : u ∈ uIcc a (-1) := by rw [uIcc_of_le ha]; exact ⟨hu.1.le, hu.2.le⟩
  dsimp only [Pi.add_apply]
  rw [schlafliFn_of_ge_two_of_le_neg_one hn hu.2.le,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left hmem)) (hint.mono_set (uIcc_subset_uIcc_right hmem))]
  ring

/-- Pointwise `deriv` form of the Schläfli recurrence on $x > n - 1$. -/
theorem deriv_schlafliFn_of_gt {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : (n : ℝ) - 1 < x) :
    deriv (schlafliFn n) x = schlafliFn (n - 2) (x - 2) * deriv (schlafliFn 2) x :=
  (hasDerivAt_schlafliFn_of_gt hn hx).deriv

/-- Pointwise `deriv` form of the Schläfli recurrence on $x < -1$. -/
theorem deriv_schlafliFn_of_lt_neg_one {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x < -1) :
    deriv (schlafliFn n) x = schlafliFn (n - 2) (x - 2) * deriv (schlafliFn 2) x :=
  (hasDerivAt_schlafliFn_of_lt_neg_one hn hx).deriv

/-- Unified `deriv` form of the Schläfli recurrence on $x < -1 \lor n - 1 < x$. -/
theorem deriv_schlafliFn {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x < -1 ∨ (n : ℝ) - 1 < x) :
    deriv (schlafliFn n) x = schlafliFn (n - 2) (x - 2) * deriv (schlafliFn 2) x :=
  hx.elim (deriv_schlafliFn_of_lt_neg_one hn) (deriv_schlafliFn_of_gt hn)

/-! ### Boundary values, Ruben Gaussian integral, and left improper integral -/

private lemma eq_of_continuousOn_Icc_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) : f a = f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨_, _, h⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hcont hderiv
    linarith [(div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]

/-- Vanishing $f_n(n - 1) = 0$ at the right branch endpoint for $n \ge 2$. -/
theorem schlafliFn_self_sub_one {n : ℕ} (hn : 2 ≤ n) : schlafliFn n ((n : ℝ) - 1) = 0 := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [schlafliFn_of_ge_two_of_gt_neg_one hn (by linarith), Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_one, intervalIntegral.integral_same, mul_zero]

/-- Special value $f_n(-1) = 2^{n - 1} / n!$ at $x = -1$ for $n \ge 1$. -/
theorem schlafliFn_neg_one {n : ℕ} (hn : 1 ≤ n) :
    schlafliFn n (-1) = (2 : ℝ) ^ (n - 1) / (n.factorial : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · rw [schlafliFn_of_ge_two_of_le_neg_one hn2 le_rfl, intervalIntegral.integral_same, mul_zero,
      sub_zero]

/-- Integral representation $f_n(x) = \frac{1}{\pi} \int_{n - 1}^x \dots$ for $x \ge n - 1$. -/
theorem schlafliFn_eq_integral_from_sub_one {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : (n : ℝ) - 1 ≤ x) :
    schlafliFn n x = (1 / Real.pi) *
        ∫ z in ((n : ℝ) - 1)..x, schlafliFn (n - 2) (z - 2) / (z * Real.sqrt (z ^ 2 - 1)) := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [schlafliFn_of_ge_two_of_gt_neg_one hn (by linarith), Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_one]

/-- Integral identity $f_n(x) = f_n(n) + \frac{1}{\pi} \int_n^x \dots$ for $x \ge n - 1$. -/
theorem schlafliFn_eq_self_add_integral {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : (n : ℝ) - 1 ≤ x) :
    schlafliFn n x = schlafliFn n n + (1 / Real.pi) *
        ∫ z in (n : ℝ)..x, schlafliFn (n - 2) (z - 2) / (z * Real.sqrt (z ^ 2 - 1)) := by
  rw [schlafliFn_eq_integral_from_sub_one hn hx,
    schlafliFn_eq_integral_from_sub_one hn (by linarith : (n : ℝ) - 1 ≤ (n : ℝ)), ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_schlafliRightKernel hn le_rfl (by linarith))
      (intervalIntegrable_schlafliRightKernel hn (by linarith) hx)]

private lemma integral_exp_neg_mul_sq_div_two {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, Real.exp (-a * t ^ 2 / 2) = Real.sqrt (2 * Real.pi / a) := by
  have h1 : ∀ t : ℝ, -(a / 2) * t ^ 2 = -a * t ^ 2 / 2 := fun _ ↦ by ring
  have h2 : Real.pi / (a / 2) = 2 * Real.pi / a := by field_simp [ha.ne']
  simpa only [h1, h2] using integral_gaussian (a / 2)

private lemma integral_stdNormal : ∫ t : ℝ, Real.exp (-t ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
  simpa using integral_exp_neg_mul_sq_div_two one_pos

private lemma integral_Ioi_stdNormal :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) = Real.sqrt (2 * Real.pi) / 2 := by
  have h1 : ∀ t : ℝ, -(1 / 2 : ℝ) * t ^ 2 = -t ^ 2 / 2 := fun _ ↦ by ring
  have h2 : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  simpa only [h1, h2] using integral_gaussian_Ioi (1 / 2)

private lemma integrable_stdNormal : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) :=
  (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr <|
    Filter.Eventually.of_forall fun _ ↦ by dsimp only; congr 1; ring

private noncomputable def stdNormalCdf (u : ℝ) : ℝ :=
  (1 + TauCeti.Real.erf (u / Real.sqrt 2)) / 2

private lemma hasDerivAt_stdNormalCdf (u : ℝ) :
    HasDerivAt stdNormalCdf ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / 2)) u := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x / Real.sqrt 2) (1 / Real.sqrt 2) u := by
    simpa [one_div] using (hasDerivAt_id u).div_const (Real.sqrt 2)
  refine ((((TauCeti.Real.hasDerivAt_erf (u / Real.sqrt 2)).comp u hlin).const_add 1).div_const
    2).congr_deriv ?_
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    neg_div]; ring

private lemma continuous_stdNormalCdf : Continuous stdNormalCdf :=
  ((TauCeti.Real.continuous_erf.comp (continuous_id.div_const _)).const_add 1).div_const 2

private lemma tendsto_stdNormalCdf_atTop : Tendsto stdNormalCdf atTop (𝓝 1) := by
  have h := ((TauCeti.Real.tendsto_erf_atTop.comp (tendsto_id.atTop_div_const
    (Real.sqrt_pos.mpr two_pos))).const_add 1).div_const 2
  rw [show (1 + 1 : ℝ) / 2 = 1 by norm_num] at h; exact h.congr fun _ ↦ rfl

private lemma tendsto_stdNormalCdf_atBot : Tendsto stdNormalCdf atBot (𝓝 0) := by
  have h := ((TauCeti.Real.tendsto_erf_atBot.comp (tendsto_id.atBot_div_const
    (Real.sqrt_pos.mpr two_pos))).const_add 1).div_const 2
  rw [show (1 + -1 : ℝ) / 2 = 0 by norm_num] at h; exact h.congr fun _ ↦ rfl

private lemma abs_stdNormalCdf_pow_le_one (u : ℝ) (n : ℕ) : |stdNormalCdf u| ^ n ≤ 1 := by
  have he := abs_lt.mp (TauCeti.Real.abs_erf_lt_one (u / Real.sqrt 2))
  have hb : |stdNormalCdf u| ≤ 1 := abs_le.mpr ⟨by dsimp [stdNormalCdf]; linarith,
    by dsimp [stdNormalCdf]; linarith⟩
  exact (pow_le_pow_left₀ (abs_nonneg _) hb n).trans (one_pow n).le

private noncomputable def rubenGamma (n : ℕ) (γ : ℝ) : ℝ :=
  ((2 : ℝ) ^ n / (n.factorial : ℝ)) * (1 / Real.sqrt (2 * Real.pi)) *
    ∫ t : ℝ, Real.exp (-t ^ 2 / 2) * stdNormalCdf (γ * t) ^ n

private lemma integrable_pow_exp_cdf (j n : ℕ) {b : ℝ} (hb : 0 < b) (γ : ℝ) :
    Integrable (fun t : ℝ ↦ t ^ j * Real.exp (-b * t ^ 2 / 2) * stdNormalCdf (γ * t) ^ n) :=
  (Real.integrable_pow_mul_exp_neg_mul_sq j (half_pos hb)).norm.mono'
    (by have := continuous_stdNormalCdf; fun_prop) (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), abs_pow,
        Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
        show -b * t ^ 2 / 2 = -(b / 2) * t ^ 2 by ring]
      exact mul_le_of_le_one_right (by positivity) (abs_stdNormalCdf_pow_le_one _ n))

private lemma integrable_ruben (n : ℕ) (γ : ℝ) :
    Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) * stdNormalCdf (γ * t) ^ n) :=
  (integrable_pow_exp_cdf 0 n one_pos γ).congr (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma rubenGamma_zero_left (γ : ℝ) : rubenGamma 0 γ = 1 := by
  simp only [rubenGamma, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_one,
    integral_stdNormal]
  field_simp [(Real.sqrt_pos.mpr (by positivity [Real.pi_pos] : 0 < 2 * Real.pi)).ne']

private lemma rubenGamma_one_left (γ : ℝ) : rubenGamma 1 γ = 1 := by
  dsimp [rubenGamma]; simp only [pow_one, Nat.cast_one, div_one]
  set ψ : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2) * (stdNormalCdf (γ * t) - 1 / 2)
  have hψ_odd : ∫ t : ℝ, ψ t = 0 := by
    have hcomp := Measure.integral_comp_mul_left ψ (-1)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hcomp
    have : ∫ t : ℝ, ψ (-t) = -∫ t : ℝ, ψ t := by
      rw [← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
        dsimp [ψ, stdNormalCdf]
        rw [neg_sq, mul_neg, show -(γ * t) / Real.sqrt 2 = -(γ * t / Real.sqrt 2) by ring,
          TauCeti.Real.erf_neg]; ring)
    linarith
  have hψ_int : Integrable ψ := ((integrable_ruben 1 γ).sub (integrable_stdNormal.mul_const (1 / 2))
    ).congr (Filter.Eventually.of_forall fun _ ↦ by dsimp [ψ]; ring)
  rw [show ∫ t : ℝ, Real.exp (-t ^ 2 / 2) * stdNormalCdf (γ * t) =
      (∫ t : ℝ, ψ t) + (1 / 2) * ∫ t : ℝ, Real.exp (-t ^ 2 / 2) by
    rw [← integral_const_mul, ← integral_add hψ_int (integrable_stdNormal.const_mul (1 / 2))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp [ψ]; ring),
    hψ_odd, zero_add, integral_stdNormal]
  field_simp [(Real.sqrt_pos.mpr (by positivity [Real.pi_pos] : 0 < 2 * Real.pi)).ne']

private lemma rubenGamma_zero_right (n : ℕ) : rubenGamma n 0 = 1 / (n.factorial : ℝ) := by
  dsimp [rubenGamma]
  simp only [zero_mul, stdNormalCdf, zero_div, TauCeti.Real.erf_zero, add_zero, integral_mul_const,
    integral_stdNormal]
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])).ne'
  calc _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ n *
        (Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi)) / (n.factorial : ℝ) := by
        rw [mul_pow]; ring
    _ = 1 / (n.factorial : ℝ) := by rw [div_self hne]; norm_num

private lemma rubenGamma_one_right (n : ℕ) :
    rubenGamma n 1 = (2 : ℝ) ^ n / ((n + 1).factorial : ℝ) := by
  dsimp [rubenGamma]; simp only [one_mul]
  have hint := integral_of_hasDerivAt_of_tendsto
    (f := fun s : ℝ ↦ stdNormalCdf s ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
    (f' := fun s : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * (Real.exp (-s ^ 2 / 2) * stdNormalCdf s ^ n))
    (fun t ↦ (((hasDerivAt_stdNormalCdf t).pow (n + 1)).div_const _).congr_deriv (by
      rw [Nat.add_sub_cancel]; field_simp [(by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]))
    (((integrable_ruben n 1).congr (Filter.Eventually.of_forall fun _ ↦ by simp)).const_mul _)
    (by simpa using (tendsto_stdNormalCdf_atBot.pow (n + 1)).div_const ((n + 1 : ℕ) : ℝ))
    (by simpa using (tendsto_stdNormalCdf_atTop.pow (n + 1)).div_const ((n + 1 : ℕ) : ℝ))
  rw [integral_const_mul, sub_zero] at hint
  rw [mul_assoc, hint, Nat.factorial_succ, Nat.cast_mul]; push_cast
  field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0), (by positivity : (n.factorial : ℝ) ≠ 0)]

private lemma tendsto_rubenGamma_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (rubenGamma n) atTop (𝓝 ((2 : ℝ) ^ (n - 1) / (n.factorial : ℝ))) := by
  have hae : ∀ᵐ t : ℝ ∂volume, Tendsto
      (fun γ : ℝ ↦ Real.exp (-t ^ 2 / 2) * stdNormalCdf (γ * t) ^ n) atTop
      (𝓝 ((Ioi (0 : ℝ)).indicator (fun s ↦ Real.exp (-s ^ 2 / 2)) t)) :=
    (by rw [ae_iff]; simp : ∀ᵐ t : ℝ ∂volume, t ≠ 0).mono fun t ht ↦ by
      rcases lt_or_gt_of_ne ht with hneg | hpos
      · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith)]
        simpa [zero_pow (by omega : n ≠ 0)] using ((tendsto_stdNormalCdf_atBot.comp
          (tendsto_id.atTop_mul_const_of_neg hneg)).pow n).const_mul (Real.exp (-t ^ 2 / 2))
      · rw [indicator_of_mem (mem_Ioi.mpr hpos)]
        simpa using ((tendsto_stdNormalCdf_atTop.comp
          (tendsto_id.atTop_mul_const hpos)).pow n).const_mul (Real.exp (-t ^ 2 / 2))
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
    (Filter.Eventually.of_forall fun γ ↦ (integrable_ruben n γ).1)
    (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_stdNormalCdf_pow_le_one _ n))
    integrable_stdNormal hae
  rw [integral_indicator measurableSet_Ioi, integral_Ioi_stdNormal] at hdct
  have hmul := hdct.const_mul (((2 : ℝ) ^ n / (n.factorial : ℝ)) * (1 / Real.sqrt (2 * Real.pi)))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hval : ((2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (1 / Real.sqrt (2 * Real.pi)) *
      (Real.sqrt (2 * Real.pi) / 2) = (2 : ℝ) ^ (k + 1 - 1) / ((k + 1).factorial : ℝ) := by
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [(Real.sqrt_pos.mpr (by positivity [Real.pi_pos] : 0 < 2 * Real.pi)).ne']
  rwa [hval] at hmul

private lemma hasDerivAt_rubenGamma_add_two (n : ℕ) (γ₀ : ℝ) :
    HasDerivAt (rubenGamma (n + 2))
      (2 * γ₀ / (Real.pi * (1 + γ₀ ^ 2) * Real.sqrt (1 + 2 * γ₀ ^ 2)) *
        rubenGamma n (γ₀ / Real.sqrt (1 + 2 * γ₀ ^ 2))) γ₀ := by
  let c : ℝ := ((n + 2 : ℕ) : ℝ) / Real.sqrt (2 * Real.pi)
  let F' : ℝ → ℝ → ℝ := fun γ t ↦ c *
    (t * Real.exp (-(1 + γ ^ 2) * t ^ 2 / 2) * stdNormalCdf (γ * t) ^ (n + 1))
  have hdom : Integrable (fun t : ℝ ↦ |t| * Real.exp (-(1 / 2) * t ^ 2)) :=
    (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).norm.congr
      (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun t : ℝ ↦ c * (|t| * Real.exp (-(1 / 2) * t ^ 2))) univ_mem
    (Filter.Eventually.of_forall fun γ ↦ (integrable_ruben (n + 2) γ).1)
    (integrable_ruben (n + 2) γ₀)
    (by have := continuous_stdNormalCdf; fun_prop : Continuous (F' γ₀)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t γ _ ↦ by
      dsimp [F']
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity [Real.pi_pos] : 0 < c),
        abs_of_pos (Real.exp_pos _), abs_pow]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity)
        (abs_stdNormalCdf_pow_le_one _ _)).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg γ, sq_nonneg t])) (abs_nonneg t)))
        (by positivity [Real.pi_pos])) (hdom.const_mul c)
    (Filter.Eventually.of_forall fun t γ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x * t) t γ := by simpa using (hasDerivAt_id γ).mul_const t
      refine ((((hasDerivAt_stdNormalCdf (γ * t)).comp γ h1).pow (n + 2)).const_mul
        (Real.exp (-t ^ 2 / 2))).congr_deriv ?_
      dsimp [F', c]
      rw [show Real.exp (-(1 + γ ^ 2) * t ^ 2 / 2) =
        Real.exp (-t ^ 2 / 2) * Real.exp (-(γ * t) ^ 2 / 2) by rw [← Real.exp_add]; congr 1; ring]
      ring)
  have h1g : 0 < 1 + γ₀ ^ 2 := by positivity
  have h12g : 0 < 1 + 2 * γ₀ ^ 2 := by positivity
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])).ne'
  have ht1 : Integrable (fun t : ℝ ↦ t * Real.exp (-(1 + γ₀ ^ 2) * t ^ 2 / 2) *
      stdNormalCdf (γ₀ * t) ^ (n + 1)) :=
    (integrable_pow_exp_cdf 1 (n + 1) h1g γ₀).congr (Filter.Eventually.of_forall fun _ ↦ by simp)
  have ht2 : Integrable (fun t : ℝ ↦ Real.exp (-(1 + 2 * γ₀ ^ 2) * t ^ 2 / 2) *
      stdNormalCdf (γ₀ * t) ^ n) :=
    (integrable_pow_exp_cdf 0 n h12g γ₀).congr (Filter.Eventually.of_forall fun _ ↦ by simp)
  let k : ℝ := ((n + 1 : ℕ) : ℝ) * γ₀ / ((1 + γ₀ ^ 2) * Real.sqrt (2 * Real.pi))
  have hW_deriv : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ ↦ -(1 / (1 + γ₀ ^ 2)) * Real.exp (-(1 + γ₀ ^ 2) * s ^ 2 / 2) *
        stdNormalCdf (γ₀ * s) ^ (n + 1))
      (t * Real.exp (-(1 + γ₀ ^ 2) * t ^ 2 / 2) * stdNormalCdf (γ₀ * t) ^ (n + 1) -
        k * (Real.exp (-(1 + 2 * γ₀ ^ 2) * t ^ 2 / 2) * stdNormalCdf (γ₀ * t) ^ n)) t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ -(1 + γ₀ ^ 2) * s ^ 2 / 2) (-(1 + γ₀ ^ 2) * t) t :=
      (((hasDerivAt_pow 2 t).const_mul (-(1 + γ₀ ^ 2))).div_const 2).congr_deriv (by ring)
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 + γ₀ ^ 2) * s ^ 2 / 2))
        (-(1 + γ₀ ^ 2) * t * Real.exp (-(1 + γ₀ ^ 2) * t ^ 2 / 2)) t := by
      simpa [mul_comm] using hp.exp
    have hc : HasDerivAt (fun s : ℝ ↦ stdNormalCdf (γ₀ * s) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * stdNormalCdf (γ₀ * t) ^ n *
          ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(γ₀ * t) ^ 2 / 2) * γ₀)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ γ₀ * s) γ₀ t := by
        simpa using (hasDerivAt_id t).const_mul γ₀
      refine (((hasDerivAt_stdNormalCdf (γ₀ * t)).comp t hlin).pow (n + 1)).congr_deriv ?_
      change ((n + 1 : ℕ) : ℝ) * stdNormalCdf (γ₀ * t) ^ (n + 1 - 1) * _ = _
      rw [Nat.add_sub_cancel]
    refine ((he.const_mul (-(1 / (1 + γ₀ ^ 2)))).mul hc).congr_deriv ?_; dsimp [k]
    rw [show Real.exp (-(1 + 2 * γ₀ ^ 2) * t ^ 2 / 2) =
      Real.exp (-(1 + γ₀ ^ 2) * t ^ 2 / 2) * Real.exp (-(γ₀ * t) ^ 2 / 2) by
        rw [← Real.exp_add]; congr 1; ring]
    field_simp [h1g.ne', hpi]; ring
  have hibp : ∫ t : ℝ, t * Real.exp (-(1 + γ₀ ^ 2) * t ^ 2 / 2) * stdNormalCdf (γ₀ * t) ^ (n + 1) =
      k * ∫ t : ℝ, Real.exp (-(1 + 2 * γ₀ ^ 2) * t ^ 2 / 2) * stdNormalCdf (γ₀ * t) ^ n := by
    have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hW_deriv (ht1.sub (ht2.const_mul k))
      (((integrable_pow_exp_cdf 0 (n + 1) h1g γ₀).const_mul (-(1 / (1 + γ₀ ^ 2)))).congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [pow_zero, one_mul]; ring))
    rwa [integral_sub ht1 (ht2.const_mul k), integral_const_mul, sub_eq_zero] at h0
  set s := Real.sqrt (1 + 2 * γ₀ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr h12g
  have hscale : ∫ t : ℝ, Real.exp (-(1 + 2 * γ₀ ^ 2) * t ^ 2 / 2) * stdNormalCdf (γ₀ * t) ^ n =
      s⁻¹ * ∫ w : ℝ, Real.exp (-w ^ 2 / 2) * stdNormalCdf ((γ₀ / s) * w) ^ n := by
    have hcomp := Measure.integral_comp_mul_left
      (fun w : ℝ ↦ Real.exp (-w ^ 2 / 2) * stdNormalCdf ((γ₀ / s) * w) ^ n) s
    rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at hcomp; rw [← hcomp]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      dsimp only
      rw [show (γ₀ / s) * (s * t) = γ₀ * t by field_simp [hs.ne'],
        show -(s * t) ^ 2 / 2 = -(1 + 2 * γ₀ ^ 2) * t ^ 2 / 2 by
          rw [mul_pow, Real.sq_sqrt h12g.le]; ring])
  refine (hderiv_int.const_mul
    (((2 : ℝ) ^ (n + 2) / ((n + 2).factorial : ℝ)) * (1 / Real.sqrt (2 * Real.pi)))).congr_deriv ?_
  rw [show ∫ t : ℝ, F' γ₀ t = c * ∫ t : ℝ, t * Real.exp (-(1 + γ₀ ^ 2) * t ^ 2 / 2) *
      stdNormalCdf (γ₀ * t) ^ (n + 1) from integral_const_mul _ _, hibp, hscale]
  dsimp [rubenGamma, c, k]
  rw [show ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring,
    show (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n by ring]
  field_simp [Real.pi_ne_zero, hpi, (by positivity : ((n + 2 : ℕ) : ℝ) ≠ 0),
    (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), (by positivity : (n.factorial : ℝ) ≠ 0),
    h1g.ne', hs.ne']
  rw [Real.sq_sqrt (by positivity [Real.pi_pos])]; ring

private lemma continuous_rubenGamma (n : ℕ) : Continuous (rubenGamma n) := by
  rcases n with _ | _ | m
  · rw [show rubenGamma 0 = fun _ ↦ 1 from funext rubenGamma_zero_left]; exact continuous_const
  · rw [show rubenGamma 1 = fun _ ↦ 1 from funext rubenGamma_one_left]; exact continuous_const
  · exact (show Differentiable ℝ (rubenGamma (m + 2)) from
      fun γ ↦ (hasDerivAt_rubenGamma_add_two m γ).differentiableAt).continuous

private lemma schlafliFn_eq_rubenGamma_of_lt_neg_one (n : ℕ) {x : ℝ} (hx : x < -1) :
    schlafliFn n x = rubenGamma n (1 / Real.sqrt (-x - 1)) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [schlafliFn_zero, rubenGamma_zero_left]
    · rw [schlafliFn_one, rubenGamma_one_left]
    · let R : ℝ → ℝ := fun y ↦
        if y < -1 then rubenGamma (m + 2) (1 / Real.sqrt (-y - 1))
        else (2 : ℝ) ^ (m + 1) / ((m + 2).factorial : ℝ)
      have hR_lt : ∀ y < -1, R y = rubenGamma (m + 2) (1 / Real.sqrt (-y - 1)) :=
        fun _ hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h
      have hR_neg1 : R (-1) = (2 : ℝ) ^ (m + 1) / ((m + 2).factorial : ℝ) := by simp [R]
      have hR_cont : ContinuousOn R (Iic (-1)) := fun y hy ↦ by
        rcases eq_or_lt_of_le (mem_Iic.mp hy) with rfl | hylt
        · rw [ContinuousWithinAt, hR_neg1, ← Iio_union_right (a := -1), nhdsWithin_union,
            tendsto_sup]
          have hsqrt : Tendsto (fun z : ℝ ↦ Real.sqrt (-z - 1)) (𝓝[<] (-1)) (𝓝[>] 0) :=
            tendsto_nhdsWithin_iff.mpr ⟨by
              have h0 : Tendsto (fun z : ℝ ↦ -z - 1) (𝓝[<] (-1)) (𝓝 0) := by
                simpa using ((by fun_prop : Continuous (fun z : ℝ ↦ -z - 1)).continuousAt
                  (x := -1)).tendsto.mono_left nhdsWithin_le_nhds
              simpa only [Function.comp_def, Real.sqrt_zero] using
                (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp h0,
              eventually_nhdsWithin_of_forall fun _ hz ↦
                mem_Ioi.mpr (Real.sqrt_pos.mpr (by linarith [mem_Iio.mp hz]))⟩
          have hγ : Tendsto (fun z : ℝ ↦ 1 / Real.sqrt (-z - 1)) (𝓝[<] (-1)) atTop := by
            simpa only [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp hsqrt
          have hlim := (tendsto_rubenGamma_atTop (n := m + 2) (by omega)).comp hγ
          rw [show m + 2 - 1 = m + 1 by omega] at hlim
          refine ⟨hlim.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (hR_lt z hz).symm), ?_⟩
          rw [nhdsWithin_singleton, tendsto_pure_left]
          exact fun _ hs ↦ by simpa [hR_neg1] using mem_of_mem_nhds hs
        · have hc : ContinuousAt (fun z : ℝ ↦ rubenGamma (m + 2) (1 / Real.sqrt (-z - 1))) y :=
            (continuous_rubenGamma (m + 2)).continuousAt.comp
              (continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp (by fun_prop))
                (Real.sqrt_pos.mpr (by linarith)).ne')
          refine (hc.congr_of_eventuallyEq ?_).continuousWithinAt
          filter_upwards [Iio_mem_nhds hylt] with z hz; exact hR_lt z hz
      have hR_deriv : ∀ y < -1,
          HasDerivAt R (schlafliFn m (y - 2) * deriv (schlafliFn 2) y) y := fun y hy ↦ by
        have hpos : 0 < -y - 1 := by linarith
        set γ := 1 / Real.sqrt (-y - 1)
        have hs1 : Real.sqrt (-y - 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hs2 : Real.sqrt (1 - y) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        have hsq1 : Real.sqrt (-y - 1) ^ 2 = -y - 1 := Real.sq_sqrt hpos.le
        have hγ_deriv : HasDerivAt (fun z : ℝ ↦ 1 / Real.sqrt (-z - 1)) (γ ^ 3 / 2) y := by
          have h1 : HasDerivAt (fun z : ℝ ↦ -z - 1) (-1) y := by
            simpa using (hasDerivAt_id y).neg.sub_const 1
          refine (((h1.sqrt hpos.ne').inv hs1).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ ↦ by simp [one_div])).congr_deriv ?_
          dsimp [γ]; field_simp [hs1]
        refine (((hasDerivAt_rubenGamma_add_two m γ).comp y hγ_deriv).congr_of_eventuallyEq
          (by filter_upwards [Iio_mem_nhds hy] with z hz; exact hR_lt z hz)).congr_deriv ?_
        have hγ2 : γ ^ 2 = 1 / (-y - 1) := by dsimp [γ]; rw [div_pow, one_pow, hsq1]
        have hsqrt12 : Real.sqrt (1 + 2 * γ ^ 2) = Real.sqrt (1 - y) / Real.sqrt (-y - 1) := by
          rw [show 1 + 2 * γ ^ 2 = (1 - y) / (-y - 1) by rw [hγ2]; field_simp [hpos.ne']; ring,
            Real.sqrt_div (by linarith)]
        rw [show γ / Real.sqrt (1 + 2 * γ ^ 2) = 1 / Real.sqrt (-(y - 2) - 1) by
            rw [hsqrt12, show -(y - 2) - 1 = 1 - y by ring]; dsimp [γ]; field_simp [hs1, hs2],
          ← ih m (by omega) (by linarith : y - 2 < -1),
          deriv_schlafliFn_two (by rw [abs_of_neg (by linarith)]; linarith),
          abs_of_neg (by linarith : y < 0),
          show 1 + γ ^ 2 = -y / (-y - 1) by rw [hγ2]; field_simp [hpos.ne']; ring, hsqrt12,
          show Real.sqrt (y ^ 2 - 1) = Real.sqrt (-y - 1) * Real.sqrt (1 - y) by
            rw [← Real.sqrt_mul hpos.le]; congr 1; ring]
        have hy0 : y ≠ 0 := by linarith
        have hγ4 : γ ^ 4 = 1 / (-y - 1) ^ 2 := by
          rw [show γ ^ 4 = (γ ^ 2) ^ 2 by ring, hγ2, div_pow, one_pow]
        calc 2 * γ / (Real.pi * (-y / (-y - 1)) * (Real.sqrt (1 - y) / Real.sqrt (-y - 1))) *
              schlafliFn m (y - 2) * (γ ^ 3 / 2)
            = schlafliFn m (y - 2) * (γ ^ 4 * (-y - 1) * Real.sqrt (-y - 1) /
                (Real.pi * -y * Real.sqrt (1 - y))) := by
              field_simp [Real.pi_ne_zero, hy0, hs1, hs2, hpos.ne']
          _ = schlafliFn m (y - 2) *
                (1 / (Real.pi * -y * (Real.sqrt (-y - 1) * Real.sqrt (1 - y)))) := by
              rw [hγ4]; field_simp [Real.pi_ne_zero, hy0, hs1, hs2, hpos.ne']; rw [hsq1]
      have hD_eq := eq_of_continuousOn_Icc_of_hasDerivAt_zero (a := x) (b := -1) hx.le
        (((continuousOn_schlafliFn_Iic (m + 2)).sub hR_cont).mono Icc_subset_Iic_self)
        (fun t ht ↦ ((hasDerivAt_schlafliFn_of_lt_neg_one (n := m + 2) (by omega) ht.2).sub
          (hR_deriv t ht.2)).congr_deriv (by simp))
      dsimp only [Pi.sub_apply] at hD_eq
      rw [schlafliFn_neg_one (by omega), show m + 2 - 1 = m + 1 by omega, hR_neg1, sub_self,
        sub_eq_zero] at hD_eq
      rw [hD_eq, hR_lt x hx]

/-- Special value $f_n(-2) = 2^n / (n + 1)!$ at $x = -2$ for every $n \in \mathbb{N}$. -/
theorem schlafliFn_neg_two (n : ℕ) :
    schlafliFn n (-2) = (2 : ℝ) ^ n / ((n + 1).factorial : ℝ) := by
  rw [schlafliFn_eq_rubenGamma_of_lt_neg_one n (by norm_num : (-2 : ℝ) < -1),
    show -(-2 : ℝ) - 1 = 1 by ring, Real.sqrt_one, div_one, rubenGamma_one_right]

/-- Left orthant asymptotic limit $\lim_{x \to -\infty} f_n(x) = 1 / n!$. -/
theorem tendsto_schlafliFn_atBot (n : ℕ) :
    Tendsto (schlafliFn n) atBot (𝓝 (1 / (n.factorial : ℝ))) := by
  have hsqrt : Tendsto (fun x : ℝ ↦ Real.sqrt (-x - 1)) atBot atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_neg_atBot_atTop.atTop_add tendsto_const_nhds)
  have hlim_γ : Tendsto (fun x : ℝ ↦ 1 / Real.sqrt (-x - 1)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsqrt
  have hlim := (continuous_rubenGamma n).continuousAt.tendsto.comp hlim_γ
  rw [Function.comp_def, rubenGamma_zero_right] at hlim
  exact hlim.congr' (by
    filter_upwards [Iio_mem_atBot (-1)] with x hx
    exact (schlafliFn_eq_rubenGamma_of_lt_neg_one n hx).symm)

/-- Strict positivity $0 < f_n(x)$ on $(-\infty, -1]$ for all $n \in \mathbb{N}$. -/
theorem schlafliFn_pos_of_le_neg_one (n : ℕ) {x : ℝ} (hx : x ≤ -1) : 0 < schlafliFn n x := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · have hmono : StrictMonoOn (schlafliFn (m + 2)) (Iic (-1)) :=
        strictMonoOn_of_deriv_pos (convex_Iic (-1)) (continuousOn_schlafliFn_Iic (m + 2))
          fun z hz ↦ by
            rw [interior_Iic] at hz
            have hz1 : z < -1 := mem_Iio.mp hz
            have hzabs : 1 < |z| := by rw [abs_of_neg (by linarith)]; linarith
            rw [deriv_schlafliFn_of_lt_neg_one (by omega) hz, deriv_schlafliFn_two hzabs,
              abs_of_neg (by linarith : z < 0)]
            exact mul_pos (ih m (by omega) (by linarith)) (one_div_pos.mpr
              (mul_pos (mul_pos Real.pi_pos (by linarith)) (Real.sqrt_pos.mpr (by nlinarith))))
      have hlt := hmono (mem_Iic.mpr (by linarith : x - 1 ≤ -1)) hx (by linarith)
      have hlim_le : 1 / ((m + 2).factorial : ℝ) ≤ schlafliFn (m + 2) (x - 1) :=
        le_of_tendsto (tendsto_schlafliFn_atBot (m + 2)) <| by
          filter_upwards [Iic_mem_atBot (x - 1)] with y hy
          exact (eq_or_lt_of_le (mem_Iic.mp hy)).elim (fun h ↦ h ▸ le_rfl)
            (fun h ↦ (hmono (mem_Iic.mpr (by linarith)) (mem_Iic.mpr (by linarith)) h).le)
      linarith [show (0 : ℝ) < 1 / ((m + 2).factorial : ℝ) by positivity]

/-- Strict positivity $0 < f_n(x)$ on $(n - 1, +\infty)$ for $n \ge 2$. -/
theorem schlafliFn_pos_of_gt {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : (n : ℝ) - 1 < x) :
    0 < schlafliFn n x := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have hmono : StrictMonoOn (schlafliFn n) (Ici ((n : ℝ) - 1)) :=
      strictMonoOn_of_deriv_pos (convex_Ici _) (continuousOn_schlafliFn_Ici hn) fun z hz ↦ by
        rw [interior_Ici] at hz
        have hz1 : 1 < z := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith [mem_Ioi.mp hz]
        rw [deriv_schlafliFn_of_gt hn hz, deriv_schlafliFn_two (by rwa [abs_of_pos (by linarith)]),
          abs_of_pos (by linarith : 0 < z)]
        have hprev : 0 < schlafliFn (n - 2) (z - 2) := by
          rcases eq_or_lt_of_le hn with rfl | hn3
          · simp
          · rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
            · simp
            · exact ih (n - 2) (by omega) (by omega) (by
                rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; linarith [mem_Ioi.mp hz])
        exact mul_pos hprev (one_div_pos.mpr (mul_pos (mul_pos Real.pi_pos (by linarith))
          (Real.sqrt_pos.mpr (by nlinarith))))
    simpa [schlafliFn_self_sub_one hn] using hmono self_mem_Ici hx.le hx

/-- Strict positivity $0 < f_n(n)$ at $x = n$ for every $n \in \mathbb{N}$. -/
theorem schlafliFn_self_pos (n : ℕ) : 0 < schlafliFn n n := by
  rcases n with _ | _ | m
  · simp
  · simp
  · exact schlafliFn_pos_of_gt (by omega) (by linarith)

/-- Integrability of the left Schläfli kernel on $(-\infty, x]$ for $n \ge 2$ and $x \le -1$. -/
theorem integrableOn_schlafliLeftKernel_Iic {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ≤ -1) :
    IntegrableOn (fun z : ℝ ↦ schlafliFn (n - 2) (z - 2) / (|z| * Real.sqrt (z ^ 2 - 1)))
      (Iic x) volume := by
  let g' : ℝ → ℝ := fun z ↦
    (1 / Real.pi) * (schlafliFn (n - 2) (z - 2) / (|z| * Real.sqrt (z ^ 2 - 1)))
  have hfi : ∀ y : ℝ, y ≤ x → IntegrableOn g' (Ioc y x) volume := fun y hy ↦
    ((integrableOn_left_kernel_Icc (continuousOn_schlafliFn_Iic (n - 2)) (hy.trans hx)).mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx))).const_mul (1 / Real.pi)
  have hint : IntegrableOn g' (Iic x) volume := by
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded (schlafliFn n x) x
      (a := fun y : ℝ ↦ min y x) (l := atBot) (fun y ↦ hfi _ (min_le_right y x))
      (tendsto_id.congr' (by
        filter_upwards [Iic_mem_atBot x] with y hy; exact (min_eq_left hy).symm)) ?_
    filter_upwards [Iic_mem_atBot x] with y hy
    rw [min_eq_left hy]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy
      ((continuousOn_schlafliFn_Iic n).mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hx)))
      (fun z hz ↦ (hasDerivAt_schlafliFn_of_lt_neg_one hn (lt_of_lt_of_le hz.2 hx)).congr_deriv <|
        by
          have hz1 : z < -1 := lt_of_lt_of_le hz.2 hx
          rw [deriv_schlafliFn_two (by rw [abs_of_neg (by linarith)]; linarith)]; dsimp [g']; ring)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr (hfi y hy))
    have hnorm : ∫ z in y..x, ‖g' z‖ = ∫ z in y..x, g' z := by
      rw [intervalIntegral.integral_of_le hy, intervalIntegral.integral_of_le hy]
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ Real.norm_of_nonneg ?_
      have hpos := schlafliFn_pos_of_le_neg_one (n - 2) (by linarith [hz.2] : z - 2 ≤ -1)
      dsimp [g']; positivity [Real.pi_pos]
    linarith [schlafliFn_pos_of_le_neg_one n (hy.trans hx)]
  exact (hint.const_mul Real.pi).congr (Filter.Eventually.of_forall fun _ ↦ by
    dsimp [g']; field_simp [Real.pi_ne_zero])

/-- Improper-integral representation $f_n(x) = \frac{1}{n!} + \frac{1}{\pi} \int_{-\infty}^x \dots$
for $n \ge 2$ and $x \le -1$. -/
theorem schlafliFn_eq_inv_factorial_add_integral_Iic {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ≤ -1) :
    schlafliFn n x = 1 / (n.factorial : ℝ) + (1 / Real.pi) *
        ∫ z in Iic x, schlafliFn (n - 2) (z - 2) / (|z| * Real.sqrt (z ^ 2 - 1)) := by
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto
    (((continuousOn_schlafliFn_Iic n).mono (Iic_subset_Iic.mpr hx)) x self_mem_Iic)
    (fun z hz ↦ (hasDerivAt_schlafliFn_of_lt_neg_one hn (lt_of_lt_of_le hz hx)).congr_deriv <| by
      have hz1 : z < -1 := lt_of_lt_of_le (mem_Iio.mp hz) hx
      rw [deriv_schlafliFn_two (by rw [abs_of_neg (by linarith)]; linarith)]; ring)
    ((integrableOn_schlafliLeftKernel_Iic hn hx).const_mul (1 / Real.pi))
    (tendsto_schlafliFn_atBot n)
  rw [integral_const_mul] at hftc; linarith

end Papers.arxiv_2401_11517
