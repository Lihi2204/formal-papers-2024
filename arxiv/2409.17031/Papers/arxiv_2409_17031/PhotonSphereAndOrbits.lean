module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Fathi, J. R. Villanueva, Thiago R.
   P. Caramês, Alejandro Morales-Díaz, "Null geodesics around a black hole with weakly coupled
   global monopole charge", arXiv:2409.17031 (v2), https://arxiv.org/abs/2409.17031v2, DOI:
   https://doi.org/10.1016/j.aop.2024.169863. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17031.Defs
public import PaperLib.Analysis.Polynomial.CubicRoots.Basic
public import PaperLib.Analysis.Real.CardanoCubic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-!
# Photon Sphere, Critical Impact Parameter, and Null Orbit Classification

Discriminant analysis and root structure of `photonCubic`, the canonical photon sphere radius
`r_p` via Vieta trigonometric and Cardano formulas, monotonicity of `nullEffectivePotential`
outside the outer infinite-redshift radius `r_5`, critical impact parameter `b_p`, circular
photon periods, theoretical shadow diameter, and turning-point orbit classification (`b > b_p`,
`b = b_p`, `b < b_p`).

## Main declarations

- `MonopoleBHParams.chi2`, `MonopoleBHParams.chi3`, `MonopoleBHParams.photonCubic_discr_eq`,
  `MonopoleBHParams.photonCubic_discr_pos_of_coupling_neg`,
  `MonopoleBHParams.photonCubic_discr_neg_of_delta_gt`,
  `MonopoleBHParams.photonCubic_discr_neg_of_small_coupling`: covariants and discriminant regimes.
- `MonopoleBHParams.photonSphereRadius`, `MonopoleBHParams.photonSphereRadius_vieta_eq_paper`,
  `MonopoleBHParams.photonSphereRadius_of_deficit_zero`,
  `MonopoleBHParams.photonSphereRadius_of_alphaSBH`: photon sphere radius `r_p` and transitions.
- `MonopoleBHParams.lt_photonSphereRadius_of_lapseB_root`,
  `MonopoleBHParams.strictMonoOn_nullEffectivePotential`,
  `MonopoleBHParams.strictAntiOn_nullEffectivePotential`,
  `MonopoleBHParams.nullEffectivePotential_le_photonSphere`: `r_5 < r_p` and unimodal maximality.
- `MonopoleBHParams.criticalImpactParam`, `MonopoleBHParams.photonAffinePeriod`,
  `MonopoleBHParams.photonCoordPeriod`, `MonopoleBHParams.theoShadowDiameter`: critical impact
  parameter `b_p`, circular periods `T_τ`, `T_t`, and shadow diameter `2 b_p`.
- `MonopoleBHParams.turningPoint_iff_orbitalPolyEight`,
  `MonopoleBHParams.deflecting_turningPoints_and_signs`,
  `MonopoleBHParams.two_le_rootMultiplicity_orbitalPolyEight_critical`,
  `MonopoleBHParams.orbitalPolyEight_pos_of_lt_criticalImpactParam`: turning-point classification.

## Source correspondence

Formalized from `arXiv:2409.17031v2` (`Article_main.tex`, Section 3.2 `subsec:angular` Eqs.
(470)–(532) and Section 4 `d_{sh}^{theo} = 2 b_p`).

## Formalization Notes

In `arXiv:2409.17031v2` (Section 3.2.1, below Eq. (510)), the `δ = 1` Schwarzschild photon
sphere radius is misprinted as `r_p = 2 M = 3 r_s / 2` instead of `3 M = 3 r_s / 2`.
`MonopoleBHParams.photonSphereRadius_of_deficit_zero` proves the exact value `3 * p.mass`.
-/

public section

namespace Papers.arxiv_2409_17031

open Polynomial

noncomputable section

namespace MonopoleBHParams

/-! ### Private Cubic Depressed-Root and Largest-Root Helpers -/

private def depressedP (P : Cubic ℝ) : ℝ := -P.deltaZero / (3 * P.a ^ 2)
private def depressedQ (P : Cubic ℝ) : ℝ := P.deltaOne / (27 * P.a ^ 3)
private def cubicCardanoRoot (P : Cubic ℝ) : ℝ :=
  Real.cardanoRoot (depressedP P) (depressedQ P) - P.b / (3 * P.a)
private def cubicLargestRoot (P : Cubic ℝ) : ℝ :=
  if 0 ≤ P.discr then P.realRoot3 else cubicCardanoRoot P

private lemma depressedCubic_shift_eval (P : Cubic ℝ) (ha : P.a ≠ 0) (x : ℝ) :
    P.toPoly.eval x =
      P.a * Real.depressedCubic (depressedP P) (depressedQ P) (x + P.b / (3 * P.a)) := by
  rw [Cubic.eval_toPoly, Real.depressedCubic_def, depressedP, depressedQ, Cubic.deltaZero_def,
    Cubic.deltaOne_def]
  field_simp; ring

private lemma depressedCubicDiscriminant_eq (P : Cubic ℝ) (ha : P.a ≠ 0) :
    Real.depressedCubicDiscriminant (depressedP P) (depressedQ P) = P.discr / P.a ^ 4 := by
  have hsyz := Cubic.twentySeven_mul_sq_mul_discr P
  have h4 : -(4 * (-P.deltaZero / (3 * P.a ^ 2)) ^ 3 +
      27 * (P.deltaOne / (27 * P.a ^ 3)) ^ 2) =
      (4 * P.deltaZero ^ 3 - P.deltaOne ^ 2) / (27 * P.a ^ 6) := by field_simp; ring
  rw [Real.depressedCubicDiscriminant_def, depressedP, depressedQ, h4, ← hsyz]
  field_simp

private lemma cubicCardanoRoot_eval {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : P.discr ≤ 0) :
    P.toPoly.eval (cubicCardanoRoot P) = 0 := by
  have hdep : Real.depressedCubicDiscriminant (depressedP P) (depressedQ P) ≤ 0 := by
    rw [depressedCubicDiscriminant_eq P ha.ne']
    exact div_nonpos_of_nonpos_of_nonneg hdisc (by positivity)
  rw [depressedCubic_shift_eval P ha.ne', cubicCardanoRoot, sub_add_cancel,
    Real.depressedCubic_cardanoRoot hdep, mul_zero]

private lemma poly_factor_pos_quad_of_discr_neg {P : Cubic ℝ} (ha : 0 < P.a)
    (hdisc : P.discr < 0) :
    ∃ q : ℝ → ℝ, (∀ x, 0 < q x) ∧
      ∀ x : ℝ, P.toPoly.eval x = P.a * (x - cubicCardanoRoot P) * q x := by
  set r₀ := cubicCardanoRoot P; set y₀ := r₀ + P.b / (3 * P.a)
  set p := depressedP P; set q := depressedQ P
  have hy₀ : y₀ = Real.cardanoRoot p q := by simp only [y₀, r₀, cubicCardanoRoot]; ring
  have hdepDisc : Real.depressedCubicDiscriminant p q < 0 := by
    rw [depressedCubicDiscriminant_eq P ha.ne']; exact div_neg_of_neg_of_pos hdisc (by positivity)
  have hdepRoot : Real.depressedCubic p q y₀ = 0 :=
    hy₀ ▸ Real.depressedCubic_cardanoRoot hdepDisc.le
  have h4p3 : 0 < 4 * p ^ 3 + 27 * q ^ 2 := by
    rw [Real.depressedCubicDiscriminant_def] at hdepDisc; linarith
  have hq : q = -(y₀ ^ 3 + p * y₀) := by rw [Real.depressedCubic_def] at hdepRoot; linarith
  have hfac : 4 * p ^ 3 + 27 * q ^ 2 = (3 * y₀ ^ 2 + 4 * p) * (3 * y₀ ^ 2 + p) ^ 2 := by
    rw [hq]; ring
  have h3y2 : 0 < 3 * y₀ ^ 2 + 4 * p := pos_of_mul_pos_left (hfac ▸ h4p3) (sq_nonneg _)
  set β := r₀ + P.b / P.a; set γ := r₀ ^ 2 + (P.b / P.a) * r₀ + P.c / P.a
  have h4gb : 4 * γ - β ^ 2 = 3 * y₀ ^ 2 + 4 * p := by
    simp only [y₀, p, β, γ, depressedP, Cubic.deltaZero_def]; field_simp [ha.ne']; ring
  refine ⟨fun x ↦ x ^ 2 + β * x + γ, fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    rw [show x ^ 2 + β * x + γ = (x + β / 2) ^ 2 + (4 * γ - β ^ 2) / 4 by ring]
    nlinarith [sq_nonneg (x + β / 2)]
  · have hr₀ := cubicCardanoRoot_eval ha hdisc.le
    rw [Cubic.eval_toPoly] at hr₀ ⊢
    have hd : P.d = -(P.a * r₀ ^ 3 + P.b * r₀ ^ 2 + P.c * r₀) := by linarith
    rw [hd]; simp only [β, γ]; field_simp [ha.ne']; ring

private lemma eval_toPoly_sign_of_discr_neg {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : P.discr < 0)
    (x : ℝ) :
    (P.toPoly.eval x = 0 ↔ x = cubicCardanoRoot P) ∧
      (0 < P.toPoly.eval x ↔ cubicCardanoRoot P < x) ∧
      (P.toPoly.eval x < 0 ↔ x < cubicCardanoRoot P) := by
  obtain ⟨q, hqpos, heval⟩ := poly_factor_pos_quad_of_discr_neg ha hdisc
  have hq := hqpos x; have hpa : 0 < P.a * q x := mul_pos ha hq
  refine ⟨?_, ?_, ?_⟩
  · rw [heval, mul_eq_zero, mul_eq_zero]; simp [ha.ne', hq.ne', sub_eq_zero]
  · rw [heval, mul_pos_iff_of_pos_right hq, mul_pos_iff_of_pos_left ha, sub_pos]
  · rw [heval, mul_right_comm]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hpa (sub_neg.mpr h)⟩

private lemma triple_root_coeffs {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : 0 ≤ P.discr)
    (h0 : P.deltaZero = 0) :
    P.realRoot3 = -P.b / (3 * P.a) ∧ P.c = P.b ^ 2 / (3 * P.a) ∧
      P.d = P.b ^ 3 / (27 * P.a ^ 2) := by
  have hΔ₁ : P.deltaOne = 0 := by
    have hsyz := Cubic.twentySeven_mul_sq_mul_discr P
    have h1 : 0 ≤ 27 * P.a ^ 2 * P.discr := mul_nonneg (by positivity) hdisc
    rw [h0] at hsyz; nlinarith [sq_nonneg P.deltaOne]
  have hc : 3 * P.a * P.c = P.b ^ 2 := by rw [Cubic.deltaZero_def] at h0; linarith
  have hd : 27 * P.a ^ 2 * P.d = P.b ^ 3 := by
    rw [Cubic.deltaOne_def] at hΔ₁; linear_combination hΔ₁ + 3 * P.b * hc
  refine ⟨by rw [Cubic.realRoot3_def, h0, Real.sqrt_zero]; field_simp [ha.ne']; ring,
    eq_div_of_mul_eq (by positivity) (by linarith),
    eq_div_of_mul_eq (by positivity) (by linarith)⟩

private lemma cubicLargestRoot_eval {P : Cubic ℝ} (ha : 0 < P.a) :
    P.toPoly.eval (cubicLargestRoot P) = 0 := by
  rw [cubicLargestRoot]
  split_ifs with hdisc
  · rcases (Cubic.deltaZero_nonneg_of_discr_nonneg hdisc).eq_or_lt with h0 | hpos
    · obtain ⟨h3, hc, hd⟩ := triple_root_coeffs ha hdisc h0.symm
      rw [h3, Cubic.eval_toPoly, hc, hd]; field_simp [ha.ne']; ring
    · exact Cubic.eval_toPoly_realRoot3 ha hdisc hpos
  · exact cubicCardanoRoot_eval ha (not_le.mp hdisc).le

private lemma eval_toPoly_pos_of_gt_cubicLargestRoot {P : Cubic ℝ} (ha : 0 < P.a) {x : ℝ}
    (hx : cubicLargestRoot P < x) : 0 < P.toPoly.eval x := by
  rw [cubicLargestRoot] at hx
  split_ifs at hx with hdisc
  · rcases (Cubic.deltaZero_nonneg_of_discr_nonneg hdisc).eq_or_lt with h0 | hpos
    · obtain ⟨h3, hc, hd⟩ := triple_root_coeffs ha hdisc h0.symm
      have hev : P.toPoly.eval x = P.a * (x - P.realRoot3) ^ 3 := by
        rw [h3, Cubic.eval_toPoly, hc, hd]; field_simp [ha.ne']; ring
      rw [hev]; exact mul_pos ha (pow_pos (sub_pos.mpr hx) 3)
    · exact Cubic.eval_toPoly_pos_of_realRoot3_lt ha hdisc hpos hx
  · exact (eval_toPoly_sign_of_discr_neg ha (not_le.mp hdisc) x).2.1.mpr hx

private lemma lt_cubicLargestRoot_of_eval_toPoly_neg {P : Cubic ℝ} (ha : 0 < P.a) {x : ℝ}
    (hx : P.toPoly.eval x < 0) : x < cubicLargestRoot P := by
  by_contra! hle
  rcases hle.eq_or_lt with rfl | hgt
  · exact hx.ne (cubicLargestRoot_eval ha)
  · exact (eval_toPoly_pos_of_gt_cubicLargestRoot ha hgt).not_gt hx

private lemma cubicLargestRoot_eq_of_eq_mul_sq {P : Cubic ℝ} (ha : 0 < P.a) {r₀ : ℝ}
    (hr₀ : 0 ≤ r₀) (hP : P.toPoly = X ^ 2 * (C P.a * X - C (P.a * r₀))) :
    cubicLargestRoot P = r₀ := by
  have hfac : P.toPoly = C P.a * (X - C 0) * (X - C 0) * (X - C r₀) := by
    rw [hP]; simp only [map_zero, sub_zero, map_mul]; ring
  have hdisc : P.discr = 0 := by
    have hQ : P = ⟨P.a, P.a * -r₀, 0, 0⟩ :=
      (Cubic.toPoly_injective _ _).mp (by simpa using hfac.trans Cubic.C_mul_prod_X_sub_C_eq)
    rw [hQ, Cubic.discr_mk]; ring
  have hroots := Cubic.eq_realRoots_of_toPoly_eq ha le_rfl hr₀ hfac
  rw [cubicLargestRoot, ite_eq_left_iff.mpr fun h ↦ absurd hdisc.ge h, ← hroots.2.2]

/-! ### 1. Discriminant, Covariants (`chi2`, `chi3`), and Root Structure of `photonCubic` -/

/-- Depressed quadratic covariant `χ_2` for the photon sphere cubic (Eq. (509)). -/
def chi2 (p : MonopoleBHParams) : ℝ :=
  3 * p.schwarzschildRadius ^ 2 / 4 - 40 * p.coupling * (1 - p.delta) * p.delta

theorem chi2_def : MonopoleBHParams.chi2 = fun p ↦
    3 * p.schwarzschildRadius ^ 2 / 4 - 40 * p.coupling * (1 - p.delta) * p.delta := by rfl

@[simp] theorem chi2_apply (p : MonopoleBHParams) :
    p.chi2 =
      3 * p.schwarzschildRadius ^ 2 / 4 - 40 * p.coupling * (1 - p.delta) * p.delta := by rfl

/-- Depressed constant covariant `χ_3` for the photon sphere cubic (Eq. (510)). -/
def chi3 (p : MonopoleBHParams) : ℝ :=
  5 / 4 * p.coupling * p.delta * (15 * p.delta ^ 2 - 23 * p.delta + 8) *
    p.schwarzschildRadius - p.schwarzschildRadius ^ 3 / 8

theorem chi3_def : MonopoleBHParams.chi3 = fun p ↦
    5 / 4 * p.coupling * p.delta * (15 * p.delta ^ 2 - 23 * p.delta + 8) *
      p.schwarzschildRadius - p.schwarzschildRadius ^ 3 / 8 := by rfl

@[simp] theorem chi3_apply (p : MonopoleBHParams) :
    p.chi3 = 5 / 4 * p.coupling * p.delta * (15 * p.delta ^ 2 - 23 * p.delta + 8) *
      p.schwarzschildRadius - p.schwarzschildRadius ^ 3 / 8 := by rfl

/-- Exact algebraic formula for `photonCubic.deltaZero`. -/
theorem photonCubic_deltaZero_eq (p : MonopoleBHParams) :
    p.photonCubic.deltaZero =
      9 * p.schwarzschildRadius ^ 2 - 480 * p.coupling * p.deficit * p.delta := by
  rw [p.photonCubic_apply, Cubic.deltaZero_mk]; ring

/-- Exact algebraic formula for `photonCubic.deltaOne`. -/
theorem photonCubic_deltaOne_eq (p : MonopoleBHParams) :
    p.photonCubic.deltaOne = -54 * p.schwarzschildRadius * (p.schwarzschildRadius ^ 2 +
      10 * p.coupling * p.deficit * p.delta * (15 * p.delta - 8)) := by
  rw [p.photonCubic_apply, Cubic.deltaOne_mk]; ring

/-- Exact discriminant formula for `photonCubic`. -/
theorem photonCubic_discr_eq (p : MonopoleBHParams) :
    p.photonCubic.discr = -100 * (p.coupling * p.deficit) *
      (40960 * p.delta * (p.coupling * p.deficit) ^ 2 +
        9 * p.schwarzschildRadius ^ 2 * (675 * p.delta ^ 2 - 720 * p.delta - 64) *
          (p.coupling * p.deficit) + 81 * p.schwarzschildRadius ^ 4) := by
  rw [p.photonCubic_apply, Cubic.discr_mk]; ring

theorem photonCubic_deltaZero_eq_chi2 (p : MonopoleBHParams) :
    p.photonCubic.deltaZero = 12 * p.chi2 := by
  rw [p.photonCubic_deltaZero_eq, p.chi2_apply, p.one_sub_delta]; ring

theorem photonCubic_deltaOne_eq_chi3 (p : MonopoleBHParams) :
    p.photonCubic.deltaOne = 432 * p.chi3 := by
  rw [p.photonCubic_deltaOne_eq, p.chi3_apply, ← p.one_sub_delta]; ring

/-- Depressed-cubic shift identity for `photonCubic` in terms of `chi2` and `chi3`. -/
theorem photonCubic_depressed_eval_eq_chi (p : MonopoleBHParams) (x : ℝ) :
    p.photonCubic.toPoly.eval (x + p.schwarzschildRadius / (2 * p.delta)) =
      2 * p.delta *
        Real.depressedCubic (-p.chi2 / p.delta ^ 2) (2 * p.chi3 / p.delta ^ 3) x := by
  have hδ := p.delta_ne_zero
  rw [p.photonCubic_toPoly_eval, Real.depressedCubic_def, p.chi2_apply, p.chi3_apply,
    ← p.one_sub_delta]
  field_simp; ring

/-- Positivity of `photonCubic.deltaZero` for nonpositive coupling. -/
theorem photonCubic_deltaZero_pos_of_coupling_nonpos (p : MonopoleBHParams)
    (hα : p.coupling ≤ 0) : 0 < p.photonCubic.deltaZero := by
  rw [p.photonCubic_deltaZero_eq, show 9 * p.schwarzschildRadius ^ 2 -
      480 * p.coupling * p.deficit * p.delta =
      9 * p.schwarzschildRadius ^ 2 + 480 * (-p.coupling) * p.deficit * p.delta by ring]
  have := p.schwarzschildRadius_pos; have := neg_nonneg.mpr hα
  have := p.deficit_nonneg; have := p.delta_pos.le; positivity

/-- For negative coupling and positive deficit, `photonCubic.discr` is strictly positive. -/
theorem photonCubic_discr_pos_of_coupling_neg (p : MonopoleBHParams) (hΔ : 0 < p.deficit)
    (hα : p.coupling < 0) : 0 < p.photonCubic.discr := by
  rw [p.photonCubic_discr_eq]
  set k := p.coupling * p.deficit
  have hk : k < 0 := mul_neg_of_neg_of_pos hα hΔ
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk.ne
  have hδ := p.delta_pos; have hrs := p.schwarzschildRadius_pos
  have hlin : 675 * p.delta ^ 2 - 720 * p.delta - 64 < 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hδ.le (sub_nonpos.mpr p.delta_le_one)]
  have hq : 0 < 40960 * p.delta * k ^ 2 +
      9 * p.schwarzschildRadius ^ 2 * (675 * p.delta ^ 2 - 720 * p.delta - 64) * k +
      81 * p.schwarzschildRadius ^ 4 := by
    have ht1 : 0 < 40960 * p.delta * k ^ 2 := by positivity
    have ht2 : 0 < 9 * p.schwarzschildRadius ^ 2 * (675 * p.delta ^ 2 - 720 * p.delta - 64) * k :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) hlin) hk
    have ht3 : 0 < 81 * p.schwarzschildRadius ^ 4 := by positivity
    linarith
  simpa [neg_mul, mul_assoc] using mul_pos (show 0 < -100 * k by linarith) hq

/-- Exact threshold `8 / 45 < delta` ensuring `photonCubic.discr < 0` for all `α > 0`, `Δ > 0`. -/
theorem photonCubic_discr_neg_of_delta_gt (p : MonopoleBHParams) (hδ : 8 / 45 < p.delta)
    (hΔ : 0 < p.deficit) (hα : 0 < p.coupling) : p.photonCubic.discr < 0 := by
  rw [p.photonCubic_discr_eq]
  set k := p.coupling * p.deficit
  have hk : 0 < k := mul_pos hα hΔ
  have hδp := p.delta_pos; have hrs := p.schwarzschildRadius_pos
  have hsq : 4 * (40960 * p.delta) * (40960 * p.delta * k ^ 2 +
        9 * p.schwarzschildRadius ^ 2 * (675 * p.delta ^ 2 - 720 * p.delta - 64) * k +
        81 * p.schwarzschildRadius ^ 4) =
      (81920 * p.delta * k +
        9 * p.schwarzschildRadius ^ 2 * (675 * p.delta ^ 2 - 720 * p.delta - 64)) ^ 2 -
      81 * p.schwarzschildRadius ^ 4 * (5 * p.delta - 8) * (45 * p.delta - 8) ^ 3 := by ring
  have hnegd : 81 * p.schwarzschildRadius ^ 4 * (5 * p.delta - 8) * (45 * p.delta - 8) ^ 3 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith [p.delta_le_one]))
      (pow_pos (by linarith) 3)
  have hq : 0 < 40960 * p.delta * k ^ 2 +
      9 * p.schwarzschildRadius ^ 2 * (675 * p.delta ^ 2 - 720 * p.delta - 64) * k +
      81 * p.schwarzschildRadius ^ 4 := by
    refine pos_of_mul_pos_right ?_ (show 0 < 4 * (40960 * p.delta) by positivity).le
    rw [hsq]; linarith [sq_nonneg (81920 * p.delta * k +
      9 * p.schwarzschildRadius ^ 2 * (675 * p.delta ^ 2 - 720 * p.delta - 64))]
  simpa [neg_mul, mul_assoc] using mul_neg_of_neg_of_pos (show -100 * k < 0 by linarith) hq

/-- Sharp small-coupling bound ensuring `photonCubic.discr < 0` for any `0 < delta < 1` when
`0 < coupling * deficit < 27 * r_s^2 / 256`. -/
theorem photonCubic_discr_neg_of_small_coupling (p : MonopoleBHParams) (hΔ : 0 < p.deficit)
    (hα : 0 < p.coupling)
    (hsmall : p.coupling * p.deficit < 27 * p.schwarzschildRadius ^ 2 / 256) :
    p.photonCubic.discr < 0 := by
  by_cases hδ : 8 / 45 < p.delta
  · exact p.photonCubic_discr_neg_of_delta_gt hδ hΔ hα
  · push Not at hδ
    rw [p.photonCubic_discr_eq]
    set k := p.coupling * p.deficit
    have hk : 0 < k := mul_pos hα hΔ
    have hrs := p.schwarzschildRadius_pos; have hδp := p.delta_pos
    set u := 27 / 256 - k / p.schwarzschildRadius ^ 2; set v := 8 / 45 - p.delta
    have hu : 0 < u := by simp only [u]; rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos hrs)]; linarith
    have hv : 0 ≤ v := sub_nonneg.mpr hδ
    have h32 : 0 < 32 - 45 * v := by simp only [v]; linarith
    have hid : 40960 * p.delta * k ^ 2 +
        9 * p.schwarzschildRadius ^ 2 * (675 * p.delta ^ 2 - 720 * p.delta - 64) * k +
        81 * p.schwarzschildRadius ^ 4 = p.schwarzschildRadius ^ 4 *
          (40960 * p.delta * u ^ 2 + 135 * u * v * (32 - 45 * v) + 164025 / 256 * v ^ 2) := by
      simp only [u, v]; field_simp; ring
    have hq : 0 < 40960 * p.delta * k ^ 2 +
        9 * p.schwarzschildRadius ^ 2 * (675 * p.delta ^ 2 - 720 * p.delta - 64) * k +
        81 * p.schwarzschildRadius ^ 4 := by
      rw [hid]
      have ht1 : 0 < 40960 * p.delta * u ^ 2 := by positivity
      have ht2 : 0 ≤ 135 * u * v * (32 - 45 * v) := by positivity
      have ht3 : 0 ≤ 164025 / 256 * v ^ 2 := by positivity
      exact mul_pos (by positivity) (by linarith)
    simpa [neg_mul, mul_assoc] using mul_neg_of_neg_of_pos (show -100 * k < 0 by linarith) hq

/-- Degenerate factorization of `photonCubic` when `coupling * deficit = 0`. -/
theorem photonCubic_toPoly_of_coupling_mul_deficit_zero (p : MonopoleBHParams)
    (h0 : p.coupling * p.deficit = 0) :
    p.photonCubic.toPoly = X ^ 2 * (C (2 * p.delta) * X - C (3 * p.schwarzschildRadius)) := by
  rw [p.photonCubic_apply, Cubic.toPoly]
  have h80 : 80 * p.coupling * p.deficit = 0 := by rw [mul_assoc 80, h0, mul_zero]
  have h75 : -75 * p.coupling * p.deficit * p.schwarzschildRadius = 0 := by
    rw [mul_assoc (-75), h0, mul_zero, zero_mul]
  rw [h80, h75, C_0, zero_mul, add_zero, add_zero]
  simp only [map_neg, map_mul, map_ofNat]; ring

/-- Exact discriminant and Vieta roots of `photonCubic` when `coupling * deficit = 0`. -/
theorem photonCubic_realRoots_of_coupling_mul_deficit_zero (p : MonopoleBHParams)
    (h0 : p.coupling * p.deficit = 0) :
    p.photonCubic.discr = 0 ∧ p.photonCubic.realRoot1 = 0 ∧ p.photonCubic.realRoot2 = 0 ∧
      p.photonCubic.realRoot3 = 3 * p.schwarzschildRadius / (2 * p.delta) := by
  have hδ := p.delta_pos
  have ha : 0 < p.photonCubic.a := by rw [photonCubic_a]; exact mul_pos two_pos hδ
  have hdisc : p.photonCubic.discr = 0 := by rw [p.photonCubic_discr_eq, h0]; ring
  have hfac : p.photonCubic.toPoly = C p.photonCubic.a * (X - C 0) * (X - C 0) *
      (X - C (3 * p.schwarzschildRadius / (2 * p.delta))) := by
    rw [p.photonCubic_toPoly_of_coupling_mul_deficit_zero h0, photonCubic_a]
    simp only [map_zero, sub_zero]
    have hC : C (2 * p.delta) * C (3 * p.schwarzschildRadius / (2 * p.delta)) =
        C (3 * p.schwarzschildRadius) := by
      rw [← map_mul, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero p.delta_ne_zero)]
    linear_combination X ^ 2 * hC
  have hnn : 0 ≤ 3 * p.schwarzschildRadius / (2 * p.delta) := by
    have := p.schwarzschildRadius_pos; positivity
  have hroots := Cubic.eq_realRoots_of_toPoly_eq ha le_rfl hnn hfac
  exact ⟨hdisc, hroots.1.symm, hroots.2.1.symm, hroots.2.2.symm⟩

/-- Exact discriminant of `photonCubic` at `coupling = alphaSBH`. -/
theorem photonCubic_discr_of_alphaSBH (p : MonopoleBHParams) (hα : p.coupling = p.alphaSBH) :
    p.photonCubic.discr =
      -432 * p.mass ^ 6 * p.deficit * (p.delta + 2) ^ 2 * (23 * p.delta - 3) := by
  rw [p.photonCubic_discr_eq, hα, p.alphaSBH_apply, p.schwarzschildRadius_apply,
    ← p.one_sub_delta]
  ring

/-- Evaluation of `photonCubic` at `3 * mass`: `90 * M * Δ * (α - α_SBH)`. -/
theorem photonCubic_eval_three_mass (p : MonopoleBHParams) :
    p.photonCubic.toPoly.eval (3 * p.mass) =
      90 * p.mass * p.deficit * (p.coupling - p.alphaSBH) := by
  rw [p.photonCubic_toPoly_eval, p.alphaSBH_apply, p.schwarzschildRadius_apply, p.delta_apply]
  ring

/-! ### 2. Photon Sphere Radius `r_p`, Vieta Formula, and `α_SBH` Transitions -/

/-- Canonical photon sphere radius `r_p`, defined as the largest real root of `photonCubic`. -/
def photonSphereRadius (p : MonopoleBHParams) : ℝ := cubicLargestRoot p.photonCubic

theorem photonSphereRadius_def : MonopoleBHParams.photonSphereRadius = fun p ↦
    if 0 ≤ p.photonCubic.discr then p.photonCubic.realRoot3
    else Real.cardanoRoot (-p.photonCubic.deltaZero / (3 * p.photonCubic.a ^ 2))
        (p.photonCubic.deltaOne / (27 * p.photonCubic.a ^ 3)) -
      p.photonCubic.b / (3 * p.photonCubic.a) := by rfl

theorem photonSphereRadius_apply (p : MonopoleBHParams) :
    p.photonSphereRadius = if 0 ≤ p.photonCubic.discr then p.photonCubic.realRoot3
      else Real.cardanoRoot (-p.chi2 / p.delta ^ 2) (2 * p.chi3 / p.delta ^ 3) +
        p.schwarzschildRadius / (2 * p.delta) := by
  rw [photonSphereRadius, cubicLargestRoot, cubicCardanoRoot, depressedP, depressedQ,
    p.photonCubic_deltaZero_eq_chi2, p.photonCubic_deltaOne_eq_chi3, photonCubic_a, photonCubic_b]
  have hP : -(12 * p.chi2) / (3 * (2 * p.delta) ^ 2) = -p.chi2 / p.delta ^ 2 := by ring
  have hQ : 432 * p.chi3 / (27 * (2 * p.delta) ^ 3) = 2 * p.chi3 / p.delta ^ 3 := by ring
  have hB : -((-3 * p.schwarzschildRadius) / (3 * (2 * p.delta))) =
      p.schwarzschildRadius / (2 * p.delta) := by ring
  rw [hP, hQ, sub_eq_add_neg, hB]

theorem photonSphereRadius_of_discr_nonneg (p : MonopoleBHParams)
    (hdisc : 0 ≤ p.photonCubic.discr) : p.photonSphereRadius = p.photonCubic.realRoot3 := by
  rw [p.photonSphereRadius_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hdisc h

theorem photonSphereRadius_of_discr_neg (p : MonopoleBHParams) (hdisc : p.photonCubic.discr < 0) :
    p.photonSphereRadius = Real.cardanoRoot (-p.chi2 / p.delta ^ 2) (2 * p.chi3 / p.delta ^ 3) +
      p.schwarzschildRadius / (2 * p.delta) := by
  rw [p.photonSphereRadius_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdisc)

theorem photonSphereRadius_of_coupling_mul_deficit_zero (p : MonopoleBHParams)
    (h0 : p.coupling * p.deficit = 0) :
    p.photonSphereRadius = 3 * p.schwarzschildRadius / (2 * p.delta) := by
  rw [p.photonSphereRadius_of_discr_nonneg
    (p.photonCubic_realRoots_of_coupling_mul_deficit_zero h0).1.ge]
  exact (p.photonCubic_realRoots_of_coupling_mul_deficit_zero h0).2.2.2

/-- Schwarzschild limit of `photonSphereRadius`: `r_p = 3 M` (correcting the `2 M` misprint). -/
theorem photonSphereRadius_of_deficit_zero (p : MonopoleBHParams) (hΔ : p.deficit = 0) :
    p.photonSphereRadius = 3 * p.mass := by
  rw [p.photonSphereRadius_of_coupling_mul_deficit_zero (by rw [hΔ, mul_zero]),
    (p.delta_eq_one_iff).mpr hΔ, p.schwarzschildRadius_apply]; ring

@[simp] theorem photonSphereRadius_schwarzschildParams (M : ℝ) (hM : 0 < M) :
    (schwarzschildParams M hM).photonSphereRadius = 3 * M := by
  rw [(schwarzschildParams M hM).photonSphereRadius_of_deficit_zero
    (schwarzschildParams_deficit M hM), schwarzschildParams_mass]

/-- Strict positivity of `photonSphereRadius` for all `MonopoleBHParams`. -/
theorem photonSphereRadius_pos (p : MonopoleBHParams) : 0 < p.photonSphereRadius := by
  have ha : 0 < p.photonCubic.a := by rw [photonCubic_a]; exact mul_pos two_pos p.delta_pos
  rcases lt_trichotomy (p.coupling * p.deficit) 0 with hneg | hzero | hpos
  · have h3 : 0 < 3 * p.schwarzschildRadius / (2 * p.delta) := by
      have := p.schwarzschildRadius_pos; have := p.delta_pos; positivity
    refine h3.trans (lt_cubicLargestRoot_of_eval_toPoly_neg ha ?_)
    have hδ := p.delta_ne_zero
    have hev : p.photonCubic.toPoly.eval (3 * p.schwarzschildRadius / (2 * p.delta)) =
        (p.coupling * p.deficit) * p.schwarzschildRadius * (120 / p.delta - 75) := by
      rw [p.photonCubic_toPoly_eval]; field_simp; ring
    rw [hev]
    have h120 : 0 < 120 / p.delta - 75 := by
      rw [sub_pos, lt_div_iff₀ p.delta_pos]; linarith [p.delta_le_one]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg p.schwarzschildRadius_pos) h120
  · rw [p.photonSphereRadius_of_coupling_mul_deficit_zero hzero]
    have := p.schwarzschildRadius_pos; have := p.delta_pos; positivity
  · refine lt_cubicLargestRoot_of_eval_toPoly_neg ha ?_
    rw [Cubic.eval_toPoly, photonCubic_d]; have := p.schwarzschildRadius_pos; nlinarith

theorem photonSphereRadius_ne_zero (p : MonopoleBHParams) : p.photonSphereRadius ≠ 0 :=
  p.photonSphereRadius_pos.ne'

theorem photonCubic_eval_photonSphereRadius (p : MonopoleBHParams) :
    p.photonCubic.toPoly.eval p.photonSphereRadius = 0 :=
  cubicLargestRoot_eval (by rw [photonCubic_a]; exact mul_pos two_pos p.delta_pos)

theorem photonCubic_eval_pos_of_gt_photonSphereRadius (p : MonopoleBHParams) {r : ℝ}
    (hr : p.photonSphereRadius < r) : 0 < p.photonCubic.toPoly.eval r :=
  eval_toPoly_pos_of_gt_cubicLargestRoot
    (by rw [photonCubic_a]; exact mul_pos two_pos p.delta_pos) hr

theorem lt_photonSphereRadius_of_photonCubic_eval_neg (p : MonopoleBHParams) {r : ℝ}
    (hr : p.photonCubic.toPoly.eval r < 0) : r < p.photonSphereRadius :=
  lt_cubicLargestRoot_of_eval_toPoly_neg
    (by rw [photonCubic_a]; exact mul_pos two_pos p.delta_pos) hr

theorem photonCubic_eval_eq_zero_iff_of_discr_neg (p : MonopoleBHParams)
    (hdisc : p.photonCubic.discr < 0) {r : ℝ} :
    p.photonCubic.toPoly.eval r = 0 ↔ r = p.photonSphereRadius := by
  have ha : 0 < p.photonCubic.a := by rw [photonCubic_a]; exact mul_pos two_pos p.delta_pos
  rw [(eval_toPoly_sign_of_discr_neg ha hdisc r).1, photonSphereRadius, cubicLargestRoot,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdisc)]

theorem photonCubic_eval_neg_iff_of_discr_neg (p : MonopoleBHParams)
    (hdisc : p.photonCubic.discr < 0) {r : ℝ} :
    p.photonCubic.toPoly.eval r < 0 ↔ r < p.photonSphereRadius := by
  have ha : 0 < p.photonCubic.a := by rw [photonCubic_a]; exact mul_pos two_pos p.delta_pos
  rw [(eval_toPoly_sign_of_discr_neg ha hdisc r).2.2, photonSphereRadius, cubicLargestRoot,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdisc)]

theorem photonCubic_eval_pos_iff_of_discr_neg (p : MonopoleBHParams)
    (hdisc : p.photonCubic.discr < 0) {r : ℝ} :
    0 < p.photonCubic.toPoly.eval r ↔ p.photonSphereRadius < r := by
  have ha : 0 < p.photonCubic.a := by rw [photonCubic_a]; exact mul_pos two_pos p.delta_pos
  rw [(eval_toPoly_sign_of_discr_neg ha hdisc r).2.1, photonSphereRadius, cubicLargestRoot,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdisc)]

/-- Ordering of the three real roots of `photonCubic` when `α < 0` and `Δ > 0`:
`realRoot1 < 0 < realRoot2 < realRoot3 = photonSphereRadius`. -/
theorem photonCubic_roots_ordered_of_coupling_neg (p : MonopoleBHParams) (hΔ : 0 < p.deficit)
    (hα : p.coupling < 0) : p.photonCubic.realRoot1 < 0 ∧ 0 < p.photonCubic.realRoot2 ∧
      p.photonCubic.realRoot2 < p.photonCubic.realRoot3 := by
  have ha : 0 < p.photonCubic.a := by rw [photonCubic_a]; exact mul_pos two_pos p.delta_pos
  have hdisc := p.photonCubic_discr_pos_of_coupling_neg hΔ hα
  have hev0 : 0 < p.photonCubic.toPoly.eval 0 := by
    rw [Cubic.eval_toPoly, photonCubic_d]
    have := p.schwarzschildRadius_pos; nlinarith [mul_neg_of_neg_of_pos hα hΔ]
  have h23 := Cubic.realRoot2_lt_realRoot3_of_discr_pos ha hdisc
  have h12 := Cubic.realRoot1_lt_realRoot2_of_discr_pos ha hdisc
  rcases (Cubic.eval_toPoly_pos_iff ha hdisc (z := 0)).mp hev0 with h0 | h3
  · exact ⟨h0.1, h0.2, h23⟩
  · exfalso
    have hsum := Cubic.sum_realRoots ha (P := p.photonCubic)
    have hsum' : p.photonCubic.realRoot1 + p.photonCubic.realRoot2 + p.photonCubic.realRoot3 =
        3 * p.schwarzschildRadius / (2 * p.delta) := by
      rw [hsum, photonCubic_a, photonCubic_b]; ring
    have : 0 < 3 * p.schwarzschildRadius / (2 * p.delta) := by
      have := p.schwarzschildRadius_pos; have := p.delta_pos; positivity
    linarith

/-- Expressing `photonCubic.vietaRatio` in terms of `chi2` and `chi3` when `0 < chi2`. -/
theorem photonCubic_vietaRatio_eq_chi (p : MonopoleBHParams) (hχ₂ : 0 < p.chi2) :
    p.photonCubic.vietaRatio = -(3 * p.chi3 / p.chi2 * Real.sqrt (3 / p.chi2)) := by
  have hsχ : 0 < Real.sqrt p.chi2 := Real.sqrt_pos.mpr hχ₂
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqχ : Real.sqrt p.chi2 ^ 2 = p.chi2 := Real.sq_sqrt hχ₂.le
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs12 : Real.sqrt p.photonCubic.deltaZero = 2 * Real.sqrt 3 * Real.sqrt p.chi2 := by
    rw [p.photonCubic_deltaZero_eq_chi2, show 12 * p.chi2 = 2 ^ 2 * (3 * p.chi2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Real.sqrt_mul (by norm_num),
      mul_assoc]
  have hcube : (2 * Real.sqrt 3 * Real.sqrt p.chi2) ^ 3 =
      24 * Real.sqrt 3 * p.chi2 * Real.sqrt p.chi2 := by
    calc (2 * Real.sqrt 3 * Real.sqrt p.chi2) ^ 3
        = 8 * (Real.sqrt 3 ^ 2 * Real.sqrt 3) * (Real.sqrt p.chi2 ^ 2 * Real.sqrt p.chi2) := by
          ring
      _ = 24 * Real.sqrt 3 * p.chi2 * Real.sqrt p.chi2 := by rw [hsq3, hsqχ]; ring
  rw [Cubic.vietaRatio_def, p.photonCubic_deltaOne_eq_chi3, hs12, hcube,
    Real.sqrt_div (by norm_num) p.chi2]
  field_simp; rw [hsq3]; ring

/-- Exact match with Eq. (498) of the paper: whenever `0 ≤ photonCubic.discr` and
`0 < photonCubic.deltaZero`, `photonSphereRadius` equals the shifted Vieta cosine formula in terms
of `chi2` and `chi3`. -/
theorem photonSphereRadius_vieta_eq_paper (p : MonopoleBHParams)
    (hdisc : 0 ≤ p.photonCubic.discr) (hΔ₀ : 0 < p.photonCubic.deltaZero) :
    p.photonSphereRadius = -(2 / p.delta) * Real.sqrt (p.chi2 / 3) *
      Real.cos (Real.arccos (3 * p.chi3 / p.chi2 * Real.sqrt (3 / p.chi2)) / 3 -
        4 * Real.pi / 3) + p.schwarzschildRadius / (2 * p.delta) := by
  have hχ₂ : 0 < p.chi2 := by rw [p.photonCubic_deltaZero_eq_chi2] at hΔ₀; linarith
  have harg : 3 * p.chi3 / p.chi2 * Real.sqrt (3 / p.chi2) = -p.photonCubic.vietaRatio := by
    linarith [p.photonCubic_vietaRatio_eq_chi hχ₂]
  have hcos : Real.cos (Real.arccos (3 * p.chi3 / p.chi2 * Real.sqrt (3 / p.chi2)) / 3 -
      4 * Real.pi / 3) = -Real.cos p.photonCubic.vietaAngle := by
    rw [harg, Real.arccos_neg _, Cubic.vietaAngle_def,
      show (Real.pi - Real.arccos p.photonCubic.vietaRatio) / 3 - 4 * Real.pi / 3 =
        -(Real.arccos p.photonCubic.vietaRatio / 3 + Real.pi) by ring,
      Real.cos_neg, Real.cos_add_pi]
  have hsχ : Real.sqrt (p.chi2 / 3) = Real.sqrt p.photonCubic.deltaZero / 6 := by
    rw [p.photonCubic_deltaZero_eq_chi2, show 12 * p.chi2 = 6 ^ 2 * (p.chi2 / 3) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring
  rw [p.photonSphereRadius_of_discr_nonneg hdisc, Cubic.realRoot3_def, photonCubic_a,
    photonCubic_b, hcos, hsχ]
  have hδ := p.delta_ne_zero
  field_simp; ring

/-- At `coupling = alphaSBH` in the single-root regime (`discr < 0`), `r_p = 3 M`. -/
theorem photonSphereRadius_of_alphaSBH (p : MonopoleBHParams) (hα : p.coupling = p.alphaSBH)
    (hdisc : p.photonCubic.discr < 0) : p.photonSphereRadius = 3 * p.mass :=
  ((p.photonCubic_eval_eq_zero_iff_of_discr_neg hdisc).mp
    (p.photonCubic_eval_three_mass_of_alphaSBH hα)).symm

/-- At `coupling = alphaSBH` with `3 / 23 < delta`, `r_p = 3 M`. -/
theorem photonSphereRadius_of_alphaSBH_of_delta_gt (p : MonopoleBHParams)
    (hδ : 3 / 23 < p.delta) (hα : p.coupling = p.alphaSBH) :
    p.photonSphereRadius = 3 * p.mass := by
  rcases p.deficit_nonneg.eq_or_lt with h0 | hpos
  · exact p.photonSphereRadius_of_deficit_zero h0.symm
  · refine p.photonSphereRadius_of_alphaSBH hα ?_
    rw [p.photonCubic_discr_of_alphaSBH hα]
    have hm := p.mass_pos; have := p.delta_pos
    have hpos' : 0 < 432 * p.mass ^ 6 * p.deficit * (p.delta + 2) ^ 2 * (23 * p.delta - 3) := by
      have : 0 < 23 * p.delta - 3 := by linarith
      positivity
    linarith

/-- For `Δ > 0` and `α < α_SBH`, `3 M < r_p`. -/
theorem photonSphereRadius_gt_three_mass_of_lt_alphaSBH (p : MonopoleBHParams)
    (hΔ : 0 < p.deficit) (hα : p.coupling < p.alphaSBH) : 3 * p.mass < p.photonSphereRadius := by
  refine p.lt_photonSphereRadius_of_photonCubic_eval_neg ?_
  rw [p.photonCubic_eval_three_mass]; have hm := p.mass_pos
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hα)

/-- For `Δ > 0` and `α_SBH < α` with `photonCubic.discr < 0`, `r_p < 3 M`. -/
theorem photonSphereRadius_lt_three_mass_of_gt_alphaSBH (p : MonopoleBHParams)
    (hΔ : 0 < p.deficit) (hα : p.alphaSBH < p.coupling) (hdisc : p.photonCubic.discr < 0) :
    p.photonSphereRadius < 3 * p.mass := by
  refine (p.photonCubic_eval_pos_iff_of_discr_neg hdisc).mp ?_
  rw [p.photonCubic_eval_three_mass]; have hm := p.mass_pos
  exact mul_pos (by positivity) (sub_pos.mpr hα)

/-! ### 3. Lower Bound `r₅ < r_p` and Monotonicity of `nullEffectivePotential` -/

theorem photonCubic_eval_eq_lapseB_deriv (p : MonopoleBHParams) {r : ℝ} (hr : r ≠ 0) :
    p.photonCubic.toPoly.eval r = 2 * r ^ 3 * p.lapseB r - r ^ 4 * deriv p.lapseB r := by
  rw [p.photonCubic_toPoly_eval, (p.hasDerivAt_lapseB hr).deriv, p.lapseB_apply,
    p.schwarzschildRadius_apply]
  field_simp; ring

theorem photonCubic_eval_at_lapseB_root_lt_zero (p : MonopoleBHParams) {r₅ : ℝ} (hr₅ : 0 < r₅)
    (hB0 : p.lapseB r₅ = 0) (hdB : 0 < deriv p.lapseB r₅) : p.photonCubic.toPoly.eval r₅ < 0 := by
  rw [p.photonCubic_eval_eq_lapseB_deriv hr₅.ne', hB0, mul_zero, zero_sub]
  exact neg_lt_zero.mpr (mul_pos (pow_pos hr₅ 4) hdB)

/-- Unconditional lower bound: for any `r₅ > 0` with `lapseB r₅ = 0` and `∀ r > r₅, 0 < lapseB r`,
we have `r₅ < photonSphereRadius`. -/
theorem lt_photonSphereRadius_of_lapseB_root (p : MonopoleBHParams) {r₅ : ℝ} (hr₅ : 0 < r₅)
    (hB0 : p.lapseB r₅ = 0) (hBpos : ∀ r > r₅, 0 < p.lapseB r) : r₅ < p.photonSphereRadius := by
  by_contra! hle
  have hanti : StrictAntiOn p.nullEffectivePotential (Set.Ici r₅) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici r₅)
      (fun x hx ↦ (p.hasDerivAt_nullEffectivePotential
        (hr₅.trans_le hx).ne').continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hr₅.trans hx
    rw [p.deriv_nullEffectivePotential hx0.ne']
    exact div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (p.photonCubic_eval_pos_of_gt_photonSphereRadius (hle.trans_lt hx)))
      (pow_pos hx0 6)
  have hlt := hanti (a := r₅) (b := r₅ + 1) (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hV0 : p.nullEffectivePotential r₅ = 0 := by
    rw [p.nullEffectivePotential_apply, hB0, zero_div]
  have hV1 : 0 < p.nullEffectivePotential (r₅ + 1) := by
    rw [p.nullEffectivePotential_apply]
    exact div_pos (hBpos (r₅ + 1) (by linarith)) (by positivity)
  linarith

private lemma exists_lapseB_largest_root (p : MonopoleBHParams) :
    ∃ r₅ : ℝ, 0 < r₅ ∧ p.lapseB r₅ = 0 ∧ ∀ r > r₅, 0 < p.lapseB r := by
  have ha : 0 < p.redshiftCubic.a := by rw [redshiftCubic_a]; exact p.delta_pos
  let r₅ := cubicLargestRoot p.redshiftCubic
  have hr₅_pos : 0 < r₅ := by
    rcases lt_trichotomy (p.coupling * p.deficit) 0 with hneg | hzero | hpos
    · have hrsδ : 0 < p.schwarzschildRadius / p.delta :=
        div_pos p.schwarzschildRadius_pos p.delta_pos
      refine hrsδ.trans (lt_cubicLargestRoot_of_eval_toPoly_neg ha ?_)
      have hδ := p.delta_ne_zero
      have hev : p.redshiftCubic.toPoly.eval (p.schwarzschildRadius / p.delta) =
          (p.coupling * p.deficit) * p.schwarzschildRadius * (20 / p.delta - 15) := by
        rw [Cubic.eval_toPoly, redshiftCubic_a, redshiftCubic_b, redshiftCubic_c, redshiftCubic_d]
        field_simp; ring
      rw [hev]
      have h20 : 0 < 20 / p.delta - 15 := by
        rw [sub_pos, lt_div_iff₀ p.delta_pos]; linarith [p.delta_le_one]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg p.schwarzschildRadius_pos) h20
    · have hP : p.redshiftCubic.toPoly =
          X ^ 2 * (C p.redshiftCubic.a * X - C (p.redshiftCubic.a *
            (p.schwarzschildRadius / p.delta))) := by
        rw [p.redshiftCubic_apply, Cubic.toPoly]
        have h20 : 20 * p.coupling * p.deficit = 0 := by rw [mul_assoc 20, hzero, mul_zero]
        have h15 : -15 * p.coupling * p.deficit * p.schwarzschildRadius = 0 := by
          rw [mul_assoc (-15), hzero, mul_zero, zero_mul]
        have hmul : p.delta * (p.schwarzschildRadius / p.delta) = p.schwarzschildRadius :=
          mul_div_cancel₀ _ p.delta_ne_zero
        rw [h20, h15, hmul, C_0, zero_mul, add_zero, add_zero]; simp only [map_neg]; ring
      rw [show r₅ = cubicLargestRoot p.redshiftCubic from rfl,
        cubicLargestRoot_eq_of_eq_mul_sq ha
          (div_nonneg p.schwarzschildRadius_pos.le p.delta_pos.le) hP]
      exact div_pos p.schwarzschildRadius_pos p.delta_pos
    · refine lt_cubicLargestRoot_of_eval_toPoly_neg ha ?_
      rw [Cubic.eval_toPoly, redshiftCubic_d]; have := p.schwarzschildRadius_pos; nlinarith
  refine ⟨r₅, hr₅_pos, ?_, fun r hr ↦ ?_⟩
  · have h := p.redshiftCubic_toPoly_eval hr₅_pos.ne'
    rw [cubicLargestRoot_eval ha] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 3 hr₅_pos.ne')
  · have hr0 : 0 < r := hr₅_pos.trans hr
    have hev := eval_toPoly_pos_of_gt_cubicLargestRoot ha hr
    rw [p.redshiftCubic_toPoly_eval hr0.ne'] at hev
    exact pos_of_mul_pos_right hev (pow_pos hr0 3).le

/-- Unconditional positivity of `lapseB` and `nullEffectivePotential` at `photonSphereRadius`. -/
theorem lapseB_photonSphereRadius_pos (p : MonopoleBHParams) :
    0 < p.lapseB p.photonSphereRadius := by
  obtain ⟨r₅, hr₅, hB0, hBpos⟩ := exists_lapseB_largest_root p
  exact hBpos p.photonSphereRadius (p.lt_photonSphereRadius_of_lapseB_root hr₅ hB0 hBpos)

theorem nullEffectivePotential_photonSphereRadius_pos (p : MonopoleBHParams) :
    0 < p.nullEffectivePotential p.photonSphereRadius := by
  rw [p.nullEffectivePotential_apply]
  exact div_pos p.lapseB_photonSphereRadius_pos (pow_pos p.photonSphereRadius_pos 2)

/-- Strict negativity of `photonCubic` on `(r₅, r_p)` when `coupling ≤ 0` and `r₅ > 0` is the
largest root of `lapseB`. -/
theorem photonCubic_eval_neg_on_Ioo_of_coupling_nonpos (p : MonopoleBHParams)
    (hα : p.coupling ≤ 0) {r₅ : ℝ} (hr₅ : 0 < r₅) (hB0 : p.lapseB r₅ = 0)
    (hBpos : ∀ r > r₅, 0 < p.lapseB r) {r : ℝ} (hr : r ∈ Set.Ioo r₅ p.photonSphereRadius) :
    p.photonCubic.toPoly.eval r < 0 := by
  have hr0 : 0 < r := hr₅.trans hr.1
  rcases eq_or_ne (p.coupling * p.deficit) 0 with h0 | hne
  · rw [p.photonCubic_toPoly_of_coupling_mul_deficit_zero h0]
    have hrp := p.photonSphereRadius_of_coupling_mul_deficit_zero h0
    have hlt : 2 * p.delta * r < 3 * p.schwarzschildRadius := by
      have := (lt_div_iff₀ (mul_pos two_pos p.delta_pos)).mp (hrp ▸ hr.2); linarith
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C]
    exact mul_neg_of_pos_of_neg (pow_pos hr0 2) (sub_neg.mpr hlt)
  · have hΔpos : 0 < p.deficit := lt_of_le_of_ne p.deficit_nonneg fun h ↦
      hne (by rw [← h, mul_zero])
    have hαneg : p.coupling < 0 := lt_of_le_of_ne hα fun h ↦ hne (by rw [h, zero_mul])
    have ha : 0 < p.photonCubic.a := by rw [photonCubic_a]; exact mul_pos two_pos p.delta_pos
    have hdisc := p.photonCubic_discr_pos_of_coupling_neg hΔpos hαneg
    have hord := p.photonCubic_roots_ordered_of_coupling_neg hΔpos hαneg
    have hw2_le : p.photonCubic.realRoot2 ≤ r₅ := by
      by_contra! hw2
      have hanti :
          StrictAntiOn p.nullEffectivePotential (Set.Icc r₅ p.photonCubic.realRoot2) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc r₅ p.photonCubic.realRoot2)
          (fun x hx ↦ (p.hasDerivAt_nullEffectivePotential
            (hr₅.trans_le hx.1).ne').continuousAt.continuousWithinAt) fun x hx ↦ ?_
        rw [interior_Icc] at hx
        have hx0 : 0 < x := hr₅.trans hx.1
        have hpos := Cubic.eval_toPoly_pos_of_mem_Ioo_realRoot1_realRoot2 ha hdisc.le
          (Cubic.deltaZero_pos_of_discr_pos ha.ne' hdisc) ⟨hord.1.trans hx0, hx.2⟩
        rw [p.deriv_nullEffectivePotential hx0.ne']
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) (pow_pos hx0 6)
      have hlt := hanti ⟨le_rfl, hw2.le⟩ ⟨hw2.le, le_rfl⟩ hw2
      have hV0 : p.nullEffectivePotential r₅ = 0 := by
        rw [p.nullEffectivePotential_apply, hB0, zero_div]
      have hVw2 : 0 < p.nullEffectivePotential p.photonCubic.realRoot2 := by
        rw [p.nullEffectivePotential_apply]
        exact div_pos (hBpos _ hw2) (pow_pos (hr₅.trans hw2) 2)
      linarith
    exact Cubic.eval_toPoly_neg_of_mem_Ioo_realRoot2_realRoot3 ha hdisc.le
      (Cubic.deltaZero_pos_of_discr_pos ha.ne' hdisc)
      ⟨hw2_le.trans_lt hr.1, (p.photonSphereRadius_of_discr_nonneg hdisc.le) ▸ hr.2⟩

/-- Strict monotonicity of `nullEffectivePotential` on `[r₅, r_p]` given positivity of its
derivative on `(r₅, r_p)`. -/
theorem strictMonoOn_nullEffectivePotential (p : MonopoleBHParams) {r₅ : ℝ} (hr₅ : 0 < r₅)
    (hderiv : ∀ r ∈ Set.Ioo r₅ p.photonSphereRadius, 0 < deriv p.nullEffectivePotential r) :
    StrictMonoOn p.nullEffectivePotential (Set.Icc r₅ p.photonSphereRadius) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc r₅ p.photonSphereRadius)
    (fun x hx ↦ (p.hasDerivAt_nullEffectivePotential
      (hr₅.trans_le hx.1).ne').continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx; exact hderiv x hx

theorem strictMonoOn_nullEffectivePotential_of_discr_neg (p : MonopoleBHParams)
    (hdisc : p.photonCubic.discr < 0) {r₅ : ℝ} (hr₅ : 0 < r₅) :
    StrictMonoOn p.nullEffectivePotential (Set.Icc r₅ p.photonSphereRadius) := by
  refine p.strictMonoOn_nullEffectivePotential hr₅ fun r hr ↦ ?_
  have hr0 : 0 < r := hr₅.trans hr.1
  rw [p.deriv_nullEffectivePotential hr0.ne']
  exact div_pos (neg_pos.mpr ((p.photonCubic_eval_neg_iff_of_discr_neg hdisc).mpr hr.2))
    (pow_pos hr0 6)

theorem strictMonoOn_nullEffectivePotential_of_coupling_nonpos (p : MonopoleBHParams)
    (hα : p.coupling ≤ 0) {r₅ : ℝ} (hr₅ : 0 < r₅) (hB0 : p.lapseB r₅ = 0)
    (hBpos : ∀ r > r₅, 0 < p.lapseB r) :
    StrictMonoOn p.nullEffectivePotential (Set.Icc r₅ p.photonSphereRadius) := by
  refine p.strictMonoOn_nullEffectivePotential hr₅ fun r hr ↦ ?_
  have hr0 : 0 < r := hr₅.trans hr.1
  rw [p.deriv_nullEffectivePotential hr0.ne']
  exact div_pos
    (neg_pos.mpr (p.photonCubic_eval_neg_on_Ioo_of_coupling_nonpos hα hr₅ hB0 hBpos hr))
    (pow_pos hr0 6)

/-- Unconditional strict anti-monotonicity of `nullEffectivePotential` on `[r_p, ∞)`. -/
theorem strictAntiOn_nullEffectivePotential (p : MonopoleBHParams) :
    StrictAntiOn p.nullEffectivePotential (Set.Ici p.photonSphereRadius) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici p.photonSphereRadius)
    (fun x hx ↦ (p.hasDerivAt_nullEffectivePotential
      (p.photonSphereRadius_pos.trans_le hx).ne').continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx; have hx0 : 0 < x := p.photonSphereRadius_pos.trans hx
  rw [p.deriv_nullEffectivePotential hx0.ne']
  exact div_neg_of_neg_of_pos
    (neg_lt_zero.mpr (p.photonCubic_eval_pos_of_gt_photonSphereRadius hx)) (pow_pos hx0 6)

/-- Uniqueness of the critical point `r_p` of `nullEffectivePotential` on `(r₅, ∞)` when
`photonCubic.discr < 0` or `coupling ≤ 0`. -/
theorem photonCubic_eval_eq_zero_iff_of_gt_lapseB_root (p : MonopoleBHParams)
    (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) {r₅ : ℝ} (hr₅ : 0 < r₅)
    (hB0 : p.lapseB r₅ = 0) (hBpos : ∀ r > r₅, 0 < p.lapseB r) {r : ℝ} (hr : r₅ < r) :
    p.photonCubic.toPoly.eval r = 0 ↔ r = p.photonSphereRadius := by
  refine ⟨fun hev ↦ ?_, fun heq ↦ heq ▸ p.photonCubic_eval_photonSphereRadius⟩
  rcases lt_trichotomy r p.photonSphereRadius with hlt | rfl | hgt
  · exfalso; rcases hreg with hdisc | hα
    · exact ((p.photonCubic_eval_neg_iff_of_discr_neg hdisc).mpr hlt).ne hev
    · exact (p.photonCubic_eval_neg_on_Ioo_of_coupling_nonpos hα hr₅ hB0 hBpos ⟨hr, hlt⟩).ne hev
  · rfl
  · exact absurd hev (p.photonCubic_eval_pos_of_gt_photonSphereRadius hgt).ne'

/-- Global maximality of `nullEffectivePotential` at `photonSphereRadius` on `[r₅, ∞)`. -/
theorem nullEffectivePotential_le_photonSphere (p : MonopoleBHParams) {r₅ : ℝ}
    (hmono : StrictMonoOn p.nullEffectivePotential (Set.Icc r₅ p.photonSphereRadius))
    {r : ℝ} (hr : r ∈ Set.Ici r₅) :
    p.nullEffectivePotential r ≤ p.nullEffectivePotential p.photonSphereRadius := by
  rcases le_total r p.photonSphereRadius with hle | hge
  · exact hmono.monotoneOn ⟨hr, hle⟩ ⟨hr.trans hle, le_rfl⟩ hle
  · exact p.strictAntiOn_nullEffectivePotential.antitoneOn le_rfl hge hge

theorem nullEffectivePotential_lt_photonSphere_of_ne (p : MonopoleBHParams) {r₅ : ℝ}
    (hr₅p : r₅ ≤ p.photonSphereRadius)
    (hmono : StrictMonoOn p.nullEffectivePotential (Set.Icc r₅ p.photonSphereRadius))
    {r : ℝ} (hr : r ∈ Set.Ici r₅) (hne : r ≠ p.photonSphereRadius) :
    p.nullEffectivePotential r < p.nullEffectivePotential p.photonSphereRadius := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact hmono ⟨hr, hlt.le⟩ ⟨hr₅p, le_rfl⟩ hlt
  · exact p.strictAntiOn_nullEffectivePotential le_rfl hgt.le hgt

/-! ### 4. Critical Impact Parameter, Periods, and Shadow Diameter -/

/-- Critical impact parameter `b_p` for the unstable circular photon orbit (Eq. (525)). -/
def criticalImpactParam (p : MonopoleBHParams) : ℝ :=
  p.photonSphereRadius ^ (5 / 2 : ℝ) / Real.sqrt
    (p.delta * p.photonSphereRadius ^ 3 + 20 * p.coupling * p.deficit * p.photonSphereRadius -
      15 * p.coupling * p.deficit * p.schwarzschildRadius -
      p.schwarzschildRadius * p.photonSphereRadius ^ 2)

theorem criticalImpactParam_def : MonopoleBHParams.criticalImpactParam = fun p ↦
    p.photonSphereRadius ^ (5 / 2 : ℝ) / Real.sqrt
      (p.delta * p.photonSphereRadius ^ 3 + 20 * p.coupling * p.deficit * p.photonSphereRadius -
        15 * p.coupling * p.deficit * p.schwarzschildRadius -
        p.schwarzschildRadius * p.photonSphereRadius ^ 2) := by rfl

@[simp] theorem criticalImpactParam_apply (p : MonopoleBHParams) :
    p.criticalImpactParam = p.photonSphereRadius ^ (5 / 2 : ℝ) / Real.sqrt
      (p.delta * p.photonSphereRadius ^ 3 + 20 * p.coupling * p.deficit * p.photonSphereRadius -
        15 * p.coupling * p.deficit * p.schwarzschildRadius -
        p.schwarzschildRadius * p.photonSphereRadius ^ 2) := by rfl

private lemma criticalImpactParam_radicand_eq (p : MonopoleBHParams) :
    p.delta * p.photonSphereRadius ^ 3 + 20 * p.coupling * p.deficit * p.photonSphereRadius -
      15 * p.coupling * p.deficit * p.schwarzschildRadius -
      p.schwarzschildRadius * p.photonSphereRadius ^ 2 =
      p.photonSphereRadius ^ 3 * p.lapseB p.photonSphereRadius := by
  rw [p.lapseB_apply, p.schwarzschildRadius_apply]
  have hrp := p.photonSphereRadius_ne_zero; field_simp; ring

/-- Exact identity `b_p = r_p / √B(r_p)`. -/
theorem criticalImpactParam_eq_div_sqrt_lapseB (p : MonopoleBHParams) :
    p.criticalImpactParam = p.photonSphereRadius / Real.sqrt (p.lapseB p.photonSphereRadius) := by
  have hrp := p.photonSphereRadius_pos; have hB := p.lapseB_photonSphereRadius_pos
  have hrpow : p.photonSphereRadius ^ (5 / 2 : ℝ) =
      p.photonSphereRadius ^ 2 * Real.sqrt p.photonSphereRadius := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast p.photonSphereRadius 2, ← Real.rpow_add hrp]
    norm_num
  have hden : Real.sqrt (p.photonSphereRadius ^ 3 * p.lapseB p.photonSphereRadius) =
      p.photonSphereRadius * Real.sqrt p.photonSphereRadius *
        Real.sqrt (p.lapseB p.photonSphereRadius) := by
    rw [show p.photonSphereRadius ^ 3 * p.lapseB p.photonSphereRadius =
        p.photonSphereRadius ^ 2 * (p.photonSphereRadius * p.lapseB p.photonSphereRadius) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hrp.le, Real.sqrt_mul hrp.le, mul_assoc]
  rw [p.criticalImpactParam_apply, p.criticalImpactParam_radicand_eq, hrpow, hden]
  have hsB : Real.sqrt (p.lapseB p.photonSphereRadius) ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
  have hsr : Real.sqrt p.photonSphereRadius ≠ 0 := (Real.sqrt_pos.mpr hrp).ne'
  field_simp

theorem criticalImpactParam_pos (p : MonopoleBHParams) : 0 < p.criticalImpactParam := by
  rw [p.criticalImpactParam_eq_div_sqrt_lapseB]
  exact div_pos p.photonSphereRadius_pos (Real.sqrt_pos.mpr p.lapseB_photonSphereRadius_pos)

theorem criticalImpactParam_ne_zero (p : MonopoleBHParams) : p.criticalImpactParam ≠ 0 :=
  p.criticalImpactParam_pos.ne'

/-- Exact relation `b_p = 1 / √V_0(r_p)`. -/
theorem criticalImpactParam_eq_inv_sqrt_nullEffectivePotential (p : MonopoleBHParams) :
    p.criticalImpactParam = 1 / Real.sqrt (p.nullEffectivePotential p.photonSphereRadius) := by
  have hrp := p.photonSphereRadius_pos; have hB := p.lapseB_photonSphereRadius_pos
  rw [p.criticalImpactParam_eq_div_sqrt_lapseB, p.nullEffectivePotential_apply,
    Real.sqrt_div hB.le, Real.sqrt_sq hrp.le]
  have hsB : Real.sqrt (p.lapseB p.photonSphereRadius) ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
  field_simp

/-- Critical potential value `V_0(r_p) = 1 / b_p^2`. -/
theorem nullEffectivePotential_photonSphereRadius_eq (p : MonopoleBHParams) :
    p.nullEffectivePotential p.photonSphereRadius = 1 / p.criticalImpactParam ^ 2 := by
  rw [p.criticalImpactParam_eq_inv_sqrt_nullEffectivePotential, one_div_pow,
    Real.sq_sqrt p.nullEffectivePotential_photonSphereRadius_pos.le, one_div_one_div]

/-- Schwarzschild limit `b_p = 3 √3 M` when `deficit = 0`. -/
theorem criticalImpactParam_of_deficit_zero (p : MonopoleBHParams) (hΔ : p.deficit = 0) :
    p.criticalImpactParam = 3 * Real.sqrt 3 * p.mass := by
  have hm := p.mass_pos; have hrp := p.photonSphereRadius_of_deficit_zero hΔ
  have hB : p.lapseB p.photonSphereRadius = 1 / 3 := by
    rw [hrp, p.lapseB_of_deficit_zero hΔ]; have hm' := hm.ne'; field_simp; ring
  rw [p.criticalImpactParam_eq_div_sqrt_lapseB, hB, hrp, Real.sqrt_div (by norm_num),
    Real.sqrt_one, div_div_eq_mul_div, div_one]; ring

/-- Affine orbital period `T_τ = 2 π r_p^2 / (E b_p)` on the photon sphere (Eq. (530)). -/
def photonAffinePeriod (p : MonopoleBHParams) (E : ℝ) : ℝ :=
  2 * Real.pi * p.photonSphereRadius ^ 2 / (E * p.criticalImpactParam)

theorem photonAffinePeriod_def : MonopoleBHParams.photonAffinePeriod = fun p E ↦
    2 * Real.pi * p.photonSphereRadius ^ 2 / (E * p.criticalImpactParam) := by rfl

@[simp] theorem photonAffinePeriod_apply (p : MonopoleBHParams) (E : ℝ) :
    p.photonAffinePeriod E =
      2 * Real.pi * p.photonSphereRadius ^ 2 / (E * p.criticalImpactParam) := by rfl

/-- Coordinate orbital period `T_t = 2 π b_p` on the photon sphere (Eq. (531)). -/
def photonCoordPeriod (p : MonopoleBHParams) : ℝ := 2 * Real.pi * p.criticalImpactParam

theorem photonCoordPeriod_def :
    MonopoleBHParams.photonCoordPeriod = fun p ↦ 2 * Real.pi * p.criticalImpactParam := by rfl

@[simp] theorem photonCoordPeriod_apply (p : MonopoleBHParams) :
    p.photonCoordPeriod = 2 * Real.pi * p.criticalImpactParam := by rfl

/-- Theoretical black hole shadow diameter `d_sh^theo = 2 b_p` (Section 4). -/
def theoShadowDiameter (p : MonopoleBHParams) : ℝ := 2 * p.criticalImpactParam

theorem theoShadowDiameter_def :
    MonopoleBHParams.theoShadowDiameter = fun p ↦ 2 * p.criticalImpactParam := by rfl

@[simp] theorem theoShadowDiameter_apply (p : MonopoleBHParams) :
    p.theoShadowDiameter = 2 * p.criticalImpactParam := by rfl

theorem photonAffinePeriod_one (p : MonopoleBHParams) :
    p.photonAffinePeriod 1 = 2 * Real.pi * p.photonSphereRadius ^ 2 / p.criticalImpactParam := by
  rw [p.photonAffinePeriod_apply, one_mul]

theorem photonAffinePeriod_pos (p : MonopoleBHParams) {E : ℝ} (hE : 0 < E) :
    0 < p.photonAffinePeriod E := by
  rw [p.photonAffinePeriod_apply]
  have := p.photonSphereRadius_pos; have := p.criticalImpactParam_pos; have := Real.pi_pos
  positivity

theorem photonCoordPeriod_pos (p : MonopoleBHParams) : 0 < p.photonCoordPeriod := by
  rw [p.photonCoordPeriod_apply]
  exact mul_pos (mul_pos two_pos Real.pi_pos) p.criticalImpactParam_pos

theorem theoShadowDiameter_pos (p : MonopoleBHParams) : 0 < p.theoShadowDiameter := by
  rw [p.theoShadowDiameter_apply]; exact mul_pos two_pos p.criticalImpactParam_pos

theorem theoShadowDiameter_of_deficit_zero (p : MonopoleBHParams) (hΔ : p.deficit = 0) :
    p.theoShadowDiameter = 6 * Real.sqrt 3 * p.mass := by
  rw [p.theoShadowDiameter_apply, p.criticalImpactParam_of_deficit_zero hΔ]; ring

/-- Derivation of `T_τ = 2π / φ̇` from conserved angular momentum `r_p^2 φ̇ = L = E b_p`. -/
theorem photonAffinePeriod_eq_two_pi_div_phiDot (p : MonopoleBHParams) {E phi_dot : ℝ}
    (hphi : p.photonSphereRadius ^ 2 * phi_dot = E * p.criticalImpactParam) :
    2 * Real.pi / phi_dot = p.photonAffinePeriod E := by
  rw [p.photonAffinePeriod_apply]
  have hrp2 : p.photonSphereRadius ^ 2 ≠ 0 := pow_ne_zero 2 p.photonSphereRadius_ne_zero
  have hφ_eq : phi_dot = E * p.criticalImpactParam / p.photonSphereRadius ^ 2 :=
    eq_div_of_mul_eq hrp2 (by linarith)
  rw [hφ_eq, div_div_eq_mul_div]

/-- Derivation of `T_t = 2π / (φ̇ / ṫ)` and the null circular condition from conserved momenta
`B(r_p) ṫ = E` and `r_p^2 φ̇ = E b_p`. -/
theorem photonCoordPeriod_eq_two_pi_div_angVel (p : MonopoleBHParams) {E t_dot phi_dot : ℝ}
    (hE : E ≠ 0) (ht : p.lapseB p.photonSphereRadius * t_dot = E)
    (hphi : p.photonSphereRadius ^ 2 * phi_dot = E * p.criticalImpactParam) :
    2 * Real.pi / (phi_dot / t_dot) = p.photonCoordPeriod ∧
      -p.lapseB p.photonSphereRadius * t_dot ^ 2 +
        p.photonSphereRadius ^ 2 * phi_dot ^ 2 = 0 := by
  have hB := p.lapseB_photonSphereRadius_pos.ne'
  have hrp := p.photonSphereRadius_ne_zero; have hrp2 := pow_ne_zero 2 hrp
  have hbp := p.criticalImpactParam_ne_zero; have hbp2 := pow_ne_zero 2 hbp
  have hBp : p.lapseB p.photonSphereRadius =
      p.photonSphereRadius ^ 2 / p.criticalImpactParam ^ 2 := by
    have hV := p.nullEffectivePotential_photonSphereRadius_eq
    rw [p.nullEffectivePotential_apply, div_eq_div_iff hrp2 hbp2] at hV
    rw [← mul_div_cancel_right₀ (p.lapseB p.photonSphereRadius) hbp2, hV]
    field_simp
  have ht_eq : t_dot = E * p.criticalImpactParam ^ 2 / p.photonSphereRadius ^ 2 := by
    have ht1 : t_dot = E / p.lapseB p.photonSphereRadius := eq_div_of_mul_eq hB (by linarith)
    rw [ht1, hBp, div_div_eq_mul_div]
  have hφ_eq : phi_dot = E * p.criticalImpactParam / p.photonSphereRadius ^ 2 :=
    eq_div_of_mul_eq hrp2 (by linarith)
  refine ⟨?_, ?_⟩
  · rw [p.photonCoordPeriod_apply, hφ_eq, ht_eq]; field_simp
  · rw [hBp, ht_eq, hφ_eq]; field_simp; ring

/-! ### 5. Turning Points and Orbit Classification (`b > b_p`, `b = b_p`, `b < b_p`) -/

/-- Exact factorization of `orbitalPolyEight` in terms of `invMetricA` and `1 - b^2 V_0(r)`. -/
theorem eval_orbitalPolyEight_eq_mul_one_sub (p : MonopoleBHParams) (b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (p.orbitalPolyEight b).eval r =
      r ^ 8 * p.invMetricA r * (1 - b ^ 2 * p.nullEffectivePotential r) := by
  rw [p.eval_orbitalPolyEight_eq b hr, p.nullEffectivePotential_apply]; field_simp

/-- Turning-point equivalence: `P_8(r) = 0 ↔ V_0(r) = 1 / b^2` whenever `r > 0`, `A(r)⁻¹ ≠ 0`,
and `b ≠ 0`. -/
theorem turningPoint_iff_orbitalPolyEight (p : MonopoleBHParams) {b r : ℝ} (hr : 0 < r)
    (hA : p.invMetricA r ≠ 0) (hb : b ≠ 0) :
    (p.orbitalPolyEight b).eval r = 0 ↔ p.nullEffectivePotential r = 1 / b ^ 2 := by
  rw [p.eval_orbitalPolyEight_eq_mul_one_sub b hr.ne', mul_eq_zero,
    mul_eq_zero_iff_left (pow_pos hr 8).ne', or_iff_right hA, sub_eq_zero]
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  constructor <;> intro h
  · field_simp; linarith
  · rw [h, mul_one_div_cancel hb2]

/-- Asymptotic flatness decay of `nullEffectivePotential`: `V_0(r) → 0` as `r → ∞`. -/
theorem nullEffectivePotential_tendsto_zero (p : MonopoleBHParams) :
    Filter.Tendsto p.nullEffectivePotential Filter.atTop (nhds 0) := by
  have hfn : (fun r : ℝ ↦ p.delta / r ^ 2 - p.schwarzschildRadius / r ^ 3 +
      20 * p.coupling * p.deficit / r ^ 4 - 30 * p.coupling * p.deficit * p.mass / r ^ 5)
      =ᶠ[Filter.atTop] p.nullEffectivePotential := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    rw [p.nullEffectivePotential_apply, p.lapseB_apply]; have hr' := hr.ne'; field_simp
  have hterm : ∀ (c : ℝ) (k : ℕ), 1 ≤ k →
      Filter.Tendsto (fun r : ℝ ↦ c / r ^ k) Filter.atTop (nhds 0) := by
    intro c k hk; rw [Metric.tendsto_atTop]; intro ε hε
    refine ⟨max 1 (|c| / ε + 1), fun r hr ↦ ?_⟩
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hrk : r ≤ r ^ k := le_self_pow₀ hr1 (by omega)
    have hr_big : |c| / ε < r := by linarith [le_max_right (1 : ℝ) (|c| / ε + 1)]
    rw [Real.dist_eq, sub_zero, abs_div, abs_pow, abs_of_pos hr_pos,
      div_lt_iff₀ (pow_pos hr_pos k)]
    calc |c| < ε * r := (div_lt_iff₀' hε).mp hr_big
      _ ≤ ε * r ^ k := mul_le_mul_of_nonneg_left hrk hε.le
  refine Filter.Tendsto.congr' hfn ?_
  have h0 : ((0 : ℝ) - 0 + 0 - 0) = 0 := by ring
  simpa [h0] using (((hterm p.delta 2 (by omega)).sub
    (hterm p.schwarzschildRadius 3 (by omega))).add
    (hterm (20 * p.coupling * p.deficit) 4 (by omega))).sub
    (hterm (30 * p.coupling * p.deficit * p.mass) 5 (by omega))

private lemma continuousOn_nullEffectivePotential {p : MonopoleBHParams} {a c : ℝ} (ha : 0 < a) :
    ContinuousOn p.nullEffectivePotential (Set.Icc a c) := fun _ hx ↦
  (p.hasDerivAt_nullEffectivePotential (ha.trans_le hx.1).ne').continuousAt.continuousWithinAt

/-- Existence and uniqueness of the outer deflecting turning point `r_d > r_p` for `b > b_p`. -/
theorem existsUnique_deflecting_outer_turningPoint (p : MonopoleBHParams) {b : ℝ}
    (hb : p.criticalImpactParam < b) :
    ∃! r_d : ℝ, r_d ∈ Set.Ioi p.photonSphereRadius ∧
      p.nullEffectivePotential r_d = 1 / b ^ 2 := by
  have hb_pos : 0 < b := p.criticalImpactParam_pos.trans hb
  have hV_lt : 1 / b ^ 2 < p.nullEffectivePotential p.photonSphereRadius := by
    rw [p.nullEffectivePotential_photonSphereRadius_eq]
    exact one_div_lt_one_div_of_lt (pow_pos p.criticalImpactParam_pos 2)
      (sq_lt_sq' (by linarith [p.criticalImpactParam_pos]) hb)
  obtain ⟨R, hVR, hRgt⟩ := ((p.nullEffectivePotential_tendsto_zero.eventually
    (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / b ^ 2))).and
    (Filter.eventually_gt_atTop p.photonSphereRadius)).exists
  obtain ⟨r_d, hrd_mem, hrd_eq⟩ := intermediate_value_Icc' hRgt.le
    (continuousOn_nullEffectivePotential p.photonSphereRadius_pos) ⟨hVR.le, hV_lt.le⟩
  have hrd_gt : p.photonSphereRadius < r_d :=
    hrd_mem.1.lt_of_ne fun h ↦ absurd hrd_eq (h ▸ hV_lt.ne')
  exact ⟨r_d, ⟨hrd_gt, hrd_eq⟩, fun r ⟨hr, hr_eq⟩ ↦
    p.strictAntiOn_nullEffectivePotential.injOn hr.le hrd_gt.le (hr_eq.trans hrd_eq.symm)⟩

/-- Existence and uniqueness of the inner deflecting turning point `r_f ∈ (r₅, r_p)` for
`b > b_p` under monotonicity on `[r₅, r_p]`. -/
theorem existsUnique_deflecting_inner_turningPoint (p : MonopoleBHParams) {r₅ b : ℝ}
    (hr₅ : 0 < r₅) (hB0 : p.lapseB r₅ = 0) (hr₅p : r₅ < p.photonSphereRadius)
    (hmono : StrictMonoOn p.nullEffectivePotential (Set.Icc r₅ p.photonSphereRadius))
    (hb : p.criticalImpactParam < b) :
    ∃! r_f : ℝ, r_f ∈ Set.Ioo r₅ p.photonSphereRadius ∧
      p.nullEffectivePotential r_f = 1 / b ^ 2 := by
  have hb_pos : 0 < b := p.criticalImpactParam_pos.trans hb
  have hV_lt : 1 / b ^ 2 < p.nullEffectivePotential p.photonSphereRadius := by
    rw [p.nullEffectivePotential_photonSphereRadius_eq]
    exact one_div_lt_one_div_of_lt (pow_pos p.criticalImpactParam_pos 2)
      (sq_lt_sq' (by linarith [p.criticalImpactParam_pos]) hb)
  have hV5 : p.nullEffectivePotential r₅ = 0 := by
    rw [p.nullEffectivePotential_apply, hB0, zero_div]
  obtain ⟨r_f, hrf_mem, hrf_eq⟩ := intermediate_value_Icc hr₅p.le
    (continuousOn_nullEffectivePotential hr₅) ⟨by rw [hV5]; positivity, hV_lt.le⟩
  have hrf_gt : r₅ < r_f := hrf_mem.1.lt_of_ne fun h ↦ by
    rw [← h, hV5] at hrf_eq; exact absurd hrf_eq.symm (by positivity)
  have hrf_lt : r_f < p.photonSphereRadius :=
    hrf_mem.2.lt_of_ne fun h ↦ absurd hrf_eq (h.symm ▸ hV_lt.ne')
  exact ⟨r_f, ⟨⟨hrf_gt, hrf_lt⟩, hrf_eq⟩, fun r ⟨hr, hr_eq⟩ ↦
    hmono.injOn ⟨hr.1.le, hr.2.le⟩ ⟨hrf_gt.le, hrf_lt.le⟩ (hr_eq.trans hrf_eq.symm)⟩

/-- Full turning-point existence, uniqueness, and sign profile for deflecting orbits (`b > b_p`):
unique `r_f ∈ (r₅, r_p)` and `r_d ∈ (r_p, ∞)`, with `1 - b^2 V_0(r) > 0` on `[r₅, r_f) ∪ (r_d, ∞)`
and `< 0` on `(r_f, r_d)`. -/
theorem deflecting_turningPoints_and_signs (p : MonopoleBHParams) {r₅ b : ℝ} (hr₅ : 0 < r₅)
    (hB0 : p.lapseB r₅ = 0) (hr₅p : r₅ < p.photonSphereRadius)
    (hmono : StrictMonoOn p.nullEffectivePotential (Set.Icc r₅ p.photonSphereRadius))
    (hb : p.criticalImpactParam < b) :
    ∃ r_f r_d : ℝ, r_f ∈ Set.Ioo r₅ p.photonSphereRadius ∧ r_d ∈ Set.Ioi p.photonSphereRadius ∧
      p.nullEffectivePotential r_f = 1 / b ^ 2 ∧ p.nullEffectivePotential r_d = 1 / b ^ 2 ∧
      (∀ r ∈ Set.Ioo r₅ p.photonSphereRadius, p.nullEffectivePotential r = 1 / b ^ 2 → r = r_f) ∧
      (∀ r ∈ Set.Ioi p.photonSphereRadius, p.nullEffectivePotential r = 1 / b ^ 2 → r = r_d) ∧
      (∀ r ∈ Set.Ico r₅ r_f, 0 < 1 - b ^ 2 * p.nullEffectivePotential r) ∧
      (∀ r ∈ Set.Ioo r_f r_d, 1 - b ^ 2 * p.nullEffectivePotential r < 0) ∧
      (∀ r ∈ Set.Ioi r_d, 0 < 1 - b ^ 2 * p.nullEffectivePotential r) := by
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos (p.criticalImpactParam_pos.trans hb)
  obtain ⟨r_f, ⟨hrf_mem, hrf_eq⟩, hrf_uniq⟩ :=
    p.existsUnique_deflecting_inner_turningPoint hr₅ hB0 hr₅p hmono hb
  obtain ⟨r_d, ⟨hrd_mem, hrd_eq⟩, hrd_uniq⟩ := p.existsUnique_deflecting_outer_turningPoint hb
  have h1sub : ∀ r : ℝ, 0 < 1 - b ^ 2 * p.nullEffectivePotential r ↔
      p.nullEffectivePotential r < 1 / b ^ 2 := fun r ↦ by
    rw [sub_pos, (lt_div_iff₀' hb2).symm]
  have h1sub_neg : ∀ r : ℝ, 1 - b ^ 2 * p.nullEffectivePotential r < 0 ↔
      1 / b ^ 2 < p.nullEffectivePotential r := fun r ↦ by
    rw [sub_neg, (div_lt_iff₀' hb2).symm]
  refine ⟨r_f, r_d, hrf_mem, hrd_mem, hrf_eq, hrd_eq, fun r hr hreq ↦ hrf_uniq r ⟨hr, hreq⟩,
    fun r hr hreq ↦ hrd_uniq r ⟨hr, hreq⟩, ?_, ?_, ?_⟩
  · intro r hr; rw [h1sub, ← hrf_eq]
    exact hmono ⟨hr.1, hr.2.le.trans hrf_mem.2.le⟩ ⟨hrf_mem.1.le, hrf_mem.2.le⟩ hr.2
  · intro r hr; rw [h1sub_neg]
    rcases le_total r p.photonSphereRadius with hle | hge
    · rw [← hrf_eq]
      exact hmono ⟨hrf_mem.1.le, hrf_mem.2.le⟩ ⟨hrf_mem.1.le.trans hr.1.le, hle⟩ hr.1
    · rw [← hrd_eq]; exact p.strictAntiOn_nullEffectivePotential hge hrd_mem.le hr.2
  · intro r hr; rw [h1sub, ← hrd_eq]
    exact p.strictAntiOn_nullEffectivePotential hrd_mem.le (hrd_mem.le.trans hr.le) hr

/-- Critical regime (`b = b_p`): `r_p` is the unique solution of `V_0(r) = 1 / b_p^2` on
`[r₅, ∞)`. -/
theorem critical_turningPoint_unique (p : MonopoleBHParams) {r₅ : ℝ}
    (hr₅p : r₅ ≤ p.photonSphereRadius)
    (hmono : StrictMonoOn p.nullEffectivePotential (Set.Icc r₅ p.photonSphereRadius))
    {r : ℝ} (hr : r ∈ Set.Ici r₅) :
    p.nullEffectivePotential r = 1 / p.criticalImpactParam ^ 2 ↔ r = p.photonSphereRadius := by
  rw [← p.nullEffectivePotential_photonSphereRadius_eq]
  exact ⟨fun heq ↦ by_contra fun hne ↦
    (p.nullEffectivePotential_lt_photonSphere_of_ne hr₅p hmono hr hne).ne heq, fun h ↦ h ▸ rfl⟩

/-- In the critical regime `b = b_p`, `r_p` is a root of `orbitalPolyEight b_p`. -/
theorem orbitalPolyEight_critical_eval_eq_zero (p : MonopoleBHParams) :
    (p.orbitalPolyEight p.criticalImpactParam).eval p.photonSphereRadius = 0 := by
  rw [p.eval_orbitalPolyEight_eq_mul_one_sub p.criticalImpactParam p.photonSphereRadius_ne_zero,
    p.nullEffectivePotential_photonSphereRadius_eq,
    mul_one_div_cancel (pow_ne_zero 2 p.criticalImpactParam_ne_zero), sub_self, mul_zero]

/-- In the critical regime `b = b_p`, the derivative of `orbitalPolyEight b_p` vanishes at `r_p`.
-/
theorem orbitalPolyEight_critical_deriv_eval_eq_zero (p : MonopoleBHParams) :
    ((p.orbitalPolyEight p.criticalImpactParam).derivative).eval p.photonSphereRadius = 0 := by
  let b := p.criticalImpactParam; let r := p.photonSphereRadius
  have hr0 : r ≠ 0 := p.photonSphereRadius_ne_zero
  have hV : HasDerivAt p.nullEffectivePotential 0 r := by
    refine (p.hasDerivAt_nullEffectivePotential hr0).congr_deriv ?_
    rw [p.photonCubic_eval_photonSphereRadius]; ring
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - b ^ 2 * p.nullEffectivePotential x) 0 r := by
    refine ((hasDerivAt_const r 1).fun_sub
      ((hasDerivAt_const r (b ^ 2)).fun_mul hV)).congr_deriv ?_
    ring
  have hsub0 : 1 - b ^ 2 * p.nullEffectivePotential r = 0 := by
    simp only [b, r, p.nullEffectivePotential_photonSphereRadius_eq]
    rw [mul_one_div_cancel (pow_ne_zero 2 p.criticalImpactParam_ne_zero), sub_self]
  have hA_diff : DifferentiableAt ℝ (fun x : ℝ ↦ x ^ 5 * p.horizonCubic.toPoly.eval x) r :=
    (hasDerivAt_pow 5 r).differentiableAt.mul
      (p.horizonCubic.toPoly.hasDerivAt r).differentiableAt
  have hprod : HasDerivAt (fun x : ℝ ↦
      (x ^ 5 * p.horizonCubic.toPoly.eval x) * (1 - b ^ 2 * p.nullEffectivePotential x)) 0 r := by
    refine (hA_diff.hasDerivAt.fun_mul hsub).congr_deriv ?_; rw [hsub0]; ring
  have hev : (fun x : ℝ ↦ (p.orbitalPolyEight b).eval x) =ᶠ[nhds r] fun x : ℝ ↦
      (x ^ 5 * p.horizonCubic.toPoly.eval x) * (1 - b ^ 2 * p.nullEffectivePotential x) := by
    filter_upwards [eventually_ne_nhds hr0] with x hx
    rw [p.eval_orbitalPolyEight_eq_mul_one_sub b hx, p.horizonCubic_toPoly_eval hx]; ring
  exact ((p.orbitalPolyEight b).hasDerivAt r).unique (hprod.congr_of_eventuallyEq hev)

/-- In the critical regime `b = b_p`, `r_p` has multiplicity at least 2 in `orbitalPolyEight b_p`.
-/
theorem two_le_rootMultiplicity_orbitalPolyEight_critical (p : MonopoleBHParams) :
    2 ≤ (p.orbitalPolyEight p.criticalImpactParam).rootMultiplicity p.photonSphereRadius := by
  have hne := p.orbitalPolyEight_ne_zero p.criticalImpactParam
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr p.orbitalPolyEight_critical_eval_eq_zero
  have hderiv := congr_arg (Polynomial.eval p.photonSphereRadius)
    (congr_arg Polynomial.derivative hQ)
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hderiv
  have hQ0 : Q.eval p.photonSphereRadius = 0 :=
    p.orbitalPolyEight_critical_deriv_eval_eq_zero ▸ hderiv.symm
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hQ0
  exact (le_rootMultiplicity_iff hne).mpr ⟨R, by rw [hQ, hR]; ring⟩

/-- Capture regime (`0 < b < b_p`): `V_0(r) < 1 / b^2` everywhere on `[r₅, ∞)`. -/
theorem nullEffectivePotential_lt_inv_sq_of_lt_criticalImpactParam (p : MonopoleBHParams)
    {r₅ b : ℝ} (hmono : StrictMonoOn p.nullEffectivePotential (Set.Icc r₅ p.photonSphereRadius))
    (hb0 : 0 < b) (hb : b < p.criticalImpactParam) {r : ℝ} (hr : r ∈ Set.Ici r₅) :
    p.nullEffectivePotential r < 1 / b ^ 2 := by
  have hle := p.nullEffectivePotential_le_photonSphere hmono hr
  have hlt : 1 / p.criticalImpactParam ^ 2 < 1 / b ^ 2 :=
    one_div_lt_one_div_of_lt (sq_pos_of_pos hb0) (sq_lt_sq' (by linarith) hb)
  linarith [p.nullEffectivePotential_photonSphereRadius_eq]

/-- Capture regime (`0 < b < b_p`): `P_8(r) > 0` (so no turning points) everywhere on
`(max r_+ r₅, ∞)`. -/
theorem orbitalPolyEight_pos_of_lt_criticalImpactParam (p : MonopoleBHParams) {r_plus r₅ b : ℝ}
    (hr₅ : 0 < r₅)
    (hmono : StrictMonoOn p.nullEffectivePotential (Set.Icc r₅ p.photonSphereRadius))
    (hApos : ∀ r > r_plus, 0 < p.invMetricA r) (hb0 : 0 < b) (hb : b < p.criticalImpactParam)
    {r : ℝ} (hr : max r_plus r₅ < r) : 0 < (p.orbitalPolyEight b).eval r := by
  have hrp_lt : r_plus < r := (le_max_left r_plus r₅).trans_lt hr
  have hr5_lt : r₅ < r := (le_max_right r_plus r₅).trans_lt hr
  have hr0 : 0 < r := hr₅.trans hr5_lt
  have hV := p.nullEffectivePotential_lt_inv_sq_of_lt_criticalImpactParam hmono hb0 hb hr5_lt.le
  have hsub : 0 < 1 - b ^ 2 * p.nullEffectivePotential r := by
    rw [sub_pos, (lt_div_iff₀' (sq_pos_of_pos hb0)).symm]; exact hV
  rw [p.eval_orbitalPolyEight_eq_mul_one_sub b hr0.ne']
  exact mul_pos (mul_pos (pow_pos hr0 8) (hApos r hrp_lt)) hsub

/-! ### 6. Concrete Non-Vacuity Witness (`typicalMonopoleParams`) -/

/-- Non-vacuity witness on `typicalMonopoleParams` (`M = 1`, `Δ = 3/10`, `α = 1/5`): negative
discriminant of `photonCubic`, `3 < r_p < 4`, and `8 < b_p < 81 / 10`. -/
theorem typicalMonopoleParams_photonSphere_spec :
    typicalMonopoleParams.photonCubic.discr < 0 ∧
      3 < typicalMonopoleParams.photonSphereRadius ∧
      typicalMonopoleParams.photonSphereRadius < 4 ∧
      8 < typicalMonopoleParams.criticalImpactParam ∧
      typicalMonopoleParams.criticalImpactParam < 81 / 10 := by
  have hδ : 8 / 45 < typicalMonopoleParams.delta := by rw [delta_apply]; norm_num
  have hΔ : 0 < typicalMonopoleParams.deficit := by norm_num
  have hα : 0 < typicalMonopoleParams.coupling := by norm_num
  have hdisc := typicalMonopoleParams.photonCubic_discr_neg_of_delta_gt hδ hΔ hα
  have hrp_lo : 3 < typicalMonopoleParams.photonSphereRadius := by
    simpa using typicalMonopoleParams.photonSphereRadius_gt_three_mass_of_lt_alphaSBH hΔ
      (by rw [alphaSBH_apply]; norm_num)
  have hrp_38 : 19 / 5 < typicalMonopoleParams.photonSphereRadius := by
    refine (typicalMonopoleParams.photonCubic_eval_neg_iff_of_discr_neg hdisc).mp ?_
    rw [typicalMonopoleParams.photonCubic_toPoly_eval, delta_apply, schwarzschildRadius_apply]
    norm_num
  have hrp_hi : typicalMonopoleParams.photonSphereRadius < 4 := by
    refine (typicalMonopoleParams.photonCubic_eval_pos_iff_of_discr_neg hdisc).mp ?_
    rw [typicalMonopoleParams.photonCubic_toPoly_eval, delta_apply, schwarzschildRadius_apply]
    norm_num
  have hV_hi : typicalMonopoleParams.nullEffectivePotential
      typicalMonopoleParams.photonSphereRadius < 1 / 64 := by
    have hr0 := typicalMonopoleParams.photonSphereRadius_pos
    rw [typicalMonopoleParams.nullEffectivePotential_apply,
      typicalMonopoleParams.lapseB_apply, delta_apply, schwarzschildRadius_apply]
    simp only [typicalMonopoleParams_mass, typicalMonopoleParams_deficit,
      typicalMonopoleParams_coupling]
    set r := typicalMonopoleParams.photonSphereRadius
    have h1 : (1 - 3 / 10 - 2 * 1 / r + 20 * (1 / 5) * (3 / 10) / r ^ 2 -
        30 * (1 / 5) * (3 / 10) * 1 / r ^ 3 : ℝ) =
        (7 * r ^ 3 - 20 * r ^ 2 + 12 * r - 18) / (10 * r ^ 3) := by field_simp; ring
    rw [h1, div_div, div_lt_iff₀ (by positivity)]
    set t := r - 19 / 5
    have ht : 0 < t := sub_pos.mpr hrp_38
    have hid : 10 * r ^ 5 - 64 * (7 * r ^ 3 - 20 * r ^ 2 + 12 * r - 18) =
        10 * t ^ 5 + 190 * t ^ 4 + 996 * t ^ 3 +
          (1660 * t ^ 2 - 542 / 25 * t + 36038 / 625) := by simp only [t]; ring
    have hquad : 0 < 1660 * t ^ 2 - 542 / 25 * t + 36038 / 625 := by
      nlinarith [sq_nonneg (1660 * t - 271 / 25)]
    have hpos : 0 < 10 * r ^ 5 - 64 * (7 * r ^ 3 - 20 * r ^ 2 + 12 * r - 18) := by
      rw [hid]; positivity
    linarith
  have hV_lo : 100 / 6561 < typicalMonopoleParams.nullEffectivePotential
      typicalMonopoleParams.photonSphereRadius := by
    have hle := typicalMonopoleParams.strictAntiOn_nullEffectivePotential.antitoneOn
      le_rfl hrp_hi.le hrp_hi.le
    have h4 : typicalMonopoleParams.nullEffectivePotential 4 = 79 / 5120 := by
      rw [typicalMonopoleParams.nullEffectivePotential_apply,
        typicalMonopoleParams.lapseB_apply, delta_apply, schwarzschildRadius_apply]
      simp only [typicalMonopoleParams_mass, typicalMonopoleParams_deficit,
        typicalMonopoleParams_coupling]; norm_num
    linarith
  have hVeq := typicalMonopoleParams.nullEffectivePotential_photonSphereRadius_eq
  have hVpos := typicalMonopoleParams.nullEffectivePotential_photonSphereRadius_pos
  have hbp_sq : typicalMonopoleParams.criticalImpactParam ^ 2 =
      1 / typicalMonopoleParams.nullEffectivePotential
        typicalMonopoleParams.photonSphereRadius := by
    rw [hVeq, one_div_one_div]
  have hbp_lo : 8 < typicalMonopoleParams.criticalImpactParam := by
    have hsq : 8 ^ 2 < typicalMonopoleParams.criticalImpactParam ^ 2 := by
      rw [hbp_sq, lt_div_iff₀ hVpos]; linarith
    nlinarith [typicalMonopoleParams.criticalImpactParam_pos]
  have hbp_hi : typicalMonopoleParams.criticalImpactParam < 81 / 10 := by
    have hsq : typicalMonopoleParams.criticalImpactParam ^ 2 < (81 / 10) ^ 2 := by
      rw [hbp_sq, div_lt_iff₀ hVpos]; linarith
    nlinarith [typicalMonopoleParams.criticalImpactParam_pos]
  exact ⟨hdisc, hrp_lo, hrp_hi, hbp_lo, hbp_hi⟩

end MonopoleBHParams

end

end Papers.arxiv_2409_17031
