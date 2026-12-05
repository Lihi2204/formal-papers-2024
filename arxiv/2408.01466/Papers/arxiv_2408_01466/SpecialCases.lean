module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Marimuthu, A. Jeeva, Nasir Ali,
   "Mittag-Leffler Poisson Distribution Series and Their Application to Univalent Functions",
   arXiv:2408.01466 (v1), https://arxiv.org/abs/2408.01466. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01466.MittagLefflerSeries

/-!
# Special Cases and Parameter Specializations (Corollaries 4.1–4.8)

Formalizes Section 4 of `arXiv:2408.01466v1` and connects the paper's complex-order subclasses to
the canonical `PaperLib` geometric function theory predicates `Complex.IsStarlikeOfOrder` and
`Complex.IsConvexAnalytic`:

- **Subclass bridges** (`isStarlikeComplexOrder_one_sub_iff`, `isStarlikeComplexOrder_one_iff`,
  `isConvexComplexOrder_one_iff`): Exact equivalences
  $\mathcal{S}(1 - \zeta) = \mathcal{S}^*(\zeta)$ ($0 \le \zeta < 1$),
  $\mathcal{S}(1) = \mathcal{S}^*(0)$, and $\mathcal{C}(1) = \mathcal{C}$.
- **Corollaries 4.1–4.7** (`corollary_4_1`, `corollary_4_2`, `corollary_4_3`, `corollary_4_4`,
  `corollary_4_5`, `corollary_4_6`, `corollary_4_7`): Specializations of Theorem 2.3 to
  $\mathcal{S}(\delta)$, $\mathcal{C}(\delta)$, $\mathcal{C}$, $\mathcal{S}^*$,
  $\mathcal{S}^*(\zeta)$, $\mathcal{S}^\theta$, and $\mathcal{S}^\theta_\zeta$.
- **Corollary 4.8** (`corollary_4_8_repaired`, `counterexample_corollary_4_8_printed`): Repaired
  $\eta = 0$ specialization of Theorem 2.4 to $\mathcal{R}(\delta)$ and explicit counterexample to
  the printed statement in `main.tex:491-498`.
- **Non-vacuity witnesses** (`exists_mlPoissonSeriesP_in_classes`,
  `exists_mlPoissonSeriesF_in_classes`, `exists_mlPoissonIntegrals_in_classes`): Verification that
  the hypotheses of Theorems 2.1–2.4 and 3.1–3.2 are jointly satisfied on concrete
  Mittag-Leffler Poisson series.

## Main declarations

- `corollary_4_1`, `corollary_4_2`, `corollary_4_3`, `corollary_4_4`, `corollary_4_5`,
  `corollary_4_6`, `corollary_4_7`, `corollary_4_8_repaired`,
  `counterexample_corollary_4_8_printed`: Section 4 corollaries.

## Source correspondence

* `main.tex` (`arXiv:2408.01466v1`):
  - Corollary 4.1 (`main.tex:431-434`): `corollary_4_1`.
  - Corollary 4.2 (`main.tex:436-443`): `corollary_4_2`.
  - Corollary 4.3 (`main.tex:446-453`): `corollary_4_3`.
  - Corollary 4.4 (`main.tex:456-459`): `corollary_4_4`.
  - Corollary 4.5 (`main.tex:462-469`): `corollary_4_5`.
  - Corollary 4.6 (`main.tex:472-479`): `corollary_4_6`.
  - Corollary 4.7 (`main.tex:482-489`): `corollary_4_7`.
  - Corollary 4.8 (`main.tex:491-498`): `corollary_4_8_repaired`,
    `counterexample_corollary_4_8_printed`.

## Formalization Notes

- In `main.tex:491-498` (Corollary 4.8), the text announces the specialization $\eta = 0$ of
  Theorem 2.4 (`main.tex:378-387`), which gives $\mathcal{F}(p,u,v) \in \mathcal{R}(0,\delta) =
  \mathcal{R}(\delta)$, yet the printed display leaves $\eta$ un-substituted, drops the
  $\eta(E_{u,v-2}(p) - (\Gamma(v-2))^{-1})$ term, retains the duplicate $1/u^2$ factor from
  Theorem 2.4, and misprints the target class $\mathcal{R}(\delta)$ as $\mathcal{R}(\eta)$. At
  $p = 1, u = 2, v = 3, \eta = 1, \delta = 1/16$, the printed inequality holds while
  $\mathcal{F}(1, 2, 3) \notin \mathcal{R}(1, 1/16)$ (`counterexample_corollary_4_8_printed`).
-/

public section

open Filter Metric Set Topology
open scoped Real Topology

namespace Papers.arxiv_2408_01466

/-! ### Equivalence with Canonical Starlike and Convex Subclasses -/

/-- Exact equivalence $\mathcal{S}(1 - \zeta) = \mathcal{S}^*(\zeta)$ for $0 \le \zeta < 1$. -/
theorem isStarlikeComplexOrder_one_sub_iff {ζ : ℝ} (_hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) {f : ℂ → ℂ} :
    IsStarlikeComplexOrder ((1 - ζ : ℝ) : ℂ) f ↔ Complex.IsStarlikeOfOrder ζ f := by
  have h1ζ : 0 < 1 - ζ := by linarith
  have hδ : ((1 - ζ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1ζ.ne'
  rw [isStarlikeComplexOrder_def, Complex.isStarlikeOfOrder_iff,
    Complex.isNormalizedHolomorphicOn_ball_iff, isInClassA_def]
  refine ⟨fun ⟨_, hfA, hne, hre⟩ ↦ ?_, fun ⟨hfA, hdsl, hre⟩ ↦ ?_⟩
  · have hfA' := isInClassA_iff.mp hfA
    have hdsl : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
      intro z hz
      by_cases hz0 : z = 0
      · subst hz0; rw [dslope_same, hfA'.2.2]; exact one_ne_zero
      · have hzd : z ∈ puncturedUnitDisc :=
          puncturedUnitDisc_eq_ball_sdiff_zero.symm ▸ ⟨hz, hz0⟩
        rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hfA'.2.1, sub_zero]
        exact div_ne_zero (hne z hzd) hz0
    refine ⟨hfA, hdsl, fun z hz ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; rw [Complex.logDerivNormalized_zero, Complex.one_re]; linarith
    · have hzd : z ∈ puncturedUnitDisc :=
        puncturedUnitDisc_eq_ball_sdiff_zero.symm ▸ ⟨hz, hz0⟩
      rw [Complex.logDerivNormalized_eq_mul_deriv_div
        (hfA'.1.differentiableAt (Metric.isOpen_ball.mem_nhds hz)) hfA'.2.1 hz0 (hne z hzd)]
      have h1 := hre z hzd
      rw [← Complex.ofReal_inv, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, Complex.one_re] at h1
      have hmul := mul_lt_mul_of_pos_left h1 h1ζ
      rw [mul_zero, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ h1ζ.ne', one_mul] at hmul
      linarith
  · have hfA' := isInClassA_iff.mp hfA
    have hne : ∀ z ∈ puncturedUnitDisc, f z ≠ 0 := by
      intro z hz
      obtain ⟨hzb, hz0⟩ := mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz
      have hd := hdsl z hzb
      rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hfA'.2.1, sub_zero] at hd
      exact left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hd)
    refine ⟨hδ, hfA, hne, fun z hz ↦ ?_⟩
    obtain ⟨hzb, hz0⟩ := mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz
    have h1 := hre z hzb
    rw [Complex.logDerivNormalized_eq_mul_deriv_div
      (hfA'.1.differentiableAt (Metric.isOpen_ball.mem_nhds hzb)) hfA'.2.1 hz0 (hne z hz)] at h1
    rw [← Complex.ofReal_inv, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, Complex.one_re]
    have hmul := mul_lt_mul_of_pos_left (sub_pos.mpr h1) (inv_pos.mpr h1ζ)
    rw [mul_zero] at hmul
    have hrew : 1 + (1 - ζ)⁻¹ * ((z * deriv f z / f z).re - 1) =
        (1 - ζ)⁻¹ * ((z * deriv f z / f z).re - ζ) := by
      field_simp [h1ζ.ne']
      ring
    linarith

/-- Exact equivalence $\mathcal{S}(1) = \mathcal{S}^*(0)$ (univalent starlike functions). -/
theorem isStarlikeComplexOrder_one_iff {f : ℂ → ℂ} :
    IsStarlikeComplexOrder 1 f ↔ Complex.IsStarlikeOfOrder 0 f := by
  simpa using isStarlikeComplexOrder_one_sub_iff (ζ := 0) le_rfl zero_lt_one (f := f)

/-- Exact equivalence $\mathcal{C}(1) = \mathcal{C}$ (univalent convex functions). -/
theorem isConvexComplexOrder_one_iff {f : ℂ → ℂ} :
    IsConvexComplexOrder 1 f ↔ Complex.IsConvexAnalytic f := by
  rw [← Complex.isConvexOfOrder_zero_iff_isConvexAnalytic, Complex.isConvexOfOrder_iff,
    isConvexComplexOrder_def]
  refine ⟨fun ⟨_, hfA, hne, hre⟩ ↦ ?_, fun ⟨hfA, hne, hre⟩ ↦ ?_⟩
  · have hfA' := isInClassA_iff.mp hfA
    refine ⟨hfA, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · by_cases hz0 : z = 0
      · subst hz0; rw [hfA'.2.2]; exact one_ne_zero
      · exact hne z (puncturedUnitDisc_eq_ball_sdiff_zero.symm ▸ ⟨hz, hz0⟩)
    · by_cases hz0 : z = 0
      · subst hz0; simp
      · have h1 := hre z (puncturedUnitDisc_eq_ball_sdiff_zero.symm ▸ ⟨hz, hz0⟩)
        simpa using h1
  · refine ⟨one_ne_zero, hfA, fun z hz ↦ hne z (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).1,
      fun z hz ↦ ?_⟩
    have h1 := hre z (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).1
    simpa using h1

/-! ### Corollaries 4.1–4.7: Specializations of Theorem 2.3 -/

/-- **Corollary 4.1** (`main.tex:431-434`): Let $p, u \ge 1$, $v > 2$, and
$\delta \in \mathbb{C}^*$. Then $\mathcal{F}(p, u, v) \in \mathcal{S}(\delta)$ if
$$\frac{1}{E_{u,v}(p)}\Big[\frac{1}{u}\big(E_{u,v-1}(p) - (\Gamma(v-1))^{-1}\big)
  + \Big(\frac{1-v}{u} + |\delta|\Big)\big(E_{u,v}(p) - (\Gamma(v))^{-1}\big)\Big]
  \le |\delta|.$$ -/
theorem corollary_4_1 {δ : ℂ} {p u v : ℝ}
    (hδ : δ ≠ 0) (hp : 1 ≤ p) (hu : 1 ≤ u) (hv : 2 < v)
    (hle : (1 / Real.mittagLeffler u v p) *
      ((1 / u) * (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        ((1 - v) / u + ‖δ‖) * (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) ≤ ‖δ‖) :
    IsStarlikeComplexOrder δ (mlPoissonSeriesF p u v) := by
  rw [← isClassK_zero_iff]
  refine theorem_2_3 hδ le_rfl zero_le_one hp hu hv ?_
  have h2 : (2 / Real.mittagLeffler u v p) *
      ((0 / u ^ 2) * (Real.mittagLeffler u (v - 2) p - (Real.Gamma (v - 2))⁻¹) +
        ((0 * (3 - 2 * v)) / u ^ 2 + (1 + 0 * ‖δ‖) / u) *
          (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        ((0 * (1 - v) ^ 2) / u ^ 2 + ((1 + 0 * ‖δ‖) * (1 - v)) / u + ‖δ‖) *
          (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) =
      2 * ((1 / Real.mittagLeffler u v p) *
        ((1 / u) * (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
          ((1 - v) / u + ‖δ‖) * (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹))) := by
    ring
  rw [h2]
  linarith

/-- **Corollary 4.2** (`main.tex:436-443`): Let $p, u \ge 1$, $v > 2$, and
$\delta \in \mathbb{C}^*$. Then $\mathcal{F}(p, u, v) \in \mathcal{C}(\delta)$ if
$$\frac{1}{E_{u,v}(p)}\Big[\frac{1}{u^2}\big(E_{u,v-2}(p) - (\Gamma(v-2))^{-1}\big)
  + \Big(\frac{3-2v}{u^2} + \frac{1+|\delta|}{u}\Big)
    \big(E_{u,v-1}(p) - (\Gamma(v-1))^{-1}\big)
  + \Big(\frac{(1-v)^2}{u^2} + \frac{(1+|\delta|)(1-v)}{u} + |\delta|\Big)
    \big(E_{u,v}(p) - (\Gamma(v))^{-1}\big)\Big] \le |\delta|.$$ -/
theorem corollary_4_2 {δ : ℂ} {p u v : ℝ}
    (hδ : δ ≠ 0) (hp : 1 ≤ p) (hu : 1 ≤ u) (hv : 2 < v)
    (hle : (1 / Real.mittagLeffler u v p) *
      ((1 / u ^ 2) * (Real.mittagLeffler u (v - 2) p - (Real.Gamma (v - 2))⁻¹) +
        ((3 - 2 * v) / u ^ 2 + (1 + ‖δ‖) / u) *
          (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        ((1 - v) ^ 2 / u ^ 2 + ((1 + ‖δ‖) * (1 - v)) / u + ‖δ‖) *
          (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) ≤ ‖δ‖) :
    IsConvexComplexOrder δ (mlPoissonSeriesF p u v) := by
  rw [← isClassK_one_iff]
  refine theorem_2_3 hδ zero_le_one le_rfl hp hu hv ?_
  have h2 : (2 / Real.mittagLeffler u v p) *
      ((1 / u ^ 2) * (Real.mittagLeffler u (v - 2) p - (Real.Gamma (v - 2))⁻¹) +
        ((1 * (3 - 2 * v)) / u ^ 2 + (1 + 1 * ‖δ‖) / u) *
          (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        ((1 * (1 - v) ^ 2) / u ^ 2 + ((1 + 1 * ‖δ‖) * (1 - v)) / u + ‖δ‖) *
          (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) =
      2 * ((1 / Real.mittagLeffler u v p) *
        ((1 / u ^ 2) * (Real.mittagLeffler u (v - 2) p - (Real.Gamma (v - 2))⁻¹) +
          ((3 - 2 * v) / u ^ 2 + (1 + ‖δ‖) / u) *
            (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
          ((1 - v) ^ 2 / u ^ 2 + ((1 + ‖δ‖) * (1 - v)) / u + ‖δ‖) *
            (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹))) := by
    ring
  rw [h2]
  linarith

/-- **Corollary 4.3** (`main.tex:446-453`): Let $p, u \ge 1$ and $v > 2$. Then
$\mathcal{F}(p, u, v) \in \mathcal{C}$ (`Complex.IsConvexAnalytic`) if
$$\frac{1}{E_{u,v}(p)}\Big[\frac{1}{u^2}\big(E_{u,v-2}(p) - (\Gamma(v-2))^{-1}\big)
  + \Big(\frac{3-2v}{u^2} + \frac{2}{u}\Big)\big(E_{u,v-1}(p) - (\Gamma(v-1))^{-1}\big)
  + \Big(\frac{(1-v)^2}{u^2} + \frac{2(1-v)}{u} + 1\Big)
    \big(E_{u,v}(p) - (\Gamma(v))^{-1}\big)\Big] \le 1.$$ -/
theorem corollary_4_3 {p u v : ℝ} (hp : 1 ≤ p) (hu : 1 ≤ u) (hv : 2 < v)
    (hle : (1 / Real.mittagLeffler u v p) *
      ((1 / u ^ 2) * (Real.mittagLeffler u (v - 2) p - (Real.Gamma (v - 2))⁻¹) +
        ((3 - 2 * v) / u ^ 2 + 2 / u) *
          (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        ((1 - v) ^ 2 / u ^ 2 + (2 * (1 - v)) / u + 1) *
          (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) ≤ 1) :
    Complex.IsConvexAnalytic (mlPoissonSeriesF p u v) := by
  rw [← isConvexComplexOrder_one_iff]
  refine corollary_4_2 one_ne_zero hp hu hv ?_
  simpa only [norm_one, one_add_one_eq_two] using hle

/-- **Corollary 4.4** (`main.tex:456-459`): Let $p, u \ge 1$ and $v > 2$. Then
$\mathcal{F}(p, u, v) \in \mathcal{S}^*$ (`Complex.IsStarlikeOfOrder 0`) if
$$\frac{1}{E_{u,v}(p)}\Big[\frac{1}{u}\big(E_{u,v-1}(p) - (\Gamma(v-1))^{-1}\big)
  + \Big(\frac{1-v}{u} + 1\Big)\big(E_{u,v}(p) - (\Gamma(v))^{-1}\big)\Big] \le 1.$$ -/
theorem corollary_4_4 {p u v : ℝ} (hp : 1 ≤ p) (hu : 1 ≤ u) (hv : 2 < v)
    (hle : (1 / Real.mittagLeffler u v p) *
      ((1 / u) * (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        ((1 - v) / u + 1) * (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) ≤ 1) :
    Complex.IsStarlikeOfOrder 0 (mlPoissonSeriesF p u v) := by
  rw [← isStarlikeComplexOrder_one_iff]
  refine corollary_4_1 one_ne_zero hp hu hv ?_
  simpa only [norm_one] using hle

/-- **Corollary 4.5** (`main.tex:462-469`): Let $p, u \ge 1$, $v > 2$, and $0 \le \zeta < 1$. Then
$\mathcal{F}(p, u, v) \in \mathcal{S}^*(\zeta)$ (`Complex.IsStarlikeOfOrder ζ`) if
$$\frac{1}{E_{u,v}(p)}\Big[\frac{1}{u}\big(E_{u,v-1}(p) - (\Gamma(v-1))^{-1}\big)
  + \frac{1-v}{u}\big(E_{u,v}(p) - (\Gamma(v))^{-1}\big)\Big]
  \le |1-\zeta|\Big[1 - \frac{1}{E_{u,v}(p)}\big(E_{u,v}(p) - (\Gamma(v))^{-1}\big)\Big].$$ -/
theorem corollary_4_5 {ζ p u v : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    (hp : 1 ≤ p) (hu : 1 ≤ u) (hv : 2 < v)
    (hle : (1 / Real.mittagLeffler u v p) *
      ((1 / u) * (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        ((1 - v) / u) * (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) ≤
      |1 - ζ| * (1 - (1 / Real.mittagLeffler u v p) *
        (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹))) :
    Complex.IsStarlikeOfOrder ζ (mlPoissonSeriesF p u v) := by
  rw [← isStarlikeComplexOrder_one_sub_iff hζ0 hζ1]
  have hδ : ((1 - ζ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  refine corollary_4_1 hδ hp hu hv ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  linarith

/-- **Corollary 4.6** (`main.tex:472-479`): Let $p, u \ge 1$, $v > 2$, and $|\theta| < \pi/2$. Then
$\mathcal{F}(p, u, v) \in \mathcal{S}^\theta$ (`IsSpirallike θ`) if
$$\frac{1}{E_{u,v}(p)}\Big[\frac{1}{u}\big(E_{u,v-1}(p) - (\Gamma(v-1))^{-1}\big)
  + \frac{1-v}{u}\big(E_{u,v}(p) - (\Gamma(v))^{-1}\big)\Big]
  \le |\cos\theta|\Big[1 - \frac{1}{E_{u,v}(p)}\big(E_{u,v}(p) - (\Gamma(v))^{-1}\big)\Big].$$ -/
theorem corollary_4_6 {θ p u v : ℝ} (hθ : |θ| < Real.pi / 2)
    (hp : 1 ≤ p) (hu : 1 ≤ u) (hv : 2 < v)
    (hle : (1 / Real.mittagLeffler u v p) *
      ((1 / u) * (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        ((1 - v) / u) * (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) ≤
      |Real.cos θ| * (1 - (1 / Real.mittagLeffler u v p) *
        (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹))) :
    IsSpirallike θ (mlPoissonSeriesF p u v) := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  let δ : ℂ := Complex.exp (-Complex.I * (θ : ℂ)) * (Real.cos θ : ℂ)
  have hδ_norm : ‖δ‖ = |Real.cos θ| := by
    dsimp only [δ]
    have hexp : (-Complex.I * (θ : ℂ)).re = 0 := by simp
    rw [norm_mul, Complex.norm_exp, hexp, Real.exp_zero, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  have hδ : δ ≠ 0 := norm_ne_zero_iff.mp (by rw [hδ_norm, abs_of_pos hcos]; exact hcos.ne')
  refine ⟨hθ, corollary_4_1 hδ hp hu hv ?_⟩
  rw [hδ_norm]
  linarith

/-- **Corollary 4.7** (`main.tex:482-489`): Let $p, u \ge 1$, $v > 2$, $|\theta| < \pi/2$, and
$0 \le \zeta < 1$. Then $\mathcal{F}(p, u, v) \in \mathcal{S}^\theta_\zeta$
(`IsSpirallikeOfOrder θ ζ`) if
$$\frac{1}{E_{u,v}(p)}\Big[\frac{1}{u}\big(E_{u,v-1}(p) - (\Gamma(v-1))^{-1}\big)
  + \frac{1-v}{u}\big(E_{u,v}(p) - (\Gamma(v))^{-1}\big)\Big]
  \le (1-\zeta)|\cos\theta|\Big[1 - \frac{1}{E_{u,v}(p)}
    \big(E_{u,v}(p) - (\Gamma(v))^{-1}\big)\Big].$$ -/
theorem corollary_4_7 {θ ζ p u v : ℝ} (hθ : |θ| < Real.pi / 2) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    (hp : 1 ≤ p) (hu : 1 ≤ u) (hv : 2 < v)
    (hle : (1 / Real.mittagLeffler u v p) *
      ((1 / u) * (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        ((1 - v) / u) * (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) ≤
      (1 - ζ) * |Real.cos θ| * (1 - (1 / Real.mittagLeffler u v p) *
        (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹))) :
    IsSpirallikeOfOrder θ ζ (mlPoissonSeriesF p u v) := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  have h1ζ : 0 < 1 - ζ := by linarith
  let δ : ℂ := ((1 - ζ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ)) * (Real.cos θ : ℂ))
  have hδ_norm : ‖δ‖ = (1 - ζ) * |Real.cos θ| := by
    dsimp only [δ]
    have hexp : (-Complex.I * (θ : ℂ)).re = 0 := by simp
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1ζ.le, Complex.norm_exp,
      hexp, Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hδ : δ ≠ 0 := norm_ne_zero_iff.mp
    (by rw [hδ_norm, abs_of_pos hcos]; exact (mul_pos h1ζ hcos).ne')
  refine ⟨hθ, hζ0, hζ1, corollary_4_1 hδ hp hu hv ?_⟩
  rw [hδ_norm]
  linarith

/-! ### Corollary 4.8: Repaired Specialization and Counterexample -/

/-- **Corollary 4.8** (repaired $\eta = 0$ specialization of Theorem 2.4, `main.tex:491-498`):
Let $p, u \ge 1$, $v > 2$, and $\delta \in \mathbb{C}^*$. Then
$\mathcal{F}(p, u, v) \in \mathcal{R}(\delta)$ (`IsBoundedTurningComplexOrder δ`) if
$$\frac{1}{E_{u,v}(p)}\Big[\frac{1}{u}\big(E_{u,v-1}(p) - (\Gamma(v-1))^{-1}\big)
  + \Big(\frac{1-v}{u} + 1\Big)\big(E_{u,v}(p) - (\Gamma(v))^{-1}\big)\Big] \le |\delta|.$$ -/
theorem corollary_4_8_repaired {δ : ℂ} {p u v : ℝ}
    (hδ : δ ≠ 0) (hp : 1 ≤ p) (hu : 1 ≤ u) (hv : 2 < v)
    (hle : (1 / Real.mittagLeffler u v p) *
      ((1 / u) * (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        ((1 - v) / u + 1) * (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) ≤ ‖δ‖) :
    IsBoundedTurningComplexOrder δ (mlPoissonSeriesF p u v) := by
  rw [← isClassREta_zero_iff]
  refine theorem_2_4_repaired hδ le_rfl zero_le_one hp hu hv ?_
  have hu0 : u ≠ 0 := by linarith
  have hsimp : (1 / (u ^ 2 * Real.mittagLeffler u v p)) *
      (0 * (Real.mittagLeffler u (v - 2) p - (Real.Gamma (v - 2))⁻¹) +
        (0 * (3 - 2 * v) + u * (0 + 1)) *
          (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        (0 * (1 - v) ^ 2 + u * (0 + 1) * (1 - v) + u ^ 2) *
          (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) =
      (1 / Real.mittagLeffler u v p) *
        ((1 / u) * (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
          ((1 - v) / u + 1) * (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) := by
    field_simp [hu0]
    ring
  rw [hsimp]
  exact hle

private lemma two_mul_four_pow_le_factorial : ∀ n : ℕ, 2 * 4 ^ n ≤ (2 * n + 2).factorial
  | 0 => by decide
  | k + 1 => by
    have h1 : (2 * (k + 1) + 2).factorial =
        (2 * k + 4) * (2 * k + 3) * (2 * k + 2).factorial := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
      ring
    have ha : 4 ≤ (2 * k + 4) * (2 * k + 3) := by
      have : 4 ≤ 4 * 3 := by norm_num
      exact this.trans (Nat.mul_le_mul (by omega) (by omega))
    rw [h1, pow_succ]
    calc 2 * (4 ^ k * 4) = 4 * (2 * 4 ^ k) := by ring
      _ ≤ ((2 * k + 4) * (2 * k + 3)) * (2 * k + 2).factorial :=
          Nat.mul_le_mul ha (two_mul_four_pow_le_factorial k)

private lemma six_mul_four_pow_le_factorial : ∀ n : ℕ, 6 * 4 ^ n ≤ (2 * n + 3).factorial
  | 0 => by decide
  | k + 1 => by
    have h1 : (2 * (k + 1) + 3).factorial =
        (2 * k + 5) * (2 * k + 4) * (2 * k + 3).factorial := by
      rw [show 2 * (k + 1) + 3 = (2 * k + 4) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
      ring
    have ha : 4 ≤ (2 * k + 5) * (2 * k + 4) := by
      have : 4 ≤ 5 * 4 := by norm_num
      exact this.trans (Nat.mul_le_mul (by omega) (by omega))
    rw [h1, pow_succ]
    calc 6 * (4 ^ k * 4) = 4 * (6 * 4 ^ k) := by ring
      _ ≤ ((2 * k + 5) * (2 * k + 4)) * (2 * k + 3).factorial :=
          Nat.mul_le_mul ha (six_mul_four_pow_le_factorial k)

private lemma seven_twenty_mul_four_pow_le_factorial : ∀ n : ℕ, 720 * 4 ^ n ≤ (2 * n + 6).factorial
  | 0 => by decide
  | k + 1 => by
    have h1 : (2 * (k + 1) + 6).factorial =
        (2 * k + 8) * (2 * k + 7) * (2 * k + 6).factorial := by
      rw [show 2 * (k + 1) + 6 = (2 * k + 7) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
      ring
    have ha : 4 ≤ (2 * k + 8) * (2 * k + 7) := by
      have : 4 ≤ 8 * 7 := by norm_num
      exact this.trans (Nat.mul_le_mul (by omega) (by omega))
    rw [h1, pow_succ]
    calc 720 * (4 ^ k * 4) = 4 * (720 * 4 ^ k) := by ring
      _ ≤ ((2 * k + 8) * (2 * k + 7)) * (2 * k + 6).factorial :=
          Nat.mul_le_mul ha (seven_twenty_mul_four_pow_le_factorial k)

private lemma two_mul_add_seven_le_nine_mul_two_pow : ∀ r : ℕ, 2 * (r : ℝ) + 7 ≤ 9 * (2 : ℝ) ^ r
  | 0 => by norm_num
  | s + 1 => by
    have hs1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
    have ihs := two_mul_add_seven_le_nine_mul_two_pow s
    push_cast
    rw [pow_succ]
    linarith

private lemma sq_add_three_le_nine_mul_two_pow : ∀ m : ℕ, ((m + 3 : ℕ) ^ 2 : ℝ) ≤ 9 * (2 : ℝ) ^ m
  | 0 => by norm_num
  | r + 1 => by
    have ihr := sq_add_three_le_nine_mul_two_pow r
    have hr := two_mul_add_seven_le_nine_mul_two_pow r
    push_cast at ihr ⊢
    rw [pow_succ]
    ring_nf at ihr ⊢
    linarith

private lemma ml_two_three_one_bounds :
    (13 / 24 : ℝ) ≤ Real.mittagLeffler 2 3 1 ∧ Real.mittagLeffler 2 3 1 ≤ 2 / 3 := by
  refine ⟨?_, ?_⟩
  · have hsum := Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 2) 3 1
    have hpart := hsum.summable.sum_le_tsum (Finset.range 2) fun n _ ↦ by
      have : 0 < Real.Gamma (2 * (n : ℝ) + 3) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    rw [Finset.sum_range_succ, Finset.sum_range_one, hsum.tsum_eq] at hpart
    have hG0 : Real.Gamma (2 * ((0 : ℕ) : ℝ) + 3) = 2 := by
      have : 2 * ((0 : ℕ) : ℝ) + 3 = ((2 + 1 : ℕ) : ℝ) := by norm_num
      rw [this, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]; norm_num
    have hG1 : Real.Gamma (2 * ((1 : ℕ) : ℝ) + 3) = 24 := by
      have : 2 * ((1 : ℕ) : ℝ) + 3 = ((4 + 1 : ℕ) : ℝ) := by norm_num
      rw [this, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]; norm_num
    rw [hG0, hG1] at hpart
    norm_num at hpart
    linarith
  · have hsum := Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 2) 3 1
    have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n) (2 / 3) := by
      have h := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
        (1 / 2 : ℝ)
      convert h using 1; norm_num
    rw [← hsum.tsum_eq, ← hgeom.tsum_eq]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum.summable hgeom.summable
    have harg : 2 * (n : ℝ) + 3 = (((2 * n + 2) + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [one_pow, harg, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
    have hfac : (2 * 4 ^ n : ℝ) ≤ ((2 * n + 2).factorial : ℝ) :=
      by exact_mod_cast two_mul_four_pow_le_factorial n
    have hp : (1 / 4 : ℝ) ^ n = ((4 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
    calc (1 : ℝ) / ((2 * n + 2).factorial : ℝ) ≤ 1 / (2 * (4 : ℝ) ^ n) :=
          one_div_le_one_div_of_le (by positivity) hfac
      _ = 1 / 2 * (1 / 4) ^ n := by rw [hp]; ring

private lemma ml_two_two_one_sub_one_bounds :
    0 ≤ Real.mittagLeffler 2 2 1 - (Real.Gamma 2)⁻¹ ∧
      Real.mittagLeffler 2 2 1 - (Real.Gamma 2)⁻¹ ≤ 2 / 9 := by
  have hsum := (hasSum_nat_add_iff' 1 (f := fun m : ℕ ↦
    (1 : ℝ) ^ m / Real.Gamma (2 * (m : ℝ) + 2))).mpr
    (Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 2) 2 1)
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, pow_zero, one_div] at hsum
  refine ⟨?_, ?_⟩
  · rw [← hsum.tsum_eq]
    exact tsum_nonneg fun n ↦ by
      have : 0 < Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) + 2) := Real.Gamma_pos_of_pos (by positivity)
      positivity
  · have hgeom : HasSum (fun n : ℕ ↦ (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ n) (2 / 9) := by
      have h := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
        (1 / 6 : ℝ)
      convert h using 1; norm_num
    rw [← hsum.tsum_eq, ← hgeom.tsum_eq]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum.summable hgeom.summable
    have harg : 2 * ((n + 1 : ℕ) : ℝ) + 2 = (((2 * n + 3) + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [one_pow, harg, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
    have hfac : (6 * 4 ^ n : ℝ) ≤ ((2 * n + 3).factorial : ℝ) :=
      by exact_mod_cast six_mul_four_pow_le_factorial n
    have hp : (1 / 4 : ℝ) ^ n = ((4 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
    calc (1 : ℝ) / ((2 * n + 3).factorial : ℝ) ≤ 1 / (6 * (4 : ℝ) ^ n) :=
          one_div_le_one_div_of_le (by positivity) hfac
      _ = 1 / 6 * (1 / 4) ^ n := by rw [hp]; ring

/-- **Counterexample to printed Corollary 4.8 (`main.tex:491-498`)**: At $p = 1$, $u = 2$, $v = 3$,
$\eta = 1$, and $\delta = 1/16$, the printed inequality holds while
$\mathcal{F}(1, 2, 3) \notin \mathcal{R}(1, 1/16)$ (witnessed at $z = -1/2 \in \mathbb{E}$). -/
theorem counterexample_corollary_4_8_printed :
    let p : ℝ := 1
    let u : ℝ := 2
    let v : ℝ := 3
    let η : ℝ := 1
    let δ : ℂ := 1 / 16
    (1 / (u ^ 2 * Real.mittagLeffler u v p)) *
      (((η * (3 - 2 * v) + u * (η + 1)) / u ^ 2) *
          (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        ((η * (1 - v) ^ 2) / u ^ 2 + ((η + 1) * (1 - v)) / u + 1) *
          (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) ≤ ‖δ‖ ∧
    ¬ IsClassREta η δ (mlPoissonSeriesF p u v) := by
  dsimp only
  obtain ⟨hml_lo, hml_hi⟩ := ml_two_three_one_bounds
  obtain ⟨hml22_pos, hml22_le⟩ := ml_two_two_one_sub_one_bounds
  have hδ_norm : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by
    rw [one_div, norm_inv]
    norm_num
  refine ⟨?_, fun hR ↦ ?_⟩
  · have hlhs : (1 / ((2 : ℝ) ^ 2 * Real.mittagLeffler 2 3 1)) *
        (((1 * (3 - 2 * 3) + 2 * (1 + 1)) / (2 : ℝ) ^ 2) *
            (Real.mittagLeffler 2 (3 - 1) 1 - (Real.Gamma (3 - 1))⁻¹) +
          ((1 * (1 - 3) ^ 2) / (2 : ℝ) ^ 2 + ((1 + 1) * (1 - 3)) / 2 + 1) *
            (Real.mittagLeffler 2 3 1 - (Real.Gamma 3)⁻¹)) =
        (Real.mittagLeffler 2 2 1 - (Real.Gamma 2)⁻¹) / (16 * Real.mittagLeffler 2 3 1) := by
      norm_num; ring
    rw [hlhs, hδ_norm, div_le_iff₀ (by linarith)]
    linarith
  · obtain ⟨-, -, -, -, hre⟩ := isClassREta_def.mp hR
    have hz : ((-1 / 2 : ℝ) : ℂ) ∈ puncturedUnitDisc := by
      rw [mem_puncturedUnitDisc_iff, Complex.norm_real, Real.norm_eq_abs]; norm_num
    have hpos := hre _ hz
    simp only [Complex.ofReal_one, one_mul] at hpos
    have hsub : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ ((-mlPoissonCoeff 1 2 3 (n + 2) : ℝ) : ℂ) * z ^ (n + 2))
          (z - mlPoissonSeriesF 1 2 3 z) := fun z _ ↦ by
      have h := (hasSum_mlPoissonSeriesF_sub zero_le_one
        (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3) z).neg
      have hsum_eq : -(mlPoissonSeriesF 1 2 3 z - z) = z - mlPoissonSeriesF 1 2 3 z := by ring
      rw [hsum_eq] at h
      exact h.congr_fun fun n ↦ by push_cast; ring
    obtain ⟨-, hdf, hddf⟩ := hasSum_sub_one_mul_of_hasSum_sub
      (c := fun m : ℕ ↦ ((-mlPoissonCoeff 1 2 3 m : ℝ) : ℂ)) hsub
    have hzb : ((-1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
      (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).1
    have hcomb := (hdf _ hzb).neg.add ((hddf _ hzb).neg.mul_left ((-1 / 2 : ℝ) : ℂ))
    have hd_r : HasSum (fun n : ℕ ↦
        ((n + 2 : ℕ) ^ 2 : ℝ) * mlPoissonCoeff 1 2 3 (n + 2) * (-1 / 2 : ℝ) ^ (n + 1))
        ((deriv (mlPoissonSeriesF 1 2 3) ((-1 / 2 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) *
          deriv (deriv (mlPoissonSeriesF 1 2 3)) ((-1 / 2 : ℝ) : ℂ) - 1).re) := by
      have h1 := Complex.reCLM.hasSum hcomb
      have hre_eq : Complex.reCLM (-(1 - deriv (mlPoissonSeriesF 1 2 3) ((-1 / 2 : ℝ) : ℂ)) +
          ((-1 / 2 : ℝ) : ℂ) * - -deriv (deriv (mlPoissonSeriesF 1 2 3)) ((-1 / 2 : ℝ) : ℂ)) =
          (deriv (mlPoissonSeriesF 1 2 3) ((-1 / 2 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) *
            deriv (deriv (mlPoissonSeriesF 1 2 3)) ((-1 / 2 : ℝ) : ℂ) - 1).re := by
        change (-(1 - deriv (mlPoissonSeriesF 1 2 3) ((-1 / 2 : ℝ) : ℂ)) +
          ((-1 / 2 : ℝ) : ℂ) * - -deriv (deriv (mlPoissonSeriesF 1 2 3)) ((-1 / 2 : ℝ) : ℂ)).re = _
        congr 1
        ring
      rw [hre_eq] at h1
      refine h1.congr_fun fun n ↦ ?_
      have hterm : (-( ((n + 2 : ℕ) : ℂ) * ((-mlPoissonCoeff 1 2 3 (n + 2) : ℝ) : ℂ) *
            ((-1 / 2 : ℝ) : ℂ) ^ (n + 1)) +
          ((-1 / 2 : ℝ) : ℂ) * -( ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
            ((-mlPoissonCoeff 1 2 3 (n + 2) : ℝ) : ℂ) * ((-1 / 2 : ℝ) : ℂ) ^ n)) =
          (( -(((n + 2 : ℕ) : ℝ) * (-mlPoissonCoeff 1 2 3 (n + 2)) * (-1 / 2 : ℝ) ^ (n + 1)) +
            (-1 / 2 : ℝ) * -(((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
              (-mlPoissonCoeff 1 2 3 (n + 2)) * (-1 / 2 : ℝ) ^ n) : ℝ) : ℂ) := by
        push_cast; rfl
      change _ = (-( ((n + 2 : ℕ) : ℂ) * ((-mlPoissonCoeff 1 2 3 (n + 2) : ℝ) : ℂ) *
            ((-1 / 2 : ℝ) : ℂ) ^ (n + 1)) +
          ((-1 / 2 : ℝ) : ℂ) * -( ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
            ((-mlPoissonCoeff 1 2 3 (n + 2) : ℝ) : ℂ) * ((-1 / 2 : ℝ) : ℂ) ^ n)).re
      rw [hterm, Complex.ofReal_re, pow_succ']
      push_cast
      ring
    have hsplit := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦
      ((n + 2 : ℕ) ^ 2 : ℝ) * mlPoissonCoeff 1 2 3 (n + 2) * (-1 / 2 : ℝ) ^ (n + 1))).mpr hd_r
    have htail_le : (∑' k : ℕ, ((k + 3 : ℕ) ^ 2 : ℝ) * mlPoissonCoeff 1 2 3 (k + 3) *
        (-1 / 2 : ℝ) ^ (k + 2)) ≤ (1 / 240) / Real.mittagLeffler 2 3 1 := by
      have hgeom : HasSum (fun k : ℕ ↦ ((1 / 320 : ℝ) / Real.mittagLeffler 2 3 1) *
          (1 / 4 : ℝ) ^ k) ((1 / 240) / Real.mittagLeffler 2 3 1) := by
        have h :=
          (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
            ((1 / 320 : ℝ) / Real.mittagLeffler 2 3 1)
        convert h using 1
        ring
      rw [← hgeom.tsum_eq]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) hsplit.summable hgeom.summable
      have hc_eq : mlPoissonCoeff 1 2 3 (k + 3) =
          1 / (Real.mittagLeffler 2 3 1 * ((2 * k + 6).factorial : ℝ)) := by
        have : k + 3 = (k + 1) + 2 := by omega
        rw [this, mlPoissonCoeff_add_two, mlPoissonPMF_def]
        have harg : 2 * (((k + 1) + 1 : ℕ) : ℝ) + 3 = (((2 * k + 6) + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [one_pow, harg, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
      rw [hc_eq]
      have hbound1 : ((k + 3 : ℕ) ^ 2 : ℝ) * (1 / (Real.mittagLeffler 2 3 1 *
          ((2 * k + 6).factorial : ℝ))) * (-1 / 2 : ℝ) ^ (k + 2) ≤
          ((k + 3 : ℕ) ^ 2 : ℝ) * (1 / (Real.mittagLeffler 2 3 1 *
          ((2 * k + 6).factorial : ℝ))) * (1 / 2 : ℝ) ^ (k + 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (-1 / 2 : ℝ) ^ (k + 2) ≤ |(-1 / 2 : ℝ) ^ (k + 2)| := le_abs_self _
          _ = |(-1 / 2 : ℝ)| ^ (k + 2) := abs_pow _ _
          _ = (1 / 2 : ℝ) ^ (k + 2) := by norm_num
      refine hbound1.trans ?_
      have hfac_step : (720 * 4 ^ k : ℝ) ≤ ((2 * k + 6).factorial : ℝ) :=
        by exact_mod_cast seven_twenty_mul_four_pow_le_factorial k
      have hk_le : ((k + 3 : ℕ) ^ 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) ≤ 9 / 4 := by
        have h2 : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by ring
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        calc ((k + 3 : ℕ) ^ 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 2)
            = ((k + 3 : ℕ) ^ 2 : ℝ) / (2 : ℝ) ^ (k + 2) := by rw [one_div, inv_pow, div_eq_mul_inv]
          _ ≤ (9 * (2 : ℝ) ^ k) / (4 * (2 : ℝ) ^ k) := by
              rw [h2]; exact div_le_div_of_nonneg_right (sq_add_three_le_nine_mul_two_pow k)
                (by positivity)
          _ = 9 / 4 := by field_simp [h2k]
      calc ((k + 3 : ℕ) ^ 2 : ℝ) * (1 / (Real.mittagLeffler 2 3 1 *
            ((2 * k + 6).factorial : ℝ))) * (1 / 2 : ℝ) ^ (k + 2)
          = (((k + 3 : ℕ) ^ 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 2)) /
              (Real.mittagLeffler 2 3 1 * ((2 * k + 6).factorial : ℝ)) := by ring
        _ ≤ (9 / 4) / (Real.mittagLeffler 2 3 1 * (720 * 4 ^ k)) := by gcongr
        _ = ((1 / 320 : ℝ) / Real.mittagLeffler 2 3 1) * (1 / 4 : ℝ) ^ k := by
            have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
            have : (1 / 4 : ℝ) ^ k = (4 ^ k : ℝ)⁻¹ := by rw [one_div, inv_pow]
            rw [this]
            field_simp [h4, (by linarith : Real.mittagLeffler 2 3 1 ≠ 0)]
            norm_num
    have h0_term : ((0 + 2 : ℕ) ^ 2 : ℝ) * mlPoissonCoeff 1 2 3 (0 + 2) * (-1 / 2 : ℝ) ^ (0 + 1) =
        -(1 / 12) / Real.mittagLeffler 2 3 1 := by
      rw [mlPoissonCoeff_add_two, mlPoissonPMF_def]
      have hG4 : Real.Gamma (2 * ((0 + 1 : ℕ) : ℝ) + 3) = 24 := by
        have : 2 * ((0 + 1 : ℕ) : ℝ) + 3 = ((4 + 1 : ℕ) : ℝ) := by norm_num
        rw [this, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]; norm_num
      rw [hG4]; norm_num; ring
    have hsum_val : (deriv (mlPoissonSeriesF 1 2 3) ((-1 / 2 : ℝ) : ℂ) +
        ((-1 / 2 : ℝ) : ℂ) * deriv (deriv (mlPoissonSeriesF 1 2 3)) ((-1 / 2 : ℝ) : ℂ) - 1).re =
        (∑' k : ℕ, ((k + 3 : ℕ) ^ 2 : ℝ) * mlPoissonCoeff 1 2 3 (k + 3) * (-1 / 2 : ℝ) ^ (k + 2)) +
          (-(1 / 12) / Real.mittagLeffler 2 3 1) := by
      rw [Finset.sum_range_one] at hsplit
      linarith [hsplit.tsum_eq]
    have hinv : ((1 / 16 : ℂ))⁻¹ = 16 := by norm_num
    rw [hinv, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hpos
    have hgt : (1 / 16 : ℝ) < (1 / 12 - 1 / 240) / Real.mittagLeffler 2 3 1 := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have hdiff : (deriv (mlPoissonSeriesF 1 2 3) ((-1 / 2 : ℝ) : ℂ) +
        ((-1 / 2 : ℝ) : ℂ) * deriv (deriv (mlPoissonSeriesF 1 2 3)) ((-1 / 2 : ℝ) : ℂ) - 1).re ≤
        -((1 / 12 - 1 / 240) / Real.mittagLeffler 2 3 1) := by
      rw [hsum_val]
      have hsub_eq : (1 / 240) / Real.mittagLeffler 2 3 1 + -(1 / 12) / Real.mittagLeffler 2 3 1 =
          -((1 / 12 - 1 / 240) / Real.mittagLeffler 2 3 1) := by ring
      linarith [htail_le, hsub_eq]
    linarith

/-! ### Non-Vacuity Witnesses on Concrete Mittag-Leffler Poisson Series -/

private lemma ml_two_three_one_ratio_le :
    (Real.mittagLeffler 2 2 1 - (Real.Gamma 2)⁻¹) / (2 * Real.mittagLeffler 2 3 1) ≤ 8 / 39 := by
  obtain ⟨hml_lo, _⟩ := ml_two_three_one_bounds
  obtain ⟨_, hml22_le⟩ := ml_two_two_one_sub_one_bounds
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Non-vacuity witness for Theorems 2.1 and 2.2: $\mathcal{P}(1, 2, 3)$ lies in both
$\mathcal{S}(1, 0, 1)$ and $\mathcal{R}(1, 0, 1)$. -/
theorem exists_mlPoissonSeriesP_in_classes :
    IsClassS 1 0 1 (mlPoissonSeriesP 1 2 3) ∧ IsClassR 1 0 1 (mlPoissonSeriesP 1 2 3) := by
  have hrat := ml_two_three_one_ratio_le
  refine ⟨?_, ?_⟩
  · rw [theorem_2_1 one_ne_zero zero_lt_one le_rfl le_rfl zero_le_one le_rfl (by norm_num)
      (by norm_num)]
    have hlhs : (1 / ((2 : ℝ) ^ 2 * Real.mittagLeffler 2 3 1)) *
        (0 * (Real.mittagLeffler 2 (3 - 2) 1 - (Real.Gamma (3 - 2))⁻¹) +
          ((3 - 2 * 3) * 0 + 2 * (1 + 0 * 1 * ‖(1 : ℂ)‖)) *
            (Real.mittagLeffler 2 (3 - 1) 1 - (Real.Gamma (3 - 1))⁻¹) +
          (0 * (1 - 3) ^ 2 + 2 * (1 + 0 * 1 * ‖(1 : ℂ)‖) * (1 - 3) + 2 ^ 2 * 1 * ‖(1 : ℂ)‖) *
            (Real.mittagLeffler 2 3 1 - (Real.Gamma 3)⁻¹)) =
        (Real.mittagLeffler 2 2 1 - (Real.Gamma 2)⁻¹) / (2 * Real.mittagLeffler 2 3 1) := by
      norm_num; ring
    rw [hlhs, norm_one, mul_one]
    linarith
  · rw [theorem_2_2_repaired one_ne_zero zero_lt_one le_rfl le_rfl zero_le_one le_rfl (by norm_num)
      (by norm_num)]
    have hlhs : (1 / ((2 : ℝ) ^ 2 * Real.mittagLeffler 2 3 1)) *
        (0 * (Real.mittagLeffler 2 (3 - 2) 1 - (Real.Gamma (3 - 2))⁻¹) +
          (0 * (3 - 2 * 3) + 2 * (0 + 1)) *
            (Real.mittagLeffler 2 (3 - 1) 1 - (Real.Gamma (3 - 1))⁻¹) +
          (0 * (1 - 3) ^ 2 + 2 * (0 + 1) * (1 - 3) + 2 ^ 2) *
            (Real.mittagLeffler 2 3 1 - (Real.Gamma 3)⁻¹)) =
        (Real.mittagLeffler 2 2 1 - (Real.Gamma 2)⁻¹) / (2 * Real.mittagLeffler 2 3 1) := by
      norm_num; ring
    rw [hlhs, norm_one, mul_one]
    linarith

/-- Non-vacuity witness for Theorems 2.3, 2.4 and Corollaries 4.1, 4.4, 4.8:
$\mathcal{F}(1, 2, 3)$ is starlike (`Complex.IsStarlikeOfOrder 0`) and has bounded turning of order
$1$ (`IsBoundedTurningComplexOrder 1`). -/
theorem exists_mlPoissonSeriesF_in_classes :
    Complex.IsStarlikeOfOrder 0 (mlPoissonSeriesF 1 2 3) ∧
      IsBoundedTurningComplexOrder 1 (mlPoissonSeriesF 1 2 3) := by
  have hrat := ml_two_three_one_ratio_le
  have hcond : (1 / Real.mittagLeffler 2 3 1) *
      ((1 / (2 : ℝ)) * (Real.mittagLeffler 2 (3 - 1) 1 - (Real.Gamma (3 - 1))⁻¹) +
        ((1 - 3) / 2 + 1) * (Real.mittagLeffler 2 3 1 - (Real.Gamma 3)⁻¹)) ≤ 1 := by
    have hlhs : (1 / Real.mittagLeffler 2 3 1) *
        ((1 / (2 : ℝ)) * (Real.mittagLeffler 2 (3 - 1) 1 - (Real.Gamma (3 - 1))⁻¹) +
          ((1 - 3) / 2 + 1) * (Real.mittagLeffler 2 3 1 - (Real.Gamma 3)⁻¹)) =
        (Real.mittagLeffler 2 2 1 - (Real.Gamma 2)⁻¹) / (2 * Real.mittagLeffler 2 3 1) := by
      norm_num; ring
    rw [hlhs]
    linarith
  exact ⟨corollary_4_4 le_rfl (by norm_num) (by norm_num) hcond,
    corollary_4_8_repaired one_ne_zero le_rfl (by norm_num) (by norm_num)
      (by simpa only [norm_one] using hcond)⟩

/-- Non-vacuity witness for Theorems 3.1 and 3.2: $\mathcal{G}(1, 2, 3) \in \mathcal{R}(1, 0, 1)$
and $\mathcal{H}(1, 2, 3) \in \mathcal{R}(0, 1)$. -/
theorem exists_mlPoissonIntegrals_in_classes :
    IsClassR 1 0 1 (mlPoissonIntegralG 1 2 3) ∧
      IsClassREta 0 1 (mlPoissonIntegralH 1 2 3) := by
  have hml_pos : 0 < Real.mittagLeffler 2 3 1 :=
    Real.mittagLeffler_pos (by norm_num) (by norm_num) zero_le_one
  have hG3 : Real.Gamma 3 = 2 := by
    have : (3 : ℝ) = ((2 + 1 : ℕ) : ℝ) := by norm_num
    rw [this, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]; norm_num
  have hcond : (1 / ((2 : ℝ) * Real.mittagLeffler 2 3 1)) *
      (0 * (Real.mittagLeffler 2 (3 - 1) 1 - (Real.Gamma (3 - 1))⁻¹) +
        ((1 - 3) * 0 + 2) * (Real.mittagLeffler 2 3 1 - (Real.Gamma 3)⁻¹)) ≤ 1 := by
    rw [hG3]
    have hlhs : (1 / ((2 : ℝ) * Real.mittagLeffler 2 3 1)) *
        (0 * (Real.mittagLeffler 2 (3 - 1) 1 - (Real.Gamma (3 - 1))⁻¹) +
          ((1 - 3) * 0 + 2) * (Real.mittagLeffler 2 3 1 - (2 : ℝ)⁻¹)) =
        1 - 1 / (2 * Real.mittagLeffler 2 3 1) := by
      field_simp [hml_pos.ne']
      ring
    rw [hlhs]
    have : 0 < 1 / (2 * Real.mittagLeffler 2 3 1) := by positivity
    linarith
  refine ⟨?_, ?_⟩
  · rw [theorem_3_1 one_ne_zero zero_lt_one le_rfl le_rfl zero_le_one le_rfl (by norm_num)
      (by norm_num)]
    simpa only [norm_one, mul_one] using hcond
  · refine theorem_3_2 one_ne_zero le_rfl zero_le_one le_rfl (by norm_num) (by norm_num) ?_
    rw [norm_one]
    linarith [hcond]

end Papers.arxiv_2408_01466
