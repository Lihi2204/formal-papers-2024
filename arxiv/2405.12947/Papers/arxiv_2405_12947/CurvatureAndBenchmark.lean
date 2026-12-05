module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "The hanging chain problem
   with respect to a circle", arXiv:2405.12947 (v1), https://arxiv.org/abs/2405.12947. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12947.PolarClassification

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Curvature--Angle Characterizations and Classical Euclidean Catenary Benchmark

This module establishes the signed curvature--angle characterizations for circle catenaries and
their $\alpha$-power generalizations, together with the classical Euclidean catenary benchmark, in
standard Lean axioms:

1. **Curvature--Angle Characterizations**: equivalence of `IsPowerCatenaryODE`, `IsCatenaryODE`,
   `IsCircleCatenary`, and `IsPowerExtremal` with the signed curvature--angle law
   $\kappa = -\alpha \cos\varphi / (r - 1)$ (`isPowerCatenaryODE_iff_polarCurvature`,
   `isCatenaryODE_iff_polarCurvature`, `isCircleCatenary_iff_polarCurvature`,
   `isPowerExtremal_iff_polarCurvature`), together with a benchmark counterexample on $r(s) = 1/2$
   witnessing the missing minus sign in the source formula.
2. **Classical Euclidean Catenary Benchmark**: `classicalCatenary` ($y(x) = a \cosh((x - b) / a)$),
   its second-order differential identity $y y'' = 1 + y'^2$, and first-variation stationarity for
   `classicalCatenaryEnergy` (`hasDerivAt_classicalCatenaryEnergy`).

## Main declarations

- `Papers.arxiv_2405_12947.isPowerCatenaryODE_iff_polarCurvature`,
  `Papers.arxiv_2405_12947.isCatenaryODE_iff_polarCurvature`,
  `Papers.arxiv_2405_12947.isCircleCatenary_iff_polarCurvature`,
  `Papers.arxiv_2405_12947.isPowerExtremal_iff_polarCurvature`,
  `Papers.arxiv_2405_12947.polarCurvature_const_half_ne_pos_cos_div`
- `Papers.arxiv_2405_12947.classicalCatenary`,
  `Papers.arxiv_2405_12947.classicalCatenary_mul_deriv_deriv`,
  `Papers.arxiv_2405_12947.classicalCatenary_mul_deriv_deriv_ne_sqrt`,
  `Papers.arxiv_2405_12947.hasDerivAt_classicalCatenaryEnergy`

## Source correspondence

Corresponds to `arXiv:2405.12947v1` (Rafael López, *The hanging chain problem with respect to a
circle*):
- Section `\label{s1}` (`\eqref{e0}`): `classicalCatenary`,
  `classicalCatenary_mul_deriv_deriv`, `hasDerivAt_classicalCatenaryEnergy`.
- Section `\label{s2}` (`\label{pr21}`, `\eqref{an}`): `isCatenaryODE_iff_polarCurvature`,
  `isCircleCatenary_iff_polarCurvature`.
- Section `\label{s3}` (`\eqref{sol2}`): `isPowerCatenaryODE_iff_polarCurvature`,
  `isPowerExtremal_iff_polarCurvature`.

## Formalization Notes

1. **Signed curvature--angle sign in `arXiv:2405.12947v1`, Section 2 (`\label{pr21}`, `\eqref{an}`,
   `\eqref{k2}`, lines 127--149) and Section 3 (lines 348--352)**: Substituting the Euler--Lagrange
   equation $r(r - 1) r'' + r'^2(2 - 3r) + r^2(1 - 2r) = 0$ into
   $\kappa = (2 r'^2 + r^2 - r r'') / (r^2 + r'^2)^{3/2}$ yields
   $(r - 1)(2 r'^2 + r^2 - r r'') = -r(r^2 + r'^2)$, hence
   $\kappa = -r / ((r - 1)\sqrt{r^2 + r'^2})$ rather than $+r / ((r - 1)\sqrt{r^2 + r'^2})$
   (`\eqref{k2}`), and with the counterclockwise unit normal $N = J(\gamma' / \|\gamma'\|)$
   (`\eqref{nn}`) for which $\cos\varphi = \langle N, -\gamma\rangle / \|\gamma\| =
   r / \sqrt{r^2 + r'^2}$, the signed curvature satisfies $\kappa = -\cos\varphi / (r - 1)$ (and
   $\kappa = -\alpha\cos\varphi / (r - 1)$ in Section 3). On the constant benchmark solution
   $r(s) = 1/2$, $\kappa = 2$ whereas $\cos\varphi / (r - 1) = 1 / (-1/2) = -2$
   (`polarCurvature_const_half_ne_pos_cos_div`).
2. **Classical catenary ODE exponent in `arXiv:2405.12947v1`, Section 1 (line 58) and Section 2
   (line 151)**: In passing prose, the classical Euclidean catenary ODE is written with a square
   root as $y y'' = \sqrt{1 + y'^2}$; for $y(x) = a \cosh((x - b) / a)$ ($a > 0$), the exact
   identity is $y y'' = 1 + y'^2$ (`classicalCatenary_mul_deriv_deriv`), witnessed against the
   square-root expression by `classicalCatenary_mul_deriv_deriv_ne_sqrt`.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2405_12947

/-! ### 1. Curvature--Angle Characterizations -/

/-- Curvature--angle characterization of $\alpha$-power circle catenaries: on an open set $I$
where $r$ is $C^2$ with $r(s) > 0$ and $r(s) \ne 1$, `IsPowerCatenaryODE α I r` holds if and
only if $\kappa(s) = -\alpha \cos \varphi(s) / (r(s) - 1)$ for all $s \in I$, where $\varphi(s)$
is the angle between the unit normal $N(s)$ and $-\gamma(s)$. -/
theorem isPowerCatenaryODE_iff_polarCurvature {α : ℝ} {I : Set ℝ} (hI : IsOpen I)
    {r : ℝ → ℝ} (hr : ContDiffOn ℝ 2 r I) (hdom : ∀ s ∈ I, 0 < r s ∧ r s ≠ 1) :
    IsPowerCatenaryODE α I r ↔
      ∀ s ∈ I, polarCurvature r s = -α * Real.cos (polarNormalNegAngle r s) / (r s - 1) := by
  rw [isPowerCatenaryODE_iff, and_iff_right hr]
  refine forall₂_congr fun s hs ↦ ?_
  have hr0 := (hdom s hs).1
  have hr1 := (hdom s hs).2
  have hsub : r s - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hdr : DifferentiableAt ℝ r s :=
    (hr.contDiffAt (hI.mem_nhds hs)).differentiableAt two_ne_zero
  rw [polarCurvature_def, cos_polarNormalNegAngle hdr hr0]
  set D : ℝ := r s ^ 2 + deriv r s ^ 2
  have hD_pos : 0 < D := by dsimp [D]; positivity
  set S : ℝ := √D
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hD_pos
  have hS_sq : S ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hD_rpow : D ^ ((3 : ℝ) / 2) = D * S := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hD_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hD_rpow]
  change r s * (r s - 1) * deriv (deriv r) s =
      ((α + 2) * r s - 2) * deriv r s ^ 2 + ((α + 1) * r s - 1) * r s ^ 2 ↔
    (2 * deriv r s ^ 2 + r s ^ 2 - r s * deriv (deriv r) s) / (D * S) =
      -α * (r s / S) / (r s - 1)
  rw [div_eq_div_iff (mul_ne_zero hD_pos.ne' hS_pos.ne') hsub]
  field_simp [hS_pos.ne']
  dsimp [D]
  have hring :
      (r s - 1) * (2 * deriv r s ^ 2 + r s ^ 2 - r s * deriv (deriv r) s) +
        r s * α * (r s ^ 2 + deriv r s ^ 2) =
      -(r s * (r s - 1) * deriv (deriv r) s -
        (((α + 2) * r s - 2) * deriv r s ^ 2 + ((α + 1) * r s - 1) * r s ^ 2)) := by ring
  constructor <;> intro h <;> linarith

/-- Curvature--angle characterization of `IsCatenaryODE I r` ($\alpha = 1$). -/
theorem isCatenaryODE_iff_polarCurvature {I : Set ℝ} (hI : IsOpen I) {r : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r I) (hdom : ∀ s ∈ I, 0 < r s ∧ r s ≠ 1) :
    IsCatenaryODE I r ↔
      ∀ s ∈ I, polarCurvature r s = -Real.cos (polarNormalNegAngle r s) / (r s - 1) := by
  rw [← isPowerCatenaryODE_one_iff, isPowerCatenaryODE_iff_polarCurvature hI hr hdom]
  simp

/-- Curvature--angle characterization of nonparametric circle catenaries: on an open set $I$
where $r$ is $C^2$ and $r(s) > 0$, `IsCircleCatenary I r` holds if and only if $r(s) \ne 1$ and
$\kappa(s) = -\cos \varphi(s) / (r(s) - 1)$ for all $s \in I$. -/
theorem isCircleCatenary_iff_polarCurvature {I : Set ℝ} (hI : IsOpen I) {r : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r I) (hr0 : ∀ s ∈ I, 0 < r s) :
    IsCircleCatenary I r ↔
      ∀ s ∈ I, r s ≠ 1 ∧ polarCurvature r s = -Real.cos (polarNormalNegAngle r s) / (r s - 1) := by
  constructor
  · intro hCat
    have hr1 : ∀ s ∈ I, r s ≠ 1 := isCircleCatenary_ne_one hCat
    have hode := (isCircleCatenary_iff_isCatenaryODE hI hr0).mp hCat
    have hcurv := (isCatenaryODE_iff_polarCurvature hI hr
      fun s hs ↦ ⟨hr0 s hs, hr1 s hs⟩).mp hode
    exact fun s hs ↦ ⟨hr1 s hs, hcurv s hs⟩
  · intro hcurv
    have hode := (isCatenaryODE_iff_polarCurvature hI hr
      fun s hs ↦ ⟨hr0 s hs, (hcurv s hs).1⟩).mpr fun s hs ↦ (hcurv s hs).2
    exact (isCircleCatenary_iff_isCatenaryODE hI hr0).mpr hode

/-- Curvature--angle characterization of `IsPowerExtremal α I r`: on an open set $I$ where $r$
is $C^2$ with $r(s) > 0$ and $r(s) \ne 1$, `IsPowerExtremal α I r` holds if and only if
$\kappa(s) = -\alpha \cos \varphi(s) / (r(s) - 1)$ for all $s \in I$. -/
theorem isPowerExtremal_iff_polarCurvature {α : ℝ} {I : Set ℝ} (hI : IsOpen I) {r : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r I) (hdom : ∀ s ∈ I, 0 < r s ∧ r s ≠ 1) :
    IsPowerExtremal α I r ↔
      ∀ s ∈ I, polarCurvature r s = -α * Real.cos (polarNormalNegAngle r s) / (r s - 1) :=
  (isPowerExtremal_iff_isPowerCatenaryODE hI hdom).trans
    (isPowerCatenaryODE_iff_polarCurvature hI hr hdom)

/-- Benchmark sign check on the catenary circle $r(s) = 1/2$ at $s = 0$: the signed curvature is
$\kappa(0) = 2$, whereas $+\cos \varphi(0) / (r(0) - 1) = 1 / (1/2 - 1) = -2 \ne 2$, confirming
the minus sign in $\kappa = -\cos \varphi / (r - 1)$ under outward unit normal orientation. -/
theorem polarCurvature_const_half_ne_pos_cos_div :
    polarCurvature (fun _ ↦ (1 / 2 : ℝ)) 0 ≠
      Real.cos (polarNormalNegAngle (fun _ ↦ (1 / 2 : ℝ)) 0) / ((1 / 2 : ℝ) - 1) := by
  rw [polarCurvature_const_half 0,
    cos_polarNormalNegAngle (differentiableAt_const (1 / 2 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)]
  simp only [deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-! ### 2. Classical Euclidean Catenary Benchmark -/

/-- Classical Euclidean catenary curve $y(x) = a \cosh((x - b) / a)$. -/
noncomputable def classicalCatenary (a b x : ℝ) : ℝ :=
  a * Real.cosh ((x - b) / a)

/-- Unfolding identity for `classicalCatenary`. -/
theorem classicalCatenary_def (a b x : ℝ) :
    classicalCatenary a b x = a * Real.cosh ((x - b) / a) := by rfl

/-- Pointwise evaluation formula for `classicalCatenary`. -/
@[simp, grind =]
theorem classicalCatenary_apply (a b x : ℝ) :
    classicalCatenary a b x = a * Real.cosh ((x - b) / a) := by rfl

/-- First derivative of `classicalCatenary a b` at $x$ for $a \ne 0$:
$y'(x) = \sinh((x - b) / a)$. -/
theorem hasDerivAt_classicalCatenary {a b x : ℝ} (ha : a ≠ 0) :
    HasDerivAt (classicalCatenary a b) (Real.sinh ((x - b) / a)) x := by
  have hu : HasDerivAt (fun t : ℝ ↦ (t - b) / a) (1 / a) x :=
    ((hasDerivAt_id x).sub_const b).div_const a
  have hc := (Real.hasDerivAt_cosh ((x - b) / a)).comp x hu
  refine (hc.const_mul a).congr_deriv ?_
  field_simp [ha]

/-- Value of `deriv (classicalCatenary a b) x` for $a \ne 0$. -/
@[simp, grind =]
theorem deriv_classicalCatenary {a b x : ℝ} (ha : a ≠ 0) :
    deriv (classicalCatenary a b) x = Real.sinh ((x - b) / a) :=
  (hasDerivAt_classicalCatenary ha).deriv

/-- Second derivative of `classicalCatenary a b` at $x$ for $a \ne 0$:
$y''(x) = \cosh((x - b) / a) / a$. -/
theorem hasDerivAt_deriv_classicalCatenary {a b x : ℝ} (ha : a ≠ 0) :
    HasDerivAt (deriv (classicalCatenary a b)) (Real.cosh ((x - b) / a) / a) x := by
  have hu : HasDerivAt (fun t : ℝ ↦ (t - b) / a) (1 / a) x :=
    ((hasDerivAt_id x).sub_const b).div_const a
  have hs := (Real.hasDerivAt_sinh ((x - b) / a)).comp x hu
  have heq : deriv (classicalCatenary a b) = fun t ↦ Real.sinh ((t - b) / a) :=
    funext fun _ ↦ deriv_classicalCatenary ha
  rw [heq]
  refine hs.congr_deriv ?_
  ring

/-- Value of `deriv (deriv (classicalCatenary a b)) x` for $a \ne 0$. -/
@[simp, grind =]
theorem deriv_deriv_classicalCatenary {a b x : ℝ} (ha : a ≠ 0) :
    deriv (deriv (classicalCatenary a b)) x = Real.cosh ((x - b) / a) / a :=
  (hasDerivAt_deriv_classicalCatenary ha).deriv

/-- Exact classical catenary ODE $y(x) y''(x) = 1 + y'(x)^2$ satisfied by
`classicalCatenary a b` for $a \ne 0$. -/
theorem classicalCatenary_mul_deriv_deriv {a b x : ℝ} (ha : a ≠ 0) :
    classicalCatenary a b x * deriv (deriv (classicalCatenary a b)) x =
      1 + deriv (classicalCatenary a b) x ^ 2 := by
  rw [classicalCatenary_apply, deriv_deriv_classicalCatenary ha, deriv_classicalCatenary ha]
  have h1 : a * Real.cosh ((x - b) / a) * (Real.cosh ((x - b) / a) / a) =
      Real.cosh ((x - b) / a) ^ 2 := by
    field_simp [ha]
  rw [h1]
  linarith [Real.cosh_sq_sub_sinh_sq ((x - b) / a)]

/-- Away from the vertex ($x \ne b$), $y(x) y''(x) = \cosh^2((x - b)/a) \ne \cosh((x - b)/a) =
\sqrt{1 + y'(x)^2}$, witnessing the square-root exponent typo in Eq. (1) of López. -/
theorem classicalCatenary_mul_deriv_deriv_ne_sqrt {a b x : ℝ} (ha : a ≠ 0) (hxb : x ≠ b) :
    classicalCatenary a b x * deriv (deriv (classicalCatenary a b)) x ≠
      √(1 + deriv (classicalCatenary a b) x ^ 2) := by
  rw [classicalCatenary_mul_deriv_deriv ha, deriv_classicalCatenary ha]
  have hcs : 1 + Real.sinh ((x - b) / a) ^ 2 = Real.cosh ((x - b) / a) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq ((x - b) / a)]
  have hcosh_pos : 0 < Real.cosh ((x - b) / a) := Real.cosh_pos _
  rw [hcs, Real.sqrt_sq hcosh_pos.le]
  have hu_ne : (x - b) / a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hxb) ha
  have hsinh_ne : Real.sinh ((x - b) / a) ≠ 0 := Real.sinh_eq_zero.not.mpr hu_ne
  have hcosh_gt : 1 < Real.cosh ((x - b) / a) := by
    nlinarith [Real.cosh_sq_sub_sinh_sq ((x - b) / a), sq_pos_of_ne_zero hsinh_ne]
  nlinarith

private lemma hasDerivAt_integral_unit_ball {F F' : ℝ → ℝ → ℝ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (hF_cont : ContinuousOn F.uncurry (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.Icc s₁ s₂))
    (hF'_cont : ContinuousOn F'.uncurry (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.Icc s₁ s₂))
    (hdiff : ∀ ε ∈ Metric.ball (0 : ℝ) 1, ∀ x ∈ Set.Icc s₁ s₂,
      HasDerivAt (fun t ↦ F t x) (F' ε x) ε) :
    HasDerivAt (fun ε ↦ ∫ x in s₁..s₂, F ε x) (∫ x in s₁..s₂, F' 0 x) 0 := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.Icc s₁ s₂) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.bddAbove_image hF'_cont.norm
  have huIoc : Set.uIoc s₁ s₂ ⊆ Set.Icc s₁ s₂ := by
    rw [Set.uIoc_of_le hs]; exact Set.Ioc_subset_Icc_self
  have hball_sub : Metric.ball (0 : ℝ) 1 ⊆ Metric.closedBall (0 : ℝ) 1 :=
    Metric.ball_subset_closedBall
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun ε hε ↦ ?_)
    (?_)
    (?_)
    (Filter.Eventually.of_forall fun x hx ε hε ↦ ?_)
    (intervalIntegrable_const (c := max B 0))
    (Filter.Eventually.of_forall fun x hx ε hε ↦ ?_)).2
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    rw [Set.uIoc_of_le hs]
    exact hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx ↦ ⟨hball_sub hε, Set.Ioc_subset_Icc_self hx⟩
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hs]
    exact hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx ↦ ⟨Metric.mem_closedBall_self zero_le_one, hx⟩
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    rw [Set.uIoc_of_le hs]
    exact hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx ↦ ⟨Metric.mem_closedBall_self zero_le_one, Set.Ioc_subset_Icc_self hx⟩
  · have h1 : ‖F' ε x‖ ≤ B :=
      hB ⟨(ε, x), ⟨hball_sub hε, huIoc hx⟩, rfl⟩
    exact h1.trans (le_max_left B 0)
  · exact hdiff ε hε x (huIoc hx)

/-- First variation of `classicalCatenaryEnergy` along `classicalCatenary a b + ε • η` vanishes
at $\varepsilon = 0$ for every $a > 0$ and every $C^2$ endpoint-vanishing variation $\eta$. -/
theorem hasDerivAt_classicalCatenaryEnergy {a b s₁ s₂ : ℝ} (ha : 0 < a) (hs : s₁ ≤ s₂)
    {η : ℝ → ℝ} (hη_cd : ContDiff ℝ 2 η) (hη₁ : η s₁ = 0) (hη₂ : η s₂ = 0) :
    HasDerivAt
      (fun ε : ℝ ↦ classicalCatenaryEnergy s₁ s₂ (fun x ↦ classicalCatenary a b x + ε * η x))
      0 0 := by
  rcases eq_or_lt_of_le hs with rfl | _
  · simpa [classicalCatenaryEnergy_def] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  let y : ℝ → ℝ := classicalCatenary a b
  have hdy_eq : deriv y = fun x ↦ Real.sinh ((x - b) / a) :=
    funext fun _ ↦ deriv_classicalCatenary ha.ne'
  have hddy_eq : deriv (deriv y) = fun x ↦ Real.cosh ((x - b) / a) / a :=
    funext fun _ ↦ deriv_deriv_classicalCatenary ha.ne'
  have hy_cont : Continuous y := continuous_const.mul
    (Real.continuous_cosh.comp ((continuous_id.sub continuous_const).div_const a))
  have hdy_cont : Continuous (deriv y) := by
    rw [hdy_eq]; exact Real.continuous_sinh.comp ((continuous_id.sub continuous_const).div_const a)
  have hddy_cont : Continuous (deriv (deriv y)) := by
    rw [hddy_eq]
    exact (Real.continuous_cosh.comp ((continuous_id.sub continuous_const).div_const a)).div_const a
  have hη_cont : Continuous η := hη_cd.continuous
  have hdη_cont : Continuous (deriv η) := (contDiff_deriv_of_contDiff_two hη_cd).continuous
  let K : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ) 1 ×ˢ Set.Icc s₁ s₂
  let F : ℝ → ℝ → ℝ := fun ε x ↦ (y x + ε * η x) * √(1 + (deriv y x + ε * deriv η x) ^ 2)
  let F' : ℝ → ℝ → ℝ := fun ε x ↦
    η x * √(1 + (deriv y x + ε * deriv η x) ^ 2) +
      (y x + ε * η x) *
        ((deriv y x + ε * deriv η x) * deriv η x / √(1 + (deriv y x + ε * deriv η x) ^ 2))
  have hY_K : ContinuousOn (fun p : ℝ × ℝ ↦ y p.2 + p.1 * η p.2) K :=
    ((hy_cont.comp continuous_snd).add
      (continuous_fst.mul (hη_cont.comp continuous_snd))).continuousOn
  have hdY_K : ContinuousOn (fun p : ℝ × ℝ ↦ deriv y p.2 + p.1 * deriv η p.2) K :=
    ((hdy_cont.comp continuous_snd).add
      (continuous_fst.mul (hdη_cont.comp continuous_snd))).continuousOn
  have hS_K : ContinuousOn (fun p : ℝ × ℝ ↦ √(1 + (deriv y p.2 + p.1 * deriv η p.2) ^ 2)) K :=
    (continuousOn_const.add (hdY_K.pow 2)).sqrt
  have hS_ne_K : ∀ p ∈ K, √(1 + (deriv y p.2 + p.1 * deriv η p.2) ^ 2) ≠ 0 :=
    fun _ _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hF_cont : ContinuousOn F.uncurry K := hY_K.mul hS_K
  have hF'_cont : ContinuousOn F'.uncurry K :=
    ((hη_cont.comp continuous_snd).continuousOn.mul hS_K).add
      (hY_K.mul ((hdY_K.mul (hdη_cont.comp continuous_snd).continuousOn).div hS_K hS_ne_K))
  have hdiff : ∀ ε ∈ Metric.ball (0 : ℝ) 1, ∀ x ∈ Set.Icc s₁ s₂,
      HasDerivAt (fun t ↦ F t x) (F' ε x) ε := by
    intro ε _ x _
    have h1 : HasDerivAt (fun t : ℝ ↦ y x + t * η x) (η x) ε :=
      ((hasDerivAt_const ε (y x)).add ((hasDerivAt_id ε).mul_const (η x))).congr_deriv (by simp)
    have h2 : HasDerivAt (fun t : ℝ ↦ deriv y x + t * deriv η x) (deriv η x) ε :=
      ((hasDerivAt_const ε (deriv y x)).add
        ((hasDerivAt_id ε).mul_const (deriv η x))).congr_deriv (by simp)
    have hsq : HasDerivAt (fun t : ℝ ↦ 1 + (deriv y x + t * deriv η x) ^ 2)
        (2 * (deriv y x + ε * deriv η x) * deriv η x) ε := by
      simpa [sq] using ((h2.fun_mul h2).const_add 1).congr_deriv (by ring)
    have hD_pos : 0 < 1 + (deriv y x + ε * deriv η x) ^ 2 := by positivity
    have hsqrt : HasDerivAt (fun t : ℝ ↦ √(1 + (deriv y x + t * deriv η x) ^ 2))
        ((deriv y x + ε * deriv η x) * deriv η x / √(1 + (deriv y x + ε * deriv η x) ^ 2)) ε := by
      refine (hsq.sqrt hD_pos.ne').congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr hD_pos).ne']
    exact h1.fun_mul hsqrt
  have hint_deriv := hasDerivAt_integral_unit_ball hs hF_cont hF'_cont hdiff
  have hcongr_E :
      (fun ε : ℝ ↦ classicalCatenaryEnergy s₁ s₂ (fun x ↦ classicalCatenary a b x + ε * η x)) =
        fun ε : ℝ ↦ ∫ x in s₁..s₂, F ε x := by
    ext ε; rw [classicalCatenaryEnergy_def]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hys : DifferentiableAt ℝ y x := (hasDerivAt_classicalCatenary ha.ne').differentiableAt
    have hηs : DifferentiableAt ℝ η x := (hη_cd.differentiable two_ne_zero).differentiableAt
    have hd_x : deriv (fun t ↦ y t + ε * η t) x = deriv y x + ε * deriv η x :=
      (hys.hasDerivAt.add (hηs.hasDerivAt.const_mul ε)).deriv
    change (y x + ε * η x) * √(1 + deriv (fun t ↦ y t + ε * η t) x ^ 2) = F ε x
    rw [hd_x]
  change
    HasDerivAt
      (fun ε : ℝ ↦ classicalCatenaryEnergy s₁ s₂ (fun x ↦ classicalCatenary a b x + ε * η x))
      0 0
  rw [hcongr_E]
  let B : ℝ → ℝ := fun x ↦ y x * deriv y x / √(1 + deriv y x ^ 2)
  let B' : ℝ → ℝ := fun x ↦
    ((deriv y x ^ 2 + y x * deriv (deriv y) x) * √(1 + deriv y x ^ 2) -
      y x * deriv y x * (deriv y x * deriv (deriv y) x / √(1 + deriv y x ^ 2))) /
      √(1 + deriv y x ^ 2) ^ 2
  have hS_cont : Continuous (fun x ↦ √(1 + deriv y x ^ 2)) :=
    (continuous_const.add (hdy_cont.pow 2)).sqrt
  have hS_ne : ∀ x : ℝ, √(1 + deriv y x ^ 2) ≠ 0 :=
    fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hB_cont : Continuous B := (hy_cont.mul hdy_cont).div hS_cont hS_ne
  have hB'_cont : Continuous B' :=
    ((((hdy_cont.pow 2).add (hy_cont.mul hddy_cont)).mul hS_cont).sub
      ((hy_cont.mul hdy_cont).mul ((hdy_cont.mul hddy_cont).div hS_cont hS_ne))).div
      (hS_cont.pow 2) fun x ↦ pow_ne_zero 2 (hS_ne x)
  have hB_deriv : ∀ x : ℝ, HasDerivAt B (B' x) x := by
    intro x
    have hys : HasDerivAt y (deriv y x) x := by
      dsimp [y]; rw [deriv_classicalCatenary ha.ne']; exact hasDerivAt_classicalCatenary ha.ne'
    have hdys : HasDerivAt (deriv y) (deriv (deriv y) x) x := by
      dsimp [y]; rw [deriv_deriv_classicalCatenary ha.ne']
      exact hasDerivAt_deriv_classicalCatenary ha.ne'
    have hsq : HasDerivAt (fun t : ℝ ↦ 1 + deriv y t ^ 2)
        (2 * deriv y x * deriv (deriv y) x) x := by
      simpa [sq] using ((hdys.fun_mul hdys).const_add 1).congr_deriv (by ring)
    have hsqrt : HasDerivAt (fun t : ℝ ↦ √(1 + deriv y t ^ 2))
        (deriv y x * deriv (deriv y) x / √(1 + deriv y x ^ 2)) x := by
      refine (hsq.sqrt (by positivity)).congr_deriv ?_
      field_simp [hS_ne x]
    exact ((hys.fun_mul hdys).div hsqrt (hS_ne x)).congr_deriv (by dsimp [B']; ring)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := s₁) (b := s₂) (u := B) (v := η) (u' := B') (v' := deriv η)
    hB_cont.continuousOn hη_cont.continuousOn (fun x _ ↦ hB_deriv x)
    (fun x _ ↦ (hη_cd.differentiable two_ne_zero).differentiableAt.hasDerivAt)
    (hB'_cont.intervalIntegrable _ _) (hdη_cont.intervalIntegrable _ _)
  rw [hη₁, hη₂, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hEL_id : ∀ x : ℝ, √(1 + deriv y x ^ 2) - B' x = 0 := by
    intro x
    set D : ℝ := 1 + deriv y x ^ 2
    have hD_pos : 0 < D := by dsimp [D]; positivity
    set S : ℝ := √D
    have hS_sq : S ^ 2 = D := Real.sq_sqrt hD_pos.le
    have hode_x : y x * deriv (deriv y) x = D := classicalCatenary_mul_deriv_deriv ha.ne'
    dsimp only [B']
    change S - ((deriv y x ^ 2 + y x * deriv (deriv y) x) * S -
      y x * deriv y x * (deriv y x * deriv (deriv y) x / S)) / S ^ 2 = 0
    field_simp [(Real.sqrt_pos.mpr hD_pos).ne']
    rw [show S ^ 4 = (S ^ 2) ^ 2 by ring,
      show deriv y x ^ 2 * y x * deriv (deriv y) x =
        deriv y x ^ 2 * (y x * deriv (deriv y) x) by ring, hS_sq, hode_x]
    dsimp [D]; ring
  have hint_zero : (∫ x in s₁..s₂, F' 0 x) = 0 := by
    have hcongr1 : (∫ x in s₁..s₂, F' 0 x) =
        ∫ x in s₁..s₂, (√(1 + deriv y x ^ 2) * η x + B x * deriv η x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp [F', B]; simp only [zero_mul, add_zero]; ring
    have hint1 : IntervalIntegrable (fun x ↦ √(1 + deriv y x ^ 2) * η x)
        MeasureTheory.volume s₁ s₂ := (hS_cont.mul hη_cont).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x ↦ B x * deriv η x) MeasureTheory.volume s₁ s₂ :=
      (hB_cont.mul hdη_cont).intervalIntegrable _ _
    have hint3 : IntervalIntegrable (fun x ↦ B' x * η x) MeasureTheory.volume s₁ s₂ :=
      (hB'_cont.mul hη_cont).intervalIntegrable _ _
    rw [hcongr1, intervalIntegral.integral_add hint1 hint2, hibp, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub hint1 hint3]
    have hc : (∫ x in s₁..s₂, (√(1 + deriv y x ^ 2) * η x - B' x * η x)) =
        ∫ _ in s₁..s₂, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      calc
        √(1 + deriv y x ^ 2) * η x - B' x * η x =
            (√(1 + deriv y x ^ 2) - B' x) * η x := by ring
        _ = 0 := by rw [hEL_id x, zero_mul]
    simpa using hc
  rwa [hint_zero] at hint_deriv

end Papers.arxiv_2405_12947
