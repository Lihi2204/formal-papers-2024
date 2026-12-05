module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v1,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2408_15015.FDivergence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Smooth Dual-Tilt Calculus and Arctangent Total-Variation Approximation

Second-argument Fréchet differentiability and Bregman convexity of discrete $f$-divergences,
dual-tilt monotonicity and second-derivative positivity, and smooth $C^\infty$ arctangent
approximations to total variation (together with the `\label{lemma: LowboundTV}` normalization
counterexample and both sharp uniform bounds).

## Main declarations
* `IsConvexSubgradOn`, `isConvexSubgradOn_deriv`, `isConvexSubgradOn_fDivRightSlope_zero`,
  `isConvexSubgradOn_monotoneOn`, `fDivDualTiltWith`, `fDivDualTilt`, `fDivCoordSum`,
  `fDivCoordGradCLM`, `hasFDerivAt_fDivCoordSum`, `pmfFDivBregmanWith`, `pmfFDivBregman`,
  `pmfFDivBregmanWith_nonneg`, `pmfFDivBregman_nonneg`,
  `pmfFDivBregmanWith_nonneg_of_forall_ne_zero`, `pmfFDivBregman_nonneg_of_forall_ne_zero`,
  `coordSum_add_dualTiltWith_le_pmfFDivReal`, `coordSum_add_dualTilt_le_pmfFDivReal`,
  `pmfFDivBregmanWith_le_mul_l1_norm`, `antitoneOn_sub_mul_deriv_of_convexOn`,
  `monotoneOn_fDivDualTilt_right`, `fDivDualTilt_le_of_le_one`, `deriv_fDivDualTilt_right`,
  `deriv_fDivDualTilt_right_nonneg`.
* `arctanTVApproxGen`, `halfArctanTVApproxGen`, `contDiff_arctanTVApproxGen`,
  `contDiff_halfArctanTVApproxGen`, `convexOn_univ_arctanTVApproxGen`, `convexOn_arctanTVApproxGen`,
  `convexOn_univ_halfArctanTVApproxGen`, `convexOn_halfArctanTVApproxGen`,
  `fRecessionSlope_arctanTVApproxGen`, `fRecessionSlope_halfArctanTVApproxGen`,
  `abs_sub_one_sub_arctanTVApproxGen_bounds`, `arctanTVApproxGen_le_abs_sub_one`,
  `not_pmfFDivReal_arctanTVApproxGen_le_tv`, `pmfFDivReal_arctanTVApproxGen_eq_sum`,
  `pmfFDivReal_arctanTVApproxGen_le_two_mul_tv`,
  `two_mul_tv_sub_pmfFDivReal_arctanTVApproxGen_le`,
  `tendstoUniformly_pmfFDivReal_arctanTVApproxGen`, `pmfFDivReal_halfArctanTVApproxGen_le_fTV`,
  `tv_sub_pmfFDivReal_halfArctanTVApproxGen_le`,
  `tendstoUniformly_pmfFDivReal_halfArctanTVApproxGen`, `rdpf_halfArctanTVApproxGen_le_fTV`,
  `rdpfReal_halfArctanTVApproxGen_le_fTV`.

## Source correspondence (`main.tex`)
* `\label{lemma:DoubleMinimization}`, Appendices A, C, E, G (`lines 308, 899–902, 996–1008,
  1208–1212`): `IsConvexSubgradOn`, `fDivDualTiltWith`, `fDivDualTilt`, `hasFDerivAt_fDivCoordSum`,
  `pmfFDivBregmanWith_nonneg`, `pmfFDivBregman_nonneg`, `antitoneOn_sub_mul_deriv_of_convexOn`, and
  `deriv_fDivDualTilt_right`.
* `\label{lemma: LowboundTV}` and `\label{proof: LowboundTV}` (`lines 825–835, 1296–1311`):
  `arctanTVApproxGen`, `halfArctanTVApproxGen`, uniform approximation, dominance, and RDPF lower
  bounds.

## Formalization notes
* In `\label{lemma: LowboundTV}` (`main.tex` line 826), $f_n(x) = \frac{2}{\pi}(x-1)\arctan(n(x-1))$
  uses the unnormalized $\ell_1$ prefactor $\frac{2}{\pi}$ (matching Appendix L line 1297's
  $f(x) = |x-1|$), whereas Section II-B (`line 228`) defines $\mathrm{TV}(p \Vert q) =
  \frac{1}{2}\sum_x |p(x)-q(x)|$; consequently $D_{f_{10}}(p \Vert q) > \mathrm{TV}(p \Vert q)$
  on strictly positive Bernoulli laws (`not_pmfFDivReal_arctanTVApproxGen_le_tv`). Both sharp
  repairs ($D_{f_n} \le 2\,\mathrm{TV}$ with uniform rate $\frac{2}{n\pi}$ and
  $D_{f_n/2} \le \mathrm{TV}$ with uniform rate $\frac{1}{n\pi}$) are proved. -/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Second-Argument Dual-Tilt Calculus and Subgradient Bregman Nonnegativity -/

section DualTiltCalculus

/-- Predicate that `df : ℝ → ℝ` is a supporting subgradient selection of `f` on `s ⊆ ℝ`:
$f(x) + \partial f(x)(y - x) \le f(y)$ for all $x, y \in s$. -/
def IsConvexSubgradOn (f df : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, f x + df x * (y - x) ≤ f y

/-- Definitional unfolding of `IsConvexSubgradOn`. -/
theorem isConvexSubgradOn_def (f df : ℝ → ℝ) (s : Set ℝ) :
    IsConvexSubgradOn f df s = (∀ x ∈ s, ∀ y ∈ s, f x + df x * (y - x) ≤ f y) := by rfl

/-- When `f` is convex and differentiable on `(0, ∞)`, `deriv f` is a valid subgradient selection
on `(0, ∞)`. -/
theorem isConvexSubgradOn_deriv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) : IsConvexSubgradOn f (deriv f) (Set.Ioi 0) := by
  intro x hx y hy
  have hdx := hdiff.differentiableAt (Ioi_mem_nhds hx)
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hsl := hf.slope_le_deriv hy hx hlt hdx; rw [slope_def_field] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul; linarith
  · simp
  · have hsl := hf.deriv_le_slope hx hy hgt hdx; rw [slope_def_field] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul; linarith

/-- Every convex function `f` on `(0, ∞)` admits the right derivative `fDivRightSlope f 0` as a
supporting subgradient selection on `(0, ∞)` (without requiring differentiability). -/
theorem isConvexSubgradOn_fDivRightSlope_zero {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    IsConvexSubgradOn f (fDivRightSlope f 0) (Set.Ioi 0) := by
  intro x hx y hy
  have hx_int : x ∈ interior (Set.Ioi (0 : ℝ)) := by simpa using hx
  have hfdr : derivWithin f (Set.Ioi x) x = fDivRightSlope f 0 x := by
    rw [fDivRightSlope_def]; simp only [zero_mul, sub_zero]
  rw [← hfdr]
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hle : (f x - f y) / (x - y) ≤ derivWithin f (Set.Ioi x) x := by
      simpa [slope_def_field] using
        (hf.slope_le_leftDeriv_of_mem_interior hy hx_int hlt).trans
          (hf.leftDeriv_le_rightDeriv_of_mem_interior hx_int)
    have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul; linarith
  · simp
  · have hsl := hf.rightDeriv_le_slope_of_mem_interior hx_int hy hgt
    rw [slope_def_field] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul; linarith

/-- Any supporting subgradient selection on `s` is monotone on `s`. -/
theorem isConvexSubgradOn_monotoneOn {f df : ℝ → ℝ} {s : Set ℝ}
    (hdf : IsConvexSubgradOn f df s) : MonotoneOn df s := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt; · exact le_rfl
  have h1 := hdf x hx y hy
  have h2 := hdf y hy x hx
  have hprod : 0 ≤ (df y - df x) * (y - x) := by linarith
  have hnonneg : 0 ≤ df y - df x := by nlinarith [sub_pos.mpr hlt]
  linarith

/-- Subgradient-parameterized dual-tilt functional $g_{\partial f}(a, b) = f(a/b) - (a/b)\,df(a/b)$
(`main.tex` line 308). -/
def fDivDualTiltWith (f df : ℝ → ℝ) (a b : ℝ) : ℝ := f (a / b) - (a / b) * df (a / b)

/-- Definitional unfolding of `fDivDualTiltWith`. -/
theorem fDivDualTiltWith_def (f df : ℝ → ℝ) (a b : ℝ) :
    fDivDualTiltWith f df a b = f (a / b) - (a / b) * df (a / b) := by rfl

/-- Dual-tilt conjugate functional $g(a, b) = f(a/b) - (a/b) f'(a/b)$ (`main.tex` line 308),
which serves as the coordinate derivative $\partial_{u(y)} \sum_z u(z) f(p(z)/u(z))$. -/
def fDivDualTilt (f : ℝ → ℝ) (a b : ℝ) : ℝ := fDivDualTiltWith f (deriv f) a b

/-- Definitional unfolding of `fDivDualTilt`. -/
theorem fDivDualTilt_def (f : ℝ → ℝ) (a b : ℝ) :
    fDivDualTilt f a b = f (a / b) - (a / b) * deriv f (a / b) := by rfl

/-- `fDivDualTiltWith` with `deriv f` coincides with `fDivDualTilt`. -/
@[simp, grind =]
theorem fDivDualTiltWith_deriv (f : ℝ → ℝ) (a b : ℝ) :
    fDivDualTiltWith f (deriv f) a b = fDivDualTilt f a b := by rfl

/-- Perspective coordinate sum $\sum_{y \in X} u(y) f(p(y) / u(y))$ on $\mathbb{R}^X$. -/
def fDivCoordSum {X : Type*} [Fintype X] (f : ℝ → ℝ) (p u : X → ℝ) : ℝ :=
  ∑ y : X, u y * f (p y / u y)

/-- Definitional unfolding of `fDivCoordSum`. -/
theorem fDivCoordSum_def {X : Type*} [Fintype X] (f : ℝ → ℝ) (p u : X → ℝ) :
    fDivCoordSum f p u = ∑ y : X, u y * f (p y / u y) := by rfl

/-- Continuous linear gradient functional $h \mapsto \sum_y h(y)\, g(p(y), u(y))$ for
`fDivCoordSum f p` at `u : X → ℝ`. -/
def fDivCoordGradCLM {X : Type*} [Fintype X] (f : ℝ → ℝ) (p u : X → ℝ) : (X → ℝ) →L[ℝ] ℝ :=
  ∑ y : X, (fDivDualTilt f (p y) (u y)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) y

/-- Pointwise evaluation of `fDivCoordGradCLM`. -/
@[simp, grind =]
theorem fDivCoordGradCLM_apply {X : Type*} [Fintype X] (f : ℝ → ℝ) (p u h : X → ℝ) :
    fDivCoordGradCLM f p u h = ∑ y : X, h y * fDivDualTilt f (p y) (u y) := by
  simp [fDivCoordGradCLM, mul_comm]

private lemma hasDerivAt_persp_right {f : ℝ → ℝ} {a b : ℝ} (hb : b ≠ 0)
    (hf : DifferentiableAt ℝ f (a / b)) :
    HasDerivAt (fun t : ℝ ↦ t * f (a / t)) (fDivDualTilt f a b) b := by
  have hinv : HasDerivAt (fun t : ℝ ↦ a / t) (-a / b ^ 2) b := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hb).const_mul a
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (a / t)) (deriv f (a / b) * (-a / b ^ 2)) b :=
    hf.hasDerivAt.comp b hinv
  refine ((hasDerivAt_id b).mul hcomp).congr_deriv ?_
  dsimp only [id_eq]; rw [fDivDualTilt_def]; field_simp [hb]; ring

/-- **Fréchet differentiability of $u \mapsto \sum_y u(y) f(p(y)/u(y))$** on $(0, \infty)^X$. -/
theorem hasFDerivAt_fDivCoordSum {X : Type*} [Fintype X] {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioi 0)) {p u : X → ℝ} (hp : ∀ y, 0 < p y)
    (hu : ∀ y, 0 < u y) :
    HasFDerivAt (fDivCoordSum f p) (fDivCoordGradCLM f p u) u := by
  have hterm (y : X) : HasFDerivAt (fun v : X → ℝ ↦ v y * f (p y / v y))
      ((fDivDualTilt f (p y) (u y)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) y) u := by
    have hproj : HasFDerivAt (fun v : X → ℝ ↦ v y)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) y) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) y).hasFDerivAt
    have hdiff := hf.differentiableAt (Ioi_mem_nhds (div_pos (hp y) (hu y)))
    have hc := (hasDerivAt_persp_right (hu y).ne' hdiff).hasFDerivAt.comp u hproj
    rw [show (ContinuousLinearMap.toSpanSingleton ℝ (fDivDualTilt f (p y) (u y))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) y) =
        (fDivDualTilt f (p y) (u y)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) y from by
      ext v; simp [smul_eq_mul, mul_comm]] at hc
    exact hc
  have hsum := HasFDerivAt.sum fun y (_ : y ∈ (Finset.univ : Finset X)) ↦ hterm y
  exact (hsum.congr_fderiv (by ext v; simp [mul_comm])).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ by simp [fDivCoordSum_def])

private lemma persp_firstOrder_le_with {f df : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdf : IsConvexSubgradOn f df (Set.Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ c > 0, b * f (a / b) + (c - b) * fDivDualTiltWith f df a b ≤ c * f (a / c)) ∧
      ((b * f (a / b) - b * fDivDualTiltWith f df a b : ℝ) : EReal) ≤
        (a : EReal) * fRecessionSlope f := by
  have hab : a / b ∈ Set.Ioi (0 : ℝ) := div_pos ha hb
  have htan : ∀ t > 0, f (a / b) + df (a / b) * (t - a / b) ≤ f t := fun t ht ↦ hdf _ hab _ ht
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left (htan (a / c) (div_pos ha hc)) hc.le
    have hl : c * (f (a / b) + df (a / b) * (a / c - a / b)) =
        b * f (a / b) + (c - b) * fDivDualTiltWith f df a b := by
      rw [fDivDualTiltWith_def]; field_simp [hb.ne', hc.ne']; ring
    linarith
  · have hid : b * f (a / b) - b * fDivDualTiltWith f df a b = a * df (a / b) := by
      rw [fDivDualTiltWith_def]; field_simp [hb.ne']; ring
    rw [hid]; set k := f (a / b) - df (a / b) * (a / b)
    have htan_div : ∀ t > 0, df (a / b) + k / t ≤ f t / t := fun t ht ↦ by
      have hle := htan t ht
      have heq : (df (a / b) + k / t) * t = df (a / b) * t + k := by field_simp [ht.ne']
      rw [le_div_iff₀ ht, heq]; dsimp [k]; linarith
    have hslope_le : ((df (a / b) : ℝ) : EReal) ≤ fRecessionSlope f := by
      have hkt : Tendsto (fun t : ℝ ↦ ((df (a / b) + k / t : ℝ) : EReal)) atTop
          (𝓝 ((df (a / b) : ℝ) : EReal)) := by
        have h0 : Tendsto (fun t : ℝ ↦ df (a / b) + k / t) atTop
            (𝓝 (df (a / b) + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        rw [add_zero] at h0; exact EReal.tendsto_coe.mpr h0
      refine le_of_tendsto_of_tendsto hkt (tendsto_fRecessionSlope hf hf1) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact EReal.coe_le_coe_iff.mpr (htan_div t ht)
    rw [EReal.coe_mul]; exact mul_le_mul_of_nonneg_left hslope_le (EReal.coe_nonneg.mpr ha.le)

/-- Subgradient-parameterized **Bregman divergence of $q \mapsto D_{f,\mathbb{R}}(p_X \Vert q)$
around $v \in (0,\infty)^X$**. -/
def pmfFDivBregmanWith {X : Type*} [Fintype X] (f df : ℝ → ℝ) (p_X q : PMF X)
    (v : X → ℝ) : ℝ :=
  pmfFDivReal f p_X q - fDivCoordSum f (fun y ↦ (p_X y).toReal) v -
    ∑ y : X, ((q y).toReal - v y) * fDivDualTiltWith f df (p_X y).toReal (v y)

/-- Definitional unfolding of `pmfFDivBregmanWith`. -/
theorem pmfFDivBregmanWith_def {X : Type*} [Fintype X] (f df : ℝ → ℝ) (p_X q : PMF X)
    (v : X → ℝ) :
    pmfFDivBregmanWith f df p_X q v =
      pmfFDivReal f p_X q - fDivCoordSum f (fun y ↦ (p_X y).toReal) v -
        ∑ y : X, ((q y).toReal - v y) * fDivDualTiltWith f df (p_X y).toReal (v y) := by rfl

/-- **Bregman divergence of $q \mapsto D_{f,\mathbb{R}}(p_X \Vert q)$ around $v \in (0,\infty)^X$**:
$B_f(q \Vert v; p_X) = D_{f,\mathbb{R}}(p_X \Vert q) - \sum_y v(y) f(p_X(y)/v(y)) -
\sum_y (q(y) - v(y))\, g(p_X(y), v(y))$. -/
def pmfFDivBregman {X : Type*} [Fintype X] (f : ℝ → ℝ) (p_X q : PMF X) (v : X → ℝ) : ℝ :=
  pmfFDivBregmanWith f (deriv f) p_X q v

/-- Definitional unfolding of `pmfFDivBregman`. -/
theorem pmfFDivBregman_def {X : Type*} [Fintype X] (f : ℝ → ℝ) (p_X q : PMF X) (v : X → ℝ) :
    pmfFDivBregman f p_X q v = pmfFDivReal f p_X q - fDivCoordSum f (fun y ↦ (p_X y).toReal) v -
      ∑ y : X, ((q y).toReal - v y) * fDivDualTilt f (p_X y).toReal (v y) := by rfl

/-- `pmfFDivBregmanWith` with `deriv f` coincides with `pmfFDivBregman`. -/
@[simp, grind =]
theorem pmfFDivBregmanWith_deriv {X : Type*} [Fintype X] (f : ℝ → ℝ) (p_X q : PMF X)
    (v : X → ℝ) : pmfFDivBregmanWith f (deriv f) p_X q v = pmfFDivBregman f p_X q v := by rfl

/-- **Subgradient Bregman nonnegativity** (without differentiability): for any convex generator
`f` on `(0, ∞)` with `f 1 = 0` and supporting subgradient selection `df`,
`0 ≤ pmfFDivBregmanWith f df p_X q v` whenever `pmfFDiv f p_X q ≠ ⊤`, `∀ y, p_X y ≠ 0`, and
`∀ y, 0 < v y`. -/
theorem pmfFDivBregmanWith_nonneg {X : Type*} [Fintype X] {f df : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hdf : IsConvexSubgradOn f df (Set.Ioi 0))
    {p_X q : PMF X} (hp : ∀ y, p_X y ≠ 0) (hfin : pmfFDiv f p_X q ≠ ⊤)
    {v : X → ℝ} (hv : ∀ y, 0 < v y) : 0 ≤ pmfFDivBregmanWith f df p_X q v := by
  set a := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  have hp_pos : ∀ y, 0 < (p_X y).toReal := fun y ↦ ENNReal.toReal_pos (hp y) (p_X.apply_ne_top y)
  have hterm_ne_top (y : X) :
      @ite ℝ≥0∞ (q y = 0) (Classical.propDecidable _)
        (@ite ℝ≥0∞ (p_X y = 0) (Classical.propDecidable _) 0
          (p_X y * (fRecessionSlope f - (a : EReal)).toENNReal))
        (q y * fDivIntegrand f ((p_X y).toReal / (q y).toReal)) ≠ ⊤ := fun htop ↦
    hfin <| by rw [pmfFDiv_def, ENNReal.sum_eq_top]; exact ⟨y, Finset.mem_univ y, htop⟩
  have hterm_le (y : X) :
      v y * f ((p_X y).toReal / v y) +
          ((q y).toReal - v y) * fDivDualTiltWith f df (p_X y).toReal (v y) -
          a * ((p_X y).toReal - (q y).toReal) ≤
        (@ite ℝ≥0∞ (q y = 0) (Classical.propDecidable _)
          (@ite ℝ≥0∞ (p_X y = 0) (Classical.propDecidable _) 0
            (p_X y * (fRecessionSlope f - (a : EReal)).toENNReal))
          (q y * fDivIntegrand f ((p_X y).toReal / (q y).toReal))).toReal := by
    have hpersp := persp_firstOrder_le_with hf hf1 hdf (hp_pos y) (hv y)
    have htne := hterm_ne_top y
    by_cases hqy : q y = 0
    · rw [ite_eq_left hqy, ite_eq_right (hp y)] at htne ⊢
      have hrec_le : fRecessionSlope f ≠ ⊤ := fun htop ↦ htne <| by
        rw [htop, sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe, EReal.toENNReal_top,
          ENNReal.mul_top (hp y)]
      set r := (fRecessionSlope f).toReal
      have hrec_coe : fRecessionSlope f = (r : EReal) :=
        (EReal.coe_toReal hrec_le (fRecessionSlope_ne_bot hf hf1)).symm
      have har : a ≤ r := EReal.coe_le_coe_iff.mp (hrec_coe ▸ fDivSubgrad_le_fRecessionSlope hf hf1)
      have hrhs_real :
          (p_X y * (fRecessionSlope f - (a : EReal)).toENNReal).toReal =
            (p_X y).toReal * (r - a) := by
        rw [hrec_coe, ← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (sub_nonneg.mpr har)]
      rw [hrhs_real, hqy, ENNReal.toReal_zero, zero_sub, sub_zero]
      have h2 := hpersp.2; rw [hrec_coe, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h2; linarith
    · have hq_pos := ENNReal.toReal_pos hqy (q.apply_ne_top y)
      have hlin : (q y).toReal * (f ((p_X y).toReal / (q y).toReal) -
            a * ((p_X y).toReal / (q y).toReal - 1)) =
          (q y).toReal * f ((p_X y).toReal / (q y).toReal) -
            a * ((p_X y).toReal - (q y).toReal) := by field_simp [hq_pos.ne']
      have hmul : 0 ≤ f ((p_X y).toReal / (q y).toReal) -
            a * ((p_X y).toReal / (q y).toReal - 1) :=
        sub_nonneg.mpr (ha _ (div_pos (hp_pos y) hq_pos))
      rw [ite_eq_right hqy, fDivIntegrand_def, fDivShifted_of_pos f a (div_pos (hp_pos y) hq_pos),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hmul, hlin]
      linarith [hpersp.1 (q y).toReal hq_pos]
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun y _ ↦ hterm_le y
  have hsum_lhs :
      (∑ y : X, (v y * f ((p_X y).toReal / v y) +
          ((q y).toReal - v y) * fDivDualTiltWith f df (p_X y).toReal (v y) -
          a * ((p_X y).toReal - (q y).toReal))) =
        fDivCoordSum f (fun y ↦ (p_X y).toReal) v +
          ∑ y : X, ((q y).toReal - v y) * fDivDualTiltWith f df (p_X y).toReal (v y) := by
    have hdiff : ∑ y : X, (v y * f ((p_X y).toReal / v y) +
          ((q y).toReal - v y) * fDivDualTiltWith f df (p_X y).toReal (v y) -
          a * ((p_X y).toReal - (q y).toReal)) =
        ∑ y : X, (v y * f ((p_X y).toReal / v y) +
          ((q y).toReal - v y) * fDivDualTiltWith f df (p_X y).toReal (v y)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        p_X.sum_toReal_eq_one, q.sum_toReal_eq_one, sub_self, mul_zero, sub_zero]
    rw [hdiff, Finset.sum_add_distrib, fDivCoordSum_def]
  have hsum_rhs :
      (∑ y : X, (@ite ℝ≥0∞ (q y = 0) (Classical.propDecidable _)
          (@ite ℝ≥0∞ (p_X y = 0) (Classical.propDecidable _) 0
            (p_X y * (fRecessionSlope f - (a : EReal)).toENNReal))
          (q y * fDivIntegrand f ((p_X y).toReal / (q y).toReal))).toReal) =
        pmfFDivReal f p_X q := by
    rw [pmfFDivReal_def, pmfFDiv_def, ENNReal.toReal_sum fun y _ ↦ hterm_ne_top y]
  rw [hsum_lhs, hsum_rhs] at hsum_le; rw [pmfFDivBregmanWith_def]; linarith

/-- **First-order supporting hyperplane / Bregman nonnegativity** (Appendices C, E, F) on general
`q : PMF X` whenever `pmfFDiv f p_X q ≠ ⊤`, `∀ y, p_X y ≠ 0`, and `∀ y, 0 < v y`. -/
theorem pmfFDivBregman_nonneg {X : Type*} [Fintype X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    {p_X q : PMF X} (hp : ∀ y, p_X y ≠ 0) (hfin : pmfFDiv f p_X q ≠ ⊤)
    {v : X → ℝ} (hv : ∀ y, 0 < v y) : 0 ≤ pmfFDivBregman f p_X q v :=
  pmfFDivBregmanWith_nonneg hf hf1 (isConvexSubgradOn_deriv hf hdiff) hp hfin hv

/-- **Subgradient Bregman nonnegativity** for strictly positive `p_X, q : PMF X` and `v > 0`. -/
theorem pmfFDivBregmanWith_nonneg_of_forall_ne_zero {X : Type*} [Fintype X] {f df : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hdf : IsConvexSubgradOn f df (Set.Ioi 0))
    {p_X q : PMF X} (hp : ∀ y, p_X y ≠ 0) (hq : ∀ y, q y ≠ 0) {v : X → ℝ} (hv : ∀ y, 0 < v y) :
    0 ≤ pmfFDivBregmanWith f df p_X q v :=
  pmfFDivBregmanWith_nonneg hf hf1 hdf hp (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hq).1 hv

/-- **First-order supporting hyperplane inequality (Appendices C, E, F)** for strictly positive
`p_X, q : PMF X` and `v : X → ℝ` with `∀ y, 0 < v y`. -/
theorem pmfFDivBregman_nonneg_of_forall_ne_zero {X : Type*} [Fintype X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    {p_X q : PMF X} (hp : ∀ y, p_X y ≠ 0) (hq : ∀ y, q y ≠ 0) {v : X → ℝ} (hv : ∀ y, 0 < v y) :
    0 ≤ pmfFDivBregman f p_X q v :=
  pmfFDivBregman_nonneg hf hf1 hdiff hp (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hq).1 hv

/-- Supporting-tangent form of `pmfFDivBregmanWith_nonneg` for arbitrary convex subgradient `df`. -/
theorem coordSum_add_dualTiltWith_le_pmfFDivReal {X : Type*} [Fintype X] {f df : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hdf : IsConvexSubgradOn f df (Set.Ioi 0))
    {p_X q : PMF X} (hp : ∀ y, p_X y ≠ 0) (hfin : pmfFDiv f p_X q ≠ ⊤)
    {v : X → ℝ} (hv : ∀ y, 0 < v y) :
    fDivCoordSum f (fun y ↦ (p_X y).toReal) v +
        ∑ y : X, ((q y).toReal - v y) * fDivDualTiltWith f df (p_X y).toReal (v y) ≤
      pmfFDivReal f p_X q := by
  have hb := pmfFDivBregmanWith_nonneg hf hf1 hdf hp hfin hv
  rw [pmfFDivBregmanWith_def] at hb; linarith

/-- Supporting-tangent form of `pmfFDivBregman_nonneg`:
`fDivCoordSum f p_X v + ∑ y, (q(y) - v(y)) * fDivDualTilt f (p_X y) (v y) ≤ pmfFDivReal f p_X q`. -/
theorem coordSum_add_dualTilt_le_pmfFDivReal {X : Type*} [Fintype X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    {p_X q : PMF X} (hp : ∀ y, p_X y ≠ 0) (hfin : pmfFDiv f p_X q ≠ ⊤)
    {v : X → ℝ} (hv : ∀ y, 0 < v y) :
    fDivCoordSum f (fun y ↦ (p_X y).toReal) v +
        ∑ y : X, ((q y).toReal - v y) * fDivDualTilt f (p_X y).toReal (v y) ≤
      pmfFDivReal f p_X q :=
  coordSum_add_dualTiltWith_le_pmfFDivReal hf hf1 (isConvexSubgradOn_deriv hf hdiff) hp hfin hv

/-- **Lipschitz $\ell_1$ Bregman upper bound** for **arbitrary** (possibly non-differentiable)
convex `f` on `(0, ∞)` with supporting subgradient selection `df` on any compact positive box
`[c_lo, c_hi]`. -/
theorem pmfFDivBregmanWith_le_mul_l1_norm {X : Type*} [Fintype X] {f df : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hdf : IsConvexSubgradOn f df (Set.Ioi 0))
    {p_X : PMF X} (hp : ∀ y, p_X y ≠ 0) {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hc_le : c_lo ≤ c_hi) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : PMF X) (w : X → ℝ),
        (∀ y, c_lo ≤ (q y).toReal ∧ (q y).toReal ≤ c_hi) →
        (∀ y, c_lo ≤ w y ∧ w y ≤ c_hi) →
        pmfFDivBregmanWith f df p_X q w ≤ C * ∑ y : X, |(q y).toReal - w y| := by
  obtain ⟨x₀, _⟩ := p_X.support_nonempty
  have huniv_ne : (Finset.univ : Finset X).Nonempty := ⟨x₀, Finset.mem_univ x₀⟩
  let p_min : ℝ := Finset.univ.inf' huniv_ne (fun y ↦ (p_X y).toReal)
  have hp_min_pos : 0 < p_min := (Finset.lt_inf'_iff huniv_ne).mpr fun y _ ↦
    ENNReal.toReal_pos (hp y) (p_X.apply_ne_top y)
  have hp_le_one (y : X) : (p_X y).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (p_X.coe_le_one y)).trans_eq ENNReal.toReal_one
  let a_lo : ℝ := p_min / c_hi
  let a_hi : ℝ := 1 / c_lo
  have ha_lo_pos : 0 < a_lo := div_pos hp_min_pos (hc_lo.trans_le hc_le)
  have ha_le : a_lo ≤ a_hi := div_le_div₀ zero_le_one
    ((Finset.inf'_le _ (Finset.mem_univ x₀)).trans (hp_le_one x₀)) hc_lo hc_le
  have ha_hi_pos : 0 < a_hi := ha_lo_pos.trans_le ha_le
  have hdf_mono := isConvexSubgradOn_monotoneOn hdf
  let M : ℝ := (df a_hi - df a_lo) / c_lo
  have hM_nn : 0 ≤ M :=
    div_nonneg (sub_nonneg.mpr (hdf_mono ha_lo_pos ha_hi_pos ha_le)) hc_lo.le
  refine ⟨M, hM_nn, fun q w hq hw ↦ ?_⟩
  have hq_ne : ∀ y, q y ≠ 0 := fun y hy0 ↦ by
    have hle := (hq y).1; rw [hy0, ENNReal.toReal_zero] at hle; linarith
  rw [pmfFDivBregmanWith_def, (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hq_ne).2,
    fDivCoordSum_def, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hp_pos := ENNReal.toReal_pos (hp y) (p_X.apply_ne_top y)
  have hu_pos : 0 < (q y).toReal := hc_lo.trans_le (hq y).1
  have hv_pos : 0 < w y := hc_lo.trans_le (hw y).1
  have hp_min_le : p_min ≤ (p_X y).toReal := Finset.inf'_le _ (Finset.mem_univ y)
  have hpu_lo : a_lo ≤ (p_X y).toReal / (q y).toReal :=
    div_le_div₀ hp_pos.le hp_min_le hu_pos (hq y).2
  have hpu_hi : (p_X y).toReal / (q y).toReal ≤ a_hi :=
    div_le_div₀ zero_le_one (hp_le_one y) hc_lo (hq y).1
  have hpv_lo : a_lo ≤ (p_X y).toReal / w y :=
    div_le_div₀ hp_pos.le hp_min_le hv_pos (hw y).2
  have hpv_hi : (p_X y).toReal / w y ≤ a_hi :=
    div_le_div₀ zero_le_one (hp_le_one y) hc_lo (hw y).1
  have halg : (q y).toReal * f ((p_X y).toReal / (q y).toReal) -
        w y * f ((p_X y).toReal / w y) -
        ((q y).toReal - w y) * fDivDualTiltWith f df (p_X y).toReal (w y) =
      (q y).toReal * (f ((p_X y).toReal / (q y).toReal) - f ((p_X y).toReal / w y) -
        df ((p_X y).toReal / w y) * ((p_X y).toReal / (q y).toReal - (p_X y).toReal / w y)) := by
    rw [fDivDualTiltWith_def]; field_simp [hu_pos.ne', hv_pos.ne']; ring
  have hcvx_sub : f ((p_X y).toReal / (q y).toReal) - f ((p_X y).toReal / w y) -
        df ((p_X y).toReal / w y) * ((p_X y).toReal / (q y).toReal - (p_X y).toReal / w y) ≤
      (df ((p_X y).toReal / (q y).toReal) - df ((p_X y).toReal / w y)) *
        ((p_X y).toReal / (q y).toReal - (p_X y).toReal / w y) := by
    have h1 := hdf _ (div_pos hp_pos hu_pos) _ (div_pos hp_pos hv_pos)
    linarith
  have hdf_diff_le :
      |df ((p_X y).toReal / (q y).toReal) - df ((p_X y).toReal / w y)| ≤ df a_hi - df a_lo := by
    have h1 := hdf_mono ha_lo_pos (div_pos hp_pos hu_pos) hpu_lo
    have h2 := hdf_mono (div_pos hp_pos hu_pos) ha_hi_pos hpu_hi
    have h3 := hdf_mono ha_lo_pos (div_pos hp_pos hv_pos) hpv_lo
    have h4 := hdf_mono (div_pos hp_pos hv_pos) ha_hi_pos hpv_hi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hratio_eq : (q y).toReal * |(p_X y).toReal / (q y).toReal - (p_X y).toReal / w y| =
      ((p_X y).toReal / w y) * |(q y).toReal - w y| := by
    rw [show (p_X y).toReal / (q y).toReal - (p_X y).toReal / w y =
        (p_X y).toReal * (w y - (q y).toReal) / ((q y).toReal * w y) by
      field_simp [hu_pos.ne', hv_pos.ne'],
      abs_div, abs_mul, abs_of_pos hp_pos, abs_of_pos (mul_pos hu_pos hv_pos), abs_sub_comm]
    field_simp [hu_pos.ne', hv_pos.ne']
  rw [halg]
  calc (q y).toReal * (f ((p_X y).toReal / (q y).toReal) - f ((p_X y).toReal / w y) -
          df ((p_X y).toReal / w y) * ((p_X y).toReal / (q y).toReal - (p_X y).toReal / w y))
      ≤ (q y).toReal * ((df ((p_X y).toReal / (q y).toReal) - df ((p_X y).toReal / w y)) *
          ((p_X y).toReal / (q y).toReal - (p_X y).toReal / w y)) :=
        mul_le_mul_of_nonneg_left hcvx_sub hu_pos.le
    _ ≤ (q y).toReal * (|df ((p_X y).toReal / (q y).toReal) - df ((p_X y).toReal / w y)| *
          |(p_X y).toReal / (q y).toReal - (p_X y).toReal / w y|) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_mul _ _)) hu_pos.le
    _ = |df ((p_X y).toReal / (q y).toReal) - df ((p_X y).toReal / w y)| *
          ((q y).toReal * |(p_X y).toReal / (q y).toReal - (p_X y).toReal / w y|) := by ring
    _ = |df ((p_X y).toReal / (q y).toReal) - df ((p_X y).toReal / w y)| *
          (((p_X y).toReal / w y) * |(q y).toReal - w y|) := by rw [hratio_eq]
    _ ≤ (df a_hi - df a_lo) * ((1 / c_lo) * |(q y).toReal - w y|) := by
        refine mul_le_mul hdf_diff_le
          (mul_le_mul_of_nonneg_right (hpv_hi.trans_eq rfl) (abs_nonneg _))
          (mul_nonneg (div_pos hp_pos hv_pos).le (abs_nonneg _))
          (sub_nonneg.mpr (hdf_mono ha_lo_pos ha_hi_pos ha_le))
    _ = M * |(q y).toReal - w y| := by dsimp only [M]; ring

/-- **Antitonicity of the dual-tilt scalar function** $t \mapsto f(t) - t f'(t)$ on $(0, \infty)$
for any convex differentiable generator `f`. -/
theorem antitoneOn_sub_mul_deriv_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) :
    AntitoneOn (fun t : ℝ ↦ f t - t * deriv f t) (Set.Ioi 0) := by
  intro s hs t ht hst; rcases eq_or_lt_of_le hst with rfl | hlt; · exact le_rfl
  have hsl := hf.slope_le_deriv hs ht hlt (hdiff.differentiableAt (Ioi_mem_nhds ht))
  rw [slope_def_field] at hsl; have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hlt).le
  rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
  have hmono := hf.monotoneOn_deriv (fun x hx ↦ hdiff.differentiableAt (Ioi_mem_nhds hx)) hs ht hst
  have hsmul := mul_le_mul_of_nonneg_left hmono (le_of_lt hs); linarith

/-- **Monotonicity of `fDivDualTilt f a`** in the second argument on `(0, ∞)`. -/
theorem monotoneOn_fDivDualTilt_right {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) {a : ℝ} (ha : 0 < a) :
    MonotoneOn (fun b : ℝ ↦ fDivDualTilt f a b) (Set.Ioi 0) := fun _ hb₁ _ hb₂ hle ↦
  antitoneOn_sub_mul_deriv_of_convexOn hf hdiff (div_pos ha hb₂) (div_pos ha hb₁)
    (div_le_div_of_nonneg_left ha.le hb₁ hle)

/-- **Uniform upper bound on `fDivDualTilt f a b` for `0 < b ≤ 1`**:
`fDivDualTilt f a b ≤ fDivDualTilt f a 1`. -/
theorem fDivDualTilt_le_of_le_one {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    fDivDualTilt f a b ≤ fDivDualTilt f a 1 :=
  monotoneOn_fDivDualTilt_right hf hdiff ha hb0 zero_lt_one hb1

/-- **Second-derivative identity** (Appendix G `line 1210`): for $f \in C^2(0, \infty)$ and
$a, u > 0$, $\frac{d}{du} g(a, u) = \frac{a^2}{u^3} f''(a / u)$. -/
theorem deriv_fDivDualTilt_right {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ioi 0))
    {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (fun b : ℝ ↦ fDivDualTilt f a b) ((a ^ 2 / u ^ 3) * deriv (deriv f) (a / u)) u := by
  have hau : a / u ∈ Set.Ioi (0 : ℝ) := div_pos ha hu
  have hd_cont : ContDiffOn ℝ 1 (deriv f) (Set.Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hf_diff : DifferentiableAt ℝ f (a / u) :=
    (hf.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hau)
  have hd_diff : DifferentiableAt ℝ (deriv f) (a / u) :=
    (hd_cont.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hau)
  have hinv : HasDerivAt (fun b : ℝ ↦ a / b) (-a / u ^ 2) u := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hu.ne').const_mul a
  have h1 : HasDerivAt (fun b : ℝ ↦ f (a / b)) (deriv f (a / u) * (-a / u ^ 2)) u :=
    hf_diff.hasDerivAt.comp u hinv
  have h2 : HasDerivAt (fun b : ℝ ↦ deriv f (a / b)) (deriv (deriv f) (a / u) * (-a / u ^ 2)) u :=
    hd_diff.hasDerivAt.comp u hinv
  refine (h1.sub (hinv.mul h2)).congr_deriv ?_; field_simp [hu.ne']; ring

/-- **Nonnegativity of the second derivative $\partial^2_{u(y)} D_f(p_X \Vert u) \ge 0$**
(Appendix G) for $C^2$ convex generators $f$ on $(0, \infty)$. -/
theorem deriv_fDivDualTilt_right_nonneg {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    0 ≤ deriv (fun b : ℝ ↦ fDivDualTilt f a b) u := by
  rw [(deriv_fDivDualTilt_right hf_c2 ha hu).deriv]
  have hf_diff : DifferentiableOn ℝ f (Set.Ioi 0) := hf_c2.differentiableOn (by norm_num)
  have hmono := hf_cvx.monotoneOn_deriv fun x hx ↦ hf_diff.differentiableAt (Ioi_mem_nhds hx)
  have hd2_nn : 0 ≤ deriv (deriv f) (a / u) :=
    (hmono.mono interior_subset).derivWithin_nonneg.trans_eq (by
      rw [interior_Ioi, derivWithin_of_isOpen isOpen_Ioi (div_pos ha hu)])
  exact mul_nonneg (div_nonneg (sq_nonneg a) (pow_nonneg hu.le 3)) hd2_nn

end DualTiltCalculus

/-! ### 2. Smooth Arctangent Approximation of Total Variation and Normalization Note -/

section ArctangentTVApprox

/-- Smooth arctangent surrogate generator $f_n(x) = \frac{2}{\pi}(x - 1)\arctan(n(x - 1))$ from
`\label{lemma: LowboundTV}` (`main.tex` line 826). -/
def arctanTVApproxGen (n : ℕ) (x : ℝ) : ℝ :=
  (2 / Real.pi) * (x - 1) * Real.arctan ((n : ℝ) * (x - 1))

/-- Definitional unfolding of `arctanTVApproxGen`. -/
theorem arctanTVApproxGen_def (n : ℕ) (x : ℝ) :
    arctanTVApproxGen n x = (2 / Real.pi) * (x - 1) * Real.arctan ((n : ℝ) * (x - 1)) := by rfl

/-- Normalization `arctanTVApproxGen n 1 = 0`. -/
@[simp, grind =]
theorem arctanTVApproxGen_one (n : ℕ) : arctanTVApproxGen n 1 = 0 := by
  rw [arctanTVApproxGen_def]; simp

/-- Half-normalized smooth arctangent generator $\frac{1}{2} f_n(x)$ matching Section II-B's
$\mathrm{TV}(p \Vert q) = \frac{1}{2}\sum_x |p(x)-q(x)|$ (`fTV`). -/
def halfArctanTVApproxGen (n : ℕ) (x : ℝ) : ℝ := arctanTVApproxGen n x / 2

/-- Definitional unfolding of `halfArctanTVApproxGen`. -/
theorem halfArctanTVApproxGen_def (n : ℕ) (x : ℝ) :
    halfArctanTVApproxGen n x = arctanTVApproxGen n x / 2 := by rfl

/-- Normalization `halfArctanTVApproxGen n 1 = 0`. -/
@[simp, grind =]
theorem halfArctanTVApproxGen_one (n : ℕ) : halfArctanTVApproxGen n 1 = 0 := by
  rw [halfArctanTVApproxGen_def, arctanTVApproxGen_one, zero_div]

/-- Smoothness (`C^∞`) of `arctanTVApproxGen n` on `ℝ`. -/
theorem contDiff_arctanTVApproxGen (n : ℕ) : ContDiff ℝ ⊤ (arctanTVApproxGen n) := by
  rw [show arctanTVApproxGen n = fun x : ℝ ↦
      (2 / Real.pi) * (x - 1) * Real.arctan ((n : ℝ) * (x - 1)) from
    funext (arctanTVApproxGen_def n)]
  exact ((contDiff_const.mul (contDiff_id.sub contDiff_const)).mul
    (Real.contDiff_arctan.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

/-- Smoothness (`C^∞`) of `halfArctanTVApproxGen n` on `ℝ`. -/
theorem contDiff_halfArctanTVApproxGen (n : ℕ) : ContDiff ℝ ⊤ (halfArctanTVApproxGen n) :=
  (contDiff_arctanTVApproxGen n).div_const 2

private lemma deriv_arctanTVApproxGen (n : ℕ) :
    deriv (arctanTVApproxGen n) = fun x : ℝ ↦
      (2 / Real.pi) * (Real.arctan ((n : ℝ) * (x - 1)) +
        ((n : ℝ) * (x - 1)) / (1 + ((n : ℝ) * (x - 1)) ^ 2)) := by
  ext x
  have h1 : HasDerivAt (fun t : ℝ ↦ (2 / Real.pi) * (t - 1)) (2 / Real.pi) x := by
    simpa using ((hasDerivAt_id x).sub_const 1).const_mul (2 / Real.pi)
  have hlin : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * (t - 1)) (n : ℝ) x := by
    simpa using ((hasDerivAt_id x).sub_const 1).const_mul (n : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.arctan ((n : ℝ) * (t - 1)))
      ((1 / (1 + ((n : ℝ) * (x - 1)) ^ 2)) * (n : ℝ)) x := by simpa [mul_comm] using hlin.arctan
  rw [show arctanTVApproxGen n = (fun t : ℝ ↦ (2 / Real.pi) * (t - 1)) *
      (fun t : ℝ ↦ Real.arctan ((n : ℝ) * (t - 1))) from funext (arctanTVApproxGen_def n),
    (h1.mul h2).deriv]; ring

/-- Global convexity of `arctanTVApproxGen n` on `ℝ`. -/
theorem convexOn_univ_arctanTVApproxGen (n : ℕ) : ConvexOn ℝ Set.univ (arctanTVApproxGen n) := by
  have hd1 := (contDiff_arctanTVApproxGen n).differentiable (by simp)
  have hd2 : Differentiable ℝ (deriv (arctanTVApproxGen n)) := by
    rw [deriv_arctanTVApproxGen n]; refine Differentiable.const_mul ?_ _
    have hlin : Differentiable ℝ (fun x : ℝ ↦ (n : ℝ) * (x - 1)) := by fun_prop
    exact hlin.arctan.add (hlin.div ((differentiable_const 1).add (hlin.pow 2))
      fun _ ↦ by positivity)
  refine convexOn_univ_of_deriv2_nonneg hd1 hd2 fun x ↦ ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, deriv_arctanTVApproxGen n]
  set y : ℝ := (n : ℝ) * (x - 1)
  have hy_deriv : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * (t - 1)) (n : ℝ) x := by
    simpa using ((hasDerivAt_id x).sub_const 1).const_mul (n : ℝ)
  have h_arc : HasDerivAt (fun t : ℝ ↦ Real.arctan ((n : ℝ) * (t - 1)))
      ((n : ℝ) / (1 + y ^ 2)) x := by simpa [div_eq_mul_inv, mul_comm] using hy_deriv.arctan
  have h_den : HasDerivAt (fun t : ℝ ↦ 1 + ((n : ℝ) * (t - 1)) ^ 2) (2 * (n : ℝ) * y) x :=
    ((hy_deriv.pow 2).const_add 1).congr_deriv (by dsimp [y]; ring)
  have h_rat := hy_deriv.div h_den (by positivity : 1 + y ^ 2 ≠ 0)
  have h_sum := (h_arc.add h_rat).const_mul (2 / Real.pi)
  have hd_eq : (fun t : ℝ ↦ (2 / Real.pi) * (Real.arctan ((n : ℝ) * (t - 1)) +
      ((n : ℝ) * (t - 1)) / (1 + ((n : ℝ) * (t - 1)) ^ 2))) =
      fun y : ℝ ↦ 2 / Real.pi * (Real.arctan ((n : ℝ) * (y - 1)) +
        ((n : ℝ) * (y - 1)) / (1 + ((n : ℝ) * (y - 1)) ^ 2)) := rfl
  have hsum_deriv : deriv (fun y : ℝ ↦ 2 / Real.pi * (Real.arctan ((n : ℝ) * (y - 1)) +
      ((n : ℝ) * (y - 1)) / (1 + ((n : ℝ) * (y - 1)) ^ 2))) x =
      (2 / Real.pi) * ((n : ℝ) / (1 + y ^ 2) +
        ((n : ℝ) * (1 + y ^ 2) - y * (2 * (n : ℝ) * y)) / (1 + y ^ 2) ^ 2) := h_sum.deriv
  rw [hd_eq, hsum_deriv]
  have heq : (2 / Real.pi) * ((n : ℝ) / (1 + y ^ 2) +
      ((n : ℝ) * (1 + y ^ 2) - y * (2 * (n : ℝ) * y)) / (1 + y ^ 2) ^ 2) =
      (2 / Real.pi) * (2 * (n : ℝ)) / (1 + y ^ 2) ^ 2 := by
    have hpos : 1 + y ^ 2 ≠ 0 := by positivity
    field_simp [hpos]; ring
  rw [heq]; exact div_nonneg (mul_nonneg (div_nonneg two_pos.le Real.pi_pos.le) (by positivity))
    (sq_nonneg _)

/-- Convexity of `arctanTVApproxGen n` on `(0, ∞)`. -/
theorem convexOn_arctanTVApproxGen (n : ℕ) : ConvexOn ℝ (Set.Ioi 0) (arctanTVApproxGen n) :=
  (convexOn_univ_arctanTVApproxGen n).subset (subset_univ _) (convex_Ioi 0)

/-- Global convexity of `halfArctanTVApproxGen n` on `ℝ`. -/
theorem convexOn_univ_halfArctanTVApproxGen (n : ℕ) :
    ConvexOn ℝ Set.univ (halfArctanTVApproxGen n) := by
  have h : halfArctanTVApproxGen n = fun x ↦ (1 / 2 : ℝ) • arctanTVApproxGen n x := by
    ext x; rw [halfArctanTVApproxGen_def, smul_eq_mul]; ring
  rw [h]; exact (convexOn_univ_arctanTVApproxGen n).smul (by norm_num)

/-- Convexity of `halfArctanTVApproxGen n` on `(0, ∞)`. -/
theorem convexOn_halfArctanTVApproxGen (n : ℕ) :
    ConvexOn ℝ (Set.Ioi 0) (halfArctanTVApproxGen n) :=
  (convexOn_univ_halfArctanTVApproxGen n).subset (subset_univ _) (convex_Ioi 0)

/-- Recession slope of `arctanTVApproxGen n` (`n ≥ 1`) equals `1`. -/
theorem fRecessionSlope_arctanTVApproxGen {n : ℕ} (hn : 1 ≤ n) :
    fRecessionSlope (arctanTVApproxGen n) = (1 : EReal) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : Tendsto (fun t : ℝ ↦ (2 / Real.pi) * ((1 : ℝ) - t⁻¹)) atTop
      (𝓝 ((2 / Real.pi) * ((1 : ℝ) - 0))) :=
    (tendsto_const_nhds.sub tendsto_inv_atTop_zero).const_mul (2 / Real.pi)
  have h2 : Tendsto (fun t : ℝ ↦ Real.arctan ((n : ℝ) * (t - 1))) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hn_pos)
  have hreal : Tendsto (fun t : ℝ ↦ (2 / Real.pi) * (1 - t⁻¹) * Real.arctan ((n : ℝ) * (t - 1)))
      atTop (𝓝 1) := by
    have ht := h1.mul h2
    rwa [sub_zero, mul_one, show (2 / Real.pi) * (Real.pi / 2) = 1 by
      field_simp [Real.pi_ne_zero]] at ht
  rw [fRecessionSlope_def]
  refine ((EReal.tendsto_coe.mpr hreal).congr' ?_).limUnder_eq
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  congr 1; rw [arctanTVApproxGen_def]; field_simp [ht.ne']

/-- Recession slope of `halfArctanTVApproxGen n` (`n ≥ 1`) equals `1 / 2`. -/
theorem fRecessionSlope_halfArctanTVApproxGen {n : ℕ} (hn : 1 ≤ n) :
    fRecessionSlope (halfArctanTVApproxGen n) = ((1 / 2 : ℝ) : EReal) := by
  have ht := tendsto_fRecessionSlope (convexOn_arctanTVApproxGen n) (arctanTVApproxGen_one n)
  rw [fRecessionSlope_arctanTVApproxGen hn] at ht
  have hhalf := (EReal.tendsto_coe.mp ht).div_const 2
  rw [fRecessionSlope_def]
  refine ((EReal.tendsto_coe.mpr hhalf).congr' ?_).limUnder_eq
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
  congr 1; rw [halfArctanTVApproxGen_def]; ring

private lemma arctan_le_self_of_nonneg {z : ℝ} (hz : 0 ≤ z) : Real.arctan z ≤ z := by
  have hmono : Monotone (fun t : ℝ ↦ t - Real.arctan t) := by
    refine monotone_of_deriv_nonneg (differentiable_id.sub Real.differentiable_arctan) fun t ↦ ?_
    have hd : HasDerivAt (fun s : ℝ ↦ s - Real.arctan s) (1 - 1 / (1 + t ^ 2)) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
    rw [hd.deriv]
    have hsq : 1 / (1 + t ^ 2) ≤ 1 := div_le_one_of_le₀ (by linarith [sq_nonneg t]) (by positivity)
    linarith
  have := hmono hz; simp only [Real.arctan_zero, sub_zero] at this; linarith

/-- **Pointwise uniform approximation bounds** for `arctanTVApproxGen n` (`n ≥ 1`) relative to
`|x - 1|`: for all `x : ℝ`, `0 ≤ |x - 1| - arctanTVApproxGen n x ≤ 2 / (n * π)`. -/
theorem abs_sub_one_sub_arctanTVApproxGen_bounds {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    0 ≤ |x - 1| - arctanTVApproxGen n x ∧
      |x - 1| - arctanTVApproxGen n x ≤ 2 / ((n : ℝ) * Real.pi) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let y : ℝ := |x - 1|; have hy : 0 ≤ y := abs_nonneg _
  have harc_even : (x - 1) * Real.arctan ((n : ℝ) * (x - 1)) = y * Real.arctan ((n : ℝ) * y) := by
    rcases le_total 0 (x - 1) with hnn | hnp
    · rw [show y = x - 1 from abs_of_nonneg hnn]
    · rw [show y = -(x - 1) from abs_of_nonpos hnp, mul_neg, Real.arctan_neg]; ring
  have hid : |x - 1| - arctanTVApproxGen n x =
      (2 / Real.pi) * (y * (Real.pi / 2 - Real.arctan ((n : ℝ) * y))) := by
    rw [arctanTVApproxGen_def, mul_assoc, harc_even]
    change y - (2 / Real.pi) * (y * Real.arctan ((n : ℝ) * y)) = _
    field_simp [Real.pi_ne_zero]
  rw [hid]
  refine ⟨mul_nonneg (div_nonneg two_pos.le Real.pi_pos.le)
    (mul_nonneg hy (sub_nonneg.mpr (Real.arctan_lt_pi_div_two _).le)), ?_⟩
  rcases hy.eq_or_lt with hy0 | hy_pos
  · rw [← hy0, zero_mul, mul_zero]; positivity
  · have hinv : Real.pi / 2 - Real.arctan ((n : ℝ) * y) = Real.arctan (((n : ℝ) * y)⁻¹) :=
      (Real.arctan_inv_of_pos (mul_pos hn_pos hy_pos)).symm
    rw [hinv]
    have hle := mul_le_mul_of_nonneg_left
      (arctan_le_self_of_nonneg (inv_pos.mpr (mul_pos hn_pos hy_pos)).le) hy_pos.le
    have hmul : y * ((n : ℝ) * y)⁻¹ = (n : ℝ)⁻¹ := by field_simp [hy_pos.ne']
    rw [hmul] at hle
    calc (2 / Real.pi) * (y * Real.arctan (((n : ℝ) * y)⁻¹))
        ≤ (2 / Real.pi) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hle (div_nonneg two_pos.le Real.pi_pos.le)
      _ = 2 / ((n : ℝ) * Real.pi) := by field_simp

/-- **Scalar dominance of `arctanTVApproxGen n` over `|x - 1|`**:
`arctanTVApproxGen n x ≤ |x - 1|` for all `n : ℕ` and `x : ℝ`. -/
theorem arctanTVApproxGen_le_abs_sub_one (n : ℕ) (x : ℝ) :
    arctanTVApproxGen n x ≤ |x - 1| := by
  by_cases hn : n = 0
  · subst hn; simp [arctanTVApproxGen_def]
  · linarith [(abs_sub_one_sub_arctanTVApproxGen_bounds (Nat.pos_of_ne_zero hn) x).1]

/-- **Counterexample (`main.tex` line 826 vs line 228)**:
In Section II-B (`line 228`), `TV(p || q) = (1/2) ∑ |p - q|` (`pmfFDivReal fTV p q`), whereas
`\label{lemma: LowboundTV}` (`line 826`) defines `f_n(x) = (2/π)(x-1)arctan(n(x-1))` matching
unnormalized `∑ |p - q|`. Consequently `pmfFDivReal (arctanTVApproxGen 10) p q >`
`pmfFDivReal fTV p q` on strictly positive Bernoulli distributions on `Bool`. -/
theorem not_pmfFDivReal_arctanTVApproxGen_le_tv :
    ∃ p q : PMF Bool, (∀ b, p b ≠ 0) ∧ (∀ b, q b ≠ 0) ∧
      pmfFDivReal fTV p q < pmfFDivReal (arctanTVApproxGen 10) p q := by
  let p : PMF Bool := PMF.ofFintype (fun b : Bool ↦ if b then (1 / 4 : ℝ≥0∞) else 3 / 4) (by
    rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
    rw [show (1 / 4 : ℝ≥0∞) = (4 : ℝ≥0∞)⁻¹ from one_div 4,
      show (3 / 4 : ℝ≥0∞) = 3 * (4 : ℝ≥0∞)⁻¹ from div_eq_mul_inv 3 4,
      ← one_add_mul (3 : ℝ≥0∞) (4 : ℝ≥0∞)⁻¹,
      show (1 + 3 : ℝ≥0∞) = 4 from by norm_num,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
  let q : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ℝ≥0∞)) (by
    rw [Fintype.sum_bool, one_div, ENNReal.inv_two_add_inv_two])
  have hp_pos : ∀ b, p b ≠ 0 := by rintro (_ | _) <;> simp [p]
  have hq_pos : ∀ b, q b ≠ 0 := by rintro (_ | _) <;> simp [q]
  have hpT : (p true).toReal = 1 / 4 := by simp [p]
  have hpF : (p false).toReal = 3 / 4 := by simp [p]
  have hqT : (q true).toReal = 1 / 2 := by simp [q]
  have hqF : (q false).toReal = 1 / 2 := by simp [q]
  have htv : pmfFDivReal fTV p q = 1 / 4 := by
    rw [pmfFDivReal_fTV, Fintype.sum_bool, hpT, hpF, hqT, hqF]; norm_num
  have harc : pmfFDivReal (arctanTVApproxGen 10) p q = (1 / Real.pi) * Real.arctan 5 := by
    rw [(pmfFDivReal_eq_sum_of_forall_ne_zero (convexOn_arctanTVApproxGen 10)
      (arctanTVApproxGen_one 10) hp_pos hq_pos).2, Fintype.sum_bool, hpT, hpF, hqT, hqF,
      arctanTVApproxGen_def, arctanTVApproxGen_def]
    simp only [Nat.cast_ofNat]
    rw [show (10 : ℝ) * ((1 / 4 : ℝ) / (1 / 2) - 1) = -5 by norm_num, Real.arctan_neg,
      show (10 : ℝ) * ((3 / 4 : ℝ) / (1 / 2) - 1) = 5 by norm_num]
    ring
  have hpi4 : Real.pi / 4 < Real.arctan 5 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono (by norm_num)
  have hlt : (1 / 4 : ℝ) < (1 / Real.pi) * Real.arctan 5 := by
    have h2 : (1 / Real.pi) * (Real.pi / 4) = 1 / 4 := by field_simp [Real.pi_ne_zero]
    linarith [mul_lt_mul_of_pos_left hpi4 (one_div_pos.mpr Real.pi_pos)]
  exact ⟨p, q, hp_pos, hq_pos, by rw [htv, harc]; exact hlt⟩

/-- **Real-sum formula for `arctanTVApproxGen n`** (`n ≥ 1`) for all `p, q : PMF X`. -/
theorem pmfFDivReal_arctanTVApproxGen_eq_sum {X : Type*} [Fintype X] {n : ℕ} (hn : 1 ≤ n)
    (p q : PMF X) :
    pmfFDivReal (arctanTVApproxGen n) p q =
      ∑ x : X, @ite ℝ (q x = 0) (Classical.propDecidable _) (p x).toReal
        ((q x).toReal * arctanTVApproxGen n ((p x).toReal / (q x).toReal)) := by
  have hcont := (contDiff_arctanTVApproxGen n).continuous
  have h := (pmfFDivReal_eq_sum_of_fRecessionSlope_eq_coe (convexOn_arctanTVApproxGen n)
    (arctanTVApproxGen_one n) (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (fRecessionSlope_arctanTVApproxGen hn) p q).2.2
  rw [h]; refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hqx : q x = 0 <;> simp [hqx]

/-- **Sharp upper bound for unnormalized `arctanTVApproxGen n`** (`n ≥ 1`):
`pmfFDivReal (arctanTVApproxGen n) p q ≤ ∑ x, |p(x) - q(x)| = 2 * pmfFDivReal fTV p q`. -/
theorem pmfFDivReal_arctanTVApproxGen_le_two_mul_tv {X : Type*} [Fintype X] {n : ℕ} (hn : 1 ≤ n)
    (p q : PMF X) :
    pmfFDivReal (arctanTVApproxGen n) p q ≤ 2 * pmfFDivReal fTV p q := by
  rw [pmfFDivReal_arctanTVApproxGen_eq_sum hn, pmfFDivReal_fTV,
    show 2 * ((1 / 2 : ℝ) * ∑ x : X, |(p x).toReal - (q x).toReal|) =
      ∑ x : X, |(p x).toReal - (q x).toReal| by ring]
  refine Finset.sum_le_sum fun x _ ↦ ?_; by_cases hqx : q x = 0
  · rw [ite_eq_left hqx, hqx, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  · rw [ite_eq_right hqx]; have hq_pos := ENNReal.toReal_pos hqx (q.apply_ne_top x)
    calc (q x).toReal * arctanTVApproxGen n ((p x).toReal / (q x).toReal)
        ≤ (q x).toReal * |(p x).toReal / (q x).toReal - 1| :=
          mul_le_mul_of_nonneg_left (arctanTVApproxGen_le_abs_sub_one n _) hq_pos.le
      _ = |(p x).toReal - (q x).toReal| := by
          rw [show (p x).toReal / (q x).toReal - 1 = ((p x).toReal - (q x).toReal) / (q x).toReal by
              field_simp [hq_pos.ne'], abs_div, abs_of_pos hq_pos]; field_simp [hq_pos.ne']

/-- **Uniform approximation rate for `arctanTVApproxGen n`** (`n ≥ 1`):
`0 ≤ 2 * pmfFDivReal fTV p q - pmfFDivReal (arctanTVApproxGen n) p q ≤ 2 / (n * π)`. -/
theorem two_mul_tv_sub_pmfFDivReal_arctanTVApproxGen_le {X : Type*} [Fintype X] {n : ℕ}
    (hn : 1 ≤ n) (p q : PMF X) :
    0 ≤ 2 * pmfFDivReal fTV p q - pmfFDivReal (arctanTVApproxGen n) p q ∧
      2 * pmfFDivReal fTV p q - pmfFDivReal (arctanTVApproxGen n) p q ≤
        2 / ((n : ℝ) * Real.pi) := by
  refine ⟨sub_nonneg.mpr (pmfFDivReal_arctanTVApproxGen_le_two_mul_tv hn p q), ?_⟩
  rw [pmfFDivReal_arctanTVApproxGen_eq_sum hn, pmfFDivReal_fTV,
    show 2 * ((1 / 2 : ℝ) * ∑ x : X, |(p x).toReal - (q x).toReal|) =
      ∑ x : X, |(p x).toReal - (q x).toReal| by ring, ← Finset.sum_sub_distrib]
  have hterm (x : X) :
      |(p x).toReal - (q x).toReal| -
        @ite ℝ (q x = 0) (Classical.propDecidable _) (p x).toReal
          ((q x).toReal * arctanTVApproxGen n ((p x).toReal / (q x).toReal)) ≤
        (q x).toReal * (2 / ((n : ℝ) * Real.pi)) := by
    by_cases hqx : q x = 0
    · rw [ite_eq_left hqx, hqx, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg,
        sub_self, zero_mul]
    · rw [ite_eq_right hqx]; have hq_pos := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      have habs : |(p x).toReal - (q x).toReal| =
          (q x).toReal * |(p x).toReal / (q x).toReal - 1| := by
        rw [show (p x).toReal / (q x).toReal - 1 = ((p x).toReal - (q x).toReal) / (q x).toReal by
            field_simp [hq_pos.ne'], abs_div, abs_of_pos hq_pos]; field_simp [hq_pos.ne']
      rw [habs, ← mul_sub]; exact mul_le_mul_of_nonneg_left
        (abs_sub_one_sub_arctanTVApproxGen_bounds hn _).2 hq_pos.le
  calc ∑ x : X, _ ≤ ∑ x : X, (q x).toReal * (2 / ((n : ℝ) * Real.pi)) :=
        Finset.sum_le_sum fun x _ ↦ hterm x
    _ = (∑ x : X, (q x).toReal) * (2 / ((n : ℝ) * Real.pi)) := (Finset.sum_mul _ _ _).symm
    _ = 2 / ((n : ℝ) * Real.pi) := by rw [q.sum_toReal_eq_one, one_mul]

/-- **Uniform convergence of `pmfFDivReal (arctanTVApproxGen n)` to `2 * pmfFDivReal fTV`**. -/
theorem tendstoUniformly_pmfFDivReal_arctanTVApproxGen (X : Type*) [Fintype X] :
    TendstoUniformly (fun (n : ℕ) (pq : PMF X × PMF X) ↦
        pmfFDivReal (arctanTVApproxGen n) pq.1 pq.2)
      (fun pq : PMF X × PMF X ↦ 2 * pmfFDivReal fTV pq.1 pq.2) atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (2 / (Real.pi * ε))
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn pq
  have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
  have hbd := two_mul_tv_sub_pmfFDivReal_arctanTVApproxGen_le hn1 pq.1 pq.2
  rw [Real.dist_eq, abs_of_nonneg hbd.1]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hN_pos : 2 / (Real.pi * ε) < n := hN.trans_le (Nat.cast_le.mpr ((le_max_right 1 N).trans hn))
  have hrate : 2 / ((n : ℝ) * Real.pi) < ε := by
    rw [div_lt_iff₀ (mul_pos hn_pos Real.pi_pos)]
    have hmul := mul_lt_mul_of_pos_right hN_pos (mul_pos Real.pi_pos hε)
    rw [div_mul_cancel₀ _ (mul_pos Real.pi_pos hε).ne'] at hmul; linarith
  exact hbd.2.trans_lt hrate

private lemma pmfFDivReal_halfArctanTVApproxGen_eq_half {X : Type*} [Fintype X] {n : ℕ}
    (hn : 1 ≤ n) (p q : PMF X) :
    pmfFDiv (halfArctanTVApproxGen n) p q ≠ ⊤ ∧
      pmfFDivReal (halfArctanTVApproxGen n) p q =
        (1 / 2 : ℝ) * pmfFDivReal (arctanTVApproxGen n) p q := by
  have hcont := (contDiff_halfArctanTVApproxGen n).continuous
  have hrep := pmfFDivReal_eq_sum_of_fRecessionSlope_eq_coe (convexOn_halfArctanTVApproxGen n)
    (halfArctanTVApproxGen_one n) (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (fRecessionSlope_halfArctanTVApproxGen hn) p q
  refine ⟨hrep.2.1, ?_⟩; rw [hrep.2.2, pmfFDivReal_arctanTVApproxGen_eq_sum hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hqx : q x = 0
  · rw [ite_eq_left hqx, ite_eq_left hqx]; ring
  · rw [ite_eq_right hqx, ite_eq_right hqx, halfArctanTVApproxGen_def]; ring

/-- **Normalized smooth TV lower bound**:
`pmfFDivReal (halfArctanTVApproxGen n) p q ≤ pmfFDivReal fTV p q` and
`pmfFDiv (halfArctanTVApproxGen n) p q ≤ pmfFDiv fTV p q` for all `n ≥ 1` and all `p, q : PMF X`. -/
theorem pmfFDivReal_halfArctanTVApproxGen_le_fTV {X : Type*} [Fintype X] {n : ℕ} (hn : 1 ≤ n)
    (p q : PMF X) :
    pmfFDivReal (halfArctanTVApproxGen n) p q ≤ pmfFDivReal fTV p q ∧
      pmfFDiv (halfArctanTVApproxGen n) p q ≤ pmfFDiv fTV p q := by
  obtain ⟨hne, heq⟩ := pmfFDivReal_halfArctanTVApproxGen_eq_half hn p q
  have hreal_le : pmfFDivReal (halfArctanTVApproxGen n) p q ≤ pmfFDivReal fTV p q := by
    rw [heq]; linarith [pmfFDivReal_arctanTVApproxGen_le_two_mul_tv hn p q]
  refine ⟨hreal_le, ?_⟩
  rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_toReal (pmfFDiv_fTV_ne_top p q),
    ← pmfFDivReal_def, ← pmfFDivReal_def]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- **Uniform approximation rate for `halfArctanTVApproxGen n`** (`n ≥ 1`):
`0 ≤ pmfFDivReal fTV p q - pmfFDivReal (halfArctanTVApproxGen n) p q ≤ 1 / (n * π)`. -/
theorem tv_sub_pmfFDivReal_halfArctanTVApproxGen_le {X : Type*} [Fintype X] {n : ℕ}
    (hn : 1 ≤ n) (p q : PMF X) :
    0 ≤ pmfFDivReal fTV p q - pmfFDivReal (halfArctanTVApproxGen n) p q ∧
      pmfFDivReal fTV p q - pmfFDivReal (halfArctanTVApproxGen n) p q ≤
        1 / ((n : ℝ) * Real.pi) := by
  have hbd := two_mul_tv_sub_pmfFDivReal_arctanTVApproxGen_le hn p q
  rw [(pmfFDivReal_halfArctanTVApproxGen_eq_half hn p q).2]
  have h1 : (0 : ℝ) ≤
      pmfFDivReal fTV p q - (1 / 2 : ℝ) * pmfFDivReal (arctanTVApproxGen n) p q := by
    linarith [hbd.1]
  have h2 : pmfFDivReal fTV p q - (1 / 2 : ℝ) * pmfFDivReal (arctanTVApproxGen n) p q ≤
      1 / ((n : ℝ) * Real.pi) := by
    have hdiv : (2 : ℝ) / ((n : ℝ) * Real.pi) / 2 = 1 / ((n : ℝ) * Real.pi) := by ring
    linarith [hbd.2]
  exact ⟨h1, h2⟩

/-- **Uniform convergence of `pmfFDivReal (halfArctanTVApproxGen n)` to `pmfFDivReal fTV`**. -/
theorem tendstoUniformly_pmfFDivReal_halfArctanTVApproxGen (X : Type*) [Fintype X] :
    TendstoUniformly (fun (n : ℕ) (pq : PMF X × PMF X) ↦
        pmfFDivReal (halfArctanTVApproxGen n) pq.1 pq.2)
      (fun pq : PMF X × PMF X ↦ pmfFDivReal fTV pq.1 pq.2) atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / (Real.pi * ε))
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn pq
  have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
  have hbd := tv_sub_pmfFDivReal_halfArctanTVApproxGen_le hn1 pq.1 pq.2
  rw [Real.dist_eq, abs_of_nonneg hbd.1]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hN_pos : 1 / (Real.pi * ε) < n := hN.trans_le (Nat.cast_le.mpr ((le_max_right 1 N).trans hn))
  have hrate : 1 / ((n : ℝ) * Real.pi) < ε := by
    rw [div_lt_iff₀ (mul_pos hn_pos Real.pi_pos)]
    have hmul := mul_lt_mul_of_pos_right hN_pos (mul_pos Real.pi_pos hε)
    rw [div_mul_cancel₀ _ (mul_pos Real.pi_pos hε).ne'] at hmul; linarith
  exact hbd.2.trans_lt hrate

/-- **RDPF lower bound under `halfArctanTVApproxGen n` (`ℝ≥0∞`)**:
`rdpf p_X d (pmfFDiv (halfArctanTVApproxGen n)) D P ≤ rdpf p_X d (pmfFDiv fTV) D P`. -/
theorem rdpf_halfArctanTVApproxGen_le_fTV {X : Type*} [Fintype X] [MeasurableSpace X]
    (p_X : PMF X) (d : X → X → ℝ) {n : ℕ} (hn : 1 ≤ n) (D P : ℝ) :
    rdpf p_X d (pmfFDiv (halfArctanTVApproxGen n)) D P ≤ rdpf p_X d (pmfFDiv fTV) D P :=
  rdpf_mono_div (fun p q ↦ (pmfFDivReal_halfArctanTVApproxGen_le_fTV hn p q).2) D P

/-- **RDPF lower bound under `halfArctanTVApproxGen n` (`ℝ`)**:
`rdpfReal p_X d (pmfFDiv (halfArctanTVApproxGen n)) D P ≤ rdpfReal p_X d (pmfFDiv fTV) D P`
whenever `rdpfFeasibleSet p_X d (pmfFDiv fTV) D P` is nonempty. -/
theorem rdpfReal_halfArctanTVApproxGen_le_fTV {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p_X : PMF X} {d : X → X → ℝ} {n : ℕ} (hn : 1 ≤ n) {D P : ℝ}
    (hne : (rdpfFeasibleSet p_X d (pmfFDiv fTV) D P).Nonempty) :
    rdpfReal p_X d (pmfFDiv (halfArctanTVApproxGen n)) D P ≤ rdpfReal p_X d (pmfFDiv fTV) D P :=
  rdpfReal_mono_div (fun p q ↦ (pmfFDivReal_halfArctanTVApproxGen_le_fTV hn p q).2) hne

end ArctangentTVApprox

end Papers.arxiv_2408_15015
end

