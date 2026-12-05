module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenyi Li, Ziyu Wang, Wanyi He, Yuxuan Wu, Shengyang Xu, and Zaiwen Wen, "Formalization of
Complexity Analysis of the First-order Algorithms for Convex Optimization", arXiv:2403.11437,
https://arxiv.org/abs/2403.11437v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2403_11437/README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Differentiable Convex, Strongly Convex, and Lipschitz Smooth Potentials

First-order variational characterizations of differentiable convex functions, `m`-strongly convex
functions (`UniformConvexOn` / `StrongConvexOn`), and `l`-Lipschitz smooth functions on real normed
spaces and arbitrary real Hilbert spaces (without finite-dimensionality or `ProperSpace`
restrictions), adapting Sections 5 and 6 of Li, Wang, He, Wu, Xu, and Wen (arXiv:2403.11437v1).

## Main declarations

* **Differentiable convex characterizations (`fderiv` and `gradient` forms):**
  `Papers.arxiv_2403_11437.convex_first_order_condition_fderiv_iff`,
  `Papers.arxiv_2403_11437.monotone_fderiv_iff_convex`,
  `Papers.arxiv_2403_11437.convexOn_fderiv_tfae`,
  `Papers.arxiv_2403_11437.convex_first_order_condition_iff`,
  `Papers.arxiv_2403_11437.monotone_gradient_iff_convex`,
  `Papers.arxiv_2403_11437.convexOn_gradient_tfae`.
* **Strongly convex characterizations (`fderiv` and `gradient` forms):**
  `Papers.arxiv_2403_11437.strong_convex_iff_first_order_fderiv`,
  `Papers.arxiv_2403_11437.strong_convex_iff_lower_fderiv`,
  `Papers.arxiv_2403_11437.strongConvexOn_fderiv_tfae`,
  `Papers.arxiv_2403_11437.strong_convex_iff_first_order`,
  `Papers.arxiv_2403_11437.strong_convex_iff_lower`,
  `Papers.arxiv_2403_11437.strongConvexOn_gradient_tfae`.
* **Quadratic upper bounds for Lipschitz-continuous derivatives (`Descent Lemma`):**
  `Papers.arxiv_2403_11437.lipschitzOnWith_upper_bound`,
  `Papers.arxiv_2403_11437.lipschitz_continuous_upper_bound`,
  `Papers.arxiv_2403_11437.lipschitz_continuous_upper_bound_gradient`.
* **Convex `l`-smooth equivalences (Baillon–Haddad cocoercivity on general Hilbert spaces):**
  `Papers.arxiv_2403_11437.lower_iff_lipschitz`,
  `Papers.arxiv_2403_11437.lipschitz_iff_lnorm_sub_convex`,
  `Papers.arxiv_2403_11437.convex_lipschitz_smooth_tfae`.
* **Strong-convexity–smoothness interpolation inequalities:**
  `Papers.arxiv_2403_11437.strong_convex_lipschitz_smooth_mul`,
  `Papers.arxiv_2403_11437.strong_convex_lipschitz_smooth_of_add_pos`,
  `Papers.arxiv_2403_11437.strong_convex_lipschitz_smooth`.
* **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses:**
  `Papers.arxiv_2403_11437.anisotropic_quadratic_fin2_witness`,
  `Papers.arxiv_2403_11437.strong_convex_lipschitz_smooth_neg_modulus_counterexample`.

## Source correspondence

From `sn-article.tex` (arXiv:2403.11437v1):

* Section 5.1 (`\label{sec: Properties of Convex Functions}`, Theorem 2):
  `Papers.arxiv_2403_11437.convex_first_order_condition_fderiv_iff`,
  `Papers.arxiv_2403_11437.monotone_fderiv_iff_convex`,
  `Papers.arxiv_2403_11437.convexOn_fderiv_tfae`,
  `Papers.arxiv_2403_11437.convex_first_order_condition_iff`,
  `Papers.arxiv_2403_11437.monotone_gradient_iff_convex`,
  `Papers.arxiv_2403_11437.convexOn_gradient_tfae`.
* Section 5.2 (`\label{sec: Properties of Convex Functions}`, Theorem 3):
  `Papers.arxiv_2403_11437.strong_convex_iff_first_order_fderiv`,
  `Papers.arxiv_2403_11437.strong_convex_iff_lower_fderiv`,
  `Papers.arxiv_2403_11437.strongConvexOn_fderiv_tfae`,
  `Papers.arxiv_2403_11437.strong_convex_iff_first_order`,
  `Papers.arxiv_2403_11437.strong_convex_iff_lower`,
  `Papers.arxiv_2403_11437.strongConvexOn_gradient_tfae`.
* Section 6 (`\label{sec: Properties of Lipschitz Smooth Functions in Lean}`, Lemma 1):
  `Papers.arxiv_2403_11437.lipschitzOnWith_upper_bound`,
  `Papers.arxiv_2403_11437.lipschitz_continuous_upper_bound`,
  `Papers.arxiv_2403_11437.lipschitz_continuous_upper_bound_gradient`.
* Section 6 (`\label{sec: Properties of Lipschitz Smooth Functions in Lean}`, Theorem 4):
  `Papers.arxiv_2403_11437.lower_iff_lipschitz`,
  `Papers.arxiv_2403_11437.lipschitz_iff_lnorm_sub_convex`,
  `Papers.arxiv_2403_11437.convex_lipschitz_smooth_tfae` (established on any real Hilbert space
  without the `[ProperSpace E]` restriction stated in line 527).
* Section 6 (`\label{sec: Properties of Lipschitz Smooth Functions in Lean}`, Lemma 2):
  `Papers.arxiv_2403_11437.strong_convex_lipschitz_smooth_mul`,
  `Papers.arxiv_2403_11437.strong_convex_lipschitz_smooth_of_add_pos`,
  `Papers.arxiv_2403_11437.strong_convex_lipschitz_smooth`,
  `Papers.arxiv_2403_11437.anisotropic_quadratic_fin2_witness`,
  `Papers.arxiv_2403_11437.strong_convex_lipschitz_smooth_neg_modulus_counterexample`.

## Formalization Notes

* **Subset convexity in the `LipschitzOnWith` quadratic upper bound (Section 6, Lemma 1):** the
  prose formulation on a subset `s` omits `Convex ℝ s` (needed to integrate along `[x, y] ⊆ s`),
  whereas the paper's code listing states `lipschitz_continuous_upper_bound` globally on `E`; both
  the global statement and the convex-set `lipschitzOnWith_upper_bound` (`hs : Convex ℝ s`) are
  provided here.
* **Denominator positivity in the divided strong-convexity–smoothness bound (Section 6, Lemma 2):**
  while `StrongConvexOn` (Section 5.2) allows arbitrary real `m : ℝ`, the code listing for
  `Strong_convex_Lipschitz_smooth` divides by `m + l` under `0 < (l : ℝ)` alone without
  `0 < m + l` (or standard `0 ≤ m`); `strong_convex_lipschitz_smooth_mul` holds unconditionally for
  all `m : ℝ` and `l : ℝ≥0`, `strong_convex_lipschitz_smooth_of_add_pos` and
  `strong_convex_lipschitz_smooth` divide under `0 < m + l` and `0 ≤ m`, `0 < l`, and
  `strong_convex_lipschitz_smooth_neg_modulus_counterexample` witnesses failure when `m + l < 0`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2403_11437

/-! ### Private analytical helpers -/

section PrivateHelpers

private lemma tangent_paraboloid_le_of_fderiv_mono {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s) {m : ℝ} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hf' : ∀ z ∈ s, HasFDerivWithinAt f (f' z) s z)
    (hmono : ∀ u ∈ s, ∀ v ∈ s, m * ‖u - v‖ ^ 2 ≤ (f' u - f' v) (u - v))
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    f x + (f' x) (y - x) + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  let γ : ℝ → E := AffineMap.lineMap x y
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) s := hs.mapsTo_lineMap hx hy
  let q : ℝ → ℝ := fun t ↦ t * (f' x) (y - x) + m / 2 * ‖y - x‖ ^ 2 * t ^ 2
  have hq : ∀ t : ℝ, HasDerivAt q ((f' x) (y - x) + m * t * ‖y - x‖ ^ 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ r * (f' x) (y - x)) (1 * (f' x) (y - x)) t :=
      (hasDerivAt_id t).mul_const _
    have h2 : HasDerivAt (fun r : ℝ ↦ m / 2 * ‖y - x‖ ^ 2 * r ^ 2)
        (m / 2 * ‖y - x‖ ^ 2 * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul (m / 2 * ‖y - x‖ ^ 2)
    convert h1.add h2 using 1
    push_cast
    ring
  let ψ : ℝ → ℝ := fun t ↦ f (γ t) - q t
  have hfg_Icc : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (f ∘ γ) ((f' (γ t)) (y - x)) (Icc (0 : ℝ) 1) t := fun t ht ↦
    (hf' (γ t) (hmaps ht)).comp_hasDerivWithinAt t AffineMap.hasDerivWithinAt_lineMap hmaps
  have hcont : ContinuousOn ψ (Icc (0 : ℝ) 1) := fun t ht ↦
    (hfg_Icc t ht).continuousWithinAt.sub (hq t).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt ψ ((f' (γ t) - f' x) (y - x) - m * t * ‖y - x‖ ^ 2)
        (interior (Icc (0 : ℝ) 1)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hfg_at : HasDerivAt (f ∘ γ) ((f' (γ t)) (y - x)) t :=
      (hfg_Icc t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hsub_deriv := hfg_at.sub (hq t)
    have hval : (f' (γ t)) (y - x) - ((f' x) (y - x) + m * t * ‖y - x‖ ^ 2) =
        (f' (γ t) - f' x) (y - x) - m * t * ‖y - x‖ ^ 2 := by
      rw [sub_apply]
      ring
    rw [hval] at hsub_deriv
    exact hsub_deriv.hasDerivWithinAt
  have hnonneg : ∀ t ∈ interior (Icc (0 : ℝ) 1),
      0 ≤ (f' (γ t) - f' x) (y - x) - m * t * ‖y - x‖ ^ 2 := by
    intro t ht
    rw [interior_Icc] at ht
    have hsub : γ t - x = t • (y - x) := by
      simp only [γ, AffineMap.lineMap_apply_module]
      module
    have hnorm : ‖γ t - x‖ ^ 2 = t ^ 2 * ‖y - x‖ ^ 2 := by
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow]
    have hm := hmono (γ t) (hmaps (Ioo_subset_Icc_self ht)) x hx
    rw [hnorm, hsub, map_smul, smul_eq_mul] at hm
    have hpos : 0 < t := ht.1
    nlinarith
  have hmono_ψ : MonotoneOn ψ (Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcont hderiv hnonneg
  have h01 : ψ 0 ≤ ψ 1 :=
    hmono_ψ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [ψ, q, γ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at h01
  linarith

private lemma hasGradientAt_iff_hasFDerivAt_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {v x : E} :
    HasGradientAt f v x ↔ HasFDerivAt f (innerSL ℝ v) x := by
  have hdual : InnerProductSpace.toDual ℝ E v = innerSL ℝ v := by
    ext w
    simp
  rw [hasGradientAt_iff_hasFDerivAt, hdual]

private lemma innerSL_sub_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v w : E) : (innerSL ℝ u - innerSL ℝ v) w = ⟪u - v, w⟫_ℝ := by
  simp [inner_sub_left]

private lemma hasFDerivAt_sub_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℝ} {f : E → ℝ} {g : E → E} {x : E}
    (hd : HasFDerivAt f (innerSL ℝ (g x)) x) :
    HasFDerivAt (fun z ↦ f z - m / 2 * ‖z‖ ^ 2) (innerSL ℝ (g x - m • x)) x := by
  have hq : HasFDerivAt (fun z : E ↦ m / 2 * ‖z‖ ^ 2) ((m / 2) • (2 • innerSL ℝ x)) x := by
    convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (m / 2) using 1
  refine (hd.sub hq).congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, innerSL_apply_apply, inner_sub_left, real_inner_smul_left,
    nsmul_eq_mul, smul_eq_mul]
  ring

private lemma div_two_mul_norm_grad_sub_sq_le_bregman {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E} (hL : 0 < L)
    (hf : ConvexOn ℝ Set.univ f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hub : ∀ u v : E, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2) (x y : E) :
    1 / (2 * L) * ‖g y - g x‖ ^ 2 ≤ f y - f x - ⟪g x, y - x⟫_ℝ := by
  set z : E := y - (1 / L) • (g y - g x)
  have hconv : f x + ⟪g x, z - x⟫_ℝ ≤ f z := by
    have hle := (strongConvexOn_zero.mpr hf).add_add_le_of_hasFDerivWithinAt
      (mem_univ x) (mem_univ z) (hd x).hasFDerivWithinAt
    simpa using hle
  have hdesc : f z ≤ f y + ⟪g y, z - y⟫_ℝ + L / 2 * ‖z - y‖ ^ 2 := hub y z
  have hzy : z - y = -((1 / L) • (g y - g x)) := by
    dsimp only [z]
    abel
  have hsplit : ⟪g x, z - x⟫_ℝ = ⟪g x, y - x⟫_ℝ + ⟪g x, z - y⟫_ℝ := by
    rw [← inner_add_right, show (y - x) + (z - y) = z - x by abel]
  have hdiff_in : ⟪g y, z - y⟫_ℝ - ⟪g x, z - y⟫_ℝ = -(1 / L) * ‖g y - g x‖ ^ 2 := by
    rw [← inner_sub_left, hzy, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hznorm : ‖z - y‖ ^ 2 = (1 / L) ^ 2 * ‖g y - g x‖ ^ 2 := by
    rw [hzy, norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hL.le), mul_pow]
  rw [hznorm] at hdesc
  have hL0 : L ≠ 0 := hL.ne'
  have halg : -(1 / L) * ‖g y - g x‖ ^ 2 + L / 2 * ((1 / L) ^ 2 * ‖g y - g x‖ ^ 2) =
      -(1 / (2 * L) * ‖g y - g x‖ ^ 2) := by
    field_simp
    ring
  linarith

private lemma baillon_haddad_of_convexOn_of_quad_upper_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E} (hL : 0 < L)
    (hf : ConvexOn ℝ Set.univ f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hub : ∀ u v : E, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2) (x y : E) :
    ‖g x - g y‖ ^ 2 ≤ L * ⟪g x - g y, x - y⟫_ℝ := by
  have h1 := div_two_mul_norm_grad_sub_sq_le_bregman hL hf hd hub x y
  have h2 := div_two_mul_norm_grad_sub_sq_le_bregman hL hf hd hub y x
  rw [norm_sub_rev (g y) (g x)] at h1
  have hin : -⟪g x, y - x⟫_ℝ - ⟪g y, x - y⟫_ℝ = ⟪g x - g y, x - y⟫_ℝ := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
    ring
  have hsum : 1 / L * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := by
    have htwo : 1 / (2 * L) * ‖g x - g y‖ ^ 2 + 1 / (2 * L) * ‖g x - g y‖ ^ 2 =
        1 / L * ‖g x - g y‖ ^ 2 := by
      have hL0 : L ≠ 0 := hL.ne'
      field_simp
      ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum hL.le
  rwa [← mul_assoc, mul_one_div_cancel hL.ne', one_mul] at hmul

end PrivateHelpers

/-! ### Strongly convex characterizations (Section 5.2) and differentiable convex specializations
(Section 5.1) -/

section StrongConvexFDerivNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {s : Set E} {m : ℝ}

/-- First-order quadratic paraboloid characterization of `m`-strong convexity on a convex subset
`s` of a real normed space (`HasFDerivWithinAt` form, valid for every real modulus `m : ℝ`). -/
theorem strong_convex_iff_first_order_fderiv (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hs : Convex ℝ s) :
    StrongConvexOn s m f ↔
      ∀ x ∈ s, ∀ y ∈ s, f x + (f' x) (y - x) + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  constructor
  · intro hsc x hx y hy
    exact hsc.add_add_le_of_hasFDerivWithinAt hx hy (hf x hx)
  · intro htan
    refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
    set z := a • x + b • y
    have hz : z ∈ s := hs hx hy ha hb hab
    have hxz : x - z = b • (x - y) := by
      have ha' : 1 - a = b := by linarith
      calc
        x - (a • x + b • y) = (1 - a) • x - b • y := by module
        _ = b • (x - y) := by rw [ha', smul_sub]
    have hyz : y - z = (-a) • (x - y) := by
      have hb' : 1 - b = a := by linarith
      calc
        y - (a • x + b • y) = -a • x + (1 - b) • y := by module
        _ = (-a) • (x - y) := by rw [hb']; module
    have hnxz : ‖x - z‖ ^ 2 = b ^ 2 * ‖x - y‖ ^ 2 := by
      rw [hxz, norm_smul, Real.norm_of_nonneg hb, mul_pow]
    have hnyz : ‖y - z‖ ^ 2 = a ^ 2 * ‖x - y‖ ^ 2 := by
      rw [hyz, norm_smul, norm_neg, Real.norm_of_nonneg ha, mul_pow]
    have h1 := htan z hz x hx
    have h2 := htan z hz y hy
    rw [hnxz, hxz, map_smul, smul_eq_mul] at h1
    rw [hnyz, hyz, map_smul, smul_eq_mul] at h2
    have hmul1 : a * (f z + b * (f' z) (x - y) + m / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) ≤ a * f x :=
      mul_le_mul_of_nonneg_left h1 ha
    have hmul2 : b * (f z + -a * (f' z) (x - y) + m / 2 * (a ^ 2 * ‖x - y‖ ^ 2)) ≤ b * f y :=
      mul_le_mul_of_nonneg_left h2 hb
    simp only [smul_eq_mul]
    have hcomb : (a + b) * f z + a * b * (a + b) * (m / 2 * ‖x - y‖ ^ 2) ≤
        a * f x + b * f y := by linarith
    rw [hab, one_mul, mul_one] at hcomb
    linarith

/-- Strong monotonicity characterization of `m`-strong convexity on a convex subset `s` of a real
normed space (`HasFDerivWithinAt` form, valid for every real modulus `m : ℝ`). -/
theorem strong_convex_iff_lower_fderiv (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hs : Convex ℝ s) :
    StrongConvexOn s m f ↔
      ∀ x ∈ s, ∀ y ∈ s, m * ‖x - y‖ ^ 2 ≤ (f' x - f' y) (x - y) := by
  rw [strong_convex_iff_first_order_fderiv hf hs]
  constructor
  · intro htan x hx y hy
    have h1 := htan x hx y hy
    have h2 := htan y hy x hx
    have hyx : y - x = -(x - y) := by abel
    rw [hyx, map_neg, norm_neg] at h1
    rw [sub_apply]
    linarith
  · intro hmono x hx y hy
    exact tangent_paraboloid_le_of_fderiv_mono hs hf hmono hx hy

end StrongConvexFDerivNormed

section ConvexFDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {s : Set E}

/-- First-order supporting-hyperplane characterization of convexity on a convex subset `s` of a
real normed space, in Fréchet-derivative (`HasFDerivWithinAt`) form: `ConvexOn ℝ s f` holds if and
only if `f x + (f' x) (y - x) ≤ f y` for all `x, y ∈ s`. -/
theorem convex_first_order_condition_fderiv_iff (h₁ : Convex ℝ s)
    (h : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + (f' x) (y - x) ≤ f y := by
  simpa only [← strongConvexOn_zero, zero_div, zero_mul, add_zero] using
    strong_convex_iff_first_order_fderiv (m := 0) h h₁

/-- Derivative monotonicity characterization of convexity on a convex subset `s` of a real normed
space, in Fréchet-derivative (`HasFDerivWithinAt`) form: `ConvexOn ℝ s f` holds if and only if
`0 ≤ (f' x - f' y) (x - y)` for all `x, y ∈ s`. -/
theorem monotone_fderiv_iff_convex (h₁ : Convex ℝ s)
    (h : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, 0 ≤ (f' x - f' y) (x - y) := by
  simpa only [← strongConvexOn_zero, zero_mul] using
    strong_convex_iff_lower_fderiv (m := 0) h h₁

/-- Three-way `List.TFAE` equivalence between convexity of `f` on a convex set `s`, the first-order
supporting-hyperplane inequality, and monotonicity of the Fréchet derivative within `s`. -/
theorem convexOn_fderiv_tfae (h₁ : Convex ℝ s)
    (h : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    List.TFAE [
      ConvexOn ℝ s f,
      ∀ x ∈ s, ∀ y ∈ s, f x + (f' x) (y - x) ≤ f y,
      ∀ x ∈ s, ∀ y ∈ s, 0 ≤ (f' x - f' y) (x - y)] := by
  tfae_have 1 ↔ 2 := convex_first_order_condition_fderiv_iff h₁ h
  tfae_have 1 ↔ 3 := monotone_fderiv_iff_convex h₁ h
  tfae_finish

end ConvexFDeriv

section ConvexGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {f' : E → E} {s : Set E}

/-- First-order supporting-hyperplane characterization of convexity on a convex subset `s` of a
real Hilbert space, in gradient (`HasGradientAt`) form: `ConvexOn ℝ s f` holds if and only if
`f x + ⟪f' x, y - x⟫_ℝ ≤ f y` for all `x, y ∈ s`. -/
theorem convex_first_order_condition_iff (h₁ : Convex ℝ s)
    (h : ∀ x ∈ s, HasGradientAt f (f' x) x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + ⟪f' x, y - x⟫_ℝ ≤ f y := by
  simpa only [innerSL_apply_apply] using convex_first_order_condition_fderiv_iff h₁
    (f' := fun x ↦ innerSL ℝ (f' x))
    (fun x hx ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.mp (h x hx)).hasFDerivWithinAt)

/-- Gradient monotonicity characterization of convexity on a convex subset `s` of a real Hilbert
space: `ConvexOn ℝ s f` holds if and only if `0 ≤ ⟪f' x - f' y, x - y⟫_ℝ` for all `x, y ∈ s`. -/
theorem monotone_gradient_iff_convex (h₁ : Convex ℝ s)
    (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, 0 ≤ ⟪f' x - f' y, x - y⟫_ℝ := by
  simpa only [innerSL_sub_apply] using monotone_fderiv_iff_convex h₁
    (f' := fun x ↦ innerSL ℝ (f' x))
    (fun x hx ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf x hx)).hasFDerivWithinAt)

/-- Three-way `List.TFAE` equivalence for differentiable functions on a convex subset `s` of a real
Hilbert space between convexity, the first-order tangent condition, and gradient monotonicity. -/
theorem convexOn_gradient_tfae (h₁ : Convex ℝ s)
    (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) :
    List.TFAE [
      ConvexOn ℝ s f,
      ∀ x ∈ s, ∀ y ∈ s, f x + ⟪f' x, y - x⟫_ℝ ≤ f y,
      ∀ x ∈ s, ∀ y ∈ s, 0 ≤ ⟪f' x - f' y, x - y⟫_ℝ] := by
  tfae_have 1 ↔ 2 := convex_first_order_condition_iff h₁ hf
  tfae_have 1 ↔ 3 := monotone_gradient_iff_convex h₁ hf
  tfae_finish

end ConvexGradient

section StrongConvexFDerivInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {s : Set E} {m : ℝ}

/-- Four-way `List.TFAE` characterization of `m`-strong convexity on a convex subset `s` of a real
inner product space (without requiring completeness), in `HasFDerivWithinAt` form: `m`-strong
convexity, convexity of `x ↦ f x - m / 2 * ‖x‖ ^ 2`, the quadratic tangent lower bound, and
`m`-strong derivative monotonicity are all equivalent. -/
theorem strongConvexOn_fderiv_tfae (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hs : Convex ℝ s) :
    List.TFAE [
      StrongConvexOn s m f,
      ConvexOn ℝ s (fun x ↦ f x - m / 2 * ‖x‖ ^ 2),
      ∀ x ∈ s, ∀ y ∈ s, f x + (f' x) (y - x) + m / 2 * ‖y - x‖ ^ 2 ≤ f y,
      ∀ x ∈ s, ∀ y ∈ s, m * ‖x - y‖ ^ 2 ≤ (f' x - f' y) (x - y)] := by
  tfae_have 1 ↔ 2 := strongConvexOn_iff_convex
  tfae_have 1 ↔ 3 := strong_convex_iff_first_order_fderiv hf hs
  tfae_have 1 ↔ 4 := strong_convex_iff_lower_fderiv hf hs
  tfae_finish

end StrongConvexFDerivInner

section StrongConvexGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {f' : E → E} {s : Set E} {m : ℝ}

/-- First-order quadratic paraboloid characterization of `m`-strong convexity on a convex subset
`s` of a real Hilbert space (`HasGradientAt` form, valid for every real modulus `m : ℝ`):
`StrongConvexOn s m f` holds if and only if
`f x + ⟪f' x, y - x⟫_ℝ + m / 2 * ‖y - x‖ ^ 2 ≤ f y` for all `x, y ∈ s`. -/
theorem strong_convex_iff_first_order (hf : ∀ x ∈ s, HasGradientAt f (f' x) x)
    (hs : Convex ℝ s) :
    StrongConvexOn s m f ↔
      ∀ x ∈ s, ∀ y ∈ s, f x + ⟪f' x, y - x⟫_ℝ + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  simpa only [innerSL_apply_apply] using strong_convex_iff_first_order_fderiv
    (f' := fun x ↦ innerSL ℝ (f' x))
    (fun x hx ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf x hx)).hasFDerivWithinAt) hs

/-- Strong gradient monotonicity characterization of `m`-strong convexity on a convex subset `s` of
a real Hilbert space (`HasGradientAt` form, valid for every real modulus `m : ℝ`):
`StrongConvexOn s m f` holds if and only if `m * ‖x - y‖ ^ 2 ≤ ⟪f' x - f' y, x - y⟫_ℝ` for all
`x, y ∈ s`. -/
theorem strong_convex_iff_lower (hf : ∀ x ∈ s, HasGradientAt f (f' x) x)
    (hs : Convex ℝ s) :
    StrongConvexOn s m f ↔
      ∀ x ∈ s, ∀ y ∈ s, m * ‖x - y‖ ^ 2 ≤ ⟪f' x - f' y, x - y⟫_ℝ := by
  simpa only [innerSL_sub_apply] using strong_convex_iff_lower_fderiv
    (f' := fun x ↦ innerSL ℝ (f' x))
    (fun x hx ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf x hx)).hasFDerivWithinAt) hs

/-- Four-way `List.TFAE` characterization of `m`-strong convexity on a convex subset `s` of a real
Hilbert space in `HasGradientAt` form: `StrongConvexOn s m f`, convexity of
`x ↦ f x - m / 2 * ‖x‖ ^ 2` on `s`, the quadratic tangent lower bound, and `m`-strong gradient
monotonicity are equivalent. -/
theorem strongConvexOn_gradient_tfae (hf : ∀ x ∈ s, HasGradientAt f (f' x) x)
    (hs : Convex ℝ s) :
    List.TFAE [
      StrongConvexOn s m f,
      ConvexOn ℝ s (fun x ↦ f x - m / 2 * ‖x‖ ^ 2),
      ∀ x ∈ s, ∀ y ∈ s, f x + ⟪f' x, y - x⟫_ℝ + m / 2 * ‖y - x‖ ^ 2 ≤ f y,
      ∀ x ∈ s, ∀ y ∈ s, m * ‖x - y‖ ^ 2 ≤ ⟪f' x - f' y, x - y⟫_ℝ] := by
  tfae_have 1 ↔ 2 := strongConvexOn_iff_convex
  tfae_have 1 ↔ 3 := strong_convex_iff_first_order hf hs
  tfae_have 1 ↔ 4 := strong_convex_iff_lower hf hs
  tfae_finish

end StrongConvexGradient

/-! ### Lipschitz smooth functions and Baillon–Haddad equivalences (Section 6) -/

section LipschitzUpperBoundNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quadratic upper bound (`Descent Lemma`) on a convex subset `s` of a real normed space: if `f`
has Fréchet derivative `f'` within `s` at every point of `s` and `f'` is `l`-Lipschitz on `s`, then
`f y ≤ f x + (f' x) (y - x) + (l : ℝ) / 2 * ‖y - x‖ ^ 2` for all `x, y ∈ s`. -/
theorem lipschitzOnWith_upper_bound {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {s : Set E} {l : ℝ≥0}
    (hs : Convex ℝ s) (h₁ : ∀ z ∈ s, HasFDerivWithinAt f (f' z) s z)
    (h₂ : LipschitzOnWith l f' s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    f y ≤ f x + (f' x) (y - x) + (l : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  have hupp := tangent_paraboloid_le_of_fderiv_mono hs (m := -(l : ℝ)) (f := fun z ↦ -f z)
    (f' := fun z ↦ -f' z) (fun z hz ↦ (h₁ z hz).neg)
    (fun u hu v hv ↦ by
      have hlip : ‖f' u - f' v‖ ≤ (l : ℝ) * ‖u - v‖ := by
        simpa only [dist_eq_norm] using h₂.dist_le_mul u hu v hv
      have hpair : |(f' u - f' v) (u - v)| ≤ (l : ℝ) * ‖u - v‖ ^ 2 := by
        calc
          |(f' u - f' v) (u - v)| = ‖(f' u - f' v) (u - v)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖f' u - f' v‖ * ‖u - v‖ := ContinuousLinearMap.le_opNorm (f' u - f' v) (u - v)
          _ ≤ (l : ℝ) * ‖u - v‖ * ‖u - v‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
          _ = (l : ℝ) * ‖u - v‖ ^ 2 := by ring
      have hneg : (-f' u - -f' v) (u - v) = -((f' u - f' v) (u - v)) := by
        simp only [sub_apply, neg_apply]
        ring
      linarith [(abs_le.mp hpair).2, hneg]) hx hy
  simp only [neg_apply] at hupp
  linarith

/-- Global quadratic upper bound (`Descent Lemma`) in Fréchet-derivative (`HasFDerivAt`) form on a
real normed space: if `f` has Fréchet derivative `f'` everywhere and `f'` is `l`-Lipschitz, then
`f y ≤ f x + (f' x) (y - x) + (l : ℝ) / 2 * ‖y - x‖ ^ 2` for all `x, y : E`. -/
theorem lipschitz_continuous_upper_bound {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {l : ℝ≥0}
    (h₁ : ∀ x₁ : E, HasFDerivAt f (f' x₁) x₁) (h₂ : LipschitzWith l f') (x y : E) :
    f y ≤ f x + (f' x) (y - x) + (l : ℝ) / 2 * ‖y - x‖ ^ 2 :=
  lipschitzOnWith_upper_bound convex_univ (fun z _ ↦ (h₁ z).hasFDerivWithinAt)
    h₂.lipschitzOnWith (mem_univ x) (mem_univ y)

end LipschitzUpperBoundNormed

section LipschitzSmoothHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Global quadratic upper bound (`Descent Lemma`) in gradient (`HasGradientAt`) form on a real
Hilbert space: if `f` has gradient `f'` everywhere and `f'` is `l`-Lipschitz, then
`f y ≤ f x + ⟪f' x, y - x⟫_ℝ + (l : ℝ) / 2 * ‖y - x‖ ^ 2` for all `x, y : E`. -/
theorem lipschitz_continuous_upper_bound_gradient {f : E → ℝ} {f' : E → E} {l : ℝ≥0}
    (h₁ : ∀ x₁ : E, HasGradientAt f (f' x₁) x₁) (h₂ : LipschitzWith l f') (x y : E) :
    f y ≤ f x + ⟪f' x, y - x⟫_ℝ + (l : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  have hlip : LipschitzWith l (fun z : E ↦ InnerProductSpace.toDual ℝ E (f' z)) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [(InnerProductSpace.toDual ℝ E).isometry.dist_eq]
      exact h₂.dist_le_mul a b
  simpa only [InnerProductSpace.toDual_apply_apply] using
    lipschitz_continuous_upper_bound (fun z ↦ hasGradientAt_iff_hasFDerivAt.mp (h₁ z)) hlip x y

/-- Helper computing the gradient of `(c / 2) * ‖z‖ ^ 2 - f z` on a real Hilbert space. -/
private lemma hasGradientAt_half_mul_norm_sq_sub {f : E → ℝ} {f' : E → E} {x : E} (c : ℝ)
    (hx : HasGradientAt f (f' x) x) :
    HasGradientAt (fun z : E ↦ c / 2 * ‖z‖ ^ 2 - f z) (c • x - f' x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hq : HasFDerivAt (fun z : E ↦ c / 2 * ‖z‖ ^ 2) ((c / 2) • (2 • innerSL ℝ x)) x := by
    convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (c / 2) using 1
  refine (hq.sub (hasGradientAt_iff_hasFDerivAt_innerSL.mp hx)).congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, innerSL_apply_apply, inner_sub_left, real_inner_smul_left,
    nsmul_eq_mul, smul_eq_mul]
  ring

/-- **Baillon–Haddad cocoercivity equivalence** on an arbitrary real Hilbert space: for a convex
differentiable function `f : E → ℝ` with gradient `f'` and `0 < (l : ℝ)`, `f'` is `l`-Lipschitz if
and only if `1 / (l : ℝ) * ‖f' x - f' y‖ ^ 2 ≤ ⟪f' x - f' y, x - y⟫_ℝ` for all `x, y : E`. -/
theorem lower_iff_lipschitz {f : E → ℝ} {f' : E → E} {l : ℝ≥0}
    (h₁ : ∀ x, HasGradientAt f (f' x) x) (hfun : ConvexOn ℝ Set.univ f) (hl : (0 : ℝ) < l) :
    LipschitzWith l f' ↔
      ∀ x y : E, 1 / (l : ℝ) * ‖f' x - f' y‖ ^ 2 ≤ ⟪f' x - f' y, x - y⟫_ℝ := by
  constructor
  · intro hlip x y
    have hbh := baillon_haddad_of_convexOn_of_quad_upper_bound hl hfun
      (fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (h₁ z))
      (lipschitz_continuous_upper_bound_gradient h₁ hlip) x y
    have hdiv : ‖f' x - f' y‖ ^ 2 / (l : ℝ) ≤ ⟪f' x - f' y, x - y⟫_ℝ :=
      (div_le_iff₀ hl).mpr (by simpa only [mul_comm (l : ℝ)] using hbh)
    simpa only [one_div_mul_eq_div] using hdiv
  · intro hlow
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    by_cases h0 : ‖f' x - f' y‖ = 0
    · rw [h0]
      positivity
    · have hpos : 0 < ‖f' x - f' y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hcs : 1 / (l : ℝ) * ‖f' x - f' y‖ ^ 2 ≤ ‖f' x - f' y‖ * ‖x - y‖ :=
        (hlow x y).trans (real_inner_le_norm (f' x - f' y) (x - y))
      have hmul : (l : ℝ) * (1 / (l : ℝ) * ‖f' x - f' y‖ ^ 2) ≤
          (l : ℝ) * (‖f' x - f' y‖ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hcs hl.le
      have hlhs : (l : ℝ) * (1 / (l : ℝ) * ‖f' x - f' y‖ ^ 2) =
          ‖f' x - f' y‖ * ‖f' x - f' y‖ := by
        rw [← mul_assoc, mul_one_div_cancel hl.ne', one_mul, sq]
      exact le_of_mul_le_mul_right (by linarith) hpos

/-- **Quadratic-difference convexity characterization of `l`-smoothness** on an arbitrary real
Hilbert space: for a convex differentiable function `f : E → ℝ` with gradient `f'` and
`0 < (l : ℝ)`, `f'` is `l`-Lipschitz if and only if `x ↦ (l : ℝ) / 2 * ‖x‖ ^ 2 - f x` is convex on
`Set.univ`. -/
theorem lipschitz_iff_lnorm_sub_convex {f : E → ℝ} {f' : E → E} {l : ℝ≥0}
    (h₁ : ∀ x, HasGradientAt f (f' x) x) (hfun : ConvexOn ℝ Set.univ f) (hl : (0 : ℝ) < l) :
    LipschitzWith l f' ↔
      ConvexOn ℝ Set.univ (fun x ↦ (l : ℝ) / 2 * ‖x‖ ^ 2 - f x) := by
  have hψ_grad : ∀ z ∈ (Set.univ : Set E),
      HasGradientAt (fun x ↦ (l : ℝ) / 2 * ‖x‖ ^ 2 - f x) ((l : ℝ) • z - f' z) z :=
    fun z _ ↦ hasGradientAt_half_mul_norm_sq_sub (l : ℝ) (h₁ z)
  constructor
  · intro hlip
    rw [convex_first_order_condition_iff convex_univ hψ_grad]
    intro x _ y _
    have hub := lipschitz_continuous_upper_bound_gradient h₁ hlip x y
    have hnsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real x (y - x)
    rw [inner_sub_left, real_inner_smul_left, hnsq]
    linarith
  · intro hψ_conv
    have htan := (convex_first_order_condition_iff convex_univ hψ_grad).mp hψ_conv
    have hub : ∀ u v : E, f v ≤ f u + ⟪f' u, v - u⟫_ℝ + (l : ℝ) / 2 * ‖v - u‖ ^ 2 := by
      intro u v
      have htu := htan u (mem_univ u) v (mem_univ v)
      have hnsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real u (v - u)
      rw [inner_sub_left, real_inner_smul_left, hnsq] at htu
      linarith
    rw [lower_iff_lipschitz h₁ hfun hl]
    intro x y
    have hbh := baillon_haddad_of_convexOn_of_quad_upper_bound hl hfun
      (fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (h₁ z)) hub x y
    have hdiv : ‖f' x - f' y‖ ^ 2 / (l : ℝ) ≤ ⟪f' x - f' y, x - y⟫_ℝ :=
      (div_le_iff₀ hl).mpr (by simpa only [mul_comm (l : ℝ)] using hbh)
    simpa only [one_div_mul_eq_div] using hdiv

/-- Three-way `List.TFAE` characterization of `l`-smoothness for a convex differentiable potential
on an arbitrary real Hilbert space (`0 < (l : ℝ)`): `LipschitzWith l f'`, convexity of
`x ↦ (l : ℝ) / 2 * ‖x‖ ^ 2 - f x`, and `(1 / l)`-cocoercivity of `f'` are equivalent. -/
theorem convex_lipschitz_smooth_tfae {f : E → ℝ} {f' : E → E} {l : ℝ≥0}
    (h₁ : ∀ x, HasGradientAt f (f' x) x) (hfun : ConvexOn ℝ Set.univ f) (hl : (0 : ℝ) < l) :
    List.TFAE [
      LipschitzWith l f',
      ConvexOn ℝ Set.univ (fun x ↦ (l : ℝ) / 2 * ‖x‖ ^ 2 - f x),
      ∀ x y : E, 1 / (l : ℝ) * ‖f' x - f' y‖ ^ 2 ≤ ⟪f' x - f' y, x - y⟫_ℝ] := by
  tfae_have 1 ↔ 2 := lipschitz_iff_lnorm_sub_convex h₁ hfun hl
  tfae_have 1 ↔ 3 := lower_iff_lipschitz h₁ hfun hl
  tfae_finish

/-! ### Strong convexity and Lipschitz smoothness interpolation (Section 6, Lemma 2) -/

/-- **Unconditional division-free strong-convexity–smoothness interpolation inequality**: for any
real Hilbert space `E`, any real modulus `m : ℝ` (positive, zero, or negative), any `l : ℝ≥0`, and
any `m`-strongly convex differentiable potential `f : E → ℝ` with `l`-Lipschitz gradient `f'`,
`m * (l : ℝ) * ‖x - y‖ ^ 2 + ‖f' x - f' y‖ ^ 2 ≤ (m + (l : ℝ)) * ⟪f' x - f' y, x - y⟫_ℝ`
for all `x, y : E`. -/
theorem strong_convex_lipschitz_smooth_mul {f : E → ℝ} {f' : E → E} {m : ℝ} {l : ℝ≥0}
    (hsc : StrongConvexOn Set.univ m f) (hf : ∀ x, HasGradientAt f (f' x) x)
    (h₂ : LipschitzWith l f') (x y : E) :
    m * (l : ℝ) * ‖x - y‖ ^ 2 + ‖f' x - f' y‖ ^ 2 ≤
      (m + (l : ℝ)) * ⟪f' x - f' y, x - y⟫_ℝ := by
  have hfd : ∀ z : E, HasFDerivAt f (innerSL ℝ (f' z)) z :=
    fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf z)
  rcases lt_or_ge m (l : ℝ) with hml | hlm
  · let φ : E → ℝ := fun z ↦ f z - m / 2 * ‖z‖ ^ 2
    let g : E → E := fun z ↦ f' z - m • z
    have hφ_conv : ConvexOn ℝ Set.univ φ := strongConvexOn_iff_convex.mp hsc
    have hφ_fd : ∀ z : E, HasFDerivAt φ (innerSL ℝ (g z)) z :=
      fun z ↦ hasFDerivAt_sub_half_mul_norm_sq (hfd z)
    have hφ_ub : ∀ u v : E, φ v ≤ φ u + ⟪g u, v - u⟫_ℝ + ((l : ℝ) - m) / 2 * ‖v - u‖ ^ 2 := by
      intro u v
      have hfu := lipschitz_continuous_upper_bound_gradient hf h₂ u v
      have hnsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real u (v - u)
      have hgu : ⟪g u, v - u⟫_ℝ = ⟪f' u, v - u⟫_ℝ - m * ⟪u, v - u⟫_ℝ := by
        simp only [g, inner_sub_left, real_inner_smul_left]
      dsimp only [φ]
      rw [hnsq, hgu]
      linarith
    have hbh := baillon_haddad_of_convexOn_of_quad_upper_bound (sub_pos.mpr hml)
      hφ_conv hφ_fd hφ_ub x y
    have hg_sub : g x - g y = (f' x - f' y) - m • (x - y) := by
      simp only [g, smul_sub]
      abel
    have hmsq : ‖m • (x - y)‖ ^ 2 = m ^ 2 * ‖x - y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (m • (x - y)), real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    have hg_norm : ‖g x - g y‖ ^ 2 =
        ‖f' x - f' y‖ ^ 2 - 2 * m * ⟪f' x - f' y, x - y⟫_ℝ + m ^ 2 * ‖x - y‖ ^ 2 := by
      rw [hg_sub, norm_sub_sq_real, real_inner_smul_right, hmsq]
      ring
    have hg_in : ⟪g x - g y, x - y⟫_ℝ = ⟪f' x - f' y, x - y⟫_ℝ - m * ‖x - y‖ ^ 2 := by
      rw [hg_sub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [hg_norm, hg_in] at hbh
    have hexpand : ((l : ℝ) - m) * (⟪f' x - f' y, x - y⟫_ℝ - m * ‖x - y‖ ^ 2) =
        ((l : ℝ) - m) * ⟪f' x - f' y, x - y⟫_ℝ - m * (l : ℝ) * ‖x - y‖ ^ 2 +
          m ^ 2 * ‖x - y‖ ^ 2 := by ring
    rw [hexpand] at hbh
    linarith
  · by_cases hxy : x = y
    · subst hxy
      simp
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hmono : m * ‖x - y‖ ^ 2 ≤ ⟪f' x - f' y, x - y⟫_ℝ :=
        (strong_convex_iff_lower (fun z _ ↦ hf z) convex_univ).mp hsc x (mem_univ x) y (mem_univ y)
      have hlip : ‖f' x - f' y‖ ≤ (l : ℝ) * ‖x - y‖ := by
        simpa only [dist_eq_norm] using h₂.dist_le_mul x y
      have hcs : ⟪f' x - f' y, x - y⟫_ℝ ≤ (l : ℝ) * ‖x - y‖ ^ 2 := by
        calc
          ⟪f' x - f' y, x - y⟫_ℝ ≤ ‖f' x - f' y‖ * ‖x - y‖ :=
            real_inner_le_norm (f' x - f' y) (x - y)
          _ ≤ ((l : ℝ) * ‖x - y‖) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
          _ = (l : ℝ) * ‖x - y‖ ^ 2 := by ring
      have hml_le : m ≤ (l : ℝ) :=
        le_of_mul_le_mul_right (hmono.trans hcs) (sq_pos_of_pos hpos)
      have hml_eq : m = (l : ℝ) := le_antisymm hml_le hlm
      subst hml_eq
      have hl0 : 0 ≤ (l : ℝ) := NNReal.coe_nonneg l
      have hlip_sq : ‖f' x - f' y‖ ^ 2 ≤ (l : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
        have hnn : 0 ≤ (l : ℝ) * ‖x - y‖ := mul_nonneg hl0 (norm_nonneg _)
        nlinarith [norm_nonneg (f' x - f' y)]
      have h2l : 2 * (l : ℝ) ^ 2 * ‖x - y‖ ^ 2 ≤ ((l : ℝ) + (l : ℝ)) * ⟪f' x - f' y, x - y⟫_ℝ := by
        have hmul := mul_le_mul_of_nonneg_left hmono (add_nonneg hl0 hl0)
        linarith
      linarith

/-- **Divided strong-convexity–smoothness interpolation inequality under `0 < m + l`**: whenever
`f` is `m`-strongly convex on `Set.univ` with `l`-Lipschitz gradient `f'` and `0 < m + (l : ℝ)`,
`m * (l : ℝ) / (m + (l : ℝ)) * ‖x - y‖ ^ 2 + 1 / (m + (l : ℝ)) * ‖f' x - f' y‖ ^ 2 ≤
  ⟪f' x - f' y, x - y⟫_ℝ` for all `x, y : E`. -/
theorem strong_convex_lipschitz_smooth_of_add_pos {f : E → ℝ} {f' : E → E} {m : ℝ} {l : ℝ≥0}
    (hsc : StrongConvexOn Set.univ m f) (hf : ∀ x, HasGradientAt f (f' x) x)
    (h₂ : LipschitzWith l f') (hml : 0 < m + (l : ℝ)) (x y : E) :
    m * (l : ℝ) / (m + (l : ℝ)) * ‖x - y‖ ^ 2 +
      1 / (m + (l : ℝ)) * ‖f' x - f' y‖ ^ 2 ≤ ⟪f' x - f' y, x - y⟫_ℝ := by
  have hmul := strong_convex_lipschitz_smooth_mul hsc hf h₂ x y
  have hdiv : (m * (l : ℝ) * ‖x - y‖ ^ 2 + ‖f' x - f' y‖ ^ 2) / (m + (l : ℝ)) ≤
      ⟪f' x - f' y, x - y⟫_ℝ :=
    (div_le_iff₀ hml).mpr (by simpa only [mul_comm (m + (l : ℝ))] using hmul)
  have hlhs : m * (l : ℝ) / (m + (l : ℝ)) * ‖x - y‖ ^ 2 +
      1 / (m + (l : ℝ)) * ‖f' x - f' y‖ ^ 2 =
        (m * (l : ℝ) * ‖x - y‖ ^ 2 + ‖f' x - f' y‖ ^ 2) / (m + (l : ℝ)) := by ring
  rwa [hlhs]

/-- **Strong-convexity–smoothness interpolation inequality** (`0 ≤ m`, `0 < l`): for any
`m`-strongly convex differentiable function `f : E → ℝ` (`0 ≤ m`) with `l`-Lipschitz gradient `f'`
(`0 < (l : ℝ)`),
`m * (l : ℝ) / (m + (l : ℝ)) * ‖x - y‖ ^ 2 + 1 / (m + (l : ℝ)) * ‖f' x - f' y‖ ^ 2 ≤
  ⟪f' x - f' y, x - y⟫_ℝ` for all `x, y : E`. -/
theorem strong_convex_lipschitz_smooth {f : E → ℝ} {f' : E → E} {m : ℝ} {l : ℝ≥0}
    (hsc : StrongConvexOn Set.univ m f) (hf : ∀ x, HasGradientAt f (f' x) x)
    (h₂ : LipschitzWith l f') (hm : 0 ≤ m) (hl : (0 : ℝ) < l) (x y : E) :
    m * (l : ℝ) / (m + (l : ℝ)) * ‖x - y‖ ^ 2 +
      1 / (m + (l : ℝ)) * ‖f' x - f' y‖ ^ 2 ≤ ⟪f' x - f' y, x - y⟫_ℝ :=
  strong_convex_lipschitz_smooth_of_add_pos hsc hf h₂ (add_pos_of_nonneg_of_pos hm hl) x y

end LipschitzSmoothHilbert

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` witnesses -/

section ConcreteWitnesses

/-- Non-degenerate anisotropic quadratic witness `f(x) = (x 0) ^ 2 + 2 * (x 1) ^ 2` on
`EuclideanSpace ℝ (Fin 2)` with gradient `f'(x) = (2 * x 0, 4 * x 1)` and distinct moduli `m = 2`,
`l = 4`, verifying joint satisfiability of `StrongConvexOn`, `HasGradientAt`, and `LipschitzWith`
together with the interpolated coercivity inequality. -/
theorem anisotropic_quadratic_fin2_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + 2 * (x 1) ^ 2
    let f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![2 * x 0, 4 * x 1]
    StrongConvexOn Set.univ 2 f ∧
      (∀ x, HasGradientAt f (f' x) x) ∧
      LipschitzWith 4 f' ∧
      ∀ x y : EuclideanSpace ℝ (Fin 2),
        (2 : ℝ) * 4 / (2 + 4) * ‖x - y‖ ^ 2 + 1 / (2 + 4) * ‖f' x - f' y‖ ^ 2 ≤
          ⟪f' x - f' y, x - y⟫_ℝ := by
  intro f f'
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), HasGradientAt f (f' x) x := by
    intro x
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hfd := (hp0.pow 2).add ((hp1.pow 2).const_mul 2)
    refine hfd.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two, f', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, PiLp.proj_apply, smul_eq_mul]
    ring
  have hsc : StrongConvexOn Set.univ 2 f := by
    rw [strong_convex_iff_lower (fun z _ ↦ hgrad z) convex_univ]
    intro x _ y _
    rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, star_trivial,
      dotProduct, f', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (x 1 - y 1)]
  have hlip : LipschitzWith 4 f' := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, NNReal.coe_ofNat, f',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (x 0 - y 0)]
  refine ⟨hsc, hgrad, hlip, fun x y ↦ ?_⟩
  simpa only [NNReal.coe_ofNat] using
    strong_convex_lipschitz_smooth hsc hgrad hlip (by norm_num) (by norm_num : (0 : ℝ) < (4 : ℝ≥0))
      x y

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` showing that `0 < m + (l : ℝ)` cannot be omitted
when dividing `strong_convex_lipschitz_smooth_mul` by `m + (l : ℝ)`: for `f = 0`, `f' = 0`,
`m = -2`, and `l = 1`, `StrongConvexOn Set.univ (-2) f`, `∀ x, HasGradientAt f (f' x) x`,
`LipschitzWith 1 f'`, and `0 < (1 : ℝ≥0)` all hold, yet at `x = (1, 0)` and `y = 0` the divided
inequality fails (`2 ≤ 0`). -/
theorem strong_convex_lipschitz_smooth_neg_modulus_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    StrongConvexOn Set.univ (-2) f ∧
      (∀ x, HasGradientAt f (f' x) x) ∧
      LipschitzWith 1 f' ∧
      (0 : ℝ) < (1 : ℝ≥0) ∧
      ∃ x y : EuclideanSpace ℝ (Fin 2),
        ¬((-2 : ℝ) * (1 : ℝ≥0) / (-2 + (1 : ℝ≥0)) * ‖x - y‖ ^ 2 +
            1 / (-2 + (1 : ℝ≥0)) * ‖f' x - f' y‖ ^ 2 ≤ ⟪f' x - f' y, x - y⟫_ℝ) := by
  intro f f'
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), HasGradientAt f (f' x) x :=
    fun x ↦ hasGradientAt_const x 0
  have hsc : StrongConvexOn Set.univ (-2) f := by
    rw [strong_convex_iff_lower (fun z _ ↦ hgrad z) convex_univ]
    intro x _ y _
    simp only [f', sub_self, inner_zero_left]
    nlinarith [sq_nonneg ‖x - y‖]
  refine ⟨hsc, hgrad, LipschitzWith.const' 0, by norm_num,
    WithLp.toLp 2 ![1, 0], 0, ?_⟩
  rw [sub_zero, PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, f', sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, inner_zero_left, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, NNReal.coe_one]
  norm_num

end ConcreteWitnesses

end Papers.arxiv_2403_11437
