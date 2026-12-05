module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, "On Hollenbeck-Verbitsky
   conjecture for $4/3 < p < 2$ and reverse Riesz-type inequalities for $2<p<4$",
   arXiv:2408.17093, https://arxiv.org/abs/2408.17093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17093.DirectRieszSecondCase
public import Papers.arxiv_2408_17093.ReverseRieszFirstCase

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Reverse Riesz Lemmas 5–6, Boundary Reduction, and Second Case (`2 < p < 4`)

Formalizes the Section 3 endpoint bounds (`hvF_zero_nonpos`, `hvF_one_nonpos`) and critical-point
reduction (`hvF_nonpos_of_hvF1_hvF2`), monotonicity of `hvF2` (`hvF2_antitoneOn_gt_two`), Lemma 5
(`hvPhi2_trig_concaveOn` on `[4/3, 2]`), Lemma 6 (`hvPhi2_exp_convexOn` on `[4/3, 2]`), the
upper bounds on `[8/5, 2]` and `[4/3, 8/5]`, and the full one-variable reverse-Riesz boundary
inequality `hvF_nonpos_of_mem_Ioo` for `2 < p < 4` and `r ∈ [0, 1]`.

## Main declarations

* `Papers.arxiv_2408_17093.hvF_zero_nonpos`, `Papers.arxiv_2408_17093.hvF_one_nonpos`,
  `Papers.arxiv_2408_17093.hvF_nonpos_of_hvF1_hvF2`: Section 3 boundary values and reduction.
* `Papers.arxiv_2408_17093.hvF2_antitoneOn_gt_two`,
  `Papers.arxiv_2408_17093.hvF2_half_nonpos_iff_hvPhi2_nonpos`: monotonicity of `hvF2` on
  `[1/2, 1)` and reduction to `hvPhi2`.
* `Papers.arxiv_2408_17093.hvPhi2_trig_concaveOn`: Lemma 5.
* `Papers.arxiv_2408_17093.hvPhi2_exp_convexOn`: Lemma 6.
* `Papers.arxiv_2408_17093.hvPhi2_nonpos`, `Papers.arxiv_2408_17093.hvF2_nonpos_of_mem_Ico`,
  `Papers.arxiv_2408_17093.hvF_nonpos_of_mem_Ioo`: nonpositivity of `hvPhi2`, `hvF2`, and `hvF`.

## Source correspondence

Corresponds to
`Riesz-inequalities-and-reverse-Riesz-inequalities.tex`
(as retrieved, `arXiv:2408.17093`), Section 3 (L579–585), Subsection 3.2 (L703–739), Lemma 5
(L740–757), and Lemma 6 (L758–775), under standard Lean axioms.

## Source notes

In the source TeX, line 719 prints `+ s \log 2` in `\varphi_2(s)` instead of `- s \log 2` (which
vanishes at `s = 2` and matches `F_2(1/2)` and the subsequent bounds on `[8/5, 2]` and
`[4/3, 8/5]`), line 737 prints `[4/3, 5/8]` for `[4/3, 8/5]`, and line 749 prints `\varphi''(t)`
for `\varphi''(s)`. All formal statements below use the exact corrected expressions matching
`hvPhi2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_17093

/-! ### Elementary Numeric and Convexity Helpers -/

private lemma log_four_eq' : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num

private lemma two_lt_two_rpow' {s : ℝ} (hs : 1 < s) : 2 < (2 : ℝ) ^ s := by
  simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs

private lemma hasDerivAt_two_rpow' (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ x) (2 ^ s * Real.log 2) s := by
  have h := ((hasDerivAt_id s).const_mul (Real.log 2)).exp
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_ <;>
    simp [Real.rpow_def_of_pos zero_lt_two, mul_comm]

private lemma hasDerivAt_pi_div_two_mul' {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.pi / (2 * x)) (-Real.pi / (2 * s ^ 2)) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
  exact ((hasDerivAt_const s Real.pi).div h1 (mul_ne_zero two_ne_zero hs)).congr_deriv (by ring)

private lemma hasDerivAt_pi_div' {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.pi / x) (-Real.pi / s ^ 2) s :=
  ((hasDerivAt_const s Real.pi).div (hasDerivAt_id s) hs).congr_deriv
    (by simp only [id_eq]; ring)

private lemma convex_nonpos_of_endpoints {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hab : a < b) (hx : x ∈ Set.Icc a b)
    (ha : f a ≤ 0) (hb : f b ≤ 0) : f x ≤ 0 := by
  let t : ℝ := (x - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hab)).mpr (by linarith [hx.2]))
  have hcomb : (1 - t) * a + t * b = x := by dsimp [t]; field_simp [(sub_pos.mpr hab).ne']; ring
  have hfx := hf.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ ht1 ht0 (by ring)
  simp only [smul_eq_mul, hcomb] at hfx
  exact le_trans hfx (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht1 ha)
    (mul_nonpos_of_nonneg_of_nonpos ht0 hb))

private lemma concave_nonneg_of_endpoints' {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (hab : a < b) (hx : x ∈ Set.Icc a b)
    (ha : 0 ≤ f a) (hb : 0 ≤ f b) : 0 ≤ f x := by
  let t : ℝ := (x - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hab)).mpr (by linarith [hx.2]))
  have hcomb : (1 - t) * a + t * b = x := by dsimp [t]; field_simp [(sub_pos.mpr hab).ne']; ring
  have hfx := hf.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ ht1 ht0 (by ring)
  simp only [smul_eq_mul, hcomb] at hfx
  exact le_trans (add_nonneg (mul_nonneg ht1 ha) (mul_nonneg ht0 hb)) hfx

private lemma le_tangent_of_antitoneOn_deriv {a b s₀ x : ℝ} {f f' : ℝ → ℝ}
    (hs₀ : s₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hd : ∀ u ∈ Set.Icc a b, HasDerivAt f (f' u) u)
    (hanti : AntitoneOn f' (Set.Icc a b)) :
    f x ≤ f s₀ + f' s₀ * (x - s₀) := by
  let g : ℝ → ℝ := fun u ↦ f u - (f s₀ + f' s₀ * (u - s₀))
  have hgd : ∀ u ∈ Set.Icc a b, HasDerivAt g (f' u - f' s₀) u := fun u hu ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ f s₀ + f' s₀ * (y - s₀)) (f' s₀) u := by
      simpa using (((hasDerivAt_id u).sub_const s₀).const_mul (f' s₀)).const_add (f s₀)
    exact (hd u hu).sub hlin
  by_cases hxs : x ≤ s₀
  · have hmono : MonotoneOn g (Set.Icc a s₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a s₀)
        (fun u hu ↦ (hgd u ⟨hu.1, hu.2.trans hs₀.2⟩).continuousAt.continuousWithinAt)
        (fun u hu ↦
          (hgd u
            ⟨(interior_subset hu).1, (interior_subset hu).2.trans hs₀.2⟩
          ).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          have hum := interior_subset hu
          rw [(hgd u ⟨hum.1, hum.2.trans hs₀.2⟩).deriv]
          exact sub_nonneg.mpr (hanti ⟨hum.1, hum.2.trans hs₀.2⟩ hs₀ hum.2)
    have hg := hmono ⟨hx.1, hxs⟩ ⟨hs₀.1, le_rfl⟩ hxs
    have hgs0 : g s₀ = 0 := by simp [g]
    rw [hgs0] at hg; dsimp only [g] at hg; linarith
  · have hsx : s₀ ≤ x := le_of_not_ge hxs
    have hanti_g : AntitoneOn g (Set.Icc s₀ b) :=
      antitoneOn_of_deriv_nonpos (convex_Icc s₀ b)
        (fun u hu ↦ (hgd u ⟨hs₀.1.trans hu.1, hu.2⟩).continuousAt.continuousWithinAt)
        (fun u hu ↦
          (hgd u
            ⟨hs₀.1.trans (interior_subset hu).1, (interior_subset hu).2⟩
          ).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          have hum := interior_subset hu
          rw [(hgd u ⟨hs₀.1.trans hum.1, hum.2⟩).deriv]
          exact sub_nonpos.mpr (hanti hs₀ ⟨hs₀.1.trans hum.1, hum.2⟩ hum.1)
    have hg := hanti_g ⟨le_rfl, hs₀.2⟩ ⟨hsx, hx.2⟩ hsx
    have hgs0 : g s₀ = 0 := by simp [g]
    rw [hgs0] at hg; dsimp only [g] at hg; linarith

/-! ### Section 3 Boundary Values (`hvF 0 ≤ 0`, `hvF 1 ≤ 0`) and Critical-Point Reduction -/

private def hvZeroRevAux (x : ℝ) : ℝ :=
  Real.log (Real.cos x) + (2 * Real.log 2 / Real.pi) * x

/-- Boundary inequality `F(0) ≤ 0` for `2 < p < 4` and `s = rieszConjExp p`. -/
theorem hvF_zero_nonpos {p s : ℝ} (hp : p ∈ Set.Ioo (2 : ℝ) 4) (hs : s = rieszConjExp p) :
    hvF 0 p s ≤ 0 := by
  have hp1 : 1 < p := by linarith [hp.1]
  have hp0 : 0 < p := by linarith
  have hs_pos : 0 < s := by
    rw [hs]; linarith [rieszConjExp_mem_Ioo_four_thirds_two hp.1 hp.2]
  have hps : p / s = p - 1 := by
    rw [hs]; exact div_rieszConjExp_eq_sub_one hp0.ne' hp1.ne'
  have hd1 : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 4),
      HasDerivAt hvZeroRevAux (-Real.tan x + 2 * Real.log 2 / Real.pi) x := fun x hx ↦ by
    have hcos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], by linarith [Real.pi_pos, hx.2]⟩
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (Real.cos u)) (-Real.tan x) x := by
      refine ((Real.hasDerivAt_cos x).log hcos.ne').congr_deriv ?_
      rw [Real.tan_eq_sin_div_cos, neg_div]
    have h2 : HasDerivAt (fun u : ℝ ↦ (2 * Real.log 2 / Real.pi) * u)
        (2 * Real.log 2 / Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.log 2 / Real.pi)
    exact h1.add h2
  have hd2 : ∀ x ∈ interior (Set.Icc (0 : ℝ) (Real.pi / 4)),
      HasDerivAt (deriv hvZeroRevAux) (-(Real.cos x ^ 2)⁻¹) x := fun x hx ↦ by
    rw [interior_Icc] at hx
    have hcos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], by linarith [Real.pi_pos, hx.2]⟩
    have htan_d : HasDerivAt (fun u : ℝ ↦ -Real.tan u + 2 * Real.log 2 / Real.pi)
        (-(1 / Real.cos x ^ 2)) x := by
      simpa using ((Real.hasDerivAt_tan hcos.ne').neg.add_const (2 * Real.log 2 / Real.pi))
    refine (htan_d.congr_of_eventuallyEq ?_).congr_deriv (by rw [one_div])
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hd1 y ⟨hy.1.le, hy.2.le⟩).deriv
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) (Real.pi / 4)) hvZeroRevAux := by
    refine concaveOn_of_deriv2_nonpos (convex_Icc _ _)
      (fun x hx ↦ (hd1 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd1 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hd2 x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    change deriv (deriv hvZeroRevAux) x ≤ 0
    rw [(hd2 x hx).deriv]
    exact neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg _))
  have h0 : hvZeroRevAux 0 = 0 := by simp [hvZeroRevAux]
  have hpi4 : hvZeroRevAux (Real.pi / 4) = 0 := by
    simp only [hvZeroRevAux, Real.cos_pi_div_four]
    have hsq : (Real.sqrt 2 / 2) ^ (2 : ℕ) = (2 : ℝ)⁻¹ := by
      rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hlog : 2 * Real.log (Real.sqrt 2 / 2) = -Real.log 2 := by
      rw [show (2 : ℝ) * Real.log (Real.sqrt 2 / 2) =
        ((2 : ℕ) : ℝ) * Real.log (Real.sqrt 2 / 2) by norm_num, ← Real.log_pow, hsq, Real.log_inv]
    have hpi : 2 * Real.log 2 / Real.pi * (Real.pi / 4) = Real.log 2 / 2 := by
      field_simp [Real.pi_ne_zero]; norm_num
    linarith
  have hx_mem : Real.pi / (2 * p) ∈ Set.Icc (0 : ℝ) (Real.pi / 4) :=
    ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      (by nlinarith [Real.pi_pos, hp.1])⟩
  have hx_nonneg : 0 ≤ hvZeroRevAux (Real.pi / (2 * p)) :=
    concave_nonneg_of_endpoints' hconc (by positivity) hx_mem h0.ge hpi4.ge
  have hlog_bound : 0 ≤ p * Real.log (Real.cos (Real.pi / (2 * p))) + Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_left hx_nonneg hp0.le
    simp only [hvZeroRevAux, mul_zero] at hmul
    have hid : p * (2 * Real.log 2 / Real.pi * (Real.pi / (2 * p))) = Real.log 2 := by
      field_simp [Real.pi_ne_zero, hp0.ne']
    linarith
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * p)) := cos_pi_div_two_mul_pos hp1
  have hexp : 1 ≤ 2 * Real.cos (Real.pi / (2 * p)) ^ p := by
    have h1 := Real.exp_le_exp.mpr hlog_bound
    rwa [Real.exp_zero, Real.exp_add, Real.exp_log zero_lt_two, mul_comm p _,
      ← Real.rpow_def_of_pos hcos_pos, mul_comm _ (2 : ℝ)] at h1
  simp only [hvF_apply, Real.zero_rpow hs_pos.ne', add_zero, mul_one,
    Real.one_rpow, Real.sqrt_zero, zero_div, Real.zero_rpow hp0.ne', zero_mul, sub_zero, hps]
  have hpow : ((1 : ℝ) / 2) ^ (p - 1) = 2 / (2 : ℝ) ^ p := by
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
      show -(p - 1) = 1 - p by ring, Real.rpow_sub zero_lt_two, Real.rpow_one]
  rw [hpow]
  have hden : 0 < (2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two p) (Real.rpow_pos_of_pos hcos_pos p)
  rw [neg_add_eq_sub, sub_nonpos, div_le_div_iff₀ hden (Real.rpow_pos_of_pos zero_lt_two p)]
  nlinarith [Real.rpow_pos_of_pos zero_lt_two p]

private def hvOneRevNum (θ : ℝ) : ℝ :=
  (2 - Real.pi) + 2 * Real.cos θ - (Real.pi - 2) * Real.sin θ + θ * (Real.sin θ - Real.cos θ)

private def hvOneRevNumDeriv (θ : ℝ) : ℝ :=
  -Real.sin θ - (Real.pi - 1) * Real.cos θ + θ * (Real.cos θ + Real.sin θ)

private lemma hvOneRevNum_nonpos {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 4) (Real.pi / 2)) :
    hvOneRevNum θ ≤ 0 := by
  have hd1 : ∀ u : ℝ, HasDerivAt hvOneRevNum (hvOneRevNumDeriv u) u := fun u ↦ by
    have h1 := ((hasDerivAt_const u (2 - Real.pi)).add
      ((Real.hasDerivAt_cos u).const_mul 2)).sub
      ((Real.hasDerivAt_sin u).const_mul (Real.pi - 2))
    have h2 := (hasDerivAt_id u).mul ((Real.hasDerivAt_sin u).sub (Real.hasDerivAt_cos u))
    refine ((h1.add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [hvOneRevNum])).congr_deriv ?_
    simp only [Pi.sub_apply, hvOneRevNumDeriv, id_eq]; ring
  have hd2 : ∀ u : ℝ,
      HasDerivAt hvOneRevNumDeriv ((Real.pi - u) * Real.sin u + u * Real.cos u) u := fun u ↦ by
    have h1 := ((Real.hasDerivAt_sin u).neg).sub ((Real.hasDerivAt_cos u).const_mul (Real.pi - 1))
    have h2 := (hasDerivAt_id u).mul ((Real.hasDerivAt_cos u).add (Real.hasDerivAt_sin u))
    refine ((h1.add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [hvOneRevNumDeriv])).congr_deriv ?_
    simp only [Pi.add_apply, id_eq]; ring
  have hconv : ConvexOn ℝ (Set.Icc (Real.pi / 4) (Real.pi / 2)) hvOneRevNum := by
    have hd2' : ∀ u ∈ interior (Set.Icc (Real.pi / 4) (Real.pi / 2)),
        HasDerivAt (deriv hvOneRevNum) ((Real.pi - u) * Real.sin u + u * Real.cos u) u :=
      fun u _ ↦ (hd2 u).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (hd1 y).deriv)
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _)
      (fun u _ ↦ (hd1 u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hd1 u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hd2' u hu).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    change 0 ≤ deriv (deriv hvOneRevNum) u
    rw [(hd2' u hu).deriv, interior_Icc] at *
    have hsin : 0 ≤ Real.sin u :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos, hu.1])
        (by linarith [Real.pi_pos, hu.2])
    have hcos : 0 ≤ Real.cos u :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hu.1], hu.2.le⟩
    exact add_nonneg (mul_nonneg (by linarith [Real.pi_pos, hu.2]) hsin)
      (mul_nonneg (by linarith [Real.pi_pos, hu.1]) hcos)
  have ha : hvOneRevNum (Real.pi / 4) ≤ 0 := by
    simp only [hvOneRevNum, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsqrt2 : Real.sqrt 2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [Real.pi_gt_d4, Real.pi_lt_d4]
  have hb : hvOneRevNum (Real.pi / 2) ≤ 0 := by
    simp only [hvOneRevNum, Real.cos_pi_div_two, Real.sin_pi_div_two]
    linarith [Real.pi_gt_three]
  exact convex_nonpos_of_endpoints hconv (by linarith [Real.pi_pos]) hθ ha hb

private def hvOneRevAux (x : ℝ) : ℝ :=
  2 * x * Real.log (Real.cos x + Real.sin x) + (Real.pi - 2 * x) * Real.log (Real.cos x)

private def hvOneRevAuxDeriv (x : ℝ) : ℝ :=
  2 * Real.log (Real.cos x + Real.sin x) +
    2 * x * (Real.cos x - Real.sin x) / (Real.cos x + Real.sin x) -
    2 * Real.log (Real.cos x) - (Real.pi - 2 * x) * Real.tan x

private lemma hasDerivAt_hvOneRevAux {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt hvOneRevAux (hvOneRevAuxDeriv x) x := by
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
  have hsin : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [Real.pi_pos, hx.2])
  have hcs : 0 < Real.cos x + Real.sin x := add_pos hcos hsin
  have h1 := ((hasDerivAt_id x).const_mul 2).mul
    (((Real.hasDerivAt_cos x).add (Real.hasDerivAt_sin x)).log hcs.ne')
  have h2 := ((hasDerivAt_id x).const_mul 2 |>.const_sub Real.pi).mul
    ((Real.hasDerivAt_cos x).log hcos.ne')
  refine ((h1.add h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by
      simp [Pi.add_apply, Pi.mul_apply, hvOneRevAux])).congr_deriv ?_
  simp only [Pi.add_apply, hvOneRevAuxDeriv, id_eq, Real.tan_eq_sin_div_cos]; ring

private lemma hasDerivAt_hvOneRevAuxDeriv {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt hvOneRevAuxDeriv
      (hvOneRevNum (2 * x) / (Real.cos x ^ 2 * (1 + Real.sin (2 * x)))) x := by
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
  have hsin : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [Real.pi_pos, hx.2])
  have hcs : 0 < Real.cos x + Real.sin x := add_pos hcos hsin
  have h1 := (((Real.hasDerivAt_cos x).add (Real.hasDerivAt_sin x)).log hcs.ne').const_mul 2
  have hnum := ((hasDerivAt_id x).const_mul 2).mul
    ((Real.hasDerivAt_cos x).sub (Real.hasDerivAt_sin x))
  have hden := (Real.hasDerivAt_cos x).add (Real.hasDerivAt_sin x)
  have h2 := hnum.div hden hcs.ne'
  have h3 := ((Real.hasDerivAt_cos x).log hcos.ne').const_mul 2
  have h4 := ((hasDerivAt_id x).const_mul 2 |>.const_sub Real.pi).mul
    (Real.hasDerivAt_tan hcos.ne')
  refine ((((h1.add h2).sub h3).sub h4).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by
      simp [Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.mul_apply, hvOneRevAuxDeriv])).congr_deriv
    ?_
  have h1sin : 1 + Real.sin (2 * x) = (Real.cos x + Real.sin x) ^ 2 := by
    rw [Real.sin_two_mul]; linear_combination -Real.sin_sq_add_cos_sq x
  have hcos2 : Real.cos (2 * x) = Real.cos x ^ 2 - Real.sin x ^ 2 := Real.cos_two_mul' x
  simp only [hvOneRevNum, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq,
    Real.tan_eq_sin_div_cos]
  rw [h1sin, hcos2, Real.sin_two_mul]
  field_simp [hcs.ne', hcos.ne']
  linear_combination
    (4 * Real.cos x * (Real.cos x + Real.sin x) - 4 * x * Real.cos x ^ 2 +
      2 - Real.pi) * Real.sin_sq_add_cos_sq x

/-- Boundary inequality `F(1) ≤ 0` for `2 < p < 4` and `s = rieszConjExp p`. -/
theorem hvF_one_nonpos {p s : ℝ} (hp : p ∈ Set.Ioo (2 : ℝ) 4) (hs : s = rieszConjExp p) :
    hvF 1 p s ≤ 0 := by
  have hp1 : 1 < p := by linarith [hp.1]
  have hp0 : 0 < p := by linarith
  have hs_ne : s ≠ 0 := by
    rw [hs]; linarith [rieszConjExp_mem_Ioo_four_thirds_two hp.1 hp.2]
  let x : ℝ := Real.pi / (2 * p)
  have hx_mem : x ∈ Set.Ioo (Real.pi / 8) (Real.pi / 4) :=
    ⟨(div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [Real.pi_pos, hp.2]),
     (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [Real.pi_pos, hp.1])⟩
  have hsub : ∀ u ∈ Set.Icc (Real.pi / 8) (Real.pi / 4),
      u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := fun u hu ↦
    ⟨by linarith [Real.pi_pos, hu.1], by linarith [Real.pi_pos, hu.2]⟩
  have hconc : ConcaveOn ℝ (Set.Icc (Real.pi / 8) (Real.pi / 4)) hvOneRevAux := by
    have hd2 : ∀ u ∈ interior (Set.Icc (Real.pi / 8) (Real.pi / 4)),
        HasDerivAt (deriv hvOneRevAux)
          (hvOneRevNum (2 * u) / (Real.cos u ^ 2 * (1 + Real.sin (2 * u)))) u := fun u hu ↦ by
      have hu' := hsub u (interior_subset hu)
      refine (hasDerivAt_hvOneRevAuxDeriv hu').congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hu'] with y hy
      exact (hasDerivAt_hvOneRevAux hy).deriv
    refine concaveOn_of_deriv2_nonpos (convex_Icc _ _)
      (fun u hu ↦ (hasDerivAt_hvOneRevAux (hsub u hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hasDerivAt_hvOneRevAux
        (hsub u (interior_subset hu))).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hd2 u hu).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    change deriv (deriv hvOneRevAux) u ≤ 0
    rw [(hd2 u hu).deriv, interior_Icc] at *
    have h2u : 2 * u ∈ Set.Icc (Real.pi / 4) (Real.pi / 2) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hsin2 : 0 ≤ Real.sin (2 * u) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos, hu.1])
        (by linarith [Real.pi_pos, hu.2])
    exact div_nonpos_of_nonpos_of_nonneg (hvOneRevNum_nonpos h2u)
      (mul_nonneg (sq_nonneg _) (by linarith))
  have ha : 0 ≤ hvOneRevAux (Real.pi / 8) := by
    simp only [hvOneRevAux]
    have hcos_pos : 0 < Real.cos (Real.pi / 8) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin_pos : 0 < Real.sin (Real.pi / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hcs_pos : 0 < Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8) := add_pos hcos_pos hsin_pos
    have h2m_nonneg : 0 ≤ 2 - Real.sqrt 2 := by
      have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hcos_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
      rw [Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by positivity)]; norm_num
    have hsc : Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = Real.sqrt 2 / 4 := by
      have h := Real.sin_two_mul (Real.pi / 8)
      rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
      linarith
    have hprod : (Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8)) * Real.cos (Real.pi / 8) ^ 3 =
        (4 + 3 * Real.sqrt 2) / 8 := by
      have h1 : (Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8)) * Real.cos (Real.pi / 8) =
          (1 + Real.sqrt 2) / 2 := by
        calc (Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8)) * Real.cos (Real.pi / 8)
            = Real.cos (Real.pi / 8) ^ 2 + Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) := by
              ring
          _ = (2 + Real.sqrt 2) / 4 + Real.sqrt 2 / 4 := by rw [hcos_sq, hsc]
          _ = (1 + Real.sqrt 2) / 2 := by ring
      calc (Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8)) * Real.cos (Real.pi / 8) ^ 3
          = ((Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8)) * Real.cos (Real.pi / 8)) *
              Real.cos (Real.pi / 8) ^ 2 := by ring
        _ = (1 + Real.sqrt 2) / 2 * ((2 + Real.sqrt 2) / 4) := by rw [h1, hcos_sq]
        _ = (4 + 3 * Real.sqrt 2 + (Real.sqrt 2 ^ 2 - 2)) / 8 := by ring
        _ = (4 + 3 * Real.sqrt 2) / 8 := by rw [Real.sq_sqrt zero_le_two]; ring
    have hrew :
        2 * (Real.pi / 8) * Real.log (Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8)) +
          (Real.pi - 2 * (Real.pi / 8)) * Real.log (Real.cos (Real.pi / 8)) =
        (Real.pi / 4) * Real.log ((4 + 3 * Real.sqrt 2) / 8) := by
      rw [← hprod, Real.log_mul hcs_pos.ne' (pow_pos hcos_pos 3).ne', Real.log_pow]
      push_cast; ring
    have hsqrt2_gt : 1.4142 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [hrew]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hb : 0 ≤ hvOneRevAux (Real.pi / 4) := by
    simp only [hvOneRevAux, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hmul : 2 * (Real.pi / 4) * Real.log (Real.sqrt 2 / 2 + Real.sqrt 2 / 2) +
        (Real.pi - 2 * (Real.pi / 4)) * Real.log (Real.sqrt 2 / 2) =
        (Real.pi / 2) * Real.log (Real.sqrt 2 * (Real.sqrt 2 / 2)) := by
      rw [Real.log_mul (by positivity) (by positivity)]
      ring_nf
    rw [hmul, show Real.sqrt 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 ^ 2 / 2 by ring,
      Real.sq_sqrt zero_le_two, div_self two_ne_zero, Real.log_one, mul_zero]
  have hx_nonneg : 0 ≤ hvOneRevAux x :=
    concave_nonneg_of_endpoints' hconc (by linarith [Real.pi_pos]) ⟨hx_mem.1.le, hx_mem.2.le⟩ ha hb
  have hcos_pos : 0 < Real.cos x := cos_pi_div_two_mul_pos hp1
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos, hx_mem.2])
  have hcs_pos : 0 < Real.cos x + Real.sin x := add_pos hcos_pos hsin_pos
  have h_prod_ge : 1 ≤ (Real.cos x + Real.sin x) * Real.cos x ^ (p - 1) := by
    have hlog_ge : 0 ≤ Real.log ((Real.cos x + Real.sin x) * Real.cos x ^ (p - 1)) := by
      rw [Real.log_mul hcs_pos.ne' (Real.rpow_pos_of_pos hcos_pos _).ne', Real.log_rpow hcos_pos]
      have hp_id : 2 * x * (p - 1) = Real.pi - 2 * x := by dsimp [x]; field_simp [hp0.ne']
      have hmul : 2 * x * (Real.log (Real.cos x + Real.sin x) + (p - 1) * Real.log (Real.cos x)) =
          hvOneRevAux x := by
        simp only [hvOneRevAux]; linear_combination Real.log (Real.cos x) * hp_id
      have h2x_pos : 0 < 2 * x := by positivity
      nlinarith
    have h1 := Real.exp_le_exp.mpr hlog_ge
    rwa [Real.exp_zero, Real.exp_log (mul_pos hcs_pos (Real.rpow_pos_of_pos hcos_pos _))] at h1
  have h_tan_ge : (Real.cos x ^ p)⁻¹ ≤ 1 + Real.tan x := by
    rw [Real.tan_eq_sin_div_cos, one_add_div hcos_pos.ne', inv_eq_one_div,
      div_le_iff₀ (Real.rpow_pos_of_pos hcos_pos p)]
    have hpow : Real.cos x ^ (p - 1) = Real.cos x ^ p / Real.cos x := by
      rw [Real.rpow_sub hcos_pos, Real.rpow_one]
    rw [hpow] at h_prod_ge
    linarith [show (Real.cos x + Real.sin x) / Real.cos x * Real.cos x ^ p =
      (Real.cos x + Real.sin x) * (Real.cos x ^ p / Real.cos x) by ring]
  simp only [hvF_apply, Real.one_rpow, Real.sqrt_one]
  have hterm1 : ((1 + (1 : ℝ)) / (2 * (1 + 1) ^ s)) ^ (p / s) = 1 / (2 : ℝ) ^ p := by
    have h2s_ne : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two s).ne'
    have hbase : (1 + (1 : ℝ)) / (2 * (1 + 1) ^ s) = (2 : ℝ) ^ (-s) := by
      rw [one_add_one_eq_two, Real.rpow_neg zero_le_two]; field_simp [h2s_ne]
    rw [hbase, ← Real.rpow_mul zero_le_two,
      show -s * (p / s) = -p by field_simp [hs_ne], Real.rpow_neg zero_le_two, inv_eq_one_div]
  have hterm3 : ((1 : ℝ) / (1 + 1)) ^ p = 1 / (2 : ℝ) ^ p := by
    rw [show (1 : ℝ) / (1 + 1) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two, inv_eq_one_div]
  rw [hterm1, hterm3]
  have hcalc : -(1 / (2 : ℝ) ^ p) + 1 / (2 ^ p * Real.cos x ^ p) - 1 / (2 : ℝ) ^ p * Real.tan x =
      (1 / (2 : ℝ) ^ p) * ((Real.cos x ^ p)⁻¹ - (1 + Real.tan x)) := by
    field_simp [(Real.rpow_pos_of_pos zero_lt_two p).ne',
      (Real.rpow_pos_of_pos hcos_pos p).ne']
    ring
  change -(1 / (2 : ℝ) ^ p) + 1 / (2 ^ p * Real.cos x ^ p) - 1 / (2 : ℝ) ^ p * Real.tan x ≤ 0
  rw [hcalc]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one (Real.rpow_nonneg zero_le_two p))
    (sub_nonpos.mpr h_tan_ge)

/-- Critical-point reduction on `[0, 1]`: for `2 < p < 4` and `s = rieszConjExp p`,
nonpositivity of `hvF1` on `(0, 1 / 2]` and `hvF2` on `[1 / 2, 1)` implies nonpositivity of
`hvF` on `[0, 1]`. -/
theorem hvF_nonpos_of_hvF1_hvF2 {p s : ℝ} (hp : p ∈ Set.Ioo (2 : ℝ) 4)
    (hs : s = rieszConjExp p)
    (h1 : ∀ r ∈ Set.Ioc (0 : ℝ) (1 / 2), hvF1 r p s ≤ 0)
    (h2 : ∀ r ∈ Set.Ico (1 / 2 : ℝ) 1, hvF2 r p s ≤ 0) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1, hvF r p s ≤ 0 := by
  have hp1 : 1 < p := by linarith [hp.1]
  have hp0 : 0 ≤ p := by linarith
  have hs_pos : 0 ≤ s := by
    rw [hs]; linarith [rieszConjExp_mem_Ioo_four_thirds_two hp.1 hp.2]
  have hcont : ContinuousOn (fun r ↦ hvF r p s) (Set.Icc 0 1) := by
    simp only [hvF_def]
    have hA : ContinuousOn (fun r : ℝ ↦ ((1 + r ^ s) / (2 * (1 + r) ^ s)) ^ (p / s))
        (Set.Icc 0 1) := by
      refine ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr (div_nonneg hp0 hs_pos))
      refine (continuousOn_const.add (continuous_id.continuousOn.rpow_const
        fun _ _ ↦ Or.inr hs_pos)).div ?_ fun x hx ↦ by
          have : 0 < 1 + x := by linarith [hx.1]
          positivity
      exact continuousOn_const.mul ((continuousOn_const.add continuous_id.continuousOn).rpow_const
        fun _ _ ↦ Or.inr hs_pos)
    have hB : ContinuousOn (fun r : ℝ ↦ (Real.sqrt r / (1 + r)) ^ p *
        Real.tan (Real.pi / (2 * p))) (Set.Icc 0 1) := by
      refine (ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr hp0)).mul continuousOn_const
      exact Real.continuous_sqrt.continuousOn.div
        (continuousOn_const.add continuous_id.continuousOn) (fun x hx ↦ by linarith [hx.1])
    exact (hA.neg.add continuousOn_const).sub hB
  obtain ⟨r₀, hr₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨(0 : ℝ), le_rfl, zero_le_one⟩) hcont
  intro r hr
  refine le_trans (hmax hr) ?_
  dsimp only
  by_cases hr0 : r₀ = 0
  · subst hr0; exact hvF_zero_nonpos hp hs
  · by_cases hr1 : r₀ = 1
    · subst hr1; exact hvF_one_nonpos hp hs
    · have hr_open : r₀ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hr₀.1 (Ne.symm hr0), lt_of_le_of_ne hr₀.2 hr1⟩
      have hderiv : deriv (fun x ↦ hvF x p s) r₀ = 0 :=
        (hmax.isLocalMax (Icc_mem_nhds hr_open.1 hr_open.2)).deriv_eq_zero
      by_cases hhalf : r₀ ≤ 1 / 2
      · rw [show hvF r₀ p s = hvF1 r₀ p s from
          hvF_eq_hvF1_of_deriv_eq_zero hp1 hs hr_open hderiv]
        exact h1 r₀ ⟨hr_open.1, hhalf⟩
      · rw [show hvF r₀ p s = hvF2 r₀ p s from
          hvF_eq_hvF2_of_deriv_eq_zero hp1 hs hr_open hderiv]
        exact h2 r₀ ⟨le_of_not_ge hhalf, hr_open.2⟩

/-! ### Section 3.2: Antitonicity of `hvF2` and Equivalence with `hvPhi2` -/

/-- On `[1 / 2, 1)`, `hvF2 r p (rieszConjExp p)` is antitone for `p ∈ (2, 4)`. -/
theorem hvF2_antitoneOn_gt_two {p : ℝ} (hp : p ∈ Set.Ioo (2 : ℝ) 4) :
    AntitoneOn (fun r ↦ hvF2 r p (rieszConjExp p)) (Set.Ico (1 / 2 : ℝ) 1) := by
  have hp1 : 1 < p := by linarith [hp.1]
  have hs_mem := rieszConjExp_mem_Ioo_four_thirds_two hp.1 hp.2
  have hs1 : 1 < rieszConjExp p := by linarith [hs_mem.1]
  refine antitoneOn_of_deriv_nonpos (convex_Ico _ _) ?_ (fun r hr ↦ ?_) fun r hr ↦ ?_
  · intro r hr
    have hrpos : 0 < r := by linarith [hr.1]
    have hr1 : 0 < 1 + r := by linarith
    have hrs1 : 1 - r ^ (rieszConjExp p - 1) ≠ 0 := by
      have : r ^ (rieszConjExp p - 1) < 1 := Real.rpow_lt_one hrpos.le hr.2 (by linarith)
      linarith
    simp only [hvF2_def]
    have hpow1 : ContinuousAt (fun x : ℝ ↦ Real.tan (Real.pi / (2 * p)) * x ^ (p / 2 - 1)) r :=
      continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl hrpos.ne'))
    have hpow2 : ContinuousAt (fun x : ℝ ↦ (1 + x) ^ (p - 1)) r :=
      (continuousAt_const.add continuousAt_id).rpow continuousAt_const
        (Or.inl (by simp only [Pi.add_apply, id_eq]; linarith))
    have hfrac : ContinuousAt (fun x : ℝ ↦ (1 - x ^ rieszConjExp p) /
        (2 * (1 - x ^ (rieszConjExp p - 1)))) r :=
      (continuousAt_const.sub
        (continuousAt_id.rpow continuousAt_const (Or.inl hrpos.ne'))).div
          (continuousAt_const.mul (continuousAt_const.sub
            (continuousAt_id.rpow continuousAt_const (Or.inl hrpos.ne'))))
          (mul_ne_zero two_ne_zero hrs1)
    exact (continuousAt_const.sub ((hpow1.div hpow2
      (Real.rpow_pos_of_pos hr1 _).ne').mul hfrac)).continuousWithinAt
  · have hrm := interior_subset hr
    exact (hasDerivAt_hvF2 p hs1
      ⟨by linarith [hrm.1], hrm.2⟩).differentiableAt.differentiableWithinAt
  · have hrm := interior_subset hr
    have hrpos : 0 < r := by linarith [hrm.1]
    have hr1 : 0 < 1 + r := by linarith
    rw [(hasDerivAt_hvF2 p hs1 ⟨hrpos, hrm.2⟩).deriv]
    have hk := hvF1F2Kernel_nonneg ⟨hp.1.le, hp.2.le⟩ ⟨hs_mem.1.le, hs_mem.2.le⟩
      ⟨hrpos.le, hrm.2.le⟩
    have hnum := mul_nonneg (mul_nonneg
      (Real.rpow_nonneg hrpos.le (p / 2 - 1)) (tan_pi_div_two_mul_pos hp1).le) hk
    exact neg_nonpos.mpr (div_nonneg hnum (by positivity))

/-- Equivalence of `hvF2 (1 / 2) p s ≤ 0` with `hvPhi2 s ≤ 0` for `p ∈ (2, 4)` and
`s = rieszConjExp p`. -/
theorem hvF2_half_nonpos_iff_hvPhi2_nonpos {p s : ℝ} (hp : p ∈ Set.Ioo (2 : ℝ) 4)
    (hs : s = rieszConjExp p) :
    hvF2 (1 / 2) p s ≤ 0 ↔ hvPhi2 s ≤ 0 := by
  have hp1 : 1 < p := by linarith [hp.1]
  have hs_mem := rieszConjExp_mem_Ioo_four_thirds_two hp.1 hp.2
  rw [← hs] at hs_mem
  have hs_pos : 0 < s := by linarith [hs_mem.1]
  have hs1 : 0 < s - 1 := by linarith [hs_mem.1]
  have hps_inv : p = s / (s - 1) := by
    have hinv := rieszConjExp_involutive hp1.ne'
    rw [← hs, rieszConjExp_apply] at hinv; exact hinv.symm
  have hsp_rel : (s - 1) * (p - 1) = 1 := by rw [hs]; exact rieszConjExp_sub_one_mul hp1.ne'
  have h2s_gt2 : 2 < (2 : ℝ) ^ s := two_lt_two_rpow' (by linarith [hs_mem.1])
  have h2s_pos : 0 < (2 : ℝ) ^ s := by positivity
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * s)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos, hs_mem.1])
  have hcos_eq : Real.cos (Real.pi / (2 * p)) = Real.sin (Real.pi / (2 * s)) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; rw [hps_inv]; field_simp [hs1.ne', hs_pos.ne']
  have hsin_eq : Real.sin (Real.pi / (2 * p)) = Real.cos (Real.pi / (2 * s)) := by
    rw [← Real.sin_pi_div_two_sub]; congr 1; rw [hps_inv]; field_simp [hs1.ne', hs_pos.ne']
  have hcos_s_pos : 0 < Real.cos (Real.pi / (2 * s)) := by
    rw [← hsin_eq]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos, hp1])
  have htan_eq : Real.tan (Real.pi / (2 * p)) =
      Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s)) := by
    rw [Real.tan_eq_sin_div_cos, hsin_eq, hcos_eq]
  let A : ℝ := 1 / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p)
  let B : ℝ := Real.tan (Real.pi / (2 * p)) * ((2 ^ s - 1) / (2 ^ s - 2)) *
    ((2 : ℝ) ^ ((p - 2) / 2) / (3 : ℝ) ^ (p - 1))
  have hA_pos : 0 < A := by dsimp [A]; rw [hcos_eq]; positivity
  have hB_pos : 0 < B := by
    dsimp [B]; rw [htan_eq]; have : 0 < (2 : ℝ) ^ s - 2 := by linarith
    have : 0 < (2 : ℝ) ^ s - 1 := by linarith
    positivity
  have hF2 : hvF2 (1 / 2) p s = A - B := by
    simp only [hvF2_apply, A, B]
    have hpowA : (1 / 2 : ℝ) ^ (p / 2 - 1) / (1 + 1 / 2 : ℝ) ^ (p - 1) =
        (2 : ℝ) ^ ((p - 2) / 2 + 1) / (3 : ℝ) ^ (p - 1) := by
      have h12 : (1 / 2 : ℝ) ^ (p / 2 - 1) = (2 : ℝ) ^ (1 - p / 2) := by
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub]
      have h32 : (1 + 1 / 2 : ℝ) ^ (p - 1) = (3 : ℝ) ^ (p - 1) / (2 : ℝ) ^ (p - 1) := by
        rw [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num, Real.div_rpow (by norm_num) (by norm_num)]
      rw [h12, h32, div_div_eq_mul_div, ← Real.rpow_add zero_lt_two]; congr 2; ring
    have hpowB : (1 - (1 / 2 : ℝ) ^ s) / (2 * (1 - (1 / 2 : ℝ) ^ (s - 1))) =
        ((2 ^ s - 1) / (2 ^ s - 2)) / 2 := by
      have h1s : (1 / 2 : ℝ) ^ s = 1 / 2 ^ s := by
        rw [one_div, Real.inv_rpow zero_le_two, one_div]
      have h1sm1 : (1 / 2 : ℝ) ^ (s - 1) = 2 / 2 ^ s := by
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
          show -(s - 1) = 1 - s by ring, Real.rpow_sub zero_lt_two, Real.rpow_one]
      rw [h1s, h1sm1]; have hden : (2 : ℝ) ^ s - 2 ≠ 0 := by linarith
      field_simp [h2s_pos.ne', hden]
    have hpow2 : (2 : ℝ) ^ ((p - 2) / 2 + 1) = (2 : ℝ) ^ ((p - 2) / 2) * 2 := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    rw [mul_div_assoc (Real.tan _), hpowA, hpowB, hpow2]; ring
  have hlog_eq : 2 * (s - 1) * (Real.log A - Real.log B) = hvPhi2 s := by
    have hlogA : Real.log A = -p * Real.log (2 * Real.sin (Real.pi / (2 * s))) := by
      dsimp [A]; rw [hcos_eq, one_div, Real.log_inv,
        ← Real.mul_rpow zero_le_two hsin_pos.le, Real.log_rpow (by positivity)]; ring
    have hlogB : Real.log B =
        Real.log (Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s))) +
          Real.log ((2 ^ s - 1) / (2 ^ s - 2)) +
          ((p - 2) / 2) * Real.log 2 - (p - 1) * Real.log 3 := by
      dsimp [B]; rw [htan_eq]
      have hr1 : 0 < Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s)) :=
        div_pos hcos_s_pos hsin_pos
      have hr2 : 0 < ((2 : ℝ) ^ s - 1) / ((2 : ℝ) ^ s - 2) := div_pos (by linarith) (by linarith)
      have h2p_pos : 0 < (2 : ℝ) ^ ((p - 2) / 2) := Real.rpow_pos_of_pos zero_lt_two _
      have h3p_pos : 0 < (3 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
      rw [Real.log_mul (mul_pos hr1 hr2).ne' (div_pos h2p_pos h3p_pos).ne',
        Real.log_mul hr1.ne' hr2.ne', Real.log_div h2p_pos.ne' h3p_pos.ne',
        Real.log_rpow zero_lt_two, Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
      ring
    have hsp_p : (s - 1) * p = s := by nlinarith
    have hsp_2 : (s - 1) * (p - 2) = 2 - s := by nlinarith
    have hlog94 : Real.log (9 / 4 : ℝ) = 2 * Real.log 3 - 2 * Real.log 2 := by
      rw [show (9 / 4 : ℝ) = (3 : ℝ) ^ (2 : ℕ) / (2 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hlogA, hlogB, Real.log_mul two_ne_zero hsin_pos.ne', hvPhi2_apply, hlog94]
    linear_combination -(2 * (Real.log 2 + Real.log (Real.sin (Real.pi / (2 * s)))) * hsp_p) -
      Real.log 2 * hsp_2 + 2 * Real.log 3 * hsp_rel
  rw [hF2, sub_nonpos, ← Real.log_le_log_iff hA_pos hB_pos, ← sub_nonpos]
  constructor
  · intro h
    rw [← hlog_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  · intro h
    rw [← hlog_eq] at h
    exact nonpos_of_mul_nonpos_right h (by positivity)

/-! ### Lemma 5: Concavity of the Trigonometric Part of `hvPhi2` on `[4/3, 2]` -/

private def lemma5Theta (t : ℝ) : ℝ :=
  -4 * Real.sin (Real.pi * t) + Real.pi * (2 * t - 1) * Real.cos (Real.pi * t) + Real.pi

private lemma lemma5Theta_nonpos {t : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4)) :
    lemma5Theta t ≤ 0 := by
  let d1 : ℝ → ℝ := fun x ↦
    -2 * Real.pi * Real.cos (Real.pi * x) - Real.pi ^ 2 * (2 * x - 1) * Real.sin (Real.pi * x)
  let d2 : ℝ → ℝ := fun x ↦ -Real.pi ^ 3 * (2 * x - 1) * Real.cos (Real.pi * x)
  have hd1 : ∀ x : ℝ, HasDerivAt lemma5Theta (d1 x) x := fun x ↦ by
    have hsin_d : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y))
        (Real.pi * Real.cos (Real.pi * x)) x := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_sin (Real.pi * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul Real.pi)).congr_deriv (by ring)
    have hcos_d : HasDerivAt (fun y : ℝ ↦ Real.cos (Real.pi * y))
        (-Real.pi * Real.sin (Real.pi * x)) x := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_cos (Real.pi * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul Real.pi)).congr_deriv (by ring)
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * (2 * y - 1)) (2 * Real.pi) x := by
      simpa using (((hasDerivAt_id x).const_mul 2).sub_const 1).const_mul Real.pi |>.congr_deriv
        (by ring)
    refine ((((hsin_d.const_mul (-4)).add (hlin.mul hcos_d)).add_const Real.pi
      ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [lemma5Theta])).congr_deriv ?_
    simp only [d1]; ring
  have hd2 : ∀ x : ℝ, HasDerivAt d1 (d2 x) x := fun x ↦ by
    have hsin_d : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y))
        (Real.pi * Real.cos (Real.pi * x)) x := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_sin (Real.pi * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul Real.pi)).congr_deriv (by ring)
    have hcos_d : HasDerivAt (fun y : ℝ ↦ Real.cos (Real.pi * y))
        (-Real.pi * Real.sin (Real.pi * x)) x := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_cos (Real.pi * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul Real.pi)).congr_deriv (by ring)
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi ^ 2 * (2 * y - 1)) (2 * Real.pi ^ 2) x := by
      simpa using (((hasDerivAt_id x).const_mul 2).sub_const 1).const_mul (Real.pi ^ 2)
        |>.congr_deriv (by ring)
    refine (((hcos_d.const_mul (-2 * Real.pi)).sub (hlin.mul hsin_d)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [d1])).congr_deriv ?_
    simp only [d2]; ring
  have hconv : ConvexOn ℝ (Set.Icc (1 / 2 : ℝ) (3 / 4)) lemma5Theta := by
    have hd2' : ∀ x ∈ interior (Set.Icc (1 / 2 : ℝ) (3 / 4)),
        HasDerivAt (deriv lemma5Theta) (d2 x) x := fun x _ ↦
      (hd2 x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ (hd1 y).deriv)
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _)
      (fun x _ ↦ (hd1 x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd1 x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hd2' x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    change 0 ≤ deriv (deriv lemma5Theta) x
    rw [(hd2' x hx).deriv, interior_Icc] at *
    dsimp [d2]
    have hcos_nonpos : Real.cos (Real.pi * x) ≤ 0 := by
      have h := Real.cos_nonneg_of_mem_Icc (x := Real.pi - Real.pi * x)
        ⟨by nlinarith [Real.pi_pos, hx.2], by nlinarith [Real.pi_pos, hx.1]⟩
      rw [Real.cos_pi_sub] at h
      linarith
    have h2x1 : 0 ≤ 2 * x - 1 := by linarith [hx.1]
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg Real.pi_pos.le 3)) h2x1)
      hcos_nonpos
  have ha : lemma5Theta (1 / 2) ≤ 0 := by
    simp only [lemma5Theta]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
      Real.cos_pi_div_two]
    linarith [Real.pi_lt_four]
  have hb : lemma5Theta (3 / 4) ≤ 0 := by
    simp only [lemma5Theta]
    rw [show Real.pi * (3 / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.cos_pi_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsqrt2 : 1.4142 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith [Real.pi_gt_d4, Real.pi_lt_d4]
  exact convex_nonpos_of_endpoints hconv (by norm_num) ht ha hb

private lemma auxTrigKernel_nonpos_Icc {s : ℝ} (hs : s ∈ Set.Icc (4 / 3 : ℝ) 2) :
    auxTrigKernel s ≤ 0 := by
  have hs_pos : 0 < s := by linarith [hs.1]
  have hpi_s : Real.pi / s ∈ Set.Ioo 0 Real.pi :=
    ⟨by positivity, div_lt_self Real.pi_pos (by linarith [hs.1])⟩
  have hsin_pos : 0 < Real.sin (Real.pi / s) := Real.sin_pos_of_pos_of_lt_pi hpi_s.1 hpi_s.2
  have hs_inv : s⁻¹ ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) := by
    rw [inv_eq_one_div]
    exact ⟨one_div_le_one_div_of_le hs_pos hs.2 |>.trans_eq (by norm_num),
      one_div_le_one_div_of_le (by norm_num) hs.1 |>.trans_eq (by norm_num)⟩
  have htheta := lemma5Theta_nonpos hs_inv
  simp only [lemma5Theta] at htheta
  have hrew : Real.pi * s⁻¹ = Real.pi / s := by rw [div_eq_mul_inv]
  rw [hrew] at htheta
  have hfactor :
      s * (Real.pi * (Real.sin (Real.pi / s))⁻¹ - 4) -
        Real.pi * (s - 2) * (Real.cos (Real.pi / s) / Real.sin (Real.pi / s)) =
      (s / Real.sin (Real.pi / s)) *
        (-4 * Real.sin (Real.pi / s) +
          Real.pi * (2 * s⁻¹ - 1) * Real.cos (Real.pi / s) + Real.pi) := by
    field_simp [hs_pos.ne', hsin_pos.ne']; ring
  simp only [auxTrigKernel_apply]
  rw [hfactor]
  have hpref : 0 ≤ Real.pi * (Real.sin (Real.pi / s))⁻¹ * (s / Real.sin (Real.pi / s)) / s := by
    positivity
  rw [show Real.pi * (Real.sin (Real.pi / s))⁻¹ * (s / Real.sin (Real.pi / s) *
      (-4 * Real.sin (Real.pi / s) + Real.pi * (2 * s⁻¹ - 1) * Real.cos (Real.pi / s) +
        Real.pi)) / s =
      (Real.pi * (Real.sin (Real.pi / s))⁻¹ * (s / Real.sin (Real.pi / s)) / s) *
      (-4 * Real.sin (Real.pi / s) + Real.pi * (2 * s⁻¹ - 1) * Real.cos (Real.pi / s) +
        Real.pi) by ring]
  exact mul_nonpos_of_nonneg_of_nonpos hpref htheta

private def hvPhi2TrigRev (s : ℝ) : ℝ :=
  -2 * s * Real.log (2 * Real.sin (Real.pi / (2 * s))) -
    2 * (s - 1) * Real.log (Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s)))

private def hvPhi2TrigRevDeriv (s : ℝ) : ℝ :=
  -2 * Real.log 2 - 2 * Real.log (Real.cos (Real.pi / (2 * s))) +
    Real.pi * (2 - s + s * Real.cos (Real.pi / s)) / (s ^ 2 * Real.sin (Real.pi / s))

private lemma hasDerivAt_hvPhi2TrigRev {s : ℝ} (hs : 1 < s) :
    HasDerivAt hvPhi2TrigRev (hvPhi2TrigRevDeriv s) s := by
  have hs_pos : 0 < s := by linarith
  have hx_lt : Real.pi / (2 * s) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * s)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * s)) :=
    Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr (by positivity)) (by positivity), hx_lt⟩
  have hpi_d := hasDerivAt_pi_div_two_mul' hs_pos.ne'
  have hsin_d : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi / (2 * x)))
      (Real.cos (Real.pi / (2 * s)) * (-Real.pi / (2 * s ^ 2))) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi / (2 * s))).comp s hpi_d
  have hcos_d : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi / (2 * x)))
      (-Real.sin (Real.pi / (2 * s)) * (-Real.pi / (2 * s ^ 2))) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (Real.pi / (2 * s))).comp s hpi_d
  have h1 := ((hasDerivAt_id s).const_mul (-2)).mul
    ((hasDerivAt_const s (Real.log 2)).add (hsin_d.log hsin_pos.ne'))
  have h2 := (((hasDerivAt_id s).sub_const 1).const_mul (-2)).mul
    ((hcos_d.log hcos_pos.ne').sub (hsin_d.log hsin_pos.ne'))
  refine ((h1.add h2).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    have hx_gt1 : 1 < (x : ℝ) := hx
    have hx_lt' : Real.pi / (2 * x) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith [Real.pi_pos]
    have hxs : 0 < Real.sin (Real.pi / (2 * x)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hxc : 0 < Real.cos (Real.pi / (2 * x)) :=
      Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr (by positivity)) (by positivity), hx_lt'⟩
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq, hvPhi2TrigRev]
    rw [Real.log_mul two_ne_zero hxs.ne', Real.log_div hxc.ne' hxs.ne']; ring
  · simp only [Pi.add_apply, Pi.sub_apply, hvPhi2TrigRevDeriv, id_eq]
    rw [show Real.pi / s = 2 * (Real.pi / (2 * s)) by ring, Real.sin_two_mul, Real.cos_two_mul']
    field_simp [hs_pos.ne', hsin_pos.ne', hcos_pos.ne']
    linear_combination (2 - s) * Real.pi * Real.sin_sq_add_cos_sq (Real.pi / (2 * s))

private lemma hasDerivAt_hvPhi2TrigRevDeriv {s : ℝ} (hs : 1 < s) :
    HasDerivAt hvPhi2TrigRevDeriv (auxTrigKernel s / s ^ 3) s := by
  have hs_pos : 0 < s := by linarith
  have hx_lt : Real.pi / (2 * s) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith [Real.pi_pos]
  have hsin_half_pos : 0 < Real.sin (Real.pi / (2 * s)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos, hx_lt])
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * s)) :=
    Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr (by positivity)) (by positivity), hx_lt⟩
  have hsin_pi_s : 0 < Real.sin (Real.pi / s) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos hs)
  have hcos_d : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi / (2 * x)))
      (-Real.sin (Real.pi / (2 * s)) * (-Real.pi / (2 * s ^ 2))) s := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (Real.pi / (2 * s))).comp s (hasDerivAt_pi_div_two_mul' hs_pos.ne')
  have hsin_half : Real.sin (Real.pi / (2 * s)) / Real.cos (Real.pi / (2 * s)) =
      (1 - Real.cos (Real.pi / s)) / Real.sin (Real.pi / s) := by
    rw [show Real.pi / s = 2 * (Real.pi / (2 * s)) by ring, Real.sin_two_mul, Real.cos_two_mul']
    field_simp [hcos_pos.ne', hsin_half_pos.ne']
    linear_combination Real.sin_sq_add_cos_sq (Real.pi / (2 * s))
  have hlog_d :
      HasDerivAt (fun x : ℝ ↦ -2 * Real.log 2 - 2 * Real.log (Real.cos (Real.pi / (2 * x))))
        (-Real.pi * (1 - Real.cos (Real.pi / s)) / (s ^ 2 * Real.sin (Real.pi / s))) s := by
    refine (((hcos_d.log hcos_pos.ne').const_mul 2).const_sub (-2 * Real.log 2)).congr_deriv ?_
    calc -(2 * (-Real.sin (Real.pi / (2 * s)) * (-Real.pi / (2 * s ^ 2)) /
            Real.cos (Real.pi / (2 * s))))
        = -(Real.pi / s ^ 2 * (Real.sin (Real.pi / (2 * s)) / Real.cos (Real.pi / (2 * s)))) := by
            ring
      _ = -Real.pi * (1 - Real.cos (Real.pi / s)) / (s ^ 2 * Real.sin (Real.pi / s)) := by
            rw [hsin_half]; ring
  have hpi_s_d := hasDerivAt_pi_div' hs_pos.ne'
  have hsin_s_d : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi / x))
      (Real.cos (Real.pi / s) * (-Real.pi / s ^ 2)) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi / s)).comp s hpi_s_d
  have hcos_s_d : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi / x))
      (-Real.sin (Real.pi / s) * (-Real.pi / s ^ 2)) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (Real.pi / s)).comp s hpi_s_d
  have hnum_d : HasDerivAt (fun x : ℝ ↦ Real.pi * (2 - x + x * Real.cos (Real.pi / x)))
      (Real.pi * (-1 + Real.cos (Real.pi / s) +
        s * (-Real.sin (Real.pi / s) * (-Real.pi / s ^ 2)))) s := by
    have h1 := ((hasDerivAt_id s).const_sub (2 : ℝ)).add ((hasDerivAt_id s).mul hcos_s_d)
    refine (h1.const_mul Real.pi).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [Pi.add_apply, Pi.mul_apply]) |>.congr_deriv ?_
    simp only [id_eq]; ring
  have hden_d : HasDerivAt (fun x : ℝ ↦ x ^ 2 * Real.sin (Real.pi / x))
      (2 * s * Real.sin (Real.pi / s) +
        s ^ 2 * (Real.cos (Real.pi / s) * (-Real.pi / s ^ 2))) s := by
    refine ((hasDerivAt_pow 2 s).mul hsin_s_d).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [Pi.mul_apply]) |>.congr_deriv ?_
    norm_num
  have hq_d := hnum_d.div hden_d (mul_ne_zero (pow_ne_zero 2 hs_pos.ne') hsin_pi_s.ne')
  refine ((hlog_d.add hq_d).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, Pi.div_apply, hvPhi2TrigRevDeriv])).congr_deriv ?_
  simp only [auxTrigKernel_apply]
  field_simp [hs_pos.ne', hsin_pi_s.ne']
  linear_combination s * Real.pi * Real.sin_sq_add_cos_sq (Real.pi / s)

/-- Lemma 5: Concavity on `[4 / 3, 2]` of the trigonometric-logarithmic part
`s ↦ -2 * s * Real.log (2 * Real.sin (Real.pi / (2 * s))) -
2 * (s - 1) * Real.log (Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s)))`. -/
theorem hvPhi2_trig_concaveOn :
    ConcaveOn ℝ (Set.Icc (4 / 3 : ℝ) 2)
      (fun s ↦ -2 * s * Real.log (2 * Real.sin (Real.pi / (2 * s))) -
        2 * (s - 1) * Real.log (Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s)))) := by
  change ConcaveOn ℝ (Set.Icc (4 / 3 : ℝ) 2) hvPhi2TrigRev
  have hd2 : ∀ s ∈ interior (Set.Icc (4 / 3 : ℝ) 2),
      HasDerivAt (deriv hvPhi2TrigRev) (auxTrigKernel s / s ^ 3) s := fun s hs ↦ by
    rw [interior_Icc] at hs
    refine (hasDerivAt_hvPhi2TrigRevDeriv (by linarith [hs.1])).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds (by linarith [hs.1] : (1 : ℝ) < s)] with x hx
    exact (hasDerivAt_hvPhi2TrigRev hx).deriv
  refine concaveOn_of_deriv2_nonpos (convex_Icc _ _)
    (fun s hs ↦ (hasDerivAt_hvPhi2TrigRev (by linarith [hs.1])).continuousAt.continuousWithinAt)
    (fun s hs ↦
      (hasDerivAt_hvPhi2TrigRev
        (by linarith [(interior_subset hs).1])).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hd2 s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
  change deriv (deriv hvPhi2TrigRev) s ≤ 0
  rw [(hd2 s hs).deriv, interior_Icc] at *
  exact div_nonpos_of_nonpos_of_nonneg (auxTrigKernel_nonpos_Icc ⟨hs.1.le, hs.2.le⟩)
    (pow_nonneg (by linarith [hs.1]) 3)

private lemma hvPhi2TrigRevDeriv_antitoneOn :
    AntitoneOn hvPhi2TrigRevDeriv (Set.Icc (4 / 3 : ℝ) 2) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun s hs ↦
      (hasDerivAt_hvPhi2TrigRevDeriv (by linarith [hs.1])).continuousAt.continuousWithinAt)
    (fun s hs ↦
      (hasDerivAt_hvPhi2TrigRevDeriv
        (by linarith [(interior_subset hs).1])).differentiableAt.differentiableWithinAt)
    fun s hs ↦ ?_
  have hsm := interior_subset hs
  rw [(hasDerivAt_hvPhi2TrigRevDeriv (by linarith [hsm.1])).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (auxTrigKernel_nonpos_Icc hsm)
    (pow_nonneg (by linarith [hsm.1]) 3)

private lemma hvPhi2TrigRev_le_tangent_two {s : ℝ} (hs : s ∈ Set.Icc (4 / 3 : ℝ) 2) :
    hvPhi2TrigRev s ≤ -Real.log 2 * (s - 2) - Real.log 4 := by
  have hval : hvPhi2TrigRev 2 = -Real.log 4 := by
    simp only [hvPhi2TrigRev]
    rw [show Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 by ring, Real.sin_pi_div_four,
      Real.cos_pi_div_four, div_self (by positivity), Real.log_one]
    have hsq : (2 * (Real.sqrt 2 / 2)) ^ (2 : ℕ) = 2 := by
      rw [show (2 : ℝ) * (Real.sqrt 2 / 2) = Real.sqrt 2 by ring, Real.sq_sqrt zero_le_two]
    have hlog2 : -2 * (2 : ℝ) * Real.log (2 * (Real.sqrt 2 / 2)) = -2 * Real.log 2 := by
      rw [show (-2 : ℝ) * (2 : ℝ) * Real.log (2 * (Real.sqrt 2 / 2)) =
          -2 * (((2 : ℕ) : ℝ) * Real.log (2 * (Real.sqrt 2 / 2))) by push_cast; ring,
        ← Real.log_pow, hsq]
    rw [hlog2, log_four_eq']; ring
  have hd2 : hvPhi2TrigRevDeriv 2 = -Real.log 2 := by
    simp only [hvPhi2TrigRevDeriv]
    rw [show Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 by ring,
      show Real.pi / (2 : ℝ) = Real.pi / 2 by ring,
      Real.cos_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hsq : (Real.sqrt 2 / 2) ^ (2 : ℕ) = (2 : ℝ)⁻¹ := by
      rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hlog2 : 2 * Real.log (Real.sqrt 2 / 2) = -Real.log 2 := by
      rw [show (2 : ℝ) * Real.log (Real.sqrt 2 / 2) =
        ((2 : ℕ) : ℝ) * Real.log (Real.sqrt 2 / 2) by norm_num, ← Real.log_pow, hsq, Real.log_inv]
    linarith
  have hle := le_tangent_of_antitoneOn_deriv (s₀ := 2) ⟨by norm_num, le_rfl⟩ hs
    (fun u hu ↦ hasDerivAt_hvPhi2TrigRev (by linarith [hu.1])) hvPhi2TrigRevDeriv_antitoneOn
  rw [hval, hd2] at hle; linarith

private lemma hvPhi2TrigRev_le_tangent_three_halves {s : ℝ} (hs : s ∈ Set.Icc (4 / 3 : ℝ) 2) :
    hvPhi2TrigRev s ≤ -(2 * Real.pi / (9 * Real.sqrt 3)) * (s - 3 / 2) - Real.log 3 := by
  have hval : hvPhi2TrigRev (3 / 2) = -Real.log 3 := by
    simp only [hvPhi2TrigRev]
    rw [show Real.pi / (2 * (3 / 2 : ℝ)) = Real.pi / 3 by ring, Real.sin_pi_div_three,
      Real.cos_pi_div_three]
    have hlog1 : 2 * (3 / 2 : ℝ) * Real.log (2 * (Real.sqrt 3 / 2)) = (3 / 2) * Real.log 3 := by
      rw [show (2 : ℝ) * (Real.sqrt 3 / 2) = Real.sqrt 3 by ring,
        show (2 : ℝ) * (3 / 2 : ℝ) * Real.log (Real.sqrt 3) =
          (3 / 2) * (((2 : ℕ) : ℝ) * Real.log (Real.sqrt 3)) by push_cast; ring,
        ← Real.log_pow, Real.sq_sqrt (by norm_num)]
    have hlog2 : 2 * (3 / 2 - 1 : ℝ) * Real.log ((1 / 2 : ℝ) / (Real.sqrt 3 / 2)) =
        -(1 / 2) * Real.log 3 := by
      rw [show (1 / 2 : ℝ) / (Real.sqrt 3 / 2) = (Real.sqrt 3)⁻¹ by field_simp,
        Real.log_inv,
        show (2 : ℝ) * (3 / 2 - 1 : ℝ) * (-Real.log (Real.sqrt 3)) =
          -(1 / 2) * (((2 : ℕ) : ℝ) * Real.log (Real.sqrt 3)) by push_cast; ring,
        ← Real.log_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hd32 : hvPhi2TrigRevDeriv (3 / 2) = -(2 * Real.pi / (9 * Real.sqrt 3)) := by
    simp only [hvPhi2TrigRevDeriv]
    rw [show Real.pi / (2 * (3 / 2 : ℝ)) = Real.pi / 3 by ring,
      show Real.pi / (3 / 2 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_div_three, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three, one_div, Real.log_inv]
    ring
  have hle := le_tangent_of_antitoneOn_deriv (s₀ := 3 / 2) ⟨by norm_num, by norm_num⟩ hs
    (fun u hu ↦ hasDerivAt_hvPhi2TrigRev (by linarith [hu.1])) hvPhi2TrigRevDeriv_antitoneOn
  rw [hval, hd32] at hle; linarith

/-! ### Lemma 6: Convexity of `-2 (s - 1) log ((2^s - 1) / (2^s - 2))` on `[4/3, 2]` -/

private def hvPhi2ExpNumRev (t : ℝ) : ℝ :=
  -t ^ 2 * (2 + Real.log 2) + (t ^ 2 - 2) * Real.log t + 6 * t - 4 + Real.log 4

private lemma hvPhi2ExpNumRev_nonpos {t : ℝ} (ht : t ∈ Set.Icc (2 : ℝ) 4) :
    hvPhi2ExpNumRev t ≤ 0 := by
  let d1 : ℝ → ℝ := fun x ↦ 2 * x * Real.log (x / 2) - 3 * x + 6 - 2 / x
  let d2 : ℝ → ℝ := fun x ↦ 2 * Real.log (x / 2) - 1 + 2 / x ^ 2
  have hd1 : ∀ x ∈ Set.Icc (2 : ℝ) 4, HasDerivAt hvPhi2ExpNumRev (d1 x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h1 := (hasDerivAt_pow 2 x).neg.mul_const (2 + Real.log 2)
    have h2 := ((hasDerivAt_pow 2 x).sub_const 2).mul (Real.hasDerivAt_log hx0)
    have h3 := (((hasDerivAt_id x).const_mul 6).sub_const 4).add_const (Real.log 4)
    refine (((h1.add h2).add h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simp [Pi.add_apply, Pi.mul_apply, hvPhi2ExpNumRev]; ring)).congr_deriv ?_
    simp only [d1]; rw [Real.log_div hx0 two_ne_zero]; field_simp [hx0]; ring
  have hd2 : ∀ x ∈ Set.Icc (2 : ℝ) 4, HasDerivAt d1 (d2 x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (y / 2)) (x⁻¹) x := by
      refine (((hasDerivAt_id' x).div_const 2).log (by linarith [hx.1])).congr_deriv ?_
      field_simp [hx0]
    have ha := ((hasDerivAt_id x).const_mul 2).mul hlog
    have hb := (hasDerivAt_id x).const_mul 3
    have hc := (hasDerivAt_const x (2 : ℝ)).div (hasDerivAt_id x) hx0
    refine ((((ha.sub hb).add_const 6).sub hc).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simp [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, d1])).congr_deriv ?_
    simp only [d2, id_eq]; field_simp [hx0]; ring
  have hd3 : ∀ x ∈ Set.Icc (2 : ℝ) 4, HasDerivAt d2 (2 * (x ^ 2 - 2) / x ^ 3) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (y / 2)) (x⁻¹) x := by
      refine (((hasDerivAt_id' x).div_const 2).log (by linarith [hx.1])).congr_deriv ?_
      field_simp [hx0]
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 / y ^ 2) (-4 / x ^ 3) x := by
      refine ((hasDerivAt_const x (2 : ℝ)).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx0)).congr_deriv
        ?_
      field_simp [hx0]; ring
    refine ((((hlog.const_mul 2).sub_const 1).add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [Pi.add_apply, d2])).congr_deriv ?_
    field_simp [hx0]; ring
  have hd1_conv : ConvexOn ℝ (Set.Icc (2 : ℝ) 4) d1 := by
    have hd2' : ∀ x ∈ interior (Set.Icc (2 : ℝ) 4),
        HasDerivAt (deriv d1) (2 * (x ^ 2 - 2) / x ^ 3) x := fun x hx ↦ by
      rw [interior_Icc] at hx
      refine (hd3 x ⟨hx.1.le, hx.2.le⟩).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hd2 y ⟨hy.1.le, hy.2.le⟩).deriv
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _)
      (fun x hx ↦ (hd2 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd2 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hd2' x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    change 0 ≤ deriv (deriv d1) x
    rw [(hd2' x hx).deriv, interior_Icc] at *
    exact div_nonneg (mul_nonneg zero_le_two (by nlinarith [hx.1]))
      (pow_nonneg (by linarith [hx.1]) 3)
  have hd1_2 : d1 2 ≤ 0 := by
    simp only [d1, show (2 : ℝ) / 2 = 1 by norm_num, Real.log_one]; norm_num
  have hd1_4 : d1 4 ≤ 0 := by
    simp only [d1, show (4 : ℝ) / 2 = 2 by norm_num]
    linarith [Real.log_two_lt_d9]
  have hd1_nonpos : ∀ x ∈ Set.Icc (2 : ℝ) 4, d1 x ≤ 0 := fun x hx ↦
    convex_nonpos_of_endpoints hd1_conv (by norm_num) hx hd1_2 hd1_4
  have hf_anti : AntitoneOn hvPhi2ExpNumRev (Set.Icc (2 : ℝ) 4) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx ↦ (hd1 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd1 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hxm := interior_subset hx
        rw [(hd1 x hxm).deriv]; exact hd1_nonpos x hxm
  have hf2 : hvPhi2ExpNumRev 2 = 0 := by
    simp only [hvPhi2ExpNumRev, log_four_eq']; ring
  rw [← hf2]; exact hf_anti ⟨le_rfl, by norm_num⟩ ht ht.1

private def hvPhi2ExpRev (s : ℝ) : ℝ :=
  -2 * (s - 1) * Real.log ((2 ^ s - 1) / (2 ^ s - 2))

private def hvPhi2ExpRevDeriv (s : ℝ) : ℝ :=
  -2 * Real.log ((2 ^ s - 1) / (2 ^ s - 2)) +
    2 * (s - 1) * 2 ^ s * Real.log 2 / ((2 ^ s - 1) * (2 ^ s - 2))

private lemma hasDerivAt_hvPhi2ExpRev {s : ℝ} (hs : 1 < s) :
    HasDerivAt hvPhi2ExpRev (hvPhi2ExpRevDeriv s) s := by
  have h2s_gt2 : 2 < (2 : ℝ) ^ s := two_lt_two_rpow' hs
  have h2sm1 : (2 : ℝ) ^ s - 1 ≠ 0 := by linarith
  have h2sm2 : (2 : ℝ) ^ s - 2 ≠ 0 := by linarith
  have h2_d := hasDerivAt_two_rpow' s
  have hlin := ((hasDerivAt_id s).sub_const 1).const_mul (-2)
  refine (hlin.mul ((h2_d.sub_const 1).log h2sm1 |>.sub
    ((h2_d.sub_const 2).log h2sm2))).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    have hx2s := two_lt_two_rpow' hx
    simp only [Pi.mul_apply, Pi.sub_apply, id_eq, hvPhi2ExpRev]
    rw [Real.log_div (by linarith) (by linarith)]
  · simp only [Pi.sub_apply, id_eq, hvPhi2ExpRevDeriv]
    rw [Real.log_div h2sm1 h2sm2]; field_simp [h2sm1, h2sm2]; ring

private lemma hasDerivAt_hvPhi2ExpRevDeriv {s : ℝ} (hs : 1 < s) :
    HasDerivAt hvPhi2ExpRevDeriv
      (-2 ^ (s + 1) * Real.log 2 * hvPhi2ExpNumRev (2 ^ s) /
        ((2 ^ s - 2) ^ 2 * (2 ^ s - 1) ^ 2)) s := by
  have h2s_gt2 : 2 < (2 : ℝ) ^ s := two_lt_two_rpow' hs
  have h2sm1 : (2 : ℝ) ^ s - 1 ≠ 0 := by linarith
  have h2sm2 : (2 : ℝ) ^ s - 2 ≠ 0 := by linarith
  have h2_d := hasDerivAt_two_rpow' s
  have hpart1 :=
    (((h2_d.sub_const 1).log h2sm1).sub ((h2_d.sub_const 2).log h2sm2)).const_mul (-2)
  have hnum := ((((hasDerivAt_id s).sub_const 1).const_mul 2).mul h2_d).mul_const (Real.log 2)
  have hden := (h2_d.sub_const 1).mul (h2_d.sub_const 2)
  refine ((hpart1.add (hnum.div hden (mul_ne_zero h2sm1 h2sm2))).congr_of_eventuallyEq
    ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    have hx2s := two_lt_two_rpow' hx
    simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply, id_eq, hvPhi2ExpRevDeriv]
    rw [Real.log_div (by linarith) (by linarith)]
  · simp only [Pi.mul_apply, id_eq, hvPhi2ExpNumRev]
    rw [Real.log_rpow zero_lt_two s, log_four_eq', Real.rpow_add zero_lt_two, Real.rpow_one]
    field_simp [h2sm1, h2sm2]; ring

/-- Lemma 6: Convexity of `s ↦ -2 * (s - 1) * Real.log ((2 ^ s - 1) / (2 ^ s - 2))` on
`[4 / 3, 2]`. -/
theorem hvPhi2_exp_convexOn :
    ConvexOn ℝ (Set.Icc (4 / 3 : ℝ) 2)
      (fun s ↦ -2 * (s - 1) * Real.log ((2 ^ s - 1) / (2 ^ s - 2))) := by
  change ConvexOn ℝ (Set.Icc (4 / 3 : ℝ) 2) hvPhi2ExpRev
  have hd2 : ∀ s ∈ interior (Set.Icc (4 / 3 : ℝ) 2),
      HasDerivAt (deriv hvPhi2ExpRev)
        (-2 ^ (s + 1) * Real.log 2 * hvPhi2ExpNumRev (2 ^ s) /
          ((2 ^ s - 2) ^ 2 * (2 ^ s - 1) ^ 2)) s := fun s hs ↦ by
    rw [interior_Icc] at hs
    refine (hasDerivAt_hvPhi2ExpRevDeriv (by linarith [hs.1])).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds (by linarith [hs.1] : (1 : ℝ) < s)] with x hx
    exact (hasDerivAt_hvPhi2ExpRev hx).deriv
  refine convexOn_of_deriv2_nonneg (convex_Icc _ _)
    (fun s hs ↦ (hasDerivAt_hvPhi2ExpRev (by linarith [hs.1])).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_hvPhi2ExpRev
      (by linarith [(interior_subset hs).1])).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hd2 s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
  change 0 ≤ deriv (deriv hvPhi2ExpRev) s
  rw [(hd2 s hs).deriv, interior_Icc] at *
  have hlo : (2 : ℝ) ≤ (2 : ℝ) ^ s := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hs.1] : (1 : ℝ) ≤ s)
  have hhi : (2 : ℝ) ^ s ≤ 4 := by
    simpa [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using
      Real.rpow_le_rpow_of_exponent_le one_le_two hs.2.le
  exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg zero_le_two _))
      (Real.log_nonneg one_le_two))
    (hvPhi2ExpNumRev_nonpos ⟨hlo, hhi⟩)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-! ### Nonpositivity of `hvPhi2` on `[8/5, 2]` and `[4/3, 8/5]`, and Conclusion -/

private lemma hvPhi2_eq_split {s : ℝ} (hs : 1 < s) :
    hvPhi2 s = s * Real.log 2 + Real.log (9 / 4) + hvPhi2TrigRev s + hvPhi2ExpRev s := by
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * s)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
  simp only [hvPhi2_apply, hvPhi2TrigRev, hvPhi2ExpRev]
  rw [Real.log_mul two_ne_zero hsin_pos.ne']
  ring

/-- Nonpositivity of `hvPhi2` on `[8 / 5, 2]`. -/
theorem hvPhi2_nonpos_of_mem_Icc_eight_fifths_two {s : ℝ} (hs : s ∈ Set.Icc (8 / 5 : ℝ) 2) :
    hvPhi2 s ≤ 0 := by
  let g : ℝ → ℝ := fun x ↦ Real.log (9 / 4) + hvPhi2ExpRev x
  have hconv : ConvexOn ℝ (Set.Icc (8 / 5 : ℝ) 2) g :=
    (convexOn_const (Real.log (9 / 4)) (convex_Icc _ _)).add
      (hvPhi2_exp_convexOn.subset (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩) (convex_Icc _ _))
  have hg2 : g 2 ≤ 0 := by
    dsimp [g, hvPhi2ExpRev]
    rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    have hlog94 : Real.log (9 / 4 : ℝ) = 2 * Real.log (3 / 2) := by
      rw [show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    rw [show ((4 : ℝ) - 1) / (4 - 2) = 3 / 2 by norm_num, hlog94]
    linarith
  have hg85 : g (8 / 5) ≤ 0 := by
    let u : ℝ := (2 : ℝ) ^ (8 / 5 : ℝ)
    have hu5 : u ^ (5 : ℕ) = 256 := by
      dsimp [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      norm_num
    have hu_lt : u < 3.032 := by
      by_contra! hle
      have hpow : (3.032 : ℝ) ^ (5 : ℕ) ≤ u ^ (5 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hle 5
      rw [hu5] at hpow
      norm_num at hpow
    have hu_gt2 : 2 < u := two_lt_two_rpow' (by norm_num)
    have hratio_ge : (254 : ℝ) / 129 ≤ (u - 1) / (u - 2) :=
      (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
    have h5g : 5 * g (8 / 5) =
        Real.log ((9 / 4 : ℝ) ^ (5 : ℕ)) - Real.log (((u - 1) / (u - 2)) ^ (6 : ℕ)) := by
      dsimp [g, hvPhi2ExpRev]
      rw [Real.log_pow, Real.log_pow]
      push_cast
      dsimp [u]
      ring
    have hpow_lt : (9 / 4 : ℝ) ^ (5 : ℕ) < ((u - 1) / (u - 2)) ^ (6 : ℕ) := by
      have h1 : (9 / 4 : ℝ) ^ (5 : ℕ) < (254 / 129 : ℝ) ^ (6 : ℕ) := by norm_num
      have h2 : (254 / 129 : ℝ) ^ (6 : ℕ) ≤ ((u - 1) / (u - 2)) ^ (6 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hratio_ge 6
      exact lt_of_lt_of_le h1 h2
    have hlog_lt :
        Real.log ((9 / 4 : ℝ) ^ (5 : ℕ)) < Real.log (((u - 1) / (u - 2)) ^ (6 : ℕ)) :=
      Real.log_lt_log (by positivity) hpow_lt
    linarith
  have hgs : g s ≤ 0 := convex_nonpos_of_endpoints hconv (by norm_num) hs hg85 hg2
  have htrig := hvPhi2TrigRev_le_tangent_two ⟨by linarith [hs.1], hs.2⟩
  rw [log_four_eq'] at htrig
  rw [hvPhi2_eq_split (by linarith [hs.1])]
  dsimp [g] at hgs
  linarith

/-- Nonpositivity of `hvPhi2` on `[4 / 3, 8 / 5]`. -/
theorem hvPhi2_nonpos_of_mem_Icc_four_thirds_eight_fifths {s : ℝ}
    (hs : s ∈ Set.Icc (4 / 3 : ℝ) (8 / 5)) : hvPhi2 s ≤ 0 := by
  let g : ℝ → ℝ := fun x ↦
    Real.pi * (3 - 2 * x) / (9 * Real.sqrt 3) + x * Real.log 2 - Real.log (4 / 3) +
      hvPhi2ExpRev x
  have haff_conv : ConvexOn ℝ (Set.Icc (4 / 3 : ℝ) (8 / 5))
      (fun x ↦ Real.pi * (3 - 2 * x) / (9 * Real.sqrt 3) + x * Real.log 2 -
        Real.log (4 / 3)) :=
    ⟨convex_Icc _ _, fun x _ y _ a b _ _ hab ↦ by
      simp only [smul_eq_mul]
      have heq :
          Real.pi * (3 - 2 * (a * x + b * y)) / (9 * Real.sqrt 3) +
            (a * x + b * y) * Real.log 2 - Real.log (4 / 3) =
          a * (Real.pi * (3 - 2 * x) / (9 * Real.sqrt 3) + x * Real.log 2 - Real.log (4 / 3)) +
            b * (Real.pi * (3 - 2 * y) / (9 * Real.sqrt 3) + y * Real.log 2 -
              Real.log (4 / 3)) := by
        calc Real.pi * (3 - 2 * (a * x + b * y)) / (9 * Real.sqrt 3) +
              (a * x + b * y) * Real.log 2 - Real.log (4 / 3)
            = Real.pi * (3 * (a + b) - 2 * (a * x + b * y)) / (9 * Real.sqrt 3) +
                (a * x + b * y) * Real.log 2 - (a + b) * Real.log (4 / 3) := by
              rw [hab, mul_one, one_mul]
          _ = _ := by ring
      exact heq.le⟩
  have hconv : ConvexOn ℝ (Set.Icc (4 / 3 : ℝ) (8 / 5)) g :=
    haff_conv.add (hvPhi2_exp_convexOn.subset (fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩)
      (convex_Icc _ _))
  have hg43 : g (4 / 3) ≤ 0 := by
    let c : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
    have hc3 : c ^ (3 : ℕ) = 2 := by
      dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
    have hc_gt1 : 1 < c := by
      by_contra! hle
      have hpow : c ^ (3 : ℕ) ≤ (1 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) hle 3
      rw [hc3] at hpow
      norm_num at hpow
    have hc_lt : c < 1.26 := by
      by_contra! hle
      have hpow : (1.26 : ℝ) ^ (3 : ℕ) ≤ c ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hle 3
      rw [hc3] at hpow
      norm_num at hpow
    have h243 : (2 : ℝ) ^ (4 / 3 : ℝ) = 2 * c := by
      dsimp [c]; rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num,
        Real.rpow_add zero_lt_two, Real.rpow_one]
    have hc_ratio : (c - 1) / (2 * c - 1) < 13 / 76 :=
      (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
    have hc_ratio_nn : 0 ≤ (c - 1) / (2 * c - 1) := div_nonneg (by linarith) (by linarith)
    have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), log_four_eq']
    have hlog_c : Real.log ((2 * c - 1) / (2 * c - 2)) =
        Real.log (2 * c - 1) - Real.log 2 - Real.log (c - 1) := by
      rw [show 2 * c - 2 = 2 * (c - 1) by ring, Real.log_div (by linarith) (by linarith),
        Real.log_mul two_ne_zero (by linarith)]
      ring
    have hlog_ratio : Real.log (((c - 1) / (2 * c - 1)) ^ (2 : ℕ)) =
        2 * (Real.log (c - 1) - Real.log (2 * c - 1)) := by
      rw [Real.log_pow, Real.log_div (by linarith) (by linarith)]; push_cast; ring
    have hlog27 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
      rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have h3g : 3 * g (4 / 3) =
        Real.pi / (9 * Real.sqrt 3) + Real.log (27 * ((c - 1) / (2 * c - 1)) ^ (2 : ℕ)) := by
      have hc2_pos : 0 < ((c - 1) / (2 * c - 1)) ^ (2 : ℕ) :=
        pow_pos (div_pos (by linarith) (by linarith)) 2
      dsimp [g, hvPhi2ExpRev]
      rw [h243, hlog43, hlog_c, Real.log_mul (by norm_num) hc2_pos.ne', hlog27, hlog_ratio]
      ring
    have hsqrt3_gt : 1.732 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hpi_ub : Real.pi / (9 * Real.sqrt 3) < 0.2016 :=
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_lt_d4])
    have hexp_ub : (1 : ℝ) - 0.2016 ≤ Real.exp (-0.2016) := by
      linarith [Real.add_one_le_exp (-0.2016 : ℝ)]
    have hexp_pi : Real.exp (-0.2016) < Real.exp (-(Real.pi / (9 * Real.sqrt 3))) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hpow_ub : 27 * ((c - 1) / (2 * c - 1)) ^ (2 : ℕ) < 1 - 0.2016 := by
      have hsq : ((c - 1) / (2 * c - 1)) ^ (2 : ℕ) < (13 / 76 : ℝ) ^ (2 : ℕ) := by nlinarith
      nlinarith [show 27 * (13 / 76 : ℝ) ^ (2 : ℕ) < 1 - 0.2016 by norm_num]
    have hlog_ub : Real.log (27 * ((c - 1) / (2 * c - 1)) ^ (2 : ℕ)) <
        -(Real.pi / (9 * Real.sqrt 3)) := by
      have hpos : 0 < 27 * ((c - 1) / (2 * c - 1)) ^ (2 : ℕ) :=
        mul_pos (by norm_num) (pow_pos (div_pos (by linarith) (by linarith)) 2)
      have hl := Real.log_lt_log hpos (lt_of_lt_of_le (lt_of_lt_of_le hpow_ub hexp_ub) hexp_pi.le)
      rwa [Real.log_exp] at hl
    linarith
  have hg85 : g (8 / 5) ≤ 0 := by
    let d : ℝ := (2 : ℝ) ^ (3 / 5 : ℝ)
    have hd5 : d ^ (5 : ℕ) = 8 := by
      dsimp [d]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
    have hd_gt1 : 1 < d := by
      by_contra! hle
      have hpow : d ^ (5 : ℕ) ≤ (1 : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ (by positivity) hle 5
      rw [hd5] at hpow
      norm_num at hpow
    have hd_lt : d < 1.52 := by
      by_contra! hle
      have hpow : (1.52 : ℝ) ^ (5 : ℕ) ≤ d ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hle 5
      rw [hd5] at hpow
      norm_num at hpow
    have h285 : (2 : ℝ) ^ (8 / 5 : ℝ) = 2 * d := by
      dsimp [d]; rw [show (8 / 5 : ℝ) = 1 + 3 / 5 by norm_num,
        Real.rpow_add zero_lt_two, Real.rpow_one]
    have hd_ratio : (d - 1) / (2 * d - 1) < 13 / 51 :=
      (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
    have hd_ratio_nn : 0 ≤ (d - 1) / (2 * d - 1) := div_nonneg (by linarith) (by linarith)
    have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), log_four_eq']
    have hlog_d : Real.log ((2 * d - 1) / (2 * d - 2)) =
        Real.log (2 * d - 1) - Real.log 2 - Real.log (d - 1) := by
      rw [show 2 * d - 2 = 2 * (d - 1) by ring, Real.log_div (by linarith) (by linarith),
        Real.log_mul two_ne_zero (by linarith)]
      ring
    have hlog_ratio : Real.log (((d - 1) / (2 * d - 1)) ^ (6 : ℕ)) =
        6 * (Real.log (d - 1) - Real.log (2 * d - 1)) := by
      rw [Real.log_pow, Real.log_div (by linarith) (by linarith)]; push_cast; ring
    have hlog3888 : Real.log (3888 : ℝ) = 4 * Real.log 2 + 5 * Real.log 3 := by
      rw [show (3888 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (5 : ℕ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      push_cast; ring
    have h5g : 5 * g (8 / 5) =
        -(Real.pi / (9 * Real.sqrt 3)) + Real.log (3888 * ((d - 1) / (2 * d - 1)) ^ (6 : ℕ)) := by
      have hd6_pos : 0 < ((d - 1) / (2 * d - 1)) ^ (6 : ℕ) :=
        pow_pos (div_pos (by linarith) (by linarith)) 6
      dsimp [g, hvPhi2ExpRev]
      rw [h285, hlog43, hlog_d, Real.log_mul (by norm_num) hd6_pos.ne', hlog3888, hlog_ratio]
      ring
    have hsqrt3_lt : Real.sqrt 3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hpi_lb : 0.2015 < Real.pi / (9 * Real.sqrt 3) :=
      (lt_div_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_d4])
    have hexp_lb : (1.2015 : ℝ) ≤ Real.exp 0.2015 := by
      linarith [Real.add_one_le_exp (0.2015 : ℝ)]
    have hexp_pi : Real.exp 0.2015 < Real.exp (Real.pi / (9 * Real.sqrt 3)) :=
      Real.exp_lt_exp.mpr hpi_lb
    have hpow_le : ((d - 1) / (2 * d - 1)) ^ (6 : ℕ) ≤ (13 / 51 : ℝ) ^ (6 : ℕ) :=
      pow_le_pow_left₀ hd_ratio_nn hd_ratio.le 6
    have hprod_lt : 3888 * ((d - 1) / (2 * d - 1)) ^ (6 : ℕ) < 1.2015 := by
      nlinarith [show (3888 : ℝ) * (13 / 51 : ℝ) ^ (6 : ℕ) < 1.2015 by norm_num]
    have hlog_ub : Real.log (3888 * ((d - 1) / (2 * d - 1)) ^ (6 : ℕ)) <
        Real.pi / (9 * Real.sqrt 3) := by
      have hpos : 0 < 3888 * ((d - 1) / (2 * d - 1)) ^ (6 : ℕ) :=
        mul_pos (by norm_num) (pow_pos (div_pos (by linarith) (by linarith)) 6)
      have hl := Real.log_lt_log hpos (lt_of_lt_of_le (lt_of_lt_of_le hprod_lt hexp_lb) hexp_pi.le)
      rwa [Real.log_exp] at hl
    linarith
  have hgs : g s ≤ 0 := convex_nonpos_of_endpoints hconv (by norm_num) hs hg43 hg85
  have htrig := hvPhi2TrigRev_le_tangent_three_halves ⟨hs.1, by linarith [hs.2]⟩
  have htrig_rew : -(2 * Real.pi / (9 * Real.sqrt 3)) * (s - 3 / 2) =
      Real.pi * (3 - 2 * s) / (9 * Real.sqrt 3) := by ring
  rw [htrig_rew] at htrig
  have hlog_eq : Real.log (9 / 4 : ℝ) - Real.log 3 = -Real.log (4 / 3 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  rw [hvPhi2_eq_split (by linarith [hs.1])]
  dsimp [g] at hgs
  linarith

/-- Nonpositivity of `hvPhi2` on `[4 / 3, 2]`. -/
theorem hvPhi2_nonpos {s : ℝ} (hs : s ∈ Set.Icc (4 / 3 : ℝ) 2) : hvPhi2 s ≤ 0 := by
  by_cases hs85 : s ≤ 8 / 5
  · exact hvPhi2_nonpos_of_mem_Icc_four_thirds_eight_fifths ⟨hs.1, hs85⟩
  · exact hvPhi2_nonpos_of_mem_Icc_eight_fifths_two ⟨le_of_not_ge hs85, hs.2⟩

/-- Nonpositivity of `hvF2 r p (rieszConjExp p)` for `2 < p < 4` and `r ∈ [1 / 2, 1)`. -/
theorem hvF2_nonpos_of_mem_Ico {p r : ℝ} (hp : p ∈ Set.Ioo (2 : ℝ) 4)
    (hr : r ∈ Set.Ico (1 / 2 : ℝ) 1) : hvF2 r p (rieszConjExp p) ≤ 0 := by
  have hs_mem := rieszConjExp_mem_Ioo_four_thirds_two hp.1 hp.2
  have hhalf : hvF2 (1 / 2) p (rieszConjExp p) ≤ 0 :=
    (hvF2_half_nonpos_iff_hvPhi2_nonpos hp rfl).mpr
      (hvPhi2_nonpos ⟨hs_mem.1.le, hs_mem.2.le⟩)
  exact le_trans (hvF2_antitoneOn_gt_two hp ⟨le_rfl, by norm_num⟩ hr hr.1) hhalf

/-- Main one-variable reverse boundary inequality: `hvF r p (rieszConjExp p) ≤ 0` for
`2 < p < 4` and `r ∈ [0, 1]`. -/
theorem hvF_nonpos_of_mem_Ioo {p r : ℝ} (hp : p ∈ Set.Ioo (2 : ℝ) 4)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : hvF r p (rieszConjExp p) ≤ 0 :=
  hvF_nonpos_of_hvF1_hvF2 hp rfl
    (fun _ hx ↦ hvF1_nonpos_of_mem_Ioc hp hx) (fun _ hx ↦ hvF2_nonpos_of_mem_Ico hp hx) r hr

end Papers.arxiv_2408_17093

end
