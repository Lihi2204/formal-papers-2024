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

public import Papers.arxiv_2408_17093.LemmaOneAndFirstCase

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lemma 2, Second Direct-Riesz Case, and Counterexample at `s = 4` for `arxiv:2408.17093`

Proves Lemma 2 (`auxTrigKernel_neg` and `auxTrigKernel_antitoneOn`), monotonicity of `hvF2` on
`[1/2, 1)`, convexity and the secant bound for `p ↦ (2 ^ rieszConjExp p - 1) /
(2 ^ rieszConjExp p - 2)` on `[4/3, 2]`, nonnegativity of `hvPhi2` and `hvF2 (1/2)` across both
subintervals `p ∈ [5/3, 2]` and `p ∈ (4/3, 5/3]`, the full direct-Riesz one-variable boundary
inequality `hvF_nonneg_of_mem_Ioo` on `(4/3, 2) × [0, 1]`, and the counterexample
`hvPhi_counterexample_at_four` at `s = 4`.

## Main declarations

* `Papers.arxiv_2408_17093.auxTrigKernel`,
  `Papers.arxiv_2408_17093.auxTrigKernel_neg`,
  `Papers.arxiv_2408_17093.auxTrigKernel_antitoneOn`: auxiliary trigonometric kernel in the
  second derivative of `hvPhi2` and its negativity and monotonicity on `[2, 4]`.
* `Papers.arxiv_2408_17093.hasDerivAt_hvF2`,
  `Papers.arxiv_2408_17093.hvF2_monotoneOn`: derivative and monotonicity of `hvF2` on
  `[1/2, 1)`.
* `Papers.arxiv_2408_17093.two_rpow_rieszConjExp_ratio_convexOn`,
  `Papers.arxiv_2408_17093.two_rpow_rieszConjExp_ratio_le_secant`: convexity and secant bound
  on `[4/3, 2]`.
* `Papers.arxiv_2408_17093.hvF2_half_nonneg_iff_hvPhi2_nonneg`,
  `Papers.arxiv_2408_17093.hvPhi2_nonneg`,
  `Papers.arxiv_2408_17093.hvF2_nonneg_of_mem_Ico`: positivity of `hvPhi2` on `[2, 4]` and
  `hvF2` on `[1/2, 1)`.
* `Papers.arxiv_2408_17093.hvF_nonneg_of_mem_Ioo`: nonnegativity of `hvF r p (rieszConjExp p)`
  for `p ∈ (4/3, 2)` and `r ∈ [0, 1]`.
* `Papers.arxiv_2408_17093.hvPhi_counterexample_at_four`: counterexample at `s = 4`.

## Source correspondence

Corresponds to
`Riesz-inequalities-and-reverse-Riesz-inequalities.tex`
(as retrieved, `arXiv:2408.17093`), Section 1 counterexample (L123), Subsection 2.2 (L342–535),
and Lemma 2 (`\label{auxiliary-lemma-1-second-inequality}`, L536–564), under standard Lean
axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_17093

/-! ### Elementary Helpers -/

private lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num

private lemma two_lt_two_rpow {s : ℝ} (hs : 1 < s) : 2 < (2 : ℝ) ^ s := by
  simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs

private lemma two_rpow_mem_Icc_four_six {s : ℝ} (hs : s ∈ Set.Icc (2 : ℝ) (5 / 2)) :
    (2 : ℝ) ^ s ∈ Set.Icc (4 : ℝ) 6 := by
  have h4 : (4 : ℝ) ≤ 2 ^ s :=
    (by norm_num : (4 : ℝ) = 2 ^ (2 : ℝ)) ▸ Real.rpow_le_rpow_of_exponent_le one_le_two hs.1
  have h252 : (2 : ℝ) ^ (5 / 2 : ℝ) < 6 := by
    rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num : (0 : ℝ) ≤ 6)
      (by norm_num : (0 : ℝ) < 2), ← Real.rpow_mul zero_le_two]
    norm_num
  exact ⟨h4, le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two hs.2) h252.le⟩

private lemma hasDerivAt_two_rpow (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ x) (2 ^ s * Real.log 2) s := by
  have h := ((hasDerivAt_id s).const_mul (Real.log 2)).exp
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_ <;>
    simp [Real.rpow_def_of_pos zero_lt_two, mul_comm]

private lemma hasDerivAt_pi_div (s : ℝ) (hs : s ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.pi / x) (-Real.pi / s ^ 2) s :=
  ((hasDerivAt_const s Real.pi).div (hasDerivAt_id s) hs).congr_deriv
    (by simp only [id_eq]; ring)

private lemma hasDerivAt_pi_div_two_mul {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.pi / (2 * x)) (-Real.pi / (2 * s ^ 2)) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
  exact ((hasDerivAt_const s Real.pi).div h1 (mul_ne_zero two_ne_zero hs)).congr_deriv (by ring)

private lemma convex_le_secant {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hab : a < b) (hx : x ∈ Set.Icc a b) :
    f x ≤ f a + (f b - f a) / (b - a) * (x - a) := by
  let t : ℝ := (x - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hx.2])
  have hcomb : (1 - t) * a + t * b = x := by dsimp [t]; field_simp [(sub_pos.mpr hab).ne']; ring
  have hfx := hf.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, hcomb] at hfx
  have hrhs : (1 - t) * f a + t * f b = f a + (f b - f a) / (b - a) * (x - a) := by
    dsimp [t]; field_simp [(sub_pos.mpr hab).ne']; ring
  linarith

private lemma concave_ge_secant {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (hab : a < b) (hx : x ∈ Set.Icc a b) :
    f a + (f b - f a) / (b - a) * (x - a) ≤ f x := by
  let t : ℝ := (x - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hx.2])
  have hcomb : (1 - t) * a + t * b = x := by dsimp [t]; field_simp [(sub_pos.mpr hab).ne']; ring
  have hfx := hf.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, hcomb] at hfx
  have hlhs : (1 - t) * f a + t * f b = f a + (f b - f a) / (b - a) * (x - a) := by
    dsimp [t]; field_simp [(sub_pos.mpr hab).ne']; ring
  linarith

private lemma concave_nonneg_of_endpoints {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (hab : a < b) (hx : x ∈ Set.Icc a b)
    (ha : 0 ≤ f a) (hb : 0 ≤ f b) : 0 ≤ f x := by
  have hsec := concave_ge_secant hf hab hx
  have hlin : 0 ≤ ((b - x) * f a + (x - a) * f b) / (b - a) :=
    div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) ha)
      (mul_nonneg (sub_nonneg.mpr hx.1) hb)) (sub_pos.mpr hab).le
  have heq : f a + (f b - f a) / (b - a) * (x - a) =
      ((b - x) * f a + (x - a) * f b) / (b - a) := by
    field_simp [(sub_pos.mpr hab).ne']; ring
  linarith

/-! ### Lemma 2: Negativity and Monotonicity of `auxTrigKernel` -/

/-- Auxiliary trigonometric kernel appearing in the second derivative of `hvPhi2`. -/
def auxTrigKernel (s : ℝ) : ℝ :=
  Real.pi * (Real.sin (Real.pi / s))⁻¹ *
    (s * (Real.pi * (Real.sin (Real.pi / s))⁻¹ - 4) -
      Real.pi * (s - 2) * (Real.cos (Real.pi / s) / Real.sin (Real.pi / s))) / s

theorem auxTrigKernel_def :
    auxTrigKernel = fun s : ℝ ↦
      Real.pi * (Real.sin (Real.pi / s))⁻¹ *
        (s * (Real.pi * (Real.sin (Real.pi / s))⁻¹ - 4) -
          Real.pi * (s - 2) * (Real.cos (Real.pi / s) / Real.sin (Real.pi / s))) / s := by
  ext s; rw [auxTrigKernel]

@[simp]
theorem auxTrigKernel_apply (s : ℝ) :
    auxTrigKernel s =
      Real.pi * (Real.sin (Real.pi / s))⁻¹ *
        (s * (Real.pi * (Real.sin (Real.pi / s))⁻¹ - 4) -
          Real.pi * (s - 2) * (Real.cos (Real.pi / s) / Real.sin (Real.pi / s))) / s := by
  rw [auxTrigKernel]

private def auxLemma2Omega (t : ℝ) : ℝ :=
  -2 * Real.pi * t + Real.sin (2 * Real.pi * t) - Real.pi * Real.cos (Real.pi * t) + Real.pi

private lemma hasDerivAt_auxLemma2Omega (t : ℝ) :
    HasDerivAt auxLemma2Omega
      (-2 * Real.pi + 2 * Real.pi * Real.cos (2 * Real.pi * t) +
        Real.pi ^ 2 * Real.sin (Real.pi * t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -2 * Real.pi * x) (-2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 * Real.pi)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * x))
      (2 * Real.pi * Real.cos (2 * Real.pi * t)) t := by
    simpa [Function.comp_def] using ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (2 * Real.pi))).congr_deriv (by ring)
  have h3 : HasDerivAt (fun x : ℝ ↦ Real.pi * Real.cos (Real.pi * x))
      (-(Real.pi ^ 2 * Real.sin (Real.pi * t))) t := by
    simpa [Function.comp_def] using (((Real.hasDerivAt_cos (Real.pi * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul Real.pi)).const_mul Real.pi).congr_deriv
      (by ring)
  refine (((h1.add h2).sub h3).add_const Real.pi).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [auxLemma2Omega]) |>.congr_deriv (by ring)

private lemma hasDerivAt_auxLemma2OmegaDeriv (t : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ -2 * Real.pi + 2 * Real.pi * Real.cos (2 * Real.pi * x) +
        Real.pi ^ 2 * Real.sin (Real.pi * x))
      (Real.pi ^ 2 * (Real.pi - 8 * Real.sin (Real.pi * t)) * Real.cos (Real.pi * t)) t := by
  have hcos : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * Real.cos (2 * Real.pi * x))
      (-4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * t)) t := by
    simpa [Function.comp_def] using (((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (2 * Real.pi))).const_mul
      (2 * Real.pi)).congr_deriv (by ring)
  have hsin : HasDerivAt (fun x : ℝ ↦ Real.pi ^ 2 * Real.sin (Real.pi * x))
      (Real.pi ^ 3 * Real.cos (Real.pi * t)) t := by
    simpa [Function.comp_def] using (((Real.hasDerivAt_sin (Real.pi * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul Real.pi)).const_mul (Real.pi ^ 2)).congr_deriv
      (by ring)
  refine ((hcos.const_add (-2 * Real.pi)).add hsin).congr_deriv ?_
  rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sin_two_mul]; ring

private lemma auxLemma2Omega_nonneg {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    0 ≤ auxLemma2Omega t := by
  have hd2 : ∀ x ∈ interior (Set.Icc (1 / 4 : ℝ) (1 / 2)),
      HasDerivAt (deriv auxLemma2Omega)
        (Real.pi ^ 2 * (Real.pi - 8 * Real.sin (Real.pi * x)) * Real.cos (Real.pi * x)) x :=
    fun x _ ↦ (hasDerivAt_auxLemma2OmegaDeriv x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (hasDerivAt_auxLemma2Omega y).deriv)
  have hconc : ConcaveOn ℝ (Set.Icc (1 / 4 : ℝ) (1 / 2)) auxLemma2Omega := by
    refine concaveOn_of_deriv2_nonpos (convex_Icc _ _)
      (fun x _ ↦ (hasDerivAt_auxLemma2Omega x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_auxLemma2Omega x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hd2 x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    change deriv (deriv auxLemma2Omega) x ≤ 0
    rw [(hd2 x hx).deriv, interior_Icc] at *
    have hsin_ge : Real.sin (Real.pi / 4) ≤ Real.sin (Real.pi * x) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos, hx.1], by nlinarith [Real.pi_pos, hx.2]⟩
        (by nlinarith [Real.pi_pos, hx.1])
    rw [Real.sin_pi_div_four] at hsin_ge
    have hsqrt2 : (1.41 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hcos_nonneg : 0 ≤ Real.cos (Real.pi * x) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [Real.pi_pos, hx.1], by nlinarith [Real.pi_pos, hx.2]⟩
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith [Real.pi_lt_d4])) hcos_nonneg
  have ha : 0 ≤ auxLemma2Omega (1 / 4) := by
    simp only [auxLemma2Omega]
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
      show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_two, Real.cos_pi_div_four]
    have hsqrt2 : Real.sqrt 2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [Real.pi_pos, Real.pi_lt_d4]
  have hb : 0 ≤ auxLemma2Omega (1 / 2) := by
    simp only [auxLemma2Omega]
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi, Real.cos_pi_div_two]
    linarith
  exact concave_nonneg_of_endpoints hconc (by norm_num) ht ha hb

private def auxLemma2Psi (t : ℝ) : ℝ :=
  -(Real.pi * (2 * t - 1) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) +
    Real.pi * (Real.sin (Real.pi * t))⁻¹ - 4)

private lemma hasDerivAt_auxLemma2Psi {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt auxLemma2Psi (-Real.pi / Real.sin (Real.pi * t) ^ 2 * auxLemma2Omega t) t := by
  have hsin_pos : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])
  have hin : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hsin_d : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x))
      (Real.pi * Real.cos (Real.pi * t)) t := by
    simpa [Function.comp_def] using
      ((Real.hasDerivAt_sin (Real.pi * t)).comp t hin).congr_deriv (by ring)
  have hcos_d : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi * x))
      (-Real.pi * Real.sin (Real.pi * t)) t := by
    simpa [Function.comp_def] using
      ((Real.hasDerivAt_cos (Real.pi * t)).comp t hin).congr_deriv (by ring)
  have hcot : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi * x) / Real.sin (Real.pi * x))
      (-Real.pi / Real.sin (Real.pi * t) ^ 2) t := by
    refine (hcos_d.div hsin_d hsin_pos.ne').congr_deriv ?_
    rw [show -Real.pi * Real.sin (Real.pi * t) * Real.sin (Real.pi * t) -
        Real.cos (Real.pi * t) * (Real.pi * Real.cos (Real.pi * t)) =
      -Real.pi * (Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) by ring,
      Real.sin_sq_add_cos_sq, mul_one]
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * (2 * x - 1)) (2 * Real.pi) t := by
    simpa using (((hasDerivAt_id t).const_mul 2).sub_const 1).const_mul Real.pi |>.congr_deriv
      (by ring)
  have hinv := (hsin_d.inv hsin_pos.ne').const_mul Real.pi
  refine ((((hlin.mul hcot).add hinv).sub_const 4).neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [auxLemma2Psi])).congr_deriv ?_
  simp only [auxLemma2Omega]
  rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sin_two_mul]
  field_simp [hsin_pos.ne']; ring

private lemma auxLemma2Psi_antitoneOn :
    AntitoneOn auxLemma2Psi (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
  have hsub : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), x ∈ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x hx ↦ (hasDerivAt_auxLemma2Psi (hsub x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_auxLemma2Psi
      (hsub x (interior_subset hx))).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  have hxm := interior_subset hx
  rw [(hasDerivAt_auxLemma2Psi (hsub x hxm)).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))
    (auxLemma2Omega_nonneg hxm)

private lemma auxLemma2Psi_pos {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    0 < auxLemma2Psi t := by
  have hhalf : 0 < auxLemma2Psi (1 / 2) := by
    simp only [auxLemma2Psi]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
      Real.cos_pi_div_two]
    linarith [Real.pi_lt_four]
  exact lt_of_lt_of_le hhalf (auxLemma2Psi_antitoneOn ht ⟨by norm_num, le_rfl⟩ ht.2)

private lemma auxTrigKernel_eq_neg_mul {s : ℝ} (hs : s ≠ 0) :
    auxTrigKernel s = -(Real.pi * (Real.sin (Real.pi * s⁻¹))⁻¹ * auxLemma2Psi s⁻¹) := by
  simp only [auxTrigKernel_apply, auxLemma2Psi, div_eq_mul_inv]; field_simp [hs]; ring

private lemma inv_mem_Icc_of_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (2 : ℝ) 4) :
    s⁻¹ ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
  rw [inv_eq_one_div]
  exact ⟨one_div_le_one_div_of_le (by linarith [hs.1]) hs.2,
    one_div_le_one_div_of_le (by norm_num) hs.1⟩

/-- Lemma 2 (negativity): `auxTrigKernel s < 0` on `[2, 4]`. -/
theorem auxTrigKernel_neg {s : ℝ} (hs : s ∈ Set.Icc (2 : ℝ) 4) : auxTrigKernel s < 0 := by
  have ht := inv_mem_Icc_of_mem_Icc hs
  have hsin_pos : 0 < Real.sin (Real.pi * s⁻¹) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith [ht.1]))
      (by nlinarith [Real.pi_pos, ht.2])
  rw [auxTrigKernel_eq_neg_mul (by linarith [hs.1])]
  exact neg_lt_zero.mpr (mul_pos (mul_pos Real.pi_pos (inv_pos.mpr hsin_pos))
    (auxLemma2Psi_pos ht))

/-- Lemma 2 (monotonicity): `auxTrigKernel` is antitone on `[2, 4]`. -/
theorem auxTrigKernel_antitoneOn : AntitoneOn auxTrigKernel (Set.Icc (2 : ℝ) 4) := by
  have hsin_pos : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), 0 < Real.sin (Real.pi * t) := fun t ht ↦
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith [ht.1]))
      (by nlinarith [Real.pi_pos, ht.2])
  have hcsc_anti : AntitoneOn (fun t : ℝ ↦ Real.pi * (Real.sin (Real.pi * t))⁻¹)
      (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
    intro a ha b hb hab
    have hsin_le : Real.sin (Real.pi * a) ≤ Real.sin (Real.pi * b) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by nlinarith [Real.pi_pos, ha.1], by nlinarith [Real.pi_pos, ha.2]⟩
        ⟨by nlinarith [Real.pi_pos, hb.1], by nlinarith [Real.pi_pos, hb.2]⟩
        (mul_le_mul_of_nonneg_left hab Real.pi_pos.le)
    exact mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (hsin_pos b hb) (hsin_pos a ha)).mpr hsin_le) Real.pi_pos.le
  intro a ha b hb hab
  have ha_pos : 0 < a := by linarith [ha.1]
  have hb_pos : 0 < b := by linarith [hb.1]
  have ha_inv := inv_mem_Icc_of_mem_Icc ha
  have hb_inv := inv_mem_Icc_of_mem_Icc hb
  have hinv_le : b⁻¹ ≤ a⁻¹ := (inv_le_inv₀ hb_pos ha_pos).mpr hab
  rw [auxTrigKernel_eq_neg_mul ha_pos.ne', auxTrigKernel_eq_neg_mul hb_pos.ne']
  have hcsc_nonneg : 0 ≤ Real.pi * (Real.sin (Real.pi * b⁻¹))⁻¹ :=
    mul_nonneg Real.pi_pos.le (inv_nonneg.mpr (hsin_pos b⁻¹ hb_inv).le)
  linarith [mul_le_mul (hcsc_anti hb_inv ha_inv hinv_le)
    (auxLemma2Psi_antitoneOn hb_inv ha_inv hinv_le) (auxLemma2Psi_pos ha_inv).le hcsc_nonneg]

/-! ### Section 2.2: Monotonicity of `hvF2` on `[1 / 2, 1)` -/

/-- Derivative of `r ↦ hvF2 r p s` on `(0, 1)` for `1 < s`. -/
theorem hasDerivAt_hvF2 (p : ℝ) {s : ℝ} (hs : 1 < s) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ hvF2 x p s)
      (-(r ^ (p / 2 - 1) * Real.tan (Real.pi / (2 * p)) * hvF1F2Kernel r p s /
        (4 * (r - r ^ s) ^ 2 * (1 + r) ^ p))) r := by
  have hrpos : 0 < r := hr.1
  have hr1 : 0 < 1 + r := by linarith
  have hrms_pos : 0 < r - r ^ s := by
    have hlt : r ^ s < r := by
      have h := Real.rpow_lt_rpow_of_exponent_gt hrpos hr.2 hs; rwa [Real.rpow_one] at h
    linarith
  have hA : HasDerivAt (fun x : ℝ ↦ x ^ (p / 2)) ((p / 2) * r ^ (p / 2 - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hrpos.ne')
  have hB : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (1 - p)) ((1 - p) * (1 + r) ^ (-p)) r := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl hr1.ne')).comp r
      ((hasDerivAt_id r).const_add (1 : ℝ))).congr_deriv ?_
    rw [show 1 - p - 1 = -p by ring]; ring
  have hnum : HasDerivAt (fun x : ℝ ↦ 1 - x ^ s) (-s * r ^ (s - 1)) r :=
    ((Real.hasDerivAt_rpow_const (Or.inl hrpos.ne')).const_sub 1).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ ↦ x - x ^ s) (1 - s * r ^ (s - 1)) r :=
    (hasDerivAt_id r).sub (Real.hasDerivAt_rpow_const (Or.inl hrpos.ne'))
  have hcomb := (hasDerivAt_const r (1 / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p))).sub
    (((hA.mul hB).mul (hnum.div hden hrms_pos.ne')).const_mul (Real.tan (Real.pi / (2 * p)) / 2))
  refine (hcomb.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    have hxpos : 0 < x := hx.1
    have hxrs : 1 - x ^ (s - 1) ≠ 0 := by
      have : x ^ (s - 1) < 1 := Real.rpow_lt_one hxpos.le hx.2 (by linarith); linarith
    have hx_eq : x ^ (p / 2 - 1) * x = x ^ (p / 2) := by
      nth_rw 2 [← Real.rpow_one x]; rw [← Real.rpow_add hxpos]; congr 1; ring
    have hxs_eq : x * (1 - x ^ (s - 1)) = x - x ^ s := by
      rw [mul_sub, mul_one]; nth_rw 2 [← Real.rpow_one x]; rw [← Real.rpow_add hxpos]
      congr 2; ring
    have hpow1p : ((1 + x) ^ (p - 1))⁻¹ = (1 + x) ^ (1 - p) := by
      rw [← Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + x), show -(p - 1) = 1 - p by ring]
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, hvF2_apply]
    rw [← hxs_eq, ← hx_eq, ← hpow1p]; field_simp [hxpos.ne', hxrs]
  · simp only [hvF1F2Kernel_apply, Pi.mul_apply, Pi.div_apply]
    have hpow1 : r ^ (p / 2) = r * r ^ (p / 2 - 1) := by
      nth_rw 1 [show p / 2 = 1 + (p / 2 - 1) by ring]; rw [Real.rpow_add hrpos, Real.rpow_one]
    have hpow2 : (1 + r) ^ (1 - p) = (1 + r) / (1 + r) ^ p := by
      rw [Real.rpow_sub hr1, Real.rpow_one]
    have hpow3 : (1 + r) ^ (-p) = 1 / (1 + r) ^ p := by rw [Real.rpow_neg hr1.le, one_div]
    have hsm1 : r ^ (s - 1) = r ^ s / r := by rw [Real.rpow_sub hrpos, Real.rpow_one]
    have hsp1 : r ^ (s + 1) = r ^ s * r := by rw [Real.rpow_add hrpos, Real.rpow_one]
    have h2s : r ^ (2 * s) = (r ^ s) ^ 2 := by
      rw [show (2 : ℝ) * s = s * (2 : ℕ) by ring, Real.rpow_mul hrpos.le, Real.rpow_natCast]
    rw [hpow1, hpow2, hpow3, hsm1, hsp1, h2s]
    have hQ_ne : (1 + r) ^ p ≠ 0 := (Real.rpow_pos_of_pos hr1 _).ne'
    field_simp [hrpos.ne', hQ_ne, hrms_pos.ne']; ring

/-- On `[1 / 2, 1)`, `hvF2 r p (rieszConjExp p)` is monotone for `p ∈ (4 / 3, 2)`. -/
theorem hvF2_monotoneOn {p : ℝ} (hp : p ∈ Set.Ioo (4 / 3 : ℝ) 2) :
    MonotoneOn (fun r ↦ hvF2 r p (rieszConjExp p)) (Set.Ico (1 / 2 : ℝ) 1) := by
  have hp1 : 1 < p := by linarith [hp.1]
  have hs_mem := rieszConjExp_mem_Ioo_two_four hp.1 hp.2
  have hs1 : 1 < rieszConjExp p := by linarith [hs_mem.1]
  refine monotoneOn_of_deriv_nonneg (convex_Ico _ _) ?_ (fun r hr ↦ ?_) fun r hr ↦ ?_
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
    have hk := hvF1F2Kernel_nonpos ⟨hp.1.le, hp.2.le⟩ ⟨hs_mem.1.le, hs_mem.2.le⟩
      ⟨hrpos.le, hrm.2.le⟩
    have hnum := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg
      (Real.rpow_nonneg hrpos.le (p / 2 - 1)) (tan_pi_div_two_mul_pos hp1).le) hk
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hnum (by positivity))

/-! ### Section 2.2: Convexity and Secant Bound for `(2^s - 1) / (2^s - 2)` -/

private def ratioNumAux (t : ℝ) : ℝ :=
  -t * (2 + Real.log 2) + (t + 2) * Real.log t + 4 - Real.log 4

private lemma ratioNumAux_nonneg {t : ℝ} (ht : t ∈ Set.Icc (4 : ℝ) 16) : 0 ≤ ratioNumAux t := by
  let d1 : ℝ → ℝ := fun x ↦ Real.log x + 2 / x - 1 - Real.log 2
  have hd1 : ∀ x ∈ Set.Icc (4 : ℝ) 16, HasDerivAt ratioNumAux (d1 x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun y : ℝ ↦ -y * (2 + Real.log 2)) (-(2 + Real.log 2)) x := by
      simpa using ((hasDerivAt_id x).neg.mul_const (2 + Real.log 2))
    have h2 := ((hasDerivAt_id x).add_const 2).mul (Real.hasDerivAt_log hx0)
    refine ((((h1.add h2).add_const 4).sub_const (Real.log 4)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simp [Pi.add_apply, Pi.mul_apply, ratioNumAux])).congr_deriv ?_
    simp only [id_eq, d1]; field_simp [hx0]; ring
  have hd2 : ∀ x ∈ Set.Icc (4 : ℝ) 16, HasDerivAt d1 ((x - 2) / x ^ 2) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h2 := (hasDerivAt_const x (2 : ℝ)).div (hasDerivAt_id x) hx0
    refine ((((Real.hasDerivAt_log hx0).add h2).sub_const 1).sub_const
      (Real.log 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [Pi.div_apply, d1]) |>.congr_deriv ?_
    simp only [id_eq]; field_simp [hx0]; ring
  have hd1_mono : MonotoneOn d1 (Set.Icc 4 16) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx ↦ (hd2 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd2 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hxm := interior_subset hx
        rw [(hd2 x hxm).deriv]; exact div_nonneg (by linarith [hxm.1]) (sq_nonneg _)
  have hd1_4 : 0 ≤ d1 4 := by dsimp [d1]; rw [log_four_eq]; linarith [Real.log_two_gt_d9]
  have hf_mono : MonotoneOn ratioNumAux (Set.Icc 4 16) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx ↦ (hd1 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd1 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hxm := interior_subset hx
        rw [(hd1 x hxm).deriv]; exact le_trans hd1_4 (hd1_mono ⟨le_rfl, by norm_num⟩ hxm hxm.1)
  have hf_4 : 0 ≤ ratioNumAux 4 := by
    simp only [ratioNumAux]; rw [log_four_eq]; linarith [Real.log_two_gt_d9]
  exact le_trans hf_4 (hf_mono ⟨le_rfl, by norm_num⟩ ht ht.1)

private def ratioS (s : ℝ) : ℝ := (s - 1) ^ 2 * 2 ^ s / (2 ^ s - 2) ^ 2

private lemma hasDerivAt_ratioS {s : ℝ} (hs : 1 < s) :
    HasDerivAt ratioS
      (-((s - 1) * 2 ^ s * ratioNumAux (2 ^ s)) / (2 ^ s - 2) ^ 3) s := by
  have h2s_gt2 : 2 < (2 : ℝ) ^ s := two_lt_two_rpow hs
  have hden_ne : (2 : ℝ) ^ s - 2 ≠ 0 := by linarith
  have ha : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) (2 * (s - 1)) s := by
    simpa [Function.comp_def] using
      ((hasDerivAt_pow 2 (s - 1)).comp s ((hasDerivAt_id s).sub_const 1)).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ ↦ (2 ^ x - 2) ^ 2)
      (2 * (2 ^ s - 2) * (2 ^ s * Real.log 2)) s := by
    simpa [Function.comp_def] using ((hasDerivAt_pow 2 (2 ^ s - 2)).comp s
      ((hasDerivAt_two_rpow s).sub_const 2)).congr_deriv (by ring)
  refine (((ha.mul (hasDerivAt_two_rpow s)).div hden
    (pow_ne_zero 2 hden_ne)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by
      simp [Pi.div_apply, Pi.mul_apply, ratioS])).congr_deriv ?_
  simp only [Pi.mul_apply, ratioNumAux]
  rw [Real.log_rpow zero_lt_two s, log_four_eq]; field_simp [hden_ne]; ring

private lemma hasDerivAt_rieszConjExp {p : ℝ} (hp : 1 < p) :
    HasDerivAt rieszConjExp (-(rieszConjExp p - 1) ^ 2) p := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hd := (hasDerivAt_id p).div ((hasDerivAt_id p).sub_const 1) hp1
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp [rieszConjExp_apply]
  · simp only [rieszConjExp_apply, id_eq]; field_simp [hp1]; ring

private lemma hasDerivAt_conjRatio {p : ℝ} (hp : 1 < p) :
    HasDerivAt (fun x : ℝ ↦ ((2 : ℝ) ^ rieszConjExp x - 1) / ((2 : ℝ) ^ rieszConjExp x - 2))
      (Real.log 2 * ratioS (rieszConjExp p)) p := by
  have hs_gt1 : 1 < rieszConjExp p := by
    rw [rieszConjExp_apply, lt_div_iff₀ (by linarith)]; linarith
  have hden_ne : (2 : ℝ) ^ rieszConjExp p - 2 ≠ 0 := by linarith [two_lt_two_rpow hs_gt1]
  have h2_d : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ rieszConjExp x)
      (2 ^ rieszConjExp p * Real.log 2 * (-(rieszConjExp p - 1) ^ 2)) p :=
    ((hasDerivAt_two_rpow (rieszConjExp p)).comp p
      (hasDerivAt_rieszConjExp hp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hinv_d : HasDerivAt (fun x : ℝ ↦ (2 ^ rieszConjExp x - 2)⁻¹ + 1)
      (-((2 ^ rieszConjExp p * Real.log 2 * -(rieszConjExp p - 1) ^ 2) /
        (2 ^ rieszConjExp p - 2) ^ 2)) p :=
    (((h2_d.sub_const 2).inv hden_ne).add_const 1).congr_deriv (by ring)
  refine (hinv_d.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hp] with x hx
    have hxp : 1 < (x : ℝ) := hx
    have hxs : 1 < rieszConjExp x := by
      rw [rieszConjExp_apply, lt_div_iff₀ (by linarith)]; linarith
    have hxd : (2 : ℝ) ^ rieszConjExp x - 2 ≠ 0 := by linarith [two_lt_two_rpow hxs]
    field_simp [hxd]; ring
  · simp only [ratioS]; ring

/-- Convexity of `p ↦ (2 ^ rieszConjExp p - 1) / (2 ^ rieszConjExp p - 2)` on `[4/3, 2]`. -/
theorem two_rpow_rieszConjExp_ratio_convexOn :
    ConvexOn ℝ (Set.Icc (4 / 3 : ℝ) 2)
      (fun p ↦ ((2 : ℝ) ^ rieszConjExp p - 1) / ((2 : ℝ) ^ rieszConjExp p - 2)) := by
  have hd2 : ∀ p ∈ interior (Set.Icc (4 / 3 : ℝ) 2),
      HasDerivAt
        (deriv (fun x : ℝ ↦ ((2 : ℝ) ^ rieszConjExp x - 1) / ((2 : ℝ) ^ rieszConjExp x - 2)))
        (Real.log 2 *
          (-((rieszConjExp p - 1) * 2 ^ rieszConjExp p * ratioNumAux (2 ^ rieszConjExp p)) /
            (2 ^ rieszConjExp p - 2) ^ 3) * (-(rieszConjExp p - 1) ^ 2)) p := by
    intro p hp
    rw [interior_Icc] at hp
    have hp1 : 1 < p := by linarith [hp.1]
    have hs1 : 1 < rieszConjExp p := by
      rw [rieszConjExp_apply, lt_div_iff₀ (by linarith)]; linarith
    have hcomp := ((hasDerivAt_ratioS hs1).comp p (hasDerivAt_rieszConjExp hp1)).const_mul
      (Real.log 2)
    refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [isOpen_Ioi.mem_nhds hp1] with x hx
    exact (hasDerivAt_conjRatio hx).deriv
  refine convexOn_of_deriv2_nonneg (convex_Icc _ _)
    (fun p hp ↦ (hasDerivAt_conjRatio (by linarith [hp.1])).continuousAt.continuousWithinAt)
    (fun p hp ↦ (hasDerivAt_conjRatio
      (by linarith [(interior_subset hp).1])).differentiableAt.differentiableWithinAt)
    (fun p hp ↦ (hd2 p hp).differentiableAt.differentiableWithinAt) fun p hp ↦ ?_
  change 0 ≤ deriv
    (deriv (fun x : ℝ ↦ ((2 : ℝ) ^ rieszConjExp x - 1) / ((2 : ℝ) ^ rieszConjExp x - 2))) p
  rw [(hd2 p hp).deriv, interior_Icc] at *
  have hs_mem := rieszConjExp_mem_Ioo_two_four hp.1 hp.2
  have ht_mem : (2 : ℝ) ^ rieszConjExp p ∈ Set.Icc (4 : ℝ) 16 :=
    ⟨(by norm_num : (4 : ℝ) = 2 ^ (2 : ℝ)) ▸
      Real.rpow_le_rpow_of_exponent_le one_le_two hs_mem.1.le,
     (by norm_num : (16 : ℝ) = 2 ^ (4 : ℝ)) ▸
      Real.rpow_le_rpow_of_exponent_le one_le_two hs_mem.2.le⟩
  have hden : 0 < ((2 : ℝ) ^ rieszConjExp p - 2) ^ 3 := pow_pos (by linarith [ht_mem.1]) 3
  have hnum_nonneg : 0 ≤ (rieszConjExp p - 1) * 2 ^ rieszConjExp p *
      ratioNumAux (2 ^ rieszConjExp p) :=
    mul_nonneg (mul_nonneg (by linarith [hs_mem.1]) (by positivity)) (ratioNumAux_nonneg ht_mem)
  rw [show Real.log 2 *
      (-((rieszConjExp p - 1) * 2 ^ rieszConjExp p * ratioNumAux (2 ^ rieszConjExp p)) /
        (2 ^ rieszConjExp p - 2) ^ 3) * (-(rieszConjExp p - 1) ^ 2) =
      Real.log 2 * ((rieszConjExp p - 1) * 2 ^ rieszConjExp p *
        ratioNumAux (2 ^ rieszConjExp p)) * (rieszConjExp p - 1) ^ 2 /
        (2 ^ rieszConjExp p - 2) ^ 3 by ring]
  exact div_nonneg (mul_nonneg (mul_nonneg (Real.log_nonneg one_le_two) hnum_nonneg)
    (sq_nonneg _)) hden.le

/-- Secant bound `(2 ^ rieszConjExp p - 1) / (2 ^ rieszConjExp p - 2) ≤ 9/14 * p + 3/14`
on `[4/3, 2]`. -/
theorem two_rpow_rieszConjExp_ratio_le_secant {p : ℝ} (hp : p ∈ Set.Icc (4 / 3 : ℝ) 2) :
    ((2 : ℝ) ^ rieszConjExp p - 1) / ((2 : ℝ) ^ rieszConjExp p - 2) ≤ 9 / 14 * p + 3 / 14 := by
  have hsec := convex_le_secant two_rpow_rieszConjExp_ratio_convexOn (by norm_num) hp
  have hs43 : rieszConjExp (4 / 3) = 4 := by simp [rieszConjExp_apply]; norm_num
  have hs2 : rieszConjExp 2 = 2 := by simp [rieszConjExp_apply]; norm_num
  rw [hs43, hs2] at hsec; norm_num at hsec ⊢; linarith

/-! ### Section 2.2.1 & 2.2.2: Logarithmic Reduction and Shared Trig Concavity -/

/-- Equivalence of `hvF2 (1 / 2) p s ≥ 0` with `hvPhi2 s ≥ 0` for `p ∈ [4/3, 2]` and
`s = rieszConjExp p`. -/
theorem hvF2_half_nonneg_iff_hvPhi2_nonneg {p s : ℝ} (hp : p ∈ Set.Icc (4 / 3 : ℝ) 2)
    (hs : s = rieszConjExp p) :
    0 ≤ hvF2 (1 / 2) p s ↔ 0 ≤ hvPhi2 s := by
  have hp1 : 1 < p := by linarith [hp.1]
  have hp0 : 0 < p := by linarith
  have hs_mem : s ∈ Set.Icc (2 : ℝ) 4 := by
    rw [hs, rieszConjExp_apply]
    have hp1_pos : 0 < p - 1 := by linarith
    exact ⟨(le_div_iff₀ hp1_pos).mpr (by linarith [hp.2]),
      (div_le_iff₀ hp1_pos).mpr (by linarith [hp.1])⟩
  have hs_pos : 0 < s := by linarith [hs_mem.1]
  have hs1 : 0 < s - 1 := by linarith [hs_mem.1]
  have hps_inv : p = s / (s - 1) := by
    have hinv := rieszConjExp_involutive hp1.ne'
    rw [← hs, rieszConjExp_apply] at hinv; exact hinv.symm
  have hsp_rel : (s - 1) * (p - 1) = 1 := by rw [hs]; exact rieszConjExp_sub_one_mul hp1.ne'
  have h2s_gt2 : 2 < (2 : ℝ) ^ s := two_lt_two_rpow (by linarith [hs_mem.1])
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
  rw [hF2, sub_nonneg, ← Real.log_le_log_iff hB_pos hA_pos, ← sub_nonneg,
    ← mul_nonneg_iff_of_pos_left (by positivity : 0 < 2 * (s - 1)), hlog_eq]

private def hvPhi2Trig (s : ℝ) : ℝ :=
  -s * Real.log 2 + Real.log (9 / 4) - 2 * s * Real.log (Real.sin (Real.pi / (2 * s))) -
    2 * (s - 1) * Real.log (Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s)))

private def hvPhi2TrigDeriv (s : ℝ) : ℝ :=
  -Real.log 2 - 2 * Real.log (Real.cos (Real.pi / (2 * s))) +
    Real.pi * (2 - s + s * Real.cos (Real.pi / s)) / (s ^ 2 * Real.sin (Real.pi / s))

private lemma hasDerivAt_hvPhi2Trig {s : ℝ} (hs : 1 < s) :
    HasDerivAt hvPhi2Trig (hvPhi2TrigDeriv s) s := by
  have hs_pos : 0 < s := by linarith
  have hx_lt : Real.pi / (2 * s) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * s)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * s)) :=
    Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr (by positivity)) (by positivity), hx_lt⟩
  have hpi_d := hasDerivAt_pi_div_two_mul hs_pos.ne'
  have hsin_d : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi / (2 * x)))
      (Real.cos (Real.pi / (2 * s)) * (-Real.pi / (2 * s ^ 2))) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi / (2 * s))).comp s hpi_d
  have hcos_d : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi / (2 * x)))
      (-Real.sin (Real.pi / (2 * s)) * (-Real.pi / (2 * s ^ 2))) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (Real.pi / (2 * s))).comp s hpi_d
  have h1 : HasDerivAt (fun x : ℝ ↦ -x * Real.log 2 + Real.log (9 / 4)) (-Real.log 2) s := by
    simpa using (((hasDerivAt_id s).neg.mul_const (Real.log 2)).add_const (Real.log (9 / 4)))
  have h2 := (hsin_d.log hsin_pos.ne').const_mul (-2)
  have h3 := (((hasDerivAt_id s).sub_const 1).const_mul (-2)).mul (hcos_d.log hcos_pos.ne')
  refine ((h1.add h2).add h3).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    have hx_gt1 : 1 < (x : ℝ) := hx
    have hx_lt' : Real.pi / (2 * x) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith [Real.pi_pos]
    have hxs : 0 < Real.sin (Real.pi / (2 * x)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hxc : 0 < Real.cos (Real.pi / (2 * x)) :=
      Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr (by positivity)) (by positivity), hx_lt'⟩
    simp only [Pi.add_apply, Pi.mul_apply, id_eq, hvPhi2Trig]
    rw [Real.log_div hxc.ne' hxs.ne']; ring
  · simp only [hvPhi2TrigDeriv, id_eq]
    rw [show Real.pi / s = 2 * (Real.pi / (2 * s)) by ring, Real.sin_two_mul, Real.cos_two_mul']
    field_simp [hs_pos.ne', hsin_pos.ne', hcos_pos.ne']
    linear_combination (2 - s) * Real.pi * Real.sin_sq_add_cos_sq (Real.pi / (2 * s))

private lemma hasDerivAt_hvPhi2TrigDeriv {s : ℝ} (hs : 1 < s) :
    HasDerivAt hvPhi2TrigDeriv (auxTrigKernel s / s ^ 3) s := by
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
      (Real.hasDerivAt_cos (Real.pi / (2 * s))).comp s (hasDerivAt_pi_div_two_mul hs_pos.ne')
  have hsin_half : Real.sin (Real.pi / (2 * s)) / Real.cos (Real.pi / (2 * s)) =
      (1 - Real.cos (Real.pi / s)) / Real.sin (Real.pi / s) := by
    rw [show Real.pi / s = 2 * (Real.pi / (2 * s)) by ring, Real.sin_two_mul, Real.cos_two_mul']
    field_simp [hcos_pos.ne', hsin_half_pos.ne']
    linear_combination Real.sin_sq_add_cos_sq (Real.pi / (2 * s))
  have hlog_d : HasDerivAt (fun x : ℝ ↦ -Real.log 2 - 2 * Real.log (Real.cos (Real.pi / (2 * x))))
      (-Real.pi * (1 - Real.cos (Real.pi / s)) / (s ^ 2 * Real.sin (Real.pi / s))) s := by
    refine (((hcos_d.log hcos_pos.ne').const_mul 2).const_sub (-Real.log 2)).congr_deriv ?_
    calc -(2 * (-Real.sin (Real.pi / (2 * s)) * (-Real.pi / (2 * s ^ 2)) /
            Real.cos (Real.pi / (2 * s))))
        = -(Real.pi / s ^ 2 * (Real.sin (Real.pi / (2 * s)) / Real.cos (Real.pi / (2 * s)))) := by
            ring
      _ = -Real.pi * (1 - Real.cos (Real.pi / s)) / (s ^ 2 * Real.sin (Real.pi / s)) := by
            rw [hsin_half]; ring
  have hpi_s_d := hasDerivAt_pi_div s hs_pos.ne'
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
      simp only [Pi.add_apply, Pi.div_apply, hvPhi2TrigDeriv])).congr_deriv ?_
  simp only [auxTrigKernel_apply]
  field_simp [hs_pos.ne', hsin_pi_s.ne']
  linear_combination s * Real.pi * Real.sin_sq_add_cos_sq (Real.pi / s)

private lemma hvPhi2Trig_concaveOn : ConcaveOn ℝ (Set.Icc (2 : ℝ) 4) hvPhi2Trig := by
  have hd2 : ∀ s ∈ interior (Set.Icc (2 : ℝ) 4),
      HasDerivAt (deriv hvPhi2Trig) (auxTrigKernel s / s ^ 3) s := fun s hs ↦ by
    rw [interior_Icc] at hs
    refine (hasDerivAt_hvPhi2TrigDeriv (by linarith [hs.1])).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds (by linarith [hs.1] : (1 : ℝ) < s)] with x hx
    exact (hasDerivAt_hvPhi2Trig hx).deriv
  refine concaveOn_of_deriv2_nonpos (convex_Icc _ _)
    (fun s hs ↦ (hasDerivAt_hvPhi2Trig (by linarith [hs.1])).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_hvPhi2Trig
      (by linarith [(interior_subset hs).1])).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hd2 s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
  change deriv (deriv hvPhi2Trig) s ≤ 0
  rw [(hd2 s hs).deriv, interior_Icc] at *
  exact div_nonpos_of_nonpos_of_nonneg (auxTrigKernel_neg ⟨hs.1.le, hs.2.le⟩).le
    (pow_nonneg (by linarith [hs.1]) 3)

/-- Concavity on `[2, 4]` of the trigonometric-logarithmic part of `hvPhi2`. -/
theorem hvPhi2_trigPart_concaveOn :
    ConcaveOn ℝ (Set.Icc (2 : ℝ) 4)
      (fun s ↦ -s * Real.log 2 + Real.log (9 / 4) -
        2 * s * Real.log (Real.sin (Real.pi / (2 * s))) -
        2 * (s - 1) * Real.log (Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s)))) :=
  hvPhi2Trig_concaveOn

/-! ### Section 2.2.1: Case `p ∈ [5/3, 2]` (`s ∈ [2, 5/2]`) -/

private def hvPhi2ExpNum (t : ℝ) : ℝ :=
  -t ^ 2 * (2 + Real.log 2) + (t ^ 2 - 2) * Real.log t + 6 * t - 4 + Real.log 4

private lemma hvPhi2ExpNum_nonpos {t : ℝ} (ht : t ∈ Set.Icc (4 : ℝ) 6) : hvPhi2ExpNum t ≤ 0 := by
  let d1 : ℝ → ℝ := fun x ↦ -2 * x * (2 + Real.log 2) + 2 * x * Real.log x +
    (x ^ 2 - 2) / x + 6
  let d2 : ℝ → ℝ := fun x ↦ 2 / x ^ 2 + 2 * Real.log (x / 2) - 1
  have hd1 : ∀ x ∈ Set.Icc (4 : ℝ) 6, HasDerivAt hvPhi2ExpNum (d1 x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h1 := (hasDerivAt_pow 2 x).neg.mul_const (2 + Real.log 2)
    have h2 := ((hasDerivAt_pow 2 x).sub_const 2).mul (Real.hasDerivAt_log hx0)
    have h3 := (((hasDerivAt_id x).const_mul 6).sub_const 4).add_const (Real.log 4)
    refine (((h1.add h2).add h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simp [Pi.add_apply, Pi.mul_apply, hvPhi2ExpNum]; ring)).congr_deriv ?_
    simp only [d1]; field_simp [hx0]; ring
  have hd2 : ∀ x ∈ Set.Icc (4 : ℝ) 6, HasDerivAt d1 (d2 x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have ha := ((hasDerivAt_id x).const_mul (-2)).mul_const (2 + Real.log 2)
    have hb := ((hasDerivAt_id x).const_mul 2).mul (Real.hasDerivAt_log hx0)
    have hc := ((hasDerivAt_pow 2 x).sub_const 2).div (hasDerivAt_id x) hx0
    refine (((ha.add hb).add hc).add_const 6).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simp [Pi.add_apply, Pi.mul_apply, Pi.div_apply, d1]) |>.congr_deriv ?_
    simp only [id_eq, d2]; rw [Real.log_div hx0 two_ne_zero]; field_simp [hx0]; ring
  have hconv : ConvexOn ℝ (Set.Icc (4 : ℝ) 6) hvPhi2ExpNum := by
    have hd2' : ∀ x ∈ interior (Set.Icc (4 : ℝ) 6), HasDerivAt (deriv hvPhi2ExpNum) (d2 x) x :=
      fun x hx ↦ by
        rw [interior_Icc] at hx
        refine (hd2 x ⟨hx.1.le, hx.2.le⟩).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact (hd1 y ⟨hy.1.le, hy.2.le⟩).deriv
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _)
      (fun x hx ↦ (hd1 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd1 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hd2' x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    change 0 ≤ deriv (deriv hvPhi2ExpNum) x
    rw [(hd2' x hx).deriv, interior_Icc] at *
    dsimp [d2]
    have hlog_ge : Real.log 2 ≤ Real.log (x / 2) :=
      Real.log_le_log zero_lt_two (by linarith [hx.1])
    have hsq_pos : 0 ≤ 2 / x ^ 2 := by positivity
    linarith [Real.log_two_gt_d9]
  have hf4 : hvPhi2ExpNum 4 ≤ 0 := by
    simp only [hvPhi2ExpNum]; rw [log_four_eq]; linarith [Real.log_two_lt_d9]
  have hf6 : hvPhi2ExpNum 6 ≤ 0 := by
    simp only [hvPhi2ExpNum]
    have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [h6, log_four_eq]; linarith [Real.log_three_lt_d9]
  have hsec := convex_le_secant hconv (by norm_num) ht
  have hlin : hvPhi2ExpNum 4 + (hvPhi2ExpNum 6 - hvPhi2ExpNum 4) / (6 - 4) * (t - 4) ≤ 0 := by
    rw [show hvPhi2ExpNum 4 + (hvPhi2ExpNum 6 - hvPhi2ExpNum 4) / (6 - 4) * (t - 4) =
      ((6 - t) * hvPhi2ExpNum 4 + (t - 4) * hvPhi2ExpNum 6) / 2 by ring]
    exact div_nonpos_of_nonpos_of_nonneg (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) hf4)
      (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) hf6)) zero_le_two
  linarith

private def hvPhi2Exp (s : ℝ) : ℝ :=
  -2 * (s - 1) * Real.log ((2 ^ s - 1) / (2 ^ s - 2))

private def hvPhi2ExpDeriv (s : ℝ) : ℝ :=
  -2 * Real.log ((2 ^ s - 1) / (2 ^ s - 2)) +
    2 * (s - 1) * 2 ^ s * Real.log 2 / ((2 ^ s - 1) * (2 ^ s - 2))

private lemma hasDerivAt_hvPhi2Exp {s : ℝ} (hs : 1 < s) :
    HasDerivAt hvPhi2Exp (hvPhi2ExpDeriv s) s := by
  have h2s_gt2 : 2 < (2 : ℝ) ^ s := two_lt_two_rpow hs
  have h2sm1 : (2 : ℝ) ^ s - 1 ≠ 0 := by linarith
  have h2sm2 : (2 : ℝ) ^ s - 2 ≠ 0 := by linarith
  have h2_d := hasDerivAt_two_rpow s
  have hlin := ((hasDerivAt_id s).sub_const 1).const_mul (-2)
  refine (hlin.mul ((h2_d.sub_const 1).log h2sm1 |>.sub
    ((h2_d.sub_const 2).log h2sm2))).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    have hx2s := two_lt_two_rpow hx
    simp only [Pi.mul_apply, Pi.sub_apply, id_eq, hvPhi2Exp]
    rw [Real.log_div (by linarith) (by linarith)]
  · simp only [Pi.sub_apply, id_eq, hvPhi2ExpDeriv]
    rw [Real.log_div h2sm1 h2sm2]; field_simp [h2sm1, h2sm2]; ring

private lemma hasDerivAt_hvPhi2ExpDeriv {s : ℝ} (hs : 1 < s) :
    HasDerivAt hvPhi2ExpDeriv
      (-2 ^ (s + 1) * Real.log 2 * hvPhi2ExpNum (2 ^ s) /
        ((2 ^ s - 2) ^ 2 * (2 ^ s - 1) ^ 2)) s := by
  have h2s_gt2 : 2 < (2 : ℝ) ^ s := two_lt_two_rpow hs
  have h2sm1 : (2 : ℝ) ^ s - 1 ≠ 0 := by linarith
  have h2sm2 : (2 : ℝ) ^ s - 2 ≠ 0 := by linarith
  have h2_d := hasDerivAt_two_rpow s
  have hpart1 :=
    (((h2_d.sub_const 1).log h2sm1).sub ((h2_d.sub_const 2).log h2sm2)).const_mul (-2)
  have hnum := ((((hasDerivAt_id s).sub_const 1).const_mul 2).mul h2_d).mul_const (Real.log 2)
  have hden := (h2_d.sub_const 1).mul (h2_d.sub_const 2)
  refine ((hpart1.add (hnum.div hden (mul_ne_zero h2sm1 h2sm2))).congr_of_eventuallyEq
    ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    have hx2s := two_lt_two_rpow hx
    simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply, id_eq, hvPhi2ExpDeriv]
    rw [Real.log_div (by linarith) (by linarith)]
  · simp only [Pi.mul_apply, id_eq, hvPhi2ExpNum]
    rw [Real.log_rpow zero_lt_two s, log_four_eq, Real.rpow_add zero_lt_two, Real.rpow_one]
    field_simp [h2sm1, h2sm2]; ring

private lemma hvPhi2ExpDeriv2_nonneg {s : ℝ} (hs : s ∈ Set.Icc (2 : ℝ) (5 / 2)) :
    0 ≤ -(2 : ℝ) ^ (s + 1) * Real.log 2 * hvPhi2ExpNum (2 ^ s) /
      ((2 ^ s - 2) ^ 2 * (2 ^ s - 1) ^ 2) :=
  div_nonneg (mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg zero_le_two _))
      (Real.log_nonneg one_le_two))
    (hvPhi2ExpNum_nonpos (two_rpow_mem_Icc_four_six hs))) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Convexity of `s ↦ -2 * (s - 1) * Real.log ((2 ^ s - 1) / (2 ^ s - 2))` on `[2, 5/2]`. -/
theorem hvPhi2_expPart_convexOn :
    ConvexOn ℝ (Set.Icc (2 : ℝ) (5 / 2))
      (fun s ↦ -2 * (s - 1) * Real.log ((2 ^ s - 1) / (2 ^ s - 2))) := by
  have hd2 : ∀ s ∈ interior (Set.Icc (2 : ℝ) (5 / 2)),
      HasDerivAt (deriv hvPhi2Exp)
        (-2 ^ (s + 1) * Real.log 2 * hvPhi2ExpNum (2 ^ s) /
          ((2 ^ s - 2) ^ 2 * (2 ^ s - 1) ^ 2)) s := fun s hs ↦ by
    rw [interior_Icc] at hs
    refine (hasDerivAt_hvPhi2ExpDeriv (by linarith [hs.1])).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds (by linarith [hs.1] : (1 : ℝ) < s)] with x hx
    exact (hasDerivAt_hvPhi2Exp hx).deriv
  refine convexOn_of_deriv2_nonneg (convex_Icc _ _)
    (fun s hs ↦ (hasDerivAt_hvPhi2Exp (by linarith [hs.1])).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_hvPhi2Exp
      (by linarith [(interior_subset hs).1])).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hd2 s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
  change 0 ≤ deriv (deriv hvPhi2Exp) s
  rw [(hd2 s hs).deriv, interior_Icc] at *
  exact hvPhi2ExpDeriv2_nonneg ⟨hs.1.le, hs.2.le⟩

/-- Tangent-line lower bound at `s = 2` for `-2 * (s - 1) * log ((2^s - 1)/(2^s - 2))`. -/
theorem hvPhi2_expPart_ge_tangent {s : ℝ} (hs : s ∈ Set.Icc (2 : ℝ) (5 / 2)) :
    -Real.log (9 / 4) + Real.log (8 * (2 : ℝ) ^ ((1 : ℝ) / 3) / 9) * (s - 2) ≤
      -2 * (s - 1) * Real.log ((2 ^ s - 1) / (2 ^ s - 2)) := by
  let g : ℝ → ℝ := fun x ↦ hvPhi2Exp x -
    (-Real.log (9 / 4) + Real.log (8 * (2 : ℝ) ^ ((1 : ℝ) / 3) / 9) * (x - 2))
  have hd_mono : MonotoneOn hvPhi2ExpDeriv (Set.Icc (2 : ℝ) (5 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx ↦
        (hasDerivAt_hvPhi2ExpDeriv (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_hvPhi2ExpDeriv
        (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hxm := interior_subset hx
    rw [(hasDerivAt_hvPhi2ExpDeriv (by linarith [hxm.1])).deriv]
    exact hvPhi2ExpDeriv2_nonneg hxm
  have hd2 : hvPhi2ExpDeriv 2 = Real.log (8 * (2 : ℝ) ^ ((1 : ℝ) / 3) / 9) := by
    simp only [hvPhi2ExpDeriv]
    rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
      show ((4 : ℝ) - 1) / (4 - 2) = 3 / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      show (8 * (2 : ℝ) ^ ((1 : ℝ) / 3) / 9) =
        ((2 : ℝ) ^ ((4 : ℝ) / 3) / (3 : ℝ) ^ (2 : ℕ)) * (2 : ℝ) ^ (2 : ℕ) by
        rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
        norm_num; ring,
      Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_rpow zero_lt_two, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hg_d : ∀ x ∈ Set.Icc (2 : ℝ) (5 / 2),
      HasDerivAt g (hvPhi2ExpDeriv x - hvPhi2ExpDeriv 2) x := fun x hx ↦ by
    have hlin : HasDerivAt
        (fun y : ℝ ↦ -Real.log (9 / 4) + Real.log (8 * (2 : ℝ) ^ ((1 : ℝ) / 3) / 9) * (y - 2))
        (Real.log (8 * (2 : ℝ) ^ ((1 : ℝ) / 3) / 9)) x := by
      simpa using (((hasDerivAt_id x).sub_const 2).const_mul
        (Real.log (8 * (2 : ℝ) ^ ((1 : ℝ) / 3) / 9))).const_add (-Real.log (9 / 4))
    rw [hd2]; exact (hasDerivAt_hvPhi2Exp (by linarith [hx.1])).sub hlin
  have hg_mono : MonotoneOn g (Set.Icc (2 : ℝ) (5 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx ↦ (hg_d x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hxm := interior_subset hx
        rw [(hg_d x hxm).deriv]; exact sub_nonneg.mpr (hd_mono ⟨le_rfl, by norm_num⟩ hxm hxm.1)
  have hg2 : g 2 = 0 := by
    simp only [g, hvPhi2Exp]
    rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
      show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hgs := hg_mono ⟨le_rfl, by norm_num⟩ hs hs.1
  rw [hg2] at hgs
  dsimp only [g, hvPhi2Exp] at hgs
  linarith

private lemma hvPhi2Trig_two_eq : hvPhi2Trig 2 = Real.log (9 / 4) := by
  simp only [hvPhi2Trig]
  rw [show Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 by ring, Real.sin_pi_div_four,
    Real.cos_pi_div_four, div_self (by positivity), Real.log_one]
  have hsq : (Real.sqrt 2 / 2) ^ (2 : ℕ) = (2 : ℝ)⁻¹ := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hlog : 2 * Real.log (Real.sqrt 2 / 2) = -Real.log 2 := by
    rw [show (2 : ℝ) * Real.log (Real.sqrt 2 / 2) =
      ((2 : ℕ) : ℝ) * Real.log (Real.sqrt 2 / 2) by norm_num, ← Real.log_pow, hsq, Real.log_inv]
  linarith

private lemma hvPhi2Trig_five_halves_eq :
    hvPhi2Trig (5 / 2) = 1 / 2 * Real.log (81 / 5 * (7 - 3 * Real.sqrt 5)) := by
  have hcos : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hsin_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (Real.pi / 5) := by rw [hcos]; positivity
  have hsqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hsqrt5]
  have hsqrt5_4 : Real.sqrt 5 ^ 4 = 25 := by
    rw [show Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 by ring, hsqrt5]; norm_num
  have hsin_sq : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
    have hsq := Real.sin_sq_add_cos_sq (Real.pi / 5); rw [hcos] at hsq; nlinarith
  have hprod : Real.sin (Real.pi / 5) ^ 2 * Real.cos (Real.pi / 5) ^ 3 =
      (5 + 3 * Real.sqrt 5) / 64 := by
    rw [hsin_sq, hcos]
    calc (5 - Real.sqrt 5) / 8 * ((1 + Real.sqrt 5) / 4) ^ 3
        = (5 + 14 * Real.sqrt 5 + 12 * Real.sqrt 5 ^ 2 + 2 * Real.sqrt 5 ^ 3 -
            Real.sqrt 5 ^ 4) / 512 := by ring
      _ = (5 + 3 * Real.sqrt 5) / 64 := by rw [hsqrt5, hsqrt5_3, hsqrt5_4]; ring
  have h7m : 0 < 7 - 3 * Real.sqrt 5 := by
    have : Real.sqrt 5 < 7 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h2_eq : 2 * hvPhi2Trig (5 / 2) = Real.log (81 / 5 * (7 - 3 * Real.sqrt 5)) := by
    simp only [hvPhi2Trig]
    rw [show Real.pi / (2 * (5 / 2 : ℝ)) = Real.pi / 5 by ring,
      Real.log_div hcos_pos.ne' hsin_pos.ne']
    have hrewrite :
        2 * (-(5 / 2 : ℝ) * Real.log 2 + Real.log (9 / 4) -
          2 * (5 / 2) * Real.log (Real.sin (Real.pi / 5)) -
          2 * (5 / 2 - 1) * (Real.log (Real.cos (Real.pi / 5)) -
            Real.log (Real.sin (Real.pi / 5)))) =
        Real.log ((1 / 32 : ℝ) * (9 / 4) ^ 2 * (Real.sin (Real.pi / 5) ^ 2 *
          Real.cos (Real.pi / 5) ^ 3)⁻¹ ^ 2) := by
      have hlog32 : Real.log (1 / 32 : ℝ) = -5 * Real.log 2 := by
        rw [one_div, Real.log_inv, show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
        push_cast; ring
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_inv,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, hlog32]
      push_cast; ring
    rw [hrewrite, hprod]; congr 1
    have hpos1 : (5 + 3 * Real.sqrt 5) / 64 ≠ 0 := by positivity
    have hident : (5 + 3 * Real.sqrt 5) ^ 2 * (7 - 3 * Real.sqrt 5) = 40 := by
      calc (5 + 3 * Real.sqrt 5) ^ 2 * (7 - 3 * Real.sqrt 5)
          = 175 + 135 * Real.sqrt 5 - 27 * Real.sqrt 5 ^ 2 - 27 * Real.sqrt 5 ^ 3 := by ring
        _ = 40 := by rw [hsqrt5, hsqrt5_3]; ring
    have hinv_sq : ((5 + 3 * Real.sqrt 5) / 64)⁻¹ ^ 2 = 512 / 5 * (7 - 3 * Real.sqrt 5) := by
      field_simp [hpos1]
      calc (5 : ℝ) * 64 ^ 2 = 512 * 40 := by norm_num
        _ = 512 * ((5 + 3 * Real.sqrt 5) ^ 2 * (7 - 3 * Real.sqrt 5)) := by rw [hident]
        _ = (5 + 3 * Real.sqrt 5) ^ 2 * 512 * (7 - 3 * Real.sqrt 5) := by ring
    rw [hinv_sq]; ring
  linarith

/-- Secant-line lower bound on `[2, 5/2]` for the trigonometric part of `hvPhi2`. -/
theorem hvPhi2_trigPart_ge_secant {s : ℝ} (hs : s ∈ Set.Icc (2 : ℝ) (5 / 2)) :
    Real.log (16 / 5 * (7 - 3 * Real.sqrt 5)) * (s - 2) + Real.log (9 / 4) ≤
      -s * Real.log 2 + Real.log (9 / 4) -
        2 * s * Real.log (Real.sin (Real.pi / (2 * s))) -
        2 * (s - 1) * Real.log (Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s))) := by
  have hconc : ConcaveOn ℝ (Set.Icc (2 : ℝ) (5 / 2)) hvPhi2Trig :=
    hvPhi2Trig_concaveOn.subset (Set.Icc_subset_Icc_right (by norm_num)) (convex_Icc _ _)
  have hsec := concave_ge_secant hconc (by norm_num) hs
  rw [hvPhi2Trig_two_eq, hvPhi2Trig_five_halves_eq] at hsec
  have h7m : 0 < 7 - 3 * Real.sqrt 5 := by
    have : Real.sqrt 5 < 7 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hslope : (1 / 2 * Real.log (81 / 5 * (7 - 3 * Real.sqrt 5)) - Real.log (9 / 4)) /
      (5 / 2 - 2) = Real.log (16 / 5 * (7 - 3 * Real.sqrt 5)) := by
    have h81 : Real.log (9 / 4 : ℝ) = 1 / 2 * Real.log (81 / 16 : ℝ) := by
      rw [show (81 / 16 : ℝ) = (9 / 4 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    rw [h81, ← mul_sub, ← Real.log_div (by positivity) (by positivity),
      show (81 / 5 * (7 - 3 * Real.sqrt 5)) / (81 / 16) = 16 / 5 * (7 - 3 * Real.sqrt 5) by ring]
    ring
  rw [hslope] at hsec; change _ ≤ hvPhi2Trig s; linarith

/-- Positivity of `hvPhi2` on `[2, 5/2]`. -/
theorem hvPhi2_nonneg_of_mem_Icc_two_five_halves {s : ℝ}
    (hs : s ∈ Set.Icc (2 : ℝ) (5 / 2)) : 0 ≤ hvPhi2 s := by
  have h1 := hvPhi2_expPart_ge_tangent hs
  have h2 := hvPhi2_trigPart_ge_secant hs
  have h7m : 0 < 7 - 3 * Real.sqrt 5 := by
    have : Real.sqrt 5 < 7 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hprod_gt1 : 1 < 16 / 5 * (7 - 3 * Real.sqrt 5) * (8 * (2 : ℝ) ^ ((1 : ℝ) / 3) / 9) := by
    have hsqrt5_lt : Real.sqrt 5 < 2.237 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h213_gt : (1.25 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 1.25) (by positivity)
        (by norm_num : (0 : ℝ) < 3), ← Real.rpow_mul zero_le_two]
      norm_num
    nlinarith
  have hlog_pos : 0 < Real.log (16 / 5 * (7 - 3 * Real.sqrt 5)) +
      Real.log (8 * (2 : ℝ) ^ ((1 : ℝ) / 3) / 9) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; exact Real.log_pos hprod_gt1
  have hsum : (Real.log (16 / 5 * (7 - 3 * Real.sqrt 5)) +
      Real.log (8 * (2 : ℝ) ^ ((1 : ℝ) / 3) / 9)) * (s - 2) ≤ hvPhi2 s := by
    simp only [hvPhi2_apply]; linarith
  exact le_trans (mul_nonneg hlog_pos.le (sub_nonneg.mpr hs.1)) hsum

/-! ### Section 2.2.2: Case `p ∈ [4/3, 5/3]` (`s ∈ [5/2, 4]`) and Full Conclusion -/

private def hvPhi2Upper (s : ℝ) : ℝ :=
  hvPhi2Trig s - 2 * (s - 1) * Real.log ((12 * s - 3) / (14 * (s - 1)))

private def hvPhi2UpperRatTerm (s : ℝ) : ℝ :=
  18 * s ^ 3 / ((1 - 4 * s) ^ 2 * (s - 1))

private lemma hvPhi2UpperRatTerm_antitoneOn :
    AntitoneOn hvPhi2UpperRatTerm (Set.Icc (5 / 2 : ℝ) 4) := by
  have hd : ∀ s ∈ Set.Icc (5 / 2 : ℝ) 4,
      HasDerivAt hvPhi2UpperRatTerm (54 * s ^ 2 * (1 - 2 * s) / ((s - 1) ^ 2 * (4 * s - 1) ^ 3))
        s := fun s hs ↦ by
    have hs1 : s - 1 ≠ 0 := by linarith [hs.1]
    have h4s : 4 * s - 1 ≠ 0 := by linarith [hs.1]
    have hnum : HasDerivAt (fun x : ℝ ↦ 18 * x ^ 3) (54 * s ^ 2) s := by
      simpa using ((hasDerivAt_pow 3 s).const_mul 18).congr_deriv (by ring)
    have hden1 : HasDerivAt (fun x : ℝ ↦ (4 * x - 1) ^ 2) (8 * (4 * s - 1)) s := by
      simpa [Function.comp_def] using ((hasDerivAt_pow 2 (4 * s - 1)).comp s
        (((hasDerivAt_id s).const_mul 4).sub_const 1)).congr_deriv (by ring)
    refine ((hnum.div (hden1.mul ((hasDerivAt_id s).sub_const 1))
      (mul_ne_zero (pow_ne_zero 2 h4s) hs1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · simp only [Pi.div_apply, Pi.mul_apply, id_eq, hvPhi2UpperRatTerm]
      rw [show (1 - 4 * x) ^ 2 = (4 * x - 1) ^ 2 by ring]
    · simp only [Pi.mul_apply, id_eq]; field_simp [hs1, h4s]; ring
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    fun s hs ↦ ?_
  have hsm := interior_subset hs
  rw [(hd s hsm).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num) (sq_nonneg s)) (by linarith [hsm.1]))
    (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith [hsm.1]) 3))

private def hvPhi2UpperDeriv (s : ℝ) : ℝ :=
  hvPhi2TrigDeriv s - 2 * Real.log ((12 * s - 3) / (14 * (s - 1))) -
    8 * (s - 1) / (4 * s - 1) + 2

private lemma hasDerivAt_hvPhi2Upper {s : ℝ} (hs : 1 < s) :
    HasDerivAt hvPhi2Upper (hvPhi2UpperDeriv s) s := by
  have hs1 : s - 1 ≠ 0 := by linarith
  have h4s1 : 4 * s - 1 ≠ 0 := by linarith
  have h12s : 12 * s - 3 ≠ 0 := by linarith
  have h14s : 14 * (s - 1) ≠ 0 := by linarith
  have hlin1 : HasDerivAt (fun x : ℝ ↦ 12 * x - 3) 12 s := by
    simpa using (((hasDerivAt_id s).const_mul 12).sub_const 3)
  have hlin2 : HasDerivAt (fun x : ℝ ↦ 14 * (x - 1)) 14 s := by
    simpa using (((hasDerivAt_id s).sub_const 1).const_mul 14)
  have hrat := (((hasDerivAt_id s).sub_const 1).const_mul 2).mul
    ((hlin1.log h12s).sub (hlin2.log h14s))
  refine ((hasDerivAt_hvPhi2Trig hs).sub hrat).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    have hx1 : 1 < (x : ℝ) := hx
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq, hvPhi2Upper]
    rw [Real.log_div (by linarith) (by linarith)]
  · simp only [Pi.sub_apply, id_eq, hvPhi2UpperDeriv]
    rw [Real.log_div h12s h14s, show (12 : ℝ) * s - 3 = 3 * (4 * s - 1) by ring]
    field_simp [hs1, h4s1]; ring

private lemma hasDerivAt_hvPhi2UpperDeriv {s : ℝ} (hs : 1 < s) :
    HasDerivAt hvPhi2UpperDeriv ((auxTrigKernel s + hvPhi2UpperRatTerm s) / s ^ 3) s := by
  have hs_pos : 0 < s := by linarith
  have hs1 : s - 1 ≠ 0 := by linarith
  have h4s1 : 4 * s - 1 ≠ 0 := by linarith
  have h12s : 12 * s - 3 ≠ 0 := by linarith
  have h14s : 14 * (s - 1) ≠ 0 := by linarith
  have hlin1 : HasDerivAt (fun x : ℝ ↦ 12 * x - 3) 12 s := by
    simpa using (((hasDerivAt_id s).const_mul 12).sub_const 3)
  have hlin2 : HasDerivAt (fun x : ℝ ↦ 14 * (x - 1)) 14 s := by
    simpa using (((hasDerivAt_id s).sub_const 1).const_mul 14)
  have hpart1 := ((hlin1.log h12s).sub (hlin2.log h14s)).const_mul 2
  have hpart2 := (((hasDerivAt_id s).sub_const 1).const_mul 8).div
    (((hasDerivAt_id s).const_mul 4).sub_const 1) h4s1
  refine ((((hasDerivAt_hvPhi2TrigDeriv hs).sub hpart1).sub hpart2).add_const
    2).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    have hx1 : 1 < (x : ℝ) := hx
    simp only [Pi.sub_apply, Pi.div_apply, id_eq, hvPhi2UpperDeriv]
    rw [Real.log_div (by linarith) (by linarith)]
  · simp only [hvPhi2UpperRatTerm, id_eq]
    have h4s_sq : (1 - 4 * s) ^ 2 = (4 * s - 1) ^ 2 := by ring
    have hrat_eq :
        -(2 * (12 / (12 * s - 3) - 14 / (14 * (s - 1)))) -
          (8 * 1 * (4 * s - 1) - 8 * (s - 1) * (4 * 1)) / (4 * s - 1) ^ 2 =
          18 / ((1 - 4 * s) ^ 2 * (s - 1)) := by
      have h12' : (12 : ℝ) / (12 * s - 3) = 4 / (4 * s - 1) := by
        rw [show (12 : ℝ) * s - 3 = 3 * (4 * s - 1) by ring, show (12 : ℝ) = 3 * 4 by norm_num,
          mul_div_mul_left _ _ (by norm_num)]
      have h14' : (14 : ℝ) / (14 * (s - 1)) = 1 / (s - 1) := by
        rw [← div_div, div_self (by norm_num)]
      rw [h12', h14', h4s_sq, eq_div_iff (mul_ne_zero (pow_ne_zero 2 h4s1) hs1)]
      calc (-(2 * (4 / (4 * s - 1) - 1 / (s - 1))) -
              (8 * 1 * (4 * s - 1) - 8 * (s - 1) * (4 * 1)) / (4 * s - 1) ^ 2) *
            ((4 * s - 1) ^ 2 * (s - 1))
          = -8 * ((4 * s - 1) * ((4 * s - 1)⁻¹ * (4 * s - 1)) * (s - 1)) +
              2 * ((4 * s - 1) ^ 2 * ((s - 1)⁻¹ * (s - 1))) -
              (8 * (4 * s - 1) - 32 * (s - 1)) *
                ((4 * s - 1) ^ 2 * ((4 * s - 1) ^ 2)⁻¹ * (s - 1)) := by
              simp only [div_eq_mul_inv]; ring
        _ = 18 := by
              rw [inv_mul_cancel₀ h4s1, inv_mul_cancel₀ hs1,
                mul_inv_cancel₀ (pow_ne_zero 2 h4s1)]
              ring
    have hterm : 18 * s ^ 3 / ((1 - 4 * s) ^ 2 * (s - 1)) / s ^ 3 =
        18 / ((1 - 4 * s) ^ 2 * (s - 1)) := by
      rw [div_div, mul_div_mul_right _ _ (pow_ne_zero 3 hs_pos.ne')]
    rw [add_div, hterm, ← hrat_eq]
    ring

/-- Concavity on `[5/2, 4]` of the `9/14 p + 3/14` logarithmic transform of `hvPhi2`. -/
theorem hvPhi2_secantTransform_concaveOn :
    ConcaveOn ℝ (Set.Icc (5 / 2 : ℝ) 4)
      (fun s ↦ -s * Real.log 2 + Real.log (9 / 4) -
        2 * s * Real.log (Real.sin (Real.pi / (2 * s))) -
        2 * (s - 1) * Real.log (Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s))) -
        2 * (s - 1) * Real.log ((12 * s - 3) / (14 * (s - 1)))) := by
  change ConcaveOn ℝ (Set.Icc (5 / 2 : ℝ) 4) hvPhi2Upper
  have hd2 : ∀ s ∈ interior (Set.Icc (5 / 2 : ℝ) 4),
      HasDerivAt (deriv hvPhi2Upper) ((auxTrigKernel s + hvPhi2UpperRatTerm s) / s ^ 3) s :=
    fun s hs ↦ by
      rw [interior_Icc] at hs
      refine (hasDerivAt_hvPhi2UpperDeriv (by linarith [hs.1])).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith [hs.1] : (1 : ℝ) < s)] with x hx
      exact (hasDerivAt_hvPhi2Upper hx).deriv
  refine concaveOn_of_deriv2_nonpos (convex_Icc _ _)
    (fun s hs ↦ (hasDerivAt_hvPhi2Upper (by linarith [hs.1])).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_hvPhi2Upper
      (by linarith [(interior_subset hs).1])).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hd2 s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
  change deriv (deriv hvPhi2Upper) s ≤ 0
  rw [(hd2 s hs).deriv, interior_Icc] at *
  have hkernel_le : auxTrigKernel s ≤ Real.pi * (Real.pi - 4) := by
    have h2 : auxTrigKernel 2 = Real.pi * (Real.pi - 4) := by
      simp only [auxTrigKernel_apply]; rw [Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    rw [← h2]
    exact auxTrigKernel_antitoneOn ⟨le_rfl, by norm_num⟩
      ⟨by linarith [hs.1], hs.2.le⟩ (by linarith [hs.1])
  have hrat_le : hvPhi2UpperRatTerm s ≤ 125 / 54 := by
    have h52 : hvPhi2UpperRatTerm (5 / 2) = 125 / 54 := by simp only [hvPhi2UpperRatTerm]; norm_num
    rw [← h52]
    exact hvPhi2UpperRatTerm_antitoneOn ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le
  have hpi_bound : Real.pi * (Real.pi - 4) + 125 / 54 ≤ 0 := by
    nlinarith [Real.pi_gt_three, Real.pi_lt_d4]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg (by linarith [hs.1]) 3)

private lemma hvPhi2Upper_five_halves_pos : 0 < hvPhi2Upper (5 / 2) := by
  have h2_eq : 2 * hvPhi2Upper (5 / 2) = Real.log (117649 / 32805 * (7 - 3 * Real.sqrt 5)) := by
    simp only [hvPhi2Upper]
    rw [hvPhi2Trig_five_halves_eq,
      show (12 * (5 / 2 : ℝ) - 3) / (14 * (5 / 2 - 1)) = 9 / 7 by norm_num]
    have h7m : 0 < 7 - 3 * Real.sqrt 5 := by
      have : Real.sqrt 5 < 7 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hlog97 : Real.log ((7 / 9 : ℝ) ^ 6) = -6 * Real.log (9 / 7) := by
      rw [Real.log_pow, show (7 / 9 : ℝ) = (9 / 7 : ℝ)⁻¹ by norm_num, Real.log_inv]
      push_cast; ring
    calc 2 * (1 / 2 * Real.log (81 / 5 * (7 - 3 * Real.sqrt 5)) -
            2 * (5 / 2 - 1) * Real.log (9 / 7))
        = Real.log (81 / 5 * (7 - 3 * Real.sqrt 5)) + Real.log ((7 / 9 : ℝ) ^ 6) := by
          rw [hlog97]; ring
      _ = Real.log (81 / 5 * (7 - 3 * Real.sqrt 5) * (7 / 9) ^ 6) :=
          (Real.log_mul (by positivity) (by positivity)).symm
      _ = Real.log (117649 / 32805 * (7 - 3 * Real.sqrt 5)) := by congr 1; ring
  have hsqrt5_lt : Real.sqrt 5 < 2.237 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have : 0 < 2 * hvPhi2Upper (5 / 2) := by rw [h2_eq]; exact Real.log_pos (by nlinarith)
  linarith

private lemma hvPhi2Upper_four_pos : 0 < hvPhi2Upper 4 := by
  have hsin_pos : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h2m : 0 < 2 - Real.sqrt 2 := by
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h2p : 0 < 2 + Real.sqrt 2 := by positivity
  have hsin_sq : Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
    rw [Real.sin_pi_div_eight, div_pow, Real.sq_sqrt h2m.le]; norm_num
  have hcos_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
    rw [Real.cos_pi_div_eight, div_pow, Real.sq_sqrt h2p.le]; norm_num
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqrt2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsqrt2]
  have hsqrt2_4 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hsqrt2]; norm_num
  have hprod : Real.sin (Real.pi / 8) ^ 2 * (Real.cos (Real.pi / 8) ^ 2) ^ 3 =
      (3 + 2 * Real.sqrt 2) / 64 := by
    rw [hsin_sq, hcos_sq]
    calc (2 - Real.sqrt 2) / 4 * ((2 + Real.sqrt 2) / 4) ^ 3
        = (16 + 16 * Real.sqrt 2 - 4 * Real.sqrt 2 ^ 3 - Real.sqrt 2 ^ 4) / 256 := by ring
      _ = (3 + 2 * Real.sqrt 2) / 64 := by rw [hsqrt2_3, hsqrt2_4]; ring
  have hlog_eq : hvPhi2Upper 4 = Real.log (117649 / 1265625 * 64 * (3 - 2 * Real.sqrt 2)) := by
    simp only [hvPhi2Upper, hvPhi2Trig]
    rw [show Real.pi / (2 * (4 : ℝ)) = Real.pi / 8 by ring,
      Real.log_div hcos_pos.ne' hsin_pos.ne',
      show (12 * (4 : ℝ) - 3) / (14 * (4 - 1)) = 15 / 14 by norm_num]
    have hlog16 : Real.log (1 / 16 : ℝ) = -4 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    have hlog1415 : Real.log ((14 / 15 : ℝ) ^ 6) = -6 * Real.log (15 / 14) := by
      rw [Real.log_pow, show (14 / 15 : ℝ) = (15 / 14 : ℝ)⁻¹ by norm_num, Real.log_inv]
      push_cast; ring
    have hcomb :
        -(4 : ℝ) * Real.log 2 + Real.log (9 / 4) - 2 * 4 * Real.log (Real.sin (Real.pi / 8)) -
          2 * (4 - 1) * (Real.log (Real.cos (Real.pi / 8)) - Real.log (Real.sin (Real.pi / 8))) -
          2 * (4 - 1) * Real.log (15 / 14) =
        Real.log ((1 / 16 : ℝ) * (9 / 4) *
          (Real.sin (Real.pi / 8) ^ 2 * (Real.cos (Real.pi / 8) ^ 2) ^ 3)⁻¹ * (14 / 15) ^ 6) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_inv,
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, hlog16, hlog1415]
      push_cast; ring
    rw [hcomb, hprod]; congr 1
    have hmul : (3 + 2 * Real.sqrt 2) * (3 - 2 * Real.sqrt 2) = 1 := by nlinarith
    have hinv : (3 + 2 * Real.sqrt 2)⁻¹ = 3 - 2 * Real.sqrt 2 := inv_eq_of_mul_eq_one_right hmul
    rw [show ((3 + 2 * Real.sqrt 2) / 64)⁻¹ = 64 * (3 + 2 * Real.sqrt 2)⁻¹ by
        rw [inv_div]; ring, hinv]
    ring
  have hsqrt2_lt : Real.sqrt 2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [hlog_eq]; exact Real.log_pos (by nlinarith)

/-- Positivity of `hvPhi2` on `[5/2, 4]`. -/
theorem hvPhi2_nonneg_of_mem_Icc_five_halves_four {s : ℝ}
    (hs : s ∈ Set.Icc (5 / 2 : ℝ) 4) : 0 ≤ hvPhi2 s := by
  have hupper_nonneg : 0 ≤ hvPhi2Upper s :=
    concave_nonneg_of_endpoints hvPhi2_secantTransform_concaveOn (by norm_num) hs
      hvPhi2Upper_five_halves_pos.le hvPhi2Upper_four_pos.le
  have hs_gt1 : 1 < s := by linarith [hs.1]
  have hp_mem : rieszConjExp s ∈ Set.Icc (4 / 3 : ℝ) 2 := by
    simp only [rieszConjExp_apply]
    have hs1 : 0 < s - 1 := by linarith
    exact ⟨(le_div_iff₀ hs1).mpr (by linarith [hs.2]), (div_le_iff₀ hs1).mpr (by linarith [hs.1])⟩
  have h2s_gt2 : 2 < (2 : ℝ) ^ s := two_lt_two_rpow hs_gt1
  have hsec := two_rpow_rieszConjExp_ratio_le_secant hp_mem
  rw [rieszConjExp_involutive (by linarith)] at hsec
  have hrat_eq : 9 / 14 * rieszConjExp s + 3 / 14 = (12 * s - 3) / (14 * (s - 1)) := by
    simp only [rieszConjExp_apply]; field_simp [(by linarith : s - 1 ≠ 0)]; ring
  rw [hrat_eq] at hsec
  have hlog_le : Real.log ((2 ^ s - 1) / (2 ^ s - 2)) ≤
      Real.log ((12 * s - 3) / (14 * (s - 1))) :=
    Real.log_le_log (div_pos (by linarith) (by linarith)) hsec
  have hle : hvPhi2Upper s ≤ hvPhi2 s := by
    simp only [hvPhi2Upper, hvPhi2Trig, hvPhi2_apply]; nlinarith [hs.1]
  exact le_trans hupper_nonneg hle

/-- Positivity of `hvPhi2` on `[2, 4]`. -/
theorem hvPhi2_nonneg {s : ℝ} (hs : s ∈ Set.Icc (2 : ℝ) 4) : 0 ≤ hvPhi2 s := by
  by_cases hs52 : s ≤ 5 / 2
  · exact hvPhi2_nonneg_of_mem_Icc_two_five_halves ⟨hs.1, hs52⟩
  · exact hvPhi2_nonneg_of_mem_Icc_five_halves_four ⟨le_of_not_ge hs52, hs.2⟩

/-- Nonnegativity of `hvF2 (1 / 2) p (rieszConjExp p)` for `p ∈ [5/3, 2]`. -/
theorem hvF2_half_nonneg_of_mem_Icc_five_thirds_two {p : ℝ}
    (hp : p ∈ Set.Icc (5 / 3 : ℝ) 2) : 0 ≤ hvF2 (1 / 2) p (rieszConjExp p) := by
  have hp1 : 0 < p - 1 := by linarith [hp.1]
  have hs_mem : rieszConjExp p ∈ Set.Icc (2 : ℝ) (5 / 2) := by
    simp only [rieszConjExp_apply]
    exact ⟨(le_div_iff₀ hp1).mpr (by linarith [hp.2]), (div_le_iff₀ hp1).mpr (by linarith [hp.1])⟩
  exact (hvF2_half_nonneg_iff_hvPhi2_nonneg ⟨by linarith [hp.1], hp.2⟩ rfl).mpr
    (hvPhi2_nonneg_of_mem_Icc_two_five_halves hs_mem)

/-- Nonnegativity of `hvF2 (1 / 2) p (rieszConjExp p)` for `p ∈ (4/3, 5/3]`. -/
theorem hvF2_half_nonneg_of_mem_Ioc_four_thirds_five_thirds {p : ℝ}
    (hp : p ∈ Set.Ioc (4 / 3 : ℝ) (5 / 3)) : 0 ≤ hvF2 (1 / 2) p (rieszConjExp p) := by
  have hp1 : 0 < p - 1 := by linarith [hp.1]
  have hs_mem : rieszConjExp p ∈ Set.Icc (5 / 2 : ℝ) 4 := by
    simp only [rieszConjExp_apply]
    exact ⟨(le_div_iff₀ hp1).mpr (by linarith [hp.2]), (div_le_iff₀ hp1).mpr (by linarith [hp.1])⟩
  exact (hvF2_half_nonneg_iff_hvPhi2_nonneg ⟨hp.1.le, by linarith [hp.2]⟩ rfl).mpr
    (hvPhi2_nonneg_of_mem_Icc_five_halves_four hs_mem)

/-- Nonnegativity of `hvF2 r p (rieszConjExp p)` for `p ∈ (4/3, 2)` and `r ∈ [1/2, 1)`. -/
theorem hvF2_nonneg_of_mem_Ico {p r : ℝ} (hp : p ∈ Set.Ioo (4 / 3 : ℝ) 2)
    (hr : r ∈ Set.Ico (1 / 2 : ℝ) 1) : 0 ≤ hvF2 r p (rieszConjExp p) := by
  have hhalf : 0 ≤ hvF2 (1 / 2) p (rieszConjExp p) := by
    by_cases hp53 : p ≤ 5 / 3
    · exact hvF2_half_nonneg_of_mem_Ioc_four_thirds_five_thirds ⟨hp.1, hp53⟩
    · exact hvF2_half_nonneg_of_mem_Icc_five_thirds_two ⟨le_of_not_ge hp53, hp.2.le⟩
  exact le_trans hhalf (hvF2_monotoneOn hp ⟨le_rfl, by norm_num⟩ hr hr.1)

/-- Main one-variable boundary inequality: `0 ≤ hvF r p (rieszConjExp p)` for `4/3 < p < 2`
and `r ∈ [0, 1]`. -/
theorem hvF_nonneg_of_mem_Ioo {p r : ℝ} (hp : p ∈ Set.Ioo (4 / 3 : ℝ) 2)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ hvF r p (rieszConjExp p) :=
  hvF_nonneg_of_hvF1_hvF2 hp rfl
    (fun _ hx ↦ hvF1_nonneg_of_mem_Ioc hp hx) (fun _ hx ↦ hvF2_nonneg_of_mem_Ico hp hx) r hr

/-! ### Section 1 Counterexample at `s = 4` -/

/-- Counterexample showing the two-variable polar kernel `hvPhi` can be negative when
`s = sec² (π / (2p)) = 4` (`r = 1/2`, `t = π/2`, `p = 3/2`, `s = 4`). -/
theorem hvPhi_counterexample_at_four : hvPhi (1 / 2) (Real.pi / 2) (3 / 2) 4 < 0 := by
  simp only [hvPhi_apply]
  have hcos_t : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hden : (2 : ℝ) ^ (3 / 2 : ℝ) * Real.cos (Real.pi / (2 * (3 / 2))) ^ (3 / 2 : ℝ) = 1 := by
    rw [show Real.pi / (2 * (3 / 2 : ℝ)) = Real.pi / 3 by ring, Real.cos_pi_div_three,
      ← Real.mul_rpow zero_le_two (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have htan : Real.tan (Real.pi / (2 * (3 / 2))) = Real.sqrt 3 := by
    rw [show Real.pi / (2 * (3 / 2 : ℝ)) = Real.pi / 3 by ring, Real.tan_eq_sin_div_cos,
      Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring
  have hcos38 : Real.cos (Real.pi / 2 * (3 / 2) / 2) = Real.sqrt (2 - Real.sqrt 2) / 2 := by
    rw [show Real.pi / 2 * (3 / 2 : ℝ) / 2 = Real.pi / 2 - Real.pi / 8 by ring,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_eight]
  have hb1 : (0.7888 : ℝ) < ((1 + (1 / 2 : ℝ) ^ (4 : ℝ)) / 2) ^ ((3 / 2 : ℝ) / 4) := by
    rw [← Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 0.7888) (by positivity)
      (by norm_num : (0 : ℝ) < 8), ← Real.rpow_mul (by positivity)]
    norm_num
  have hb2 : (1 + (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2) * Real.cos (Real.pi / 2)) ^ ((3 / 2 : ℝ) / 2) /
      ((2 : ℝ) ^ (3 / 2 : ℝ) * Real.cos (Real.pi / (2 * (3 / 2))) ^ (3 / 2 : ℝ)) < 1.1824 := by
    rw [hcos_t, hden, div_one, ← Real.rpow_lt_rpow_iff (by positivity)
      (by norm_num : (0 : ℝ) ≤ 1.1824) (by norm_num : (0 : ℝ) < 4),
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hb3a : (0.5946 : ℝ) < (1 / 2 : ℝ) ^ ((3 / 2 : ℝ) / 2) := by
    rw [← Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 0.5946) (by positivity)
      (by norm_num : (0 : ℝ) < 4), ← Real.rpow_mul (by positivity)]
    norm_num
  have hb3b : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hb3c : (0.3826 : ℝ) < Real.sqrt (2 - Real.sqrt 2) / 2 := by
    have hsqrt2 : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsqrt2m : (0.7652 : ℝ) < Real.sqrt (2 - Real.sqrt 2) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    linarith
  have hb3ab : (1.0298 : ℝ) < (1 / 2 : ℝ) ^ ((3 / 2 : ℝ) / 2) * Real.sqrt 3 := by nlinarith
  have hb3 : (0.394 : ℝ) <
      (1 / 2 : ℝ) ^ ((3 / 2 : ℝ) / 2) * Real.sqrt 3 * (Real.sqrt (2 - Real.sqrt 2) / 2) := by
    nlinarith
  rw [htan, hcos38]; linarith

end Papers.arxiv_2408_17093

end
