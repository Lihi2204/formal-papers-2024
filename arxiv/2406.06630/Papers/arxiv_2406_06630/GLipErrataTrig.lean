module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Aigner, Marcus Waurick, "A simple
   way to well-posedness in H1 of a delay differential equation from cell biology",
   arXiv:2406.06630, https://arxiv.org/abs/2406.06630, DOI:
   https://doi.org/10.1016/j.jde.2025.113241. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Smooth Bump, Ramp, and Fourier Orthogonality Helpers for `\label{GLip}`

Smooth cosine bumps (`glipCosineBump`), smooth cosine ramps (`glipCosineRamp`), and windowed
Fourier orthogonality estimates on `[1/4, 1/2]` supporting the statement-level `\label{GLip}`
counterexample in `Papers/arxiv_2406_06630/GLipErrata.lean`.

## Main declarations

* `Papers.arxiv_2406_06630.glipCosineBump`: smooth $C^1$ cosine bump supported on `[a, b]`.
* `Papers.arxiv_2406_06630.glipCosineRamp`: smooth $C^1$ cosine ramp transitioning from `0` to
  `1` on `[0, 1]`.
* `Papers.arxiv_2406_06630.glipOmega`: continuous lacunary series
  `∑' k, 2^(-(k+1)) * sin(64^(k+1) * π * x)`.
* `Papers.arxiv_2406_06630.glip_integral_env_omega_shift_sin`: windowed orthogonality formula
  against `glipOmega (y - Δ)` on `[1/4, 1/2]`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2406_06630

/-- Smooth $C^1$ cosine bump supported on `[a, b]` (`glipCosineBump a b hab`). -/
def glipCosineBump (a b : ℝ) (hab : a < b) (s : ℝ) : ℝ :=
  (1 - Real.cos (2 * Real.pi * ((projIcc a b hab.le s : ℝ) - a) / (b - a))) / 2

/-- Derivative of `glipCosineBump a b hab`. -/
def glipCosineBumpDeriv (a b : ℝ) (hab : a < b) (s : ℝ) : ℝ :=
  Real.pi / (b - a) *
    Real.sin (2 * Real.pi * ((projIcc a b hab.le s : ℝ) - a) / (b - a))

theorem glipCosineBump_bounds {a b : ℝ} (hab : a < b) (s : ℝ) :
    0 ≤ glipCosineBump a b hab s ∧ glipCosineBump a b hab s ≤ 1 := by
  have h1 := Real.neg_one_le_cos (2 * Real.pi * ((projIcc a b hab.le s : ℝ) - a) / (b - a))
  have h2 := Real.cos_le_one (2 * Real.pi * ((projIcc a b hab.le s : ℝ) - a) / (b - a))
  dsimp only [glipCosineBump]; exact ⟨by linarith, by linarith⟩

theorem glipCosineBump_eq_zero_of_le {a b : ℝ} (hab : a < b) {s : ℝ} (hs : s ≤ a) :
    glipCosineBump a b hab s = 0 := by
  have hp : (projIcc a b hab.le s : ℝ) = a := congrArg Subtype.val (projIcc_of_le_left hab.le hs)
  simp [glipCosineBump, hp]

theorem glipCosineBump_eq_zero_of_ge {a b : ℝ} (hab : a < b) {s : ℝ} (hs : b ≤ s) :
    glipCosineBump a b hab s = 0 := by
  have hp : (projIcc a b hab.le s : ℝ) = b := congrArg Subtype.val (projIcc_of_right_le hab.le hs)
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  dsimp only [glipCosineBump]
  rw [hp, show 2 * Real.pi * (b - a) / (b - a) = 2 * Real.pi by field_simp [hba]]
  simp

theorem glipCosineBump_eq_of_mem {a b : ℝ} (hab : a < b) {s : ℝ} (hs : s ∈ Icc a b) :
    glipCosineBump a b hab s = (1 - Real.cos (2 * Real.pi * (s - a) / (b - a))) / 2 := by
  have hp : (projIcc a b hab.le s : ℝ) = s := congrArg Subtype.val (projIcc_of_mem hab.le hs)
  simp only [glipCosineBump, hp]

private lemma glipCosineBumpDeriv_eq_zero_of_le {a b : ℝ} (hab : a < b) {s : ℝ} (hs : s ≤ a) :
    glipCosineBumpDeriv a b hab s = 0 := by
  have hp : (projIcc a b hab.le s : ℝ) = a := congrArg Subtype.val (projIcc_of_le_left hab.le hs)
  simp [glipCosineBumpDeriv, hp]

private lemma glipCosineBumpDeriv_eq_zero_of_ge {a b : ℝ} (hab : a < b) {s : ℝ} (hs : b ≤ s) :
    glipCosineBumpDeriv a b hab s = 0 := by
  have hp : (projIcc a b hab.le s : ℝ) = b := congrArg Subtype.val (projIcc_of_right_le hab.le hs)
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  dsimp only [glipCosineBumpDeriv]
  rw [hp, show 2 * Real.pi * (b - a) / (b - a) = 2 * Real.pi by field_simp [hba]]
  simp

theorem continuous_glipCosineBumpDeriv {a b : ℝ} (hab : a < b) :
    Continuous (glipCosineBumpDeriv a b hab) :=
  continuous_const.mul (Real.continuous_sin.comp
    ((continuous_const.mul ((continuous_subtype_val.comp continuous_projIcc).sub
      continuous_const)).div_const _))

theorem glipCosineBumpDeriv_abs_le {a b : ℝ} (hab : a < b) (s : ℝ) :
    |glipCosineBumpDeriv a b hab s| ≤ Real.pi / (b - a) := by
  dsimp only [glipCosineBumpDeriv]
  rw [abs_mul, abs_of_pos (div_pos Real.pi_pos (sub_pos.mpr hab))]
  exact mul_le_of_le_one_right (div_nonneg Real.pi_pos.le (sub_pos.mpr hab).le)
    (Real.abs_sin_le_one _)

private lemma hasDerivAt_glipCosineBump_smooth {a b : ℝ} (hab : a < b) (s : ℝ) :
    HasDerivAt (fun x ↦ (1 - Real.cos (2 * Real.pi * (x - a) / (b - a))) / 2)
      (Real.pi / (b - a) * Real.sin (2 * Real.pi * (s - a) / (b - a))) s := by
  have hlin : HasDerivAt (fun x ↦ 2 * Real.pi * (x - a) / (b - a)) (2 * Real.pi / (b - a)) s := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id s).sub_const a).const_mul (2 * Real.pi)).div_const (b - a)
  refine ((hlin.cos.const_sub (1 : ℝ)).div_const (2 : ℝ)).congr_deriv ?_
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp [hba]

theorem hasDerivAt_glipCosineBump {a b : ℝ} (hab : a < b) (s : ℝ) :
    HasDerivAt (glipCosineBump a b hab) (glipCosineBumpDeriv a b hab s) s := by
  let g : ℝ → ℝ := fun x ↦ (1 - Real.cos (2 * Real.pi * (x - a) / (b - a))) / 2
  have hg := hasDerivAt_glipCosineBump_smooth hab
  have h_eq : ∀ x ∈ Icc a b, glipCosineBump a b hab x = g x := fun x hx ↦ by
    simp only [glipCosineBump, g, congrArg Subtype.val (projIcc_of_mem hab.le hx)]
  rcases lt_or_ge s a with hsa | hsa
  · rw [glipCosineBumpDeriv_eq_zero_of_le hab hsa.le]
    exact (hasDerivAt_const s 0).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hsa) fun x hx ↦
        glipCosineBump_eq_zero_of_le hab hx.le)
  · rcases eq_or_lt_of_le hsa with rfl | hsa_gt
    · rw [glipCosineBumpDeriv_eq_zero_of_le hab le_rfl]
      have hleft : HasDerivWithinAt (glipCosineBump a b hab) 0 (Iic a) a :=
        (hasDerivWithinAt_const a (Iic a) 0).congr
          (fun x hx ↦ glipCosineBump_eq_zero_of_le hab hx) (glipCosineBump_eq_zero_of_le hab le_rfl)
      have hgs : HasDerivWithinAt g 0 (Icc a b) a := by simpa using (hg a).hasDerivWithinAt
      have hnh : Icc a b ∈ 𝓝[≥] a := Icc_mem_nhdsGE hab
      have hright : HasDerivWithinAt (glipCosineBump a b hab) 0 (Ici a) a :=
        (hgs.mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnh fun x hx ↦ h_eq x hx)
          (by simpa [g] using glipCosineBump_eq_zero_of_le hab le_rfl)
      exact (HasDerivWithinAt.union hleft hright).hasDerivAt
        ((Set.Iic_union_Ici (a := a)).symm ▸ Filter.univ_mem)
    · rcases lt_or_ge s b with hsb | hsb
      · have hpr : (projIcc a b hab.le s : ℝ) = s :=
          congrArg Subtype.val (projIcc_of_mem hab.le ⟨hsa_gt.le, hsb.le⟩)
        simpa only [glipCosineBumpDeriv, hpr] using (hg s).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hsa_gt hsb) fun x hx ↦
            h_eq x (Ioo_subset_Icc_self hx))
      · rcases eq_or_lt_of_le hsb with rfl | hsb_gt
        · rw [glipCosineBumpDeriv_eq_zero_of_ge hab le_rfl]
          have hba0 : b - a ≠ 0 := (sub_pos.mpr hab).ne'
          have hgs : HasDerivWithinAt g 0 (Icc a b) b := by
            have hval : Real.pi / (b - a) * Real.sin (2 * Real.pi * (b - a) / (b - a)) = 0 := by
              rw [show 2 * Real.pi * (b - a) / (b - a) = 2 * Real.pi by field_simp [hba0]]; simp
            simpa [hval] using (hg b).hasDerivWithinAt
          have hnh : Icc a b ∈ 𝓝[≤] b := Icc_mem_nhdsLE hab
          have hleft := (hgs.mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
            (Filter.eventually_of_mem hnh fun x hx ↦ h_eq x hx)
            (by rw [← h_eq b (right_mem_Icc.mpr hab.le), glipCosineBump_eq_zero_of_ge hab le_rfl])
          have hright : HasDerivWithinAt (glipCosineBump a b hab) 0 (Ici b) b :=
            (hasDerivWithinAt_const b (Ici b) 0).congr
              (fun x hx ↦ glipCosineBump_eq_zero_of_ge hab hx)
              (glipCosineBump_eq_zero_of_ge hab le_rfl)
          exact (HasDerivWithinAt.union hleft hright).hasDerivAt
            ((Set.Iic_union_Ici (a := b)).symm ▸ Filter.univ_mem)
        · rw [glipCosineBumpDeriv_eq_zero_of_ge hab hsb_gt.le]
          exact (hasDerivAt_const s 0).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioi_mem_nhds hsb_gt) fun x hx ↦
              glipCosineBump_eq_zero_of_ge hab hx.le)

theorem continuous_glipCosineBump {a b : ℝ} (hab : a < b) : Continuous (glipCosineBump a b hab) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_glipCosineBump hab s).continuousAt

/-- Smooth $C^1$ cosine ramp transitioning from `0` (for `u ≤ 0`) to `1` (for `u ≥ 1`). -/
def glipCosineRamp (u : ℝ) : ℝ :=
  (1 - Real.cos (Real.pi * (projIcc 0 1 zero_le_one u : ℝ))) / 2

/-- Derivative of `glipCosineRamp`. -/
def glipCosineRampDeriv (u : ℝ) : ℝ :=
  Real.pi / 2 * Real.sin (Real.pi * (projIcc 0 1 zero_le_one u : ℝ))

theorem glipCosineRamp_bounds (u : ℝ) : 0 ≤ glipCosineRamp u ∧ glipCosineRamp u ≤ 1 := by
  have h1 := Real.neg_one_le_cos (Real.pi * (projIcc 0 1 zero_le_one u : ℝ))
  have h2 := Real.cos_le_one (Real.pi * (projIcc 0 1 zero_le_one u : ℝ))
  dsimp only [glipCosineRamp]; exact ⟨by linarith, by linarith⟩

theorem glipCosineRamp_eq_zero_of_le {u : ℝ} (hu : u ≤ 0) : glipCosineRamp u = 0 := by
  simp [glipCosineRamp, congrArg Subtype.val (projIcc_of_le_left zero_le_one hu)]

theorem glipCosineRamp_eq_one_of_ge {u : ℝ} (hu : 1 ≤ u) : glipCosineRamp u = 1 := by
  simp [glipCosineRamp, congrArg Subtype.val (projIcc_of_right_le zero_le_one hu)]

theorem glipCosineRampDeriv_eq_zero_of_le {u : ℝ} (hu : u ≤ 0) : glipCosineRampDeriv u = 0 := by
  simp [glipCosineRampDeriv, congrArg Subtype.val (projIcc_of_le_left zero_le_one hu)]

private lemma glipCosineRampDeriv_eq_zero_of_ge {u : ℝ} (hu : 1 ≤ u) :
    glipCosineRampDeriv u = 0 := by
  simp [glipCosineRampDeriv, congrArg Subtype.val (projIcc_of_right_le zero_le_one hu)]

theorem glipCosineRampDeriv_abs_le_two (u : ℝ) : |glipCosineRampDeriv u| ≤ 2 := by
  dsimp only [glipCosineRampDeriv]
  rw [abs_mul, abs_of_pos (div_pos Real.pi_pos zero_lt_two)]
  have h1 : Real.pi / 2 * |Real.sin (Real.pi * (projIcc 0 1 zero_le_one u : ℝ))| ≤ Real.pi / 2 :=
    mul_le_of_le_one_right (div_nonneg Real.pi_pos.le zero_lt_two.le) (Real.abs_sin_le_one _)
  linarith [Real.pi_lt_four]

theorem hasDerivAt_glipCosineRamp (u : ℝ) :
    HasDerivAt glipCosineRamp (glipCosineRampDeriv u) u := by
  let g : ℝ → ℝ := fun x ↦ (1 - Real.cos (Real.pi * x)) / 2
  have hg : ∀ x, HasDerivAt g (Real.pi / 2 * Real.sin (Real.pi * x)) x := fun x ↦ by
    have hlin : HasDerivAt (fun t ↦ Real.pi * t) Real.pi x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul Real.pi
    exact ((hlin.cos.const_sub (1 : ℝ)).div_const (2 : ℝ)).congr_deriv (by ring)
  have h_eq : ∀ x ∈ Icc (0 : ℝ) 1, glipCosineRamp x = g x := fun x hx ↦ by
    simp only [glipCosineRamp, g, congrArg Subtype.val (projIcc_of_mem zero_le_one hx)]
  rcases lt_or_ge u 0 with hu0 | hu0
  · rw [glipCosineRampDeriv_eq_zero_of_le hu0.le]
    exact (hasDerivAt_const u 0).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hu0) fun x hx ↦ glipCosineRamp_eq_zero_of_le hx.le)
  · rcases eq_or_lt_of_le hu0 with rfl | hu0_gt
    · rw [glipCosineRampDeriv_eq_zero_of_le le_rfl]
      have hleft : HasDerivWithinAt glipCosineRamp 0 (Iic 0) 0 :=
        (hasDerivWithinAt_const 0 (Iic 0) 0).congr
          (fun x hx ↦ glipCosineRamp_eq_zero_of_le hx) (glipCosineRamp_eq_zero_of_le le_rfl)
      have hgs : HasDerivWithinAt g 0 (Icc 0 1) 0 := by simpa using (hg 0).hasDerivWithinAt
      have hnh : Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE zero_lt_one
      have hright : HasDerivWithinAt glipCosineRamp 0 (Ici 0) 0 :=
        (hgs.mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnh fun x hx ↦ h_eq x hx)
          (by simpa [g] using glipCosineRamp_eq_zero_of_le le_rfl)
      exact (HasDerivWithinAt.union hleft hright).hasDerivAt
        ((Set.Iic_union_Ici (a := (0 : ℝ))).symm ▸ Filter.univ_mem)
    · rcases lt_or_ge u 1 with hu1 | hu1
      · have hpr : (projIcc 0 1 zero_le_one u : ℝ) = u :=
          congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hu0_gt.le, hu1.le⟩)
        simpa only [glipCosineRampDeriv, hpr] using (hg u).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hu0_gt hu1) fun x hx ↦
            h_eq x (Ioo_subset_Icc_self hx))
      · rcases eq_or_lt_of_le hu1 with rfl | hu1_gt
        · rw [glipCosineRampDeriv_eq_zero_of_ge le_rfl]
          have hgs : HasDerivWithinAt g 0 (Icc 0 1) 1 := by simpa using (hg 1).hasDerivWithinAt
          have hnh : Icc (0 : ℝ) 1 ∈ 𝓝[≤] (1 : ℝ) := Icc_mem_nhdsLE zero_lt_one
          have hleft := (hgs.mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
            (Filter.eventually_of_mem hnh fun x hx ↦ h_eq x hx)
            (by rw [← h_eq 1 (right_mem_Icc.mpr zero_le_one), glipCosineRamp_eq_one_of_ge le_rfl])
          have hright : HasDerivWithinAt glipCosineRamp 0 (Ici 1) 1 :=
            (hasDerivWithinAt_const 1 (Ici 1) 1).congr
              (fun x hx ↦ glipCosineRamp_eq_one_of_ge hx) (glipCosineRamp_eq_one_of_ge le_rfl)
          exact (HasDerivWithinAt.union hleft hright).hasDerivAt
            ((Set.Iic_union_Ici (a := (1 : ℝ))).symm ▸ Filter.univ_mem)
        · rw [glipCosineRampDeriv_eq_zero_of_ge hu1_gt.le]
          exact (hasDerivAt_const u 1).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioi_mem_nhds hu1_gt) fun x hx ↦
              glipCosineRamp_eq_one_of_ge hx.le)

theorem lipschitzWith_glipCosineRamp : LipschitzWith 2 glipCosineRamp := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := glipCosineRamp) (C := 2)
    (fun x _ ↦ (hasDerivAt_glipCosineRamp x).differentiableAt)
    (fun x _ ↦ by
      rw [Real.norm_eq_abs, (hasDerivAt_glipCosineRamp x).deriv]
      exact glipCosineRampDeriv_abs_le_two x)
    convex_univ (mem_univ v) (mem_univ u)
  simpa only [Real.norm_eq_abs, NNReal.coe_ofNat] using hm

/-- Continuous lacunary oscillatory coefficient `ω(x) = ∑' k, 2^(-(k+1)) * sin(64^(k+1) * π * x)`.
-/
def glipOmega (x : ℝ) : ℝ :=
  ∑' k : ℕ, (2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.sin ((64 : ℝ) ^ (k + 1) * Real.pi * x)

private lemma glipOmega_term_bound (k : ℕ) (x : ℝ) :
    ‖(2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.sin ((64 : ℝ) ^ (k + 1) * Real.pi * x)‖ ≤
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
  rw [Real.norm_eq_abs, abs_mul, show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, abs_of_pos (by positivity)]
  have hpow : ((2 : ℝ) ^ (k + 1 : ℕ))⁻¹ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [pow_succ, mul_inv, ← inv_pow, one_div]; ring
  rw [hpow]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private lemma glipOmega_summable (x : ℝ) :
    Summable fun k : ℕ ↦ (2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.sin ((64 : ℝ) ^ (k + 1) * Real.pi * x) :=
  Summable.of_norm_bounded (summable_geometric_two.mul_left (1 / 2 : ℝ))
    fun k ↦ glipOmega_term_bound k x

theorem continuous_glipOmega : Continuous glipOmega :=
  continuous_tsum
    (fun _ ↦ continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    (summable_geometric_two.mul_left (1 / 2 : ℝ)) glipOmega_term_bound

theorem glipOmega_abs_le_one (x : ℝ) : |glipOmega x| ≤ 1 := by
  have h1 : ‖glipOmega x‖ ≤ ∑' k : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
    (norm_tsum_le_tsum_norm (glipOmega_summable x).norm).trans
      ((glipOmega_summable x).norm.tsum_le_tsum (fun k ↦ glipOmega_term_bound k x)
        (summable_geometric_two.mul_left (1 / 2 : ℝ)))
  rw [Real.norm_eq_abs, tsum_mul_left, tsum_geometric_two] at h1
  linarith

private lemma integral_cos_eight_int_mul_pi_eq_zero (d : ℤ) (hd : d ≠ 0) :
    ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ), Real.cos (8 * (d : ℝ) * Real.pi * y) = 0 := by
  have hc : 8 * (d : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hd)) Real.pi_ne_zero
  rw [intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos]
  have h1 : 8 * (d : ℝ) * Real.pi * (1 / 4 : ℝ) = ((2 * d : ℤ) : ℝ) * Real.pi := by push_cast; ring
  have h2 : 8 * (d : ℝ) * Real.pi * (1 / 2 : ℝ) = ((4 * d : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [h1, h2, Real.sin_int_mul_pi, Real.sin_int_mul_pi, sub_self, smul_zero]

private lemma integral_sin_eight_int_mul_pi_eq_zero (d : ℤ) (hd : d ≠ 0) :
    ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ), Real.sin (8 * (d : ℝ) * Real.pi * y) = 0 := by
  have hc : 8 * (d : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hd)) Real.pi_ne_zero
  rw [intervalIntegral.integral_comp_mul_left Real.sin hc, integral_sin]
  have h1 : 8 * (d : ℝ) * Real.pi * (1 / 4 : ℝ) = ((2 * d : ℤ) : ℝ) * Real.pi := by push_cast; ring
  have h2 : 8 * (d : ℝ) * Real.pi * (1 / 2 : ℝ) = ((4 * d : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [h1, h2, Real.cos_int_mul_pi, Real.cos_int_mul_pi]
  have he1 : (-1 : ℝ) ^ (2 * d) = 1 := by rw [zpow_mul]; norm_num
  have he2 : (-1 : ℝ) ^ (4 * d) = 1 := by
    rw [show (4 * d : ℤ) = 2 * (2 * d) by ring, zpow_mul]; norm_num
  rw [he1, he2, sub_self, smul_zero]

private lemma integral_cos_mul_cos_eight_eq_zero {m n : ℕ} (hne : m ≠ n) :
    ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ),
      Real.cos (8 * (m : ℝ) * Real.pi * y) * Real.cos (8 * (n : ℝ) * Real.pi * y) = 0 := by
  have heq : (fun y ↦ Real.cos (8 * (m : ℝ) * Real.pi * y) *
      Real.cos (8 * (n : ℝ) * Real.pi * y)) = fun y ↦
      (1 / 2 : ℝ) * (Real.cos (8 * (((m : ℤ) - n : ℤ) : ℝ) * Real.pi * y) +
        Real.cos (8 * (((m : ℤ) + n : ℤ) : ℝ) * Real.pi * y)) := by
    ext y
    have h2 := Real.two_mul_cos_mul_cos (8 * (m : ℝ) * Real.pi * y) (8 * (n : ℝ) * Real.pi * y)
    have ha : 8 * (m : ℝ) * Real.pi * y - 8 * (n : ℝ) * Real.pi * y =
        8 * (((m : ℤ) - n : ℤ) : ℝ) * Real.pi * y := by push_cast; ring
    have hb : 8 * (m : ℝ) * Real.pi * y + 8 * (n : ℝ) * Real.pi * y =
        8 * (((m : ℤ) + n : ℤ) : ℝ) * Real.pi * y := by push_cast; ring
    rw [ha, hb] at h2; linarith
  have hi1 : IntervalIntegrable (fun y ↦ Real.cos (8 * (((m : ℤ) - n : ℤ) : ℝ) * Real.pi * y))
      volume (1 / 4) (1 / 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y ↦ Real.cos (8 * (((m : ℤ) + n : ℤ) : ℝ) * Real.pi * y))
      volume (1 / 4) (1 / 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
    integral_cos_eight_int_mul_pi_eq_zero _ (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hne)),
    integral_cos_eight_int_mul_pi_eq_zero _ (by omega), add_zero, mul_zero]

private lemma integral_cos_mul_sin_eight_eq_zero {m n : ℕ} (hne : m ≠ n) :
    ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ),
      Real.cos (8 * (m : ℝ) * Real.pi * y) * Real.sin (8 * (n : ℝ) * Real.pi * y) = 0 := by
  have heq : (fun y ↦ Real.cos (8 * (m : ℝ) * Real.pi * y) *
      Real.sin (8 * (n : ℝ) * Real.pi * y)) = fun y ↦
      (1 / 2 : ℝ) * (Real.sin (8 * (((n : ℤ) + m : ℤ) : ℝ) * Real.pi * y) +
        Real.sin (8 * (((n : ℤ) - m : ℤ) : ℝ) * Real.pi * y)) := by
    ext y
    have h2 := Real.two_mul_sin_mul_cos (8 * (n : ℝ) * Real.pi * y) (8 * (m : ℝ) * Real.pi * y)
    have ha : 8 * (n : ℝ) * Real.pi * y + 8 * (m : ℝ) * Real.pi * y =
        8 * (((n : ℤ) + m : ℤ) : ℝ) * Real.pi * y := by push_cast; ring
    have hb : 8 * (n : ℝ) * Real.pi * y - 8 * (m : ℝ) * Real.pi * y =
        8 * (((n : ℤ) - m : ℤ) : ℝ) * Real.pi * y := by push_cast; ring
    rw [ha, hb] at h2; linarith
  have hi1 : IntervalIntegrable (fun y ↦ Real.sin (8 * (((n : ℤ) + m : ℤ) : ℝ) * Real.pi * y))
      volume (1 / 4) (1 / 2) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y ↦ Real.sin (8 * (((n : ℤ) - m : ℤ) : ℝ) * Real.pi * y))
      volume (1 / 4) (1 / 2) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
    integral_sin_eight_int_mul_pi_eq_zero _ (by omega),
    integral_sin_eight_int_mul_pi_eq_zero _ (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hne.symm)),
    add_zero, mul_zero]

private lemma integral_env_sin_mul_sin_of_abs_sub_gt_one {m n : ℕ}
    (h : 1 < Int.natAbs ((m : ℤ) - n)) :
    ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ),
      ((1 - Real.cos (8 * Real.pi * y)) / 2) *
        Real.sin (8 * (m : ℝ) * Real.pi * y) * Real.sin (8 * (n : ℝ) * Real.pi * y) = 0 := by
  let a : ℝ := (m : ℝ) - n
  let b : ℝ := (m : ℝ) + n
  have heq : (fun y ↦ ((1 - Real.cos (8 * Real.pi * y)) / 2) *
      Real.sin (8 * (m : ℝ) * Real.pi * y) * Real.sin (8 * (n : ℝ) * Real.pi * y)) =
      fun y ↦ (1 / 4 : ℝ) * (Real.cos (8 * a * Real.pi * y) - Real.cos (8 * b * Real.pi * y)) -
        (1 / 4 : ℝ) * (Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
            Real.cos (8 * (Int.natAbs ((m : ℤ) - n) : ℝ) * Real.pi * y) -
          Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
            Real.cos (8 * ((m + n : ℕ) : ℝ) * Real.pi * y)) := by
    ext y
    have h2 := Real.two_mul_sin_mul_sin (8 * (m : ℝ) * Real.pi * y) (8 * (n : ℝ) * Real.pi * y)
    have ha : 8 * (m : ℝ) * Real.pi * y - 8 * (n : ℝ) * Real.pi * y = 8 * a * Real.pi * y := by
      dsimp only [a]; ring
    have hb : 8 * (m : ℝ) * Real.pi * y + 8 * (n : ℝ) * Real.pi * y = 8 * b * Real.pi * y := by
      dsimp only [b]; ring
    have hca : Real.cos (8 * a * Real.pi * y) =
        Real.cos (8 * (Int.natAbs ((m : ℤ) - n) : ℝ) * Real.pi * y) := by
      rcases le_total m n with hmn | hnm
      · rw [← Real.cos_neg]; congr 1
        have hna : Int.natAbs ((m : ℤ) - n) = n - m := by omega
        rw [hna, Nat.cast_sub hmn]; dsimp only [a]; ring
      · congr 1
        have hna : Int.natAbs ((m : ℤ) - n) = m - n := by omega
        rw [hna, Nat.cast_sub hnm]
    have hcb : Real.cos (8 * b * Real.pi * y) =
        Real.cos (8 * ((m + n : ℕ) : ℝ) * Real.pi * y) := by dsimp only [b]; push_cast; rfl
    rw [ha, hb] at h2
    have hss : Real.sin (8 * (m : ℝ) * Real.pi * y) * Real.sin (8 * (n : ℝ) * Real.pi * y) =
        (Real.cos (8 * a * Real.pi * y) - Real.cos (8 * b * Real.pi * y)) / 2 := by linarith
    have h_env : Real.cos (8 * Real.pi * y) = Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) := by
      simp
    rw [mul_assoc, hss]
    calc (1 - Real.cos (8 * Real.pi * y)) / 2 *
          ((Real.cos (8 * a * Real.pi * y) - Real.cos (8 * b * Real.pi * y)) / 2)
        = (1 / 4 : ℝ) * (Real.cos (8 * a * Real.pi * y) - Real.cos (8 * b * Real.pi * y)) -
          (1 / 4 : ℝ) * (Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
              Real.cos (8 * a * Real.pi * y) -
            Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
              Real.cos (8 * b * Real.pi * y)) := by rw [← h_env]; ring
      _ = _ := by rw [← hca, ← hcb]
  have hi1a : IntervalIntegrable (fun y ↦ Real.cos (8 * a * Real.pi * y)) volume (1 / 4) (1 / 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi1b : IntervalIntegrable (fun y ↦ Real.cos (8 * b * Real.pi * y)) volume (1 / 4) (1 / 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2a : IntervalIntegrable (fun y ↦ Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
      Real.cos (8 * (Int.natAbs ((m : ℤ) - n) : ℝ) * Real.pi * y)) volume (1 / 4) (1 / 2) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hi2b : IntervalIntegrable (fun y ↦ Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
      Real.cos (8 * ((m + n : ℕ) : ℝ) * Real.pi * y)) volume (1 / 4) (1 / 2) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hda : ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ), Real.cos (8 * a * Real.pi * y) = 0 := by
    have heqa : (fun y ↦ Real.cos (8 * a * Real.pi * y)) =
        fun y ↦ Real.cos (8 * (((m : ℤ) - n : ℤ) : ℝ) * Real.pi * y) := by
      ext y; dsimp only [a]; push_cast; rfl
    rw [heqa]; exact integral_cos_eight_int_mul_pi_eq_zero _ (by omega)
  have hdb : ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ), Real.cos (8 * b * Real.pi * y) = 0 := by
    have heqb : (fun y ↦ Real.cos (8 * b * Real.pi * y)) =
        fun y ↦ Real.cos (8 * (((m : ℤ) + n : ℤ) : ℝ) * Real.pi * y) := by
      ext y; dsimp only [b]; push_cast; rfl
    rw [heqb]; exact integral_cos_eight_int_mul_pi_eq_zero _ (by omega)
  have hc1 :=
    integral_cos_mul_cos_eight_eq_zero (m := 1) (n := Int.natAbs ((m : ℤ) - n)) (by omega)
  have hc2 := integral_cos_mul_cos_eight_eq_zero (m := 1) (n := m + n) (by omega)
  rw [heq, intervalIntegral.integral_sub
      ((hi1a.sub hi1b).const_mul _) ((hi2a.sub hi2b).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hi1a hi1b, intervalIntegral.integral_sub hi2a hi2b,
    hda, hdb, hc1, hc2]
  ring

private lemma integral_env_cos_mul_sin_of_abs_sub_gt_one {m n : ℕ}
    (h : 1 < Int.natAbs ((m : ℤ) - n)) :
    ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ),
      ((1 - Real.cos (8 * Real.pi * y)) / 2) *
        Real.cos (8 * (m : ℝ) * Real.pi * y) * Real.sin (8 * (n : ℝ) * Real.pi * y) = 0 := by
  let a : ℝ := (n : ℝ) + m
  let b : ℝ := (n : ℝ) - m
  let sg : ℝ := if m ≤ n then 1 else -1
  have heq : (fun y ↦ ((1 - Real.cos (8 * Real.pi * y)) / 2) *
      Real.cos (8 * (m : ℝ) * Real.pi * y) * Real.sin (8 * (n : ℝ) * Real.pi * y)) =
      fun y ↦ (1 / 4 : ℝ) * (Real.sin (8 * a * Real.pi * y) + Real.sin (8 * b * Real.pi * y)) -
        (1 / 4 : ℝ) * (Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
            Real.sin (8 * ((n + m : ℕ) : ℝ) * Real.pi * y) +
          (Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
            Real.sin (8 * (Int.natAbs ((m : ℤ) - n) : ℝ) * Real.pi * y)) * sg) := by
    ext y
    have h2 := Real.two_mul_sin_mul_cos (8 * (n : ℝ) * Real.pi * y) (8 * (m : ℝ) * Real.pi * y)
    have ha : 8 * (n : ℝ) * Real.pi * y + 8 * (m : ℝ) * Real.pi * y = 8 * a * Real.pi * y := by
      dsimp only [a]; ring
    have hb : 8 * (n : ℝ) * Real.pi * y - 8 * (m : ℝ) * Real.pi * y = 8 * b * Real.pi * y := by
      dsimp only [b]; ring
    rw [ha, hb] at h2
    have hcs : Real.cos (8 * (m : ℝ) * Real.pi * y) * Real.sin (8 * (n : ℝ) * Real.pi * y) =
        (Real.sin (8 * a * Real.pi * y) + Real.sin (8 * b * Real.pi * y)) / 2 := by linarith
    have hsa : Real.sin (8 * a * Real.pi * y) =
        Real.sin (8 * ((n + m : ℕ) : ℝ) * Real.pi * y) := by dsimp only [a]; push_cast; rfl
    have hsb : Real.sin (8 * b * Real.pi * y) =
        Real.sin (8 * (Int.natAbs ((m : ℤ) - n) : ℝ) * Real.pi * y) * sg := by
      by_cases hmn : m ≤ n
      · have hsg : sg = 1 := ite_eq_left_iff.mpr fun h' ↦ absurd hmn h'
        have hna : Int.natAbs ((m : ℤ) - n) = n - m := by omega
        rw [hsg, mul_one, hna, Nat.cast_sub hmn]
      · have hsg : sg = -1 := ite_eq_right_iff.mpr fun h' ↦ absurd h' hmn
        have hna : Int.natAbs ((m : ℤ) - n) = m - n := by omega
        rw [hsg, mul_neg_one, ← Real.sin_neg]; congr 1
        rw [hna, Nat.cast_sub (Nat.le_of_not_ge hmn)]; dsimp only [b]; ring
    have h_env : Real.cos (8 * Real.pi * y) = Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) := by
      simp
    rw [mul_assoc, hcs]
    calc (1 - Real.cos (8 * Real.pi * y)) / 2 *
          ((Real.sin (8 * a * Real.pi * y) + Real.sin (8 * b * Real.pi * y)) / 2)
        = (1 / 4 : ℝ) * (Real.sin (8 * a * Real.pi * y) + Real.sin (8 * b * Real.pi * y)) -
          (1 / 4 : ℝ) * (Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
              Real.sin (8 * a * Real.pi * y) +
            Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
              Real.sin (8 * b * Real.pi * y)) := by rw [← h_env]; ring
      _ = (1 / 4 : ℝ) * (Real.sin (8 * a * Real.pi * y) + Real.sin (8 * b * Real.pi * y)) -
          (1 / 4 : ℝ) * (Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
              Real.sin (8 * ((n + m : ℕ) : ℝ) * Real.pi * y) +
            (Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
              Real.sin (8 * (Int.natAbs ((m : ℤ) - n) : ℝ) * Real.pi * y)) * sg) := by
          rw [hsa, hsb]; ring
  have hi1a : IntervalIntegrable (fun y ↦ Real.sin (8 * a * Real.pi * y)) volume (1 / 4) (1 / 2) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi1b : IntervalIntegrable (fun y ↦ Real.sin (8 * b * Real.pi * y)) volume (1 / 4) (1 / 2) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2a : IntervalIntegrable (fun y ↦ Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
      Real.sin (8 * ((n + m : ℕ) : ℝ) * Real.pi * y)) volume (1 / 4) (1 / 2) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hi2b : IntervalIntegrable (fun y ↦ (Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
      Real.sin (8 * (Int.natAbs ((m : ℤ) - n) : ℝ) * Real.pi * y)) * sg)
      volume (1 / 4) (1 / 2) :=
    (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul_const
        _).intervalIntegrable _ _
  have hda : ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ), Real.sin (8 * a * Real.pi * y) = 0 := by
    have heqa : (fun y ↦ Real.sin (8 * a * Real.pi * y)) =
        fun y ↦ Real.sin (8 * (((n : ℤ) + m : ℤ) : ℝ) * Real.pi * y) := by
      ext y; dsimp only [a]; push_cast; rfl
    rw [heqa]; exact integral_sin_eight_int_mul_pi_eq_zero _ (by omega)
  have hdb : ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ), Real.sin (8 * b * Real.pi * y) = 0 := by
    have heqb : (fun y ↦ Real.sin (8 * b * Real.pi * y)) =
        fun y ↦ Real.sin (8 * (((n : ℤ) - m : ℤ) : ℝ) * Real.pi * y) := by
      ext y; dsimp only [b]; push_cast; rfl
    rw [heqb]; exact integral_sin_eight_int_mul_pi_eq_zero _ (by omega)
  have hc1 := integral_cos_mul_sin_eight_eq_zero (m := 1) (n := n + m) (by omega)
  have hc2 :=
    integral_cos_mul_sin_eight_eq_zero (m := 1) (n := Int.natAbs ((m : ℤ) - n)) (by omega)
  rw [heq, intervalIntegral.integral_sub
      ((hi1a.add hi1b).const_mul _) ((hi2a.add hi2b).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hi1a hi1b, intervalIntegral.integral_add hi2a hi2b,
    intervalIntegral.integral_mul_const, hda, hdb, hc1, hc2]
  ring

private lemma integral_env_cos_mul_sin_eq_zero (m : ℕ) (hm : 1 ≤ m) :
    ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ),
      ((1 - Real.cos (8 * Real.pi * y)) / 2) *
        Real.cos (8 * (m : ℝ) * Real.pi * y) * Real.sin (8 * (m : ℝ) * Real.pi * y) = 0 := by
  have heq : (fun y ↦ ((1 - Real.cos (8 * Real.pi * y)) / 2) *
      Real.cos (8 * (m : ℝ) * Real.pi * y) * Real.sin (8 * (m : ℝ) * Real.pi * y)) = fun y ↦
      (1 / 4 : ℝ) * Real.sin (8 * (((2 * m : ℕ) : ℤ) : ℝ) * Real.pi * y) -
        (1 / 4 : ℝ) * (Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
          Real.sin (8 * ((2 * m : ℕ) : ℝ) * Real.pi * y)) := by
    ext y
    have h2 := Real.two_mul_sin_mul_cos (8 * (m : ℝ) * Real.pi * y) (8 * (m : ℝ) * Real.pi * y)
    have ha : 8 * (m : ℝ) * Real.pi * y + 8 * (m : ℝ) * Real.pi * y =
        8 * ((2 * m : ℕ) : ℝ) * Real.pi * y := by push_cast; ring
    rw [sub_self, Real.sin_zero, zero_add, ha] at h2
    have hcs : Real.cos (8 * (m : ℝ) * Real.pi * y) * Real.sin (8 * (m : ℝ) * Real.pi * y) =
        Real.sin (8 * ((2 * m : ℕ) : ℝ) * Real.pi * y) / 2 := by linarith
    have h_env : Real.cos (8 * Real.pi * y) = Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) := by
      simp
    rw [mul_assoc, hcs]
    calc (1 - Real.cos (8 * Real.pi * y)) / 2 *
          (Real.sin (8 * ((2 * m : ℕ) : ℝ) * Real.pi * y) / 2)
        = (1 / 4 : ℝ) * Real.sin (8 * ((2 * m : ℕ) : ℝ) * Real.pi * y) -
          (1 / 4 : ℝ) * (Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
            Real.sin (8 * ((2 * m : ℕ) : ℝ) * Real.pi * y)) := by rw [← h_env]; ring
      _ = _ := by push_cast; rfl
  have hi1 : IntervalIntegrable (fun y ↦ Real.sin (8 * (((2 * m : ℕ) : ℤ) : ℝ) * Real.pi * y))
      volume (1 / 4) (1 / 2) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y ↦ Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
      Real.sin (8 * ((2 * m : ℕ) : ℝ) * Real.pi * y)) volume (1 / 4) (1 / 2) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_eight_int_mul_pi_eq_zero _ (by omega),
    integral_cos_mul_sin_eight_eq_zero (m := 1) (n := 2 * m) (by omega)]
  ring

private lemma integral_env_sin_sq (m : ℕ) (hm : 1 ≤ m) :
    ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ),
      ((1 - Real.cos (8 * Real.pi * y)) / 2) *
        (Real.sin (8 * (m : ℝ) * Real.pi * y)) ^ 2 = 1 / 16 := by
  let f0 : ℝ → ℝ := fun _ ↦ 1 / 4
  let f1 : ℝ → ℝ := fun y ↦ (1 / 4 : ℝ) * Real.cos (8 * (((1 : ℕ) : ℤ) : ℝ) * Real.pi * y)
  let f2 : ℝ → ℝ := fun y ↦ (1 / 4 : ℝ) * Real.cos (8 * (((2 * m : ℕ) : ℤ) : ℝ) * Real.pi * y)
  let f3 : ℝ → ℝ := fun y ↦
    (1 / 4 : ℝ) * (Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
      Real.cos (8 * ((2 * m : ℕ) : ℝ) * Real.pi * y))
  have hcomb : (fun y ↦ ((1 - Real.cos (8 * Real.pi * y)) / 2) *
      (Real.sin (8 * (m : ℝ) * Real.pi * y)) ^ 2) = fun y ↦ f0 y - f1 y - f2 y + f3 y := by
    ext y
    have h2 := Real.two_mul_sin_mul_sin (8 * (m : ℝ) * Real.pi * y) (8 * (m : ℝ) * Real.pi * y)
    rw [sub_self, Real.cos_zero] at h2
    have hsq : (Real.sin (8 * (m : ℝ) * Real.pi * y)) ^ 2 =
        (1 - Real.cos (8 * ((2 * m : ℕ) : ℝ) * Real.pi * y)) / 2 := by
      have ha : 8 * (m : ℝ) * Real.pi * y + 8 * (m : ℝ) * Real.pi * y =
          8 * ((2 * m : ℕ) : ℝ) * Real.pi * y := by push_cast; ring
      rw [ha] at h2; nlinarith [sq (Real.sin (8 * (m : ℝ) * Real.pi * y))]
    have h_env : Real.cos (8 * Real.pi * y) = Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) := by
      simp
    rw [hsq]
    dsimp only [f0, f1, f2, f3]
    calc (1 - Real.cos (8 * Real.pi * y)) / 2 *
          ((1 - Real.cos (8 * ((2 * m : ℕ) : ℝ) * Real.pi * y)) / 2)
        = (1 / 4 : ℝ) - (1 / 4 : ℝ) * Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) -
          (1 / 4 : ℝ) * Real.cos (8 * ((2 * m : ℕ) : ℝ) * Real.pi * y) +
          (1 / 4 : ℝ) * (Real.cos (8 * ((1 : ℕ) : ℝ) * Real.pi * y) *
            Real.cos (8 * ((2 * m : ℕ) : ℝ) * Real.pi * y)) := by rw [← h_env]; ring
      _ = _ := by push_cast; rfl
  have hi0 : IntervalIntegrable f0 volume (1 / 4) (1 / 2) := intervalIntegrable_const
  have hi1 : IntervalIntegrable f1 volume (1 / 4) (1 / 2) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable
      _ _
  have hi2 : IntervalIntegrable f2 volume (1 / 4) (1 / 2) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable
      _ _
  have hi3 : IntervalIntegrable f3 volume (1 / 4) (1 / 2) :=
    (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).const_mul _).intervalIntegrable _ _
  have h1 : ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ), f1 y = 0 := by
    dsimp only [f1]; rw [intervalIntegral.integral_const_mul,
      integral_cos_eight_int_mul_pi_eq_zero ((1 : ℕ) : ℤ) (by omega), mul_zero]
  have h2 : ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ), f2 y = 0 := by
    dsimp only [f2]; rw [intervalIntegral.integral_const_mul,
      integral_cos_eight_int_mul_pi_eq_zero ((2 * m : ℕ) : ℤ) (by omega), mul_zero]
  have h3 : ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ), f3 y = 0 := by
    dsimp only [f3]; rw [intervalIntegral.integral_const_mul,
      integral_cos_mul_cos_eight_eq_zero (m := 1) (n := 2 * m) (by omega), mul_zero]
  have h0 : ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ), f0 y = 1 / 16 := by
    dsimp only [f0]; rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  rw [hcomb, intervalIntegral.integral_add ((hi0.sub hi1).sub hi2) hi3,
    intervalIntegral.integral_sub (hi0.sub hi1) hi2,
    intervalIntegral.integral_sub hi0 hi1, h0, h1, h2, h3]
  norm_num

private lemma glip_term_integral (k N : ℕ) (Δ : ℝ) :
    ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ),
      ((2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.sin ((64 : ℝ) ^ (k + 1) * Real.pi * (y - Δ))) *
        (((1 - Real.cos (8 * Real.pi * y)) / 2) *
          Real.sin ((64 : ℝ) ^ (N + 1) * Real.pi * y)) =
      if k = N then Real.cos ((64 : ℝ) ^ (N + 1) * Real.pi * Δ) *
        ((1 / 16 : ℝ) * (2 : ℝ) ^ (-(N + 1 : ℤ))) else 0 := by
  have h64_eq : ∀ j : ℕ, (64 : ℝ) ^ (j + 1) = 8 * ((8 * 64 ^ j : ℕ) : ℝ) := fun j ↦ by
    have hnat : (64 : ℕ) ^ (j + 1) = 8 * (8 * 64 ^ j) := by
      rw [pow_succ', show (64 : ℕ) = 8 * 8 by norm_num]; ring
    exact_mod_cast hnat
  let gA : ℝ → ℝ := fun y ↦
    Real.cos ((64 : ℝ) ^ (k + 1) * Real.pi * Δ) *
      (((1 - Real.cos (8 * Real.pi * y)) / 2) *
        Real.sin (8 * ((8 * 64 ^ k : ℕ) : ℝ) * Real.pi * y) *
        Real.sin (8 * ((8 * 64 ^ N : ℕ) : ℝ) * Real.pi * y))
  let gB : ℝ → ℝ := fun y ↦
    Real.sin ((64 : ℝ) ^ (k + 1) * Real.pi * Δ) *
      (((1 - Real.cos (8 * Real.pi * y)) / 2) *
        Real.cos (8 * ((8 * 64 ^ k : ℕ) : ℝ) * Real.pi * y) *
        Real.sin (8 * ((8 * 64 ^ N : ℕ) : ℝ) * Real.pi * y))
  have hF_rw : (fun y ↦
      ((2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.sin ((64 : ℝ) ^ (k + 1) * Real.pi * (y - Δ))) *
        (((1 - Real.cos (8 * Real.pi * y)) / 2) *
          Real.sin ((64 : ℝ) ^ (N + 1) * Real.pi * y))) = fun y ↦
      (2 : ℝ) ^ (-(k + 1 : ℤ)) * (gA y - gB y) := by
    ext y; dsimp only [gA, gB]
    have harg : (64 : ℝ) ^ (k + 1) * Real.pi * (y - Δ) =
        (64 : ℝ) ^ (k + 1) * Real.pi * y - (64 : ℝ) ^ (k + 1) * Real.pi * Δ := by ring
    rw [harg, Real.sin_sub, h64_eq k, h64_eq N]; ring
  have hiA : IntervalIntegrable gA volume (1 / 4) (1 / 2) :=
    (continuous_const.mul ((((continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).div_const 2).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hiB : IntervalIntegrable gB volume (1 / 4) (1 / 2) :=
    (continuous_const.mul ((((continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).div_const 2).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [hF_rw, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hiA hiB]
  dsimp only [gA, gB]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  by_cases hkn : k = N
  · subst hkn
    rw [ite_eq_left_iff.mpr fun h' ↦ absurd rfl h']
    have heq_sq : (fun y ↦ ((1 - Real.cos (8 * Real.pi * y)) / 2) *
        Real.sin (8 * ((8 * 64 ^ k : ℕ) : ℝ) * Real.pi * y) *
        Real.sin (8 * ((8 * 64 ^ k : ℕ) : ℝ) * Real.pi * y)) = fun y ↦
        ((1 - Real.cos (8 * Real.pi * y)) / 2) *
          (Real.sin (8 * ((8 * 64 ^ k : ℕ) : ℝ) * Real.pi * y)) ^ 2 := by ext y; ring
    have hpos : 1 ≤ 8 * 64 ^ k := Nat.mul_pos (by norm_num) (pow_pos (by norm_num) k)
    rw [heq_sq, integral_env_sin_sq _ hpos, integral_env_cos_mul_sin_eq_zero _ hpos]; ring
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hkn]
    have hgt1 : 1 < Int.natAbs (((8 * 64 ^ k : ℕ) : ℤ) - (8 * 64 ^ N : ℕ)) := by
      have hne_pow : (64 : ℕ) ^ k ≠ 64 ^ N := fun h ↦
        hkn (Nat.pow_right_injective (by norm_num : 1 < 64) h)
      have hmul8 : Int.natAbs (((8 * 64 ^ k : ℕ) : ℤ) - (8 * 64 ^ N : ℕ)) =
          8 * Int.natAbs ((64 ^ k : ℤ) - 64 ^ N) := by
        have hsub : ((8 * 64 ^ k : ℕ) : ℤ) - (8 * 64 ^ N : ℕ) =
            8 * ((64 ^ k : ℤ) - 64 ^ N) := by push_cast; ring
        rw [hsub, Int.natAbs_mul]; norm_num
      have hpos_diff : 1 ≤ Int.natAbs ((64 ^ k : ℤ) - 64 ^ N) := by
        by_contra h0
        have hzeq : (64 ^ k : ℤ) - 64 ^ N = 0 := Int.natAbs_eq_zero.mp (by omega)
        exact hne_pow (by omega)
      omega
    rw [integral_env_sin_mul_sin_of_abs_sub_gt_one hgt1,
      integral_env_cos_mul_sin_of_abs_sub_gt_one hgt1]; ring

theorem glip_integral_env_omega_shift_sin (N : ℕ) (Δ : ℝ) :
    ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ),
      glipOmega (y - Δ) * (((1 - Real.cos (8 * Real.pi * y)) / 2) *
        Real.sin ((64 : ℝ) ^ (N + 1) * Real.pi * y)) =
      Real.cos ((64 : ℝ) ^ (N + 1) * Real.pi * Δ) * ((1 / 16 : ℝ) * (2 : ℝ) ^ (-(N + 1 : ℤ))) := by
  let F : ℕ → ℝ → ℝ := fun k y ↦
    ((2 : ℝ) ^ (-(k + 1 : ℤ)) * Real.sin ((64 : ℝ) ^ (k + 1) * Real.pi * (y - Δ))) *
      (((1 - Real.cos (8 * Real.pi * y)) / 2) *
        Real.sin ((64 : ℝ) ^ (N + 1) * Real.pi * y))
  have hF_eq : ∀ y,
      glipOmega (y - Δ) * (((1 - Real.cos (8 * Real.pi * y)) / 2) *
        Real.sin ((64 : ℝ) ^ (N + 1) * Real.pi * y)) = ∑' k : ℕ, F k y := fun y ↦ by
    dsimp only [glipOmega, F]; rw [← tsum_mul_right]
  have hF_bd : ∀ k y, ‖F k y‖ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := fun k y ↦ by
    have ht := glipOmega_term_bound k (y - Δ)
    rw [Real.norm_eq_abs] at ht ⊢
    have he1 : |(1 - Real.cos (8 * Real.pi * y)) / 2| ≤ 1 := by
      have h1 := Real.neg_one_le_cos (8 * Real.pi * y)
      have h2 := Real.cos_le_one (8 * Real.pi * y)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hprod : |((1 - Real.cos (8 * Real.pi * y)) / 2) *
        Real.sin ((64 : ℝ) ^ (N + 1) * Real.pi * y)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul he1 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    dsimp only [F]; rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hprod).trans ht
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioc (1 / 4 : ℝ) (1 / 2))) := fun k ↦
    (((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
      (continuous_id.sub continuous_const)))).mul
      ((((continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).div_const 2).mul
        (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))))).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
  have hfin : (volume : Measure ℝ) (Ioc (1 / 4 : ℝ) (1 / 2)) ≠ ⊤ :=
    Real.volume_Ioc.symm ▸ ENNReal.ofReal_ne_top
  have hF_sum : Summable fun k : ℕ ↦ ∫ y in Ioc (1 / 4 : ℝ) (1 / 2), ‖F k y‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_two.mul_left (1 / 2 : ℝ)).mul_right (1 / 4 : ℝ))
    have hi := setIntegral_mono_on (hF_int k).norm
      (integrableOn_const (hs := hfin) :
        IntegrableOn (fun _ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) (Ioc (1 / 4 : ℝ) (1 / 2)) volume)
      measurableSet_Ioc fun y _ ↦ hF_bd k y
    simpa only [setIntegral_const, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
      measureReal_def, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num, smul_eq_mul,
      mul_comm (1 / 4 : ℝ)] using hi
  have h_swap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have htsum : ∑' k : ℕ, ∫ y in Ioc (1 / 4 : ℝ) (1 / 2), F k y =
      Real.cos ((64 : ℝ) ^ (N + 1) * Real.pi * Δ) *
        ((1 / 16 : ℝ) * (2 : ℝ) ^ (-(N + 1 : ℤ))) := by
    have h_eq : (fun k ↦ ∫ y in Ioc (1 / 4 : ℝ) (1 / 2), F k y) =
        fun k ↦ if k = N then Real.cos ((64 : ℝ) ^ (N + 1) * Real.pi * Δ) *
          ((1 / 16 : ℝ) * (2 : ℝ) ^ (-(N + 1 : ℤ))) else 0 := by
      ext k
      rw [← intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2),
        glip_term_integral k N Δ]
    rw [h_eq, tsum_ite_eq]
  rw [intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
  calc ∫ y in Ioc (1 / 4 : ℝ) (1 / 2), glipOmega (y - Δ) *
        (((1 - Real.cos (8 * Real.pi * y)) / 2) *
          Real.sin ((64 : ℝ) ^ (N + 1) * Real.pi * y))
      = ∫ y in Ioc (1 / 4 : ℝ) (1 / 2), ∑' k : ℕ, F k y :=
          setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ hF_eq y
    _ = ∑' k : ℕ, ∫ y in Ioc (1 / 4 : ℝ) (1 / 2), F k y := h_swap.symm
    _ = Real.cos ((64 : ℝ) ^ (N + 1) * Real.pi * Δ) *
          ((1 / 16 : ℝ) * (2 : ℝ) ^ (-(N + 1 : ℤ))) := htsum

theorem glip_sub_one_three_half_integral (N : ℕ) (Δ : ℝ) :
    ∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), glipOmega (1 - 3 / 2 * s - Δ) *
        (((1 - Real.cos (8 * Real.pi * (1 - 3 / 2 * s))) / 2) *
          Real.sin ((64 : ℝ) ^ (N + 1) * Real.pi * (1 - 3 / 2 * s))) =
      (2 / 3 : ℝ) * (Real.cos ((64 : ℝ) ^ (N + 1) * Real.pi * Δ) *
        ((1 / 16 : ℝ) * (2 : ℝ) ^ (-(N + 1 : ℤ)))) := by
  let H : ℝ → ℝ := fun y ↦
    glipOmega (y - Δ) * (((1 - Real.cos (8 * Real.pi * y)) / 2) *
      Real.sin ((64 : ℝ) ^ (N + 1) * Real.pi * y))
  have hsub : ∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), H (1 - 3 / 2 * s) =
      (2 / 3 : ℝ) * ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ), H y := by
    have hc : ∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), H (1 - 3 / 2 * s) =
        ∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), (fun t ↦ H (1 - t)) ((3 / 2 : ℝ) * s) := rfl
    rw [hc, intervalIntegral.integral_comp_mul_left (fun t ↦ H (1 - t))
        (by norm_num : (3 / 2 : ℝ) ≠ 0),
      intervalIntegral.integral_comp_sub_left H 1]
    have ha : (1 : ℝ) - (3 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
    have hb : (1 : ℝ) - (3 / 2 : ℝ) * (1 / 3 : ℝ) = 1 / 2 := by norm_num
    rw [ha, hb, smul_eq_mul]; norm_num
  rw [← glip_integral_env_omega_shift_sin N Δ]
  exact hsub

end Papers.arxiv_2406_06630
