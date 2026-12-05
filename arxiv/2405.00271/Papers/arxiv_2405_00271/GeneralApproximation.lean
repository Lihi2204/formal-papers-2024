module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Yamamoto, "Exact solution of the
   propagation of ON-OFF signals by dispersive waves", arXiv:2405.00271,
   https://arxiv.org/abs/2405.00271v1, DOI: https://doi.org/10.1088/1402-4896/ad478b. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00271.QuadraticWave

import PaperLib.Analysis.SpecialFunctions.FresnelSineTransform
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Approximate Solution for General Dispersion Relations and Klein--Gordon Waves

This module formalizes Section 5 and Appendix C of Ken
Yamamoto, *Exact solution of the propagation of ON--OFF signals by dispersive waves*, Physica
Scripta 99, 065234 (2024), `arXiv:2405.00271v1` (`manuscript.tex`).

## Main declarations

* `generalWave_eq_even_shift`, `kleinGordonDispersion_even_shift_regularity`,
  `generalWave_kleinGordon_eq_even_shift`:
  symmetric-shift reformulation of `generalWave` for an even dispersion relation
  `ω(-k) = ω(k)` via odd-kernel Cauchy principal-value reduction around `k = K`, together with
  verification of all regularity and decay hypotheses on the Klein--Gordon dispersion relation.
* `appendixCTaylorIntegrand`, `hasImproperTailIntegral_appendixC_taylor`,
  `improperTailIntegral_appendixC_taylor`, `approxWave_eq_sub_appendixC_taylor`,
  `appendixC_sign_discrepancy_at_boundary`:
  closed-form evaluation of the quadratic-Taylor oscillatory Fourier-sine integral in Appendix C
  via Oberhettinger's Fresnel sine transforms, recovery of `approxWave` under the corrected minus
  sign, and proof that the printed plus sign negates all Fresnel terms and violates the source
  boundary condition `u(0, t) = A sin(Ω t)`.
* `approxWave`, `approxWave_def`, `approxWave_of_nonpos`, `approxWave_of_pos`,
  `approxWave_zero_right`, `approxWave_zero_left`, `tendsto_approxWave_sub_sin_atTop`:
  causal quadratic-Taylor approximate wave profile `u(x, t)` in terms of `Real.fresnelC` and
  `Real.fresnelS`, vanishing for `t ≤ 0`, matching `A sin(Ω t)` at `x = 0` for `t ≥ 0`, and
  converging to `A sin(Ω t - K x)` as `t → +∞` at fixed `x` when `0 < vg` and `γ ≠ 0`.
* `tendsto_approxWave_gamma_zero`:
  nondispersive limit `γ → 0` (`γ ≠ 0`) recovering `nondispersiveWave A c Ω K x t` across all
  three spatial regimes `x < c * t`, `x = c * t`, and `c * t < x`.
* `approxWave_quadratic_eq`, `quadraticWave_sub_approxWave_quadratic`:
  specialization of `approxWave` to `ω(k) = D k ^ 2` (`vg = 2 D K`, `γ = D`) and exact difference
  `A (C(x / √(2 π D t)) - S(x / √(2 π D t)))` from `quadraticWave`.
* `kleinGordonDispersion`, `kleinGordonDispersion_even`, `kleinGordonDispersion_sq`,
  `kleinGordon_cos_mode_pde`, `hasDerivAt_kleinGordonDispersion`,
  `groupVelocity_kleinGordonDispersion`, `hasDerivAt_groupVelocity_kleinGordonDispersion`,
  `quadraticCoeff_kleinGordonDispersion`:
  1D Klein--Gordon / Langmuir dispersion relation `ω(k) = √(c ^ 2 k ^ 2 + ω₀ ^ 2)`, harmonic mode
  PDE `∂_t^2 u = c ^ 2 ∂_x^2 u - ω₀ ^ 2 u`, group velocity `vg = c ^ 2 K / Ω`, and quadratic
  Taylor coefficient `γ = c ^ 2 ω₀ ^ 2 / (2 Ω ^ 3)`.

## Source correspondence

* `manuscript.tex` (`arXiv:2405.00271v1`):
  - Section 5:
    - `\label{eq:approximate}` (lines 394–400): `approxWave`, `approxWave_def`,
      `approxWave_of_nonpos`, `approxWave_of_pos`, `approxWave_zero_right`,
      `approxWave_zero_left`, `tendsto_approxWave_sub_sin_atTop`.
    - Nondispersive limit `γ → 0` (lines 405–415): `tendsto_approxWave_gamma_zero`.
    - `\label{eq:approximate_Dk2}` (lines 417–425): `approxWave_quadratic_eq`,
      `quadraticWave_sub_approxWave_quadratic`.
    - `\label{eq:KleinGordon}` (lines 440–451): `kleinGordonDispersion`,
      `kleinGordonDispersion_def`, `kleinGordonDispersion_even`, `kleinGordonDispersion_sq`,
      `kleinGordon_cos_mode_pde`, `hasDerivAt_kleinGordonDispersion`,
      `groupVelocity_kleinGordonDispersion`, `hasDerivAt_groupVelocity_kleinGordonDispersion`,
      `quadraticCoeff_kleinGordonDispersion`.
  - Appendix C:
    - `\label{eqC1}` (lines 747–771): `generalWave_eq_even_shift`,
      `kleinGordonDispersion_even_shift_regularity`, `generalWave_kleinGordon_eq_even_shift`.
    - Quadratic-Taylor integral evaluation (lines 786–790): `appendixCTaylorIntegrand`,
      `appendixCTaylorIntegrand_def`, `hasImproperTailIntegral_appendixC_taylor`,
      `improperTailIntegral_appendixC_taylor`, `approxWave_eq_sub_appendixC_taylor`,
      `appendixC_sign_discrepancy_at_boundary`.

## Formalization Notes

* Appendix C (`\label{apdx:c}`, Eq. `\label{eqC1}`, line 767, and display equation on line 787):
  When substituting the odd-kernel Cauchy principal-value identity around `k = K` into the
  integral-form solution `\label{eq:general_solution}` (which carries a leading minus sign
  `- A Ω / π`), Eq. printed `+ A Ω / (2 π)` in front of the shifted integrals on
  `[0, ∞)`, and line 787 propagated `+ A / π` in front of the quadratic-Taylor integral. The
  correct prefactors are `- A Ω / (2 π)` and `- A / π`, respectively; with `- A / π`, evaluating
  lines 787–788 yields Eq., whereas the printed `+ A / π` negates all
  four Fresnel brackets relative to Eq. and yields an unphysical
  incoming-wave limit `A sin(Ω t + K x)` as `γ → 0` (`appendixC_literal_sign_negation`,
  `appendixC_sign_discrepancy_at_boundary`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2405_00271

/-! ### General Quadratic-Taylor Approximate Wave Solution -/

/-- Causal quadratic-Taylor approximate wave solution `u(x, t)` for a general dispersive medium,
vanishing for `t ≤ 0` and defined for `0 < t` in terms of `Real.fresnelC`, `Real.fresnelS`, group
velocity `vg`, and quadratic dispersion coefficient `γ`. -/
def approxWave (A Ω K vg γ x t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else
    let s := √(2 * π * |γ| * t)
    let zMinus := (vg * t - x) / s
    let zPlus := (vg * t + x) / s
    A / 2 * (1 + Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) +
      A / 2 * Real.sign γ * (Real.fresnelC zMinus - Real.fresnelS zMinus) *
        Real.cos (Ω * t - K * x) +
      A / 2 * (1 - Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.sin (Ω * t + K * x) -
      A / 2 * Real.sign γ * (Real.fresnelC zPlus - Real.fresnelS zPlus) *
        Real.cos (Ω * t + K * x)

/-- Defining formula for `approxWave`. -/
theorem approxWave_def (A Ω K vg γ x t : ℝ) :
    approxWave A Ω K vg γ x t =
      if t ≤ 0 then 0
      else
        let s := √(2 * π * |γ| * t)
        let zMinus := (vg * t - x) / s
        let zPlus := (vg * t + x) / s
        A / 2 * (1 + Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) +
          A / 2 * Real.sign γ * (Real.fresnelC zMinus - Real.fresnelS zMinus) *
            Real.cos (Ω * t - K * x) +
          A / 2 * (1 - Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.sin (Ω * t + K * x) -
          A / 2 * Real.sign γ * (Real.fresnelC zPlus - Real.fresnelS zPlus) *
            Real.cos (Ω * t + K * x) := by rfl

/-- `approxWave` vanishes identically for non-positive time `t ≤ 0`. -/
theorem approxWave_of_nonpos {A Ω K vg γ x t : ℝ} (ht : t ≤ 0) :
    approxWave A Ω K vg γ x t = 0 := by
  rw [approxWave_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Explicit Euler--Fresnel formula for `approxWave` in the active regime `0 < t`. -/
theorem approxWave_of_pos {A Ω K vg γ x t : ℝ} (ht : 0 < t) :
    approxWave A Ω K vg γ x t =
      let s := √(2 * π * |γ| * t)
      let zMinus := (vg * t - x) / s
      let zPlus := (vg * t + x) / s
      A / 2 * (1 + Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) +
        A / 2 * Real.sign γ * (Real.fresnelC zMinus - Real.fresnelS zMinus) *
          Real.cos (Ω * t - K * x) +
        A / 2 * (1 - Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.sin (Ω * t + K * x) -
        A / 2 * Real.sign γ * (Real.fresnelC zPlus - Real.fresnelS zPlus) *
          Real.cos (Ω * t + K * x) := by
  rw [approxWave_def]
  split_ifs with h
  · linarith
  · rfl

/-- Initial displacement identity `approxWave A Ω K vg γ x 0 = 0`. -/
@[simp, grind =]
theorem approxWave_zero_right (A Ω K vg γ x : ℝ) :
    approxWave A Ω K vg γ x 0 = 0 :=
  approxWave_of_nonpos le_rfl

/-- Source boundary identity `approxWave A Ω K vg γ 0 t = A * sin (Ω * t)` for all `0 ≤ t`. -/
theorem approxWave_zero_left (A Ω K vg γ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    approxWave A Ω K vg γ 0 t = A * Real.sin (Ω * t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [approxWave_of_pos ht_pos]
    dsimp only
    rw [sub_zero, add_zero, mul_zero, sub_zero, add_zero]
    ring

private lemma tendsto_zero_mul_of_abs_le_one {l : Filter ℝ} {f g : ℝ → ℝ}
    (hf : Tendsto f l (𝓝 0)) (hg : ∀ t : ℝ, |g t| ≤ 1) :
    Tendsto (fun t : ℝ ↦ f t * g t) l (𝓝 0) := by
  have hfn : Tendsto (fun t : ℝ ↦ ‖f t‖) l (𝓝 0) := by
    simpa only [norm_zero] using hf.norm
  refine squeeze_zero_norm' ?_ hfn
  filter_upwards with t
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg t)

private lemma tendsto_fresnel_pair_atTop {l : Filter ℝ} {z : ℝ → ℝ} (hz : Tendsto z l atTop) :
    Tendsto (fun t : ℝ ↦ 1 - Real.fresnelC (z t) - Real.fresnelS (z t)) l (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ Real.fresnelC (z t) - Real.fresnelS (z t)) l (𝓝 0) := by
  have hc : Tendsto (fun t ↦ Real.fresnelC (z t)) l (𝓝 (1 / 2)) :=
    (Real.tendsto_fresnelC_atTop.comp hz).congr fun _ ↦ rfl
  have hs : Tendsto (fun t ↦ Real.fresnelS (z t)) l (𝓝 (1 / 2)) :=
    (Real.tendsto_fresnelS_atTop.comp hz).congr fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hc).sub hs
    rwa [show (1 : ℝ) - 1 / 2 - 1 / 2 = 0 by norm_num] at h
  · have h := hc.sub hs
    rwa [sub_self] at h

private lemma tendsto_fresnel_pair_atBot {l : Filter ℝ} {z : ℝ → ℝ} (hz : Tendsto z l atBot) :
    Tendsto (fun t : ℝ ↦ 1 + Real.fresnelC (z t) + Real.fresnelS (z t)) l (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ Real.fresnelC (z t) - Real.fresnelS (z t)) l (𝓝 0) := by
  have hc : Tendsto (fun t ↦ Real.fresnelC (z t)) l (𝓝 (-1 / 2)) :=
    (Real.tendsto_fresnelC_atBot.comp hz).congr fun _ ↦ rfl
  have hs : Tendsto (fun t ↦ Real.fresnelS (z t)) l (𝓝 (-1 / 2)) :=
    (Real.tendsto_fresnelS_atBot.comp hz).congr fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hc).add hs
    rwa [show (1 : ℝ) + -1 / 2 + -1 / 2 = 0 by norm_num] at h
  · have h := hc.sub hs
    rwa [sub_self] at h

private lemma tendsto_linear_shift_div_sqrt_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ (a * t + x) / √(b * t)) atTop atTop := by
  have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨max 0 M ^ 2, fun t ht ↦
      (le_max_right 0 M).trans ((Real.sqrt_sq (le_max_left 0 M)).symm ▸ Real.sqrt_le_sqrt ht)⟩
  have hlead_top : Tendsto (fun t : ℝ ↦ a / √b * √t) atTop atTop :=
    hsqrt_top.const_mul_atTop (by positivity)
  have hz0 : Tendsto (fun t : ℝ ↦ x / √(b * t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hsqrt_top.comp (tendsto_id.const_mul_atTop hb))
  refine (hlead_top.atTop_add hz0).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only
  rw [Real.sqrt_mul hb.le t]
  have hsb : √b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hst : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp [hsb, hst]
  rw [Real.sq_sqrt ht.le]

/-- **Fixed-`x` large-`t` sinusoidal regime**: for `0 < vg`, `γ ≠ 0`, and all `A Ω K x : ℝ`,
`approxWave A Ω K vg γ x t - A * Real.sin (Ω * t - K * x) → 0` as `t → +∞`. -/
theorem tendsto_approxWave_sub_sin_atTop {vg γ : ℝ} (hvg : 0 < vg) (hγ : γ ≠ 0) (A Ω K x : ℝ) :
    Tendsto (fun t : ℝ ↦ approxWave A Ω K vg γ x t - A * Real.sin (Ω * t - K * x)) atTop (𝓝 0) := by
  have habs_pos : 0 < |γ| := abs_pos.mpr hγ
  obtain ⟨hm1, hm2⟩ := tendsto_fresnel_pair_atTop
    ((tendsto_linear_shift_div_sqrt_atTop hvg (by positivity : 0 < 2 * π * |γ|) (-x)).congr
      fun t ↦ by dsimp only)
  obtain ⟨hp1, hp2⟩ := tendsto_fresnel_pair_atTop
    (tendsto_linear_shift_div_sqrt_atTop hvg (by positivity : 0 < 2 * π * |γ|) x)
  have ht1 := tendsto_zero_mul_of_abs_le_one (by simpa using hm1.neg.const_mul (A / 2))
    (fun t ↦ Real.abs_sin_le_one (Ω * t - K * x))
  have ht2 := tendsto_zero_mul_of_abs_le_one (by simpa using hm2.const_mul (A / 2 * Real.sign γ))
    (fun t ↦ Real.abs_cos_le_one (Ω * t - K * x))
  have ht3 := tendsto_zero_mul_of_abs_le_one (by simpa using hp1.const_mul (A / 2))
    (fun t ↦ Real.abs_sin_le_one (Ω * t + K * x))
  have ht4 := tendsto_zero_mul_of_abs_le_one (by simpa using hp2.const_mul (A / 2 * Real.sign γ))
    (fun t ↦ Real.abs_cos_le_one (Ω * t + K * x))
  have hsum := ((ht1.add ht2).add ht3).sub ht4
  rw [add_zero, add_zero, sub_zero] at hsum
  refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only
  rw [approxWave_of_pos ht]
  dsimp only
  simp only [← sub_eq_add_neg]
  ring

/-! ### Nondispersive Limit `γ → 0` and Comparison with Quadratic Dispersion -/

private lemma tendsto_inv_sqrt_abs_nhdsNE_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun γ : ℝ ↦ (√(2 * π * |γ| * t))⁻¹) (𝓝[≠] 0) atTop := by
  have hcont : Continuous (fun γ : ℝ ↦ √(2 * π * |γ| * t)) := by fun_prop
  have h0 : Tendsto (fun γ : ℝ ↦ √(2 * π * |γ| * t)) (𝓝[≠] 0) (𝓝 0) := by
    have h := tendsto_nhdsWithin_of_tendsto_nhds (s := ({(0 : ℝ)}ᶜ)) (hcont.tendsto 0)
    simpa only [abs_zero, mul_zero, zero_mul, Real.sqrt_zero] using h
  have hgt : Tendsto (fun γ : ℝ ↦ √(2 * π * |γ| * t)) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0,
      mem_of_superset self_mem_nhdsWithin fun γ (hγ : γ ≠ 0) ↦
        Real.sqrt_pos.mpr (mul_pos (mul_pos (by positivity) (abs_pos.mpr hγ)) ht)⟩
  exact hgt.inv_tendsto_nhdsGT_zero

private lemma tendsto_sign_fresnel_diff_term {z : ℝ → ℝ}
    (hz : Tendsto (fun γ : ℝ ↦ Real.fresnelC (z γ) - Real.fresnelS (z γ)) (𝓝[≠] 0) (𝓝 0))
    (A θ : ℝ) :
    Tendsto (fun γ : ℝ ↦ A / 2 * Real.sign γ *
      (Real.fresnelC (z γ) - Real.fresnelS (z γ)) * Real.cos θ) (𝓝[≠] 0) (𝓝 0) := by
  have hsign : Tendsto (fun γ : ℝ ↦ Real.sign γ * (Real.fresnelC (z γ) - Real.fresnelS (z γ)))
      (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hz.norm)
    filter_upwards with γ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    rcases lt_trichotomy γ 0 with hneg | rfl | hpos
    · rw [Real.sign_of_neg hneg, abs_neg, abs_one, one_mul]
    · simp
    · rw [Real.sign_of_pos hpos, abs_one, one_mul]
  simpa only [zero_mul, mul_zero, mul_assoc] using
    ((hsign.const_mul (A / 2)).mul_const (Real.cos θ))

/-- **Nondispersive limit `γ → 0`**: for `0 < c`, `Ω = c * K`, `0 < x`, `0 < t`, and all `A : ℝ`,
`approxWave A Ω K c γ x t → nondispersiveWave A c Ω K x t` as `γ → 0` (`γ ≠ 0`) across all three
spatial regimes `x < c * t`, `x = c * t`, and `c * t < x`. -/
theorem tendsto_approxWave_gamma_zero {c Ω K x t : ℝ} (hc : 0 < c) (hΩ : Ω = c * K)
    (hx : 0 < x) (ht : 0 < t) (A : ℝ) :
    Tendsto (fun γ : ℝ ↦ approxWave A Ω K c γ x t) (𝓝[≠] 0)
      (𝓝 (nondispersiveWave A c Ω K x t)) := by
  have hinv := tendsto_inv_sqrt_abs_nhdsNE_zero ht
  have hzp : Tendsto (fun γ : ℝ ↦ (c * t + x) / √(2 * π * |γ| * t)) (𝓝[≠] 0) atTop :=
    (hinv.const_mul_atTop (by positivity : 0 < c * t + x)).congr fun _ ↦
      (div_eq_mul_inv _ _).symm
  obtain ⟨hp1, hp2⟩ := tendsto_fresnel_pair_atTop hzp
  have hterm3 : Tendsto (fun γ : ℝ ↦ A / 2 *
      (1 - Real.fresnelC ((c * t + x) / √(2 * π * |γ| * t)) -
        Real.fresnelS ((c * t + x) / √(2 * π * |γ| * t))) * Real.sin (Ω * t + K * x))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hp1.const_mul (A / 2)).mul_const (Real.sin (Ω * t + K * x))
  have hterm4 := tendsto_sign_fresnel_diff_term hp2 A (Ω * t + K * x)
  rw [nondispersiveWave_eq_ite A c hΩ x ht.le]
  rcases lt_trichotomy x (c * t) with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    have hzm : Tendsto (fun γ : ℝ ↦ (c * t - x) / √(2 * π * |γ| * t)) (𝓝[≠] 0) atTop :=
      (hinv.const_mul_atTop (sub_pos.mpr hlt)).congr fun _ ↦ (div_eq_mul_inv _ _).symm
    obtain ⟨hm1, hm2⟩ := tendsto_fresnel_pair_atTop hzm
    have h1p : Tendsto (fun γ : ℝ ↦ 1 +
        Real.fresnelC ((c * t - x) / √(2 * π * |γ| * t)) +
        Real.fresnelS ((c * t - x) / √(2 * π * |γ| * t))) (𝓝[≠] 0) (𝓝 2) := by
      have h : Tendsto (fun γ : ℝ ↦ 2 -
          (1 - Real.fresnelC ((c * t - x) / √(2 * π * |γ| * t)) -
            Real.fresnelS ((c * t - x) / √(2 * π * |γ| * t)))) (𝓝[≠] 0) (𝓝 2) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub hm1
      exact h.congr fun γ ↦ by ring
    have hterm1 : Tendsto (fun γ : ℝ ↦ A / 2 *
        (1 + Real.fresnelC ((c * t - x) / √(2 * π * |γ| * t)) +
          Real.fresnelS ((c * t - x) / √(2 * π * |γ| * t))) * Real.sin (Ω * t - K * x))
        (𝓝[≠] 0) (𝓝 (A * Real.sin (Ω * t - K * x))) := by
      have h := (h1p.const_mul (A / 2)).mul_const (Real.sin (Ω * t - K * x))
      rwa [show A / 2 * 2 * Real.sin (Ω * t - K * x) = A * Real.sin (Ω * t - K * x) by ring] at h
    have hterm2 := tendsto_sign_fresnel_diff_term hm2 A (Ω * t - K * x)
    have hsum := ((hterm1.add hterm2).add hterm3).sub hterm4
    rw [add_zero, add_zero, sub_zero] at hsum
    exact hsum.congr fun γ ↦ (approxWave_of_pos ht).symm
  · rw [ite_eq_left le_rfl, hΩ, show c * K * t - K * (c * t) = 0 by ring, Real.sin_zero, mul_zero]
    have hsum := hterm3.sub hterm4
    rw [sub_zero] at hsum
    refine hsum.congr fun γ ↦ ?_
    rw [approxWave_of_pos ht]; dsimp only
    rw [sub_self, zero_div, Real.fresnelC_zero, Real.fresnelS_zero, hΩ,
      show c * K * t - K * (c * t) = 0 by ring, Real.sin_zero]; ring
  · rw [ite_eq_right (not_le.mpr hgt)]
    have hzm_neg : Tendsto (fun γ : ℝ ↦ (x - c * t) / √(2 * π * |γ| * t)) (𝓝[≠] 0) atTop :=
      (hinv.const_mul_atTop (sub_pos.mpr hgt)).congr fun _ ↦ (div_eq_mul_inv _ _).symm
    have hzm : Tendsto (fun γ : ℝ ↦ (c * t - x) / √(2 * π * |γ| * t)) (𝓝[≠] 0) atBot :=
      (tendsto_neg_atTop_atBot.comp hzm_neg).congr fun γ ↦ by
        dsimp only [Function.comp_apply]; rw [← neg_div, neg_sub]
    obtain ⟨hm1, hm2⟩ := tendsto_fresnel_pair_atBot hzm
    have hterm1 : Tendsto (fun γ : ℝ ↦ A / 2 *
        (1 + Real.fresnelC ((c * t - x) / √(2 * π * |γ| * t)) +
          Real.fresnelS ((c * t - x) / √(2 * π * |γ| * t))) * Real.sin (Ω * t - K * x))
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hm1.const_mul (A / 2)).mul_const (Real.sin (Ω * t - K * x))
    have hterm2 := tendsto_sign_fresnel_diff_term hm2 A (Ω * t - K * x)
    have hsum := ((hterm1.add hterm2).add hterm3).sub hterm4
    rw [add_zero, add_zero, sub_zero] at hsum
    exact hsum.congr fun γ ↦ (approxWave_of_pos ht).symm

/-- Specialization of `approxWave` to quadratic dispersion `ω(k) = D * k ^ 2` (`vg = 2 * D * K`,
`γ = D`) for `0 < D` and `0 < t`. -/
theorem approxWave_quadratic_eq {D : ℝ} (hD : 0 < D) (A Ω K x : ℝ) {t : ℝ} (ht : 0 < t) :
    approxWave A Ω K (2 * D * K) D x t =
      let s := √(2 * π * D * t)
      let zMinus := (2 * D * K * t - x) / s
      let zPlus := (2 * D * K * t + x) / s
      A / 2 * (1 + Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) +
        A / 2 * (Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.cos (Ω * t - K * x) +
        A / 2 * (1 - Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.sin (Ω * t + K * x) -
        A / 2 * (Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.cos (Ω * t + K * x) := by
  rw [approxWave_of_pos ht]
  dsimp only
  rw [abs_of_pos hD, Real.sign_of_pos hD, mul_one]

/-- Exact difference between `quadraticWave` and `approxWave` for `ω(k) = D * k ^ 2` (`0 < D`,
`0 < t`), isolating the zero-wavenumber Fresnel remainder `A (C(x / s) - S(x / s))`. -/
theorem quadraticWave_sub_approxWave_quadratic {D : ℝ} (hD : 0 < D) (A Ω K x : ℝ) {t : ℝ}
    (ht : 0 < t) :
    quadraticWave A D Ω K x t - approxWave A Ω K (2 * D * K) D x t =
      A * (Real.fresnelC (x / √(2 * π * D * t)) - Real.fresnelS (x / √(2 * π * D * t))) := by
  rw [quadraticWave_of_pos ht, approxWave_quadratic_eq hD A Ω K x ht]
  dsimp only
  ring

/-! ### Klein--Gordon / Langmuir Dispersion Relation -/

/-- One-dimensional Klein--Gordon (or Langmuir plasma wave) dispersion relation
`ω(k) = √(c ^ 2 * k ^ 2 + ω₀ ^ 2)`. -/
def kleinGordonDispersion (c ω₀ k : ℝ) : ℝ := √(c ^ 2 * k ^ 2 + ω₀ ^ 2)

/-- Defining formula for `kleinGordonDispersion`. -/
theorem kleinGordonDispersion_def (c ω₀ k : ℝ) :
    kleinGordonDispersion c ω₀ k = √(c ^ 2 * k ^ 2 + ω₀ ^ 2) := by rfl

/-- Spatial inversion symmetry `ω(-k) = ω(k)` of `kleinGordonDispersion`. -/
theorem kleinGordonDispersion_even (c ω₀ k : ℝ) :
    kleinGordonDispersion c ω₀ (-k) = kleinGordonDispersion c ω₀ k := by
  rw [kleinGordonDispersion_def, kleinGordonDispersion_def, neg_sq]

/-- Squared dispersion identity `ω(k) ^ 2 = c ^ 2 * k ^ 2 + ω₀ ^ 2` for `kleinGordonDispersion`. -/
theorem kleinGordonDispersion_sq (c ω₀ k : ℝ) :
    kleinGordonDispersion c ω₀ k ^ 2 = c ^ 2 * k ^ 2 + ω₀ ^ 2 := by
  rw [kleinGordonDispersion_def, Real.sq_sqrt (by positivity)]

private lemma iteratedDeriv_two_eq_deriv_deriv (g : ℝ → ℝ) :
    iteratedDeriv 2 g = deriv (deriv g) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- Every harmonic cosine mode `u(x, t) = cos(ω(k) t - k x)` with `ω = kleinGordonDispersion c ω₀`
satisfies the 1D Klein--Gordon equation `∂_t^2 u = c ^ 2 ∂_x^2 u - ω₀ ^ 2 u`. -/
theorem kleinGordon_cos_mode_pde (c ω₀ k x t : ℝ) :
    iteratedDeriv 2 (fun s ↦ Real.cos (kleinGordonDispersion c ω₀ k * s - k * x)) t =
      c ^ 2 * iteratedDeriv 2 (fun y ↦ Real.cos (kleinGordonDispersion c ω₀ k * t - k * y)) x -
        ω₀ ^ 2 * Real.cos (kleinGordonDispersion c ω₀ k * t - k * x) := by
  set ω : ℝ := kleinGordonDispersion c ω₀ k
  have hdt1 : deriv (fun s : ℝ ↦ Real.cos (ω * s - k * x)) =
      fun s : ℝ ↦ -ω * Real.sin (ω * s - k * x) := funext fun s ↦
    (((((hasDerivAt_id' s).const_mul ω).sub_const (k * x)).cos).congr_deriv (by ring)).deriv
  have hdt2 : HasDerivAt (fun s : ℝ ↦ -ω * Real.sin (ω * s - k * x))
      (-(ω ^ 2) * Real.cos (ω * t - k * x)) t :=
    ((((((hasDerivAt_id' t).const_mul ω).sub_const (k * x)).sin).const_mul (-ω)).congr_deriv
      (by ring))
  have hdx1 : deriv (fun y : ℝ ↦ Real.cos (ω * t - k * y)) =
      fun y : ℝ ↦ k * Real.sin (ω * t - k * y) := funext fun y ↦
    (((((hasDerivAt_id' y).const_mul k).const_sub (ω * t)).cos).congr_deriv (by ring)).deriv
  have hdx2 : HasDerivAt (fun y : ℝ ↦ k * Real.sin (ω * t - k * y))
      (-(k ^ 2) * Real.cos (ω * t - k * x)) x :=
    ((((((hasDerivAt_id' x).const_mul k).const_sub (ω * t)).sin).const_mul k).congr_deriv
      (by ring))
  rw [iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_two_eq_deriv_deriv, hdt1, hdt2.deriv,
    hdx1, hdx2.deriv]
  linear_combination -Real.cos (ω * t - k * x) * kleinGordonDispersion_sq c ω₀ k

/-- First derivative of `kleinGordonDispersion c ω₀` at `K` for `0 < ω₀`. -/
theorem hasDerivAt_kleinGordonDispersion {ω₀ : ℝ} (hω₀ : 0 < ω₀) (c K : ℝ) :
    HasDerivAt (kleinGordonDispersion c ω₀) (c ^ 2 * K / kleinGordonDispersion c ω₀ K) K := by
  have hrad_pos : 0 < c ^ 2 * K ^ 2 + ω₀ ^ 2 := by positivity
  have hrad : HasDerivAt (fun k : ℝ ↦ c ^ 2 * k ^ 2 + ω₀ ^ 2) (2 * c ^ 2 * K) K := by
    refine ((((hasDerivAt_id' K).pow 2).const_mul (c ^ 2)).add_const (ω₀ ^ 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring
  have hsqrt : HasDerivAt (fun k : ℝ ↦ √(c ^ 2 * k ^ 2 + ω₀ ^ 2))
      ((2 * c ^ 2 * K) / (2 * √(c ^ 2 * K ^ 2 + ω₀ ^ 2))) K :=
    hrad.sqrt hrad_pos.ne'
  refine hsqrt.congr_deriv ?_
  rw [kleinGordonDispersion_def]
  have hω_ne : √(c ^ 2 * K ^ 2 + ω₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  field_simp [hω_ne]

/-- Group velocity `vg = c ^ 2 * K / Ω` of `kleinGordonDispersion c ω₀` for `0 < ω₀` and
`Ω = kleinGordonDispersion c ω₀ K`. -/
theorem groupVelocity_kleinGordonDispersion {ω₀ : ℝ} (hω₀ : 0 < ω₀) (c : ℝ) {K Ω : ℝ}
    (hΩ : Ω = kleinGordonDispersion c ω₀ K) :
    groupVelocity (kleinGordonDispersion c ω₀) K = c ^ 2 * K / Ω := by
  rw [groupVelocity_def, (hasDerivAt_kleinGordonDispersion hω₀ c K).deriv, hΩ]

/-- Derivative of the group velocity of `kleinGordonDispersion c ω₀` at `K` for `0 < ω₀`. -/
theorem hasDerivAt_groupVelocity_kleinGordonDispersion {ω₀ : ℝ} (hω₀ : 0 < ω₀) (c K : ℝ) :
    HasDerivAt (groupVelocity (kleinGordonDispersion c ω₀))
      (c ^ 2 * ω₀ ^ 2 / kleinGordonDispersion c ω₀ K ^ 3) K := by
  have hfn : groupVelocity (kleinGordonDispersion c ω₀) =
      fun k : ℝ ↦ c ^ 2 * k / kleinGordonDispersion c ω₀ k := funext fun k ↦ by
    rw [groupVelocity_def, (hasDerivAt_kleinGordonDispersion hω₀ c k).deriv]
  rw [hfn]
  have hnum : HasDerivAt (fun k : ℝ ↦ c ^ 2 * k) (c ^ 2) K := by
    simpa using (hasDerivAt_id' K).const_mul (c ^ 2)
  have hden := hasDerivAt_kleinGordonDispersion hω₀ c K
  have hω_pos : 0 < kleinGordonDispersion c ω₀ K := by
    rw [kleinGordonDispersion_def]; exact Real.sqrt_pos.mpr (by positivity)
  refine (hnum.div hden hω_pos.ne').congr_deriv ?_
  set Ω : ℝ := kleinGordonDispersion c ω₀ K
  have hsq : Ω ^ 2 = c ^ 2 * K ^ 2 + ω₀ ^ 2 := kleinGordonDispersion_sq c ω₀ K
  field_simp [hω_pos.ne']
  linear_combination c ^ 2 * hsq

/-- Quadratic Taylor coefficient `γ = (1 / 2) d^2ω / dk^2|_{k = K} = c ^ 2 * ω₀ ^ 2 / (2 * Ω ^ 3)`
for `kleinGordonDispersion c ω₀` when `0 < ω₀` and `Ω = kleinGordonDispersion c ω₀ K`. -/
theorem quadraticCoeff_kleinGordonDispersion {ω₀ : ℝ} (hω₀ : 0 < ω₀) (c : ℝ) {K Ω : ℝ}
    (hΩ : Ω = kleinGordonDispersion c ω₀ K) :
    1 / 2 * iteratedDeriv 2 (kleinGordonDispersion c ω₀) K =
      c ^ 2 * ω₀ ^ 2 / (2 * Ω ^ 3) := by
  have hderiv_eq : deriv (kleinGordonDispersion c ω₀) =
      groupVelocity (kleinGordonDispersion c ω₀) :=
    funext fun k ↦ (groupVelocity_def _ k).symm
  rw [iteratedDeriv_two_eq_deriv_deriv, hderiv_eq,
    (hasDerivAt_groupVelocity_kleinGordonDispersion hω₀ c K).deriv, hΩ]
  ring

/-! ### Appendix C: Symmetric-Shift Reformulation and Quadratic-Taylor Integral Evaluation -/

/-- **Symmetric-shift reformulation of `generalWave`**: for an even dispersion relation `ω`
(`ω(-k) = ω(k)`), `0 < K`, and `0 ≤ t`, if `ω` is continuous, nowhere zero, differentiable at `K`,
and satisfies `1 / (ω k * k) → 0` as `k → +∞`, and the shifted kernels on `[0, ∞)` have improper
tail integrals `IPlus` and `IMinus`, then `generalWave ω A Ω K x t` equals
`A / 2 * sin (Ω * t - K * x) + A / 2 * sin (Ω * t + K * x) - A * Ω / (2 * π) * (IPlus + IMinus)`.
-/
theorem generalWave_eq_even_shift {ω : ℝ → ℝ} (heven : ∀ k : ℝ, ω (-k) = ω k)
    (hcont : Continuous ω) (hne : ∀ k : ℝ, ω k ≠ 0) {K : ℝ} (hK : 0 < K)
    (hdiff : DifferentiableAt ℝ ω K)
    (hdecay : Tendsto (fun k : ℝ ↦ 1 / (ω k * k)) atTop (𝓝 0))
    {A Ω x t IPlus IMinus : ℝ} (ht : 0 ≤ t)
    (hPlus : MeasureTheory.HasImproperTailIntegral
      (fun k : ℝ ↦ 1 / k * (1 / ω (k + K)) *
        (Real.cos (ω (k + K) * t - (k + K) * x) - Real.cos (ω (k + K) * t + (k + K) * x)))
      0 IPlus)
    (hMinus : MeasureTheory.HasImproperTailIntegral
      (fun k : ℝ ↦ 1 / k * (1 / ω (k - K)) *
        (Real.cos (ω (k - K) * t - (k - K) * x) - Real.cos (ω (k - K) * t + (k - K) * x)))
      0 IMinus) :
    generalWave ω A Ω K x t =
      A / 2 * Real.sin (Ω * t - K * x) + A / 2 * Real.sin (Ω * t + K * x) -
        A * Ω / (2 * π) * (IPlus + IMinus) := by
  set g : ℝ → ℝ := fun k ↦ (1 / ω k) * (Real.cos (ω k * t - k * x) - Real.cos (ω k * t + k * x))
  have hodd : ∀ k : ℝ, g (-k) = -g k := fun k ↦ by
    dsimp only [g]
    rw [heven k, show ω k * t - -k * x = ω k * t + k * x by ring,
      show ω k * t + -k * x = ω k * t - k * x by ring]
    ring
  have hg_cont : Continuous g := by
    dsimp only [g]
    exact (continuous_const.div hcont hne).mul
      ((Real.continuous_cos.comp ((hcont.mul continuous_const).sub
          (continuous_id.mul continuous_const))).sub
        (Real.continuous_cos.comp ((hcont.mul continuous_const).add
          (continuous_id.mul continuous_const))))
  have hg_diff : DifferentiableAt ℝ g K := by
    dsimp only [g]
    have hinv : DifferentiableAt ℝ (fun k : ℝ ↦ 1 / ω k) K :=
      (differentiableAt_const (1 : ℝ)).div hdiff (hne K)
    have h1 : DifferentiableAt ℝ (fun k : ℝ ↦ Real.cos (ω k * t - k * x)) K :=
      ((hdiff.mul_const t).sub (differentiableAt_id.mul_const x)).cos
    have h2 : DifferentiableAt ℝ (fun k : ℝ ↦ Real.cos (ω k * t + k * x)) K :=
      ((hdiff.mul_const t).add (differentiableAt_id.mul_const x)).cos
    exact hinv.mul (h1.sub h2)
  have hg_tend : Tendsto (fun k : ℝ ↦ g k / k) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℝ ↦ 2 * ‖1 / (ω k * k)‖) atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using hdecay.norm.const_mul 2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards with k
    dsimp only [g]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show 1 / ω k * (Real.cos (ω k * t - k * x) - Real.cos (ω k * t + k * x)) / k =
        (1 / (ω k * k)) * (Real.cos (ω k * t - k * x) - Real.cos (ω k * t + k * x)) by ring,
      abs_mul]
    have hc1 := Real.abs_cos_le_one (ω k * t - k * x)
    have hc2 := Real.abs_cos_le_one (ω k * t + k * x)
    have hcos : |Real.cos (ω k * t - k * x) - Real.cos (ω k * t + k * x)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith)
    linarith [mul_le_mul_of_nonneg_left hcos (abs_nonneg (1 / (ω k * k)))]
  have htail : MeasureTheory.HasImproperTailIntegral
      (fun k : ℝ ↦ (g (k + K) + g (k - K)) / k) 0 (IPlus + IMinus) := by
    refine (hPlus.add hMinus).congr fun k _ ↦ ?_
    dsimp only [g]; ring
  have hpv := improperCauchyPV_div_sq_sub_sq_of_odd hK hodd hg_cont hg_diff hg_tend htail
  dsimp only [g] at hpv
  simp_rw [← mul_assoc] at hpv
  rw [generalWave_of_nonneg ω A Ω K x ht, hpv]
  ring

/-- Verification of all regularity and decay hypotheses of `generalWave_eq_even_shift` for
`kleinGordonDispersion c ω₀` when `0 < ω₀`. -/
theorem kleinGordonDispersion_even_shift_regularity {ω₀ : ℝ} (hω₀ : 0 < ω₀) (c K : ℝ) :
    (∀ k : ℝ, kleinGordonDispersion c ω₀ (-k) = kleinGordonDispersion c ω₀ k) ∧
      Continuous (kleinGordonDispersion c ω₀) ∧
      (∀ k : ℝ, kleinGordonDispersion c ω₀ k ≠ 0) ∧
      DifferentiableAt ℝ (kleinGordonDispersion c ω₀) K ∧
      Tendsto (fun k : ℝ ↦ 1 / (kleinGordonDispersion c ω₀ k * k)) atTop (𝓝 0) := by
  refine ⟨kleinGordonDispersion_even c ω₀, ?_, ?_,
    (hasDerivAt_kleinGordonDispersion hω₀ c K).differentiableAt, ?_⟩
  · have hfn : kleinGordonDispersion c ω₀ = fun k : ℝ ↦ √(c ^ 2 * k ^ 2 + ω₀ ^ 2) :=
      funext (kleinGordonDispersion_def c ω₀)
    rw [hfn]; fun_prop
  · intro k
    rw [kleinGordonDispersion_def]
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  · have hω0_top : Tendsto (fun k : ℝ ↦ ω₀ * k) atTop atTop :=
      tendsto_id.const_mul_atTop hω₀
    have hprod_top : Tendsto (fun k : ℝ ↦ kleinGordonDispersion c ω₀ k * k) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hω0_top
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with k (hk : 0 ≤ k)
      have hge : ω₀ ≤ kleinGordonDispersion c ω₀ k := by
        rw [kleinGordonDispersion_def]
        calc ω₀ = √(ω₀ ^ 2) := (Real.sqrt_sq hω₀.le).symm
          _ ≤ √(c ^ 2 * k ^ 2 + ω₀ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c * k)])
      exact mul_le_mul_of_nonneg_right hge hk
    exact (tendsto_inv_atTop_zero.comp hprod_top).congr fun _ ↦ (one_div _).symm

/-- Concrete instantiation of `generalWave_eq_even_shift` on `kleinGordonDispersion c ω₀` (`0 < ω₀`,
`0 < K`, `0 ≤ t`). -/
theorem generalWave_kleinGordon_eq_even_shift {ω₀ K : ℝ} (hω₀ : 0 < ω₀) (hK : 0 < K)
    (c A Ω x : ℝ) {t IPlus IMinus : ℝ} (ht : 0 ≤ t)
    (hPlus : MeasureTheory.HasImproperTailIntegral
      (fun k : ℝ ↦ 1 / k * (1 / kleinGordonDispersion c ω₀ (k + K)) *
        (Real.cos (kleinGordonDispersion c ω₀ (k + K) * t - (k + K) * x) -
          Real.cos (kleinGordonDispersion c ω₀ (k + K) * t + (k + K) * x))) 0 IPlus)
    (hMinus : MeasureTheory.HasImproperTailIntegral
      (fun k : ℝ ↦ 1 / k * (1 / kleinGordonDispersion c ω₀ (k - K)) *
        (Real.cos (kleinGordonDispersion c ω₀ (k - K) * t - (k - K) * x) -
          Real.cos (kleinGordonDispersion c ω₀ (k - K) * t + (k - K) * x))) 0 IMinus) :
    generalWave (kleinGordonDispersion c ω₀) A Ω K x t =
      A / 2 * Real.sin (Ω * t - K * x) + A / 2 * Real.sin (Ω * t + K * x) -
        A * Ω / (2 * π) * (IPlus + IMinus) := by
  obtain ⟨heven, hcont, hne, hdiff, hdecay⟩ :=
    kleinGordonDispersion_even_shift_regularity hω₀ c K
  exact generalWave_eq_even_shift heven hcont hne hK hdiff hdecay ht hPlus hMinus

/-- Quadratic-Taylor oscillatory Fourier-sine integrand appearing in Appendix C. -/
def appendixCTaylorIntegrand (Ω K vg γ x t k : ℝ) : ℝ :=
  (1 / k) *
    (-Real.sin (γ * k ^ 2 * t) * Real.sin ((vg * t - x) * k) * Real.cos (Ω * t - K * x) -
      Real.cos (γ * k ^ 2 * t) * Real.sin ((vg * t - x) * k) * Real.sin (Ω * t - K * x) +
      Real.sin (γ * k ^ 2 * t) * Real.sin ((vg * t + x) * k) * Real.cos (Ω * t + K * x) +
      Real.cos (γ * k ^ 2 * t) * Real.sin ((vg * t + x) * k) * Real.sin (Ω * t + K * x))

/-- Defining formula for `appendixCTaylorIntegrand`. -/
theorem appendixCTaylorIntegrand_def (Ω K vg γ x t k : ℝ) :
    appendixCTaylorIntegrand Ω K vg γ x t k =
      (1 / k) *
        (-Real.sin (γ * k ^ 2 * t) * Real.sin ((vg * t - x) * k) * Real.cos (Ω * t - K * x) -
          Real.cos (γ * k ^ 2 * t) * Real.sin ((vg * t - x) * k) * Real.sin (Ω * t - K * x) +
          Real.sin (γ * k ^ 2 * t) * Real.sin ((vg * t + x) * k) * Real.cos (Ω * t + K * x) +
          Real.cos (γ * k ^ 2 * t) * Real.sin ((vg * t + x) * k) * Real.sin (Ω * t + K * x)) := by
  rfl

private lemma hasImproperTailIntegral_sin_chirp {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t) (β : ℝ) :
    MeasureTheory.HasImproperTailIntegral
      (fun k : ℝ ↦ Real.sin (γ * k ^ 2 * t) * Real.sin (β * k) / k) 0
      (π / 2 * Real.sign γ *
        (Real.fresnelC (β / √(2 * π * |γ| * t)) - Real.fresnelS (β / √(2 * π * |γ| * t)))) := by
  rw [MeasureTheory.hasImproperTailIntegral_def]
  refine ⟨fun R _ ↦ ?_, ?_⟩
  · have hcont : Continuous (fun k : ℝ ↦ β * Real.sin (γ * k ^ 2 * t) * Real.sinc (β * k)) := by
      fun_prop
    refine (hcont.intervalIntegrable 0 R).congr fun k _ ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rcases eq_or_ne β 0 with rfl | hβ
      · simp
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hβ hk)]; field_simp [hβ, hk]
  · have hlim := Real.tendsto_intervalIntegral_sin_sq_mul_sin_div_atTop (γ * t) β
    have hsign : Real.sign (γ * t) = Real.sign γ := by
      rcases lt_or_gt_of_ne hγ with hneg | hpos
      · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hneg ht), Real.sign_of_neg hneg]
      · rw [Real.sign_of_pos (mul_pos hpos ht), Real.sign_of_pos hpos]
    have habs : 2 * π * |γ * t| = 2 * π * |γ| * t := by
      rw [abs_mul, abs_of_pos ht]; ring
    rw [hsign, habs] at hlim
    refine hlim.congr fun R ↦ intervalIntegral.integral_congr fun k _ ↦ ?_
    congr 3; ring

private lemma hasImproperTailIntegral_cos_chirp {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t) (β : ℝ) :
    MeasureTheory.HasImproperTailIntegral
      (fun k : ℝ ↦ Real.cos (γ * k ^ 2 * t) * Real.sin (β * k) / k) 0
      (π / 2 *
        (Real.fresnelC (β / √(2 * π * |γ| * t)) + Real.fresnelS (β / √(2 * π * |γ| * t)))) := by
  rw [MeasureTheory.hasImproperTailIntegral_def]
  refine ⟨fun R _ ↦ ?_, ?_⟩
  · have hcont : Continuous (fun k : ℝ ↦ β * Real.cos (γ * k ^ 2 * t) * Real.sinc (β * k)) := by
      fun_prop
    refine (hcont.intervalIntegrable 0 R).congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with k hk
    have hk0 : k ≠ 0 := by simpa using hk
    rcases eq_or_ne β 0 with rfl | hβ
    · simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hβ hk0)]; field_simp [hβ, hk0]
  · have hlim := Real.tendsto_intervalIntegral_cos_sq_mul_sin_div_atTop (mul_ne_zero hγ ht.ne') β
    have habs : 2 * π * |γ * t| = 2 * π * |γ| * t := by
      rw [abs_mul, abs_of_pos ht]; ring
    rw [habs] at hlim
    refine hlim.congr fun R ↦ intervalIntegral.integral_congr fun k _ ↦ ?_
    congr 3; ring

/-- **Appendix C quadratic-Taylor improper integral evaluation**: for `γ ≠ 0`, `0 < t`, and all
`Ω K vg x : ℝ`, the improper tail integral of `appendixCTaylorIntegrand Ω K vg γ x t` on `[0, ∞)`
converges to the closed-form Euler--Fresnel combination. -/
theorem hasImproperTailIntegral_appendixC_taylor {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t)
    (Ω K vg x : ℝ) :
    MeasureTheory.HasImproperTailIntegral (appendixCTaylorIntegrand Ω K vg γ x t) 0
      (let s := √(2 * π * |γ| * t)
       let zMinus := (vg * t - x) / s
       let zPlus := (vg * t + x) / s
       π / 2 *
         (-Real.sign γ * (Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.cos (Ω * t - K * x) -
           (Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) +
           Real.sign γ * (Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.cos (Ω * t + K * x) +
           (Real.fresnelC zPlus + Real.fresnelS zPlus) * Real.sin (Ω * t + K * x))) := by
  have h1 := (hasImproperTailIntegral_sin_chirp hγ ht (vg * t - x)).const_mul
    (-Real.cos (Ω * t - K * x))
  have h2 := (hasImproperTailIntegral_cos_chirp hγ ht (vg * t - x)).const_mul
    (-Real.sin (Ω * t - K * x))
  have h3 := (hasImproperTailIntegral_sin_chirp hγ ht (vg * t + x)).const_mul
    (Real.cos (Ω * t + K * x))
  have h4 := (hasImproperTailIntegral_cos_chirp hγ ht (vg * t + x)).const_mul
    (Real.sin (Ω * t + K * x))
  let s := √(2 * π * |γ| * t)
  let zMinus := (vg * t - x) / s
  let zPlus := (vg * t + x) / s
  have hcomb : MeasureTheory.HasImproperTailIntegral (appendixCTaylorIntegrand Ω K vg γ x t) 0
      (-Real.cos (Ω * t - K * x) *
          (π / 2 * Real.sign γ * (Real.fresnelC zMinus - Real.fresnelS zMinus)) +
        -Real.sin (Ω * t - K * x) * (π / 2 * (Real.fresnelC zMinus + Real.fresnelS zMinus)) +
        Real.cos (Ω * t + K * x) *
          (π / 2 * Real.sign γ * (Real.fresnelC zPlus - Real.fresnelS zPlus)) +
        Real.sin (Ω * t + K * x) * (π / 2 * (Real.fresnelC zPlus + Real.fresnelS zPlus))) :=
    (((h1.add h2).add h3).add h4).congr fun k _ ↦ by rw [appendixCTaylorIntegrand_def]; ring
  convert hcomb using 1
  dsimp only [s, zMinus, zPlus]; ring

/-- Value form of `hasImproperTailIntegral_appendixC_taylor` for `improperTailIntegral`. -/
theorem improperTailIntegral_appendixC_taylor {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t)
    (Ω K vg x : ℝ) :
    MeasureTheory.improperTailIntegral (appendixCTaylorIntegrand Ω K vg γ x t) 0 =
      let s := √(2 * π * |γ| * t)
      let zMinus := (vg * t - x) / s
      let zPlus := (vg * t + x) / s
      π / 2 *
        (-Real.sign γ * (Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.cos (Ω * t - K * x) -
          (Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) +
          Real.sign γ * (Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.cos (Ω * t + K * x) +
          (Real.fresnelC zPlus + Real.fresnelS zPlus) * Real.sin (Ω * t + K * x)) :=
  (hasImproperTailIntegral_appendixC_taylor hγ ht Ω K vg x).improperTailIntegral_eq

/-- Recovery of `approxWave` from `appendixCTaylorIntegrand` under the corrected minus prefactor
`- A / π` for `γ ≠ 0` and `0 < t`. -/
theorem approxWave_eq_sub_appendixC_taylor {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t)
    (A Ω K vg x : ℝ) :
    approxWave A Ω K vg γ x t =
      A / 2 * Real.sin (Ω * t - K * x) + A / 2 * Real.sin (Ω * t + K * x) -
        A / π * MeasureTheory.improperTailIntegral (appendixCTaylorIntegrand Ω K vg γ x t) 0 := by
  rw [approxWave_of_pos ht, improperTailIntegral_appendixC_taylor hγ ht Ω K vg x]
  dsimp only; field_simp [Real.pi_ne_zero]; ring

/-- **Appendix C literal-sign negation identity**: adding `+ A / π` times the literal Appendix C
integral to `A / 2 * sin (Ω * t - K * x) + A / 2 * sin (Ω * t + K * x)` produces negated signs on
all four Fresnel terms relative to `approxWave` (`A * (sin(Ω t - K x) + sin(Ω t + K x)) - u`). -/
theorem appendixC_literal_sign_negation {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t)
    (A Ω K vg x : ℝ) :
    A / 2 * Real.sin (Ω * t - K * x) + A / 2 * Real.sin (Ω * t + K * x) +
      A / π * MeasureTheory.improperTailIntegral (appendixCTaylorIntegrand Ω K vg γ x t) 0 =
      A * (Real.sin (Ω * t - K * x) + Real.sin (Ω * t + K * x)) - approxWave A Ω K vg γ x t := by
  rw [approxWave_eq_sub_appendixC_taylor hγ ht A Ω K vg x]; ring

/-- **Appendix C sign discrepancy at the boundary and ahead of the wavefront**: at the boundary
`(A, Ω, K, vg, γ, x, t) = (1, 1, 1, 2, 1, 0, 1)` the two shifted Fresnel terms cancel so the
literal `+ A / π` expression reduces to `(1 : ℝ) * Real.sin (1 * 1)`, whereas ahead of the
nondispersive wavefront at `(A, c, Ω, K, x, t) = (1, 1, 1, 1, 2, 1)` (`x = 2 > c * t = 1`) it
converges as `γ → 0` (`γ ≠ 0`) to `Real.sin 3 - Real.sin 1 ≠ 0` rather than
`nondispersiveWave 1 1 1 1 2 1 = 0`. -/
theorem appendixC_sign_discrepancy_at_boundary :
    (1 : ℝ) / 2 * Real.sin (1 * 1 - 1 * 0) + (1 : ℝ) / 2 * Real.sin (1 * 1 + 1 * 0) +
        (1 : ℝ) / π * MeasureTheory.improperTailIntegral (appendixCTaylorIntegrand 1 1 2 1 0 1) 0 =
      (1 : ℝ) * Real.sin (1 * 1) ∧
      Tendsto (fun γ : ℝ ↦ (1 : ℝ) / 2 * Real.sin (1 * 1 - 1 * 2) +
          (1 : ℝ) / 2 * Real.sin (1 * 1 + 1 * 2) +
          (1 : ℝ) / π * MeasureTheory.improperTailIntegral (appendixCTaylorIntegrand 1 1 1 γ 2 1) 0)
        (𝓝[≠] 0) (𝓝 (Real.sin 3 - Real.sin 1)) ∧
      Real.sin 3 - Real.sin 1 ≠ nondispersiveWave 1 1 1 1 2 1 := by
  have hΩ1 : (1 : ℝ) = 1 * 1 := by norm_num
  have hsin_eq : (1 : ℝ) * (Real.sin (1 * 1 - 1 * 2) + Real.sin (1 * 1 + 1 * 2)) =
      Real.sin 3 - Real.sin 1 := by
    have hneg : Real.sin (1 * 1 - 1 * 2) = -Real.sin 1 := by
      rw [show (1 : ℝ) * 1 - 1 * 2 = -1 by norm_num, Real.sin_neg]
    rw [hneg, show (1 : ℝ) * 1 + 1 * 2 = 3 by norm_num]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [appendixC_literal_sign_negation one_ne_zero zero_lt_one,
      approxWave_zero_left 1 1 1 2 1 zero_le_one]
    simp only [mul_zero, sub_zero, add_zero, mul_one]; ring
  · have hlim := (tendsto_approxWave_gamma_zero (c := 1) (Ω := 1) (K := 1) (x := 2) (t := 1)
      zero_lt_one hΩ1 (by norm_num) zero_lt_one 1).const_sub
      ((1 : ℝ) * (Real.sin (1 * 1 - 1 * 2) + Real.sin (1 * 1 + 1 * 2)))
    rw [nondispersiveWave_eq_ite 1 1 hΩ1 2 zero_le_one,
      ite_eq_right (not_le.mpr (by norm_num : 1 * (1 : ℝ) < 2)), sub_zero, hsin_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : γ ≠ 0)
    rw [← hsin_eq]; exact (appendixC_literal_sign_negation hγ zero_lt_one 1 1 1 1 2).symm
  · rw [nondispersiveWave_eq_ite 1 1 hΩ1 2 zero_le_one,
      ite_eq_right (not_le.mpr (by norm_num : 1 * (1 : ℝ) < 2))]
    have hprod : Real.sin 3 - Real.sin 1 = 2 * Real.sin 1 * Real.cos 2 := by
      rw [Real.sin_sub_sin]; norm_num
    rw [hprod]
    have hsin1 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
    have hcos2 : Real.cos 2 < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_lt_four])
        (by linarith [Real.pi_gt_three])
    nlinarith

end Papers.arxiv_2405_00271

end

end
