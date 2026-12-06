module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ergun Akleman, Somyung (David) Oh,
   Youyou Wang, Bekir Tevfik Akgun, Jianer Chen, "Projective Holder-Minkowski Colors:
   A Generalized Set of Commutative & Associative Operations with Inverse Elements for
   Representing and Manipulating Colors", arXiv:2402.10934, https://arxiv.org/abs/2402.10934.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2402_10934.ProjectiveSpace

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity

/-!
# Hölder–Minkowski Operations, Classical Limits, Averaging, Associativity, and Scale Invariance

Formalizes Sections 8 and 9.1–9.6 of Akleman et al. (`arXiv:2402.10934`), defining the binary
Hölder–Minkowski operators `hpReal` and `hpComplex` on `HMColor`, multi-channel periodic wave
representations, periodic-factor cancellation, classical limits (`p = 1`, `p = -1`, `p → 0`,
`p → ±∞`), strong/weak averaging, commutativity, associativity, and scale invariance.

## Main declarations

- `Papers.arxiv_2402_10934.hpReal`, `Papers.arxiv_2402_10934.hpComplex`: real and complex
  binary Hölder–Minkowski operators `H_p(v₀, v₁)`.
- `Papers.arxiv_2402_10934.ColorWaveSignal`: finite-frequency Fourier color signal
  `∑ k, c k * exp (i * ω k * t)`.
- `Papers.arxiv_2402_10934.hpComplex_exp_factor_one`,
  `Papers.arxiv_2402_10934.proj_hpComplex_exp_factor_one`,
  `Papers.arxiv_2402_10934.hpComplex_exp_factor_of_arg`,
  `Papers.arxiv_2402_10934.proj_hpComplex_exp_factor_of_arg`,
  `Papers.arxiv_2402_10934.hpComplex_exp_factor_sector`,
  `Papers.arxiv_2402_10934.proj_hpComplex_exp_factor_sector`,
  `Papers.arxiv_2402_10934.hpComplex_exp_factor_pos`,
  `Papers.arxiv_2402_10934.proj_hpComplex_exp_factor_pos`: cancellation of `exp (i * ω * t)`.
- `Papers.arxiv_2402_10934.proj_hpReal_one`, `Papers.arxiv_2402_10934.proj_hpReal_neg_one`,
  `Papers.arxiv_2402_10934.tendsto_rpow_weighted_sum_zero`,
  `Papers.arxiv_2402_10934.tendsto_proj_hpReal_zero`,
  `Papers.arxiv_2402_10934.tendsto_proj_hpReal_atTop`,
  `Papers.arxiv_2402_10934.tendsto_proj_hpReal_atBot`: classical means and limit regimes.
- `Papers.arxiv_2402_10934.IsStrongAveraging`,
  `Papers.arxiv_2402_10934.IsWeakAveraging`,
  `Papers.arxiv_2402_10934.proj_hpReal_one_isStrongAveraging`,
  `Papers.arxiv_2402_10934.proj_hpComplex_one_strongAveraging`,
  `Papers.arxiv_2402_10934.proj_hpReal_isWeakAveraging`,
  `Papers.arxiv_2402_10934.proj_hpComplex_one_weakAveraging`,
  `Papers.arxiv_2402_10934.proj_hpComplex_weakAveraging_of_arg`: averaging properties.
- `Papers.arxiv_2402_10934.hpReal_comm`, `Papers.arxiv_2402_10934.hpComplex_comm`,
  `Papers.arxiv_2402_10934.hpReal_assoc_pos`, `Papers.arxiv_2402_10934.hpReal_assoc_nonneg`,
  `Papers.arxiv_2402_10934.hpComplex_assoc_of_one_le`,
  `Papers.arxiv_2402_10934.hpComplex_assoc_of_one_le_abs`: commutativity and associativity.
- `Papers.arxiv_2402_10934.proj_hpReal_scale_invariant`,
  `Papers.arxiv_2402_10934.hpComplex_posReal_smul`,
  `Papers.arxiv_2402_10934.proj_hpComplex_posReal_scale_invariant`: scale invariance.

## Source correspondence

- Section 8 & Section 9.1 (`subsec_RPFT`): `ColorWaveSignal`, `hpComplex_exp_factor_one`,
  `proj_hpComplex_exp_factor_one`, `hpComplex_exp_factor_of_arg`,
  `proj_hpComplex_exp_factor_of_arg`, `hpComplex_exp_factor_sector`,
  `proj_hpComplex_exp_factor_sector`, `hpComplex_exp_factor_pos`,
  `proj_hpComplex_exp_factor_pos`.
- Section 9.3 (`Realizing Classical Operations` & Theorem 9.1 `themMink0`): `proj_hpReal_one`,
  `proj_hpReal_neg_one`, `tendsto_rpow_weighted_sum_zero`, `tendsto_proj_hpReal_zero`,
  `tendsto_proj_hpReal_atTop`, `tendsto_proj_hpReal_atBot`.
- Sections 9.4–9.6: `IsStrongAveraging`,
  `IsWeakAveraging`, `proj_hpReal_one_isStrongAveraging`, `proj_hpComplex_one_strongAveraging`,
  `proj_hpReal_isWeakAveraging`, `proj_hpComplex_one_weakAveraging`,
  `proj_hpComplex_weakAveraging_of_arg`, `hpReal_assoc_pos`, `hpReal_assoc_nonneg`,
  `hpComplex_assoc_of_one_le_abs`, `proj_hpReal_scale_invariant`, `hpComplex_posReal_smul`,
  `proj_hpComplex_posReal_scale_invariant`.

## Formalization Notes

- Under principal `Complex.cpow`, `hpComplex_exp_factor_of_arg` and
  `hpComplex_exp_factor_sector` hold for complex amplitudes `x₀, x₁ : ℂ` (`p ≠ 0`) on
  branch-safe argument domains (specializing to `hpComplex_exp_factor_pos` for positive reals;
  `subsec_RPFT` fails past the branch cut).
- Section 9.3's first `p → 0` display prints `x₀ * x₁` instead of `√(x₀ * x₁)`, whereas its
  later display matches `tendsto_proj_hpReal_zero`; `tendsto_rpow_weighted_sum_zero` requires the
  normalization `a₀ + a₁ = 1`.
- Theorem 9.2 (`them1`) requires `p ≠ 0` on `ℝ` (with the `p → 0` geometric-mean limit
  satisfying `proj_hpReal_geom_between`), and on `HMColor ℂ` requires `p = 1` or the branch-safe
  sector `-π < p * arg ≤ π` (`proj_hpComplex_weakAveraging_of_arg`), failing on negative rays
  when `p ≠ 1`.
- `hpComplex_assoc_of_one_le_abs` holds unconditionally on `HMColor ℂ` for `1 ≤ |p|` (both
  `p ≥ 1` and `p ≤ -1`), whereas associativity fails under principal `Complex.cpow` for
  `0 < |p| < 1`.
- Theorem 9.4 (`them3`) requires positive real scales (`0 < a`) and positive weights/colors
  on `ℝ` (`proj_hpComplex_posReal_scale_invariant` holds on all of `ℂ` for `0 < a`). See
  `README.md#formalization-notes` for all compiling counterexamples.
-/

public section

namespace Papers.arxiv_2402_10934

open Filter Topology

section Definitions

/-- Real Hölder–Minkowski binary operator `H_p(v₀, v₁)` on homogeneous real pairs, defined via
`Real.rpow` as `((v₀.x^p + v₁.x^p)^(1/p), (v₀.a^p + v₁.a^p)^(1/p))`. -/
@[expose] noncomputable def hpReal (p : ℝ) (v₀ v₁ : HMColor ℝ) : HMColor ℝ :=
  ⟨(v₀.x ^ p + v₁.x ^ p) ^ (1 / p), (v₀.a ^ p + v₁.a ^ p) ^ (1 / p)⟩

/-- Complex Hölder–Minkowski binary operator `H_p(v₀, v₁)` on homogeneous complex pairs, defined
via principal `Complex.cpow`. -/
@[expose] noncomputable def hpComplex (p : ℝ) (v₀ v₁ : HMColor ℂ) : HMColor ℂ :=
  ⟨(v₀.x ^ (p : ℂ) + v₁.x ^ (p : ℂ)) ^ (p : ℂ)⁻¹,
   (v₀.a ^ (p : ℂ) + v₁.a ^ (p : ℂ)) ^ (p : ℂ)⁻¹⟩

@[simp]
theorem hpReal_x (p : ℝ) (v₀ v₁ : HMColor ℝ) :
    (hpReal p v₀ v₁).x = (v₀.x ^ p + v₁.x ^ p) ^ (1 / p) := rfl

@[simp]
theorem hpReal_a (p : ℝ) (v₀ v₁ : HMColor ℝ) :
    (hpReal p v₀ v₁).a = (v₀.a ^ p + v₁.a ^ p) ^ (1 / p) := rfl

@[simp]
theorem hpComplex_x (p : ℝ) (v₀ v₁ : HMColor ℂ) :
    (hpComplex p v₀ v₁).x = (v₀.x ^ (p : ℂ) + v₁.x ^ (p : ℂ)) ^ (p : ℂ)⁻¹ := rfl

@[simp]
theorem hpComplex_a (p : ℝ) (v₀ v₁ : HMColor ℂ) :
    (hpComplex p v₀ v₁).a = (v₀.a ^ (p : ℂ) + v₁.a ^ (p : ℂ)) ^ (p : ℂ)⁻¹ := rfl

/-- Multi-frequency trigonometric color wave signal `F(t) = ∑ k, c k * exp (i * ω k * t)` over
`K` discrete frequency channels. -/
noncomputable def ColorWaveSignal {K : ℕ} (ω : Fin K → ℝ) (c : Fin K → ℂ) (t : ℝ) : ℂ :=
  ∑ k, c k * Complex.exp (Complex.I * ω k * t)

@[simp]
theorem colorWaveSignal_add {K : ℕ} (ω : Fin K → ℝ) (c₁ c₂ : Fin K → ℂ) (t : ℝ) :
    ColorWaveSignal ω (c₁ + c₂) t =
      ColorWaveSignal ω c₁ t + ColorWaveSignal ω c₂ t := by
  simp only [ColorWaveSignal, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp]
theorem colorWaveSignal_smul {K : ℕ} (ω : Fin K → ℝ) (z : ℂ) (c : Fin K → ℂ) (t : ℝ) :
    ColorWaveSignal ω (z • c) t = z * ColorWaveSignal ω c t := by
  simp only [ColorWaveSignal, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

end Definitions

section PeriodicFactor

/-- For `p = 1`, the periodic time factor `exp (i * ω * t)` factors out unconditionally from
`hpComplex 1`. -/
theorem hpComplex_exp_factor_one (x₀ x₁ a₀ a₁ : ℂ) (ω t : ℝ) :
    hpComplex 1
      ⟨x₀ * Complex.exp (Complex.I * ω * t), a₀⟩
      ⟨x₁ * Complex.exp (Complex.I * ω * t), a₁⟩ =
      ⟨(hpComplex 1 ⟨x₀, a₀⟩ ⟨x₁, a₁⟩).x * Complex.exp (Complex.I * ω * t),
       (hpComplex 1 ⟨x₀, a₀⟩ ⟨x₁, a₁⟩).a⟩ := by
  ext <;> simp [add_mul]

/-- Projection form of periodic-factor cancellation for `p = 1` unconditionally on `ℂ`. -/
theorem proj_hpComplex_exp_factor_one (x₀ x₁ a₀ a₁ : ℂ) (ω t : ℝ) :
    (hpComplex 1
      ⟨x₀ * Complex.exp (Complex.I * ω * t), a₀⟩
      ⟨x₁ * Complex.exp (Complex.I * ω * t), a₁⟩).proj =
      (hpComplex 1 ⟨x₀, a₀⟩ ⟨x₁, a₁⟩).proj * Complex.exp (Complex.I * ω * t) := by
  rw [hpComplex_exp_factor_one, HMColor.proj_mk]
  simp only [HMColor.proj_eq_div]
  ring

private lemma cpow_ofReal_mul_exp_I {r q θ : ℝ} (hr : 0 < r)
    (hθ₁ : -Real.pi < θ) (hθ₂ : θ ≤ Real.pi) :
    ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (q : ℂ) =
      (r : ℂ) ^ (q : ℂ) * Complex.exp (Complex.I * ((q * θ : ℝ) : ℂ)) := by
  have hexp_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hprod_ne : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := mul_ne_zero hr_ne hexp_ne
  have hlog_exp : Complex.log (Complex.exp (Complex.I * (θ : ℂ))) = Complex.I * (θ : ℂ) := by
    rw [mul_comm Complex.I]
    refine Complex.log_exp ?_ ?_
    · simpa [Complex.mul_im] using hθ₁
    · simpa [Complex.mul_im] using hθ₂
  rw [Complex.cpow_def_of_ne_zero hprod_ne, Complex.cpow_def_of_ne_zero hr_ne,
    mul_comm (r : ℂ), Complex.log_mul_ofReal r hr _ hexp_ne, Complex.ofReal_log hr.le,
    hlog_exp, add_mul, Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma cpow_mul_exp_I_of_arg {z : ℂ} {q θ : ℝ} (hq : q ≠ 0)
    (hz : z = 0 ∨ (-Real.pi < z.arg + θ ∧ z.arg + θ ≤ Real.pi)) :
    (z * Complex.exp (Complex.I * (θ : ℂ))) ^ (q : ℂ) =
      z ^ (q : ℂ) * Complex.exp (Complex.I * ((q * θ : ℝ) : ℂ)) := by
  rcases eq_or_ne z 0 with rfl | hz_ne
  · have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
    rw [zero_mul, Complex.zero_cpow hq0, zero_mul]
  · rcases hz with rfl | ⟨h1, h2⟩
    · exact absurd rfl hz_ne
    · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      have hpolar : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) := by
        rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
      have hprod : z * Complex.exp (Complex.I * (θ : ℂ)) =
          (‖z‖ : ℂ) * Complex.exp (Complex.I * ((z.arg + θ : ℝ) : ℂ)) := by
        conv_lhs => rw [hpolar]
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hprod, cpow_ofReal_mul_exp_I hr h1 h2]
      conv_rhs => rw [hpolar, cpow_ofReal_mul_exp_I hr (Complex.neg_pi_lt_arg z)
        (Complex.arg_le_pi z)]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring

private lemma cpow_arg_of_abs_lt_pi {z : ℂ} (hz : z ≠ 0) {p : ℝ}
    (habs : |p * z.arg| < Real.pi) :
    z ^ (p : ℂ) ≠ 0 ∧ (z ^ (p : ℂ)).arg = p * z.arg := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpolar : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) := by
    rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
  have hpow : z ^ (p : ℂ) =
      ((‖z‖ ^ p : ℝ) : ℂ) * Complex.exp (((p * z.arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hpolar, cpow_ofReal_mul_exp_I hr (Complex.neg_pi_lt_arg z)
      (Complex.arg_le_pi z)]
    rw [← Complex.ofReal_cpow hr.le, mul_comm Complex.I]
  have hnorm_pos : 0 < ‖z‖ ^ p := Real.rpow_pos_of_pos hr p
  have hne : z ^ (p : ℂ) ≠ 0 := by
    rw [hpow]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hnorm_pos.ne') (Complex.exp_ne_zero _)
  refine ⟨hne, ?_⟩
  rw [hpow, Complex.arg_real_mul _ hnorm_pos, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  have hpos1 : (0 : ℝ) < 1 := zero_lt_one
  simpa using Complex.arg_mul_cos_add_sin_mul_I hpos1
    ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩

private lemma abs_sin_eq_sin_abs {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    |Real.sin θ| = Real.sin |θ| := by
  rcases le_or_gt 0 θ with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
      (le_trans (le_abs_self θ) hθ))]
  · have h1 : 0 ≤ Real.sin (-θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h.le) (by rwa [abs_of_neg h] at hθ)
    have h2 : Real.sin θ ≤ 0 := by linarith [Real.sin_neg θ]
    rw [abs_of_neg h, abs_of_nonpos h2, Real.sin_neg]

private lemma sector_im_le_re {z : ℂ} {M : ℝ} (hM0 : 0 ≤ M) (hM : M < Real.pi / 2)
    (hz : z = 0 ∨ |z.arg| ≤ M) :
    0 ≤ z.re ∧ Real.cos M * |z.im| ≤ Real.sin M * z.re := by
  rcases eq_or_ne z 0 with rfl | hzne
  · simp
  · rcases hz with rfl | harg
    · exact absurd rfl hzne
    · have harg_lt : |z.arg| < Real.pi / 2 := lt_of_le_of_lt harg hM
      have hre_pos : 0 < z.re := by
        simpa [hzne] using Complex.abs_arg_lt_pi_div_two_iff.mp harg_lt
      have hre_eq : z.re = ‖z‖ * Real.cos |z.arg| := by
        rw [Real.cos_abs, Complex.norm_mul_cos_arg]
      have him_eq : |z.im| = ‖z‖ * Real.sin |z.arg| := by
        rw [← Complex.norm_mul_sin_arg, abs_mul, abs_of_nonneg (norm_nonneg z),
          abs_sin_eq_sin_abs (le_trans harg_lt.le (by linarith [Real.pi_pos]))]
      have hdiff_nn : 0 ≤ M - |z.arg| := sub_nonneg.mpr harg
      have hdiff_le : M - |z.arg| ≤ Real.pi := by linarith [abs_nonneg z.arg, Real.pi_pos]
      have hsin_nn : 0 ≤ Real.sin (M - |z.arg|) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hdiff_nn hdiff_le
      have hsub : Real.sin M * z.re - Real.cos M * |z.im| =
          ‖z‖ * Real.sin (M - |z.arg|) := by
        rw [hre_eq, him_eq, Real.sin_sub]
        ring
      exact ⟨hre_pos.le, sub_nonneg.mp (hsub ▸ mul_nonneg (norm_nonneg z) hsin_nn)⟩

private lemma abs_arg_add_le_of_abs_arg_le {z₀ z₁ : ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : M < Real.pi / 2) (hz₀ : z₀ = 0 ∨ |z₀.arg| ≤ M) (hz₁ : z₁ = 0 ∨ |z₁.arg| ≤ M) :
    z₀ + z₁ = 0 ∨ |(z₀ + z₁).arg| ≤ M := by
  by_cases hw : z₀ + z₁ = 0
  · exact Or.inl hw
  · right
    have h0 := sector_im_le_re hM0 hM hz₀
    have h1 := sector_im_le_re hM0 hM hz₁
    have hw_re_pos : 0 < (z₀ + z₁).re := by
      rcases eq_or_ne z₀ 0 with rfl | hz₀_ne
      · have hw1 : z₁ ≠ 0 := by simpa using hw
        rcases hz₁ with rfl | harg₁
        · exact absurd rfl hw1
        · have hre₁ : 0 < z₁.re := by
            simpa [hw1] using Complex.abs_arg_lt_pi_div_two_iff.mp (lt_of_le_of_lt harg₁ hM)
          simpa using hre₁
      · rcases hz₀ with rfl | harg₀
        · exact absurd rfl hz₀_ne
        · have hre₀ : 0 < z₀.re := by
            simpa [hz₀_ne] using Complex.abs_arg_lt_pi_div_two_iff.mp (lt_of_le_of_lt harg₀ hM)
          rw [Complex.add_re]
          linarith [h1.1]
    have hw_arg_lt : |(z₀ + z₁).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos)
    have hcos_pos : 0 < Real.cos M :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hM⟩
    have hineq : Real.cos M * |(z₀ + z₁).im| ≤ Real.sin M * (z₀ + z₁).re := by
      calc Real.cos M * |(z₀ + z₁).im|
          = Real.cos M * |z₀.im + z₁.im| := rfl
        _ ≤ Real.cos M * (|z₀.im| + |z₁.im|) :=
            mul_le_mul_of_nonneg_left (abs_add_le z₀.im z₁.im) hcos_pos.le
        _ = Real.cos M * |z₀.im| + Real.cos M * |z₁.im| := by ring
        _ ≤ Real.sin M * z₀.re + Real.sin M * z₁.re := add_le_add h0.2 h1.2
        _ = Real.sin M * (z₀ + z₁).re := by rw [Complex.add_re]; ring
    have hw_re_eq : (z₀ + z₁).re = ‖z₀ + z₁‖ * Real.cos |(z₀ + z₁).arg| := by
      rw [Real.cos_abs, Complex.norm_mul_cos_arg]
    have hw_im_eq : |(z₀ + z₁).im| = ‖z₀ + z₁‖ * Real.sin |(z₀ + z₁).arg| := by
      rw [← Complex.norm_mul_sin_arg, abs_mul, abs_of_nonneg (norm_nonneg _),
        abs_sin_eq_sin_abs (le_trans hw_arg_lt.le (by linarith [Real.pi_pos]))]
    have hsin_prod : 0 ≤ ‖z₀ + z₁‖ * Real.sin (M - |(z₀ + z₁).arg|) := by
      have hsub : Real.sin M * (z₀ + z₁).re - Real.cos M * |(z₀ + z₁).im| =
          ‖z₀ + z₁‖ * Real.sin (M - |(z₀ + z₁).arg|) := by
        rw [hw_re_eq, hw_im_eq, Real.sin_sub]
        ring
      linarith
    have hnorm_pos : 0 < ‖z₀ + z₁‖ := norm_pos_iff.mpr hw
    have hsin_nn : 0 ≤ Real.sin (M - |(z₀ + z₁).arg|) :=
      nonneg_of_mul_nonneg_right hsin_prod hnorm_pos
    by_contra hlt
    push Not at hlt
    have hneg : Real.sin (M - |(z₀ + z₁).arg|) < 0 := by
      have hpos_sin : 0 < Real.sin (|(z₀ + z₁).arg| - M) :=
        Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith [Real.pi_pos])
      have hneg_eq : Real.sin (M - |(z₀ + z₁).arg|) = -Real.sin (|(z₀ + z₁).arg| - M) := by
        rw [← Real.sin_neg, neg_sub]
      linarith
    linarith

/-- For arbitrary complex amplitudes `x₀, x₁ : ℂ` and `p ≠ 0`, the periodic wave factor
`exp (i * ω * t)` factors out of `hpComplex p` on the exact branch-safe argument domain where
`x₀.arg + ω * t`, `x₁.arg + ω * t`, and `(x₀ ^ p + x₁ ^ p).arg + p * (ω * t)` stay in
`(-π, π]` (or the corresponding term vanishes). -/
theorem hpComplex_exp_factor_of_arg {p : ℝ} (hp : p ≠ 0) (x₀ x₁ a₀ a₁ : ℂ) (ω t : ℝ)
    (hx₀ : x₀ = 0 ∨ (-Real.pi < x₀.arg + ω * t ∧ x₀.arg + ω * t ≤ Real.pi))
    (hx₁ : x₁ = 0 ∨ (-Real.pi < x₁.arg + ω * t ∧ x₁.arg + ω * t ≤ Real.pi))
    (hw : x₀ ^ (p : ℂ) + x₁ ^ (p : ℂ) = 0 ∨
      (-Real.pi < (x₀ ^ (p : ℂ) + x₁ ^ (p : ℂ)).arg + p * (ω * t) ∧
        (x₀ ^ (p : ℂ) + x₁ ^ (p : ℂ)).arg + p * (ω * t) ≤ Real.pi)) :
    hpComplex p
      ⟨x₀ * Complex.exp (Complex.I * ω * t), a₀⟩
      ⟨x₁ * Complex.exp (Complex.I * ω * t), a₁⟩ =
      ⟨(hpComplex p ⟨x₀, a₀⟩ ⟨x₁, a₁⟩).x * Complex.exp (Complex.I * ω * t),
       (hpComplex p ⟨x₀, a₀⟩ ⟨x₁, a₁⟩).a⟩ := by
  ext
  · simp only [hpComplex_x]
    have hexp_eq : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp_eq, cpow_mul_exp_I_of_arg hp hx₀, cpow_mul_exp_I_of_arg hp hx₁, ← add_mul,
      ← Complex.ofReal_inv, cpow_mul_exp_I_of_arg (inv_ne_zero hp) hw]
    congr 2
    push_cast
    field_simp [hp]
  · rfl

/-- Projection form of `hpComplex_exp_factor_of_arg` for complex amplitudes `x₀, x₁ : ℂ` (`p ≠ 0`)
on the exact branch-safe argument domain. -/
theorem proj_hpComplex_exp_factor_of_arg {p : ℝ} (hp : p ≠ 0) (x₀ x₁ a₀ a₁ : ℂ) (ω t : ℝ)
    (hx₀ : x₀ = 0 ∨ (-Real.pi < x₀.arg + ω * t ∧ x₀.arg + ω * t ≤ Real.pi))
    (hx₁ : x₁ = 0 ∨ (-Real.pi < x₁.arg + ω * t ∧ x₁.arg + ω * t ≤ Real.pi))
    (hw : x₀ ^ (p : ℂ) + x₁ ^ (p : ℂ) = 0 ∨
      (-Real.pi < (x₀ ^ (p : ℂ) + x₁ ^ (p : ℂ)).arg + p * (ω * t) ∧
        (x₀ ^ (p : ℂ) + x₁ ^ (p : ℂ)).arg + p * (ω * t) ≤ Real.pi)) :
    (hpComplex p
      ⟨x₀ * Complex.exp (Complex.I * ω * t), a₀⟩
      ⟨x₁ * Complex.exp (Complex.I * ω * t), a₁⟩).proj =
      (hpComplex p ⟨x₀, a₀⟩ ⟨x₁, a₁⟩).proj * Complex.exp (Complex.I * ω * t) := by
  rw [hpComplex_exp_factor_of_arg hp x₀ x₁ a₀ a₁ ω t hx₀ hx₁ hw, HMColor.proj_mk]
  simp only [HMColor.proj_eq_div]
  ring

/-- Sector form of periodic-factor cancellation for complex amplitudes `x₀, x₁ : ℂ` and `p ≠ 0`:
if `x₀.arg + ω * t, x₁.arg + ω * t ∈ (-π, π]` (when nonzero), `|p * xᵢ.arg| < π / 2`, and
`|p * xᵢ.arg| + |p * (ω * t)| < π`, then `exp (i * ω * t)` factors out of `hpComplex p`. -/
theorem hpComplex_exp_factor_sector {p : ℝ} (hp : p ≠ 0) (x₀ x₁ a₀ a₁ : ℂ) {ω t : ℝ}
    (hx₀ : x₀ = 0 ∨ (-Real.pi < x₀.arg + ω * t ∧ x₀.arg + ω * t ≤ Real.pi))
    (hx₁ : x₁ = 0 ∨ (-Real.pi < x₁.arg + ω * t ∧ x₁.arg + ω * t ≤ Real.pi))
    (hpx₀ : |p * x₀.arg| < Real.pi / 2) (hpx₁ : |p * x₁.arg| < Real.pi / 2)
    (hpθ₀ : |p * x₀.arg| + |p * (ω * t)| < Real.pi)
    (hpθ₁ : |p * x₁.arg| + |p * (ω * t)| < Real.pi) :
    hpComplex p
      ⟨x₀ * Complex.exp (Complex.I * ω * t), a₀⟩
      ⟨x₁ * Complex.exp (Complex.I * ω * t), a₁⟩ =
      ⟨(hpComplex p ⟨x₀, a₀⟩ ⟨x₁, a₁⟩).x * Complex.exp (Complex.I * ω * t),
       (hpComplex p ⟨x₀, a₀⟩ ⟨x₁, a₁⟩).a⟩ := by
  let M : ℝ := max |p * x₀.arg| |p * x₁.arg|
  have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have hM_lt : M < Real.pi / 2 := max_lt hpx₀ hpx₁
  have hM_sum : M + |p * (ω * t)| < Real.pi := by
    rcases le_total |p * x₀.arg| |p * x₁.arg| with hle | hle
    · simpa [M, max_eq_right hle] using hpθ₁
    · simpa [M, max_eq_left hle] using hpθ₀
  have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hz₀ : x₀ ^ (p : ℂ) = 0 ∨ |(x₀ ^ (p : ℂ)).arg| ≤ M := by
    rcases eq_or_ne x₀ 0 with rfl | hx₀_ne
    · left; exact Complex.zero_cpow hp0
    · right
      have harg := cpow_arg_of_abs_lt_pi hx₀_ne (lt_of_lt_of_le hpx₀ (by linarith [Real.pi_pos]))
      rw [harg.2]
      exact le_max_left _ _
  have hz₁ : x₁ ^ (p : ℂ) = 0 ∨ |(x₁ ^ (p : ℂ)).arg| ≤ M := by
    rcases eq_or_ne x₁ 0 with rfl | hx₁_ne
    · left; exact Complex.zero_cpow hp0
    · right
      have harg := cpow_arg_of_abs_lt_pi hx₁_ne (lt_of_lt_of_le hpx₁ (by linarith [Real.pi_pos]))
      rw [harg.2]
      exact le_max_right _ _
  have hw : x₀ ^ (p : ℂ) + x₁ ^ (p : ℂ) = 0 ∨
      (-Real.pi < (x₀ ^ (p : ℂ) + x₁ ^ (p : ℂ)).arg + p * (ω * t) ∧
        (x₀ ^ (p : ℂ) + x₁ ^ (p : ℂ)).arg + p * (ω * t) ≤ Real.pi) := by
    rcases abs_arg_add_le_of_abs_arg_le hM0 hM_lt hz₀ hz₁ with hzero | hle
    · exact Or.inl hzero
    · right
      have habs : |(x₀ ^ (p : ℂ) + x₁ ^ (p : ℂ)).arg + p * (ω * t)| < Real.pi :=
        lt_of_le_of_lt (abs_add_le _ _) (lt_of_le_of_lt (add_le_add hle le_rfl) hM_sum)
      exact ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩
  exact hpComplex_exp_factor_of_arg hp x₀ x₁ a₀ a₁ ω t hx₀ hx₁ hw

/-- Projection form of `hpComplex_exp_factor_sector` for complex amplitudes `x₀, x₁ : ℂ`
(`p ≠ 0`). -/
theorem proj_hpComplex_exp_factor_sector {p : ℝ} (hp : p ≠ 0) (x₀ x₁ a₀ a₁ : ℂ) {ω t : ℝ}
    (hx₀ : x₀ = 0 ∨ (-Real.pi < x₀.arg + ω * t ∧ x₀.arg + ω * t ≤ Real.pi))
    (hx₁ : x₁ = 0 ∨ (-Real.pi < x₁.arg + ω * t ∧ x₁.arg + ω * t ≤ Real.pi))
    (hpx₀ : |p * x₀.arg| < Real.pi / 2) (hpx₁ : |p * x₁.arg| < Real.pi / 2)
    (hpθ₀ : |p * x₀.arg| + |p * (ω * t)| < Real.pi)
    (hpθ₁ : |p * x₁.arg| + |p * (ω * t)| < Real.pi) :
    (hpComplex p
      ⟨x₀ * Complex.exp (Complex.I * ω * t), a₀⟩
      ⟨x₁ * Complex.exp (Complex.I * ω * t), a₁⟩).proj =
      (hpComplex p ⟨x₀, a₀⟩ ⟨x₁, a₁⟩).proj * Complex.exp (Complex.I * ω * t) := by
  rw [hpComplex_exp_factor_sector hp x₀ x₁ a₀ a₁ hx₀ hx₁ hpx₀ hpx₁ hpθ₀ hpθ₁, HMColor.proj_mk]
  simp only [HMColor.proj_eq_div]
  ring

/-- For positive real amplitudes `x₀, x₁ > 0` and nonzero real exponent `p ≠ 0`, when the phase
angle `ω * t` satisfies `|ω * t| < min π (π / |p|)`, the periodic wave factor `exp (i * ω * t)`
factors out of `hpComplex p` without branch-cut ambiguity. -/
theorem hpComplex_exp_factor_pos {p : ℝ} (hp : p ≠ 0) {x₀ x₁ : ℝ} (hx₀ : 0 < x₀) (hx₁ : 0 < x₁)
    (a₀ a₁ : ℂ) {ω t : ℝ} (hθ : |ω * t| < min Real.pi (Real.pi / |p|)) :
    hpComplex p
      ⟨(x₀ : ℂ) * Complex.exp (Complex.I * ω * t), a₀⟩
      ⟨(x₁ : ℂ) * Complex.exp (Complex.I * ω * t), a₁⟩ =
      ⟨(hpComplex p ⟨(x₀ : ℂ), a₀⟩ ⟨(x₁ : ℂ), a₁⟩).x * Complex.exp (Complex.I * ω * t),
       (hpComplex p ⟨(x₀ : ℂ), a₀⟩ ⟨(x₁ : ℂ), a₁⟩).a⟩ := by
  have hθ_pi : |ω * t| < Real.pi := lt_of_lt_of_le hθ (min_le_left _ _)
  have hθ_div : |ω * t| < Real.pi / |p| := lt_of_lt_of_le hθ (min_le_right _ _)
  have hpθ : |p * (ω * t)| < Real.pi := by
    rw [abs_mul]
    exact (lt_div_iff₀' (abs_pos.mpr hp)).mp hθ_div
  have harg₀ : (x₀ : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hx₀.le
  have harg₁ : (x₁ : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hx₁.le
  refine hpComplex_exp_factor_sector hp (x₀ : ℂ) (x₁ : ℂ) a₀ a₁
    (Or.inr ⟨by simpa [harg₀] using (abs_lt.mp hθ_pi).1,
      by simpa [harg₀] using (abs_lt.mp hθ_pi).2.le⟩)
    (Or.inr ⟨by simpa [harg₁] using (abs_lt.mp hθ_pi).1,
      by simpa [harg₁] using (abs_lt.mp hθ_pi).2.le⟩)
    (by simpa [harg₀] using Real.pi_div_two_pos)
    (by simpa [harg₁] using Real.pi_div_two_pos)
    (by simpa [harg₀] using hpθ)
    (by simpa [harg₁] using hpθ)

/-- Projection form of periodic-factor cancellation for `p ≠ 0`, positive real amplitudes
`x₀, x₁ > 0`, and `|ω * t| < min π (π / |p|)`. -/
theorem proj_hpComplex_exp_factor_pos {p : ℝ} (hp : p ≠ 0) {x₀ x₁ : ℝ} (hx₀ : 0 < x₀)
    (hx₁ : 0 < x₁) (a₀ a₁ : ℂ) {ω t : ℝ} (hθ : |ω * t| < min Real.pi (Real.pi / |p|)) :
    (hpComplex p
      ⟨(x₀ : ℂ) * Complex.exp (Complex.I * ω * t), a₀⟩
      ⟨(x₁ : ℂ) * Complex.exp (Complex.I * ω * t), a₁⟩).proj =
      (hpComplex p ⟨(x₀ : ℂ), a₀⟩ ⟨(x₁ : ℂ), a₁⟩).proj *
        Complex.exp (Complex.I * ω * t) := by
  rw [hpComplex_exp_factor_pos hp hx₀ hx₁ a₀ a₁ hθ, HMColor.proj_mk]
  simp only [HMColor.proj_eq_div]
  ring

end PeriodicFactor

section ClassicalOperations

/-- At `p = 1`, `hpReal 1` coincides with homogeneous addition. -/
theorem hpReal_one (v₀ v₁ : HMColor ℝ) :
    hpReal 1 v₀ v₁ = v₀ + v₁ := by
  ext <;> simp [hpReal, Real.rpow_one]

/-- At `p = 1`, `hpComplex 1` coincides with homogeneous addition on all of `HMColor ℂ`. -/
theorem hpComplex_one (v₀ v₁ : HMColor ℂ) :
    hpComplex 1 v₀ v₁ = v₀ + v₁ := by
  ext <;> simp

/-- Projection of `hpReal 1` on weighted points `(a₀ * x₀, a₀)` and `(a₁ * x₁, a₁)` gives
the classical weighted arithmetic average (agreeing with `0` on both sides by real division
convention when `a₀ + a₁ = 0`). -/
theorem proj_hpReal_one (a₀ a₁ x₀ x₁ : ℝ) :
    (hpReal 1 ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj = (a₀ * x₀ + a₁ * x₁) / (a₀ + a₁) := by
  rw [hpReal_one]
  rfl

/-- At `p = -1`, projection of `hpReal (-1)` on positive weighted points gives the weighted
harmonic mean `(a₀ + a₁) * x₀ * x₁ / (a₀ * x₀ + a₁ * x₁)`. -/
theorem proj_hpReal_neg_one {a₀ a₁ x₀ x₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) :
    (hpReal (-1) ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj =
      (a₀ + a₁) * x₀ * x₁ / (a₀ * x₀ + a₁ * x₁) := by
  have h1 : 1 / (-1 : ℝ) = -1 := by norm_num
  have hden1 : a₀ * x₀ ≠ 0 := (mul_pos ha₀ hx₀).ne'
  have hden2 : a₁ * x₁ ≠ 0 := (mul_pos ha₁ hx₁).ne'
  have hsum : a₀ * x₀ + a₁ * x₁ ≠ 0 := by positivity
  rw [HMColor.proj_mk, hpReal_x, hpReal_a, h1, Real.rpow_neg_one, Real.rpow_neg_one,
    Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one]
  field_simp [ha₀.ne', ha₁.ne', hx₀.ne', hx₁.ne', hden1, hden2, hsum]
  ring

/-- Repaired limit at `p = 0` for weighted `L_p` powers: when `a₀ + a₁ = 1` with
`a₀, a₁, x₀, x₁ > 0`, `(a₀ * x₀^p + a₁ * x₁^p)^(1/p)` converges to the weighted geometric
mean `x₀^a₀ * x₁^a₁` as `p → 0` (`p ≠ 0`). -/
theorem tendsto_rpow_weighted_sum_zero {a₀ a₁ x₀ x₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hsum : a₀ + a₁ = 1) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) :
    Tendsto (fun p : ℝ ↦ (a₀ * x₀ ^ p + a₁ * x₁ ^ p) ^ (1 / p)) (𝓝[≠] 0)
      (𝓝 (x₀ ^ a₀ * x₁ ^ a₁)) := by
  let f : ℝ → ℝ := fun p ↦ Real.log (a₀ * x₀ ^ p + a₁ * x₁ ^ p)
  have hf0 : f 0 = 0 := by simp [f, hsum]
  have hdf : HasDerivAt f (a₀ * Real.log x₀ + a₁ * Real.log x₁) 0 := by
    have hd0 : HasDerivAt (fun p : ℝ ↦ a₀ * x₀ ^ p)
        (a₀ * (Real.log x₀ * 1 * x₀ ^ (0 : ℝ))) 0 :=
      (hasDerivAt_id (0 : ℝ) |>.const_rpow hx₀).const_mul a₀
    have hd1 : HasDerivAt (fun p : ℝ ↦ a₁ * x₁ ^ p)
        (a₁ * (Real.log x₁ * 1 * x₁ ^ (0 : ℝ))) 0 :=
      (hasDerivAt_id (0 : ℝ) |>.const_rpow hx₁).const_mul a₁
    have hpos : a₀ * x₀ ^ (0 : ℝ) + a₁ * x₁ ^ (0 : ℝ) ≠ 0 := by simp [hsum]
    have hlog := (hd0.add hd1).log hpos
    convert hlog using 1
    simp [hsum]
  have hslope : Tendsto (fun p : ℝ ↦ f p / p) (𝓝[≠] 0)
      (𝓝 (a₀ * Real.log x₀ + a₁ * Real.log x₁)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hdf
    refine hs.congr' (Eventually.of_forall fun p ↦ ?_)
    simp [slope, hf0, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  have hexp : Tendsto (fun p : ℝ ↦ Real.exp (f p / p)) (𝓝[≠] 0)
      (𝓝 (Real.exp (a₀ * Real.log x₀ + a₁ * Real.log x₁))) :=
    (Real.continuous_exp.tendsto _).comp hslope
  have hlim_eq : Real.exp (a₀ * Real.log x₀ + a₁ * Real.log x₁) = x₀ ^ a₀ * x₁ ^ a₁ := by
    rw [Real.exp_add, Real.rpow_def_of_pos hx₀, Real.rpow_def_of_pos hx₁]
    ring_nf
  rw [hlim_eq] at hexp
  refine hexp.congr' (eventually_nhdsWithin_of_forall fun p _ ↦ ?_)
  have hbase_pos : 0 < a₀ * x₀ ^ p + a₁ * x₁ ^ p := by positivity
  dsimp only
  rw [Real.rpow_def_of_pos hbase_pos, one_div, div_eq_inv_mul, mul_comm p⁻¹]

/-- Projective `p → 0` limit of `C(H_p)`: for any positive weights `a₀, a₁ > 0` and positive
values `x₀, x₁ > 0`, `C(H_p((a₀ x₀, a₀), (a₁ x₁, a₁)))` converges to the unweighted geometric
mean `√(x₀ * x₁)` as `p → 0` (`p ≠ 0`). -/
theorem tendsto_proj_hpReal_zero {a₀ a₁ x₀ x₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) :
    Tendsto (fun p : ℝ ↦ (hpReal p ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj) (𝓝[≠] 0)
      (𝓝 (Real.sqrt (x₀ * x₁))) := by
  have hnum := tendsto_rpow_weighted_sum_zero (a₀ := 1 / 2) (a₁ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (mul_pos ha₀ hx₀) (mul_pos ha₁ hx₁)
  have hden := tendsto_rpow_weighted_sum_zero (a₀ := 1 / 2) (a₁ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) ha₀ ha₁
  have hden_ne : a₀ ^ (1 / 2 : ℝ) * a₁ ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have hdiv := hnum.div hden hden_ne
  have hlim_eq : ((a₀ * x₀) ^ (1 / 2 : ℝ) * (a₁ * x₁) ^ (1 / 2 : ℝ)) /
      (a₀ ^ (1 / 2 : ℝ) * a₁ ^ (1 / 2 : ℝ)) = Real.sqrt (x₀ * x₁) := by
    rw [Real.mul_rpow ha₀.le hx₀.le, Real.mul_rpow ha₁.le hx₁.le,
      Real.sqrt_eq_rpow, Real.mul_rpow hx₀.le hx₁.le]
    have ha0_ne : a₀ ^ (1 / 2 : ℝ) ≠ 0 := by positivity
    have ha1_ne : a₁ ^ (1 / 2 : ℝ) ≠ 0 := by positivity
    field_simp [ha0_ne, ha1_ne]
  rw [hlim_eq] at hdiv
  refine hdiv.congr' (eventually_nhdsWithin_of_forall fun p _ ↦ ?_)
  have hn_pos : 0 < (a₀ * x₀) ^ p + (a₁ * x₁) ^ p := by positivity
  have hd_pos : 0 < a₀ ^ p + a₁ ^ p := by positivity
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf_pos : (1 / 2 : ℝ) ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  dsimp only [Pi.div_apply]
  rw [HMColor.proj_mk, hpReal_x, hpReal_a, ← mul_add, ← mul_add,
    Real.mul_rpow hhalf hn_pos.le, Real.mul_rpow hhalf hd_pos.le]
  exact mul_div_mul_left _ _ hhalf_pos

private lemma tendsto_rpow_add_rpow_atTop {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun p : ℝ ↦ (x ^ p + y ^ p) ^ (1 / p)) atTop (𝓝 (max x y)) := by
  wlog hxy : x ≤ y
  · have hyx : y ≤ x := (not_le.mp hxy).le
    simpa [add_comm, max_comm] using this hy hx hyx
  rw [max_eq_right hxy]
  have hlow : ∀ᶠ p : ℝ in atTop, y ≤ (x ^ p + y ^ p) ^ (1 / p) := by
    refine eventually_atTop.2 ⟨1, fun p hp ↦ ?_⟩
    have hp0 : 0 < p := by linarith
    have hle : y ^ p ≤ x ^ p + y ^ p := le_add_of_nonneg_left (Real.rpow_nonneg hx.le p)
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hy.le p) hle (one_div_nonneg.mpr hp0.le)
    rw [← Real.rpow_mul hy.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
    exact hr
  have hup : ∀ᶠ p : ℝ in atTop, (x ^ p + y ^ p) ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p) * y := by
    refine eventually_atTop.2 ⟨1, fun p hp ↦ ?_⟩
    have hp0 : 0 < p := by linarith
    have hle : x ^ p + y ^ p ≤ 2 * y ^ p := by
      have hxle : x ^ p ≤ y ^ p := Real.rpow_le_rpow hx.le hxy hp0.le
      linarith
    have hr := Real.rpow_le_rpow (by positivity) hle (one_div_nonneg.mpr hp0.le)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hy.le p),
      ← Real.rpow_mul hy.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
    exact hr
  have hlim_up : Tendsto (fun p : ℝ ↦ (2 : ℝ) ^ (1 / p) * y) atTop (𝓝 y) := by
    have h1 : Tendsto (fun p : ℝ ↦ (1 : ℝ) / p) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun p : ℝ ↦ (2 : ℝ) ^ (1 / p)) atTop (𝓝 ((2 : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow (by norm_num)).tendsto.comp h1
    simpa using h2.mul_const y
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_up hlow hup

private lemma tendsto_rpow_add_rpow_atBot {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun p : ℝ ↦ (x ^ p + y ^ p) ^ (1 / p)) atBot (𝓝 (min x y)) := by
  have hinv := tendsto_rpow_add_rpow_atTop (inv_pos.mpr hx) (inv_pos.mpr hy)
  have hneg : Tendsto (fun p : ℝ ↦ -p) atBot atTop := tendsto_neg_atBot_atTop
  have hcomp := hinv.comp hneg
  have hne : max x⁻¹ y⁻¹ ≠ 0 := by positivity
  have hfin := hcomp.inv₀ hne
  have hmax_inv : (max x⁻¹ y⁻¹)⁻¹ = min x y := by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_left ((inv_le_inv₀ hy hx).mpr hxy), inv_inv]
    · rw [min_eq_right hyx, max_eq_right ((inv_le_inv₀ hx hy).mpr hyx), inv_inv]
  rw [hmax_inv] at hfin
  refine hfin.congr' (eventually_atBot.2 ⟨-1, fun p _ ↦ ?_⟩)
  have hpos : 0 < x ^ p + y ^ p := by positivity
  dsimp only [Function.comp_apply]
  rw [Real.inv_rpow hx.le, Real.inv_rpow hy.le, ← Real.rpow_neg hx.le, ← Real.rpow_neg hy.le,
    neg_neg, one_div, inv_neg, ← Real.rpow_neg hpos.le, neg_neg, ← one_div]

/-- General `p → +∞` limit of `C(H_p)`: for positive `a₀, a₁, x₀, x₁`, `C(H_p)` tends to
`max (a₀ * x₀) (a₁ * x₁) / max a₀ a₁`. -/
theorem tendsto_proj_hpReal_atTop_general {a₀ a₁ x₀ x₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) :
    Tendsto (fun p : ℝ ↦ (hpReal p ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj) atTop
      (𝓝 (max (a₀ * x₀) (a₁ * x₁) / max a₀ a₁)) := by
  have hnum := tendsto_rpow_add_rpow_atTop (mul_pos ha₀ hx₀) (mul_pos ha₁ hx₁)
  have hden := tendsto_rpow_add_rpow_atTop ha₀ ha₁
  exact hnum.div hden (by positivity)

/-- Equal-weight `p → +∞` limit of `C(H_p)`: for `w > 0` and `x₀, x₁ > 0`, `C(H_p)` recovers
`max x₀ x₁`. -/
theorem tendsto_proj_hpReal_atTop {w x₀ x₁ : ℝ} (hw : 0 < w) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) :
    Tendsto (fun p : ℝ ↦ (hpReal p ⟨w * x₀, w⟩ ⟨w * x₁, w⟩).proj) atTop
      (𝓝 (max x₀ x₁)) := by
  have h := tendsto_proj_hpReal_atTop_general hw hw hx₀ hx₁
  rwa [max_self, ← mul_max_of_nonneg _ _ hw.le, mul_div_cancel_left₀ _ hw.ne'] at h

/-- General `p → -∞` limit of `C(H_p)`: for positive `a₀, a₁, x₀, x₁`, `C(H_p)` tends to
`min (a₀ * x₀) (a₁ * x₁) / min a₀ a₁`. -/
theorem tendsto_proj_hpReal_atBot_general {a₀ a₁ x₀ x₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) :
    Tendsto (fun p : ℝ ↦ (hpReal p ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj) atBot
      (𝓝 (min (a₀ * x₀) (a₁ * x₁) / min a₀ a₁)) := by
  have hnum := tendsto_rpow_add_rpow_atBot (mul_pos ha₀ hx₀) (mul_pos ha₁ hx₁)
  have hden := tendsto_rpow_add_rpow_atBot ha₀ ha₁
  exact hnum.div hden (by positivity)

/-- Equal-weight `p → -∞` limit of `C(H_p)`: for `w > 0` and `x₀, x₁ > 0`, `C(H_p)` recovers
`min x₀ x₁`. -/
theorem tendsto_proj_hpReal_atBot {w x₀ x₁ : ℝ} (hw : 0 < w) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) :
    Tendsto (fun p : ℝ ↦ (hpReal p ⟨w * x₀, w⟩ ⟨w * x₁, w⟩).proj) atBot
      (𝓝 (min x₀ x₁)) := by
  have h := tendsto_proj_hpReal_atBot_general hw hw hx₀ hx₁
  rwa [min_self, ← mul_min_of_nonneg _ _ hw.le, mul_div_cancel_left₀ _ hw.ne'] at h

end ClassicalOperations

section Averaging

/-- A binary operation `H : ℝ → ℝ → ℝ` is a strong averaging operator on nonnegative reals if
for `0 ≤ x₀ ≤ x₁`, `H x₀ x₁ = (x₀ + t₁ * x₁) / (1 + t₁)` for some `t₁ > 0`. -/
@[expose] def IsStrongAveraging (H : ℝ → ℝ → ℝ) : Prop :=
  ∀ x₀ x₁, 0 ≤ x₀ → x₀ ≤ x₁ → ∃ t₁ : ℝ, 0 < t₁ ∧ H x₀ x₁ = (x₀ + t₁ * x₁) / (1 + t₁)

/-- A binary operation `H : ℝ → ℝ → ℝ` is a weak averaging operator on positive reals if for all
`0 < x₀ ≤ x₁` with `x₁ = t₁ * x₀` (`1 ≤ t₁`), `1 ≤ H x₀ x₁ / x₀ ≤ t₁` (equivalently
`x₀ ≤ H x₀ x₁ ≤ x₁`). -/
@[expose] def IsWeakAveraging (H : ℝ → ℝ → ℝ) : Prop :=
  ∀ x₀ x₁, 0 < x₀ → x₀ ≤ x₁ → 1 ≤ H x₀ x₁ / x₀ ∧ H x₀ x₁ / x₀ ≤ x₁ / x₀

/-- Projection of `hpReal p` for positive weights `a₀, a₁ > 0` is a weak averaging operator on
positive reals for every `p ≠ 0`: if `0 < x₀ ≤ x₁`, then
`1 ≤ C(H_p((a₀ x₀, a₀), (a₁ x₁, a₁))) / x₀ ≤ x₁ / x₀` and
`x₀ ≤ C(H_p((a₀ x₀, a₀), (a₁ x₁, a₁))) ≤ x₁`. -/
theorem proj_hpReal_isWeakAveraging {p a₀ a₁ : ℝ} (hp : p ≠ 0) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    IsWeakAveraging (fun x₀ x₁ ↦ (hpReal p ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj) := by
  intro x₀ x₁ hx₀ hle
  have hx₁ : 0 < x₁ := lt_of_lt_of_le hx₀ hle
  set s₁ : ℝ := a₁ / a₀
  set t₁ : ℝ := x₁ / x₀
  have hs₁ : 0 < s₁ := div_pos ha₁ ha₀
  have ht₁ : 1 ≤ t₁ := (one_le_div hx₀).mpr hle
  have hfactor : (hpReal p ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj / x₀ =
      ((1 + s₁ ^ p * t₁ ^ p) / (1 + s₁ ^ p)) ^ (1 / p) := by
    have hx0_ne : x₀ ≠ 0 := hx₀.ne'
    have ha0_p : a₀ ^ p ≠ 0 := (Real.rpow_pos_of_pos ha₀ p).ne'
    have hx0_p : x₀ ^ p ≠ 0 := (Real.rpow_pos_of_pos hx₀ p).ne'
    have hnum : (a₀ * x₀) ^ p + (a₁ * x₁) ^ p =
        (a₀ * x₀) ^ p * (1 + s₁ ^ p * t₁ ^ p) := by
      rw [Real.mul_rpow ha₀.le hx₀.le, Real.mul_rpow ha₁.le hx₁.le,
        Real.div_rpow ha₁.le ha₀.le, Real.div_rpow hx₁.le hx₀.le]
      field_simp [ha0_p, hx0_p]
    have hden : a₀ ^ p + a₁ ^ p = a₀ ^ p * (1 + s₁ ^ p) := by
      rw [Real.div_rpow ha₁.le ha₀.le]
      field_simp [ha0_p]
    have hnum_pos : 0 < (a₀ * x₀) ^ p := Real.rpow_pos_of_pos (mul_pos ha₀ hx₀) p
    have hden_pos : 0 < a₀ ^ p := Real.rpow_pos_of_pos ha₀ p
    have h1s_pos : 0 < 1 + s₁ ^ p := by positivity
    have h1st_pos : 0 < 1 + s₁ ^ p * t₁ ^ p := by positivity
    rw [HMColor.proj_mk, hpReal_x, hpReal_a, hnum, hden,
      Real.mul_rpow hnum_pos.le h1st_pos.le, Real.mul_rpow hden_pos.le h1s_pos.le,
      ← Real.rpow_mul (mul_pos ha₀ hx₀).le, mul_one_div_cancel hp, Real.rpow_one,
      ← Real.rpow_mul ha₀.le, mul_one_div_cancel hp, Real.rpow_one,
      Real.div_rpow h1st_pos.le h1s_pos.le]
    field_simp [ha₀.ne', hx₀.ne']
  rw [hfactor]
  have h1s_pos : 0 < 1 + s₁ ^ p := by positivity
  have hsp_pos : 0 < s₁ ^ p := Real.rpow_pos_of_pos hs₁ p
  rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
  · have htp : t₁ ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht₁ hp_neg.le
    have hmid : t₁ ^ p ≤ (1 + s₁ ^ p * t₁ ^ p) / (1 + s₁ ^ p) ∧
        (1 + s₁ ^ p * t₁ ^ p) / (1 + s₁ ^ p) ≤ 1 := by
      rw [le_div_iff₀ h1s_pos, div_le_one h1s_pos]
      constructor <;> nlinarith
    have hinv_neg : 1 / p ≤ 0 := (one_div_neg.mpr hp_neg).le
    have hfrac_pos : 0 < (1 + s₁ ^ p * t₁ ^ p) / (1 + s₁ ^ p) := by positivity
    have htp_pos : 0 < t₁ ^ p := by positivity
    constructor
    · simpa using Real.rpow_le_rpow_of_nonpos hfrac_pos hmid.2 hinv_neg
    · have h1 := Real.rpow_le_rpow_of_nonpos htp_pos hmid.1 hinv_neg
      rw [← Real.rpow_mul (by positivity : 0 ≤ t₁), mul_one_div_cancel hp, Real.rpow_one] at h1
      exact h1
  · have htp : 1 ≤ t₁ ^ p := Real.one_le_rpow ht₁ hp_pos.le
    have hmid : 1 ≤ (1 + s₁ ^ p * t₁ ^ p) / (1 + s₁ ^ p) ∧
        (1 + s₁ ^ p * t₁ ^ p) / (1 + s₁ ^ p) ≤ t₁ ^ p := by
      rw [one_le_div h1s_pos, div_le_iff₀ h1s_pos]
      constructor <;> nlinarith
    have hinv_pos : 0 ≤ 1 / p := (one_div_pos.mpr hp_pos).le
    constructor
    · simpa using Real.rpow_le_rpow zero_le_one hmid.1 hinv_pos
    · have h1 := Real.rpow_le_rpow (by positivity) hmid.2 hinv_pos
      rw [← Real.rpow_mul (by positivity : 0 ≤ t₁), mul_one_div_cancel hp, Real.rpow_one] at h1
      exact h1

/-- At `p = 1` with positive weights `a₀, a₁ > 0`, `C(H₁((a₀ x₀, a₀), (a₁ x₁, a₁)))` is a
strong averaging operator on nonnegative reals. -/
theorem proj_hpReal_one_isStrongAveraging {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    IsStrongAveraging (fun x₀ x₁ ↦ (hpReal 1 ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj) := by
  intro x₀ x₁ _ _
  refine ⟨a₁ / a₀, div_pos ha₁ ha₀, ?_⟩
  dsimp only
  rw [proj_hpReal_one]
  field_simp [ha₀.ne']

/-- On complex colors with positive real weight ratio `isPosReal (a₁ / a₀)`, `C(H₁)` satisfies
the strong averaging formula `(x₀ + t₁ * x₁) / (1 + t₁)` for `t₁ > 0`. -/
theorem proj_hpComplex_one_strongAveraging {a₀ a₁ : ℂ} (ha₀ : a₀ ≠ 0) (ha : isPosReal (a₁ / a₀))
    (x₀ x₁ : ℂ) :
    ∃ t₁ : ℝ, 0 < t₁ ∧
      (hpComplex 1 ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj = (x₀ + (t₁ : ℂ) * x₁) / (1 + (t₁ : ℂ)) := by
  rcases isPosReal_iff_exists_real.mp ha with ⟨t₁, ht₁, ha_eq⟩
  have ha₁_eq : a₁ = a₀ * (t₁ : ℂ) := by rw [← ha_eq, mul_div_cancel₀ _ ha₀]
  have h1t : (1 : ℂ) + (t₁ : ℂ) ≠ 0 := by
    have : ((1 + t₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    simpa using this
  refine ⟨t₁, ht₁, ?_⟩
  rw [hpComplex_one, HMColor.proj_eq_div, HMColor.add_x, HMColor.add_a, ha₁_eq]
  field_simp [ha₀, h1t]

/-- The `p → 0` geometric mean limit `√(x₀ * x₁)` satisfies the weak averaging bounds
`x₀ ≤ √(x₀ * x₁) ≤ x₁` for `0 ≤ x₀ ≤ x₁`. -/
theorem proj_hpReal_geom_between {x₀ x₁ : ℝ} (hx₀ : 0 ≤ x₀) (hle : x₀ ≤ x₁) :
    x₀ ≤ Real.sqrt (x₀ * x₁) ∧ Real.sqrt (x₀ * x₁) ≤ x₁ := by
  have hx₁ : 0 ≤ x₁ := hx₀.trans hle
  constructor
  · conv_lhs => rw [← Real.sqrt_sq hx₀]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · conv_rhs => rw [← Real.sqrt_sq hx₁]
    exact Real.sqrt_le_sqrt (by nlinarith)

private lemma cpow_posReal_mul {a : ℝ} (ha : 0 < a) (q : ℝ) (z : ℂ) :
    ((a : ℂ) * z) ^ (q : ℂ) = (a : ℂ) ^ (q : ℂ) * z ^ (q : ℂ) := by
  by_cases hz : z = 0
  · subst hz
    by_cases hq : q = 0
    · subst hq; simp
    · rw [mul_zero, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hq), mul_zero]
  · have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha_ne hz), Complex.cpow_def_of_ne_zero ha_ne,
      Complex.cpow_def_of_ne_zero hz, mul_comm (a : ℂ) z,
      Complex.log_mul_ofReal a ha z hz, Complex.ofReal_log ha.le, add_mul, Complex.exp_add]

private lemma cpow_posReal_pow_mul_inv {p a : ℝ} (hp : p ≠ 0) (ha : 0 < a) (w : ℂ) :
    ((a : ℂ) ^ (p : ℂ) * w) ^ (p : ℂ)⁻¹ = (a : ℂ) * w ^ (p : ℂ)⁻¹ := by
  have hinv_cancel : ((a : ℂ) ^ (p : ℂ)) ^ (p : ℂ)⁻¹ = (a : ℂ) := by
    rw [← Complex.ofReal_cpow ha.le, ← Complex.ofReal_inv, ← Complex.ofReal_cpow (by positivity),
      ← Real.rpow_mul ha.le, mul_inv_cancel₀ hp, Real.rpow_one]
  by_cases hw : w = 0
  · subst hw
    rw [mul_zero, Complex.zero_cpow (inv_ne_zero (Complex.ofReal_ne_zero.mpr hp)), mul_zero]
  · have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
    have hap_eq : (a : ℂ) ^ (p : ℂ) = ((a ^ p : ℝ) : ℂ) := (Complex.ofReal_cpow ha.le p).symm
    rw [hap_eq]
    have hap_ne : ((a ^ p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hap_pos.ne'
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hap_ne hw), mul_comm ((a ^ p : ℝ) : ℂ) w,
      Complex.log_mul_ofReal (a ^ p) hap_pos w hw, Complex.ofReal_log hap_pos.le, add_mul,
      Complex.exp_add, ← Complex.cpow_def_of_ne_zero hap_ne, ← Complex.cpow_def_of_ne_zero hw,
      ← hap_eq, hinv_cancel]

private lemma cpow_cpow_inv_of_arg_ne_zero {p : ℝ} (hp : p ≠ 0) {z : ℂ}
    (h1 : -Real.pi < p * z.arg) (h2 : p * z.arg ≤ Real.pi) :
    (z ^ (p : ℂ)) ^ (p : ℂ)⁻¹ = z := by
  have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have him1 : -Real.pi < (Complex.log z * (p : ℂ)).im := by
    simpa [Complex.mul_im, Complex.log_im, mul_comm] using h1
  have him2 : (Complex.log z * (p : ℂ)).im ≤ Real.pi := by
    simpa [Complex.mul_im, Complex.log_im, mul_comm] using h2
  rw [← Complex.cpow_mul (p : ℂ)⁻¹ him1 him2, mul_inv_cancel₀ hp0, Complex.cpow_one]

/-- On same-ray complex weights (`isPosReal (a₁ / a₀)`) and same-ray complex colors
(`isPosReal (x₁ / x₀)` with `(x₁ / x₀).re ≥ 1`), `C(H₁)` satisfies the complex weak averaging
property. -/
theorem proj_hpComplex_one_weakAveraging {a₀ a₁ x₀ x₁ : ℂ} (ha₀ : a₀ ≠ 0) (hx₀ : x₀ ≠ 0)
    (ha : isPosReal (a₁ / a₀)) (hx : isPosReal (x₁ / x₀)) (hx_le : 1 ≤ (x₁ / x₀).re) :
    isPosReal ((hpComplex 1 ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj / x₀) ∧
      1 ≤ ((hpComplex 1 ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj / x₀).re ∧
      ((hpComplex 1 ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj / x₀).re ≤ (x₁ / x₀).re := by
  rcases isPosReal_iff_exists_real.mp ha with ⟨s₁, hs₁, ha_eq⟩
  rcases isPosReal_iff_exists_real.mp hx with ⟨t₁, ht₁, hx_eq⟩
  have hre_t : (x₁ / x₀).re = t₁ := by rw [hx_eq]; rfl
  have ht₁_ge : 1 ≤ t₁ := hre_t ▸ hx_le
  have ha₁_eq : a₁ = a₀ * (s₁ : ℂ) := by rw [← ha_eq, mul_div_cancel₀ _ ha₀]
  have hx₁_eq : x₁ = x₀ * (t₁ : ℂ) := by rw [← hx_eq, mul_div_cancel₀ _ hx₀]
  have hsum_pos : 0 < 1 + s₁ := by linarith
  have hratio : (hpComplex 1 ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj / x₀ =
      (((1 + s₁ * t₁) / (1 + s₁) : ℝ) : ℂ) := by
    rw [hpComplex_one, HMColor.proj_eq_div, HMColor.add_x, HMColor.add_a, ha₁_eq, hx₁_eq]
    have h1s : (1 : ℂ) + (s₁ : ℂ) ≠ 0 := by
      have : ((1 + s₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum_pos.ne'
      simpa using this
    have hsimp : (a₀ * x₀ + a₀ * (s₁ : ℂ) * (x₀ * (t₁ : ℂ))) / (a₀ + a₀ * (s₁ : ℂ)) / x₀ =
        ((1 + (s₁ : ℂ) * (t₁ : ℂ)) / (1 + (s₁ : ℂ))) := by
      field_simp [ha₀, hx₀, h1s]
    rw [hsimp]
    push_cast
    rfl
  rw [hratio]
  refine ⟨isPosReal_iff_exists_real.mpr ⟨(1 + s₁ * t₁) / (1 + s₁), by positivity, rfl⟩, ?_, ?_⟩
  · change 1 ≤ (1 + s₁ * t₁) / (1 + s₁)
    rw [one_le_div hsum_pos]
    nlinarith
  · rw [hre_t]
    change (1 + s₁ * t₁) / (1 + s₁) ≤ t₁
    rw [div_le_iff₀ hsum_pos]
    nlinarith

/-- General `p ≠ 0` complex weak averaging on the branch-safe sector
`-π < p * arg a₀ ≤ π` and `-π < p * arg (a₀ * x₀) ≤ π`: for same-ray complex weights and
colors (`x₁ / x₀` and `a₁ / a₀` positive reals with `(x₁ / x₀).re ≥ 1`),
`C(H_p((a₀ x₀, a₀), (a₁ x₁, a₁))) / x₀` is a real number in `[1, (x₁ / x₀).re]`. -/
theorem proj_hpComplex_weakAveraging_of_arg {p : ℝ} (hp : p ≠ 0) {a₀ a₁ x₀ x₁ : ℂ}
    (ha₀ : a₀ ≠ 0) (hx₀ : x₀ ≠ 0) (ha : isPosReal (a₁ / a₀)) (hx : isPosReal (x₁ / x₀))
    (hx_le : 1 ≤ (x₁ / x₀).re) (ha_arg1 : -Real.pi < p * a₀.arg)
    (ha_arg2 : p * a₀.arg ≤ Real.pi) (hax_arg1 : -Real.pi < p * (a₀ * x₀).arg)
    (hax_arg2 : p * (a₀ * x₀).arg ≤ Real.pi) :
    isPosReal ((hpComplex p ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj / x₀) ∧
      1 ≤ ((hpComplex p ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj / x₀).re ∧
      ((hpComplex p ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj / x₀).re ≤ (x₁ / x₀).re := by
  rcases isPosReal_iff_exists_real.mp ha with ⟨s₁, hs₁, ha_eq⟩
  rcases isPosReal_iff_exists_real.mp hx with ⟨t₁, ht₁, hx_eq⟩
  have hre_t : (x₁ / x₀).re = t₁ := by rw [hx_eq]; rfl
  have ht₁_ge : 1 ≤ t₁ := hre_t ▸ hx_le
  have ha₁_eq : a₁ = a₀ * (s₁ : ℂ) := by rw [← ha_eq, mul_div_cancel₀ _ ha₀]
  have hx₁_eq : x₁ = x₀ * (t₁ : ℂ) := by rw [← hx_eq, mul_div_cancel₀ _ hx₀]
  have hst_pos : 0 < s₁ * t₁ := mul_pos hs₁ ht₁
  have ha₁x₁_eq : a₁ * x₁ = ((s₁ * t₁ : ℝ) : ℂ) * (a₀ * x₀) := by
    rw [ha₁_eq, hx₁_eq]
    push_cast
    ring
  have h1s_pos : 0 < 1 + s₁ ^ p := by positivity
  have h1st_pos : 0 < 1 + (s₁ * t₁) ^ p := by positivity
  have hnum_fac : (a₀ * x₀) ^ (p : ℂ) + (a₁ * x₁) ^ (p : ℂ) =
      ((1 + (s₁ * t₁) ^ p : ℝ) : ℂ) * (a₀ * x₀) ^ (p : ℂ) := by
    rw [ha₁x₁_eq, cpow_posReal_mul hst_pos p (a₀ * x₀), ← Complex.ofReal_cpow hst_pos.le]
    push_cast
    ring
  have hden_fac : a₀ ^ (p : ℂ) + a₁ ^ (p : ℂ) = ((1 + s₁ ^ p : ℝ) : ℂ) * a₀ ^ (p : ℂ) := by
    rw [ha₁_eq, mul_comm a₀, cpow_posReal_mul hs₁ p a₀, ← Complex.ofReal_cpow hs₁.le]
    push_cast
    ring
  have hnum_root : (((a₀ * x₀) ^ (p : ℂ) + (a₁ * x₁) ^ (p : ℂ)) ^ (p : ℂ)⁻¹) =
      (((1 + (s₁ * t₁) ^ p) ^ (1 / p) : ℝ) : ℂ) * (a₀ * x₀) := by
    rw [hnum_fac]
    have hcp : ((1 + (s₁ * t₁) ^ p : ℝ) : ℂ) =
        (((1 + (s₁ * t₁) ^ p) ^ (1 / p) : ℝ) : ℂ) ^ (p : ℂ) := by
      rw [← Complex.ofReal_cpow (by positivity), ← Real.rpow_mul h1st_pos.le,
        one_div_mul_cancel hp, Real.rpow_one]
    rw [hcp, cpow_posReal_pow_mul_inv hp (Real.rpow_pos_of_pos h1st_pos _) _,
      cpow_cpow_inv_of_arg_ne_zero hp hax_arg1 hax_arg2]
  have hden_root : ((a₀ ^ (p : ℂ) + a₁ ^ (p : ℂ)) ^ (p : ℂ)⁻¹) =
      (((1 + s₁ ^ p) ^ (1 / p) : ℝ) : ℂ) * a₀ := by
    rw [hden_fac]
    have hcp : ((1 + s₁ ^ p : ℝ) : ℂ) =
        (((1 + s₁ ^ p) ^ (1 / p) : ℝ) : ℂ) ^ (p : ℂ) := by
      rw [← Complex.ofReal_cpow (by positivity), ← Real.rpow_mul h1s_pos.le,
        one_div_mul_cancel hp, Real.rpow_one]
    rw [hcp, cpow_posReal_pow_mul_inv hp (Real.rpow_pos_of_pos h1s_pos _) _,
      cpow_cpow_inv_of_arg_ne_zero hp ha_arg1 ha_arg2]
  have hratio : (hpComplex p ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj / x₀ =
      ((((1 + (s₁ * t₁) ^ p) / (1 + s₁ ^ p)) ^ (1 / p) : ℝ) : ℂ) := by
    rw [HMColor.proj_mk, hpComplex_x, hpComplex_a, hnum_root, hden_root]
    have hden_r_ne : (((1 + s₁ ^ p) ^ (1 / p) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos h1s_pos _).ne'
    have hdiv_eq :
        (((1 + (s₁ * t₁) ^ p) ^ (1 / p) : ℝ) : ℂ) * (a₀ * x₀) /
          ((((1 + s₁ ^ p) ^ (1 / p) : ℝ) : ℂ) * a₀) / x₀ =
          (((1 + (s₁ * t₁) ^ p) ^ (1 / p) : ℝ) : ℂ) /
            (((1 + s₁ ^ p) ^ (1 / p) : ℝ) : ℂ) := by
      field_simp [ha₀, hx₀, hden_r_ne]
    rw [hdiv_eq, ← Complex.ofReal_div, ← Real.div_rpow h1st_pos.le h1s_pos.le]
  rw [hratio]
  have hval_pos : 0 < ((1 + (s₁ * t₁) ^ p) / (1 + s₁ ^ p)) ^ (1 / p) := by positivity
  refine ⟨isPosReal_iff_exists_real.mpr ⟨_, hval_pos, rfl⟩, ?_, ?_⟩
  · change 1 ≤ ((1 + (s₁ * t₁) ^ p) / (1 + s₁ ^ p)) ^ (1 / p)
    have hst_rpow : (s₁ * t₁) ^ p = s₁ ^ p * t₁ ^ p := Real.mul_rpow hs₁.le ht₁.le
    have hsp_pos : 0 < s₁ ^ p := Real.rpow_pos_of_pos hs₁ p
    rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
    · have htp : t₁ ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht₁_ge hp_neg.le
      have hmid : (1 + (s₁ * t₁) ^ p) / (1 + s₁ ^ p) ≤ 1 := by
        rw [hst_rpow, div_le_one h1s_pos]
        nlinarith
      simpa using Real.rpow_le_rpow_of_nonpos (by positivity) hmid (one_div_neg.mpr hp_neg).le
    · have htp : 1 ≤ t₁ ^ p := Real.one_le_rpow ht₁_ge hp_pos.le
      have hmid : 1 ≤ (1 + (s₁ * t₁) ^ p) / (1 + s₁ ^ p) := by
        rw [hst_rpow, one_le_div h1s_pos]
        nlinarith
      simpa using Real.rpow_le_rpow zero_le_one hmid (one_div_pos.mpr hp_pos).le
  · rw [hre_t]
    change ((1 + (s₁ * t₁) ^ p) / (1 + s₁ ^ p)) ^ (1 / p) ≤ t₁
    have hst_rpow : (s₁ * t₁) ^ p = s₁ ^ p * t₁ ^ p := Real.mul_rpow hs₁.le ht₁.le
    have hsp_pos : 0 < s₁ ^ p := Real.rpow_pos_of_pos hs₁ p
    have htp_pos : 0 < t₁ ^ p := by positivity
    rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
    · have htp : t₁ ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht₁_ge hp_neg.le
      have hmid : t₁ ^ p ≤ (1 + (s₁ * t₁) ^ p) / (1 + s₁ ^ p) := by
        rw [hst_rpow, le_div_iff₀ h1s_pos]
        nlinarith
      have h1 := Real.rpow_le_rpow_of_nonpos htp_pos hmid (one_div_neg.mpr hp_neg).le
      rwa [← Real.rpow_mul ht₁.le, mul_one_div_cancel hp, Real.rpow_one] at h1
    · have htp : 1 ≤ t₁ ^ p := Real.one_le_rpow ht₁_ge hp_pos.le
      have hmid : (1 + (s₁ * t₁) ^ p) / (1 + s₁ ^ p) ≤ t₁ ^ p := by
        rw [hst_rpow, div_le_iff₀ h1s_pos]
        nlinarith
      have h1 := Real.rpow_le_rpow (by positivity) hmid (one_div_pos.mpr hp_pos).le
      rwa [← Real.rpow_mul ht₁.le, mul_one_div_cancel hp, Real.rpow_one] at h1

/-- Bounds form of weak averaging: `x₀ ≤ C(H_p((a₀ x₀, a₀), (a₁ x₁, a₁))) ≤ x₁` for
`0 < x₀ ≤ x₁`, `0 < a₀, a₁`, and `p ≠ 0`. -/
theorem proj_hpReal_between {p a₀ a₁ x₀ x₁ : ℝ} (hp : p ≠ 0) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hx₀ : 0 < x₀) (hx₁ : x₀ ≤ x₁) :
    x₀ ≤ (hpReal p ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj ∧
      (hpReal p ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj ≤ x₁ := by
  have h := proj_hpReal_isWeakAveraging hp ha₀ ha₁ x₀ x₁ hx₀ hx₁
  exact ⟨(one_le_div hx₀).mp h.1, (div_le_div_iff_of_pos_right hx₀).mp h.2⟩

end Averaging

section CommAssocScale

/-- Commutativity of `hpReal p` for all `p : ℝ`. -/
theorem hpReal_comm (p : ℝ) (v₀ v₁ : HMColor ℝ) :
    hpReal p v₀ v₁ = hpReal p v₁ v₀ := by
  ext <;> simp [add_comm]

/-- Commutativity of `hpComplex p` for all `p : ℝ`. -/
theorem hpComplex_comm (p : ℝ) (v₀ v₁ : HMColor ℂ) :
    hpComplex p v₀ v₁ = hpComplex p v₁ v₀ := by
  ext <;> simp [add_comm]

/-- Associativity of `hpReal p` on strictly positive entries for all `p ≠ 0`. -/
theorem hpReal_assoc_pos {p : ℝ} (hp : p ≠ 0) {v₀ v₁ v₂ : HMColor ℝ}
    (hx₀ : 0 < v₀.x) (hx₁ : 0 < v₁.x) (hx₂ : 0 < v₂.x)
    (ha₀ : 0 < v₀.a) (ha₁ : 0 < v₁.a) (ha₂ : 0 < v₂.a) :
    hpReal p (hpReal p v₀ v₁) v₂ = hpReal p v₀ (hpReal p v₁ v₂) := by
  ext
  · have h01 : 0 ≤ v₀.x ^ p + v₁.x ^ p := by positivity
    have h12 : 0 ≤ v₁.x ^ p + v₂.x ^ p := by positivity
    simp only [hpReal_x]
    rw [← Real.rpow_mul h01, one_div_mul_cancel hp, Real.rpow_one,
      ← Real.rpow_mul h12, one_div_mul_cancel hp, Real.rpow_one, add_assoc]
  · have h01 : 0 ≤ v₀.a ^ p + v₁.a ^ p := by positivity
    have h12 : 0 ≤ v₁.a ^ p + v₂.a ^ p := by positivity
    simp only [hpReal_a]
    rw [← Real.rpow_mul h01, one_div_mul_cancel hp, Real.rpow_one,
      ← Real.rpow_mul h12, one_div_mul_cancel hp, Real.rpow_one, add_assoc]

/-- Associativity of `hpReal p` on nonnegative entries for all `p > 0`. -/
theorem hpReal_assoc_nonneg {p : ℝ} (hp : 0 < p) {v₀ v₁ v₂ : HMColor ℝ}
    (hx₀ : 0 ≤ v₀.x) (hx₁ : 0 ≤ v₁.x) (hx₂ : 0 ≤ v₂.x)
    (ha₀ : 0 ≤ v₀.a) (ha₁ : 0 ≤ v₁.a) (ha₂ : 0 ≤ v₂.a) :
    hpReal p (hpReal p v₀ v₁) v₂ = hpReal p v₀ (hpReal p v₁ v₂) := by
  ext
  · have h01 : 0 ≤ v₀.x ^ p + v₁.x ^ p := by positivity
    have h12 : 0 ≤ v₁.x ^ p + v₂.x ^ p := by positivity
    simp only [hpReal_x]
    rw [← Real.rpow_mul h01, one_div_mul_cancel hp.ne', Real.rpow_one,
      ← Real.rpow_mul h12, one_div_mul_cancel hp.ne', Real.rpow_one, add_assoc]
  · have h01 : 0 ≤ v₀.a ^ p + v₁.a ^ p := by positivity
    have h12 : 0 ≤ v₁.a ^ p + v₂.a ^ p := by positivity
    simp only [hpReal_a]
    rw [← Real.rpow_mul h01, one_div_mul_cancel hp.ne', Real.rpow_one,
      ← Real.rpow_mul h12, one_div_mul_cancel hp.ne', Real.rpow_one, add_assoc]

private lemma cpow_inv_cpow_of_one_le_abs {p : ℝ} (hp : 1 ≤ |p|) (w : ℂ) :
    (w ^ (p : ℂ)⁻¹) ^ (p : ℂ) = w := by
  have hp_ne : p ≠ 0 := by
    intro h; rw [h, abs_zero] at hp; linarith
  have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_ne
  by_cases hw : w = 0
  · subst hw
    rw [Complex.zero_cpow (inv_ne_zero hp0), Complex.zero_cpow hp0]
  · rcases le_or_gt 1 p with hpos | hlt
    · have hp_pos : 0 < p := by linarith
      have him : (Complex.log w * (p : ℂ)⁻¹).im = w.arg / p := by
        rw [← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
          mul_zero, zero_add, Complex.log_im, div_eq_mul_inv]
      have h1 : -Real.pi < (Complex.log w * (p : ℂ)⁻¹).im := by
        rw [him, lt_div_iff₀ hp_pos]
        have hneg : -Real.pi * p ≤ -Real.pi := by nlinarith [Real.pi_pos]
        exact lt_of_le_of_lt hneg (Complex.neg_pi_lt_arg w)
      have h2 : (Complex.log w * (p : ℂ)⁻¹).im ≤ Real.pi := by
        rw [him, div_le_iff₀ hp_pos]
        have hpos' : Real.pi ≤ Real.pi * p := by nlinarith [Real.pi_pos]
        exact le_trans (Complex.arg_le_pi w) hpos'
      rw [← Complex.cpow_mul (p : ℂ) h1 h2, inv_mul_cancel₀ hp0, Complex.cpow_one]
    · have hle_neg1 : p ≤ -1 := by
        rcases le_or_gt 0 p with hp0' | hp0'
        · rw [abs_of_nonneg hp0'] at hp; linarith
        · rw [abs_of_neg hp0'] at hp; linarith
      rcases eq_or_lt_of_le hle_neg1 with rfl | hp_lt
      · have hneg1 : ((-1 : ℝ) : ℂ) = -1 := by norm_num
        rw [hneg1, inv_neg, inv_one, Complex.cpow_neg_one, Complex.cpow_neg_one, inv_inv]
      · have hp_neg : p < 0 := by linarith
        have him : (Complex.log w * (p : ℂ)⁻¹).im = w.arg / p := by
          rw [← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
            mul_zero, zero_add, Complex.log_im, div_eq_mul_inv]
        have h1 : -Real.pi < (Complex.log w * (p : ℂ)⁻¹).im := by
          rw [him, lt_div_iff_of_neg hp_neg]
          have hpi_lt : Real.pi < -Real.pi * p := by nlinarith [Real.pi_pos]
          exact lt_of_le_of_lt (Complex.arg_le_pi w) hpi_lt
        have h2 : (Complex.log w * (p : ℂ)⁻¹).im ≤ Real.pi := by
          rw [him, div_le_iff_of_neg hp_neg]
          have hpi_le : Real.pi * p < -Real.pi := by nlinarith [Real.pi_pos]
          exact le_of_lt (hpi_le.trans (Complex.neg_pi_lt_arg w))
        rw [← Complex.cpow_mul (p : ℂ) h1 h2, inv_mul_cancel₀ hp0, Complex.cpow_one]

/-- Unconditional associativity of `hpComplex p` on `HMColor ℂ` for every real `p` with `1 ≤ |p|`
(`1 ≤ p` or `p ≤ -1`). When `p ≤ -1`, the identity holds genuinely away from zero coordinates and
canceling partial sums (agreeing via `Complex.cpow`'s `0 ^ (negative) = 0` convention at zero). -/
theorem hpComplex_assoc_of_one_le_abs {p : ℝ} (hp : 1 ≤ |p|) (v₀ v₁ v₂ : HMColor ℂ) :
    hpComplex p (hpComplex p v₀ v₁) v₂ = hpComplex p v₀ (hpComplex p v₁ v₂) := by
  ext <;> simp only [hpComplex_x, hpComplex_a, cpow_inv_cpow_of_one_le_abs hp, add_assoc]

/-- Unconditional associativity of `hpComplex p` on all of `HMColor ℂ` for every real `p ≥ 1`. -/
theorem hpComplex_assoc_of_one_le {p : ℝ} (hp : 1 ≤ p) (v₀ v₁ v₂ : HMColor ℂ) :
    hpComplex p (hpComplex p v₀ v₁) v₂ = hpComplex p v₀ (hpComplex p v₁ v₂) :=
  hpComplex_assoc_of_one_le_abs (le_trans hp (le_abs_self p)) v₀ v₁ v₂

/-- Positive scalar homogeneity of `hpReal p` on nonnegative homogeneous colors (`0 < p`). -/
theorem hpReal_smul_nonneg {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) {v₀ v₁ : HMColor ℝ}
    (hx₀ : 0 ≤ v₀.x) (hx₁ : 0 ≤ v₁.x) (ha₀ : 0 ≤ v₀.a) (ha₁ : 0 ≤ v₁.a) :
    hpReal p (a • v₀) (a • v₁) = a • hpReal p v₀ v₁ := by
  ext
  · simp only [hpReal_x, HMColor.smul_x, smul_eq_mul]
    rw [Real.mul_rpow ha hx₀, Real.mul_rpow ha hx₁, ← mul_add,
      Real.mul_rpow (Real.rpow_nonneg ha p) (by positivity),
      ← Real.rpow_mul ha, mul_one_div_cancel hp.ne', Real.rpow_one]
  · simp only [hpReal_a, HMColor.smul_a, smul_eq_mul]
    rw [Real.mul_rpow ha ha₀, Real.mul_rpow ha ha₁, ← mul_add,
      Real.mul_rpow (Real.rpow_nonneg ha p) (by positivity),
      ← Real.rpow_mul ha, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Positive scalar homogeneity of `hpReal p` on strictly positive entries for all `p ≠ 0`. -/
theorem hpReal_smul_pos {p a : ℝ} (hp : p ≠ 0) (ha : 0 < a) {v₀ v₁ : HMColor ℝ}
    (hx₀ : 0 < v₀.x) (hx₁ : 0 < v₁.x) (ha₀ : 0 < v₀.a) (ha₁ : 0 < v₁.a) :
    hpReal p (a • v₀) (a • v₁) = a • hpReal p v₀ v₁ := by
  ext
  · simp only [hpReal_x, HMColor.smul_x, smul_eq_mul]
    rw [Real.mul_rpow ha.le hx₀.le, Real.mul_rpow ha.le hx₁.le, ← mul_add,
      Real.mul_rpow (Real.rpow_nonneg ha.le p) (by positivity),
      ← Real.rpow_mul ha.le, mul_one_div_cancel hp, Real.rpow_one]
  · simp only [hpReal_a, HMColor.smul_a, smul_eq_mul]
    rw [Real.mul_rpow ha.le ha₀.le, Real.mul_rpow ha.le ha₁.le, ← mul_add,
      Real.mul_rpow (Real.rpow_nonneg ha.le p) (by positivity),
      ← Real.rpow_mul ha.le, mul_one_div_cancel hp, Real.rpow_one]

/-- Scale invariance of the projection `C(H_p)` under positive real scaling `a > 0` for all
`p ≠ 0`: `C(H_p((a₀ a x₀, a₀), (a₁ a x₁, a₁))) = a * C(H_p((a₀ x₀, a₀), (a₁ x₁, a₁)))`. -/
theorem proj_hpReal_scale_invariant {p a a₀ a₁ x₀ x₁ : ℝ} (hp : p ≠ 0) (ha : 0 < a)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) :
    (hpReal p ⟨a₀ * (a * x₀), a₀⟩ ⟨a₁ * (a * x₁), a₁⟩).proj =
      a * (hpReal p ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj := by
  have ha_p : 0 ≤ a ^ p := Real.rpow_nonneg ha.le p
  rw [HMColor.proj_eq_div, hpReal_x, hpReal_a, mul_left_comm a₀ a x₀, mul_left_comm a₁ a x₁,
    Real.mul_rpow ha.le (mul_pos ha₀ hx₀).le, Real.mul_rpow ha.le (mul_pos ha₁ hx₁).le,
    ← mul_add, Real.mul_rpow ha_p (by positivity),
    ← Real.rpow_mul ha.le, mul_one_div_cancel hp, Real.rpow_one, mul_div_assoc,
    HMColor.proj_eq_div, hpReal_x, hpReal_a]

/-- Positive real scalar homogeneity of `hpComplex p` on `HMColor ℂ` for all `p ≠ 0` (holding
genuinely away from zero coordinates and canceling sums when `p < 0`, and agreeing via
`Complex.cpow`'s `0 ^ (negative) = 0` convention at zero). -/
theorem hpComplex_posReal_smul {p a : ℝ} (hp : p ≠ 0) (ha : 0 < a) (v₀ v₁ : HMColor ℂ) :
    hpComplex p ((a : ℂ) • v₀) ((a : ℂ) • v₁) = (a : ℂ) • hpComplex p v₀ v₁ := by
  ext
  · simp only [hpComplex_x, HMColor.smul_x, smul_eq_mul, cpow_posReal_mul ha p, ← mul_add,
      cpow_posReal_pow_mul_inv hp ha]
  · simp only [hpComplex_a, HMColor.smul_a, smul_eq_mul, cpow_posReal_mul ha p, ← mul_add,
      cpow_posReal_pow_mul_inv hp ha]

/-- Positive real scale invariance of `C(H_p)` on `HMColor ℂ` for all `p ≠ 0` and `0 < a : ℝ`
(holding genuinely when denominators/sums are nonzero for `p < 0`, and agreeing with `0` at
singular points by field division and `Complex.zero_cpow` convention). -/
theorem proj_hpComplex_posReal_scale_invariant {p a : ℝ} (hp : p ≠ 0) (ha : 0 < a)
    (a₀ a₁ x₀ x₁ : ℂ) :
    (hpComplex p ⟨a₀ * ((a : ℂ) * x₀), a₀⟩ ⟨a₁ * ((a : ℂ) * x₁), a₁⟩).proj =
      (a : ℂ) * (hpComplex p ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj := by
  rw [HMColor.proj_mk, HMColor.proj_mk, hpComplex_x, hpComplex_x, hpComplex_a, hpComplex_a,
    mul_left_comm a₀ (a : ℂ) x₀, mul_left_comm a₁ (a : ℂ) x₁,
    cpow_posReal_mul ha p (a₀ * x₀), cpow_posReal_mul ha p (a₁ * x₁), ← mul_add,
    cpow_posReal_pow_mul_inv hp ha, mul_div_assoc]

end CommAssocScale

end Papers.arxiv_2402_10934
