module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seewoo Lee, "Algebraic proof of modular
   form inequalities for optimal sphere packings", arXiv:2406.14659,
   https://arxiv.org/abs/2406.14659v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.QuasiModular

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2406_14659.DiskPowerSeries
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic
import TauCeti.NumberTheory.ModularForms.SiegelFunction.GammaTwo

/-!
# Imaginary-Axis Positivity, Eisenstein Series, Discriminant, and Serre Derivatives on `ℍ`

This module establishes the positive imaginary-axis parameterization `t ↦ i t` on `ℍ`, the
imaginary-axis positivity cones `IsImagAxisPos` and `IsImagAxisNonneg`, cusp-decay and identity
principles along the imaginary axis, and the `q`-expansions, termwise derivatives, modular `S`-slash
inversions, lemniscatic values `E₂(i) = 3/π` and `E₆(i) = 0`, imaginary-axis positivity, Serre
derivatives, and upper bound `Δ(it) < e^{-2πt}` (Lemma 6.7) for `E₂, E₄, E₆, Δ`.

## Main declarations

- `imagAxis`, `IsImagAxisPos`, `IsImagAxisNonneg`, `tendsto_im_pow_mul_atImInfty_of_isBigO_exp`,
  `tendsto_im_pow_mul_cuspForm_atImInfty`, `isBigO_exp_mul_of_isBoundedAtImInfty`,
  `eq_zero_of_mdiff_of_imagAxis_atTop`: imaginary-axis parameterization, positivity cones,
  exponential-polynomial cusp decay, and identity principle.
- `E2_eq_tsum`, `E4_eq_tsum`, `E6_eq_tsum`, `discriminant_eq_eta_pow`, `discriminant_eq_q_prod`,
  `normalizedDerivOfComplex_E2_eq_tsum`, `normalizedDerivOfComplex_E4_eq_tsum`,
  `normalizedDerivOfComplex_E6_eq_tsum`, `E2_slash_S`, `E2_imagAxis_inv`, `E4_imagAxis_inv`,
  `E6_imagAxis_inv`, `discriminant_imagAxis_inv`, `E2_I_eq`, `E6_I_eq`, `isImagAxisPos_E4`,
  `isImagAxisPos_discriminant`, `discriminant_imagAxis_lt_exp`: Eisenstein and discriminant API.
- `normalizedDerivOfComplex_discriminant`, `serreDerivative_discriminant`,
  `serreDerivative_discriminant_mul`, `iteratedSerreDerivative`: discriminant derivative identities
  and `r`-fold Serre derivative `∂_k^r F`.

## Source correspondence

- Adapted from `arXiv:2406.14659v1`, Sections 2.1, 2.3, and 6.3 (Lemma 6.7, Eq. (67)), and
  Appendix B.1 (Eqs. (81) and (82)).
-/

public section

open UpperHalfPlane hiding I σ
open Real Complex Filter Topology Asymptotics ArithmeticFunction Derivative
open scoped MatrixGroups ModularForm Manifold

namespace Papers.arxiv_2406_14659

/-! ### 1. Imaginary-Axis Parameterization, Positivity Cones, and Decay at Infinity -/

section ImagAxis

/-- Point `i * t` on the positive imaginary axis of `ℍ` for `0 < t`. -/
@[nolint defsWithUnderscore]
def imagAxis (t : ℝ) (ht : 0 < t) : ℍ :=
  ⟨Complex.I * t, by simpa using ht⟩

theorem imagAxis_def (t : ℝ) (ht : 0 < t) :
    imagAxis t ht = ⟨Complex.I * t, by simpa using ht⟩ := by rfl

@[simp, norm_cast]
theorem coe_imagAxis (t : ℝ) (ht : 0 < t) : (imagAxis t ht : ℂ) = Complex.I * t := by rfl

@[simp]
theorem imagAxis_im (t : ℝ) (ht : 0 < t) : (imagAxis t ht).im = t := by
  simp [UpperHalfPlane.im]

@[simp]
theorem imagAxis_re (t : ℝ) (ht : 0 < t) : (imagAxis t ht).re = 0 := by
  simp [UpperHalfPlane.re]

@[simp]
theorem imagAxis_one : imagAxis 1 one_pos = UpperHalfPlane.I := by
  ext; simp

@[simp]
theorem imagAxis_inj {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    imagAxis t₁ ht₁ = imagAxis t₂ ht₂ ↔ t₁ = t₂ :=
  ⟨fun h ↦ by simpa using congrArg UpperHalfPlane.im h, fun h ↦ by subst h; rfl⟩

/-- Inversion `S` acts on the imaginary axis by `t ↦ 1 / t`. -/
theorem S_smul_imagAxis (t : ℝ) (ht : 0 < t) :
    ModularGroup.S • imagAxis t ht = imagAxis (1 / t) (one_div_pos.mpr ht) := by
  ext
  rw [ModularGroup.coe_S_smul, coe_imagAxis, coe_imagAxis]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  push_cast
  field_simp
  linear_combination -Complex.I_mul_I

/-- As `t → +∞`, `imagAxis t _` tends to `atImInfty`. -/
theorem tendsto_imagAxis_atImInfty :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then imagAxis t ht else UpperHalfPlane.I)
      atTop atImInfty := by
  rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
  refine tendsto_id.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp [ht]

/-- A function on `ℍ` is positive on the imaginary axis if its value at every `i * t` (`t > 0`)
is a strictly positive real number. -/
@[expose, nolint defsWithUnderscore]
def IsImagAxisPos (F : ℍ → ℂ) : Prop :=
  ∀ t : ℝ, (ht : 0 < t) → ∃ x : ℝ, 0 < x ∧ F (imagAxis t ht) = x

theorem isImagAxisPos_def (F : ℍ → ℂ) :
    IsImagAxisPos F = ∀ t : ℝ, (ht : 0 < t) → ∃ x : ℝ, 0 < x ∧ F (imagAxis t ht) = x := rfl

@[simp, grind =]
theorem isImagAxisPos_iff (F : ℍ → ℂ) :
    IsImagAxisPos F ↔ ∀ t : ℝ, (ht : 0 < t) → ∃ x : ℝ, 0 < x ∧ F (imagAxis t ht) = x :=
  Iff.rfl

/-- A function on `ℍ` is nonnegative on the imaginary axis if its value at every `i * t` (`t > 0`)
is a nonnegative real number. -/
@[expose, nolint defsWithUnderscore]
def IsImagAxisNonneg (F : ℍ → ℂ) : Prop :=
  ∀ t : ℝ, (ht : 0 < t) → ∃ x : ℝ, 0 ≤ x ∧ F (imagAxis t ht) = x

theorem isImagAxisNonneg_def (F : ℍ → ℂ) :
    IsImagAxisNonneg F = ∀ t : ℝ, (ht : 0 < t) → ∃ x : ℝ, 0 ≤ x ∧ F (imagAxis t ht) = x := rfl

@[simp, grind =]
theorem isImagAxisNonneg_iff (F : ℍ → ℂ) :
    IsImagAxisNonneg F ↔ ∀ t : ℝ, (ht : 0 < t) → ∃ x : ℝ, 0 ≤ x ∧ F (imagAxis t ht) = x :=
  Iff.rfl

theorem IsImagAxisPos.nonneg {F : ℍ → ℂ} (hF : IsImagAxisPos F) : IsImagAxisNonneg F :=
  fun t ht ↦ let ⟨x, hx, hFx⟩ := hF t ht; ⟨x, hx.le, hFx⟩

theorem IsImagAxisPos.ne_zero {F : ℍ → ℂ} (hF : IsImagAxisPos F) (t : ℝ) (ht : 0 < t) :
    F (imagAxis t ht) ≠ 0 := by
  obtain ⟨x, hx, hFx⟩ := hF t ht; rw [hFx]; exact Complex.ofReal_ne_zero.mpr hx.ne'

theorem IsImagAxisPos.im_eq_zero {F : ℍ → ℂ} (hF : IsImagAxisPos F) (t : ℝ) (ht : 0 < t) :
    (F (imagAxis t ht)).im = 0 := by
  obtain ⟨x, _, hFx⟩ := hF t ht; rw [hFx, Complex.ofReal_im]

theorem IsImagAxisPos.re_pos {F : ℍ → ℂ} (hF : IsImagAxisPos F) (t : ℝ) (ht : 0 < t) :
    0 < (F (imagAxis t ht)).re := by
  obtain ⟨x, hx, hFx⟩ := hF t ht; rwa [hFx, Complex.ofReal_re]

theorem IsImagAxisNonneg.im_eq_zero {F : ℍ → ℂ} (hF : IsImagAxisNonneg F) (t : ℝ) (ht : 0 < t) :
    (F (imagAxis t ht)).im = 0 := by
  obtain ⟨x, _, hFx⟩ := hF t ht; rw [hFx, Complex.ofReal_im]

theorem IsImagAxisNonneg.re_nonneg {F : ℍ → ℂ} (hF : IsImagAxisNonneg F) (t : ℝ) (ht : 0 < t) :
    0 ≤ (F (imagAxis t ht)).re := by
  obtain ⟨x, hx, hFx⟩ := hF t ht; rwa [hFx, Complex.ofReal_re]

theorem isImagAxisPos_const {c : ℝ} (hc : 0 < c) : IsImagAxisPos (fun _ : ℍ ↦ (c : ℂ)) :=
  fun _ _ ↦ ⟨c, hc, rfl⟩

theorem isImagAxisNonneg_zero : IsImagAxisNonneg (0 : ℍ → ℂ) :=
  fun _ _ ↦ ⟨0, le_rfl, rfl⟩

theorem isImagAxisNonneg_const {c : ℝ} (hc : 0 ≤ c) : IsImagAxisNonneg (fun _ : ℍ ↦ (c : ℂ)) :=
  fun _ _ ↦ ⟨c, hc, rfl⟩

theorem IsImagAxisPos.add {F G : ℍ → ℂ} (hF : IsImagAxisPos F) (hG : IsImagAxisPos G) :
    IsImagAxisPos (F + G) := fun t ht ↦
  let ⟨x, hx, hFx⟩ := hF t ht; let ⟨y, hy, hGy⟩ := hG t ht
  ⟨x + y, add_pos hx hy, by simp [hFx, hGy]⟩

theorem IsImagAxisPos.add_nonneg {F G : ℍ → ℂ} (hF : IsImagAxisPos F) (hG : IsImagAxisNonneg G) :
    IsImagAxisPos (F + G) := fun t ht ↦
  let ⟨x, hx, hFx⟩ := hF t ht; let ⟨y, hy, hGy⟩ := hG t ht
  ⟨x + y, add_pos_of_pos_of_nonneg hx hy, by simp [hFx, hGy]⟩

theorem IsImagAxisNonneg.add_pos {F G : ℍ → ℂ} (hF : IsImagAxisNonneg F) (hG : IsImagAxisPos G) :
    IsImagAxisPos (F + G) := add_comm F G ▸ hG.add_nonneg hF

theorem IsImagAxisPos.mul {F G : ℍ → ℂ} (hF : IsImagAxisPos F) (hG : IsImagAxisPos G) :
    IsImagAxisPos (F * G) := fun t ht ↦
  let ⟨x, hx, hFx⟩ := hF t ht; let ⟨y, hy, hGy⟩ := hG t ht
  ⟨x * y, mul_pos hx hy, by simp [hFx, hGy]⟩

theorem IsImagAxisPos.const_smul {c : ℝ} (hc : 0 < c) {F : ℍ → ℂ} (hF : IsImagAxisPos F) :
    IsImagAxisPos (c • F) := fun t ht ↦
  let ⟨x, hx, hFx⟩ := hF t ht; ⟨c * x, mul_pos hc hx, by simp [Complex.real_smul, hFx]⟩

theorem IsImagAxisPos.pow {F : ℍ → ℂ} (hF : IsImagAxisPos F) (n : ℕ) :
    IsImagAxisPos (F ^ n) := fun t ht ↦
  let ⟨x, hx, hFx⟩ := hF t ht; ⟨x ^ n, pow_pos hx n, by simp [hFx]⟩

theorem IsImagAxisPos.inv {F : ℍ → ℂ} (hF : IsImagAxisPos F) : IsImagAxisPos F⁻¹ := fun t ht ↦
  let ⟨x, hx, hFx⟩ := hF t ht; ⟨x⁻¹, inv_pos.mpr hx, by simp [hFx]⟩

theorem IsImagAxisPos.div {F G : ℍ → ℂ} (hF : IsImagAxisPos F) (hG : IsImagAxisPos G) :
    IsImagAxisPos (F / G) := fun t ht ↦
  let ⟨x, hx, hFx⟩ := hF t ht; let ⟨y, hy, hGy⟩ := hG t ht
  ⟨x / y, div_pos hx hy, by simp [hFx, hGy]⟩

theorem IsImagAxisNonneg.add {F G : ℍ → ℂ} (hF : IsImagAxisNonneg F) (hG : IsImagAxisNonneg G) :
    IsImagAxisNonneg (F + G) := fun t ht ↦
  let ⟨x, hx, hFx⟩ := hF t ht; let ⟨y, hy, hGy⟩ := hG t ht
  ⟨x + y, add_nonneg hx hy, by simp [hFx, hGy]⟩

theorem IsImagAxisNonneg.mul {F G : ℍ → ℂ} (hF : IsImagAxisNonneg F) (hG : IsImagAxisNonneg G) :
    IsImagAxisNonneg (F * G) := fun t ht ↦
  let ⟨x, hx, hFx⟩ := hF t ht; let ⟨y, hy, hGy⟩ := hG t ht
  ⟨x * y, mul_nonneg hx hy, by simp [hFx, hGy]⟩

theorem IsImagAxisNonneg.const_smul {c : ℝ} (hc : 0 ≤ c) {F : ℍ → ℂ}
    (hF : IsImagAxisNonneg F) : IsImagAxisNonneg (c • F) := fun t ht ↦
  let ⟨x, hx, hFx⟩ := hF t ht; ⟨c * x, mul_nonneg hc hx, by simp [Complex.real_smul, hFx]⟩

theorem IsImagAxisNonneg.pow {F : ℍ → ℂ} (hF : IsImagAxisNonneg F) (n : ℕ) :
    IsImagAxisNonneg (F ^ n) := fun t ht ↦
  let ⟨x, hx, hFx⟩ := hF t ht; ⟨x ^ n, pow_nonneg hx n, by simp [hFx]⟩

theorem IsImagAxisNonneg.inv {F : ℍ → ℂ} (hF : IsImagAxisNonneg F) :
    IsImagAxisNonneg F⁻¹ := fun t ht ↦
  let ⟨x, hx, hFx⟩ := hF t ht; ⟨x⁻¹, inv_nonneg.mpr hx, by simp [hFx]⟩

theorem IsImagAxisNonneg.div {F G : ℍ → ℂ} (hF : IsImagAxisNonneg F) (hG : IsImagAxisNonneg G) :
    IsImagAxisNonneg (F / G) := fun t ht ↦
  let ⟨x, hx, hFx⟩ := hF t ht; let ⟨y, hy, hGy⟩ := hG t ht
  ⟨x / y, div_nonneg hx hy, by simp [hFx, hGy]⟩

/-- Any function on `ℍ` with exponential decay `O(exp (-c * im z))` (`c > 0`) at `i∞` satisfies
`(z.im : ℂ) ^ m * F z → 0` at `i∞` for every `m : ℕ`. -/
theorem tendsto_im_pow_mul_atImInfty_of_isBigO_exp {F : ℍ → ℂ} {c : ℝ} (hc : 0 < c)
    (hF : F =O[atImInfty] fun z : ℍ ↦ Real.exp (-c * z.im)) (m : ℕ) :
    Tendsto (fun z : ℍ ↦ (z.im : ℂ) ^ m * F z) atImInfty (𝓝 0) := by
  have him : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have hpow : (fun z : ℍ ↦ (z.im : ℂ) ^ m) =O[atImInfty] fun z : ℍ ↦ z.im ^ m :=
    IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by simp [Real.norm_of_nonneg z.im_pos.le])
  have hmul : (fun z : ℍ ↦ (z.im : ℂ) ^ m * F z) =O[atImInfty]
      fun z : ℍ ↦ z.im ^ m * Real.exp (-c * z.im) := hpow.mul hF
  have hlim : Tendsto (fun t : ℝ ↦ t ^ m * Real.exp (-c * t)) atTop (𝓝 0) := by
    have hcomp := (tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp (tendsto_id.const_mul_atTop hc)
    have h1 : Tendsto (fun t : ℝ ↦ (c * t) ^ m * Real.exp (-c * t)) atTop (𝓝 0) := by
      simpa [Function.comp_def, neg_mul] using hcomp
    have h2 : (fun t : ℝ ↦ t ^ m * Real.exp (-c * t)) =
        fun t : ℝ ↦ c⁻¹ ^ m * ((c * t) ^ m * Real.exp (-c * t)) := by
      ext t
      have hm : c⁻¹ ^ m * (c * t) ^ m = t ^ m := by
        rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      rw [← mul_assoc, hm]
    rw [h2]; simpa using h1.const_mul (c⁻¹ ^ m)
  exact hmul.trans_tendsto (hlim.comp him)

/-- Every cusp form `f` on an arithmetic subgroup satisfies `(z.im : ℂ) ^ m * f z → 0` at `i∞`
for every `m : ℕ`. -/
theorem tendsto_im_pow_mul_cuspForm_atImInfty {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {k : ℤ} (f : CuspForm Γ k) (m : ℕ) :
    Tendsto (fun z : ℍ ↦ (z.im : ℂ) ^ m * f z) atImInfty (𝓝 0) := by
  obtain ⟨c, hc, hO⟩ := CuspFormClass.exp_decay_atImInfty' f
  exact tendsto_im_pow_mul_atImInfty_of_isBigO_exp hc hO m

/-- Product of an exponentially decaying function with a function bounded at `i∞` decays
exponentially at `i∞`. -/
theorem isBigO_exp_mul_of_isBoundedAtImInfty {F G : ℍ → ℂ} {c : ℝ}
    (hF : F =O[atImInfty] fun z : ℍ ↦ Real.exp (-c * z.im)) (hG : IsBoundedAtImInfty G) :
    (F * G) =O[atImInfty] fun z : ℍ ↦ Real.exp (-c * z.im) :=
  (hF.mul hG).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by simp)

/-- Identity principle along the positive imaginary axis: if `F : ℍ → ℂ` is holomorphic and
vanishes at `imagAxis t ht` for all sufficiently large `t`, then `F = 0`. -/
theorem eq_zero_of_mdiff_of_imagAxis_atTop {F : ℍ → ℂ} (hF : MDiff F)
    (hzero : ∀ᶠ t : ℝ in atTop, ∃ ht : 0 < t, F (imagAxis t ht) = 0) : F = 0 := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp hzero
  obtain ⟨M, hMT, _⟩ : ∃ M : ℝ, T ≤ M ∧ 1 ≤ M := ⟨max T 1, le_max_left T 1, le_max_right T 1⟩
  have hM0 : 0 < M + 1 := by positivity
  set z₀ : ℂ := Complex.I * (M + 1)
  have hz₀ : z₀ ∈ upperHalfPlaneSet := by simpa [z₀] using hM0
  have han : AnalyticOnNhd ℂ (F ∘ ofComplex) upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff.mp hF).analyticOnNhd isOpen_upperHalfPlaneSet
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, (F ∘ ofComplex) z = 0 := by
    rw [frequently_nhdsWithin_iff, (Metric.nhds_basis_ball (x := z₀)).frequently_iff]
    intro ε hε
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = M + 1 + ε / 2 := ⟨_, rfl⟩
    have hu_pos : 0 < u := by linarith
    have hu_T : T ≤ u := hMT.trans (by linarith)
    refine ⟨Complex.I * (u : ℂ), ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, show Complex.I * (u : ℂ) - z₀ = Complex.I * (ε / 2) by
        simp only [z₀, hu]; push_cast; ring, norm_mul, Complex.norm_I, one_mul,
        norm_div, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg hε.le]
      linarith
    · obtain ⟨hu', hFu⟩ := hT u hu_T
      rw [Function.comp_apply, ofComplex_apply_of_im_pos (by simpa using hu_pos)]
      convert hFu using 2
      ext; simp
    · intro heq
      have him := congrArg Complex.im (Set.mem_singleton_iff.mp heq)
      simp only [z₀, hu, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.add_re, Complex.one_re, Complex.div_ofNat_re, zero_mul, one_mul, zero_add] at him
      linarith
  have heq := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hz₀ hfreq
  ext z
  have hz := heq z.2
  rwa [Function.comp_apply, ofComplex_apply] at hz

end ImagAxis

/-! ### 2. Eisenstein Series and Modular Discriminant -/

section EisensteinAndDiscriminant

/-- Exponential parameter `exp(2πi(it)) = exp(-2πt)` on the imaginary axis. -/
theorem cexp_two_pi_I_imagAxis (t : ℝ) (ht : 0 < t) :
    Complex.exp (2 * Real.pi * Complex.I * (imagAxis t ht : ℂ)) =
      (Real.exp (-2 * Real.pi * t) : ℂ) := by
  rw [coe_imagAxis, Complex.ofReal_exp]
  congr 1; push_cast; linear_combination 2 * Real.pi * t * Complex.I_mul_I

/-- Half-exponential parameter `exp(πi(it)) = exp(-πt)` on the imaginary axis. -/
theorem cexp_pi_I_imagAxis (t : ℝ) (ht : 0 < t) :
    Complex.exp (Real.pi * Complex.I * (imagAxis t ht : ℂ)) =
      (Real.exp (-Real.pi * t) : ℂ) := by
  rw [coe_imagAxis, Complex.ofReal_exp]
  congr 1; push_cast; linear_combination Real.pi * t * Complex.I_mul_I

/-- Summability of `σ k n * q ^ n` over `n : ℕ+` on `ℍ` for `k ≥ 1`. -/
theorem summable_sigma_mul_cexp_pnat {k : ℕ} (hk : 1 ≤ k) (z : ℍ) :
    Summable fun n : ℕ+ ↦
      (ArithmeticFunction.sigma k n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z) ^ (n : ℕ) := by
  have h := EisensteinSeries.summable_sigma_mul_cexp_pow (k := k + 1) (by omega) z
  refine (h.comp_injective PNat.coe_injective).congr fun n ↦ ?_
  simp

/-- `q`-expansion of `E₂` on `ℍ`. -/
theorem E2_eq_tsum (z : ℍ) :
    EisensteinSeries.E2 z =
      1 - 24 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * z) ^ (n : ℕ) :=
  EisensteinSeries.E2_eq_tsum_cexp z

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  have h := sum_bernoulli 5
  have hc52 : (Nat.choose 5 2 : ℚ) = 10 := by decide
  norm_num [Finset.sum_range_succ, bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide),
    hc52] at h
  linarith

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  have hc72 : (Nat.choose 7 2 : ℚ) = 21 := by decide
  have hc74 : (Nat.choose 7 4 : ℚ) = 35 := by decide
  norm_num [Finset.sum_range_succ, bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide), bernoulli_four_eq, hc72, hc74] at h
  linarith

/-- `q`-expansion of `E₄` on `ℍ`. -/
theorem E4_eq_tsum (z : ℍ) :
    ModularForm.E₄ z =
      1 + 240 * ∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * z) ^ (n : ℕ) := by
  have h := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) (by decide) z
  have hb4 : -(2 * (4 : ℂ) / (bernoulli 4 : ℂ)) = 240 := by rw [bernoulli_four_eq]; norm_num
  have h1 : (ModularForm.E₄ z : ℂ) = ModularForm.E (by simp : 3 ≤ 4) z := rfl
  rw [h1, h]
  simp only [Nat.reduceSub, Nat.cast_ofNat, zpow_natCast]
  rw [sub_eq_add_neg, ← neg_mul, hb4]

/-- `q`-expansion of `E₆` on `ℍ`. -/
theorem E6_eq_tsum (z : ℍ) :
    ModularForm.E₆ z =
      1 - 504 * ∑' n : ℕ+, (ArithmeticFunction.sigma 5 n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * z) ^ (n : ℕ) := by
  have h := EisensteinSeries.q_expansion_bernoulli (k := 6) (by norm_num) (by decide) z
  have hb6 : (2 * (6 : ℂ) / (bernoulli 6 : ℂ)) = 504 := by rw [bernoulli_six_eq]; norm_num
  have h1 : (ModularForm.E₆ z : ℂ) = ModularForm.E (by simp : 3 ≤ 6) z := rfl
  rw [h1, h]
  simp only [Nat.reduceSub, Nat.cast_ofNat, zpow_natCast, hb6]

/-- The modular discriminant `Δ` equals `η ^ 24` on `ℍ`. -/
theorem discriminant_eq_eta_pow (z : ℍ) :
    ModularForm.discriminant z = ModularForm.eta z ^ 24 := rfl

/-- Infinite product `q`-expansion of `Δ(z) = q ∏_{n ≥ 1} (1 - q^n)^{24}`. -/
theorem discriminant_eq_q_prod (z : ℍ) :
    ModularForm.discriminant z = Complex.exp (2 * Real.pi * Complex.I * z) *
      ∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * z) ^ (n + 1)) ^ 24 := by
  simpa [Function.Periodic.qParam, ModularForm.eta_q] using ModularForm.discriminant_eq_q_prod z

private lemma sigma_isBigO_pow (k : ℕ) :
    (fun n : ℕ ↦ match n with
      | 0 => (0 : ℂ)
      | m + 1 => (ArithmeticFunction.sigma k (⟨m + 1, Nat.succ_pos m⟩ : ℕ+) : ℂ)) =O[atTop]
      fun n : ℕ ↦ (n ^ (k + 1) : ℝ) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
  rcases n with _ | m
  · simp
  · simp only [one_mul, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg (m + 1)) _)]
    exact_mod_cast ArithmeticFunction.sigma_le_pow_succ k (m + 1)

private lemma normalizedDerivOfComplex_eisenstein_linear (k : ℕ) (a b : ℂ) {F : ℍ → ℂ}
    (hFmd : MDiff F) (hb : b ≠ 0)
    (hF : ∀ w : ℍ, F w = a + b * ∑' n : ℕ+, (ArithmeticFunction.sigma k n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * w) ^ (n : ℕ)) (z : ℍ) :
    D F z = b * ∑' n : ℕ+, (n * ArithmeticFunction.sigma k n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * z) ^ (n : ℕ) := by
  let S : ℍ → ℂ := fun w ↦ ∑' n : ℕ+,
    (ArithmeticFunction.sigma k n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * w) ^ (n : ℕ)
  have heq : F = (fun _ : ℍ ↦ a) + b • S := by ext w; exact hF w
  have hmd : MDiff S := by
    have hsub : S = b⁻¹ • (F - fun _ : ℍ ↦ a) := by
      ext w; simp [S, hF w, hb]
    rw [hsub]; exact (hFmd.sub mdifferentiable_const).const_smul _
  rw [heq, normalizedDerivOfComplex_add _ _ mdifferentiable_const (hmd.const_smul _),
    normalizedDerivOfComplex_const, normalizedDerivOfComplex_smul _ _ hmd]
  simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_add]
  rw [normalizedDerivOfComplex_pnat_tsum (c := fun n : ℕ+ ↦ (ArithmeticFunction.sigma k n : ℂ))
    (sigma_isBigO_pow k) z]

/-- Termwise normalized derivative of `E₂`:
`D E₂(z) = -24 ∑_{n ≥ 1} n σ₁(n) q^n`. -/
theorem normalizedDerivOfComplex_E2_eq_tsum (z : ℍ) :
    D EisensteinSeries.E2 z = -24 * ∑' n : ℕ+,
      (n * ArithmeticFunction.sigma 1 n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * z) ^ (n : ℕ) :=
  normalizedDerivOfComplex_eisenstein_linear 1 1 (-24) E2_mdifferentiable (by norm_num)
    (fun w ↦ by rw [E2_eq_tsum w, sub_eq_add_neg, neg_mul]) z

/-- Termwise normalized derivative of `E₄`:
`D E₄(z) = 240 ∑_{n ≥ 1} n σ₃(n) q^n`. -/
theorem normalizedDerivOfComplex_E4_eq_tsum (z : ℍ) :
    D ModularForm.E₄ z = 240 * ∑' n : ℕ+,
      (n * ArithmeticFunction.sigma 3 n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * z) ^ (n : ℕ) :=
  normalizedDerivOfComplex_eisenstein_linear 3 1 240 ModularForm.E₄.holo' (by norm_num)
    E4_eq_tsum z

/-- Termwise normalized derivative of `E₆`:
`D E₆(z) = -504 ∑_{n ≥ 1} n σ₅(n) q^n`. -/
theorem normalizedDerivOfComplex_E6_eq_tsum (z : ℍ) :
    D ModularForm.E₆ z = -504 * ∑' n : ℕ+,
      (n * ArithmeticFunction.sigma 5 n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * z) ^ (n : ℕ) :=
  normalizedDerivOfComplex_eisenstein_linear 5 1 (-504) ModularForm.E₆.holo' (by norm_num)
    (fun w ↦ by
      have hw : (ModularForm.E₆ : ℍ → ℂ) w = _ := E6_eq_tsum w
      change (ModularForm.E₆ : ℍ → ℂ) w = _
      rw [hw, sub_eq_add_neg, neg_mul]) z

/-- Weight-`2` slash transformation of `E₂` under `S`:
`(E₂ ∣₂ S)(z) = E₂(z) - 6 i / (π z)`. -/
theorem E2_slash_S (z : ℍ) :
    (EisensteinSeries.E2 ∣[(2 : ℤ)] ModularGroup.S) z =
      EisensteinSeries.E2 z - 6 * Complex.I / (Real.pi * z) := by
  have h := congrFun (EisensteinSeries.E2_slash_action ModularGroup.S) z
  rw [Pi.sub_apply, Pi.smul_apply, EisensteinSeries.D2_S, riemannZeta_two, smul_eq_mul] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  rw [h]; field_simp

/-- General imaginary-axis `S`-inversion formula from `(F ∣_k S)(z) = c G(z)`. -/
theorem imagAxis_inv_of_slash_S {F G : ℍ → ℂ} {k : ℤ} (c : ℂ)
    (hS : ∀ z : ℍ, (F ∣[k] ModularGroup.S) z = c * G z) (t : ℝ) (ht : 0 < t) :
    F (imagAxis (1 / t) (one_div_pos.mpr ht)) =
      c * (Complex.I * t) ^ k * G (imagAxis t ht) := by
  have h := hS (imagAxis t ht)
  rw [ModularForm.SL_slash_apply, S_smul_imagAxis, ModularGroup.denom_S, coe_imagAxis] at h
  have hinv : (Complex.I * (t : ℂ)) ^ k * (Complex.I * (t : ℂ)) ^ (-k) = 1 := by
    rw [← zpow_add₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')),
      add_neg_cancel, zpow_zero]
  calc F (imagAxis (1 / t) (one_div_pos.mpr ht))
      = F (imagAxis (1 / t) (one_div_pos.mpr ht)) *
          ((Complex.I * t) ^ (-k) * (Complex.I * t) ^ k) := by
        rw [mul_comm _ ((Complex.I * t) ^ k), hinv, mul_one]
    _ = (F (imagAxis (1 / t) (one_div_pos.mpr ht)) * (Complex.I * t) ^ (-k)) *
          (Complex.I * t) ^ k := by ring
    _ = (c * G (imagAxis t ht)) * (Complex.I * t) ^ k := by rw [h]
    _ = c * (Complex.I * t) ^ k * G (imagAxis t ht) := by ring

/-- Imaginary-axis `S`-inversion of `E₂`:
`E₂(i / t) = -t² E₂(i t) + 6 t / π` for `t > 0`. -/
theorem E2_imagAxis_inv (t : ℝ) (ht : 0 < t) :
    EisensteinSeries.E2 (imagAxis (1 / t) (one_div_pos.mpr ht)) =
      -(t : ℂ) ^ 2 * EisensteinSeries.E2 (imagAxis t ht) + 6 * (t : ℂ) / Real.pi := by
  have h := E2_slash_S (imagAxis t ht)
  rw [ModularForm.SL_slash_apply, S_smul_imagAxis, ModularGroup.denom_S, coe_imagAxis] at h
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : (Complex.I * (t : ℂ)) ^ (-(2 : ℤ)) = -((t : ℂ) ^ 2)⁻¹ := by
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, mul_pow, Complex.I_sq]; ring
  rw [hsq] at h
  have h1 : -((t : ℂ) ^ 2)⁻¹ * EisensteinSeries.E2 (imagAxis (1 / t) (one_div_pos.mpr ht)) =
      EisensteinSeries.E2 (imagAxis t ht) - 6 / (Real.pi * t) := by
    calc -((t : ℂ) ^ 2)⁻¹ * EisensteinSeries.E2 (imagAxis (1 / t) (one_div_pos.mpr ht))
        = EisensteinSeries.E2 (imagAxis (1 / t) (one_div_pos.mpr ht)) * -((t : ℂ) ^ 2)⁻¹ :=
          mul_comm _ _
      _ = EisensteinSeries.E2 (imagAxis t ht) - 6 * Complex.I / (Real.pi * (Complex.I * t)) := h
      _ = EisensteinSeries.E2 (imagAxis t ht) - 6 / (Real.pi * t) := by congr 1; field_simp
  calc EisensteinSeries.E2 (imagAxis (1 / t) (one_div_pos.mpr ht))
      = -(t : ℂ) ^ 2 * (-((t : ℂ) ^ 2)⁻¹ *
          EisensteinSeries.E2 (imagAxis (1 / t) (one_div_pos.mpr ht))) := by field_simp
    _ = -(t : ℂ) ^ 2 * (EisensteinSeries.E2 (imagAxis t ht) - 6 / (Real.pi * t)) := by rw [h1]
    _ = -(t : ℂ) ^ 2 * EisensteinSeries.E2 (imagAxis t ht) + 6 * (t : ℂ) / Real.pi := by
        field_simp; ring

/-- Imaginary-axis `S`-inversion of `E₄`: `E₄(i / t) = t⁴ E₄(i t)` for `t > 0`. -/
theorem E4_imagAxis_inv (t : ℝ) (ht : 0 < t) :
    ModularForm.E₄ (imagAxis (1 / t) (one_div_pos.mpr ht)) =
      (t : ℂ) ^ 4 * ModularForm.E₄ (imagAxis t ht) := by
  have hS : ((ModularForm.E₄ : ℍ → ℂ) ∣[(4 : ℤ)] ModularGroup.S) = ModularForm.E₄ :=
    ModularForm.E₄.slash_action_eq' _ ⟨ModularGroup.S, rfl⟩
  have h := imagAxis_inv_of_slash_S (1 : ℂ) (fun z ↦ by simpa using congrFun hS z) t ht
  have h4 : (Complex.I * (t : ℂ)) ^ (4 : ℤ) = (t : ℂ) ^ 4 := by
    rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, mul_pow, Complex.I_pow_four, one_mul]
  rw [h, h4, one_mul]

/-- Imaginary-axis `S`-inversion of `E₆`: `E₆(i / t) = -t⁶ E₆(i t)` for `t > 0`. -/
theorem E6_imagAxis_inv (t : ℝ) (ht : 0 < t) :
    ModularForm.E₆ (imagAxis (1 / t) (one_div_pos.mpr ht)) =
      -(t : ℂ) ^ 6 * ModularForm.E₆ (imagAxis t ht) := by
  have hS : ((ModularForm.E₆ : ℍ → ℂ) ∣[(6 : ℤ)] ModularGroup.S) = ModularForm.E₆ :=
    ModularForm.E₆.slash_action_eq' _ ⟨ModularGroup.S, rfl⟩
  have h := imagAxis_inv_of_slash_S (1 : ℂ) (fun z ↦ by simpa using congrFun hS z) t ht
  have h6 : (Complex.I * (t : ℂ)) ^ (6 : ℤ) = -(t : ℂ) ^ 6 := by
    rw [show (6 : ℤ) = (6 : ℕ) from rfl, zpow_natCast, mul_pow,
      show Complex.I ^ 6 = Complex.I ^ 4 * Complex.I ^ 2 by ring, Complex.I_pow_four,
      Complex.I_sq]
    ring
  rw [h, h6, one_mul]

/-- Imaginary-axis `S`-inversion of `Δ`: `Δ(i / t) = t¹² Δ(i t)` for `t > 0`. -/
theorem discriminant_imagAxis_inv (t : ℝ) (ht : 0 < t) :
    ModularForm.discriminant (imagAxis (1 / t) (one_div_pos.mpr ht)) =
      (t : ℂ) ^ 12 * ModularForm.discriminant (imagAxis t ht) := by
  have h := imagAxis_inv_of_slash_S (1 : ℂ)
    (fun z ↦ by simpa using congrFun ModularForm.discriminant_S_invariant z) t ht
  have h12 : (Complex.I * (t : ℂ)) ^ (12 : ℤ) = (t : ℂ) ^ 12 := by
    rw [show (12 : ℤ) = (12 : ℕ) from rfl, zpow_natCast, mul_pow,
      show Complex.I ^ 12 = (Complex.I ^ 4) ^ 3 by ring, Complex.I_pow_four, one_pow, one_mul]
  rw [h, h12, one_mul]

/-- Lemniscatic special value `E₂(i) = 3 / π`. -/
theorem E2_I_eq : EisensteinSeries.E2 UpperHalfPlane.I = 3 / Real.pi := by
  have h := E2_imagAxis_inv 1 one_pos
  have h1 : imagAxis (1 / 1 : ℝ) (one_div_pos.mpr one_pos) = UpperHalfPlane.I := by
    ext; simp
  rw [h1, imagAxis_one] at h
  simp only [Complex.ofReal_one] at h
  linear_combination (1 / 2 : ℂ) * h

/-- Vanishing of `E₆(i) = 0`. -/
theorem E6_I_eq : (ModularForm.E₆ UpperHalfPlane.I : ℂ) = 0 := by
  have h := E6_imagAxis_inv 1 one_pos
  have h1 : imagAxis (1 / 1 : ℝ) (one_div_pos.mpr one_pos) = UpperHalfPlane.I := by
    ext; simp
  rw [h1, imagAxis_one] at h
  simp only [Complex.ofReal_one] at h
  linear_combination (1 / 2 : ℂ) * h

private lemma pnat_tsum_norm_le_of_norm_le {c : ℕ+ → ℂ} {l : ℕ}
    (hc : ∀ n : ℕ+, ‖c n‖ ≤ ((n : ℕ) : ℝ) ^ l) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {q : ℂ} (hqr : ‖q‖ ≤ r) :
    ‖∑' n : ℕ+, c n * q ^ (n : ℕ)‖ ≤ ((∑' n : ℕ, (n : ℝ) ^ l * r ^ n) / r) * ‖q‖ := by
  let c₀ : ℕ → ℂ := fun n ↦ match n with | 0 => 0 | k + 1 => c ⟨k + 1, Nat.succ_pos k⟩
  have hc₀ : ∀ n : ℕ+, c₀ n = c n := by
    rintro ⟨_ | k, hk⟩
    · exact absurd hk (lt_irrefl 0)
    · rfl
  have hsum0 : Summable fun n : ℕ ↦ (n : ℝ) ^ l * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one l (by simpa [Real.norm_of_nonneg hr0.le] using hr1)
  have hbound : ∀ n : ℕ, ‖c₀ n * q ^ n‖ ≤ ((n : ℝ) ^ l * r ^ n) * (‖q‖ / r) := by
    rintro (_ | m)
    · simp only [c₀, zero_mul, norm_zero]; positivity
    · change ‖c ⟨m + 1, Nat.succ_pos m⟩ * q ^ (m + 1)‖ ≤ _
      rw [norm_mul, norm_pow, pow_succ, pow_succ (r : ℝ) m]
      have h1 : ‖c ⟨m + 1, Nat.succ_pos m⟩‖ ≤ ((m + 1 : ℕ) : ℝ) ^ l :=
        hc ⟨m + 1, Nat.succ_pos m⟩
      have h2 : ‖q‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg q) hqr m
      have h3 : (((m + 1 : ℕ) : ℝ) ^ l * (r ^ m * r)) * (‖q‖ / r) =
          ((m + 1 : ℕ) : ℝ) ^ l * r ^ m * ‖q‖ := by field_simp
      rw [h3, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (pow_nonneg (norm_nonneg q) m)
        (by positivity)) (norm_nonneg q)
  have hsum_q : Summable fun n : ℕ ↦ ((n : ℝ) ^ l * r ^ n) * (‖q‖ / r) :=
    hsum0.mul_right (‖q‖ / r)
  have hsum_z : Summable fun n : ℕ ↦ ‖c₀ n * q ^ n‖ :=
    hsum_q.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  have htsum_eq : (∑' n : ℕ+, c n * q ^ (n : ℕ)) = ∑' n : ℕ, c₀ n * q ^ n :=
    (tsum_congr fun n : ℕ+ ↦ by rw [hc₀ n]).trans
      (tsum_pnat_eq_tsum_of_zero (g := fun n ↦ c₀ n * q ^ n) (by simp [c₀]) hsum_z.of_norm)
  rw [htsum_eq]
  calc ‖∑' n : ℕ, c₀ n * q ^ n‖
      ≤ ∑' n : ℕ, ‖c₀ n * q ^ n‖ := norm_tsum_le_tsum_norm hsum_z
    _ ≤ ∑' n : ℕ, ((n : ℝ) ^ l * r ^ n) * (‖q‖ / r) := hsum_z.tsum_le_tsum hbound hsum_q
    _ = ((∑' n : ℕ, (n : ℝ) ^ l * r ^ n) / r) * ‖q‖ := by rw [tsum_mul_right]; ring

/-- Exponential decay `O(exp(-2π Im(z)))` at `i∞` for polynomially bounded `q`-series. -/
theorem isBigO_exp_of_pnat_tsum {c : ℕ+ → ℂ} {l : ℕ}
    (hc : ∀ n : ℕ+, ‖c n‖ ≤ ((n : ℕ) : ℝ) ^ l) :
    (fun z : ℍ ↦ ∑' n : ℕ+, c n * Complex.exp (2 * Real.pi * Complex.I * z) ^ (n : ℕ)) =O[atImInfty]
      fun z : ℍ ↦ Real.exp (-2 * Real.pi * z.im) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.exp (-2 * Real.pi) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hr1 : r < 1 := hr ▸ Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  refine IsBigO.of_bound ((∑' n : ℕ, (n : ℝ) ^ l * r ^ n) / r) ?_
  filter_upwards [preimage_mem_comap (Ici_mem_atTop (1 : ℝ))] with z (hz : 1 ≤ z.im)
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = Complex.exp (2 * Real.pi * Complex.I * z) := ⟨_, rfl⟩
  have hq_norm : ‖q‖ = Real.exp (-2 * Real.pi * z.im) := by simp [hq, Complex.norm_exp]
  have hqr : ‖q‖ ≤ r := by rw [hq_norm, hr, Real.exp_le_exp]; nlinarith [Real.pi_pos]
  rw [← hq, Real.norm_of_nonneg (Real.exp_pos _).le, ← hq_norm]
  exact pnat_tsum_norm_le_of_norm_le hc hr0 hr1 hqr

private lemma isBigO_exp_sigma_tsum (k : ℕ) :
    (fun z : ℍ ↦ ∑' n : ℕ+, (ArithmeticFunction.sigma k n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * z) ^ (n : ℕ)) =O[atImInfty]
      fun z : ℍ ↦ Real.exp (-2 * Real.pi * z.im) :=
  isBigO_exp_of_pnat_tsum (c := fun n : ℕ+ ↦ (ArithmeticFunction.sigma k n : ℂ)) (l := k + 1)
    fun n ↦ by simpa using (show (ArithmeticFunction.sigma k n : ℝ) ≤ (n : ℝ) ^ (k + 1) from
      mod_cast ArithmeticFunction.sigma_le_pow_succ k n)

/-- Exponential decay `E₂(z) - 1 = O(exp (-2π Im(z)))` at `i∞`. -/
theorem isBigO_exp_E2_sub_one :
    (fun z : ℍ ↦ EisensteinSeries.E2 z - 1) =O[atImInfty]
      fun z : ℍ ↦ Real.exp (-2 * Real.pi * z.im) :=
  ((isBigO_exp_sigma_tsum 1).const_mul_left (-24 : ℂ)).congr'
    (Eventually.of_forall fun z ↦ by dsimp only; rw [E2_eq_tsum z]; ring) EventuallyEq.rfl

/-- Exponential decay `E₄(z) - 1 = O(exp (-2π Im(z)))` at `i∞`. -/
theorem isBigO_exp_E4_sub_one :
    (fun z : ℍ ↦ (ModularForm.E₄ z : ℂ) - 1) =O[atImInfty]
      fun z : ℍ ↦ Real.exp (-2 * Real.pi * z.im) :=
  ((isBigO_exp_sigma_tsum 3).const_mul_left (240 : ℂ)).congr'
    (Eventually.of_forall fun z ↦ by dsimp only; rw [E4_eq_tsum z]; ring) EventuallyEq.rfl

/-- Exponential decay `E₆(z) - 1 = O(exp (-2π Im(z)))` at `i∞`. -/
theorem isBigO_exp_E6_sub_one :
    (fun z : ℍ ↦ (ModularForm.E₆ z : ℂ) - 1) =O[atImInfty]
      fun z : ℍ ↦ Real.exp (-2 * Real.pi * z.im) :=
  ((isBigO_exp_sigma_tsum 5).const_mul_left (-504 : ℂ)).congr'
    (Eventually.of_forall fun z ↦ by dsimp only; rw [E6_eq_tsum z]; ring) EventuallyEq.rfl

/-- Positivity of `E₄` along the positive imaginary axis. -/
theorem isImagAxisPos_E4 : IsImagAxisPos (ModularForm.E₄ : ℍ → ℂ) := by
  intro t ht
  refine ⟨1 + 240 * ∑' n : ℕ+,
    (ArithmeticFunction.sigma 3 n : ℝ) * Real.exp (-2 * Real.pi * t) ^ (n : ℕ), ?_, ?_⟩
  · have h0 : 0 ≤ ∑' n : ℕ+,
        (ArithmeticFunction.sigma 3 n : ℝ) * Real.exp (-2 * Real.pi * t) ^ (n : ℕ) :=
      tsum_nonneg fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.exp_pos _).le _)
    linarith
  · rw [E4_eq_tsum, cexp_two_pi_I_imagAxis]
    push_cast
    rfl

/-- Product formula for `Δ(it)` along the positive imaginary axis. -/
theorem discriminant_imagAxis_eq_of_eq {t r : ℝ} (ht : 0 < t)
    (hr : r = Real.exp (-2 * Real.pi * t)) :
    ModularForm.discriminant (imagAxis t ht) =
      ((r * (∏' n : ℕ, (1 - r ^ (n + 1))) ^ 24 : ℝ) : ℂ) := by
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hr1 : r < 1 := hr ▸ Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hmult1 : Multipliable fun n : ℕ ↦ 1 - r ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul (𝕜 := ℝ)
      (by simpa [Real.norm_of_nonneg hr0.le] using hr1) 1
  have hmult1_c : Multipliable fun n : ℕ ↦ (1 - (r : ℂ) ^ (n + 1)) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul (𝕜 := ℂ)
      (by simpa [Complex.norm_real, Real.norm_of_nonneg hr0.le] using hr1) 1
  have htpow : (∏' n : ℕ, (1 - (r : ℂ) ^ (n + 1)) ^ 24) =
      (∏' n : ℕ, (1 - (r : ℂ) ^ (n + 1))) ^ 24 := by
    simpa using hmult1_c.tprod_pow 24
  have hreal : (∏' n : ℕ, (1 - (r : ℂ) ^ (n + 1))) =
      ((∏' n : ℕ, (1 - r ^ (n + 1)) : ℝ) : ℂ) := by
    simpa using (hmult1.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
  rw [discriminant_eq_q_prod, cexp_two_pi_I_imagAxis, ← hr, htpow, hreal]
  push_cast
  rfl

/-- Positivity and `< 1` bound for `∏_{n ≥ 1} (1 - r^n)` when `0 < r < 1`. -/
theorem tprod_one_sub_pow_pos_and_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < ∏' n : ℕ, (1 - r ^ (n + 1)) ∧ ∏' n : ℕ, (1 - r ^ (n + 1)) < 1 := by
  have hmult1 : Multipliable fun n : ℕ ↦ 1 - r ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul (𝕜 := ℝ)
      (by simpa [Real.norm_of_nonneg hr0.le] using hr1) 1
  have hne : (∏' n : ℕ, (1 - r ^ (n + 1))) ≠ 0 :=
    TauCeti.tprod_one_sub_pow_ne_zero (𝕜 := ℝ) (by simpa [Real.norm_of_nonneg hr0.le] using hr1)
  have hpos : 0 < ∏' n : ℕ, (1 - r ^ (n + 1)) :=
    lt_of_le_of_ne (tprod_nonneg fun n ↦ sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)) (Ne.symm hne)
  have hlt1 : ∏' n : ℕ, (1 - r ^ (n + 1)) < 1 := by
    have hp1 : ∀ M : ℕ, ∏ x ∈ Finset.range M, (1 - r ^ (x + 1 + 1)) ≤ 1 := by
      intro M
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ]
        calc (∏ x ∈ Finset.range k, (1 - r ^ (x + 1 + 1))) * (1 - r ^ (k + 1 + 1))
            ≤ 1 * 1 := mul_le_mul ih (sub_le_self 1 (pow_nonneg hr0.le _))
              (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)) zero_le_one
          _ = 1 := one_mul 1
    have hbound : ∀ N : ℕ, 1 ≤ N → ∏ n ∈ Finset.range N, (1 - r ^ (n + 1)) ≤ 1 - r := by
      rintro (_ | N) hN
      · omega
      · rw [Finset.prod_range_succ', zero_add, pow_one]
        calc (∏ x ∈ Finset.range N, (1 - r ^ (x + 1 + 1))) * (1 - r)
            ≤ 1 * (1 - r) := mul_le_mul_of_nonneg_right (hp1 N) (by linarith)
          _ = 1 - r := one_mul _
    have hle_r : ∏' n : ℕ, (1 - r ^ (n + 1)) ≤ 1 - r :=
      le_of_tendsto hmult1.hasProd.tendsto_prod_nat (eventually_atTop.mpr ⟨1, hbound⟩)
    linarith
  exact ⟨hpos, hlt1⟩

/-- Positivity of the modular discriminant `Δ` along the positive imaginary axis. -/
theorem isImagAxisPos_discriminant : IsImagAxisPos ModularForm.discriminant := by
  intro t ht
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.exp (-2 * Real.pi * t) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hr1 : r < 1 := hr ▸ Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  obtain ⟨hpos, _⟩ := tprod_one_sub_pow_pos_and_lt_one hr0 hr1
  exact ⟨r * (∏' n : ℕ, (1 - r ^ (n + 1))) ^ 24, mul_pos hr0 (pow_pos hpos 24),
    discriminant_imagAxis_eq_of_eq ht hr⟩

/-- Strict upper bound `Δ(i t) < exp (-2π t)` and zero imaginary part along the positive imaginary
axis. -/
theorem discriminant_imagAxis_lt_exp (t : ℝ) (ht : 0 < t) :
    (ModularForm.discriminant (imagAxis t ht)).im = 0 ∧
      (ModularForm.discriminant (imagAxis t ht)).re < Real.exp (-2 * Real.pi * t) := by
  refine ⟨isImagAxisPos_discriminant.im_eq_zero t ht, ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.exp (-2 * Real.pi * t) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hr1 : r < 1 := hr ▸ Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  obtain ⟨hpos, hlt1⟩ := tprod_one_sub_pow_pos_and_lt_one hr0 hr1
  rw [discriminant_imagAxis_eq_of_eq ht hr, Complex.ofReal_re, ← hr]
  exact mul_lt_of_lt_one_right hr0 (pow_lt_one₀ hpos.le hlt1 (by norm_num))

/-- Weight-`12` Serre derivative of the modular discriminant vanishes: `∂₁₂ Δ = 0`. -/
theorem serreDerivative_discriminant :
    serreDerivative 12 ModularForm.discriminant = 0 := by
  have hdisc : (ModularForm.discriminant : ℍ → ℂ) =
      (1 / 1728 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) ^ 3 - (ModularForm.E₆ : ℍ → ℂ) ^ 2) := by
    ext z
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z, Pi.smul_apply, Pi.sub_apply,
      Pi.pow_apply, Pi.pow_apply, smul_eq_mul]
    ring
  have hE4 : MDiff (ModularForm.E₄ : ℍ → ℂ) := ModularForm.E₄.holo'
  have hE6 : MDiff (ModularForm.E₆ : ℍ → ℂ) := ModularForm.E₆.holo'
  have hE4_3 : serreDerivative 12 ((ModularForm.E₄ : ℍ → ℂ) ^ 3) =
      -(ModularForm.E₄ : ℍ → ℂ) ^ 2 * (ModularForm.E₆ : ℍ → ℂ) := by
    have h8 : serreDerivative 8 ((ModularForm.E₄ : ℍ → ℂ) ^ 2) =
        (-2 / 3 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) * (ModularForm.E₆ : ℍ → ℂ)) := by
      rw [show (8 : ℂ) = 4 + 4 by norm_num, pow_two, serreDerivative_mul 4 4 hE4 hE4,
        serreDerivative_E₄]
      ext z; simp; ring
    rw [show (12 : ℂ) = 8 + 4 by norm_num, pow_succ _ 2,
      serreDerivative_mul 8 4 (hE4.pow 2) hE4, h8, serreDerivative_E₄]
    ext z; simp; ring
  have hE6_2 : serreDerivative 12 ((ModularForm.E₆ : ℍ → ℂ) ^ 2) =
      -(ModularForm.E₄ : ℍ → ℂ) ^ 2 * (ModularForm.E₆ : ℍ → ℂ) := by
    rw [show (12 : ℂ) = 6 + 6 by norm_num, pow_two, serreDerivative_mul 6 6 hE6 hE6,
      serreDerivative_E₆]
    ext z; simp; ring
  rw [hdisc, serreDerivative_smul 12 _ ((hE4.pow 3).sub (hE6.pow 2)),
    serreDerivative_sub 12 (hE4.pow 3) (hE6.pow 2), hE4_3, hE6_2, sub_self, smul_zero]

/-- Normalized derivative of the modular discriminant: `D Δ = E₂ Δ`. -/
theorem normalizedDerivOfComplex_discriminant :
    D ModularForm.discriminant = EisensteinSeries.E2 * ModularForm.discriminant := by
  ext z
  have h := congrFun serreDerivative_discriminant z
  rw [serreDerivative_apply, Pi.zero_apply] at h
  simp only [Pi.mul_apply]
  linear_combination h

/-- Product rule with `Δ`: `∂_w (Δ F) = Δ ∂_{w - 12} F`. -/
theorem serreDerivative_discriminant_mul (w : ℂ) {F : ℍ → ℂ} (hF : MDiff F) :
    serreDerivative w (ModularForm.discriminant * F) =
      ModularForm.discriminant * serreDerivative (w - 12) F := by
  have hΔ : MDiff ModularForm.discriminant := CuspForm.discriminant.holo'
  rw [show w = 12 + (w - 12) by ring, serreDerivative_mul 12 (w - 12) hΔ hF,
    serreDerivative_discriminant, zero_mul, zero_add]
  ring_nf

/-- Iterated `r`-fold Serre derivative `∂_k^r F = ∂_{k + 2(r - 1)} ⋯ ∂_k F` with `∂_k^0 F = F`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def iteratedSerreDerivative (k : ℂ) : ℕ → (ℍ → ℂ) → (ℍ → ℂ)
  | 0, F => F
  | r + 1, F => serreDerivative (k + 2 * (r : ℂ)) (iteratedSerreDerivative k r F)

/-- Base case `∂_k^0 F = F`. -/
@[simp]
theorem iteratedSerreDerivative_zero (k : ℂ) (F : ℍ → ℂ) :
    iteratedSerreDerivative k 0 F = F := by rfl

/-- Step formula `∂_k^{r + 1} F = ∂_{k + 2r} (∂_k^r F)`. -/
@[simp]
theorem iteratedSerreDerivative_succ (k : ℂ) (r : ℕ) (F : ℍ → ℂ) :
    iteratedSerreDerivative k (r + 1) F =
      serreDerivative (k + 2 * (r : ℂ)) (iteratedSerreDerivative k r F) := by rfl

/-- First iterated Serre derivative `∂_k^1 F = ∂_k F`. -/
theorem iteratedSerreDerivative_one (k : ℂ) (F : ℍ → ℂ) :
    iteratedSerreDerivative k 1 F = serreDerivative k F := by
  simp

/-- Second iterated Serre derivative `∂_k^2 F = ∂_{k + 2} (∂_k F)`. -/
theorem iteratedSerreDerivative_two (k : ℂ) (F : ℍ → ℂ) :
    iteratedSerreDerivative k 2 F = serreDerivative (k + 2) (serreDerivative k F) := by
  simp

end EisensteinAndDiscriminant

end Papers.arxiv_2406_14659
