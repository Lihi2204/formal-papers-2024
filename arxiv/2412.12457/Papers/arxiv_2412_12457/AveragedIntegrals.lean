module

/- Source paper attribution (adapted work):
Sultan Aitzhan, David M. Ambrose, "Local well-posedness of the Benjamin-Ono equation with
spatially quasiperiodic data", arXiv:2412.12457 (2024-12-16), https://arxiv.org/abs/2412.12457.
Copyright © 2024 Sultan Aitzhan, David M. Ambrose. Licensed under Creative Commons Attribution
4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Averaged Integrals and Exchange of Derivatives

This module formalizes averaged integrals on `ℝ` (for both real- and complex-valued functions),
their basic algebraic and order properties, orthogonality of complex exponentials, uniform-limit
interchange, rescaling invariance, and differentiation under the averaged integral.

## Main declarations

- **Core predicates and values**:
  - `Papers.arxiv_2412_12457.HasAveragedIntegral`,
    `Papers.arxiv_2412_12457.averagedIntegral`,
    `Papers.arxiv_2412_12457.HasAveragedIntegralC`.
  - `_def` lemmas and `@[simp]` lemmas (`hasAveragedIntegral_const`, `hasAveragedIntegral_zero`,
    `averagedIntegral_const`, `averagedIntegral_zero`, `hasAveragedIntegralC_const`,
    `hasAveragedIntegralC_zero`).
  - Linearity, monotonicity, uniqueness, and real-part projection:
    `HasAveragedIntegral.unique`, `HasAveragedIntegral.averagedIntegral_eq`,
    `HasAveragedIntegral.add`, `HasAveragedIntegral.sub`, `HasAveragedIntegral.const_mul`,
    `HasAveragedIntegral.congr`, `HasAveragedIntegral.mono`, `HasAveragedIntegralC.unique`,
    `HasAveragedIntegralC.re`, `HasAveragedIntegralC.add`, `HasAveragedIntegralC.sub`,
    `HasAveragedIntegralC.const_mul`, `HasAveragedIntegralC.congr`,
    `HasAveragedIntegralC.finset_sum`.
- **Exponential orthogonality and Fourier series**:
  - `Papers.arxiv_2412_12457.hasAveragedIntegralC_exp_I_mul`,
    `Papers.arxiv_2412_12457.hasAveragedIntegralC_tsum_exp`.
- **Uniform convergence and rescaling**:
  - `Papers.arxiv_2412_12457.hasAveragedIntegral_tendsto_of_tendstoUniformly_filter`,
    `Papers.arxiv_2412_12457.hasAveragedIntegral_tendsto_of_tendstoUniformly`,
    `Papers.arxiv_2412_12457.exists_hasAveragedIntegral_of_tendstoUniformly_filter`,
    `Papers.arxiv_2412_12457.exists_hasAveragedIntegral_of_tendstoUniformly`,
    `Papers.arxiv_2412_12457.hasAveragedIntegralC_tendsto_of_tendstoUniformly_filter`,
    `Papers.arxiv_2412_12457.exists_hasAveragedIntegralC_of_tendstoUniformly_filter`,
    `Papers.arxiv_2412_12457.exists_hasAveragedIntegralC_of_tendstoUniformly`.
  - `Papers.arxiv_2412_12457.hasAveragedIntegral_comp_div`.
- **Differentiation under the averaged integral**:
  - `Papers.arxiv_2412_12457.hasDerivAt_averagedIntegral_of_uniformly_continuous_deriv`
    (repaired theorem requiring equicontinuity of the time derivative in `t`, uniformly in `x`).
  - `Papers.arxiv_2412_12457.exists_counterexample_exchangeDerivandInt` (explicit `C^∞`
    counterexample to the unguarded pointwise-continuity statement).

## Source correspondence

Formalizes Section 2 Propositions `\label{limitofQPintegrals}` and `\label{ExchangeDerivandInt}`
(lines 458–542) and the averaged-integral rescaling property used in Section 5 (lines 1887–1901) of
`arxiv-copy-BO-QP.tex` (`arXiv:2412.12457v1`).

## Formalization Notes

In Proposition `\label{ExchangeDerivandInt}` (`arXiv:2412.12457v1`, lines 494–541), pointwise
continuity of `φ_t(x, t)` in `t` for each fixed `x` does not yield uniform-in-`x` convergence of
difference quotients (asserted on line 515).
`Papers.arxiv_2412_12457.exists_counterexample_exchangeDerivandInt` constructs a `C^∞`
counterexample `φ(x, t) = (t - 1/2)^3 x^2 / (1 + x^2 (t - 1/2)^2)` on `(0, 1)` satisfying all
literal hypotheses while failing the conclusion at `t = 1/2`.
`Papers.arxiv_2412_12457.hasDerivAt_averagedIntegral_of_uniformly_continuous_deriv` proves the
repaired statement under uniform-in-`x` continuity of `φ_t` at `t`.
-/

open Filter MeasureTheory Topology

public section

namespace Papers.arxiv_2412_12457

/-! ### Core definitions and basic API -/

/-- The real-valued function `f : ℝ → ℝ` has averaged integral `L`, meaning
`((2 * R)⁻¹ * ∫ x in (-R)..R, f x) → L` as `R → ∞`. -/
def HasAveragedIntegral (f : ℝ → ℝ) (L : ℝ) : Prop :=
  Tendsto (fun R : ℝ ↦ (2 * R)⁻¹ * ∫ x in (-R)..R, f x) atTop (𝓝 L)

/-- The averaged integral of `f : ℝ → ℝ`, defined as the limit of
`(2 * R)⁻¹ * ∫ x in (-R)..R, f x` as `R → ∞`. -/
noncomputable def averagedIntegral (f : ℝ → ℝ) : ℝ :=
  limUnder atTop (fun R : ℝ ↦ (2 * R)⁻¹ * ∫ x in (-R)..R, f x)

/-- The complex-valued function `f : ℝ → ℂ` has averaged integral `L`, meaning
`((2 * R : ℝ) : ℂ)⁻¹ * ∫ x in (-R)..R, f x → L` as `R → ∞`. -/
def HasAveragedIntegralC (f : ℝ → ℂ) (L : ℂ) : Prop :=
  Tendsto (fun R : ℝ ↦ ((2 * R : ℝ) : ℂ)⁻¹ * ∫ x in (-R)..R, f x) atTop (𝓝 L)

theorem hasAveragedIntegral_def {f : ℝ → ℝ} {L : ℝ} :
    HasAveragedIntegral f L ↔
      Tendsto (fun R : ℝ ↦ (2 * R)⁻¹ * ∫ x in (-R)..R, f x) atTop (𝓝 L) :=
  Iff.rfl

theorem averagedIntegral_def (f : ℝ → ℝ) :
    averagedIntegral f = limUnder atTop (fun R : ℝ ↦ (2 * R)⁻¹ * ∫ x in (-R)..R, f x) := by
  rfl

theorem hasAveragedIntegralC_def {f : ℝ → ℂ} {L : ℂ} :
    HasAveragedIntegralC f L ↔
      Tendsto (fun R : ℝ ↦ ((2 * R : ℝ) : ℂ)⁻¹ * ∫ x in (-R)..R, f x) atTop (𝓝 L) :=
  Iff.rfl

/-- Uniqueness of the real averaged integral. -/
theorem HasAveragedIntegral.unique {f : ℝ → ℝ} {L₁ L₂ : ℝ}
    (h₁ : HasAveragedIntegral f L₁) (h₂ : HasAveragedIntegral f L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- If `f` has averaged integral `L`, then `averagedIntegral f = L`. -/
theorem HasAveragedIntegral.averagedIntegral_eq {f : ℝ → ℝ} {L : ℝ}
    (h : HasAveragedIntegral f L) : averagedIntegral f = L :=
  h.limUnder_eq

/-- Uniqueness of the complex averaged integral. -/
theorem HasAveragedIntegralC.unique {f : ℝ → ℂ} {L₁ L₂ : ℂ}
    (h₁ : HasAveragedIntegralC f L₁) (h₂ : HasAveragedIntegralC f L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

@[simp]
theorem hasAveragedIntegral_const (c : ℝ) : HasAveragedIntegral (fun _ ↦ c) c := by
  rw [hasAveragedIntegral_def]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have h2R : 2 * R ≠ 0 := by positivity
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  field_simp [h2R]
  ring

/-- The identically zero real function has averaged integral `0`. -/
theorem hasAveragedIntegral_zero : HasAveragedIntegral (fun _ ↦ 0) 0 :=
  hasAveragedIntegral_const 0

@[simp]
theorem averagedIntegral_const (c : ℝ) : averagedIntegral (fun _ ↦ c) = c :=
  (hasAveragedIntegral_const c).averagedIntegral_eq

/-- The averaged integral of the identically zero real function is `0`. -/
theorem averagedIntegral_zero : averagedIntegral (fun _ ↦ 0) = 0 :=
  hasAveragedIntegral_zero.averagedIntegral_eq

@[simp]
theorem hasAveragedIntegralC_const (c : ℂ) : HasAveragedIntegralC (fun _ ↦ c) c := by
  rw [hasAveragedIntegralC_def]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have h2R : (2 * R : ℝ) ≠ 0 := by positivity
  have h2RC : ((2 * R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2R
  rw [intervalIntegral.integral_const, Complex.real_smul]
  have hsub : R - (-R) = 2 * R := by ring
  rw [hsub]
  field_simp [h2RC]

/-- The identically zero complex function has averaged integral `0`. -/
theorem hasAveragedIntegralC_zero : HasAveragedIntegralC (fun _ ↦ 0) 0 :=
  hasAveragedIntegralC_const 0

/-- Congruence for real averaged integrals. -/
theorem HasAveragedIntegral.congr {f g : ℝ → ℝ} {L : ℝ}
    (hf : HasAveragedIntegral f L) (hfg : ∀ x, f x = g x) : HasAveragedIntegral g L := by
  simpa only [HasAveragedIntegral, hfg] using hf

/-- Congruence for complex averaged integrals. -/
theorem HasAveragedIntegralC.congr {f g : ℝ → ℂ} {L : ℂ}
    (hf : HasAveragedIntegralC f L) (hfg : ∀ x, f x = g x) : HasAveragedIntegralC g L := by
  simpa only [HasAveragedIntegralC, hfg] using hf

/-- Additivity of real averaged integrals on interval-integrable functions. -/
theorem HasAveragedIntegral.add {f g : ℝ → ℝ} {Lf Lg : ℝ}
    (hf : HasAveragedIntegral f Lf) (hg : HasAveragedIntegral g Lg)
    (hfi : ∀ R : ℝ, IntervalIntegrable f volume (-R) R)
    (hgi : ∀ R : ℝ, IntervalIntegrable g volume (-R) R) :
    HasAveragedIntegral (fun x ↦ f x + g x) (Lf + Lg) := by
  rw [hasAveragedIntegral_def] at hf hg ⊢
  refine (hf.add hg).congr fun R ↦ ?_
  rw [intervalIntegral.integral_add (hfi R) (hgi R), mul_add]

/-- Subtractivity of real averaged integrals on interval-integrable functions. -/
theorem HasAveragedIntegral.sub {f g : ℝ → ℝ} {Lf Lg : ℝ}
    (hf : HasAveragedIntegral f Lf) (hg : HasAveragedIntegral g Lg)
    (hfi : ∀ R : ℝ, IntervalIntegrable f volume (-R) R)
    (hgi : ∀ R : ℝ, IntervalIntegrable g volume (-R) R) :
    HasAveragedIntegral (fun x ↦ f x - g x) (Lf - Lg) := by
  rw [hasAveragedIntegral_def] at hf hg ⊢
  refine (hf.sub hg).congr fun R ↦ ?_
  rw [intervalIntegral.integral_sub (hfi R) (hgi R), mul_sub]

/-- Scalar multiplication for real averaged integrals. -/
theorem HasAveragedIntegral.const_mul {f : ℝ → ℝ} {L : ℝ} (c : ℝ)
    (hf : HasAveragedIntegral f L) :
    HasAveragedIntegral (fun x ↦ c * f x) (c * L) := by
  rw [hasAveragedIntegral_def] at hf ⊢
  refine (hf.const_mul c).congr fun R ↦ ?_
  rw [intervalIntegral.integral_const_mul]; ring

/-- Monotonicity of real averaged integrals on interval-integrable functions. -/
theorem HasAveragedIntegral.mono {f g : ℝ → ℝ} {Lf Lg : ℝ}
    (hf : HasAveragedIntegral f Lf) (hg : HasAveragedIntegral g Lg)
    (hfi : ∀ R : ℝ, IntervalIntegrable f volume (-R) R)
    (hgi : ∀ R : ℝ, IntervalIntegrable g volume (-R) R)
    (hfg : ∀ x, f x ≤ g x) : Lf ≤ Lg := by
  refine le_of_tendsto_of_tendsto hf hg ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on (by linarith) (hfi R) (hgi R) fun x _ ↦ hfg x)
    (by positivity)

/-- Real part of a complex averaged integral. -/
theorem HasAveragedIntegralC.re {f : ℝ → ℂ} {L : ℂ}
    (hf : HasAveragedIntegralC f L)
    (hfi : ∀ R : ℝ, IntervalIntegrable f volume (-R) R) :
    HasAveragedIntegral (fun x ↦ (f x).re) L.re := by
  rw [hasAveragedIntegral_def]
  refine ((Complex.continuous_re.tendsto L).comp hf).congr fun R ↦ ?_
  have hint : ∫ x in (-R)..R, (f x).re = (∫ x in (-R)..R, f x).re := by
    simpa only [RCLike.re_to_complex] using intervalIntegral.intervalIntegral_re (hfi R)
  dsimp only [Function.comp_apply]
  rw [hint, ← Complex.ofReal_inv, Complex.re_ofReal_mul]

/-- Additivity of complex averaged integrals on interval-integrable functions. -/
theorem HasAveragedIntegralC.add {f g : ℝ → ℂ} {Lf Lg : ℂ}
    (hf : HasAveragedIntegralC f Lf) (hg : HasAveragedIntegralC g Lg)
    (hfi : ∀ R : ℝ, IntervalIntegrable f volume (-R) R)
    (hgi : ∀ R : ℝ, IntervalIntegrable g volume (-R) R) :
    HasAveragedIntegralC (fun x ↦ f x + g x) (Lf + Lg) := by
  rw [hasAveragedIntegralC_def] at hf hg ⊢
  refine (hf.add hg).congr fun R ↦ ?_
  rw [intervalIntegral.integral_add (hfi R) (hgi R), mul_add]

/-- Subtractivity of complex averaged integrals on interval-integrable functions. -/
theorem HasAveragedIntegralC.sub {f g : ℝ → ℂ} {Lf Lg : ℂ}
    (hf : HasAveragedIntegralC f Lf) (hg : HasAveragedIntegralC g Lg)
    (hfi : ∀ R : ℝ, IntervalIntegrable f volume (-R) R)
    (hgi : ∀ R : ℝ, IntervalIntegrable g volume (-R) R) :
    HasAveragedIntegralC (fun x ↦ f x - g x) (Lf - Lg) := by
  rw [hasAveragedIntegralC_def] at hf hg ⊢
  refine (hf.sub hg).congr fun R ↦ ?_
  rw [intervalIntegral.integral_sub (hfi R) (hgi R), mul_sub]

/-- Scalar multiplication for complex averaged integrals. -/
theorem HasAveragedIntegralC.const_mul {f : ℝ → ℂ} {L : ℂ} (c : ℂ)
    (hf : HasAveragedIntegralC f L) :
    HasAveragedIntegralC (fun x ↦ c * f x) (c * L) := by
  rw [hasAveragedIntegralC_def] at hf ⊢
  refine (hf.const_mul c).congr fun R ↦ ?_
  rw [intervalIntegral.integral_const_mul]; ring

/-- Finite-sum linearity for complex averaged integrals. -/
theorem HasAveragedIntegralC.finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} {L : ι → ℂ}
    (hf : ∀ i ∈ s, HasAveragedIntegralC (f i) (L i))
    (hfi : ∀ i ∈ s, ∀ R : ℝ, IntervalIntegrable (f i) volume (-R) R) :
    HasAveragedIntegralC (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, L i) := by
  rw [hasAveragedIntegralC_def]
  have hsum : Tendsto
      (fun R : ℝ ↦ ∑ i ∈ s, ((2 * R : ℝ) : ℂ)⁻¹ * ∫ x in (-R)..R, f i x)
      atTop (𝓝 (∑ i ∈ s, L i)) :=
    tendsto_finsetSum s fun i hi ↦ hf i hi
  refine hsum.congr fun R ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun i hi ↦ hfi i hi R, Finset.mul_sum]

/-! ### Exponential orthogonality -/

/-- Exact averaged integral of the oscillatory exponential `exp (i ω x)`:
it equals `1` if `ω = 0` and `0` if `ω ≠ 0`. -/
theorem hasAveragedIntegralC_exp_I_mul (ω : ℝ) :
    HasAveragedIntegralC (fun x : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)))
      (if ω = 0 then 1 else 0) := by
  by_cases hω : ω = 0
  · subst hω
    simpa only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, ite_true] using
      hasAveragedIntegralC_const (1 : ℂ)
  · simp only [hω, ↓reduceIte, hasAveragedIntegralC_def]
    have hc : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
    have hnorm_c : ‖Complex.I * (ω : ℂ)‖ = |ω| := by
      simp [Complex.norm_I, Complex.norm_real]
    have hbound : Tendsto (fun R : ℝ ↦ (2 * R)⁻¹ * (2 / |ω|)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ (2 * R)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2))
      simpa only [zero_mul] using h1.mul_const (2 / |ω|)
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hexp : (∫ x in (-R)..R, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) =
        (Complex.exp (Complex.I * (ω : ℂ) * (R : ℂ)) -
          Complex.exp (Complex.I * (ω : ℂ) * ((-R : ℝ) : ℂ))) / (Complex.I * (ω : ℂ)) := by
      simpa only [mul_assoc] using
        (_root_.integral_exp_mul_complex hc (a := -R) (b := R))
    rw [hexp, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * R)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [norm_div, hnorm_c]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg ω)
    calc
      ‖Complex.exp (Complex.I * (ω : ℂ) * (R : ℂ)) -
          Complex.exp (Complex.I * (ω : ℂ) * ((-R : ℝ) : ℂ))‖
        ≤ ‖Complex.exp (Complex.I * (ω : ℂ) * (R : ℂ))‖ +
            ‖Complex.exp (Complex.I * (ω : ℂ) * ((-R : ℝ) : ℂ))‖ := norm_sub_le _ _
      _ = 1 + 1 := by
          have h1 : Complex.I * (ω : ℂ) * (R : ℂ) = ((ω * R : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          have h2 : Complex.I * (ω : ℂ) * ((-R : ℝ) : ℂ) = ((ω * (-R) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [h1, h2, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
      _ = 2 := by norm_num

/-! ### Uniform convergence and rescaling -/

private lemma norm_avg_sub_le_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {R ε : ℝ} (hR : 0 < R)
    (hfi : IntervalIntegrable f volume (-R) R) (hgi : IntervalIntegrable g volume (-R) R)
    (hbd : ∀ x, ‖f x - g x‖ ≤ ε) :
    ‖(2 * R)⁻¹ • (∫ x in (-R)..R, f x) - (2 * R)⁻¹ • (∫ x in (-R)..R, g x)‖ ≤ ε := by
  have h2R : 0 < 2 * R := by positivity
  have hfact : (2 * R)⁻¹ • (∫ x in (-R)..R, f x) - (2 * R)⁻¹ • (∫ x in (-R)..R, g x) =
      (2 * R)⁻¹ • ∫ x in (-R)..R, f x - g x := by
    rw [intervalIntegral.integral_sub hfi hgi, smul_sub]
  rw [hfact, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2R)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
    (f := fun x ↦ f x - g x) (C := ε) (fun x _ ↦ hbd x)
  have hlen : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos h2R]
  rw [hlen] at hint
  calc
    (2 * R)⁻¹ * ‖∫ x in (-R)..R, f x - g x‖ ≤ (2 * R)⁻¹ * (ε * (2 * R)) :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr h2R.le)
    _ = ε := by field_simp [h2R.ne']

private lemma tendsto_of_tendstoUniformly_normed {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {l : Filter ι} {f : ι → ℝ → E} {g : ℝ → E} {L_i : ι → E} {L : E}
    (hunif : TendstoUniformly f g l)
    (hfi : ∀ i R, IntervalIntegrable (f i) volume (-R) R)
    (hgi : ∀ R, IntervalIntegrable g volume (-R) R)
    (hg : Tendsto (fun R : ℝ ↦ (2 * R)⁻¹ • ∫ x in (-R)..R, g x) atTop (𝓝 L))
    (hf : ∀ i, Tendsto (fun R : ℝ ↦ (2 * R)⁻¹ • ∫ x in (-R)..R, f i x) atTop (𝓝 (L_i i))) :
    Tendsto L_i l (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff.mp hunif) (ε / 2) (half_pos hε)] with i hi
  have hdist_le : ‖L_i i - L‖ ≤ ε / 2 := by
    refine le_of_tendsto ((hf i).sub hg).norm ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    refine norm_avg_sub_le_normed hR (hfi i R) (hgi R) fun x ↦ ?_
    have hx := hi x; rw [dist_eq_norm, norm_sub_rev] at hx; exact hx.le
  rw [dist_eq_norm]; linarith

private lemma exists_tendsto_of_tendstoUniformly_normed {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {l : Filter ι} [l.NeBot]
    {f : ι → ℝ → E} {g : ℝ → E} {L_i : ι → E}
    (hunif : TendstoUniformly f g l)
    (hfi : ∀ i R, IntervalIntegrable (f i) volume (-R) R)
    (hgi : ∀ R, IntervalIntegrable g volume (-R) R)
    (hf : ∀ i, Tendsto (fun R : ℝ ↦ (2 * R)⁻¹ • ∫ x in (-R)..R, f i x) atTop (𝓝 (L_i i))) :
    ∃ L : E, Tendsto (fun R : ℝ ↦ (2 * R)⁻¹ • ∫ x in (-R)..R, g x) atTop (𝓝 L) ∧
      Tendsto L_i l (𝓝 L) := by
  have hcauchy : Cauchy (map L_i l) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    have hev := (Metric.tendstoUniformly_iff.mp hunif) (ε / 4) (by positivity)
    refine ⟨L_i '' {i | ∀ x, dist (g x) (f i x) < ε / 4}, Filter.image_mem_map hev, ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    have hle : ‖L_i i - L_i j‖ ≤ ε / 2 := by
      refine le_of_tendsto ((hf i).sub (hf j)).norm ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      refine norm_avg_sub_le_normed hR (hfi i R) (hfi j R) fun x ↦ ?_
      have hix := hi x; have hjx := hj x; rw [dist_eq_norm] at hix hjx
      calc
        ‖f i x - f j x‖ = ‖(f i x - g x) + (g x - f j x)‖ := by abel_nf
        _ ≤ ‖f i x - g x‖ + ‖g x - f j x‖ := norm_add_le _ _
        _ = ‖g x - f i x‖ + ‖g x - f j x‖ := by rw [norm_sub_rev (f i x)]
        _ ≤ ε / 4 + ε / 4 := add_le_add hix.le hjx.le
        _ = ε / 2 := by ring
    rw [dist_eq_norm]; linarith
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  refine ⟨L, ?_, hL⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h3 : 0 < ε / 3 := by positivity
  have hev1 := (Metric.tendstoUniformly_iff.mp hunif) (ε / 3) h3
  have hev2 := (Metric.tendsto_nhds.mp hL) (ε / 3) h3
  obtain ⟨i, hi1, hi2⟩ := (hev1.and hev2).exists
  filter_upwards [Metric.tendsto_nhds.mp (hf i) (ε / 3) h3,
    eventually_gt_atTop (0 : ℝ)] with R hR1 hRpos
  have hR2 : ‖(2 * R)⁻¹ • (∫ x in (-R)..R, g x) - (2 * R)⁻¹ • (∫ x in (-R)..R, f i x)‖ ≤
      ε / 3 := by
    refine norm_avg_sub_le_normed hRpos (hgi R) (hfi i R) fun x ↦ ?_
    have hx := hi1 x; rw [dist_eq_norm] at hx; exact hx.le
  rw [dist_eq_norm] at hR1 hi2 ⊢
  set ag : E := (2 * R)⁻¹ • ∫ x in (-R)..R, g x
  set af : E := (2 * R)⁻¹ • ∫ x in (-R)..R, f i x
  calc
    ‖ag - L‖ = ‖(ag - af) + (af - L_i i) + (L_i i - L)‖ := by abel_nf
    _ ≤ ‖ag - af‖ + ‖af - L_i i‖ + ‖L_i i - L‖ := by
        linarith [norm_add_le (ag - af) (af - L_i i),
          norm_add_le ((ag - af) + (af - L_i i)) (L_i i - L)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- General-filter uniform-limit interchange for real averaged integrals:
if `f i → g` uniformly along a filter `l`, each `f i` and `g` is interval integrable on `[-R, R]`,
`g` has averaged integral `L`, and each `f i` has averaged integral `L_i i`, then `L_i → L`
along `l`. -/
theorem hasAveragedIntegral_tendsto_of_tendstoUniformly_filter {ι : Type*} {l : Filter ι}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {L_i : ι → ℝ} {L : ℝ}
    (hunif : TendstoUniformly f g l)
    (hfi : ∀ i R, IntervalIntegrable (f i) volume (-R) R)
    (hgi : ∀ R, IntervalIntegrable g volume (-R) R)
    (hg : HasAveragedIntegral g L)
    (hf : ∀ i, HasAveragedIntegral (f i) (L_i i)) :
    Tendsto L_i l (𝓝 L) :=
  tendsto_of_tendstoUniformly_normed hunif hfi hgi hg hf

/-- Sequential uniform-limit interchange for real averaged integrals. -/
theorem hasAveragedIntegral_tendsto_of_tendstoUniformly
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {L_n : ℕ → ℝ} {L : ℝ}
    (hunif : TendstoUniformly f g atTop)
    (hfi : ∀ n R, IntervalIntegrable (f n) volume (-R) R)
    (hgi : ∀ R, IntervalIntegrable g volume (-R) R)
    (hg : HasAveragedIntegral g L)
    (hf : ∀ n, HasAveragedIntegral (f n) (L_n n)) :
    Tendsto L_n atTop (𝓝 L) :=
  hasAveragedIntegral_tendsto_of_tendstoUniformly_filter hunif hfi hgi hg hf

/-- Existence and limit interchange for real averaged integrals under uniform convergence along any
non-bottom filter `l`. -/
theorem exists_hasAveragedIntegral_of_tendstoUniformly_filter {ι : Type*} {l : Filter ι}
    [l.NeBot] {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {L_i : ι → ℝ}
    (hunif : TendstoUniformly f g l)
    (hfi : ∀ i R, IntervalIntegrable (f i) volume (-R) R)
    (hgi : ∀ R, IntervalIntegrable g volume (-R) R)
    (hf : ∀ i, HasAveragedIntegral (f i) (L_i i)) :
    ∃ L : ℝ, HasAveragedIntegral g L ∧ Tendsto L_i l (𝓝 L) :=
  exists_tendsto_of_tendstoUniformly_normed hunif hfi hgi hf

/-- Sequential existence and limit interchange for real averaged integrals under uniform
convergence. -/
theorem exists_hasAveragedIntegral_of_tendstoUniformly
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {L_n : ℕ → ℝ}
    (hunif : TendstoUniformly f g atTop)
    (hfi : ∀ n R, IntervalIntegrable (f n) volume (-R) R)
    (hgi : ∀ R, IntervalIntegrable g volume (-R) R)
    (hf : ∀ n, HasAveragedIntegral (f n) (L_n n)) :
    ∃ L : ℝ, HasAveragedIntegral g L ∧ Tendsto L_n atTop (𝓝 L) :=
  exists_hasAveragedIntegral_of_tendstoUniformly_filter hunif hfi hgi hf

private lemma hasAveragedIntegralC_iff_smul {f : ℝ → ℂ} {L : ℂ} :
    HasAveragedIntegralC f L ↔
      Tendsto (fun R : ℝ ↦ (2 * R)⁻¹ • ∫ x in (-R)..R, f x) atTop (𝓝 L) := by
  simp only [hasAveragedIntegralC_def, Complex.real_smul, Complex.ofReal_inv]

/-- General-filter uniform-limit interchange for complex averaged integrals. -/
theorem hasAveragedIntegralC_tendsto_of_tendstoUniformly_filter {ι : Type*} {l : Filter ι}
    {f : ι → ℝ → ℂ} {g : ℝ → ℂ} {L_i : ι → ℂ} {L : ℂ}
    (hunif : TendstoUniformly f g l)
    (hfi : ∀ i R, IntervalIntegrable (f i) volume (-R) R)
    (hgi : ∀ R, IntervalIntegrable g volume (-R) R)
    (hg : HasAveragedIntegralC g L)
    (hf : ∀ i, HasAveragedIntegralC (f i) (L_i i)) :
    Tendsto L_i l (𝓝 L) :=
  tendsto_of_tendstoUniformly_normed hunif hfi hgi
    (hasAveragedIntegralC_iff_smul.mp hg) fun i ↦ hasAveragedIntegralC_iff_smul.mp (hf i)

/-- Existence and limit interchange for complex averaged integrals under uniform convergence along
any non-bottom filter `l`. -/
theorem exists_hasAveragedIntegralC_of_tendstoUniformly_filter {ι : Type*} {l : Filter ι}
    [l.NeBot] {f : ι → ℝ → ℂ} {g : ℝ → ℂ} {L_i : ι → ℂ}
    (hunif : TendstoUniformly f g l)
    (hfi : ∀ i R, IntervalIntegrable (f i) volume (-R) R)
    (hgi : ∀ R, IntervalIntegrable g volume (-R) R)
    (hf : ∀ i, HasAveragedIntegralC (f i) (L_i i)) :
    ∃ L : ℂ, HasAveragedIntegralC g L ∧ Tendsto L_i l (𝓝 L) := by
  obtain ⟨L, hL, hLtend⟩ := exists_tendsto_of_tendstoUniformly_normed hunif hfi hgi
    fun i ↦ hasAveragedIntegralC_iff_smul.mp (hf i)
  exact ⟨L, hasAveragedIntegralC_iff_smul.mpr hL, hLtend⟩

/-- Sequential existence and limit interchange for complex averaged integrals under uniform
convergence. -/
theorem exists_hasAveragedIntegralC_of_tendstoUniformly
    {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {L_n : ℕ → ℂ}
    (hunif : TendstoUniformly f g atTop)
    (hfi : ∀ n R, IntervalIntegrable (f n) volume (-R) R)
    (hgi : ∀ R, IntervalIntegrable g volume (-R) R)
    (hf : ∀ n, HasAveragedIntegralC (f n) (L_n n)) :
    ∃ L : ℂ, HasAveragedIntegralC g L ∧ Tendsto L_n atTop (𝓝 L) :=
  exists_hasAveragedIntegralC_of_tendstoUniformly_filter hunif hfi hgi hf

/-- Averaged integral of an absolutely summable Fourier series with a unique zero frequency `k₀`:
the averaged integral equals the `k₀`-th coefficient `c k₀`. -/
theorem hasAveragedIntegralC_tsum_exp {ι : Type*}
    {ω : ι → ℝ} {c : ι → ℂ} {k₀ : ι}
    (hω₀ : ω k₀ = 0) (hω_ne : ∀ k ≠ k₀, ω k ≠ 0)
    (hc : Summable (fun k ↦ ‖c k‖)) :
    HasAveragedIntegralC
      (fun x : ℝ ↦ ∑' k, c k * Complex.exp (Complex.I * (ω k : ℂ) * (x : ℂ))) (c k₀) := by
  classical
  let term : ι → ℝ → ℂ := fun k x ↦ c k * Complex.exp (Complex.I * (ω k : ℂ) * (x : ℂ))
  have hterm_norm : ∀ k x, ‖term k x‖ ≤ ‖c k‖ := fun k x ↦ by
    have harg : Complex.I * (ω k : ℂ) * (x : ℂ) = ((ω k * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [term, norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
  have hunif : TendstoUniformly (fun s : Finset ι ↦ fun x : ℝ ↦ ∑ k ∈ s, term k x)
      (fun x : ℝ ↦ ∑' k, term k x) atTop :=
    tendstoUniformly_tsum hc hterm_norm
  have hterm_cont : ∀ k, Continuous (term k) := fun k ↦ by fun_prop
  have hsum_cont : ∀ s : Finset ι, Continuous (fun x : ℝ ↦ ∑ k ∈ s, term k x) := fun s ↦
    continuous_finsetSum s fun k _ ↦ hterm_cont k
  have htsum_cont : Continuous (fun x : ℝ ↦ ∑' k, term k x) :=
    hunif.continuous (Frequently.of_forall hsum_cont)
  have havg_s : ∀ s : Finset ι,
      HasAveragedIntegralC (fun x : ℝ ↦ ∑ k ∈ s, term k x)
        (∑ k ∈ s, c k * (if ω k = 0 then 1 else 0)) := fun s ↦
    HasAveragedIntegralC.finset_sum s
      (fun k _ ↦ (hasAveragedIntegralC_exp_I_mul (ω k)).const_mul (c k))
      (fun k _ R ↦ (hterm_cont k).intervalIntegrable (-R) R)
  obtain ⟨L, hL, hLtend⟩ := exists_hasAveragedIntegralC_of_tendstoUniformly_filter
    hunif
    (fun s R ↦ (hsum_cont s).intervalIntegrable (-R) R)
    (fun R ↦ htsum_cont.intervalIntegrable (-R) R)
    havg_s
  have hL_eq : L = c k₀ := by
    have hconst : Tendsto (fun s : Finset ι ↦ ∑ k ∈ s, c k * (if ω k = 0 then (1 : ℂ) else 0))
        atTop (𝓝 (c k₀)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop ({k₀} : Finset ι)] with s hs
      have hk₀ : k₀ ∈ s := hs (Finset.mem_singleton_self k₀)
      symm
      rw [Finset.sum_eq_single k₀]
      · simp [hω₀]
      · intro k _ hkne
        simp [hω_ne k hkne]
      · intro hnot
        exact absurd hk₀ hnot
    exact tendsto_nhds_unique hLtend hconst
  simpa only [hL_eq] using hL

/-- Rescaling invariance of real averaged integrals under positive dilation `x ↦ x / r`. -/
theorem hasAveragedIntegral_comp_div {f : ℝ → ℝ} {L r : ℝ} (hr : 0 < r)
    (hf : HasAveragedIntegral f L) :
    HasAveragedIntegral (fun x ↦ f (x / r)) L := by
  rw [hasAveragedIntegral_def] at hf ⊢
  have hdiv : Tendsto (fun R : ℝ ↦ R / r) atTop atTop :=
    tendsto_id.atTop_div_const hr
  refine (hf.comp hdiv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hr_ne : r ≠ 0 := hr.ne'
  have hR_ne : R ≠ 0 := hR.ne'
  have hcomp := intervalIntegral.integral_comp_div f hr_ne (a := -R) (b := R)
  simp only [Function.comp_apply, smul_eq_mul, neg_div] at hcomp ⊢
  rw [hcomp]
  field_simp [hr_ne, hR_ne]

/-! ### Differentiation under the averaged integral -/

/-- Repaired differentiation-under-the-averaged-integral theorem: if `φ(x, ·)` has derivative
`φ_t(x, ·)` on `(0, T)` and `φ_t(x, s) → φ_t(x, t)` as `s → t` uniformly in `x ∈ ℝ`, then the
averaged integral `F(s)` of `φ(·, s)` is differentiable at `t` with derivative equal to the
averaged integral of `φ_t(·, t)`. -/
theorem hasDerivAt_averagedIntegral_of_uniformly_continuous_deriv
    {φ φ_t : ℝ → ℝ → ℝ} {T t : ℝ} (ht : t ∈ Set.Ioo 0 T) {F : ℝ → ℝ} {L : ℝ}
    (hderiv : ∀ x : ℝ, ∀ s ∈ Set.Ioo 0 T, HasDerivAt (φ x) (φ_t x s) s)
    (hint_φ : ∀ s ∈ Set.Ioo 0 T, ∀ R : ℝ, IntervalIntegrable (fun x ↦ φ x s) volume (-R) R)
    (hint_φt : ∀ R : ℝ, IntervalIntegrable (fun x ↦ φ_t x t) volume (-R) R)
    (hF : ∀ s ∈ Set.Ioo 0 T, HasAveragedIntegral (fun x ↦ φ x s) (F s))
    (hL : HasAveragedIntegral (fun x ↦ φ_t x t) L)
    (hequicont : ∀ ε > 0, ∃ δ > 0, ∀ s, |s - t| < δ → ∀ x : ℝ, |φ_t x s - φ_t x t| < ε) :
    HasDerivAt F L t := by
  rw [hasDerivAt_iff_tendsto_slope]
  let ψ : ℝ → ℝ → ℝ := fun s x ↦
    if s ∈ Set.Ioo 0 T then (s - t)⁻¹ * (φ x s - φ x t) else φ_t x t
  let Q : ℝ → ℝ := fun s ↦
    if s ∈ Set.Ioo 0 T then (s - t)⁻¹ * (F s - F t) else L
  have hmem_nhds : Set.Ioo 0 T ∈ 𝓝[≠] t :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)
  have hunif : TendstoUniformly ψ (fun x ↦ φ_t x t) (𝓝[≠] t) := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hequicont ε hε
    have hball : Metric.ball t δ ∈ 𝓝[≠] t :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ_pos)
    filter_upwards [hmem_nhds, hball, self_mem_nhdsWithin] with s hs_mem hs_ball hs_ne
    intro x
    have hs_dist : |s - t| < δ := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hs_ball
    simp only [ψ, hs_mem, ↓reduceIte, Real.dist_eq]
    have hne : s ≠ t := hs_ne
    have hslope : ∃ c ∈ Set.Ioo (min s t) (max s t), φ_t x c = (φ x s - φ x t) / (s - t) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hIcc : Set.Icc s t ⊆ Set.Ioo 0 T := fun u hu ↦
          ⟨lt_of_lt_of_le hs_mem.1 hu.1, lt_of_le_of_lt hu.2 ht.2⟩
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (φ x) (φ_t x) hlt
          (fun u hu ↦ (hderiv x u (hIcc hu)).continuousAt.continuousWithinAt)
          (fun u hu ↦ hderiv x u (hIcc ⟨hu.1.le, hu.2.le⟩))
        refine ⟨c, by simpa only [min_eq_left hlt.le, max_eq_right hlt.le] using hc, ?_⟩
        rw [hce, ← neg_div_neg_eq, neg_sub, neg_sub]
      · have hIcc : Set.Icc t s ⊆ Set.Ioo 0 T := fun u hu ↦
          ⟨lt_of_lt_of_le ht.1 hu.1, lt_of_le_of_lt hu.2 hs_mem.2⟩
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (φ x) (φ_t x) hgt
          (fun u hu ↦ (hderiv x u (hIcc hu)).continuousAt.continuousWithinAt)
          (fun u hu ↦ hderiv x u (hIcc ⟨hu.1.le, hu.2.le⟩))
        exact ⟨c, by simpa only [min_eq_right hgt.le, max_eq_left hgt.le] using hc, hce⟩
    obtain ⟨c, hc, hce⟩ := hslope
    have hc_dist : |c - t| < δ := by
      rw [abs_lt] at hs_dist ⊢
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [min_eq_left hlt.le, max_eq_right hlt.le, Set.mem_Ioo] at hc
        constructor <;> linarith
      · simp only [min_eq_right hgt.le, max_eq_left hgt.le, Set.mem_Ioo] at hc
        constructor <;> linarith
    have heq : (s - t)⁻¹ * (φ x s - φ x t) = φ_t x c := by rw [hce, div_eq_inv_mul]
    rw [heq, abs_sub_comm]; exact hδ c hc_dist x
  have hψ_int : ∀ s R, IntervalIntegrable (ψ s) volume (-R) R := fun s R ↦ by
    by_cases hs : s ∈ Set.Ioo 0 T
    · simp only [ψ, hs, ↓reduceIte]; exact ((hint_φ s hs R).sub (hint_φ t ht R)).const_mul _
    · simp only [ψ, hs, ↓reduceIte]; exact hint_φt R
  have hψ_avg : ∀ s, HasAveragedIntegral (ψ s) (Q s) := fun s ↦ by
    by_cases hs : s ∈ Set.Ioo 0 T
    · simp only [ψ, Q, hs, ↓reduceIte]
      exact ((hF s hs).sub (hF t ht) (hint_φ s hs) (hint_φ t ht)).const_mul _
    · simp only [ψ, Q, hs, ↓reduceIte]; exact hL
  refine (hasAveragedIntegral_tendsto_of_tendstoUniformly_filter
    hunif hψ_int hint_φt hL hψ_avg).congr' ?_
  filter_upwards [hmem_nhds] with s hs
  simp only [Q, hs, ↓reduceIte, slope_def_field, div_eq_inv_mul]

/-! ### Counterexample to the unguarded exchange of derivative and averaged integral -/

private noncomputable def counterexPhi (x t : ℝ) : ℝ :=
  (t - 1 / 2) ^ 3 * x ^ 2 / (1 + x ^ 2 * (t - 1 / 2) ^ 2)

private noncomputable def counterexPhiDeriv (x t : ℝ) : ℝ :=
  (t - 1 / 2) ^ 2 * x ^ 2 * (3 + x ^ 2 * (t - 1 / 2) ^ 2) /
    (1 + x ^ 2 * (t - 1 / 2) ^ 2) ^ 2

private lemma counterex_denom_pos (x t : ℝ) : 0 < 1 + x ^ 2 * (t - 1 / 2) ^ 2 := by
  positivity

private lemma counterex_hasDerivAt (x t : ℝ) :
    HasDerivAt (counterexPhi x) (counterexPhiDeriv x t) t := by
  have hd : 1 + x ^ 2 * (t - 1 / 2) ^ 2 ≠ 0 := (counterex_denom_pos x t).ne'
  have hsub : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2)
  have hpow3 : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 3) (3 * (t - 1 / 2) ^ 2) t := by
    convert hsub.pow 3 using 1; ring
  have hpow2 : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 2) (2 * (t - 1 / 2)) t := by
    convert hsub.pow 2 using 1; ring
  have hdiv := (hpow3.mul_const (x ^ 2)).div ((hpow2.const_mul (x ^ 2)).const_add 1) hd
  change HasDerivAt (counterexPhi x) _ t at hdiv
  convert hdiv using 1
  simp only [counterexPhiDeriv]
  ring

private lemma hasAveragedIntegral_inv_one_add_sq_mul {a : ℝ} (ha : a ≠ 0) :
    HasAveragedIntegral (fun x : ℝ ↦ (1 + (a * x) ^ 2)⁻¹) 0 := by
  rw [hasAveragedIntegral_def]
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hbound : Tendsto (fun R : ℝ ↦ (2 * R)⁻¹ * (Real.pi / |a|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ (2 * R)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2))
    simpa only [zero_mul] using h1.mul_const (Real.pi / |a|)
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hint_pos : 0 ≤ ∫ x in (-R)..R, (1 + (a * x) ^ 2)⁻¹ :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hint_pos)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ Real.arctan (a * y) / a) (1 + (a * x) ^ 2)⁻¹ x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id x).const_mul a
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.arctan (a * y)) ((1 + (a * x) ^ 2)⁻¹ * a) x :=
      (Real.hasDerivAt_arctan' (a * x)).comp x h1
    convert h2.div_const a using 1
    field_simp [ha]
  have hcont : Continuous (fun x : ℝ ↦ (1 + (a * x) ^ 2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun x ↦ by positivity
  have heval : ∫ x in (-R)..R, (1 + (a * x) ^ 2)⁻¹ =
      Real.arctan (a * R) / a - Real.arctan (a * (-R)) / a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (hcont.intervalIntegrable (-R) R)
  rw [heval, ← sub_div, mul_neg, Real.arctan_neg, sub_neg_eq_add, ← two_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine div_le_div_of_nonneg_right ?_ ha_pos.le
  have hlt : |Real.arctan (a * R)| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  linarith

private lemma counterex_hasAveragedIntegral_phi (t : ℝ) :
    HasAveragedIntegral (fun x ↦ counterexPhi x t) (t - 1 / 2) := by
  by_cases ht : t = 1 / 2
  · subst ht
    simpa only [sub_self] using hasAveragedIntegral_zero.congr fun x ↦ by simp [counterexPhi]
  · set u : ℝ := t - 1 / 2
    have hu : u ≠ 0 := sub_ne_zero.mpr ht
    have hident : ∀ x : ℝ, counterexPhi x t = u - u * (1 + (u * x) ^ 2)⁻¹ := fun x ↦ by
      have hd : 1 + x ^ 2 * u ^ 2 ≠ 0 := by positivity
      have hux : 1 + (u * x) ^ 2 = 1 + x ^ 2 * u ^ 2 := by ring
      simp only [counterexPhi, u]; rw [hux]; field_simp [hd]; ring
    have hrem : HasAveragedIntegral (fun x : ℝ ↦ u * (1 + (u * x) ^ 2)⁻¹) 0 := by
      simpa only [mul_zero] using (hasAveragedIntegral_inv_one_add_sq_mul hu).const_mul u
    have hrem_cont : Continuous (fun x : ℝ ↦ u * (1 + (u * x) ^ 2)⁻¹) :=
      continuous_const.mul (Continuous.inv₀ (by fun_prop) fun x ↦ by positivity)
    have hsub := (hasAveragedIntegral_const u).sub hrem
      (fun R ↦ continuous_const.intervalIntegrable (-R) R)
      (fun R ↦ hrem_cont.intervalIntegrable (-R) R)
    simpa only [sub_zero] using hsub.congr fun x ↦ (hident x).symm

private lemma counterex_hasAveragedIntegral_deriv (t : ℝ) :
    HasAveragedIntegral (fun x ↦ counterexPhiDeriv x t) (if t = 1 / 2 then 0 else 1) := by
  by_cases ht : t = 1 / 2
  · subst ht
    simp only [↓reduceIte]
    exact hasAveragedIntegral_zero.congr fun x ↦ by simp [counterexPhiDeriv]
  · simp only [ht, ↓reduceIte]
    set u : ℝ := t - 1 / 2
    have hu : u ≠ 0 := sub_ne_zero.mpr ht
    have hdiff_le : ∀ x : ℝ, |counterexPhiDeriv x t - 1| ≤ (1 + (u * x) ^ 2)⁻¹ := by
      intro x
      have hd : 0 < 1 + (u * x) ^ 2 := by positivity
      have hux : 1 + x ^ 2 * u ^ 2 = 1 + (u * x) ^ 2 := by ring
      have hdiff_eq : counterexPhiDeriv x t - 1 = (u ^ 2 * x ^ 2 - 1) / (1 + (u * x) ^ 2) ^ 2 := by
        simp only [counterexPhiDeriv, u]; rw [hux]; field_simp [hd.ne']; ring
      rw [hdiff_eq, abs_div, abs_of_pos (sq_pos_of_pos hd)]
      have hnum_le : |u ^ 2 * x ^ 2 - 1| ≤ 1 + (u * x) ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u * x)]
      calc
        |u ^ 2 * x ^ 2 - 1| / (1 + (u * x) ^ 2) ^ 2
          ≤ (1 + (u * x) ^ 2) / (1 + (u * x) ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
        _ = (1 + (u * x) ^ 2)⁻¹ := by field_simp [hd.ne']
    have hcont_d : Continuous (fun x ↦ counterexPhiDeriv x t) := by
      unfold counterexPhiDeriv
      exact Continuous.div (by fun_prop) (by fun_prop)
        fun x ↦ pow_ne_zero 2 (counterex_denom_pos x t).ne'
    have hcont_inv : Continuous (fun x : ℝ ↦ (1 + (u * x) ^ 2)⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun x ↦ by positivity
    have hdiff_avg : HasAveragedIntegral (fun x ↦ counterexPhiDeriv x t - 1) 0 := by
      rw [hasAveragedIntegral_def]
      refine squeeze_zero_norm' ?_ (hasAveragedIntegral_inv_one_add_sq_mul hu)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have h2R : 0 < 2 * R := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr h2R)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h2R.le)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := -R) (b := R)
        (f := fun x ↦ counterexPhiDeriv x t - 1) (g := fun x ↦ (1 + (u * x) ^ 2)⁻¹) (by linarith)
        (Eventually.of_forall fun x _ ↦ by simpa only [Real.norm_eq_abs] using hdiff_le x)
        (hcont_inv.intervalIntegrable (-R) R)
      simpa only [Real.norm_eq_abs] using hnorm
    have hsub := hdiff_avg.add (hasAveragedIntegral_const (1 : ℝ))
      (fun R ↦ (hcont_d.sub continuous_const).intervalIntegrable (-R) R)
      (fun R ↦ continuous_const.intervalIntegrable (-R) R)
    simpa only [zero_add, sub_add_cancel] using hsub

/-- Counterexample to the unguarded statement of exchange of derivative and averaged integral:
there exist `φ, φ_t : ℝ → ℝ → ℝ` on `(0, 1)` such that `φ(x, ·)` has continuous derivative
`φ_t(x, ·)` everywhere, `φ(·, t)` and `φ_t(·, t)` are continuous (hence interval integrable on
`[-R, R]`) and admit averaged integrals for every `t ∈ (0, 1)`, the averaged-integral function
`F(t)` is differentiable on `(0, 1)`, yet
`deriv F (1 / 2) ≠ averagedIntegral (fun x ↦ φ_t x (1 / 2))`. -/
theorem exists_counterexample_exchangeDerivandInt :
    ∃ (φ φ_t : ℝ → ℝ → ℝ) (F : ℝ → ℝ),
      (∀ x t, HasDerivAt (φ x) (φ_t x t) t) ∧
      (∀ x, Continuous (φ_t x)) ∧
      (∀ t, Continuous (fun x ↦ φ x t)) ∧
      (∀ t, Continuous (fun x ↦ φ_t x t)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasAveragedIntegral (fun x ↦ φ x t) (F t)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ L, HasAveragedIntegral (fun x ↦ φ_t x t) L) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ F t) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      deriv F (1 / 2) ≠ averagedIntegral (fun x ↦ φ_t x (1 / 2)) := by
  refine ⟨counterexPhi, counterexPhiDeriv, fun t ↦ t - 1 / 2, counterex_hasDerivAt,
    ?_, ?_, ?_, fun t _ ↦ counterex_hasAveragedIntegral_phi t,
    fun t _ ↦ ⟨if t = 1 / 2 then 0 else 1, counterex_hasAveragedIntegral_deriv t⟩,
    fun t _ ↦ ((hasDerivAt_id t).sub_const (1 / 2)).differentiableAt, by norm_num, ?_⟩
  · intro x; unfold counterexPhiDeriv
    exact Continuous.div (by fun_prop) (by fun_prop) fun t ↦
      pow_ne_zero 2 (counterex_denom_pos x t).ne'
  · intro t; unfold counterexPhi
    exact Continuous.div (by fun_prop) (by fun_prop) fun x ↦ (counterex_denom_pos x t).ne'
  · intro t; unfold counterexPhiDeriv
    exact Continuous.div (by fun_prop) (by fun_prop) fun x ↦
      pow_ne_zero 2 (counterex_denom_pos x t).ne'
  · have hderivF : deriv (fun t : ℝ ↦ t - 1 / 2) (1 / 2) = 1 :=
      ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).deriv
    have havg : averagedIntegral (fun x ↦ counterexPhiDeriv x (1 / 2)) = 0 := by
      have h := counterex_hasAveragedIntegral_deriv (1 / 2)
      simp only [↓reduceIte] at h
      exact h.averagedIntegral_eq
    rw [hderivF, havg]
    norm_num

end Papers.arxiv_2412_12457

end
