module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "Some remarks on regularized Shannon sampling formulas", arXiv:2407.16401,
   https://arxiv.org/abs/2407.16401, DOI: https://doi.org/10.1007/s10543-025-01081-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16401.Defs

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Bandlimited Sinc Building Blocks and Section 3–5 Test Function

Formalizes the reusable bandlimited sinc-pair and shifted-sinc families and the normalized
two-sinc test function (`eq:testfunction`) used in the counterexample of Section 2 and the
numerical optimality examples of Sections 3–5 in Kircheis, Potts, and Tasche (*Some remarks on
regularized Shannon sampling formulas*, `arXiv:2407.16401`):

* `sincPairSpectrum`, `sincPair`, and `sincShiftSpectrum`, `sincShift`, with their exact
  inverse Bochner–Fourier formulas, continuity, `IsBandLimited`, and $L^2(\mathbb{R})$ norm
  formulas (`norm_sq_toLp_sincPair`, `norm_toLp_sincShift`).
* `testFunction`: the normalized $\delta$-bandlimited function of `eq:testfunction` with
  $\|f\|_{L^2(\mathbb{R})} = 1$ for $0 < \delta \le \pi$ (`isBandLimited_testFunction`,
  `norm_toLp_testFunction`).

## Source correspondence

* `arxiv.tex`: Section 2 (`Theorem:approxerror` counterexample)
  and Sections 3–5 (`Example:ex:opt_params_Gauss`, `eq:testfunction`, `ex:opt_params_sinh`,
  `ex:opt_params_cKB`).

## Formalization Notes

None in this bandlimited test-function module.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_16401

open Filter MeasureTheory Set
open scoped Topology FourierTransform InnerProductSpace

/-! ### Bandlimited sinc-pair and sinc-shift building blocks -/

/-- Spectrum of a linear combination of a centered and shifted dilated sinc function on
`[-δ, δ]`: `ξ ↦ 1_{[-δ, δ]}(ξ) * (√(π / 2) / δ) * (a + b * exp (-i ξ s))`. -/
def sincPairSpectrum (δ a b s ξ : ℝ) : ℂ :=
  Set.indicator (Set.Icc (-δ) δ)
    (fun τ ↦ (((Real.sqrt (Real.pi / 2) / δ : ℝ) : ℂ) *
      ((a : ℂ) + (b : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (s : ℂ))))) ξ

/-- Definitional unfolding of `sincPairSpectrum`. -/
theorem sincPairSpectrum_def (δ a b s ξ : ℝ) :
    sincPairSpectrum δ a b s ξ =
      Set.indicator (Set.Icc (-δ) δ)
        (fun τ ↦ (((Real.sqrt (Real.pi / 2) / δ : ℝ) : ℂ) *
          ((a : ℂ) + (b : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (s : ℂ))))) ξ := by
  unfold sincPairSpectrum; rfl

/-- Evaluation formula for `sincPairSpectrum`. -/
@[simp, grind =]
theorem sincPairSpectrum_apply (δ a b s ξ : ℝ) :
    sincPairSpectrum δ a b s ξ =
      Set.indicator (Set.Icc (-δ) δ)
        (fun τ ↦ (((Real.sqrt (Real.pi / 2) / δ : ℝ) : ℂ) *
          ((a : ℂ) + (b : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (s : ℂ))))) ξ := by
  unfold sincPairSpectrum; rfl

/-- Linear combination of a centered and shifted dilated sinc function with bandwidth `δ`:
`t ↦ a * sincPi ((δ / π) * t) + b * sincPi ((δ / π) * (t - s))`. -/
def sincPair (δ a b s t : ℝ) : ℂ :=
  ((a * Real.sincPi ((δ / Real.pi) * t) +
    b * Real.sincPi ((δ / Real.pi) * (t - s)) : ℝ) : ℂ)

/-- Definitional unfolding of `sincPair`. -/
theorem sincPair_def (δ a b s t : ℝ) :
    sincPair δ a b s t =
      ((a * Real.sincPi ((δ / Real.pi) * t) +
        b * Real.sincPi ((δ / Real.pi) * (t - s)) : ℝ) : ℂ) := by
  unfold sincPair; rfl

/-- Evaluation formula for `sincPair`. -/
@[simp, grind =]
theorem sincPair_apply (δ a b s t : ℝ) :
    sincPair δ a b s t =
      ((a * Real.sincPi ((δ / Real.pi) * t) +
        b * Real.sincPi ((δ / Real.pi) * (t - s)) : ℝ) : ℂ) := by
  unfold sincPair; rfl

/-- Spectrum of `sincShift δ s`, supported on `[-δ, δ]`:
`ξ ↦ 1_{[-δ, δ]}(ξ) * (√(2 δ))⁻¹ * exp (-i ξ s)`. -/
def sincShiftSpectrum (δ s ξ : ℝ) : ℂ :=
  Set.indicator (Set.Icc (-δ) δ)
    (fun τ ↦ (((Real.sqrt (2 * δ))⁻¹ : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (τ : ℂ) * (s : ℂ))) ξ

/-- Definitional unfolding of `sincShiftSpectrum`. -/
theorem sincShiftSpectrum_def (δ s ξ : ℝ) :
    sincShiftSpectrum δ s ξ =
      Set.indicator (Set.Icc (-δ) δ)
        (fun τ ↦ (((Real.sqrt (2 * δ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (τ : ℂ) * (s : ℂ))) ξ := by
  unfold sincShiftSpectrum; rfl

/-- Evaluation formula for `sincShiftSpectrum`. -/
@[simp, grind =]
theorem sincShiftSpectrum_apply (δ s ξ : ℝ) :
    sincShiftSpectrum δ s ξ =
      Set.indicator (Set.Icc (-δ) δ)
        (fun τ ↦ (((Real.sqrt (2 * δ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (τ : ℂ) * (s : ℂ))) ξ := by
  unfold sincShiftSpectrum; rfl

/-- Unit-$L^2$-normalized shifted sinc function of bandwidth `δ > 0` centered at `s`:
`t ↦ √(δ / π) * sincPi ((δ / π) * (t - s))`. -/
def sincShift (δ s t : ℝ) : ℂ :=
  ((Real.sqrt (δ / Real.pi) * Real.sincPi ((δ / Real.pi) * (t - s)) : ℝ) : ℂ)

/-- Definitional unfolding of `sincShift`. -/
theorem sincShift_def (δ s t : ℝ) :
    sincShift δ s t =
      ((Real.sqrt (δ / Real.pi) * Real.sincPi ((δ / Real.pi) * (t - s)) : ℝ) : ℂ) := by
  unfold sincShift; rfl

/-- Evaluation formula for `sincShift`. -/
@[simp, grind =]
theorem sincShift_apply (δ s t : ℝ) :
    sincShift δ s t =
      ((Real.sqrt (δ / Real.pi) * Real.sincPi ((δ / Real.pi) * (t - s)) : ℝ) : ℂ) := by
  unfold sincShift; rfl

/-- `sincShift` is the special case `a = 0, b = √(δ / π)` of `sincPair`. -/
theorem sincShift_eq_sincPair (δ s t : ℝ) :
    sincShift δ s t = sincPair δ 0 (Real.sqrt (δ / Real.pi)) s t := by
  simp [sincShift_apply, sincPair_apply]

/-- `sincShiftSpectrum` equals `sincPairSpectrum` at `a = 0, b = √(δ / π)` for `0 < δ`. -/
theorem sincShiftSpectrum_eq_sincPairSpectrum {δ : ℝ} (hδ : 0 < δ) (s ξ : ℝ) :
    sincShiftSpectrum δ s ξ = sincPairSpectrum δ 0 (Real.sqrt (δ / Real.pi)) s ξ := by
  rw [sincShiftSpectrum_apply, sincPairSpectrum_apply]
  by_cases hξ : ξ ∈ Set.Icc (-δ) δ
  · simp only [Set.indicator_of_mem hξ, Complex.ofReal_zero, zero_add, ← mul_assoc]
    congr 1; rw [← Complex.ofReal_mul]; congr 1
    have h1 : Real.sqrt (Real.pi / 2) * Real.sqrt (δ / Real.pi) = Real.sqrt (δ / 2) := by
      rw [← Real.sqrt_mul (by positivity),
        show (Real.pi / 2) * (δ / Real.pi) = δ / 2 by field_simp [Real.pi_ne_zero]]
    rw [div_mul_eq_mul_div, h1, inv_eq_one_div,
      div_eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne' hδ.ne', one_mul,
      ← Real.sqrt_mul (by positivity),
      show (δ / 2) * (2 * δ) = δ ^ 2 by ring, Real.sqrt_sq hδ.le]
  · simp [Set.indicator_of_notMem hξ]

private lemma norm_exp_neg_I_mul_real (a b : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show -Complex.I * (a : ℂ) * (b : ℂ) = ((-(a * b) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma lp_norm_sq_eq_integral_norm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

private lemma bochnerFourierInv_exp_indicator_Icc {δ : ℝ} (hδ : 0 ≤ δ) (s x : ℝ) :
    bochnerFourierInv
        (Set.indicator (Set.Icc (-δ) δ)
          (fun τ ↦ Complex.exp (-Complex.I * (τ : ℂ) * (s : ℂ)))) x =
      ((Real.sqrt (2 / Real.pi) * δ * Real.sinc (δ * (x - s)) : ℝ) : ℂ) := by
  rw [← bochnerFourierInv_indicator_Icc hδ (x - s), bochnerFourierInv_def, bochnerFourierInv_def]
  congr 1
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  by_cases hτ : τ ∈ Set.Icc (-δ) δ
  · simp only [Set.indicator_of_mem hτ, smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  · simp [Set.indicator_of_notMem hτ]

/-- Exact inverse Bochner–Fourier transform of `sincPairSpectrum δ a b s`. -/
theorem bochnerFourierInv_sincPairSpectrum {δ : ℝ} (hδ : 0 < δ) (a b s t : ℝ) :
    bochnerFourierInv (sincPairSpectrum δ a b s) t = sincPair δ a b s t := by
  let c : ℝ := Real.sqrt (Real.pi / 2) / δ
  let g₀ : ℝ → ℂ := Set.indicator (Set.Icc (-δ) δ) (fun _ ↦ (1 : ℂ))
  let g₁ : ℝ → ℂ := Set.indicator (Set.Icc (-δ) δ)
    (fun τ ↦ Complex.exp (-Complex.I * (τ : ℂ) * (s : ℂ)))
  have hg_int : ∀ f : ℝ → ℂ, Continuous f → Integrable
      (fun τ : ℝ ↦ Complex.exp (((⟪τ, t⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        Set.indicator (Set.Icc (-δ) δ) f τ) := fun f hf ↦ by
    have hcont : Continuous fun τ : ℝ ↦ Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I) * f τ :=
      (Complex.continuous_exp.comp (by fun_prop)).mul hf
    refine ((hcont.continuousOn.integrableOn_Icc (a := -δ) (b := δ)).integrable_indicator
      measurableSet_Icc).congr (.of_forall fun τ ↦ ?_)
    by_cases hτ : τ ∈ Set.Icc (-δ) δ <;> simp [hτ, RCLike.inner_apply, mul_comm]
  have hsplit : bochnerFourierInv (sincPairSpectrum δ a b s) t =
      ((c : ℝ) : ℂ) * ((a : ℂ) * bochnerFourierInv g₀ t + (b : ℂ) * bochnerFourierInv g₁ t) := by
    let k₀ : ℝ → ℂ := fun τ ↦ Complex.exp (((⟪τ, t⟫_ℝ : ℝ) : ℂ) * Complex.I) • g₀ τ
    let k₁ : ℝ → ℂ := fun τ ↦ Complex.exp (((⟪τ, t⟫_ℝ : ℝ) : ℂ) * Complex.I) • g₁ τ
    have hk0 : Integrable k₀ := hg_int _ continuous_const
    have hk1 : Integrable k₁ := hg_int _ (by fun_prop)
    have hsplit_int :
        (∫ τ : ℝ, Complex.exp (((⟪τ, t⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          sincPairSpectrum δ a b s τ) =
          ((c : ℝ) : ℂ) * ((a : ℂ) * (∫ τ : ℝ, k₀ τ) + (b : ℂ) * (∫ τ : ℝ, k₁ τ)) := by
      rw [← integral_const_mul (a : ℂ), ← integral_const_mul (b : ℂ),
        ← integral_add (hk0.const_mul _) (hk1.const_mul _), ← integral_const_mul ((c : ℝ) : ℂ)]
      refine integral_congr_ae (.of_forall fun τ ↦ ?_)
      by_cases hτ : τ ∈ Set.Icc (-δ) δ
      · simp only [k₀, k₁, sincPairSpectrum_apply, g₀, g₁, Set.indicator_of_mem hτ,
          smul_eq_mul, c]; ring
      · simp [k₀, k₁, sincPairSpectrum_apply, g₀, g₁, Set.indicator_of_notMem hτ]
    simp_rw [bochnerFourierInv_def, Module.finrank_self ℝ, Nat.cast_one, Complex.real_smul]
    rw [hsplit_int]
    change (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * _ =
      (c : ℂ) * ((a : ℂ) * ((((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ τ : ℝ, k₀ τ) +
        (b : ℂ) * ((((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ τ : ℝ, k₁ τ))
    ring
  rw [hsplit, bochnerFourierInv_indicator_Icc hδ.le t,
    bochnerFourierInv_exp_indicator_Icc hδ.le s t, sincPair_apply]
  have hfac : c * (Real.sqrt (2 / Real.pi) * δ) = 1 := by
    have hsq : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show (Real.pi / 2) * (2 / Real.pi) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one]
    dsimp [c]; field_simp [hδ.ne']; linarith
  have harg : ∀ u : ℝ, Real.sinc (δ * u) = Real.sincPi ((δ / Real.pi) * u) := fun u ↦ by
    rw [Real.sincPi_def,
      show Real.pi * ((δ / Real.pi) * u) = δ * u by field_simp [Real.pi_ne_zero]]
  rw [harg t, harg (t - s)]
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul]
  congr 1
  calc c * (a * (Real.sqrt (2 / Real.pi) * δ * Real.sincPi ((δ / Real.pi) * t)) +
        b * (Real.sqrt (2 / Real.pi) * δ * Real.sincPi ((δ / Real.pi) * (t - s))))
      = (c * (Real.sqrt (2 / Real.pi) * δ)) * (a * Real.sincPi ((δ / Real.pi) * t) +
          b * Real.sincPi ((δ / Real.pi) * (t - s))) := by ring
    _ = a * Real.sincPi ((δ / Real.pi) * t) + b * Real.sincPi ((δ / Real.pi) * (t - s)) := by
        rw [hfac, one_mul]

/-- Exact inverse Bochner–Fourier transform of `sincShiftSpectrum δ s`. -/
theorem bochnerFourierInv_sincShiftSpectrum {δ : ℝ} (hδ : 0 < δ) (s t : ℝ) :
    bochnerFourierInv (sincShiftSpectrum δ s) t = sincShift δ s t := by
  have heq : sincShiftSpectrum δ s = sincPairSpectrum δ 0 (Real.sqrt (δ / Real.pi)) s :=
    funext (sincShiftSpectrum_eq_sincPairSpectrum hδ s)
  rw [heq, bochnerFourierInv_sincPairSpectrum hδ, sincShift_eq_sincPair]

/-- Continuity of `sincPair δ a b s`. -/
@[fun_prop]
theorem continuous_sincPair (δ a b s : ℝ) : Continuous (sincPair δ a b s) := by
  rw [funext (sincPair_apply δ a b s)]
  exact Complex.continuous_ofReal.comp
    ((continuous_const.mul (Real.continuous_sincPi.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_sincPi.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))))

/-- Continuity of `sincShift δ s`. -/
@[fun_prop]
theorem continuous_sincShift (δ s : ℝ) : Continuous (sincShift δ s) := by
  rw [funext (sincShift_eq_sincPair δ s)]; fun_prop

/-- `sincPairSpectrum δ a b s` is integrable on `ℝ`. -/
theorem integrable_sincPairSpectrum (δ a b s : ℝ) :
    Integrable (sincPairSpectrum δ a b s) volume := by
  rw [funext (sincPairSpectrum_apply δ a b s)]
  have hcont : Continuous fun τ : ℝ ↦ (((Real.sqrt (Real.pi / 2) / δ : ℝ) : ℂ) *
      ((a : ℂ) + (b : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (s : ℂ)))) := by fun_prop
  exact (hcont.continuousOn.integrableOn_Icc (a := -δ) (b := δ)).integrable_indicator
    measurableSet_Icc

/-- `sincPairSpectrum δ a b s` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_two_sincPairSpectrum (δ a b s : ℝ) : MemLp (sincPairSpectrum δ a b s) 2 volume := by
  have hint := integrable_sincPairSpectrum δ a b s
  refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr ?_
  let C : ℝ := (|Real.sqrt (Real.pi / 2) / δ| * (|a| + |b|)) ^ 2
  have hfin : volume (Set.Icc (-δ) δ) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  refine ((integrableOn_const (hs := hfin) (C := C)).integrable_indicator measurableSet_Icc).mono'
    (hint.aestronglyMeasurable.norm.pow 2) (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hξ : ξ ∈ Set.Icc (-δ) δ
  · rw [Set.indicator_of_mem hξ, sincPairSpectrum_apply, Set.indicator_of_mem hξ, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hnorm : ‖(a : ℂ) + (b : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (s : ℂ))‖ ≤
        |a| + |b| :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          norm_exp_neg_I_mul_real, mul_one])
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)) 2
  · simp [sincPairSpectrum_apply, Set.indicator_of_notMem hξ]

/-- `sincPair δ a b s` is `δ`-bandlimited on `ℝ` for every `0 < δ`. -/
theorem isBandLimited_sincPair {δ : ℝ} (hδ : 0 < δ) (a b s : ℝ) :
    IsBandLimited δ (sincPair δ a b s) := by
  have hmem := memLp_two_sincPairSpectrum δ a b s
  have hint := integrable_sincPairSpectrum δ a b s
  rw [isBandLimited_def]
  refine ⟨hmem.toLp (sincPairSpectrum δ a b s), ?_, ?_⟩
  · filter_upwards [hmem.coeFn_toLp] with ξ hξ hgt
    rw [hξ, sincPairSpectrum_apply, Set.indicator_of_notMem]
    exact fun hmemIcc ↦ not_le_of_gt (by rwa [Real.norm_eq_abs] at hgt) (abs_le.mpr hmemIcc)
  · filter_upwards [hint.coeFn_bochnerPlancherelEquiv_symm_toLp hmem] with t ht
    rw [ht, bochnerFourierInv_sincPairSpectrum hδ a b s t]

/-- `sincShift δ s` is `δ`-bandlimited on `ℝ` for every `0 < δ`. -/
theorem isBandLimited_sincShift {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    IsBandLimited δ (sincShift δ s) := by
  rw [funext (sincShift_eq_sincPair δ s)]
  exact isBandLimited_sincPair hδ 0 (Real.sqrt (δ / Real.pi)) s

private lemma norm_sq_add_mul_cexp_neg_I (a b s ξ : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (s : ℂ))‖ ^ 2 =
      a ^ 2 + b ^ 2 + 2 * a * b * Real.cos (s * ξ) := by
  have hexp : Complex.exp (-Complex.I * (ξ : ℂ) * (s : ℂ)) =
      (Real.cos (s * ξ) : ℂ) - (Real.sin (s * ξ) : ℂ) * Complex.I := by
    rw [show -Complex.I * (ξ : ℂ) * (s : ℂ) = ((-(s * ξ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hexp, ← Complex.normSq_eq_norm_sq,
    show (a : ℂ) + (b : ℂ) * ((Real.cos (s * ξ) : ℂ) - (Real.sin (s * ξ) : ℂ) * Complex.I) =
      ((a + b * Real.cos (s * ξ) : ℝ) : ℂ) +
        ((-(b * Real.sin (s * ξ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.normSq_add_mul_I]
  nlinarith [Real.sin_sq_add_cos_sq (s * ξ)]

private lemma integral_Icc_cos_mul (δ s : ℝ) (hδ : 0 < δ) :
    (∫ ξ in (-δ)..δ, Real.cos (s * ξ)) = 2 * δ * Real.sinc (δ * s) := by
  by_cases hs : s = 0
  · subst hs; simp; ring
  · have hderiv : ∀ ξ ∈ Set.uIcc (-δ) δ,
        HasDerivAt (fun x : ℝ ↦ Real.sin (s * x) / s) (Real.cos (s * ξ)) ξ := fun ξ _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ s * x) s ξ := by
        simpa using (hasDerivAt_id' ξ).const_mul s
      convert hlin.sin.div_const s using 1; field_simp [hs]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
      mul_neg, Real.sin_neg, neg_div, sub_neg_eq_add, ← two_mul,
      Real.sinc_of_ne_zero (mul_ne_zero hδ.ne' hs), mul_comm s δ]
    field_simp [hs, hδ.ne']

/-- Exact $L^2$ norm squared of `sincPair δ a b s` for `0 < δ`:
`‖sincPair δ a b s‖_{L²}^2 = (π / δ) * (a^2 + b^2 + 2 a b sinc(δ s))`. -/
theorem norm_sq_toLp_sincPair {δ : ℝ} (hδ : 0 < δ) (a b s : ℝ) :
    ‖(isBandLimited_sincPair hδ a b s).memLp_two.toLp (sincPair δ a b s)‖ ^ 2 =
      (Real.pi / δ) * (a ^ 2 + b ^ 2 + 2 * a * b * Real.sinc (δ * s)) := by
  let fLp := (isBandLimited_sincPair hδ a b s).memLp_two.toLp (sincPair δ a b s)
  let gLp := (memLp_two_sincPairSpectrum δ a b s).toLp (sincPairSpectrum δ a b s)
  have hinv : fLp = (Lp.bochnerPlancherelEquiv ℝ ℂ).symm gLp := by
    apply Lp.ext
    filter_upwards [(isBandLimited_sincPair hδ a b s).memLp_two.coeFn_toLp,
      (integrable_sincPairSpectrum δ a b s).coeFn_bochnerPlancherelEquiv_symm_toLp
        (memLp_two_sincPairSpectrum δ a b s)] with t ht1 ht2
    rw [ht1, ht2, bochnerFourierInv_sincPairSpectrum hδ a b s t]
  have hnorm_sq : ‖fLp‖ ^ 2 = ∫ ξ : ℝ, ‖sincPairSpectrum δ a b s ξ‖ ^ 2 := by
    rw [hinv, (Lp.bochnerPlancherelEquiv ℝ ℂ).symm.norm_map gLp, lp_norm_sq_eq_integral_norm_sq]
    exact integral_congr_ae ((memLp_two_sincPairSpectrum δ a b s).coeFn_toLp.mono fun ξ hξ ↦ by
      dsimp only; rw [hξ])
  rw [show ‖(isBandLimited_sincPair hδ a b s).memLp_two.toLp (sincPair δ a b s)‖ ^ 2 = ‖fLp‖ ^ 2
      from rfl, hnorm_sq]
  have heq_ind :
      (fun ξ : ℝ ↦ ‖sincPairSpectrum δ a b s ξ‖ ^ 2) =
        Set.indicator (Set.Icc (-δ) δ) (fun ξ : ℝ ↦
          (Real.pi / (2 * δ ^ 2)) * (a ^ 2 + b ^ 2 + 2 * a * b * Real.cos (s * ξ))) := by
    ext ξ
    by_cases hξ : ξ ∈ Set.Icc (-δ) δ
    · simp only [Set.indicator_of_mem hξ, sincPairSpectrum_apply, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_add_mul_cexp_neg_I]
      congr 1; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    · simp [sincPairSpectrum_apply, Set.indicator_of_notMem hξ]
  rw [heq_ind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (f := fun _ ↦ a ^ 2 + b ^ 2)
      (g := fun ξ ↦ 2 * a * b * Real.cos (s * ξ)) intervalIntegrable_const
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul _
        |>.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_Icc_cos_mul δ s hδ, show δ - -δ = 2 * δ by ring]
  field_simp [hδ.ne']

/-- Unit $L^2$-norm of `sincShift δ s` for every `0 < δ` and `s : ℝ`. -/
theorem norm_toLp_sincShift {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    ‖(isBandLimited_sincShift hδ s).memLp_two.toLp (sincShift δ s)‖ = 1 := by
  have hbl := isBandLimited_sincPair hδ 0 (Real.sqrt (δ / Real.pi)) s
  have heq : (isBandLimited_sincShift hδ s).memLp_two.toLp (sincShift δ s) =
      hbl.memLp_two.toLp (sincPair δ 0 (Real.sqrt (δ / Real.pi)) s) := by
    apply Lp.ext
    filter_upwards [(isBandLimited_sincShift hδ s).memLp_two.coeFn_toLp,
      hbl.memLp_two.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, sincShift_eq_sincPair]
  have hsq : ‖(isBandLimited_sincShift hδ s).memLp_two.toLp (sincShift δ s)‖ ^ 2 = 1 := by
    rw [heq, norm_sq_toLp_sincPair hδ 0 (Real.sqrt (δ / Real.pi)) s, zero_pow two_ne_zero,
      zero_add, Real.sq_sqrt (by positivity), mul_zero, zero_mul, zero_mul, add_zero]
    field_simp [hδ.ne', Real.pi_ne_zero]
  nlinarith [norm_nonneg ((isBandLimited_sincShift hδ s).memLp_two.toLp (sincShift δ s))]

/-! ### Normalized two-sinc test function (`eq:testfunction`) -/

/-- The normalized $\delta$-bandlimited two-sinc test function of `eq:testfunction`:
`f(t) = (2δ / √(5πδ + 4π sin δ)) * (sincPi (δ t / π) + (1 / 2) * sincPi (δ (t - 1) / π))`. -/
def testFunction (δ t : ℝ) : ℂ :=
  let c : ℝ := 2 * δ / Real.sqrt (5 * Real.pi * δ + 4 * Real.pi * Real.sin δ)
  sincPair δ c (c / 2) 1 t

/-- Definitional unfolding of `testFunction`. -/
theorem testFunction_def (δ t : ℝ) :
    testFunction δ t =
      let c : ℝ := 2 * δ / Real.sqrt (5 * Real.pi * δ + 4 * Real.pi * Real.sin δ)
      sincPair δ c (c / 2) 1 t := by
  unfold testFunction; rfl

/-- Evaluation formula for `testFunction`. -/
theorem testFunction_apply (δ t : ℝ) :
    testFunction δ t =
      let c : ℝ := 2 * δ / Real.sqrt (5 * Real.pi * δ + 4 * Real.pi * Real.sin δ)
      ((c * (Real.sincPi ((δ / Real.pi) * t) +
        (1 / 2 : ℝ) * Real.sincPi ((δ / Real.pi) * (t - 1))) : ℝ) : ℂ) := by
  rw [testFunction_def, sincPair_apply]; congr 1; ring

/-- Continuity of `testFunction δ` on `ℝ`. -/
@[fun_prop]
theorem continuous_testFunction (δ : ℝ) : Continuous (testFunction δ) := by
  rw [funext (testFunction_def δ)]; fun_prop

/-- `testFunction δ` is `δ`-bandlimited for every `0 < δ`. -/
theorem isBandLimited_testFunction {δ : ℝ} (hδ : 0 < δ) : IsBandLimited δ (testFunction δ) := by
  rw [funext (testFunction_def δ)]; exact isBandLimited_sincPair hδ _ _ 1

/-- Unit $L^2$-norm of `testFunction δ` for all `0 < δ ≤ π` (`eq:testfunction`). -/
theorem norm_toLp_testFunction {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) :
    ‖(isBandLimited_testFunction hδ0).memLp_two.toLp (testFunction δ)‖ = 1 := by
  let D : ℝ := 5 * Real.pi * δ + 4 * Real.pi * Real.sin δ
  let c : ℝ := 2 * δ / Real.sqrt D
  have hsin : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0.le hδpi
  have hD : 0 < D := by dsimp [D]; positivity
  have hbl := isBandLimited_sincPair hδ0 c (c / 2) 1
  have heq : (isBandLimited_testFunction hδ0).memLp_two.toLp (testFunction δ) =
      hbl.memLp_two.toLp (sincPair δ c (c / 2) 1) := by
    apply Lp.ext
    filter_upwards [(isBandLimited_testFunction hδ0).memLp_two.coeFn_toLp,
      hbl.memLp_two.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, testFunction_def]
  have hsq : ‖(isBandLimited_testFunction hδ0).memLp_two.toLp (testFunction δ)‖ ^ 2 = 1 := by
    rw [heq, norm_sq_toLp_sincPair hδ0 c (c / 2) 1, mul_one, Real.sinc_of_ne_zero hδ0.ne']
    have hD_eq : D = Real.pi * (5 * δ + 4 * Real.sin δ) := by dsimp [D]; ring
    have hcsq : c ^ 2 = 4 * δ ^ 2 / D := by
      dsimp [c]; rw [div_pow, Real.sq_sqrt hD.le]; ring
    have hinner : c ^ 2 + (c / 2) ^ 2 + 2 * c * (c / 2) * (Real.sin δ / δ) = δ / Real.pi := by
      rw [show c ^ 2 + (c / 2) ^ 2 + 2 * c * (c / 2) * (Real.sin δ / δ) =
        c ^ 2 * ((5 + 4 * (Real.sin δ / δ)) / 4) by ring, hcsq, hD_eq]
      have hden : 5 * δ + 4 * Real.sin δ ≠ 0 := by nlinarith
      field_simp [hδ0.ne', Real.pi_ne_zero, hden]
    rw [hinner]
    field_simp [hδ0.ne', Real.pi_ne_zero]
  nlinarith [norm_nonneg ((isBandLimited_testFunction hδ0).memLp_two.toLp (testFunction δ))]

end Papers.arxiv_2407_16401
