module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Spencer Locke and Dmitry E. Pelinovsky, "Peaked Stokes waves as solutions of Babenko's equation",
arXiv:2410.20452 (v1), https://arxiv.org/abs/2410.20452v1 (Applied Mathematics Letters, 2024).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent

/-!
# Finite-Depth Babenko Symbol and Transcendental Root Equations

This module develops the finite-depth Fourier multiplier symbol for Babenko's water-wave equation
and solves the two transcendental root equations governing the leading-order and subleading
singularity exponents of peaked Stokes waves in the deep-water limit.

## Main declarations

* `Papers.arxiv_2410_20452.babenkoSymbol`, `Papers.arxiv_2410_20452.babenkoSymbol_def`,
  `Papers.arxiv_2410_20452.babenkoSymbol_zero`,
  `Papers.arxiv_2410_20452.babenkoSymbol_of_ne_zero`,
  `Papers.arxiv_2410_20452.babenkoSymbol_neg`, `Papers.arxiv_2410_20452.babenkoSymbol_pos`,
  `Papers.arxiv_2410_20452.babenkoSymbol_nonneg`,
  `Papers.arxiv_2410_20452.abs_le_babenkoSymbol`,
  `Papers.arxiv_2410_20452.tendsto_babenkoSymbol_atTop`: finite-depth Babenko Fourier symbol
  $n \coth(h n)$ (`0` at $n = 0$), evenness, positivity, deep-water lower bound $|n|$, and
  pointwise deep-water limit $h \to \infty$.
* `Papers.arxiv_2410_20452.tan_pi_mul_add_tan_pi_half_mul_eq_zero_iff`,
  `Papers.arxiv_2410_20452.tan_pi_mul_add_tan_pi_half_mul_ne_zero_of_lt_half`,
  `Papers.arxiv_2410_20452.eq_two_thirds_of_tan_pi_mul_add_tan_pi_half_mul_eq_zero`,
  `Papers.arxiv_2410_20452.tan_pi_mul_add_tan_pi_half_mul_two_thirds`,
  `Papers.arxiv_2410_20452.cot_pi_mul_sub_half`,
  `Papers.arxiv_2410_20452.two_thirds_mul_tan_pi_div_three`:
  equivalence of $\tan(\pi \beta) + \tan(\pi \beta / 2) = 0$ with $1 + 2 \cos(\pi \beta) = 0$ on
  $(0, 1) \setminus \{1/2\}$, exclusion on $(0, 1/2)$, uniqueness of the root $\beta = 2/3$, and
  supporting trigonometric identities.
* `Papers.arxiv_2410_20452.grantFn`, `Papers.arxiv_2410_20452.grantFn_def`,
  `Papers.arxiv_2410_20452.grantFn_two_thirds`,
  `Papers.arxiv_2410_20452.cos_pi_mul_div_two_add_pi_div_three_ne_zero`,
  `Papers.arxiv_2410_20452.cos_pi_mul_div_two_ne_zero_of_ne_one`,
  `Papers.arxiv_2410_20452.hasDerivAt_grantFn`, `Papers.arxiv_2410_20452.deriv_grantFn_pos`,
  `Papers.arxiv_2410_20452.continuousOn_grantFn_Ico`,
  `Papers.arxiv_2410_20452.continuousOn_grantFn_Ioc`,
  `Papers.arxiv_2410_20452.strictMonoOn_grantFn_Ico`,
  `Papers.arxiv_2410_20452.strictMonoOn_grantFn_Ioc`,
  `Papers.arxiv_2410_20452.grantFn_pos_of_mem_Ioo_two_thirds_one`,
  `Papers.arxiv_2410_20452.tendsto_grantFn_nhdsGT_one`,
  `Papers.arxiv_2410_20452.grantFn_two_pos`, `Papers.arxiv_2410_20452.grantFn_four_thirds_neg`,
  `Papers.arxiv_2410_20452.grantFn_seventeen_twelfths_neg`,
  `Papers.arxiv_2410_20452.grantFn_three_halves_pos`,
  `Papers.arxiv_2410_20452.existsUnique_grantRoot_Ioo_one_two`,
  `Papers.arxiv_2410_20452.grantSecondRoot`,
  `Papers.arxiv_2410_20452.grantSecondRoot_mem_Ioo`,
  `Papers.arxiv_2410_20452.grantFn_grantSecondRoot`,
  `Papers.arxiv_2410_20452.grantSecondRoot_unique`,
  `Papers.arxiv_2410_20452.eq_grantSecondRoot_of_mem_Ioo`,
  `Papers.arxiv_2410_20452.four_thirds_lt_grantSecondRoot`,
  `Papers.arxiv_2410_20452.seventeen_twelfths_lt_grantSecondRoot`,
  `Papers.arxiv_2410_20452.grantSecondRoot_lt_three_halves`: Grant's transcendental function on
  $[2/3, 2] \setminus \{1\}$, strict monotonicity on $[2/3, 1)$ and $(1, 2]$, asymptotic blow-down
  at $1^+$, existence and uniqueness of the second root $\mu \in (1, 2)$, and localization
  $4/3 < 17/12 < \mu < 3/2$.

## Source correspondence

* `main.tex` (`arXiv:2410.20452v1`):
  - `\label{operator-K}`: `Papers.arxiv_2410_20452.babenkoSymbol` and its properties.
  - `\label{exp-4}`: `Papers.arxiv_2410_20452.tan_pi_mul_add_tan_pi_half_mul_eq_zero_iff`,
    `Papers.arxiv_2410_20452.tan_pi_mul_add_tan_pi_half_mul_ne_zero_of_lt_half`,
    `Papers.arxiv_2410_20452.eq_two_thirds_of_tan_pi_mul_add_tan_pi_half_mul_eq_zero`,
    `Papers.arxiv_2410_20452.tan_pi_mul_add_tan_pi_half_mul_two_thirds`.
  - `\label{Grant-eq}`: `Papers.arxiv_2410_20452.grantFn`,
    `Papers.arxiv_2410_20452.grantFn_two_thirds`,
    `Papers.arxiv_2410_20452.existsUnique_grantRoot_Ioo_one_two`,
    `Papers.arxiv_2410_20452.grantSecondRoot`,
    `Papers.arxiv_2410_20452.eq_grantSecondRoot_of_mem_Ioo`,
    `Papers.arxiv_2410_20452.seventeen_twelfths_lt_grantSecondRoot`,
    `Papers.arxiv_2410_20452.grantSecondRoot_lt_three_halves`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2410_20452

/-! ### Finite-depth Babenko Fourier symbol -/

/-- The finite-depth Babenko Fourier symbol at depth `h` and frequency `n : ℤ`, equal to
`n * Real.coth (h * n)` for `n ≠ 0` and `0` at `n = 0`. -/
noncomputable def babenkoSymbol (h : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then 0 else (n : ℝ) * Real.coth (h * n)

/-- Definitional unfolding of `Papers.arxiv_2410_20452.babenkoSymbol`. -/
theorem babenkoSymbol_def (h : ℝ) (n : ℤ) :
    babenkoSymbol h n = if n = 0 then 0 else (n : ℝ) * Real.coth (h * n) :=
  rfl

/-- At the zero Fourier mode, `babenkoSymbol h 0 = 0`. -/
@[simp, grind =]
theorem babenkoSymbol_zero (h : ℝ) : babenkoSymbol h 0 = 0 := by
  simp [babenkoSymbol_def]

/-- Formula `babenkoSymbol h n = n * Real.coth (h * n)` for nonzero `n : ℤ`. -/
theorem babenkoSymbol_of_ne_zero (h : ℝ) {n : ℤ} (hn : n ≠ 0) :
    babenkoSymbol h n = (n : ℝ) * Real.coth (h * n) := by
  simp [babenkoSymbol_def, hn]

/-- Even parity of `babenkoSymbol h` in the Fourier index `n : ℤ`. -/
@[simp, grind =]
theorem babenkoSymbol_neg (h : ℝ) (n : ℤ) : babenkoSymbol h (-n) = babenkoSymbol h n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hneg : (-n : ℤ) ≠ 0 := neg_ne_zero.mpr hn
    rw [babenkoSymbol_of_ne_zero h hneg, babenkoSymbol_of_ne_zero h hn]
    push_cast
    rw [mul_neg, Real.coth_neg, neg_mul, mul_neg, neg_neg]

/-- Strict positivity `0 < babenkoSymbol h n` for positive depth `0 < h` and `n ≠ 0`. -/
theorem babenkoSymbol_pos {h : ℝ} (hh : 0 < h) {n : ℤ} (hn : n ≠ 0) :
    0 < babenkoSymbol h n := by
  wlog hn_pos : 0 < n generalizing n
  · have hlt : n < 0 := lt_of_le_of_ne (not_lt.mp hn_pos) hn
    rw [← babenkoSymbol_neg]
    exact this (n := -n) (neg_ne_zero.mpr hn) (neg_pos.mpr hlt)
  have hnR : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn_pos
  rw [babenkoSymbol_of_ne_zero h hn]
  exact mul_pos hnR (Real.coth_pos_of_pos (mul_pos hh hnR))

/-- Nonnegativity `0 ≤ babenkoSymbol h n` for positive depth `0 < h` and every `n : ℤ`. -/
theorem babenkoSymbol_nonneg {h : ℝ} (hh : 0 < h) (n : ℤ) : 0 ≤ babenkoSymbol h n := by
  by_cases hn : n = 0
  · subst hn; simp
  · exact (babenkoSymbol_pos hh hn).le

/-- Deep-water lower bound `|(n : ℝ)| ≤ babenkoSymbol h n` for `0 < h` and every `n : ℤ`. -/
theorem abs_le_babenkoSymbol {h : ℝ} (hh : 0 < h) (n : ℤ) :
    |(n : ℝ)| ≤ babenkoSymbol h n := by
  by_cases hn : n = 0
  · subst hn; simp
  · wlog hn_pos : 0 < n generalizing n
    · have hlt : n < 0 := lt_of_le_of_ne (not_lt.mp hn_pos) hn
      have hres := this (-n) (neg_ne_zero.mpr hn) (neg_pos.mpr hlt)
      simpa [babenkoSymbol_neg] using hres
    have hnR : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn_pos
    rw [abs_of_pos hnR, babenkoSymbol_of_ne_zero h hn]
    exact le_mul_of_one_le_right hnR.le (Real.one_lt_coth_of_pos (mul_pos hh hnR)).le

/-- Pointwise deep-water limit `babenkoSymbol h n → |(n : ℝ)|` as `h → +∞`. -/
theorem tendsto_babenkoSymbol_atTop (n : ℤ) :
    Tendsto (fun h ↦ babenkoSymbol h n) atTop (𝓝 |(n : ℝ)|) := by
  by_cases hn : n = 0
  · subst hn; simp
  · wlog hn_pos : 0 < n generalizing n
    · have hlt : n < 0 := lt_of_le_of_ne (not_lt.mp hn_pos) hn
      have hres := this (-n) (neg_ne_zero.mpr hn) (neg_pos.mpr hlt)
      simpa [babenkoSymbol_neg] using hres
    have hnR : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn_pos
    have hmul : Tendsto (fun h : ℝ ↦ h * (n : ℝ)) atTop atTop :=
      tendsto_id.atTop_mul_const hnR
    have hcoth : Tendsto (fun h : ℝ ↦ (n : ℝ) * Real.coth (h * (n : ℝ))) atTop
        (𝓝 ((n : ℝ) * 1)) :=
      (Real.tendsto_coth_atTop.comp hmul).const_mul (n : ℝ)
    have hlim : Tendsto (fun h : ℝ ↦ (n : ℝ) * Real.coth (h * (n : ℝ))) atTop
        (𝓝 |(n : ℝ)|) := by
      simpa [abs_of_pos hnR] using hcoth
    exact hlim.congr fun h ↦ (babenkoSymbol_of_ne_zero h hn).symm

/-! ### Leading-exponent trigonometric equation -/

/-- For `β ∈ (0, 1)` with `β ≠ 1 / 2`, the leading-exponent trigonometric equation
`Real.tan (Real.pi * β) + Real.tan (Real.pi * β / 2) = 0` is equivalent to
`1 + 2 * Real.cos (Real.pi * β) = 0`. -/
theorem tan_pi_mul_add_tan_pi_half_mul_eq_zero_iff {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hne : β ≠ 1 / 2) :
    Real.tan (Real.pi * β) + Real.tan (Real.pi * β / 2) = 0 ↔
      1 + 2 * Real.cos (Real.pi * β) = 0 := by
  let x : ℝ := Real.pi * β / 2
  have hx_pos : 0 < x := by dsimp [x]; positivity [hβ.1]
  have hx_lt_half : x < Real.pi / 2 := by
    dsimp [x]
    nlinarith [Real.pi_pos, hβ.2]
  have hx_lt_pi : x < Real.pi := lt_trans hx_lt_half (half_lt_self Real.pi_pos)
  have hsin : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx_pos hx_lt_pi).ne'
  have hcos_x : Real.cos x ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx_lt_half⟩).ne'
  have hcos_2x : Real.cos (2 * x) ≠ 0 := by
    have h0 : 0 < 2 * x := mul_pos two_pos hx_pos
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
        by dsimp [x]; nlinarith [Real.pi_pos]⟩).ne'
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt
        (by dsimp [x]; nlinarith [Real.pi_pos])
        (by dsimp [x]; nlinarith [Real.pi_pos, hβ.2])).ne
  have htwo : Real.pi * β = 2 * x := by dsimp [x]; ring
  rw [show Real.pi * β / 2 = x from rfl, htwo, Real.tan_eq_sin_div_cos,
    Real.tan_eq_sin_div_cos, div_add_div _ _ hcos_2x hcos_x, div_eq_zero_iff,
    or_iff_left (mul_ne_zero hcos_2x hcos_x)]
  have hcomb : Real.sin (2 * x) * Real.cos x + Real.cos (2 * x) * Real.sin x =
      Real.sin x * (1 + 2 * Real.cos (2 * x)) := by
    rw [Real.sin_two_mul]
    have hcos_sq : 2 * Real.cos x ^ 2 = 1 + Real.cos (2 * x) := by
      linarith [Real.cos_two_mul x]
    calc
      2 * Real.sin x * Real.cos x * Real.cos x + Real.cos (2 * x) * Real.sin x
        = Real.sin x * (2 * Real.cos x ^ 2 + Real.cos (2 * x)) := by ring
      _ = Real.sin x * (1 + 2 * Real.cos (2 * x)) := by rw [hcos_sq]; ring
  rw [hcomb, mul_eq_zero, or_iff_right hsin]

/-- For `β ∈ (0, 1 / 2)`, `Real.tan (Real.pi * β) + Real.tan (Real.pi * β / 2) ≠ 0`. -/
theorem tan_pi_mul_add_tan_pi_half_mul_ne_zero_of_lt_half {β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) (1 / 2)) :
    Real.tan (Real.pi * β) + Real.tan (Real.pi * β / 2) ≠ 0 := by
  intro h
  have hcos : 0 < Real.cos (Real.pi * β) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hβ.1], by nlinarith [Real.pi_pos, hβ.2]⟩
  rw [tan_pi_mul_add_tan_pi_half_mul_eq_zero_iff ⟨hβ.1, by linarith [hβ.2]⟩ hβ.2.ne] at h
  linarith

/-- The unique root of `Real.tan (Real.pi * β) + Real.tan (Real.pi * β / 2) = 0` in
`(0, 1) \ {1 / 2}` is `β = 2 / 3`. -/
theorem eq_two_thirds_of_tan_pi_mul_add_tan_pi_half_mul_eq_zero {β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hne : β ≠ 1 / 2)
    (h : Real.tan (Real.pi * β) + Real.tan (Real.pi * β / 2) = 0) : β = 2 / 3 := by
  rw [tan_pi_mul_add_tan_pi_half_mul_eq_zero_iff hβ hne] at h
  have hcos : Real.cos (Real.pi * β) = Real.cos (2 * Real.pi / 3) := by
    have h23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
      ring
    linarith
  have hinj := Real.injOn_cos
    ⟨by nlinarith [Real.pi_pos, hβ.1], by nlinarith [Real.pi_pos, hβ.2]⟩
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩ hcos
  exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)

/-- Verification that `β = 2 / 3` solves
`Real.tan (Real.pi * β) + Real.tan (Real.pi * β / 2) = 0`. -/
theorem tan_pi_mul_add_tan_pi_half_mul_two_thirds :
    Real.tan (Real.pi * (2 / 3)) + Real.tan (Real.pi * (2 / 3) / 2) = 0 := by
  rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, Real.tan_pi_sub,
    show (Real.pi - Real.pi / 3) / 2 = Real.pi / 3 by ring, neg_add_cancel]

/-- Cotangent-tangent reflection identity
`Real.cot ((2 * β - 1) * Real.pi / 2) = -Real.tan (Real.pi * β)`. -/
theorem cot_pi_mul_sub_half (β : ℝ) :
    Real.cot ((2 * β - 1) * Real.pi / 2) = -Real.tan (Real.pi * β) := by
  rw [show (2 * β - 1) * Real.pi / 2 = Real.pi * β - Real.pi / 2 by ring,
    Real.cot_eq_cos_div_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two,
    Real.tan_eq_sin_div_cos, div_neg]

/-- Exact radical form `(2 / 3 : ℝ) * Real.tan (Real.pi / 3) = 2 / Real.sqrt 3`. -/
theorem two_thirds_mul_tan_pi_div_three :
    (2 / 3 : ℝ) * Real.tan (Real.pi / 3) = 2 / Real.sqrt 3 := by
  rw [Real.tan_pi_div_three, eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num))]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-! ### Grant's transcendental equation -/

/-- Grant's transcendental function for the subleading exponent `μ`:
`(μ + 2 / 3) * tan (π * μ / 2 + π / 3) + μ * tan (π * μ / 2) + 2 / √3`. -/
noncomputable def grantFn (μ : ℝ) : ℝ :=
  (μ + 2 / 3) * Real.tan (Real.pi * μ / 2 + Real.pi / 3) +
    μ * Real.tan (Real.pi * μ / 2) + 2 / Real.sqrt 3

/-- Definitional unfolding of `Papers.arxiv_2410_20452.grantFn`. -/
theorem grantFn_def (μ : ℝ) :
    grantFn μ = (μ + 2 / 3) * Real.tan (Real.pi * μ / 2 + Real.pi / 3) +
      μ * Real.tan (Real.pi * μ / 2) + 2 / Real.sqrt 3 :=
  rfl

/-- Leading exponent `μ = 2 / 3` is the first root of `grantFn`. -/
theorem grantFn_two_thirds : grantFn (2 / 3) = 0 := by
  rw [grantFn_def, show Real.pi * (2 / 3) / 2 + Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.tan_pi_sub, show Real.pi * (2 / 3) / 2 = Real.pi / 3 by ring]
  have h1 : (2 / 3 + 2 / 3 : ℝ) * -Real.tan (Real.pi / 3) =
      -2 * ((2 / 3 : ℝ) * Real.tan (Real.pi / 3)) := by
    ring
  rw [h1, two_thirds_mul_tan_pi_div_three]
  ring

/-- Nonvanishing of `Real.cos (Real.pi * μ / 2 + Real.pi / 3)` throughout `[2 / 3, 2]`. -/
theorem cos_pi_mul_div_two_add_pi_div_three_ne_zero {μ : ℝ} (hμ : μ ∈ Icc (2 / 3 : ℝ) 2) :
    Real.cos (Real.pi * μ / 2 + Real.pi / 3) ≠ 0 := by
  refine (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_).ne
  · nlinarith [Real.pi_pos, hμ.1]
  · nlinarith [Real.pi_pos, hμ.2]

/-- Nonvanishing of `Real.cos (Real.pi * μ / 2)` on `[2 / 3, 2] \ {1}`. -/
theorem cos_pi_mul_div_two_ne_zero_of_ne_one {μ : ℝ} (hμ : μ ∈ Icc (2 / 3 : ℝ) 2)
    (hne : μ ≠ 1) : Real.cos (Real.pi * μ / 2) ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hμ.1],
      by nlinarith [Real.pi_pos]⟩).ne'
  · exact (Real.cos_neg_of_pi_div_two_lt_of_lt
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hμ.2])).ne

/-- Explicit derivative of `grantFn` at every `μ ∈ [2 / 3, 2] \ {1}`. -/
theorem hasDerivAt_grantFn {μ : ℝ} (hμ : μ ∈ Icc (2 / 3 : ℝ) 2) (hne : μ ≠ 1) :
    HasDerivAt grantFn
      ((Real.pi * (μ + 2 / 3) / 2 * (1 + Real.tan (Real.pi * μ / 2 + Real.pi / 3) ^ 2) +
          Real.tan (Real.pi * μ / 2 + Real.pi / 3)) +
        (Real.pi * μ / 2 * (1 + Real.tan (Real.pi * μ / 2) ^ 2) +
          Real.tan (Real.pi * μ / 2))) μ := by
  have hcos1 : Real.cos (Real.pi * μ / 2 + Real.pi / 3) ≠ 0 :=
    cos_pi_mul_div_two_add_pi_div_three_ne_zero hμ
  have hcos2 : Real.cos (Real.pi * μ / 2) ≠ 0 :=
    cos_pi_mul_div_two_ne_zero_of_ne_one hμ hne
  have hd_arg1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 2 + Real.pi / 3) (Real.pi / 2) μ := by
    simpa using (((hasDerivAt_id μ).const_mul Real.pi).div_const 2).add_const (Real.pi / 3)
  have hd_arg2 : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 2) (Real.pi / 2) μ := by
    simpa using ((hasDerivAt_id μ).const_mul Real.pi).div_const 2
  have hd_tan1 := (Real.hasDerivAt_tan hcos1).comp μ hd_arg1
  have hd_tan2 := (Real.hasDerivAt_tan hcos2).comp μ hd_arg2
  have hd_term1 := ((hasDerivAt_id μ).add_const (2 / 3 : ℝ)).mul hd_tan1
  have hd_term2 := (hasDerivAt_id μ).mul hd_tan2
  have hd_sum := (hd_term1.add hd_term2).add_const (2 / Real.sqrt 3)
  rw [show grantFn = fun t : ℝ ↦
      (t + 2 / 3) * Real.tan (Real.pi * t / 2 + Real.pi / 3) +
        t * Real.tan (Real.pi * t / 2) + 2 / Real.sqrt 3 from funext grantFn_def]
  refine hd_sum.congr_deriv ?_
  have hinv1 : 1 / Real.cos (Real.pi * μ / 2 + Real.pi / 3) ^ 2 =
      1 + Real.tan (Real.pi * μ / 2 + Real.pi / 3) ^ 2 := by
    rw [one_div, ← Real.inv_one_add_tan_sq hcos1, inv_inv]
  have hinv2 : 1 / Real.cos (Real.pi * μ / 2) ^ 2 = 1 + Real.tan (Real.pi * μ / 2) ^ 2 := by
    rw [one_div, ← Real.inv_one_add_tan_sq hcos2, inv_inv]
  rw [hinv1, hinv2]
  simp only [id_eq, Function.comp_apply]
  ring

private lemma quadratic_sec_sq_pos {a x : ℝ} (ha : 1 / 2 < a) : 0 < a * (1 + x ^ 2) + x := by
  have ha4 : 0 < 4 * a := by linarith
  have hsq : 0 ≤ (2 * a * x + 1) ^ 2 := sq_nonneg _
  have hgap : 0 < 4 * a ^ 2 - 1 := by nlinarith
  have hid : 4 * a * (a * (1 + x ^ 2) + x) = (2 * a * x + 1) ^ 2 + (4 * a ^ 2 - 1) := by ring
  nlinarith

/-- Strict positivity of `deriv grantFn μ` on `[2 / 3, 2] \ {1}`. -/
theorem deriv_grantFn_pos {μ : ℝ} (hμ : μ ∈ Icc (2 / 3 : ℝ) 2) (hne : μ ≠ 1) :
    0 < deriv grantFn μ := by
  rw [(hasDerivAt_grantFn hμ hne).deriv]
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have ha1 : 1 / 2 < Real.pi * (μ + 2 / 3) / 2 := by nlinarith [hμ.1]
  have ha2 : 1 / 2 < Real.pi * μ / 2 := by nlinarith [hμ.1]
  exact add_pos (quadratic_sec_sq_pos ha1) (quadratic_sec_sq_pos ha2)

/-- Continuity of `grantFn` on `Ico (2 / 3) 1`. -/
theorem continuousOn_grantFn_Ico : ContinuousOn grantFn (Ico (2 / 3) 1) :=
  fun _ hμ ↦
    (hasDerivAt_grantFn ⟨hμ.1, hμ.2.le.trans (by norm_num)⟩
      hμ.2.ne).continuousAt.continuousWithinAt

/-- Continuity of `grantFn` on `Ioc 1 2`. -/
theorem continuousOn_grantFn_Ioc : ContinuousOn grantFn (Ioc 1 2) :=
  fun _ hμ ↦
    (hasDerivAt_grantFn ⟨by linarith [hμ.1], hμ.2⟩ hμ.1.ne').continuousAt.continuousWithinAt

/-- Strict monotonicity of `grantFn` on `Ico (2 / 3) 1`. -/
theorem strictMonoOn_grantFn_Ico : StrictMonoOn grantFn (Ico (2 / 3) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) continuousOn_grantFn_Ico fun μ hμ ↦ ?_
  rw [interior_Ico] at hμ
  exact deriv_grantFn_pos ⟨hμ.1.le, hμ.2.le.trans (by norm_num)⟩ hμ.2.ne

/-- Strict monotonicity of `grantFn` on `Ioc 1 2`. -/
theorem strictMonoOn_grantFn_Ioc : StrictMonoOn grantFn (Ioc 1 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) continuousOn_grantFn_Ioc fun μ hμ ↦ ?_
  rw [interior_Ioc] at hμ
  exact deriv_grantFn_pos ⟨by linarith [hμ.1], hμ.2.le⟩ hμ.1.ne'

/-- Positivity of `grantFn` on `(2 / 3, 1)`, ruling out additional roots in that interval. -/
theorem grantFn_pos_of_mem_Ioo_two_thirds_one {μ : ℝ} (hμ : μ ∈ Ioo (2 / 3 : ℝ) 1) :
    0 < grantFn μ := by
  rw [← grantFn_two_thirds]
  exact strictMonoOn_grantFn_Ico ⟨le_rfl, by norm_num⟩ ⟨hμ.1.le, hμ.2⟩ hμ.1

/-- Asymptotic blow-down `grantFn μ → -∞` as `μ → 1⁺`. -/
theorem tendsto_grantFn_nhdsGT_one : Tendsto grantFn (𝓝[>] 1) atBot := by
  have hcos1 : Real.cos (Real.pi * 1 / 2 + Real.pi / 3) ≠ 0 :=
    cos_pi_mul_div_two_add_pi_div_three_ne_zero ⟨by norm_num, by norm_num⟩
  have htan_cont : ContinuousAt (fun μ : ℝ ↦ Real.tan (Real.pi * μ / 2 + Real.pi / 3)) 1 :=
    ContinuousAt.comp' (f := fun μ : ℝ ↦ Real.pi * μ / 2 + Real.pi / 3)
      (Real.continuousAt_tan.mpr hcos1) (by fun_prop)
  have hcont1 : ContinuousAt
      (fun μ : ℝ ↦ (μ + 2 / 3) * Real.tan (Real.pi * μ / 2 + Real.pi / 3) + 2 / Real.sqrt 3)
      1 :=
    ((continuousAt_id.add continuousAt_const).mul htan_cont).add continuousAt_const
  have hlim1 : Tendsto
      (fun μ : ℝ ↦ (μ + 2 / 3) * Real.tan (Real.pi * μ / 2 + Real.pi / 3) + 2 / Real.sqrt 3)
      (𝓝[>] 1)
      (𝓝 ((1 + 2 / 3) * Real.tan (Real.pi * 1 / 2 + Real.pi / 3) + 2 / Real.sqrt 3)) :=
    hcont1.tendsto.mono_left nhdsWithin_le_nhds
  have harg : Tendsto (fun μ : ℝ ↦ Real.pi * μ / 2 - Real.pi)
      (𝓝[>] 1) (𝓝[>] (-(Real.pi / 2))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun μ : ℝ ↦ Real.pi * μ / 2 - Real.pi) 1 := by fun_prop
      have hct : Tendsto (fun μ : ℝ ↦ Real.pi * μ / 2 - Real.pi)
          (𝓝[>] 1) (𝓝 (Real.pi * 1 / 2 - Real.pi)) :=
        hc.tendsto.mono_left nhdsWithin_le_nhds
      rwa [show Real.pi * 1 / 2 - Real.pi = -(Real.pi / 2) by ring] at hct
    · filter_upwards [self_mem_nhdsWithin] with μ hμ
      rw [mem_Ioi] at hμ ⊢
      nlinarith [Real.pi_pos]
  have htan : Tendsto (fun μ : ℝ ↦ Real.tan (Real.pi * μ / 2)) (𝓝[>] 1) atBot := by
    refine (Real.tendsto_tan_neg_pi_div_two.comp harg).congr fun μ ↦ ?_
    exact Real.tan_sub_pi (Real.pi * μ / 2)
  have hid : Tendsto (fun μ : ℝ ↦ μ) (𝓝[>] 1) (𝓝 1) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hterm2 : Tendsto (fun μ : ℝ ↦ μ * Real.tan (Real.pi * μ / 2)) (𝓝[>] 1) atBot :=
    hid.pos_mul_atBot one_pos htan
  refine (hlim1.add_atBot hterm2).congr fun μ ↦ ?_
  rw [grantFn_def]
  ring

/-- Strict positivity of `grantFn` at the right endpoint `μ = 2`. -/
theorem grantFn_two_pos : 0 < grantFn 2 := by
  rw [grantFn_def, show Real.pi * 2 / 2 + Real.pi / 3 = Real.pi / 3 + Real.pi by ring,
    Real.tan_add_pi, Real.tan_pi_div_three, show Real.pi * 2 / 2 = Real.pi by ring, Real.tan_pi]
  positivity

/-- Negative value `grantFn (4 / 3) = -2 / √3 < 0`. -/
theorem grantFn_four_thirds_neg : grantFn (4 / 3) < 0 := by
  have hval : grantFn (4 / 3) = -2 / Real.sqrt 3 := by
    rw [grantFn_def, show Real.pi * (4 / 3) / 2 + Real.pi / 3 = Real.pi by ring, Real.tan_pi,
      show Real.pi * (4 / 3) / 2 = Real.pi - Real.pi / 3 by ring, Real.tan_pi_sub]
    have h1 : (4 / 3 : ℝ) * -Real.tan (Real.pi / 3) =
        -2 * ((2 / 3 : ℝ) * Real.tan (Real.pi / 3)) := by
      ring
    rw [h1, two_thirds_mul_tan_pi_div_three]
    ring
  rw [hval]
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith [div_pos two_pos hs, show -2 / Real.sqrt 3 = -(2 / Real.sqrt 3) by ring]

private lemma pi_div_ne_odd_pi_div_two {c : ℝ} (hc0 : 0 < c) (hc1 : 2 < c) (k : ℤ) :
    Real.pi / c ≠ (2 * (k : ℝ) + 1) * Real.pi / 2 := by
  refine Real.cos_ne_zero_iff.mp (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' k
  · linarith [Real.pi_pos, div_pos Real.pi_pos hc0]
  · exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two hc1

private lemma tan_pi_div_twelve : Real.tan (Real.pi / 12) = 2 - Real.sqrt 3 := by
  have hsub : Real.pi / 12 = Real.pi / 3 - Real.pi / 4 := by ring
  rw [hsub, Real.tan_sub' ⟨pi_div_ne_odd_pi_div_two (by norm_num) (by norm_num),
      pi_div_ne_odd_pi_div_two (by norm_num) (by norm_num)⟩,
    Real.tan_pi_div_three, Real.tan_pi_div_four, mul_one]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : 1 + Real.sqrt 3 ≠ 0 := by positivity
  rw [div_eq_iff hne]
  nlinarith

/-- Negative value `grantFn (17 / 12) < 0`. -/
theorem grantFn_seventeen_twelfths_neg : grantFn (17 / 12) < 0 := by
  let t : ℝ := Real.tan (Real.pi / 24)
  have ht_pos : 0 < t :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith [Real.pi_pos])
  have ht_lt_one : t < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  have hdouble : Real.tan (Real.pi / 12) = 2 * t / (1 - t ^ 2) := by
    rw [show Real.pi / 12 = 2 * (Real.pi / 24) by ring, Real.tan_two_mul]
  have hsq_pos : 0 < 1 - t ^ 2 := by nlinarith
  have hsq_le : 1 - t ^ 2 ≤ 1 := by nlinarith
  have hmul_eq : 2 * t = (2 - Real.sqrt 3) * (1 - t ^ 2) := by
    rw [← tan_pi_div_twelve, hdouble, div_mul_cancel₀ _ hsq_pos.ne']
  have hsqrt_lo : (1.73 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_hi : Real.sqrt 3 < 1.74 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have ht_hi : t < 0.14 := by nlinarith
  have ht_lo : (0.12 : ℝ) < t := by nlinarith
  have htan1 : Real.tan (Real.pi * (17 / 12) / 2 + Real.pi / 3) = t := by
    rw [show Real.pi * (17 / 12) / 2 + Real.pi / 3 = Real.pi / 24 + Real.pi by ring,
      Real.tan_add_pi]
  have htan2 : Real.tan (Real.pi * (17 / 12) / 2) = -(1 + t) / (1 - t) := by
    let y : ℝ := Real.pi / 4 - Real.pi / 24
    have htan_y : Real.tan y = (1 - t) / (1 + t) := by
      dsimp [y]
      rw [Real.tan_sub' ⟨pi_div_ne_odd_pi_div_two (by norm_num) (by norm_num),
          pi_div_ne_odd_pi_div_two (by norm_num) (by norm_num)⟩,
        Real.tan_pi_div_four, one_mul]
    have harg : Real.pi * (17 / 12) / 2 = Real.pi - (Real.pi / 2 - y) := by
      dsimp [y]; ring
    rw [harg, Real.tan_pi_sub, Real.tan_pi_div_two_sub, htan_y, inv_div]
    ring
  rw [grantFn_def, htan1, htan2, neg_div]
  have h1t : 0 < 1 - t := by linarith
  have hinv_sqrt : 2 / Real.sqrt 3 < 2 / 1.73 :=
    div_lt_div_of_pos_left two_pos (by norm_num) hsqrt_lo
  have hquot_gt : 1.27 < (1 + t) / (1 - t) := by
    rw [lt_div_iff₀ h1t]
    linarith
  linarith

/-- Positive value `grantFn (3 / 2) > 0`. -/
theorem grantFn_three_halves_pos : 0 < grantFn (3 / 2) := by
  have hval : grantFn (3 / 2) =
      (13 / 6 : ℝ) * (2 - Real.sqrt 3) - 3 / 2 + 2 / Real.sqrt 3 := by
    rw [grantFn_def,
      show Real.pi * (3 / 2) / 2 + Real.pi / 3 = Real.pi / 12 + Real.pi by ring,
      Real.tan_add_pi, tan_pi_div_twelve,
      show Real.pi * (3 / 2) / 2 = Real.pi - Real.pi / 4 by ring,
      Real.tan_pi_sub, Real.tan_pi_div_four]
    ring
  rw [hval]
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h17 : 27 < 17 * Real.sqrt 3 := by nlinarith
  have hmul : 0 < 6 * Real.sqrt 3 *
      ((13 / 6 : ℝ) * (2 - Real.sqrt 3) - 3 / 2 + 2 / Real.sqrt 3) := by
    have hsimp : 6 * Real.sqrt 3 *
        ((13 / 6 : ℝ) * (2 - Real.sqrt 3) - 3 / 2 + 2 / Real.sqrt 3) =
        17 * Real.sqrt 3 - 27 := by
      field_simp [hs_pos.ne']
      nlinarith
    linarith
  nlinarith

/-- Existence and uniqueness of a root of `grantFn` in `(1, 2)`. -/
theorem existsUnique_grantRoot_Ioo_one_two : ∃! μ ∈ Ioo (1 : ℝ) 2, grantFn μ = 0 := by
  have hsub : Icc (4 / 3 : ℝ) (3 / 2) ⊆ Ioc (1 : ℝ) 2 :=
    fun μ hμ ↦ ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
  have hcont : ContinuousOn grantFn (Icc (4 / 3 : ℝ) (3 / 2)) :=
    continuousOn_grantFn_Ioc.mono hsub
  obtain ⟨μ₀, hμ₀_mem, hμ₀_root⟩ :=
    intermediate_value_Ioo (by norm_num : (4 / 3 : ℝ) ≤ 3 / 2) hcont
      ⟨grantFn_four_thirds_neg, grantFn_three_halves_pos⟩
  refine ⟨μ₀, ⟨⟨by linarith [hμ₀_mem.1], by linarith [hμ₀_mem.2]⟩, hμ₀_root⟩, ?_⟩
  rintro μ ⟨hμ_mem, hμ_root⟩
  exact strictMonoOn_grantFn_Ioc.injOn ⟨hμ_mem.1, hμ_mem.2.le⟩
    ⟨by linarith [hμ₀_mem.1], by linarith [hμ₀_mem.2]⟩ (hμ_root.trans hμ₀_root.symm)

/-- The unique second root of Grant's transcendental equation in `(1, 2)`. -/
noncomputable def grantSecondRoot : ℝ :=
  Classical.choose existsUnique_grantRoot_Ioo_one_two

/-- Membership `grantSecondRoot ∈ (1, 2)`. -/
theorem grantSecondRoot_mem_Ioo : grantSecondRoot ∈ Ioo (1 : ℝ) 2 :=
  (Classical.choose_spec existsUnique_grantRoot_Ioo_one_two).1.1

/-- Defining root equation `grantFn grantSecondRoot = 0`. -/
theorem grantFn_grantSecondRoot : grantFn grantSecondRoot = 0 :=
  (Classical.choose_spec existsUnique_grantRoot_Ioo_one_two).1.2

/-- Uniqueness of `grantSecondRoot` among roots of `grantFn` in `(1, 2)`. -/
theorem grantSecondRoot_unique {μ : ℝ} (hμ : μ ∈ Ioo (1 : ℝ) 2) (hroot : grantFn μ = 0) :
    μ = grantSecondRoot :=
  (Classical.choose_spec existsUnique_grantRoot_Ioo_one_two).2 μ ⟨hμ, hroot⟩

/-- Any root of `grantFn` in `(2 / 3, 2) \ {1}` must equal `grantSecondRoot`. -/
theorem eq_grantSecondRoot_of_mem_Ioo {μ : ℝ} (hμ : μ ∈ Ioo (2 / 3 : ℝ) 2) (hne : μ ≠ 1)
    (hroot : grantFn μ = 0) : μ = grantSecondRoot := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd hroot (grantFn_pos_of_mem_Ioo_two_thirds_one ⟨hμ.1, hlt⟩).ne'
  · exact grantSecondRoot_unique ⟨hgt, hμ.2⟩ hroot

/-- Lower localization bound `4 / 3 < grantSecondRoot`. -/
theorem four_thirds_lt_grantSecondRoot : (4 / 3 : ℝ) < grantSecondRoot := by
  refine (strictMonoOn_grantFn_Ioc.lt_iff_lt (a := 4 / 3) (b := grantSecondRoot)
    ⟨by norm_num, by norm_num⟩ ⟨grantSecondRoot_mem_Ioo.1, grantSecondRoot_mem_Ioo.2.le⟩).mp ?_
  rw [grantFn_grantSecondRoot]
  exact grantFn_four_thirds_neg

/-- Tighter lower localization bound `17 / 12 < grantSecondRoot`. -/
theorem seventeen_twelfths_lt_grantSecondRoot : (17 / 12 : ℝ) < grantSecondRoot := by
  refine (strictMonoOn_grantFn_Ioc.lt_iff_lt (a := 17 / 12) (b := grantSecondRoot)
    ⟨by norm_num, by norm_num⟩ ⟨grantSecondRoot_mem_Ioo.1, grantSecondRoot_mem_Ioo.2.le⟩).mp ?_
  rw [grantFn_grantSecondRoot]
  exact grantFn_seventeen_twelfths_neg

/-- Upper localization bound `grantSecondRoot < 3 / 2`. -/
theorem grantSecondRoot_lt_three_halves : grantSecondRoot < 3 / 2 := by
  refine (strictMonoOn_grantFn_Ioc.lt_iff_lt (a := grantSecondRoot) (b := 3 / 2)
    ⟨grantSecondRoot_mem_Ioo.1, grantSecondRoot_mem_Ioo.2.le⟩ ⟨by norm_num, by norm_num⟩).mp ?_
  rw [grantFn_grantSecondRoot]
  exact grantFn_three_halves_pos

end Papers.arxiv_2410_20452
