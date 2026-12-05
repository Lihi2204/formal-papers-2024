module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Yao, Qihang Lin, and Tianbao Yang,
   "A Note on Complexity for Two Classes of Structured Non-Smooth Non-Convex Compositional
   Optimization", arXiv:2411.14342 (v1), https://arxiv.org/abs/2411.14342. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2411_14342.SmoothingCompositional
public import Papers.arxiv_2411_14342.ProxLinearDC

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Non-Vacuity Witnesses and Counterexamples for Formalization Notes

This module establishes non-vacuity of the main structural assumptions (`IsCompositionalObj` and
`IsDCCompositionalObj`) and trajectory existence theorems (`exists_scgmIterates` and
`exists_pagmIterates`) on genuine non-smooth compositional objectives on `ℝ`, and constructs
formal counterexamples to the three algebraic/constant slips in `arXiv:2411.14342v1`.

## Main declarations

- `Papers.arxiv_2411_14342.abs_isCompositionalObj_sin` and
  `Papers.arxiv_2411_14342.abs_isDCCompositionalObj_sin`: non-degenerate realizations of
  Assumptions 4.1 and 5.1 with `h(y) = |y|` and `g(x) = sin x`.
- `Papers.arxiv_2411_14342.erratum_eq13_paper_const_lt_true_const` and
  `Papers.arxiv_2411_14342.erratum_eq13_sin2x_counterexample`: counterexample to the Section 4
  constant `C = L_g^2 + β C_g + C_v L_g` in Eq. (11) and Theorem 4.7 when `β > L_g`
  (`g(x) = sin(2x)`).
- `Papers.arxiv_2411_14342.erratum_thm56_gamma_true_lt_paper`: proof that the Section 5 step-size
  bound `√(t^3 c^4 μ^3 / (48 (1 - t^2 c^2)))` in Theorem 5.8 strictly exceeds the valid bound
  `√(t^3 c^5 μ^4 / (48 (1 - t^2 c^2)))` whenever `ρ > 0` (due to missing the square on
  `σ = (μ c)⁻¹`).
- `Papers.arxiv_2411_14342.erratum_thm56_const_96_lt_128`: proof that `96 μ^2 C / γ <
  128 μ^2 C / γ` in the Section 5 iteration-complexity formula of Theorem 5.8
  (`4 * 32 = 128 ≠ 96`, Eq. (32)).

## Source correspondence

Anchored to Yao Yao, Qihang Lin, and Tianbao Yang, *A Note on Complexity for Two Classes of
Structured Non-Smooth Non-Convex Compositional Optimization*, `arXiv:2411.14342v1`, Sections 4–5
(lines 310, 335, 686, 729–745, 816–819).
-/

public section

namespace Papers.arxiv_2411_14342

/-! ### 1. Non-Vacuity Witnesses on Genuine Non-Smooth Compositional Objectives -/

section NonVacuity

private lemma abs_lip_one (y₁ y₂ : ℝ) : |(|y₁|) - (|y₂|)| ≤ 1 * ‖y₁ - y₂‖ := by
  rw [one_mul, Real.norm_eq_abs]
  exact abs_abs_sub_abs_le_abs_sub y₁ y₂

private lemma convexOn_abs_univ : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simp only [smul_eq_mul]
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]⟩

private lemma sin_contDiff_one : ContDiff ℝ 1 Real.sin :=
  Real.contDiff_sin.of_le le_top

private lemma sin_lip_one (x₁ x₂ : ℝ) : ‖Real.sin x₁ - Real.sin x₂‖ ≤ 1 * ‖x₁ - x₂‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (Real.hasDerivAt_sin x).hasDerivWithinAt)
    (fun x _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one x)
    convex_univ (Set.mem_univ x₂) (Set.mem_univ x₁)

private lemma cos_lip_one (x₁ x₂ : ℝ) : ‖Real.cos x₁ - Real.cos x₂‖ ≤ 1 * ‖x₁ - x₂‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (Real.hasDerivAt_cos x).hasDerivWithinAt)
    (fun x _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one x)
    convex_univ (Set.mem_univ x₂) (Set.mem_univ x₁)

private lemma fderiv_sin_apply (x : ℝ) :
    fderiv ℝ Real.sin x = ContinuousLinearMap.toSpanSingleton ℝ (Real.cos x) :=
  (Real.hasDerivAt_sin x).hasFDerivAt.fderiv

private lemma opNorm_toSpanSingleton_sub_le (a b : ℝ) :
    ‖ContinuousLinearMap.toSpanSingleton ℝ a - ContinuousLinearMap.toSpanSingleton ℝ b‖ ≤
      |a - b| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
  have happ : (ContinuousLinearMap.toSpanSingleton ℝ a -
      ContinuousLinearMap.toSpanSingleton ℝ b) v = (a - b) * v := by
    simp only [FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  rw [happ, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]

private lemma sin_fderiv_lip_one (x₁ x₂ : ℝ) :
    ‖fderiv ℝ Real.sin x₁ - fderiv ℝ Real.sin x₂‖ ≤ 1 * ‖x₁ - x₂‖ := by
  rw [fderiv_sin_apply, fderiv_sin_apply]
  exact (opNorm_toSpanSingleton_sub_le _ _).trans
    (by simpa [Real.norm_eq_abs] using cos_lip_one x₁ x₂)

private lemma sin_norm_le_one (x : ℝ) : ‖Real.sin x‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact Real.abs_sin_le_one x

/-- Genuine non-degenerate 1D witness for `IsCompositionalObj` (Assumption 4.1):
`h(y) = |y|` (`L_h = 1`, `h_inf = 0`) composed with `g(x) = sin x` (`L_g = 1`, `β = 1`, `C_g = 1`).
-/
theorem abs_isCompositionalObj_sin : IsCompositionalObj abs Real.sin 1 0 1 1 1 :=
  ⟨⟨zero_le_one, abs_lip_one, fun _ ↦ abs_nonneg _⟩,
    ⟨zero_le_one, sin_lip_one, sin_contDiff_one⟩,
    ⟨zero_le_one, sin_fderiv_lip_one⟩,
    ⟨zero_le_one, sin_norm_le_one⟩⟩

/-- Genuine non-degenerate 1D witness for `IsDCCompositionalObj` (Assumption 5.1):
`h₁(y) = h₂(y) = |y|` (`L = 1`) and `g₁(x) = g₂(x) = sin x` (`β = 1`, `C_g = 1`). -/
theorem abs_isDCCompositionalObj_sin : IsDCCompositionalObj abs abs Real.sin Real.sin 1 1 1 :=
  ⟨zero_le_one, convexOn_abs_univ, convexOn_abs_univ, abs_lip_one, abs_lip_one,
    sin_contDiff_one, sin_contDiff_one, zero_le_one,
    sin_fderiv_lip_one, sin_fderiv_lip_one, zero_le_one, sin_norm_le_one, sin_norm_le_one⟩

/-- Non-vacuity of SCGM trajectory existence (`exists_scgmIterates`) on `(ℝ, ℝ)`. -/
theorem exists_scgmIterates_sin (K : ℕ) (x₀ : ℝ) :
    ∃ (x : ℕ → ℝ) (v : ℕ → ℝ), x 0 = x₀ ∧ IsSCGMIterates abs Real.sin (1 / 2) (1 / 4) K x v :=
  exists_scgmIterates abs_isCompositionalObj_sin (by norm_num) (1 / 4) K x₀

/-- Non-vacuity of PAGM trajectory existence (`exists_pagmIterates`) on `(ℝ, ℝ)`. -/
theorem exists_pagmIterates_sin (K : ℕ) (x₁₀ x₂₀ z₀ : ℝ) :
    ∃ x₁ x₂ z : ℕ → ℝ,
      x₁ 0 = x₁₀ ∧ x₂ 0 = x₂₀ ∧ z 0 = z₀ ∧
        IsPAGMIterates abs abs Real.sin Real.sin (1 / 2) (1 / 4) (1 / 16) K x₁ x₂ z :=
  exists_pagmIterates abs_isDCCompositionalObj_sin (1 / 2) (by norm_num) (1 / 16) K x₁₀ x₂₀ z₀

end NonVacuity

/-! ### 2. Counterexamples to Source Notes in `arXiv:2411.14342v1` -/

section Errata

/-- **Formalization Note 1 (Section 4, Eq. (11) & Theorem 4.7)**:
`arXiv:2411.14342v1` states `C = L_g^2 + β C_g + C_v L_g` instead of `C = L_g^2 + β C_g + C_v β`.
Whenever `C_v > 0` and `β > L_g`, the paper's constant is strictly smaller than the true
descent constant. -/
theorem erratum_eq13_paper_const_lt_true_const {L_g β C_g C_v : ℝ}
    (hCv : 0 < C_v) (hβ_gt : L_g < β) :
    L_g ^ 2 + β * C_g + C_v * L_g < L_g ^ 2 + β * C_g + C_v * β := by
  have hmul : C_v * L_g < C_v * β := mul_lt_mul_of_pos_left hβ_gt hCv
  linarith only [hmul]

private lemma sin2x_contDiff_one : ContDiff ℝ 1 (fun x : ℝ ↦ Real.sin (2 * x)) :=
  Real.contDiff_sin.of_le le_top |>.comp (contDiff_const.mul contDiff_id)

private lemma sin2x_lip_two (x₁ x₂ : ℝ) :
    ‖Real.sin (2 * x₁) - Real.sin (2 * x₂)‖ ≤ 2 * ‖x₁ - x₂‖ := by
  have hsin := sin_lip_one (2 * x₁) (2 * x₂)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hsin
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  calc |Real.sin (2 * x₁) - Real.sin (2 * x₂)|
      ≤ |2 * x₁ - 2 * x₂| := hsin
    _ = 2 * |x₁ - x₂| := by
      rw [show 2 * x₁ - 2 * x₂ = 2 * (x₁ - x₂) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma fderiv_sin2x_apply (x : ℝ) :
    fderiv ℝ (fun t : ℝ ↦ Real.sin (2 * t)) x =
      ContinuousLinearMap.toSpanSingleton ℝ (2 * Real.cos (2 * x)) := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (2 * Real.cos (2 * x)) x := by
    have h1 := (Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
    simpa [Function.comp_def, mul_comm, mul_left_comm] using h1
  exact hd.hasFDerivAt.fderiv

private lemma sin2x_fderiv_lip_four (x₁ x₂ : ℝ) :
    ‖fderiv ℝ (fun t : ℝ ↦ Real.sin (2 * t)) x₁ -
      fderiv ℝ (fun t : ℝ ↦ Real.sin (2 * t)) x₂‖ ≤ 4 * ‖x₁ - x₂‖ := by
  rw [fderiv_sin2x_apply, fderiv_sin2x_apply, Real.norm_eq_abs]
  have hcos := cos_lip_one (2 * x₁) (2 * x₂)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hcos
  refine (opNorm_toSpanSingleton_sub_le _ _).trans ?_
  calc |2 * Real.cos (2 * x₁) - 2 * Real.cos (2 * x₂)|
      = 2 * |Real.cos (2 * x₁) - Real.cos (2 * x₂)| := by
        rw [show 2 * Real.cos (2 * x₁) - 2 * Real.cos (2 * x₂) =
          2 * (Real.cos (2 * x₁) - Real.cos (2 * x₂)) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * |2 * x₁ - 2 * x₂| := mul_le_mul_of_nonneg_left hcos (by norm_num)
    _ = 4 * |x₁ - x₂| := by
        rw [show 2 * x₁ - 2 * x₂ = 2 * (x₁ - x₂) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private lemma sin_two_lt_one : Real.sin 2 < 1 := by
  have hd2 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t * t) (2 * x) x := fun x ↦ by
    convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
    · ext t; simp
    · simp; ring
  have hd3 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t * t * t) (3 * (x * x)) x := fun x ↦ by
    convert (hd2 x).mul (hasDerivAt_id x) using 1
    · ext t; simp
    · simp; ring
  have hd4 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t * t * t * t) (4 * (x * x * x)) x := fun x ↦ by
    convert (hd3 x).mul (hasDerivAt_id x) using 1
    · ext t; simp
    · simp; ring
  have hsin_le_id : ∀ t ∈ Set.Icc (0 : ℝ) 2, Real.sin t ≤ t :=
    image_le_of_deriv_right_le_deriv_boundary Real.continuous_sin.continuousOn
      (fun x _ ↦ (Real.hasDerivAt_sin x).hasDerivWithinAt) (by simp)
      continuous_id.continuousOn (fun x _ ↦ (hasDerivAt_id x).hasDerivWithinAt)
      (fun x _ ↦ Real.cos_le_one x)
  have hcos_ge : ∀ t ∈ Set.Icc (0 : ℝ) 2, 1 - t * t / 2 ≤ Real.cos t :=
    image_le_of_deriv_right_le_deriv_boundary
      (by fun_prop)
      (fun x _ ↦ ((hd2 x).div_const 2 |>.const_sub 1).hasDerivWithinAt)
      (by simp) Real.continuous_cos.continuousOn
      (fun x _ ↦ (Real.hasDerivAt_cos x).hasDerivWithinAt)
      (fun x hx ↦ by linarith only [hsin_le_id x (Set.Ico_subset_Icc_self hx)])
  have hsin_ge : ∀ t ∈ Set.Icc (0 : ℝ) 2, t - t * t * t / 6 ≤ Real.sin t :=
    image_le_of_deriv_right_le_deriv_boundary
      (by fun_prop)
      (fun x _ ↦ by
        convert ((hasDerivAt_id x).sub ((hd3 x).div_const 6)).hasDerivWithinAt using 1
        · ext t; simp
        · ring)
      (by simp) Real.continuous_sin.continuousOn
      (fun x _ ↦ (Real.hasDerivAt_sin x).hasDerivWithinAt)
      (fun x hx ↦ hcos_ge x (Set.Ico_subset_Icc_self hx))
  have hcos_le : ∀ t ∈ Set.Icc (0 : ℝ) 2, Real.cos t ≤ 1 - t * t / 2 + t * t * t * t / 24 :=
    image_le_of_deriv_right_le_deriv_boundary
      Real.continuous_cos.continuousOn
      (fun x _ ↦ (Real.hasDerivAt_cos x).hasDerivWithinAt)
      (by simp) (by fun_prop)
      (fun x _ ↦ (((hd2 x).div_const 2 |>.const_sub 1).add ((hd4 x).div_const 24)).hasDerivWithinAt)
      (fun x hx ↦ by linarith only [hsin_ge x (Set.Ico_subset_Icc_self hx)])
  have hcos1 : Real.cos 1 ≤ 13 / 24 := by
    have h := hcos_le 1 (by norm_num)
    linarith only [h]
  have hcos_decr : ∀ t ∈ Set.Icc (1 : ℝ) 2, Real.cos t ≤ Real.cos 1 - (2 / 3) * (t - 1) :=
    image_le_of_deriv_right_le_deriv_boundary
      Real.continuous_cos.continuousOn
      (fun x _ ↦ (Real.hasDerivAt_cos x).hasDerivWithinAt)
      (by simp) (by fun_prop)
      (fun x _ ↦ (((hasDerivAt_id x).sub_const 1).const_mul (2 / 3) |>.const_sub
        (Real.cos 1)).hasDerivWithinAt)
      (fun x hx ↦ by
        have h1 : x ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith only [hx.1], hx.2.le⟩
        have h2 := hsin_ge x h1
        have h2x : 0 ≤ 2 - x := sub_nonneg.2 hx.2.le
        have hx1 : 0 ≤ x - 1 := sub_nonneg.2 hx.1
        have hfact : x - x * x * x / 6 - 2 / 3 =
            (2 - x) * ((x - 1) ^ 2 + 4 * (x - 1) + 1) / 6 := by ring
        have hnonneg : 0 ≤ (2 - x) * ((x - 1) ^ 2 + 4 * (x - 1) + 1) / 6 := by positivity
        linarith only [h2, hfact, hnonneg])
  have hcos2 : Real.cos 2 < 0 := by
    have h := hcos_decr 2 (by norm_num)
    linarith only [h, hcos1]
  have hsin_ne : Real.sin 2 ≠ 1 := fun h ↦ by
    have hsq := Real.cos_sq_add_sin_sq 2
    rw [h] at hsq
    nlinarith only [hcos2, hsq]
  exact lt_of_le_of_ne (Real.sin_le_one 2) hsin_ne

/-- Concrete 1D realization of Formalization Note 1: `h(y) = |y|` (`L_h = 1`, `h_inf = 0`) and
`g(x) = sin(2x)` (`L_g = 2`, `β = 4`, `C_g = 1`) satisfy `IsCompositionalObj` with
`β = 4 > 2 = L_g`. The second conjunct illustrates `L_g ^ 2 + β * C_g + C_v * L_g <
L_g ^ 2 + β * C_g + C_v * β` at the positive constant `C_v = 2` (`12 < 16`; Lemma 4.3's
`proximalBoundConst` gives `C_v = 1 + √2 > 0` for `μ = 1`, which likewise satisfies the strict
inequality by `erratum_eq13_paper_const_lt_true_const`), and the third conjunct shows that the
Taylor remainder at `x = 0, δ = 1` exceeds `(L_g / 2) * 1 ^ 2 = 1`. -/
theorem erratum_eq13_sin2x_counterexample :
    IsCompositionalObj abs (fun x : ℝ ↦ Real.sin (2 * x)) 1 0 2 4 1 ∧
    (2 : ℝ) ^ 2 + 4 * 1 + (1 + 1⁻¹ * 1) * 2 < (2 : ℝ) ^ 2 + 4 * 1 + (1 + 1⁻¹ * 1) * 4 ∧
    (2 : ℝ) / 2 * (1 : ℝ) ^ 2 <
      |Real.sin (2 * (1 : ℝ)) - Real.sin (2 * (0 : ℝ)) -
        fderiv ℝ (fun x : ℝ ↦ Real.sin (2 * x)) 0 1| := by
  refine ⟨⟨⟨zero_le_one, abs_lip_one, fun _ ↦ abs_nonneg _⟩,
    ⟨by norm_num, sin2x_lip_two, sin2x_contDiff_one⟩,
    ⟨by norm_num, sin2x_fderiv_lip_four⟩,
    ⟨zero_le_one, fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _⟩⟩,
    by norm_num, ?_⟩
  rw [fderiv_sin2x_apply]
  simp only [mul_zero, Real.sin_zero, sub_zero, Real.cos_zero, mul_one,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hsin_lt : Real.sin 2 < 1 := sin_two_lt_one
  have hneg : Real.sin 2 - 2 ≤ 0 := by linarith only [hsin_lt]
  rw [one_mul, abs_of_nonpos hneg]
  linarith only [hsin_lt]

/-- **Formalization Note 2 (Section 5, Theorem 5.8, lines 686 & 729–745)**:
`arXiv:2411.14342v1` writes `γ ≤ min { 1 / (4 L_μ), √(t^3 c^4 μ^3 / (48 (1 - t^2 c^2))) }`
instead of `√(t^3 c^5 μ^4 / (48 (1 - t^2 c^2)))` because Lemma 5.5 (`σ = (μ c)⁻¹`)
was applied to a squared norm without squaring `σ`. Whenever `ρ > 0` (`μ c = 1 - μ ρ < 1`), the
true upper bound is strictly smaller than the paper's upper bound. (The identifier retains the
`thm56` prefix for compatibility; it corresponds to Theorem 5.8.) -/
theorem erratum_thm56_gamma_true_lt_paper {ρ μ t : ℝ}
    (hρ : 0 < ρ) (hμ_inv : max 1 ρ < 1 / μ) (ht : 0 < t) (ht_inv : 1 / μ + ρ ≤ 1 / t) :
    let c : ℝ := 1 / μ - ρ
    Real.sqrt (t ^ 3 * c ^ 5 * μ ^ 4 / (48 * (1 - t ^ 2 * c ^ 2))) <
      Real.sqrt (t ^ 3 * c ^ 4 * μ ^ 3 / (48 * (1 - t ^ 2 * c ^ 2))) := by
  intro c
  have h1_lt : 1 < 1 / μ := lt_of_le_of_lt (le_max_left _ _) hμ_inv
  have hρ_lt : ρ < 1 / μ := lt_of_le_of_lt (le_max_right _ _) hμ_inv
  have hμ : 0 < μ := one_div_pos.1 (zero_lt_one.trans h1_lt)
  have hc_pos : 0 < c := sub_pos.2 hρ_lt
  have htc_pos : 0 < t * c := mul_pos ht hc_pos
  have htc_lt_one : t * c < 1 := by
    have h1 : c < 1 / t := by dsimp only [c]; linarith only [ht_inv, hρ]
    have hmul := mul_lt_mul_of_pos_left h1 ht
    rwa [mul_one_div_cancel ht.ne'] at hmul
  have hden_pos : 0 < 48 * (1 - t ^ 2 * c ^ 2) := by
    have : t ^ 2 * c ^ 2 < 1 := by nlinarith only [htc_pos, htc_lt_one]
    linarith only [this]
  have hμc_lt_one : μ * c < 1 := by
    have h1 : μ * c = 1 - μ * ρ := by dsimp only [c]; field_simp [hμ.ne']
    have h2 : 0 < μ * ρ := mul_pos hμ hρ
    linarith only [h1, h2]
  have hnum_lt : t ^ 3 * c ^ 5 * μ ^ 4 < t ^ 3 * c ^ 4 * μ ^ 3 := by
    have hpos : 0 < t ^ 3 * c ^ 4 * μ ^ 3 := by positivity
    have hmul := mul_lt_mul_of_pos_left hμc_lt_one hpos
    linarith only [hmul,
      show t ^ 3 * c ^ 4 * μ ^ 3 * (μ * c) = t ^ 3 * c ^ 5 * μ ^ 4 by ring,
      show t ^ 3 * c ^ 4 * μ ^ 3 * 1 = t ^ 3 * c ^ 4 * μ ^ 3 by ring]
  exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right hnum_lt hden_pos)

/-- **Formalization Note 3 (Section 5, Theorem 5.8, Eq. (32) & line 819)**:
Multiplying the four terms of Eq. (32) by `4` gives `128 μ^2 C / γ` (`4 * 32 = 128`), whereas
line 819 of `arXiv:2411.14342v1` writes `96 μ^2 C / γ`. For all `μ, C, γ > 0`, the paper's
constant `96 μ^2 C / γ` is strictly smaller than `128 μ^2 C / γ`. (The identifier retains the
`thm56` prefix for compatibility; it corresponds to Theorem 5.8.) -/
theorem erratum_thm56_const_96_lt_128 {μ C γ : ℝ}
    (hμ : 0 < μ) (hC : 0 < C) (hγ : 0 < γ) :
    96 * μ ^ 2 * C / γ < 128 * μ ^ 2 * C / γ := by
  have hnum : 96 * μ ^ 2 * C < 128 * μ ^ 2 * C := by
    have hpos : 0 < μ ^ 2 * C := by positivity
    linarith only [hpos]
  exact div_lt_div_of_pos_right hnum hγ

end Errata

end Papers.arxiv_2411_14342
