module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_08415.ExplicitBoundsDom

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Airy Estimates and Taylor-Difference Bounds (`arXiv:2404.08415`)

Local bounded-interval and large-argument Airy estimates together with algebraic difference bounds
for `polyP`, `airyTaylorCos5`, and `airyTaylorSin5`, supporting Lemma `lem:RelaxedXLower`, Lemma
`lem:RelaxedXUpper`, and Theorem `theo:relaxedasymptotics` in `arXiv:2404.08415v1`.

## Main declarations

- `exists_airyAi_ge_linear_Icc`, `exists_bound_deriv_airyAi_Icc`,
  `exists_abs_airyAi_le_linear_Icc`: linear lower and upper bounds for `Real.airyAi` and uniform
  derivative bounds on compact intervals around `airyLargestRoot`.
- `abs_deriv_airyAi_le_two_sqrt_mul`, `neg_deriv_airyAi_gt_sqrt_mul`, `z0_large_geom_bounds`:
  large-$z_0$ logarithmic-derivative bounds and rescaled coordinate bounds for $z_0 \ge 2$.
- `abs_pow_sub_pow_le`, `abs_polyP_t1_sub_t_bounded`, `abs_polyP_t1_sub_t_large`,
  `abs_polyP_bounded`, `abs_polyP_tilde_large`, `abs_polyP_hat_large`: prefactor difference and
  growth bounds in bounded and large-$z_0$ regimes.
- `abs_airyTaylorCos5_sub_le`, `abs_airyTaylorSin5_sub_le`: factorized 5th-order Taylor shift
  difference bounds in `δ - δ₀` and `δ - δ_lin`.

## Source correspondence

- Section 3.3 (`\label{lem:RelaxedXLower}`, `main.tex:691--745`) and
  Section 3.4 (`\label{eq:dknlowerbound}`, `main.tex:763--787`).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2404_08415

/-! ### 1. Compact-Interval Airy and Derivative Bounds -/

/-- Linear lower bound on `Real.airyAi` over `[airyLargestRoot, M]` for any `M ≥ 0`:
there exists `c > 0` such that `c * (z - airyLargestRoot) ≤ Real.airyAi z` for all
`z ∈ [airyLargestRoot, M]`. -/
theorem exists_airyAi_ge_linear_Icc {M : ℝ} (hM : 0 ≤ M) :
    ∃ c > 0, ∀ z ∈ Set.Icc airyLargestRoot M,
      c * (z - airyLargestRoot) ≤ Real.airyAi z := by
  have ha1_neg : airyLargestRoot < 0 := airyLargestRoot_neg
  have hd_pos : 0 < deriv Real.airyAi airyLargestRoot := deriv_airyAi_airyLargestRoot_pos
  have htend : Tendsto (slope Real.airyAi airyLargestRoot) (𝓝[≠] airyLargestRoot)
      (𝓝 (deriv Real.airyAi airyLargestRoot)) :=
    hasDerivAt_iff_tendsto_slope.mp (Real.differentiable_airyAi airyLargestRoot).hasDerivAt
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend
    (deriv Real.airyAi airyLargestRoot / 2) (by linarith)
  let δ : ℝ := min (r / 2) (-airyLargestRoot / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
  have hδ_le_r : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδ_le_neg : airyLargestRoot + δ < M := by
    have h1 : δ ≤ -airyLargestRoot / 2 := min_le_right _ _
    linarith
  have hnear : ∀ z ∈ Set.Icc airyLargestRoot (airyLargestRoot + δ),
      (deriv Real.airyAi airyLargestRoot / 2) * (z - airyLargestRoot) ≤ Real.airyAi z := by
    intro z hz
    rcases hz.1.eq_or_lt with rfl | hgt
    · simp [airyAi_airyLargestRoot]
    · have hdist : dist z airyLargestRoot < r := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
        exact (sub_le_iff_le_add'.mpr hz.2).trans_lt hδ_le_r
      have hslope := hr_ball hgt.ne' hdist
      rw [Real.dist_eq, abs_sub_comm, abs_lt] at hslope
      have hsl : deriv Real.airyAi airyLargestRoot / 2 ≤ slope Real.airyAi airyLargestRoot z := by
        linarith [hslope.2]
      rw [slope_def_field, airyAi_airyLargestRoot, sub_zero, le_div_iff₀ (sub_pos.mpr hgt)] at hsl
      linarith
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨airyLargestRoot + δ, le_rfl, hδ_le_neg.le⟩ :
      Set.Nonempty (Set.Icc (airyLargestRoot + δ) M))
    Real.continuous_airyAi.continuousOn
  have hm0_pos : 0 < Real.airyAi z_min :=
    airyAi_pos_of_gt_airyLargestRoot (lt_of_lt_of_le (by linarith) hz_min_mem.1)
  have hMa1 : 0 < M - airyLargestRoot := by linarith
  refine ⟨min (deriv Real.airyAi airyLargestRoot / 2) (Real.airyAi z_min / (M - airyLargestRoot)),
    lt_min (by linarith) (div_pos hm0_pos hMa1), fun z hz ↦ ?_⟩
  rcases le_or_gt z (airyLargestRoot + δ) with hz_le | hz_gt
  · have h1 := mul_le_mul_of_nonneg_right
      (min_le_left (deriv Real.airyAi airyLargestRoot / 2)
        (Real.airyAi z_min / (M - airyLargestRoot)))
      (sub_nonneg.mpr hz.1)
    exact h1.trans (hnear z ⟨hz.1, hz_le⟩)
  · have h1 := mul_le_mul_of_nonneg_right
      (min_le_right (deriv Real.airyAi airyLargestRoot / 2)
        (Real.airyAi z_min / (M - airyLargestRoot)))
      (sub_nonneg.mpr hz.1)
    have h2 : Real.airyAi z_min / (M - airyLargestRoot) * (z - airyLargestRoot) ≤
        Real.airyAi z_min := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hMa1]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2 _) hm0_pos.le
    exact (h1.trans h2).trans (hz_min ⟨hz_gt.le, hz.2⟩)

/-- Uniform bound on `|deriv Real.airyAi z|` over any compact interval `[a, b]`. -/
theorem exists_bound_deriv_airyAi_Icc (a b : ℝ) :
    ∃ C > 0, ∀ z ∈ Set.Icc a b, |deriv Real.airyAi z| ≤ C := by
  have hcont : Continuous (deriv Real.airyAi) := by
    have h1 : Continuous (iteratedDeriv 1 Real.airyAi) :=
      Real.contDiff_airyAi.continuous_iteratedDeriv 1 (by simp)
    simpa only [funext iteratedDeriv_one_airyAi] using h1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨|B| + 1, by positivity, fun z hz ↦ ?_⟩
  have hb := hB z hz
  rw [Real.norm_eq_abs] at hb
  linarith [le_abs_self B]

/-- Linear upper bound on `|Real.airyAi z|` around `airyLargestRoot`: on any compact interval
`[a, b]` containing `airyLargestRoot`, `|Real.airyAi z| ≤ C * |z - airyLargestRoot|`. -/
theorem exists_abs_airyAi_le_linear_Icc {a b : ℝ} (ha : a ≤ airyLargestRoot)
    (hb : airyLargestRoot ≤ b) :
    ∃ C > 0, ∀ z ∈ Set.Icc a b, |Real.airyAi z| ≤ C * |z - airyLargestRoot| := by
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_deriv_airyAi_Icc a b
  refine ⟨C, hC_pos, fun z hz ↦ ?_⟩
  rcases lt_trichotomy z airyLargestRoot with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.airyAi (deriv Real.airyAi) hlt
      Real.continuous_airyAi.continuousOn
      fun x _ ↦ (Real.differentiable_airyAi x).hasDerivAt
    have hdiff : Real.airyAi z = (z - airyLargestRoot) * deriv Real.airyAi c := by
      have hne : airyLargestRoot - z ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [airyAi_airyLargestRoot, zero_sub] at hslope
      field_simp [hne] at hslope
      linarith
    rw [hdiff, abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC c ⟨hz.1.trans hc.1.le, hc.2.le.trans hb⟩) (abs_nonneg _)
  · simp [airyAi_airyLargestRoot]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.airyAi (deriv Real.airyAi) hgt
      Real.continuous_airyAi.continuousOn
      fun x _ ↦ (Real.differentiable_airyAi x).hasDerivAt
    have hdiff : Real.airyAi z = (z - airyLargestRoot) * deriv Real.airyAi c := by
      have hne : z - airyLargestRoot ≠ 0 := sub_ne_zero.mpr hgt.ne'
      rw [airyAi_airyLargestRoot, sub_zero] at hslope
      field_simp [hne] at hslope
      linarith
    rw [hdiff, abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC c ⟨ha.trans hc.1.le, hc.2.le.trans hz.2⟩) (abs_nonneg _)

/-! ### 2. Large-`z₀` Airy Bounds and Coordinate Estimates -/

/-- Upper bound `|deriv Real.airyAi z₀| ≤ 2 * √z₀ * Real.airyAi z₀` for `2 ≤ z₀`. -/
theorem abs_deriv_airyAi_le_two_sqrt_mul {z₀ : ℝ} (hz₀ : 2 ≤ z₀) :
    |deriv Real.airyAi z₀| ≤ 2 * Real.sqrt z₀ * Real.airyAi z₀ := by
  have hz_pos : 0 < z₀ := by linarith
  have hAi_pos : 0 < Real.airyAi z₀ := Real.airyAi_pos_of_nonneg hz_pos.le
  have hder_neg : deriv Real.airyAi z₀ < 0 := Real.deriv_airyAi_neg_of_nonneg hz_pos.le
  have hr_eq : -deriv Real.airyAi z₀ = airyLogDerivNeg z₀ * Real.airyAi z₀ := by
    rw [airyLogDerivNeg_def]; field_simp [hAi_pos.ne']
  have hlt := airyLogDerivNeg_lt_sqrt_add hz_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt z₀ := Real.one_le_sqrt.mpr (by linarith)
  have hinv_le : 1 / (4 * z₀) ≤ Real.sqrt z₀ := by
    have h1 : 1 / (4 * z₀) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  rw [abs_of_neg hder_neg, hr_eq]
  exact mul_le_mul_of_nonneg_right (by linarith) hAi_pos.le

/-- Lower bound `√z₀ * Real.airyAi z₀ < -deriv Real.airyAi z₀` for `2 ≤ z₀`. -/
theorem neg_deriv_airyAi_gt_sqrt_mul {z₀ : ℝ} (hz₀ : 2 ≤ z₀) :
    Real.sqrt z₀ * Real.airyAi z₀ < -deriv Real.airyAi z₀ := by
  have hz_pos : 0 < z₀ := by linarith
  have hAi_pos : 0 < Real.airyAi z₀ := Real.airyAi_pos_of_nonneg hz_pos.le
  have hr_eq : -deriv Real.airyAi z₀ = airyLogDerivNeg z₀ * Real.airyAi z₀ := by
    rw [airyLogDerivNeg_def]; field_simp [hAi_pos.ne']
  rw [hr_eq]
  exact mul_lt_mul_of_pos_right (sqrt_lt_airyLogDerivNeg hz_pos) hAi_pos

/-- Large-`z₀` coordinate bounds: when `2 ≤ k`, `0 < t`, `airyScaleB k * t ≤ 1 / 2`, `0 ≤ j`, and
`z₀ = airyLargestRoot + airyScaleB k * (j + 1) * t ≥ 2`, one has `1 ≤ j`, `1 ≤ B * j * t`,
`z₀ ≤ 2 * B * j * t`, `z₀ + 1 ≤ 3 * B * j * t`, and
`(2 * B / (2 - airyLargestRoot)) * (j * t) ≤ z₀`. -/
theorem z0_large_geom_bounds {k : ℕ} (hk : 2 ≤ k) {j t : ℝ} (ht0 : 0 < t)
    (hBt : airyScaleB k * t ≤ 1 / 2)
    (hz₀ : 2 ≤ airyLargestRoot + airyScaleB k * (j + 1) * t) :
    let B := airyScaleB k
    let z₀ := airyLargestRoot + B * (j + 1) * t
    1 ≤ j ∧ 1 ≤ B * j * t ∧ z₀ ≤ 2 * B * j * t ∧ z₀ + 1 ≤ 3 * B * j * t ∧
      2 * B / (2 - airyLargestRoot) * (j * t) ≤ z₀ := by
  intro B z₀
  have hB_pos : 0 < B := airyScaleB_pos hk
  have ha1_neg : airyLargestRoot < 0 := airyLargestRoot_neg
  have hBjt_ge : 3 / 2 ≤ B * j * t := by
    have hexp : B * (j + 1) * t = B * j * t + B * t := by ring
    have hz_gt : 2 < B * (j + 1) * t := by change 2 ≤ z₀ at hz₀; linarith
    linarith
  have hj_ge1 : 1 ≤ j := by
    by_contra! hj1
    have hmul : B * j * t ≤ B * t := by
      have h1 : j * t ≤ 1 * t := mul_le_mul_of_nonneg_right hj1.le ht0.le
      calc B * j * t = B * (j * t) := by ring
        _ ≤ B * (1 * t) := mul_le_mul_of_nonneg_left h1 hB_pos.le
        _ = B * t := by ring
    linarith
  have hz₀_le : z₀ ≤ 2 * B * j * t := by
    dsimp [z₀]
    have hsub : 2 * B * j * t - B * (j + 1) * t = B * (j - 1) * t := by ring
    have hnn : 0 ≤ B * (j - 1) * t :=
      mul_nonneg (mul_nonneg hB_pos.le (sub_nonneg.mpr hj_ge1)) ht0.le
    linarith
  have hz₀1_le : z₀ + 1 ≤ 3 * B * j * t := by linarith
  have hz₀_lo : 2 * B / (2 - airyLargestRoot) * (j * t) ≤ z₀ := by
    have hden_pos : 0 < 2 - airyLargestRoot := by linarith
    have hmul : 2 * B * (j * t) ≤ (2 - airyLargestRoot) * z₀ := by
      have hdiff : (2 - airyLargestRoot) * z₀ - 2 * (z₀ - airyLargestRoot) =
          (-airyLargestRoot) * (z₀ - 2) := by ring
      have hnn : 0 ≤ (-airyLargestRoot) * (z₀ - 2) :=
        mul_nonneg (neg_pos.mpr ha1_neg).le (sub_nonneg.mpr hz₀)
      have hBjt_le : B * (j * t) ≤ B * (j + 1) * t := by
        have h1 : j * t ≤ (j + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
        calc B * (j * t) ≤ B * ((j + 1) * t) := mul_le_mul_of_nonneg_left h1 hB_pos.le
          _ = B * (j + 1) * t := by ring
      have hz_eq : z₀ - airyLargestRoot = B * (j + 1) * t := by dsimp [z₀]; ring
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    linarith
  exact ⟨hj_ge1, by linarith, hz₀_le, hz₀1_le, hz₀_lo⟩

/-! ### 3. Algebraic Difference Bounds for `polyP`, `cos5`, and `sin5` -/

private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)

private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| :=
  (abs_add_le (a + b + c) d).trans (add_le_add (abs_add3_le a b c) le_rfl)

private lemma abs_add5_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| :=
  (abs_add_le (a + b + c + d) e).trans (add_le_add (abs_add4_le a b c d) le_rfl)

private lemma abs_add6_le (a b c d e f : ℝ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| :=
  (abs_add_le (a + b + c + d + e) f).trans (add_le_add (abs_add5_le a b c d e) le_rfl)

private lemma abs_add7_le (a b c d e f g : ℝ) :
    |a + b + c + d + e + f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| :=
  (abs_add_le (a + b + c + d + e + f) g).trans (add_le_add (abs_add6_le a b c d e f) le_rfl)

private lemma sum6_le_sum6 {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 : ℝ}
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hc4 : 0 ≤ c4) (hc5 : 0 ≤ c5) (hc6 : 0 ≤ c6)
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3)
    (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) :
    c1 * a1 + c2 * a2 + c3 * a3 + c4 * a4 + c5 * a5 + c6 * a6 ≤
      c1 * b1 + c2 * b2 + c3 * b3 + c4 * b4 + c5 * b5 + c6 * b6 := by
  have m1 := mul_le_mul_of_nonneg_left h1 hc1
  have m2 := mul_le_mul_of_nonneg_left h2 hc2
  have m3 := mul_le_mul_of_nonneg_left h3 hc3
  have m4 := mul_le_mul_of_nonneg_left h4 hc4
  have m5 := mul_le_mul_of_nonneg_left h5 hc5
  have m6 := mul_le_mul_of_nonneg_left h6 hc6
  linarith

private lemma pow_sub_pow_le_nat {t t₁ : ℝ} (ht0 : 0 ≤ t) (ht_le : t ≤ t₁) (ht1_le : t₁ ≤ 2 * t) :
    ∀ m : ℕ, 1 ≤ m → t₁ ^ m - t ^ m ≤ (m : ℝ) * (2 * t) ^ (m - 1) * (t₁ - t) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : t₁ ^ (m + 1) - t ^ (m + 1) =
        t₁ * (t₁ ^ m - t ^ m) + (t₁ - t) * t ^ m := by ring
    have h1 : t₁ * (t₁ ^ m - t ^ m) ≤
        (2 * t) * ((m : ℝ) * (2 * t) ^ (m - 1) * (t₁ - t)) :=
      mul_le_mul ht1_le ih (sub_nonneg.mpr (pow_le_pow_left₀ ht0 ht_le m)) (by positivity)
    have h2 : (t₁ - t) * t ^ m ≤ (t₁ - t) * (2 * t) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 (by linarith) m) (sub_nonneg.mpr ht_le)
    have hpow : (2 * t) * (2 * t) ^ (m - 1) = (2 * t) ^ m := by
      conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    have hrhs : (2 * t) * ((m : ℝ) * (2 * t) ^ (m - 1) * (t₁ - t)) + (t₁ - t) * (2 * t) ^ m =
        ((m + 1 : ℕ) : ℝ) * (2 * t) ^ (m + 1 - 1) * (t₁ - t) := by
      rw [show m + 1 - 1 = m by omega]; push_cast
      calc (2 * t) * ((m : ℝ) * (2 * t) ^ (m - 1) * (t₁ - t)) + (t₁ - t) * (2 * t) ^ m
          = (m : ℝ) * ((2 * t) * (2 * t) ^ (m - 1)) * (t₁ - t) + (2 * t) ^ m * (t₁ - t) := by ring
        _ = (m : ℝ) * (2 * t) ^ m * (t₁ - t) + (2 * t) ^ m * (t₁ - t) := by rw [hpow]
        _ = ((m : ℝ) + 1) * (2 * t) ^ m * (t₁ - t) := by ring
    linarith

/-- Exact power-difference bound: for `0 ≤ t ≤ t₁ ≤ 2 * t`, `t₁ - t ≤ 2 * t ^ 4`, and `1 ≤ m`,
`|t₁ ^ m - t ^ m| ≤ m * 2 ^ m * t ^ (m + 3)`. -/
theorem abs_pow_sub_pow_le {t t₁ : ℝ} (ht0 : 0 ≤ t) (ht_le : t ≤ t₁) (ht1_le : t₁ ≤ 2 * t)
    (hdiff : t₁ - t ≤ 2 * t ^ 4) {m : ℕ} (hm : 1 ≤ m) :
    |t₁ ^ m - t ^ m| ≤ (m : ℝ) * 2 ^ m * t ^ (m + 3) := by
  have hsub_nn : 0 ≤ t₁ ^ m - t ^ m := sub_nonneg.mpr (pow_le_pow_left₀ ht0 ht_le m)
  rw [abs_of_nonneg hsub_nn]
  calc t₁ ^ m - t ^ m
      ≤ (m : ℝ) * (2 * t) ^ (m - 1) * (t₁ - t) := pow_sub_pow_le_nat ht0 ht_le ht1_le m hm
    _ ≤ (m : ℝ) * (2 * t) ^ (m - 1) * (2 * t ^ 4) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = (m : ℝ) * 2 ^ m * t ^ (m + 3) := by
        rw [mul_pow, show t ^ (m + 3) = t ^ (m - 1) * t ^ 4 by
          rw [← pow_add, show m - 1 + 4 = m + 3 by omega],
          show (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) by
            conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']]
        ring

private noncomputable def polyPCoeff1 (k : ℕ) : ℝ :=
  |airyLargestRoot * ((k : ℝ) - 2) * airyScaleB k ^ 2 / 6|

private noncomputable def polyPCoeff2 (k : ℕ) : ℝ :=
  |((k : ℝ) + 2) / (6 * ((k : ℝ) - 1))|

private noncomputable def polyPCoeff3 (k : ℕ) : ℝ :=
  |(7 * (k : ℝ) - 11) / (6 * ((k : ℝ) - 1))|

private noncomputable def polyPCoeff4 (k : ℕ) : ℝ :=
  |airyLargestRoot ^ 2 * ((k : ℝ) - 2) ^ 2 * airyScaleB k ^ 4 / 72|

private noncomputable def polyPCoeff5 (k : ℕ) : ℝ :=
  |airyLargestRoot * ((k : ℝ) ^ 2 - 4) ^ 2 * airyScaleB k ^ 5 / 72|

private lemma polyPCoeff_nonneg (k : ℕ) :
    0 ≤ polyPCoeff1 k ∧ 0 ≤ polyPCoeff2 k ∧ 0 ≤ polyPCoeff3 k ∧
      0 ≤ polyPCoeff4 k ∧ 0 ≤ polyPCoeff5 k :=
  ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _⟩

private lemma polyP_sub_abs_le (k : ℕ) (η x t t₁ : ℝ) :
    |polyP k η x t₁ - polyP k η x t| ≤
      polyPCoeff1 k * (|x| * |t₁ ^ 2 - t ^ 2|)
      + polyPCoeff2 k * (|x| ^ 2 * |t₁ ^ 3 - t ^ 3|)
      + polyPCoeff3 k * (|x| * |t₁ ^ 3 - t ^ 3|)
      + polyPCoeff4 k * (|x| ^ 2 * |t₁ ^ 4 - t ^ 4|)
      + polyPCoeff5 k * (|x| ^ 3 * |t₁ ^ 5 - t ^ 5|)
      + |η| * (|x| ^ 4 * |t₁ ^ 6 - t ^ 6|) := by
  have hsub : polyP k η x t₁ - polyP k η x t =
      -(airyLargestRoot * ((k : ℝ) - 2) * airyScaleB k ^ 2 / 6) * x * (t₁ ^ 2 - t ^ 2)
      + -(((k : ℝ) + 2) / (6 * ((k : ℝ) - 1)) * x ^ 2 * (t₁ ^ 3 - t ^ 3))
      + (7 * (k : ℝ) - 11) / (6 * ((k : ℝ) - 1)) * x * (t₁ ^ 3 - t ^ 3)
      + airyLargestRoot ^ 2 * ((k : ℝ) - 2) ^ 2 * airyScaleB k ^ 4 / 72 * x ^ 2 * (t₁ ^ 4 - t ^ 4)
      + airyLargestRoot * ((k : ℝ) ^ 2 - 4) ^ 2 * airyScaleB k ^ 5 / 72 * x ^ 3 * (t₁ ^ 5 - t ^ 5)
      + η * x ^ 4 * (t₁ ^ 6 - t ^ 6) := by
    rw [polyP_def, polyP_def]; ring
  rw [hsub, polyPCoeff1, polyPCoeff2, polyPCoeff3, polyPCoeff4, polyPCoeff5]
  refine (abs_add6_le _ _ _ _ _ _).trans_eq ?_
  simp only [abs_neg, abs_mul, abs_pow, mul_assoc]

/-- Bounded-$z_0$ bound on `|polyP k η x t₁ - polyP k η x t|` when `(j + 1) * t ≤ R`, `1 ≤ R`,
and `|x| ≤ k * (j + 1)`. -/
theorem abs_polyP_t1_sub_t_bounded (k : ℕ) {η R : ℝ} (hη : 0 ≤ η) (hR : 1 ≤ R) :
    ∃ C > 0, ∀ {j t t₁ x : ℝ}, 0 ≤ j → 0 < t → t < 1 → t ≤ t₁ → t₁ ≤ 2 * t →
      t₁ - t ≤ 2 * t ^ 4 → (j + 1) * t ≤ R → |x| ≤ (k : ℝ) * (j + 1) →
      |polyP k η x t₁ - polyP k η x t| ≤ C * ((j + 1) * t ^ 5) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := polyPCoeff_nonneg k
  let C : ℝ := 8 * polyPCoeff1 k * k + 24 * polyPCoeff2 k * k ^ 2 * R + 24 * polyPCoeff3 k * k +
    64 * polyPCoeff4 k * k ^ 2 * R + 160 * polyPCoeff5 k * k ^ 3 * R ^ 2 +
    384 * η * k ^ 4 * R ^ 3 + 1
  refine ⟨C, by dsimp [C]; positivity, fun {j t t₁ x} hj ht0 ht1 htle ht1_le hdiff hR_le hx ↦ ?_⟩
  have hj1_nn : 0 ≤ j + 1 := by linarith
  have h1 := abs_pow_sub_pow_le ht0.le htle ht1_le hdiff (m := 2) (by decide)
  have h2 := abs_pow_sub_pow_le ht0.le htle ht1_le hdiff (m := 3) (by decide)
  have h3 := abs_pow_sub_pow_le ht0.le htle ht1_le hdiff (m := 4) (by decide)
  have h4 := abs_pow_sub_pow_le ht0.le htle ht1_le hdiff (m := 5) (by decide)
  have h5 := abs_pow_sub_pow_le ht0.le htle ht1_le hdiff (m := 6) (by decide)
  have ht6 : t ^ 6 ≤ t ^ 5 := pow_le_pow_of_le_one ht0.le ht1.le (by decide)
  have ht7 : t ^ 7 ≤ t ^ 6 := pow_le_pow_of_le_one ht0.le ht1.le (by decide)
  have hx2 : |x| ^ 2 * t ^ 6 ≤ (k : ℝ) ^ 2 * R * ((j + 1) * t ^ 5) := by
    calc |x| ^ 2 * t ^ 6 ≤ ((k : ℝ) * (j + 1)) ^ 2 * t ^ 6 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (by positivity)
      _ = (k : ℝ) ^ 2 * ((j + 1) * t) * ((j + 1) * t ^ 5) := by ring
      _ ≤ (k : ℝ) ^ 2 * R * ((j + 1) * t ^ 5) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hR_le (by positivity)) (by positivity)
  have hx3 : |x| ^ 3 * t ^ 8 ≤ (k : ℝ) ^ 3 * R ^ 2 * ((j + 1) * t ^ 5) := by
    calc |x| ^ 3 * t ^ 8 ≤ ((k : ℝ) * (j + 1)) ^ 3 * t ^ 8 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 3) (by positivity)
      _ = (k : ℝ) ^ 3 * ((j + 1) * t) ^ 2 * ((j + 1) * t ^ 6) := by ring
      _ ≤ (k : ℝ) ^ 3 * R ^ 2 * ((j + 1) * t ^ 5) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR_le 2)
            (by positivity)) (mul_le_mul_of_nonneg_left ht6 hj1_nn) (by positivity) (by positivity)
  have hx4 : |x| ^ 4 * t ^ 9 ≤ (k : ℝ) ^ 4 * R ^ 3 * ((j + 1) * t ^ 5) := by
    calc |x| ^ 4 * t ^ 9 ≤ ((k : ℝ) * (j + 1)) ^ 4 * t ^ 9 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 4) (by positivity)
      _ = (k : ℝ) ^ 4 * ((j + 1) * t) ^ 3 * ((j + 1) * t ^ 6) := by ring
      _ ≤ (k : ℝ) ^ 4 * R ^ 3 * ((j + 1) * t ^ 5) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR_le 3)
            (by positivity)) (mul_le_mul_of_nonneg_left ht6 hj1_nn) (by positivity) (by positivity)
  have b1 : |x| * |t₁ ^ 2 - t ^ 2| ≤ 8 * (k : ℝ) * ((j + 1) * t ^ 5) := by
    calc |x| * |t₁ ^ 2 - t ^ 2| ≤ ((k : ℝ) * (j + 1)) * ((2 : ℕ) * 2 ^ 2 * t ^ (2 + 3)) :=
          mul_le_mul hx h1 (abs_nonneg _) (by positivity)
      _ = 8 * (k : ℝ) * ((j + 1) * t ^ 5) := by norm_num; ring
  have b2 : |x| ^ 2 * |t₁ ^ 3 - t ^ 3| ≤ 24 * (k : ℝ) ^ 2 * R * ((j + 1) * t ^ 5) := by
    calc |x| ^ 2 * |t₁ ^ 3 - t ^ 3| ≤ |x| ^ 2 * ((3 : ℕ) * 2 ^ 3 * t ^ (3 + 3)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = 24 * (|x| ^ 2 * t ^ 6) := by norm_num; ring
      _ ≤ 24 * ((k : ℝ) ^ 2 * R * ((j + 1) * t ^ 5)) := mul_le_mul_of_nonneg_left hx2 (by norm_num)
      _ = 24 * (k : ℝ) ^ 2 * R * ((j + 1) * t ^ 5) := by ring
  have b3 : |x| * |t₁ ^ 3 - t ^ 3| ≤ 24 * (k : ℝ) * ((j + 1) * t ^ 5) := by
    calc |x| * |t₁ ^ 3 - t ^ 3| ≤ ((k : ℝ) * (j + 1)) * ((3 : ℕ) * 2 ^ 3 * t ^ (3 + 3)) :=
          mul_le_mul hx h2 (abs_nonneg _) (by positivity)
      _ = 24 * (k : ℝ) * ((j + 1) * t ^ 6) := by norm_num; ring
      _ ≤ 24 * (k : ℝ) * ((j + 1) * t ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht6 hj1_nn) (by positivity)
  have b4 : |x| ^ 2 * |t₁ ^ 4 - t ^ 4| ≤ 64 * (k : ℝ) ^ 2 * R * ((j + 1) * t ^ 5) := by
    calc |x| ^ 2 * |t₁ ^ 4 - t ^ 4| ≤ |x| ^ 2 * ((4 : ℕ) * 2 ^ 4 * t ^ (4 + 3)) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = 64 * (|x| ^ 2 * t ^ 7) := by norm_num; ring
      _ ≤ 64 * (|x| ^ 2 * t ^ 6) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht7 (sq_nonneg _)) (by norm_num)
      _ ≤ 64 * ((k : ℝ) ^ 2 * R * ((j + 1) * t ^ 5)) := mul_le_mul_of_nonneg_left hx2 (by norm_num)
      _ = 64 * (k : ℝ) ^ 2 * R * ((j + 1) * t ^ 5) := by ring
  have b5 : |x| ^ 3 * |t₁ ^ 5 - t ^ 5| ≤ 160 * (k : ℝ) ^ 3 * R ^ 2 * ((j + 1) * t ^ 5) := by
    calc |x| ^ 3 * |t₁ ^ 5 - t ^ 5| ≤ |x| ^ 3 * ((5 : ℕ) * 2 ^ 5 * t ^ (5 + 3)) :=
          mul_le_mul_of_nonneg_left h4 (pow_nonneg (abs_nonneg _) 3)
      _ = 160 * (|x| ^ 3 * t ^ 8) := by norm_num; ring
      _ ≤ 160 * ((k : ℝ) ^ 3 * R ^ 2 * ((j + 1) * t ^ 5)) :=
          mul_le_mul_of_nonneg_left hx3 (by norm_num)
      _ = 160 * (k : ℝ) ^ 3 * R ^ 2 * ((j + 1) * t ^ 5) := by ring
  have b6 : |x| ^ 4 * |t₁ ^ 6 - t ^ 6| ≤ 384 * (k : ℝ) ^ 4 * R ^ 3 * ((j + 1) * t ^ 5) := by
    calc |x| ^ 4 * |t₁ ^ 6 - t ^ 6| ≤ |x| ^ 4 * ((6 : ℕ) * 2 ^ 6 * t ^ (6 + 3)) :=
          mul_le_mul_of_nonneg_left h5 (pow_nonneg (abs_nonneg _) 4)
      _ = 384 * (|x| ^ 4 * t ^ 9) := by norm_num; ring
      _ ≤ 384 * ((k : ℝ) ^ 4 * R ^ 3 * ((j + 1) * t ^ 5)) :=
          mul_le_mul_of_nonneg_left hx4 (by norm_num)
      _ = 384 * (k : ℝ) ^ 4 * R ^ 3 * ((j + 1) * t ^ 5) := by ring
  have htri := polyP_sub_abs_le k η x t t₁
  rw [abs_of_nonneg hη] at htri
  have hsum := sum6_le_sum6 hc1 hc2 hc3 hc4 hc5 hη b1 b2 b3 b4 b5 b6
  calc |polyP k η x t₁ - polyP k η x t|
      ≤ _ := htri.trans hsum
    _ ≤ C * ((j + 1) * t ^ 5) := by
        have hpos : 0 ≤ (j + 1) * t ^ 5 := by positivity
        have hlin : polyPCoeff1 k * (8 * (k : ℝ) * ((j + 1) * t ^ 5)) +
            polyPCoeff2 k * (24 * (k : ℝ) ^ 2 * R * ((j + 1) * t ^ 5)) +
            polyPCoeff3 k * (24 * (k : ℝ) * ((j + 1) * t ^ 5)) +
            polyPCoeff4 k * (64 * (k : ℝ) ^ 2 * R * ((j + 1) * t ^ 5)) +
            polyPCoeff5 k * (160 * (k : ℝ) ^ 3 * R ^ 2 * ((j + 1) * t ^ 5)) +
            η * (384 * (k : ℝ) ^ 4 * R ^ 3 * ((j + 1) * t ^ 5)) =
            (C - 1) * ((j + 1) * t ^ 5) := by dsimp [C]; ring
        rw [hlin]; linarith

/-- Large-$z_0$ bound on `|polyP k η x t₁ - polyP k η x t|` when `1 ≤ j` and `|x| ≤ k * j`. -/
theorem abs_polyP_t1_sub_t_large (k : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ C > 0, ∀ {j t t₁ x : ℝ}, 1 ≤ j → 0 < t → t < 1 → t ≤ t₁ → t₁ ≤ 2 * t →
      t₁ - t ≤ 2 * t ^ 4 → |x| ≤ (k : ℝ) * j →
      |polyP k η x t₁ - polyP k η x t| ≤
        C * (j * t ^ 5 + j ^ 2 * t ^ 6 + j ^ 3 * t ^ 8 + η * j ^ 4 * t ^ 9) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := polyPCoeff_nonneg k
  let C : ℝ := 8 * polyPCoeff1 k * k + 24 * polyPCoeff3 k * k + 24 * polyPCoeff2 k * k ^ 2 +
    64 * polyPCoeff4 k * k ^ 2 + 160 * polyPCoeff5 k * k ^ 3 + 384 * k ^ 4 + 1
  refine ⟨C, by dsimp [C]; positivity, fun {j t t₁ x} hj ht0 ht1 htle ht1_le hdiff hx ↦ ?_⟩
  have h1 := abs_pow_sub_pow_le ht0.le htle ht1_le hdiff (m := 2) (by decide)
  have h2 := abs_pow_sub_pow_le ht0.le htle ht1_le hdiff (m := 3) (by decide)
  have h3 := abs_pow_sub_pow_le ht0.le htle ht1_le hdiff (m := 4) (by decide)
  have h4 := abs_pow_sub_pow_le ht0.le htle ht1_le hdiff (m := 5) (by decide)
  have h5 := abs_pow_sub_pow_le ht0.le htle ht1_le hdiff (m := 6) (by decide)
  have ht6 : t ^ 6 ≤ t ^ 5 := pow_le_pow_of_le_one ht0.le ht1.le (by decide)
  have ht7 : t ^ 7 ≤ t ^ 6 := pow_le_pow_of_le_one ht0.le ht1.le (by decide)
  have b1 : |x| * |t₁ ^ 2 - t ^ 2| ≤ 8 * (k : ℝ) * (j * t ^ 5) := by
    calc |x| * |t₁ ^ 2 - t ^ 2| ≤ ((k : ℝ) * j) * ((2 : ℕ) * 2 ^ 2 * t ^ (2 + 3)) :=
          mul_le_mul hx h1 (abs_nonneg _) (by positivity)
      _ = 8 * (k : ℝ) * (j * t ^ 5) := by norm_num; ring
  have b2 : |x| ^ 2 * |t₁ ^ 3 - t ^ 3| ≤ 24 * (k : ℝ) ^ 2 * (j ^ 2 * t ^ 6) := by
    calc |x| ^ 2 * |t₁ ^ 3 - t ^ 3| ≤ ((k : ℝ) * j) ^ 2 * ((3 : ℕ) * 2 ^ 3 * t ^ (3 + 3)) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx 2) h2 (abs_nonneg _) (by positivity)
      _ = 24 * (k : ℝ) ^ 2 * (j ^ 2 * t ^ 6) := by norm_num; ring
  have b3 : |x| * |t₁ ^ 3 - t ^ 3| ≤ 24 * (k : ℝ) * (j * t ^ 5) := by
    calc |x| * |t₁ ^ 3 - t ^ 3| ≤ ((k : ℝ) * j) * ((3 : ℕ) * 2 ^ 3 * t ^ (3 + 3)) :=
          mul_le_mul hx h2 (abs_nonneg _) (by positivity)
      _ = 24 * (k : ℝ) * (j * t ^ 6) := by norm_num; ring
      _ ≤ 24 * (k : ℝ) * (j * t ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht6 (by linarith)) (by positivity)
  have b4 : |x| ^ 2 * |t₁ ^ 4 - t ^ 4| ≤ 64 * (k : ℝ) ^ 2 * (j ^ 2 * t ^ 6) := by
    calc |x| ^ 2 * |t₁ ^ 4 - t ^ 4| ≤ ((k : ℝ) * j) ^ 2 * ((4 : ℕ) * 2 ^ 4 * t ^ (4 + 3)) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx 2) h3 (abs_nonneg _) (by positivity)
      _ = 64 * (k : ℝ) ^ 2 * (j ^ 2 * t ^ 7) := by norm_num; ring
      _ ≤ 64 * (k : ℝ) ^ 2 * (j ^ 2 * t ^ 6) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht7 (sq_nonneg _)) (by positivity)
  have b5 : |x| ^ 3 * |t₁ ^ 5 - t ^ 5| ≤ 160 * (k : ℝ) ^ 3 * (j ^ 3 * t ^ 8) := by
    calc |x| ^ 3 * |t₁ ^ 5 - t ^ 5| ≤ ((k : ℝ) * j) ^ 3 * ((5 : ℕ) * 2 ^ 5 * t ^ (5 + 3)) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx 3) h4 (abs_nonneg _) (by positivity)
      _ = 160 * (k : ℝ) ^ 3 * (j ^ 3 * t ^ 8) := by norm_num; ring
  have b6 : |x| ^ 4 * |t₁ ^ 6 - t ^ 6| ≤ 384 * (k : ℝ) ^ 4 * (j ^ 4 * t ^ 9) := by
    calc |x| ^ 4 * |t₁ ^ 6 - t ^ 6| ≤ ((k : ℝ) * j) ^ 4 * ((6 : ℕ) * 2 ^ 6 * t ^ (6 + 3)) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx 4) h5 (abs_nonneg _) (by positivity)
      _ = 384 * (k : ℝ) ^ 4 * (j ^ 4 * t ^ 9) := by norm_num; ring
  have htri := polyP_sub_abs_le k η x t t₁
  rw [abs_of_nonneg hη] at htri
  have hsum := sum6_le_sum6 hc1 hc2 hc3 hc4 hc5 hη b1 b2 b3 b4 b5 b6
  let U := j * t ^ 5 + j ^ 2 * t ^ 6 + j ^ 3 * t ^ 8 + η * j ^ 4 * t ^ 9
  have h5_nn : 0 ≤ j * t ^ 5 := by positivity
  have h6_nn : 0 ≤ j ^ 2 * t ^ 6 := by positivity
  have h8_nn : 0 ≤ j ^ 3 * t ^ 8 := by positivity
  have h9_nn : 0 ≤ η * j ^ 4 * t ^ 9 := by positivity
  have h5_U : j * t ^ 5 ≤ U := by dsimp [U]; linarith
  have h6_U : j ^ 2 * t ^ 6 ≤ U := by dsimp [U]; linarith
  have h8_U : j ^ 3 * t ^ 8 ≤ U := by dsimp [U]; linarith
  have h9_U : η * j ^ 4 * t ^ 9 ≤ U := by dsimp [U]; linarith
  have hmono : polyPCoeff1 k * (8 * (k : ℝ) * (j * t ^ 5)) +
      polyPCoeff2 k * (24 * (k : ℝ) ^ 2 * (j ^ 2 * t ^ 6)) +
      polyPCoeff3 k * (24 * (k : ℝ) * (j * t ^ 5)) +
      polyPCoeff4 k * (64 * (k : ℝ) ^ 2 * (j ^ 2 * t ^ 6)) +
      polyPCoeff5 k * (160 * (k : ℝ) ^ 3 * (j ^ 3 * t ^ 8)) +
      η * (384 * (k : ℝ) ^ 4 * (j ^ 4 * t ^ 9)) ≤ (C - 1) * U := by
    have hsplit : (C - 1) * U =
        8 * polyPCoeff1 k * k * U + 24 * polyPCoeff3 k * k * U +
        24 * polyPCoeff2 k * k ^ 2 * U + 64 * polyPCoeff4 k * k ^ 2 * U +
        160 * polyPCoeff5 k * k ^ 3 * U + 384 * k ^ 4 * U := by dsimp [C]; ring
    rw [hsplit]
    have u1 := mul_le_mul_of_nonneg_left h5_U (by positivity : 0 ≤ 8 * polyPCoeff1 k * k)
    have u2 := mul_le_mul_of_nonneg_left h5_U (by positivity : 0 ≤ 24 * polyPCoeff3 k * k)
    have u3 := mul_le_mul_of_nonneg_left h6_U (by positivity : 0 ≤ 24 * polyPCoeff2 k * k ^ 2)
    have u4 := mul_le_mul_of_nonneg_left h6_U (by positivity : 0 ≤ 64 * polyPCoeff4 k * k ^ 2)
    have u5 := mul_le_mul_of_nonneg_left h8_U (by positivity : 0 ≤ 160 * polyPCoeff5 k * k ^ 3)
    have u6 := mul_le_mul_of_nonneg_left h9_U (by positivity : 0 ≤ 384 * (k : ℝ) ^ 4)
    linarith only [u1, u2, u3, u4, u5, u6]
  have hU_nn : 0 ≤ U := by dsimp [U]; positivity
  calc |polyP k η x t₁ - polyP k η x t|
      ≤ _ := htri.trans hsum
    _ ≤ (C - 1) * U := hmono
    _ ≤ C * U := by linarith

private lemma abs_polyP_split (k : ℕ) (η x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |polyP k η x t| ≤
      1 + polyPCoeff1 k * (|x| * t ^ 2)
        + polyPCoeff2 k * (|x| ^ 2 * t ^ 3)
        + polyPCoeff3 k * (|x| * t ^ 3)
        + polyPCoeff4 k * (|x| ^ 2 * t ^ 4)
        + polyPCoeff5 k * (|x| ^ 3 * t ^ 5)
        + |η| * (|x| ^ 4 * t ^ 6) := by
  have heq : polyP k η x t =
      1 + -(airyLargestRoot * ((k : ℝ) - 2) * airyScaleB k ^ 2 / 6 * x * t ^ 2)
        + -(((k : ℝ) + 2) / (6 * ((k : ℝ) - 1)) * x ^ 2 * t ^ 3)
        + (7 * (k : ℝ) - 11) / (6 * ((k : ℝ) - 1)) * x * t ^ 3
        + airyLargestRoot ^ 2 * ((k : ℝ) - 2) ^ 2 * airyScaleB k ^ 4 / 72 * x ^ 2 * t ^ 4
        + airyLargestRoot * ((k : ℝ) ^ 2 - 4) ^ 2 * airyScaleB k ^ 5 / 72 * x ^ 3 * t ^ 5
        + η * x ^ 4 * t ^ 6 := by
    rw [polyP_def]; ring
  rw [heq, polyPCoeff1, polyPCoeff2, polyPCoeff3, polyPCoeff4, polyPCoeff5]
  refine (abs_add7_le _ _ _ _ _ _ _).trans_eq ?_
  simp only [abs_one, abs_neg, abs_mul, abs_pow, abs_of_nonneg ht, mul_assoc]

/-- Uniform boundedness of `|polyP k η x t|` when `(j + 1) * t ≤ R`, `1 ≤ R`, and
`|x| ≤ k * (j + 1)`. -/
theorem abs_polyP_bounded (k : ℕ) {η R : ℝ} (hη : 0 ≤ η) (hR : 1 ≤ R) :
    ∃ C > 0, ∀ {j t x : ℝ}, 0 ≤ j → 0 < t → t < 1 → (j + 1) * t ≤ R →
      |x| ≤ (k : ℝ) * (j + 1) → |polyP k η x t| ≤ C := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := polyPCoeff_nonneg k
  let C : ℝ := 1 + polyPCoeff1 k * (k * R) + polyPCoeff2 k * (k ^ 2 * R ^ 2) +
    polyPCoeff3 k * (k * R) + polyPCoeff4 k * (k ^ 2 * R ^ 2) +
    polyPCoeff5 k * (k ^ 3 * R ^ 3) + η * (k ^ 4 * R ^ 4)
  refine ⟨C, by dsimp [C]; positivity, fun {j t x} _ ht0 ht1 hR_le hx ↦ ?_⟩
  have h1 : |x| * t ≤ (k : ℝ) * R := by
    calc |x| * t ≤ ((k : ℝ) * (j + 1)) * t := mul_le_mul_of_nonneg_right hx ht0.le
      _ = (k : ℝ) * ((j + 1) * t) := by ring
      _ ≤ (k : ℝ) * R := mul_le_mul_of_nonneg_left hR_le (Nat.cast_nonneg k)
  have hxt1 : |x| * t ^ 2 ≤ (k : ℝ) * R := by
    calc |x| * t ^ 2 = (|x| * t) * t := by ring
      _ ≤ ((k : ℝ) * R) * 1 := mul_le_mul h1 ht1.le ht0.le (by positivity)
      _ = (k : ℝ) * R := mul_one _
  have hxt2 : |x| * t ^ 3 ≤ (k : ℝ) * R := by
    calc |x| * t ^ 3 = (|x| * t ^ 2) * t := by ring
      _ ≤ ((k : ℝ) * R) * 1 := mul_le_mul hxt1 ht1.le ht0.le (by positivity)
      _ = (k : ℝ) * R := mul_one _
  have hx2t3 : |x| ^ 2 * t ^ 3 ≤ (k : ℝ) ^ 2 * R ^ 2 := by
    calc |x| ^ 2 * t ^ 3 = (|x| * t) ^ 2 * t := by ring
      _ ≤ ((k : ℝ) * R) ^ 2 * 1 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2) ht1.le ht0.le (by positivity)
      _ = (k : ℝ) ^ 2 * R ^ 2 := by ring
  have hx2t4 : |x| ^ 2 * t ^ 4 ≤ (k : ℝ) ^ 2 * R ^ 2 := by
    calc |x| ^ 2 * t ^ 4 = (|x| ^ 2 * t ^ 3) * t := by ring
      _ ≤ ((k : ℝ) ^ 2 * R ^ 2) * 1 := mul_le_mul hx2t3 ht1.le ht0.le (by positivity)
      _ = (k : ℝ) ^ 2 * R ^ 2 := by ring
  have hx3t5 : |x| ^ 3 * t ^ 5 ≤ (k : ℝ) ^ 3 * R ^ 3 := by
    calc |x| ^ 3 * t ^ 5 = (|x| * t) ^ 3 * t ^ 2 := by ring
      _ ≤ ((k : ℝ) * R) ^ 3 * 1 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h1 3)
            (pow_le_one₀ ht0.le ht1.le) (by positivity) (by positivity)
      _ = (k : ℝ) ^ 3 * R ^ 3 := by ring
  have hx4t6 : |x| ^ 4 * t ^ 6 ≤ (k : ℝ) ^ 4 * R ^ 4 := by
    calc |x| ^ 4 * t ^ 6 = (|x| * t) ^ 4 * t ^ 2 := by ring
      _ ≤ ((k : ℝ) * R) ^ 4 * 1 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h1 4)
            (pow_le_one₀ ht0.le ht1.le) (by positivity) (by positivity)
      _ = (k : ℝ) ^ 4 * R ^ 4 := by ring
  have hsp := abs_polyP_split k η x ht0.le
  rw [abs_of_nonneg hη] at hsp
  have hsum := sum6_le_sum6 hc1 hc2 hc3 hc4 hc5 hη hxt1 hx2t3 hxt2 hx2t4 hx3t5 hx4t6
  calc |polyP k η x t|
      ≤ 1 + (polyPCoeff1 k * (|x| * t ^ 2) + polyPCoeff2 k * (|x| ^ 2 * t ^ 3) +
          polyPCoeff3 k * (|x| * t ^ 3) + polyPCoeff4 k * (|x| ^ 2 * t ^ 4) +
          polyPCoeff5 k * (|x| ^ 3 * t ^ 5) + η * (|x| ^ 4 * t ^ 6)) := by
          linarith only [hsp]
    _ ≤ C := by dsimp [C]; linarith only [hsum]

/-- Growth bound `|polyP k 0 x t| ≤ C * (1 + j ^ 2 * t ^ 3)` in the `tilde` large-$z_0$ regime
(`1 ≤ j`, `j * t ^ 2 ≤ 1`, `|x| ≤ k * j`). -/
theorem abs_polyP_tilde_large (k : ℕ) :
    ∃ C > 0, ∀ {j t x : ℝ}, 1 ≤ j → 0 < t → t < 1 → j * t ^ 2 ≤ 1 → |x| ≤ (k : ℝ) * j →
      |polyP k 0 x t| ≤ C * (1 + j ^ 2 * t ^ 3) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := polyPCoeff_nonneg k
  let C : ℝ := 1 + polyPCoeff1 k * k + polyPCoeff2 k * k ^ 2 + polyPCoeff3 k * k +
    polyPCoeff4 k * k ^ 2 + polyPCoeff5 k * k ^ 3
  refine ⟨C, by dsimp [C]; positivity, fun {j t x} _ ht0 ht1 hjt2 hx ↦ ?_⟩
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  let U := 1 + j ^ 2 * t ^ 3
  have h1le : 1 ≤ U := le_add_of_nonneg_right (by positivity)
  have h1 : |x| * t ^ 2 ≤ (k : ℝ) * U := by
    calc |x| * t ^ 2 ≤ ((k : ℝ) * j) * t ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      _ = (k : ℝ) * (j * t ^ 2) := by ring
      _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hjt2 hk_nn
      _ ≤ (k : ℝ) * U := mul_le_mul_of_nonneg_left h1le hk_nn
  have h2 : |x| ^ 2 * t ^ 3 ≤ (k : ℝ) ^ 2 * U := by
    calc |x| ^ 2 * t ^ 3 ≤ ((k : ℝ) * j) ^ 2 * t ^ 3 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (by positivity)
      _ = (k : ℝ) ^ 2 * (j ^ 2 * t ^ 3) := by ring
      _ ≤ (k : ℝ) ^ 2 * U :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
  have h3 : |x| * t ^ 3 ≤ (k : ℝ) * U := by
    calc |x| * t ^ 3 = (|x| * t ^ 2) * t := by ring
      _ ≤ (|x| * t ^ 2) * 1 := mul_le_mul_of_nonneg_left ht1.le (by positivity)
      _ ≤ (k : ℝ) * U := by simpa using h1
  have h4 : |x| ^ 2 * t ^ 4 ≤ (k : ℝ) ^ 2 * U := by
    calc |x| ^ 2 * t ^ 4 = (|x| ^ 2 * t ^ 3) * t := by ring
      _ ≤ (|x| ^ 2 * t ^ 3) * 1 := mul_le_mul_of_nonneg_left ht1.le (by positivity)
      _ ≤ (k : ℝ) ^ 2 * U := by simpa using h2
  have h5 : |x| ^ 3 * t ^ 5 ≤ (k : ℝ) ^ 3 * U := by
    calc |x| ^ 3 * t ^ 5 ≤ ((k : ℝ) * j) ^ 3 * t ^ 5 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 3) (by positivity)
      _ = (k : ℝ) ^ 3 * ((j * t ^ 2) * (j ^ 2 * t ^ 3)) := by ring
      _ ≤ (k : ℝ) ^ 3 * (1 * (j ^ 2 * t ^ 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hjt2 (by positivity)) (by positivity)
      _ ≤ (k : ℝ) ^ 3 * U := mul_le_mul_of_nonneg_left (by dsimp [U]; linarith) (by positivity)
  have h6 : |x| ^ 4 * t ^ 6 ≤ |x| ^ 4 * t ^ 6 := le_rfl
  have hsp := abs_polyP_split k 0 x ht0.le
  rw [abs_zero] at hsp
  have hsum := sum6_le_sum6 hc1 hc2 hc3 hc4 hc5 le_rfl h1 h2 h3 h4 h5 h6
  have heq : 1 * U + polyPCoeff1 k * ((k : ℝ) * U) + polyPCoeff2 k * ((k : ℝ) ^ 2 * U) +
      polyPCoeff3 k * ((k : ℝ) * U) + polyPCoeff4 k * ((k : ℝ) ^ 2 * U) +
      polyPCoeff5 k * ((k : ℝ) ^ 3 * U) + 0 * (|x| ^ 4 * t ^ 6) = C * U := by
    dsimp [C]; ring
  calc |polyP k 0 x t|
      ≤ 1 + polyPCoeff1 k * (|x| * t ^ 2) + polyPCoeff2 k * (|x| ^ 2 * t ^ 3) +
          polyPCoeff3 k * (|x| * t ^ 3) + polyPCoeff4 k * (|x| ^ 2 * t ^ 4) +
          polyPCoeff5 k * (|x| ^ 3 * t ^ 5) + 0 * (|x| ^ 4 * t ^ 6) := by
          linarith only [hsp]
    _ ≤ 1 * U + polyPCoeff1 k * ((k : ℝ) * U) + polyPCoeff2 k * ((k : ℝ) ^ 2 * U) +
          polyPCoeff3 k * ((k : ℝ) * U) + polyPCoeff4 k * ((k : ℝ) ^ 2 * U) +
          polyPCoeff5 k * ((k : ℝ) ^ 3 * U) + 0 * (|x| ^ 4 * t ^ 6) := by
          linarith only [h1le, hsum]
    _ = C * U := heq

/-- Growth bound `|polyP k η x t| ≤ C * (1 + j ^ 4 * t ^ 6)` in the `hat` large-$z_0$ regime
(`1 ≤ j`, `j * t ^ 3 ≤ 1`, `|x| ≤ k * j`). -/
theorem abs_polyP_hat_large (k : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ C > 0, ∀ {j t x : ℝ}, 1 ≤ j → 0 < t → t < 1 → j * t ^ 3 ≤ 1 → |x| ≤ (k : ℝ) * j →
      |polyP k η x t| ≤ C * (1 + j ^ 4 * t ^ 6) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := polyPCoeff_nonneg k
  let C : ℝ := 1 + 2 * polyPCoeff1 k * k + polyPCoeff2 k * k ^ 2 + polyPCoeff3 k * k +
    polyPCoeff4 k * k ^ 2 + 2 * polyPCoeff5 k * k ^ 3 + η * k ^ 4
  refine ⟨C, by dsimp [C]; positivity, fun {j t x} _ ht0 ht1 hjt3 hx ↦ ?_⟩
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  let U := 1 + j ^ 4 * t ^ 6
  have h1le : 1 ≤ U := le_add_of_nonneg_right (by positivity)
  have hj2t3 : j ^ 2 * t ^ 3 ≤ U := by
    rcases le_or_gt (j ^ 2 * t ^ 3) 1 with hle | hgt
    · dsimp [U]; linarith [show 0 ≤ j ^ 4 * t ^ 6 by positivity]
    · have hsq : j ^ 2 * t ^ 3 ≤ (j ^ 2 * t ^ 3) ^ 2 := by nlinarith
      have heq : (j ^ 2 * t ^ 3) ^ 2 = j ^ 4 * t ^ 6 := by ring
      dsimp [U]; linarith
  have hjt2 : j * t ^ 2 ≤ 1 + j ^ 2 * t ^ 3 := by
    rcases le_or_gt (j * t) 1 with hjt | hjt
    · have : j * t ^ 2 = (j * t) * t := by ring
      nlinarith [mul_le_mul_of_nonneg_left ht1.le (by positivity : 0 ≤ j * t),
        show 0 ≤ j ^ 2 * t ^ 3 by positivity]
    · have hmul : j * t ^ 2 ≤ (j * t) * (j * t ^ 2) := by
        calc j * t ^ 2 = 1 * (j * t ^ 2) := (one_mul _).symm
          _ ≤ (j * t) * (j * t ^ 2) := mul_le_mul_of_nonneg_right hjt.le (by positivity)
      linarith [show (j * t) * (j * t ^ 2) = j ^ 2 * t ^ 3 by ring]
  have h1 : |x| * t ^ 2 ≤ 2 * (k : ℝ) * U := by
    calc |x| * t ^ 2 ≤ ((k : ℝ) * j) * t ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      _ = (k : ℝ) * (j * t ^ 2) := by ring
      _ ≤ (k : ℝ) * (1 + U) := mul_le_mul_of_nonneg_left (by linarith) hk_nn
      _ ≤ (k : ℝ) * (2 * U) := mul_le_mul_of_nonneg_left (by linarith) hk_nn
      _ = 2 * (k : ℝ) * U := by ring
  have h2 : |x| ^ 2 * t ^ 3 ≤ (k : ℝ) ^ 2 * U := by
    calc |x| ^ 2 * t ^ 3 ≤ ((k : ℝ) * j) ^ 2 * t ^ 3 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (by positivity)
      _ = (k : ℝ) ^ 2 * (j ^ 2 * t ^ 3) := by ring
      _ ≤ (k : ℝ) ^ 2 * U := mul_le_mul_of_nonneg_left hj2t3 (sq_nonneg _)
  have h3 : |x| * t ^ 3 ≤ (k : ℝ) * U := by
    calc |x| * t ^ 3 ≤ ((k : ℝ) * j) * t ^ 3 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (k : ℝ) * (j * t ^ 3) := by ring
      _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hjt3 hk_nn
      _ ≤ (k : ℝ) * U := mul_le_mul_of_nonneg_left h1le hk_nn
  have h4 : |x| ^ 2 * t ^ 4 ≤ (k : ℝ) ^ 2 * U := by
    calc |x| ^ 2 * t ^ 4 = (|x| ^ 2 * t ^ 3) * t := by ring
      _ ≤ (|x| ^ 2 * t ^ 3) * 1 := mul_le_mul_of_nonneg_left ht1.le (by positivity)
      _ ≤ (k : ℝ) ^ 2 * U := by simpa using h2
  have h5 : |x| ^ 3 * t ^ 5 ≤ 2 * (k : ℝ) ^ 3 * U := by
    have hj3t5 : j ^ 3 * t ^ 5 ≤ 2 * U := by
      rcases le_or_gt (j * t ^ 2) 1 with hjt2' | hjt2'
      · have : j ^ 3 * t ^ 5 = (j * t ^ 2) * (j ^ 2 * t ^ 3) := by ring
        calc j ^ 3 * t ^ 5 ≤ 1 * (j ^ 2 * t ^ 3) := by
              rw [this]; exact mul_le_mul_of_nonneg_right hjt2' (by positivity)
          _ ≤ 2 * U := by linarith
      · have hle : j ^ 3 * t ^ 5 ≤ j ^ 4 * t ^ 7 := by
          calc j ^ 3 * t ^ 5 = 1 * (j ^ 3 * t ^ 5) := (one_mul _).symm
            _ ≤ (j * t ^ 2) * (j ^ 3 * t ^ 5) := mul_le_mul_of_nonneg_right hjt2'.le (by positivity)
            _ = j ^ 4 * t ^ 7 := by ring
        have ht76 : j ^ 4 * t ^ 7 ≤ j ^ 4 * t ^ 6 := by
          calc j ^ 4 * t ^ 7 = (j ^ 4 * t ^ 6) * t := by ring
            _ ≤ (j ^ 4 * t ^ 6) * 1 := mul_le_mul_of_nonneg_left ht1.le (by positivity)
            _ = j ^ 4 * t ^ 6 := mul_one _
        dsimp [U]; linarith [show 0 ≤ j ^ 4 * t ^ 6 by positivity]
    calc |x| ^ 3 * t ^ 5 ≤ ((k : ℝ) * j) ^ 3 * t ^ 5 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 3) (by positivity)
      _ = (k : ℝ) ^ 3 * (j ^ 3 * t ^ 5) := by ring
      _ ≤ (k : ℝ) ^ 3 * (2 * U) := mul_le_mul_of_nonneg_left hj3t5 (by positivity)
      _ = 2 * (k : ℝ) ^ 3 * U := by ring
  have h6 : |x| ^ 4 * t ^ 6 ≤ (k : ℝ) ^ 4 * U := by
    calc |x| ^ 4 * t ^ 6 ≤ ((k : ℝ) * j) ^ 4 * t ^ 6 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 4) (by positivity)
      _ = (k : ℝ) ^ 4 * (j ^ 4 * t ^ 6) := by ring
      _ ≤ (k : ℝ) ^ 4 * U :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hsp := abs_polyP_split k η x ht0.le
  rw [abs_of_nonneg hη] at hsp
  have hsum := sum6_le_sum6 hc1 hc2 hc3 hc4 hc5 hη h1 h2 h3 h4 h5 h6
  have heq : 1 * U + polyPCoeff1 k * (2 * (k : ℝ) * U) + polyPCoeff2 k * ((k : ℝ) ^ 2 * U) +
      polyPCoeff3 k * ((k : ℝ) * U) + polyPCoeff4 k * ((k : ℝ) ^ 2 * U) +
      polyPCoeff5 k * (2 * (k : ℝ) ^ 3 * U) + η * ((k : ℝ) ^ 4 * U) = C * U := by
    dsimp [C]; ring
  calc |polyP k η x t|
      ≤ 1 + polyPCoeff1 k * (|x| * t ^ 2) + polyPCoeff2 k * (|x| ^ 2 * t ^ 3) +
          polyPCoeff3 k * (|x| * t ^ 3) + polyPCoeff4 k * (|x| ^ 2 * t ^ 4) +
          polyPCoeff5 k * (|x| ^ 3 * t ^ 5) + η * (|x| ^ 4 * t ^ 6) := by
          linarith only [hsp]
    _ ≤ 1 * U + polyPCoeff1 k * (2 * (k : ℝ) * U) + polyPCoeff2 k * ((k : ℝ) ^ 2 * U) +
          polyPCoeff3 k * ((k : ℝ) * U) + polyPCoeff4 k * ((k : ℝ) ^ 2 * U) +
          polyPCoeff5 k * (2 * (k : ℝ) ^ 3 * U) + η * ((k : ℝ) ^ 4 * U) := by
          linarith only [h1le, hsum]
    _ = C * U := heq

private lemma abs_hsum3_le {δ δ₀ D : ℝ} (hδ : |δ| ≤ D) (hδ₀ : |δ₀| ≤ D) :
    |δ ^ 2 + δ * δ₀ + δ₀ ^ 2| ≤ 3 * D ^ 2 ∧
    |δ ^ 3 + δ ^ 2 * δ₀ + δ * δ₀ ^ 2 + δ₀ ^ 3| ≤ 4 * D ^ 3 ∧
    |δ ^ 4 + δ ^ 3 * δ₀ + δ ^ 2 * δ₀ ^ 2 + δ * δ₀ ^ 3 + δ₀ ^ 4| ≤ 5 * D ^ 4 := by
  have hD : 0 ≤ D := (abs_nonneg δ).trans hδ
  have d2a : |δ| ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hδ 2
  have d2b : |δ| * |δ₀| ≤ D ^ 2 :=
    (mul_le_mul hδ hδ₀ (abs_nonneg _) hD).trans_eq (sq D).symm
  have d2c : |δ₀| ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hδ₀ 2
  have ha2 : |δ ^ 2 + δ * δ₀ + δ₀ ^ 2| ≤ 3 * D ^ 2 := by
    refine (abs_add3_le _ _ _).trans ?_
    simp only [abs_mul, abs_pow]
    linarith only [d2a, d2b, d2c]
  have d3a : |δ| ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hδ 3
  have d3b : |δ| ^ 2 * |δ₀| ≤ D ^ 3 :=
    (mul_le_mul d2a hδ₀ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have d3c : |δ| * |δ₀| ^ 2 ≤ D ^ 3 :=
    (mul_le_mul hδ d2c (by positivity) hD).trans_eq (by ring)
  have d3d : |δ₀| ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hδ₀ 3
  have ha3 : |δ ^ 3 + δ ^ 2 * δ₀ + δ * δ₀ ^ 2 + δ₀ ^ 3| ≤ 4 * D ^ 3 := by
    refine (abs_add4_le _ _ _ _).trans ?_
    simp only [abs_mul, abs_pow]
    linarith only [d3a, d3b, d3c, d3d]
  have d4a : |δ| ^ 4 ≤ D ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hδ 4
  have d4b : |δ| ^ 3 * |δ₀| ≤ D ^ 4 :=
    (mul_le_mul d3a hδ₀ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have d4c : |δ| ^ 2 * |δ₀| ^ 2 ≤ D ^ 4 :=
    (mul_le_mul d2a d2c (by positivity) (by positivity)).trans_eq (by ring)
  have d4d : |δ| * |δ₀| ^ 3 ≤ D ^ 4 :=
    (mul_le_mul hδ d3d (by positivity) hD).trans_eq (by ring)
  have d4e : |δ₀| ^ 4 ≤ D ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hδ₀ 4
  have ha4 : |δ ^ 4 + δ ^ 3 * δ₀ + δ ^ 2 * δ₀ ^ 2 + δ * δ₀ ^ 3 + δ₀ ^ 4| ≤ 5 * D ^ 4 := by
    refine (abs_add5_le _ _ _ _ _).trans ?_
    simp only [abs_mul, abs_pow]
    linarith only [d4a, d4b, d4c, d4d, d4e]
  exact ⟨ha2, ha3, ha4⟩

/-- Factorized 5th-order cosine Taylor shift difference bound: whenever `|δ| ≤ D` and `|δ₀| ≤ D`
with `0 ≤ D`, `|airyTaylorCos5 z₀ δ - airyTaylorCos5 z₀ δ₀| ≤
|δ - δ₀| * (|z₀| * D + D ^ 2 / 2 + z₀ ^ 2 * D ^ 3 / 6 + |z₀| * D ^ 4 / 6)`. -/
theorem abs_airyTaylorCos5_sub_le {z₀ δ δ₀ D : ℝ} (hδ : |δ| ≤ D) (hδ₀ : |δ₀| ≤ D) :
    |airyTaylorCos5 z₀ δ - airyTaylorCos5 z₀ δ₀| ≤
      |δ - δ₀| * (|z₀| * D + D ^ 2 / 2 + z₀ ^ 2 * D ^ 3 / 6 + |z₀| * D ^ 4 / 6) := by
  have hsplit : airyTaylorCos5 z₀ δ - airyTaylorCos5 z₀ δ₀ =
      (δ - δ₀) *
        (z₀ / 2 * (δ + δ₀)
        + 1 / 6 * (δ ^ 2 + δ * δ₀ + δ₀ ^ 2)
        + z₀ ^ 2 / 24 * (δ ^ 3 + δ ^ 2 * δ₀ + δ * δ₀ ^ 2 + δ₀ ^ 3)
        + z₀ / 30 * (δ ^ 4 + δ ^ 3 * δ₀ + δ ^ 2 * δ₀ ^ 2 + δ * δ₀ ^ 3 + δ₀ ^ 4)) := by
    rw [airyTaylorCos5_def, airyTaylorCos5_def]; ring
  rw [hsplit, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have ha2 : |δ + δ₀| ≤ 2 * D := (abs_add_le _ _).trans (by linarith)
  obtain ⟨ha3, ha4, ha5⟩ := abs_hsum3_le hδ hδ₀
  have tri : |z₀ / 2 * (δ + δ₀) + 1 / 6 * (δ ^ 2 + δ * δ₀ + δ₀ ^ 2) +
      z₀ ^ 2 / 24 * (δ ^ 3 + δ ^ 2 * δ₀ + δ * δ₀ ^ 2 + δ₀ ^ 3) +
      z₀ / 30 * (δ ^ 4 + δ ^ 3 * δ₀ + δ ^ 2 * δ₀ ^ 2 + δ * δ₀ ^ 3 + δ₀ ^ 4)| ≤
      |z₀| / 2 * |δ + δ₀| + 1 / 6 * |δ ^ 2 + δ * δ₀ + δ₀ ^ 2| +
      z₀ ^ 2 / 24 * |δ ^ 3 + δ ^ 2 * δ₀ + δ * δ₀ ^ 2 + δ₀ ^ 3| +
      |z₀| / 30 * |δ ^ 4 + δ ^ 3 * δ₀ + δ ^ 2 * δ₀ ^ 2 + δ * δ₀ ^ 3 + δ₀ ^ 4| := by
    refine (abs_add4_le _ _ _ _).trans_eq ?_
    simp only [abs_mul, abs_div, abs_sq, show |(2 : ℝ)| = 2 by norm_num,
      show |(6 : ℝ)| = 6 by norm_num, show |(24 : ℝ)| = 24 by norm_num,
      show |(30 : ℝ)| = 30 by norm_num, abs_one]
  have m1 := mul_le_mul_of_nonneg_left ha2 (by positivity : 0 ≤ |z₀| / 2)
  have m2 := mul_le_mul_of_nonneg_left ha3 (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have m3 := mul_le_mul_of_nonneg_left ha4 (by positivity : 0 ≤ z₀ ^ 2 / 24)
  have m4 := mul_le_mul_of_nonneg_left ha5 (by positivity : 0 ≤ |z₀| / 30)
  linarith only [tri, m1, m2, m3, m4]

/-- Factorized 5th-order sine Taylor shift difference bound: whenever `|δ| ≤ D` and `|δ₀| ≤ D`
with `0 ≤ D`, `|airyTaylorSin5 z₀ δ - (airyTaylorSin5 z₀ δ₀ + (δlin - δ₀))| ≤
|δ - δlin| + |δ - δ₀| * (|z₀| * D ^ 2 / 2 + D ^ 3 / 3 + z₀ ^ 2 * D ^ 4 / 24)`. -/
theorem abs_airyTaylorSin5_sub_le {z₀ δ δ₀ δlin D : ℝ} (hδ : |δ| ≤ D) (hδ₀ : |δ₀| ≤ D) :
    |airyTaylorSin5 z₀ δ - (airyTaylorSin5 z₀ δ₀ + (δlin - δ₀))| ≤
      |δ - δlin| + |δ - δ₀| * (|z₀| * D ^ 2 / 2 + D ^ 3 / 3 + z₀ ^ 2 * D ^ 4 / 24) := by
  have hsplit : airyTaylorSin5 z₀ δ - (airyTaylorSin5 z₀ δ₀ + (δlin - δ₀)) =
      (δ - δlin) + (δ - δ₀) *
        (z₀ / 6 * (δ ^ 2 + δ * δ₀ + δ₀ ^ 2)
        + 1 / 12 * (δ ^ 3 + δ ^ 2 * δ₀ + δ * δ₀ ^ 2 + δ₀ ^ 3)
        + z₀ ^ 2 / 120 * (δ ^ 4 + δ ^ 3 * δ₀ + δ ^ 2 * δ₀ ^ 2 + δ * δ₀ ^ 3 + δ₀ ^ 4)) := by
    rw [airyTaylorSin5_def, airyTaylorSin5_def]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  obtain ⟨ha3, ha4, ha5⟩ := abs_hsum3_le hδ hδ₀
  have tri : |z₀ / 6 * (δ ^ 2 + δ * δ₀ + δ₀ ^ 2) +
      1 / 12 * (δ ^ 3 + δ ^ 2 * δ₀ + δ * δ₀ ^ 2 + δ₀ ^ 3) +
      z₀ ^ 2 / 120 * (δ ^ 4 + δ ^ 3 * δ₀ + δ ^ 2 * δ₀ ^ 2 + δ * δ₀ ^ 3 + δ₀ ^ 4)| ≤
      |z₀| / 6 * |δ ^ 2 + δ * δ₀ + δ₀ ^ 2| +
      1 / 12 * |δ ^ 3 + δ ^ 2 * δ₀ + δ * δ₀ ^ 2 + δ₀ ^ 3| +
      z₀ ^ 2 / 120 * |δ ^ 4 + δ ^ 3 * δ₀ + δ ^ 2 * δ₀ ^ 2 + δ * δ₀ ^ 3 + δ₀ ^ 4| := by
    refine (abs_add3_le _ _ _).trans_eq ?_
    simp only [abs_mul, abs_div, abs_sq, show |(6 : ℝ)| = 6 by norm_num,
      show |(12 : ℝ)| = 12 by norm_num, show |(120 : ℝ)| = 120 by norm_num, abs_one]
  have m1 := mul_le_mul_of_nonneg_left ha3 (by positivity : 0 ≤ |z₀| / 6)
  have m2 := mul_le_mul_of_nonneg_left ha4 (by norm_num : (0 : ℝ) ≤ 1 / 12)
  have m3 := mul_le_mul_of_nonneg_left ha5 (by positivity : 0 ≤ z₀ ^ 2 / 120)
  linarith only [tri, m1, m2, m3]

end Papers.arxiv_2404_08415

end
