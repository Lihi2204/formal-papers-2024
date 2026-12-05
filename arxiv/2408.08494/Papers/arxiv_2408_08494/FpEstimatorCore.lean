module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08494.LpCountSketch
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Primitives for Turnstile `F_p` Estimation (`p > 2`, `arXiv:2408.08494`, §4.1)

Provides the analytic and finite-probability building blocks for the linear turnstile
`(1 ± ε)`-`F_p` estimator (`p > 2`) used in Algorithm 1 (`main.tex:642–667`, Theorem 4.4):

## Main definitions

- `Papers.arxiv_2408_08494.rampPhi`: smooth `C¹` cubic Hermite ramp (`0` on `[-1, 1]`, `1` on
  `|t| ≥ 2`) with globally `6`-Lipschitz derivative `rampPhiDeriv`.
- `Papers.arxiv_2408_08494.rampConst`: positive scaling constant
  `∫ u in (0, 1], rampPhi (u ^ (-(1 / p)))`.
- `Papers.arxiv_2408_08494.gridPt`: finite uniform grid point `(j + 1) / M ∈ (0, 1]`.

## Main results

- `Papers.arxiv_2408_08494.abs_rampPhi_add_sub_le`: global second-order Taylor bound
  `|rampPhi (x + h) - rampPhi x - rampPhiDeriv x * h| ≤ 6 * h ^ 2`.
- `Papers.arxiv_2408_08494.gridAvg_rampPhi_bounds`: exact `1 / M` Riemann-sum sandwich for
  `𝔼_u[rampPhi (a / (τ * u ^ (1 / p)))]`.
- `Papers.arxiv_2408_08494.gridAvg_rpow_neg_two_div_le`: `𝔼_u[u ^ (-(2 / p))] ≤ p / (p - 2)`.
- `Papers.arxiv_2408_08494.single_row_linear_noise_sq_avg`: 4-wise-independent variance bound
  for linear combinations `∑ i, c i * (x̂_i - x_i)` of a single CountSketch row.
-/

open MeasureTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2408_08494

public section

/-! ### Smooth Cubic Hermite Ramp `rampPhi` and Global Taylor Bound -/

/-- Even `C¹` cubic Hermite ramp: `0` on `[-1, 1]`, `1` on `|t| ≥ 2`, and
`3 (|t| - 1)^2 - 2 (|t| - 1)^3` on `1 < |t| < 2`. -/
@[expose] noncomputable def rampPhi (t : ℝ) : ℝ :=
  if |t| ≤ 1 then 0
  else if 2 ≤ |t| then 1
  else 3 * (|t| - 1) ^ 2 - 2 * (|t| - 1) ^ 3

/-- Exact derivative of `rampPhi`. -/
@[expose] noncomputable def rampPhiDeriv (t : ℝ) : ℝ :=
  if |t| ≤ 1 ∨ 2 ≤ |t| then 0
  else (if 0 ≤ t then 1 else -1) * (6 * (|t| - 1) * (2 - |t|))

theorem rampPhi_even (t : ℝ) : rampPhi (-t) = rampPhi t := by
  simp [rampPhi]

theorem rampPhi_eq_zero_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : rampPhi t = 0 := by
  simp [rampPhi, ht]

theorem rampPhi_eq_one_of_two_le_abs {t : ℝ} (ht : 2 ≤ |t|) : rampPhi t = 1 := by
  have h1 : ¬ |t| ≤ 1 := by linarith
  simp [rampPhi, h1, ht]

theorem rampPhi_nonneg (t : ℝ) : 0 ≤ rampPhi t := by
  unfold rampPhi
  split_ifs with h1 h2
  · exact le_rfl
  · norm_num
  · push Not at h1 h2
    have hs0 : 0 ≤ |t| - 1 := by linarith
    have hs1 : |t| - 1 ≤ 1 := by linarith
    have : 3 * (|t| - 1) ^ 2 - 2 * (|t| - 1) ^ 3 = (|t| - 1) ^ 2 * (3 - 2 * (|t| - 1)) := by ring
    rw [this]
    exact mul_nonneg (sq_nonneg _) (by linarith)

theorem rampPhi_le_one (t : ℝ) : rampPhi t ≤ 1 := by
  unfold rampPhi
  split_ifs with h1 h2
  · norm_num
  · exact le_rfl
  · push Not at h1 h2
    have hs0 : 0 ≤ |t| - 1 := by linarith
    have hs1 : |t| - 1 ≤ 1 := by linarith
    have : 1 - (3 * (|t| - 1) ^ 2 - 2 * (|t| - 1) ^ 3) =
        (2 - |t|) ^ 2 * (2 * (|t| - 1) + 1) := by ring
    nlinarith [sq_nonneg (2 - |t|)]

theorem rampPhi_mono_abs {s t : ℝ} (h : |s| ≤ |t|) : rampPhi s ≤ rampPhi t := by
  unfold rampPhi
  by_cases hs1 : |s| ≤ 1
  · simp only [hs1, ↓reduceIte]
    by_cases ht1 : |t| ≤ 1
    · simp only [ht1, ↓reduceIte, le_rfl]
    · by_cases ht2 : 2 ≤ |t|
      · simp only [ht1, ht2, ↓reduceIte]; norm_num
      · simp only [ht1, ht2, ↓reduceIte]
        push Not at ht1 ht2
        have : 3 * (|t| - 1) ^ 2 - 2 * (|t| - 1) ^ 3 = (|t| - 1) ^ 2 * (3 - 2 * (|t| - 1)) := by
          ring
        rw [this]; exact mul_nonneg (sq_nonneg _) (by linarith)
  · by_cases hs2 : 2 ≤ |s|
    · have ht1 : ¬ (|t| ≤ 1) := by linarith
      have ht2 : 2 ≤ |t| := by linarith
      simp only [hs1, hs2, ht1, ht2, ↓reduceIte, le_rfl]
    · have ht1 : ¬ (|t| ≤ 1) := by linarith
      by_cases ht2 : 2 ≤ |t|
      · simp only [hs1, hs2, ht1, ht2, ↓reduceIte]
        push Not at hs1 hs2
        have : 1 - (3 * (|s| - 1) ^ 2 - 2 * (|s| - 1) ^ 3) =
            (2 - |s|) ^ 2 * (2 * (|s| - 1) + 1) := by ring
        nlinarith [sq_nonneg (2 - |s|)]
      · simp only [hs1, hs2, ht1, ht2, ↓reduceIte]
        push Not at hs1 hs2 ht1 ht2
        let u := |s| - 1
        let v := |t| - 1
        have hu0 : 0 ≤ u := by linarith
        have hv1 : v ≤ 1 := by linarith
        have huv : u ≤ v := by linarith
        have hdiff : (3 * v ^ 2 - 2 * v ^ 3) - (3 * u ^ 2 - 2 * u ^ 3) =
            (v - u) * (3 * (v + u) - 2 * (v ^ 2 + v * u + u ^ 2)) := by ring
        have hfac : 0 ≤ 3 * (v + u) - 2 * (v ^ 2 + v * u + u ^ 2) := by
          have h1 : v ^ 2 ≤ v := by nlinarith
          have h2 : u ^ 2 ≤ u := by nlinarith
          have h3 : 2 * (v * u) ≤ v + u := by nlinarith
          linarith
        have hge : 0 ≤ (3 * v ^ 2 - 2 * v ^ 3) - (3 * u ^ 2 - 2 * u ^ 3) := by
          rw [hdiff]; exact mul_nonneg (by linarith) hfac
        dsimp [u, v] at hge
        linarith

theorem rampPhiDeriv_eq_zero_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : rampPhiDeriv t = 0 := by
  simp [rampPhiDeriv, ht]

theorem rampPhiDeriv_eq_zero_of_two_le_abs {t : ℝ} (ht : 2 ≤ |t|) : rampPhiDeriv t = 0 := by
  simp [rampPhiDeriv, ht]

theorem abs_rampPhiDeriv_le (t : ℝ) : |rampPhiDeriv t| ≤ 3 / 2 := by
  unfold rampPhiDeriv
  split_ifs with h h0
  · norm_num
  · push Not at h
    rw [one_mul, abs_of_nonneg (by nlinarith)]
    nlinarith [sq_nonneg (|t| - 3 / 2)]
  · push Not at h
    rw [neg_one_mul, abs_neg, abs_of_nonneg (by nlinarith)]
    nlinarith [sq_nonneg (|t| - 3 / 2)]

private lemma rampPhiDeriv_nonneg_eq (t : ℝ) (ht : 0 ≤ t) :
    rampPhiDeriv t = 6 * (max 1 (min 2 t) - 1) * (2 - max 1 (min 2 t)) := by
  have habs : |t| = t := abs_of_nonneg ht
  unfold rampPhiDeriv
  rw [habs]
  by_cases h1 : t ≤ 1
  · have hmin : min 2 t = t := min_eq_right (by linarith)
    have hmax : max 1 (min 2 t) = 1 := by rw [hmin]; exact max_eq_left h1
    rw [hmax]; simp [h1]
  · push Not at h1
    by_cases h2 : 2 ≤ t
    · have hmin : min 2 t = 2 := min_eq_left h2
      have hmax : max 1 (min 2 t) = 2 := by rw [hmin]; norm_num
      rw [hmax]; simp [h2]
    · push Not at h2
      have hmin : min 2 t = t := min_eq_right h2.le
      have hmax : max 1 (min 2 t) = t := by rw [hmin]; exact max_eq_right h1.le
      have hnot : ¬ (t ≤ 1 ∨ 2 ≤ t) := by push Not; exact ⟨h1, h2⟩
      simp [hnot, ht, hmax]

private lemma rampPhiDeriv_odd (t : ℝ) : rampPhiDeriv (-t) = -rampPhiDeriv t := by
  unfold rampPhiDeriv
  rw [abs_neg]
  by_cases h : |t| ≤ 1 ∨ 2 ≤ |t|
  · simp [h]
  · simp only [h, ↓reduceIte]
    have ht0 : t ≠ 0 := by
      intro h0; subst h0; exact h (Or.inl (by norm_num))
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · have h1 : ¬ (0 ≤ t) := not_le.mpr hlt
      have h2 : 0 ≤ -t := by linarith
      simp [h1, h2]
    · have h1 : 0 ≤ t := hgt.le
      have h2 : ¬ (0 ≤ -t) := by linarith
      simp [h1, h2]

private lemma abs_rampPhiDeriv_sub_le (x y : ℝ) :
    |rampPhiDeriv y - rampPhiDeriv x| ≤ 6 * |y - x| := by
  have hnonneg : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |rampPhiDeriv b - rampPhiDeriv a| ≤ 6 * |b - a| := by
    intro a b ha hb
    rw [rampPhiDeriv_nonneg_eq a ha, rampPhiDeriv_nonneg_eq b hb]
    let ca := max 1 (min 2 a)
    let cb := max 1 (min 2 b)
    have hca1 : 1 ≤ ca := le_max_left _ _
    have hca2 : ca ≤ 2 := max_le (by norm_num) (min_le_left _ _)
    have hcb1 : 1 ≤ cb := le_max_left _ _
    have hcb2 : cb ≤ 2 := max_le (by norm_num) (min_le_left _ _)
    have hclamp : |cb - ca| ≤ |b - a| := by
      rw [abs_le]
      have hba : -|b - a| ≤ b - a ∧ b - a ≤ |b - a| := abs_le.mp le_rfl
      constructor
      · have h1 : ca ≤ cb + |b - a| := by
          dsimp [ca, cb]
          refine max_le (by linarith [abs_nonneg (b - a), le_max_left (1 : ℝ) (min 2 b)]) ?_
          have hmin : min 2 a ≤ min 2 b + |b - a| := by
            have h2a : min 2 a ≤ 2 := min_le_left _ _
            have ha' : min 2 a ≤ a := min_le_right _ _
            rcases le_total 2 b with h2b | h2b
            · rw [min_eq_left h2b]; linarith [abs_nonneg (b - a)]
            · rw [min_eq_right h2b]; linarith [hba.1]
          linarith [le_max_right (1 : ℝ) (min 2 b)]
        linarith
      · have h2 : cb ≤ ca + |b - a| := by
          dsimp [ca, cb]
          refine max_le (by linarith [abs_nonneg (b - a), le_max_left (1 : ℝ) (min 2 a)]) ?_
          have hmin : min 2 b ≤ min 2 a + |b - a| := by
            have h2b : min 2 b ≤ 2 := min_le_left _ _
            have hb' : min 2 b ≤ b := min_le_right _ _
            rcases le_total 2 a with h2a | h2a
            · rw [min_eq_left h2a]; linarith [abs_nonneg (b - a)]
            · rw [min_eq_right h2a]; linarith [hba.2]
          linarith [le_max_right (1 : ℝ) (min 2 a)]
        linarith
    have hfact : 6 * (cb - 1) * (2 - cb) - 6 * (ca - 1) * (2 - ca) =
        6 * (cb - ca) * (3 - ca - cb) := by ring
    rw [hfact, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have h3 : |3 - ca - cb| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc 6 * |cb - ca| * |3 - ca - cb|
        ≤ 6 * |cb - ca| * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 6 * |cb - ca| := mul_one _
      _ ≤ 6 * |b - a| := mul_le_mul_of_nonneg_left hclamp (by norm_num)
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · exact hnonneg x y hx hy
  · have hnx : 0 ≤ -y := by linarith
    have h0 : rampPhiDeriv 0 = 0 := rampPhiDeriv_eq_zero_of_abs_le_one (by norm_num)
    have h1 := hnonneg 0 x le_rfl hx
    have h2 := hnonneg 0 (-y) le_rfl hnx
    rw [h0, sub_zero, sub_zero] at h1 h2
    rw [rampPhiDeriv_odd, abs_neg] at h2
    have htri : |rampPhiDeriv y - rampPhiDeriv x| ≤ |rampPhiDeriv y| + |rampPhiDeriv x| :=
      abs_sub _ _
    have hxy : |y - x| = x + (-y) := by
      rw [abs_of_nonpos (by linarith)]; ring
    rw [abs_of_nonneg hx] at h1
    rw [abs_of_nonneg hnx] at h2
    rw [hxy]
    linarith
  · have hnx : 0 ≤ -x := by linarith
    have h0 : rampPhiDeriv 0 = 0 := rampPhiDeriv_eq_zero_of_abs_le_one (by norm_num)
    have h1 := hnonneg 0 (-x) le_rfl hnx
    have h2 := hnonneg 0 y le_rfl hy
    rw [h0, sub_zero, sub_zero] at h1 h2
    rw [rampPhiDeriv_odd, abs_neg] at h1
    have htri : |rampPhiDeriv y - rampPhiDeriv x| ≤ |rampPhiDeriv y| + |rampPhiDeriv x| :=
      abs_sub _ _
    have hxy : |y - x| = y + (-x) := by
      rw [abs_of_nonneg (by linarith)]; ring
    rw [abs_of_nonneg hnx] at h1
    rw [abs_of_nonneg hy] at h2
    rw [hxy]
    linarith
  · have hnx : 0 ≤ -x := by linarith
    have hny : 0 ≤ -y := by linarith
    have h := hnonneg (-x) (-y) hnx hny
    rw [rampPhiDeriv_odd, rampPhiDeriv_odd] at h
    have hL : |-rampPhiDeriv y - -rampPhiDeriv x| = |rampPhiDeriv y - rampPhiDeriv x| := by
      rw [show -rampPhiDeriv y - -rampPhiDeriv x = -(rampPhiDeriv y - rampPhiDeriv x) by ring,
        abs_neg]
    have hR : |-y - -x| = |y - x| := by
      rw [show -y - -x = -(y - x) by ring, abs_neg]
    rwa [hL, hR] at h

private lemma hasDerivAt_rampPhi (t : ℝ) : HasDerivAt rampPhi (rampPhiDeriv t) t := by
  -- Helper for positive `t` first; negative `t` follows by evenness.
  have hpos : ∀ s : ℝ, 0 ≤ s → HasDerivAt rampPhi (rampPhiDeriv s) s := by
    intro s hs
    by_cases h1 : s < 1
    · have h0 : rampPhiDeriv s = 0 :=
      rampPhiDeriv_eq_zero_of_abs_le_one (by rw [abs_of_nonneg hs]; linarith)
      rw [h0]
      have hev : rampPhi =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (show -1 < s by linarith) h1] with u hu
        exact rampPhi_eq_zero_of_abs_le_one (abs_le.mpr ⟨hu.1.le, hu.2.le⟩)
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    push Not at h1
    by_cases h2 : 2 < s
    · have h0 : rampPhiDeriv s = 0 :=
      rampPhiDeriv_eq_zero_of_two_le_abs (by rw [abs_of_nonneg hs]; linarith)
      rw [h0]
      have hev : rampPhi =ᶠ[nhds s] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h2] with u hu
        refine rampPhi_eq_one_of_two_le_abs ?_
        rw [abs_of_pos (by linarith [hu.out])]
        exact hu.out.le
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev
    push Not at h2
    by_cases heq1 : s = 1
    · subst heq1
      rw [rampPhiDeriv_eq_zero_of_abs_le_one (by norm_num)]
      rw [hasDerivAt_iff_isLittleO]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (show 0 < min (1 / 2) (c / 3) by positivity)]
        with u hu
      rw [Metric.mem_ball, Real.dist_eq] at hu
      have hu_lt1 : |u - 1| < 1 / 2 := hu.trans_le (min_le_left _ _)
      have hu_ltc : |u - 1| < c / 3 := hu.trans_le (min_le_right _ _)
      have hu_pos : 0 < u := by linarith [(abs_le.mp hu_lt1.le).1]
      have h10 : rampPhi 1 = 0 := rampPhi_eq_zero_of_abs_le_one (by norm_num)
      rw [h10, sub_zero, smul_eq_mul, mul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hle : u ≤ 1
      · rw [rampPhi_eq_zero_of_abs_le_one (by rw [abs_of_pos hu_pos]; exact hle), abs_zero]
        positivity
      · push Not at hle
        have hu2 : u < 2 := by linarith [(abs_le.mp hu_lt1.le).2]
        have heq : rampPhi u = 3 * (u - 1) ^ 2 - 2 * (u - 1) ^ 3 := by
          unfold rampPhi
          rw [abs_of_pos hu_pos]
          simp [not_le.mpr hle, not_le.mpr hu2]
        rw [heq, abs_of_nonneg (by
          have : 3 * (u - 1) ^ 2 - 2 * (u - 1) ^ 3 = (u - 1) ^ 2 * (3 - 2 * (u - 1)) := by ring
          rw [this]; exact mul_nonneg (sq_nonneg _) (by linarith))]
        have hbd : 3 * (u - 1) ^ 2 - 2 * (u - 1) ^ 3 ≤ 3 * (u - 1) ^ 2 := by nlinarith
        have hcu : 3 * (u - 1) ^ 2 ≤ c * |u - 1| := by
          rw [← sq_abs, sq]
          have : 3 * |u - 1| ≤ c := by linarith
          nlinarith [abs_nonneg (u - 1)]
        linarith
    by_cases heq2 : s = 2
    · subst heq2
      rw [rampPhiDeriv_eq_zero_of_two_le_abs (by norm_num)]
      rw [hasDerivAt_iff_isLittleO]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (2 : ℝ) (show 0 < min (1 / 2) (c / 3) by positivity)]
        with u hu
      rw [Metric.mem_ball, Real.dist_eq] at hu
      have hu_lt1 : |u - 2| < 1 / 2 := hu.trans_le (min_le_left _ _)
      have hu_ltc : |u - 2| < c / 3 := hu.trans_le (min_le_right _ _)
      have hu_gt1 : 1 < u := by linarith [(abs_le.mp hu_lt1.le).1]
      have h21 : rampPhi 2 = 1 := rampPhi_eq_one_of_two_le_abs (by norm_num)
      rw [h21, smul_eq_mul, mul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hge : 2 ≤ u
      · rw [rampPhi_eq_one_of_two_le_abs (by rw [abs_of_pos (by linarith)]; exact hge), sub_self,
          abs_zero]
        positivity
      · push Not at hge
        have heq : rampPhi u - 1 = -(2 - u) ^ 2 * (2 * (u - 1) + 1) := by
          unfold rampPhi
          rw [abs_of_pos (by linarith)]
          simp [not_le.mpr hu_gt1, not_le.mpr hge]
          ring
        rw [heq, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (by linarith)]
        have hbd : (2 - u) ^ 2 * (2 * (u - 1) + 1) ≤ 3 * (u - 2) ^ 2 := by
          have : (2 - u) ^ 2 = (u - 2) ^ 2 := by ring
          rw [this]; nlinarith [sq_nonneg (u - 2)]
        have hcu : 3 * (u - 2) ^ 2 ≤ c * |u - 2| := by
          rw [← sq_abs, sq]
          have : 3 * |u - 2| ≤ c := by linarith
          nlinarith [abs_nonneg (u - 2)]
        linarith
    -- Interior `1 < s < 2`.
    have hs1 : 1 < s := lt_of_le_of_ne h1 (Ne.symm heq1)
    have hs2 : s < 2 := lt_of_le_of_ne h2 heq2
    have hev : rampPhi =ᶠ[nhds s] fun u : ℝ ↦ 3 * (u - 1) ^ 2 - 2 * (u - 1) ^ 3 := by
      filter_upwards [Ioo_mem_nhds hs1 hs2] with u hu
      unfold rampPhi
      rw [abs_of_pos (by linarith [hu.1])]
      simp [not_le.mpr hu.1, not_le.mpr hu.2]
    have hd_poly : HasDerivAt (fun u : ℝ ↦ 3 * (u - 1) ^ 2 - 2 * (u - 1) ^ 3)
        (6 * (s - 1) * (2 - s)) s := by
      have h1' : HasDerivAt (fun u : ℝ ↦ u - 1) 1 s := (hasDerivAt_id s).sub_const 1
      have h2' := (h1'.pow 2).const_mul 3
      have h3' := (h1'.pow 3).const_mul 2
      convert h2'.sub h3' using 1; ring
    have hd_eq : rampPhiDeriv s = 6 * (s - 1) * (2 - s) := by
      unfold rampPhiDeriv
      rw [abs_of_nonneg hs]
      have hnot : ¬ (s ≤ 1 ∨ 2 ≤ s) := by push Not; exact ⟨hs1, hs2⟩
      simp [hnot, hs]
    rw [hd_eq]
    exact hd_poly.congr_of_eventuallyEq hev
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · have hneg := hpos (-t) (by linarith)
    have hcomp : HasDerivAt (fun u ↦ rampPhi (-u)) (rampPhiDeriv (-t) * -1) t :=
      hneg.comp t (hasDerivAt_neg t)
    have hfn : (fun u ↦ rampPhi (-u)) = rampPhi := funext rampPhi_even
    rw [hfn, rampPhiDeriv_odd] at hcomp
    simpa using hcomp

/-- Global second-order Taylor bound for `rampPhi`:
`|rampPhi (x + h) - rampPhi x - rampPhiDeriv x * h| ≤ 6 * h ^ 2` for all `x, h : ℝ`. -/
theorem abs_rampPhi_add_sub_le (x h : ℝ) :
    |rampPhi (x + h) - rampPhi x - rampPhiDeriv x * h| ≤ 6 * h ^ 2 := by
  by_cases hh : h = 0
  · subst hh; simp
  let g : ℝ → ℝ := fun s ↦ rampPhi (x + s) - rampPhi x - rampPhiDeriv x * s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (rampPhiDeriv (x + s) - rampPhiDeriv x) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ x + u) 1 s := (hasDerivAt_id s).const_add x
    have h2 : HasDerivAt (fun u : ℝ ↦ rampPhi (x + u)) (rampPhiDeriv (x + s) * 1) s :=
      (hasDerivAt_rampPhi (x + s)).comp s h1
    rw [mul_one] at h2
    have h3 : HasDerivAt (fun u : ℝ ↦ rampPhiDeriv x * u) (rampPhiDeriv x * 1) s :=
      (hasDerivAt_id s).const_mul (rampPhiDeriv x)
    rw [mul_one] at h3
    exact (h2.sub_const (rampPhi x)).sub h3
  have hg0 : g 0 = 0 := by simp [g]
  rcases lt_or_gt_of_ne hh with hlt | hgt
  · have hcont : ContinuousOn g (Set.Icc h 0) :=
    fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun s ↦ rampPhiDeriv (x + s) - rampPhiDeriv x) hlt hcont fun s _ ↦ hg_deriv s
    rw [hg0, zero_sub, zero_sub] at hslope
    have hgh : g h = (rampPhiDeriv (x + c) - rampPhiDeriv x) * h := by
      have := (eq_div_iff (neg_ne_zero.mpr hh)).mp hslope
      linarith
    change |g h| ≤ 6 * h ^ 2
    rw [hgh, abs_mul]
    have hlip := abs_rampPhiDeriv_sub_le x (x + c)
    rw [add_sub_cancel_left] at hlip
    have hc_le : |c| ≤ |h| := by
      rw [abs_of_neg hc.2, abs_of_neg hlt]; linarith [hc.1]
    calc |rampPhiDeriv (x + c) - rampPhiDeriv x| * |h|
        ≤ (6 * |c|) * |h| := mul_le_mul_of_nonneg_right hlip (abs_nonneg h)
      _ ≤ (6 * |h|) * |h| := by gcongr
      _ = 6 * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  · have hcont : ContinuousOn g (Set.Icc 0 h) :=
    fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun s ↦ rampPhiDeriv (x + s) - rampPhiDeriv x) hgt hcont fun s _ ↦ hg_deriv s
    rw [hg0, sub_zero, sub_zero] at hslope
    have hgh : g h = (rampPhiDeriv (x + c) - rampPhiDeriv x) * h :=
      ((eq_div_iff hh).mp hslope).symm
    change |g h| ≤ 6 * h ^ 2
    rw [hgh, abs_mul]
    have hlip := abs_rampPhiDeriv_sub_le x (x + c)
    rw [add_sub_cancel_left] at hlip
    have hc_le : |c| ≤ |h| := by
      rw [abs_of_pos hc.1, abs_of_pos hgt]; linarith [hc.2]
    calc |rampPhiDeriv (x + c) - rampPhiDeriv x| * |h|
        ≤ (6 * |c|) * |h| := mul_le_mul_of_nonneg_right hlip (abs_nonneg h)
      _ ≤ (6 * |h|) * |h| := by gcongr
      _ = 6 * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-! ### Scaling Constant `rampConst` and Uniform-Grid Riemann Sums -/

/-- Exact positive scaling constant `c_p = ∫_{0}^{1} rampPhi(u^{-1/p}) du`. -/
@[expose] noncomputable def rampConst (p : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, rampPhi (u ^ (-(1 / p)))

/-- Right-endpoint grid point `(j + 1) / M ∈ (0, 1]` on a uniform grid of size `M`. -/
@[expose] noncomputable def gridPt (M : ℕ) (j : Fin M) : ℝ :=
  ((j : ℕ) + 1 : ℝ) / (M : ℝ)

/-- Ratio formula for `gridPt`. -/
theorem gridPt_eq (M : ℕ) (j : Fin M) : gridPt M j = ((j : ℕ) + 1 : ℝ) / (M : ℝ) := rfl

theorem gridPt_pos {M : ℕ} (hM : 1 ≤ M) (j : Fin M) : 0 < gridPt M j := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  dsimp [gridPt]; positivity

theorem gridPt_le_one {M : ℕ} (hM : 1 ≤ M) (j : Fin M) : gridPt M j ≤ 1 := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  dsimp [gridPt]
  rw [div_le_one hM0]
  have : (j : ℕ) + 1 ≤ M := j.isLt
  exact_mod_cast this

/-- Antitone right-endpoint Riemann-sum sandwich on `[0, 1]` for any function `f : ℝ → ℝ`
that is antitone on `(0, 1]` and takes values in `[0, 1]`. -/
theorem gridAvg_antitone_bounds {M : ℕ} (hM : 1 ≤ M) {f : ℝ → ℝ}
    (hf0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ f u)
    (hf1 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, f u ≤ 1)
    (hanti : ∀ ⦃u v : ℝ⦄, 0 < u → u ≤ v → v ≤ 1 → f v ≤ f u)
    (hint : IntervalIntegrable f volume 0 1) :
    (∫ u in (0 : ℝ)..1, f u) - (M : ℝ)⁻¹ ≤ (M : ℝ)⁻¹ * ∑ j : Fin M, f (gridPt M j) ∧
      (M : ℝ)⁻¹ * ∑ j : Fin M, f (gridPt M j) ≤ ∫ u in (0 : ℝ)..1, f u := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let pt : ℕ → ℝ := fun k ↦ (k : ℝ) / (M : ℝ)
  have hsub_int : ∀ k < M, IntervalIntegrable f volume (pt k) (pt (k + 1)) := fun k hk ↦ by
    refine hint.mono_set (Set.uIcc_subset_uIcc ?_ ?_)
    · rw [Set.uIcc_of_le zero_le_one]
      exact ⟨by dsimp [pt]; positivity, by dsimp [pt]; rw [div_le_one hM0]; exact_mod_cast hk.le⟩
    · rw [Set.uIcc_of_le zero_le_one]
      exact ⟨by dsimp [pt]; positivity, by dsimp [pt]; rw [div_le_one hM0]; exact_mod_cast hk⟩
  have hsplit : ∫ u in (0 : ℝ)..1, f u = ∑ k ∈ Finset.range M, ∫ u in pt k..pt (k + 1), f u := by
    have h0 : pt 0 = 0 := by simp [pt]
    have h1 : pt M = 1 := by simp [pt, hM0.ne']
    rw [← h0, ← h1]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ hsub_int k hk).symm
  have hcell_ub : ∀ k (hk : k < M), (M : ℝ)⁻¹ * f (pt (k + 1)) ≤ ∫ u in pt k..pt (k + 1), f u := by
    intro k hk
    have hle : pt k ≤ pt (k + 1) := by
      dsimp [pt]; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hM0.le
    have hconst : (M : ℝ)⁻¹ * f (pt (k + 1)) = ∫ _u in pt k..pt (k + 1), f (pt (k + 1)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      congr 1; dsimp [pt]; push_cast; field_simp [hM0.ne']; ring
    rw [hconst, intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hsub_int k hk))
      measurableSet_Ioc fun u hu ↦ ?_
    have hu_pos : 0 < u := lt_of_le_of_lt (by dsimp [pt]; positivity) hu.1
    have hp1 : pt (k + 1) ≤ 1 := by dsimp [pt]; rw [div_le_one hM0]; exact_mod_cast hk
    exact hanti hu_pos hu.2 hp1
  have hcell_lb : ∀ k (hk : k < M),
      ∫ u in pt k..pt (k + 1), f u ≤
        (M : ℝ)⁻¹ * (if k = 0 then 1 else f (pt k)) := by
    intro k hk
    have hle : pt k ≤ pt (k + 1) := by
      dsimp [pt]; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hM0.le
    have hconst : (M : ℝ)⁻¹ * (if k = 0 then 1 else f (pt k)) =
        ∫ _u in pt k..pt (k + 1), (if k = 0 then 1 else f (pt k)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      congr 1; dsimp [pt]; push_cast; field_simp [hM0.ne']; ring
    rw [hconst, intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hsub_int k hk))
      (integrableOn_const (by simp)) measurableSet_Ioc fun u hu ↦ ?_
    have hu_pos : 0 < u := lt_of_le_of_lt (by dsimp [pt]; positivity) hu.1
    have hu1 : u ≤ 1 := hu.2.trans (by dsimp [pt]; rw [div_le_one hM0]; exact_mod_cast hk)
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte]; exact hf1 u ⟨hu_pos, hu1⟩
    · simp only [hk0, ↓reduceIte]
      have hpk_pos : 0 < pt k := by
        dsimp [pt]; exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) hM0
      exact hanti hpk_pos hu.1.le hu1
  have hsum_fin : ∑ j : Fin M, f (gridPt M j) = ∑ k ∈ Finset.range M, f (pt (k + 1)) := by
    have hpt_eq : ∀ j : Fin M, f (gridPt M j) = f (pt ((j : ℕ) + 1)) := fun j ↦ by
      simp [gridPt, pt]
    simp_rw [hpt_eq]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ f (pt (k + 1))) M
  constructor
  · have hshift : ∑ k ∈ Finset.range M, (if k = 0 then (1 : ℝ) else f (pt k)) ≤
        1 + ∑ k ∈ Finset.range M, f (pt (k + 1)) := by
      cases M with
      | zero => omega
      | succ m =>
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [Finset.sum_range_succ, add_comm (1 : ℝ)]
        have hlast : 0 ≤ f (pt (m + 1)) := hf0 _ ⟨by dsimp [pt]; positivity,
          by dsimp [pt]; rw [div_le_one hM0]⟩
        linarith
    have hInt_le : ∫ u in (0 : ℝ)..1, f u ≤
        (M : ℝ)⁻¹ * (1 + ∑ k ∈ Finset.range M, f (pt (k + 1))) := by
      rw [hsplit]
      calc ∑ k ∈ Finset.range M, ∫ u in pt k..pt (k + 1), f u
          ≤ ∑ k ∈ Finset.range M, (M : ℝ)⁻¹ * (if k = 0 then 1 else f (pt k)) :=
            Finset.sum_le_sum fun k hk ↦ hcell_lb k (Finset.mem_range.mp hk)
        _ = (M : ℝ)⁻¹ * ∑ k ∈ Finset.range M, (if k = 0 then 1 else f (pt k)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (M : ℝ)⁻¹ * (1 + ∑ k ∈ Finset.range M, f (pt (k + 1))) :=
            mul_le_mul_of_nonneg_left hshift (by positivity)
    rw [hsum_fin]; linarith
  · rw [hsplit, hsum_fin, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ hcell_ub k (Finset.mem_range.mp hk)

private lemma continuousOn_rampPhi_rpow {p a τ : ℝ} (_hp : 0 < p) (hτ : 0 < τ) :
    ContinuousOn (fun u : ℝ ↦ rampPhi (a / (τ * u ^ (1 / p)))) (Set.Ioc 0 1) := by
  have hphi_cont : Continuous rampPhi := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_rampPhi t).continuousAt
  refine hphi_cont.comp_continuousOn ?_
  intro u hu
  have h1 : ContinuousAt (fun v : ℝ ↦ v ^ (1 / p)) u :=
    Real.continuousAt_rpow_const u (1 / p) (Or.inl hu.1.ne')
  have h2 : ContinuousAt (fun v : ℝ ↦ τ * v ^ (1 / p)) u := continuousAt_const.mul h1
  have hne : τ * u ^ (1 / p) ≠ 0 := (mul_pos hτ (Real.rpow_pos_of_pos hu.1 _)).ne'
  exact (continuousAt_const.div h2 hne).continuousWithinAt

theorem intervalIntegrable_rampPhi_div_rpow {p a τ : ℝ} (hp : 0 < p) (hτ : 0 < τ) :
    IntervalIntegrable (fun u : ℝ ↦ rampPhi (a / (τ * u ^ (1 / p)))) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ 1 ?_
  · exact (continuousOn_rampPhi_rpow hp hτ).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
    rw [Real.norm_eq_abs, abs_of_nonneg (rampPhi_nonneg _)]
    exact rampPhi_le_one _

/-- Lower and upper bounds `2^{-p} ≤ rampConst p ≤ 1` for `p > 2`. -/
theorem rampConst_bounds {p : ℝ} (hp : 2 < p) :
    (2 : ℝ) ^ (-p) ≤ rampConst p ∧ rampConst p ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have hint : IntervalIntegrable (fun u : ℝ ↦ rampPhi (u ^ (-(1 / p)))) volume 0 1 := by
    have h0 := intervalIntegrable_rampPhi_div_rpow (a := 1) hp0 zero_lt_one
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h0 ⊢
    refine h0.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
    dsimp only; congr 1
    rw [one_mul, one_div, Real.rpow_neg hu.1.le]
  constructor
  · let δp : ℝ := (2 : ℝ) ^ (-p)
    have hδp_pos : 0 < δp := Real.rpow_pos_of_pos (by norm_num) _
    have hδp_le1 : δp ≤ 1 := by
      dsimp [δp]; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ rampPhi (u ^ (-(1 / p)))) volume 0 δp :=
      hint.mono_set (Set.uIcc_subset_uIcc (by simp)
        (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hδp_pos.le, hδp_le1⟩))
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ rampPhi (u ^ (-(1 / p)))) volume δp 1 :=
      hint.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hδp_pos.le, hδp_le1⟩)
        (by simp))
    unfold rampConst
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hpart2 : 0 ≤ ∫ u in δp..1, rampPhi (u ^ (-(1 / p))) :=
      intervalIntegral.integral_nonneg hδp_le1 fun u _ ↦ rampPhi_nonneg _
    have hpart1 : δp ≤ ∫ u in (0 : ℝ)..δp, rampPhi (u ^ (-(1 / p))) := by
      have h1 : δp = ∫ _u in (0 : ℝ)..δp, (1 : ℝ) := by simp
      conv_lhs => rw [h1]
      rw [intervalIntegral.integral_of_le hδp_pos.le, intervalIntegral.integral_of_le hδp_pos.le]
      refine setIntegral_mono_on (integrableOn_const (by simp))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδp_pos.le).mp hint1)
        measurableSet_Ioc fun u hu ↦ ?_
      have hge2 : 2 ≤ |u ^ (-(1 / p))| := by
        rw [abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
        have hpow : (δp : ℝ) ^ (-(1 / p)) ≤ u ^ (-(1 / p)) :=
          Real.rpow_le_rpow_of_nonpos hu.1 hu.2 (neg_nonpos.mpr (by positivity))
        have hδ2 : δp ^ (-(1 / p)) = 2 := by
          dsimp [δp]
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have : (-p) * (-(1 / p)) = 1 := by field_simp [hp0.ne']
          rw [this, Real.rpow_one]
        linarith
      rw [rampPhi_eq_one_of_two_le_abs hge2]
    linarith
  · unfold rampConst
    have h1 : (1 : ℝ) = ∫ _u in (0 : ℝ)..1, (1 : ℝ) := by simp
    conv_rhs => rw [h1]
    exact intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
      fun u _ ↦ rampPhi_le_one _

/-- Exact change-of-variables identity: for `0 ≤ a ≤ τ` (`τ > 0`, `p > 2`),
`∫_0^1 rampPhi (a / (τ * u^(1/p))) du = (a / τ)^p * rampConst p`. -/
theorem integral_rampPhi_div_rpow {p a τ : ℝ} (hp : 2 < p) (ha : 0 ≤ a) (hτ : 0 < τ)
    (hle : a ≤ τ) :
    ∫ u in (0 : ℝ)..1, rampPhi (a / (τ * u ^ (1 / p))) = (a / τ) ^ p * rampConst p := by
  have hp0 : 0 < p := by linarith
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_div, Real.zero_rpow hp0.ne', zero_mul]
    have h0 : rampPhi 0 = 0 := rampPhi_eq_zero_of_abs_le_one (by norm_num)
    simp [h0]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  let α : ℝ := (a / τ) ^ p
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (div_pos ha_pos hτ) p
  have hα_le1 : α ≤ 1 := Real.rpow_le_one (div_nonneg ha hτ.le) ((div_le_one hτ).mpr hle) hp0.le
  -- Rewrite integrand as `rampPhi ((u / α)^(-(1/p)))`.
  have hrew : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      rampPhi (a / (τ * u ^ (1 / p))) = rampPhi ((α⁻¹ * u) ^ (-(1 / p))) := by
    intro u hu
    congr 1
    have hα_pow : α ^ (1 / p) = a / τ := by
      dsimp [α]
      rw [← Real.rpow_mul (div_nonneg ha hτ.le), mul_one_div_cancel hp0.ne', Real.rpow_one]
    rw [Real.rpow_neg (mul_nonneg (inv_nonneg.mpr hα_pos.le) hu.1.le),
      Real.mul_rpow (inv_nonneg.mpr hα_pos.le) hu.1.le,
      Real.inv_rpow hα_pos.le, hα_pow, mul_inv, inv_inv]
    field_simp [hτ.ne', (Real.rpow_pos_of_pos hu.1 _).ne']
  have hcongr : ∫ u in (0 : ℝ)..1, rampPhi (a / (τ * u ^ (1 / p))) =
      ∫ u in (0 : ℝ)..1, rampPhi ((α⁻¹ * u) ^ (-(1 / p))) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc hrew
  rw [hcongr]
  have hsub := intervalIntegral.integral_comp_mul_left (fun w : ℝ ↦ rampPhi (w ^ (-(1 / p))))
    (a := (0 : ℝ)) (b := 1) (c := α⁻¹) (inv_ne_zero hα_pos.ne')
  rw [mul_zero, mul_one, smul_eq_mul, inv_inv] at hsub
  rw [hsub]
  -- Split `∫_0^{α⁻¹} = ∫_0^1 + ∫_1^{α⁻¹}`, where the second integral vanishes since `w ≥ 1 ⇒
  -- w^{-1/p} ≤ 1`.
  have h1_le : 1 ≤ α⁻¹ := one_le_inv₀ hα_pos |>.mpr hα_le1
  have hint_full : IntervalIntegrable (fun w : ℝ ↦ rampPhi (w ^ (-(1 / p)))) volume 0 α⁻¹ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (inv_nonneg.mpr hα_pos.le)]
    refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ 1 ?_
    · have hcont : ContinuousOn (fun w : ℝ ↦ rampPhi (w ^ (-(1 / p)))) (Set.Ioc 0 α⁻¹) := by
        have hphi : Continuous rampPhi := continuous_iff_continuousAt.mpr fun t ↦
          (hasDerivAt_rampPhi t).continuousAt
        refine hphi.comp_continuousOn fun w hw ↦ ?_
        exact (Real.continuousAt_rpow_const w (-(1 / p)) (Or.inl hw.1.ne')).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with w _
      rw [Real.norm_eq_abs, abs_of_nonneg (rampPhi_nonneg _)]
      exact rampPhi_le_one _
  have hint_01 : IntervalIntegrable (fun w : ℝ ↦ rampPhi (w ^ (-(1 / p)))) volume 0 1 :=
    hint_full.mono_set (Set.uIcc_subset_uIcc
      (by simp [hα_pos.le])
      (by rw [Set.uIcc_of_le (inv_nonneg.mpr hα_pos.le)]; exact ⟨zero_le_one, h1_le⟩))
  have hint_1a : IntervalIntegrable (fun w : ℝ ↦ rampPhi (w ^ (-(1 / p)))) volume 1 α⁻¹ :=
    hint_full.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (inv_nonneg.mpr hα_pos.le)]; exact ⟨zero_le_one, h1_le⟩)
      (by simp [hα_pos.le]))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_01 hint_1a]
  have htail0 : ∫ w in (1 : ℝ)..α⁻¹, rampPhi (w ^ (-(1 / p))) = 0 := by
    rw [intervalIntegral.integral_of_le h1_le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
    refine rampPhi_eq_zero_of_abs_le_one ?_
    rw [abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hw.1) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hw.1.le (neg_nonpos.mpr (by positivity))
  rw [htail0, add_zero]
  rfl

/-- Exact `1 / M` sandwich for the discrete grid expectation of `rampPhi (a / (τ * u^(1/p)))`. -/
theorem gridAvg_rampPhi_bounds {M : ℕ} (hM : 1 ≤ M) {p a τ : ℝ} (hp : 2 < p)
    (ha : 0 ≤ a) (hτ : 0 < τ) (hle : a ≤ τ) :
    (a / τ) ^ p * rampConst p - (M : ℝ)⁻¹ ≤
        (M : ℝ)⁻¹ * ∑ j : Fin M, rampPhi (a / (τ * gridPt M j ^ (1 / p))) ∧
      (M : ℝ)⁻¹ * ∑ j : Fin M, rampPhi (a / (τ * gridPt M j ^ (1 / p))) ≤
        (a / τ) ^ p * rampConst p := by
  have hp0 : 0 < p := by linarith
  have h := gridAvg_antitone_bounds hM (f := fun u : ℝ ↦ rampPhi (a / (τ * u ^ (1 / p))))
    (fun u _ ↦ rampPhi_nonneg _)
    (fun u _ ↦ rampPhi_le_one _)
    (fun u v hu huv _ ↦ by
      refine rampPhi_mono_abs ?_
      have hv0 : 0 ≤ v := (hu.trans_le huv).le
      rw [abs_of_nonneg (div_nonneg ha (mul_nonneg hτ.le (Real.rpow_nonneg hv0 _))),
        abs_of_nonneg (div_nonneg ha (mul_nonneg hτ.le (Real.rpow_nonneg hu.le _)))]
      exact div_le_div_of_nonneg_left ha (mul_pos hτ (Real.rpow_pos_of_pos hu _))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.le huv (by positivity)) hτ.le))
    (intervalIntegrable_rampPhi_div_rpow hp0 hτ)
  rwa [integral_rampPhi_div_rpow hp ha hτ hle] at h

/-- Second-moment bound on the uniform grid:
`(1 / M) * ∑_{j=0}^{M-1} ((j + 1) / M)^{-2/p} ≤ p / (p - 2)` for all `p > 2`, `M ≥ 1`. -/
theorem gridAvg_rpow_neg_two_div_le {M : ℕ} (hM : 1 ≤ M) {p : ℝ} (hp : 2 < p) :
    (M : ℝ)⁻¹ * ∑ j : Fin M, (gridPt M j) ^ (-(2 / p)) ≤ p / (p - 2) := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hp0 : 0 < p := by linarith
  have hpm2 : 0 < p - 2 := by linarith
  have hexp : -(1 : ℝ) < -(2 / p) := by
    have : 2 / p < 1 := (div_lt_one hp0).mpr hp
    linarith
  have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(2 / p))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hexp
  have hint_val : ∫ u in (0 : ℝ)..1, u ^ (-(2 / p)) = p / (p - 2) := by
    rw [integral_rpow (Or.inl hexp), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
    have hden : -(2 / p) + 1 = (p - 2) / p := by field_simp [hp0.ne']; ring
    rw [hden]; field_simp [hp0.ne', hpm2.ne']
  let pt : ℕ → ℝ := fun k ↦ (k : ℝ) / (M : ℝ)
  have hsub_int : ∀ k < M, IntervalIntegrable (fun u : ℝ ↦ u ^ (-(2 / p))) volume (pt k) (pt (k +
    1)) :=
    fun k hk ↦ hint.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨by dsimp [pt]; positivity,
        by dsimp [pt]; rw [div_le_one hM0]; exact_mod_cast hk.le⟩)
      (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨by dsimp [pt]; positivity,
        by dsimp [pt]; rw [div_le_one hM0]; exact_mod_cast hk⟩))
  have hsplit : ∫ u in (0 : ℝ)..1, u ^ (-(2 / p)) =
      ∑ k ∈ Finset.range M, ∫ u in pt k..pt (k + 1), u ^ (-(2 / p)) := by
    have h0 : pt 0 = 0 := by simp [pt]
    have h1 : pt M = 1 := by simp [pt, hM0.ne']
    rw [← h0, ← h1]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ hsub_int k hk).symm
  have hcell : ∀ k (hk : k < M),
      (M : ℝ)⁻¹ * (pt (k + 1)) ^ (-(2 / p)) ≤ ∫ u in pt k..pt (k + 1), u ^ (-(2 / p)) := by
    intro k hk
    have hle : pt k ≤ pt (k + 1) := by
      dsimp [pt]; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hM0.le
    have hconst : (M : ℝ)⁻¹ * (pt (k + 1)) ^ (-(2 / p)) =
        ∫ _u in pt k..pt (k + 1), (pt (k + 1)) ^ (-(2 / p)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      congr 1; dsimp [pt]; push_cast; field_simp [hM0.ne']; ring
    rw [hconst, intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hsub_int k hk))
      measurableSet_Ioc fun u hu ↦ ?_
    have hu_pos : 0 < u := lt_of_le_of_lt (by dsimp [pt]; positivity) hu.1
    exact Real.rpow_le_rpow_of_nonpos hu_pos hu.2 (neg_nonpos.mpr (by positivity))
  have hpt_eq : ∀ j : Fin M, (M : ℝ)⁻¹ * (gridPt M j) ^ (-(2 / p)) =
      (M : ℝ)⁻¹ * (pt ((j : ℕ) + 1)) ^ (-(2 / p)) := fun j ↦ by simp [gridPt, pt]
  rw [← hint_val, hsplit, Finset.mul_sum]
  simp_rw [hpt_eq]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (M : ℝ)⁻¹ * (pt (k + 1)) ^ (-(2 / p)))]
  exact Finset.sum_le_sum fun k hk ↦ hcell k (Finset.mem_range.mp hk)

/-! ### Single-Row CountSketch Linear-Form Variance (`4`-Wise Independence) -/

/-- Exact 4-sign cancellation for uniform Rademacher signs: for `i ≠ j` and `i' ≠ j'`,
`∑ σ : Fin n → Bool, s(i) s(j) s(i') s(j') = 0` unless `{i, j} = {i', j'}`. -/
private lemma sum_four_csSign_eq_zero {n : ℕ} {i j i' j' : Fin n}
    (hij : i ≠ j) (hij' : i' ≠ j') (hneq1 : ¬ (i = i' ∧ j = j')) (hneq2 : ¬ (i = j' ∧ j = i')) :
    ∑ σ : Fin n → Bool,
      csSign (σ i) * csSign (σ j) * csSign (σ i') * csSign (σ j') = 0 := by
  -- Find an index appearing an odd number of times among `i, j, i', j'`.
  have hex : ∃ a : Fin n,
      (a = i ∧ a ≠ j ∧ a ≠ i' ∧ a ≠ j') ∨
      (a = j ∧ a ≠ i ∧ a ≠ i' ∧ a ≠ j') ∨
      (a = i' ∧ a ≠ i ∧ a ≠ j ∧ a ≠ j') ∨
      (a = j' ∧ a ≠ i ∧ a ≠ j ∧ a ≠ i') := by
    by_cases hii' : i = i'
    · subst hii'
      have hjj' : j ≠ j' := fun h ↦ hneq1 ⟨rfl, h⟩
      exact ⟨j, Or.inr (Or.inl ⟨rfl, hij.symm, hij.symm, hjj'⟩)⟩
    · by_cases hij2 : i = j'
      · subst hij2
        have hji' : j ≠ i' := fun h ↦ hneq2 ⟨rfl, h⟩
        exact ⟨j, Or.inr (Or.inl ⟨rfl, hij.symm, hji', hij.symm⟩)⟩
      · exact ⟨i, Or.inl ⟨rfl, hij, hii', hij2⟩⟩
  obtain ⟨a, ha⟩ := hex
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun σ t ↦ if t = a then !σ t else σ t
      invFun := fun σ t ↦ if t = a then !σ t else σ t
      left_inv := fun σ ↦ by funext t; by_cases ht : t = a <;> simp [ht]
      right_inv := fun σ ↦ by funext t; by_cases ht : t = a <;> simp [ht] }
  have hflip_a : ∀ σ, csSign (flip σ a) = -csSign (σ a) := fun σ ↦ by
    change csSign (if a = a then !σ a else σ a) = -csSign (σ a)
    simp only [↓reduceIte]; exact csSign_not (σ a)
  have hflip_ne : ∀ σ {t}, t ≠ a → csSign (flip σ t) = csSign (σ t) := fun σ {t} ht ↦ by
    change csSign (if t = a then !σ t else σ t) = csSign (σ t)
    simp [ht]
  have hneg : ∑ σ : Fin n → Bool,
        csSign (σ i) * csSign (σ j) * csSign (σ i') * csSign (σ j') =
      -(∑ σ : Fin n → Bool,
        csSign (σ i) * csSign (σ j) * csSign (σ i') * csSign (σ j')) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv flip _ _ fun σ ↦ ?_
    rcases ha with ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩
    · rw [hflip_a, hflip_ne σ h1.symm, hflip_ne σ h2.symm, hflip_ne σ h3.symm]; ring
    · rw [hflip_ne σ h1.symm, hflip_a, hflip_ne σ h2.symm, hflip_ne σ h3.symm]; ring
    · rw [hflip_ne σ h1.symm, hflip_ne σ h2.symm, hflip_a, hflip_ne σ h3.symm]; ring
    · rw [hflip_ne σ h1.symm, hflip_ne σ h2.symm, hflip_ne σ h3.symm, hflip_a]; ring
  linarith

/-- Variance bound for a linear combination `∑ i, c i * (countSketchRowEst row v i - v i)` of a
single `b`-bucket CountSketch row:
`𝔼[(∑ i, c_i * N_i)^2] ≤ (1 / b) * (‖v‖_2^2 * ‖c‖_2^2 + (∑ i, |c_i v_i|)^2)`. -/
theorem single_row_linear_noise_sq_avg {b n : ℕ} (hb : 1 ≤ b)
    (c v : Fin n → ℝ) :
    ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ *
      ∑ row : Fin n → Fin b × Bool,
        (∑ i : Fin n, c i * (countSketchRowEst row v i - v i)) ^ 2 ≤
      (b : ℝ)⁻¹ * ((∑ j : Fin n, v j ^ 2) * (∑ i : Fin n, c i ^ 2) +
        (∑ i : Fin n, |c i * v i|) ^ 2) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hbpow : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  -- Rewrite `countSketchRowEst row v i - v i` as off-diagonal collision sum.
  have herr_eq : ∀ (h : Fin n → Fin b) (σ : Fin n → Bool) (i : Fin n),
      countSketchRowEst (fun j ↦ (h j, σ j)) v i - v i =
        ∑ j : Fin n, if j ≠ i ∧ h j = h i then
          v j * (csSign (σ i) * csSign (σ j)) else 0 := by
    intro h σ i
    simp only [countSketchRowEst_eq, countSketchRowBucket_eq_sum, Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hself : csSign (σ i) * (if h i = h i then csSign (σ i) * v i else 0) = v i := by
      simp only [↓reduceIte]
      have hsq : csSign (σ i) * csSign (σ i) = 1 := csSign_mul_self (σ i)
      calc csSign (σ i) * (csSign (σ i) * v i) = (csSign (σ i) * csSign (σ i)) * v i := by ring
        _ = v i := by rw [hsq, one_mul]
    rw [hself, add_sub_cancel_left, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    by_cases hh : h j = h i <;> simp [hji, hh]
    ring
  let e : (Fin n → Fin b × Bool) ≃ (Fin n → Fin b) × (Fin n → Bool) :=
    { toFun := fun row ↦ (fun j ↦ (row j).1, fun j ↦ (row j).2)
      invFun := fun p j ↦ (p.1 j, p.2 j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsplit : ∑ row : Fin n → Fin b × Bool,
        (∑ i : Fin n, c i * (countSketchRowEst row v i - v i)) ^ 2 =
      ∑ h : Fin n → Fin b, ∑ σ : Fin n → Bool,
        (∑ i : Fin n, ∑ j : Fin n, if j ≠ i ∧ h j = h i then
          c i * v j * (csSign (σ i) * csSign (σ j)) else 0) ^ 2 := by
    rw [Fintype.sum_equiv e
      (fun row ↦ (∑ i : Fin n, c i * (countSketchRowEst row v i - v i)) ^ 2)
      (fun p ↦ (∑ i : Fin n, c i * (countSketchRowEst (fun j ↦ (p.1 j, p.2 j)) v i - v i)) ^ 2)
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [herr_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit]
  -- Inner sum over `σ`: only `(i'=i, j'=j)` and `(i'=j, j'=i)` survive!
  have hinner : ∀ h : Fin n → Fin b,
      ∑ σ : Fin n → Bool,
        (∑ i : Fin n, ∑ j : Fin n, if j ≠ i ∧ h j = h i then
          c i * v j * (csSign (σ i) * csSign (σ j)) else 0) ^ 2 =
      (2 : ℝ) ^ n * ∑ i : Fin n, ∑ j : Fin n,
        if j ≠ i ∧ h j = h i then (c i * v j) ^ 2 + (c i * v j) * (c j * v i) else 0 := by
    intro h
    let A : Fin n → Fin n → ℝ := fun i j ↦ if j ≠ i ∧ h j = h i then c i * v j else 0
    have hexp : ∀ σ : Fin n → Bool,
        (∑ i : Fin n, ∑ j : Fin n, if j ≠ i ∧ h j = h i then
          c i * v j * (csSign (σ i) * csSign (σ j)) else 0) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, ∑ i' : Fin n, ∑ j' : Fin n,
          (A i j * A i' j') * (csSign (σ i) * csSign (σ j) * csSign (σ i') * csSign (σ j')) := by
      intro σ
      have hA : ∀ i j, (if j ≠ i ∧
        h j = h i then c i * v j * (csSign (σ i) * csSign (σ j)) else 0) =
          A i j * (csSign (σ i) * csSign (σ j)) := fun i j ↦ by dsimp [A]; split_ifs <;> ring
      simp_rw [hA, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm
    by_cases hji : j ≠ i ∧ h j = h i
    · have hij : i ≠ j := hji.1.symm
      rw [Finset.sum_comm]
      have hpair : ∀ i' : Fin n,
          ∑ σ : Fin n → Bool, ∑ j' : Fin n,
            (A i j * A i' j') * (csSign (σ i) * csSign (σ j) * csSign (σ i') * csSign (σ j')) =
          if i' = i then (2 : ℝ) ^ n * (A i j * A i j)
          else if i' = j then (2 : ℝ) ^ n * (A i j * A j i)
          else 0 := by
        intro i'
        rw [Finset.sum_comm]
        have hterm : ∀ j' : Fin n,
            ∑ σ : Fin n → Bool,
              (A i j * A i' j') * (csSign (σ i) * csSign (σ j) * csSign (σ i') * csSign (σ j')) =
            if (i' = i ∧ j' = j) ∨ (i' = j ∧
              j' = i) then (2 : ℝ) ^ n * (A i j * A i' j') else 0 := by
          intro j'
          rw [← Finset.mul_sum]
          by_cases hmatch : (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i)
          · simp only [hmatch, ↓reduceIte]
            have h1 : ∀ σ : Fin n → Bool,
                csSign (σ i) * csSign (σ j) * csSign (σ i') * csSign (σ j') = 1 := by
              intro σ
              have hsi : csSign (σ i) * csSign (σ i) = 1 := csSign_mul_self (σ i)
              have hsj : csSign (σ j) * csSign (σ j) = 1 := csSign_mul_self (σ j)
              rcases hmatch with ⟨hi', hj'⟩ | ⟨hi', hj'⟩
              · rw [hi', hj']
                calc csSign (σ i) * csSign (σ j) * csSign (σ i) * csSign (σ j)
                    = (csSign (σ i) * csSign (σ i)) * (csSign (σ j) * csSign (σ j)) := by ring
                  _ = 1 := by rw [hsi, hsj, mul_one]
              · rw [hi', hj']
                calc csSign (σ i) * csSign (σ j) * csSign (σ j) * csSign (σ i)
                    = (csSign (σ i) * csSign (σ i)) * (csSign (σ j) * csSign (σ j)) := by ring
                  _ = 1 := by rw [hsi, hsj, mul_one]
            simp_rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
            ring
          · simp only [hmatch, ↓reduceIte]
            by_cases hj'i' : j' = i'
            · subst hj'i'; simp [A]
            · have hneq1 : ¬ (i = i' ∧ j = j') := fun ⟨a, b⟩ ↦ hmatch (Or.inl ⟨a.symm, b.symm⟩)
              have hneq2 : ¬ (i = j' ∧ j = i') := fun ⟨a, b⟩ ↦ hmatch (Or.inr ⟨b.symm, a.symm⟩)
              rw [sum_four_csSign_eq_zero hij (Ne.symm hj'i') hneq1 hneq2, mul_zero]
        simp_rw [hterm]
        by_cases hi'i : i' = i
        · subst hi'i
          simp only [↓reduceIte, true_and, hij, false_and, or_false]
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [hj']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · by_cases hi'j : i' = j
          · subst hi'j
            simp only [hi'i, ↓reduceIte, false_and, true_and, false_or]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j' _ hj'; simp [hj']
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · simp [hi'i, hi'j]
      simp_rw [hpair]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      simp only [hij.symm, ↓reduceIte]
      have hrest : ∑ i' ∈ (Finset.univ.erase i).erase j,
          (if i' = i then (2 : ℝ) ^ n * (A i j * A i j)
           else if i' = j then (2 : ℝ) ^ n * (A i j * A j i) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i' hi' ↦ ?_
        have h1 : i' ≠ j := (Finset.mem_erase.mp hi').1
        have h2 : i' ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hi').2).1
        simp [h1, h2]
      rw [hrest, add_zero]
      have hAij : A i j = c i * v j := by dsimp [A]; rw [ite_eq_left_of_eq_true _ _ (eq_true hji)]
      have hAji : A j i = c j * v i := by
        dsimp [A]
        have hji' : i ≠ j ∧ h i = h j := ⟨hij, hji.2.symm⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hji')]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hji), hAij, hAji]
      ring
    · have hA0 : A i j = 0 := by dsimp [A]; rw [ite_eq_right_of_eq_false _ _ (eq_false hji)]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hji), mul_zero]
      simp [hA0]
  simp_rw [hinner, ← Finset.mul_sum]
  -- Outer sum over `h : Fin n → Fin b`: for `j ≠ i`, `#{h | h j = h i} = b^(n-1)`.
  have houter : ∑ h : Fin n → Fin b, ∑ i : Fin n, ∑ j : Fin n,
        (if j ≠ i ∧ h j = h i then (c i * v j) ^ 2 + (c i * v j) * (c j * v i) else 0) =
      (b : ℝ) ^ n * (b : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        if j ≠ i then (c i * v j) ^ 2 + (c i * v j) * (c j * v i) else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j ≠ i
    · have hite : ∀ h : Fin n → Fin b,
          (if j ≠ i ∧ h j = h i then (c i * v j) ^ 2 + (c i * v j) * (c j * v i) else 0) =
          if h j = h i then (c i * v j) ^ 2 + (c i * v j) * (c j * v i) else 0 := fun h ↦ by
        simp [hji]
      simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hji)]
      congr 1
      let eH : { h : Fin n → Fin b // h j = h i } ≃ ({ t : Fin n // t ≠ j } → Fin b) :=
        { toFun := fun h t ↦ h.1 t.1
          invFun := fun g ↦ ⟨fun t ↦ if ht : t = j then g ⟨i, hji.symm⟩ else g ⟨t, ht⟩, by
            simp [hji.symm]⟩
          left_inv := fun ⟨h, hh⟩ ↦ by
            apply Subtype.ext; funext t
            by_cases ht : t = j
            · subst ht; simpa using hh.symm
            · simp [ht]
          right_inv := fun g ↦ by funext ⟨t, ht⟩; simp [ht] }
      have hc := Fintype.card_congr eH
      rw [Fintype.card_fun, Fintype.card_fin] at hc
      have hflt : (Finset.univ.filter fun h : Fin n → Fin b ↦ h j = h i).card =
          Fintype.card { h : Fin n → Fin b // h j = h i } := (Fintype.card_subtype _).symm
      have hsub_n : Fintype.card { t : Fin n // t ≠ j } + 1 = n := by
        have h1 : Fintype.card { t : Fin n // t = j } = 1 := Fintype.card_unique
        have h2 : Fintype.card { t : Fin n // t ≠ j } =
            Fintype.card (Fin n) - Fintype.card { t : Fin n // t = j } :=
          Fintype.card_subtype_compl (p := fun t : Fin n ↦ t = j)
        rw [h1, Fintype.card_fin] at h2
        have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
        omega
      have hpow : (b : ℝ) ^ n = (b : ℝ) ^ Fintype.card { t : Fin n // t ≠ j } * (b : ℝ) := by
        rw [← pow_succ, hsub_n]
      rw [hflt, hc, Nat.cast_pow, hpow]
      field_simp [hb_pos.ne']
    · simp [hji]
  rw [houter]
  have hcancel : ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ *
      ((2 : ℝ) ^ n * ((b : ℝ) ^ n * (b : ℝ)⁻¹ *
        ∑ i : Fin n, ∑ j : Fin n,
          if j ≠ i then (c i * v j) ^ 2 + (c i * v j) * (c j * v i) else 0)) =
      (b : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        if j ≠ i then (c i * v j) ^ 2 + (c i * v j) * (c j * v i) else 0 := by
    field_simp [hb_pos.ne', h2pos.ne', hbpow.ne']
  rw [hcancel]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ i : Fin n, ∑ j : Fin n,
          (if j ≠ i then (c i * v j) ^ 2 + (c i * v j) * (c j * v i) else 0)
      ≤ ∑ i : Fin n, ∑ j : Fin n, ((c i * v j) ^ 2 + |c i * v i| * |c j * v j|) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs
        · have habs : (c i * v j) * (c j * v i) ≤ |c i * v i| * |c j * v j| := by
            calc (c i * v j) * (c j * v i) = (c i * v i) * (c j * v j) := by ring
              _ ≤ |(c i * v i) * (c j * v j)| := le_abs_self _
              _ = |c i * v i| * |c j * v j| := abs_mul _ _
          linarith
        · positivity
    _ = (∑ i : Fin n, ∑ j : Fin n, c i ^ 2 * v j ^ 2) +
          ∑ i : Fin n, ∑ j : Fin n, |c i * v i| * |c j * v j| := by
        simp_rw [Finset.sum_add_distrib, mul_pow]
    _ = (∑ j : Fin n, v j ^ 2) * (∑ i : Fin n, c i ^ 2) + (∑ i : Fin n, |c i * v i|) ^ 2 := by
        congr 1
        · rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        · rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

end

end Papers.arxiv_2408_08494
