module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v1),
   https://arxiv.org/abs/2411.08456. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08456.Defs
public import Papers.arxiv_2411_08456.MultidimQ2SubPrism

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Second Proof of the 2D Lower Bound for `Q_K(2)` (Section 3.3)

This module formalizes Section 3.3 (`arkiv_version.tex:831-862`) of Marckert and Morin
(`arXiv:2411.08456v1`):

- The family `mountain2D s` (`M_s`, `s ∈ [0, 1]`) of unit-area 2D mountain functions, proving
  `mountain2D_mem_conca` and `integral_mountain2D_sq : ∫ x in 0..1, (mountain2D s x)^2 = 4 / 3`.
- Exact finite convex combination decomposition `piecewiseLinear_mountain_representation` of every
  piecewise-linear function `G ∈ Conca` into unit mountains.
- General integral mixture representation `mountain_mixture_representation`: every `G ∈ Conca`
  equals `∫ s, mountain2D s x ∂μ` for a Borel probability measure `μ` supported on `[0, 1]`,
  obtained via uniform piecewise-linear approximation and weak compactness of probability measures
  on `[0, 1]`.
- The second proof of the 2D lower bound `integral_sq_le_four_thirds_of_mem_conca`,
  `Q2D_two_ge_one_third_second_proof`, and `Q2D_two_ge_tSeq_two_second_proof`.
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

public section

/-! ### 2D Unit-Area Mountain Functions `mountain2D` -/

/-- The unit-area 2D mountain function `M_s` with apex at `(s, 2)` over the floor `[0, 1]`
(`arkiv_version.tex:842-847`). -/
noncomputable def mountain2D (s x : ℝ) : ℝ :=
  if x ≤ s then (if s = 0 then 2 else 2 * x / s)
  else (if s = 1 then 2 else 2 * (1 - x) / (1 - s))

theorem mountain2D_def (s x : ℝ) :
    mountain2D s x =
      if x ≤ s then (if s = 0 then 2 else 2 * x / s)
      else (if s = 1 then 2 else 2 * (1 - x) / (1 - s)) := by rfl

theorem mountain2D_zero {x : ℝ} (hx : 0 ≤ x) :
    mountain2D 0 x = 2 * (1 - x) := by
  rw [mountain2D_def]
  by_cases h : x ≤ 0
  · have hx0 : x = 0 := le_antisymm h hx
    simp [hx0]
  · simp [h]

theorem mountain2D_one {x : ℝ} (hx : x ≤ 1) :
    mountain2D 1 x = 2 * x := by
  rw [mountain2D_def]
  simp [hx]

theorem mountain2D_eq_min {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (x : ℝ) :
    mountain2D s x = min (2 * x / s) (2 * (1 - x) / (1 - s)) := by
  rw [mountain2D_def]
  have hs0' : s ≠ 0 := ne_of_gt hs0
  have hs1' : s ≠ 1 := ne_of_lt hs1
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  by_cases h : x ≤ s
  · simp only [h, ↓reduceIte, hs0']
    symm
    refine min_eq_left ?_
    rw [div_le_div_iff₀ hs0 h1s]
    linarith
  · simp only [h, ↓reduceIte, hs1']
    symm
    refine min_eq_right ?_
    rw [div_le_div_iff₀ h1s hs0]
    linarith

theorem mountain2D_at_zero {s : ℝ} (hs : 0 ≤ s) :
    mountain2D s 0 = if s = 0 then 2 else 0 := by
  rw [mountain2D_def]
  simp only [hs, ↓reduceIte]
  split_ifs <;> simp

theorem mountain2D_at_one {s : ℝ} (hs : s ≤ 1) :
    mountain2D s 1 = if s = 1 then 2 else 0 := by
  rw [mountain2D_def]
  by_cases h1 : s = 1
  · subst h1; simp
  · have hlt : ¬ (1 ≤ s) := by
      have : s < 1 := lt_of_le_of_ne hs h1
      linarith
    simp [hlt, h1]

theorem mountain2D_self {s : ℝ} :
    mountain2D s s = 2 := by
  rw [mountain2D_def]
  simp only [le_rfl, ↓reduceIte]
  split_ifs with h
  · rfl
  · field_simp [h]

theorem mountain2D_nonneg {s x : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ mountain2D s x := by
  rw [mountain2D_def]
  split_ifs with hxs hs0 hs1
  · positivity
  · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have hx0 : 0 ≤ x := hx.1
    positivity
  · positivity
  · have h1s : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    positivity

theorem mountain2D_le_two {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    mountain2D s x ≤ 2 := by
  rw [mountain2D_def]
  split_ifs with hxs hs0 hs1
  · exact le_rfl
  · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    rw [div_le_iff₀ hs_pos]
    linarith
  · exact le_rfl
  · have h1s : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
    rw [div_le_iff₀ h1s]
    linarith

theorem continuousOn_mountain2D {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (mountain2D s) (Set.Icc (0 : ℝ) 1) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · refine (Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ => 2 * (1 - x))).congr ?_
    intro x hx
    exact mountain2D_zero hx.1
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · refine (Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ => 2 * x)).congr ?_
      intro x hx
      exact mountain2D_one hx.2
    · refine (Continuous.continuousOn
        (by fun_prop : Continuous fun x : ℝ => min (2 * x / s) (2 * (1 - x) / (1 - s)))).congr ?_
      intro x _
      exact mountain2D_eq_min hs0 hs1 x

theorem concaveOn_mountain2D {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (mountain2D s) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hxy : a * x + b * y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [mountain2D_zero hx.1, mountain2D_zero hy.1, mountain2D_zero hxy.1]
    nlinarith
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · rw [mountain2D_one hx.2, mountain2D_one hy.2, mountain2D_one hxy.2]
      nlinarith
    · rw [mountain2D_eq_min hs0 hs1 x, mountain2D_eq_min hs0 hs1 y,
        mountain2D_eq_min hs0 hs1 (a * x + b * y)]
      refine le_min ?_ ?_
      · have hx1 := min_le_left (2 * x / s) (2 * (1 - x) / (1 - s))
        have hy1 := min_le_left (2 * y / s) (2 * (1 - y) / (1 - s))
        calc a * min (2 * x / s) (2 * (1 - x) / (1 - s)) +
              b * min (2 * y / s) (2 * (1 - y) / (1 - s))
            ≤ a * (2 * x / s) + b * (2 * y / s) :=
              add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
          _ = 2 * (a * x + b * y) / s := by ring
      · have hx2 := min_le_right (2 * x / s) (2 * (1 - x) / (1 - s))
        have hy2 := min_le_right (2 * y / s) (2 * (1 - y) / (1 - s))
        calc a * min (2 * x / s) (2 * (1 - x) / (1 - s)) +
              b * min (2 * y / s) (2 * (1 - y) / (1 - s))
            ≤ a * (2 * (1 - x) / (1 - s)) + b * (2 * (1 - y) / (1 - s)) :=
              add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)
          _ = 2 * ((a + b) - (a * x + b * y)) / (1 - s) := by ring
          _ = 2 * (1 - (a * x + b * y)) / (1 - s) := by rw [hab]

private theorem continuousOn_mountain2D_param {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ContinuousOn (fun s => mountain2D s x) (Set.Icc (0 : ℝ) 1) := by
  have h1 : ContinuousOn (fun s => 2 * (1 - x) / (1 - s)) (Set.Icc (0 : ℝ) x) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id) ?_
    intro s hs
    have : s < 1 := lt_of_le_of_lt hs.2 hx1
    linarith
  have h2 : ContinuousOn (fun s => 2 * x / s) (Set.Icc x 1) := by
    refine ContinuousOn.div continuousOn_const continuousOn_id ?_
    intro s hs
    have : 0 < s := lt_of_lt_of_le hx0 hs.1
    linarith
  have h1' : ContinuousOn (fun s => mountain2D s x) (Set.Icc (0 : ℝ) x) := by
    refine h1.congr fun s hs => ?_
    rcases eq_or_lt_of_le hs.2 with rfl | hsx
    · rw [mountain2D_self]
      have hne : 1 - s ≠ 0 := by linarith
      field_simp [hne]
    · rw [mountain2D_def]
      have hnot : ¬ (x ≤ s) := not_le.mpr hsx
      have hs1 : s ≠ 1 := by linarith
      simp [hnot, hs1]
  have h2' : ContinuousOn (fun s => mountain2D s x) (Set.Icc x 1) := by
    refine h2.congr fun s hs => ?_
    rw [mountain2D_def]
    have hs0 : s ≠ 0 := by linarith [hs.1]
    simp [hs.1, hs0]
  have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) x ∪ Set.Icc x 1 :=
    (Set.Icc_union_Icc_eq_Icc (le_of_lt hx0) (le_of_lt hx1)).symm
  rw [hunion]
  exact h1'.union_of_isClosed h2' isClosed_Icc isClosed_Icc

private theorem measurable_mountain2D_uncurry :
    Measurable (Function.uncurry mountain2D) := by
  have hle : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have h0 : MeasurableSet {p : ℝ × ℝ | p.1 = 0} :=
    (isClosed_eq continuous_fst continuous_const).measurableSet
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 = 1} :=
    (isClosed_eq continuous_fst continuous_const).measurableSet
  have hm1 : Measurable (fun p : ℝ × ℝ => 2 * p.2 / p.1) :=
    (measurable_const.mul measurable_snd).div measurable_fst
  have hm2 : Measurable (fun p : ℝ × ℝ => 2 * (1 - p.2) / (1 - p.1)) :=
    (measurable_const.mul (measurable_const.sub measurable_snd)).div
      (measurable_const.sub measurable_fst)
  have hA : Measurable (fun p : ℝ × ℝ => if p.1 = 0 then (2 : ℝ) else 2 * p.2 / p.1) :=
    Measurable.ite h0 measurable_const hm1
  have hB : Measurable (fun p : ℝ × ℝ => if p.1 = 1 then (2 : ℝ) else 2 * (1 - p.2) / (1 - p.1)) :=
    Measurable.ite h1 measurable_const hm2
  exact Measurable.ite hle hA hB

private theorem integral_poly2 (a b c0 c1 c2 : ℝ) :
    ∫ x in a..b, (c0 + c1 * x + c2 * x ^ 2) =
      c0 * (b - a) + c1 * (b ^ 2 - a ^ 2) / 2 + c2 * (b ^ 3 - a ^ 3) / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => c0 * t + c1 * t ^ 2 / 2 + c2 * t ^ 3 / 3)
        (c0 + c1 * x + c2 * x ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => c0 * t) c0 x := by
      simpa using (hasDerivAt_id x).const_mul c0
    have h2 : HasDerivAt (fun t : ℝ => c1 * t ^ 2 / 2) (c1 * x) x := by
      have h := (((hasDerivAt_id x).pow 2).const_mul c1).div_const 2
      have hfun : (fun t : ℝ => c1 * (id ^ 2) t / 2) = fun t : ℝ => c1 * t ^ 2 / 2 := rfl
      rw [hfun] at h
      convert h using 1
      simp; ring
    have h3 : HasDerivAt (fun t : ℝ => c2 * t ^ 3 / 3) (c2 * x ^ 2) x := by
      have h := (((hasDerivAt_id x).pow 3).const_mul c2).div_const 3
      have hfun : (fun t : ℝ => c2 * (id ^ 3) t / 3) = fun t : ℝ => c2 * t ^ 3 / 3 := rfl
      rw [hfun] at h
      convert h using 1
      simp; ring
    exact (h1.add h2).add h3
  have hcont : Continuous fun x : ℝ => c0 + c1 * x + c2 * x ^ 2 := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  ring

/-- Every unit mountain `mountain2D s` (`s ∈ [0, 1]`) has area `1`. -/
theorem integral_mountain2D {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, mountain2D s x = 1 := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · have hcongr : ∫ x in (0 : ℝ)..1, mountain2D 0 x =
        ∫ x in (0 : ℝ)..1, ((2 : ℝ) + (-2) * x + 0 * x ^ 2) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      rw [mountain2D_zero hx.1]; ring
    rw [hcongr, integral_poly2]; norm_num
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · have hcongr : ∫ x in (0 : ℝ)..1, mountain2D 1 x =
          ∫ x in (0 : ℝ)..1, ((0 : ℝ) + 2 * x + 0 * x ^ 2) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le zero_le_one] at hx
        rw [mountain2D_one hx.2]; ring
      rw [hcongr, integral_poly2]; norm_num
    · have hint : IntervalIntegrable (mountain2D s) volume 0 s :=
        ((continuousOn_mountain2D hs).mono
          (by rw [Set.uIcc_of_le (le_of_lt hs0)]; exact Set.Icc_subset_Icc_right (le_of_lt hs1))
          ).intervalIntegrable
      have hint2 : IntervalIntegrable (mountain2D s) volume s 1 :=
        ((continuousOn_mountain2D hs).mono
          (by rw [Set.uIcc_of_le (le_of_lt hs1)]; exact Set.Icc_subset_Icc_left (le_of_lt hs0))
          ).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hint hint2]
      have hs0' : s ≠ 0 := ne_of_gt hs0
      have h1s : 1 - s ≠ 0 := by linarith
      have hL : ∫ x in (0 : ℝ)..s, mountain2D s x = s := by
        have hcongr : ∫ x in (0 : ℝ)..s, mountain2D s x =
            ∫ x in (0 : ℝ)..s, ((0 : ℝ) + (2 / s) * x + 0 * x ^ 2) := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le (le_of_lt hs0)] at hx
          rw [mountain2D_def]; simp only [hx.2, hs0', ↓reduceIte]; ring
        rw [hcongr, integral_poly2]; field_simp [hs0']; ring
      have hR : ∫ x in s..1, mountain2D s x = 1 - s := by
        have hcongr : ∫ x in s..1, mountain2D s x =
            ∫ x in s..1, ((2 / (1 - s)) + (-(2 / (1 - s))) * x + 0 * x ^ 2) := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le (le_of_lt hs1)] at hx
          rcases eq_or_lt_of_le hx.1 with rfl | hsx
          · rw [mountain2D_self]; field_simp [h1s]; ring
          · have hnot : ¬ (x ≤ s) := not_le.mpr hsx
            have hs1' : s ≠ 1 := ne_of_lt hs1
            rw [mountain2D_def]; simp only [hnot, hs1', ↓reduceIte]; ring
        rw [hcongr, integral_poly2]; field_simp [h1s]; ring
      rw [hL, hR]; ring

/-- Every unit mountain `mountain2D s` (`s ∈ [0, 1]`) belongs to `Conca`. -/
theorem mountain2D_mem_conca {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    mountain2D s ∈ Conca := by
  rw [mem_conca_iff]
  exact ⟨concaveOn_mountain2D hs, continuousOn_mountain2D hs,
    fun x hx => mountain2D_nonneg hs hx, integral_mountain2D hs⟩

/-- For every `s ∈ [0, 1]`, `∫ x in 0..1, (mountain2D s x)^2 = 4 / 3`
(`arkiv_version.tex:846-847`). -/
theorem integral_mountain2D_sq {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, (mountain2D s x) ^ 2 = 4 / 3 := by
  have hcont_sq : ContinuousOn (fun x => (mountain2D s x) ^ 2) (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_mountain2D hs).pow 2
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · have hcongr : ∫ x in (0 : ℝ)..1, (mountain2D 0 x) ^ 2 =
        ∫ x in (0 : ℝ)..1, ((4 : ℝ) + (-8) * x + 4 * x ^ 2) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      rw [mountain2D_zero hx.1]; ring
    rw [hcongr, integral_poly2]; norm_num
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · have hcongr : ∫ x in (0 : ℝ)..1, (mountain2D 1 x) ^ 2 =
          ∫ x in (0 : ℝ)..1, ((0 : ℝ) + 0 * x + 4 * x ^ 2) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le zero_le_one] at hx
        rw [mountain2D_one hx.2]; ring
      rw [hcongr, integral_poly2]; norm_num
    · have hint1 : IntervalIntegrable (fun x => (mountain2D s x) ^ 2) volume 0 s :=
        (hcont_sq.mono
          (by rw [Set.uIcc_of_le (le_of_lt hs0)]; exact Set.Icc_subset_Icc_right (le_of_lt hs1))
          ).intervalIntegrable
      have hint2 : IntervalIntegrable (fun x => (mountain2D s x) ^ 2) volume s 1 :=
        (hcont_sq.mono
          (by rw [Set.uIcc_of_le (le_of_lt hs1)]; exact Set.Icc_subset_Icc_left (le_of_lt hs0))
          ).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hs0' : s ≠ 0 := ne_of_gt hs0
      have h1s : 1 - s ≠ 0 := by linarith
      have hL : ∫ x in (0 : ℝ)..s, (mountain2D s x) ^ 2 = 4 * s / 3 := by
        have hcongr : ∫ x in (0 : ℝ)..s, (mountain2D s x) ^ 2 =
            ∫ x in (0 : ℝ)..s, ((0 : ℝ) + 0 * x + (4 / s ^ 2) * x ^ 2) := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le (le_of_lt hs0)] at hx
          rw [mountain2D_def]; simp only [hx.2, hs0', ↓reduceIte]; ring
        rw [hcongr, integral_poly2]; field_simp [hs0']; ring
      have hR : ∫ x in s..1, (mountain2D s x) ^ 2 = 4 * (1 - s) / 3 := by
        set c := 4 / (1 - s) ^ 2
        have hcongr : ∫ x in s..1, (mountain2D s x) ^ 2 =
            ∫ x in s..1, (c + (-(2 * c)) * x + c * x ^ 2) := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le (le_of_lt hs1)] at hx
          rcases eq_or_lt_of_le hx.1 with rfl | hsx
          · rw [mountain2D_self]; simp only [c]; field_simp [h1s]; ring
          · have hnot : ¬ (x ≤ s) := not_le.mpr hsx
            have hs1' : s ≠ 1 := ne_of_lt hs1
            rw [mountain2D_def]; simp only [hnot, hs1', ↓reduceIte, c]; field_simp [h1s]; ring
        rw [hcongr, integral_poly2]; simp only [c]; field_simp [h1s]; ring
      rw [hL, hR]; ring

/-! ### Piecewise-Linear Mountain Decomposition (`arkiv_version.tex:850-856`) -/

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b ∧
      ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    obtain ⟨hfs, hsum⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hfi.add hfs, by rw [intervalIntegral.integral_add hfi hfs, hsum]⟩

/-- Secant slopes of a concave function on `[0, 1]` are non-increasing. -/
private theorem concaveOn_secant_antitone {G : ℝ → ℝ}
    (hG : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) G)
    {u v w : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (huv : u < v) (hvw : v < w) :
    (G w - G v) / (w - v) ≤ (G v - G u) / (v - u) := by
  have huw : 0 < w - u := by linarith
  have huv' : 0 < v - u := by linarith
  have hvw' : 0 < w - v := by linarith
  let t1 : ℝ := (w - v) / (w - u)
  let t2 : ℝ := (v - u) / (w - u)
  have ht1 : 0 ≤ t1 := div_nonneg (le_of_lt hvw') (le_of_lt huw)
  have ht2 : 0 ≤ t2 := div_nonneg (le_of_lt huv') (le_of_lt huw)
  have ht12 : t1 + t2 = 1 := by
    simp only [t1, t2]; field_simp [ne_of_gt huw]; ring
  have hv_eq : t1 * u + t2 * w = v := by
    simp only [t1, t2]; field_simp [ne_of_gt huw]; ring
  have hconc := hG.2 hu hw ht1 ht2 ht12
  simp only [smul_eq_mul] at hconc
  rw [hv_eq] at hconc
  have hmul : (w - v) * G u + (v - u) * G w ≤ (w - u) * G v := by
    have := mul_le_mul_of_nonneg_left hconc (le_of_lt huw)
    simp only [t1, t2] at this
    have huw_ne : w - u ≠ 0 := ne_of_gt huw
    have hL : (w - u) * ((w - v) / (w - u) * G u + (v - u) / (w - u) * G w) =
        (w - v) * G u + (v - u) * G w := by
      field_simp [huw_ne]
    linarith
  rw [div_le_div_iff₀ hvw' huv']
  linarith

/-- Any point `x ∈ [a 0, a (Fin.last m)]` belongs to some subinterval `[a k, a (k + 1)]`. -/
private theorem exists_partition_subinterval {m : ℕ} (hm : 1 ≤ m) {a : Fin (m + 1) → ℝ}
    (ha_mono : StrictMono a) {x : ℝ} (hx0 : a 0 ≤ x) (hxm : x ≤ a (Fin.last m)) :
    ∃ k : Fin m, x ∈ Set.Icc (a k.castSucc) (a k.succ) := by
  have hex : ∀ j : ℕ, (hj : j ≤ m) → x ≤ a ⟨j, by omega⟩ →
      j = 0 ∨ ∃ k : Fin m, x ∈ Set.Icc (a k.castSucc) (a k.succ) := by
    intro j
    induction j with
    | zero => intro _ _; exact Or.inl rfl
    | succ j ih =>
      intro hj hxj
      by_cases hprev : x ≤ a ⟨j, by omega⟩
      · rcases ih (by omega) hprev with rfl | hk
        · right
          refine ⟨⟨0, hm⟩, hx0, ?_⟩
          have h01 : a 0 ≤ a ⟨1, by omega⟩ :=
            le_of_lt (ha_mono (Fin.lt_def.mpr (by simp)))
          exact le_trans hprev h01
        · exact Or.inr hk
      · right
        push Not at hprev
        exact ⟨⟨j, by omega⟩, le_of_lt hprev, hxj⟩
  rcases hex m le_rfl hxm with h0 | hk
  · omega
  · exact hk

private theorem mountain2D_affine_left {s u v x : ℝ}
    (hvs : v ≤ s) (huv : u < v) (hs0 : 0 ≤ u) (hx : x ∈ Set.Icc u v) :
    mountain2D s x = mountain2D s u + (2 / s) * (x - u) := by
  have hs_pos : 0 < s := by linarith
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hxs : x ≤ s := le_trans hx.2 hvs
  have hus : u ≤ s := le_trans (le_of_lt huv) hvs
  rw [mountain2D_def, mountain2D_def]
  simp only [hxs, hus, hs_ne, ↓reduceIte]
  ring

private theorem mountain2D_affine_right {s u v x : ℝ}
    (hsu : s ≤ u) (huv : u < v) (hv1 : v ≤ 1) (hx : x ∈ Set.Icc u v) :
    mountain2D s x = mountain2D s u + (-2 / (1 - s)) * (x - u) := by
  have hs_lt : s < 1 := by linarith
  have hs_ne : s ≠ 1 := ne_of_lt hs_lt
  have h1s : 1 - s ≠ 0 := by linarith
  have hval : ∀ y : ℝ, s ≤ y → mountain2D s y = 2 * (1 - y) / (1 - s) := by
    intro y hsy
    rcases eq_or_lt_of_le hsy with rfl | hlt
    · rw [mountain2D_self]
      field_simp [h1s]
    · have hnot : ¬ (y ≤ s) := not_le.mpr hlt
      rw [mountain2D_def]
      simp only [hnot, hs_ne, ↓reduceIte]
  rw [hval x (le_trans hsu hx.1), hval u hsu]
  ring

/-- Piecewise-linear mountain representation (`arkiv_version.tex:850-856`):
every piecewise-linear `G ∈ Conca` on a finite partition `0 = a_0 < a_1 < ... < a_m = 1`
is a finite convex combination of the unit mountains `mountain2D (a i)`. -/
theorem piecewiseLinear_mountain_representation
    {m : ℕ} (hm : 1 ≤ m) {a : Fin (m + 1) → ℝ}
    (ha_mono : StrictMono a) (ha0 : a 0 = 0) (ham : a (Fin.last m) = 1)
    {G : ℝ → ℝ} (hG : G ∈ Conca)
    (hG_aff : ∀ k : Fin m, ∀ x ∈ Set.Icc (a k.castSucc) (a k.succ),
      G x = G (a k.castSucc) +
        ((G (a k.succ) - G (a k.castSucc)) / (a k.succ - a k.castSucc)) *
          (x - a k.castSucc)) :
    ∃ p : Fin (m + 1) → ℝ,
      (∀ i, 0 ≤ p i) ∧ (∑ i : Fin (m + 1), p i = 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, G x = ∑ i : Fin (m + 1), p i * mountain2D (a i) x) := by
  rcases (mem_conca_iff G).mp hG with ⟨hG_conc, _, hG_nn, hG_int⟩
  have ha_mem : ∀ i : Fin (m + 1), a i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨ha0 ▸ ha_mono.monotone (Fin.zero_le i), ham ▸ ha_mono.monotone (Fin.le_last i)⟩
  let gSlope : Fin m → ℝ := fun k =>
    (G (a k.succ) - G (a k.castSucc)) / (a k.succ - a k.castSucc)
  let p : Fin (m + 1) → ℝ := fun i =>
    if _ : i.1 = 0 then G 0 / 2
    else if _ : i.1 = m then G 1 / 2
    else (a i * (1 - a i) / 2) *
      (gSlope ⟨i.1 - 1, by omega⟩ - gSlope ⟨i.1, by omega⟩)
  have hp_nn : ∀ i : Fin (m + 1), 0 ≤ p i := by
    intro i
    dsimp only [p]
    split_ifs with h0 hm'
    · exact div_nonneg (hG_nn 0 ⟨le_rfl, zero_le_one⟩) zero_le_two
    · exact div_nonneg (hG_nn 1 ⟨zero_le_one, le_rfl⟩) zero_le_two
    · have hi0 : 0 < a i := by
        rw [← ha0]; exact ha_mono (Fin.pos_of_ne_zero (fun h => h0 (congrArg Fin.val h)))
      have hi1 : a i < 1 := by
        rw [← ham]; exact ha_mono (Fin.lt_def.mpr (by simp [Fin.last]; omega))
      have hcoeff : 0 ≤ a i * (1 - a i) / 2 := by nlinarith
      have hsec : gSlope ⟨i.1, by omega⟩ ≤ gSlope ⟨i.1 - 1, by omega⟩ := by
        have hlt1 : a (⟨i.1 - 1, by omega⟩ : Fin m).castSucc < a i :=
          ha_mono (Fin.lt_def.mpr (by dsimp [Fin.castSucc]; omega))
        have hlt2 : a i < a (⟨i.1, by omega⟩ : Fin m).succ :=
          ha_mono (Fin.lt_def.mpr (by simp))
        have heq1 : (⟨i.1 - 1, by omega⟩ : Fin m).succ = i := by ext; simp; omega
        have heq2 : (⟨i.1, by omega⟩ : Fin m).castSucc = i := by ext; simp
        have hanti := concaveOn_secant_antitone hG_conc
          (ha_mem (⟨i.1 - 1, by omega⟩ : Fin m).castSucc)
          (ha_mem (⟨i.1, by omega⟩ : Fin m).succ) hlt1 hlt2
        simpa only [gSlope, heq1, heq2] using hanti
      exact mul_nonneg hcoeff (sub_nonneg.mpr hsec)
  let H : ℝ → ℝ := fun x => ∑ i : Fin (m + 1), p i * mountain2D (a i) x
  have hH0 : H 0 = G 0 := by
    dsimp only [H]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · rw [ha0, mountain2D_self]
      have hp0 : p 0 = G 0 / 2 := by simp [p]
      rw [hp0]; ring
    · intro i _ hi
      have hai_pos : 0 < a i := by rw [← ha0]; exact ha_mono (Fin.pos_of_ne_zero hi)
      have hne : a i ≠ 0 := ne_of_gt hai_pos
      rw [mountain2D_at_zero (le_of_lt hai_pos)]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hH1 : H 1 = G 1 := by
    dsimp only [H]
    rw [Finset.sum_eq_single (Fin.last m)]
    · rw [ham, mountain2D_self]
      have hpm : p (Fin.last m) = G 1 / 2 := by
        have hm0 : m ≠ 0 := by omega
        simp [p, Fin.last, hm0]
      rw [hpm]; ring
    · intro i _ hi
      have hai_lt : a i < 1 := by rw [← ham]; exact ha_mono (lt_of_le_of_ne (Fin.le_last i) hi)
      have hne : a i ≠ 1 := ne_of_lt hai_lt
      rw [mountain2D_at_one (le_of_lt hai_lt)]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  let mSlope : Fin (m + 1) → Fin m → ℝ := fun i k =>
    if k.1 < i.1 then 2 / a i else -2 / (1 - a i)
  let hSlope : Fin m → ℝ := fun k => ∑ i : Fin (m + 1), p i * mSlope i k
  have hH_aff : ∀ k : Fin m, ∀ x ∈ Set.Icc (a k.castSucc) (a k.succ),
      H x = H (a k.castSucc) + hSlope k * (x - a k.castSucc) := by
    intro k x hx
    dsimp only [H, hSlope]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : a k.castSucc < a k.succ := ha_mono (Fin.lt_def.mpr (by simp))
    dsimp only [mSlope]
    split_ifs with hki
    · have hvs : a k.succ ≤ a i := ha_mono.monotone (Fin.le_def.mpr (by simp; omega))
      rw [mountain2D_affine_left hvs hlt (ha_mem k.castSucc).1 hx]
      ring
    · have hsu : a i ≤ a k.castSucc := ha_mono.monotone (Fin.le_def.mpr (by simp; omega))
      rw [mountain2D_affine_right hsu hlt (ha_mem k.succ).2 hx]
      ring
  have hslope_diff : ∀ k : Fin m, (hk : k.1 + 1 < m) →
      hSlope k - hSlope ⟨k.1 + 1, hk⟩ = gSlope k - gSlope ⟨k.1 + 1, hk⟩ := by
    intro k hk
    dsimp only [hSlope]
    rw [← Finset.sum_sub_distrib]
    let idx : Fin (m + 1) := ⟨k.1 + 1, by omega⟩
    rw [Finset.sum_eq_single idx]
    · have hlt1 : k.1 < idx.1 := by simp [idx]
      have hlt2 : ¬ (k.1 + 1 < idx.1) := by simp [idx]
      have hidx0 : idx.1 ≠ 0 := by simp [idx]
      have hidxm : idx.1 ≠ m := by simp [idx]; omega
      have ha_pos : 0 < a idx := by rw [← ha0]; exact ha_mono (Fin.lt_def.mpr (by simp [idx]))
      have ha_lt : a idx < 1 := by
        rw [← ham]; exact ha_mono (Fin.lt_def.mpr (by simp [Fin.last, idx]; omega))
      have h1a : 1 - a idx ≠ 0 := by linarith
      have ha_ne : a idx ≠ 0 := ne_of_gt ha_pos
      have hm1 : mSlope idx k = 2 / a idx := by simp [mSlope, hlt1]
      have hm2 : mSlope idx ⟨k.1 + 1, hk⟩ = -2 / (1 - a idx) := by simp [mSlope, hlt2]
      have hp_idx : p idx = (a idx * (1 - a idx) / 2) *
          (gSlope k - gSlope ⟨k.1 + 1, hk⟩) := by
        have heq : (⟨idx.1 - 1, by omega⟩ : Fin m) = k := by ext; simp [idx]
        have heq' : (⟨idx.1, by omega⟩ : Fin m) = ⟨k.1 + 1, hk⟩ := by ext; simp [idx]
        simp only [p, hidx0, ↓reduceDIte, hidxm, heq, heq']
      rw [hm1, hm2, hp_idx]
      field_simp [ha_ne, h1a]
      ring
    · intro i _ hi
      have hi_ne : i.1 ≠ k.1 + 1 := fun h => hi (Fin.ext h)
      have hiff : k.1 < i.1 ↔ k.1 + 1 < i.1 := by omega
      simp [mSlope, hiff]
    · intro h; exact absurd (Finset.mem_univ _) h
  let c : ℝ := hSlope ⟨0, hm⟩ - gSlope ⟨0, hm⟩
  have hslope_const : ∀ k : Fin m, hSlope k - gSlope k = c := by
    have hall : ∀ j : ℕ, (hj : j < m) → hSlope ⟨j, hj⟩ - gSlope ⟨j, hj⟩ = c := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have hstep := hslope_diff ⟨j, by omega⟩ hj
        have hprev := ih (by omega)
        linarith
    intro k
    exact hall k.1 k.2
  have hvertex : ∀ j : ℕ, (hj : j ≤ m) →
      H (a ⟨j, by omega⟩) - G (a ⟨j, by omega⟩) = c * a ⟨j, by omega⟩ := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
      rw [h0, ha0, hH0, sub_self, mul_zero]
    | succ j ih =>
      intro hj
      let k : Fin m := ⟨j, by omega⟩
      have hk_le : a k.castSucc ≤ a k.succ := le_of_lt (ha_mono (Fin.lt_def.mpr (by simp)))
      have hHstep := hH_aff k (a k.succ) ⟨hk_le, le_rfl⟩
      have hGstep := hG_aff k (a k.succ) ⟨hk_le, le_rfl⟩
      have hsc := hslope_const k
      have hprev := ih (by omega)
      have hcast : k.castSucc = ⟨j, by omega⟩ := rfl
      have hsucc : k.succ = ⟨j + 1, by omega⟩ := rfl
      rw [← hsucc]
      rw [hcast] at hHstep hGstep
      have hG_eq : G (a k.succ) - G (a ⟨j, by omega⟩) =
          gSlope k * (a k.succ - a ⟨j, by omega⟩) := by
        simp only [gSlope, hcast]; linarith
      have hH_eq : H (a k.succ) - H (a ⟨j, by omega⟩) =
          hSlope k * (a k.succ - a ⟨j, by omega⟩) := by linarith
      calc H (a k.succ) - G (a k.succ)
          = (H (a ⟨j, by omega⟩) - G (a ⟨j, by omega⟩)) +
              ((H (a k.succ) - H (a ⟨j, by omega⟩)) - (G (a k.succ) - G (a ⟨j, by omega⟩))) := by
            ring
        _ = c * a ⟨j, by omega⟩ + (hSlope k - gSlope k) * (a k.succ - a ⟨j, by omega⟩) := by
            rw [hprev, hH_eq, hG_eq]; ring
        _ = c * a k.succ := by rw [hsc]; ring
  have hc0 : c = 0 := by
    have hm_eq := hvertex m le_rfl
    have hlast : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [hlast, ham, hH1, sub_self, mul_one] at hm_eq
    exact hm_eq.symm
  have hHG : ∀ x ∈ Set.Icc (0 : ℝ) 1, G x = H x := by
    intro x hx
    obtain ⟨k, hxk⟩ := exists_partition_subinterval hm ha_mono (ha0.symm ▸ hx.1) (ham.symm ▸ hx.2)
    have hHstep := hH_aff k x hxk
    have hGstep := hG_aff k x hxk
    have hvk := hvertex k.1 (by omega)
    have hsc := hslope_const k
    rw [hc0, zero_mul] at hvk
    rw [hc0] at hsc
    have hcast : k.castSucc = ⟨k.1, by omega⟩ := rfl
    rw [hcast] at hHstep hGstep
    have hval_eq : H (a ⟨k.1, by omega⟩) = G (a ⟨k.1, by omega⟩) := sub_eq_zero.mp hvk
    have hslope_eq : hSlope k = gSlope k := sub_eq_zero.mp hsc
    have hGstep' : G x = G (a ⟨k.1, by omega⟩) + gSlope k * (x - a ⟨k.1, by omega⟩) := by
      simpa only [gSlope, hcast] using hGstep
    rw [hHstep, hGstep', hval_eq, hslope_eq]
  have hp_sum : ∑ i : Fin (m + 1), p i = 1 := by
    have hint_eq : ∫ x in (0 : ℝ)..1, G x =
        ∫ x in (0 : ℝ)..1, ∑ i : Fin (m + 1), p i * mountain2D (a i) x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact hHG x hx
    rw [hG_int] at hint_eq
    have hsum_int : ∫ x in (0 : ℝ)..1, ∑ i : Fin (m + 1), p i * mountain2D (a i) x =
        ∑ i : Fin (m + 1), ∫ x in (0 : ℝ)..1, p i * mountain2D (a i) x :=
      (intervalIntegral_finset_sum Finset.univ (fun i x => p i * mountain2D (a i) x)
        (fun i _ => ((continuousOn_mountain2D (ha_mem i)).const_mul (p i)).intervalIntegrable_of_Icc
          zero_le_one)).2
    rw [hsum_int] at hint_eq
    have hterm : ∀ i : Fin (m + 1), ∫ x in (0 : ℝ)..1, p i * mountain2D (a i) x = p i := fun i => by
      rw [intervalIntegral.integral_const_mul, integral_mountain2D (ha_mem i), mul_one]
    simp_rw [hterm] at hint_eq
    exact hint_eq.symm
  exact ⟨p, hp_nn, hp_sum, hHG⟩

/-! ### Uniform Piecewise-Linear Approximation & General Mountain Mixture Representation -/

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, FunLike.coe_add, Pi.add_apply, ih]

private theorem integral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) ∧
      ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hi_int := hf i (Finset.mem_insert_self i s)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨hi_int.add_measure hs_int, by rw [integral_add_measure hi_int hs_int, hs_eq]⟩

/-- For `G ∈ Conca` and `n : ℕ`, the piecewise-linear interpolant of `G` on the uniform grid
`k / (n + 1)` (`k = 0, ..., n + 1`), defined as the minimum of its secant lines. -/
private noncomputable def uniformInterp (G : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  let m := n + 1
  let a : Fin (m + 1) → ℝ := fun i => (i.1 : ℝ) / (m : ℝ)
  let s : Fin m → ℝ := fun k => (G (a k.succ) - G (a k.castSucc)) / (a k.succ - a k.castSucc)
  Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin m => G (a k.castSucc) + s k * (x - a k.castSucc))

private theorem uniformInterp_eq_secant {G : ℝ → ℝ} (hG : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) G)
    (n : ℕ) (j : Fin (n + 1)) {x : ℝ}
    (hx : x ∈ Set.Icc ((j.1 : ℝ) / ((n + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) :
    uniformInterp G n x =
      G ((j.1 : ℝ) / ((n + 1 : ℕ) : ℝ)) +
        ((G (((j.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) - G ((j.1 : ℝ) / ((n + 1 : ℕ) : ℝ))) /
          ((((j.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) - ((j.1 : ℝ) / ((n + 1 : ℕ) : ℝ)))) *
          (x - ((j.1 : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
  let m := n + 1
  let a : Fin (m + 1) → ℝ := fun i => (i.1 : ℝ) / (m : ℝ)
  let s : Fin m → ℝ := fun k => (G (a k.succ) - G (a k.castSucc)) / (a k.succ - a k.castSucc)
  let ℓ : Fin m → ℝ := fun k => G (a k.castSucc) + s k * (x - a k.castSucc)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have ha_mono : StrictMono a := fun _ _ hlt =>
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hm_pos
  have ha_mem : ∀ i : Fin (m + 1), a i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos),
      (div_le_one hm_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ i.2))⟩
  have hs_anti : ∀ k : Fin m, (hk : k.1 + 1 < m) → s ⟨k.1 + 1, hk⟩ ≤ s k := by
    intro k hk
    have hlt1 : a k.castSucc < a k.succ := ha_mono (Fin.lt_def.mpr (by simp))
    have hlt2 : a k.succ < a (⟨k.1 + 1, hk⟩ : Fin m).succ := ha_mono (Fin.lt_def.mpr (by simp))
    have heq : (⟨k.1 + 1, hk⟩ : Fin m).castSucc = k.succ := by ext; simp
    have hanti := concaveOn_secant_antitone hG (ha_mem k.castSucc)
      (ha_mem (⟨k.1 + 1, hk⟩ : Fin m).succ) hlt1 hlt2
    simpa only [s, heq] using hanti
  have hstep : ∀ k : Fin m, (hk : k.1 + 1 < m) →
      ℓ k - ℓ ⟨k.1 + 1, hk⟩ = (s k - s ⟨k.1 + 1, hk⟩) * (x - a k.succ) := by
    intro k hk
    have hne : a k.succ - a k.castSucc ≠ 0 :=
      ne_of_gt (sub_pos.mpr (ha_mono (Fin.lt_def.mpr (by simp))))
    have hval : G (a k.castSucc) + s k * (a k.succ - a k.castSucc) = G (a k.succ) := by
      dsimp only [s]; field_simp [hne]; ring
    have heq : (⟨k.1 + 1, hk⟩ : Fin m).castSucc = k.succ := by ext; simp
    dsimp only [ℓ]
    rw [heq]
    linarith
  have hle_all : ∀ k : Fin m, ℓ j ≤ ℓ k := by
    intro k
    by_cases hjk : j.1 ≤ k.1
    · have hrec : ∀ d : ℕ, (hd : j.1 + d < m) → ℓ j ≤ ℓ ⟨j.1 + d, hd⟩ := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          let k' : Fin m := ⟨j.1 + d, by omega⟩
          have hk' : k'.1 = j.1 + d := rfl
          have hst := hstep k' (by omega)
          have hs' := hs_anti k' (by omega)
          have hx_le : x ≤ a k'.succ := by
            have h1 : a j.succ ≤ a k'.succ :=
              ha_mono.monotone (Fin.le_def.mpr (by simp [hk']))
            exact le_trans hx.2 h1
          have hdiff : ℓ k' ≤ ℓ ⟨j.1 + d + 1, hd⟩ := by
            have : (s k' - s ⟨j.1 + d + 1, hd⟩) * (x - a k'.succ) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs') (sub_nonpos.mpr hx_le)
            linarith
          exact le_trans hprev hdiff
      have heq : (⟨j.1 + (k.1 - j.1), by omega⟩ : Fin m) = k := by ext; simp; omega
      rw [← heq]
      exact hrec (k.1 - j.1) (by omega)
    · push Not at hjk
      have hrec : ∀ d : ℕ, (hd : k.1 + d ≤ j.1) → ℓ ⟨k.1 + d, by omega⟩ ≤ ℓ k := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          let k' : Fin m := ⟨k.1 + d, by omega⟩
          have hk' : k'.1 = k.1 + d := rfl
          have hst := hstep k' (by omega)
          have hs' := hs_anti k' (by omega)
          have hx_ge : a k'.succ ≤ x := by
            have h1 : a k'.succ ≤ a j.castSucc :=
              ha_mono.monotone (Fin.le_def.mpr (by simp [hk']; omega))
            exact le_trans h1 hx.1
          have hdiff : ℓ ⟨k.1 + d + 1, by omega⟩ ≤ ℓ k' := by
            have : 0 ≤ (s k' - s ⟨k.1 + d + 1, by omega⟩) * (x - a k'.succ) :=
              mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hx_ge)
            linarith
          exact le_trans hdiff hprev
      have heq : (⟨k.1 + (j.1 - k.1), by omega⟩ : Fin m) = j := by ext; simp; omega
      rw [← heq]
      exact hrec (j.1 - k.1) (by omega)
  change Finset.univ.inf' Finset.univ_nonempty ℓ = ℓ j
  exact le_antisymm (Finset.inf'_le ℓ (Finset.mem_univ j))
    (Finset.le_inf' _ _ fun k _ => hle_all k)

private theorem uniformInterp_mem_props {G : ℝ → ℝ} (hG : G ∈ Conca) (n : ℕ) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (uniformInterp G n) ∧
    ContinuousOn (uniformInterp G n) (Set.Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ uniformInterp G n x) := by
  rcases (mem_conca_iff G).mp hG with ⟨hG_conc, _, hG_nn, _⟩
  let m := n + 1
  let a : Fin (m + 1) → ℝ := fun i => (i.1 : ℝ) / (m : ℝ)
  let s : Fin m → ℝ := fun k => (G (a k.succ) - G (a k.castSucc)) / (a k.succ - a k.castSucc)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have ha_mono : StrictMono a := fun _ _ hlt =>
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hm_pos
  have ha_mem : ∀ i : Fin (m + 1), a i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos),
      (div_le_one hm_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ i.2))⟩
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (uniformInterp G n) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ c1 c2 hc1 hc2 hc12 => ?_⟩
    simp only [smul_eq_mul, uniformInterp]
    refine Finset.le_inf' Finset.univ_nonempty _ fun k _ => ?_
    have hx_le := Finset.inf'_le (s := Finset.univ)
      (f := fun k : Fin m => G (a k.castSucc) + s k * (x - a k.castSucc)) (Finset.mem_univ k)
    have hy_le := Finset.inf'_le (s := Finset.univ)
      (f := fun k : Fin m => G (a k.castSucc) + s k * (y - a k.castSucc)) (Finset.mem_univ k)
    calc c1 * Finset.univ.inf' Finset.univ_nonempty
              (fun k : Fin m => G (a k.castSucc) + s k * (x - a k.castSucc)) +
            c2 * Finset.univ.inf' Finset.univ_nonempty
              (fun k : Fin m => G (a k.castSucc) + s k * (y - a k.castSucc))
        ≤ c1 * (G (a k.castSucc) + s k * (x - a k.castSucc)) +
            c2 * (G (a k.castSucc) + s k * (y - a k.castSucc)) :=
          add_le_add (mul_le_mul_of_nonneg_left hx_le hc1) (mul_le_mul_of_nonneg_left hy_le hc2)
      _ = (c1 + c2) * G (a k.castSucc) + s k * ((c1 * x + c2 * y) - (c1 + c2) * a k.castSucc) := by
          ring
      _ = G (a k.castSucc) + s k * (c1 * x + c2 * y - a k.castSucc) := by
          rw [hc12, one_mul, one_mul]
  have hcont : ContinuousOn (uniformInterp G n) (Set.Icc (0 : ℝ) 1) := by
    have hcont_inf : ∀ (t : Finset (Fin m)) (ht : t.Nonempty),
        Continuous (fun x : ℝ =>
          t.inf' ht (fun k => G (a k.castSucc) + s k * (x - a k.castSucc))) := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro ht; exact absurd ht Finset.not_nonempty_empty
      | insert i t hi ih =>
        intro ht
        by_cases hne : t.Nonempty
        · have hfun : (fun x : ℝ => (insert i t).inf' ht
              (fun k => G (a k.castSucc) + s k * (x - a k.castSucc))) =
              fun x : ℝ => min (G (a i.castSucc) + s i * (x - a i.castSucc))
                (t.inf' hne (fun k => G (a k.castSucc) + s k * (x - a k.castSucc))) := by
            funext x; exact Finset.inf'_insert hne _
          rw [hfun]
          exact (by fun_prop : Continuous fun x : ℝ =>
            G (a i.castSucc) + s i * (x - a i.castSucc)).min (ih hne)
        · obtain rfl : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          have hfun : (fun x : ℝ => (insert i (∅ : Finset (Fin m))).inf' ht
              (fun k => G (a k.castSucc) + s k * (x - a k.castSucc))) =
              fun x : ℝ => G (a i.castSucc) + s i * (x - a i.castSucc) := by
            funext x; simp
          rw [hfun]
          fun_prop
    exact (hcont_inf Finset.univ Finset.univ_nonempty).continuousOn
  have hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ uniformInterp G n x := by
    intro x hx
    have ha0 : a 0 = 0 := by simp [a]
    have ham : a (Fin.last m) = 1 := by simp [a, Fin.last, ne_of_gt hm_pos]
    obtain ⟨k, hxk⟩ := exists_partition_subinterval (Nat.succ_pos n) ha_mono
      (ha0.symm ▸ hx.1) (ham.symm ▸ hx.2)
    rw [uniformInterp_eq_secant hG_conc n k hxk]
    have hdx_pos : 0 < a k.succ - a k.castSucc := sub_pos.mpr (ha_mono (Fin.lt_def.mpr (by simp)))
    let t := (x - a k.castSucc) / (a k.succ - a k.castSucc)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxk.1) (le_of_lt hdx_pos)
    have ht1 : t ≤ 1 := (div_le_one hdx_pos).mpr (sub_le_sub_right hxk.2 _)
    have heq : G (a k.castSucc) + s k * (x - a k.castSucc) =
        (1 - t) * G (a k.castSucc) + t * G (a k.succ) := by
      dsimp only [s, t]; field_simp [ne_of_gt hdx_pos]; ring
    change 0 ≤ G (a k.castSucc) + s k * (x - a k.castSucc)
    rw [heq]
    nlinarith [hG_nn (a k.castSucc) (ha_mem k.castSucc), hG_nn (a k.succ) (ha_mem k.succ)]
  exact ⟨hconc, hcont, hnn⟩

private theorem uniformInterp_tendsto_uniformly {G : ℝ → ℝ} (hG : G ∈ Conca) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Set.Icc (0 : ℝ) 1, |uniformInterp G n x - G x| ≤ ε := by
  rcases (mem_conca_iff G).mp hG with ⟨hG_conc, hG_cont, _, _⟩
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hG_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := huc ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn x hx => ?_⟩
  let m := n + 1
  let a : Fin (m + 1) → ℝ := fun i => (i.1 : ℝ) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have ha_mono : StrictMono a := fun _ _ hlt =>
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hm_pos
  have ha0 : a 0 = 0 := by simp [a]
  have ham : a (Fin.last m) = 1 := by simp [a, Fin.last, ne_of_gt hm_pos]
  have ha_mem : ∀ i : Fin (m + 1), a i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos),
      (div_le_one hm_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ i.2))⟩
  obtain ⟨k, hxk⟩ := exists_partition_subinterval (Nat.succ_pos n) ha_mono
    (ha0.symm ▸ hx.1) (ham.symm ▸ hx.2)
  rw [uniformInterp_eq_secant hG_conc n k hxk]
  have hdx_pos : 0 < a k.succ - a k.castSucc := sub_pos.mpr (ha_mono (Fin.lt_def.mpr (by simp)))
  have hdx_eq : a k.succ - a k.castSucc = 1 / (m : ℝ) := by
    simp only [a, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
  have hdx_lt : a k.succ - a k.castSucc < δ := by
    rw [hdx_eq]
    have hle : (N : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
    calc 1 / (m : ℝ) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hle
      _ < δ := hN
  have hd1 : dist (a k.castSucc) x < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxk.1)]; linarith [hxk.2]
  have hd2 : dist (a k.succ) x < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxk.2)]; linarith [hxk.1]
  have hG1 : |G (a k.castSucc) - G x| < ε := by
    simpa [Real.dist_eq] using hdist (a k.castSucc) (ha_mem k.castSucc) x hx hd1
  have hG2 : |G (a k.succ) - G x| < ε := by
    simpa [Real.dist_eq] using hdist (a k.succ) (ha_mem k.succ) x hx hd2
  let t := (x - a k.castSucc) / (a k.succ - a k.castSucc)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxk.1) (le_of_lt hdx_pos)
  have ht1 : t ≤ 1 := (div_le_one hdx_pos).mpr (sub_le_sub_right hxk.2 _)
  have hrewrite :
      G (a k.castSucc) +
        ((G (a k.succ) - G (a k.castSucc)) / (a k.succ - a k.castSucc)) * (x - a k.castSucc) -
        G x =
      (1 - t) * (G (a k.castSucc) - G x) + t * (G (a k.succ) - G x) := by
    dsimp only [t]; field_simp [ne_of_gt hdx_pos]; ring
  change |G (a k.castSucc) +
    ((G (a k.succ) - G (a k.castSucc)) / (a k.succ - a k.castSucc)) * (x - a k.castSucc) - G x| ≤ ε
  rw [hrewrite]
  calc |(1 - t) * (G (a k.castSucc) - G x) + t * (G (a k.succ) - G x)|
      ≤ |(1 - t) * (G (a k.castSucc) - G x)| + |t * (G (a k.succ) - G x)| := abs_add_le _ _
    _ = (1 - t) * |G (a k.castSucc) - G x| + t * |G (a k.succ) - G x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    _ ≤ (1 - t) * ε + t * ε :=
        add_le_add (mul_le_mul_of_nonneg_left (le_of_lt hG1) (by linarith))
          (mul_le_mul_of_nonneg_left (le_of_lt hG2) ht0)
    _ = ε := by ring

/-- General mountain mixture representation (`arkiv_version.tex:841-861`, `eq:herytu2`):
every `G ∈ Conca` can be represented as `G(x) = ∫ s, mountain2D s x ∂μ` for all `x ∈ [0, 1]`,
where `μ` is a Borel probability measure supported on `[0, 1]`. -/
theorem mountain_mixture_representation {G : ℝ → ℝ} (hG : G ∈ Conca) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, G x = ∫ s, mountain2D s x ∂μ := by
  rcases (mem_conca_iff G).mp hG with ⟨hG_conc, hG_cont, _, hG_int⟩
  have hunif := uniformInterp_tendsto_uniformly hG
  have hI_tend : Tendsto (fun n => ∫ x in (0 : ℝ)..1, uniformInterp G n x) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have hdiff : (∫ x in (0 : ℝ)..1, uniformInterp G n x) - 1 =
        ∫ x in (0 : ℝ)..1, (uniformInterp G n x - G x) := by
      rw [intervalIntegral.integral_sub
        ((uniformInterp_mem_props hG n).2.1.intervalIntegrable_of_Icc zero_le_one)
        (hG_cont.intervalIntegrable_of_Icc zero_le_one), hG_int]
    rw [Real.dist_eq, hdiff]
    have hle : |∫ x in (0 : ℝ)..1, (uniformInterp G n x - G x)| ≤ ε / 2 := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one
        (f := fun x => uniformInterp G n x - G x)
      have h2 : ∫ x in (0 : ℝ)..1, |uniformInterp G n x - G x| ≤ ∫ _ in (0 : ℝ)..1, (ε / 2) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (((uniformInterp_mem_props hG n).2.1.sub hG_cont).abs.intervalIntegrable_of_Icc
            zero_le_one)
          (continuous_const.intervalIntegrable 0 1) fun x hx => hN n hn x hx
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h2
      exact le_trans h1 h2
    linarith
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀, (1 / 2 : ℝ) < ∫ x in (0 : ℝ)..1, uniformInterp G n x := by
    have hev := hI_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    rw [Filter.eventually_atTop] at hev
    exact hev
  let I : ℕ → ℝ := fun n => ∫ x in (0 : ℝ)..1, uniformInterp G (n + N₀) x
  have hI_pos : ∀ n, 0 < I n := fun n => lt_trans (by norm_num) (hN₀ (n + N₀) (Nat.le_add_left _ _))
  let Gn : ℕ → ℝ → ℝ := fun n x => (I n)⁻¹ * uniformInterp G (n + N₀) x
  have hGn_mem : ∀ n, Gn n ∈ Conca := by
    intro n
    obtain ⟨hconc, hcont, hnn⟩ := uniformInterp_mem_props hG (n + N₀)
    have hinv_pos : 0 < (I n)⁻¹ := inv_pos.mpr (hI_pos n)
    rw [mem_conca_iff]
    refine ⟨?_, hcont.const_mul _, fun x hx => mul_nonneg (le_of_lt hinv_pos) (hnn x hx), ?_⟩
    · refine ⟨convex_Icc 0 1, fun x hx y hy c1 c2 hc1 hc2 hc12 => ?_⟩
      simp only [smul_eq_mul, Gn]
      have h := hconc.2 hx hy hc1 hc2 hc12
      simp only [smul_eq_mul] at h
      have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hinv_pos)
      linarith
    · simp only [Gn]
      rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ (ne_of_gt (hI_pos n))]
  have hGn_tend : ∀ x ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n => Gn n x) atTop (𝓝 (G x)) := by
    intro x hx
    have hL_tend : Tendsto (fun n => uniformInterp G (n + N₀) x) atTop (𝓝 (G x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hN (n + N₀) (le_trans hn (Nat.le_add_right _ _)) x hx) (by linarith)
    have hI_shift : Tendsto I atTop (𝓝 1) :=
      hI_tend.comp (tendsto_add_atTop_nat N₀)
    have hinv_tend : Tendsto (fun n => (I n)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
      hI_shift.inv₀ one_ne_zero
    simpa [Gn] using hinv_tend.mul hL_tend
  have hrepr : ∀ n : ℕ, ∃ ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
      ∀ x ∈ Set.Icc (0 : ℝ) 1, Gn n x = ∫ s : Set.Icc (0 : ℝ) 1, mountain2D s.1 x ∂ν := by
    intro n
    let m := n + N₀ + 1
    let a : Fin (m + 1) → ℝ := fun i => (i.1 : ℝ) / (m : ℝ)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have ha_mono : StrictMono a := fun _ _ hlt =>
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hm_pos
    have ha0 : a 0 = 0 := by simp [a]
    have ham : a (Fin.last m) = 1 := by simp [a, Fin.last, ne_of_gt hm_pos]
    have ha_mem : ∀ i : Fin (m + 1), a i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos),
        (div_le_one hm_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ i.2))⟩
    have hGn_aff : ∀ k : Fin m, ∀ x ∈ Set.Icc (a k.castSucc) (a k.succ),
        Gn n x = Gn n (a k.castSucc) +
          ((Gn n (a k.succ) - Gn n (a k.castSucc)) / (a k.succ - a k.castSucc)) *
            (x - a k.castSucc) := by
      intro k x hx
      have hle : a k.castSucc ≤ a k.succ := le_of_lt (ha_mono (Fin.lt_def.mpr (by simp)))
      have hne : a k.succ - a k.castSucc ≠ 0 :=
        ne_of_gt (sub_pos.mpr (ha_mono (Fin.lt_def.mpr (by simp))))
      have h1 := uniformInterp_eq_secant hG_conc (n + N₀) k hx
      have hL0 : uniformInterp G (n + N₀) (a k.castSucc) = G (a k.castSucc) := by
        have h := uniformInterp_eq_secant hG_conc (n + N₀) k ⟨le_rfl, hle⟩
        change uniformInterp G (n + N₀) (a k.castSucc) = G (a k.castSucc) +
          (G (a k.succ) - G (a k.castSucc)) / (a k.succ - a k.castSucc) *
            (a k.castSucc - a k.castSucc) at h
        rw [h]; ring
      have hL1 : uniformInterp G (n + N₀) (a k.succ) = G (a k.succ) := by
        have h := uniformInterp_eq_secant hG_conc (n + N₀) k ⟨hle, le_rfl⟩
        change uniformInterp G (n + N₀) (a k.succ) = G (a k.castSucc) +
          (G (a k.succ) - G (a k.castSucc)) / (a k.succ - a k.castSucc) *
            (a k.succ - a k.castSucc) at h
        rw [h]; field_simp [hne]; ring
      change (I n)⁻¹ * uniformInterp G (n + N₀) x =
        (I n)⁻¹ * uniformInterp G (n + N₀) (a k.castSucc) +
          (((I n)⁻¹ * uniformInterp G (n + N₀) (a k.succ) -
              (I n)⁻¹ * uniformInterp G (n + N₀) (a k.castSucc)) /
            (a k.succ - a k.castSucc)) * (x - a k.castSucc)
      rw [h1, hL0, hL1]
      change (I n)⁻¹ * (G (a k.castSucc) +
          (G (a k.succ) - G (a k.castSucc)) / (a k.succ - a k.castSucc) * (x - a k.castSucc)) = _
      ring
    obtain ⟨p, hp_nn, hp_sum, hp_eq⟩ :=
      piecewiseLinear_mountain_representation (Nat.succ_pos (n + N₀)) ha_mono ha0 ham (hGn_mem n)
        hGn_aff
    let μ_n : Measure (Set.Icc (0 : ℝ) 1) :=
      ∑ i : Fin (m + 1), ENNReal.ofReal (p i) • Measure.dirac ⟨a i, ha_mem i⟩
    have hprob : IsProbabilityMeasure μ_n := by
      constructor
      dsimp only [μ_n]
      rw [finset_sum_measure_apply]
      have hterm : ∀ i : Fin (m + 1),
          (ENNReal.ofReal (p i) • Measure.dirac (⟨a i, ha_mem i⟩ : Set.Icc (0 : ℝ) 1)) Set.univ =
            ENNReal.ofReal (p i) := fun i => by
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp_nn i), hp_sum, ENNReal.ofReal_one]
    refine ⟨⟨μ_n, hprob⟩, fun x hx => ?_⟩
    rw [hp_eq x hx]
    change ∑ i : Fin (m + 1), p i * mountain2D (a i) x =
      ∫ s : Set.Icc (0 : ℝ) 1, mountain2D s.1 x ∂μ_n
    have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
        Integrable (fun s : Set.Icc (0 : ℝ) 1 => mountain2D s.1 x)
          (ENNReal.ofReal (p i) • Measure.dirac ⟨a i, ha_mem i⟩) := fun i _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [(integral_finset_sum_measure' Finset.univ _ _ hint_term).2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp_nn i), smul_eq_mul]
  choose ν hν using hrepr
  obtain ⟨ν_lim, _, hcp⟩ := isCompact_univ.exists_mapClusterPt
    (f := atTop) (u := ν) (by simp)
  let μ : Measure ℝ := Measure.map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) (ν_lim : Measure _)
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  have hμ_supp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
    have hempty : (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
      ext s; simp
    rw [hempty, measure_empty]
  have hIoo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, G x = ∫ s, mountain2D s x ∂μ := by
    intro x hx
    have hcont_f : Continuous (fun s : Set.Icc (0 : ℝ) 1 => mountain2D s.1 x) :=
      (continuousOn_mountain2D_param hx.1 hx.2).comp_continuous continuous_subtype_val fun s => s.2
    let f : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun s => mountain2D s.1 x, hcont_f⟩
    let Φ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) → ℝ := fun ρ => ∫ s, f s ∂ρ
    have hΦ_cont : Continuous Φ := ProbabilityMeasure.continuous_integral_continuousMap f
    have hcp_val : MapClusterPt (Φ ν_lim) atTop (Φ ∘ ν) :=
      hcp.map hΦ_cont.continuousAt tendsto_id
    have hΦ_eq : Φ ∘ ν = fun n => Gn n x := by
      funext n
      exact (hν n x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).symm
    rw [hΦ_eq] at hcp_val
    have hG_eq : Φ ν_lim = G x :=
      eq_of_nhds_neBot (ClusterPt.mono hcp_val (hGn_tend x ⟨le_of_lt hx.1, le_of_lt hx.2⟩))
    have hmeas_x : AEStronglyMeasurable (fun s => mountain2D s x) μ :=
      (measurable_mountain2D_uncurry.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    rw [← hG_eq]
    exact (integral_map (μ := (ν_lim : Measure (Set.Icc (0 : ℝ) 1)))
      measurable_subtype_coe.aemeasurable hmeas_x).symm
  have hμ_ae : ∀ᵐ s ∂μ, s ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]; exact hμ_supp
  have hu_tend_aux : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    have hcomp : (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) =
        (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) ∘ (fun k : ℕ => k + 1) := by
      funext k; simp only [Function.comp_apply]; push_cast; ring
    rw [hcomp]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have h0_eq : G 0 = ∫ s, mountain2D s 0 ∂μ := by
    let u : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
    have hu_mem : ∀ k, u k ∈ Set.Ioo (0 : ℝ) 1 := fun k =>
      ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
    have hG_lim : Tendsto (fun k => G (u k)) atTop (𝓝 (G 0)) := by
      have hnhds : Tendsto u atTop (𝓝[Set.Icc (0 : ℝ) 1] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend_aux
          (Filter.Eventually.of_forall fun k => ⟨le_of_lt (hu_mem k).1, le_of_lt (hu_mem k).2⟩)
      exact (hG_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hnhds
    have hInt_lim : Tendsto (fun k => ∫ s, mountain2D s (u k) ∂μ) atTop
        (𝓝 (∫ s, mountain2D s 0 ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
        (fun k => (measurable_mountain2D_uncurry.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (integrable_const 2) ?_ ?_
      · intro k
        filter_upwards [hμ_ae] with s hs
        rw [Real.norm_of_nonneg
          (mountain2D_nonneg hs ⟨le_of_lt (hu_mem k).1, le_of_lt (hu_mem k).2⟩)]
        exact mountain2D_le_two hs (u k)
      · filter_upwards [hμ_ae] with s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · have heq : (fun k => mountain2D 0 (u k)) = fun k => 2 * (1 - u k) := by
            funext k; exact mountain2D_zero (le_of_lt (hu_mem k).1)
          rw [heq, mountain2D_self]
          simpa [u] using (tendsto_const_nhds (x := (1 : ℝ)).sub hu_tend_aux).const_mul 2
        · have hs0' : s ≠ 0 := ne_of_gt hs0
          rw [mountain2D_at_zero (le_of_lt hs0)]; simp only [hs0', ↓reduceIte]
          have hev : ∀ᶠ k in atTop, mountain2D s (u k) = 2 * u k / s := by
            filter_upwards [hu_tend_aux.eventually (Iio_mem_nhds hs0)] with k hk
            have hle : u k ≤ s := le_of_lt hk
            rw [mountain2D_def]; simp only [hle, hs0', ↓reduceIte]
          refine Tendsto.congr' (EventuallyEq.symm hev) ?_
          simpa [u] using (hu_tend_aux.const_mul 2).div_const s
    have hfun_eq : (fun k => G (u k)) = fun k => ∫ s, mountain2D s (u k) ∂μ := by
      funext k; exact hIoo (u k) (hu_mem k)
    rw [hfun_eq] at hG_lim
    exact tendsto_nhds_unique hG_lim hInt_lim
  have h1_eq : G 1 = ∫ s, mountain2D s 1 ∂μ := by
    let v : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have hv_mem : ∀ k, v k ∈ Set.Ioo (0 : ℝ) 1 := fun k => by
      have hlt : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
      exact ⟨by linarith, by linarith⟩
    have hv_tend : Tendsto v atTop (𝓝 1) := by
      simpa [v] using tendsto_const_nhds (x := (1 : ℝ)).sub hu_tend_aux
    have hG_lim : Tendsto (fun k => G (v k)) atTop (𝓝 (G 1)) := by
      have hnhds : Tendsto v atTop (𝓝[Set.Icc (0 : ℝ) 1] 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_tend
          (Filter.Eventually.of_forall fun k => ⟨le_of_lt (hv_mem k).1, le_of_lt (hv_mem k).2⟩)
      exact (hG_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hnhds
    have hInt_lim : Tendsto (fun k => ∫ s, mountain2D s (v k) ∂μ) atTop
        (𝓝 (∫ s, mountain2D s 1 ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
        (fun k => (measurable_mountain2D_uncurry.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (integrable_const 2) ?_ ?_
      · intro k
        filter_upwards [hμ_ae] with s hs
        rw [Real.norm_of_nonneg
          (mountain2D_nonneg hs ⟨le_of_lt (hv_mem k).1, le_of_lt (hv_mem k).2⟩)]
        exact mountain2D_le_two hs (v k)
      · filter_upwards [hμ_ae] with s hs
        rcases eq_or_lt_of_le hs.2 with rfl | hs1
        · have heq : (fun k => mountain2D 1 (v k)) = fun k => 2 * v k := by
            funext k; exact mountain2D_one (le_of_lt (hv_mem k).2)
          rw [heq, mountain2D_self]
          simpa using hv_tend.const_mul 2
        · have hs1' : s ≠ 1 := ne_of_lt hs1
          rw [mountain2D_at_one (le_of_lt hs1)]; simp only [hs1', ↓reduceIte]
          have hev : ∀ᶠ k in atTop, mountain2D s (v k) = 2 * (1 - v k) / (1 - s) := by
            filter_upwards [hv_tend.eventually (Ioi_mem_nhds hs1)] with k hk
            have hnot : ¬ (v k ≤ s) := not_le.mpr hk
            rw [mountain2D_def]; simp only [hnot, hs1', ↓reduceIte]
          refine Tendsto.congr' (EventuallyEq.symm hev) ?_
          simpa using
            ((tendsto_const_nhds (x := (1 : ℝ)).sub hv_tend).const_mul 2).div_const (1 - s)
    have hfun_eq : (fun k => G (v k)) = fun k => ∫ s, mountain2D s (v k) ∂μ := by
      funext k; exact hIoo (v k) (hv_mem k)
    rw [hfun_eq] at hG_lim
    exact tendsto_nhds_unique hG_lim hInt_lim
  refine ⟨μ, hμ_prob, hμ_supp, fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · exact h0_eq
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · exact h1_eq
    · exact hIoo x ⟨hx0, hx1⟩

/-! ### Second Proof of the 2D Lower Bound (`arkiv_version.tex:834-850`) -/

/-- Second proof of the `L^2` upper bound (`arkiv_version.tex:837-850`):
for every `G ∈ Conca`, `∫ x in 0..1, (G x)^2 ≤ 4 / 3`. -/
theorem integral_sq_le_four_thirds_of_mem_conca {G : ℝ → ℝ} (hG : G ∈ Conca) :
    ∫ x in (0 : ℝ)..1, (G x) ^ 2 ≤ 4 / 3 := by
  rcases (mem_conca_iff G).mp hG with ⟨_, hG_cont, _, _⟩
  obtain ⟨μ, hμ_prob, hμ_supp, hrepr⟩ := mountain_mixture_representation hG
  have hμ_ae : ∀ᵐ s ∂μ, s ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]; exact hμ_supp
  have hInt_prod : Integrable (fun p : ℝ × ℝ => (mountain2D p.2 p.1) ^ 2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod μ) := by
    have hmeas : Measurable (fun p : ℝ × ℝ => (mountain2D p.2 p.1) ^ 2) :=
      (measurable_mountain2D_uncurry.comp measurable_swap).pow_const 2
    refine Integrable.mono' (integrable_const (4 : ℝ)) hmeas.aestronglyMeasurable ?_
    have hae_x : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun _ hx => hx
    have hae_prod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod μ),
        p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae
        ((measurableSet_Icc.preimage measurable_fst).inter
          (measurableSet_Icc.preimage measurable_snd))).mpr
        (hae_x.mono fun x hx => hμ_ae.mono fun s hs => ⟨hx, hs⟩)
    filter_upwards [hae_prod] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnn := mountain2D_nonneg hp.2 hp.1
    have hle := mountain2D_le_two hp.2 p.1
    nlinarith
  have hpointwise : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (G x) ^ 2 ≤ ∫ s, (mountain2D s x) ^ 2 ∂μ := by
    intro x hx
    have hmeas_x : Measurable (fun s => mountain2D s x) :=
      measurable_mountain2D_uncurry.comp (measurable_id.prodMk measurable_const)
    have hInt1 : Integrable (fun s => mountain2D s x) μ := by
      refine Integrable.mono' (integrable_const (2 : ℝ)) hmeas_x.aestronglyMeasurable ?_
      filter_upwards [hμ_ae] with s hs
      rw [Real.norm_of_nonneg (mountain2D_nonneg hs hx)]
      exact mountain2D_le_two hs x
    have hInt2 : Integrable (fun s => (mountain2D s x) ^ 2) μ := by
      refine Integrable.mono' (integrable_const (4 : ℝ))
        (hmeas_x.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hμ_ae] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hnn := mountain2D_nonneg hs hx
      have hle := mountain2D_le_two hs x
      nlinarith
    have hInt_mul : Integrable (fun s => (2 * G x) * mountain2D s x) μ :=
      hInt1.const_mul (2 * G x)
    have hInt_sub : Integrable (fun s => (mountain2D s x) ^ 2 - (2 * G x) * mountain2D s x) μ :=
      hInt2.sub hInt_mul
    have hnonneg : 0 ≤ ∫ s, (mountain2D s x - G x) ^ 2 ∂μ :=
      integral_nonneg fun s => sq_nonneg _
    have hexpand : ∫ s, (mountain2D s x - G x) ^ 2 ∂μ =
        (∫ s, (mountain2D s x) ^ 2 ∂μ) - (G x) ^ 2 := by
      have hfun : (fun s => (mountain2D s x - G x) ^ 2) =
          fun s => ((mountain2D s x) ^ 2 - (2 * G x) * mountain2D s x) + (G x) ^ 2 := by
        funext s; ring
      rw [hfun, integral_add hInt_sub (integrable_const ((G x) ^ 2)),
        integral_sub hInt2 hInt_mul, integral_const_mul, integral_const, smul_eq_mul,
        Measure.real, measure_univ, ENNReal.toReal_one, one_mul, ← hrepr x hx]
      ring
    linarith
  have hInt_G2 : IntegrableOn (fun x => (G x) ^ 2) (Set.Icc (0 : ℝ) 1) :=
    (hG_cont.pow 2).integrableOn_compact isCompact_Icc
  have hInt_rhs : IntegrableOn (fun x => ∫ s, (mountain2D s x) ^ 2 ∂μ) (Set.Icc (0 : ℝ) 1) :=
    hInt_prod.integral_prod_left
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  calc ∫ x in Set.Icc (0 : ℝ) 1, (G x) ^ 2
      ≤ ∫ x in Set.Icc (0 : ℝ) 1, ∫ s, (mountain2D s x) ^ 2 ∂μ :=
        setIntegral_mono_on hInt_G2 hInt_rhs measurableSet_Icc hpointwise
    _ = ∫ s, (∫ x in Set.Icc (0 : ℝ) 1, (mountain2D s x) ^ 2) ∂μ :=
        integral_integral_swap hInt_prod
    _ = ∫ _ : ℝ, (4 / 3 : ℝ) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hμ_ae] with s hs
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
        exact integral_mountain2D_sq hs
    _ = 4 / 3 := by
        rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]

/-- Second proof of the 2D lower bound (`arkiv_version.tex:834-850`):
for every `G ∈ Conca`, `1 / 3 ≤ Q2D G 2`. -/
theorem Q2D_two_ge_one_third_second_proof {G : ℝ → ℝ} (hG : G ∈ Conca) :
    (1 / 3 : ℝ) ≤ Q2D G 2 := by
  rw [Q2D_two_eq hG]
  linarith [integral_sq_le_four_thirds_of_mem_conca hG]

/-- Second proof of the 2D lower bound in terms of `tSeq 2 = 1 / 3`
(`arkiv_version.tex:834-850`): for every `G ∈ Conca`, `tSeq 2 ≤ Q2D G 2`. -/
theorem Q2D_two_ge_tSeq_two_second_proof {G : ℝ → ℝ} (hG : G ∈ Conca) :
    tSeq 2 ≤ Q2D G 2 := by
  have ht2 : tSeq 2 = 1 / 3 := by
    rw [tSeq_def]
    norm_num [Nat.factorial]
  rw [ht2]
  exact Q2D_two_ge_one_third_second_proof hG

end

end Papers.arxiv_2411_08456
