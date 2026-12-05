module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Danny Krizanc, Evangelos
   Kranakis, Oscar Morales-Ponce, "Optimal Delivery with a Faulty Drone", arXiv:2404.17711,
   https://arxiv.org/abs/2404.17711. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17711.Candidates

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Competitive Ratios of Candidate Algorithms `𝒜₀`, `𝒜₁`, and `𝒜_d`

Formalization of Lemma 2, Theorem 1,
Theorem 2, and Theorem 3 from
*Optimal Delivery with a Faulty Drone* (`arXiv:2404.17711`), together with explicit
counterexamples on the collinear boundary `y = 0` documenting the sharp hypotheses for
Lemma 2 and Theorem 1.

## Main definitions

* `Papers.arxiv_2404_17711.worstFailTimeA1`: worst-case failure time `t₁` from Theorem 2.
* `Papers.arxiv_2404_17711.worstFailTimeAd`: worst-case failure time `t_d` from Theorem 3.

## Main results

* `competitiveRatio_algA0` (Theorem 1): closed-form competitive ratio of
  `𝒜₀` under `y ≠ 0 ∨ x ≤ 0`, plus `cr_a0_counterexample_two_zero` at `(2, 0)`.
* `competitiveRatio_algA1` (Theorem 2): competitive ratio of `𝒜₁`
  outside `D(1, 1)` for all `0 ≤ y`, proved algebraically via Cauchy–Schwarz tangency.
* `competitiveRatio_algAd`, `competitiveRatio_algAd_of_mem_halfDisk`,
  `competitiveRatio_algAd_of_not_mem_halfDisk` (Theorem 3): closed-form
  competitive ratio of `𝒜_d` inside `\overline{D}(1, 1)` with `0 < x`.
* `crENN_algAd_le_crENN_algA1_iff`, `competitiveRatio_algAd_le_competitiveRatio_algA1_iff`
  (Lemma 2): equivalence under `0 < x, 0 < y`, plus
  `ad_vs_a1_counterexample_three_zero` at `(3, 0)`.
-/

public section

namespace Papers.arxiv_2404_17711

/-! ### Algebraic helper lemmas -/

private theorem cauchy_schwarz_2d (u₁ u₂ v₁ v₂ : ℝ) :
    u₁ * v₁ + u₂ * v₂ ≤ Real.sqrt (u₁ ^ 2 + u₂ ^ 2) * Real.sqrt (v₁ ^ 2 + v₂ ^ 2) := by
  by_cases hneg : u₁ * v₁ + u₂ * v₂ ≤ 0
  · exact hneg.trans (by positivity)
  · push Not at hneg
    have hsq : (u₁ * v₁ + u₂ * v₂) ^ 2 ≤ (u₁ ^ 2 + u₂ ^ 2) * (v₁ ^ 2 + v₂ ^ 2) := by
      nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁)]
    have hrhs : (Real.sqrt (u₁ ^ 2 + u₂ ^ 2) * Real.sqrt (v₁ ^ 2 + v₂ ^ 2)) ^ 2 =
        (u₁ ^ 2 + u₂ ^ 2) * (v₁ ^ 2 + v₂ ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hnn : 0 ≤ Real.sqrt (u₁ ^ 2 + u₂ ^ 2) * Real.sqrt (v₁ ^ 2 + v₂ ^ 2) := by positivity
    nlinarith

/-- Tangent upper bound for fractional ratios of the form
`(A - 2 * t) / (√((x - t)² + y²) + 1 - t)`: if the tangent slope at `t₀` dominates the
linear numerator slope on the relevant side of `t₀`, then `t₀` maximizes the ratio. -/
private theorem frac_le_of_cauchy_tangent {x y A t₀ t : ℝ}
    (hr₀_pos : 0 < Real.sqrt ((x - t₀) ^ 2 + y ^ 2))
    (hD₀ : 0 < Real.sqrt ((x - t₀) ^ 2 + y ^ 2) + 1 - t₀)
    (hDt : 0 < Real.sqrt ((x - t) ^ 2 + y ^ 2) + 1 - t)
    (hC_nn : 0 ≤ (A - 2 * t₀) / (Real.sqrt ((x - t₀) ^ 2 + y ^ 2) + 1 - t₀))
    (hslope : 0 ≤ (2 * Real.sqrt ((x - t₀) ^ 2 + y ^ 2) -
      (A - 2 * t₀) / (Real.sqrt ((x - t₀) ^ 2 + y ^ 2) + 1 - t₀) *
        (Real.sqrt ((x - t₀) ^ 2 + y ^ 2) + x - t₀)) * (t - t₀)) :
    (A - 2 * t) / (Real.sqrt ((x - t) ^ 2 + y ^ 2) + 1 - t) ≤
      (A - 2 * t₀) / (Real.sqrt ((x - t₀) ^ 2 + y ^ 2) + 1 - t₀) := by
  set r₀ := Real.sqrt ((x - t₀) ^ 2 + y ^ 2)
  set rt := Real.sqrt ((x - t) ^ 2 + y ^ 2)
  set C := (A - 2 * t₀) / (r₀ + 1 - t₀)
  rw [div_le_iff₀ hDt]
  have hr₀_sq : r₀ ^ 2 = (x - t₀) ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : (x - t₀) * (x - t) + y ^ 2 ≤ r₀ * rt := by
    have h := cauchy_schwarz_2d (x - t₀) y (x - t) y
    have hy2 : y * y = y ^ 2 := (sq y).symm
    rwa [hy2] at h
  have hcs_div : ((x - t₀) * (x - t) + y ^ 2) / r₀ ≤ rt :=
    (div_le_iff₀ hr₀_pos).mpr (by linarith)
  have hC_eq : C * (r₀ + 1 - t₀) = A - 2 * t₀ := div_mul_cancel₀ _ hD₀.ne'
  have hlin : C * (((x - t₀) * (x - t) + y ^ 2) / r₀ + 1 - t) - (A - 2 * t) =
      (2 * r₀ - C * (r₀ + x - t₀)) * (t - t₀) / r₀ := by
    have h1 : (x - t₀) * (x - t) + y ^ 2 = r₀ ^ 2 - (x - t₀) * (t - t₀) := by
      nlinarith [hr₀_sq]
    rw [h1]
    have hA : A = C * (r₀ + 1 - t₀) + 2 * t₀ := by linarith
    rw [hA]
    field_simp [hr₀_pos.ne']
    ring
  have hge0 : 0 ≤ C * (((x - t₀) * (x - t) + y ^ 2) / r₀ + 1 - t) - (A - 2 * t) := by
    rw [hlin]
    exact div_nonneg hslope hr₀_pos.le
  have hmul : C * (((x - t₀) * (x - t) + y ^ 2) / r₀ + 1 - t) ≤ C * (rt + 1 - t) :=
    mul_le_mul_of_nonneg_left (by linarith) hC_nn
  linarith

/-! ### Theorem 1: Competitive ratio of `𝒜₀` -/

/-- Theorem 1, sharp form: whenever `y ≠ 0 ∨ x ≤ 0`, the competitive
ratio of `𝒜₀` equals `(1 + √(x² + y²)) / max(1, √((x - 1)² + y²))`. -/
theorem competitiveRatio_algA0 {x y : ℝ} (hxy : y ≠ 0 ∨ x ≤ 0) :
    competitiveRatio (algA0 x y) =
      (1 + Real.sqrt (x ^ 2 + y ^ 2)) / max 1 (Real.sqrt ((x - 1) ^ 2 + y ^ 2)) := by
  have hmax : ∀ t ∈ Set.Icc (0 : ℝ) 1, crAt (algA0 x y) t ≤ crAt (algA0 x y) 1 := by
    intro t ht
    rw [crAt_eq_div, crAt_eq_div, deliveryTime_algA0_eq hxy ht,
      deliveryTime_algA0_eq hxy ⟨zero_le_one, le_rfl⟩]
    exact div_le_div_of_nonneg_left (by positivity) (optTime_pos x y 1)
      (optTime_antitone x y ht.2)
  rw [competitiveRatio_eq_of_isGreatest (algA0 x y) ⟨zero_le_one, le_rfl⟩ hmax,
    crAt_eq_div, deliveryTime_algA0_eq hxy ⟨zero_le_one, le_rfl⟩, optTime_eq_max]
  simp only [add_sub_cancel_right]

/-- Compiling Case-1 counterexample to literal Theorem 1 on the
positive horizontal ray: at `(2, 0)` (satisfying standing hypothesis `0 ≤ y`), `𝒜₀` sweeps
`\overline{ST}` en route to `S = (0, 0)` and achieves competitive ratio `1`, whereas the
formula `(1 + √(x² + y²)) / max(1, √((x - 1)² + y²))` evaluates to `3`. -/
theorem cr_a0_counterexample_two_zero :
    (0 : ℝ) ≤ 0 ∧
      competitiveRatio (algA0 2 0) = 1 ∧
      (1 + Real.sqrt ((2 : ℝ) ^ 2 + 0 ^ 2)) / max 1 (Real.sqrt ((2 - 1 : ℝ) ^ 2 + 0 ^ 2)) = 3 ∧
      competitiveRatio (algA0 2 0) ≠
        (1 + Real.sqrt ((2 : ℝ) ^ 2 + 0 ^ 2)) /
          max 1 (Real.sqrt ((2 - 1 : ℝ) ^ 2 + 0 ^ 2)) := by
  have hcr_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, crAt (algA0 2 0) t = 1 := by
    intro t ht
    rw [crAt_eq_div, deliveryTime_algA0_nonneg_axis (by norm_num) ht,
      div_self (optTime_pos 2 0 t).ne']
  have hcr : competitiveRatio (algA0 2 0) = 1 := by
    rw [competitiveRatio_eq_of_isGreatest (algA0 2 0) ⟨le_rfl, zero_le_one⟩
      (fun t ht ↦ by rw [hcr_one t ht, hcr_one 0 ⟨le_rfl, zero_le_one⟩])]
    exact hcr_one 0 ⟨le_rfl, zero_le_one⟩
  have hform :
      (1 + Real.sqrt ((2 : ℝ) ^ 2 + 0 ^ 2)) /
        max 1 (Real.sqrt ((2 - 1 : ℝ) ^ 2 + 0 ^ 2)) = 3 := by
    have h2 : Real.sqrt ((2 : ℝ) ^ 2 + 0 ^ 2) = 2 := by
      rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    have h1 : Real.sqrt ((2 - 1 : ℝ) ^ 2 + 0 ^ 2) = 1 := by
      rw [show (2 - 1 : ℝ) ^ 2 + 0 ^ 2 = 1 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    rw [h2, h1, max_self]
    norm_num
  refine ⟨le_rfl, hcr, hform, ?_⟩
  rw [hcr, hform]
  norm_num

/-! ### Theorem 3: Competitive ratio of `𝒜_d` -/

/-- Worst-case failure time `t_d` for algorithm `𝒜_d` inside `\overline{D}(1, 1)`
(from the proof of Theorem 3): `0` inside `\overline{D}(1/2, 1/2)` and
`(x(x - 1) + y²) / (2(x + √x))` outside `\overline{D}(1/2, 1/2)`. -/
noncomputable def worstFailTimeAd (x y : ℝ) : ℝ := by
  classical
  exact if point x y ∈ closedDisk (1 / 2) (1 / 2) then 0
    else (x * (x - 1) + y ^ 2) / (2 * (x + Real.sqrt x))

/-- Exact value of `worstFailTimeAd` inside `\overline{D}(1/2, 1/2)`. -/
theorem worstFailTimeAd_of_mem {x y : ℝ} (h : point x y ∈ closedDisk (1 / 2) (1 / 2)) :
    worstFailTimeAd x y = 0 := by
  classical
  unfold worstFailTimeAd
  simp only [h, ↓reduceIte]

/-- Exact value of `worstFailTimeAd` outside `\overline{D}(1/2, 1/2)`. -/
theorem worstFailTimeAd_of_not_mem {x y : ℝ} (h : point x y ∉ closedDisk (1 / 2) (1 / 2)) :
    worstFailTimeAd x y = (x * (x - 1) + y ^ 2) / (2 * (x + Real.sqrt x)) := by
  classical
  unfold worstFailTimeAd
  simp only [h, ↓reduceIte]

/-- Inside `\overline{D}(1, 1)` with `0 < x`, `0 ≤ worstFailTimeAd x y < meetPoint x y ≤ 1`. -/
theorem worstFailTimeAd_bounds {x y : ℝ}
    (hD : point x y ∈ closedDisk 1 1) (hx : 0 < x) :
    0 ≤ worstFailTimeAd x y ∧ worstFailTimeAd x y < meetPoint x y ∧
      worstFailTimeAd x y ≤ 1 := by
  have hd_pos : 0 < meetPoint x y := meetPoint_pos hx
  have hd_le : meetPoint x y ≤ 1 := (meetPoint_le_one_iff hx).mpr hD
  by_cases hhalf : point x y ∈ closedDisk (1 / 2) (1 / 2)
  · rw [worstFailTimeAd_of_mem hhalf]
    exact ⟨le_rfl, hd_pos, zero_le_one⟩
  · rw [worstFailTimeAd_of_not_mem hhalf]
    have hgt : x < x ^ 2 + y ^ 2 := by
      have hnot := (mem_closedDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).not.mp hhalf
      push Not at hnot
      nlinarith
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hden_pos : 0 < 2 * (x + Real.sqrt x) := by positivity
    have hnn : 0 ≤ (x * (x - 1) + y ^ 2) / (2 * (x + Real.sqrt x)) :=
      div_nonneg (by nlinarith) hden_pos.le
    have hlt_d : (x * (x - 1) + y ^ 2) / (2 * (x + Real.sqrt x)) < meetPoint x y := by
      rw [meetPoint_eq_div, div_lt_div_iff₀ hden_pos (by positivity)]
      nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨hnn, hlt_d, (hlt_d.le).trans hd_le⟩

/-- Distance from `(x, y)` to `(t_d, 0)` outside `\overline{D}(1/2, 1/2)` simplifies to a
rational expression in `√x` and `y`. -/
theorem dist_worstFailTimeAd_outside {x y : ℝ} (hx : 0 < x)
    (hhalf : point x y ∉ closedDisk (1 / 2) (1 / 2)) :
    Real.sqrt ((x - worstFailTimeAd x y) ^ 2 + y ^ 2) =
      (y ^ 2 + (x + Real.sqrt x) ^ 2) / (2 * (x + Real.sqrt x)) := by
  rw [worstFailTimeAd_of_not_mem hhalf]
  set s := Real.sqrt x
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hx
  have hs_sq : s ^ 2 = x := Real.sq_sqrt hx.le
  have hden_pos : 0 < 2 * (x + s) := by positivity
  have hnum_nn : 0 ≤ (y ^ 2 + (x + s) ^ 2) / (2 * (x + s)) := by positivity
  have hsq : (x - (x * (x - 1) + y ^ 2) / (2 * (x + s))) ^ 2 + y ^ 2 =
      ((y ^ 2 + (x + s) ^ 2) / (2 * (x + s))) ^ 2 := by
    field_simp [hden_pos.ne']
    rw [← hs_sq]
    ring
  rw [hsq, Real.sqrt_sq hnum_nn]

/-- Evaluation of `crAt (algAd x y hx)` at `worstFailTimeAd x y` inside `\overline{D}(1/2, 1/2)`. -/
theorem crAt_algAd_worstFailTimeAd_of_mem {x y : ℝ}
    (hD : point x y ∈ closedDisk 1 1) (hx : 0 < x)
    (hhalf : point x y ∈ closedDisk (1 / 2) (1 / 2)) :
    crAt (algAd x y hx) (worstFailTimeAd x y) =
      (x ^ 2 + y ^ 2 + x) / (x * (1 + Real.sqrt (x ^ 2 + y ^ 2))) := by
  have hb := worstFailTimeAd_bounds hD hx
  have ht_mem : worstFailTimeAd x y ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.1, hb.2.2⟩
  rw [crAt_eq_div, deliveryTime_algAd_eq hx ht_mem,
    optTime_eq_of_le_meetPoint hx hb.2.1.le]
  have hnotle : ¬(meetPoint x y ≤ worstFailTimeAd x y) := not_le.mpr hb.2.1
  simp only [hnotle, ↓reduceIte]
  rw [worstFailTimeAd_of_mem hhalf, meetPoint_eq_div]
  simp only [sub_zero, mul_zero]
  have hr : 0 < 1 + Real.sqrt (x ^ 2 + y ^ 2) := by positivity
  field_simp [hx.ne', hr.ne']
  ring

/-- Evaluation of `crAt (algAd x y hx)` at `worstFailTimeAd x y` outside
`\overline{D}(1/2, 1/2)`. -/
theorem crAt_algAd_worstFailTimeAd_of_not_mem {x y : ℝ}
    (hD : point x y ∈ closedDisk 1 1) (hx : 0 < x)
    (hhalf : point x y ∉ closedDisk (1 / 2) (1 / 2)) :
    crAt (algAd x y hx) (worstFailTimeAd x y) =
      1 + y ^ 2 / (x * (Real.sqrt x + 1) ^ 2) := by
  have hb := worstFailTimeAd_bounds hD hx
  have ht_mem : worstFailTimeAd x y ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.1, hb.2.2⟩
  rw [crAt_eq_div, deliveryTime_algAd_eq hx ht_mem,
    optTime_eq_of_le_meetPoint hx hb.2.1.le]
  have hnotle : ¬(meetPoint x y ≤ worstFailTimeAd x y) := not_le.mpr hb.2.1
  simp only [hnotle, ↓reduceIte]
  rw [dist_worstFailTimeAd_outside hx hhalf, worstFailTimeAd_of_not_mem hhalf, meetPoint_eq_div]
  set s := Real.sqrt x
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hx
  have hs_sq : s ^ 2 = x := Real.sq_sqrt hx.le
  have hden1 : 0 < 2 * (x + s) := by positivity
  have hden2 : 0 < x * (s + 1) ^ 2 := by positivity
  have hopt_eq : (y ^ 2 + (x + s) ^ 2) / (2 * (x + s)) + 1 -
      (x * (x - 1) + y ^ 2) / (2 * (x + s)) = s + 1 := by
    field_simp [hden1.ne']
    rw [← hs_sq]
    ring
  rw [hopt_eq]
  have hs1_pos : 0 < s + 1 := by positivity
  rw [div_eq_iff hs1_pos.ne']
  field_simp [hx.ne', hden1.ne', hden2.ne']
  rw [← hs_sq]
  ring

/-- Pointwise optimality of `worstFailTimeAd x y` for `algAd x y hx`. -/
theorem crAt_algAd_le_worstFailTimeAd {x y t : ℝ}
    (hD : point x y ∈ closedDisk 1 1) (hx : 0 < x) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    crAt (algAd x y hx) t ≤ crAt (algAd x y hx) (worstFailTimeAd x y) := by
  have hb := worstFailTimeAd_bounds hD hx
  by_cases hdt : meetPoint x y ≤ t
  · rw [crAt_eq_div, deliveryTime_algAd_eq hx ht]
    simp only [hdt, ↓reduceIte]
    have hle1 : 1 / optTime x y t ≤ 1 := (div_le_one (optTime_pos x y t)).mpr (one_le_optTime x y t)
    exact hle1.trans (one_le_crAt (algAd x y hx) ⟨hb.1, hb.2.2⟩)
  · push Not at hdt
    rw [crAt_eq_div, deliveryTime_algAd_eq hx ht, optTime_eq_of_le_meetPoint hx hdt.le]
    simp only [not_le.mpr hdt, ↓reduceIte]
    have hdt' : 0 < Real.sqrt ((x - t) ^ 2 + y ^ 2) + 1 - t := by
      rw [← optTime_eq_of_le_meetPoint hx hdt.le]
      exact optTime_pos x y t
    by_cases hhalf : point x y ∈ closedDisk (1 / 2) (1 / 2)
    · have ht0 : worstFailTimeAd x y = 0 := worstFailTimeAd_of_mem hhalf
      rw [ht0, crAt_eq_div, deliveryTime_algAd_eq hx ⟨le_rfl, zero_le_one⟩,
        optTime_eq_of_le_meetPoint hx (meetPoint_pos hx).le]
      simp only [not_le.mpr (meetPoint_pos hx), ↓reduceIte]
      have hr0_pos : 0 < Real.sqrt ((x - 0) ^ 2 + y ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [sq_nonneg y])
      have hD0 : 0 < Real.sqrt ((x - 0) ^ 2 + y ^ 2) + 1 - 0 := by linarith
      have hC_nn : 0 ≤ (2 * meetPoint x y + 1 - 2 * 0) /
          (Real.sqrt ((x - 0) ^ 2 + y ^ 2) + 1 - 0) :=
        div_nonneg (by linarith [meetPoint_pos (y := y) hx]) hD0.le
      refine frac_le_of_cauchy_tangent hr0_pos hD0 hdt' hC_nn ?_
      have hdisk : x ^ 2 + y ^ 2 ≤ x := by
        have := (mem_closedDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hhalf
        nlinarith
      set r := Real.sqrt (x ^ 2 + y ^ 2)
      have hr_eq : Real.sqrt ((x - 0) ^ 2 + y ^ 2) = r := by simp [r]
      rw [hr_eq]
      have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
      have hx_le_r : x ≤ r := by
        calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx.le).symm
          _ ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
      have hr_pos : 0 < r := lt_of_lt_of_le hx hx_le_r
      have hnum_ge : 0 ≤ 2 * r - (2 * meetPoint x y + 1 - 2 * 0) / (r + 1 - 0) * (r + x - 0) := by
        have h1 : 0 < r + 1 := by positivity
        have hy2 : y ^ 2 = r ^ 2 - x ^ 2 := by linarith
        have h2 : 2 * r - (2 * meetPoint x y + 1 - 2 * 0) / (r + 1 - 0) * (r + x - 0) =
            (r - x) * (x - r ^ 2) / (x * (r + 1)) := by
          rw [meetPoint_eq_div]
          field_simp [hx.ne', h1.ne']
          rw [hy2]
          ring
        rw [h2]
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      exact mul_nonneg hnum_ge (by linarith [ht.1])
    · set td := worstFailTimeAd x y
      rw [crAt_eq_div, deliveryTime_algAd_eq hx ⟨hb.1, hb.2.2⟩,
        optTime_eq_of_le_meetPoint hx hb.2.1.le]
      simp only [not_le.mpr hb.2.1, ↓reduceIte]
      have hr_eq : Real.sqrt ((x - td) ^ 2 + y ^ 2) =
          (y ^ 2 + (x + Real.sqrt x) ^ 2) / (2 * (x + Real.sqrt x)) :=
        dist_worstFailTimeAd_outside hx hhalf
      set s := Real.sqrt x
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hx
      have hs_sq : s ^ 2 = x := Real.sq_sqrt hx.le
      have hden_pos : 0 < 2 * (x + s) := by positivity
      have hr0_pos : 0 < Real.sqrt ((x - td) ^ 2 + y ^ 2) := by
        rw [hr_eq]; positivity
      have hD0 : 0 < Real.sqrt ((x - td) ^ 2 + y ^ 2) + 1 - td := by
        rw [← optTime_eq_of_le_meetPoint hx hb.2.1.le]
        exact optTime_pos x y td
      have hC_nn : 0 ≤ (2 * meetPoint x y + 1 - 2 * td) /
          (Real.sqrt ((x - td) ^ 2 + y ^ 2) + 1 - td) :=
        div_nonneg (by linarith [hb.2.1]) hD0.le
      refine frac_le_of_cauchy_tangent hr0_pos hD0 hdt' hC_nn ?_
      have hzero : 2 * Real.sqrt ((x - td) ^ 2 + y ^ 2) -
          (2 * meetPoint x y + 1 - 2 * td) / (Real.sqrt ((x - td) ^ 2 + y ^ 2) + 1 - td) *
            (Real.sqrt ((x - td) ^ 2 + y ^ 2) + x - td) = 0 := by
        rw [hr_eq, show td = (x * (x - 1) + y ^ 2) / (2 * (x + s)) from
          worstFailTimeAd_of_not_mem hhalf, meetPoint_eq_div]
        have hopt_s : (y ^ 2 + (x + s) ^ 2) / (2 * (x + s)) + 1 -
            (x * (x - 1) + y ^ 2) / (2 * (x + s)) = s + 1 := by
          field_simp [hden_pos.ne']
          rw [← hs_sq]
          ring
        rw [hopt_s]
        have hs1_pos : 0 < s + 1 := by positivity
        field_simp [hx.ne', hden_pos.ne', hs1_pos.ne']
        rw [← hs_sq]
        ring
      rw [hzero, zero_mul]

/-- `competitiveRatio (algAd x y hx)` equals `crAt (algAd x y hx) (worstFailTimeAd x y)`. -/
theorem competitiveRatio_algAd_eq_crAt {x y : ℝ}
    (hD : point x y ∈ closedDisk 1 1) (hx : 0 < x) :
    competitiveRatio (algAd x y hx) = crAt (algAd x y hx) (worstFailTimeAd x y) := by
  have hb := worstFailTimeAd_bounds hD hx
  exact competitiveRatio_eq_of_isGreatest (algAd x y hx) ⟨hb.1, hb.2.2⟩
    (fun t ht ↦ crAt_algAd_le_worstFailTimeAd hD hx ht)

/-- Theorem 3, first branch: inside `\overline{D}(1/2, 1/2)` with `0 < x`. -/
theorem competitiveRatio_algAd_of_mem_halfDisk {x y : ℝ}
    (hD : point x y ∈ closedDisk 1 1) (hx : 0 < x)
    (hhalf : point x y ∈ closedDisk (1 / 2) (1 / 2)) :
    competitiveRatio (algAd x y hx) =
      (x ^ 2 + y ^ 2 + x) / (x * (1 + Real.sqrt (x ^ 2 + y ^ 2))) := by
  rw [competitiveRatio_algAd_eq_crAt hD hx, crAt_algAd_worstFailTimeAd_of_mem hD hx hhalf]

/-- Theorem 3, second branch: in
`\overline{D}(1, 1) \ \overline{D}(1/2, 1/2)`. -/
theorem competitiveRatio_algAd_of_not_mem_halfDisk {x y : ℝ}
    (hD : point x y ∈ closedDisk 1 1) (hx : 0 < x)
    (hhalf : point x y ∉ closedDisk (1 / 2) (1 / 2)) :
    competitiveRatio (algAd x y hx) = 1 + y ^ 2 / (x * (Real.sqrt x + 1) ^ 2) := by
  rw [competitiveRatio_algAd_eq_crAt hD hx, crAt_algAd_worstFailTimeAd_of_not_mem hD hx hhalf]

/-- Theorem 3, unified piecewise closed form for every
`(x, y) ∈ \overline{D}(1, 1)` with `0 < x` (equivalently `(x, y) ≠ (0, 0)`). -/
theorem competitiveRatio_algAd {x y : ℝ}
    (hD : point x y ∈ closedDisk 1 1) (hx : 0 < x) :
    competitiveRatio (algAd x y hx) =
      if Real.sqrt ((x - 1 / 2) ^ 2 + y ^ 2) ≤ 1 / 2 then
        (x ^ 2 + y ^ 2 + x) / (x * (1 + Real.sqrt (x ^ 2 + y ^ 2)))
      else
        1 + y ^ 2 / (x * (Real.sqrt x + 1) ^ 2) := by
  split_ifs with h
  · exact competitiveRatio_algAd_of_mem_halfDisk hD hx
      ((mem_closedDisk_iff x y (1 / 2) (1 / 2)).mpr h)
  · exact competitiveRatio_algAd_of_not_mem_halfDisk hD hx
      ((mem_closedDisk_iff x y (1 / 2) (1 / 2)).not.mpr h)

/-! ### Theorem 2: Competitive ratio of `𝒜₁` -/

/-- Worst-case failure time `t₁` from Theorem 2. -/
noncomputable def worstFailTimeA1 (x y : ℝ) : ℝ :=
  let z₁ := Real.sqrt ((x - 1) ^ 2 + y ^ 2)
  if x = 1 then 1 - 3 * y / 4
  else (x ^ 2 + y ^ 2 + z₁ * (1 - x) - 1 -
    z₁ * Real.sqrt (x * (x + z₁ - 2) + y ^ 2 - z₁ + 1)) / (2 * (x - 1))

/-- Exact value of `worstFailTimeA1` on the vertical line `x = 1`. -/
theorem worstFailTimeA1_one (y : ℝ) : worstFailTimeA1 1 y = 1 - 3 * y / 4 := by
  unfold worstFailTimeA1
  simp only [↓reduceIte]

/-- Unified conjugate representation of `1 - worstFailTimeA1 x y` valid for both `x = 1`
and `x ≠ 1` whenever `0 ≤ y` and `(x, y) ∉ D(1, 1)`. -/
private theorem one_sub_worstFailTimeA1_eq {x y : ℝ} (hy : 0 ≤ y)
    (hD : point x y ∉ openDisk 1 1) :
    let a := x - 1
    let z₁ := Real.sqrt (a ^ 2 + y ^ 2)
    let w := Real.sqrt (z₁ * (z₁ + a))
    1 - worstFailTimeA1 x y = z₁ * (3 * z₁ - a) / (2 * (w + z₁ - a)) ∧
      0 < w + z₁ - a ∧
      0 < 1 - worstFailTimeA1 x y := by
  intro a z₁ w
  have hz₁_ge : 1 ≤ z₁ := by
    have := (mem_openDisk_iff x y 1 1).not.mp hD
    push Not at this
    exact this
  have hz₁_pos : 0 < z₁ := lt_of_lt_of_le zero_lt_one hz₁_ge
  have hz₁_sq : z₁ ^ 2 = a ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have ha_le : a ≤ z₁ := by
    have : a ^ 2 ≤ z₁ ^ 2 := by nlinarith [sq_nonneg y]
    nlinarith
  have ha_ge : -z₁ ≤ a := by
    have : a ^ 2 ≤ z₁ ^ 2 := by nlinarith [sq_nonneg y]
    nlinarith
  have hw_nn : 0 ≤ w := Real.sqrt_nonneg _
  have hw_sq : w ^ 2 = z₁ * (z₁ + a) := Real.sq_sqrt (by nlinarith)
  have hden_pos : 0 < w + z₁ - a := by
    rcases eq_or_lt_of_le ha_le with hEq | hLt
    · have hw_pos : 0 < w := Real.sqrt_pos.mpr (by nlinarith)
      linarith
    · linarith
  have hu_pos : 0 < z₁ * (3 * z₁ - a) / (2 * (w + z₁ - a)) :=
    div_pos (mul_pos hz₁_pos (by linarith)) (by positivity)
  have heq : 1 - worstFailTimeA1 x y = z₁ * (3 * z₁ - a) / (2 * (w + z₁ - a)) := by
    unfold worstFailTimeA1
    dsimp only
    by_cases hx1 : x = 1
    · simp only [hx1, ↓reduceIte]
      have ha0 : a = 0 := by simp [a, hx1]
      have hz₁_y : z₁ = y := by
        simp only [z₁, ha0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        exact Real.sqrt_sq hy
      have hw_y : w = y := by
        simp only [w, ha0, add_zero, hz₁_y]
        rw [← sq, Real.sqrt_sq hy]
      rw [ha0, hz₁_y, hw_y]
      have hy_pos : 0 < y := by linarith
      field_simp [hy_pos.ne']
      ring
    · simp only [hx1, ↓reduceIte]
      have ha_ne : a ≠ 0 := sub_ne_zero.mpr hx1
      have hrad : x * (x + z₁ - 2) + y ^ 2 - z₁ + 1 = z₁ * (z₁ + a) := by
        have hx_eq : x = a + 1 := by simp [a]
        rw [hx_eq]
        nlinarith [hz₁_sq]
      rw [show Real.sqrt ((x - 1) ^ 2 + y ^ 2) = z₁ from rfl, hrad]
      rw [show Real.sqrt (z₁ * (z₁ + a)) = w from rfl]
      rw [show x - 1 = a from rfl]
      have h1x : 1 - x = -a := by simp [a]
      have hxy_sq : x ^ 2 + y ^ 2 - 1 = z₁ ^ 2 + 2 * a := by
        have hx_eq : x = a + 1 := by simp [a]
        rw [hx_eq]
        nlinarith [hz₁_sq]
      field_simp [ha_ne, hden_pos.ne']
      nlinarith [hxy_sq, hw_sq, h1x]
  exact ⟨heq, hden_pos, heq ▸ hu_pos⟩

/-- Outside `D(1, 1)` with `0 ≤ y`, `worstFailTimeA1 x y < 1`. -/
theorem worstFailTimeA1_lt_one {x y : ℝ} (hy : 0 ≤ y) (hD : point x y ∉ openDisk 1 1) :
    worstFailTimeA1 x y < 1 := by
  have h := (one_sub_worstFailTimeA1_eq hy hD).2.2
  linarith

/-- Outside `D(1, 1)` with `0 ≤ y`, `max (worstFailTimeA1 x y) 0 ∈ [0, 1]`. -/
theorem max_worstFailTimeA1_mem_Icc {x y : ℝ} (hy : 0 ≤ y) (hD : point x y ∉ openDisk 1 1) :
    max (worstFailTimeA1 x y) 0 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_right _ _, max_le (worstFailTimeA1_lt_one hy hD).le zero_le_one⟩

/-- Theorem 2: for every `(x, y) ∉ D(1, 1)` with `0 ≤ y`,
the competitive ratio of `𝒜₁` is attained at `max(t₁, 0)`. -/
theorem competitiveRatio_algA1 {x y : ℝ} (hy : 0 ≤ y) (hD : point x y ∉ openDisk 1 1) :
    competitiveRatio (algA1 x y) = crAt (algA1 x y) (max (worstFailTimeA1 x y) 0) := by
  have htstar_mem := max_worstFailTimeA1_mem_Icc hy hD
  refine competitiveRatio_eq_of_isGreatest (algA1 x y) htstar_mem fun t ht ↦ ?_
  by_cases hneg_axis : y = 0 ∧ x ≤ 0
  · rcases hneg_axis with ⟨rfl, hx0⟩
    rw [crAt_eq_div, crAt_eq_div,
      deliveryTime_algA1_nonpos_axis hx0 ht,
      deliveryTime_algA1_nonpos_axis hx0 htstar_mem,
      div_self (optTime_pos x 0 t).ne',
      div_self (optTime_pos x 0 _).ne']
  · have hxy : y ≠ 0 ∨ 1 ≤ x := by
      by_cases hy0 : y = 0
      · right
        have hnot := (mem_openDisk_iff x y 1 1).not.mp hD
        push Not at hnot
        rw [hy0] at hnot
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          Real.sqrt_sq_eq_abs] at hnot
        have hxpos : 0 < x := lt_of_not_ge fun hle ↦ hneg_axis ⟨hy0, hle⟩
        rcases abs_cases (x - 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      · exact Or.inl hy0
    set t₁ := worstFailTimeA1 x y
    set tstar := max t₁ 0
    set a := x - 1
    set z₁ := Real.sqrt (a ^ 2 + y ^ 2)
    set w := Real.sqrt (z₁ * (z₁ + a))
    set uPlus := 1 - t₁
    have hconj := one_sub_worstFailTimeA1_eq hy hD
    have hu_eq : uPlus = z₁ * (3 * z₁ - a) / (2 * (w + z₁ - a)) := hconj.1
    have hden_pos : 0 < w + z₁ - a := hconj.2.1
    have hu_pos : 0 < uPlus := hconj.2.2
    have hz₁_ge : 1 ≤ z₁ := by
      have := (mem_openDisk_iff x y 1 1).not.mp hD
      push Not at this
      exact this
    have hz₁_pos : 0 < z₁ := lt_of_lt_of_le zero_lt_one hz₁_ge
    have hz₁_sq : z₁ ^ 2 = a ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have ha_le : a ≤ z₁ := by
      have : a ^ 2 ≤ z₁ ^ 2 := by nlinarith [sq_nonneg y]
      nlinarith
    have ha_ge : -z₁ ≤ a := by
      have : a ^ 2 ≤ z₁ ^ 2 := by nlinarith [sq_nonneg y]
      nlinarith
    have hw_nn : 0 ≤ w := Real.sqrt_nonneg _
    have hw_sq : w ^ 2 = z₁ * (z₁ + a) := Real.sq_sqrt (by nlinarith)
    have hlin_u : (2 * z₁ ^ 2 - a * z₁) + (2 * a - z₁) * uPlus =
        z₁ * (w * (4 * z₁ - 2 * a + w) / (2 * (w + z₁ - a))) := by
      rw [hu_eq]
      field_simp [hden_pos.ne']
      nlinarith only [hw_sq]
    have hru_eq : Real.sqrt ((a + uPlus) ^ 2 + y ^ 2) =
        w * (4 * z₁ - 2 * a + w) / (2 * (w + z₁ - a)) := by
      have hrhs_nn : 0 ≤ w * (4 * z₁ - 2 * a + w) / (2 * (w + z₁ - a)) :=
        div_nonneg (mul_nonneg hw_nn (by linarith)) (by positivity)
      have hsq : (a + uPlus) ^ 2 + y ^ 2 =
          (w * (4 * z₁ - 2 * a + w) / (2 * (w + z₁ - a))) ^ 2 := by
        rw [hu_eq]
        field_simp [hden_pos.ne']
        have hy2 : y ^ 2 = z₁ ^ 2 - a ^ 2 := by linarith
        rw [hy2]
        nlinarith only [hw_sq]
      rw [hsq, Real.sqrt_sq hrhs_nn]
    have hGu : (2 * z₁ ^ 2 - a * z₁) + (2 * a - z₁) * uPlus -
        z₁ * Real.sqrt ((a + uPlus) ^ 2 + y ^ 2) = 0 := by
      rw [hru_eq, hlin_u, sub_self]
    rw [crAt_eq_div, crAt_eq_div,
      deliveryTime_algA1_eq_outside hD hxy ht,
      deliveryTime_algA1_eq_outside hD hxy htstar_mem,
      optTime_eq_of_not_mem_openDisk hD ht,
      optTime_eq_of_not_mem_openDisk hD htstar_mem]
    have hnum_eq : ∀ s : ℝ, Real.sqrt ((x - 1) ^ 2 + y ^ 2) + 2 * (1 - s) = (z₁ + 2) - 2 * s := by
      intro s; dsimp only [z₁, a]; ring
    rw [hnum_eq t, hnum_eq tstar]
    have hrstar_pos : 0 < Real.sqrt ((x - tstar) ^ 2 + y ^ 2) := by
      apply Real.sqrt_pos.mpr
      rcases hxy with hy_ne | hx_ge
      · positivity
      · have hx2 : 2 ≤ x ∨ y ≠ 0 := by
          by_cases hy0 : y = 0
          · left
            rw [hy0] at hz₁_sq
            nlinarith [hz₁_ge, hx_ge]
          · exact Or.inr hy0
        rcases hx2 with hx2 | hy_ne
        · have htstar_le : tstar ≤ 1 := htstar_mem.2
          have : 0 < (x - tstar) ^ 2 := by nlinarith
          linarith [sq_nonneg y]
        · positivity
    have hDstar_pos : 0 < Real.sqrt ((x - tstar) ^ 2 + y ^ 2) + 1 - tstar := by
      rw [← optTime_eq_of_not_mem_openDisk hD htstar_mem]
      exact optTime_pos x y tstar
    have hDt_pos : 0 < Real.sqrt ((x - t) ^ 2 + y ^ 2) + 1 - t := by
      rw [← optTime_eq_of_not_mem_openDisk hD ht]
      exact optTime_pos x y t
    have hC_nn : 0 ≤ ((z₁ + 2) - 2 * tstar) /
        (Real.sqrt ((x - tstar) ^ 2 + y ^ 2) + 1 - tstar) :=
      div_nonneg (by linarith [htstar_mem.2]) hDstar_pos.le
    refine frac_le_of_cauchy_tangent hrstar_pos hDstar_pos hDt_pos hC_nn ?_
    have hG_link : ∀ s : ℝ, 0 < Real.sqrt ((x - s) ^ 2 + y ^ 2) + 1 - s →
        2 * Real.sqrt ((x - s) ^ 2 + y ^ 2) -
          ((z₁ + 2) - 2 * s) / (Real.sqrt ((x - s) ^ 2 + y ^ 2) + 1 - s) *
            (Real.sqrt ((x - s) ^ 2 + y ^ 2) + x - s) =
          ((2 * z₁ ^ 2 - a * z₁) + (2 * a - z₁) * (1 - s) -
            z₁ * Real.sqrt ((a + (1 - s)) ^ 2 + y ^ 2)) /
            (Real.sqrt ((x - s) ^ 2 + y ^ 2) + 1 - s) := by
      intro s hDs
      have hxs : x - s = a + (1 - s) := by simp [a]
      have hy2 : y ^ 2 = z₁ ^ 2 - a ^ 2 := by linarith
      set rs := Real.sqrt ((x - s) ^ 2 + y ^ 2)
      have hrs_sq : rs ^ 2 = (a + (1 - s)) ^ 2 + (z₁ ^ 2 - a ^ 2) := by
        rw [Real.sq_sqrt (by positivity), hxs, hy2]
      rw [← hxs]
      field_simp [hDs.ne']
      rw [show rs + x - s = rs + (a + (1 - s)) by linarith [hxs]]
      have hLHS : 2 * rs * (rs + 1 - s) - (z₁ + 2 - 2 * s) * (rs + (a + (1 - s))) =
          2 * rs ^ 2 - z₁ * rs - (z₁ + 2 - 2 * s) * (a + (1 - s)) := by ring
      rw [hLHS, hrs_sq]
      ring
    rw [hG_link tstar hDstar_pos]
    by_cases ht1_pos : 0 ≤ t₁
    · have hts : tstar = t₁ := max_eq_left ht1_pos
      have h1ts : 1 - tstar = uPlus := by rw [hts]
      rw [h1ts, hGu, zero_div, zero_mul]
    · push Not at ht1_pos
      have hts : tstar = 0 := max_eq_right ht1_pos.le
      rw [hts, sub_zero]
      have hu_gt1 : 1 < uPlus := by simp only [uPlus]; linarith
      set θ := 1 / uPlus
      have hθ_pos : 0 < θ := div_pos zero_lt_one hu_pos
      have hθ_lt1 : θ < 1 := (div_lt_one hu_pos).mpr hu_gt1
      have hvec : point (a + 1) y = (1 - θ) • point a y + θ • point (a + uPlus) y := by
        rw [affine_point]
        congr 1
        · dsimp only [θ]; field_simp [hu_pos.ne']; ring
        · ring
      have hnorm_pt : ∀ u : ℝ, ‖point u y‖ = Real.sqrt (u ^ 2 + y ^ 2) := by
        intro u
        have := dist_point u y 0 0
        rw [dist_eq_norm] at this
        have hp0 : point 0 0 = (0 : Plane) :=
          ((eq_point_iff (0 : Plane) 0 0).mpr ⟨by simp, by simp⟩).symm
        simpa [hp0] using this
      have hconv : Real.sqrt ((a + 1) ^ 2 + y ^ 2) ≤
          (1 - θ) * z₁ + θ * Real.sqrt ((a + uPlus) ^ 2 + y ^ 2) := by
        calc Real.sqrt ((a + 1) ^ 2 + y ^ 2) = ‖point (a + 1) y‖ := (hnorm_pt (a + 1)).symm
          _ = ‖(1 - θ) • point a y + θ • point (a + uPlus) y‖ := by rw [hvec]
          _ ≤ ‖(1 - θ) • point a y‖ + ‖θ • point (a + uPlus) y‖ := norm_add_le _ _
          _ = (1 - θ) * ‖point a y‖ + θ * ‖point (a + uPlus) y‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg hθ_pos.le]
          _ = (1 - θ) * z₁ + θ * Real.sqrt ((a + uPlus) ^ 2 + y ^ 2) := by
              rw [hnorm_pt a, hnorm_pt (a + uPlus)]
      have hG0 : 0 ≤ (2 * z₁ ^ 2 - a * z₁) - z₁ * z₁ := by
        rw [show (2 * z₁ ^ 2 - a * z₁) - z₁ * z₁ = z₁ * (z₁ - a) by ring]
        exact mul_nonneg hz₁_pos.le (sub_nonneg.mpr ha_le)
      have hG1 : 0 ≤ (2 * z₁ ^ 2 - a * z₁) + (2 * a - z₁) * 1 -
          z₁ * Real.sqrt ((a + 1) ^ 2 + y ^ 2) := by
        have hlin_comb : (2 * z₁ ^ 2 - a * z₁) + (2 * a - z₁) * 1 =
            (1 - θ) * (2 * z₁ ^ 2 - a * z₁) +
              θ * ((2 * z₁ ^ 2 - a * z₁) + (2 * a - z₁) * uPlus) := by
          dsimp only [θ]; field_simp [hu_pos.ne']; ring
        have hconv_mul : z₁ * Real.sqrt ((a + 1) ^ 2 + y ^ 2) ≤
            (1 - θ) * (z₁ * z₁) + θ * (z₁ * Real.sqrt ((a + uPlus) ^ 2 + y ^ 2)) := by
          have h1 := mul_le_mul_of_nonneg_left hconv hz₁_pos.le
          linarith
        have hterm1 : 0 ≤ (1 - θ) * ((2 * z₁ ^ 2 - a * z₁) - z₁ * z₁) :=
          mul_nonneg (by linarith [hθ_lt1]) hG0
        have hterm2 : θ * ((2 * z₁ ^ 2 - a * z₁) + (2 * a - z₁) * uPlus -
            z₁ * Real.sqrt ((a + uPlus) ^ 2 + y ^ 2)) = 0 := by
          rw [hGu, mul_zero]
        linarith
      exact mul_nonneg (div_nonneg hG1 (by linarith [Real.sqrt_nonneg ((x - 0) ^ 2 + y ^ 2)]))
        (by linarith [ht.1])

/-! ### Lemma 2: Comparison of `𝒜_d` and `𝒜₁` -/

/-- Algebraic bridge identity behind Lemma 2:
`x² * ((2 * d - 1)² - z₁²) = y² * ((x - 1)² + y² - 1)`. -/
private theorem two_meetPoint_sub_one_sq_sub {x y : ℝ} (hx : 0 < x) :
    x ^ 2 * ((2 * meetPoint x y - 1) ^ 2 - ((x - 1) ^ 2 + y ^ 2)) =
      y ^ 2 * ((x - 1) ^ 2 + y ^ 2 - 1) := by
  rw [meetPoint_eq_div]
  field_simp [hx.ne']
  ring

/-- Backward direction of Lemma 2: inside `\overline{D}(1, 1)` with
`0 < x` (and arbitrary `y ∈ ℝ`), `𝒜_d` dominates `𝒜₁`. -/
theorem crENN_algAd_le_crENN_algA1_of_mem_closedDisk {x y : ℝ}
    (hx : 0 < x) (hD : point x y ∈ closedDisk 1 1) :
    crENN (algAd x y hx) ≤ crENN (algA1 x y) := by
  refine crENN_le_of_pointwise fun t ht ↦ ?_
  by_cases hy0 : y = 0
  · subst hy0
    have hd_le : meetPoint x 0 ≤ 1 := (meetPoint_le_one_iff hx).mpr hD
    have hd_eq : meetPoint x 0 = x / 2 := meetPoint_zero_snd hx
    have hcr_one : crAt (algAd x 0 hx) t = 1 := by
      rw [crAt_eq_div, deliveryTime_algAd_eq hx ht]
      split_ifs with hdt
      · have hopt1 : optTime x 0 t = 1 := by
          rw [optTime_eq_max, max_eq_left_iff]
          have hdist : Real.sqrt ((x - t) ^ 2 + 0 ^ 2) = |x - t| := by
            simp [Real.sqrt_sq_eq_abs]
          rw [hdist]
          rcases abs_cases (x - t) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [hd_eq, hdt]
        rw [hopt1, div_one]
      · push Not at hdt
        rw [optTime_eq_of_le_meetPoint hx hdt.le]
        have hdist : Real.sqrt ((x - t) ^ 2 + 0 ^ 2) = x - t := by
          simp [Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith [hd_eq] : 0 ≤ x - t)]
        rw [hdist, hd_eq]
        have hpos : 0 < x - t + 1 - t := by linarith [ht.2, hd_eq]
        have hnum : 2 * (x / 2) + 1 - 2 * t = x - t + 1 - t := by ring
        rw [hnum, div_self hpos.ne']
    rw [hcr_one]
    exact one_le_crAt (algA1 x 0) ht
  · rw [crAt_eq_div, crAt_eq_div]
    apply div_le_div_of_nonneg_right _ (optTime_pos x y t).le
    rw [deliveryTime_algAd_eq hx ht, deliveryTime_algA1_eq (Or.inl hy0) ht]
    split_ifs with hdt
    · exact le_max_left _ _
    · apply le_trans _ (le_max_right _ _)
      have hsq_le : (x - 1) ^ 2 + y ^ 2 ≤ 1 := by
        simpa using (mem_closedDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)).mp hD
      have hid := two_meetPoint_sub_one_sq_sub (y := y) hx
      have hdiff_le : (2 * meetPoint x y - 1) ^ 2 ≤ (x - 1) ^ 2 + y ^ 2 := by
        nlinarith [sq_pos_of_pos hx, sq_nonneg y]
      have hle_z : 2 * meetPoint x y - 1 ≤ Real.sqrt ((x - 1) ^ 2 + y ^ 2) := by
        calc 2 * meetPoint x y - 1
            ≤ |2 * meetPoint x y - 1| := le_abs_self _
          _ = Real.sqrt ((2 * meetPoint x y - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt ((x - 1) ^ 2 + y ^ 2) := Real.sqrt_le_sqrt hdiff_le
      linarith

/-- Lemma 2, sharp form in `ℝ≥0∞`: for `0 < x` and `0 < y`,
`CR_{𝒜_d} ≤ CR_{𝒜₁}` if and only if `(x, y) ∈ \overline{D}(1, 1)`. -/
theorem crENN_algAd_le_crENN_algA1_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    crENN (algAd x y hx) ≤ crENN (algA1 x y) ↔ point x y ∈ closedDisk 1 1 := by
  constructor
  · intro hle
    by_contra hnotD
    have hsq_gt : 1 < (x - 1) ^ 2 + y ^ 2 := by
      have h := (mem_closedDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)).not.mp hnotD
      push Not at h
      simpa using h
    have hd_gt : 1 < meetPoint x y := by
      have h := (meetPoint_le_one_iff hx).not.mpr hnotD
      push Not at h
      exact h
    have hnotOpen : point x y ∉ openDisk 1 1 := by
      rw [mem_openDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)]
      linarith
    have hid := two_meetPoint_sub_one_sq_sub (y := y) hx
    have hsq_lt : (x - 1) ^ 2 + y ^ 2 < (2 * meetPoint x y - 1) ^ 2 := by
      nlinarith [sq_pos_of_pos hx, sq_pos_of_pos hy]
    have hz_lt : Real.sqrt ((x - 1) ^ 2 + y ^ 2) < 2 * meetPoint x y - 1 := by
      calc Real.sqrt ((x - 1) ^ 2 + y ^ 2)
          < Real.sqrt ((2 * meetPoint x y - 1) ^ 2) :=
            Real.sqrt_lt_sqrt (by positivity) hsq_lt
        _ = 2 * meetPoint x y - 1 := Real.sqrt_sq (by linarith)
    let tstar := max (worstFailTimeA1 x y) 0
    have htstar_mem := max_worstFailTimeA1_mem_Icc hy.le hnotOpen
    have hcr1_eq : competitiveRatio (algA1 x y) = crAt (algA1 x y) tstar :=
      competitiveRatio_algA1 hy.le hnotOpen
    have hstrict : crAt (algA1 x y) tstar < crAt (algAd x y hx) tstar := by
      rw [crAt_eq_div, crAt_eq_div,
        deliveryTime_algA1_eq_outside hnotOpen (Or.inl hy.ne') htstar_mem,
        deliveryTime_algAd_eq hx htstar_mem]
      have hnotle : ¬(meetPoint x y ≤ tstar) := not_le.mpr (lt_of_le_of_lt htstar_mem.2 hd_gt)
      dsimp only [tstar] at hnotle ⊢
      simp only [hnotle, ↓reduceIte]
      exact div_lt_div_of_pos_right (by linarith) (optTime_pos x y tstar)
    have hcr_le : competitiveRatio (algAd x y hx) ≤ competitiveRatio (algA1 x y) :=
      competitiveRatio_le_of_crENN_le (bddAbove_crAt_algAd hx) (bddAbove_crAt_algA1 x y) hle
    have htstar_le : crAt (algAd x y hx) tstar ≤ competitiveRatio (algAd x y hx) :=
      crAt_le_competitiveRatio (algAd x y hx) (bddAbove_crAt_algAd hx) htstar_mem
    linarith
  · exact crENN_algAd_le_crENN_algA1_of_mem_closedDisk hx

/-- Lemma 2, real-valued sharp form: for `0 < x` and `0 < y`,
`competitiveRatio (algAd x y hx) ≤ competitiveRatio (algA1 x y) ↔ (x, y) ∈ \overline{D}(1, 1)`. -/
theorem competitiveRatio_algAd_le_competitiveRatio_algA1_iff {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    competitiveRatio (algAd x y hx) ≤ competitiveRatio (algA1 x y) ↔
      point x y ∈ closedDisk 1 1 := by
  rw [← crENN_algAd_le_crENN_algA1_iff hx hy,
    crENN_eq_ofReal_competitiveRatio (algAd x y hx) (bddAbove_crAt_algAd hx),
    crENN_eq_ofReal_competitiveRatio (algA1 x y) (bddAbove_crAt_algA1 x y)]
  have h1_nn : 0 ≤ competitiveRatio (algA1 x y) :=
    le_trans zero_le_one (one_le_competitiveRatio (algA1 x y) (bddAbove_crAt_algA1 x y))
  exact (ENNReal.ofReal_le_ofReal_iff h1_nn).symm

/-- Compiling Case-1 counterexample to literal Lemma 2 on the
horizontal ray `y = 0, x > 2`: at `(3, 0)` (with `0 < 3`, `0 ≤ 0`, well-defined `d = 3/2 > 1`,
and `(3, 0) ∉ \overline{D}(1, 1)`), both `𝒜_d` and `𝒜₁` have identical delivery time `4 - 2t`
and competitive ratio `1`, so `CR_{𝒜_d} ≤ CR_{𝒜₁}` still holds outside `\overline{D}(1, 1)`. -/
theorem ad_vs_a1_counterexample_three_zero :
    (0 : ℝ) < 3 ∧ (0 : ℝ) ≤ 0 ∧
      point 3 0 ∉ closedDisk 1 1 ∧
      competitiveRatio (algAd 3 0 (by norm_num)) = 1 ∧
      competitiveRatio (algA1 3 0) = 1 ∧
      crENN (algAd 3 0 (by norm_num)) ≤ crENN (algA1 3 0) := by
  have hnotD : point 3 0 ∉ closedDisk 1 1 := by
    rw [mem_closedDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  have hnotOpen : point 3 0 ∉ openDisk 1 1 := by
    rw [mem_openDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  have hd_eq : meetPoint 3 0 = 3 / 2 := by
    rw [meetPoint_zero_snd (by norm_num)]
  have hopt_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, optTime 3 0 t = 4 - 2 * t := by
    intro t ht
    rw [optTime_eq_of_not_mem_openDisk hnotOpen ht]
    have hdist : Real.sqrt ((3 - t) ^ 2 + 0 ^ 2) = 3 - t := by
      simp [Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 3 - t)]
    rw [hdist]; ring
  have hcrd_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, crAt (algAd 3 0 (by norm_num)) t = 1 := by
    intro t ht
    rw [crAt_eq_div, deliveryTime_algAd_eq (by norm_num) ht, hopt_eq t ht, hd_eq]
    have hnot : ¬((3 : ℝ) / 2 ≤ t) := by linarith [ht.2]
    simp only [hnot, ↓reduceIte]
    have hnum : 2 * ((3 : ℝ) / 2) + 1 - 2 * t = 4 - 2 * t := by ring
    rw [hnum, div_self (by linarith [ht.2])]
  have hcr1_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, crAt (algA1 3 0) t = 1 := by
    intro t ht
    rw [crAt_eq_div, deliveryTime_algA1_eq_outside hnotOpen (Or.inr (by norm_num)) ht,
      hopt_eq t ht]
    have hdist : Real.sqrt ((3 - 1 : ℝ) ^ 2 + 0 ^ 2) = 2 := by
      rw [show (3 - 1 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    rw [hdist]
    have hnum : (2 : ℝ) + 2 * (1 - t) = 4 - 2 * t := by ring
    rw [hnum, div_self (by linarith [ht.2])]
  have hcrd : competitiveRatio (algAd 3 0 (by norm_num)) = 1 := by
    rw [competitiveRatio_eq_of_isGreatest (algAd 3 0 (by norm_num)) ⟨le_rfl, zero_le_one⟩
      (fun t ht ↦ by rw [hcrd_one t ht, hcrd_one 0 ⟨le_rfl, zero_le_one⟩])]
    exact hcrd_one 0 ⟨le_rfl, zero_le_one⟩
  have hcr1 : competitiveRatio (algA1 3 0) = 1 := by
    rw [competitiveRatio_eq_of_isGreatest (algA1 3 0) ⟨le_rfl, zero_le_one⟩
      (fun t ht ↦ by rw [hcr1_one t ht, hcr1_one 0 ⟨le_rfl, zero_le_one⟩])]
    exact hcr1_one 0 ⟨le_rfl, zero_le_one⟩
  have henn : crENN (algAd 3 0 (by norm_num)) ≤ crENN (algA1 3 0) := by
    rw [crENN_eq_ofReal_competitiveRatio _ (bddAbove_crAt_algAd (by norm_num)),
      crENN_eq_ofReal_competitiveRatio _ (bddAbove_crAt_algA1 3 0), hcrd, hcr1]
  exact ⟨by norm_num, le_rfl, hnotD, hcrd, hcr1, henn⟩

end Papers.arxiv_2404_17711
