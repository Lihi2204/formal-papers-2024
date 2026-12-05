module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Aymone, "On the positivity of some
   weighted partial sums of a random multiplicative function", arXiv:2408.15589 (v3),
   https://arxiv.org/abs/2408.15589, DOI: https://doi.org/10.1007/s00209-025-03842-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15589.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Billingsley's Maximal Inequality and the Bonami--Halász Moment Inequality

This module formalizes Sections 2.2 and 2.3 of `arXiv:2408.15589v3`
(`sign_changes_III_revision.tex`): Billingsley's maximal inequality for dependent increments with
explicit constant `K_{\alpha,\alpha}`, its closed-form exponential upper bound
`(64 : ℝ) ^ (4 * \alpha)` for `\alpha \ge 3/4` (strengthening the `\alpha = \beta \ge 1` regime
in Section 2.2.1), the two-point hypercontractive inequality, and the Bonami--Halász `L^m` moment
inequality for Rademacher random multiplicative functions.

## Main declarations

- `Papers.arxiv_2408_15589.billingsleyTheta` and `Papers.arxiv_2408_15589.billingsleyConst`:
  explicit dyadic-split threshold and constant in Billingsley's maximal inequality.
- `Papers.arxiv_2408_15589.billingsley_maximal_inequality` and
  `Papers.arxiv_2408_15589.billingsley_maximal_inequality_of_three_quarters_le`: Billingsley's
  maximal inequality for all `\alpha > 1/2` and its `(64 : ℝ) ^ (4 * \alpha)` bound for
  `\alpha \ge 3/4`.
- `Papers.arxiv_2408_15589.two_point_hypercontractive`: two-point hypercontractive inequality
  `((|a + b|^m + |a - b|^m) / 2)^{2/m} \le a^2 + (m - 1) b^2` for `m \ge 2`.
- `Papers.arxiv_2408_15589.bonami_halasz_moment_inequality`: Bonami--Halász `L^m` moment bound
  for weighted partial sums of a Rademacher random multiplicative function.

## Source correspondence

- `sign_changes_III_revision.tex` (`arXiv:2408.15589v3`), Section 2.2 (`Maximal Inequalities`,
  Theorem 10.2 of Billingsley), Section 2.2.1 (`The constant K'_{\alpha, \beta}`), and Section 2.3
  (`Bonami--Halász's inequality`).
-/

@[expose] public section

namespace Papers.arxiv_2408_15589

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

section BillingsleyMaximal

/-- Dyadic-split threshold `\theta(\alpha) = 2^{-(2\alpha - 1)/(8\alpha)} \in (0, 1)` used in
Billingsley's maximal inequality for `\alpha > 1/2`. -/
noncomputable def billingsleyTheta (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (-((2 * α - 1) / (8 * α)))

/-- Explicit constant `K_{\alpha,\alpha} > 0` in Billingsley's maximal inequality for
`\alpha > 1/2`. -/
noncomputable def billingsleyConst (α : ℝ) : ℝ :=
  ((1 - billingsleyTheta α) ^ (4 * α))⁻¹ * (1 - (2 : ℝ) ^ (-((2 * α - 1) / 2)))⁻¹

lemma billingsleyConst_def (α : ℝ) :
    billingsleyConst α =
      ((1 - billingsleyTheta α) ^ (4 * α))⁻¹ * (1 - (2 : ℝ) ^ (-((2 * α - 1) / 2)))⁻¹ :=
  rfl

lemma billingsleyTheta_pos {α : ℝ} : 0 < billingsleyTheta α :=
  Real.rpow_pos_of_pos (by norm_num) _

lemma billingsleyTheta_lt_one {α : ℝ} (hα : 1 / 2 < α) : billingsleyTheta α < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (show (1 : ℝ) < 2 by norm_num)
    (neg_lt_zero.mpr (div_pos (by linarith) (by linarith)))

lemma billingsleyConst_pos {α : ℝ} (hα : 1 / 2 < α) : 0 < billingsleyConst α :=
  mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr (billingsleyTheta_lt_one hα)) _))
    (inv_pos.mpr (sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (show (1 : ℝ) < 2 by norm_num) (by linarith))))

private lemma billingsleyConst_recurrence {α : ℝ} (hα : 1 / 2 < α) :
    billingsleyConst α * (billingsleyTheta α) ^ (-(4 * α)) * (2 : ℝ) ^ (-(2 * α)) +
      billingsleyConst α * (billingsleyTheta α) ^ (-(4 * α)) * (2 : ℝ) ^ (-(2 * α)) +
      (1 - billingsleyTheta α) ^ (-(4 * α)) = billingsleyConst α := by
  let r : ℝ := (2 : ℝ) ^ (-((2 * α - 1) / 2))
  have hr1 : 1 - r ≠ 0 := sub_ne_zero.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (show (1 : ℝ) < 2 by norm_num) (by linarith)).ne'
  have hθr : billingsleyTheta α ^ (4 * α) = r := by
    rw [billingsleyTheta, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp [(show α ≠ 0 by linarith)]
    ring
  have h2r : (billingsleyTheta α) ^ (-(4 * α)) *
      ((2 : ℝ) ^ (-(2 * α)) + (2 : ℝ) ^ (-(2 * α))) = r := by
    rw [Real.rpow_neg billingsleyTheta_pos.le, hθr, ← two_mul]
    have htwo : (2 : ℝ) * (2 : ℝ) ^ (-(2 * α)) =
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(2 * α)) := by
      rw [Real.rpow_one]
    rw [htwo, ← Real.rpow_add (by norm_num), ← Real.rpow_neg (by norm_num),
      ← Real.rpow_add (by norm_num)]
    dsimp only [r]
    congr 1
    ring
  have hterm : billingsleyConst α * (billingsleyTheta α) ^ (-(4 * α)) * (2 : ℝ) ^ (-(2 * α)) +
      billingsleyConst α * (billingsleyTheta α) ^ (-(4 * α)) * (2 : ℝ) ^ (-(2 * α)) =
      billingsleyConst α * r := by
    rw [← mul_add, mul_assoc (billingsleyConst α), h2r]
  rw [hterm, Real.rpow_neg (sub_pos.mpr (billingsleyTheta_lt_one hα)).le]
  unfold billingsleyConst
  change ((1 - billingsleyTheta α) ^ (4 * α))⁻¹ * (1 - r)⁻¹ * r +
      ((1 - billingsleyTheta α) ^ (4 * α))⁻¹ = ((1 - billingsleyTheta α) ^ (4 * α))⁻¹ * (1 - r)⁻¹
  have hinv : (1 - r)⁻¹ * r + 1 = (1 - r)⁻¹ := by
    calc (1 - r)⁻¹ * r + 1 = (1 - r)⁻¹ * r + (1 - r)⁻¹ * (1 - r) := by
          rw [inv_mul_cancel₀ hr1]
      _ = (1 - r)⁻¹ * (r + (1 - r)) := by ring
      _ = (1 - r)⁻¹ := by rw [add_sub_cancel, mul_one]
  calc ((1 - billingsleyTheta α) ^ (4 * α))⁻¹ * (1 - r)⁻¹ * r +
        ((1 - billingsleyTheta α) ^ (4 * α))⁻¹
      = ((1 - billingsleyTheta α) ^ (4 * α))⁻¹ * ((1 - r)⁻¹ * r + 1) := by ring
    _ = ((1 - billingsleyTheta α) ^ (4 * α))⁻¹ * (1 - r)⁻¹ := by rw [hinv]

/-- For `\alpha \ge 3/4`, `billingsleyConst \alpha \le 64^{4\alpha}`. -/
theorem billingsleyConst_le_rpow {α : ℝ} (hα : 3 / 4 ≤ α) :
    billingsleyConst α ≤ (64 : ℝ) ^ (4 * α) := by
  have h1 : (2 : ℝ) ^ (-((2 * α - 1) / 2)) ≤ 7 / 8 := by
    refine (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show -((2 * α - 1) / 2) ≤ -(1 / 4 : ℝ) by linarith)).trans ?_
    rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (show (0 : ℝ) < 4 by norm_num),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : (1 - (2 : ℝ) ^ (-((2 * α - 1) / 2)))⁻¹ ≤ (2 : ℝ) ^ (4 * α) := by
    have h_inv : (1 - (2 : ℝ) ^ (-((2 * α - 1) / 2)))⁻¹ ≤ 8 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    exact h_inv.trans ((show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num) ▸
      Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (by linarith))
  have h3 : billingsleyTheta α ≤ 19 / 20 := by
    have h_exp : -((2 * α - 1) / (8 * α)) ≤ -(1 / 12 : ℝ) := by
      rw [neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    refine (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) h_exp).trans ?_
    rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (show (0 : ℝ) < 12 by norm_num),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h4 : ((1 - billingsleyTheta α) ^ (4 * α))⁻¹ ≤ (20 : ℝ) ^ (4 * α) := by
    rw [inv_le_comm₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by norm_num) _),
      ← Real.inv_rpow (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  unfold billingsleyConst
  calc ((1 - billingsleyTheta α) ^ (4 * α))⁻¹ * (1 - (2 : ℝ) ^ (-((2 * α - 1) / 2)))⁻¹
      ≤ (20 : ℝ) ^ (4 * α) * (2 : ℝ) ^ (4 * α) :=
        mul_le_mul h4 h2 (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg (by norm_num) _)
    _ = (40 : ℝ) ^ (4 * α) := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
    _ ≤ (64 : ℝ) ^ (4 * α) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)

private lemma sum_Ico_add (g : ℕ → ℝ) (a k : ℕ) :
    ∑ r ∈ Finset.Ico a (a + k), g r = ∑ r ∈ Finset.range k, g (a + r) := by
  have h_ico : Finset.Ico a (a + k) =
      (Finset.range k).map ⟨fun r => a + r, fun _ _ h => Nat.add_left_cancel h⟩ := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨x - a, by omega, ?_⟩
      change a + (x - a) = x
      omega
    · rintro ⟨r, hr, hrx⟩
      subst hrx
      change a ≤ a + r ∧ a + r < a + k
      omega
  rw [h_ico, Finset.sum_map]
  rfl

private lemma sum_Ico_shift (g : ℕ → ℝ) (a i j : ℕ) :
    ∑ r ∈ Finset.Ico (a + i) (a + j), g r = ∑ r ∈ Finset.Ico i j, g (a + r) := by
  have h_ico : Finset.Ico (a + i) (a + j) =
      (Finset.Ico i j).map ⟨fun r => a + r, fun _ _ h => Nat.add_left_cancel h⟩ := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨x - a, ⟨by omega, by omega⟩, ?_⟩
      change a + (x - a) = x
      omega
    · rintro ⟨r, ⟨hr1, hr2⟩, hrx⟩
      subst hrx
      change a + i ≤ a + r ∧ a + r < a + j
      omega
  rw [h_ico, Finset.sum_map]
  rfl

/-- Billingsley's maximal inequality (`sign_changes_III_revision.tex` Section 2.2.1, Theorem 10.2 of
Billingsley): if every increment `S j - S i` satisfies a `(4\alpha, 2\alpha)` tail bound
for `\alpha > 1/2`, then `\max_{k \le N} |S k|` satisfies the same bound up to
`billingsleyConst \alpha`. -/
theorem billingsley_maximal_inequality {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {α : ℝ} (hα : 1 / 2 < α) (N : ℕ) : ∀ (X : ℕ → Ω → ℝ) (u : ℕ → ℝ), (∀ n, 0 ≤ u n) →
      (∀ i j, i ≤ j → j ≤ N → ∀ lam : ℝ, 0 < lam →
        μ {ω | lam ≤ |∑ r ∈ Finset.range j, X r ω - ∑ r ∈ Finset.range i, X r ω|} ≤
          ENNReal.ofReal (lam ^ (-(4 * α)) * (∑ r ∈ Finset.Ico i j, u r) ^ (2 * α))) →
      ∀ lam : ℝ, 0 < lam → μ {ω | ∃ k ≤ N, lam ≤ |∑ r ∈ Finset.range k, X r ω|} ≤
          ENNReal.ofReal (billingsleyConst α * lam ^ (-(4 * α)) *
            (∑ r ∈ Finset.range N, u r) ^ (2 * α)) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro X u hu hinc lam hlam
    set U : ℕ → ℝ := fun k => ∑ r ∈ Finset.range k, u r
    have hU0 : U 0 = 0 := Finset.sum_range_zero _
    have hU_nonneg : ∀ k, 0 ≤ U k := fun k => Finset.sum_nonneg fun r _ => hu r
    have hU_mono : Monotone U := fun _ _ hab =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun r _ _ => hu r
    have hU_Ico : ∀ i j, i ≤ j → ∑ r ∈ Finset.Ico i j, u r = U j - U i := fun i j hij => by
      simp only [U, Finset.sum_Ico_eq_sub _ hij]
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · have hempty : {ω | ∃ k ≤ 0, lam ≤ |∑ r ∈ Finset.range k, X r ω|} = ∅ := by
        ext ω
        simp [not_le.mpr hlam]
      rw [hempty, measure_empty]
      simp
    by_cases hUN : U N = 0
    · have hunion_sub : {ω | ∃ k ≤ N, lam ≤ |∑ r ∈ Finset.range k, X r ω|} ⊆
          ⋃ k ∈ Finset.Icc 0 N, {ω | lam ≤ |∑ r ∈ Finset.range k, X r ω|} := by
        rintro ω ⟨k, hkN, hk⟩
        exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨Nat.zero_le k, hkN⟩, hk⟩
      refine (measure_mono hunion_sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
      have hzero : ∀ k ∈ Finset.Icc 0 N, μ {ω | lam ≤ |∑ r ∈ Finset.range k, X r ω|} = 0 := by
        intro k hk
        have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
        have hUk : U k = 0 := le_antisymm (hUN ▸ hU_mono hkN) (hU_nonneg k)
        have hinc0 := hinc 0 k (Nat.zero_le k) hkN lam hlam
        simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at hinc0
        rwa [hU_Ico 0 k (Nat.zero_le k), hUk, hU0, sub_zero,
          Real.zero_rpow (show 2 * α ≠ 0 by linarith),
          mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hinc0
      simp [Finset.sum_eq_zero hzero]
    have hUN_pos : 0 < U N := lt_of_le_of_ne (hU_nonneg N) (Ne.symm hUN)
    let S_idx : Finset ℕ := (Finset.range N).filter (fun k => U k ≤ U N / 2)
    have h0_mem : 0 ∈ S_idx := by
      simp only [S_idx, Finset.mem_filter, Finset.mem_range, hU0]
      exact ⟨hN_pos, by linarith⟩
    let m : ℕ := S_idx.max' ⟨0, h0_mem⟩
    have hm_mem : m ∈ S_idx := Finset.max'_mem S_idx ⟨0, h0_mem⟩
    have hm_lt : m < N := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    have hUm_le : U m ≤ U N / 2 := (Finset.mem_filter.mp hm_mem).2
    have hUm1_gt : U N / 2 < U (m + 1) := by
      by_cases hm1 : m + 1 = N
      · rw [hm1]
        linarith
      · by_contra hle
        push Not at hle
        have := Finset.le_max' S_idx (m + 1)
          (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (lt_of_le_of_ne (Nat.succ_le_of_lt hm_lt) hm1), hle⟩)
        omega
    set θ : ℝ := billingsleyTheta α
    have hθ_pos : 0 < θ := billingsleyTheta_pos
    have hθ_lt : θ < 1 := billingsleyTheta_lt_one hα
    let E1 : Set Ω := {ω | ∃ k ≤ m, θ * lam ≤ |∑ r ∈ Finset.range k, X r ω|}
    let E2 : Set Ω := {ω | (1 - θ) * lam ≤ |∑ r ∈ Finset.range (m + 1), X r ω|}
    let E3 : Set Ω := {ω | ∃ j ≤ N - (m + 1), θ * lam ≤ |∑ r ∈ Finset.range j, X (m + 1 + r) ω|}
    have hunion : {ω | ∃ k ≤ N, lam ≤ |∑ r ∈ Finset.range k, X r ω|} ⊆ E1 ∪ E2 ∪ E3 := by
      rintro ω ⟨k, hkN, hk⟩
      by_cases hkm : k ≤ m
      · exact Or.inl (Or.inl ⟨k, hkm, le_trans (by nlinarith) hk⟩)
      · push Not at hkm
        by_cases hE2 : (1 - θ) * lam ≤ |∑ r ∈ Finset.range (m + 1), X r ω|
        · exact Or.inl (Or.inr hE2)
        · push Not at hE2
          right
          have hkm1 : k ≠ m + 1 := by
            rintro rfl
            have hsum_lam : (1 - θ) * lam + θ * lam = lam := by ring
            linarith [mul_pos hθ_pos hlam]
          have hgt : m + 1 < k := lt_of_le_of_ne (Nat.succ_le_of_lt hkm) hkm1.symm
          have hdiff : ∑ r ∈ Finset.range k, X r ω - ∑ r ∈ Finset.range (m + 1), X r ω =
              ∑ r ∈ Finset.range (k - (m + 1)), X (m + 1 + r) ω := by
            rw [← Finset.sum_Ico_eq_sub _ hgt.le,
              ← sum_Ico_add (fun r => X r ω) (m + 1) (k - (m + 1)), Nat.add_sub_of_le hgt.le]
          have htri : |∑ r ∈ Finset.range k, X r ω| ≤ |∑ r ∈ Finset.range (m + 1), X r ω| +
              |∑ r ∈ Finset.range (k - (m + 1)), X (m + 1 + r) ω| := by
            rw [← hdiff]
            simpa using abs_add_le (∑ r ∈ Finset.range (m + 1), X r ω)
              (∑ r ∈ Finset.range k, X r ω - ∑ r ∈ Finset.range (m + 1), X r ω)
          have hsum_lam : (1 - θ) * lam + θ * lam = lam := by ring
          refine ⟨k - (m + 1), by omega, ?_⟩
          linarith
    have h_half_pow : ∀ x : ℝ, 0 ≤ x → x ≤ U N / 2 →
        billingsleyConst α * (θ * lam) ^ (-(4 * α)) * x ^ (2 * α) ≤
          billingsleyConst α * θ ^ (-(4 * α)) * (2 : ℝ) ^ (-(2 * α)) *
            lam ^ (-(4 * α)) * (U N) ^ (2 * α) := fun x hx0 hxhalf => by
      have hx_pow : x ^ (2 * α) ≤ (2 : ℝ) ^ (-(2 * α)) * (U N) ^ (2 * α) := by
        refine (Real.rpow_le_rpow hx0 hxhalf (by linarith)).trans_eq ?_
        rw [div_eq_inv_mul, Real.mul_rpow (by positivity) (hU_nonneg N),
          Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
      rw [Real.mul_rpow hθ_pos.le hlam.le]
      exact (mul_le_mul_of_nonneg_left hx_pow (mul_nonneg (billingsleyConst_pos hα).le
        (mul_nonneg (Real.rpow_nonneg hθ_pos.le _) (Real.rpow_nonneg hlam.le _)))).trans_eq
        (by ring)
    have hE1 : μ E1 ≤ ENNReal.ofReal (billingsleyConst α * θ ^ (-(4 * α)) * (2 : ℝ) ^ (-(2 * α)) *
        lam ^ (-(4 * α)) * (U N) ^ (2 * α)) :=
      (ih m hm_lt X u hu (fun i j hij hjm => hinc i j hij (hjm.trans hm_lt.le))
        (θ * lam) (mul_pos hθ_pos hlam)).trans
        (ENNReal.ofReal_le_ofReal (h_half_pow (U m) (hU_nonneg m) hUm_le))
    have hE2 : μ E2 ≤
        ENNReal.ofReal ((1 - θ) ^ (-(4 * α)) * lam ^ (-(4 * α)) * (U N) ^ (2 * α)) := by
      have hinc2 := hinc 0 (m + 1) (Nat.zero_le _) (Nat.succ_le_of_lt hm_lt)
        ((1 - θ) * lam) (mul_pos (sub_pos.mpr hθ_lt) hlam)
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero,
        hU_Ico 0 (m + 1) (Nat.zero_le _), hU0] at hinc2
      refine hinc2.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.mul_rpow (sub_pos.mpr hθ_lt).le hlam.le]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hU_nonneg _) (hU_mono (Nat.succ_le_of_lt hm_lt)) (by linarith))
        (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hθ_lt).le _) (Real.rpow_nonneg hlam.le _))
    have hE3 : μ E3 ≤ ENNReal.ofReal (billingsleyConst α * θ ^ (-(4 * α)) * (2 : ℝ) ^ (-(2 * α)) *
        lam ^ (-(4 * α)) * (U N) ^ (2 * α)) := by
      have ih3 := ih (N - (m + 1)) (by omega) (fun r => X (m + 1 + r)) (fun r => u (m + 1 + r))
        (fun _ => hu _) (fun i j hij hjN lam' hlam' => ?_) (θ * lam) (mul_pos hθ_pos hlam)
      · refine ih3.trans (ENNReal.ofReal_le_ofReal ?_)
        have hsum_eq : ∑ r ∈ Finset.range (N - (m + 1)), u (m + 1 + r) = U N - U (m + 1) := by
          rw [← hU_Ico (m + 1) N (Nat.succ_le_of_lt hm_lt),
            ← sum_Ico_add u (m + 1) (N - (m + 1)), Nat.add_sub_of_le (Nat.succ_le_of_lt hm_lt)]
        rw [hsum_eq]
        exact h_half_pow _ (sub_nonneg.mpr (hU_mono (Nat.succ_le_of_lt hm_lt))) (by linarith)
      · have hshift_sum : ∀ k ω, ∑ r ∈ Finset.range k, X (m + 1 + r) ω =
            ∑ r ∈ Finset.range (m + 1 + k), X r ω - ∑ r ∈ Finset.range (m + 1), X r ω :=
          fun k ω => by
            rw [← Finset.sum_Ico_eq_sub _ (Nat.le_add_right _ _)]
            exact (sum_Ico_add (fun r => X r ω) (m + 1) k).symm
        have hset_eq : {ω | lam' ≤ |∑ r ∈ Finset.range j, X (m + 1 + r) ω -
              ∑ r ∈ Finset.range i, X (m + 1 + r) ω|} =
            {ω | lam' ≤ |∑ r ∈ Finset.range (m + 1 + j), X r ω -
              ∑ r ∈ Finset.range (m + 1 + i), X r ω|} := by
          ext ω
          simp only [hshift_sum]
          ring_nf
        rw [hset_eq, ← sum_Ico_shift u (m + 1) i j]
        exact hinc (m + 1 + i) (m + 1 + j) (by omega) (by omega) lam' hlam'
    have hnn1 : 0 ≤ billingsleyConst α * θ ^ (-(4 * α)) * (2 : ℝ) ^ (-(2 * α)) *
        lam ^ (-(4 * α)) * (U N) ^ (2 * α) := by
      have := billingsleyConst_pos hα
      positivity
    have hnn2 : 0 ≤ (1 - θ) ^ (-(4 * α)) * lam ^ (-(4 * α)) * (U N) ^ (2 * α) := by
      have := sub_pos.mpr hθ_lt
      positivity
    calc μ {ω | ∃ k ≤ N, lam ≤ |∑ r ∈ Finset.range k, X r ω|}
        ≤ μ (E1 ∪ E2 ∪ E3) := measure_mono hunion
      _ ≤ (μ E1 + μ E2) + μ E3 :=
          (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ ≤ (ENNReal.ofReal _ + ENNReal.ofReal _) + ENNReal.ofReal _ :=
          add_le_add (add_le_add hE1 hE2) hE3
      _ = ENNReal.ofReal ((billingsleyConst α * θ ^ (-(4 * α)) * (2 : ℝ) ^ (-(2 * α)) +
            billingsleyConst α * θ ^ (-(4 * α)) * (2 : ℝ) ^ (-(2 * α)) +
            (1 - θ) ^ (-(4 * α))) * lam ^ (-(4 * α)) * (U N) ^ (2 * α)) := by
          rw [← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn1]
          congr 1
          ring
      _ = ENNReal.ofReal (billingsleyConst α * lam ^ (-(4 * α)) * (U N) ^ (2 * α)) := by
          rw [billingsleyConst_recurrence hα]

/-- Billingsley's maximal inequality with the closed-form constant `64^{4\alpha}` for
`\alpha \ge 3/4`. -/
theorem billingsley_maximal_inequality_of_three_quarters_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {α : ℝ} (hα : 3 / 4 ≤ α) (N : ℕ) (X : ℕ → Ω → ℝ) (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (hinc : ∀ i j, i ≤ j → j ≤ N → ∀ lam : ℝ, 0 < lam →
      μ {ω | lam ≤ |∑ r ∈ Finset.range j, X r ω - ∑ r ∈ Finset.range i, X r ω|} ≤
        ENNReal.ofReal (lam ^ (-(4 * α)) * (∑ r ∈ Finset.Ico i j, u r) ^ (2 * α)))
    (lam : ℝ) (hlam : 0 < lam) : μ {ω | ∃ k ≤ N, lam ≤ |∑ r ∈ Finset.range k, X r ω|} ≤
      ENNReal.ofReal ((64 : ℝ) ^ (4 * α) * lam ^ (-(4 * α)) *
        (∑ r ∈ Finset.range N, u r) ^ (2 * α)) :=
  (billingsley_maximal_inequality μ (by linarith) N X u hu hinc lam hlam).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (billingsleyConst_le_rpow hα) (Real.rpow_nonneg hlam.le _))
      (Real.rpow_nonneg (Finset.sum_nonneg fun r _ => hu r) _)))

end BillingsleyMaximal

section BonamiHalasz

private lemma two_point_unit_Icc_of_second_deriv {m : ℝ} (hm : 2 ≤ m)
    (h2_bound : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ((1 + s) ^ (m - 2) + (1 - s) ^ (m - 2)) / 2 ≤
        (1 + (m - 1) * s ^ 2) ^ (m / 2 - 2) * (1 + (m - 1) ^ 2 * s ^ 2))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 + t) ^ m + (1 - t) ^ m) / 2 ≤ (1 + (m - 1) * t ^ 2) ^ (m / 2) := by
  let f : ℝ → ℝ := fun s => (1 + (m - 1) * s ^ 2) ^ (m / 2) - ((1 + s) ^ m + (1 - s) ^ m) / 2
  let f' : ℝ → ℝ := fun s => m * (m - 1) * s * (1 + (m - 1) * s ^ 2) ^ (m / 2 - 1) -
      m * ((1 + s) ^ (m - 1) - (1 - s) ^ (m - 1)) / 2
  let f'' : ℝ → ℝ := fun s =>
    m * (m - 1) * ((1 + (m - 1) * s ^ 2) ^ (m / 2 - 2) * (1 + (m - 1) ^ 2 * s ^ 2) -
      ((1 + s) ^ (m - 2) + (1 - s) ^ (m - 2)) / 2)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := ContinuousOn.sub
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
  have hf'_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' s) s := fun s hs => by
    have hbase1 : 0 < 1 + (m - 1) * s ^ 2 := by nlinarith [hs.1]
    have hi : HasDerivAt (fun x => 1 + (m - 1) * x ^ 2) ((m - 1) * (2 * s)) s := by
      simpa using ((hasDerivAt_pow 2 s).const_mul (m - 1)).const_add 1
    have h1 : HasDerivAt (fun x => (1 + (m - 1) * x ^ 2) ^ (m / 2))
        ((m / 2) * (1 + (m - 1) * s ^ 2) ^ (m / 2 - 1) * ((m - 1) * (2 * s))) s := by
      convert (Real.hasDerivAt_rpow_const (x := 1 + (m - 1) * s ^ 2) (p := m / 2)
        (Or.inl hbase1.ne')).comp s hi using 1
      rfl
    have h2 : HasDerivAt (fun x => (1 + x) ^ m) (m * (1 + s) ^ (m - 1) * 1) s := by
      convert (Real.hasDerivAt_rpow_const (x := 1 + s) (p := m)
        (Or.inl (by linarith [hs.1]))).comp s ((hasDerivAt_id s).const_add 1) using 1
      rfl
    have h3 : HasDerivAt (fun x => (1 - x) ^ m) (m * (1 - s) ^ (m - 1) * (-1)) s := by
      convert (Real.hasDerivAt_rpow_const (x := 1 - s) (p := m)
        (Or.inl (by linarith [hs.2]))).comp s (((hasDerivAt_id s).neg).const_add 1) using 1
      rfl
    convert h1.sub ((h2.add h3).div_const 2) using 1
    simp only [f']
    ring
  have hf''_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f' (f'' s) s := fun s hs => by
    have hbase1 : 0 < 1 + (m - 1) * s ^ 2 := by nlinarith [hs.1]
    have hi : HasDerivAt (fun x => 1 + (m - 1) * x ^ 2) ((m - 1) * (2 * s)) s := by
      simpa using ((hasDerivAt_pow 2 s).const_mul (m - 1)).const_add 1
    have hA : HasDerivAt (fun x => m * (m - 1) * x * (1 + (m - 1) * x ^ 2) ^ (m / 2 - 1))
        ((m * (m - 1) * 1) * (1 + (m - 1) * s ^ 2) ^ (m / 2 - 1) +
         (m * (m - 1) * s) * ((m / 2 - 1) * (1 + (m - 1) * s ^ 2) ^ (m / 2 - 1 - 1) *
           ((m - 1) * (2 * s)))) s := by
      convert ((hasDerivAt_id s).const_mul (m * (m - 1))).mul
        ((Real.hasDerivAt_rpow_const (x := 1 + (m - 1) * s ^ 2) (p := m / 2 - 1)
          (Or.inl hbase1.ne')).comp s hi) using 1
      · rfl
      · rfl
    have hB : HasDerivAt (fun x => (1 + x) ^ (m - 1)) ((m - 1) * (1 + s) ^ (m - 1 - 1) * 1) s := by
      convert (Real.hasDerivAt_rpow_const (x := 1 + s) (p := m - 1)
        (Or.inl (by linarith [hs.1]))).comp s ((hasDerivAt_id s).const_add 1) using 1
      rfl
    have hC : HasDerivAt (fun x => (1 - x) ^ (m - 1))
        ((m - 1) * (1 - s) ^ (m - 1 - 1) * (-1)) s := by
      convert (Real.hasDerivAt_rpow_const (x := 1 - s) (p := m - 1)
        (Or.inl (by linarith [hs.2]))).comp s (((hasDerivAt_id s).neg).const_add 1) using 1
      rfl
    have hpow_split : (1 + (m - 1) * s ^ 2) ^ (m / 2 - 1) =
        (1 + (m - 1) * s ^ 2) ^ (m / 2 - 2) * (1 + (m - 1) * s ^ 2) := by
      rw [← Real.rpow_add_one hbase1.ne']
      congr 1
      ring
    have hexp1 : m / 2 - 1 - 1 = m / 2 - 2 := by ring
    have hexp2 : m - 1 - 1 = m - 2 := by ring
    convert hA.sub (((hB.sub hC).const_mul m).div_const 2) using 1
    simp only [f'', hexp1, hexp2]
    rw [hpow_split]
    ring
  have hf'_cont : ContinuousOn f' (Set.Icc 0 1) := ContinuousOn.sub
    ((continuous_const.mul continuous_id).mul ((continuous_const.add
      (continuous_const.mul (continuous_pow 2))).rpow_const fun _ =>
        Or.inr (by linarith))).continuousOn
    ((continuous_const.mul (((continuous_const.add continuous_id).rpow_const fun _ =>
      Or.inr (by linarith)).sub ((continuous_const.sub continuous_id).rpow_const fun _ =>
        Or.inr (by linarith)))).div_const 2).continuousOn
  have hf'_mono : MonotoneOn f' (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf'_cont
      (fun s hs => by
        have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at hs
        exact (hf''_deriv s hs').differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at hs
        rw [(hf''_deriv s hs').deriv]
        exact mul_nonneg (by nlinarith) (sub_nonneg.mpr (h2_bound s hs')))
  have hf_mono : MonotoneOn f (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf_cont
      (fun s hs => by
        have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at hs
        exact (hf'_deriv s hs').differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at hs
        rw [(hf'_deriv s hs').deriv, ← show f' 0 = 0 by simp [f']]
        exact hf'_mono ⟨le_rfl, zero_le_one⟩ ⟨hs'.1.le, hs'.2.le⟩ hs'.1.le)
  have hft : 0 ≤ f t := by
    rw [← show f 0 = 0 by simp [f]]
    exact hf_mono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  simp only [f] at hft
  linarith

private lemma two_point_second_deriv_le_four {m : ℝ} (hm2 : 2 ≤ m) (hm4 : m ≤ 4)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : ((1 + s) ^ (m - 2) + (1 - s) ^ (m - 2)) / 2 ≤
      (1 + (m - 1) * s ^ 2) ^ (m / 2 - 2) * (1 + (m - 1) ^ 2 * s ^ 2) := by
  have hbase1 : 0 < 1 + (m - 1) * s ^ 2 := by nlinarith [hs.1]
  set q : ℝ := (m - 2) / 2
  have hq0 : 0 ≤ q := by simp only [q]; linarith
  have hq1 : q ≤ 1 := by simp only [q]; linarith
  have ha : (1 + s) ^ (m - 2) = ((1 + s) ^ 2) ^ q := by
    rw [← Real.rpow_natCast (1 + s) 2, ← Real.rpow_mul (by linarith [hs.1])]
    congr 1
    simp only [q]
    ring
  have hb : (1 - s) ^ (m - 2) = ((1 - s) ^ 2) ^ q := by
    rw [← Real.rpow_natCast (1 - s) 2, ← Real.rpow_mul (by linarith [hs.2])]
    congr 1
    simp only [q]
    ring
  set z : ℝ := 1 + s ^ 2
  have hz : 0 < z := by simp only [z]; positivity
  have hconc : ((1 + s) ^ (m - 2) + (1 - s) ^ (m - 2)) / 2 ≤ z ^ q := by
    rw [ha, hb]
    have hy1 := Real.geom_mean_le_arith_mean2_weighted hq0 (sub_nonneg.mpr hq1)
      (div_nonneg (sq_nonneg (1 + s)) hz.le) zero_le_one (add_sub_cancel q 1)
    have hy2 := Real.geom_mean_le_arith_mean2_weighted hq0 (sub_nonneg.mpr hq1)
      (div_nonneg (sq_nonneg (1 - s)) hz.le) zero_le_one (add_sub_cancel q 1)
    rw [Real.one_rpow, mul_one, Real.div_rpow (sq_nonneg _) hz.le] at hy1 hy2
    have hsum : (((1 + s) ^ 2) ^ q + ((1 - s) ^ 2) ^ q) / z ^ q ≤
        q * (((1 + s) ^ 2 + (1 - s) ^ 2) / z) + 2 * (1 - q) := by
      rw [add_div]
      exact (add_le_add hy1 hy2).trans_eq (by ring)
    have hmid : ((1 + s) ^ 2 + (1 - s) ^ 2) / z = 2 := by
      simp only [z]
      field_simp [hz.ne']
      ring
    rw [hmid, div_le_iff₀ (Real.rpow_pos_of_pos hz q)] at hsum
    linarith
  have hz_le : z ≤ 1 + (m - 1) * s ^ 2 := by simp only [z]; nlinarith [hs.1]
  refine hconc.trans ((Real.rpow_le_rpow hz.le hz_le hq0).trans ?_)
  have h2 : (1 + (m - 1) * s ^ 2) ^ q =
      (1 + (m - 1) * s ^ 2) ^ (m / 2 - 2) * (1 + (m - 1) * s ^ 2) := by
    rw [← Real.rpow_add_one hbase1.ne']
    congr 1
    simp only [q]
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_left (by nlinarith [hs.1]) (Real.rpow_nonneg hbase1.le _)

private lemma two_point_unit_Icc {m : ℝ} (hm : 2 ≤ m) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 + t) ^ m + (1 - t) ^ m) / 2 ≤ (1 + (m - 1) * t ^ 2) ^ (m / 2) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m ≤ 2 * (k : ℝ) + 4 := ⟨⌈m / 2⌉₊, by linarith [Nat.le_ceil (m / 2)]⟩
  induction k generalizing m t with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add] at hk
    exact two_point_unit_Icc_of_second_deriv hm
      (fun s hs => two_point_second_deriv_le_four hm hk hs) ht0 ht1
  | succ k ih =>
    by_cases hm4 : m ≤ 4
    · exact two_point_unit_Icc_of_second_deriv hm
        (fun s hs => two_point_second_deriv_le_four hm hm4 hs) ht0 ht1
    · push Not at hm4
      refine two_point_unit_Icc_of_second_deriv hm (fun s hs => ?_) ht0 ht1
      have hbase1 : 0 < 1 + (m - 1) * s ^ 2 := by nlinarith [hs.1]
      have h2 : (1 + (m - 1) * s ^ 2) ^ ((m - 2) / 2) =
          (1 + (m - 1) * s ^ 2) ^ (m / 2 - 2) * (1 + (m - 1) * s ^ 2) := by
        rw [← Real.rpow_add_one hbase1.ne']
        congr 1
        ring
      have h_ih := ih (m := m - 2) (t := s) (by linarith) hs.1.le hs.2.le
        (by push_cast at hk ⊢; linarith)
      have hbase_le : 1 + (m - 2 - 1) * s ^ 2 ≤ 1 + (m - 1) * s ^ 2 := by nlinarith [hs.1]
      refine h_ih.trans ((Real.rpow_le_rpow (by nlinarith [hs.1]) hbase_le (by linarith)).trans ?_)
      rw [h2]
      have hm1_sq : m - 1 ≤ (m - 1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left (by nlinarith [hm1_sq, sq_nonneg s])
        (Real.rpow_nonneg hbase1.le _)

private lemma two_point_unit_nonneg {m : ℝ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    ((1 + t) ^ m + |1 - t| ^ m) / 2 ≤ (1 + (m - 1) * t ^ 2) ^ (m / 2) := by
  have hm1 : 0 ≤ m - 1 := by linarith
  by_cases ht1 : t ≤ 1
  · rw [abs_of_nonneg (sub_nonneg.mpr ht1)]
    exact two_point_unit_Icc hm ht ht1
  · push Not at ht1
    have ht_pos : 0 < t := by linarith
    have hs1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1.le
    have hmul := mul_le_mul_of_nonneg_left
      (two_point_unit_Icc hm (inv_nonneg.mpr ht_pos.le) hs1) (Real.rpow_pos_of_pos ht_pos m).le
    have hlhs : t ^ m * (((1 + t⁻¹) ^ m + (1 - t⁻¹) ^ m) / 2) =
        ((1 + t) ^ m + |1 - t| ^ m) / 2 := by
      rw [abs_of_neg (sub_neg.mpr ht1), neg_sub, mul_div_assoc', mul_add,
        ← Real.mul_rpow ht_pos.le (by positivity), ← Real.mul_rpow ht_pos.le (sub_nonneg.mpr hs1)]
      congr 2
      · congr 1
        field_simp [ht_pos.ne']
        ring
      · congr 1
        field_simp [ht_pos.ne']
    have hrhs : t ^ m * (1 + (m - 1) * (t⁻¹) ^ 2) ^ (m / 2) = (t ^ 2 + (m - 1)) ^ (m / 2) := by
      have htm2 : t ^ m = (t ^ 2) ^ (m / 2) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]
        congr 1
        ring
      rw [htm2, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp [ht_pos.ne']
    have ht2_gt : 1 < t ^ 2 := by nlinarith
    rw [hlhs, hrhs] at hmul
    exact hmul.trans (Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith))

/-- Two-point hypercontractive inequality (`sign_changes_III_revision.tex` Section 2.3): for all
real `a, b` and `m \ge 2`,
`((|a + b|^m + |a - b|^m) / 2)^{2/m} \le a^2 + (m - 1) b^2`. -/
theorem two_point_hypercontractive (a b : ℝ) {m : ℝ} (hm : 2 ≤ m) :
    ((|a + b| ^ m + |a - b| ^ m) / 2) ^ (2 / m) ≤ a ^ 2 + (m - 1) * b ^ 2 := by
  have hm_pos : 0 < m := by linarith
  have hm1 : 0 ≤ m - 1 := by linarith
  by_cases ha : a = 0
  · subst ha
    simp only [zero_add, zero_sub, abs_neg, sq, zero_pow (show (2 : ℕ) ≠ 0 by decide)]
    rw [show (|b| ^ m + |b| ^ m) / 2 = |b| ^ m by ring, ← Real.rpow_mul (abs_nonneg b),
      mul_div_cancel₀ 2 hm_pos.ne', Real.rpow_two, sq_abs]
    nlinarith [sq_nonneg b]
  · set x : ℝ := b / a
    set t : ℝ := |x|
    have ha_pos : 0 < |a| := abs_pos.mpr ha
    have hbase_nn : 0 ≤ 1 + (m - 1) * t ^ 2 := add_nonneg zero_le_one (mul_nonneg hm1 (sq_nonneg t))
    have hpow := Real.rpow_le_rpow (by positivity) (two_point_unit_nonneg hm (abs_nonneg x))
      (show 0 ≤ 2 / m by positivity)
    rw [← Real.rpow_mul hbase_nn, div_mul_div_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num),
      div_self hm_pos.ne', Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (sq_nonneg a)
    have hrhs : a ^ 2 * (1 + (m - 1) * t ^ 2) = a ^ 2 + (m - 1) * b ^ 2 := by
      simp only [t, x, sq_abs, div_pow]
      rw [mul_add, mul_one, mul_left_comm (a ^ 2) (m - 1) (b ^ 2 / a ^ 2),
        mul_div_cancel₀ _ (pow_ne_zero 2 ha)]
    have hx_symm : |1 + x| ^ m + |1 - x| ^ m = (1 + t) ^ m + |1 - t| ^ m := by
      rcases le_total 0 x with hx0 | hx0
      · simp only [t, abs_of_nonneg hx0, abs_of_nonneg (show 0 ≤ 1 + x by linarith)]
      · simp only [t, abs_of_nonpos hx0, sub_neg_eq_add,
          abs_of_nonneg (show 0 ≤ 1 - x by linarith)]
        exact add_comm _ _
    have hlhs : a ^ 2 * (((1 + t) ^ m + |1 - t| ^ m) / 2) ^ (2 / m) =
        ((|a + b| ^ m + |a - b| ^ m) / 2) ^ (2 / m) := by
      have ha2 : a ^ 2 = (|a| ^ m) ^ (2 / m) := by
        rw [← Real.rpow_mul ha_pos.le, mul_div_cancel₀ 2 hm_pos.ne', Real.rpow_two, sq_abs]
      have hab1 : |a + b| = |a| * |1 + x| := by
        have h1 : a + b = a * (1 + x) := by
          simp only [x]
          rw [mul_add, mul_one, mul_div_cancel₀ _ ha]
        rw [h1, abs_mul]
      have hab2 : |a - b| = |a| * |1 - x| := by
        have h2 : a - b = a * (1 - x) := by
          simp only [x]
          rw [mul_sub, mul_one, mul_div_cancel₀ _ ha]
        rw [h2, abs_mul]
      rw [ha2, ← Real.mul_rpow (by positivity) (by positivity), hab1, hab2,
        Real.mul_rpow ha_pos.le (abs_nonneg _), Real.mul_rpow ha_pos.le (abs_nonneg _),
        ← mul_add, hx_symm]
      congr 1
      ring
    rwa [hlhs, hrhs] at hmul

private lemma integral_rpow_add_le_of_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {U V : Ω → ℝ} (hUm : Measurable U) (hVm : Measurable V)
    (hU0 : ∀ ω, 0 ≤ U ω) (hV0 : ∀ ω, 0 ≤ V ω)
    {CU CV : ℝ} (hUb : ∀ ω, U ω ≤ CU) (hVb : ∀ ω, V ω ≤ CV)
    [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 ≤ q) : ∫ ω, (U ω + V ω) ^ q ∂μ ≤
      ((∫ ω, U ω ^ q ∂μ) ^ (1 / q) + (∫ ω, V ω ^ q ∂μ) ^ (1 / q)) ^ q := by
  have hq_pos : 0 < q := by linarith
  have hp_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have hU_mem : MemLp U (ENNReal.ofReal q) μ :=
    MemLp.of_bound hUm.aestronglyMeasurable (max CU 0) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hU0 ω)]
      exact (hUb ω).trans (le_max_left _ _))
  have hV_mem : MemLp V (ENNReal.ofReal q) μ :=
    MemLp.of_bound hVm.aestronglyMeasurable (max CV 0) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hV0 ω)]
      exact (hVb ω).trans (le_max_left _ _))
  have h_eLp_eq : ∀ {W : Ω → ℝ}, (∀ ω, 0 ≤ W ω) → MemLp W (ENNReal.ofReal q) μ →
      (eLpNorm W (ENNReal.ofReal q) μ).toReal = (∫ ω, W ω ^ q ∂μ) ^ (1 / q) := fun {W} hW0 hWm => by
    have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hWm.aestronglyMeasurable
    rw [hp_toReal] at h1
    have hint : Integrable (fun ω => W ω ^ q) μ := by
      have h := hWm.integrable_norm_rpow hp_ne0 hp_top
      rw [hp_toReal] at h
      exact h.congr (Filter.Eventually.of_forall fun ω => by
        simp [Real.norm_eq_abs, abs_of_nonneg (hW0 ω)])
    have hlint : ∫⁻ ω, (‖W ω‖ₑ) ^ q ∂μ = ENNReal.ofReal (∫ ω, W ω ^ q ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (hW0 ω) q)]
      refine lintegral_congr fun ω => ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hW0 ω),
        ENNReal.ofReal_rpow_of_nonneg (hW0 ω) hq_pos.le]
    rw [h1, hlint, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (integral_nonneg fun ω => Real.rpow_nonneg (hW0 ω) q)]
  have htri : (eLpNorm (fun ω => U ω + V ω) (ENNReal.ofReal q) μ).toReal ≤
      (eLpNorm U (ENNReal.ofReal q) μ).toReal + (eLpNorm V (ENNReal.ofReal q) μ).toReal := by
    rw [← ENNReal.toReal_add hU_mem.eLpNorm_ne_top hV_mem.eLpNorm_ne_top]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hU_mem.eLpNorm_ne_top, hV_mem.eLpNorm_ne_top⟩)
      (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq))
  rw [h_eLp_eq (fun ω => add_nonneg (hU0 ω) (hV0 ω)) (hU_mem.add hV_mem),
    h_eLp_eq hU0 hU_mem, h_eLp_eq hV0 hV_mem] at htri
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg
    (integral_nonneg fun ω => Real.rpow_nonneg (add_nonneg (hU0 ω) (hV0 ω)) q) _) htri hq_pos.le
  rwa [← Real.rpow_mul (integral_nonneg fun ω => Real.rpow_nonneg (add_nonneg (hU0 ω) (hV0 ω)) q),
    one_div_mul_cancel hq_pos.ne', Real.rpow_one] at hpow

private noncomputable def powersetSum {Ω : Type*} (f : ℕ → Ω → ℝ)
    (P : Finset Nat.Primes) (c : Finset Nat.Primes → ℝ) (ω : Ω) : ℝ :=
  ∑ S ∈ P.powerset, c S * ∏ p ∈ S, f p.1 ω

private lemma powersetSum_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f) (P : Finset Nat.Primes)
    (c : Finset Nat.Primes → ℝ) : Measurable (powersetSum f P c) :=
  Finset.measurable_sum P.powerset fun S _ => Measurable.const_mul
    (Finset.measurable_prod S fun p _ => hf.prime_measurable p.1 p.2) _

private lemma powersetSum_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f) (P : Finset Nat.Primes)
    (c : Finset Nat.Primes → ℝ) (ω : Ω) : |powersetSum f P c ω| ≤ ∑ S ∈ P.powerset, |c S| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [abs_mul]
  have hprod : |∏ p ∈ S, f p.1 ω| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun p _ => hf.abs_le_one p.1 ω)
  nlinarith [abs_nonneg (c S)]

private lemma powerset_insert_sum {α : Type*} [DecidableEq α] {p : α} {P : Finset α}
    (hp : p ∉ P) (g : Finset α → ℝ) : ∑ T ∈ (insert p P).powerset, g T =
      (∑ S ∈ P.powerset, g S) + ∑ S ∈ P.powerset, g (insert p S) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · congr 1
    refine Finset.sum_image fun S₁ hS₁ S₂ hS₂ heq => ?_
    have := congrArg (fun S => S.erase p) heq
    simpa [Finset.erase_insert (fun h => hp (Finset.mem_powerset.mp hS₁ h)),
      Finset.erase_insert (fun h => hp (Finset.mem_powerset.mp hS₂ h))] using this
  · rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT2 with ⟨S, _, rfl⟩
    exact hp (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self p S))

private lemma indep_rademacher_integral_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : HasLaw X TauCeti.Probability.rademacherMeasure μ)
    {A B : Ω → ℝ} (hAm : Measurable A) (hBm : Measurable B)
    {CA CB : ℝ} (hAb : ∀ ω, |A ω| ≤ CA) (hBb : ∀ ω, |B ω| ≤ CB)
    (hind : IndepFun X (fun ω => (A ω, B ω)) μ) {m : ℝ} (hm : 2 ≤ m) :
    ∫ ω, |A ω + X ω * B ω| ^ m ∂μ = ∫ ω, ((|A ω + B ω| ^ m + |A ω - B ω| ^ m) / 2) ∂μ := by
  let Y : Ω → ℝ × ℝ := fun ω => (A ω, B ω)
  have hYm : Measurable Y := hAm.prodMk hBm
  have hmap_prod : μ.map (fun ω => (X ω, Y ω)) =
      TauCeti.Probability.rademacherMeasure.prod (μ.map Y) := by
    rw [hind.map_prod_eq_prod_map_map hX.aemeasurable hYm.aemeasurable, hX.map_eq]
  let Φ : ℝ × (ℝ × ℝ) → ℝ := fun z => |z.2.1 + z.1 * z.2.2| ^ m
  have hΦm : Measurable Φ := ((measurable_fst.comp measurable_snd).add
      (measurable_fst.mul (measurable_snd.comp measurable_snd))).norm.pow_const m
  have hΦ_int : Integrable Φ (TauCeti.Probability.rademacherMeasure.prod (μ.map Y)) := by
    refine Integrable.of_bound hΦm.aestronglyMeasurable ((max CA 0 + max CB 0) ^ m) ?_
    have hX_ae : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, |x| ≤ 1 :=
      (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        Measure.map_id).mono fun _ hx => by rcases hx with rfl | rfl <;> norm_num
    have hY_ae : ∀ᵐ y ∂(μ.map Y), |y.1| ≤ max CA 0 ∧ |y.2| ≤ max CB 0 := by
      change ∀ᵐ y ∂(μ.map Y),
        y ∈ {a : ℝ × ℝ | ‖a.1‖ ≤ max CA 0} ∧ y ∈ {a : ℝ × ℝ | ‖a.2‖ ≤ max CB 0}
      rw [ae_map_iff hYm.aemeasurable ((measurableSet_le measurable_fst.norm measurable_const).inter
         (measurableSet_le measurable_snd.norm measurable_const))]
      exact Filter.Eventually.of_forall fun ω =>
        ⟨(hAb ω).trans (le_max_left _ _), (hBb ω).trans (le_max_left _ _)⟩
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hΦm.norm measurable_const)]
    refine hX_ae.mono fun x hx => hY_ae.mono fun y hy => ?_
    simp only [Φ, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) m)]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
    calc |y.1 + x * y.2| ≤ |y.1| + |x| * |y.2| := (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ max CA 0 + max CB 0 := by nlinarith [abs_nonneg y.2]
  have h_lhs_eq : ∫ ω, |A ω + X ω * B ω| ^ m ∂μ =
      ∫ z, Φ z ∂(TauCeti.Probability.rademacherMeasure.prod (μ.map Y)) := by
    rw [← hmap_prod,
      integral_map (hX.aemeasurable.prodMk hYm.aemeasurable) hΦm.aestronglyMeasurable]
  rw [h_lhs_eq, integral_prod_symm Φ hΦ_int]
  have hinner : ∀ y : ℝ × ℝ, (∫ x, Φ (x, y) ∂TauCeti.Probability.rademacherMeasure) =
      (|y.1 + y.2| ^ m + |y.1 - y.2| ^ m) / 2 := fun y => by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    simp only [Φ, smul_eq_mul]
    ring_nf
  simp_rw [hinner]
  rw [integral_map hYm.aemeasurable (by fun_prop :
    AEStronglyMeasurable (fun y : ℝ × ℝ => (|y.1 + y.2| ^ m + |y.1 - y.2| ^ m) / 2) (μ.map Y))]

private lemma bonami_powerset_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    (P : Finset Nat.Primes) {m : ℝ} (hm : 2 ≤ m) : ∀ c : Finset Nat.Primes → ℝ,
      ∫ ω, |powersetSum f P c ω| ^ m ∂μ ≤
        (∑ S ∈ P.powerset, c S ^ 2 * (m - 1) ^ S.card) ^ (m / 2) := by
  classical
  have hm_pos : 0 < m := by linarith
  induction P using Finset.induction_on with
  | empty =>
    intro c
    simp only [powersetSum, Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty,
      mul_one, Finset.card_empty, pow_zero, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul]
    rw [← sq_abs (c ∅), ← Real.rpow_natCast |c ∅| 2, ← Real.rpow_mul (abs_nonneg _),
      show ((2 : ℕ) : ℝ) * (m / 2) = m by push_cast; ring]
  | @insert p P hp ih =>
    intro c
    let A : Ω → ℝ := powersetSum f P c
    let B : Ω → ℝ := powersetSum f P (fun S => c (insert p S))
    have hsplit : ∀ ω, powersetSum f (insert p P) c ω = A ω + f p.1 ω * B ω := fun ω => by
      simp only [powersetSum, A, B]
      rw [powerset_insert_sum hp, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.prod_insert (fun h => hp (Finset.mem_powerset.mp hS h))]
      ring
    have hind : IndepFun (f p.1) (fun ω => (A ω, B ω)) μ := by
      have hind_tuple := hf.prime_indep.indepFun_finset {p} P
        (Finset.disjoint_singleton_left.mpr hp) (fun q => hf.prime_measurable q.1 q.2)
      let g : (P → ℝ) → ℝ × ℝ := fun x =>
        (∑ S ∈ P.powerset.attach,
          c S.1 * ∏ q ∈ S.1.attach, x ⟨q.1, Finset.mem_powerset.mp S.2 q.2⟩,
         ∑ S ∈ P.powerset.attach,
          c (insert p S.1) * ∏ q ∈ S.1.attach, x ⟨q.1, Finset.mem_powerset.mp S.2 q.2⟩)
      have hg : Measurable g := Measurable.prodMk
        (Finset.measurable_sum P.powerset.attach fun S _ => Measurable.const_mul
          (Finset.measurable_prod S.1.attach fun q _ =>
            measurable_pi_apply (⟨q.1, Finset.mem_powerset.mp S.2 q.2⟩ : P)) _)
        (Finset.measurable_sum P.powerset.attach fun S _ => Measurable.const_mul
          (Finset.measurable_prod S.1.attach fun q _ =>
            measurable_pi_apply (⟨q.1, Finset.mem_powerset.mp S.2 q.2⟩ : P)) _)
      have heq_right : (fun ω => (A ω, B ω)) = g ∘ (fun ω (i : P) => f i.1.1 ω) := by
        ext ω
        · dsimp only [Function.comp_apply, A, powersetSum, g]
          rw [← Finset.sum_attach P.powerset (fun S => c S * ∏ q ∈ S, f q.1 ω)]
          exact Finset.sum_congr rfl fun S _ => by
            rw [@Finset.prod_attach Nat.Primes ℝ _ S.1 (fun q => f q.1 ω)]
        · dsimp only [Function.comp_apply, B, powersetSum, g]
          rw [← Finset.sum_attach P.powerset (fun S => c (insert p S) * ∏ q ∈ S, f q.1 ω)]
          exact Finset.sum_congr rfl fun S _ => by
            rw [@Finset.prod_attach Nat.Primes ℝ _ S.1 (fun q => f q.1 ω)]
      rw [heq_right]
      exact hind_tuple.comp (measurable_pi_apply
        (⟨p, Finset.mem_singleton_self p⟩ : ({p} : Finset Nat.Primes))) hg
    simp_rw [hsplit]
    rw [indep_rademacher_integral_rpow (hf.hasLaw_prime p.2)
      (powersetSum_measurable hf P c) (powersetSum_measurable hf P _)
      (powersetSum_abs_le hf P c) (powersetSum_abs_le hf P _) hind hm]
    let U : Ω → ℝ := fun ω => A ω ^ 2
    let V : Ω → ℝ := fun ω => (m - 1) * B ω ^ 2
    have hpt : ∀ ω, ((|A ω + B ω| ^ m + |A ω - B ω| ^ m) / 2) ≤ (U ω + V ω) ^ (m / 2) := fun ω => by
      have hpow := Real.rpow_le_rpow (by positivity) (two_point_hypercontractive (A ω) (B ω) hm)
        (show 0 ≤ m / 2 by positivity)
      rwa [← Real.rpow_mul (by positivity), div_mul_div_cancel₀ hm_pos.ne',
        div_self (by norm_num), Real.rpow_one] at hpow
    have hsq_b : ∀ d : Finset Nat.Primes → ℝ, ∀ ω,
        powersetSum f P d ω ^ 2 ≤ (∑ S ∈ P.powerset, |d S|) ^ 2 := fun d ω => by
      rw [← sq_abs]
      have habs : |(|powersetSum f P d ω|)| = |powersetSum f P d ω| := abs_abs _
      exact sq_le_sq.mpr (by
        rw [habs, abs_of_nonneg (Finset.sum_nonneg fun S _ => abs_nonneg (d S))]
        exact powersetSum_abs_le hf P d ω)
    have h_int_le :
        ∫ ω, ((|A ω + B ω| ^ m + |A ω - B ω| ^ m) / 2) ∂μ ≤ ∫ ω, (U ω + V ω) ^ (m / 2) ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) ?_
        (Filter.Eventually.of_forall hpt)
      have hUVm : Measurable (fun ω => (U ω + V ω) ^ (m / 2)) :=
        (((powersetSum_measurable hf P c).pow_const 2).add
          (((powersetSum_measurable hf P _).pow_const 2).const_mul (m - 1))).pow_const (m / 2)
      refine Integrable.of_bound hUVm.aestronglyMeasurable (((∑ S ∈ P.powerset, |c S|) ^ 2 +
          (m - 1) * (∑ S ∈ P.powerset, |c (insert p S)|) ^ 2) ^ (m / 2))
        (Filter.Eventually.of_forall fun ω => ?_)
      have h_base_nn : 0 ≤ A ω ^ 2 + (m - 1) * B ω ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
      simp only [U, V]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h_base_nn _)]
      exact Real.rpow_le_rpow h_base_nn
        (by nlinarith [hsq_b c ω, hsq_b (fun S => c (insert p S)) ω]) (by positivity)
    have hmink := integral_rpow_add_le_of_nonneg μ ((powersetSum_measurable hf P c).pow_const 2)
      (((powersetSum_measurable hf P (fun S => c (insert p S))).pow_const 2).const_mul (m - 1))
      (fun _ => sq_nonneg _) (fun _ => mul_nonneg (by linarith) (sq_nonneg _))
      (hsq_b c)
      (fun ω => mul_le_mul_of_nonneg_left (hsq_b (fun S => c (insert p S)) ω) (by linarith))
      (show 1 ≤ m / 2 by linarith)
    have h_ih_rpow : ∀ d : Finset Nat.Primes → ℝ,
        (∫ ω, |powersetSum f P d ω| ^ m ∂μ) ^ (1 / (m / 2)) ≤
          ∑ S ∈ P.powerset, d S ^ 2 * (m - 1) ^ S.card := fun d => by
      have hpow := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) m)
        (ih d) (show 0 ≤ 1 / (m / 2) by positivity)
      rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _)),
        mul_one_div_cancel (show m / 2 ≠ 0 by linarith), Real.rpow_one] at hpow
    have hU_term : (∫ ω, U ω ^ (m / 2) ∂μ) ^ (1 / (m / 2)) ≤
        ∑ S ∈ P.powerset, c S ^ 2 * (m - 1) ^ S.card := by
      have hU_eq : ∀ ω, U ω ^ (m / 2) = |A ω| ^ m := fun ω => by
        simp only [U]
        rw [← sq_abs, ← Real.rpow_natCast |A ω| 2, ← Real.rpow_mul (abs_nonneg _)]
        congr 1
        ring
      simp_rw [hU_eq]
      exact h_ih_rpow c
    have hV_term : (∫ ω, V ω ^ (m / 2) ∂μ) ^ (1 / (m / 2)) ≤
        (m - 1) * ∑ S ∈ P.powerset, c (insert p S) ^ 2 * (m - 1) ^ S.card := by
      have hV_eq : ∀ ω, V ω ^ (m / 2) = (m - 1) ^ (m / 2) * |B ω| ^ m := fun ω => by
        simp only [V]
        rw [Real.mul_rpow (by linarith) (sq_nonneg _), ← sq_abs,
          ← Real.rpow_natCast |B ω| 2, ← Real.rpow_mul (abs_nonneg _)]
        congr 2
        ring
      simp_rw [hV_eq, integral_const_mul,
        Real.mul_rpow (Real.rpow_nonneg (x := m - 1) (by linarith) (m / 2))
          (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) m),
        ← Real.rpow_mul (show 0 ≤ m - 1 by linarith),
        mul_one_div_cancel (show m / 2 ≠ 0 by linarith), Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (h_ih_rpow _) (by linarith)
    calc ∫ ω, ((|A ω + B ω| ^ m + |A ω - B ω| ^ m) / 2) ∂μ
        ≤ ∫ ω, (U ω + V ω) ^ (m / 2) ∂μ := h_int_le
      _ ≤ ((∫ ω, U ω ^ (m / 2) ∂μ) ^ (1 / (m / 2)) +
            (∫ ω, V ω ^ (m / 2) ∂μ) ^ (1 / (m / 2))) ^ (m / 2) := hmink
      _ ≤ ((∑ S ∈ P.powerset, c S ^ 2 * (m - 1) ^ S.card) +
            (m - 1) * ∑ S ∈ P.powerset, c (insert p S) ^ 2 * (m - 1) ^ S.card) ^ (m / 2) :=
          Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg
            (integral_nonneg fun _ => Real.rpow_nonneg (sq_nonneg _) _) _)
            (Real.rpow_nonneg (integral_nonneg fun _ =>
              Real.rpow_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) _) _))
            (add_le_add hU_term hV_term) (by positivity)
      _ = (∑ T ∈ (insert p P).powerset, c T ^ 2 * (m - 1) ^ T.card) ^ (m / 2) := by
          congr 1
          rw [powerset_insert_sum hp (fun T => c T ^ 2 * (m - 1) ^ T.card), Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [Finset.card_insert_of_notMem (fun h => hp (Finset.mem_powerset.mp hS h)), pow_succ']
          ring

private def primeSetOfNat (n : ℕ) : Finset Nat.Primes :=
  n.primeFactors.attach.map
    ⟨fun x => ⟨x.1, Nat.prime_of_mem_primeFactors x.2⟩,
     fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩

private def prodOfPrimeSet (S : Finset Nat.Primes) : ℕ := ∏ p ∈ S, p.1

private lemma prodOfPrimeSet_squarefree (S : Finset Nat.Primes) :
    Squarefree (prodOfPrimeSet S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [prodOfPrimeSet]
  | @insert p S hp ih =>
    simp only [prodOfPrimeSet, Finset.prod_insert hp]
    rw [Nat.squarefree_mul]
    · exact ⟨p.2.squarefree, ih⟩
    · exact Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes p.2 q.2).mpr (fun h => hp (Subtype.ext h ▸ hq))

private lemma primeSetOfNat_prodOfPrimeSet (S : Finset Nat.Primes) :
    primeSetOfNat (prodOfPrimeSet S) = S := by
  classical
  ext p
  simp only [primeSetOfNat, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Nat.mem_primeFactors, ne_eq]
  constructor
  · rintro ⟨q, ⟨_, hdvd, _⟩, hqp⟩
    have hqp_val : q = p.1 := congrArg Subtype.val hqp
    subst hqp_val
    rcases Prime.exists_mem_finset_dvd p.2.prime hdvd with ⟨r, hr, hqr⟩
    rwa [Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 r.2).mp hqr)]
  · intro hp
    exact ⟨p.1, ⟨p.2, Finset.dvd_prod_of_mem _ hp, (prodOfPrimeSet_squarefree S).ne_zero⟩,
      Subtype.ext rfl⟩

private lemma prodOfPrimeSet_primeSetOfNat {n : ℕ} (hn : Squarefree n) :
    prodOfPrimeSet (primeSetOfNat n) = n := by
  simp only [prodOfPrimeSet, primeSetOfNat, Finset.prod_map]
  have hprod :
      (∏ x ∈ n.primeFactors.attach,
        ((⟨fun y => (⟨y.1, Nat.prime_of_mem_primeFactors y.2⟩ : Nat.Primes),
          fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩ :
          {p : ℕ // p ∈ n.primeFactors} ↪ Nat.Primes) x).1) =
      ∏ x ∈ n.primeFactors.attach, (x : ℕ) :=
    Finset.prod_congr rfl fun _ _ => rfl
  rw [hprod, @Finset.prod_attach ℕ ℕ _ n.primeFactors (fun p => p)]
  exact Nat.prod_primeFactors_of_squarefree hn

/-- Bonami--Halász `L^m` moment inequality (`sign_changes_III_revision.tex` Section 2.3): for any
Rademacher random multiplicative function `f`, finite index set `I : Finset ℕ`, real
coefficients `a : ℕ → ℝ`, and `m \ge 2`,
`\mathbb{E}|\sum_{n \in I} a(n) f(n)|^m \le
(\sum_{n \in I} \mu(n)^2 a(n)^2 (m - 1)^{\omega(n)})^{m/2}`. -/
theorem bonami_halasz_moment_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    (I : Finset ℕ) (a : ℕ → ℝ) {m : ℝ} (hm : 2 ≤ m) : ∫ ω, |∑ n ∈ I, a n * f n ω| ^ m ∂μ ≤
      (∑ n ∈ I, (ArithmeticFunction.moebius n : ℝ) ^ 2 * (a n) ^ 2 *
        (m - 1) ^ ArithmeticFunction.cardDistinctFactors n) ^ (m / 2) := by
  classical
  let Isq : Finset ℕ := I.filter Squarefree
  let P : Finset Nat.Primes := Isq.biUnion primeSetOfNat
  let c : Finset Nat.Primes → ℝ :=
    fun S => if prodOfPrimeSet S ∈ Isq then a (prodOfPrimeSet S) else 0
  have hsub_img : Isq.image primeSetOfNat ⊆ P.powerset := fun S hS => by
    rcases Finset.mem_image.mp hS with ⟨n, hn, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem primeSetOfNat hn)
  have hinj_Isq : Set.InjOn primeSetOfNat Isq := fun n₁ h₁ n₂ h₂ h => by
    have := congrArg prodOfPrimeSet h
    rwa [prodOfPrimeSet_primeSetOfNat (Finset.mem_filter.mp h₁).2,
      prodOfPrimeSet_primeSetOfNat (Finset.mem_filter.mp h₂).2] at this
  have hpow_reidx : ∀ g : Finset Nat.Primes → ℝ, (∀ S, prodOfPrimeSet S ∉ Isq → g S = 0) →
      ∑ S ∈ P.powerset, g S = ∑ n ∈ Isq, g (primeSetOfNat n) := fun g hg0 => by
    rw [← Finset.sum_subset hsub_img, Finset.sum_image hinj_Isq]
    intro S _ hnot
    exact hg0 S fun hmem =>
      hnot (Finset.mem_image.mpr ⟨prodOfPrimeSet S, hmem, primeSetOfNat_prodOfPrimeSet S⟩)
  have hsum_eq : ∀ ω, ∑ n ∈ I, a n * f n ω = powersetSum f P c ω := fun ω => by
    have hfilter : ∑ n ∈ I, a n * f n ω = ∑ n ∈ Isq, a n * f n ω := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hsq : Squarefree n <;> simp [hsq, hf.apply_of_not_squarefree]
    rw [hfilter, powersetSum, hpow_reidx _ (fun S hnot => by simp [c, hnot])]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hsq := (Finset.mem_filter.mp hn).2
    have hmem : prodOfPrimeSet (primeSetOfNat n) ∈ Isq := by rwa [prodOfPrimeSet_primeSetOfNat hsq]
    simp only [c, hmem, ↓reduceIte]
    rw [prodOfPrimeSet_primeSetOfNat hsq]
    congr 1
    rw [hf.apply_of_squarefree hsq ω]
    simp only [primeSetOfNat, Finset.prod_map]
    exact (Finset.prod_attach _ (fun p => f p ω)).symm
  have hrhs_eq : ∑ T ∈ P.powerset, c T ^ 2 * (m - 1) ^ T.card =
        ∑ n ∈ I, (ArithmeticFunction.moebius n : ℝ) ^ 2 * (a n) ^ 2 *
          (m - 1) ^ ArithmeticFunction.cardDistinctFactors n := by
    have hfilter : ∑ n ∈ I, (ArithmeticFunction.moebius n : ℝ) ^ 2 * (a n) ^ 2 *
          (m - 1) ^ ArithmeticFunction.cardDistinctFactors n =
        ∑ n ∈ Isq, (a n) ^ 2 * (m - 1) ^ ArithmeticFunction.cardDistinctFactors n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hsq : Squarefree n
      · simp only [hsq, ↓reduceIte]
        have hμ : |(ArithmeticFunction.moebius n : ℝ)| = 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq
        rw [← sq_abs, hμ, one_pow, one_mul]
      · simp [hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    rw [hfilter, hpow_reidx _ (fun S hnot => by simp [c, hnot])]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hsq := (Finset.mem_filter.mp hn).2
    have hmem : prodOfPrimeSet (primeSetOfNat n) ∈ Isq := by rwa [prodOfPrimeSet_primeSetOfNat hsq]
    simp only [c, hmem, ↓reduceIte]
    rw [prodOfPrimeSet_primeSetOfNat hsq]
    simp [primeSetOfNat, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  simp_rw [hsum_eq]
  rw [← hrhs_eq]
  exact bonami_powerset_moment hf P hm c

end BonamiHalasz

end Papers.arxiv_2408_15589
end
