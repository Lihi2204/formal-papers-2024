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

public import Papers.arxiv_2408_08494.FpCoarse
public import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Fine Linear `(1 ± η)`-`F_p` Sketch Definitions & Heavy/Grid Bounds (`arXiv:2408.08494`, §4.1)

Defines the finite-seed linear turnstile `(1 ± η)`-`F_p` (`p > 2`) sketch matrix and decoder
(`fpTrialMatrix`, `fpTrialDecode`, `fpSketchMatrix`, `fpSketchDecode`), and proves the analytic
`C²` Taylor bound for `|t| ^ p`, independent-grid variance bound, heavy-coordinate Taylor/row
error bounds, and light-grid conditioning bounds used by `FpFine.lean`.

## Main definitions

- `Papers.arxiv_2408_08494.FpTrialSeed`: 6-block seed for one fine `(1 ± η)`-`F_p` trial.
- `Papers.arxiv_2408_08494.fpTrialMatrix`, `Papers.arxiv_2408_08494.fpTrialDecode`:
  linear sketch matrix and heavy/light Taylor–ramp decoder for one trial.
- `Papers.arxiv_2408_08494.fpSketchMatrix`, `Papers.arxiv_2408_08494.fpSketchDecode`:
  `R_fp`-trial linear sketch matrix and median decoder.

## Main results

- `Papers.arxiv_2408_08494.abs_rpow_sub_linear_le`: global `C²` Taylor bound for `|t| ^ p`.
- `Papers.arxiv_2408_08494.rpow_neg_le_optimal_exponent`: `max(η⁻², η⁻¹⁻⁴/ᵖ) ≤ η⁻²ᵖ/(ᵖ⁻¹)`.
- `Papers.arxiv_2408_08494.fpFine_heavy_taylor_le`, `fpFine_heavyRow_bad_le`,
  `fpFine_lightGrid_bad_le`: factored error and probability bounds for Steps 2–4 of `fpTrial`.
-/

open scoped BigOperators Matrix

namespace Papers.arxiv_2408_08494

public section

/-! ### Global `C²` Taylor Bound for `|t| ^ p` (`p > 2`) -/

private lemma hasDerivAt_abs_rpow_p {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * |t| ^ (p - 2) * t) t := by
  have hp0 : 0 < p := by linarith
  by_cases ht : 0 < t
  · have hEq : (fun s : ℝ ↦ |s| ^ p) =ᶠ[nhds t] (fun s : ℝ ↦ s ^ p) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      rw [abs_of_pos hs]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hval : p * t ^ (p - 1) = p * |t| ^ (p - 2) * t := by
      rw [abs_of_pos ht, mul_assoc]
      congr 1
      conv_lhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add ht, Real.rpow_one]
    rw [← hval]
    exact hd.congr_of_eventuallyEq hEq
  · by_cases ht0 : t = 0
    · subst ht0
      rw [mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      simp only [abs_zero, Real.zero_rpow hp0.ne', sub_zero, smul_eq_mul, zero_add]
      have hdom : Filter.Tendsto (fun s : ℝ ↦ |s| ^ (p - 1)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have hcont : Continuous (fun s : ℝ ↦ |s| ^ (p - 1)) :=
          continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
        have h0 : |(0 : ℝ)| ^ (p - 1) = 0 := by
          rw [abs_zero, Real.zero_rpow (by linarith)]
        have htend : Filter.Tendsto (fun s : ℝ ↦ |s| ^ (p - 1)) (nhds 0) (nhds 0) := by
          have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
          rwa [h0] at ht
        exact htend.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs
      have habs_pos : 0 < |s| := abs_pos.mpr hs0
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) p)]
      have hmul : |s|⁻¹ * |s| ^ p = |s| ^ (p - 1) := by
        conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add habs_pos, Real.rpow_one]
        field_simp [habs_pos.ne']
      exact hmul.le
    · have ht_neg : t < 0 := lt_of_le_of_ne (not_lt.mp ht) ht0
      have hEq : (fun s : ℝ ↦ |s| ^ p) =ᶠ[nhds t] (fun s : ℝ ↦ (-s) ^ p) := by
        filter_upwards [gt_mem_nhds ht_neg] with s hs
        rw [abs_of_neg hs]
      have hd1 : HasDerivAt (fun s : ℝ ↦ (-s) ^ p) (p * (-t) ^ (p - 1) * (-1)) t :=
        (Real.hasDerivAt_rpow_const (x := -t) (p := p)
          (Or.inl (neg_pos.mpr ht_neg).ne')).comp t (hasDerivAt_neg t)
      have hval : p * (-t) ^ (p - 1) * (-1) = p * |t| ^ (p - 2) * t := by
        rw [abs_of_neg ht_neg]
        have hpow : (-t) ^ (p - 1) = (-t) ^ (p - 2) * (-t) := by
          conv_lhs =>
            rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add (neg_pos.mpr ht_neg), Real.rpow_one]
        rw [hpow]; ring
      rw [← hval]
      exact hd1.congr_of_eventuallyEq hEq

private lemma hasDerivAt_abs_rpow_p_deriv {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ p * |s| ^ (p - 2) * s) (p * (p - 1) * |t| ^ (p - 2)) t := by
  have hpm2 : 0 < p - 2 := by linarith
  by_cases ht : 0 < t
  · have hEq : (fun s : ℝ ↦ p * |s| ^ (p - 2) * s) =ᶠ[nhds t] (fun s : ℝ ↦ p * s ^ (p - 1)) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      rw [abs_of_pos hs, mul_assoc]
      congr 1
      conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hs, Real.rpow_one]
    have hd : HasDerivAt (fun s : ℝ ↦ p * s ^ (p - 1)) (p * ((p - 1) * t ^ (p - 1 - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul p
    have hval : p * ((p - 1) * t ^ (p - 1 - 1)) = p * (p - 1) * |t| ^ (p - 2) := by
      rw [abs_of_pos ht, show p - 1 - 1 = p - 2 by ring]; ring
    rw [← hval]
    exact hd.congr_of_eventuallyEq hEq
  · by_cases ht0 : t = 0
    · subst ht0
      rw [abs_zero, Real.zero_rpow hpm2.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      simp only [mul_zero, sub_zero, smul_eq_mul, zero_add]
      have hdom : Filter.Tendsto (fun s : ℝ ↦ p * |s| ^ (p - 2)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have hcont : Continuous (fun s : ℝ ↦ p * |s| ^ (p - 2)) :=
          continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hpm2.le)
        have h0 : p * |(0 : ℝ)| ^ (p - 2) = 0 := by rw [abs_zero, Real.zero_rpow hpm2.ne', mul_zero]
        have htend : Filter.Tendsto (fun s : ℝ ↦ p * |s| ^ (p - 2)) (nhds 0) (nhds 0) := by
          have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
          rwa [h0] at ht
        exact htend.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs
      have hp0 : 0 < p := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_mul, abs_mul, abs_of_pos hp0,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)]
      have hmul : |s|⁻¹ * (p * |s| ^ (p - 2) * |s|) = p * |s| ^ (p - 2) := by
        field_simp [(abs_pos.mpr hs0).ne']
      exact hmul.le
    · have ht_neg : t < 0 := lt_of_le_of_ne (not_lt.mp ht) ht0
      have hEq : (fun s : ℝ ↦ p * |s| ^ (p - 2) * s) =ᶠ[nhds t]
          (fun s : ℝ ↦ -(p * (-s) ^ (p - 1))) := by
        filter_upwards [gt_mem_nhds ht_neg] with s hs
        rw [abs_of_neg hs]
        have hpow : (-s) ^ (p - 1) = (-s) ^ (p - 2) * (-s) := by
          conv_lhs =>
            rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add (neg_pos.mpr hs), Real.rpow_one]
        rw [hpow]; ring
      have hd1 : HasDerivAt (fun s : ℝ ↦ -(p * (-s) ^ (p - 1)))
          (-(p * ((p - 1) * (-t) ^ (p - 1 - 1) * (-1)))) t :=
        (((Real.hasDerivAt_rpow_const (x := -t) (p := p - 1)
          (Or.inl (neg_pos.mpr ht_neg).ne')).comp t (hasDerivAt_neg t)).const_mul p).neg
      have hval : -(p * ((p - 1) * (-t) ^ (p - 1 - 1) * (-1))) =
          p * (p - 1) * |t| ^ (p - 2) := by
        rw [abs_of_neg ht_neg, show p - 1 - 1 = p - 2 by ring]; ring
      rw [← hval]
      exact hd1.congr_of_eventuallyEq hEq

/-- Global second-order Taylor bound for `|t| ^ p` (`p > 2`): for all `a, b : ℝ`,
`| |b|^p - |a|^p - p |a|^{p-2} a (b - a) | ≤ p (p - 1) (max |a| |b|)^{p-2} (b - a)^2`. -/
theorem abs_rpow_sub_linear_le {p : ℝ} (hp : 2 < p) (a b : ℝ) :
    |(|b| ^ p - |a| ^ p - p * |a| ^ (p - 2) * a * (b - a))| ≤
      p * (p - 1) * (max |a| |b|) ^ (p - 2) * (b - a) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hpm2 : 0 < p - 2 := by linarith
  by_cases hab : a = b
  · subst hab; simp
  let f : ℝ → ℝ := fun s ↦ |s| ^ p
  let f' : ℝ → ℝ := fun s ↦ p * |s| ^ (p - 2) * s
  let f'' : ℝ → ℝ := fun s ↦ p * (p - 1) * |s| ^ (p - 2)
  have hf_diff : ∀ s, HasDerivAt f (f' s) s := fun s ↦ hasDerivAt_abs_rpow_p hp s
  have hf'_diff : ∀ s, HasDerivAt f' (f'' s) s := fun s ↦ hasDerivAt_abs_rpow_p_deriv hp s
  have hmvt_sym : ∀ (g g' : ℝ → ℝ), (∀ s, HasDerivAt g (g' s) s) →
      ∀ u v : ℝ, u ≠ v → ∃ c : ℝ, min u v < c ∧ c < max u v ∧ g v - g u = g' c * (v - u) := by
    intro g g' hg u v huv
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
        (fun s _ ↦ (hg s).continuousAt.continuousWithinAt) (fun s _ ↦ hg s)
      refine ⟨c, by rw [min_eq_left hlt.le]; exact hc.1, by rw [max_eq_right hlt.le]; exact hc.2,
        ?_⟩
      exact ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope).symm
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt
        (fun s _ ↦ (hg s).continuousAt.continuousWithinAt) (fun s _ ↦ hg s)
      refine ⟨c, by rw [min_eq_right hgt.le]; exact hc.1, by rw [max_eq_left hgt.le]; exact hc.2,
        ?_⟩
      have h1 : g u - g v = g' c * (u - v) :=
        ((eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope).symm
      linarith
  obtain ⟨c, hc1, hc2, hfc⟩ := hmvt_sym f f' hf_diff a b hab
  have hca_ne : a ≠ c := by
    rintro rfl
    rcases le_total a b with h | h
    · rw [min_eq_left h] at hc1; exact lt_irrefl a hc1
    · rw [max_eq_left h] at hc2; exact lt_irrefl a hc2
  obtain ⟨d, hd1, hd2, hfd⟩ := hmvt_sym f' f'' hf'_diff a c hca_ne
  have hrew : f b - f a - f' a * (b - a) = f'' d * (c - a) * (b - a) := by
    calc f b - f a - f' a * (b - a) = (f' c - f' a) * (b - a) := by rw [hfc]; ring
      _ = f'' d * (c - a) * (b - a) := by rw [hfd]
  have hca_le : |c - a| ≤ |b - a| := by
    rcases le_total a b with h | h
    · rw [min_eq_left h] at hc1; rw [max_eq_right h] at hc2
      rw [abs_of_pos (sub_pos.mpr hc1), abs_of_nonneg (sub_nonneg.mpr h)]; linarith
    · rw [min_eq_right h] at hc1; rw [max_eq_left h] at hc2
      rw [abs_of_neg (sub_neg.mpr hc2), abs_of_nonpos (sub_nonpos.mpr h)]; linarith
  have hd_le : |d| ≤ max |a| |b| := by
    have hmin_le : min a b ≤ d := (le_min (min_le_left _ _) hc1.le).trans hd1.le
    have hle_max : d ≤ max a b := hd2.le.trans (max_le (le_max_left _ _) hc2.le)
    rw [abs_le]
    constructor
    · have ha : -max |a| |b| ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
      have hb : -max |a| |b| ≤ b := by linarith [neg_abs_le b, le_max_right |a| |b|]
      exact (le_min ha hb).trans hmin_le
    · have ha : a ≤ max |a| |b| := (le_abs_self a).trans (le_max_left _ _)
      have hb : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right _ _)
      exact hle_max.trans (max_le ha hb)
  have hf''_le : |f'' d| ≤ p * (p - 1) * (max |a| |b|) ^ (p - 2) := by
    dsimp [f'']
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg d) hd_le hpm2.le) (by positivity)
  change |f b - f a - f' a * (b - a)| ≤ _
  rw [hrew, abs_mul, abs_mul]
  calc |f'' d| * |c - a| * |b - a|
      ≤ (p * (p - 1) * (max |a| |b|) ^ (p - 2)) * |b - a| * |b - a| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hf''_le hca_le (abs_nonneg _) (by positivity)) (abs_nonneg _)
    _ = p * (p - 1) * (max |a| |b|) ^ (p - 2) * (b - a) ^ 2 := by
        rw [mul_assoc, ← sq, sq_abs]

/-! ### Auxiliary Finite Variance, Exponent & Product-Conditioning Lemmas -/

/-- Single-coordinate second moment for one CountSketch row:
`𝔼[(x̂_i - x_i)^2] ≤ (2 / b) * ‖x‖_2^2`. -/
theorem single_row_coord_sq_avg {b n : ℕ} (hb : 1 ≤ b) (v : Fin n → ℝ) (i : Fin n) :
    ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ *
      ∑ row : Fin n → Fin b × Bool, (countSketchRowEst row v i - v i) ^ 2 ≤
      (2 / (b : ℝ)) * ∑ j : Fin n, v j ^ 2 := by
  let e_i : Fin n → ℝ := Pi.single i (1 : ℝ)
  have h := single_row_linear_noise_sq_avg hb e_i v
  have hlhs : ∀ row : Fin n → Fin b × Bool,
      ∑ j : Fin n, e_i j * (countSketchRowEst row v j - v j) =
        countSketchRowEst row v i - v i := fun row ↦ by
    rw [Finset.sum_eq_single i]
    · simp [e_i]
    · intro j _ hji; simp [e_i, Pi.single_eq_of_ne hji]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  have hc2 : ∑ j : Fin n, (e_i j) ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [e_i]
    · intro j _ hji; simp [e_i, Pi.single_eq_of_ne hji]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  have hcv : ∑ j : Fin n, |e_i j * v j| = |v i| := by
    rw [Finset.sum_eq_single i]
    · simp [e_i]
    · intro j _ hji; simp [e_i, Pi.single_eq_of_ne hji]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  simp_rw [hlhs, hc2, hcv, mul_one, sq_abs] at h
  have hvi : v i ^ 2 ≤ ∑ j : Fin n, v j ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  refine h.trans ?_
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [show (2 / (b : ℝ)) * ∑ j : Fin n, v j ^ 2 =
      (b : ℝ)⁻¹ * (∑ j : Fin n, v j ^ 2 + ∑ j : Fin n, v j ^ 2) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hvi) (by positivity)

/-- Variance of a sum of independent coordinate functions over uniform `u : Fin n → Fin M`. -/
theorem grid_sum_var_le {M n : ℕ} (hM : 1 ≤ M) (S : Finset (Fin n))
    (g : Fin n → Fin M → ℝ) :
    ((M : ℝ) ^ n)⁻¹ *
      ∑ u : Fin n → Fin M,
        (∑ i ∈ S, (g i (u i) - (M : ℝ)⁻¹ * ∑ j : Fin M, g i j)) ^ 2 ≤
      ∑ i ∈ S, (M : ℝ)⁻¹ * ∑ j : Fin M, (g i j) ^ 2 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let μ : Fin n → ℝ := fun i ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, g i j
  let f : Fin n → Fin M → ℝ := fun i j ↦ g i j - μ i
  have hf_mean : ∀ i : Fin n, ∑ j : Fin M, f i j = 0 := by
    intro i
    simp only [f, μ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin]
    field_simp [hM_pos.ne']; ring
  have hexp : ∀ u : Fin n → Fin M, (∑ i ∈ S, f i (u i)) ^ 2 =
      ∑ i ∈ S, ∑ i' ∈ S, f i (u i) * f i' (u i') := fun u ↦ by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [show ∀ u : Fin n → Fin M,
      (∑ i ∈ S, (g i (u i) - (M : ℝ)⁻¹ * ∑ j : Fin M, g i j)) ^ 2 =
      ∑ i ∈ S, ∑ i' ∈ S, f i (u i) * f i' (u i') from hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hiS ↦ ?_
  rw [Finset.sum_comm]
  have hcross : ∀ i' ∈ S, i' ≠ i →
      ∑ u : Fin n → Fin M, f i (u i) * f i' (u i') = 0 := by
    intro i' _ hi'
    let e : (Fin n → Fin M) ≃ Fin M × ({ t : Fin n // t ≠ i' } → Fin M) :=
      { toFun := fun u ↦ (u i', fun t ↦ u t.1)
        invFun := fun q t ↦ if ht : t = i' then q.1 else q.2 ⟨t, ht⟩
        left_inv := fun u ↦ by funext t; by_cases ht : t = i' <;> simp [ht]
        right_inv := fun ⟨j, r⟩ ↦
          Prod.ext (by simp) (funext fun ⟨t, ht⟩ ↦ by simp [ht]) }
    rw [Fintype.sum_equiv e (fun u ↦ f i (u i) * f i' (u i'))
      (fun q ↦ f i (q.2 ⟨i, hi'.symm⟩) * f i' q.1)
      (fun u ↦ by dsimp [e]), Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum, hf_mean i', mul_zero]
  rw [Finset.sum_eq_single i (fun i' hi' hne ↦ hcross i' hi' hne)
    (fun hm ↦ (hm hiS).elim)]
  let eI : (Fin n → Fin M) ≃ Fin M × ({ t : Fin n // t ≠ i } → Fin M) :=
    { toFun := fun u ↦ (u i, fun t ↦ u t.1)
      invFun := fun q t ↦ if ht : t = i then q.1 else q.2 ⟨t, ht⟩
      left_inv := fun u ↦ by funext t; by_cases ht : t = i <;> simp [ht]
      right_inv := fun ⟨j, r⟩ ↦
        Prod.ext (by simp) (funext fun ⟨t, ht⟩ ↦ by simp [ht]) }
  rw [Fintype.sum_equiv eI (fun u ↦ f i (u i) * f i (u i))
    (fun q ↦ f i q.1 * f i q.1) (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ← Finset.mul_sum]
  have hsub_n : Fintype.card { t : Fin n // t ≠ i } + 1 = n := by
    have h1 : Fintype.card { t : Fin n // t = i } = 1 := Fintype.card_unique
    have h2 : Fintype.card { t : Fin n // t ≠ i } =
        Fintype.card (Fin n) - Fintype.card { t : Fin n // t = i } :=
      Fintype.card_subtype_compl (p := fun t : Fin n ↦ t = i)
    have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
    rw [h1, Fintype.card_fin] at h2; omega
  have hpow : (M : ℝ) ^ n = (M : ℝ) ^ Fintype.card { t : Fin n // t ≠ i } * (M : ℝ) := by
    rw [← pow_succ, hsub_n]
  have hcancel : ((M : ℝ) ^ n)⁻¹ *
      ((M : ℝ) ^ Fintype.card { t : Fin n // t ≠ i } * ∑ j : Fin M, f i j * f i j) =
      (M : ℝ)⁻¹ * ∑ j : Fin M, (g i j - μ i) ^ 2 := by
    rw [hpow]
    have hsq : ∀ j : Fin M, f i j * f i j = (g i j - μ i) ^ 2 := fun j ↦ by dsimp [f]; ring
    simp_rw [hsq]
    field_simp [hM_pos.ne']
  rw [Nat.cast_pow, hcancel]
  have hvar_eq : (M : ℝ)⁻¹ * ∑ j : Fin M, (g i j - μ i) ^ 2 =
      (M : ℝ)⁻¹ * ∑ j : Fin M, (g i j) ^ 2 - (μ i) ^ 2 := by
    have hexp2 : ∀ j : Fin M, (g i j - μ i) ^ 2 = (g i j) ^ 2 - 2 * μ i * g i j + (μ i) ^ 2 :=
      fun j ↦ by ring
    simp_rw [hexp2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have hsum_g : ∑ j : Fin M, g i j = (M : ℝ) * μ i := by
      dsimp [μ]; field_simp [hM_pos.ne']
    rw [hsum_g]; field_simp [hM_pos.ne']; ring
  linarith only [hvar_eq, sq_nonneg (μ i)]

/-- Key exponent comparison for all `p > 2` and `0 < η ≤ 1`:
both `η ^ (-(2 : ℝ))` and `η ^ (-(1 + 4 / p))` are at most `η ^ (-(2 * p / (p - 1)))`. -/
theorem rpow_neg_le_optimal_exponent {p η : ℝ} (hp : 2 < p) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    η ^ (-(2 : ℝ)) ≤ η ^ (-(2 * p / (p - 1))) ∧
      η ^ (-(1 + 4 / p)) ≤ η ^ (-(2 * p / (p - 1))) := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  constructor
  · refine Real.rpow_le_rpow_of_exponent_ge hη0 hη1 ?_
    have h1 : (2 : ℝ) ≤ 2 * p / (p - 1) := by rw [le_div_iff₀ hpm1]; linarith
    linarith
  · refine Real.rpow_le_rpow_of_exponent_ge hη0 hη1 ?_
    have h1 : 1 + 4 / p ≤ 2 * p / (p - 1) := by
      rw [show 1 + 4 / p = (p + 4) / p by field_simp [hp0.ne'], div_le_div_iff₀ hp0 hpm1]
      nlinarith
    linarith

/-- Finite product conditioning inequality: if `P(a ∈ BadA) ≤ pA` and
`P(P a b) ≤ pB` for every `a ∉ BadA`, then `P(P q.1 q.2) ≤ pA + pB`. -/
theorem card_prod_filter_le {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) [∀ a, DecidablePred (P a)] [DecidablePred fun q : α × β ↦ P q.1 q.2]
    (BadA : Finset α) {pA pB : ℝ}
    (hA : ((Fintype.card α : ℝ))⁻¹ * (BadA.card : ℝ) ≤ pA)
    (hB : ∀ a ∉ BadA, ((Fintype.card β : ℝ))⁻¹ *
      ((Finset.univ.filter fun b : β ↦ P a b).card : ℝ) ≤ pB)
    (hpB : 0 ≤ pB) :
    ((Fintype.card (α × β) : ℝ))⁻¹ *
      ((Finset.univ.filter fun q : α × β ↦ P q.1 q.2).card : ℝ) ≤ pA + pB := by
  classical
  by_cases hα : Fintype.card α = 0
  · rw [Fintype.card_prod, hα, zero_mul, Nat.cast_zero, inv_zero, zero_mul]
    have hA_nn : 0 ≤ pA := by
      have : (0 : ℝ) ≤ ((Fintype.card α : ℝ))⁻¹ * (BadA.card : ℝ) := by positivity
      linarith
    linarith
  by_cases hβ : Fintype.card β = 0
  · rw [Fintype.card_prod, hβ, mul_zero, Nat.cast_zero, inv_zero, zero_mul]
    have hA_nn : 0 ≤ pA := by
      have : (0 : ℝ) ≤ ((Fintype.card α : ℝ))⁻¹ * (BadA.card : ℝ) := by positivity
      linarith
    linarith
  have hα_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hα)
  have hβ_pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hβ)
  have hsub : (Finset.univ.filter fun q : α × β ↦ P q.1 q.2) ⊆
      (BadA ×ˢ (Finset.univ : Finset β)) ∪
      BadAᶜ.biUnion (fun a ↦ (Finset.univ.filter fun b : β ↦ P a b).map
        ⟨fun b ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
    intro ⟨a, b⟩ hmem
    by_cases ha : a ∈ BadA
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_compl.mpr ha, ?_⟩)
      exact Finset.mem_map.mpr
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩, rfl⟩
  have hc : ((Finset.univ.filter fun q : α × β ↦ P q.1 q.2).card : ℝ) ≤
      (BadA.card : ℝ) * (Fintype.card β : ℝ) +
      ∑ a ∈ BadAᶜ, ((Finset.univ.filter fun b : β ↦ P a b).card : ℝ) := by
    have hnat : (Finset.univ.filter fun q : α × β ↦ P q.1 q.2).card ≤
        BadA.card * Fintype.card β +
        ∑ a ∈ BadAᶜ, (Finset.univ.filter fun b : β ↦ P a b).card := by
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Finset.card_product, Finset.card_univ]
      refine Nat.add_le_add_left (Finset.card_biUnion_le.trans ?_) _
      exact le_of_eq (Finset.sum_congr rfl fun a _ ↦ Finset.card_map _)
    exact_mod_cast hnat
  have hpart2 : ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ *
      ∑ a ∈ BadAᶜ, ((Finset.univ.filter fun b : β ↦ P a b).card : ℝ) ≤ pB := by
    rw [mul_inv, mul_assoc, Finset.mul_sum]
    have hsum_le : ∑ a ∈ BadAᶜ, ((Fintype.card β : ℝ))⁻¹ *
          ((Finset.univ.filter fun b : β ↦ P a b).card : ℝ) ≤ ∑ _a ∈ BadAᶜ, pB :=
      Finset.sum_le_sum fun a ha ↦ hB a (Finset.mem_compl.mp ha)
    calc ((Fintype.card α : ℝ))⁻¹ * ∑ a ∈ BadAᶜ, ((Fintype.card β : ℝ))⁻¹ *
          ((Finset.univ.filter fun b : β ↦ P a b).card : ℝ)
        ≤ ((Fintype.card α : ℝ))⁻¹ * ∑ _a ∈ BadAᶜ, pB :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((Fintype.card α : ℝ))⁻¹ * (BadAᶜ.card : ℝ) * pB := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * pB := by
          refine mul_le_mul_of_nonneg_right ?_ hpB
          rw [inv_mul_le_iff₀ hα_pos, mul_one]
          exact_mod_cast Finset.card_le_univ BadAᶜ
      _ = pB := one_mul _
  rw [Fintype.card_prod, Nat.cast_mul]
  calc ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ *
        ((Finset.univ.filter fun q : α × β ↦ P q.1 q.2).card : ℝ)
      ≤ ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ *
        ((BadA.card : ℝ) * (Fintype.card β : ℝ) +
          ∑ a ∈ BadAᶜ, ((Finset.univ.filter fun b : β ↦ P a b).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = ((Fintype.card α : ℝ))⁻¹ * (BadA.card : ℝ) +
        ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ *
          ∑ a ∈ BadAᶜ, ((Finset.univ.filter fun b : β ↦ P a b).card : ℝ) := by
        rw [mul_add]; congr 1; field_simp [hα_pos.ne', hβ_pos.ne']
    _ ≤ pA + pB := add_le_add hA hpart2

/-! ### Fine Linear `(1 ± η)`-`F_p` Sketch & Decoder Definitions -/

/-- Threshold proportionality constant `c₀(p) = 1 / (200000 * 2 ^ p)`. -/
@[expose] noncomputable def fpThreshConst (p : ℝ) : ℝ :=
  1 / (200000 * (2 : ℝ) ^ p)

/-- Explicit formula for `fpThreshConst`. -/
theorem fpThreshConst_eq (p : ℝ) : fpThreshConst p = 1 / (200000 * (2 : ℝ) ^ p) := rfl

/-- Positivity of `fpThreshConst p` for every `p : ℝ`. -/
theorem fpThreshConst_pos (p : ℝ) : 0 < fpThreshConst p := by
  dsimp [fpThreshConst]; positivity

/-- Seed for one trial of the fine linear `(1 ± η)`-`F_p` estimator. -/
@[ext] structure FpTrialSeed (ℓ₀ b₀ ℓ b n : ℕ) where
  /-- Coarse constant-factor `F_p` estimator seed (`48` trials). -/
  coarse : Fin 48 → CoarseTrialSeed (2 * n) ℓ₀ b₀ n
  /-- Heavy-hitter CountSketch median seed. -/
  hMed : CountSketchSeed ℓ b n
  /-- Heavy-hitter single-row CountSketch seed for linear Taylor correction. -/
  hRow : Fin n → Fin b × Bool
  /-- Random max-stability grid indices for light coordinates. -/
  grid : Fin n → Fin (2 * n)
  /-- Light-coordinate scaled CountSketch median seed. -/
  lMed : CountSketchSeed ℓ b n
  /-- Light-coordinate single-row CountSketch seed for smooth ramp evaluation. -/
  lRow : Fin n → Fin b × Bool

/-- Equivalence between `FpTrialSeed` and its nested 6-tuple of independent components. -/
@[expose] def FpTrialSeed.equivTuple (ℓ₀ b₀ ℓ b n : ℕ) :
    FpTrialSeed ℓ₀ b₀ ℓ b n ≃
      (Fin 48 → CoarseTrialSeed (2 * n) ℓ₀ b₀ n) ×
      CountSketchSeed ℓ b n ×
      (Fin n → Fin b × Bool) ×
      (Fin n → Fin (2 * n)) ×
      CountSketchSeed ℓ b n ×
      (Fin n → Fin b × Bool) where
  toFun s := (s.coarse, s.hMed, s.hRow, s.grid, s.lMed, s.lRow)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeFpTrialSeed (ℓ₀ b₀ ℓ b n : ℕ) :
    Fintype (FpTrialSeed ℓ₀ b₀ ℓ b n) :=
  Fintype.ofEquiv _ (FpTrialSeed.equivTuple ℓ₀ b₀ ℓ b n).symm

/-- Row count of one fine `(1 ± η)`-`F_p` trial linear sketch. -/
abbrev fpTrialDim (ℓ₀ b₀ ℓ b : ℕ) : ℕ :=
  48 * (ℓ₀ * b₀) + (ℓ * b + (b + (ℓ * b + b)))

/-- Single-row `b`-bucket CountSketch matrix (`b × n`). -/
@[expose] noncomputable def singleRowMatrix {b n : ℕ}
    (row : Fin n → Fin b × Bool) : Matrix (Fin b) (Fin n) ℝ :=
  Matrix.of fun k j ↦ if (row j).1 = k then csSign (row j).2 else 0

theorem singleRowMatrix_mulVec {b n : ℕ} (row : Fin n → Fin b × Bool)
    (v : Fin n → ℝ) (k : Fin b) :
    (singleRowMatrix row *ᵥ v) k = countSketchRowBucket row v k := by
  simp only [Matrix.mulVec, dotProduct, singleRowMatrix, Matrix.of_apply,
    countSketchRowBucket_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring

/-- Single-row linear sketch matrix on `gridScaleVec p u y`. -/
@[expose] noncomputable def scaledSingleRowMatrix {M b n : ℕ} (p : ℝ)
    (u : Fin n → Fin M) (row : Fin n → Fin b × Bool) : Matrix (Fin b) (Fin n) ℝ :=
  Matrix.of fun k j ↦
    singleRowMatrix row k j * (gridPt M (u j)) ^ (-(1 / p))

theorem scaledSingleRowMatrix_mulVec {M b n : ℕ} (p : ℝ) (u : Fin n → Fin M)
    (row : Fin n → Fin b × Bool) (y : Fin n → ℝ) :
    scaledSingleRowMatrix p u row *ᵥ y = singleRowMatrix row *ᵥ gridScaleVec p u y := by
  ext k
  simp only [Matrix.mulVec, dotProduct, scaledSingleRowMatrix, Matrix.of_apply, gridScaleVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Stack two matrices vertically (`Fin (m₁ + m₂) → Fin n → ℝ`). -/
@[expose] def vstackMatrix {m₁ m₂ n : ℕ}
    (A : Matrix (Fin m₁) (Fin n) ℝ) (B : Matrix (Fin m₂) (Fin n) ℝ) :
    Matrix (Fin (m₁ + m₂)) (Fin n) ℝ :=
  Matrix.of fun idx j ↦
    match finSumFinEquiv.symm idx with
    | Sum.inl i₁ => A i₁ j
    | Sum.inr i₂ => B i₂ j

/-- Left slice of a vertically stacked vector `w : Fin (m₁ + m₂) → ℝ`. -/
@[expose] def vsplitL {m₁ m₂ : ℕ} (w : Fin (m₁ + m₂) → ℝ) : Fin m₁ → ℝ :=
  fun i₁ ↦ w (finSumFinEquiv (Sum.inl i₁))

/-- Right slice of a vertically stacked vector `w : Fin (m₁ + m₂) → ℝ`. -/
@[expose] def vsplitR {m₁ m₂ : ℕ} (w : Fin (m₁ + m₂) → ℝ) : Fin m₂ → ℝ :=
  fun i₂ ↦ w (finSumFinEquiv (Sum.inr i₂))

theorem vsplitL_vstack_mulVec {m₁ m₂ n : ℕ}
    (A : Matrix (Fin m₁) (Fin n) ℝ) (B : Matrix (Fin m₂) (Fin n) ℝ) (x : Fin n → ℝ) :
    vsplitL (vstackMatrix A B *ᵥ x) = A *ᵥ x := by
  ext i₁
  simp [vsplitL, vstackMatrix, Matrix.mulVec, dotProduct]

theorem vsplitR_vstack_mulVec {m₁ m₂ n : ℕ}
    (A : Matrix (Fin m₁) (Fin n) ℝ) (B : Matrix (Fin m₂) (Fin n) ℝ) (x : Fin n → ℝ) :
    vsplitR (vstackMatrix A B *ᵥ x) = B *ᵥ x := by
  ext i₂
  simp [vsplitR, vstackMatrix, Matrix.mulVec, dotProduct]

/-- Linear sketch matrix for one fine `(1 ± η)`-`F_p` trial. -/
@[expose] noncomputable def fpTrialMatrix {ℓ₀ b₀ ℓ b n : ℕ} (p : ℝ)
    (seed : FpTrialSeed ℓ₀ b₀ ℓ b n) : Matrix (Fin (fpTrialDim ℓ₀ b₀ ℓ b)) (Fin n) ℝ :=
  let ⟨sCoarse, sHMed, sHRow, u, sLMed, sLRow⟩ := seed
  vstackMatrix (coarseFpMatrix p sCoarse)
    (vstackMatrix (countSketchVecMatrix sHMed)
      (vstackMatrix (singleRowMatrix sHRow)
        (vstackMatrix (coarseTrialMatrix p (u, sLMed))
          (scaledSingleRowMatrix p u sLRow))))

/-- Decoder for one fine `(1 ± η)`-`F_p` trial from its linear sketch `w`. -/
@[expose] noncomputable def fpTrialDecode {ℓ₀ b₀ ℓ b n : ℕ} (p η : ℝ)
    (seed : FpTrialSeed ℓ₀ b₀ ℓ b n) (w : Fin (fpTrialDim ℓ₀ b₀ ℓ b) → ℝ) : ℝ :=
  let ⟨sCoarse, sHMed, sHRow, _u, sLMed, sLRow⟩ := seed
  let wCoarse := vsplitL w
  let r1 := vsplitR w
  let wHMed := vsplitL r1
  let r2 := vsplitR r1
  let wHRow := vsplitL r2
  let r3 := vsplitR r2
  let wLMed := vsplitL r3
  let wLRow := vsplitR r3
  let Ftilde := coarseFpDecode p sCoarse wCoarse
  if Ftilde ≤ 0 then 0
  else
    let T := fpThreshConst p * η ^ 2 * Ftilde
    let τ := T ^ (1 / p)
    let ytilde := countSketchDecodeVec sHMed wHMed
    let ztilde := countSketchDecodeVec sLMed wLMed
    let F_H := ∑ i : Fin n,
      if τ / 2 ≤ |ytilde i| then
        let a := ytilde i
        let yRow := csSign (sHRow i).2 * wHRow (sHRow i).1
        |a| ^ p + p * |a| ^ (p - 2) * a * (yRow - a)
      else 0
    let F_L := (T / rampConst p) * ∑ i : Fin n,
      if ¬ (τ / 2 ≤ |ytilde i|) ∧ (3 / 4 : ℝ) * τ ≤ |ztilde i| then
        let zRow := csSign (sLRow i).2 * wLRow (sLRow i).1
        rampPhi (zRow / τ)
      else 0
    F_H + F_L

/-- Linear sketch matrix for `R_fp` independent fine `(1 ± η)`-`F_p` trials. -/
@[expose] noncomputable def fpSketchMatrix {R_fp ℓ₀ b₀ ℓ b n : ℕ} (p : ℝ)
    (seeds : Fin R_fp → FpTrialSeed ℓ₀ b₀ ℓ b n) :
    Matrix (Fin (R_fp * fpTrialDim ℓ₀ b₀ ℓ b)) (Fin n) ℝ :=
  Matrix.of fun idx j ↦
    let q := finProdFinEquiv.symm idx
    fpTrialMatrix p (seeds q.1) q.2 j

/-- Median decoder for the `R_fp`-trial fine `(1 ± η)`-`F_p` sketch. -/
@[expose] noncomputable def fpSketchDecode {R_fp ℓ₀ b₀ ℓ b n : ℕ} (p η : ℝ)
    (seeds : Fin R_fp → FpTrialSeed ℓ₀ b₀ ℓ b n)
    (w : Fin (R_fp * fpTrialDim ℓ₀ b₀ ℓ b) → ℝ) : ℝ :=
  Cslib.median fun r : Fin R_fp ↦
    fpTrialDecode p η (seeds r) fun q ↦ w (finProdFinEquiv (r, q))

theorem fpSketchDecode_mulVec {R_fp ℓ₀ b₀ ℓ b n : ℕ} (p η : ℝ)
    (seeds : Fin R_fp → FpTrialSeed ℓ₀ b₀ ℓ b n) (y : Fin n → ℝ) :
    fpSketchDecode p η seeds (fpSketchMatrix p seeds *ᵥ y) =
      Cslib.median fun r : Fin R_fp ↦
        fpTrialDecode p η (seeds r) (fpTrialMatrix p (seeds r) *ᵥ y) := by
  unfold fpSketchDecode
  congr 1; funext r; congr 1; funext q
  simp only [Matrix.mulVec, dotProduct, fpSketchMatrix, Matrix.of_apply,
    finProdFinEquiv.symm_apply_apply]

/-- Explicit bucket count lower bound for the fine `(1 ± η)`-`F_p` trial. -/
@[expose] noncomputable def fpFineBucketMin (p η : ℝ) (n : ℕ) : ℝ :=
  (10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) *
    η ^ (-(2 * p / (p - 1))) * (n : ℝ) ^ (1 - 2 / p)

/-- Explicit product formula for `fpFineBucketMin`. -/
theorem fpFineBucketMin_eq (p η : ℝ) (n : ℕ) :
    fpFineBucketMin p η n =
      (10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) *
        η ^ (-(2 * p / (p - 1))) * (n : ℝ) ^ (1 - 2 / p) := rfl

/-- Evaluation of `fpTrialDecode` on a sketched vector `fpTrialMatrix p seed *ᵥ y` when the
coarse estimate `Ftilde` is strictly positive. -/
theorem fpTrialDecode_mulVec_of_pos {ℓ₀ b₀ ℓ b n : ℕ} {p η : ℝ}
    (seed : FpTrialSeed ℓ₀ b₀ ℓ b n) (y : Fin n → ℝ)
    (hFtilde_pos : 0 < coarseFpDecode p seed.coarse (coarseFpMatrix p seed.coarse *ᵥ y)) :
    let Ftilde := coarseFpDecode p seed.coarse (coarseFpMatrix p seed.coarse *ᵥ y)
    let T := fpThreshConst p * η ^ 2 * Ftilde
    let τ := T ^ (1 / p)
    let ytilde := countSketchVecEst seed.hMed y
    let z := gridScaleVec p seed.grid y
    let ztilde := countSketchVecEst seed.lMed z
    fpTrialDecode p η seed (fpTrialMatrix p seed *ᵥ y) =
      (∑ i : Fin n,
        if τ / 2 ≤ |ytilde i| then
          |ytilde i| ^ p +
            p * |ytilde i| ^ (p - 2) * ytilde i * (countSketchRowEst seed.hRow y i - ytilde i)
        else 0) +
      (T / rampConst p) * ∑ i : Fin n,
        if ¬ (τ / 2 ≤ |ytilde i|) ∧ (3 / 4 : ℝ) * τ ≤ |ztilde i| then
          rampPhi (countSketchRowEst seed.lRow z i / τ)
        else 0 := by
  rcases seed with ⟨sCoarse, sHMed, sHRow, u, sLMed, sLRow⟩
  intro Ftilde T τ ytilde z ztilde
  unfold fpTrialDecode fpTrialMatrix
  simp only [vsplitL_vstack_mulVec, vsplitR_vstack_mulVec,
    countSketchDecodeVec_mulVec, coarseTrialMatrix_mulVec, scaledSingleRowMatrix_mulVec,
    singleRowMatrix_mulVec]
  change (if Ftilde ≤ 0 then 0 else _) = _
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hFtilde_pos))]
  rfl

/-- Evaluation of `fpTrialDecode` on the zero sketch vector when the coarse estimate vanishes. -/
theorem fpTrialDecode_zero_of_coarse_zero {ℓ₀ b₀ ℓ b n : ℕ} {p η : ℝ}
    (seed : FpTrialSeed ℓ₀ b₀ ℓ b n) (h0 : coarseFpDecode p seed.coarse 0 = 0) :
    fpTrialDecode p η seed 0 = 0 := by
  rcases seed with ⟨sCoarse, sHMed, sHRow, u, sLMed, sLRow⟩
  unfold fpTrialDecode
  have hvl0 : vsplitL (0 : Fin (fpTrialDim ℓ₀ b₀ ℓ b) → ℝ) = 0 := by ext i; rfl
  simp only [hvl0, h0, le_refl, ↓reduceIte]

/-- Hölder bound `‖y‖_2^2 ≤ n^(1 - 2/p) * ‖y‖_p^2` for `p > 2`. -/
theorem lpNormPow_two_le_card_rpow {n : ℕ} {p : ℝ} (hp : 2 < p) (y : Fin n → ℝ) :
    lpNormPow 2 y ≤ (n : ℝ) ^ (1 - 2 / p) * lpNorm p y ^ 2 := by
  have hh := sum_sq_le_sum_rpow_mul_card hp (Finset.univ : Finset (Fin n)) y
  rw [Finset.card_univ, Fintype.card_fin] at hh
  have hY2 : (∑ i : Fin n, |y i| ^ p) ^ (2 / p) = lpNorm p y ^ 2 := by
    rw [lpNorm_eq_rpow, lpNormPow_eq_sum]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _)]
    congr 1; push_cast; ring
  rw [hY2] at hh
  simpa [lpNormPow_eq_sum, mul_comm] using hh

/-! ### Factored Heavy-Part and Light-Grid Bounds for `fpTrial` -/

/-- Step 2b: Deterministic heavy-coordinate Taylor error is at most `(η / 10) * F`. -/
theorem fpFine_heavy_taylor_le {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) {p η τ δ_y : ℝ}
    (hp : 2 < p) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hτ_pos : 0 < τ)
    (hb_ge : fpFineBucketMin p η n ≤ (b : ℝ))
    {y ytilde : Fin n → ℝ} (hF_pos : 0 < lpNormPow p y)
    (hτ2_ge : (1 / 9000000 : ℝ) * η ^ (4 / p) * lpNorm p y ^ 2 ≤ τ ^ 2)
    (hδy_sq : δ_y ^ 2 = 8 * lpNormPow 2 y / (b : ℝ))
    (hytilde_err : ∀ i : Fin n, |ytilde i - y i| ≤ δ_y)
    {Hhat : Finset (Fin n)}
    (hHeavy_ge : ∀ i ∈ Hhat, τ / 4 ≤ |y i| ∧ |ytilde i| ≤ 2 * |y i|) :
    |∑ i ∈ Hhat, (|ytilde i| ^ p + p * |ytilde i| ^ (p - 2) * ytilde i * (y i - ytilde i)) -
      ∑ i ∈ Hhat, |y i| ^ p| ≤ (η / 10) * lpNormPow p y := by
  have hp0 : 0 < p := by linarith
  have hpm2 : 0 < p - 2 := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hη_le1 : η ≤ 1 := by linarith
  let F := lpNormPow p y
  let Y := lpNorm p y
  have hp_div_ge1 : (1 : ℝ) ≤ p / (p - 2) := by rw [one_le_div hpm2]; linarith
  have hη_neg14 : (10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) *
      η ^ (-(1 + 4 / p)) * (n : ℝ) ^ (1 - 2 / p) ≤ (b : ℝ) := by
    refine le_trans ?_ hb_ge
    unfold fpFineBucketMin
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_neg_le_optimal_exponent hp hη0 hη_le1).2 (by positivity))
      (by positivity)
  have hy2_le : lpNormPow 2 y ≤ (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 :=
    lpNormPow_two_le_card_rpow hp y
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ Hhat,
      |(|ytilde i| ^ p + p * |ytilde i| ^ (p - 2) * ytilde i * (y i - ytilde i)) - |y i| ^ p| ≤
      16 * p ^ 2 * (2 : ℝ) ^ p * (δ_y ^ 2 / τ ^ 2) * |y i| ^ p := by
    intro i hi
    have hrew : (|ytilde i| ^ p + p * |ytilde i| ^ (p - 2) * ytilde i * (y i - ytilde i)) -
        |y i| ^ p = -(|y i| ^ p - |ytilde i| ^ p -
        p * |ytilde i| ^ (p - 2) * ytilde i * (y i - ytilde i)) := by ring
    rw [hrew, abs_neg]
    have ht := abs_rpow_sub_linear_le hp (ytilde i) (y i)
    have hmax : max |ytilde i| |y i| ≤ 2 * |y i| :=
      max_le (hHeavy_ge i hi).2 (by linarith [abs_nonneg (y i)])
    have hmpow : (max |ytilde i| |y i|) ^ (p - 2) ≤ (2 : ℝ) ^ p * |y i| ^ (p - 2) := by
      calc (max |ytilde i| |y i|) ^ (p - 2)
          ≤ (2 * |y i|) ^ (p - 2) := Real.rpow_le_rpow (by positivity) hmax hpm2.le
        _ = (2 : ℝ) ^ (p - 2) * |y i| ^ (p - 2) := Real.mul_rpow (by norm_num) (abs_nonneg _)
        _ ≤ (2 : ℝ) ^ p * |y i| ^ (p - 2) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
              (Real.rpow_nonneg (abs_nonneg _) _)
    have hdiff_sq : (y i - ytilde i) ^ 2 ≤ δ_y ^ 2 := by
      rw [← sq_abs, abs_sub_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) (hytilde_err i) 2
    have hy_pm2 : |y i| ^ (p - 2) ≤ (16 / τ ^ 2) * |y i| ^ p := by
      have hy_pos : 0 < |y i| := lt_of_lt_of_le (by positivity) (hHeavy_ge i hi).1
      have hsq_ge : (τ / 4) ^ 2 ≤ |y i| ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hHeavy_ge i hi).1 2
      have hsplit : |y i| ^ p = |y i| ^ (p - 2) * |y i| ^ 2 := by
        conv_lhs => rw [show p = (p - 2) + (2 : ℕ) by push_cast; ring,
          Real.rpow_add hy_pos, Real.rpow_natCast]
      rw [hsplit]
      have h1 : (τ ^ 2 / 16) * |y i| ^ (p - 2) ≤ |y i| ^ (p - 2) * |y i| ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq_ge (Real.rpow_nonneg (abs_nonneg (y i)) (p - 2))
        linarith only [this, show (τ / 4) ^ 2 = τ ^ 2 / 16 by ring]
      calc |y i| ^ (p - 2) = (16 / τ ^ 2) * ((τ ^ 2 / 16) * |y i| ^ (p - 2)) := by
            field_simp [hτ_pos.ne']
        _ ≤ (16 / τ ^ 2) * (|y i| ^ (p - 2) * |y i| ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hpp : p * (p - 1) ≤ p ^ 2 := by nlinarith only [hp]
    refine ht.trans ?_
    calc p * (p - 1) * (max |ytilde i| |y i|) ^ (p - 2) * (y i - ytilde i) ^ 2
        ≤ p ^ 2 * ((2 : ℝ) ^ p * |y i| ^ (p - 2)) * δ_y ^ 2 :=
          mul_le_mul (mul_le_mul hpp hmpow (Real.rpow_nonneg (by positivity) _) (by positivity))
            hdiff_sq (sq_nonneg _) (by positivity)
      _ ≤ p ^ 2 * ((2 : ℝ) ^ p * ((16 / τ ^ 2) * |y i| ^ p)) * δ_y ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hy_pm2 (by positivity)) (by positivity)) (sq_nonneg _)
      _ = 16 * p ^ 2 * (2 : ℝ) ^ p * (δ_y ^ 2 / τ ^ 2) * |y i| ^ p := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hsum_le : ∑ i ∈ Hhat, |y i| ^ p ≤ F :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hF_pos.le
  rw [hδy_sq, div_div, ← mul_div_assoc,
    div_le_div_iff₀ (mul_pos hb_pos (sq_pos_of_pos hτ_pos)) (by norm_num)]
  have hη_split : η ^ (-(1 + 4 / p)) * (η * η ^ (4 / p)) = 1 := by
    have h1 : η * η ^ (4 / p) = η ^ (1 + 4 / p) := by
      calc η * η ^ (4 / p) = η ^ (1 : ℝ) * η ^ (4 / p) := by rw [Real.rpow_one]
        _ = η ^ (1 + 4 / p) := (Real.rpow_add hη0 _ _).symm
    rw [h1, ← Real.rpow_add hη0]; simp
  have h1 : 16 * p ^ 2 * (2 : ℝ) ^ p * (8 * lpNormPow 2 y) * 10 ≤
      1280 * p ^ 2 * (2 : ℝ) ^ p * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by
    have := mul_le_mul_of_nonneg_left hy2_le
      (show 0 ≤ 1280 * p ^ 2 * (2 : ℝ) ^ p by positivity)
    linarith only [this]
  have h2 : 1280 * p ^ 2 * (2 : ℝ) ^ p * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 ≤
      η * ((b : ℝ) * ((1 / 9000000 : ℝ) * η ^ (4 / p) * Y ^ 2)) := by
    have hcoeff : 1280 * 9000000 * p ^ 2 * (2 : ℝ) ^ p ≤
        (10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) := by
      have h2p_le : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (4 * p) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_div_ge1
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (4 * p))) (sq_nonneg p)
      rw [mul_one, ← mul_assoc] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left h2p_le (sq_nonneg p)
      have hnn : 0 ≤ p ^ 2 * (2 : ℝ) ^ p := by positivity
      linarith only [hmul, hmul2, hnn]
    have hb_sub : 1280 * 9000000 * p ^ 2 * (2 : ℝ) ^ p * η ^ (-(1 + 4 / p)) *
        (n : ℝ) ^ (1 - 2 / p) ≤ (b : ℝ) :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hη0.le _))
        (Real.rpow_nonneg hn_pos.le _)).trans hη_neg14
    have hmul := mul_le_mul_of_nonneg_right hb_sub
      (show 0 ≤ (1 / 9000000 : ℝ) * (η * η ^ (4 / p)) * Y ^ 2 by positivity)
    have heq : 1280 * 9000000 * p ^ 2 * (2 : ℝ) ^ p * η ^ (-(1 + 4 / p)) *
        (n : ℝ) ^ (1 - 2 / p) * ((1 / 9000000 : ℝ) * (η * η ^ (4 / p)) * Y ^ 2) =
        1280 * p ^ 2 * (2 : ℝ) ^ p * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by
      calc _ = 1280 * p ^ 2 * (2 : ℝ) ^ p * (η ^ (-(1 + 4 / p)) * (η * η ^ (4 / p))) *
            (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by ring
        _ = 1280 * p ^ 2 * (2 : ℝ) ^ p * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by
            rw [hη_split, mul_one]
    linarith only [hmul, heq]
  exact h1.trans (h2.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ2_ge hb_pos.le) hη0.le))

/-- Step 3: Heavy single-row linear noise exceeds `(η / 10) * F` w.p. at most `1 / 40`. -/
theorem fpFine_heavyRow_bad_le {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) {p η : ℝ}
    (hp : 2 < p) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hb_ge : fpFineBucketMin p η n ≤ (b : ℝ))
    {y ytilde : Fin n → ℝ} (hF_pos : 0 < lpNormPow p y)
    {Hhat : Finset (Fin n)} (hHeavy_le : ∀ i ∈ Hhat, |ytilde i| ≤ 2 * |y i|) :
    ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ *
      ((@Finset.filter _ (fun sHRow : Fin n → Fin b × Bool ↦
        (η / 10) * lpNormPow p y <
          |∑ i : Fin n, (if i ∈ Hhat then p * |ytilde i| ^ (p - 2) * ytilde i else 0) *
            (countSketchRowEst sHRow y i - y i)|)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤ 1 / 40 := by
  classical
  rw [Finset.filter_congr_decidable _ _ (Classical.decPred _)]
  have hp0 : 0 < p := by linarith
  have hpm2 : 0 < p - 2 := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hη_le1 : η ≤ 1 := by linarith
  let F := lpNormPow p y
  let Y := lpNorm p y
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hF_pos _
  have hYp : Y ^ p = F := lpNorm_rpow hp0.ne' y
  have hp_div_ge1 : (1 : ℝ) ≤ p / (p - 2) := by rw [one_le_div hpm2]; linarith
  have hn_pow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 2 / p) := by
    refine Real.one_le_rpow (by exact_mod_cast hn) ?_
    have : 2 / p < 1 := (div_lt_one hp0).mpr hp
    linarith
  have hη_neg2 : (10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) *
      η ^ (-(2 : ℝ)) * (n : ℝ) ^ (1 - 2 / p) ≤ (b : ℝ) := by
    refine le_trans ?_ hb_ge
    unfold fpFineBucketMin
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_neg_le_optimal_exponent hp hη0 hη_le1).1 (by positivity))
      (by positivity)
  have hy2_le : lpNormPow 2 y ≤ (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 :=
    lpNormPow_two_le_card_rpow hp y
  let cH : Fin n → ℝ := fun i ↦ if i ∈ Hhat then p * |ytilde i| ^ (p - 2) * ytilde i else 0
  let BadHRow := Finset.univ.filter fun sHRow : Fin n → Fin b × Bool ↦
    (η / 10) * F < |∑ i : Fin n, cH i * (countSketchRowEst sHRow y i - y i)|
  change ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * (BadHRow.card : ℝ) ≤ 1 / 40
  have hvar := single_row_linear_noise_sq_avg hb cH y
  have hcard_eq : (Fintype.card (Fin n → Fin b × Bool) : ℝ) = (b : ℝ) ^ n * (2 : ℝ) ^ n := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_pow]
  have hci_le : ∀ i : Fin n, |cH i| ≤
      if i ∈ Hhat then p * (2 : ℝ) ^ p * |y i| ^ (p - 1) else 0 := by
    intro i
    by_cases hi : i ∈ Hhat
    · simp only [cH, hi, ↓reduceIte, abs_mul, abs_of_pos hp0,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hpow_eq : |ytilde i| ^ (p - 2) * |ytilde i| = |ytilde i| ^ (p - 1) := by
        by_cases h0 : |ytilde i| = 0
        · rw [h0, mul_zero, Real.zero_rpow (by linarith)]
        · have hpos : 0 < |ytilde i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
          conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
      rw [mul_assoc, hpow_eq]
      have h1 : |ytilde i| ^ (p - 1) ≤ (2 * |y i|) ^ (p - 1) :=
        Real.rpow_le_rpow (abs_nonneg _) (hHeavy_le i hi) (by linarith)
      rw [Real.mul_rpow (by norm_num) (abs_nonneg _)] at h1
      have h2 : (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ p :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h3 : |ytilde i| ^ (p - 1) ≤ (2 : ℝ) ^ p * |y i| ^ (p - 1) :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (abs_nonneg _) _))
      nlinarith only [hp0, h3]
    · simp [cH, hi]
  have hsum_cv : ∑ i : Fin n, |cH i * y i| ≤ p * (2 : ℝ) ^ p * F := by
    calc ∑ i : Fin n, |cH i * y i|
        = ∑ i : Fin n, |cH i| * |y i| := by simp_rw [abs_mul]
      _ ≤ ∑ i : Fin n, p * (2 : ℝ) ^ p * |y i| ^ p := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 := mul_le_mul_of_nonneg_right (hci_le i) (abs_nonneg (y i))
          refine h1.trans ?_
          split_ifs
          · by_cases hy0 : |y i| = 0
            · rw [hy0, mul_zero, Real.zero_rpow hp0.ne', mul_zero]
            · have hypos : 0 < |y i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hy0)
              have hmul : |y i| ^ (p - 1) * |y i| = |y i| ^ p := by
                conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hypos, Real.rpow_one]
              rw [mul_assoc, hmul]
          · rw [zero_mul]; positivity
      _ = p * (2 : ℝ) ^ p * F := (Finset.mul_sum _ _ _).symm
  have hsum_c2 : ∑ i : Fin n, cH i ^ 2 ≤ p ^ 2 * (2 : ℝ) ^ (2 * p) * Y ^ (2 * p - 2) := by
    have hterm : ∀ i : Fin n, cH i ^ 2 ≤ p ^ 2 * (2 : ℝ) ^ (2 * p) * Y ^ (p - 2) * |y i| ^ p := by
      intro i
      rw [← sq_abs]
      have hsq : |cH i| ^ 2 ≤ (p * (2 : ℝ) ^ p * |y i| ^ (p - 1)) ^ 2 := by
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        refine (hci_le i).trans ?_
        split_ifs
        · exact le_rfl
        · positivity
      refine hsq.trans ?_
      have hpow2 : (|y i| ^ (p - 1)) ^ 2 = |y i| ^ (p - 2) * |y i| ^ p := by
        by_cases hy0 : |y i| = 0
        · rw [hy0, Real.zero_rpow (by linarith), zero_pow (by norm_num),
            Real.zero_rpow hp0.ne', mul_zero]
        · have hypos : 0 < |y i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hy0)
          rw [← Real.rpow_natCast, ← Real.rpow_mul hypos.le, ← Real.rpow_add hypos]
          congr 1; push_cast; ring
      have hy_le_Y : |y i| ≤ Y := by
        have hle : |y i| ^ p ≤ F :=
          Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (y j)) p)
            (Finset.mem_univ i)
        have h := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle
          (show 0 ≤ 1 / p by positivity)
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at h
        exact h
      have hy_pm2 : |y i| ^ (p - 2) ≤ Y ^ (p - 2) :=
        Real.rpow_le_rpow (abs_nonneg _) hy_le_Y hpm2.le
      rw [mul_pow, mul_pow, show ((2 : ℝ) ^ p) ^ 2 = (2 : ℝ) ^ (2 * p) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring, hpow2]
      have h1 := mul_le_mul_of_nonneg_right hy_pm2 (Real.rpow_nonneg (abs_nonneg (y i)) p)
      calc p ^ 2 * (2 : ℝ) ^ (2 * p) * (|y i| ^ (p - 2) * |y i| ^ p)
          ≤ p ^ 2 * (2 : ℝ) ^ (2 * p) * (Y ^ (p - 2) * |y i| ^ p) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = p ^ 2 * (2 : ℝ) ^ (2 * p) * Y ^ (p - 2) * |y i| ^ p := by ring
    calc ∑ i : Fin n, cH i ^ 2
        ≤ ∑ i : Fin n, p ^ 2 * (2 : ℝ) ^ (2 * p) * Y ^ (p - 2) * |y i| ^ p :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = p ^ 2 * (2 : ℝ) ^ (2 * p) * (Y ^ (p - 2) * F) := by
          have hsumF : ∑ i : Fin n, |y i| ^ p = F := rfl
          rw [← Finset.mul_sum, hsumF]; ring
      _ = p ^ 2 * (2 : ℝ) ^ (2 * p) * Y ^ (2 * p - 2) := by
          congr 1; rw [← hYp, ← Real.rpow_add hY_pos]; congr 1; ring
  have hsum_y2 : ∑ j : Fin n, y j ^ 2 ≤ (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by
    have h2 : ∑ j : Fin n, y j ^ 2 = lpNormPow 2 y := by
      rw [lpNormPow_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rwa [h2]
  have hY_comb : Y ^ 2 * Y ^ (2 * p - 2) = F ^ 2 := by
    rw [show Y ^ 2 = Y ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hY_pos,
      show (2 : ℝ) + (2 * p - 2) = p * (2 : ℕ) by push_cast; ring,
      Real.rpow_mul hY_pos.le, Real.rpow_natCast, hYp]
  have hvar_le : ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ *
      ∑ row : Fin n → Fin b × Bool, (∑ i : Fin n, cH i * (countSketchRowEst row y i - y i)) ^ 2 ≤
      (b : ℝ)⁻¹ * (2 * p ^ 2 * (2 : ℝ) ^ (2 * p) * (n : ℝ) ^ (1 - 2 / p) * F ^ 2) := by
    rw [hcard_eq]
    refine hvar.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hterm1 : (∑ j : Fin n, y j ^ 2) * (∑ i : Fin n, cH i ^ 2) ≤
        p ^ 2 * (2 : ℝ) ^ (2 * p) * (n : ℝ) ^ (1 - 2 / p) * F ^ 2 := by
      calc (∑ j : Fin n, y j ^ 2) * (∑ i : Fin n, cH i ^ 2)
          ≤ ((n : ℝ) ^ (1 - 2 / p) * Y ^ 2) * (p ^ 2 * (2 : ℝ) ^ (2 * p) * Y ^ (2 * p - 2)) :=
            mul_le_mul hsum_y2 hsum_c2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = p ^ 2 * (2 : ℝ) ^ (2 * p) * (n : ℝ) ^ (1 - 2 / p) * (Y ^ 2 * Y ^ (2 * p - 2)) := by
            ring
        _ = p ^ 2 * (2 : ℝ) ^ (2 * p) * (n : ℝ) ^ (1 - 2 / p) * F ^ 2 := by rw [hY_comb]
    have hterm2 : (∑ i : Fin n, |cH i * y i|) ^ 2 ≤
        p ^ 2 * (2 : ℝ) ^ (2 * p) * (n : ℝ) ^ (1 - 2 / p) * F ^ 2 := by
      have h1 : (∑ i : Fin n, |cH i * y i|) ^ 2 ≤ (p * (2 : ℝ) ^ p * F) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_cv 2
      have h2 : (p * (2 : ℝ) ^ p * F) ^ 2 = p ^ 2 * (2 : ℝ) ^ (2 * p) * F ^ 2 := by
        rw [mul_pow, mul_pow, show ((2 : ℝ) ^ p) ^ 2 = (2 : ℝ) ^ (2 * p) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring]
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left hn_pow_ge1 (show 0 ≤ p ^ 2 * (2 : ℝ) ^ (2 * p) * F ^ 2
        by positivity)
      linarith only [h1, h3]
    linarith only [hterm1, hterm2]
  have hmarkov : ((η / 10) * F) ^ 2 *
      (((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * (BadHRow.card : ℝ)) ≤
      ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ *
        ∑ row : Fin n → Fin b × Bool,
          (∑ i : Fin n, cH i * (countSketchRowEst row y i - y i)) ^ 2 := by
    rw [show ((η / 10) * F) ^ 2 *
        (((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * (BadHRow.card : ℝ)) =
        ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * ∑ _r ∈ BadHRow, ((η / 10) * F) ^ 2 by
      rw [Finset.sum_const, nsmul_eq_mul]; ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ _r ∈ BadHRow, ((η / 10) * F) ^ 2
        ≤ ∑ r ∈ BadHRow, (∑ i : Fin n, cH i * (countSketchRowEst r y i - y i)) ^ 2 := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          conv_rhs => rw [← sq_abs]
          exact pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hr).2.le 2
      _ ≤ ∑ r : Fin n → Fin b × Bool,
            (∑ i : Fin n, cH i * (countSketchRowEst r y i - y i)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have h40 : ((η / 10) * F) ^ 2 *
      (((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * (BadHRow.card : ℝ)) ≤
      ((η / 10) * F) ^ 2 * (1 / 40) := by
    refine (hmarkov.trans hvar_le).trans ?_
    rw [inv_mul_le_iff₀ hb_pos]
    have hη2_eq : η ^ (-(2 : ℝ)) * η ^ 2 = 1 := by
      rw [show η ^ 2 = η ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hη0]; simp
    have hb_big : 8000 * p ^ 2 * (2 : ℝ) ^ (2 * p) * η ^ (-(2 : ℝ)) *
        (n : ℝ) ^ (1 - 2 / p) ≤ (b : ℝ) := by
      refine le_trans ?_ hη_neg2
      have h2le : (2 : ℝ) ^ (2 * p) ≤ (2 : ℝ) ^ (4 * p) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hcoeff : 8000 * p ^ 2 * (2 : ℝ) ^ (2 * p) ≤
          (10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) := by
        have h1 := mul_le_mul_of_nonneg_left h2le (sq_nonneg p)
        have h2 := mul_le_mul_of_nonneg_left hp_div_ge1
          (show 0 ≤ p ^ 2 * (2 : ℝ) ^ (4 * p) by positivity)
        have hnn : 0 ≤ p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) := by positivity
        nlinarith only [h1, h2, hnn]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hη0.le _))
        (Real.rpow_nonneg hn_pos.le _)
    have hmul := mul_le_mul_of_nonneg_right hb_big
      (show 0 ≤ ((η / 10) * F) ^ 2 * (1 / 40) by positivity)
    have heq : 8000 * p ^ 2 * (2 : ℝ) ^ (2 * p) * η ^ (-(2 : ℝ)) * (n : ℝ) ^ (1 - 2 / p) *
        (((η / 10) * F) ^ 2 * (1 / 40)) =
        2 * p ^ 2 * (2 : ℝ) ^ (2 * p) * (n : ℝ) ^ (1 - 2 / p) * F ^ 2 := by
      calc _ = 2 * p ^ 2 * (2 : ℝ) ^ (2 * p) * (η ^ (-(2 : ℝ)) * η ^ 2) *
            (n : ℝ) ^ (1 - 2 / p) * F ^ 2 := by ring
        _ = 2 * p ^ 2 * (2 : ℝ) ^ (2 * p) * (n : ℝ) ^ (1 - 2 / p) * F ^ 2 := by
            rw [hη2_eq, mul_one]
    linarith only [hmul, heq]
  exact le_of_mul_le_mul_left h40 (by positivity)

/-- Step 4: Combined bad-grid event (`BadUNorm ∪ BadUAct ∪ BadUVar`) has prob `≤ 3 / 40`. -/
theorem fpFine_lightGrid_bad_le {n : ℕ} (hn : 1 ≤ n) {p η Ftilde : ℝ}
    (hp : 2 < p) (hη0 : 0 < η) {y : Fin n → ℝ} (hF_pos : 0 < lpNormPow p y)
    (hFtilde_lo : lpNormPow p y / 8 ≤ Ftilde) (hFtilde_hi : Ftilde ≤ 40 * lpNormPow p y)
    (Hhat : Finset (Fin n))
    (hLight_le : ∀ i ∉ Hhat, |y i| ≤ (fpThreshConst p * η ^ 2 * Ftilde) ^ (1 / p)) :
    let M : ℕ := 2 * n
    let T : ℝ := fpThreshConst p * η ^ 2 * Ftilde
    let τ : ℝ := T ^ (1 / p)
    let g_ramp : Fin n → Fin M → ℝ := fun i j ↦
      (T / rampConst p) * rampPhi (|y i| / (τ * (gridPt M j) ^ (1 / p)))
    let μ_ramp : Fin n → ℝ := fun i ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, g_ramp i j
    let A_of : (Fin n → Fin M) → Finset (Fin n) := fun u ↦
      @Finset.filter _ (fun i : Fin n ↦ τ / 2 ≤ |gridScaleVec p u y i|) (Classical.decPred _) Hhatᶜ
    let BadUNorm := @Finset.filter _ (fun u : Fin n → Fin M ↦
      40 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * lpNorm p y ^ 2 <
        lpNormPow 2 (gridScaleVec p u y)) (Classical.decPred _) Finset.univ
    let BadUAct := @Finset.filter _ (fun u : Fin n → Fin M ↦
      40 * (2 : ℝ) ^ p * lpNormPow p y / T < ((A_of u).card : ℝ)) (Classical.decPred _) Finset.univ
    let BadUVar := @Finset.filter _ (fun u : Fin n → Fin M ↦
      (η / 10) * lpNormPow p y < |∑ i ∈ Hhatᶜ, (g_ramp i (u i) - μ_ramp i)|)
      (Classical.decPred _) Finset.univ
    ((Fintype.card (Fin n → Fin M) : ℝ))⁻¹ * ((BadUNorm ∪ BadUAct ∪ BadUVar).card : ℝ) ≤
      3 / 40 := by
  classical
  intro M T τ g_ramp μ_ramp A_of BadUNorm BadUAct BadUVar
  have hp0 : 0 < p := by linarith
  have hpm2 : 0 < p - 2 := by linarith
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let F := lpNormPow p y
  let Y := lpNorm p y
  have hFtilde_pos : 0 < Ftilde := by linarith
  have hT_pos : 0 < T := by dsimp [T, fpThreshConst]; positivity
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hT_pos _
  have hτp : τ ^ p = T := by
    dsimp [τ]; rw [← Real.rpow_mul hT_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hcp_bounds := rampConst_bounds hp
  have hcp_pos : 0 < rampConst p := lt_of_lt_of_le (by positivity) hcp_bounds.1
  let U := Fin n → Fin M
  have hU_card : (Fintype.card U : ℝ) = (M : ℝ) ^ n := by simp [U, Fintype.card_fin]
  have hy2_le : lpNormPow 2 y ≤ (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 :=
    lpNormPow_two_le_card_rpow hp y
  have hBadUNorm : ((M : ℝ) ^ n)⁻¹ * (BadUNorm.card : ℝ) ≤ 1 / 40 := by
    let Bnorm : ℝ := 40 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2
    have hBnorm_pos : 0 < Bnorm := by
      have hY_pos : 0 < Y := Real.rpow_pos_of_pos hF_pos _
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      dsimp [Bnorm]; positivity
    have havg : ((M : ℝ) ^ n)⁻¹ * ∑ u : U, lpNormPow 2 (gridScaleVec p u y) ≤
        (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by
      have hterm : ∀ u : U, lpNormPow 2 (gridScaleVec p u y) =
          ∑ i : Fin n, |y i| ^ (2 : ℝ) * (gridPt M (u i)) ^ (-(2 / p)) := fun u ↦ by
        rw [lpNormPow_eq_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hg := gridPt_pos hM (u i)
        simp only [gridScaleVec_apply, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hg _),
          Real.mul_rpow (abs_nonneg _) (Real.rpow_pos_of_pos hg _).le, ← Real.rpow_mul hg.le]
        congr 2; ring
      simp_rw [hterm]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hcoord : ∀ i : Fin n,
          ((M : ℝ) ^ n)⁻¹ * ∑ u : U, |y i| ^ (2 : ℝ) * (gridPt M (u i)) ^ (-(2 / p)) ≤
          (p / (p - 2)) * |y i| ^ (2 : ℝ) := by
        intro i
        let eI : U ≃ Fin M × ({ t : Fin n // t ≠ i } → Fin M) :=
          { toFun := fun u ↦ (u i, fun t ↦ u t.1)
            invFun := fun q t ↦ if ht : t = i then q.1 else q.2 ⟨t, ht⟩
            left_inv := fun u ↦ by funext t; by_cases ht : t = i <;> simp [ht]
            right_inv := fun ⟨j, r⟩ ↦
              Prod.ext (by simp) (funext fun ⟨t, ht⟩ ↦ by simp [ht]) }
        rw [Fintype.sum_equiv eI
          (fun u ↦ |y i| ^ (2 : ℝ) * (gridPt M (u i)) ^ (-(2 / p)))
          (fun q ↦ |y i| ^ (2 : ℝ) * (gridPt M q.1) ^ (-(2 / p)))
          (fun _ ↦ rfl), Fintype.sum_prod_type]
        simp_rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, ← Finset.mul_sum]
        have hsub_n : Fintype.card { t : Fin n // t ≠ i } + 1 = n := by
          have h1 : Fintype.card { t : Fin n // t = i } = 1 := Fintype.card_unique
          have h2 : Fintype.card { t : Fin n // t ≠ i } =
              Fintype.card (Fin n) - Fintype.card { t : Fin n // t = i } :=
            Fintype.card_subtype_compl (p := fun t : Fin n ↦ t = i)
          rw [h1, Fintype.card_fin] at h2; omega
        have hpow : (M : ℝ) ^ n = (M : ℝ) ^ Fintype.card { t : Fin n // t ≠ i } * (M : ℝ) := by
          rw [← pow_succ, hsub_n]
        have hrw : ((M : ℝ) ^ n)⁻¹ *
            ((M : ℝ) ^ Fintype.card { t : Fin n // t ≠ i } *
              (|y i| ^ (2 : ℝ) * ∑ j : Fin M, (gridPt M j) ^ (-(2 / p)))) =
            ((M : ℝ)⁻¹ * ∑ j : Fin M, (gridPt M j) ^ (-(2 / p))) * |y i| ^ (2 : ℝ) := by
          rw [hpow]; field_simp [hM_pos.ne']
        rw [Nat.cast_pow, hrw]
        exact mul_le_mul_of_nonneg_right (gridAvg_rpow_neg_two_div_le hM hp)
          (Real.rpow_nonneg (abs_nonneg _) _)
      calc ∑ i : Fin n, ((M : ℝ) ^ n)⁻¹ *
              ∑ u : U, |y i| ^ (2 : ℝ) * (gridPt M (u i)) ^ (-(2 / p))
          ≤ ∑ i : Fin n, (p / (p - 2)) * |y i| ^ (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (p / (p - 2)) * lpNormPow 2 y := by rw [← Finset.mul_sum]; rfl
        _ ≤ (p / (p - 2)) * ((n : ℝ) ^ (1 - 2 / p) * Y ^ 2) :=
            mul_le_mul_of_nonneg_left hy2_le (div_nonneg hp0.le hpm2.le)
        _ = (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by ring
    have hmarkov : Bnorm * (((M : ℝ) ^ n)⁻¹ * (BadUNorm.card : ℝ)) ≤
        ((M : ℝ) ^ n)⁻¹ * ∑ u : U, lpNormPow 2 (gridScaleVec p u y) := by
      rw [show Bnorm * (((M : ℝ) ^ n)⁻¹ * (BadUNorm.card : ℝ)) =
          ((M : ℝ) ^ n)⁻¹ * ∑ _u ∈ BadUNorm, Bnorm by rw [Finset.sum_const, nsmul_eq_mul]; ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ _u ∈ BadUNorm, Bnorm
          ≤ ∑ u ∈ BadUNorm, lpNormPow 2 (gridScaleVec p u y) :=
            Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2.le
        _ ≤ ∑ u : U, lpNormPow 2 (gridScaleVec p u y) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              lpNormPow_nonneg 2 _
    have h40 : Bnorm * (((M : ℝ) ^ n)⁻¹ * (BadUNorm.card : ℝ)) ≤ Bnorm * (1 / 40) :=
      (hmarkov.trans havg).trans_eq (by dsimp [Bnorm]; ring)
    exact le_of_mul_le_mul_left h40 hBnorm_pos
  have hBadUAct : ((M : ℝ) ^ n)⁻¹ * (BadUAct.card : ℝ) ≤ 1 / 40 := by
    let Bact : ℝ := 40 * (2 : ℝ) ^ p * F / T
    have hBact_pos : 0 < Bact := by dsimp [Bact]; positivity
    have havg : ((M : ℝ) ^ n)⁻¹ * ∑ u : U, ((A_of u).card : ℝ) ≤ (2 : ℝ) ^ p * F / T := by
      have hcard_sum : ∀ u : U, ((A_of u).card : ℝ) =
          ∑ i ∈ Hhatᶜ, if τ / 2 ≤ |gridScaleVec p u y i| then (1 : ℝ) else 0 := fun u ↦ by
        simp [A_of, Finset.sum_boole]
      simp_rw [hcard_sum]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hcoord : ∀ i ∈ Hhatᶜ,
          ((M : ℝ) ^ n)⁻¹ *
            ∑ u : U, (if τ / 2 ≤ |gridScaleVec p u y i| then (1 : ℝ) else 0) ≤
          (2 : ℝ) ^ p * |y i| ^ p / T := by
        intro i _
        let Gi : Finset (Fin M) := Finset.univ.filter fun j : Fin M ↦
          τ / 2 ≤ |y i| * (gridPt M j) ^ (-(1 / p))
        have heq_i : ∀ u : U, (τ / 2 ≤ |gridScaleVec p u y i|) ↔ u i ∈ Gi := fun u ↦ by
          have hg := gridPt_pos hM (u i)
          simp [Gi, gridScaleVec_apply, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hg _)]
        let eI : U ≃ Fin M × ({ t : Fin n // t ≠ i } → Fin M) :=
          { toFun := fun u ↦ (u i, fun t ↦ u t.1)
            invFun := fun q t ↦ if ht : t = i then q.1 else q.2 ⟨t, ht⟩
            left_inv := fun u ↦ by funext t; by_cases ht : t = i <;> simp [ht]
            right_inv := fun ⟨j, r⟩ ↦
              Prod.ext (by simp) (funext fun ⟨t, ht⟩ ↦ by simp [ht]) }
        have hsum_eq : ∑ u : U, (if τ / 2 ≤ |gridScaleVec p u y i| then (1 : ℝ) else 0) =
            (M : ℝ) ^ Fintype.card { t : Fin n // t ≠ i } * (Gi.card : ℝ) := by
          simp_rw [heq_i]
          rw [Fintype.sum_equiv eI (fun u ↦ if u i ∈ Gi then (1 : ℝ) else 0)
            (fun q ↦ if q.1 ∈ Gi then (1 : ℝ) else 0) (fun _ ↦ rfl), Fintype.sum_prod_type]
          change (∑ x : Fin M, ∑ _ : ({ t : Fin n // t ≠ i } → Fin M),
            if x ∈ Gi then (1 : ℝ) else 0) = _
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Nat.cast_pow]
          rw [← Finset.mul_sum, Finset.sum_boole]
          congr 1
          rw [show (Finset.univ.filter fun j : Fin M ↦ j ∈ Gi) = Gi by ext j; simp]
        have hsub_n : Fintype.card { t : Fin n // t ≠ i } + 1 = n := by
          have h1 : Fintype.card { t : Fin n // t = i } = 1 := Fintype.card_unique
          have h2 : Fintype.card { t : Fin n // t ≠ i } =
              Fintype.card (Fin n) - Fintype.card { t : Fin n // t = i } :=
            Fintype.card_subtype_compl (p := fun t : Fin n ↦ t = i)
          rw [h1, Fintype.card_fin] at h2; omega
        have hpow : (M : ℝ) ^ n = (M : ℝ) ^ Fintype.card { t : Fin n // t ≠ i } * (M : ℝ) := by
          rw [← pow_succ, hsub_n]
        have hGi_le : (Gi.card : ℝ) ≤ (M : ℝ) * ((2 : ℝ) ^ p * |y i| ^ p / T) := by
          let K := Nat.floor ((M : ℝ) * ((2 : ℝ) ^ p * |y i| ^ p / T))
          have hsub : Gi.card ≤ K := by
            have hbij : Gi.card ≤ (Finset.range K).card := by
              refine Finset.card_le_card_of_injOn (fun j : Fin M ↦ (j : ℕ))
                (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
              have hge := (Finset.mem_filter.mp hj).2
              have hg := gridPt_pos hM j
              have hpow_ge := Real.rpow_le_rpow (by positivity) hge hp0.le
              rw [Real.div_rpow hτ_pos.le (by norm_num), hτp,
                Real.mul_rpow (abs_nonneg _) (Real.rpow_pos_of_pos hg _).le,
                ← Real.rpow_mul hg.le, show -(1 / p) * p = -1 by field_simp [hp0.ne'],
                Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hg] at hpow_ge
              have hle_pt : gridPt M j ≤ (2 : ℝ) ^ p * |y i| ^ p / T := by
                rw [le_div_iff₀ hT_pos]
                have hmul := mul_le_mul_of_nonneg_left hpow_ge
                  (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)
                have heq : (2 : ℝ) ^ p * (T / (2 : ℝ) ^ p * gridPt M j) = T * gridPt M j := by
                  field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p).ne']
                linarith only [hmul, heq]
              have hj1 : ((j : ℕ) + 1 : ℝ) ≤ (M : ℝ) * ((2 : ℝ) ^ p * |y i| ^ p / T) := by
                rw [gridPt_eq] at hle_pt
                rw [div_le_iff₀ hM_pos, mul_comm] at hle_pt
                exact hle_pt
              have hle_K : (j : ℕ) + 1 ≤ K := Nat.le_floor (by push_cast; exact hj1)
              exact Finset.mem_range.mpr (by dsimp only; omega)
            rwa [Finset.card_range] at hbij
          exact (Nat.cast_le.mpr hsub).trans (Nat.floor_le (by positivity))
        rw [hsum_eq, hpow]
        have hrw : ((M : ℝ) ^ Fintype.card { t : Fin n // t ≠ i } * (M : ℝ))⁻¹ *
            ((M : ℝ) ^ Fintype.card { t : Fin n // t ≠ i } * (Gi.card : ℝ)) =
            (Gi.card : ℝ) / (M : ℝ) := by field_simp [hM_pos.ne']
        rw [hrw, div_le_iff₀ hM_pos, mul_comm]
        exact hGi_le
      calc ∑ i ∈ Hhatᶜ, ((M : ℝ) ^ n)⁻¹ *
              ∑ u : U, (if τ / 2 ≤ |gridScaleVec p u y i| then (1 : ℝ) else 0)
          ≤ ∑ i ∈ Hhatᶜ, (2 : ℝ) ^ p * |y i| ^ p / T := Finset.sum_le_sum hcoord
        _ = (2 : ℝ) ^ p * (∑ i ∈ Hhatᶜ, |y i| ^ p) / T := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
        _ ≤ (2 : ℝ) ^ p * F / T := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
                  Real.rpow_nonneg (abs_nonneg _) _) (by positivity)) hT_pos.le
    have hmarkov : Bact * (((M : ℝ) ^ n)⁻¹ * (BadUAct.card : ℝ)) ≤
        ((M : ℝ) ^ n)⁻¹ * ∑ u : U, ((A_of u).card : ℝ) := by
      rw [show Bact * (((M : ℝ) ^ n)⁻¹ * (BadUAct.card : ℝ)) =
          ((M : ℝ) ^ n)⁻¹ * ∑ _u ∈ BadUAct, Bact by rw [Finset.sum_const, nsmul_eq_mul]; ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ _u ∈ BadUAct, Bact
          ≤ ∑ u ∈ BadUAct, ((A_of u).card : ℝ) :=
            Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2.le
        _ ≤ ∑ u : U, ((A_of u).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
              positivity
    have h40 : Bact * (((M : ℝ) ^ n)⁻¹ * (BadUAct.card : ℝ)) ≤ Bact * (1 / 40) :=
      (hmarkov.trans havg).trans_eq (by dsimp [Bact]; ring)
    exact le_of_mul_le_mul_left h40 hBact_pos
  have hBadUVar : ((M : ℝ) ^ n)⁻¹ * (BadUVar.card : ℝ) ≤ 1 / 40 := by
    have hvar := grid_sum_var_le hM Hhatᶜ g_ramp
    have hvar_le : ∑ i ∈ Hhatᶜ, (M : ℝ)⁻¹ * ∑ j : Fin M, (g_ramp i j) ^ 2 ≤
        (1 / 40) * ((η / 10) * F) ^ 2 := by
      have hterm : ∀ i ∈ Hhatᶜ, (M : ℝ)⁻¹ * ∑ j : Fin M, (g_ramp i j) ^ 2 ≤
          (T / rampConst p) * |y i| ^ p := by
        intro i hi
        have hle_τ : |y i| ≤ τ := hLight_le i (Finset.mem_compl.mp hi)
        have hgr := (gridAvg_rampPhi_bounds hM hp (abs_nonneg (y i)) hτ_pos hle_τ).2
        have hsq_le : ∀ j : Fin M, (g_ramp i j) ^ 2 ≤ (T / rampConst p) * g_ramp i j := fun j ↦ by
          dsimp [g_ramp]
          have h0 := rampPhi_nonneg (|y i| / (τ * gridPt M j ^ (1 / p)))
          have h1 := rampPhi_le_one (|y i| / (τ * gridPt M j ^ (1 / p)))
          have hsq : rampPhi (|y i| / (τ * gridPt M j ^ (1 / p))) ^ 2 ≤
              rampPhi (|y i| / (τ * gridPt M j ^ (1 / p))) := by nlinarith only [h0, h1]
          calc (T / rampConst p * rampPhi (|y i| / (τ * gridPt M j ^ (1 / p)))) ^ 2
              = (T / rampConst p) ^ 2 * rampPhi (|y i| / (τ * gridPt M j ^ (1 / p))) ^ 2 := by ring
            _ ≤ (T / rampConst p) ^ 2 * rampPhi (|y i| / (τ * gridPt M j ^ (1 / p))) :=
                mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
            _ = T / rampConst p * (T / rampConst p *
                  rampPhi (|y i| / (τ * gridPt M j ^ (1 / p)))) := by ring
        calc (M : ℝ)⁻¹ * ∑ j : Fin M, (g_ramp i j) ^ 2
            ≤ (M : ℝ)⁻¹ * ∑ j : Fin M, (T / rampConst p) * g_ramp i j :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hsq_le j) (by positivity)
          _ = (T / rampConst p) ^ 2 *
                ((M : ℝ)⁻¹ * ∑ j : Fin M, rampPhi (|y i| / (τ * gridPt M j ^ (1 / p)))) := by
              dsimp [g_ramp]; simp_rw [← Finset.mul_sum]; ring
          _ ≤ (T / rampConst p) ^ 2 * ((|y i| / τ) ^ p * rampConst p) :=
              mul_le_mul_of_nonneg_left hgr (by positivity)
          _ = (T / rampConst p) * |y i| ^ p := by
              rw [Real.div_rpow (abs_nonneg _) hτ_pos.le, hτp]
              field_simp [hT_pos.ne', hcp_pos.ne']
      calc ∑ i ∈ Hhatᶜ, (M : ℝ)⁻¹ * ∑ j : Fin M, (g_ramp i j) ^ 2
          ≤ ∑ i ∈ Hhatᶜ, (T / rampConst p) * |y i| ^ p := Finset.sum_le_sum hterm
        _ = (T / rampConst p) * ∑ i ∈ Hhatᶜ, |y i| ^ p := (Finset.mul_sum _ _ _).symm
        _ ≤ (T / rampConst p) * F :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
                Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
        _ ≤ (1 / 40) * ((η / 10) * F) ^ 2 := by
            have hT_ub : T / rampConst p ≤ (1 / 5000 : ℝ) * η ^ 2 * F := by
              dsimp [T, fpThreshConst]
              have h1 : (1 / (200000 * (2 : ℝ) ^ p)) * η ^ 2 * Ftilde ≤
                  (1 / (200000 * (2 : ℝ) ^ p)) * η ^ 2 * (40 * F) :=
                mul_le_mul_of_nonneg_left hFtilde_hi (by positivity)
              have h2 := div_le_div₀ (by positivity) h1 (by positivity) hcp_bounds.1
              refine h2.trans_eq ?_
              rw [Real.rpow_neg (by norm_num), div_inv_eq_mul]
              field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p).ne']; ring
            have h3 := mul_le_mul_of_nonneg_right hT_ub hF_pos.le
            linarith only [h3, show (1 / 40 : ℝ) * ((η / 10) * F) ^ 2 =
              (1 / 4000 : ℝ) * η ^ 2 * F * F by ring,
              show 0 ≤ η ^ 2 * F * F by positivity]
    have hmarkov : ((η / 10) * F) ^ 2 * (((M : ℝ) ^ n)⁻¹ * (BadUVar.card : ℝ)) ≤
        ((M : ℝ) ^ n)⁻¹ * ∑ u : U, (∑ i ∈ Hhatᶜ, (g_ramp i (u i) - μ_ramp i)) ^ 2 := by
      rw [show ((η / 10) * F) ^ 2 * (((M : ℝ) ^ n)⁻¹ * (BadUVar.card : ℝ)) =
          ((M : ℝ) ^ n)⁻¹ * ∑ _u ∈ BadUVar, ((η / 10) * F) ^ 2 by
        rw [Finset.sum_const, nsmul_eq_mul]; ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ _u ∈ BadUVar, ((η / 10) * F) ^ 2
          ≤ ∑ u ∈ BadUVar, (∑ i ∈ Hhatᶜ, (g_ramp i (u i) - μ_ramp i)) ^ 2 := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            conv_rhs => rw [← sq_abs]
            exact pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hu).2.le 2
        _ ≤ ∑ u : U, (∑ i ∈ Hhatᶜ, (g_ramp i (u i) - μ_ramp i)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    have h40 : ((η / 10) * F) ^ 2 * (((M : ℝ) ^ n)⁻¹ * (BadUVar.card : ℝ)) ≤
        ((η / 10) * F) ^ 2 * (1 / 40) := by
      linarith only [hmarkov.trans (hvar.trans hvar_le)]
    exact le_of_mul_le_mul_left h40 (by positivity)
  rw [hU_card]
  have hcu : ((BadUNorm ∪ BadUAct ∪ BadUVar).card : ℝ) ≤
      (BadUNorm.card : ℝ) + (BadUAct.card : ℝ) + (BadUVar.card : ℝ) := by
    have h1 : (BadUNorm ∪ BadUAct ∪ BadUVar).card ≤ (BadUNorm ∪ BadUAct).card + BadUVar.card :=
      Finset.card_union_le _ _
    have h2 : (BadUNorm ∪ BadUAct).card ≤ BadUNorm.card + BadUAct.card := Finset.card_union_le _ _
    have : (BadUNorm ∪ BadUAct ∪ BadUVar).card ≤ BadUNorm.card + BadUAct.card + BadUVar.card := by
      omega
    exact_mod_cast this
  calc ((M : ℝ) ^ n)⁻¹ * ((BadUNorm ∪ BadUAct ∪ BadUVar).card : ℝ)
      ≤ ((M : ℝ) ^ n)⁻¹ * ((BadUNorm.card : ℝ) + (BadUAct.card : ℝ) + (BadUVar.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcu (by positivity)
    _ = ((M : ℝ) ^ n)⁻¹ * (BadUNorm.card : ℝ) + ((M : ℝ) ^ n)⁻¹ * (BadUAct.card : ℝ) +
        ((M : ℝ) ^ n)⁻¹ * (BadUVar.card : ℝ) := by ring
    _ ≤ 1 / 40 + 1 / 40 + 1 / 40 := by linarith only [hBadUNorm, hBadUAct, hBadUVar]
    _ = 3 / 40 := by norm_num

end

end Papers.arxiv_2408_08494
