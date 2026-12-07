module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_4$", arXiv:2402.18931, https://arxiv.org/abs/2402.18931v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18931.ContiguousDifferential

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Horn-Domain Bivariate Power-Series Differentiation Helpers

Bivariate power-series absolute convergence (`HornMajorized`), termwise coordinatewise Euler
differentiation `bivEulerOp` on Horn's domain `Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1`, and unified
two-branch transfer lemmas combining finite-support polynomial evaluation (`bivSeriesEval`) with
Horn-domain analytic series (`bivSeriesSum`) for `AnalyticDifferential`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_18931

open Hypergeometric

open Complex Finset
open scoped Topology

private lemma bivEulerOp_zero_zero_one (f : ℂ → ℂ → ℂ) : bivEulerOp 0 0 1 f = f := by
  ext x y; simp [bivEulerOp_zero_zero]

private lemma bivEulerOp_L_of {M N : ℕ} {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ}
    (hf₁ : ∀ x y, f₁ x y = bivSeriesEval M N S₁ x y)
    (hf₂ : ∀ x y, f₂ x y = bivSeriesEval M N S₂ x y)
    {c α β d : ℂ} (h : c • S₁ = eulerShiftOp α β d S₂) (x y : ℂ) :
    c * f₁ x y = bivEulerOp α β d f₂ x y := by
  rw [← bivEulerOp_zero_zero c]
  exact bivEulerOp_eq_of_eulerShiftOp_eq hf₁ hf₂ (by rwa [eulerShiftOp_zero_zero]) x y

private lemma bivEulerOp_R_of {M N : ℕ} {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ}
    (hf₁ : ∀ x y, f₁ x y = bivSeriesEval M N S₁ x y)
    (hf₂ : ∀ x y, f₂ x y = bivSeriesEval M N S₂ x y)
    {α β d c : ℂ} (h : eulerShiftOp α β d S₁ = c • S₂) (x y : ℂ) :
    bivEulerOp α β d f₁ x y = c * f₂ x y := by
  rw [← bivEulerOp_zero_zero c]
  exact bivEulerOp_eq_of_eulerShiftOp_eq hf₁ hf₂ (by rwa [eulerShiftOp_zero_zero]) x y

private lemma bivEulerOp_LR_of {M N : ℕ} {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ}
    (hf₁ : ∀ x y, f₁ x y = bivSeriesEval M N S₁ x y)
    (hf₂ : ∀ x y, f₂ x y = bivSeriesEval M N S₂ x y)
    {c α₁ β₁ d₁ α₂ β₂ d₂ : ℂ}
    (h : c • S₁ - eulerShiftOp α₁ β₁ d₁ (eulerShiftOp α₂ β₂ d₂ S₂) = 0) (x y : ℂ) :
    c * f₁ x y - bivEulerOp α₁ β₁ d₁ (bivEulerOp α₂ β₂ d₂ f₂) x y = 0 := by
  rw [← bivEulerOp_zero_zero c, ← bivEulerOp_zero_zero_one f₁]
  exact bivEulerOp_pair_sub_eq_zero_of_eulerShiftOp hf₁ hf₂
    (by simpa [eulerShiftOp_zero_zero, one_smul] using h) x y

private lemma bivEulerOp_RL_of {M N : ℕ} {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ}
    (hf₁ : ∀ x y, f₁ x y = bivSeriesEval M N S₁ x y)
    (hf₂ : ∀ x y, f₂ x y = bivSeriesEval M N S₂ x y)
    {α₁ β₁ d₁ α₂ β₂ d₂ c : ℂ}
    (h : eulerShiftOp α₁ β₁ d₁ (eulerShiftOp α₂ β₂ d₂ S₁) - c • S₂ = 0) (x y : ℂ) :
    bivEulerOp α₁ β₁ d₁ (bivEulerOp α₂ β₂ d₂ f₁) x y - c * f₂ x y = 0 := by
  rw [← bivEulerOp_zero_zero c, ← bivEulerOp_zero_zero_one f₂]
  exact bivEulerOp_pair_sub_eq_zero_of_eulerShiftOp hf₁ hf₂
    (by simpa [eulerShiftOp_zero_zero, one_smul] using h) x y

private lemma bivEulerOp_LL_of {M N : ℕ} {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ}
    (hf₁ : ∀ x y, f₁ x y = bivSeriesEval M N S₁ x y)
    (hf₂ : ∀ x y, f₂ x y = bivSeriesEval M N S₂ x y)
    {c₁ α₁ β₁ d₁ c₂ α₂ β₂ d₂ : ℂ}
    (h : c₁ • eulerShiftOp α₁ β₁ d₁ S₁ - c₂ • eulerShiftOp α₂ β₂ d₂ S₂ = 0) (x y : ℂ) :
    c₁ * bivEulerOp α₁ β₁ d₁ f₁ x y - c₂ * bivEulerOp α₂ β₂ d₂ f₂ x y = 0 := by
  rw [← bivEulerOp_zero_zero c₁, ← bivEulerOp_zero_zero c₂]
  exact bivEulerOp_pair_sub_eq_zero_of_eulerShiftOp hf₁ hf₂
    (by simpa [eulerShiftOp_zero_zero] using h) x y

/-- Denominator non-vanishing shift `(c + 1) + n ≠ 0` from `c + n ≠ 0`. -/
lemma add_one_add_ne_zero {c : ℂ} (hc : ∀ n : ℕ, c + (n : ℂ) ≠ 0) (n : ℕ) :
    (c + 1) + (n : ℂ) ≠ 0 := by
  rw [show (c + 1) + (n : ℂ) = c + ((n + 1 : ℕ) : ℂ) by push_cast; ring]
  exact hc (n + 1)

/-- Denominator non-vanishing shift `c + n ≠ 0` from `(c - 1) + n ≠ 0`. -/
lemma add_one_ne_zero_of_sub_one {c : ℂ} (hc : ∀ n : ℕ, c - 1 + (n : ℂ) ≠ 0) (n : ℕ) :
    c + (n : ℂ) ≠ 0 := by
  rw [show c + (n : ℂ) = c - 1 + ((n + 1 : ℕ) : ℂ) by push_cast; ring]
  exact hc (n + 1)

/-- Denominator non-vanishing shift `(c + 1) + n ≠ 0` from `(c - 1) + n ≠ 0`. -/
lemma add_two_ne_zero_of_sub_one {c : ℂ} (hc : ∀ n : ℕ, c - 1 + (n : ℂ) ≠ 0) (n : ℕ) :
    (c + 1) + (n : ℂ) ≠ 0 :=
  add_one_add_ne_zero (add_one_ne_zero_of_sub_one hc) n

private def bivSeriesCoeff (S : MvPowerSeries (Fin 2) ℂ) (m n : ℕ) : ℂ :=
  MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) S

private lemma bivSeriesCoeff_eulerShiftOp (α β d : ℂ) (S : MvPowerSeries (Fin 2) ℂ) (m n : ℕ) :
    bivSeriesCoeff (eulerShiftOp α β d S) m n =
      (d + α * (m : ℂ) + β * (n : ℂ)) * bivSeriesCoeff S m n := by
  simp only [bivSeriesCoeff, coeff_eulerShiftOp, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]

/-- Infinite bivariate power-series sum of `S : MvPowerSeries (Fin 2) ℂ` at `(x, y)`. -/
def bivSeriesSum (S : MvPowerSeries (Fin 2) ℂ) (x y : ℂ) : ℂ :=
  ∑' mn : ℕ × ℕ, bivSeriesCoeff S mn.1 mn.2 * x ^ mn.1 * y ^ mn.2

/-- Definitional expansion of `Papers.arxiv_2402_18931.bivSeriesSum`. -/
theorem bivSeriesSum_def (S : MvPowerSeries (Fin 2) ℂ) (x y : ℂ) :
    bivSeriesSum S x y =
      ∑' mn : ℕ × ℕ,
        MvPowerSeries.coeff (Finsupp.single 0 mn.1 + Finsupp.single 1 mn.2) S *
          x ^ mn.1 * y ^ mn.2 := by
  rfl

/-- Absolute convergence of `S` across Horn's domain `Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1`. -/
def HornMajorized (S : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∀ {x y : ℂ}, Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1 →
    Summable (fun mn : ℕ × ℕ ↦ ‖bivSeriesCoeff S mn.1 mn.2 * x ^ mn.1 * y ^ mn.2‖)

/-- Characterization of `Papers.arxiv_2402_18931.HornMajorized` as Horn-domain absolute
summability. -/
theorem HornMajorized_iff (S : MvPowerSeries (Fin 2) ℂ) :
    HornMajorized S ↔
      ∀ {x y : ℂ}, Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1 →
        Summable (fun mn : ℕ × ℕ ↦
          ‖MvPowerSeries.coeff (Finsupp.single 0 mn.1 + Finsupp.single 1 mn.2) S *
            x ^ mn.1 * y ^ mn.2‖) := by
  rfl

private lemma natCast_mul_pow_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    (k : ℝ) * ρ ^ k ≤ (1 - ρ)⁻¹ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hgeom : (∑ i ∈ range k, ρ ^ i) * (1 - ρ) = 1 - ρ ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, add_mul, ih, pow_succ]; ring
  have hsum_le : (k : ℝ) * ρ ^ k ≤ ∑ i ∈ range k, ρ ^ i := by
    calc (k : ℝ) * ρ ^ k = ∑ _i ∈ range k, ρ ^ k := by simp [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ range k, ρ ^ i := sum_le_sum fun i hi ↦
          pow_le_pow_of_le_one hρ0 hρ1.le (mem_range.mp hi).le
  rw [inv_eq_one_div, le_div_iff₀ h1ρ]
  have hρk : 0 ≤ ρ ^ k := pow_nonneg hρ0 k
  nlinarith

/-- Classical `appellF4Series` is absolutely summable across Horn's domain. -/
lemma hornMajorized_appellF4Series (a b : ℂ) {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    HornMajorized (appellF4Series a b c₁ c₂) := by
  intro x y hxy
  simpa only [bivSeriesCoeff, coeff_appellF4Series, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] using
    summable_norm_appellF4 a b hc₁ hc₂ hxy

/-- Equality of `appellF4` and `bivSeriesSum (appellF4Series ...)`. -/
lemma appellF4_eq_bivSeriesSum (a b c₁ c₂ x y : ℂ) :
    appellF4 a b c₁ c₂ x y = bivSeriesSum (appellF4Series a b c₁ c₂) x y := by
  simp [appellF4_def, bivSeriesSum, bivSeriesCoeff]

private lemma bivSeriesSum_zero (x y : ℂ) : bivSeriesSum 0 x y = 0 := by
  simp [bivSeriesSum, bivSeriesCoeff]

private lemma bivSeriesSum_smul (c : ℂ) (S : MvPowerSeries (Fin 2) ℂ) (x y : ℂ) :
    bivSeriesSum (c • S) x y = c * bivSeriesSum S x y := by
  simp only [bivSeriesSum, bivSeriesCoeff, map_smul, smul_eq_mul]
  rw [← tsum_mul_left]
  refine tsum_congr fun _ ↦ by ring

private lemma hornMajorized_summable {S : MvPowerSeries (Fin 2) ℂ} (hS : HornMajorized S)
    {x y : ℂ} (hxy : Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) :
    Summable (fun mn : ℕ × ℕ ↦ bivSeriesCoeff S mn.1 mn.2 * x ^ mn.1 * y ^ mn.2) :=
  (hS hxy).of_norm

private lemma hornMajorized_smul {S : MvPowerSeries (Fin 2) ℂ} (hS : HornMajorized S) (c : ℂ) :
    HornMajorized (c • S) := fun hxy ↦ by
  simpa only [bivSeriesCoeff, map_smul, smul_eq_mul, mul_assoc, norm_mul] using
    (hS hxy).mul_left ‖c‖

private lemma bivSeriesSum_sub {S₁ S₂ : MvPowerSeries (Fin 2) ℂ}
    (h₁ : HornMajorized S₁) (h₂ : HornMajorized S₂) {x y : ℂ}
    (hxy : Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) :
    bivSeriesSum (S₁ - S₂) x y = bivSeriesSum S₁ x y - bivSeriesSum S₂ x y := by
  simp only [bivSeriesSum, bivSeriesCoeff, map_sub, sub_mul]
  exact (hornMajorized_summable h₁ hxy).tsum_sub (hornMajorized_summable h₂ hxy)

private lemma hornMajorized_eulerShiftOp {S : MvPowerSeries (Fin 2) ℂ} (hS : HornMajorized S)
    (α β d : ℂ) : HornMajorized (eulerShiftOp α β d S) := by
  intro x y hxy
  obtain ⟨r₁, hr₁_gt, r₂, hr₂_gt, hr₁₂⟩ : ∃ r₁ : ℝ, Real.sqrt ‖x‖ < r₁ ∧
      ∃ r₂ : ℝ, Real.sqrt ‖y‖ < r₂ ∧ r₁ + r₂ < 1 :=
    let δ := 1 - (Real.sqrt ‖x‖ + Real.sqrt ‖y‖)
    ⟨Real.sqrt ‖x‖ + δ / 4, by dsimp [δ]; linarith,
      Real.sqrt ‖y‖ + δ / 4, by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have hr₁ : 0 < r₁ := (Real.sqrt_nonneg _).trans_lt hr₁_gt
  have hr₂ : 0 < r₂ := (Real.sqrt_nonneg _).trans_lt hr₂_gt
  let X : ℂ := ((r₁ ^ 2 : ℝ) : ℂ)
  let Y : ℂ := ((r₂ ^ 2 : ℝ) : ℂ)
  have hX : ‖X‖ = r₁ ^ 2 := by simp [X]
  have hY : ‖Y‖ = r₂ ^ 2 := by simp [Y]
  have hXY_dom : Real.sqrt ‖X‖ + Real.sqrt ‖Y‖ < 1 := by
    rwa [hX, hY, Real.sqrt_sq hr₁.le, Real.sqrt_sq hr₂.le]
  have hXY := hS hXY_dom
  have hx_lt : ‖x‖ < r₁ ^ 2 := by
    rw [← Real.sq_sqrt (norm_nonneg x)]
    exact pow_lt_pow_left₀ hr₁_gt (Real.sqrt_nonneg _) (by norm_num)
  have hy_lt : ‖y‖ < r₂ ^ 2 := by
    rw [← Real.sq_sqrt (norm_nonneg y)]
    exact pow_lt_pow_left₀ hr₂_gt (Real.sqrt_nonneg _) (by norm_num)
  obtain ⟨ρ, hρ0, hρ1, hx_le, hy_le⟩ :
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ‖x‖ ≤ ρ * ‖X‖ ∧ ‖y‖ ≤ ρ * ‖Y‖ :=
    ⟨max (‖x‖ / r₁ ^ 2) (‖y‖ / r₂ ^ 2),
      le_max_of_le_left (div_nonneg (norm_nonneg x) (sq_nonneg r₁)),
      max_lt ((div_lt_one (sq_pos_of_pos hr₁)).mpr hx_lt)
        ((div_lt_one (sq_pos_of_pos hr₂)).mpr hy_lt),
      by rw [hX]; exact (div_le_iff₀ (sq_pos_of_pos hr₁)).mp (le_max_left _ _),
      by rw [hY]; exact (div_le_iff₀ (sq_pos_of_pos hr₂)).mp (le_max_right _ _)⟩
  let C : ℝ := ‖d‖ + (‖α‖ + ‖β‖) * (1 - ρ)⁻¹
  refine (hXY.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨m, n⟩ ↦ ?_
  rw [bivSeriesCoeff_eulerShiftOp]
  have hlin : ‖d + α * (m : ℂ) + β * (n : ℂ)‖ ≤ ‖d‖ + (‖α‖ + ‖β‖) * ((m + n : ℕ) : ℝ) := by
    have h1 := norm_add_le (d + α * (m : ℂ)) (β * (n : ℂ))
    have h2 := norm_add_le d (α * (m : ℂ))
    have h3 : ‖α * (m : ℂ)‖ = ‖α‖ * (m : ℝ) := by simp
    have h4 : ‖β * (n : ℂ)‖ = ‖β‖ * (n : ℝ) := by simp
    have h5 : ((m + n : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) := by push_cast; ring
    nlinarith [norm_nonneg α, norm_nonneg β]
  have hpow_le : ‖x‖ ^ m * ‖y‖ ^ n ≤ ρ ^ (m + n) * (‖X‖ ^ m * ‖Y‖ ^ n) := by
    calc ‖x‖ ^ m * ‖y‖ ^ n
        ≤ (ρ * ‖X‖) ^ m * (ρ * ‖Y‖) ^ n := by gcongr
      _ = ρ ^ (m + n) * (‖X‖ ^ m * ‖Y‖ ^ n) := by rw [mul_pow, mul_pow, pow_add]; ring
  have hlin_rho : (‖d‖ + (‖α‖ + ‖β‖) * ((m + n : ℕ) : ℝ)) * ρ ^ (m + n) ≤ C := by
    have hρpow : ρ ^ (m + n) ≤ 1 := pow_le_one₀ hρ0 hρ1.le
    have hk := natCast_mul_pow_le_inv_one_sub hρ0 hρ1 (m + n)
    calc (‖d‖ + (‖α‖ + ‖β‖) * ((m + n : ℕ) : ℝ)) * ρ ^ (m + n)
        = ‖d‖ * ρ ^ (m + n) + (‖α‖ + ‖β‖) * (((m + n : ℕ) : ℝ) * ρ ^ (m + n)) := by ring
      _ ≤ ‖d‖ * 1 + (‖α‖ + ‖β‖) * (1 - ρ)⁻¹ := by gcongr
      _ = C := by ring
  calc ‖(d + α * (m : ℂ) + β * (n : ℂ)) * bivSeriesCoeff S m n * x ^ m * y ^ n‖
      = ‖d + α * (m : ℂ) + β * (n : ℂ)‖ * ‖bivSeriesCoeff S m n‖ * (‖x‖ ^ m * ‖y‖ ^ n) := by
        simp only [norm_mul, norm_pow]; ring
    _ ≤ (‖d‖ + (‖α‖ + ‖β‖) * ((m + n : ℕ) : ℝ)) * ‖bivSeriesCoeff S m n‖ *
          (ρ ^ (m + n) * (‖X‖ ^ m * ‖Y‖ ^ n)) := by gcongr
    _ = ((‖d‖ + (‖α‖ + ‖β‖) * ((m + n : ℕ) : ℝ)) * ρ ^ (m + n)) *
          ‖bivSeriesCoeff S m n * X ^ m * Y ^ n‖ := by simp only [norm_mul, norm_pow]; ring
    _ ≤ C * ‖bivSeriesCoeff S m n * X ^ m * Y ^ n‖ := by gcongr

private lemma pow_sub_pow_eq_mul_sum {x u : ℂ} (m : ℕ) :
    u ^ m - x ^ m = (u - x) * ∑ j ∈ range m, u ^ j * x ^ (m - 1 - j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, mul_add]
    have hsplit : ∑ j ∈ range m, u ^ j * x ^ (m - j) =
        x * ∑ j ∈ range m, u ^ j * x ^ (m - 1 - j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' : j < m := mem_range.mp hj
      rw [show m - j = (m - 1 - j) + 1 by omega, pow_succ']
      ring
    rw [hsplit]
    linear_combination x * ih

private lemma pow_taylor_rem_norm_le {u x : ℂ} {R₀ : ℝ} (hu : ‖u‖ ≤ R₀) (hx : ‖x‖ ≤ R₀)
    (k : ℕ) :
    ‖u ^ (k + 2) - x ^ (k + 2) - (u - x) * ((k + 2 : ℂ) * x ^ (k + 1))‖ ≤
      ‖u - x‖ ^ 2 * ((k + 2 : ℕ) : ℝ) ^ 2 * R₀ ^ k := by
  have hR₀ : 0 ≤ R₀ := (norm_nonneg x).trans hx
  have h1 : u ^ (k + 2) - x ^ (k + 2) =
      (u - x) * ∑ j ∈ range (k + 2), u ^ j * x ^ (k + 1 - j) := by
    simpa [Nat.add_sub_cancel] using pow_sub_pow_eq_mul_sum (x := x) (u := u) (k + 2)
  have h2 : (k + 2 : ℂ) * x ^ (k + 1) = ∑ j ∈ range (k + 2), x ^ j * x ^ (k + 1 - j) := by
    calc (k + 2 : ℂ) * x ^ (k + 1)
        = ∑ _j ∈ range (k + 2), x ^ (k + 1) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ j ∈ range (k + 2), x ^ j * x ^ (k + 1 - j) := by
          refine sum_congr rfl fun j hj ↦ ?_
          have hj' : j < k + 2 := mem_range.mp hj
          rw [← pow_add, show j + (k + 1 - j) = k + 1 by omega]
  have heq : u ^ (k + 2) - x ^ (k + 2) - (u - x) * ((k + 2 : ℂ) * x ^ (k + 1)) =
      (u - x) * ∑ j ∈ range (k + 2), (u ^ j - x ^ j) * x ^ (k + 1 - j) := by
    rw [h1, h2, ← mul_sub, ← sum_sub_distrib]
    congr 1; refine sum_congr rfl fun j _ ↦ by ring
  have hterm : ∀ j ∈ range (k + 2),
      ‖(u ^ j - x ^ j) * x ^ (k + 1 - j)‖ ≤ ‖u - x‖ * ((k + 2 : ℕ) : ℝ) * R₀ ^ k := by
    intro j hj
    have hj' : j < k + 2 := mem_range.mp hj
    cases j with
    | zero => rw [pow_zero, pow_zero, sub_self, zero_mul, norm_zero]; positivity
    | succ j' =>
      rw [pow_sub_pow_eq_mul_sum, Nat.add_sub_cancel]
      have hinner : ‖∑ i ∈ range (j' + 1), u ^ i * x ^ (j' - i)‖ ≤
          ((k + 2 : ℕ) : ℝ) * R₀ ^ j' := by
        calc ‖∑ i ∈ range (j' + 1), u ^ i * x ^ (j' - i)‖
            ≤ ∑ i ∈ range (j' + 1), ‖u ^ i * x ^ (j' - i)‖ := norm_sum_le _ _
          _ ≤ ∑ _i ∈ range (j' + 1), R₀ ^ j' := by
              refine sum_le_sum fun i hi ↦ ?_
              have hi' : i < j' + 1 := mem_range.mp hi
              calc ‖u ^ i * x ^ (j' - i)‖ = ‖u‖ ^ i * ‖x‖ ^ (j' - i) := by
                    rw [norm_mul, norm_pow, norm_pow]
                _ ≤ R₀ ^ i * R₀ ^ (j' - i) := by gcongr
                _ = R₀ ^ j' := by rw [← pow_add, show i + (j' - i) = j' by omega]
          _ = ((j' + 1 : ℕ) : ℝ) * R₀ ^ j' := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((k + 2 : ℕ) : ℝ) * R₀ ^ j' := by gcongr
      calc ‖(u - x) * (∑ i ∈ range (j' + 1), u ^ i * x ^ (j' - i)) * x ^ (k + 1 - (j' + 1))‖
          = ‖u - x‖ * ‖∑ i ∈ range (j' + 1), u ^ i * x ^ (j' - i)‖ * ‖x‖ ^ (k - j') := by
            simp only [norm_mul, norm_pow, show k + 1 - (j' + 1) = k - j' by omega]
        _ ≤ ‖u - x‖ * (((k + 2 : ℕ) : ℝ) * R₀ ^ j') * R₀ ^ (k - j') := by gcongr
        _ = ‖u - x‖ * ((k + 2 : ℕ) : ℝ) * (R₀ ^ j' * R₀ ^ (k - j')) := by ring
        _ = ‖u - x‖ * ((k + 2 : ℕ) : ℝ) * R₀ ^ k := by
            rw [← pow_add, show j' + (k - j') = k by omega]
  calc ‖u ^ (k + 2) - x ^ (k + 2) - (u - x) * ((k + 2 : ℂ) * x ^ (k + 1))‖
      = ‖u - x‖ * ‖∑ j ∈ range (k + 2), (u ^ j - x ^ j) * x ^ (k + 1 - j)‖ := by
        rw [heq, norm_mul]
    _ ≤ ‖u - x‖ * ∑ j ∈ range (k + 2), ‖(u ^ j - x ^ j) * x ^ (k + 1 - j)‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ ‖u - x‖ * ∑ _j ∈ range (k + 2), (‖u - x‖ * ((k + 2 : ℕ) : ℝ) * R₀ ^ k) := by
        gcongr with j hj; exact hterm j hj
    _ = ‖u - x‖ ^ 2 * ((k + 2 : ℕ) : ℝ) ^ 2 * R₀ ^ k := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma summable_of_norm_mul_pow_le {A : ℕ → ℂ} {R : ℝ}
    (hA : Summable (fun m : ℕ ↦ ‖A m‖ * R ^ m)) {u : ℂ} (hu : ‖u‖ ≤ R) :
    Summable (fun m : ℕ ↦ A m * u ^ m) :=
  (hA.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
    rw [norm_mul, norm_pow]; gcongr).of_norm

private lemma hasDerivAt_powerSeries_of_summable_norm {A : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hA : Summable (fun m : ℕ ↦ ‖A m‖ * R ^ m)) {x : ℂ} (hx : ‖x‖ < R) :
    HasDerivAt (fun u : ℂ ↦ ∑' m : ℕ, A m * u ^ m)
      (∑' m : ℕ, (m : ℂ) * A m * x ^ (m - 1)) x := by
  obtain ⟨R₀, hxR₀, hR₀R⟩ : ∃ R₀ : ℝ, ‖x‖ < R₀ ∧ R₀ < R :=
    ⟨(‖x‖ + R) / 2, by linarith, by linarith⟩
  have hR₀pos : 0 < R₀ := lt_of_le_of_lt (norm_nonneg x) hxR₀
  let δ : ℝ := R₀ - ‖x‖
  have hδ : 0 < δ := sub_pos.mpr hxR₀
  have hMaj1 : Summable (fun m : ℕ ↦ ‖A m‖ * (m : ℝ) * R₀ ^ (m - 1)) := by
    have h1RR : 0 < 1 - R₀ / R := sub_pos.mpr ((div_lt_one hR).mpr hR₀R)
    let C₁ : ℝ := R₀⁻¹ * (1 - R₀ / R)⁻¹
    have hC₁ : 0 ≤ C₁ := by positivity
    refine (hA.mul_left C₁).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    cases m with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_mul, pow_zero, mul_one]
      exact mul_nonneg hC₁ (norm_nonneg _)
    | succ m =>
      have hk := natCast_mul_pow_le_inv_one_sub (div_nonneg hR₀pos.le hR.le)
        ((div_lt_one hR).mpr hR₀R) (m + 1)
      have hpow : ((m + 1 : ℕ) : ℝ) * R₀ ^ m ≤ C₁ * R ^ (m + 1) := by
        have heq : ((m + 1 : ℕ) : ℝ) * R₀ ^ m =
            R₀⁻¹ * (((m + 1 : ℕ) : ℝ) * (R₀ / R) ^ (m + 1)) * R ^ (m + 1) := by
          rw [div_pow, pow_succ R₀ m]; field_simp [hR₀pos.ne', hR.ne']
        rw [heq]; dsimp [C₁]; gcongr
      calc ‖A (m + 1)‖ * ((m + 1 : ℕ) : ℝ) * R₀ ^ (m + 1 - 1)
          = ‖A (m + 1)‖ * (((m + 1 : ℕ) : ℝ) * R₀ ^ m) := by simp [mul_assoc]
        _ ≤ ‖A (m + 1)‖ * (C₁ * R ^ (m + 1)) := by gcongr
        _ = C₁ * (‖A (m + 1)‖ * R ^ (m + 1)) := by ring
  let Maj2 : ℕ → ℝ := fun m ↦ if m < 2 then 0 else ‖A m‖ * (m : ℝ) ^ 2 * R₀ ^ (m - 2)
  have hMaj2 : Summable Maj2 := by
    let σ : ℝ := Real.sqrt (R₀ / R)
    have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
    have hσ1 : σ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using (div_lt_one hR).mpr hR₀R)
    have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
    let C₂ : ℝ := (R₀⁻¹) ^ 2 * ((1 - σ)⁻¹) ^ 2
    have hC₂ : 0 ≤ C₂ := by positivity
    refine (hA.mul_left C₂).of_nonneg_of_le (fun m ↦ by dsimp [Maj2]; split_ifs <;> positivity)
      fun m ↦ ?_
    rcases m with _ | _ | k
    · simp only [Maj2, show (0 : ℕ) < 2 by decide, ↓reduceIte, pow_zero, mul_one]
      exact mul_nonneg hC₂ (norm_nonneg _)
    · simp only [Maj2, show (1 : ℕ) < 2 by decide, ↓reduceIte]
      exact mul_nonneg hC₂ (mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _))
    · have hk := natCast_mul_pow_le_inv_one_sub hσ0 hσ1 (k + 2)
      have hsq : (((k + 2 : ℕ) : ℝ) * σ ^ (k + 2)) ^ 2 ≤ ((1 - σ)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hk 2
      have hσ_sq : (σ ^ (k + 2)) ^ 2 = (R₀ / R) ^ (k + 2) := by
        rw [← pow_mul, mul_comm (k + 2) 2, pow_mul, Real.sq_sqrt (div_nonneg hR₀pos.le hR.le)]
      have hpow : ((k + 2 : ℕ) : ℝ) ^ 2 * R₀ ^ k ≤ C₂ * R ^ (k + 2) := by
        have heq : ((k + 2 : ℕ) : ℝ) ^ 2 * R₀ ^ k =
            (R₀⁻¹) ^ 2 * (((k + 2 : ℕ) : ℝ) * σ ^ (k + 2)) ^ 2 * R ^ (k + 2) := by
          rw [mul_pow, hσ_sq, div_pow, show k + 2 = k + 1 + 1 by ring, pow_succ R₀ (k + 1),
            pow_succ R₀ k]
          field_simp [hR₀pos.ne', hR.ne']
        rw [heq]; dsimp [C₂]; gcongr
      simp only [Maj2, show ¬(k + 1 + 1 < 2) by omega, ↓reduceIte]
      calc ‖A (k + 1 + 1)‖ * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * R₀ ^ (k + 1 + 1 - 2)
          = ‖A (k + 2)‖ * (((k + 2 : ℕ) : ℝ) ^ 2 * R₀ ^ k) := by
            simp only [show k + 1 + 1 = k + 2 by ring, Nat.add_sub_cancel]; ring
        _ ≤ ‖A (k + 2)‖ * (C₂ * R ^ (k + 2)) := by gcongr
        _ = C₂ * (‖A (k + 2)‖ * R ^ (k + 2)) := by ring
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑' m : ℕ, Maj2 m := ⟨_, rfl⟩
  have hDerivNorm : Summable (fun m : ℕ ↦ ‖(m : ℂ) * A m * x ^ (m - 1)‖) := by
    refine hMaj1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    simp only [norm_mul, norm_pow, Complex.norm_natCast]
    calc (m : ℝ) * ‖A m‖ * ‖x‖ ^ (m - 1) = ‖A m‖ * (m : ℝ) * ‖x‖ ^ (m - 1) := by ring
      _ ≤ ‖A m‖ * (m : ℝ) * R₀ ^ (m - 1) := by gcongr
  have hsum_x : Summable (fun m : ℕ ↦ A m * x ^ m) :=
    summable_of_norm_mul_pow_le hA (hxR₀.le.trans hR₀R.le)
  rw [hasDerivAt_iff_tendsto]
  have htend : Filter.Tendsto (fun u : ℂ ↦ ‖u - x‖ * K) (𝓝 x) (𝓝 0) := by
    have ht : Filter.Tendsto (fun u : ℂ ↦ ‖u - x‖ * K) (𝓝 x) (𝓝 (‖x - x‖ * K)) :=
      ((continuous_norm.comp (continuous_id.sub continuous_const)).mul
        continuous_const).continuousAt.tendsto
    simpa using ht
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ htend
  filter_upwards [Metric.ball_mem_nhds x hδ] with u hu
  rw [Metric.mem_ball, dist_eq_norm] at hu
  have hu_le : ‖u‖ ≤ R₀ := by
    calc ‖u‖ = ‖(u - x) + x‖ := by ring_nf
      _ ≤ ‖u - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ R₀ := by linarith
  have hsum_u : Summable (fun m : ℕ ↦ A m * u ^ m) :=
    summable_of_norm_mul_pow_le hA (hu_le.trans hR₀R.le)
  have hsum_d : Summable (fun m : ℕ ↦ (u - x) * ((m : ℂ) * A m * x ^ (m - 1))) :=
    hDerivNorm.of_norm.mul_left (u - x)
  have hdiff : (∑' m : ℕ, A m * u ^ m) - (∑' m : ℕ, A m * x ^ m) -
      (u - x) • (∑' m : ℕ, (m : ℂ) * A m * x ^ (m - 1)) =
      ∑' m : ℕ, (A m * u ^ m - A m * x ^ m - (u - x) * ((m : ℂ) * A m * x ^ (m - 1))) := by
    rw [smul_eq_mul, ← tsum_mul_left, ← hsum_u.tsum_sub hsum_x,
      ← (hsum_u.sub hsum_x).tsum_sub hsum_d]
  have hterm_le : ∀ m : ℕ,
      ‖A m * u ^ m - A m * x ^ m - (u - x) * ((m : ℂ) * A m * x ^ (m - 1))‖ ≤
        ‖u - x‖ ^ 2 * Maj2 m := by
    intro m
    have hfac : A m * u ^ m - A m * x ^ m - (u - x) * ((m : ℂ) * A m * x ^ (m - 1)) =
        A m * (u ^ m - x ^ m - (u - x) * ((m : ℂ) * x ^ (m - 1))) := by ring
    rw [hfac, norm_mul]
    rcases m with _ | _ | k
    · simp [Maj2]
    · simp [Maj2]
    · simp only [Maj2, show ¬(k + 1 + 1 < 2) by omega, ↓reduceIte,
        show k + 1 + 1 - 2 = k by omega, show k + 1 + 1 = k + 2 by ring]
      calc ‖A (k + 2)‖ * ‖u ^ (k + 2) - x ^ (k + 2) - (u - x) * (↑(k + 2) * x ^ (k + 1))‖
          ≤ ‖A (k + 2)‖ * (‖u - x‖ ^ 2 * ((k + 2 : ℕ) : ℝ) ^ 2 * R₀ ^ k) := by
            gcongr; exact_mod_cast pow_taylor_rem_norm_le hu_le hxR₀.le k
        _ = ‖u - x‖ ^ 2 * (‖A (k + 2)‖ * ((k + 2 : ℕ) : ℝ) ^ 2 * R₀ ^ k) := by ring
  have hsum_diff : Summable (fun m : ℕ ↦
      ‖A m * u ^ m - A m * x ^ m - (u - x) * ((m : ℂ) * A m * x ^ (m - 1))‖) :=
    (hMaj2.mul_left (‖u - x‖ ^ 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hnorm_diff : ‖(∑' m : ℕ, A m * u ^ m) - (∑' m : ℕ, A m * x ^ m) -
      (u - x) • (∑' m : ℕ, (m : ℂ) * A m * x ^ (m - 1))‖ ≤ ‖u - x‖ ^ 2 * K := by
    rw [hdiff]
    calc ‖∑' m : ℕ, (A m * u ^ m - A m * x ^ m - (u - x) * ((m : ℂ) * A m * x ^ (m - 1)))‖
        ≤ ∑' m : ℕ, ‖A m * u ^ m - A m * x ^ m - (u - x) * ((m : ℂ) * A m * x ^ (m - 1))‖ :=
          norm_tsum_le_tsum_norm hsum_diff
      _ ≤ ∑' m : ℕ, ‖u - x‖ ^ 2 * Maj2 m := hsum_diff.tsum_le_tsum hterm_le (hMaj2.mul_left _)
      _ = ‖u - x‖ ^ 2 * K := by rw [tsum_mul_left, ← hK]
  rcases eq_or_ne u x with rfl | hux
  · rw [sub_self, zero_smul, sub_zero, sub_self, norm_zero, mul_zero, zero_mul]
  · have hux_pos : 0 < ‖u - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hux)
    calc ‖u - x‖⁻¹ * ‖(∑' m : ℕ, A m * u ^ m) - (∑' m : ℕ, A m * x ^ m) -
            (u - x) • (∑' m : ℕ, (m : ℂ) * A m * x ^ (m - 1))‖
        ≤ ‖u - x‖⁻¹ * (‖u - x‖ ^ 2 * K) := by gcongr
      _ = ‖u - x‖ * K := by rw [sq]; field_simp [hux_pos.ne']

private lemma x_mul_deriv_bivSeriesSum {A : ℕ → ℕ → ℂ}
    (hHorn : ∀ {x y : ℂ}, Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1 →
      Summable (fun mn : ℕ × ℕ ↦ ‖A mn.1 mn.2 * x ^ mn.1 * y ^ mn.2‖))
    (hShift : ∀ {x y : ℂ}, Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1 →
      Summable (fun mn : ℕ × ℕ ↦ (mn.1 : ℂ) * A mn.1 mn.2 * x ^ mn.1 * y ^ mn.2))
    {x y : ℂ} (hxy : Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) :
    x * deriv (fun u ↦ ∑' mn : ℕ × ℕ, A mn.1 mn.2 * u ^ mn.1 * y ^ mn.2) x =
      ∑' mn : ℕ × ℕ, (mn.1 : ℂ) * A mn.1 mn.2 * x ^ mn.1 * y ^ mn.2 := by
  obtain ⟨r₁, hr₁_gt, hr₁_dom⟩ : ∃ r₁ : ℝ, Real.sqrt ‖x‖ < r₁ ∧ r₁ + Real.sqrt ‖y‖ < 1 :=
    let δ := 1 - (Real.sqrt ‖x‖ + Real.sqrt ‖y‖)
    ⟨Real.sqrt ‖x‖ + δ / 2, by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have hr₁ : 0 < r₁ := (Real.sqrt_nonneg _).trans_lt hr₁_gt
  obtain ⟨R₁, hR₁eq⟩ : ∃ R₁ : ℝ, R₁ = r₁ ^ 2 := ⟨r₁ ^ 2, rfl⟩
  have hR₁ : 0 < R₁ := hR₁eq ▸ sq_pos_of_pos hr₁
  have hxR₁ : ‖x‖ < R₁ := by
    rw [hR₁eq, ← Real.sq_sqrt (norm_nonneg x)]
    exact pow_lt_pow_left₀ hr₁_gt (Real.sqrt_nonneg _) (by norm_num)
  have hR₁_dom : Real.sqrt ‖(R₁ : ℂ)‖ + Real.sqrt ‖y‖ < 1 := by
    rwa [Complex.norm_real, Real.norm_of_nonneg hR₁.le, hR₁eq, Real.sqrt_sq hr₁.le]
  have hSR₁ := hHorn hR₁_dom
  have hSR₁_row : ∀ m : ℕ, Summable (fun n : ℕ ↦ ‖A m n * y ^ n‖) := by
    intro m
    have hnorm : ∀ n, ‖A m n * y ^ n‖ = (R₁ ^ m)⁻¹ * ‖A m n * (R₁ : ℂ) ^ m * y ^ n‖ := by
      intro n
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR₁.le]
      field_simp [pow_ne_zero m hR₁.ne']
    simp only [hnorm]
    exact (hSR₁.comp_injective (i := fun n : ℕ ↦ (m, n))
      (fun _ _ h ↦ (Prod.mk.inj h).2)).mul_left _
  let C : ℕ → ℂ := fun m ↦ ∑' n : ℕ, A m n * y ^ n
  have hC : Summable (fun m : ℕ ↦ ‖C m‖ * R₁ ^ m) := by
    refine hSR₁.prod.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    have htsum_row :
        ∑' n : ℕ, ‖A m n * (R₁ : ℂ) ^ m * y ^ n‖ = (∑' n : ℕ, ‖A m n * y ^ n‖) * R₁ ^ m := by
      rw [← tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR₁.le]
      ring
    rw [htsum_row]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hSR₁_row m)) (pow_nonneg hR₁.le m)
  have hderiv : deriv (fun u ↦ ∑' mn : ℕ × ℕ, A mn.1 mn.2 * u ^ mn.1 * y ^ mn.2) x =
      ∑' m : ℕ, (m : ℂ) * C m * x ^ (m - 1) := by
    have heq : (fun u ↦ ∑' mn : ℕ × ℕ, A mn.1 mn.2 * u ^ mn.1 * y ^ mn.2) =ᶠ[𝓝 x]
        fun u ↦ ∑' m : ℕ, C m * u ^ m := by
      have hball : {u : ℂ | ‖u‖ < R₁} ∈ 𝓝 x := by
        simpa [Metric.ball, dist_zero_right] using
          (Metric.isOpen_ball (x := (0 : ℂ)) (ε := R₁)).mem_nhds (by simpa using hxR₁)
      filter_upwards [hball] with u hu
      have hu_dom : Real.sqrt ‖u‖ + Real.sqrt ‖y‖ < 1 := by
        have hsq : Real.sqrt ‖u‖ < r₁ := (Real.sqrt_lt' hr₁).mpr (hR₁eq ▸ hu)
        linarith
      have hs := (hHorn hu_dom).of_norm
      rw [hs.tsum_prod' (fun m ↦ hs.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
      refine tsum_congr fun m ↦ ?_
      dsimp [C]; rw [← tsum_mul_right]; exact tsum_congr fun n ↦ by ring
    rw [heq.deriv_eq]
    exact (hasDerivAt_powerSeries_of_summable_norm hR₁ hC hxR₁).deriv
  have hs := hShift hxy
  rw [hderiv, ← tsum_mul_left,
    hs.tsum_prod' (fun m ↦ hs.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
  refine tsum_congr fun m ↦ ?_
  cases m with
  | zero => simp
  | succ m =>
    dsimp [C]; rw [← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ']; ring

private lemma bivEulerOp_bivSeriesSum {S : MvPowerSeries (Fin 2) ℂ} (hS : HornMajorized S)
    {x y : ℂ} (hxy : Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) (α β d : ℂ) :
    bivEulerOp α β d (bivSeriesSum S) x y = bivSeriesSum (eulerShiftOp α β d S) x y := by
  have hs_shift₁ : ∀ {u v : ℂ}, Real.sqrt ‖u‖ + Real.sqrt ‖v‖ < 1 →
      Summable (fun mn : ℕ × ℕ ↦
        (mn.1 : ℂ) * bivSeriesCoeff S mn.1 mn.2 * u ^ mn.1 * v ^ mn.2) := by
    intro u v huv
    refine (hornMajorized_summable (hornMajorized_eulerShiftOp hS 1 0 0) huv).congr
      fun ⟨m, n⟩ ↦ ?_
    rw [bivSeriesCoeff_eulerShiftOp]; ring
  have hs_shift₂ : ∀ {u v : ℂ}, Real.sqrt ‖u‖ + Real.sqrt ‖v‖ < 1 →
      Summable (fun mn : ℕ × ℕ ↦
        (mn.2 : ℂ) * bivSeriesCoeff S mn.1 mn.2 * u ^ mn.1 * v ^ mn.2) := by
    intro u v huv
    refine (hornMajorized_summable (hornMajorized_eulerShiftOp hS 0 1 0) huv).congr
      fun ⟨m, n⟩ ↦ ?_
    rw [bivSeriesCoeff_eulerShiftOp]; ring
  have hx_mul : x * deriv (fun u ↦ bivSeriesSum S u y) x =
      ∑' mn : ℕ × ℕ, (mn.1 : ℂ) * bivSeriesCoeff S mn.1 mn.2 * x ^ mn.1 * y ^ mn.2 :=
    x_mul_deriv_bivSeriesSum (A := bivSeriesCoeff S) (fun h ↦ hS h) (fun h ↦ hs_shift₁ h) hxy
  have hy_mul : y * deriv (fun v ↦ bivSeriesSum S x v) y =
      ∑' mn : ℕ × ℕ, (mn.2 : ℂ) * bivSeriesCoeff S mn.1 mn.2 * x ^ mn.1 * y ^ mn.2 := by
    have hHorn' : ∀ {u v : ℂ}, Real.sqrt ‖u‖ + Real.sqrt ‖v‖ < 1 →
        Summable (fun mn : ℕ × ℕ ↦ ‖bivSeriesCoeff S mn.2 mn.1 * u ^ mn.1 * v ^ mn.2‖) := by
      intro u v huv
      refine ((hS (x := v) (y := u) (by simpa [add_comm] using huv)).comp_injective
        Prod.swap_injective).congr fun ⟨m, n⟩ ↦ ?_
      simp only [Function.comp_apply, Prod.swap_prod_mk, norm_mul, norm_pow]; ring
    have hShift' : ∀ {u v : ℂ}, Real.sqrt ‖u‖ + Real.sqrt ‖v‖ < 1 →
        Summable (fun mn : ℕ × ℕ ↦
          (mn.1 : ℂ) * bivSeriesCoeff S mn.2 mn.1 * u ^ mn.1 * v ^ mn.2) := by
      intro u v huv
      refine ((hs_shift₂ (u := v) (v := u) (by simpa [add_comm] using huv)).comp_injective
        Prod.swap_injective).congr fun ⟨m, n⟩ ↦ ?_
      simp only [Function.comp_apply, Prod.swap_prod_mk]; ring
    have hderiv' := x_mul_deriv_bivSeriesSum (A := fun n m ↦ bivSeriesCoeff S m n)
      (x := y) (y := x) hHorn' hShift' (by simpa [add_comm] using hxy)
    have heqfn : (fun v ↦ bivSeriesSum S x v) =
        (fun v ↦ ∑' mn : ℕ × ℕ, bivSeriesCoeff S mn.2 mn.1 * v ^ mn.1 * x ^ mn.2) := by
      ext v
      refine ((Equiv.prodComm ℕ ℕ).tsum_eq
        (fun mn : ℕ × ℕ ↦ bivSeriesCoeff S mn.1 mn.2 * x ^ mn.1 * v ^ mn.2)).symm.trans ?_
      exact tsum_congr fun ⟨n, m⟩ ↦ by simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]; ring
    rw [heqfn, hderiv', ← (Equiv.prodComm ℕ ℕ).tsum_eq
      (fun mn : ℕ × ℕ ↦ (mn.2 : ℂ) * bivSeriesCoeff S mn.1 mn.2 * x ^ mn.1 * y ^ mn.2)]
    exact tsum_congr fun ⟨m, n⟩ ↦ by dsimp; ring
  rw [bivEulerOp_def, hx_mul, hy_mul]
  have hs0 := hornMajorized_summable hS hxy
  have h1 := hs_shift₁ hxy
  have h2 := hs_shift₂ hxy
  rw [← tsum_mul_left (a := α), ← tsum_mul_left (a := β)]
  change (∑' mn : ℕ × ℕ, α * ((mn.1 : ℂ) * bivSeriesCoeff S mn.1 mn.2 * x ^ mn.1 * y ^ mn.2)) +
      (∑' mn : ℕ × ℕ, β * ((mn.2 : ℂ) * bivSeriesCoeff S mn.1 mn.2 * x ^ mn.1 * y ^ mn.2)) +
      d * (∑' mn : ℕ × ℕ, bivSeriesCoeff S mn.1 mn.2 * x ^ mn.1 * y ^ mn.2) =
    bivSeriesSum (eulerShiftOp α β d S) x y
  rw [← tsum_mul_left (a := d), ← (h1.mul_left α).tsum_add (h2.mul_left β),
    ← ((h1.mul_left α).add (h2.mul_left β)).tsum_add (hs0.mul_left d)]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  rw [bivSeriesCoeff_eulerShiftOp]; ring

private lemma isOpen_hornDomain_fst (y : ℂ) :
    IsOpen {u : ℂ | Real.sqrt ‖u‖ + Real.sqrt ‖y‖ < 1} :=
  isOpen_Iio.preimage ((continuous_norm.sqrt).add continuous_const)

private lemma isOpen_hornDomain_snd (x : ℂ) :
    IsOpen {v : ℂ | Real.sqrt ‖x‖ + Real.sqrt ‖v‖ < 1} :=
  isOpen_Iio.preimage (continuous_const.add (continuous_norm.sqrt))

private lemma bivEulerOp_eq_bivSeriesSum_of_eq {f : ℂ → ℂ → ℂ} {S : MvPowerSeries (Fin 2) ℂ}
    (hS : HornMajorized S) (hf : ∀ x y, f x y = bivSeriesSum S x y)
    {x y : ℂ} (hxy : Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) (α β d : ℂ) :
    bivEulerOp α β d f x y = bivSeriesSum (eulerShiftOp α β d S) x y := by
  have hfn : f = bivSeriesSum S := funext fun u ↦ funext (hf u)
  rw [hfn, bivEulerOp_bivSeriesSum hS hxy]

private lemma bivEulerOp_pair_eq_bivSeriesSum_of_eq {f : ℂ → ℂ → ℂ} {S : MvPowerSeries (Fin 2) ℂ}
    (hS : HornMajorized S) (hf : ∀ x y, f x y = bivSeriesSum S x y)
    {x y : ℂ} (hxy : Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) (α₁ β₁ d₁ α₂ β₂ d₂ : ℂ) :
    bivEulerOp α₁ β₁ d₁ (bivEulerOp α₂ β₂ d₂ f) x y =
      bivSeriesSum (eulerShiftOp α₁ β₁ d₁ (eulerShiftOp α₂ β₂ d₂ S)) x y := by
  have heq₁ : (fun u ↦ bivEulerOp α₂ β₂ d₂ f u y) =ᶠ[𝓝 x]
      fun u ↦ bivSeriesSum (eulerShiftOp α₂ β₂ d₂ S) u y := by
    filter_upwards [(isOpen_hornDomain_fst y).mem_nhds hxy] with u hu
    exact bivEulerOp_eq_bivSeriesSum_of_eq hS hf hu α₂ β₂ d₂
  have heq₂ : (fun v ↦ bivEulerOp α₂ β₂ d₂ f x v) =ᶠ[𝓝 y]
      fun v ↦ bivSeriesSum (eulerShiftOp α₂ β₂ d₂ S) x v := by
    filter_upwards [(isOpen_hornDomain_snd x).mem_nhds hxy] with v hv
    exact bivEulerOp_eq_bivSeriesSum_of_eq hS hf hv α₂ β₂ d₂
  have h_pt : bivEulerOp α₂ β₂ d₂ f x y = bivSeriesSum (eulerShiftOp α₂ β₂ d₂ S) x y :=
    bivEulerOp_eq_bivSeriesSum_of_eq hS hf hxy α₂ β₂ d₂
  rw [bivEulerOp_def, heq₁.deriv_eq, heq₂.deriv_eq, h_pt, ← bivEulerOp_def,
    bivEulerOp_bivSeriesSum (hornMajorized_eulerShiftOp hS α₂ β₂ d₂) hxy]

/-- Two-regime analytic transfer for `c • S₁ = eulerShiftOp α β d S₂`. -/
lemma bivEulerOp_L_term {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ} {x y : ℂ}
    (hterm : (∃ M N : ℕ, (∀ u v, f₁ u v = bivSeriesEval M N S₁ u v) ∧
        (∀ u v, f₂ u v = bivSeriesEval M N S₂ u v)) ∨
      (HornMajorized S₁ ∧ HornMajorized S₂ ∧
        (∀ u v, f₁ u v = bivSeriesSum S₁ u v) ∧ (∀ u v, f₂ u v = bivSeriesSum S₂ u v) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1))
    {c α β d : ℂ} (h : c • S₁ = eulerShiftOp α β d S₂) :
    c * f₁ x y = bivEulerOp α β d f₂ x y := by
  rcases hterm with ⟨M, N, hf₁, hf₂⟩ | ⟨_, hS₂, hf₁, hf₂, hxy⟩
  · exact bivEulerOp_L_of hf₁ hf₂ h x y
  · rw [hf₁, bivEulerOp_eq_bivSeriesSum_of_eq hS₂ hf₂ hxy, ← bivSeriesSum_smul, h]

/-- Two-regime analytic transfer for `eulerShiftOp α β d S₁ = c • S₂`. -/
lemma bivEulerOp_R_term {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ} {x y : ℂ}
    (hterm : (∃ M N : ℕ, (∀ u v, f₁ u v = bivSeriesEval M N S₁ u v) ∧
        (∀ u v, f₂ u v = bivSeriesEval M N S₂ u v)) ∨
      (HornMajorized S₁ ∧ HornMajorized S₂ ∧
        (∀ u v, f₁ u v = bivSeriesSum S₁ u v) ∧ (∀ u v, f₂ u v = bivSeriesSum S₂ u v) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1))
    {α β d c : ℂ} (h : eulerShiftOp α β d S₁ = c • S₂) :
    bivEulerOp α β d f₁ x y = c * f₂ x y := by
  rcases hterm with ⟨M, N, hf₁, hf₂⟩ | ⟨hS₁, _, hf₁, hf₂, hxy⟩
  · exact bivEulerOp_R_of hf₁ hf₂ h x y
  · rw [bivEulerOp_eq_bivSeriesSum_of_eq hS₁ hf₁ hxy, hf₂, h, bivSeriesSum_smul]

/-- Two-regime analytic transfer for
`c • S₁ - eulerShiftOp α₁ β₁ d₁ (eulerShiftOp α₂ β₂ d₂ S₂) = 0`. -/
lemma bivEulerOp_LR_term {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ} {x y : ℂ}
    (hterm : (∃ M N : ℕ, (∀ u v, f₁ u v = bivSeriesEval M N S₁ u v) ∧
        (∀ u v, f₂ u v = bivSeriesEval M N S₂ u v)) ∨
      (HornMajorized S₁ ∧ HornMajorized S₂ ∧
        (∀ u v, f₁ u v = bivSeriesSum S₁ u v) ∧ (∀ u v, f₂ u v = bivSeriesSum S₂ u v) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1))
    {c α₁ β₁ d₁ α₂ β₂ d₂ : ℂ}
    (h : c • S₁ - eulerShiftOp α₁ β₁ d₁ (eulerShiftOp α₂ β₂ d₂ S₂) = 0) :
    c * f₁ x y - bivEulerOp α₁ β₁ d₁ (bivEulerOp α₂ β₂ d₂ f₂) x y = 0 := by
  rcases hterm with ⟨M, N, hf₁, hf₂⟩ | ⟨hS₁, hS₂, hf₁, hf₂, hxy⟩
  · exact bivEulerOp_LR_of hf₁ hf₂ h x y
  · rw [hf₁, bivEulerOp_pair_eq_bivSeriesSum_of_eq hS₂ hf₂ hxy, ← bivSeriesSum_smul,
      ← bivSeriesSum_sub (hornMajorized_smul hS₁ c)
        (hornMajorized_eulerShiftOp (hornMajorized_eulerShiftOp hS₂ α₂ β₂ d₂) α₁ β₁ d₁) hxy,
      h, bivSeriesSum_zero]

/-- Two-regime analytic transfer for
`eulerShiftOp α₁ β₁ d₁ (eulerShiftOp α₂ β₂ d₂ S₁) - c • S₂ = 0`. -/
lemma bivEulerOp_RL_term {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ} {x y : ℂ}
    (hterm : (∃ M N : ℕ, (∀ u v, f₁ u v = bivSeriesEval M N S₁ u v) ∧
        (∀ u v, f₂ u v = bivSeriesEval M N S₂ u v)) ∨
      (HornMajorized S₁ ∧ HornMajorized S₂ ∧
        (∀ u v, f₁ u v = bivSeriesSum S₁ u v) ∧ (∀ u v, f₂ u v = bivSeriesSum S₂ u v) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1))
    {α₁ β₁ d₁ α₂ β₂ d₂ c : ℂ}
    (h : eulerShiftOp α₁ β₁ d₁ (eulerShiftOp α₂ β₂ d₂ S₁) - c • S₂ = 0) :
    bivEulerOp α₁ β₁ d₁ (bivEulerOp α₂ β₂ d₂ f₁) x y - c * f₂ x y = 0 := by
  rcases hterm with ⟨M, N, hf₁, hf₂⟩ | ⟨hS₁, hS₂, hf₁, hf₂, hxy⟩
  · exact bivEulerOp_RL_of hf₁ hf₂ h x y
  · rw [bivEulerOp_pair_eq_bivSeriesSum_of_eq hS₁ hf₁ hxy, hf₂, ← bivSeriesSum_smul,
      ← bivSeriesSum_sub
        (hornMajorized_eulerShiftOp (hornMajorized_eulerShiftOp hS₁ α₂ β₂ d₂) α₁ β₁ d₁)
        (hornMajorized_smul hS₂ c) hxy, h, bivSeriesSum_zero]

/-- Two-regime analytic transfer for
`c₁ • eulerShiftOp α₁ β₁ d₁ S₁ - c₂ • eulerShiftOp α₂ β₂ d₂ S₂ = 0`. -/
lemma bivEulerOp_LL_term {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ} {x y : ℂ}
    (hterm : (∃ M N : ℕ, (∀ u v, f₁ u v = bivSeriesEval M N S₁ u v) ∧
        (∀ u v, f₂ u v = bivSeriesEval M N S₂ u v)) ∨
      (HornMajorized S₁ ∧ HornMajorized S₂ ∧
        (∀ u v, f₁ u v = bivSeriesSum S₁ u v) ∧ (∀ u v, f₂ u v = bivSeriesSum S₂ u v) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1))
    {c₁ α₁ β₁ d₁ c₂ α₂ β₂ d₂ : ℂ}
    (h : c₁ • eulerShiftOp α₁ β₁ d₁ S₁ - c₂ • eulerShiftOp α₂ β₂ d₂ S₂ = 0) :
    c₁ * bivEulerOp α₁ β₁ d₁ f₁ x y - c₂ * bivEulerOp α₂ β₂ d₂ f₂ x y = 0 := by
  rcases hterm with ⟨M, N, hf₁, hf₂⟩ | ⟨hS₁, hS₂, hf₁, hf₂, hxy⟩
  · exact bivEulerOp_LL_of hf₁ hf₂ h x y
  · rw [bivEulerOp_eq_bivSeriesSum_of_eq hS₁ hf₁ hxy,
      bivEulerOp_eq_bivSeriesSum_of_eq hS₂ hf₂ hxy, ← bivSeriesSum_smul, ← bivSeriesSum_smul,
      ← bivSeriesSum_sub (hornMajorized_smul (hornMajorized_eulerShiftOp hS₁ α₁ β₁ d₁) c₁)
        (hornMajorized_smul (hornMajorized_eulerShiftOp hS₂ α₂ β₂ d₂) c₂) hxy, h,
      bivSeriesSum_zero]

/-- Two-regime analytic transfer alias for right-eliminated differential recursions. -/
lemma bivEulerOp_RR_term {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ} {x y : ℂ}
    (hterm : (∃ M N : ℕ, (∀ u v, f₁ u v = bivSeriesEval M N S₁ u v) ∧
        (∀ u v, f₂ u v = bivSeriesEval M N S₂ u v)) ∨
      (HornMajorized S₁ ∧ HornMajorized S₂ ∧
        (∀ u v, f₁ u v = bivSeriesSum S₁ u v) ∧ (∀ u v, f₂ u v = bivSeriesSum S₂ u v) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1))
    {c₂ α₁ β₁ d₁ c₁ α₂ β₂ d₂ : ℂ}
    (h : c₂ • eulerShiftOp α₁ β₁ d₁ S₁ - c₁ • eulerShiftOp α₂ β₂ d₂ S₂ = 0) :
    c₂ * bivEulerOp α₁ β₁ d₁ f₁ x y - c₁ * bivEulerOp α₂ β₂ d₂ f₂ x y = 0 :=
  bivEulerOp_LL_term hterm h

end Papers.arxiv_2402_18931
