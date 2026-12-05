module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Naman Agarwal, Sujay
   Sanghavi, Inderjit S. Dhillon, "Towards Quantifying the Preconditioning Effect of Adam",
   arXiv:2402.07114 (v1), https://arxiv.org/abs/2402.07114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scalar Inequalities and Two-Stage Adam Decay Lemmas

Elementary logarithm and geometric-sum bounds together with the abstract two-stage linear and
quadratic decay recurrences shared across the diagonal-quadratic, general-quadratic, and
per-coordinate smoothness/PL proofs in Das, Agarwal, Sanghavi, and Dhillon,
*Towards Quantifying the Preconditioning Effect of Adam* (`arXiv:2402.07114v1`, 2024).

## Main declarations

- `Papers.«arxiv-2402.07114».log_inv_one_sub_ge`: `a ≤ log(1 / (1 - a))` for `a < 1`.
- `Papers.«arxiv-2402.07114».geom_sum_pow_le_inv_one_sub`: finite geometric series bound
  `∑_{l=0}^k β^{k-l} ≤ 1 / (1 - β)` for `β ∈ [0, 1)`.
- `Papers.«arxiv-2402.07114».max_sq_eq_of_nonneg`: `(max a b)^2 = max (a^2) (b^2)` for `0 ≤ a, b`.
- `Papers.«arxiv-2402.07114».twoStageLinearDecay`: abstract two-stage decay for linear
  recurrences (`lem1-dec15` pattern).
- `Papers.«arxiv-2402.07114».twoStageQuadDecay`: abstract two-stage decay for quadratic
  recurrences (`lem1-sep30` and `lem1-sep30-2` pattern).

## Source correspondence

- `log-fact` (`main-adam.tex`, lines 929–937): `log_inv_one_sub_ge`.
- `lem1-sep30`, `lem1-sep30-2`, `lem1-dec15` (`main-adam.tex`, lines 766–858, 1035–1112,
  1427–1519): shared two-stage induction core factored as `twoStageLinearDecay` and
  `twoStageQuadDecay`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_07114

open Finset

/-! ### Elementary logarithm, maximum-square, and geometric-sum helpers -/

section ScalarDecay

/-- `Fact` (`log-fact`): for `a < 1`, `a ≤ log(1 / (1 - a))`. -/
theorem log_inv_one_sub_ge {a : ℝ} (ha1 : a < 1) :
    a ≤ Real.log (1 / (1 - a)) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hexp : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  have hinv : Real.exp a ≤ 1 / (1 - a) := by
    rw [le_div_iff₀ h1a]
    calc
      Real.exp a * (1 - a) ≤ Real.exp a * Real.exp (-a) :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_pos a).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlog := Real.log_le_log (Real.exp_pos a) hinv
  rwa [Real.log_exp] at hlog

/-- For `0 ≤ a` and `0 ≤ b`, `(max a b) ^ 2 = max (a ^ 2) (b ^ 2)`. -/
theorem max_sq_eq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max a b ^ 2 = max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h <;> simp [h, pow_le_pow_left₀, ha, hb]

/-- Finite geometric sum bound `∑_{l=0}^k β^{k-l} ≤ 1 / (1 - β)` for `0 ≤ β < 1`. -/
theorem geom_sum_pow_le_inv_one_sub {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (k : ℕ) :
    ∑ l ∈ Finset.range (k + 1), β ^ (k - l) ≤ 1 / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hrefl : ∑ l ∈ Finset.range (k + 1), β ^ (k - l) =
      ∑ j ∈ Finset.range (k + 1), β ^ j := by
    simpa using Finset.sum_range_reflect (fun l ↦ β ^ l) (k + 1)
  rw [hrefl, geom_sum_eq hβ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_le_div_iff₀ h1β h1β]
  have hpow : 0 ≤ β ^ (k + 1) := pow_nonneg hβ0 _
  nlinarith

private lemma rpow_neg_half_geom_bound {β2 : ℝ} (hβ2_pos : 0 < β2) (hβ2_lt : β2 < 1) (k : ℕ) :
    2 * (1 - β2) * ∑ l ∈ Finset.range (k + 1), (β2 ^ (-(1 / 2 : ℝ))) ^ (l + 1) ≥
      2 * (β2 ^ (-(((k : ℝ) + 1) / 2)) - 1) := by
  set r : ℝ := β2 ^ (-(1 / 2 : ℝ))
  have hr_gt : 1 < r := by
    rw [show r = (β2 ^ (1 / 2 : ℝ))⁻¹ by
      dsimp [r]; rw [Real.rpow_neg hβ2_pos.le]]
    refine one_lt_inv₀ (Real.rpow_pos_of_pos hβ2_pos _) |>.mpr ?_
    exact Real.rpow_lt_one hβ2_pos.le hβ2_lt (by norm_num)
  have hr_ne : r ≠ 1 := hr_gt.ne'
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  have hsqrt_le : Real.sqrt β2 ≤ 1 := (Real.sqrt_le_one).mpr hβ2_lt.le
  have hβ2_le_sqrt : β2 ≤ Real.sqrt β2 := by
    calc
      β2 = Real.sqrt β2 * Real.sqrt β2 := (Real.mul_self_sqrt hβ2_pos.le).symm
      _ ≤ 1 * Real.sqrt β2 := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
      _ = Real.sqrt β2 := one_mul _
  have hsqrt_eq : r⁻¹ = Real.sqrt β2 := by
    dsimp [r]
    rw [← Real.rpow_neg hβ2_pos.le, neg_neg, Real.sqrt_eq_rpow]
  have hsum : ∑ l ∈ Finset.range (k + 1), r ^ (l + 1) =
      (r ^ (k + 1) - 1) / (1 - Real.sqrt β2) := by
    have hgeom : ∑ l ∈ Finset.range (k + 1), r ^ (l + 1) =
        r * ((r ^ (k + 1) - 1) / (r - 1)) := by
      calc
        ∑ l ∈ Finset.range (k + 1), r ^ (l + 1)
          = ∑ l ∈ Finset.range (k + 1), r * r ^ l :=
            Finset.sum_congr rfl fun l _ ↦ pow_succ' r l
        _ = r * ∑ l ∈ Finset.range (k + 1), r ^ l := (Finset.mul_sum _ _ _).symm
        _ = r * ((r ^ (k + 1) - 1) / (r - 1)) := by rw [geom_sum_eq hr_ne]
    rw [hgeom]
    have hden : (r - 1) / r = 1 - Real.sqrt β2 := by
      rw [sub_div, div_self hr_pos.ne', one_div, hsqrt_eq]
    rw [← hden]
    have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
    field_simp [hr_pos.ne', h1]
  have hrpow : r ^ (k + 1) = β2 ^ (-(((k : ℝ) + 1) / 2)) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ2_pos.le]
    congr 1; push_cast; ring
  rw [hsum, hrpow]
  have h1sqrt_pos : 0 < 1 - Real.sqrt β2 := by
    have : Real.sqrt β2 < 1 := by
      nlinarith [Real.sq_sqrt hβ2_pos.le, Real.sqrt_nonneg β2]
    linarith
  have hpow_ge : 0 ≤ β2 ^ (-(((k : ℝ) + 1) / 2)) - 1 := by
    rw [← hrpow, sub_nonneg]
    exact one_le_pow₀ hr_gt.le
  have hratio : 1 ≤ (1 - β2) / (1 - Real.sqrt β2) := by
    rw [le_div_iff₀ h1sqrt_pos]; linarith
  calc
    2 * (1 - β2) * ((β2 ^ (-(((k : ℝ) + 1) / 2)) - 1) / (1 - Real.sqrt β2))
      = 2 * ((1 - β2) / (1 - Real.sqrt β2)) * (β2 ^ (-(((k : ℝ) + 1) / 2)) - 1) := by ring
    _ ≥ 2 * 1 * (β2 ^ (-(((k : ℝ) + 1) / 2)) - 1) := by gcongr
    _ = 2 * (β2 ^ (-(((k : ℝ) + 1) / 2)) - 1) := by ring

private lemma geom_mixed_sum_le {β γ : ℝ} (hγ0 : 0 ≤ γ) (hγlt : γ < β) (k : ℕ) :
    ∑ l ∈ Finset.range (k + 1), β ^ (k - l) * γ ^ l ≤ β ^ (k + 1) / (β - γ) := by
  have hsub_pos : 0 < β - γ := sub_pos.mpr hγlt
  have hid : (β - γ) * ∑ l ∈ Finset.range (k + 1), β ^ (k - l) * γ ^ l =
      β ^ (k + 1) - γ ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hsplit : ∑ l ∈ Finset.range (k + 1), β ^ (k + 1 - l) * γ ^ l =
          β * ∑ l ∈ Finset.range (k + 1), β ^ (k - l) * γ ^ l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hle : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [show k + 1 - l = (k - l) + 1 by omega, pow_succ']
        ring
      rw [hsplit, show (β - γ) * (β * ∑ l ∈ Finset.range (k + 1), β ^ (k - l) * γ ^ l) =
          β * ((β - γ) * ∑ l ∈ Finset.range (k + 1), β ^ (k - l) * γ ^ l) by ring, ih]
      simp only [Nat.sub_self, pow_zero, one_mul]
      ring
  rw [le_div_iff₀ hsub_pos, mul_comm, hid]
  linarith [pow_nonneg hγ0 (k + 1)]

/-- Abstract two-stage decay lemma for linear recurrence (`lem1-dec15` pattern):
If `0 ≤ a k` with `a 0 ≤ A` satisfies
`a (k + 1) ≤ (1 - c / √(∑ l ≤ k, β₂^(k-l) * a l + M * δ_k²)) * a k` for all `k ≤ Ktilde`, with
`M ≤ A`, `0 < c ≤ √(2 * A)`, `β₂ = 1 - c² / (8 * A)`, `δ_k = β₂^(k/2) / √(2 * (1 - β₂))`,
then `a (k + 1) ≤ exp (-2 * (β₂^(-(k+1)/2) - 1)) * a 0`. -/
theorem twoStageLinearDecay {a : ℕ → ℝ} {delta : ℕ → ℝ} {c A M : ℝ} {Ktilde : ℕ}
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha0 : a 0 ≤ A)
    (hc : 0 < c) (hA : 0 < A) (hcA : c ≤ Real.sqrt (2 * A))
    (hMA : M ≤ A)
    (hden_pos : ∀ k ≤ Ktilde,
      0 < (∑ l ∈ Finset.range (k + 1), (1 - c ^ 2 / (8 * A)) ^ (k - l) * a l) +
        M * (delta k) ^ 2)
    (hrec : ∀ k ≤ Ktilde,
      let vhat := ∑ l ∈ Finset.range (k + 1),
        (1 - c ^ 2 / (8 * A)) ^ (k - l) * a l
      a (k + 1) ≤
        (1 - c / Real.sqrt (vhat + M * (delta k) ^ 2)) * a k)
    (hdelta : ∀ k, delta k =
      ((1 - c ^ 2 / (8 * A)) ^ ((k : ℝ) / 2)) /
        Real.sqrt (2 * (c ^ 2 / (8 * A)))) :
    ∀ k ≤ Ktilde,
      a (k + 1) ≤
        Real.exp (-2 * ((1 - c ^ 2 / (8 * A)) ^ (-(((k : ℝ) + 1) / 2)) - 1)) * a 0 := by
  set β2 : ℝ := 1 - c ^ 2 / (8 * A)
  have h1sub : 1 - β2 = c ^ 2 / (8 * A) := by dsimp [β2]; ring
  have hc_sq_le : c ^ 2 ≤ 2 * A :=
    (sq_le_sq' (by linarith) hcA).trans_eq (Real.sq_sqrt (by positivity))
  have h1sub_pos : 0 < 1 - β2 := by rw [h1sub]; positivity
  have h1sub_le : 1 - β2 ≤ 1 / 4 := by
    rw [h1sub, div_le_iff₀ (by positivity)]
    linarith
  have hβ2_half : 1 / 2 ≤ β2 := by linarith
  have hβ2_pos : 0 < β2 := by linarith
  have hβ2_lt_one : β2 < 1 := by linarith
  have hmono : ∀ k ≤ Ktilde + 1, a k ≤ a 0 := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hk' : k ≤ Ktilde := Nat.lt_succ_iff.mp hk
      have h1 := hrec k hk'
      have hdiv_nn : 0 ≤ c / Real.sqrt ((∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * a l) +
          M * (delta k) ^ 2) := div_nonneg hc.le (Real.sqrt_nonneg _)
      have hle_ak : a (k + 1) ≤ a k := h1.trans (mul_le_of_le_one_left (ha_nonneg k) (by linarith))
      exact hle_ak.trans (ih (hk'.trans (Nat.le_succ Ktilde)))
  have hdelta_sq : ∀ k, (delta k) ^ 2 = β2 ^ k / (2 * (1 - β2)) := fun k ↦ by
    rw [hdelta k, div_pow, Real.sq_sqrt (by rw [← h1sub]; positivity), h1sub,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hβ2_pos.le]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast]
  have hdelta_le : ∀ k, M * (delta k) ^ 2 ≤ A / (1 - β2) := fun k ↦ by
    rw [hdelta_sq k]
    have hpow : β2 ^ k ≤ 1 := pow_le_one₀ hβ2_pos.le hβ2_lt_one.le
    calc
      M * (β2 ^ k / (2 * (1 - β2))) ≤ A * (1 / (2 * (1 - β2))) := by
        gcongr
      _ ≤ A / (1 - β2) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) h1sub_pos]
        nlinarith [hA.le, h1sub_pos]
  set γ : ℝ := 1 - c ^ 2 / (4 * A)
  have hγ_nonneg : 0 ≤ γ := by
    dsimp [γ]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hγ_lt_β2 : γ < β2 := by
    dsimp [γ, β2]
    have hpos : 0 < c ^ 2 / (8 * A) := by positivity
    rw [show c ^ 2 / (4 * A) = 2 * (c ^ 2 / (8 * A)) by ring]
    linarith
  have hβ2_sub_γ : β2 - γ = 1 - β2 := by dsimp [γ, β2]; ring
  have hratio_eq : c * Real.sqrt (1 - β2) / Real.sqrt (2 * A) = 2 * (1 - β2) := by
    have h1 : Real.sqrt (1 - β2) / Real.sqrt (2 * A) = c / (4 * A) := by
      rw [h1sub, ← Real.sqrt_div (by positivity),
        show c ^ 2 / (8 * A) / (2 * A) = (c / (4 * A)) ^ 2 by field_simp; ring,
        Real.sqrt_sq (by positivity)]
    rw [mul_div_assoc, h1, h1sub]; ring
  have hγ_eq : γ = 1 - c * Real.sqrt (1 - β2) / Real.sqrt (2 * A) := by
    rw [hratio_eq, h1sub]; dsimp [γ]; ring
  have hstage1 : ∀ k ≤ Ktilde + 1, a k ≤ γ ^ k * a 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ Ktilde := Nat.lt_succ_iff.mp hk
      have hih := ih (hk'.trans (Nat.le_succ Ktilde))
      have hv_le : ∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * a l ≤ A / (1 - β2) := by
        calc
          ∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * a l
            ≤ ∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * a 0 :=
              Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left
                (hmono l (by have := Finset.mem_range.mp hl; omega)) (pow_nonneg hβ2_pos.le _)
          _ = (∑ l ∈ Finset.range (k + 1), β2 ^ (k - l)) * a 0 := (Finset.sum_mul _ _ _).symm
          _ ≤ (1 / (1 - β2)) * A :=
              mul_le_mul (geom_sum_pow_le_inv_one_sub hβ2_pos.le hβ2_lt_one k) ha0
                (ha_nonneg 0) (by positivity)
          _ = A / (1 - β2) := by ring
      have hden_le : (∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * a l) + M * (delta k) ^ 2 ≤
          2 * A / (1 - β2) :=
        (add_le_add hv_le (hdelta_le k)).trans_eq (by ring)
      have hsqrt_le : Real.sqrt ((∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * a l) +
          M * (delta k) ^ 2) ≤ Real.sqrt (2 * A) / Real.sqrt (1 - β2) := by
        rw [← Real.sqrt_div (by positivity)]
        exact Real.sqrt_le_sqrt hden_le
      have hsqrt_pos : 0 < Real.sqrt ((∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * a l) +
          M * (delta k) ^ 2) := Real.sqrt_pos.mpr (hden_pos k hk')
      have hdiv_ge : c * Real.sqrt (1 - β2) / Real.sqrt (2 * A) ≤
          c / Real.sqrt ((∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * a l) +
            M * (delta k) ^ 2) := by
        rw [show c * Real.sqrt (1 - β2) / Real.sqrt (2 * A) =
            c / (Real.sqrt (2 * A) / Real.sqrt (1 - β2)) by
          have : Real.sqrt (1 - β2) ≠ 0 := (Real.sqrt_pos.mpr h1sub_pos).ne'
          field_simp]
        exact div_le_div_of_nonneg_left hc.le hsqrt_pos hsqrt_le
      calc
        a (k + 1) ≤ (1 - c / Real.sqrt ((∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * a l) +
            M * (delta k) ^ 2)) * a k := hrec k hk'
        _ ≤ γ * a k := by rw [hγ_eq]; exact mul_le_mul_of_nonneg_right (by linarith) (ha_nonneg k)
        _ ≤ γ * (γ ^ k * a 0) := mul_le_mul_of_nonneg_left hih hγ_nonneg
        _ = γ ^ (k + 1) * a 0 := by ring
  have hstage2_step : ∀ k ≤ Ktilde,
      a (k + 1) ≤
        Real.exp (-(2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2)))) * a k := by
    intro k hk
    have hv_le : ∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * a l ≤
        β2 ^ (k + 1) / (1 - β2) * A := by
      calc
        ∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * a l
          ≤ ∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * (γ ^ l * a 0) :=
            Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left
              (hstage1 l (by have := Finset.mem_range.mp hl; omega)) (pow_nonneg hβ2_pos.le _)
        _ = (∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * γ ^ l) * a 0 := by
            simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
        _ ≤ (β2 ^ (k + 1) / (β2 - γ)) * A :=
            mul_le_mul (geom_mixed_sum_le hγ_nonneg hγ_lt_β2 k) ha0
              (ha_nonneg 0) (div_nonneg (pow_nonneg hβ2_pos.le _) (sub_pos.mpr hγ_lt_β2).le)
        _ = β2 ^ (k + 1) / (1 - β2) * A := by rw [hβ2_sub_γ]
    have hM_le : M * (delta k) ^ 2 ≤ β2 ^ (k + 1) / (1 - β2) * A := by
      rw [hdelta_sq k]
      have hpow_le : β2 ^ k ≤ 2 * β2 ^ (k + 1) := by
        rw [pow_succ']; linarith [mul_le_mul_of_nonneg_right hβ2_half (pow_nonneg hβ2_pos.le k)]
      calc
        M * (β2 ^ k / (2 * (1 - β2))) ≤ A * (2 * β2 ^ (k + 1) / (2 * (1 - β2))) := by
          gcongr
        _ = β2 ^ (k + 1) / (1 - β2) * A := by ring
    have hden_le : (∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * a l) + M * (delta k) ^ 2 ≤
        2 * β2 ^ (k + 1) / (1 - β2) * A := by
      calc
        _ ≤ β2 ^ (k + 1) / (1 - β2) * A + β2 ^ (k + 1) / (1 - β2) * A := add_le_add hv_le hM_le
        _ = 2 * β2 ^ (k + 1) / (1 - β2) * A := by ring
    have hrpow_pos : 0 < β2 ^ (-(((k : ℝ) + 1) / 2)) := Real.rpow_pos_of_pos hβ2_pos _
    have hsqrt_le : Real.sqrt ((∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * a l) +
        M * (delta k) ^ 2) ≤
        Real.sqrt (2 * A) / (Real.sqrt (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2))) := by
      have hrew : 2 * β2 ^ (k + 1) / (1 - β2) * A =
          (2 * A) / ((1 - β2) * (β2 ^ (-(((k : ℝ) + 1) / 2))) ^ 2) := by
        rw [← Real.rpow_natCast β2 (k + 1), ← Real.rpow_natCast (β2 ^ (-(((k : ℝ) + 1) / 2))) 2,
          ← Real.rpow_mul hβ2_pos.le]
        push_cast
        rw [show (-(((k : ℝ) + 1) / 2)) * 2 = -((k : ℝ) + 1) by ring,
          Real.rpow_neg hβ2_pos.le]
        have h1 : β2 ^ ((k : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos hβ2_pos _).ne'
        have h2 : 1 - β2 ≠ 0 := h1sub_pos.ne'
        field_simp
      rw [hrew] at hden_le
      have hsq : Real.sqrt ((1 - β2) * (β2 ^ (-(((k : ℝ) + 1) / 2))) ^ 2) =
          Real.sqrt (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2)) := by
        rw [Real.sqrt_mul h1sub_pos.le, Real.sqrt_sq hrpow_pos.le]
      rw [← hsq, ← Real.sqrt_div (by positivity)]
      exact Real.sqrt_le_sqrt hden_le
    have hden_sqrt_pos : 0 < Real.sqrt ((∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * a l) +
        M * (delta k) ^ 2) := Real.sqrt_pos.mpr (hden_pos k hk)
    have hdiv_ge : 2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2)) ≤
        c / Real.sqrt ((∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * a l) +
          M * (delta k) ^ 2) := by
      have hleft : 2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2)) =
          c / (Real.sqrt (2 * A) / (Real.sqrt (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2)))) := by
        rw [← hratio_eq]
        have h1 : Real.sqrt (1 - β2) ≠ 0 := (Real.sqrt_pos.mpr h1sub_pos).ne'
        have h2 : Real.sqrt (2 * A) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp
      rw [hleft]
      exact div_le_div_of_nonneg_left hc.le hden_sqrt_pos hsqrt_le
    have hexp : 1 - 2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2)) ≤
        Real.exp (-(2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2)))) := by
      linarith [Real.add_one_le_exp (-(2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2))))]
    calc
      a (k + 1) ≤ (1 - c / Real.sqrt ((∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * a l) +
          M * (delta k) ^ 2)) * a k := hrec k hk
      _ ≤ (1 - 2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2))) * a k :=
          mul_le_mul_of_nonneg_right (by linarith) (ha_nonneg k)
      _ ≤ Real.exp (-(2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2)))) * a k :=
          mul_le_mul_of_nonneg_right hexp (ha_nonneg k)
  have hfold : ∀ k ≤ Ktilde,
      a (k + 1) ≤ Real.exp (-(2 * (1 - β2) *
        ∑ l ∈ Finset.range (k + 1), (β2 ^ (-(1 / 2 : ℝ))) ^ (l + 1))) * a 0 := by
    intro k hk
    induction k with
    | zero =>
      have h0 := hstage2_step 0 hk
      simpa using h0
    | succ k ih =>
      have hk' : k ≤ Ktilde := Nat.le_of_succ_le hk
      have hstep := hstage2_step (k + 1) hk
      have hih := ih hk'
      have hrpow_eq : β2 ^ (-(((k : ℝ) + 1 + 1) / 2)) =
          (β2 ^ (-(1 / 2 : ℝ))) ^ (k + 1 + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hβ2_pos.le]
        congr 1; push_cast; ring
      calc
        a (k + 2) ≤ Real.exp (-(2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1 + 1) / 2)))) * a (k + 1) :=
            by simpa using hstep
        _ ≤ Real.exp (-(2 * (1 - β2) * (β2 ^ (-(1 / 2 : ℝ))) ^ (k + 1 + 1))) *
              (Real.exp (-(2 * (1 - β2) *
                ∑ l ∈ Finset.range (k + 1), (β2 ^ (-(1 / 2 : ℝ))) ^ (l + 1))) * a 0) := by
            rw [hrpow_eq]
            exact mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
        _ = Real.exp (-(2 * (1 - β2) *
              ∑ l ∈ Finset.range (k + 2), (β2 ^ (-(1 / 2 : ℝ))) ^ (l + 1))) * a 0 := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2
            rw [← neg_add, ← mul_add, add_comm]
            conv_rhs => rw [show k + 2 = (k + 1) + 1 from rfl, Finset.sum_range_succ]
  intro k hk
  have hb := rpow_neg_half_geom_bound hβ2_pos hβ2_lt_one k
  exact (hfold k hk).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith)) (ha_nonneg 0))

/-- Abstract two-stage decay lemma for quadratic norm recurrence (`lem1-sep30` and `lem1-sep30-2`
pattern): if `0 ≤ a k`, `b k ≤ C0 * (a k)^2`, `C0 * (a 0)^2 ≤ A`, `M ≤ A`, and
`a (k + 1) ≤ (1 - c / √(∑ l ≤ k, β₂^(k-l) * b l + M * δ_k²)) * a k` for `k ≤ Ktilde`, then
`a (k + 1) ≤ exp (-2 * (β₂^(-(k+1)/2) - 1)) * a 0`. -/
theorem twoStageQuadDecay {a b : ℕ → ℝ} {delta : ℕ → ℝ} {c C0 A M : ℝ} {Ktilde : ℕ}
    (ha_nonneg : ∀ k, 0 ≤ a k)
    (hC0 : 0 ≤ C0) (hb_le : ∀ k ≤ Ktilde, b k ≤ C0 * (a k) ^ 2)
    (ha0 : C0 * (a 0) ^ 2 ≤ A)
    (hc : 0 < c) (hA : 0 < A) (hcA : c ≤ Real.sqrt (2 * A))
    (hMA : M ≤ A)
    (hden_pos : ∀ k ≤ Ktilde,
      0 < (∑ l ∈ Finset.range (k + 1), (1 - c ^ 2 / (8 * A)) ^ (k - l) * b l) +
        M * (delta k) ^ 2)
    (hrec : ∀ k ≤ Ktilde,
      let vhat := ∑ l ∈ Finset.range (k + 1),
        (1 - c ^ 2 / (8 * A)) ^ (k - l) * b l
      a (k + 1) ≤
        (1 - c / Real.sqrt (vhat + M * (delta k) ^ 2)) * a k)
    (hdelta : ∀ k, delta k =
      ((1 - c ^ 2 / (8 * A)) ^ ((k : ℝ) / 2)) /
        Real.sqrt (2 * (c ^ 2 / (8 * A)))) :
    ∀ k ≤ Ktilde,
      a (k + 1) ≤
        Real.exp (-2 * ((1 - c ^ 2 / (8 * A)) ^ (-(((k : ℝ) + 1) / 2)) - 1)) * a 0 := by
  set β2 : ℝ := 1 - c ^ 2 / (8 * A)
  have h1sub : 1 - β2 = c ^ 2 / (8 * A) := by dsimp [β2]; ring
  have hc_sq_le : c ^ 2 ≤ 2 * A :=
    (sq_le_sq' (by linarith) hcA).trans_eq (Real.sq_sqrt (by positivity))
  have h1sub_pos : 0 < 1 - β2 := by rw [h1sub]; positivity
  have h1sub_le : 1 - β2 ≤ 1 / 4 := by
    rw [h1sub, div_le_iff₀ (by positivity)]
    linarith
  have hβ2_half : 1 / 2 ≤ β2 := by linarith
  have hβ2_pos : 0 < β2 := by linarith
  have hβ2_lt_one : β2 < 1 := by linarith
  have hmono : ∀ k ≤ Ktilde + 1, a k ≤ a 0 := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hk' : k ≤ Ktilde := Nat.lt_succ_iff.mp hk
      have h1 := hrec k hk'
      have hdiv_nn : 0 ≤ c / Real.sqrt ((∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * b l) +
          M * (delta k) ^ 2) := div_nonneg hc.le (Real.sqrt_nonneg _)
      have hle_ak : a (k + 1) ≤ a k := h1.trans (mul_le_of_le_one_left (ha_nonneg k) (by linarith))
      exact hle_ak.trans (ih (hk'.trans (Nat.le_succ Ktilde)))
  have hdelta_sq : ∀ k, (delta k) ^ 2 = β2 ^ k / (2 * (1 - β2)) := fun k ↦ by
    rw [hdelta k, div_pow, Real.sq_sqrt (by rw [← h1sub]; positivity), h1sub,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hβ2_pos.le]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast]
  have hdelta_le : ∀ k, M * (delta k) ^ 2 ≤ A / (1 - β2) := fun k ↦ by
    rw [hdelta_sq k]
    have hpow : β2 ^ k ≤ 1 := pow_le_one₀ hβ2_pos.le hβ2_lt_one.le
    calc
      M * (β2 ^ k / (2 * (1 - β2))) ≤ A * (1 / (2 * (1 - β2))) := by
        gcongr
      _ ≤ A / (1 - β2) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) h1sub_pos]
        nlinarith [hA.le, h1sub_pos]
  set γ : ℝ := 1 - c ^ 2 / (4 * A)
  have hγ_nonneg : 0 ≤ γ := by
    dsimp [γ]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hγ_le_one : γ ≤ 1 := by dsimp [γ]; linarith [show 0 < c ^ 2 / (4 * A) by positivity]
  have hγ_lt_β2 : γ < β2 := by
    dsimp [γ, β2]
    have hpos : 0 < c ^ 2 / (8 * A) := by positivity
    rw [show c ^ 2 / (4 * A) = 2 * (c ^ 2 / (8 * A)) by ring]
    linarith
  have hβ2_sub_γ : β2 - γ = 1 - β2 := by dsimp [γ, β2]; ring
  have hratio_eq : c * Real.sqrt (1 - β2) / Real.sqrt (2 * A) = 2 * (1 - β2) := by
    have h1 : Real.sqrt (1 - β2) / Real.sqrt (2 * A) = c / (4 * A) := by
      rw [h1sub, ← Real.sqrt_div (by positivity),
        show c ^ 2 / (8 * A) / (2 * A) = (c / (4 * A)) ^ 2 by field_simp; ring,
        Real.sqrt_sq (by positivity)]
    rw [mul_div_assoc, h1, h1sub]; ring
  have hγ_eq : γ = 1 - c * Real.sqrt (1 - β2) / Real.sqrt (2 * A) := by
    rw [hratio_eq, h1sub]; dsimp [γ]; ring
  have hstage1 : ∀ k ≤ Ktilde + 1, (a k) ^ 2 ≤ γ ^ k * (a 0) ^ 2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ Ktilde := Nat.lt_succ_iff.mp hk
      have hih := ih (hk'.trans (Nat.le_succ Ktilde))
      have hv_le : ∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * b l ≤ A / (1 - β2) := by
        calc
          ∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * b l
            ≤ ∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * (C0 * (a 0) ^ 2) := by
              refine Finset.sum_le_sum fun l hl ↦
                mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ2_pos.le _)
              have hleK : l ≤ Ktilde := by have := Finset.mem_range.mp hl; omega
              have hml := hmono l (hleK.trans (Nat.le_succ Ktilde))
              exact (hb_le l hleK).trans (mul_le_mul_of_nonneg_left
                (sq_le_sq' (by linarith [ha_nonneg l]) hml) hC0)
          _ = (∑ l ∈ Finset.range (k + 1), β2 ^ (k - l)) * (C0 * (a 0) ^ 2) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (1 / (1 - β2)) * A :=
              mul_le_mul (geom_sum_pow_le_inv_one_sub hβ2_pos.le hβ2_lt_one k) ha0
                (mul_nonneg hC0 (sq_nonneg _)) (by positivity)
          _ = A / (1 - β2) := by ring
      have hden_le : (∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * b l) + M * (delta k) ^ 2 ≤
          2 * A / (1 - β2) :=
        (add_le_add hv_le (hdelta_le k)).trans_eq (by ring)
      have hsqrt_le : Real.sqrt ((∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * b l) +
          M * (delta k) ^ 2) ≤ Real.sqrt (2 * A) / Real.sqrt (1 - β2) := by
        rw [← Real.sqrt_div (by positivity)]
        exact Real.sqrt_le_sqrt hden_le
      have hsqrt_pos : 0 < Real.sqrt ((∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * b l) +
          M * (delta k) ^ 2) := Real.sqrt_pos.mpr (hden_pos k hk')
      have hdiv_ge : c * Real.sqrt (1 - β2) / Real.sqrt (2 * A) ≤
          c / Real.sqrt ((∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * b l) +
            M * (delta k) ^ 2) := by
        rw [show c * Real.sqrt (1 - β2) / Real.sqrt (2 * A) =
            c / (Real.sqrt (2 * A) / Real.sqrt (1 - β2)) by
          have : Real.sqrt (1 - β2) ≠ 0 := (Real.sqrt_pos.mpr h1sub_pos).ne'
          field_simp]
        exact div_le_div_of_nonneg_left hc.le hsqrt_pos hsqrt_le
      have hak1 : a (k + 1) ≤ γ * a k := by
        refine (hrec k hk').trans ?_
        rw [hγ_eq]
        exact mul_le_mul_of_nonneg_right (by linarith) (ha_nonneg k)
      have hsq : (a (k + 1)) ^ 2 ≤ γ ^ 2 * (a k) ^ 2 := by
        rw [← mul_pow]
        exact sq_le_sq' (by linarith [ha_nonneg (k + 1), mul_nonneg hγ_nonneg (ha_nonneg k)]) hak1
      have hγsq : γ ^ 2 ≤ γ := by nlinarith
      calc
        (a (k + 1)) ^ 2 ≤ γ ^ 2 * (a k) ^ 2 := hsq
        _ ≤ γ * (a k) ^ 2 := mul_le_mul_of_nonneg_right hγsq (sq_nonneg _)
        _ ≤ γ * (γ ^ k * (a 0) ^ 2) := mul_le_mul_of_nonneg_left hih hγ_nonneg
        _ = γ ^ (k + 1) * (a 0) ^ 2 := by ring
  have hstage2_step : ∀ k ≤ Ktilde,
      a (k + 1) ≤
        Real.exp (-(2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2)))) * a k := by
    intro k hk
    have hv_le : ∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * b l ≤
        β2 ^ (k + 1) / (1 - β2) * A := by
      calc
        ∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * b l
          ≤ ∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * (γ ^ l * (C0 * (a 0) ^ 2)) := by
            refine Finset.sum_le_sum fun l hl ↦
              mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ2_pos.le _)
            have hleK : l ≤ Ktilde := by have := Finset.mem_range.mp hl; omega
            have h1l := hstage1 l (hleK.trans (Nat.le_succ Ktilde))
            calc
              b l ≤ C0 * (a l) ^ 2 := hb_le l hleK
              _ ≤ C0 * (γ ^ l * (a 0) ^ 2) := mul_le_mul_of_nonneg_left h1l hC0
              _ = γ ^ l * (C0 * (a 0) ^ 2) := by ring
        _ = (∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * γ ^ l) * (C0 * (a 0) ^ 2) := by
            simp_rw [← mul_assoc]
            rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]
        _ ≤ (β2 ^ (k + 1) / (β2 - γ)) * A :=
            mul_le_mul (geom_mixed_sum_le hγ_nonneg hγ_lt_β2 k) ha0
              (mul_nonneg hC0 (sq_nonneg _)) (div_nonneg (pow_nonneg hβ2_pos.le _)
                (sub_pos.mpr hγ_lt_β2).le)
        _ = β2 ^ (k + 1) / (1 - β2) * A := by rw [hβ2_sub_γ]
    have hM_le : M * (delta k) ^ 2 ≤ β2 ^ (k + 1) / (1 - β2) * A := by
      rw [hdelta_sq k]
      have hpow_le : β2 ^ k ≤ 2 * β2 ^ (k + 1) := by
        rw [pow_succ']; linarith [mul_le_mul_of_nonneg_right hβ2_half (pow_nonneg hβ2_pos.le k)]
      calc
        M * (β2 ^ k / (2 * (1 - β2))) ≤ A * (2 * β2 ^ (k + 1) / (2 * (1 - β2))) := by
          gcongr
        _ = β2 ^ (k + 1) / (1 - β2) * A := by ring
    have hden_le : (∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * b l) + M * (delta k) ^ 2 ≤
        2 * β2 ^ (k + 1) / (1 - β2) * A := by
      calc
        _ ≤ β2 ^ (k + 1) / (1 - β2) * A + β2 ^ (k + 1) / (1 - β2) * A := add_le_add hv_le hM_le
        _ = 2 * β2 ^ (k + 1) / (1 - β2) * A := by ring
    have hrpow_pos : 0 < β2 ^ (-(((k : ℝ) + 1) / 2)) := Real.rpow_pos_of_pos hβ2_pos _
    have hsqrt_le : Real.sqrt ((∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * b l) +
        M * (delta k) ^ 2) ≤
        Real.sqrt (2 * A) / (Real.sqrt (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2))) := by
      have hrew : 2 * β2 ^ (k + 1) / (1 - β2) * A =
          (2 * A) / ((1 - β2) * (β2 ^ (-(((k : ℝ) + 1) / 2))) ^ 2) := by
        rw [← Real.rpow_natCast β2 (k + 1), ← Real.rpow_natCast (β2 ^ (-(((k : ℝ) + 1) / 2))) 2,
          ← Real.rpow_mul hβ2_pos.le]
        push_cast
        rw [show (-(((k : ℝ) + 1) / 2)) * 2 = -((k : ℝ) + 1) by ring,
          Real.rpow_neg hβ2_pos.le]
        have h1 : β2 ^ ((k : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos hβ2_pos _).ne'
        have h2 : 1 - β2 ≠ 0 := h1sub_pos.ne'
        field_simp
      rw [hrew] at hden_le
      have hsq : Real.sqrt ((1 - β2) * (β2 ^ (-(((k : ℝ) + 1) / 2))) ^ 2) =
          Real.sqrt (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2)) := by
        rw [Real.sqrt_mul h1sub_pos.le, Real.sqrt_sq hrpow_pos.le]
      rw [← hsq, ← Real.sqrt_div (by positivity)]
      exact Real.sqrt_le_sqrt hden_le
    have hden_sqrt_pos : 0 < Real.sqrt ((∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * b l) +
        M * (delta k) ^ 2) := Real.sqrt_pos.mpr (hden_pos k hk)
    have hdiv_ge : 2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2)) ≤
        c / Real.sqrt ((∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * b l) +
          M * (delta k) ^ 2) := by
      have hleft : 2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2)) =
          c / (Real.sqrt (2 * A) / (Real.sqrt (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2)))) := by
        rw [← hratio_eq]
        have h1 : Real.sqrt (1 - β2) ≠ 0 := (Real.sqrt_pos.mpr h1sub_pos).ne'
        have h2 : Real.sqrt (2 * A) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp
      rw [hleft]
      exact div_le_div_of_nonneg_left hc.le hden_sqrt_pos hsqrt_le
    have hexp : 1 - 2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2)) ≤
        Real.exp (-(2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2)))) := by
      linarith [Real.add_one_le_exp (-(2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2))))]
    calc
      a (k + 1) ≤ (1 - c / Real.sqrt ((∑ l ∈ Finset.range (k + 1), β2 ^ (k - l) * b l) +
          M * (delta k) ^ 2)) * a k := hrec k hk
      _ ≤ (1 - 2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2))) * a k :=
          mul_le_mul_of_nonneg_right (by linarith) (ha_nonneg k)
      _ ≤ Real.exp (-(2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1) / 2)))) * a k :=
          mul_le_mul_of_nonneg_right hexp (ha_nonneg k)
  have hfold : ∀ k ≤ Ktilde,
      a (k + 1) ≤ Real.exp (-(2 * (1 - β2) *
        ∑ l ∈ Finset.range (k + 1), (β2 ^ (-(1 / 2 : ℝ))) ^ (l + 1))) * a 0 := by
    intro k hk
    induction k with
    | zero =>
      have h0 := hstage2_step 0 hk
      simpa using h0
    | succ k ih =>
      have hk' : k ≤ Ktilde := Nat.le_of_succ_le hk
      have hstep := hstage2_step (k + 1) hk
      have hih := ih hk'
      have hrpow_eq : β2 ^ (-(((k : ℝ) + 1 + 1) / 2)) =
          (β2 ^ (-(1 / 2 : ℝ))) ^ (k + 1 + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hβ2_pos.le]
        congr 1; push_cast; ring
      calc
        a (k + 2) ≤ Real.exp (-(2 * (1 - β2) * β2 ^ (-(((k : ℝ) + 1 + 1) / 2)))) * a (k + 1) :=
            by simpa using hstep
        _ ≤ Real.exp (-(2 * (1 - β2) * (β2 ^ (-(1 / 2 : ℝ))) ^ (k + 1 + 1))) *
              (Real.exp (-(2 * (1 - β2) *
                ∑ l ∈ Finset.range (k + 1), (β2 ^ (-(1 / 2 : ℝ))) ^ (l + 1))) * a 0) := by
            rw [hrpow_eq]
            exact mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
        _ = Real.exp (-(2 * (1 - β2) *
              ∑ l ∈ Finset.range (k + 2), (β2 ^ (-(1 / 2 : ℝ))) ^ (l + 1))) * a 0 := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2
            rw [← neg_add, ← mul_add, add_comm]
            conv_rhs => rw [show k + 2 = (k + 1) + 1 from rfl, Finset.sum_range_succ]
  intro k hk
  have hb := rpow_neg_half_geom_bound hβ2_pos hβ2_lt_one k
  exact (hfold k hk).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith)) (ha_nonneg 0))

end ScalarDecay

end Papers.arxiv_2402_07114
