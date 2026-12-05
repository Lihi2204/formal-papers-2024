module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Milićević, "Good bounds for sets
   lacking skew corners", arXiv:2404.07180, https://arxiv.org/abs/2404.07180v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07180.DensityIncrementSteps

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quantitative Parameter-Scaling Bounds for Proposition 11

This module establishes the explicit parameter-scaling estimates needed to assemble
`density_increment_sub` (Proposition 11) in Luka Milićević's paper *Good bounds for sets lacking
skew corners* (`arXiv:2404.07180v1`) under standard Lean axioms:

1. **`mu0_nonneg_and_small`**: verifies `0 ≤ μ₀` and `24 * d * μ₀ ≤ 1 / 1000` for
   `μ₀ = (α * δ / (2 * d)) ^ (densIncConst * (Real.log (2 * δ⁻¹)) ^ 2)`.
2. **`exists_isRegular_dilate_band`**: extracts a regular dilate `ρ ∈ [target / 2, target]` of any
   Bohr set `B`.
3. **`dense_smallness_params`**: derives all intermediate bounds on `r`, `r' = 64 * r`, `κ`, `μ`,
   and `ν` required across Steps 1–6 and the smallness transfer `μ₀ ≤ μ`.
4. **`final_rank_and_radius_bounds`**: packages the resulting rank increment `d'` and radius lower
   bound `B.radius * exp (-d') / (2 * d) ^ d' ≤ B'.radius` in terms of `densIncConst`.

## Main declarations

* `Papers.arxiv_2404_07180.mu0_nonneg_and_small`
* `Papers.arxiv_2404_07180.exists_isRegular_dilate_band`
* `Papers.arxiv_2404_07180.dense_smallness_params`
* `Papers.arxiv_2404_07180.final_rank_and_radius_bounds`

## Source correspondence

* Section 3, Proposition 11 (`main.tex` lines 437–446, 466–473, 488–496, 640–641, 710–713).

## Formalization Notes

None in this file.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07180

section ScalingHelpers

private lemma natExp {m : ℕ} (hm : 32 ≤ m) :
    2 ^ 21 * m ^ 2 ≤ 2 ^ m ∧ 400 * (m + 1) ≤ 2 ^ m := by
  have h : ∀ k : ℕ, 2 ^ 21 * (k + 32) ^ 2 ≤ 2 ^ (k + 32) ∧ 400 * (k + 33) ≤ 2 ^ (k + 32) := by
    intro k; induction k with
    | zero => decide
    | succ n ih =>
      rw [show n + 1 + 32 = (n + 32) + 1 by omega, pow_succ']
      exact ⟨(Nat.mul_le_mul_left _ (by nlinarith : (n + 32 + 1) ^ 2 ≤ 2 * (n + 32) ^ 2)).trans
        (by omega), by omega⟩
  simpa [Nat.sub_add_cancel hm, show m - 32 + 33 = m + 1 by omega] using h (m - 32)

private lemma bPowDen {b d : ℝ} (hb0 : 0 ≤ b) (hd1 : 1 ≤ d) (hb : b ≤ 1 / (2 * d))
    {k : ℕ} (hk : 1 ≤ k) {C : ℝ} (hC0 : 0 < C) (hC : C ≤ (2 : ℝ) ^ k) : b ^ k ≤ 1 / (C * d) :=
  ((pow_le_pow_left₀ hb0 hb k).trans_eq (one_div_pow _ _)).trans (one_div_le_one_div_of_le
    (by positivity) ((mul_le_mul hC (by simpa using pow_le_pow_right₀ hd1 hk)
      (by linarith) (by positivity)).trans_eq (mul_pow 2 d k).symm))

/-- Nonnegativity and smallness `24 * d * μ₀ ≤ 1 / 1000` for the initial parameter `μ₀`. -/
theorem mu0_nonneg_and_small {d : ℕ} (hd : 1 ≤ d) {α δ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let μ₀ := (α * δ / (2 * (d : ℝ))) ^ (densIncConst * (Real.log (2 * δ⁻¹)) ^ 2)
    0 ≤ μ₀ ∧ 24 * (d : ℝ) * μ₀ ≤ 1 / 1000 := by
  intro μ₀; have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; let b := α * δ / (2 * (d : ℝ))
  have hb0 : 0 < b := div_pos (mul_pos hα0 hδ0) (by linarith)
  have hb_ub : b ≤ 1 / (2 * (d : ℝ)) := div_le_div_of_nonneg_right (by nlinarith) (by linarith)
  have hLδ : 11 / 16 ≤ Real.log (2 * δ⁻¹) := log_two_ge_eleven_sixteenths.trans
    (Real.log_le_log zero_lt_two ((le_mul_inv_iff₀ hδ0).mpr (by linarith)))
  have hC := (by norm_num : (80 : ℝ) ≤ (2 : ℝ) ^ 7).trans (pow_le_densIncConst (by decide))
  have hμ₀_le : μ₀ ≤ b ^ 20 := (Real.rpow_le_rpow_of_exponent_ge hb0
    (hb_ub.trans (div_le_one_of_le₀ (by linarith) (by linarith)))
    (by nlinarith : (20 : ℝ) ≤ _)).trans_eq
    (by rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  have hb20 := bPowDen hb0.le hd1 hb_ub (by decide) (by norm_num : (0 : ℝ) < 2 ^ 20) le_rfl
  refine ⟨(Real.rpow_pos_of_pos hb0 _).le,
    (mul_le_mul_of_nonneg_left (hμ₀_le.trans hb20) (by positivity)).trans ?_⟩
  rw [show 24 * (d : ℝ) * (1 / ((2 : ℝ) ^ 20 * d)) = 24 / (2 : ℝ) ^ 20 by
    field_simp [show (d : ℝ) ≠ 0 by linarith]]; norm_num

private lemma bPowBd {d : ℕ} (hd : 1 ≤ d) {α δ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ((α * δ) / (2 * (d : ℝ))) ^ 4 ≤ (α ^ 4 * δ) / 16 ∧
      ((α * δ) / (2 * (d : ℝ))) ^ 6 ≤ (α ^ 4 * δ) / 64 := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hb4 : ((α * δ) / (2 * (d : ℝ))) ^ 4 ≤ (α ^ 4 * δ) / 16 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
    exact mul_le_mul ((by ring : (α * δ) ^ 4 = (α ^ 4 * δ) * δ ^ 3).trans_le
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hδ0.le hδ1)))
      ((by norm_num : (16 : ℝ) = (2 * 1) ^ 4).trans_le (by gcongr)) (by norm_num) (by positivity)
  have hb2 : ((α * δ) / (2 * (d : ℝ))) ^ 2 ≤ 1 / 4 :=
    (pow_le_pow_left₀ (by positivity) (div_le_div₀ zero_le_one (by nlinarith) zero_lt_two
      (by linarith)) 2).trans_eq (by norm_num)
  exact ⟨hb4, ((by ring : ((α * δ) / (2 * (d : ℝ))) ^ 6 = ((α * δ) / (2 * (d : ℝ))) ^ 4 *
    ((α * δ) / (2 * (d : ℝ))) ^ 2).trans_le (mul_le_mul hb4 hb2 (by positivity)
      (by positivity))).trans_eq (by ring)⟩

private lemma monoC {u v : ℝ} (hu : 11 / 16 ≤ u) (hv : 11 / 16 ≤ v)
    (huv : 1 ≤ u * v) {a b : ℕ} (ha : a ≤ 8) (hb : b ≤ 8) :
    u ^ a * v ^ b ≤ (2 : ℝ) ^ ((8 - a) + (8 - b)) * (u ^ densIncConst * v ^ densIncConst) := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hstep : ∀ {x : ℝ} {k : ℕ}, 11 / 16 ≤ x → k ≤ 8 → x ^ k ≤ (2 : ℝ) ^ (8 - k) * x ^ 8 :=
    fun {x k} hx hk ↦ ((by rw [one_pow, mul_one] : x ^ k = x ^ k * 1 ^ (8 - k)).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one
        (by linarith only [hx] : (1 : ℝ) ≤ 2 * x) _) (by positivity))).trans_eq
      (by rw [mul_pow, ← mul_assoc, mul_comm (x ^ k), mul_assoc, ← pow_add, Nat.add_sub_of_le hk])
  have hpow8 : (u * v) ^ 8 ≤ u ^ densIncConst * v ^ densIncConst := by
    rw [← Real.mul_rpow hu0.le hv0.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le huv (by
      simpa using (by norm_num : (8 : ℝ) ≤ (2 : ℝ) ^ 3).trans (pow_le_densIncConst (by decide)))
  exact ((mul_le_mul (hstep hu ha) (hstep hv hb) (by positivity) (by positivity)).trans_eq
    (by rw [pow_add, mul_pow]; ring)).trans (mul_le_mul_of_nonneg_left hpow8 (by positivity))

private lemma ceilLe {x M : ℝ} (hx : x ≤ M) (hM : 0 ≤ M) : (⌈x⌉₊ : ℝ) ≤ M + 1 := by
  rcases le_or_gt x 0 with hnp | hp
  · rw [Nat.ceil_eq_zero.mpr hnp, Nat.cast_zero]; linarith
  · exact (Nat.ceil_lt_add_one hp.le).le.trans (by linarith)

/-- Existence of a regular Bohr dilate `B.dilate ρ` with `(1 / 2) * target ≤ ρ ≤ target`. -/
theorem exists_isRegular_dilate_band {N : ℕ} [NeZero N] (B : BohrSet N) {target : ℝ}
    (ht : 0 < target) :
    ∃ ρ : ℝ, (B.dilate ρ).IsRegular ∧ (1 / 2 : ℝ) * target ≤ ρ ∧ ρ ≤ target := by
  obtain ⟨θ, ⟨hθ_lb, hθ_ub⟩, hreg⟩ := BohrSet.exists_isRegular_dilate (B.dilate target)
  refine ⟨θ * target, ?_, by nlinarith only [hθ_lb, ht], by nlinarith only [hθ_ub, ht]⟩
  rwa [← B.dilate_dilate ht.le (by linarith only [hθ_lb])]

private lemma scLog {δ δ₂ δ_reg : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hlog2 : 11 / 16 ≤ Real.log 2) (hδ₂_lb : (8 / 9 : ℝ) * δ ≤ δ₂) (hδ_reg_lb : δ₂ ≤ δ_reg)
    {r_half r r' M_reg : ℕ}
    (hr_half : r_half = ⌈Real.log (2 * ((8 / 9 : ℝ) * δ)⁻¹) / Real.log 2⌉₊ + 2 ^ 16)
    (hr : r = 2 * r_half) (hr' : r' = 64 * r)
    (hM_reg : M_reg = ⌈Real.log (2 / δ₂) / Real.log (1 + (2 : ℝ) ^ (-14 : ℤ))⌉₊ + 1) :
    Even r ∧ 2 ^ 17 ≤ r ∧ 2 ^ 23 ≤ r' ∧ Real.log (2 * δ_reg⁻¹) / Real.log 2 ≤ (r : ℝ) ∧
    (r : ℝ) ≤ (2 : ℝ) ^ 19 * Real.log (2 * δ⁻¹) ∧
    ((M_reg + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 17 * Real.log (2 * δ⁻¹) := by
  let Lδ := Real.log (2 * δ⁻¹)
  have h2_le : Real.log 2 ≤ Lδ :=
    Real.log_le_log zero_lt_two ((le_mul_inv_iff₀ hδ0).mpr (by linarith only [hδ1]))
  have hLδ_ge : 11 / 16 ≤ Lδ := hlog2.trans h2_le
  have hδ₂0 : 0 < δ₂ := (by positivity : 0 < (8 / 9 : ℝ) * δ).trans_le hδ₂_lb
  have hδ_reg_ge : (8 / 9 : ℝ) * δ ≤ δ_reg := hδ₂_lb.trans hδ_reg_lb
  have hδ_reg0 : 0 < δ_reg := (by positivity : 0 < (8 / 9 : ℝ) * δ).trans_le hδ_reg_ge
  have hlog_le2 : ∀ {x : ℝ}, 0 < x → x ≤ 4 / δ → Real.log x ≤ 2 * Lδ := fun hx hle ↦ by
    have h4 : 4 / δ = 2 * (2 * δ⁻¹) := by rw [div_eq_mul_inv]; ring
    linarith only [(Real.log_le_log hx (hle.trans_eq h4)).trans_eq
      (Real.log_mul zero_lt_two.ne' (by positivity)), h2_le]
  have hr_ub : (r : ℝ) ≤ (2 : ℝ) ^ 19 * Lδ := by
    have h94 := hlog_le2 (x := 2 * ((8 / 9 : ℝ) * δ)⁻¹) (by positivity)
      (by rw [mul_inv, show (4 : ℝ) / δ = 4 * δ⁻¹ by ring]; nlinarith [inv_pos.mpr hδ0])
    have hdiv : Real.log (2 * ((8 / 9 : ℝ) * δ)⁻¹) / Real.log 2 ≤ 4 * Lδ :=
      (div_le_iff₀ (by linarith only [hlog2])).mpr (by nlinarith only [h94, hlog2, hLδ_ge])
    have hceil := ceilLe hdiv (by linarith only [hLδ_ge])
    rw [hr, hr_half]; push_cast; nlinarith only [hceil, hLδ_ge]
  have hM_ub : ((M_reg + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 17 * Lδ := by
    have hlog_c2 : (2 : ℝ) ^ (-15 : ℤ) ≤ Real.log (1 + (2 : ℝ) ^ (-14 : ℤ)) := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 + (2 : ℝ) ^ (-14 : ℤ))⁻¹)
      rw [Real.log_inv] at h1
      exact (by norm_num : (2 : ℝ) ^ (-15 : ℤ) ≤ 1 - (1 + (2 : ℝ) ^ (-14 : ℤ))⁻¹).trans
        (by linarith)
    have hle : 2 / δ₂ ≤ 4 / δ := by rw [div_le_div_iff₀ hδ₂0 hδ0]; linarith
    have hdiv : Real.log (2 / δ₂) / Real.log (1 + (2 : ℝ) ^ (-14 : ℤ)) ≤ (2 : ℝ) ^ 16 * Lδ :=
      (div_le_iff₀ (by positivity)).mpr ((hlog_le2 (by positivity) hle).trans ((by norm_num; ring :
        2 * Lδ = (2 : ℝ) ^ 16 * Lδ * (2 : ℝ) ^ (-15 : ℤ)).trans_le
        (mul_le_mul_of_nonneg_left hlog_c2 (by positivity))))
    have hceil := ceilLe hdiv (by linarith only [hLδ_ge])
    rw [hM_reg]; push_cast; linarith only [hceil, hLδ_ge]
  have hr_log : Real.log (2 * δ_reg⁻¹) / Real.log 2 ≤ (r : ℝ) := by
    have h1 : Real.log (2 * δ_reg⁻¹) / Real.log 2 ≤ (r_half : ℝ) :=
      (div_le_div_of_nonneg_right (Real.log_le_log (mul_pos zero_lt_two (inv_pos.mpr hδ_reg0))
        (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hδ_reg_ge) zero_le_two))
        (Real.log_pos one_lt_two).le).trans
        (by rw [hr_half]; push_cast; exact (Nat.le_ceil _).trans (by linarith))
    exact h1.trans (by rw [hr]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) r_half])
  exact ⟨⟨r_half, by omega⟩, by omega, by omega, hr_log, hr_ub, hM_ub⟩

private lemma scKM {d : ℕ} (hd : 1 ≤ d) {α δ δ₂ δ_reg lam μ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδ₂_lb : (8 / 9 : ℝ) * δ ≤ δ₂)
    (hδ_reg_lb : δ₂ ≤ δ_reg) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {r : ℕ} (hr_ge17 : 2 ^ 17 ≤ r)
    {κ : ℝ} (hκ : κ = ((α * δ) / (2 * (d : ℝ))) ^ (385 * r))
    (hμ_lb : κ * lam ≤ μ) (hμ_ub : μ ≤ 2 * κ * lam) :
    0 < κ ∧ κ ≤ 1 ∧ 0 < μ ∧ μ ≤ 1 ∧
    2 * κ ≤ (1 / ((2 : ℝ) ^ 20 * (r : ℝ) ^ 2 * d)) * ((α ^ 4 * δ) / 64) ^ (64 * r) ∧
    (d : ℝ) * μ ≤ (2 : ℝ) ^ (-31 : ℤ) * (α ^ 8 * δ_reg ^ 2 * lam) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; let b := (α * δ) / (2 * (d : ℝ))
  have hb0 : 0 < b := div_pos (mul_pos hα0 hδ0) (by linarith only [hd1])
  have hb_ub : b ≤ 1 / (2 * (d : ℝ)) :=
    div_le_div_of_nonneg_right (by nlinarith only [hα0, hα1, hδ0, hδ1]) (by linarith only [hd1])
  obtain ⟨_, hb6⟩ := bPowBd hd hα0 hα1 hδ0 hδ1
  have hb384 : b ^ (384 * r) ≤ ((α ^ 4 * δ) / 64) ^ (64 * r) := by
    rw [show 384 * r = 6 * (64 * r) by ring, pow_mul]; exact pow_le_pow_left₀ (by positivity) hb6 _
  have hκ_ub : 2 * κ ≤ (1 / ((2 : ℝ) ^ 20 * (r : ℝ) ^ 2 * d)) * ((α ^ 4 * δ) / 64) ^ (64 * r) := by
    have hbr := bPowDen hb0.le hd1 hb_ub (by omega) (by positivity)
      (by exact_mod_cast (natExp (m := r) (by omega)).1 :
        (2 : ℝ) ^ 21 * (r : ℝ) ^ 2 ≤ (2 : ℝ) ^ r)
    rw [hκ, show 385 * r = r + 384 * r by ring, pow_add]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (by simpa only [mul_assoc] using hbr) hb384
      (by positivity) (by positivity)) zero_le_two).trans_eq (by field_simp)
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hbase64_le1 : (α ^ 4 * δ) / 64 ≤ 1 := by
    nlinarith [pow_le_one₀ hα0.le hα1 (n := 4), hδ0, hδ1]
  have hr2_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr (by omega))
  have h2κ_small : 2 * κ ≤ (1 / (2 : ℝ) ^ 32) * α ^ 8 * δ ^ 2 / d :=
    (hκ_ub.trans (mul_le_mul (one_div_le_one_div_of_le (by positivity)
      (by nlinarith [hr2_ge1, hd1] : (2 : ℝ) ^ 20 * d ≤ (2 : ℝ) ^ 20 * (r : ℝ) ^ 2 * d))
      (pow_le_pow_of_le_one (by positivity) hbase64_le1 (by omega : 2 ≤ 64 * r))
      (by positivity) (by positivity))).trans_eq (by ring)
  have hκ_le_half : 2 * κ ≤ 1 := h2κ_small.trans (div_le_one_of_le₀
    (by nlinarith [pow_le_one₀ hα0.le hα1 (n := 8), pow_le_one₀ hδ0.le hδ1 (n := 2), hd1,
      pow_nonneg hα0.le 8, sq_nonneg δ]) (by linarith))
  have hδsq : δ ^ 2 ≤ (81 / 64 : ℝ) * δ_reg ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) (hδ₂_lb.trans hδ_reg_lb) 2
    rw [mul_pow] at this; linarith
  have hd_μ_master : (d : ℝ) * μ ≤ (2 : ℝ) ^ (-31 : ℤ) * (α ^ 8 * δ_reg ^ 2 * lam) :=
    (((mul_le_mul_of_nonneg_left hμ_ub (Nat.cast_nonneg d)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right ((le_div_iff₀' (by positivity)).mp h2κ_small) hlam0.le)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδsq (by positivity)) hlam0.le).trans
        (((by ring : (1 / (2 : ℝ) ^ 32) * α ^ 8 * ((81 / 64 : ℝ) * δ_reg ^ 2) * lam =
          ((81 / 64 : ℝ) / (2 : ℝ) ^ 32) * (α ^ 8 * δ_reg ^ 2 * lam))).trans_le
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))))
  exact ⟨hκ0, by linarith only [hκ_le_half], (mul_pos hκ0 hlam0).trans_le hμ_lb,
    hμ_ub.trans ((mul_le_of_le_one_right (by positivity) hlam1).trans hκ_le_half),
    hκ_ub, hd_μ_master⟩

private lemma scMu {d : ℕ} (hd : 1 ≤ d) {α δ_reg lam μ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ_reg0 : 0 < δ_reg) (hδ_reg1 : δ_reg ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hd_μ_master : (d : ℝ) * μ ≤ (2 : ℝ) ^ (-31 : ℤ) * (α ^ 8 * δ_reg ^ 2 * lam)) :
    μ ≤ (2 : ℝ) ^ (-14 : ℤ) * δ_reg ^ 2 * lam / (200 * (d : ℝ)) ∧
    μ ≤ α ^ 2 * δ_reg ^ 2 / (2000 * (d : ℝ)) ∧
    24 * (d : ℝ) * μ ≤ ((2 : ℝ) ^ (-13 : ℤ) - ((2 : ℝ) ^ (-13 : ℤ)) ^ 2) * α := by
  have h1 : (d : ℝ) * μ ≤ (2 : ℝ) ^ (-31 : ℤ) * (δ_reg ^ 2 * lam) := hd_μ_master.trans <|
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (sq_nonneg δ_reg) (pow_le_one₀ hα0.le hα1)) hlam0.le) (by positivity)
  have h2 : (d : ℝ) * μ ≤ (2 : ℝ) ^ (-31 : ℤ) * (α ^ 2 * δ_reg ^ 2) := hd_μ_master.trans <|
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity) hlam1).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hα0.le hα1 (by decide)) (sq_nonneg _)))
      (by positivity)
  have h3 : (d : ℝ) * μ ≤ (2 : ℝ) ^ (-31 : ℤ) * α := hd_μ_master.trans <|
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity) hlam1).trans
      ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ hδ_reg0.le hδ_reg1)).trans
        (pow_le_of_le_one hα0.le hα1 (by decide)))) (by positivity)
  refine ⟨(le_div_iff₀ (by positivity)).mpr ?_, (le_div_iff₀ (by positivity)).mpr ?_, ?_⟩
  · exact ((by ring : μ * (200 * d) = 200 * ((d : ℝ) * μ)).trans_le
      ((mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 200)).trans <|
        (by ring : 200 * ((2 : ℝ) ^ (-31 : ℤ) * (δ_reg ^ 2 * lam)) =
          (200 * (2 : ℝ) ^ (-31 : ℤ)) * (δ_reg ^ 2 * lam)).trans_le <|
          mul_le_mul_of_nonneg_right (by norm_num : (200 : ℝ) * (2 : ℝ) ^ (-31 : ℤ) ≤
            (2 : ℝ) ^ (-14 : ℤ)) (mul_nonneg (sq_nonneg δ_reg) hlam0.le))).trans_eq (by ring)
  · exact (by ring : μ * (2000 * d) = 2000 * ((d : ℝ) * μ)).trans_le
      ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans <|
        (by ring : 2000 * ((2 : ℝ) ^ (-31 : ℤ) * (α ^ 2 * δ_reg ^ 2)) =
          (2000 * (2 : ℝ) ^ (-31 : ℤ)) * (α ^ 2 * δ_reg ^ 2)).trans_le <|
          mul_le_of_le_one_left (by positivity) (by norm_num))
  · exact (by ring : 24 * (d : ℝ) * μ = 24 * ((d : ℝ) * μ)).trans_le
      ((mul_le_mul_of_nonneg_left h3 (by norm_num)).trans <|
        (by ring : 24 * ((2 : ℝ) ^ (-31 : ℤ) * α) = (24 * (2 : ℝ) ^ (-31 : ℤ)) * α).trans_le <|
          mul_le_mul_of_nonneg_right (by norm_num) hα0.le)

private lemma scNu {d : ℕ} (hd : 1 ≤ d) {α δ δ₂ δ_reg μ ν : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ₂_lb : (8 / 9 : ℝ) * δ ≤ δ₂) (hδ_reg_lb : δ₂ ≤ δ_reg) (hμ0 : 0 < μ)
    {r r' M_reg : ℕ} (hr_ge17 : 2 ^ 17 ≤ r) (hr' : r' = 64 * r)
    (hM_reg : M_reg = ⌈Real.log (2 / δ₂) / Real.log (1 + (2 : ℝ) ^ (-14 : ℤ))⌉₊ + 1)
    (hμ_ge_b : ((α * δ) / (2 * (d : ℝ))) ^ (385 * r * (M_reg + 1)) ≤ μ)
    (hν_lb : (1 / 2 : ℝ) * (((α * δ) / (2 * (d : ℝ))) ^ (5 * r') * μ) ≤ ν)
    (hν_ub : ν ≤ ((α * δ) / (2 * (d : ℝ))) ^ (5 * r') * μ) :
    0 < ν ∧ ν ≤ μ ∧
    ν ≤ (1 / (100 * ((r' : ℝ) + 1) * (d : ℝ))) * ((α ^ 4 * δ_reg) / 8) ^ r' * μ ∧
    200 * (d : ℝ) * (ν / μ) ≤ (2 : ℝ) ^ (-28 : ℤ) * α ^ 5 * δ_reg ∧
    ((α * δ) / (2 * (d : ℝ))) ^ (705 * r * (M_reg + 1)) ≤ ν := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; let b := (α * δ) / (2 * (d : ℝ))
  have hb0 : 0 < b := div_pos (mul_pos hα0 hδ0) (by linarith only [hd1])
  have hb_ub : b ≤ 1 / (2 * (d : ℝ)) :=
    div_le_div_of_nonneg_right (by nlinarith only [hα0, hα1, hδ0, hδ1]) (by linarith only [hd1])
  have hb_half : b ≤ 1 / 2 :=
    hb_ub.trans (div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith))
  have hb1 : b ≤ 1 := hb_half.trans (by norm_num)
  obtain ⟨hb4, _⟩ := bPowBd hd hα0 hα1 hδ0 hδ1
  have hbase16_le1 : (α ^ 4 * δ) / 16 ≤ 1 := by nlinarith [pow_le_one₀ hα0.le hα1 (n := 4)]
  have hν_ub_sift : ν ≤ (1 / (400 * ((r' : ℝ) + 1) * d)) * ((α ^ 4 * δ) / 16) ^ r' * μ := by
    have hbr' := bPowDen hb0.le hd1 hb_ub (by omega) (by positivity)
      (by exact_mod_cast (natExp (m := r') (by omega)).2 :
        400 * ((r' : ℝ) + 1) ≤ (2 : ℝ) ^ r')
    have hb4r' : b ^ (4 * r') ≤ ((α ^ 4 * δ) / 16) ^ r' :=
      (pow_mul b 4 r').trans_le (pow_le_pow_left₀ (pow_nonneg hb0.le 4) hb4 r')
    rw [show 5 * r' = r' + 4 * r' by ring, pow_add] at hν_ub
    exact hν_ub.trans (mul_le_mul_of_nonneg_right (mul_le_mul
      (by simpa only [mul_assoc] using hbr') hb4r' (by positivity) (by positivity)) hμ0.le)
  have hν_le_μ : ν ≤ μ := hν_ub_sift.trans <| mul_le_of_le_one_left hμ0.le <|
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hbase16_le1)).trans
      ((one_div_le_one_div_of_le zero_lt_one (by nlinarith [hd1])).trans_eq one_div_one)
  have hδ_reg_ge : (8 / 9 : ℝ) * δ ≤ δ_reg := hδ₂_lb.trans hδ_reg_lb
  have hδ_reg0 : 0 < δ_reg := (by positivity : 0 < (8 / 9 : ℝ) * δ).trans_le hδ_reg_ge
  have hν_sift : ν ≤ (1 / (100 * ((r' : ℝ) + 1) * d)) * ((α ^ 4 * δ_reg) / 8) ^ r' * μ := by
    have hδ_le : (α ^ 4 * δ) / 16 ≤ (α ^ 4 * δ_reg) / 8 :=
      (by ring : (α ^ 4 * δ) / 16 = (α ^ 4 * ((8 / 9 : ℝ) * δ)) / (128 / 9)).trans_le <|
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hδ_reg_ge (pow_nonneg hα0.le 4))
          (by norm_num) (by norm_num)
    exact hν_ub_sift.trans (mul_le_mul_of_nonneg_right (mul_le_mul (one_div_le_one_div_of_le
      (by positivity) (by have : (0 : ℝ) ≤ r' := Nat.cast_nonneg _; nlinarith [hd1] :
        100 * ((r' : ℝ) + 1) * d ≤ 400 * ((r' : ℝ) + 1) * d))
      (pow_le_pow_left₀ (by positivity) hδ_le r') (by positivity) (by positivity)) hμ0.le)
  have hν_narrow : 200 * (d : ℝ) * (ν / μ) ≤ (2 : ℝ) ^ (-28 : ℤ) * α ^ 5 * δ_reg := by
    have h200 : 200 * (d : ℝ) ≤ 400 * ((r' : ℝ) + 1) * d := by
      have : (0 : ℝ) ≤ r' := Nat.cast_nonneg _; nlinarith [hd1]
    have hdiv : 200 * (d : ℝ) * (ν / μ) ≤ ((α ^ 4 * δ) / 16) ^ r' :=
      ((mul_le_mul_of_nonneg_left ((div_le_iff₀ hμ0).mpr hν_ub_sift) (by positivity)).trans_eq
        (by ring)).trans (mul_le_of_le_one_left (by positivity)
        (div_le_one_of_le₀ h200 (by positivity)))
    have h8 : ((α ^ 4 * δ) / 16) ^ r' ≤ (1 / (2 : ℝ) ^ 32) * (α ^ 32 * δ ^ 8) :=
      (pow_le_pow_of_le_one (by positivity) hbase16_le1 (by omega : 8 ≤ r')).trans_eq (by ring)
    have h1 := (hdiv.trans h8).trans (mul_le_mul_of_nonneg_left (mul_le_mul
      (pow_le_pow_of_le_one hα0.le hα1 (by decide : 5 ≤ 32))
      ((pow_le_pow_of_le_one hδ0.le hδ1 (by decide : 1 ≤ 8)).trans
        (by linarith [hδ_reg_ge] : δ ^ 1 ≤ (9 / 8 : ℝ) * δ_reg))
      (by positivity) (by positivity)) (by norm_num))
    exact h1.trans (((by ring : (1 / (2 : ℝ) ^ 32) * (α ^ 5 * (9 / 8 * δ_reg)) =
      (9 / 8 / (2 : ℝ) ^ 32) * (α ^ 5 * δ_reg)).trans_le <|
      mul_le_mul_of_nonneg_right (by norm_num : (9 / 8 : ℝ) / (2 : ℝ) ^ 32 ≤ (2 : ℝ) ^ (-28 : ℤ))
        (by positivity)).trans_eq (by ring))
  have hν_ge_b : b ^ (705 * r * (M_reg + 1)) ≤ ν := by
    have h5r' : b ^ (5 * r' + 1 + 385 * r * (M_reg + 1)) ≤ ν := by
      rw [pow_add, pow_succ]
      exact ((mul_le_mul ((mul_le_mul_of_nonneg_left hb_half (pow_nonneg hb0.le _)).trans_eq
        (mul_comm _ _)) hμ_ge_b (by positivity) (by positivity)).trans_eq (by ring)).trans hν_lb
    have hM1 : 1 ≤ M_reg := by rw [hM_reg]; omega
    exact (pow_le_pow_of_le_one hb0.le hb1 (by rw [hr']; nlinarith only [hM1, hr_ge17])).trans h5r'
  exact ⟨lt_of_lt_of_le (by positivity) hν_lb, hν_le_μ, hν_sift, hν_narrow, hν_ge_b⟩

/-- Master scaling bundle proving all quantitative inequalities for `r, r', μ, ν, μ₀` in
Proposition 11 (`density_increment_sub`). -/
theorem dense_smallness_params {d : ℕ} (hd : 1 ≤ d) {α δ δ₂ δ_reg lam μ ν : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hlog2 : 11 / 16 ≤ Real.log 2)
    (hδ₂_lb : (8 / 9 : ℝ) * δ ≤ δ₂) (hδ_reg_lb : δ₂ ≤ δ_reg) (hδ_reg1 : δ_reg ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {r_half r r' M_reg i_reg : ℕ}
    (hr_half : r_half = ⌈Real.log (2 * ((8 / 9 : ℝ) * δ)⁻¹) / Real.log 2⌉₊ + 2 ^ 16)
    (hr : r = 2 * r_half) (hr' : r' = 64 * r)
    (hM_reg : M_reg = ⌈Real.log (2 / δ₂) / Real.log (1 + (2 : ℝ) ^ (-14 : ℤ))⌉₊ + 1)
    (hi_le_M : i_reg ≤ M_reg) {κ : ℝ} (hκ : κ = ((α * δ) / (2 * (d : ℝ))) ^ (385 * r))
    (hκ_i_lam : κ ^ i_reg ≤ lam) (hμ_lb : κ * lam ≤ μ) (hμ_ub : μ ≤ 2 * κ * lam)
    (hν_lb : (1 / 2 : ℝ) * (((α * δ) / (2 * (d : ℝ))) ^ (5 * r') * μ) ≤ ν)
    (hν_ub : ν ≤ ((α * δ) / (2 * (d : ℝ))) ^ (5 * r') * μ) :
    Even r ∧ 2 ≤ r ∧ 2 ^ 22 ≤ r' ∧ Real.log (2 * δ_reg⁻¹) / Real.log 2 ≤ (r : ℝ) ∧
    0 < μ ∧ μ ≤ 1 ∧ 0 < ν ∧ ν ≤ μ ∧ μ ≤ (2 : ℝ) ^ (-14 : ℤ) * δ_reg ^ 2 * lam / (200 * (d : ℝ)) ∧
    μ ≤ α ^ 2 * δ_reg ^ 2 / (2000 * (d : ℝ)) ∧
    μ ≤ (1 / (100 * (r : ℝ) ^ 2 * (d : ℝ))) * ((α ^ 2 * δ_reg) / 8) ^ r ∧
    μ ≤ (1 / ((2 : ℝ) ^ 20 * (d : ℝ))) * ((α ^ 4 * δ_reg) / 32) ^ (64 * r) ∧
    24 * (d : ℝ) * μ ≤ ((2 : ℝ) ^ (-13 : ℤ) - ((2 : ℝ) ^ (-13 : ℤ)) ^ 2) * α ∧
    (α * δ / (2 * (d : ℝ))) ^ (densIncConst * (Real.log (2 * δ⁻¹)) ^ 2) ≤ μ ∧
    ν ≤ (1 / (100 * ((r' : ℝ) + 1) * (d : ℝ))) * ((α ^ 4 * δ_reg) / 8) ^ r' * μ ∧
    200 * (d : ℝ) * (ν / μ) ≤ (2 : ℝ) ^ (-28 : ℤ) * α ^ 5 * δ_reg ∧
    ((α * δ) / (2 * (d : ℝ))) ^ (705 * r * (M_reg + 1)) ≤ ν ∧
    (r : ℝ) ≤ (2 : ℝ) ^ 19 * Real.log (2 * δ⁻¹) ∧
    ((M_reg + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 17 * Real.log (2 * δ⁻¹) := by
  obtain ⟨hr_even, hr_ge17, hr'_ge23, hr_log, hr_ub, hM_ub⟩ := scLog hδ0 hδ1
    hlog2 hδ₂_lb hδ_reg_lb hr_half hr hr' hM_reg
  obtain ⟨hκ0, hκ1, hμ0, hμ1, hκ_ub, hd_μ_master⟩ := scKM hd hα0 hα1 hδ0 hδ1
    hδ₂_lb hδ_reg_lb hlam0 hlam1 hr_ge17 hκ hμ_lb hμ_ub
  have hδ_reg_ge : (8 / 9 : ℝ) * δ ≤ δ_reg := hδ₂_lb.trans hδ_reg_lb
  have hδ_reg0 : 0 < δ_reg := (by positivity : 0 < (8 / 9 : ℝ) * δ).trans_le hδ_reg_ge
  obtain ⟨hμ_c₂, hμ_αδ, hμ_col⟩ :=
    scMu hd hα0 hα1 hδ_reg0 hδ_reg1 hlam0 hlam1 hd_μ_master
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; let b := (α * δ) / (2 * (d : ℝ))
  have hb0 : 0 < b := div_pos (mul_pos hα0 hδ0) (by linarith only [hd1])
  have hb1 : b ≤ 1 := (div_le_div_of_nonneg_right (by nlinarith only [hα0, hα1, hδ0, hδ1])
    (by linarith only [hd1])).trans ((div_le_div_of_nonneg_left zero_le_one zero_lt_two
      (by linarith)).trans (by norm_num))
  have hbase64_le1 : (α ^ 4 * δ) / 64 ≤ 1 := by
    nlinarith [pow_le_one₀ hα0.le hα1 (n := 4), hδ0, hδ1]
  have hr2_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr (by omega))
  have hα4δ_reg : (α ^ 4 * δ) / 64 ≤ (α ^ 4 * δ_reg) / 32 := by
    have := mul_le_mul_of_nonneg_left hδ_reg_ge (pow_nonneg hα0.le 4)
    linarith [show α ^ 4 * ((8 / 9 : ℝ) * δ) = (8 / 9 : ℝ) * (α ^ 4 * δ) by ring,
      show (0 : ℝ) ≤ α ^ 4 * δ by positivity]
  have hμ_2κ : μ ≤ 2 * κ := hμ_ub.trans (mul_le_of_le_one_right (by positivity) hlam1)
  have hμ_r : μ ≤ (1 / (100 * (r : ℝ) ^ 2 * d)) * ((α ^ 2 * δ_reg) / 8) ^ r := by
    have h1 : (α ^ 4 * δ_reg) / 32 ≤ (α ^ 2 * δ_reg) / 8 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hα0.le hα1 (by decide)) hδ_reg0.le) (by norm_num) (by norm_num)
    exact (hμ_2κ.trans hκ_ub).trans (mul_le_mul (one_div_le_one_div_of_le (by positivity)
      (by nlinarith [hd1, hr2_ge1] : 100 * (r : ℝ) ^ 2 * d ≤ (2 : ℝ) ^ 20 * (r : ℝ) ^ 2 * d))
      ((pow_le_pow_of_le_one (by positivity) hbase64_le1 (by omega)).trans
        (pow_le_pow_left₀ (by positivity) (hα4δ_reg.trans h1) r)) (by positivity) (by positivity))
  have hμ_unbal : μ ≤ (1 / ((2 : ℝ) ^ 20 * d)) * ((α ^ 4 * δ_reg) / 32) ^ (64 * r) :=
    (hμ_2κ.trans hκ_ub).trans (mul_le_mul (one_div_le_one_div_of_le (by positivity)
      (by nlinarith [hd1, hr2_ge1] : (2 : ℝ) ^ 20 * d ≤ (2 : ℝ) ^ 20 * (r : ℝ) ^ 2 * d))
      (pow_le_pow_left₀ (by positivity) hα4δ_reg _) (by positivity) (by positivity))
  have hμ_ge_b : b ^ (385 * r * (M_reg + 1)) ≤ μ := by
    have h1 := (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hκ0.le hκ1 hi_le_M).trans
      hκ_i_lam) hκ0.le).trans hμ_lb
    rwa [← pow_succ', hκ, ← pow_mul] at h1
  have hμ₀_le_μ : b ^ (densIncConst * (Real.log (2 * δ⁻¹)) ^ 2) ≤ μ := by
    have hC46 := (by norm_num : (385 : ℝ) * (2 : ℝ) ^ 36 ≤ (2 : ℝ) ^ 45).trans
      (pow_le_densIncConst (by decide))
    have hL0 : 0 ≤ Real.log (2 * δ⁻¹) := Real.log_nonneg ((le_mul_inv_iff₀ hδ0).mpr (by linarith))
    have hM0 : (0 : ℝ) ≤ ((M_reg + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hexp_le :
        ((385 * r * (M_reg + 1) : ℕ) : ℝ) ≤ densIncConst * (Real.log (2 * δ⁻¹)) ^ 2 := by
      push_cast; exact ((mul_le_mul (mul_le_mul_of_nonneg_left hr_ub (by norm_num))
        (by exact_mod_cast hM_ub : (M_reg : ℝ) + 1 ≤ (2 : ℝ) ^ 17 * Real.log (2 * δ⁻¹))
        (by exact_mod_cast hM0)
        (mul_nonneg (by positivity) (mul_nonneg (by norm_num) hL0))).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hC46 (sq_nonneg _))
    exact (Real.rpow_le_rpow_of_exponent_ge hb0 hb1 hexp_le).trans
      ((Real.rpow_natCast b _).trans_le hμ_ge_b)
  obtain ⟨hν0, hν_le_μ, hν_sift, hν_narrow, hν_ge_b⟩ := scNu hd hα0 hα1 hδ0 hδ1
    hδ₂_lb hδ_reg_lb hμ0 hr_ge17 hr' hM_reg hμ_ge_b hν_lb hν_ub
  exact ⟨hr_even, by omega, by omega, hr_log, hμ0, hμ1, hν0, hν_le_μ,
    hμ_c₂, hμ_αδ, hμ_r, hμ_unbal, hμ_col, hμ₀_le_μ, hν_sift, hν_narrow, hν_ge_b, hr_ub, hM_ub⟩

/-- Final rank increment and Bohr radius bound for Proposition 11 (`density_increment_sub`). -/
theorem final_rank_and_radius_bounds {d : ℕ} (hd : 1 ≤ d) {α δ ν β γ ρ_B ρ_B' : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hlog2 : 11 / 16 ≤ Real.log 2) (huv : 1 ≤ Real.log (2 * α⁻¹) * Real.log (2 * δ⁻¹))
    (hρ_B0 : 0 ≤ ρ_B) {r r' M_reg d'_ap : ℕ} (hr_pos : 2 ≤ r) (hr' : r' = 64 * r)
    (hr_ub : (r : ℝ) ≤ (2 : ℝ) ^ 19 * Real.log (2 * δ⁻¹))
    (hM_ub : ((M_reg + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 17 * Real.log (2 * δ⁻¹))
    (hν_lb : ((α * δ) / (2 * (d : ℝ))) ^ (705 * r * (M_reg + 1)) ≤ ν) (hd'_ap1 : 1 ≤ d'_ap)
    (hd'_ap_ub : (d'_ap : ℝ) ≤ apConst * ((2 : ℝ) ^ (-12 : ℤ)) ^ (-4 : ℤ) *
      (Real.log (2 * β⁻¹)) ^ 3 * Real.log (2 * γ⁻¹))
    (hβ_lb : (1 / 2 : ℝ) * ((α ^ 4 * δ) / 16) ^ r' ≤ β) (hβ1 : β ≤ 1)
    (hγ_lb : (1 / 2 : ℝ) * ((α ^ 4 * δ) / 16) ^ r' ≤ γ) (hγ1 : γ ≤ 1)
    (hrad : (ν * ρ_B) * (2 : ℝ) ^ (-12 : ℤ) * β / (24 * (d : ℝ) ^ 3 * (d'_ap : ℝ)) ≤ ρ_B') :
    ∃ d' : ℕ, 1 ≤ d' ∧ d'_ap ≤ d' ∧
      (d' : ℝ) ≤ densIncConst * (Real.log (2 * α⁻¹)) ^ densIncConst *
        (Real.log (2 * δ⁻¹)) ^ densIncConst ∧
      ρ_B * Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d' ≤ ρ_B' := by
  set K_ν : ℕ := 705 * r * (M_reg + 1)
  set D_pow : ℕ := K_ν + 4 * r' + 18
  set D_exp : ℕ := ⌈((K_ν + 4 * r' : ℕ) : ℝ) * Real.log ((α * δ)⁻¹)⌉₊ + d'_ap
  set d' : ℕ := D_pow + D_exp
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  let u := Real.log (2 * α⁻¹); let v := Real.log (2 * δ⁻¹)
  have hu_ge : 11 / 16 ≤ u :=
    hlog2.trans (Real.log_le_log zero_lt_two ((le_mul_inv_iff₀ hα0).mpr (by linarith)))
  have hv_ge : 11 / 16 ≤ v :=
    hlog2.trans (Real.log_le_log zero_lt_two ((le_mul_inv_iff₀ hδ0).mpr (by linarith)))
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hd'_ap_le : d'_ap ≤ d' := by dsimp [d', D_exp]; omega
  have hr'_ub : (r' : ℝ) ≤ (2 : ℝ) ^ 25 * v := by rw [hr']; push_cast; linarith only [hr_ub]
  have hK4_ub : ((K_ν + 4 * r' : ℕ) : ℝ) ≤ (2 : ℝ) ^ 47 * v ^ 2 := by
    have hK : (K_ν : ℝ) ≤ (2 : ℝ) ^ 46 * v ^ 2 := by
      dsimp [K_ν]; push_cast
      have hp := (mul_le_mul hr_ub (by exact_mod_cast hM_ub : (M_reg : ℝ) + 1 ≤ (2 : ℝ) ^ 17 * v)
        (by positivity) (by positivity)).trans_eq (by ring :
          (2 : ℝ) ^ 19 * v * ((2 : ℝ) ^ 17 * v) = (2 : ℝ) ^ 36 * v ^ 2)
      nlinarith [hp, (by norm_num : (705 : ℝ) * (2 : ℝ) ^ 36 ≤ (2 : ℝ) ^ 46), sq_nonneg v]
    push_cast; nlinarith [hK, hr'_ub, hv_ge, sq_nonneg v]
  have hsum_le_prod : u + v ≤ 4 * (u * v) := by nlinarith only [hu_ge, hv_ge, huv]
  have hlog_αδ : Real.log ((α * δ)⁻¹) ≤ 4 * (u * v) := by
    have hle : (α * δ)⁻¹ ≤ (2 * α⁻¹) * (2 * δ⁻¹) := by
      rw [mul_inv]; linarith [mul_pos (inv_pos.mpr hα0) (inv_pos.mpr hδ0)]
    exact ((Real.log_le_log (by positivity) hle).trans_eq
      (Real.log_mul (by positivity) (by positivity))).trans hsum_le_prod
  have hlog_βγ : ∀ {θ : ℝ}, (1 / 2 : ℝ) * ((α ^ 4 * δ) / 16) ^ r' ≤ θ → θ ≤ 1 →
      0 < Real.log (2 * θ⁻¹) ∧ Real.log (2 * θ⁻¹) ≤ (2 : ℝ) ^ 30 * u * v ^ 2 := fun {θ} hθ hθ1 ↦ by
    have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ
    refine ⟨Real.log_pos ((lt_mul_inv_iff₀ hθ0).mpr (by linarith only [hθ1])), ?_⟩
    have hinv := inv_anti₀ (by positivity) hθ
    rw [mul_inv, show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num, ← inv_pow, inv_div] at hinv
    have h16 : (16 / (α ^ 4 * δ)) ^ r' ≤ (2 * α⁻¹) ^ (4 * r') * (2 * δ⁻¹) ^ r' := by
      rw [pow_mul, ← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ r'
      rw [show (2 * α⁻¹) ^ 4 * (2 * δ⁻¹) = 32 / (α ^ 4 * δ) by field_simp [hα0.ne', hδ0.ne']; ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hp : (4 : ℝ) ≤ (2 * α⁻¹) ^ 2 := by
      have h2 := (le_mul_inv_iff₀ hα0).mpr (by linarith only [hα1] : 2 * α ≤ 2); nlinarith only [h2]
    have hub_θ : 2 * θ⁻¹ ≤ (2 * α⁻¹) ^ (4 * r' + 2) * (2 * δ⁻¹) ^ r' :=
      ((by linarith [hinv] : 2 * θ⁻¹ ≤ 4 * (16 / (α ^ 4 * δ)) ^ r').trans
        (mul_le_mul hp h16 (by positivity) (by positivity))).trans_eq
        (by rw [← mul_assoc, ← pow_add, add_comm 2])
    have hlog_θ : Real.log (2 * θ⁻¹) ≤ ((4 * r' + 2 : ℕ) : ℝ) * u + (r' : ℝ) * v :=
      (Real.log_le_log (by positivity) hub_θ).trans_eq (by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow])
    have hr'1 : (1 : ℝ) ≤ r' := Nat.one_le_cast.mpr (by omega)
    have h6r : ((4 * r' + 2 : ℕ) : ℝ) * u + (r' : ℝ) * v ≤ 6 * (r' : ℝ) * (u + v) := by
      push_cast; nlinarith only [hr'1, hu0, hv0]
    exact ((hlog_θ.trans h6r).trans (mul_le_mul (mul_le_mul_of_nonneg_left hr'_ub (by norm_num))
      hsum_le_prod (by positivity) (by positivity))).trans (by
      rw [mul_assoc ((2 : ℝ) ^ 30)]
      exact ((by ring : 6 * ((2 : ℝ) ^ 25 * v) * (4 * (u * v)) =
        (6 * (2 : ℝ) ^ 25 * 4) * (u * v ^ 2)).trans_le
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))))
  have hd'_ap_poly : (d'_ap : ℝ) ≤ (2 : ℝ) ^ 212 * (u ^ 4 * v ^ 8) := by
    have ⟨hβp, hβ_log⟩ := hlog_βγ hβ_lb hβ1; have ⟨hγp, hγ_log⟩ := hlog_βγ hγ_lb hγ1
    rw [show apConst * ((2 : ℝ) ^ (-12 : ℤ)) ^ (-4 : ℤ) = (2 : ℝ) ^ 92 by
      rw [apConst_def]; norm_num] at hd'_ap_ub
    exact (hd'_ap_ub.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβp.le
      hβ_log 3) (by positivity)) hγ_log hγp.le (by positivity))).trans_eq (by ring)
  have hd'_ub_final : (d' : ℝ) ≤ densIncConst * u ^ densIncConst * v ^ densIncConst := by
    let P := u ^ densIncConst * v ^ densIncConst
    have hP0 : 0 ≤ P := mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg hv0.le _)
    have hm16 : ∀ {a b : ℕ}, a ≤ 8 → b ≤ 8 → u ^ a * v ^ b ≤ (2 : ℝ) ^ 16 * P := fun ha hb ↦
      (monoC hu_ge hv_ge huv ha hb).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hP0)
    have h1 := by simpa using hm16 (a := 0) (b := 0) (by decide) (by decide)
    have hv2 := by simpa using hm16 (a := 0) (b := 2) (by decide) (by decide)
    have huv3 := by simpa using hm16 (a := 1) (b := 3) (by decide) (by decide)
    have hap := (monoC hu_ge hv_ge huv (a := 4) (b := 8) (by decide)
      (by decide)).trans_eq (by norm_num; rfl)
    have hlog0 : 0 ≤ Real.log ((α * δ)⁻¹) := Real.log_nonneg ((one_le_inv₀
      (mul_pos hα0 hδ0)).mpr (by nlinarith [hα0, hα1, hδ0, hδ1]))
    have hceil := (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg (K_ν + 4 * r')) hlog0)).le
    have hp := mul_le_mul hK4_ub hlog_αδ hlog0 (by positivity)
    have hd'eq : (d' : ℝ) = (((K_ν + 4 * r' : ℕ) : ℝ) + 18) +
        ((⌈((K_ν + 4 * r' : ℕ) : ℝ) * Real.log ((α * δ)⁻¹)⌉₊ : ℝ) + (d'_ap : ℝ)) := by
      dsimp [d', D_pow, D_exp]; push_cast; ring
    have h49 : (2 : ℝ) ^ 47 * v ^ 2 * (4 * (u * v)) = (2 : ℝ) ^ 49 * (u * v ^ 3) := by ring
    have h65 : (2 : ℝ) ^ 63 + (2 : ℝ) ^ 65 + 19 * (2 : ℝ) ^ 16 + (2 : ℝ) ^ 216 ≤ densIncConst := by
      have h63 : (2 : ℝ) ^ 63 ≤ (2 : ℝ) ^ 215 := pow_le_pow_right₀ one_le_two (by decide)
      have h65' : (2 : ℝ) ^ 65 ≤ (2 : ℝ) ^ 215 := pow_le_pow_right₀ one_le_two (by decide)
      have h16 : 19 * (2 : ℝ) ^ 16 ≤ (2 : ℝ) ^ 215 :=
        (mul_le_mul_of_nonneg_right (by norm_num : (19 : ℝ) ≤ 2 ^ 5) (by positivity)).trans
          (by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by decide))
      have h216 : (2 : ℝ) ^ 216 = 2 * (2 : ℝ) ^ 215 := by ring
      have h218 : (2 : ℝ) ^ 218 = 8 * (2 : ℝ) ^ 215 := by ring
      exact (by linarith : (2 : ℝ) ^ 63 + (2 : ℝ) ^ 65 + 19 * (2 : ℝ) ^ 16 + (2 : ℝ) ^ 216 ≤
        (2 : ℝ) ^ 218).trans (pow_le_densIncConst (by decide))
    have hd'_P : (d' : ℝ) ≤
        ((2 : ℝ) ^ 63 + (2 : ℝ) ^ 65 + 19 * (2 : ℝ) ^ 16 + (2 : ℝ) ^ 216) * P := by
      have hm1 := mul_le_mul_of_nonneg_left hv2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 47)
      have hm2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 19)
      have hm3 := mul_le_mul_of_nonneg_left huv3 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 49)
      have hm4 := mul_le_mul_of_nonneg_left hap (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 212)
      linarith only [hd'eq, hK4_ub, hceil, hd'_ap_poly, hp, h49, hm1, hm2, hm3, hm4]
    exact (hd'_P.trans (mul_le_mul_of_nonneg_right h65 hP0)).trans_eq (by ring)
  refine ⟨d', hd'_ap1.trans hd'_ap_le, hd'_ap_le, hd'_ub_final, ?_⟩
  let b := (α * δ) / (2 * (d : ℝ))
  have hb0 : 0 < b := div_pos (mul_pos hα0 hδ0) (by linarith only [hd1])
  obtain ⟨hb4, _⟩ := bPowBd hd hα0 hα1 hδ0 hδ1
  have hβ_ge_b : (1 / 2 : ℝ) * b ^ (4 * r') ≤ β := (mul_le_mul_of_nonneg_left
    ((pow_mul b 4 r').trans_le (pow_le_pow_left₀ (pow_nonneg hb0.le 4) hb4 r')) (by norm_num)).trans
    hβ_lb
  have hd'_pos : (0 : ℝ) < d'_ap := Nat.cast_pos.mpr hd'_ap1
  have hexp_d' : Real.exp (-(d' : ℝ)) ≤ (α * δ) ^ (K_ν + 4 * r') / d'_ap := by
    have h1 := Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr (Nat.le_add_left D_exp D_pow)))
    rw [show -(D_exp : ℝ) = -(⌈((K_ν + 4 * r' : ℕ) : ℝ) * Real.log ((α * δ)⁻¹)⌉₊ : ℝ) +
      (-(d'_ap : ℝ)) by dsimp [D_exp]; push_cast; ring, Real.exp_add] at h1
    have hf1 : Real.exp (-(⌈((K_ν + 4 * r' : ℕ) : ℝ) * Real.log ((α * δ)⁻¹)⌉₊ : ℝ)) ≤
        (α * δ) ^ (K_ν + 4 * r') :=
      (Real.exp_le_exp.mpr (neg_le_neg (Nat.le_ceil _))).trans_eq
        (by rw [Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log (mul_pos hα0 hδ0)])
    have hf2 : Real.exp (-(d'_ap : ℝ)) ≤ 1 / d'_ap := by
      have hlog := (Real.log_le_sub_one_of_pos hd'_pos).trans
        (by linarith only : (d'_ap : ℝ) - 1 ≤ d'_ap)
      have hl : -(d'_ap : ℝ) ≤ Real.log ((d'_ap : ℝ)⁻¹) := by
        rw [Real.log_inv]; linarith only [hlog]
      exact (Real.exp_le_exp.mpr hl).trans_eq (by rw [Real.exp_log (inv_pos.mpr hd'_pos), one_div])
    exact (h1.trans (mul_le_mul hf1 hf2 (Real.exp_nonneg _) (by positivity))).trans_eq
      (div_eq_mul_one_div _ _).symm
  have hpow_d' : (2 * (d : ℝ)) ^ D_pow ≤ (2 * (d : ℝ)) ^ d' :=
    pow_le_pow_right₀ (by linarith only [hd1]) (Nat.le_add_right D_pow D_exp)
  have h18_den : 24 * (d : ℝ) ^ 3 ≤ (2 : ℝ) ^ (-13 : ℤ) * (2 * (d : ℝ)) ^ 18 :=
    (mul_le_mul (by norm_num : (24 : ℝ) ≤ (2 : ℝ) ^ (-13 : ℤ) * (2 : ℝ) ^ 18)
      (pow_le_pow_right₀ hd1 (by decide : 3 ≤ 18)) (by positivity)
      (by positivity)).trans_eq (by rw [mul_pow]; ring)
  have hν0 : 0 ≤ ν := (pow_nonneg hb0.le K_ν).trans hν_lb
  have hβ0 : 0 ≤ β := (by positivity : (0 : ℝ) ≤ (1 / 2) * b ^ (4 * r')).trans hβ_ge_b
  have heq1 : ((α * δ) ^ (K_ν + 4 * r') / d'_ap) / (2 * (d : ℝ)) ^ D_pow =
      b ^ K_ν * b ^ (4 * r') / ((2 * (d : ℝ)) ^ 18 * d'_ap) := by
    dsimp [D_pow, b]; rw [pow_add (2 * (d : ℝ)), pow_add (2 * (d : ℝ)) K_ν, pow_add (α * δ),
      div_pow, div_pow]; field_simp
  have h1 : Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d' ≤
      (ν * (2 * β)) / ((2 * (d : ℝ)) ^ 18 * d'_ap) :=
    ((div_le_div₀ (by positivity) hexp_d' (by positivity) hpow_d').trans_eq heq1).trans
      (by gcongr; linarith only [hβ_ge_b])
  have hinv :
      1 / ((2 * (d : ℝ)) ^ 18 * d'_ap) ≤ (2 : ℝ) ^ (-13 : ℤ) / (24 * (d : ℝ) ^ 3 * d'_ap) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact (mul_le_mul_of_nonneg_right h18_den hd'_pos.le).trans_eq (by ring)
  have h3 := (mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ ν * (2 * β))).trans_eq (by
    rw [show ν * (2 * β) * ((2 : ℝ) ^ (-13 : ℤ) / (24 * (d : ℝ) ^ 3 * d'_ap)) =
      ν * ((2 : ℝ) * (2 : ℝ) ^ (-13 : ℤ)) * β / (24 * (d : ℝ) ^ 3 * d'_ap) by ring,
      (by norm_num : (2 : ℝ) * (2 : ℝ) ^ (-13 : ℤ) = (2 : ℝ) ^ (-12 : ℤ))])
  have h13 : Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d' ≤
      ν * (2 : ℝ) ^ (-12 : ℤ) * β / (24 * (d : ℝ) ^ 3 * d'_ap) :=
    h1.trans ((by ring : (ν * (2 * β)) / ((2 * (d : ℝ)) ^ 18 * d'_ap) =
      (ν * (2 * β)) * (1 / ((2 * (d : ℝ)) ^ 18 * d'_ap))).trans_le h3)
  exact ((by ring : ρ_B * Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d' =
    ρ_B * (Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d')).trans_le
    ((mul_le_mul_of_nonneg_left h13 hρ_B0).trans_eq (by ring))).trans hrad

end ScalingHelpers

end Papers.arxiv_2404_07180
