module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Nonconvex
   Optimization under Minimal Continuity Assumption", arXiv:2405.03233,
   https://arxiv.org/abs/2405.03233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic Sequence, Power, and Recurrence Estimates for IPDS-ADMM

Elementary inner-product identities, relaxed affine combination norm-squared bounds, real-power
difference and partial-sum estimates, linear contraction recurrences, and the concave quadratic
step-parameter lower bound used in the global convergence analysis of IPDS-ADMM.

## Main declarations

- `Papers.arxiv_2405_03233.pythagoras_three`, `Papers.arxiv_2405_03233.pythagoras_two`:
  three-point and two-point Pythagoras identities in real inner product spaces.
- `Papers.arxiv_2405_03233.sigma1`, `Papers.arxiv_2405_03233.sigma2`,
  `Papers.arxiv_2405_03233.relaxed_combination_norm_sq_le`: relaxation constants and norm-squared
  bound for `bPlus = σ • a + (1 - σ) • b` with `σ ∈ (0, 2)`.
- `Papers.arxiv_2405_03233.rpow_succ_sub_one_div_ge`,
  `Papers.arxiv_2405_03233.rpow_succ_sub_le`,
  `Papers.arxiv_2405_03233.rpow_succ_sub_le_one`,
  `Papers.arxiv_2405_03233.sum_rpow_rel_diff_sq_le`,
  `Papers.arxiv_2405_03233.summable_rpow_rel_diff_sq`,
  `Papers.arxiv_2405_03233.tsum_rpow_rel_diff_sq_le`,
  `Papers.arxiv_2405_03233.sum_rpow_neg_bounds`: real-power difference, partial-sum, and series
  bounds.
- `Papers.arxiv_2405_03233.sigma3`, `Papers.arxiv_2405_03233.contraction_recurrence_le`,
  `Papers.arxiv_2405_03233.contraction_recurrence_sup_le`: linear contraction recurrence bounds.
- `Papers.arxiv_2405_03233.biQuadObj`, `Papers.arxiv_2405_03233.biThetaBar`,
  `Papers.arxiv_2405_03233.bi_ratio_bounds`,
  `Papers.arxiv_2405_03233.biQuadObj_biThetaBar_ge`: concave quadratic lower bound for the
  bijective step-size rule.

## Source correspondence

Formalizes Appendix A.3 of Ganzhao Yuan, *ADMM for Nonconvex Optimization under Minimal Continuity
Assumption* (`arXiv:2405.03233`, `arxiv.tex`):
- `\label{lemma:relation}` (lines 1542–1548): `pythagoras_three`, `pythagoras_two`.
- `\label{useful:lemma:1}` (lines 1598–1633): `sigma1`, `sigma2`,
  `relaxed_combination_norm_sq_le`.
- `\label{lemma:qtqt}` (lines 1695–1719): `rpow_succ_sub_one_div_ge`.
- `\label{eq:two:two:before}` (lines 1732–1744): `rpow_succ_sub_le`, `rpow_succ_sub_le_one`.
- `\label{eq:two:two}` (lines 1746–1759): `sum_rpow_rel_diff_sq_le`, `summable_rpow_rel_diff_sq`,
  `tsum_rpow_rel_diff_sq_le`.
- `\label{eq:lp:function:sum:upperbound}` (lines 1763–1781): `sum_rpow_neg_bounds`.
- `\label{lemma:et1:Psi}` (lines 1787–1817): `sigma3`, `contraction_recurrence_le`,
  `contraction_recurrence_sup_le`.
- `\label{lemma:ftheta}` (lines 1820–1847): `biQuadObj`, `biThetaBar`, `bi_ratio_bounds`,
  `biQuadObj_biThetaBar_ge`.
-/

public section

open Real
open scoped InnerProductSpace

namespace Papers.arxiv_2405_03233

/-! ### Pythagoras Relations -/

section Pythagoras

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Three-point Pythagoras identity in a real inner product space:
`(1 / 2) * ‖a - b‖ ^ 2 - (1 / 2) * ‖c - b‖ ^ 2 = (1 / 2) * ‖a - c‖ ^ 2 + ⟪b - c, c - a⟫_ℝ`. -/
theorem pythagoras_three (a b c : E) :
    (1 / 2 : ℝ) * ‖a - b‖ ^ 2 - (1 / 2 : ℝ) * ‖c - b‖ ^ 2 =
      (1 / 2 : ℝ) * ‖a - c‖ ^ 2 + ⟪b - c, c - a⟫_ℝ := by
  have hsub : a - b = (a - c) - (b - c) := by abel
  have hnorm : ‖a - b‖ ^ 2 = ‖a - c‖ ^ 2 - 2 * ⟪a - c, b - c⟫_ℝ + ‖b - c‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real]
  have hcb : ‖c - b‖ ^ 2 = ‖b - c‖ ^ 2 := by rw [norm_sub_rev]
  have hinner : ⟪b - c, c - a⟫_ℝ = -⟪a - c, b - c⟫_ℝ := by
    rw [real_inner_comm, show c - a = -(a - c) by abel, inner_neg_left]
  linarith

/-- Two-point Pythagoras identity in a real inner product space:
`(1 / 2) * ‖b‖ ^ 2 - (1 / 2) * ‖c - b‖ ^ 2 = (1 / 2) * ‖c‖ ^ 2 + ⟪b - c, c⟫_ℝ`. -/
theorem pythagoras_two (b c : E) :
    (1 / 2 : ℝ) * ‖b‖ ^ 2 - (1 / 2) * ‖c - b‖ ^ 2 =
      (1 / 2 : ℝ) * ‖c‖ ^ 2 + ⟪b - c, c⟫_ℝ := by
  simpa only [zero_sub, sub_zero, norm_neg] using pythagoras_three (0 : E) b c

end Pythagoras

/-! ### Relaxed Combination Norm-Squared Bound -/

section RelaxedCombination

/-- First weight constant `σ₁(σ) = σ / (1 - |1 - σ|) ^ 2` for a relaxation parameter `σ`. -/
noncomputable def sigma1 (σ : ℝ) : ℝ := σ / (1 - |1 - σ|) ^ 2

/-- Second weight constant `σ₂(σ) = |1 - σ| / (σ * (1 - |1 - σ|))` for a relaxation
parameter `σ`. -/
noncomputable def sigma2 (σ : ℝ) : ℝ := |1 - σ| / (σ * (1 - |1 - σ|))

theorem sigma1_def (σ : ℝ) : sigma1 σ = σ / (1 - |1 - σ|) ^ 2 := Eq.symm rfl

theorem sigma2_def (σ : ℝ) : sigma2 σ = |1 - σ| / (σ * (1 - |1 - σ|)) := Eq.symm rfl

private lemma abs_one_sub_lt_one {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 2) : |1 - σ| < 1 := by
  rw [abs_lt]
  constructor <;> linarith [hσ.1, hσ.2]

private lemma one_sub_abs_one_sub_pos {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 2) :
    0 < 1 - |1 - σ| := by
  linarith [abs_one_sub_lt_one hσ]

/-- Positivity of `sigma1 σ` for `σ ∈ (0, 2)`. -/
theorem sigma1_pos {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 2) : 0 < sigma1 σ := by
  rw [sigma1_def]
  have h1 : 0 < 1 - |1 - σ| := one_sub_abs_one_sub_pos hσ
  have hσ0 : 0 < σ := hσ.1
  positivity

/-- Nonnegativity of `sigma2 σ` for `σ ∈ (0, 2)`. -/
theorem sigma2_nonneg {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 2) : 0 ≤ sigma2 σ := by
  rw [sigma2_def]
  have h1 : 0 < 1 - |1 - σ| := one_sub_abs_one_sub_pos hσ
  have hσ0 : 0 < σ := hσ.1
  positivity

/-- For `σ ∈ (0, 1)`, `sigma1 σ` simplifies to `1 / σ`. -/
theorem sigma1_of_lt_one {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) : sigma1 σ = 1 / σ := by
  rw [sigma1_def]
  have habs : |1 - σ| = 1 - σ := abs_of_pos (by linarith [hσ.2])
  have hden : 1 - |1 - σ| = σ := by linarith
  rw [hden]
  have hσ0 : σ ≠ 0 := ne_of_gt hσ.1
  field_simp

@[simp, grind =]
theorem sigma1_one : sigma1 1 = 1 := by rw [sigma1_def]; norm_num

@[simp, grind =]
theorem sigma2_one : sigma2 1 = 0 := by rw [sigma2_def]; norm_num

/-- Norm-squared bound for a relaxed affine combination `bPlus = σ • a + (1 - σ) • b` with
`σ ∈ (0, 2)` in a real seminormed space. -/
theorem relaxed_combination_norm_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 2) {a b bPlus : E}
    (hbPlus : bPlus = σ • a + (1 - σ) • b) :
    (1 / σ) * ‖bPlus‖ ^ 2 ≤ sigma1 σ * ‖a‖ ^ 2 + sigma2 σ * (‖b‖ ^ 2 - ‖bPlus‖ ^ 2) := by
  have hσ0 : 0 < σ := hσ.1
  have h1pos : 0 < 1 - |1 - σ| := one_sub_abs_one_sub_pos hσ
  by_cases hσ1 : σ = 1
  · subst hσ1
    simp only [sigma1_one, sigma2_one, one_div_one, one_mul, zero_mul, add_zero, sub_self,
      zero_smul, one_smul] at hbPlus ⊢
    rw [hbPlus]
  · have hα_pos : 0 < |1 - σ| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hσ1))
    set α : ℝ := |1 - σ|
    set β : ℝ := 1 - α
    have hβ_pos : 0 < β := h1pos
    have hα_ne : α ≠ 0 := ne_of_gt hα_pos
    have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
    have hdecomp : bPlus = β • ((σ / β) • a) + α • (((1 - σ) / α) • b) := by
      rw [hbPlus, smul_smul, smul_smul, mul_div_cancel₀ _ hβ_ne, mul_div_cancel₀ _ hα_ne]
    have htri : ‖bPlus‖ ≤ β * ‖(σ / β) • a‖ + α * ‖((1 - σ) / α) • b‖ := by
      rw [hdecomp]
      calc ‖β • ((σ / β) • a) + α • (((1 - σ) / α) • b)‖
          ≤ ‖β • ((σ / β) • a)‖ + ‖α • (((1 - σ) / α) • b)‖ := norm_add_le _ _
        _ = β * ‖(σ / β) • a‖ + α * ‖((1 - σ) / α) • b‖ := by
            rw [norm_smul β, norm_smul α, Real.norm_of_nonneg (le_of_lt hβ_pos),
              Real.norm_of_nonneg (le_of_lt hα_pos)]
    have hsq : ‖bPlus‖ ^ 2 ≤ β * ‖(σ / β) • a‖ ^ 2 + α * ‖((1 - σ) / α) • b‖ ^ 2 := by
      set u : ℝ := ‖(σ / β) • a‖
      set v : ℝ := ‖((1 - σ) / α) • b‖
      have hnonneg : 0 ≤ ‖bPlus‖ := norm_nonneg _
      have hsq1 : ‖bPlus‖ ^ 2 ≤ (β * u + α * v) ^ 2 := by nlinarith
      have hconv : (β * u + α * v) ^ 2 ≤ β * u ^ 2 + α * v ^ 2 := by
        have hdiff : β * u ^ 2 + α * v ^ 2 - (β * u + α * v) ^ 2 = α * β * (u - v) ^ 2 := by
          have : β = 1 - α := rfl
          rw [this]
          ring
        have hprod : 0 ≤ α * β * (u - v) ^ 2 := by positivity
        linarith
      exact hsq1.trans hconv
    have hnorm_a : ‖(σ / β) • a‖ ^ 2 = (σ / β) ^ 2 * ‖a‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hnorm_b : ‖((1 - σ) / α) • b‖ ^ 2 = ‖b‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, sq_abs,
        div_self (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hσ1))), one_mul]
    rw [hnorm_a, hnorm_b] at hsq
    have hstep1 : β * ‖bPlus‖ ^ 2 ≤ (σ ^ 2 / β) * ‖a‖ ^ 2 + α * (‖b‖ ^ 2 - ‖bPlus‖ ^ 2) := by
      have h1 : β * ((σ / β) ^ 2 * ‖a‖ ^ 2) = (σ ^ 2 / β) * ‖a‖ ^ 2 := by field_simp
      have h2 : β = 1 - α := rfl
      linarith
    have hden_pos : 0 < σ * β := mul_pos hσ0 hβ_pos
    have hdiv := div_le_div_of_nonneg_right hstep1 (le_of_lt hden_pos)
    rw [sigma1_def, sigma2_def]
    have hlhs : β * ‖bPlus‖ ^ 2 / (σ * β) = (1 / σ) * ‖bPlus‖ ^ 2 := by field_simp
    have hrhs : ((σ ^ 2 / β) * ‖a‖ ^ 2 + α * (‖b‖ ^ 2 - ‖bPlus‖ ^ 2)) / (σ * β) =
        σ / (1 - |1 - σ|) ^ 2 * ‖a‖ ^ 2 +
          |1 - σ| / (σ * (1 - |1 - σ|)) * (‖b‖ ^ 2 - ‖bPlus‖ ^ 2) := by
      change ((σ ^ 2 / β) * ‖a‖ ^ 2 + α * (‖b‖ ^ 2 - ‖bPlus‖ ^ 2)) / (σ * β) =
        σ / β ^ 2 * ‖a‖ ^ 2 + α / (σ * β) * (‖b‖ ^ 2 - ‖bPlus‖ ^ 2)
      field_simp
    linarith

end RelaxedCombination

/-! ### Real-Power Inequalities and Series Bounds -/

section RealPowerBounds

private lemma two_rpow_ge_linear {q : ℝ} (hq : 0 ≤ q) : q / 2 + 1 ≤ (2 : ℝ) ^ q := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        have he1 : Real.exp ((2 : ℕ) * (1 / 2 : ℝ)) = Real.exp 1 := by
          congr 1
          norm_num
        rw [he1]
        exact le_trans Real.exp_one_lt_three.le (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) h1
  have h2q : (2 : ℝ) ^ q = Real.exp (q * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2q]
  calc q / 2 + 1
      = q * (1 / 2) + 1 := by ring
    _ ≤ q * Real.log 2 + 1 := by nlinarith
    _ ≤ Real.exp (q * Real.log 2) := by linarith [Real.add_one_le_exp (q * Real.log 2)]

/-- Lower bound `(1 / 2) * t ^ q ≤ (1 / q) * (t + 1) ^ q - 1 / q` for `t ≥ 1` and `q ∈ (0, 1)`. -/
theorem rpow_succ_sub_one_div_ge {t q : ℝ} (ht : 1 ≤ t) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (1 / 2 : ℝ) * t ^ q ≤ (1 / q) * (t + 1) ^ q - 1 / q := by
  have hq0 : 0 < q := hq.1
  set h : ℝ → ℝ := fun x ↦ (x + 1) ^ q - 1 - (q / 2) * x ^ q
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ),
      HasDerivAt h (q * (x + 1) ^ (q - 1) - (q / 2) * (q * x ^ (q - 1))) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hx1 : 0 < x + 1 := by linarith
    have hd1 : HasDerivAt (fun y : ℝ ↦ (y + 1) ^ q) (q * (x + 1) ^ (q - 1)) x := by
      have hd_raw := ((hasDerivAt_id x).add_const (1 : ℝ)).rpow_const (p := q)
        (Or.inl (ne_of_gt hx1))
      simpa only [id_eq, one_mul] using hd_raw
    have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ q) (q * x ^ (q - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx0))
    exact (hd1.sub_const 1).sub (hd2.const_mul (q / 2))
  have hderiv_nonneg : ∀ x ∈ Set.Ici (1 : ℝ),
      0 ≤ q * (x + 1) ^ (q - 1) - (q / 2) * (q * x ^ (q - 1)) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hxq : 0 < x ^ (q - 1) := Real.rpow_pos_of_pos hx0 (q - 1)
    have hratio_le : (x + 1) / x ≤ 2 := by
      rw [div_le_iff₀ hx0]
      linarith [show (1 : ℝ) ≤ x from hx]
    have hratio_pos : 0 < (x + 1) / x := by positivity
    have hpow_ge : (2 : ℝ) ^ (q - 1) ≤ ((x + 1) / x) ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos hratio_pos hratio_le (by linarith [hq.2])
    have h2q : (q / 2 + 1) / 2 ≤ (2 : ℝ) ^ (q - 1) := by
      have h1 : (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ q / 2 := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      rw [h1]
      linarith [two_rpow_ge_linear (le_of_lt hq0)]
    have hcomb : q / 2 ≤ ((x + 1) / x) ^ (q - 1) := by
      have : q / 2 ≤ (q / 2 + 1) / 2 := by linarith [hq.2]
      exact this.trans (h2q.trans hpow_ge)
    have hmul : ((x + 1) / x) ^ (q - 1) * x ^ (q - 1) = (x + 1) ^ (q - 1) := by
      rw [← Real.mul_rpow (le_of_lt hratio_pos) (le_of_lt hx0), div_mul_cancel₀ _ (ne_of_gt hx0)]
    have hineq : (q / 2) * x ^ (q - 1) ≤ (x + 1) ^ (q - 1) := by
      rw [← hmul]
      exact mul_le_mul_of_nonneg_right hcomb (le_of_lt hxq)
    have hq_mul := mul_le_mul_of_nonneg_left hineq (le_of_lt hq0)
    linarith
  have hmono : MonotoneOn h (Set.Ici 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hderiv x (interior_subset hx)).deriv]
        exact hderiv_nonneg x (interior_subset hx))
  have h1_nonneg : 0 ≤ h 1 := by
    simp only [h, Real.one_rpow, mul_one]
    have : (1 : ℝ) + 1 = 2 := by norm_num
    rw [this]
    linarith [two_rpow_ge_linear (le_of_lt hq0)]
  have ht_nonneg : 0 ≤ h t := h1_nonneg.trans (hmono (Set.mem_Ici.mpr (le_refl 1)) ht ht)
  have hmul : (q / 2) * t ^ q ≤ (t + 1) ^ q - 1 := by
    dsimp only [h] at ht_nonneg
    linarith
  have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hq0)
  have hlhs : (q / 2) * t ^ q / q = (1 / 2 : ℝ) * t ^ q := by field_simp
  have hrhs : ((t + 1) ^ q - 1) / q = (1 / q) * (t + 1) ^ q - 1 / q := by field_simp
  linarith

/-- Concavity upper bound `(t + 1) ^ p - t ^ p ≤ p * t ^ (p - 1)` for `p ∈ (0, 1)` and `t ≥ 1`. -/
theorem rpow_succ_sub_le {p t : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ht : 1 ≤ t) :
    (t + 1) ^ p - t ^ p ≤ p * t ^ (p - 1) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Icc t (t + 1)) := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ht0 hx.1)
    exact (Real.continuousAt_rpow_const x p (Or.inl hx0)).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo t (t + 1),
      HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x := fun x hx ↦
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_trans ht0 hx.1)))
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ p)
    (fun y ↦ p * y ^ (p - 1)) (by linarith : t < t + 1) hcont hderiv
  have hc_ge : t ≤ c := le_of_lt hc.1
  have hpow : c ^ (p - 1) ≤ t ^ (p - 1) :=
    Real.rpow_le_rpow_of_nonpos ht0 hc_ge (by linarith [hp.2])
  have hslope : ((t + 1) ^ p - t ^ p) / (t + 1 - t) = (t + 1) ^ p - t ^ p := by ring
  rw [hslope] at hmv
  rw [← hmv]
  exact mul_le_mul_of_nonneg_left hpow (le_of_lt hp.1)

/-- Subadditivity bound `(t + 1) ^ p - t ^ p ≤ 1` for `p ∈ (0, 1)` and `t ≥ 0`. -/
theorem rpow_succ_sub_le_one {p t : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ht : 0 ≤ t) :
    (t + 1) ^ p - t ^ p ≤ 1 := by
  have hsub := Real.rpow_add_le_add_rpow ht (zero_le_one : (0 : ℝ) ≤ 1)
    (le_of_lt hp.1) (le_of_lt hp.2)
  rw [Real.one_rpow] at hsub
  linarith

private lemma sum_Icc_one_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), f k = f (n + 1) + ∑ k ∈ Finset.Icc 1 n, f k := by
  have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotmem]

private lemma sum_inv_sq_le_two_sub_inv (T : ℕ) (hT : 1 ≤ T) :
    ∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (T : ℝ) := by
  induction T with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
      norm_num
    | succ m =>
      have hih := ih (by omega)
      rw [sum_Icc_one_succ]
      have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have htele : (1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 1 + 1 : ℕ) : ℝ) := by
        have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        rw [div_sub_div _ _ (ne_of_gt hm_pos) (by linarith : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

/-- Partial-sum bound `∑_{k=1}^T 1 / k ^ 2 ≤ 2`. -/
theorem sum_inv_sq_le_two (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  cases T with
  | zero => simp
  | succ n =>
    have h := sum_inv_sq_le_two_sub_inv (n + 1) (by omega)
    have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma rpow_rel_diff_sq_le_inv_sq {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hk : 1 ≤ k) :
    ((((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (k : ℝ) ^ p) ^ 2 ≤ 1 / (k : ℝ) ^ 2 := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_real
  have hnum_nonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p := by
    have : (k : ℝ) ^ p ≤ ((k + 1 : ℕ) : ℝ) ^ p :=
      Real.rpow_le_rpow (le_of_lt hk_pos) (by push_cast; linarith) (le_of_lt hp.1)
    linarith
  have hnum_le : ((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p ≤ p * (k : ℝ) ^ (p - 1) := by
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact rpow_succ_sub_le hp hk_real
  have hnum_le' : ((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p ≤ (k : ℝ) ^ (p - 1) := by
    have hpow_pos : 0 < (k : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hk_pos _
    have : p * (k : ℝ) ^ (p - 1) ≤ 1 * (k : ℝ) ^ (p - 1) :=
      mul_le_mul_of_nonneg_right (le_of_lt hp.2) (le_of_lt hpow_pos)
    linarith
  have hden_pos : 0 < (k : ℝ) ^ p := Real.rpow_pos_of_pos hk_pos p
  have hfrac_nonneg : 0 ≤ (((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (k : ℝ) ^ p :=
    div_nonneg hnum_nonneg (le_of_lt hden_pos)
  have hfrac_le : (((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (k : ℝ) ^ p ≤ 1 / (k : ℝ) := by
    calc (((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (k : ℝ) ^ p
        ≤ (k : ℝ) ^ (p - 1) / (k : ℝ) ^ p :=
          div_le_div_of_nonneg_right hnum_le' (le_of_lt hden_pos)
      _ = 1 / (k : ℝ) := by
          rw [Real.rpow_sub hk_pos, Real.rpow_one]
          field_simp [ne_of_gt hden_pos, ne_of_gt hk_pos]
  calc ((((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (k : ℝ) ^ p) ^ 2
      ≤ (1 / (k : ℝ)) ^ 2 := by nlinarith
    _ = 1 / (k : ℝ) ^ 2 := by ring

/-- Partial-sum bound `∑_{t=1}^T (((t + 1) ^ p - t ^ p) / t ^ p) ^ 2 ≤ 2` for `p ∈ (0, 1)`. -/
theorem sum_rpow_rel_diff_sq_le {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, ((((t + 1 : ℕ) : ℝ) ^ p - (t : ℝ) ^ p) / (t : ℝ) ^ p) ^ 2 ≤ 2 := by
  calc ∑ t ∈ Finset.Icc 1 T, ((((t + 1 : ℕ) : ℝ) ^ p - (t : ℝ) ^ p) / (t : ℝ) ^ p) ^ 2
      ≤ ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) ^ 2 :=
        Finset.sum_le_sum (fun t ht ↦ rpow_rel_diff_sq_le_inv_sq hp (Finset.mem_Icc.mp ht).1)
    _ ≤ 2 := sum_inv_sq_le_two T

/-- Index-shifting identity `∑_{t=0}^{n-1} f (t + 1) = ∑_{t=1}^n f t`. -/
theorem sum_range_shift_eq_Icc (f : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, f (t + 1) = ∑ t ∈ Finset.Icc 1 n, f t := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, sum_Icc_one_succ, add_comm]

/-- Summability of `((((t + 2) : ℝ) ^ p - ((t + 1) : ℝ) ^ p) / ((t + 1) : ℝ) ^ p) ^ 2` for
`p ∈ (0, 1)`. -/
theorem summable_rpow_rel_diff_sq {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun t : ℕ ↦
      ((((t + 2 : ℕ) : ℝ) ^ p - ((t + 1 : ℕ) : ℝ) ^ p) / ((t + 1 : ℕ) : ℝ) ^ p) ^ 2) := by
  refine summable_of_sum_range_le (c := 2) (fun t ↦ sq_nonneg _) (fun n ↦ ?_)
  have hshift := sum_range_shift_eq_Icc
    (fun k : ℕ ↦ ((((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (k : ℝ) ^ p) ^ 2) n
  exact hshift.le.trans (sum_rpow_rel_diff_sq_le hp n)

/-- Infinite-series bound
`∑' t, ((((t + 2) : ℝ) ^ p - ((t + 1) : ℝ) ^ p) / ((t + 1) : ℝ) ^ p) ^ 2 ≤ 2` for `p ∈ (0, 1)`. -/
theorem tsum_rpow_rel_diff_sq_le {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∑' t : ℕ, ((((t + 2 : ℕ) : ℝ) ^ p - ((t + 1 : ℕ) : ℝ) ^ p) / ((t + 1 : ℕ) : ℝ) ^ p) ^ 2 ≤
      2 := by
  refine Real.tsum_le_of_sum_range_le (fun t ↦ sq_nonneg _) (fun n ↦ ?_)
  have hshift := sum_range_shift_eq_Icc
    (fun k : ℕ ↦ ((((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (k : ℝ) ^ p) ^ 2) n
  exact hshift.le.trans (sum_rpow_rel_diff_sq_le hp n)

private lemma rpow_one_sub_step_bounds {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ (1 - p) / (1 - p) - (k : ℝ) ^ (1 - p) / (1 - p) ≤ (k : ℝ) ^ (-p) ∧
      ((k + 1 : ℕ) : ℝ) ^ (-p) ≤
        ((k + 1 : ℕ) : ℝ) ^ (1 - p) / (1 - p) - (k : ℝ) ^ (1 - p) / (1 - p) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_real
  have h1p_pos : 0 < 1 - p := by linarith [hp.2]
  set g : ℝ → ℝ := fun x ↦ x ^ (1 - p) / (1 - p)
  have hcont : ContinuousOn g (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hk_pos hx.1
    exact ((Real.continuousAt_rpow_const x (1 - p) (Or.inl (ne_of_gt hx_pos))).div_const
      (1 - p)).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1), HasDerivAt g (x ^ (-p)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hk_pos hx.1
    have hd := (Real.hasDerivAt_rpow_const (p := 1 - p)
      (Or.inl (ne_of_gt hx_pos))).div_const (1 - p)
    have hsimp : (1 - p) * x ^ (1 - p - 1) / (1 - p) = x ^ (-p) := by
      rw [mul_div_cancel_left₀ _ (ne_of_gt h1p_pos)]
      congr 1
      ring
    rwa [hsimp] at hd
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ x ^ (-p))
    (by linarith : (k : ℝ) < (k : ℝ) + 1) hcont hderiv
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hslope : (g ((k : ℝ) + 1) - g (k : ℝ)) / ((k : ℝ) + 1 - (k : ℝ)) =
      ((k + 1 : ℕ) : ℝ) ^ (1 - p) / (1 - p) - (k : ℝ) ^ (1 - p) / (1 - p) := by
    rw [hcast]
    simp only [g, add_sub_cancel_left, div_one]
  rw [hslope] at hmv
  rw [← hmv]
  have hc_pos : 0 < c := lt_trans hk_pos hc.1
  constructor
  · exact Real.rpow_le_rpow_of_nonpos hk_pos (le_of_lt hc.1) (by linarith [hp.1])
  · rw [hcast]
    exact Real.rpow_le_rpow_of_nonpos hc_pos (le_of_lt hc.2) (by linarith [hp.1])

private lemma sum_rpow_neg_lower_tele {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ T : ℕ, 1 ≤ T →
      ((T + 1 : ℕ) : ℝ) ^ (1 - p) / (1 - p) - 1 / (1 - p) ≤
        ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-p) := by
  intro T hT
  induction T with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
      have h := (rpow_one_sub_step_bounds hp (le_refl 1)).1
      simpa only [Nat.cast_one, Real.one_rpow] using h
    | succ m =>
      have hih := ih (by omega)
      rw [sum_Icc_one_succ]
      have hstep := (rpow_one_sub_step_bounds hp (show 1 ≤ m + 1 + 1 by omega)).1
      linarith

private lemma sum_rpow_neg_upper_tele {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ T : ℕ, 1 ≤ T →
      ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-p) ≤
        1 + ((T : ℝ) ^ (1 - p) / (1 - p) - 1 / (1 - p)) := by
  intro T hT
  induction T with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
        Real.one_rpow]
      linarith
    | succ m =>
      have hih := ih (by omega)
      rw [sum_Icc_one_succ]
      have hstep := (rpow_one_sub_step_bounds hp (show 1 ≤ m + 1 by omega)).2
      linarith

/-- Two-sided integral-comparison bounds for `∑_{t=1}^T t ^ (-p)` with `p ∈ (0, 1)` and `T ≥ 1`. -/
theorem sum_rpow_neg_bounds {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {T : ℕ} (hT : 1 ≤ T) :
    (1 / 2 : ℝ) * (T : ℝ) ^ (1 - p) ≤ ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-p) ∧
      ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-p) ≤ (T : ℝ) ^ (1 - p) / (1 - p) := by
  have h1p_pos : 0 < 1 - p := by linarith [hp.2]
  have h1p_mem : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlower_tele := sum_rpow_neg_lower_tele hp T hT
  have hupper_tele := sum_rpow_neg_upper_tele hp T hT
  constructor
  · have hqt := rpow_succ_sub_one_div_ge hT_real h1p_mem
    have hcast : ((T + 1 : ℕ) : ℝ) = (T : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hlower_tele
    have heq : (1 / (1 - p)) * ((T : ℝ) + 1) ^ (1 - p) - 1 / (1 - p) =
        ((T : ℝ) + 1) ^ (1 - p) / (1 - p) - 1 / (1 - p) := by ring
    linarith
  · have hdiff : 1 - 1 / (1 - p) ≤ 0 := by
      rw [sub_nonpos, one_le_div h1p_pos]
      linarith [hp.1]
    linarith

end RealPowerBounds

/-! ### Linear Contraction Recurrence -/

section ContractionRecurrence

/-- Contraction amplification constant `σ₃(σ) = σ / (1 - |1 - σ|)` for a relaxation
parameter `σ`. -/
noncomputable def sigma3 (σ : ℝ) : ℝ := σ / (1 - |1 - σ|)

theorem sigma3_def (σ : ℝ) : sigma3 σ = σ / (1 - |1 - σ|) := Eq.symm rfl

/-- For `σ ∈ (0, 2)`, the constant `sigma3 σ` is at least `1`. -/
theorem one_le_sigma3 {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 2) : 1 ≤ sigma3 σ := by
  rw [sigma3_def, one_le_div (one_sub_abs_one_sub_pos hσ)]
  by_cases h : σ ≤ 1
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_neg (by linarith)]; linarith

private lemma contraction_recurrence_aux {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 2)
    {e p : ℕ → ℝ} {M : ℝ} (hrec : ∀ t ≥ 1, e (t + 1) - |1 - σ| * e t ≤ σ * p t) :
    ∀ n : ℕ, (∀ i ∈ Finset.Icc 1 n, p i ≤ M) →
      e (n + 1) ≤ |1 - σ| ^ n * e 1 + sigma3 σ * (1 - |1 - σ| ^ n) * M := by
  have hσ0 : 0 < σ := hσ.1
  have hα_nonneg : 0 ≤ |1 - σ| := abs_nonneg _
  have h1pos : 0 < 1 - |1 - σ| := one_sub_abs_one_sub_pos hσ
  intro n
  induction n with
  | zero => intro _; simp
  | succ k ih =>
    intro hp_le
    have hih := ih (fun i hi ↦ hp_le i (by simp only [Finset.mem_Icc] at hi ⊢; omega))
    have hstep := hrec (k + 1) (by omega)
    have hpk : p (k + 1) ≤ M := hp_le (k + 1) (by simp)
    have hmul := mul_le_mul_of_nonneg_left hih hα_nonneg
    have hσp : σ * p (k + 1) ≤ σ * M := mul_le_mul_of_nonneg_left hpk (le_of_lt hσ0)
    have hcoef : |1 - σ| * (sigma3 σ * (1 - |1 - σ| ^ k)) + σ =
        sigma3 σ * (1 - |1 - σ| ^ (k + 1)) := by
      rw [sigma3_def, pow_succ']; field_simp [ne_of_gt h1pos]; ring
    have hpow : |1 - σ| * |1 - σ| ^ k = |1 - σ| ^ (k + 1) := by rw [pow_succ']
    calc e (k + 1 + 1)
        ≤ |1 - σ| * e (k + 1) + σ * p (k + 1) := by linarith
      _ ≤ |1 - σ| * (|1 - σ| ^ k * e 1 + sigma3 σ * (1 - |1 - σ| ^ k) * M) + σ * M := by linarith
      _ = |1 - σ| ^ (k + 1) * e 1 + sigma3 σ * (1 - |1 - σ| ^ (k + 1)) * M := by
          rw [← hcoef, ← hpow]; ring

/-- Uniform upper bound for a linear contraction recurrence `e (t + 1) - |1 - σ| * e t ≤ σ * p t`
with `σ ∈ (0, 2)`, `0 ≤ e 1`, `0 ≤ M`, and `p i ≤ M` on `1 ≤ i ≤ t - 1`. -/
theorem contraction_recurrence_le {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 2)
    {e p : ℕ → ℝ} {M : ℝ} (he1 : 0 ≤ e 1) (hM : 0 ≤ M)
    (hrec : ∀ t ≥ 1, e (t + 1) - |1 - σ| * e t ≤ σ * p t)
    {t : ℕ} (ht : 1 ≤ t) (hp_le : ∀ i ∈ Finset.Icc 1 (t - 1), p i ≤ M) :
    e t ≤ e 1 + sigma3 σ * M := by
  have haux := contraction_recurrence_aux hσ hrec (t - 1) hp_le
  have ht_eq : t - 1 + 1 = t := by omega
  rw [ht_eq] at haux
  have hα_nonneg : 0 ≤ |1 - σ| := abs_nonneg _
  have hα_le_one : |1 - σ| ≤ 1 := le_of_lt (abs_one_sub_lt_one hσ)
  have hpow_nonneg : 0 ≤ |1 - σ| ^ (t - 1) := pow_nonneg hα_nonneg _
  have hpow_le_one : |1 - σ| ^ (t - 1) ≤ 1 := pow_le_one₀ hα_nonneg hα_le_one
  have hs3_nonneg : 0 ≤ sigma3 σ := le_trans zero_le_one (one_le_sigma3 hσ)
  have hterm1 : |1 - σ| ^ (t - 1) * e 1 ≤ e 1 := by nlinarith
  have hterm2 : sigma3 σ * (1 - |1 - σ| ^ (t - 1)) * M ≤ sigma3 σ * M := by
    have : 1 - |1 - σ| ^ (t - 1) ≤ 1 := by linarith
    have : sigma3 σ * (1 - |1 - σ| ^ (t - 1)) ≤ sigma3 σ * 1 :=
      mul_le_mul_of_nonneg_left this hs3_nonneg
    nlinarith
  linarith

/-- Running-maximum form of the linear contraction recurrence bound for `t ≥ 2` and
nonnegative forcing terms `p i ≥ 0`. -/
theorem contraction_recurrence_sup_le {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 2)
    {e p : ℕ → ℝ} (he1 : 0 ≤ e 1) (hp_nonneg : ∀ i ≥ 1, 0 ≤ p i)
    (hrec : ∀ t ≥ 1, e (t + 1) - |1 - σ| * e t ≤ σ * p t)
    {t : ℕ} (ht : 2 ≤ t) :
    e t ≤ e 1 + sigma3 σ * (Finset.Icc 1 (t - 1)).sup' (by simp; omega) p := by
  set s : Finset ℕ := Finset.Icc 1 (t - 1)
  have hs : s.Nonempty := by simp [s]; omega
  set M : ℝ := s.sup' hs p
  have h1mem : 1 ∈ s := by simp [s]; omega
  have hM : 0 ≤ M := le_trans (hp_nonneg 1 (le_refl 1)) (Finset.le_sup' p h1mem)
  exact contraction_recurrence_le hσ he1 hM hrec (by omega)
    (fun i hi ↦ Finset.le_sup' p hi)

end ContractionRecurrence

/-! ### Concave Quadratic Lower Bound for Condition `BI` -/

section BiQuadraticBound

/-- Concave quadratic objective `θ - 1 / 2 - ϱ * (δ + θ + θ * δ - 1 / κ) ^ 2` arising in the
bijective step-parameter optimization. -/
noncomputable def biQuadObj (κ δ ϱ θ : ℝ) : ℝ :=
  θ - 1 / 2 - ϱ * (δ + θ + θ * δ - 1 / κ) ^ 2

/-- Maximizer `θ̄ = 1 / (2 * ϱ * (1 + δ) ^ 2) + (1 / κ - δ) / (1 + δ)` of `biQuadObj κ δ ϱ`. -/
noncomputable def biThetaBar (κ δ ϱ : ℝ) : ℝ :=
  1 / (2 * ϱ * (1 + δ) ^ 2) + (1 / κ - δ) / (1 + δ)

theorem biQuadObj_def (κ δ ϱ θ : ℝ) :
    biQuadObj κ δ ϱ θ = θ - 1 / 2 - ϱ * (δ + θ + θ * δ - 1 / κ) ^ 2 := Eq.symm rfl

theorem biThetaBar_def (κ δ ϱ : ℝ) :
    biThetaBar κ δ ϱ = 1 / (2 * ϱ * (1 + δ) ^ 2) + (1 / κ - δ) / (1 + δ) := Eq.symm rfl

/-- Strict bounds `1 / 2 < (1 / κ - δ) / (1 + δ) < 1` for `κ ∈ [1, 2)` and
`δ ∈ (0, (1 / 3) * (2 / κ - 1))`. -/
theorem bi_ratio_bounds {κ δ : ℝ} (hκ : κ ∈ Set.Ico (1 : ℝ) 2)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / κ - 1))) :
    1 / 2 < (1 / κ - δ) / (1 + δ) ∧ (1 / κ - δ) / (1 + δ) < 1 := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ.1
  have h1δ_pos : 0 < 1 + δ := by linarith [hδ.1]
  have h1κ_le : 1 / κ ≤ 1 := by
    rw [div_le_one hκ_pos]
    exact hκ.1
  constructor
  · rw [lt_div_iff₀ h1δ_pos]
    have hδ_lt : 3 * δ < 2 / κ - 1 := by linarith [hδ.2]
    have : 2 / κ = 2 * (1 / κ) := by ring
    linarith
  · rw [div_lt_one h1δ_pos]
    linarith [hδ.1]

/-- Lower bound `1 / (8 * ϱ) ≤ biQuadObj κ δ ϱ (biThetaBar κ δ ϱ)` for `κ ∈ [1, 2)`,
`δ ∈ (0, (1 / 3) * (2 / κ - 1))`, and `0 < ϱ`. -/
theorem biQuadObj_biThetaBar_ge {κ δ ϱ : ℝ} (hκ : κ ∈ Set.Ico (1 : ℝ) 2)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / κ - 1))) (hϱ : 0 < ϱ) :
    1 / (8 * ϱ) ≤ biQuadObj κ δ ϱ (biThetaBar κ δ ϱ) := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ.1
  have h1δ_pos : 0 < 1 + δ := by linarith [hδ.1]
  have h1δ_ne : 1 + δ ≠ 0 := ne_of_gt h1δ_pos
  have hϱ_ne : ϱ ≠ 0 := ne_of_gt hϱ
  have hratio := (bi_ratio_bounds hκ hδ).1
  have hδ_le_third : δ ≤ 1 / 3 := by
    have h2κ : 2 / κ ≤ 2 := by rw [div_le_iff₀ hκ_pos]; linarith [hκ.1]
    linarith [hδ.2]
  have heval : biQuadObj κ δ ϱ (biThetaBar κ δ ϱ) =
      1 / (4 * (1 + δ) ^ 2 * ϱ) + ((1 / κ - δ) / (1 + δ) - 1 / 2) := by
    rw [biQuadObj_def, biThetaBar_def]; field_simp [h1δ_ne, hϱ_ne]; ring
  rw [heval]
  have hden_le : 4 * (1 + δ) ^ 2 * ϱ ≤ 8 * ϱ := by
    have hsq : (1 + δ) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := by nlinarith [hδ.1, hδ_le_third]
    nlinarith
  have hfrac_ge : 1 / (8 * ϱ) ≤ 1 / (4 * (1 + δ) ^ 2 * ϱ) :=
    one_div_le_one_div_of_le (by positivity) hden_le
  linarith

end BiQuadraticBound

end Papers.arxiv_2405_03233

end
