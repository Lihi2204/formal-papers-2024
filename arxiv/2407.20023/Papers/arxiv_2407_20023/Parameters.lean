module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tingyu Tao, "Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
Zeta Function", arXiv:2407.20023 (v1), https://arxiv.org/abs/2407.20023v1. Original paper
copyright (c) 2024 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2407_20023/README.md. -/

public import Papers.arxiv_2407_20023.Intervals

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Parameter Choices and Numerical Verification for Harper's Moment Bound

Concrete parameter definitions $(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$, decoupled minimal
parameter predicates (`IsHarperLemma1Params`, `IsHarperLemma2Params`) with multiple witnesses, and
verification of all numerical, logarithmic, and geometric-tail constraints used in the moment bound
for $\int_T^{2T} |\zeta(1/2 + it)|^{2k}\,dt$ from Tingyu Tao, *Optimization of the Implicit Constant
for Upper Bounds for Moments of the Riemann Zeta Function* (`arXiv:2407.20023v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_20023`:
- **Chosen parameters**: `taoC1`, `taoC1_def`, `taoC2`, `taoC2_def`, `taoC3`, `taoC3_def`.
- **Derived Harper parameters**: `harperC4`, `harperC4_def`, `harperParamB`, `harperParamB_def`,
  `harperParamA`, `harperParamA_def`, `harperParamB_ge_220_of_ge_twenty`.
- **Exact parameter verifications**: `one_lt_taoC1`, `half_lt_taoC3_lt_one`, `taoC2_lt_paper`,
  `log_taoC1_lt_half`, `harperC4_tao_eq`, `harperParamB_tao_eq`, `two_mul_harperParamB_lt_taoC2`,
  `two_lt_taoC2_sub_log_div_harperParamB`, `lemma1_constraint_tao_lt_seven_hundredths`,
  `lemma1_constraint_tao`.
- **Decoupled parametric predicates & witnesses**: `IsHarperLemma1Params`,
  `isHarperLemma1Params_iff`, `isHarperLemma1Params_tao`, `isHarperLemma1Params_alt`,
  `isHarperLemma1Params_harper`, `isHarperLemma1Params_two`, `isHarperLemma1Params_half_c3`,
  `mul_exp_neg_le_exp_neg_one_of_lemma1`, `IsHarperLemma2Params`, `isHarperLemma2Params_iff`,
  `isHarperLemma2Params_tao`, `isHarperLemma2Params_alt`, `isHarperLemma2Params_harper`,
  `isHarperLemma2Params_two`, `isHarperLemma2Params_small_c3`,
  `mul_exp_neg_le_exp_neg_one_of_lemma2`.
- **Geometric tail sum**: `harper_tail_geom_sum_le`, `harper_tail_geom_sum_one_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2407.20023v1`):
- Line 106, line 297, and Section 4 (`\section{Optimization}`, lines 347–361):
  `harperParamA`, `lemma1_constraint_tao_lt_seven_hundredths`, `lemma1_constraint_tao`,
  `IsHarperLemma1Params`.
- Lines 117–120, lines 336–338, and Section 4 (`\section{Optimization}`, lines 349–361):
  `taoC1`, `taoC2`, `taoC3`, `harperC4`, `harperParamB`, `harperParamB_ge_220_of_ge_twenty`
  (lines 357–358), `one_lt_taoC1`, `half_lt_taoC3_lt_one`, `taoC2_lt_paper`, `log_taoC1_lt_half`,
  `harperC4_tao_eq`, `harperParamB_tao_eq`, `two_mul_harperParamB_lt_taoC2`,
  `two_lt_taoC2_sub_log_div_harperParamB`, `IsHarperLemma2Params`.
- Lines 150–151 and lines 338–345 (geometric tail sum):
  `harper_tail_geom_sum_le`, `harper_tail_geom_sum_one_le`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2407_20023/Errata.lean`.
The Section 4 parameter triple $(c_1, c_3) = (1.38, 0.56)$ with $c_2 = 18.63$ fails $c_2 / b > 2$
and uses the misprinted $a = c_1^{1 - c_4}$ instead of $a = c_1^{1 - c_3}$; this module uses the
valid rational triple $(5 / 2, 93 / 5, 3 / 4)$ ($c_2 = 18.6 < 18.63$) and omits the spurious
$\mathcal{I}$ factor in the geometric tail sum.
-/

@[expose] public section

namespace Papers.arxiv_2407_20023

/-! ### Explicit Parameter Definitions -/

/-- Chosen dyadic ratio parameter $c_1 = 5 / 2$. -/
noncomputable def taoC1 : ℝ := 5 / 2

/-- Definitional unfolding of `taoC1`. -/
lemma taoC1_def : taoC1 = 5 / 2 := rfl

/-- Chosen exponential rate parameter $c_2 = 93 / 5 = 18.6 < 18.63$. -/
noncomputable def taoC2 : ℝ := 93 / 5

/-- Definitional unfolding of `taoC2`. -/
lemma taoC2_def : taoC2 = 93 / 5 := rfl

/-- Chosen threshold exponent parameter $c_3 = 3 / 4 = 0.75$. -/
noncomputable def taoC3 : ℝ := 3 / 4

/-- Definitional unfolding of `taoC3`. -/
lemma taoC3_def : taoC3 = 3 / 4 := rfl

/-- Auxiliary Harper exponent denominator $c_4(c_1, c_3) = c_1 / (4 c_3 - 2) + 1$. -/
noncomputable def harperC4 (c₁ c₃ : ℝ) : ℝ := c₁ / (4 * c₃ - 2) + 1

/-- Definitional unfolding of `harperC4`. -/
lemma harperC4_def (c₁ c₃ : ℝ) : harperC4 c₁ c₃ = c₁ / (4 * c₃ - 2) + 1 := rfl

/-- Auxiliary parameter $b(c_1, c_3) = c_1 c_4(c_1, c_3)$. -/
noncomputable def harperParamB (c₁ c₃ : ℝ) : ℝ := c₁ * harperC4 c₁ c₃

/-- Definitional unfolding of `harperParamB`. -/
lemma harperParamB_def (c₁ c₃ : ℝ) : harperParamB c₁ c₃ = c₁ * harperC4 c₁ c₃ := rfl

/-- Auxiliary parameter $a(c_1, c_3) = c_1^{1 - c_3}$. -/
noncomputable def harperParamA (c₁ c₃ : ℝ) : ℝ := c₁ ^ (1 - c₃)

/-- Definitional unfolding of `harperParamA`. -/
lemma harperParamA_def (c₁ c₃ : ℝ) : harperParamA c₁ c₃ = c₁ ^ (1 - c₃) := rfl

/-! ### Exact Parameter Verifications -/

/-- Verification that $1 < c_1$. -/
theorem one_lt_taoC1 : 1 < taoC1 := by
  rw [taoC1_def]
  norm_num

/-- Verification that $1 / 2 < c_3 < 1$. -/
theorem half_lt_taoC3_lt_one : 1 / 2 < taoC3 ∧ taoC3 < 1 := by
  rw [taoC3_def]
  norm_num

/-- Verification that $c_2 = 93 / 5 < 18.63$. -/
theorem taoC2_lt_paper : taoC2 < 1863 / 100 := by
  rw [taoC2_def]
  norm_num

private lemma log_taoC1_lt_one : Real.log taoC1 < 1 := by
  rw [taoC1_def, Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.exp_one_gt_d9]

/-- Verification of $\log c_1 < c_1 / 2$ for $c_1 = 5 / 2$. -/
theorem log_taoC1_lt_half : Real.log taoC1 < taoC1 / 2 := by
  have hlt := log_taoC1_lt_one
  rw [taoC1_def] at hlt ⊢
  linarith

/-- Exact value $c_4(5 / 2, 3 / 4) = 7 / 2$. -/
theorem harperC4_tao_eq : harperC4 taoC1 taoC3 = 7 / 2 := by
  rw [harperC4_def, taoC1_def, taoC3_def]
  norm_num

/-- Exact value $b(5 / 2, 3 / 4) = 35 / 4$. -/
theorem harperParamB_tao_eq : harperParamB taoC1 taoC3 = 35 / 4 := by
  rw [harperParamB_def, harperC4_tao_eq, taoC1_def]
  norm_num

/-- Verification that $2 b < c_2$ at $(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$. -/
theorem two_mul_harperParamB_lt_taoC2 : 2 * harperParamB taoC1 taoC3 < taoC2 := by
  rw [harperParamB_tao_eq, taoC2_def]
  norm_num

/-- Verification that $2 < (c_2 - \log c_1) / b$ at
$(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$. -/
theorem two_lt_taoC2_sub_log_div_harperParamB :
    2 < (taoC2 - Real.log taoC1) / harperParamB taoC1 taoC3 := by
  have hlt := log_taoC1_lt_one
  rw [harperParamB_tao_eq, taoC2_def]
  linarith

/-- Verification of the sharper exponential constraint
$k a^2 / (a - 1) \cdot \exp(-c_2 k (1 - c_3)) < 7 / 100$ for all $k \ge 1$ at
$(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$. -/
theorem lemma1_constraint_tao_lt_seven_hundredths {k : ℝ} (hk : 1 ≤ k) :
    k * (harperParamA taoC1 taoC3) ^ 2 / (harperParamA taoC1 taoC3 - 1) *
      Real.exp (-taoC2 * k * (1 - taoC3)) < 7 / 100 := by
  set a : ℝ := harperParamA taoC1 taoC3
  have ha_eq : a = (5 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp [a]
    rw [harperParamA_def, taoC1_def, taoC3_def]
    norm_num
  have ha_pow4 : a ^ (4 : ℕ) = 5 / 2 := by
    rw [ha_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have ha_nn : 0 ≤ a := by
    rw [ha_eq]
    exact Real.rpow_nonneg (by norm_num) _
  have ha_gt : 5 / 4 < a := by
    refine lt_of_pow_lt_pow_left₀ 4 ha_nn ?_
    rw [ha_pow4]
    norm_num
  have ha_lt : a < 13 / 10 := by
    refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    rw [ha_pow4]
    norm_num
  have ha_ratio_lt : a ^ 2 / (a - 1) < 7 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hk_exp : k * Real.exp (-taoC2 * k * (1 - taoC3)) < 1 / 100 := by
    have hk_le_exp : k ≤ Real.exp (k - 1) := by
      linarith [Real.add_one_le_exp (k - 1)]
    have hexp_mul :
        k * Real.exp (-taoC2 * k * (1 - taoC3)) ≤
          Real.exp (-1 - (73 / 20 : ℝ) * k) := by
      have hmul :=
        mul_le_mul_of_nonneg_right hk_le_exp (Real.exp_pos (-taoC2 * k * (1 - taoC3))).le
      refine hmul.trans_eq ?_
      rw [← Real.exp_add, taoC2_def, taoC3_def]
      congr 1
      ring
    have hexp_le : Real.exp (-1 - (73 / 20 : ℝ) * k) ≤ Real.exp (-(93 / 20 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_gt100 : (100 : ℝ) < Real.exp (93 / 20 : ℝ) := by
      have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he4 : (2718 / 1000 : ℝ) ^ 4 ≤ Real.exp 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) he1 4
      have he_frac : 1 + (13 / 20 : ℝ) + (13 / 20 : ℝ) ^ 2 / 2 ≤ Real.exp (13 / 20 : ℝ) :=
        Real.quadratic_le_exp_of_nonneg (by norm_num)
      calc
        (100 : ℝ)
            < (2718 / 1000 : ℝ) ^ 4 * (1 + (13 / 20 : ℝ) + (13 / 20 : ℝ) ^ 2 / 2) := by
              norm_num
        _ ≤ Real.exp 4 * Real.exp (13 / 20 : ℝ) := by gcongr
        _ = Real.exp (93 / 20 : ℝ) := by
              rw [← Real.exp_add]
              norm_num
    have hexp_neg_lt : Real.exp (-(93 / 20 : ℝ)) < 1 / 100 := by
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp_gt100
    linarith
  have hk_pos : 0 < k := by linarith
  have hexp_pos : 0 < Real.exp (-taoC2 * k * (1 - taoC3)) := Real.exp_pos _
  have h1 :
      k * a ^ 2 / (a - 1) * Real.exp (-taoC2 * k * (1 - taoC3)) <
        (7 : ℝ) * (k * Real.exp (-taoC2 * k * (1 - taoC3))) := by
    have hmul :
        a ^ 2 / (a - 1) * (k * Real.exp (-taoC2 * k * (1 - taoC3))) <
          7 * (k * Real.exp (-taoC2 * k * (1 - taoC3))) :=
      mul_lt_mul_of_pos_right ha_ratio_lt (mul_pos hk_pos hexp_pos)
    linarith [show k * a ^ 2 / (a - 1) * Real.exp (-taoC2 * k * (1 - taoC3)) =
      a ^ 2 / (a - 1) * (k * Real.exp (-taoC2 * k * (1 - taoC3))) by ring]
  linarith

/-- Verification of the exponential constraint
$k a^2 / (a - 1) \cdot \exp(-c_2 k (1 - c_3)) < 1 / 4$ for all $k \ge 1$ at
$(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$. -/
theorem lemma1_constraint_tao {k : ℝ} (hk : 1 ≤ k) :
    k * (harperParamA taoC1 taoC3) ^ 2 / (harperParamA taoC1 taoC3 - 1) *
      Real.exp (-taoC2 * k * (1 - taoC3)) < 1 / 4 := by
  linarith [lemma1_constraint_tao_lt_seven_hundredths hk]

/-- Lower bound $220 \le c_1 (c_1 / 2 + 1) \le b(c_1, c_3)$ for $c_1 \ge 20$ and
$1 / 2 < c_3 < 1$ (`main.tex` lines 357–358). -/
theorem harperParamB_ge_220_of_ge_twenty {c₁ c₃ : ℝ} (hc₁ : 20 ≤ c₁) (hc₃_lo : 1 / 2 < c₃)
    (hc₃_hi : c₃ < 1) :
    220 ≤ c₁ * (c₁ / 2 + 1) ∧ c₁ * (c₁ / 2 + 1) ≤ harperParamB c₁ c₃ := by
  refine ⟨by nlinarith, ?_⟩
  rw [harperParamB_def, harperC4_def]
  have hden_pos : 0 < 4 * c₃ - 2 := by linarith
  have hden_lt : 4 * c₃ - 2 < 2 := by linarith
  have hdiv : c₁ / 2 ≤ c₁ / (4 * c₃ - 2) :=
    div_le_div_of_nonneg_left (by linarith) hden_pos hden_lt.le
  nlinarith

/-! ### Decoupled Parametric Admissibility Predicates -/

private lemma mul_exp_neg_mul_le_inv_two_pow {r k : ℝ} (hr : 1 ≤ r) (hk : 1 ≤ k) (m : ℕ)
    (hm : (m : ℝ) ≤ r) : k * Real.exp (-r * k) ≤ ((2 : ℝ) ^ m)⁻¹ := by
  have hk_le : k ≤ Real.exp (k - 1) := by linarith [Real.add_one_le_exp (k - 1)]
  have hmul : k * Real.exp (-r * k) ≤ Real.exp (-(m : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hk_le (Real.exp_pos (-r * k)).le
    rw [← Real.exp_add] at h1
    exact h1.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hpow : (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
    rw [show (m : ℝ) = (m : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le m
  exact hmul.trans (by rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hpow)

private lemma exp_neg_mul_le_inv_two_pow {r k : ℝ} (hk : 1 ≤ k) (m : ℕ) (hm : (m : ℝ) ≤ r) :
    Real.exp (-r * k) ≤ ((2 : ℝ) ^ m)⁻¹ := by
  have h1 : Real.exp (-r * k) ≤ Real.exp (-(m : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
  have hpow : (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
    rw [show (m : ℝ) = (m : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le m
  exact h1.trans (by rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hpow)

/-- Minimal parametric conditions on $(c_1, c_2, c_3)$ for Lemmas 1 and 3 over
$\mathcal{T}_{k, T}$. -/
def IsHarperLemma1Params (c₁ c₂ c₃ : ℝ) : Prop :=
  1 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ c₃ ≤ 3 / 4 ∧
    ∀ k : ℝ, 1 ≤ k →
      k * (harperParamA c₁ c₃) ^ 2 / (harperParamA c₁ c₃ - 1) *
        Real.exp (-c₂ * k * (1 - c₃)) ≤ 1 / 11

/-- Unfolding characterization of `IsHarperLemma1Params`. -/
theorem isHarperLemma1Params_iff {c₁ c₂ c₃ : ℝ} :
    IsHarperLemma1Params c₁ c₂ c₃ ↔
      1 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ c₃ ≤ 3 / 4 ∧
        ∀ k : ℝ, 1 ≤ k →
          k * (harperParamA c₁ c₃) ^ 2 / (harperParamA c₁ c₃ - 1) *
            Real.exp (-c₂ * k * (1 - c₃)) ≤ 1 / 11 :=
  Iff.rfl

/-- Lemma 1/3 witness at the repaired rational triple
`(taoC1, taoC2, taoC3) = (5 / 2, 93 / 5, 3 / 4)`. -/
theorem isHarperLemma1Params_tao : IsHarperLemma1Params taoC1 taoC2 taoC3 := by
  refine ⟨one_lt_taoC1, by rw [taoC2_def]; norm_num, by rw [taoC3_def]; norm_num,
    by rw [taoC3_def], fun k hk ↦ ?_⟩
  exact (lemma1_constraint_tao_lt_seven_hundredths hk).le.trans (by norm_num)

/-- Lemma 1/3 witness at `(5 / 2, 19, 3 / 4)`. -/
theorem isHarperLemma1Params_alt : IsHarperLemma1Params (5 / 2) 19 (3 / 4) := by
  obtain ⟨hc1, _, hc3a, hc3b, hk_tao⟩ := isHarperLemma1Params_tao
  rw [taoC1_def, taoC2_def, taoC3_def] at *
  refine ⟨hc1, by norm_num, hc3a, hc3b, fun k hk ↦ ?_⟩
  have ha_gt1 : 1 < harperParamA (5 / 2) (3 / 4) := by
    rw [harperParamA_def]; exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have hexp : Real.exp (-19 * k * (1 - 3 / 4)) ≤ Real.exp (-(93 / 5) * k * (1 - 3 / 4)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact (mul_le_mul_of_nonneg_left hexp (by
    exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith))).trans (hk_tao k hk)

/-- Lemma 1/3 witness at Harper's choice `(20, 1000, 3 / 4)`. -/
theorem isHarperLemma1Params_harper : IsHarperLemma1Params 20 1000 (3 / 4) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun k hk ↦ ?_⟩
  set a : ℝ := harperParamA 20 (3 / 4)
  have ha_eq : a = (20 : ℝ) ^ (1 / 4 : ℝ) := by dsimp [a]; rw [harperParamA_def]; norm_num
  have ha_pow4 : a ^ (4 : ℕ) = 20 := by
    rw [ha_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ha_nn : 0 ≤ a := ha_eq ▸ Real.rpow_nonneg (by norm_num) _
  have ha_gt : 2 < a := lt_of_pow_lt_pow_left₀ 4 ha_nn (by rw [ha_pow4]; norm_num)
  have ha_lt : a < 3 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [ha_pow4]; norm_num)
  have ha_ratio : a ^ 2 / (a - 1) ≤ 9 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hk_exp : k * Real.exp (-1000 * k * (1 - 3 / 4)) ≤ ((2 : ℝ) ^ 10)⁻¹ := by
    rw [show (-1000 : ℝ) * k * (1 - 3 / 4) = -(250 : ℝ) * k by ring]
    exact mul_exp_neg_mul_le_inv_two_pow (by norm_num) hk 10 (by norm_num)
  calc k * a ^ 2 / (a - 1) * Real.exp (-1000 * k * (1 - 3 / 4))
      = a ^ 2 / (a - 1) * (k * Real.exp (-1000 * k * (1 - 3 / 4))) := by ring
    _ ≤ 9 * ((2 : ℝ) ^ 10)⁻¹ := mul_le_mul ha_ratio hk_exp (by positivity) (by norm_num)
    _ ≤ 1 / 11 := by norm_num

/-- Lemma 1/3 witness at `(2, 100, 3 / 4)`. -/
theorem isHarperLemma1Params_two : IsHarperLemma1Params 2 100 (3 / 4) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun k hk ↦ ?_⟩
  set a : ℝ := harperParamA 2 (3 / 4)
  have ha_eq : a = (2 : ℝ) ^ (1 / 4 : ℝ) := by dsimp [a]; rw [harperParamA_def]; norm_num
  have ha_pow4 : a ^ (4 : ℕ) = 2 := by
    rw [ha_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ha_nn : 0 ≤ a := ha_eq ▸ Real.rpow_nonneg (by norm_num) _
  have ha_gt : 11 / 10 < a := lt_of_pow_lt_pow_left₀ 4 ha_nn (by rw [ha_pow4]; norm_num)
  have ha_lt : a < 6 / 5 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [ha_pow4]; norm_num)
  have ha_ratio : a ^ 2 / (a - 1) ≤ 15 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hk_exp : k * Real.exp (-100 * k * (1 - 3 / 4)) ≤ ((2 : ℝ) ^ 10)⁻¹ := by
    rw [show (-100 : ℝ) * k * (1 - 3 / 4) = -(25 : ℝ) * k by ring]
    exact mul_exp_neg_mul_le_inv_two_pow (by norm_num) hk 10 (by norm_num)
  calc k * a ^ 2 / (a - 1) * Real.exp (-100 * k * (1 - 3 / 4))
      = a ^ 2 / (a - 1) * (k * Real.exp (-100 * k * (1 - 3 / 4))) := by ring
    _ ≤ 15 * ((2 : ℝ) ^ 10)⁻¹ := mul_le_mul ha_ratio hk_exp (by positivity) (by norm_num)
    _ ≤ 1 / 11 := by norm_num

/-- Lemma 1/3 witness with $c_3 = 1 / 2$ at `(3 / 2, 50, 1 / 2)`. -/
theorem isHarperLemma1Params_half_c3 : IsHarperLemma1Params (3 / 2) 50 (1 / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun k hk ↦ ?_⟩
  set a : ℝ := harperParamA (3 / 2) (1 / 2)
  have ha_eq : a = (3 / 2 : ℝ) ^ (1 / 2 : ℝ) := by dsimp [a]; rw [harperParamA_def]; norm_num
  have ha_pow2 : a ^ (2 : ℕ) = 3 / 2 := by
    rw [ha_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ha_nn : 0 ≤ a := ha_eq ▸ Real.rpow_nonneg (by norm_num) _
  have ha_gt : 6 / 5 < a := lt_of_pow_lt_pow_left₀ 2 ha_nn (by rw [ha_pow2]; norm_num)
  have ha_ratio : a ^ 2 / (a - 1) ≤ 8 := by rw [div_le_iff₀ (by linarith), ha_pow2]; linarith
  have hk_exp : k * Real.exp (-50 * k * (1 - 1 / 2)) ≤ ((2 : ℝ) ^ 10)⁻¹ := by
    rw [show (-50 : ℝ) * k * (1 - 1 / 2) = -(25 : ℝ) * k by ring]
    exact mul_exp_neg_mul_le_inv_two_pow (by norm_num) hk 10 (by norm_num)
  calc k * a ^ 2 / (a - 1) * Real.exp (-50 * k * (1 - 1 / 2))
      = a ^ 2 / (a - 1) * (k * Real.exp (-50 * k * (1 - 1 / 2))) := by ring
    _ ≤ 8 * ((2 : ℝ) ^ 10)⁻¹ := mul_le_mul ha_ratio hk_exp (by positivity) (by norm_num)
    _ ≤ 1 / 11 := by norm_num

/-- Any `IsHarperLemma1Params` triple satisfies $c_1 e^{-c_2} \le e^{-1}$. -/
theorem mul_exp_neg_le_exp_neg_one_of_lemma1 {c₁ c₂ c₃ : ℝ}
    (hp : IsHarperLemma1Params c₁ c₂ c₃) : c₁ * Real.exp (-c₂) ≤ Real.exp (-1) := by
  obtain ⟨hc₁, _, hc₃_pos, hc₃_le, hk_cond⟩ := hp
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
  have h1mc₃_pos : 0 < 1 - c₃ := by linarith
  have h1mc₃_lt1 : 1 - c₃ < 1 := by linarith
  set a : ℝ := harperParamA c₁ c₃
  have ha_gt1 : 1 < a := by dsimp [a]; rw [harperParamA_def]; exact Real.one_lt_rpow hc₁ h1mc₃_pos
  have ha_lt_ratio : a ≤ a ^ 2 / (a - 1) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have h1 := hk_cond 1 le_rfl
  rw [one_mul, mul_one] at h1
  have ha_exp_le : a * Real.exp (-c₂ * (1 - c₃)) ≤ 1 / 11 :=
    (mul_le_mul_of_nonneg_right ha_lt_ratio (Real.exp_pos _).le).trans h1
  have hpow_ge1 : 1 ≤ (1 - c₃)⁻¹ := (one_le_inv₀ h1mc₃_pos).mpr h1mc₃_lt1.le
  have hbase_nn : 0 ≤ a * Real.exp (-c₂ * (1 - c₃)) := by positivity
  have hpow_eq : (a * Real.exp (-c₂ * (1 - c₃))) ^ (1 - c₃)⁻¹ = c₁ * Real.exp (-c₂) := by
    dsimp [a]
    rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le, harperParamA_def,
      ← Real.rpow_mul hc₁_pos.le, mul_inv_cancel₀ h1mc₃_pos.ne', Real.rpow_one,
      ← Real.exp_mul, mul_assoc, mul_inv_cancel₀ h1mc₃_pos.ne', mul_one]
  have hle_11 : c₁ * Real.exp (-c₂) ≤ 1 / 11 := by
    calc c₁ * Real.exp (-c₂)
        = (a * Real.exp (-c₂ * (1 - c₃))) ^ (1 - c₃)⁻¹ := hpow_eq.symm
      _ ≤ (1 / 11 : ℝ) ^ (1 - c₃)⁻¹ := Real.rpow_le_rpow hbase_nn ha_exp_le (by positivity)
      _ ≤ (1 / 11 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hpow_ge1
      _ = 1 / 11 := Real.rpow_one _
  have h11_le : (1 / 11 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
  exact hle_11.trans h11_le

/-- Minimal parametric conditions on $(c_1, c_2, c_3)$ for Lemmas 2 and 4 over
$\mathcal{S}_{k, T}(j)$ ($1 \le j < \mathcal{I}$). -/
def IsHarperLemma2Params (c₁ c₂ c₃ : ℝ) : Prop :=
  1 < c₁ ∧ 0 < c₂ ∧ 1 / 2 < c₃ ∧ c₃ < 1 ∧ 2 * harperParamB c₁ c₃ < c₂ ∧
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ (harperC4 c₁ c₃)⁻¹ < (2 * c₃ - 1) * θ ∧
      ∀ k : ℝ, 1 ≤ k →
        4 * (k * harperParamA c₁ c₃ / (harperParamA c₁ c₃ - 1) *
          Real.exp (-c₂ * k * (1 - c₃))) + (c₁ / (c₁ - 1)) * Real.exp (-c₂ * k) ≤
          (1 - θ) / 2 - 1 / 100

/-- Unfolding characterization of `IsHarperLemma2Params`. -/
theorem isHarperLemma2Params_iff {c₁ c₂ c₃ : ℝ} :
    IsHarperLemma2Params c₁ c₂ c₃ ↔
      1 < c₁ ∧ 0 < c₂ ∧ 1 / 2 < c₃ ∧ c₃ < 1 ∧ 2 * harperParamB c₁ c₃ < c₂ ∧
        ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ (harperC4 c₁ c₃)⁻¹ < (2 * c₃ - 1) * θ ∧
          ∀ k : ℝ, 1 ≤ k →
            4 * (k * harperParamA c₁ c₃ / (harperParamA c₁ c₃ - 1) *
              Real.exp (-c₂ * k * (1 - c₃))) + (c₁ / (c₁ - 1)) * Real.exp (-c₂ * k) ≤
              (1 - θ) / 2 - 1 / 100 :=
  Iff.rfl

/-- Lemma 2/4 witness at the repaired rational triple
`(taoC1, taoC2, taoC3) = (5 / 2, 93 / 5, 3 / 4)` with $\theta = 29 / 50$. -/
theorem isHarperLemma2Params_tao : IsHarperLemma2Params taoC1 taoC2 taoC3 := by
  have ha_eq : harperParamA taoC1 taoC3 = (5 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [harperParamA_def, taoC1_def, taoC3_def]; norm_num
  have ha_pow4 : (harperParamA taoC1 taoC3) ^ (4 : ℕ) = 5 / 2 := by
    rw [ha_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ha_gt : 5 / 4 < harperParamA taoC1 taoC3 := lt_of_pow_lt_pow_left₀ 4
    (by rw [ha_eq]; exact Real.rpow_nonneg (by norm_num) _) (by rw [ha_pow4]; norm_num)
  have ha_lt : harperParamA taoC1 taoC3 < 63 / 50 :=
    lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [ha_pow4]; norm_num)
  have ha_ratio : harperParamA taoC1 taoC3 / (harperParamA taoC1 taoC3 - 1) < 126 / 25 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  refine ⟨one_lt_taoC1, by rw [taoC2_def]; norm_num, half_lt_taoC3_lt_one.1,
    half_lt_taoC3_lt_one.2, two_mul_harperParamB_lt_taoC2, 29 / 50, by norm_num, by norm_num,
    by rw [harperC4_tao_eq, taoC3_def]; norm_num, fun k hk ↦ ?_⟩
  have hk_le_exp : k ≤ Real.exp (k - 1) := by linarith [Real.add_one_le_exp (k - 1)]
  have hexp_mul :
      k * Real.exp (-taoC2 * k * (1 - taoC3)) ≤ Real.exp (-1 - (73 / 20 : ℝ) * k) := by
    have hmul := mul_le_mul_of_nonneg_right hk_le_exp (Real.exp_pos (-taoC2 * k * (1 - taoC3))).le
    refine hmul.trans_eq ?_; rw [← Real.exp_add, taoC2_def, taoC3_def]; congr 1; ring
  have hexp_le : Real.exp (-1 - (73 / 20 : ℝ) * k) ≤ Real.exp (-(93 / 20 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_gt_104 : (104 : ℝ) < Real.exp (93 / 20 : ℝ) := by
    have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he4 : (2718 / 1000 : ℝ) ^ 4 ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) he1 4
    have he13_20 : (191 / 100 : ℝ) ≤ Real.exp (13 / 20 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : (20 : ℕ) ≠ 0) (Real.exp_pos _).le ?_
      rw [← Real.exp_nat_mul, show ((20 : ℕ) : ℝ) * (13 / 20 : ℝ) = ((13 : ℕ) : ℝ) * 1 by norm_num,
        Real.exp_nat_mul]
      exact (by norm_num : (191 / 100 : ℝ) ^ 20 ≤ (2718 / 1000 : ℝ) ^ 13).trans
        (pow_le_pow_left₀ (by norm_num) he1 13)
    have hmul := mul_le_mul he4 he13_20 (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add, show (4 : ℝ) + 13 / 20 = 93 / 20 by norm_num] at hmul
    linarith [show (104 : ℝ) < (2718 / 1000 : ℝ) ^ 4 * (191 / 100 : ℝ) by norm_num]
  have hexp_neg_lt : Real.exp (-(93 / 20 : ℝ)) < 1 / 104 := by
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp_gt_104
  have hk_exp104 : k * Real.exp (-taoC2 * k * (1 - taoC3)) < 1 / 104 := by linarith
  have h1 : harperParamA taoC1 taoC3 / (harperParamA taoC1 taoC3 - 1) *
      (k * Real.exp (-taoC2 * k * (1 - taoC3))) < (126 / 25 : ℝ) * (1 / 104) :=
    mul_lt_mul ha_ratio hk_exp104.le (mul_pos (by linarith) (Real.exp_pos _)) (by norm_num)
  have hterm1 : k * harperParamA taoC1 taoC3 / (harperParamA taoC1 taoC3 - 1) *
      Real.exp (-taoC2 * k * (1 - taoC3)) < (126 / 25 : ℝ) * (1 / 104) := by
    linarith [show k * harperParamA taoC1 taoC3 / (harperParamA taoC1 taoC3 - 1) *
      Real.exp (-taoC2 * k * (1 - taoC3)) =
      harperParamA taoC1 taoC3 / (harperParamA taoC1 taoC3 - 1) *
        (k * Real.exp (-taoC2 * k * (1 - taoC3))) by ring]
  have hterm2 : (taoC1 / (taoC1 - 1)) * Real.exp (-taoC2 * k) ≤ 1 / 1000 := by
    have hexp18 : Real.exp (-taoC2 * k) ≤ ((2 : ℝ) ^ 18)⁻¹ :=
      exp_neg_mul_le_inv_two_pow hk 18 (by rw [taoC2_def]; norm_num)
    rw [taoC1_def]
    calc ((5 / 2 : ℝ) / (5 / 2 - 1)) * Real.exp (-taoC2 * k)
        ≤ ((5 / 2 : ℝ) / (5 / 2 - 1)) * ((2 : ℝ) ^ 18)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp18 (by norm_num)
      _ ≤ 1 / 1000 := by norm_num
  linarith

/-- Lemma 2/4 witness at `(5 / 2, 19, 3 / 4)` with $\theta = 29 / 50$. -/
theorem isHarperLemma2Params_alt : IsHarperLemma2Params (5 / 2) 19 (3 / 4) := by
  obtain ⟨hc1, _, hc3a, hc3b, h2b, θ, hθ_pos, hθ_lt, hgap, hk_tao⟩ := isHarperLemma2Params_tao
  rw [taoC1_def, taoC2_def, taoC3_def] at *
  refine ⟨hc1, by norm_num, hc3a, hc3b, by linarith, θ, hθ_pos, hθ_lt, hgap, fun k hk ↦ ?_⟩
  have ha_gt1 : 1 < harperParamA (5 / 2) (3 / 4) := by
    rw [harperParamA_def]; exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have hexp1 : Real.exp (-19 * k * (1 - 3 / 4)) ≤ Real.exp (-(93 / 5) * k * (1 - 3 / 4)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp2 : Real.exp (-19 * k) ≤ Real.exp (-(93 / 5) * k) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h1 := mul_le_mul_of_nonneg_left hexp1
    (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith) :
      0 ≤ k * harperParamA (5 / 2) (3 / 4) / (harperParamA (5 / 2) (3 / 4) - 1))
  have h2 := mul_le_mul_of_nonneg_left hexp2 (by norm_num : (0 : ℝ) ≤ (5 / 2) / (5 / 2 - 1))
  linarith [hk_tao k hk]

/-- Lemma 2/4 witness at Harper's choice `(20, 1000, 3 / 4)` with $\theta = 4 / 5$. -/
theorem isHarperLemma2Params_harper : IsHarperLemma2Params 20 1000 (3 / 4) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [harperParamB_def, harperC4_def]; norm_num,
    4 / 5, by norm_num, by norm_num, by rw [harperC4_def]; norm_num, fun k hk ↦ ?_⟩
  set a : ℝ := harperParamA 20 (3 / 4)
  have ha_eq : a = (20 : ℝ) ^ (1 / 4 : ℝ) := by dsimp [a]; rw [harperParamA_def]; norm_num
  have ha_pow4 : a ^ (4 : ℕ) = 20 := by
    rw [ha_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ha_nn : 0 ≤ a := ha_eq ▸ Real.rpow_nonneg (by norm_num) _
  have ha_gt : 2 < a := lt_of_pow_lt_pow_left₀ 4 ha_nn (by rw [ha_pow4]; norm_num)
  have ha_lt : a < 3 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [ha_pow4]; norm_num)
  have ha_ratio : a / (a - 1) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hk_exp : k * Real.exp (-1000 * k * (1 - 3 / 4)) ≤ ((2 : ℝ) ^ 10)⁻¹ := by
    rw [show (-1000 : ℝ) * k * (1 - 3 / 4) = -(250 : ℝ) * k by ring]
    exact mul_exp_neg_mul_le_inv_two_pow (by norm_num) hk 10 (by norm_num)
  have hexp2 : Real.exp (-1000 * k) ≤ ((2 : ℝ) ^ 10)⁻¹ :=
    exp_neg_mul_le_inv_two_pow hk 10 (by norm_num)
  have hterm1 : k * a / (a - 1) * Real.exp (-1000 * k * (1 - 3 / 4)) ≤ 3 * ((2 : ℝ) ^ 10)⁻¹ := by
    rw [show k * a / (a - 1) * Real.exp (-1000 * k * (1 - 3 / 4)) =
      a / (a - 1) * (k * Real.exp (-1000 * k * (1 - 3 / 4))) by ring]
    exact mul_le_mul ha_ratio hk_exp (by positivity) (by norm_num)
  have hterm2 : (20 / (20 - 1) : ℝ) * Real.exp (-1000 * k) ≤ (20 / 19 : ℝ) * ((2 : ℝ) ^ 10)⁻¹ := by
    rw [show (20 : ℝ) - 1 = 19 by norm_num]
    exact mul_le_mul_of_nonneg_left hexp2 (by norm_num)
  norm_num at hterm1 hterm2 ⊢; linarith

/-- Lemma 2/4 witness at `(2, 100, 3 / 4)` with $\theta = 4 / 5$. -/
theorem isHarperLemma2Params_two : IsHarperLemma2Params 2 100 (3 / 4) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [harperParamB_def, harperC4_def]; norm_num,
    4 / 5, by norm_num, by norm_num, by rw [harperC4_def]; norm_num, fun k hk ↦ ?_⟩
  set a : ℝ := harperParamA 2 (3 / 4)
  have ha_eq : a = (2 : ℝ) ^ (1 / 4 : ℝ) := by dsimp [a]; rw [harperParamA_def]; norm_num
  have ha_pow4 : a ^ (4 : ℕ) = 2 := by
    rw [ha_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ha_nn : 0 ≤ a := ha_eq ▸ Real.rpow_nonneg (by norm_num) _
  have ha_gt : 11 / 10 < a := lt_of_pow_lt_pow_left₀ 4 ha_nn (by rw [ha_pow4]; norm_num)
  have ha_lt : a < 6 / 5 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [ha_pow4]; norm_num)
  have ha_ratio : a / (a - 1) ≤ 12 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hk_exp : k * Real.exp (-100 * k * (1 - 3 / 4)) ≤ ((2 : ℝ) ^ 12)⁻¹ := by
    rw [show (-100 : ℝ) * k * (1 - 3 / 4) = -(25 : ℝ) * k by ring]
    exact mul_exp_neg_mul_le_inv_two_pow (by norm_num) hk 12 (by norm_num)
  have hexp2 : Real.exp (-100 * k) ≤ ((2 : ℝ) ^ 12)⁻¹ :=
    exp_neg_mul_le_inv_two_pow hk 12 (by norm_num)
  have hterm1 : k * a / (a - 1) * Real.exp (-100 * k * (1 - 3 / 4)) ≤ 12 * ((2 : ℝ) ^ 12)⁻¹ := by
    rw [show k * a / (a - 1) * Real.exp (-100 * k * (1 - 3 / 4)) =
      a / (a - 1) * (k * Real.exp (-100 * k * (1 - 3 / 4))) by ring]
    exact mul_le_mul ha_ratio hk_exp (by positivity) (by norm_num)
  have hterm2 : (2 / (2 - 1) : ℝ) * Real.exp (-100 * k) ≤ 2 * ((2 : ℝ) ^ 12)⁻¹ := by
    rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left hexp2 (by norm_num)
  norm_num at hterm1 hterm2 ⊢; linarith

/-- Lemma 2/4 witness with $c_3 = 3 / 5 < 3 / 4$ at `(3, 100, 3 / 5)` with $\theta = 4 / 5$. -/
theorem isHarperLemma2Params_small_c3 : IsHarperLemma2Params 3 100 (3 / 5) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [harperParamB_def, harperC4_def]; norm_num,
    4 / 5, by norm_num, by norm_num, by rw [harperC4_def]; norm_num, fun k hk ↦ ?_⟩
  set a : ℝ := harperParamA 3 (3 / 5)
  have ha_eq : a = (3 : ℝ) ^ (2 / 5 : ℝ) := by dsimp [a]; rw [harperParamA_def]; norm_num
  have ha_pow5 : a ^ (5 : ℕ) = 9 := by
    rw [ha_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (2 / 5 : ℝ) * (5 : ℕ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have ha_nn : 0 ≤ a := ha_eq ▸ Real.rpow_nonneg (by norm_num) _
  have ha_gt : 3 / 2 < a := lt_of_pow_lt_pow_left₀ 5 ha_nn (by rw [ha_pow5]; norm_num)
  have ha_lt : a < 2 := lt_of_pow_lt_pow_left₀ 5 (by norm_num) (by rw [ha_pow5]; norm_num)
  have ha_ratio : a / (a - 1) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hk_exp : k * Real.exp (-100 * k * (1 - 3 / 5)) ≤ ((2 : ℝ) ^ 12)⁻¹ := by
    rw [show (-100 : ℝ) * k * (1 - 3 / 5) = -(40 : ℝ) * k by ring]
    exact mul_exp_neg_mul_le_inv_two_pow (by norm_num) hk 12 (by norm_num)
  have hexp2 : Real.exp (-100 * k) ≤ ((2 : ℝ) ^ 12)⁻¹ :=
    exp_neg_mul_le_inv_two_pow hk 12 (by norm_num)
  have hterm1 : k * a / (a - 1) * Real.exp (-100 * k * (1 - 3 / 5)) ≤ 4 * ((2 : ℝ) ^ 12)⁻¹ := by
    rw [show k * a / (a - 1) * Real.exp (-100 * k * (1 - 3 / 5)) =
      a / (a - 1) * (k * Real.exp (-100 * k * (1 - 3 / 5))) by ring]
    exact mul_le_mul ha_ratio hk_exp (by positivity) (by norm_num)
  have hterm2 : (3 / (3 - 1) : ℝ) * Real.exp (-100 * k) ≤ (3 / 2 : ℝ) * ((2 : ℝ) ^ 12)⁻¹ := by
    rw [show (3 : ℝ) / (3 - 1) = 3 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_left hexp2 (by norm_num)
  norm_num at hterm1 hterm2 ⊢; linarith

/-- Any `IsHarperLemma2Params` triple satisfies $c_1 e^{-c_2} \le e^{-1}$. -/
theorem mul_exp_neg_le_exp_neg_one_of_lemma2 {c₁ c₂ c₃ : ℝ}
    (hp : IsHarperLemma2Params c₁ c₂ c₃) : c₁ * Real.exp (-c₂) ≤ Real.exp (-1) := by
  obtain ⟨hc₁, _, hc₃_lo, hc₃_hi, h2b, _⟩ := hp
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
  have hden_pos : 0 < 4 * c₃ - 2 := by linarith
  have hden_lt : 4 * c₃ - 2 < 2 := by linarith
  have hc4_ge : c₁ / 2 + 1 ≤ harperC4 c₁ c₃ := by
    rw [harperC4_def]
    linarith [div_le_div_of_nonneg_left hc₁_pos.le hden_pos hden_lt.le]
  have hb_ge : c₁ * (c₁ / 2 + 1) ≤ harperParamB c₁ c₃ := by
    rw [harperParamB_def]; exact mul_le_mul_of_nonneg_left hc4_ge hc₁_pos.le
  have hc2_gt : c₁ + 1 < c₂ := by nlinarith
  have hc1_exp : c₁ * Real.exp (-c₁) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos c₁)]
    linarith [Real.add_one_le_exp c₁]
  calc c₁ * Real.exp (-c₂)
      ≤ c₁ * Real.exp (-(c₁ + 1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc₁_pos.le
    _ = (c₁ * Real.exp (-c₁)) * Real.exp (-1) := by
        rw [show -(c₁ + 1) = -c₁ + -1 by ring, Real.exp_add]; ring
    _ ≤ 1 * Real.exp (-1) := mul_le_mul_of_nonneg_right hc1_exp (Real.exp_pos _).le
    _ = Real.exp (-1) := one_mul _

/-! ### Geometric Tail Bound -/

private lemma nat_add_one_le_two_pow (m : ℕ) : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    push_cast
    rw [pow_succ']
    linarith

private lemma geom_half_sum_le_one (n : ℕ) :
    ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := by
  have heq : ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) = 1 - (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [heq]
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]

/-- Geometric tail bound for the $\mathcal{S}(j)$ sum ($1 \le j \le \mathcal{I} - 1$) at
$(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$ for all $k \ge 1$ and $e < T$. -/
theorem harper_tail_geom_sum_le {k T : ℝ} (hk : 1 ≤ k) (hT : Real.exp 1 < T) :
    ∑ j ∈ Finset.Ico 1 (harperIndex taoC1 taoC2 k T),
      Real.exp (2 * k / harperBeta taoC1 T j) *
        Real.exp (-(harperBeta taoC1 T (j + 1))⁻¹ *
          Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3) ≤ 1 := by
  set I : ℕ := harperIndex taoC1 taoC2 k T
  have hterm_le : ∀ j ∈ Finset.Ico 1 I,
      Real.exp (2 * k / harperBeta taoC1 T j) *
        Real.exp (-(harperBeta taoC1 T (j + 1))⁻¹ *
          Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3) ≤
        (1 / 2 : ℝ) ^ (I - 1 - j + 1) := by
    intro j hj
    obtain ⟨hj1, hjI⟩ := Finset.mem_Ico.mp hj
    set m : ℕ := I - 1 - j
    have hβj_pos : 0 < harperBeta taoC1 T j :=
      harperBeta_pos (by linarith [one_lt_taoC1]) hT hj1
    have hβj1_eq : harperBeta taoC1 T (j + 1) = (5 / 2 : ℝ) * harperBeta taoC1 T j := by
      rw [harperBeta_ratio taoC1 T hj1, taoC1_def]
    have hβ_mul : (5 / 2 : ℝ) ^ m * harperBeta taoC1 T j = harperBeta taoC1 T (I - 1) := by
      have hmul := harperBeta_eq_pow_mul taoC1 T hj1 (by omega : j ≤ I - 1)
      rw [taoC1_def] at hmul
      exact hmul.symm
    have hβI1_le : harperBeta taoC1 T (I - 1) ≤ Real.exp (-taoC2 * k) :=
      harperBeta_harperIndex_sub_one_le taoC1 taoC2 k T one_lt_taoC1 hT
    have h_inv_ge : (5 / 2 : ℝ) ^ m * Real.exp (taoC2 * k) ≤ 1 / harperBeta taoC1 T j := by
      rw [le_div_iff₀ hβj_pos]
      have hle : (5 / 2 : ℝ) ^ m * harperBeta taoC1 T j ≤ (Real.exp (taoC2 * k))⁻¹ := by
        rw [← Real.exp_neg, show -(taoC2 * k) = -taoC2 * k by ring]
        exact hβ_mul.trans_le hβI1_le
      calc
        (5 / 2 : ℝ) ^ m * Real.exp (taoC2 * k) * harperBeta taoC1 T j
            = Real.exp (taoC2 * k) * ((5 / 2 : ℝ) ^ m * harperBeta taoC1 T j) := by ring
        _ ≤ Real.exp (taoC2 * k) * (Real.exp (taoC2 * k))⁻¹ :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    have hlog_ge : taoC2 * k - 1 ≤ Real.log (1 / harperBeta taoC1 T (j + 1)) := by
      have harg_le : (2 / 5 : ℝ) * Real.exp (taoC2 * k) ≤ 1 / harperBeta taoC1 T (j + 1) := by
        have hpow_ge : (1 : ℝ) ≤ (5 / 2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have hexp_le : Real.exp (taoC2 * k) ≤ 1 / harperBeta taoC1 T j := by
          calc
            Real.exp (taoC2 * k) = 1 * Real.exp (taoC2 * k) := (one_mul _).symm
            _ ≤ (5 / 2 : ℝ) ^ m * Real.exp (taoC2 * k) :=
              mul_le_mul_of_nonneg_right hpow_ge (Real.exp_pos _).le
            _ ≤ 1 / harperBeta taoC1 T j := h_inv_ge
        rw [hβj1_eq, show (1 : ℝ) / ((5 / 2 : ℝ) * harperBeta taoC1 T j) =
          (2 / 5 : ℝ) * (1 / harperBeta taoC1 T j) by ring]
        exact mul_le_mul_of_nonneg_left hexp_le (by norm_num)
      have hlog_le :
          Real.log ((2 / 5 : ℝ) * Real.exp (taoC2 * k)) ≤
            Real.log (1 / harperBeta taoC1 T (j + 1)) :=
        Real.log_le_log (by positivity) harg_le
      have hlog_lhs :
          Real.log ((2 / 5 : ℝ) * Real.exp (taoC2 * k)) = taoC2 * k - Real.log (5 / 2) := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',
          show (2 / 5 : ℝ) = (5 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_exp]
        ring
      have hlog_lt := log_taoC1_lt_one
      rw [taoC1_def] at hlog_lt
      linarith
    have hexp_rewrite :
        2 * k / harperBeta taoC1 T j +
          -(harperBeta taoC1 T (j + 1))⁻¹ *
            Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3 =
          (2 * k - Real.log (1 / harperBeta taoC1 T (j + 1)) / (35 / 4)) /
            harperBeta taoC1 T j := by
      rw [hβj1_eq, harperC4_tao_eq]
      have hβj_ne : harperBeta taoC1 T j ≠ 0 := hβj_pos.ne'
      field_simp
      ring
    have hnum_le : 2 * k - Real.log (1 / harperBeta taoC1 T (j + 1)) / (35 / 4) ≤ -2 / 175 := by
      rw [taoC2_def] at hlog_ge
      linarith
    have hexp_le_neg :
        2 * k / harperBeta taoC1 T j +
          -(harperBeta taoC1 T (j + 1))⁻¹ *
            Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3 ≤
          -((m : ℝ) + 1) := by
      rw [hexp_rewrite]
      have hdiv_le :
          (2 * k - Real.log (1 / harperBeta taoC1 T (j + 1)) / (35 / 4)) /
            harperBeta taoC1 T j ≤ (-2 / 175 : ℝ) * (1 / harperBeta taoC1 T j) := by
        rw [div_eq_mul_inv, show (1 : ℝ) / harperBeta taoC1 T j = (harperBeta taoC1 T j)⁻¹ by
          exact one_div _]
        exact mul_le_mul_of_nonneg_right hnum_le (inv_nonneg.mpr hβj_pos.le)
      have hmul_le :
          (-2 / 175 : ℝ) * (1 / harperBeta taoC1 T j) ≤
            (-2 / 175 : ℝ) * ((5 / 2 : ℝ) ^ m * Real.exp (taoC2 * k)) :=
        mul_le_mul_of_nonpos_left h_inv_ge (by norm_num)
      have hexp_ge175 : (175 : ℝ) ≤ Real.exp (taoC2 * k) := by
        have hk8 : (8 : ℝ) ≤ taoC2 * k := by
          rw [taoC2_def]
          linarith
        have hpow8 : (175 : ℝ) ≤ (Real.exp 1) ^ 8 := by
          have h2pow : (175 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
          have hpow : (2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 :=
            pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 8
          exact h2pow.trans hpow
        have hexp8 : (Real.exp 1) ^ 8 = Real.exp 8 := by
          rw [← Real.exp_nat_mul]
          norm_num
        exact hpow8.trans (hexp8 ▸ Real.exp_le_exp.mpr hk8)
      have hpow_ge : (m : ℝ) + 1 ≤ (5 / 2 : ℝ) ^ m :=
        (nat_add_one_le_two_pow m).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
      have hprod_ge : 175 * ((m : ℝ) + 1) ≤ (5 / 2 : ℝ) ^ m * Real.exp (taoC2 * k) := by
        have hpos_m : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
        calc
          (175 : ℝ) * ((m : ℝ) + 1) ≤ Real.exp (taoC2 * k) * (5 / 2 : ℝ) ^ m :=
            mul_le_mul hexp_ge175 hpow_ge hpos_m (Real.exp_pos _).le
          _ = (5 / 2 : ℝ) ^ m * Real.exp (taoC2 * k) := mul_comm _ _
      linarith
    rw [← Real.exp_add]
    calc
      Real.exp (2 * k / harperBeta taoC1 T j +
          -(harperBeta taoC1 T (j + 1))⁻¹ *
            Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3)
          ≤ Real.exp (-((m : ℝ) + 1)) := Real.exp_le_exp.mpr hexp_le_neg
      _ = (Real.exp (-1)) ^ (m + 1) := by
          rw [show -((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) * (-1) by push_cast; ring,
            Real.exp_nat_mul]
      _ ≤ (1 / 2 : ℝ) ^ (m + 1) :=
          pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_half.le (m + 1)
  refine (Finset.sum_le_sum hterm_le).trans ?_
  have hbij :
      ∑ j ∈ Finset.Ico 1 I, (1 / 2 : ℝ) ^ (I - 1 - j + 1) =
        ∑ m ∈ Finset.range (I - 1), (1 / 2 : ℝ) ^ (m + 1) := by
    refine Finset.sum_bij (fun j _ ↦ I - 1 - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]
      omega
    · intro a ha b hb hab
      rw [Finset.mem_Ico] at ha hb
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨I - 1 - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hbij]
  exact geom_half_sum_le_one (I - 1)

/-- Specialization of `harper_tail_geom_sum_le` to $k = 1$ with simplified numerator $2$. -/
theorem harper_tail_geom_sum_one_le {T : ℝ} (hT : Real.exp 1 < T) :
    ∑ j ∈ Finset.Ico 1 (harperIndex taoC1 taoC2 1 T),
      Real.exp (2 / harperBeta taoC1 T j) *
        Real.exp (-(harperBeta taoC1 T (j + 1))⁻¹ *
          Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3) ≤ 1 := by
  simpa only [mul_one] using harper_tail_geom_sum_le (k := 1) le_rfl hT

end Papers.arxiv_2407_20023
