module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Roberts, Emir Sezik, Eloise Lardet,
   "Ratchet-mediated resetting: Current, efficiency, and exact solution", arXiv:2405.10698 (v2),
   https://arxiv.org/abs/2405.10698, DOI: https://doi.org/10.1088/1751-8121/ad62c9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10698.Current
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Net Current Limits: Signed `κ`-Monotonicity Erratum, `κ → ∞`, and `κ → 0+`

This module formalizes the first part of the Section IV limiting analysis (`Sec:Current`,
`main.tex` lines `417`–`430`) of `arXiv:2405.10698v2`:
1. Refutation of literal global signed $\kappa$-monotonicity of $\tilde{J}$ when $\delta > 1/2$
   (`main.tex:418`).
2. Uniform large-$\kappa$ bound $|p_D - 1| \le 12 \ell^2 / \kappa$ via `dimlessMFPT`.
3. Instantaneous resetting limit $\kappa \to \infty$, `eq:CurrentInstantaneousResetting` `(24)` and
   its geometric motivation `eq:CurrentInstantaneousResettingMotivation` `(25)`, strict bound
   $1/2 - \delta$, strict monotonicity in $\ell$, and decay to $0$ as $\ell \to \infty$.
4. Weak-potential limit $\kappa \to 0^+$ yielding $\tilde{J} \to 0$ (`main.tex:429`).

## Source correspondence

* Section IV (`Sec:Current`), Eqs. `eq:CurrentInstantaneousResetting`,
  `eq:CurrentInstantaneousResettingMotivation`, and text lines `417`–`430` of `main.tex`.
-/

namespace Papers.arxiv_2405_10698

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Refutation of literal global signed `κ`-monotonicity (`main.tex:418`) -/

private lemma exp_half_bounds :
    (16487 / 10000 : ℝ) < Real.exp (1 / 2) ∧ Real.exp (1 / 2) < 16488 / 10000 := by
  have he_lo : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have he_hi : Real.exp 1 < 27182818286 / 10000000000 := by
    have := Real.exp_one_lt_d9; linarith
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hs_pos : 0 ≤ Real.exp (1 / 2) := (Real.exp_pos _).le
  constructor
  · by_contra hle
    push Not at hle
    have hpow : Real.exp (1 / 2) ^ 2 ≤ (16487 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hs_pos hle 2
    rw [hsq] at hpow
    linarith [show (16487 / 10000 : ℝ) ^ 2 < 27182818283 / 10000000000 by norm_num]
  · by_contra hge
    push Not at hge
    have hpow : (16488 / 10000 : ℝ) ^ 2 ≤ Real.exp (1 / 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hge 2
    rw [hsq] at hpow
    linarith [show (27182818286 / 10000000000 : ℝ) < (16488 / 10000 : ℝ) ^ 2 by norm_num]

private lemma exp_one_simple :
    (27182 / 10000 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 27183 / 10000 := by
  have he_lo := Real.exp_one_gt_d9
  have he_hi := Real.exp_one_lt_d9
  exact ⟨by linarith, by linarith⟩

private lemma normNetCurrent_2_2_quarter_lt : normNetCurrent 2 2 (1 / 4) < 8 / 100 := by
  have h1m : lambda1Minus 2 2 (1 / 4) ≠ 0 := by rw [lambda1Minus_def]; norm_num
  have h2m : lambda2Minus 2 2 (1 / 4) ≠ 0 := by rw [lambda2Minus_def]; norm_num
  obtain ⟨he_lo, he_hi⟩ := exp_one_simple
  obtain ⟨hs_lo, hs_hi⟩ := exp_half_bounds
  have he2_lo : (7388 / 1000 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have he2_hi : Real.exp 2 < 7390 / 1000 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hes_lo : (4481 / 1000 : ℝ) < Real.exp 1 * Real.exp (1 / 2) := by nlinarith
  have hes_hi : Real.exp 1 * Real.exp (1 / 2) < 4482 / 1000 := by nlinarith
  have he2s1_ne : Real.exp 2 - 1 ≠ 0 := by linarith
  have hexp_three_halves : Real.exp ((2 : ℝ) - 1 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
    rw [show (2 : ℝ) - 1 / 2 = 1 + 1 / 2 by norm_num, Real.exp_add]
  have hp10_hi : resetParticular1 1 2 2 (1 / 4) 0 < 178 / 1000 := by
    rw [resetParticular1_eq_gen h1m, resetParticular1Gen_def, sub_zero, Real.exp_zero,
      lambda1Minus_def, lambda1Plus_def]
    rw [show (1 / 2 : ℝ) * (1 / 4 * 2 / (Real.exp 2 - 1)) *
        (Real.exp 2 / (2 - 1 / 4 * 2) - 1 / (2 + 1 / 4 * 2)) =
        (10 * Real.exp 2 - 6) / (60 * (Real.exp 2 - 1)) by field_simp [he2s1_ne]; ring]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hp2L_lo : (170 / 100 : ℝ) < resetParticular2 1 2 2 (1 / 4) 2 := by
    rw [resetParticular2_eq_gen h2m, resetParticular2Gen_def, sub_self, Real.exp_zero,
      lambda2Minus_def, lambda2Plus_def]
    rw [show (1 / 2 : ℝ) * ((1 - 1 / 4) * 2 / (Real.exp 2 - 1)) *
        (Real.exp 2 / (2 - (1 - 1 / 4) * 2) - 1 / (2 + (1 - 1 / 4) * 2)) =
        (42 * Real.exp 2 - 6) / (28 * (Real.exp 2 - 1)) by field_simp [he2s1_ne]; ring]
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hp1a_hi : resetParticular1 1 2 2 (1 / 4) ((1 / 4 : ℝ) * 2) < 92 / 1000 := by
    rw [resetParticular1_eq_gen h1m, resetParticular1Gen_def, lambda1Minus_def, lambda1Plus_def,
      show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, hexp_three_halves]
    rw [show (1 / 2 : ℝ) * ((1 / 2 : ℝ) / (Real.exp 2 - 1)) *
        (Real.exp 1 * Real.exp (1 / 2) / (2 - 1 / 2) -
          Real.exp (1 / 2) / (2 + 1 / 2)) =
        (10 * (Real.exp 1 * Real.exp (1 / 2)) - 6 * Real.exp (1 / 2)) /
          (60 * (Real.exp 2 - 1)) by field_simp [he2s1_ne]; ring]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hp2a_lo : (236 / 1000 : ℝ) < resetParticular2 1 2 2 (1 / 4) ((1 / 4 : ℝ) * 2) := by
    rw [resetParticular2_eq_gen h2m, resetParticular2Gen_def, lambda2Minus_def, lambda2Plus_def,
      show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, hexp_three_halves]
    rw [show (1 / 2 : ℝ) * ((1 - 1 / 4) * 2 / (Real.exp 2 - 1)) *
        (Real.exp (1 / 2) / (2 - (1 - 1 / 4) * 2) -
          Real.exp 1 * Real.exp (1 / 2) / (2 + (1 - 1 / 4) * 2)) =
        (42 * Real.exp (1 / 2) - 6 * (Real.exp 1 * Real.exp (1 / 2))) /
          (28 * (Real.exp 2 - 1)) by field_simp [he2s1_ne]; ring]
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hp2L_hi : resetParticular2 1 2 2 (1 / 4) 2 < 1705 / 1000 := by
    rw [resetParticular2_eq_gen h2m, resetParticular2Gen_def, sub_self, Real.exp_zero,
      lambda2Minus_def, lambda2Plus_def]
    rw [show (1 / 2 : ℝ) * ((1 - 1 / 4) * 2 / (Real.exp 2 - 1)) *
        (Real.exp 2 / (2 - (1 - 1 / 4) * 2) - 1 / (2 + (1 - 1 / 4) * 2)) =
        (42 * Real.exp 2 - 6) / (28 * (Real.exp 2 - 1)) by field_simp [he2s1_ne]; ring]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hp10_lo : (177 / 1000 : ℝ) < resetParticular1 1 2 2 (1 / 4) 0 := by
    rw [resetParticular1_eq_gen h1m, resetParticular1Gen_def, sub_zero, Real.exp_zero,
      lambda1Minus_def, lambda1Plus_def]
    rw [show (1 / 2 : ℝ) * (1 / 4 * 2 / (Real.exp 2 - 1)) *
        (Real.exp 2 / (2 - 1 / 4 * 2) - 1 / (2 + 1 / 4 * 2)) =
        (10 * Real.exp 2 - 6) / (60 * (Real.exp 2 - 1)) by field_simp [he2s1_ne]; ring]
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have heneg2_hi : Real.exp (-2) < 136 / 1000 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (by linarith)]; linarith
  have heneg2_pos : 0 < Real.exp (-2) := Real.exp_pos _
  have hnum_hi : -(Real.exp (-2) * (resetParticular1 1 2 2 (1 / 4) 0 -
      resetParticular2 1 2 2 (1 / 4) 2) -
      (resetParticular1 1 2 2 (1 / 4) ((1 / 4 : ℝ) * 2) -
        resetParticular2 1 2 2 (1 / 4) ((1 / 4 : ℝ) * 2))) < 65 / 1000 := by
    have hdiff_neg : resetParticular1 1 2 2 (1 / 4) 0 - resetParticular2 1 2 2 (1 / 4) 2 < 0 := by
      linarith
    have hdiff_lo : -(1528 / 1000 : ℝ) <
        resetParticular1 1 2 2 (1 / 4) 0 - resetParticular2 1 2 2 (1 / 4) 2 := by linarith
    have hmul_lo : -(136 / 1000 : ℝ) * (1528 / 1000) <
        Real.exp (-2) * (resetParticular1 1 2 2 (1 / 4) 0 - resetParticular2 1 2 2 (1 / 4) 2) := by
      nlinarith
    linarith
  have hj1_lt : -(2 / 2 : ℝ) * resetDeltaB 1 2 2 (1 / 4) < 8 / 100 := by
    rw [resetDeltaB_def]
    have hdiv : -(Real.exp (-2) * (resetParticular1 1 2 2 (1 / 4) 0 -
        resetParticular2 1 2 2 (1 / 4) 2) -
        (resetParticular1 1 2 2 (1 / 4) ((1 / 4 : ℝ) * 2) -
          resetParticular2 1 2 2 (1 / 4) ((1 / 4 : ℝ) * 2))) / (1 - Real.exp (-2)) < 8 / 100 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    rw [show -(2 / 2 : ℝ) * ((Real.exp (-2) * (resetParticular1 1 2 2 (1 / 4) 0 -
        resetParticular2 1 2 2 (1 / 4) 2) -
        (resetParticular1 1 2 2 (1 / 4) ((1 / 4 : ℝ) * 2) -
          resetParticular2 1 2 2 (1 / 4) ((1 / 4 : ℝ) * 2))) / (1 - Real.exp (-2))) =
        -(Real.exp (-2) * (resetParticular1 1 2 2 (1 / 4) 0 - resetParticular2 1 2 2 (1 / 4) 2) -
          (resetParticular1 1 2 2 (1 / 4) ((1 / 4 : ℝ) * 2) -
            resetParticular2 1 2 2 (1 / 4) ((1 / 4 : ℝ) * 2))) / (1 - Real.exp (-2)) by ring]
    exact hdiv
  have hpD_lt : normDiffProb 2 2 (1 / 4) < 1 :=
    (normDiffProb_mem_Ioo (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have hpD_pos : 0 < normDiffProb 2 2 (1 / 4) :=
    (normDiffProb_mem_Ioo (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hcur_eq : normNetCurrent 2 2 (1 / 4) =
      normDiffProb 2 2 (1 / 4) * (-(2 / 2 : ℝ) * resetDeltaB 1 2 2 (1 / 4)) := by
    have hmul := resetDeltaB_mul_left (normDiffProb 2 2 (1 / 4)) 1 2 2 (1 / 4)
    rw [mul_one] at hmul
    rw [normNetCurrent_def, hmul]
    ring
  have hcur_pos : 0 < -(2 / 2 : ℝ) * resetDeltaB 1 2 2 (1 / 4) := by
    have hp := normNetCurrent_pos (ℓ := 2) (κ := 2) (δ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [hcur_eq] at hp
    exact (mul_pos_iff_of_pos_left hpD_pos).mp hp
  rw [hcur_eq]
  nlinarith

private lemma dimlessMFPT_2_6_quarter_lt_half {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    dimlessMFPT 2 6 (1 / 4) x < 1 / 2 := by
  have he6_gt : (64 : ℝ) < Real.exp 6 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      _ < Real.exp 1 ^ 6 := pow_lt_pow_left₀ he1 zero_le_two (by norm_num)
  have hex_pos : 0 < Real.exp 6 - 1 := by linarith
  rw [dimlessMFPT_apply]
  split_ifs with hlt
  · rw [dimlessMFPT1_def]
    have hx_nonneg : 0 ≤ x := hx.1
    have hx_le : x ≤ 1 / 2 := by linarith
    have h12x_le : (6 / (2 * (1 / 4 : ℝ))) * x ≤ 6 := by linarith
    have he12_ge : 1 ≤ Real.exp (6 / (2 * (1 / 4 : ℝ)) * x) :=
      Real.one_le_exp (by positivity)
    have he12_le : Real.exp (6 / (2 * (1 / 4 : ℝ)) * x) ≤ Real.exp 6 :=
      Real.exp_le_exp.mpr h12x_le
    have hen6_le : Real.exp (-6) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have ht1 : (2 * (1 - 1 / 4 : ℝ)) * Real.exp (-6) *
        (Real.exp (6 / (2 * (1 / 4 : ℝ)) * x) - 1) ≤ (3 / 2) * (Real.exp 6 - 1) := by
      have : (2 * (1 - 1 / 4 : ℝ)) * Real.exp (-6) ≤ 3 / 2 := by nlinarith
      nlinarith [Real.exp_pos (-6)]
    have ht2 : (6 : ℝ) * x * (Real.exp 6 - 1) ≤ 3 * (Real.exp 6 - 1) := by nlinarith
    have ht3 : -(2 * (Real.exp (6 / (2 * (1 / 4 : ℝ)) * x) - 1) *
        (1 - 6 + (1 / 4 : ℝ) * (2 * 6 - 1))) ≤ (9 / 2) * (Real.exp 6 - 1) := by nlinarith
    have hnum : (2 * (1 - 1 / 4 : ℝ)) * Real.exp (-6) *
          (Real.exp (6 / (2 * (1 / 4 : ℝ)) * x) - 1) +
        (6 : ℝ) * x * (Real.exp 6 - 1) -
        2 * (Real.exp (6 / (2 * (1 / 4 : ℝ)) * x) - 1) *
          (1 - 6 + (1 / 4 : ℝ) * (2 * 6 - 1)) ≤ 9 * (Real.exp 6 - 1) := by linarith
    have hmul : (2 * (1 / 4 : ℝ)) / (6 ^ 2 * (Real.exp 6 - 1)) * (9 * (Real.exp 6 - 1)) =
        1 / 8 := by field_simp [hex_pos.ne']; ring
    have hle :
        (2 * (1 / 4 : ℝ)) / (6 ^ 2 * (Real.exp 6 - 1)) *
          ((2 * (1 - 1 / 4 : ℝ)) * Real.exp (-6) *
              (Real.exp (6 / (2 * (1 / 4 : ℝ)) * x) - 1) +
            (6 : ℝ) * x * (Real.exp 6 - 1) -
            2 * (Real.exp (6 / (2 * (1 / 4 : ℝ)) * x) - 1) *
              (1 - 6 + (1 / 4 : ℝ) * (2 * 6 - 1))) ≤
          (2 * (1 / 4 : ℝ)) / (6 ^ 2 * (Real.exp 6 - 1)) * (9 * (Real.exp 6 - 1)) :=
      mul_le_mul_of_nonneg_left hnum (by positivity)
    linarith
  · rw [dimlessMFPT2_def]
    have hx_ge : 1 / 2 ≤ x := by linarith
    have hx_le : x ≤ 2 := hx.2
    have harg : (x / 2 - 1 / 4) / (1 - 1 / 4 : ℝ) = (2 * x - 1) / 3 := by ring
    have harg_nonneg : 0 ≤ (x / 2 - 1 / 4) / (1 - 1 / 4 : ℝ) := by rw [harg]; linarith
    have ht1 : (2 * (1 / 4 : ℝ)) *
        (Real.exp (-6 * ((x / 2 - 1 / 4) / (1 - 1 / 4 : ℝ))) - Real.exp (-6)) ≤ 1 / 2 := by
      have h1 : Real.exp (-6 * ((x / 2 - 1 / 4) / (1 - 1 / 4 : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have h2 : 0 ≤ Real.exp (-6) := (Real.exp_pos _).le
      linarith
    have ht2 : Real.exp 6 * 6 * (2 - x) ≤ 9 * Real.exp 6 := by
      have := Real.exp_pos (6 : ℝ); nlinarith
    have ht3 : 0 ≤ 2 * Real.exp (6 - 6 / (1 - 1 / 4 : ℝ) * (x / 2 - 1 / 4)) *
        (1 / 4 + 6 - 2 * (1 / 4) * 6) := by positivity
    have ht4 : x * 6 + 2 * (1 / 4 : ℝ) * (1 - 2 * 6) ≤ 13 / 2 := by linarith
    have hnum : 2 * (1 / 4 : ℝ) *
          (Real.exp (-6 * ((x / 2 - 1 / 4) / (1 - 1 / 4 : ℝ))) - Real.exp (-6)) +
        Real.exp 6 * 6 * (2 - x) -
        2 * Real.exp (6 - 6 / (1 - 1 / 4 : ℝ) * (x / 2 - 1 / 4)) *
          (1 / 4 + 6 - 2 * (1 / 4) * 6) + (x * 6 + 2 * (1 / 4) * (1 - 2 * 6)) ≤
        9 * Real.exp 6 + 7 := by linarith
    have hle := mul_le_mul_of_nonneg_left hnum (by positivity :
      0 ≤ (2 * (1 - 1 / 4 : ℝ)) / (6 ^ 2 * (Real.exp 6 - 1)))
    have hcmp : (2 * (1 - 1 / 4 : ℝ)) / (6 ^ 2 * (Real.exp 6 - 1)) * (9 * Real.exp 6 + 7) <
        1 / 2 := by
      rw [show (2 * (1 - 1 / 4 : ℝ)) / (6 ^ 2 * (Real.exp 6 - 1)) * (9 * Real.exp 6 + 7) =
          (9 * Real.exp 6 + 7) / (24 * (Real.exp 6 - 1)) by field_simp [hex_pos.ne']; ring,
        div_lt_iff₀ (by linarith)]
      linarith
    exact lt_of_le_of_lt hle hcmp

private lemma normNetCurrent_2_6_quarter_gt : (9 / 100 : ℝ) < normNetCurrent 2 6 (1 / 4) := by
  have h1m : lambda1Minus 2 6 (1 / 4) ≠ 0 := by rw [lambda1Minus_def]; norm_num
  have h2m : lambda2Minus 2 6 (1 / 4) ≠ 0 := by rw [lambda2Minus_def]; norm_num
  obtain ⟨he_lo, he_hi⟩ := exp_one_simple
  obtain ⟨hs_lo, hs_hi⟩ := exp_half_bounds
  have he2_lo : (7388 / 1000 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have he2_hi : Real.exp 2 < 7390 / 1000 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hes_lo : (4481 / 1000 : ℝ) < Real.exp 1 * Real.exp (1 / 2) := by nlinarith
  have hes_hi : Real.exp 1 * Real.exp (1 / 2) < 4482 / 1000 := by nlinarith
  have he2s1_ne : Real.exp 2 - 1 ≠ 0 := by linarith
  have hexp_three_halves : Real.exp ((2 : ℝ) - 1 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
    rw [show (2 : ℝ) - 1 / 2 = 1 + 1 / 2 by norm_num, Real.exp_add]
  have hp10_hi : resetParticular1 1 2 6 (1 / 4) 0 < 5 / 100 := by
    rw [resetParticular1_eq_gen h1m, resetParticular1Gen_def, sub_zero, Real.exp_zero,
      lambda1Minus_def, lambda1Plus_def]
    rw [show (1 / 2 : ℝ) * (1 / 4 * 2 / (Real.exp 2 - 1)) *
        (Real.exp 2 / (6 - 1 / 4 * 2) - 1 / (6 + 1 / 4 * 2)) =
        (26 * Real.exp 2 - 22) / (572 * (Real.exp 2 - 1)) by field_simp [he2s1_ne]; ring]
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hp2L_lo : (17 / 100 : ℝ) < resetParticular2 1 2 6 (1 / 4) 2 := by
    rw [resetParticular2_eq_gen h2m, resetParticular2Gen_def, sub_self, Real.exp_zero,
      lambda2Minus_def, lambda2Plus_def]
    rw [show (1 / 2 : ℝ) * ((1 - 1 / 4) * 2 / (Real.exp 2 - 1)) *
        (Real.exp 2 / (6 - (1 - 1 / 4) * 2) - 1 / (6 + (1 - 1 / 4) * 2)) =
        (30 * Real.exp 2 - 18) / (180 * (Real.exp 2 - 1)) by field_simp [he2s1_ne]; ring]
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hp1a_lo : (21 / 1000 : ℝ) < resetParticular1 1 2 6 (1 / 4) ((1 / 4 : ℝ) * 2) := by
    rw [resetParticular1_eq_gen h1m, resetParticular1Gen_def, lambda1Minus_def, lambda1Plus_def,
      show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, hexp_three_halves]
    rw [show (1 / 2 : ℝ) * ((1 / 2 : ℝ) / (Real.exp 2 - 1)) *
        (Real.exp 1 * Real.exp (1 / 2) / (6 - 1 / 2) -
          Real.exp (1 / 2) / (6 + 1 / 2)) =
        (26 * (Real.exp 1 * Real.exp (1 / 2)) - 22 * Real.exp (1 / 2)) /
          (572 * (Real.exp 2 - 1)) by field_simp [he2s1_ne]; ring]
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hp2a_hi : resetParticular2 1 2 6 (1 / 4) ((1 / 4 : ℝ) * 2) < -(25 / 1000 : ℝ) := by
    rw [resetParticular2_eq_gen h2m, resetParticular2Gen_def, lambda2Minus_def, lambda2Plus_def,
      show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, hexp_three_halves]
    rw [show (1 / 2 : ℝ) * ((1 - 1 / 4) * 2 / (Real.exp 2 - 1)) *
        (Real.exp (1 / 2) / (6 - (1 - 1 / 4) * 2) -
          Real.exp 1 * Real.exp (1 / 2) / (6 + (1 - 1 / 4) * 2)) =
        (30 * Real.exp (1 / 2) - 18 * (Real.exp 1 * Real.exp (1 / 2))) /
          (180 * (Real.exp 2 - 1)) by field_simp [he2s1_ne]; ring]
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hj1_gt : (138 / 1000 : ℝ) < -(6 / 2 : ℝ) * resetDeltaB 1 2 6 (1 / 4) := by
    have heneg6_pos : 0 < Real.exp (-6) := Real.exp_pos _
    have h1mek_lt : 1 - Real.exp (-6) < 1 := by linarith
    have h1mek_pos : 0 < 1 - Real.exp (-6) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    set N : ℝ := Real.exp (-6) * (resetParticular1 1 2 6 (1 / 4) 0 -
        resetParticular2 1 2 6 (1 / 4) 2) -
      (resetParticular1 1 2 6 (1 / 4) ((1 / 4 : ℝ) * 2) -
        resetParticular2 1 2 6 (1 / 4) ((1 / 4 : ℝ) * 2))
    have hnum_gt : (46 / 1000 : ℝ) < -N := by
      have hneg_prod : 0 < -(Real.exp (-6) *
          (resetParticular1 1 2 6 (1 / 4) 0 - resetParticular2 1 2 6 (1 / 4) 2)) := by nlinarith
      dsimp only [N]
      linarith
    rw [resetDeltaB_def]
    change (138 / 1000 : ℝ) < -(6 / 2 : ℝ) * (N / (1 - Real.exp (-6)))
    rw [show -(6 / 2 : ℝ) * (N / (1 - Real.exp (-6))) = (-3 * N) / (1 - Real.exp (-6)) by ring,
      lt_div_iff₀ h1mek_pos]
    linarith
  have hrp_lt : resetProb 1 2 6 (1 / 4) < 1 / 2 := by
    rw [resetProb_def, resetProb1_def, resetProb2_def,
      resetProb_eq_integral_diffDensity_mul_mfpt 1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)]
    have hc_mfpt := continuousOn_dimlessMFPT (ℓ := 2) (κ := 6) (δ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)
    have hc_pd : ContinuousOn (diffDensity (1 : ℝ) 2) (Set.Icc 0 2) :=
      (continuous_diffDensity (1 : ℝ) 2).continuousOn
    have hlt_int : ∫ x in (0 : ℝ)..2, diffDensity (1 : ℝ) 2 x * dimlessMFPT 2 6 (1 / 4) x <
        ∫ x in (0 : ℝ)..2, diffDensity (1 : ℝ) 2 x * (1 / 2) := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by norm_num) (hc_pd.mul hc_mfpt) (hc_pd.mul continuousOn_const) (fun x hx ↦ ?_)
        ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
      · exact mul_le_mul_of_nonneg_left (dimlessMFPT_2_6_quarter_lt_half ⟨hx.1.le, hx.2⟩).le
          (diffDensity_pos zero_lt_one (by norm_num) x).le
      · exact mul_lt_mul_of_pos_left (dimlessMFPT_2_6_quarter_lt_half ⟨by norm_num, by norm_num⟩)
          (diffDensity_pos zero_lt_one (by norm_num) 1)
    have hrhs : ∫ x in (0 : ℝ)..2, diffDensity (1 : ℝ) 2 x * (1 / 2) = 1 / 2 := by
      rw [intervalIntegral.integral_mul_const, integral_diffDensity 1 2 (by norm_num), one_mul]
    linarith
  have hpD_gt : (2 / 3 : ℝ) < normDiffProb 2 6 (1 / 4) := by
    rw [normDiffProb_def, lt_div_iff₀ (by
      have := resetProb_pos zero_lt_one (ℓ := 2) (κ := 6) (δ := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith)]
    linarith
  have hmul := resetDeltaB_mul_left (normDiffProb 2 6 (1 / 4)) 1 2 6 (1 / 4)
  rw [mul_one] at hmul
  rw [normNetCurrent_def, hmul]
  calc (9 / 100 : ℝ) < (2 / 3) * (138 / 1000) := by norm_num
    _ < normDiffProb 2 6 (1 / 4) * (-(6 / 2 : ℝ) * resetDeltaB 1 2 6 (1 / 4)) := by nlinarith
    _ = -(6 / 2) * (normDiffProb 2 6 (1 / 4) * resetDeltaB 1 2 6 (1 / 4)) := by ring

/-- Erratum disproof (`main.tex:418`): literal global monotonicity of the signed current
$\tilde{J}$ in $\kappa$ holds when $\delta < 1/2$ at the tested pair (`0 < \tilde{J}(2, 2, 1/4) <
\tilde{J}(2, 6, 1/4)`), but fails on the right-skewed branch $\delta > 1/2$ because
$\tilde{J}(2, 6, 3/4) < \tilde{J}(2, 2, 3/4) < 0$. -/
theorem normNetCurrent_not_monotone_kappa_signed :
    (0 < normNetCurrent 2 2 (1 / 4) ∧ normNetCurrent 2 2 (1 / 4) < 8 / 100 ∧
      9 / 100 < normNetCurrent 2 6 (1 / 4)) ∧
      (normNetCurrent 2 6 (3 / 4) < normNetCurrent 2 2 (3 / 4) ∧
        normNetCurrent 2 2 (3 / 4) < 0) := by
  have h1 := normNetCurrent_pos (ℓ := 2) (κ := 2) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := normNetCurrent_2_2_quarter_lt
  have h3 := normNetCurrent_2_6_quarter_gt
  have r1 := normNetCurrent_reflect (ℓ := 2) (κ := 2) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have r2 := normNetCurrent_reflect (ℓ := 2) (κ := 6) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at r1 r2
  refine ⟨⟨h1, h2, h3⟩, ⟨by linarith, by linarith⟩⟩

/-! ### Uniform large-`κ` bound on `resetProb 1 ℓ κ δ` via MFPT -/

private lemma dimlessMFPT_le_of_one_le {ℓ κ δ x : ℝ}
    (hℓ : 0 < ℓ) (hκ : 1 ≤ κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : x ∈ Set.Icc 0 ℓ) :
    dimlessMFPT ℓ κ δ x ≤ 12 * ℓ ^ 2 / κ := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hexp_ge : 2 ≤ Real.exp κ := by linarith [Real.add_one_le_exp κ]
  have hexp_sub_pos : 0 < Real.exp κ - 1 := by linarith
  have hexp_ratio : Real.exp κ / (Real.exp κ - 1) ≤ 2 := by
    rw [div_le_iff₀ hexp_sub_pos]; linarith
  rw [dimlessMFPT_apply]
  split_ifs with hlt
  · rw [dimlessMFPT1_def]
    have harg_le : κ / (ℓ * δ) * x ≤ κ := by
      have h1 : x ≤ ℓ * δ := hlt.le.trans (le_of_eq (mul_comm _ _))
      calc κ / (ℓ * δ) * x ≤ κ / (ℓ * δ) * (ℓ * δ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = κ := div_mul_cancel₀ κ (mul_pos hℓ hδ0).ne'
    have he_ge : 1 ≤ Real.exp (κ / (ℓ * δ) * x) :=
      Real.one_le_exp (mul_nonneg (by positivity) hx.1)
    have he_le : Real.exp (κ / (ℓ * δ) * x) ≤ Real.exp κ := Real.exp_le_exp.mpr harg_le
    have hen_le : Real.exp (-κ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hcoef_lo : -(1 + κ) ≤ 1 - κ + δ * (2 * κ - 1) := by
      have : -1 ≤ 2 * δ - 1 := by linarith
      have : -(1 : ℝ) * κ ≤ (2 * δ - 1) * κ := mul_le_mul_of_nonneg_right this hκ_pos.le
      linarith
    have ht1 : ℓ * (1 - δ) * Real.exp (-κ) * (Real.exp (κ / (ℓ * δ) * x) - 1) ≤
        ℓ * (Real.exp κ - 1) := by
      have hprod : ℓ * (1 - δ) * Real.exp (-κ) ≤ ℓ := by
        calc ℓ * (1 - δ) * Real.exp (-κ) ≤ ℓ * 1 * 1 := by
              gcongr; linarith
          _ = ℓ := by ring
      have hex_sub : Real.exp (κ / (ℓ * δ) * x) - 1 ≤ Real.exp κ - 1 := by linarith
      exact mul_le_mul hprod hex_sub (by linarith) hℓ.le
    have ht2 : κ * x * (Real.exp κ - 1) ≤ κ * ℓ * (Real.exp κ - 1) := by
      gcongr; exact hx.2
    have ht3 : -(ℓ * (Real.exp (κ / (ℓ * δ) * x) - 1) * (1 - κ + δ * (2 * κ - 1))) ≤
        ℓ * (1 + κ) * (Real.exp κ - 1) := by
      have h1 : -(ℓ * (Real.exp (κ / (ℓ * δ) * x) - 1) * (1 - κ + δ * (2 * κ - 1))) ≤
          ℓ * (Real.exp (κ / (ℓ * δ) * x) - 1) * (1 + κ) := by
        calc -(ℓ * (Real.exp (κ / (ℓ * δ) * x) - 1) * (1 - κ + δ * (2 * κ - 1)))
            = (ℓ * (Real.exp (κ / (ℓ * δ) * x) - 1)) * (-(1 - κ + δ * (2 * κ - 1))) := by ring
          _ ≤ (ℓ * (Real.exp (κ / (ℓ * δ) * x) - 1)) * (1 + κ) :=
              mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hℓ.le (by linarith))
      have h2 : ℓ * (Real.exp (κ / (ℓ * δ) * x) - 1) * (1 + κ) ≤
          ℓ * (Real.exp κ - 1) * (1 + κ) := by gcongr
      linarith
    have hnum : ℓ * (1 - δ) * Real.exp (-κ) * (Real.exp (κ / (ℓ * δ) * x) - 1) +
          κ * x * (Real.exp κ - 1) -
          ℓ * (Real.exp (κ / (ℓ * δ) * x) - 1) * (1 - κ + δ * (2 * κ - 1)) ≤
        2 * ℓ * (1 + κ) * (Real.exp κ - 1) := by linarith
    have hpre : ℓ * δ / (κ ^ 2 * (Real.exp κ - 1)) ≤ ℓ / (κ ^ 2 * (Real.exp κ - 1)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_of_le_one_right hℓ.le hδ1.le
    calc ℓ * δ / (κ ^ 2 * (Real.exp κ - 1)) *
            (ℓ * (1 - δ) * Real.exp (-κ) * (Real.exp (κ / (ℓ * δ) * x) - 1) +
              κ * x * (Real.exp κ - 1) -
              ℓ * (Real.exp (κ / (ℓ * δ) * x) - 1) * (1 - κ + δ * (2 * κ - 1)))
        ≤ ℓ * δ / (κ ^ 2 * (Real.exp κ - 1)) * (2 * ℓ * (1 + κ) * (Real.exp κ - 1)) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ ≤ ℓ / (κ ^ 2 * (Real.exp κ - 1)) * (2 * ℓ * (1 + κ) * (Real.exp κ - 1)) :=
          mul_le_mul_of_nonneg_right hpre (by positivity)
      _ = 2 * ℓ ^ 2 * (1 + κ) / κ ^ 2 := by field_simp [hκ_pos.ne', hexp_sub_pos.ne']
      _ ≤ 12 * ℓ ^ 2 / κ := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hκ_pos) hκ_pos]
          have hκ2 : 2 * (1 + κ) * κ ≤ 12 * κ ^ 2 := by nlinarith
          calc 2 * ℓ ^ 2 * (1 + κ) * κ = ℓ ^ 2 * (2 * (1 + κ) * κ) := by ring
            _ ≤ ℓ ^ 2 * (12 * κ ^ 2) := mul_le_mul_of_nonneg_left hκ2 (sq_nonneg ℓ)
            _ = 12 * ℓ ^ 2 * κ ^ 2 := by ring
  · rw [dimlessMFPT2_def]
    have harg_nonneg : 0 ≤ (x / ℓ - δ) / (1 - δ) := by
      apply div_nonneg _ h1δ_pos.le
      rw [sub_nonneg, le_div_iff₀ hℓ]
      exact not_lt.mp hlt
    have harg_le : (x / ℓ - δ) / (1 - δ) ≤ 1 := by
      rw [div_le_one h1δ_pos, sub_le_sub_iff_right]
      exact (div_le_one hℓ).mpr hx.2
    have ht1 : ℓ * δ * (Real.exp (-κ * ((x / ℓ - δ) / (1 - δ))) - Real.exp (-κ)) ≤
        ℓ * Real.exp κ := by
      have h1 : Real.exp (-κ * ((x / ℓ - δ) / (1 - δ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have h2 : 0 ≤ Real.exp (-κ) := (Real.exp_pos _).le
      have h3 : (1 : ℝ) ≤ Real.exp κ := by linarith
      calc ℓ * δ * (Real.exp (-κ * ((x / ℓ - δ) / (1 - δ))) - Real.exp (-κ))
          ≤ ℓ * δ * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ ℓ * 1 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hℓ.le hδ1.le) zero_le_one
        _ ≤ ℓ * Real.exp κ := by gcongr
    have ht2 : Real.exp κ * κ * (ℓ - x) ≤ ℓ * κ * Real.exp κ := by
      calc Real.exp κ * κ * (ℓ - x)
          ≤ Real.exp κ * κ * ℓ := mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by positivity)
        _ = ℓ * κ * Real.exp κ := by ring
    have ht3 : -(ℓ * Real.exp (κ - (κ / (1 - δ)) * (x / ℓ - δ)) * (δ + κ - 2 * δ * κ)) ≤
        ℓ * (1 + κ) * Real.exp κ := by
      have harg2 : κ - (κ / (1 - δ)) * (x / ℓ - δ) ≤ κ := by
        have : 0 ≤ (κ / (1 - δ)) * (x / ℓ - δ) := by
          apply mul_nonneg (by positivity)
          rw [sub_nonneg, le_div_iff₀ hℓ]; exact not_lt.mp hlt
        linarith
      have hexp2 : Real.exp (κ - (κ / (1 - δ)) * (x / ℓ - δ)) ≤ Real.exp κ :=
        Real.exp_le_exp.mpr harg2
      have hcoef : -(1 + κ) ≤ δ + κ - 2 * δ * κ := by
        have : -1 ≤ 1 - 2 * δ := by linarith
        have : -(1 : ℝ) * κ ≤ (1 - 2 * δ) * κ := mul_le_mul_of_nonneg_right this hκ_pos.le
        linarith
      calc -(ℓ * Real.exp (κ - (κ / (1 - δ)) * (x / ℓ - δ)) * (δ + κ - 2 * δ * κ))
          = (ℓ * Real.exp (κ - (κ / (1 - δ)) * (x / ℓ - δ))) * (-(δ + κ - 2 * δ * κ)) := by ring
        _ ≤ (ℓ * Real.exp (κ - (κ / (1 - δ)) * (x / ℓ - δ))) * (1 + κ) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (ℓ * Real.exp κ) * (1 + κ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp2 hℓ.le) (by positivity)
        _ = ℓ * (1 + κ) * Real.exp κ := by ring
    have ht4 : x * κ + ℓ * δ * (1 - 2 * κ) ≤ ℓ * (1 + κ) * Real.exp κ := by
      have h2_neg : δ * (1 - 2 * κ) ≤ 1 := by nlinarith
      have h1 : x * κ + ℓ * δ * (1 - 2 * κ) ≤ ℓ * (1 + κ) := by
        calc x * κ + ℓ * δ * (1 - 2 * κ)
            = x * κ + ℓ * (δ * (1 - 2 * κ)) := by ring
          _ ≤ ℓ * κ + ℓ * 1 :=
              add_le_add (mul_le_mul_of_nonneg_right hx.2 hκ_pos.le)
                (mul_le_mul_of_nonneg_left h2_neg hℓ.le)
          _ = ℓ * (1 + κ) := by ring
      have h2 : (1 : ℝ) ≤ Real.exp κ := by linarith
      calc x * κ + ℓ * δ * (1 - 2 * κ)
          ≤ ℓ * (1 + κ) * 1 := by linarith
        _ ≤ ℓ * (1 + κ) * Real.exp κ := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hnum : ℓ * δ * (Real.exp (-κ * ((x / ℓ - δ) / (1 - δ))) - Real.exp (-κ)) +
          Real.exp κ * κ * (ℓ - x) -
          ℓ * Real.exp (κ - (κ / (1 - δ)) * (x / ℓ - δ)) * (δ + κ - 2 * δ * κ) +
          (x * κ + ℓ * δ * (1 - 2 * κ)) ≤
        3 * ℓ * (1 + κ) * Real.exp κ := by linarith
    have hpre : ℓ * (1 - δ) / (κ ^ 2 * (Real.exp κ - 1)) ≤ ℓ / (κ ^ 2 * (Real.exp κ - 1)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_of_le_one_right hℓ.le (by linarith)
    calc ℓ * (1 - δ) / (κ ^ 2 * (Real.exp κ - 1)) *
            (ℓ * δ * (Real.exp (-κ * ((x / ℓ - δ) / (1 - δ))) - Real.exp (-κ)) +
              Real.exp κ * κ * (ℓ - x) -
              ℓ * Real.exp (κ - (κ / (1 - δ)) * (x / ℓ - δ)) * (δ + κ - 2 * δ * κ) +
              (x * κ + ℓ * δ * (1 - 2 * κ)))
        ≤ ℓ * (1 - δ) / (κ ^ 2 * (Real.exp κ - 1)) * (3 * ℓ * (1 + κ) * Real.exp κ) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ ≤ ℓ / (κ ^ 2 * (Real.exp κ - 1)) * (3 * ℓ * (1 + κ) * Real.exp κ) :=
          mul_le_mul_of_nonneg_right hpre (by positivity)
      _ = (3 * ℓ ^ 2 * (1 + κ) / κ ^ 2) * (Real.exp κ / (Real.exp κ - 1)) := by
          field_simp [hκ_pos.ne', hexp_sub_pos.ne']
      _ ≤ (3 * ℓ ^ 2 * (1 + κ) / κ ^ 2) * 2 := mul_le_mul_of_nonneg_left hexp_ratio (by positivity)
      _ ≤ 12 * ℓ ^ 2 / κ := by
          rw [show 3 * ℓ ^ 2 * (1 + κ) / κ ^ 2 * 2 = 6 * ℓ ^ 2 * (1 + κ) / κ ^ 2 by ring,
            div_le_div_iff₀ (sq_pos_of_pos hκ_pos) hκ_pos]
          have hκ2 : 6 * (1 + κ) * κ ≤ 12 * κ ^ 2 := by nlinarith
          calc 6 * ℓ ^ 2 * (1 + κ) * κ = ℓ ^ 2 * (6 * (1 + κ) * κ) := by ring
            _ ≤ ℓ ^ 2 * (12 * κ ^ 2) := mul_le_mul_of_nonneg_left hκ2 (sq_nonneg ℓ)
            _ = 12 * ℓ ^ 2 * κ ^ 2 := by ring

/-- Uniform large-$\kappa$ decay bound $|p_D(\ell, \kappa, \delta) - 1| \le 12 \ell^2 / \kappa$
for $\kappa \ge 1$ and $\delta \in (0, 1)$, used in the joint $(\kappa, \delta) \to (\infty, 0^+)$
limit. -/
theorem normDiffProb_sub_one_abs_le {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 1 ≤ κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    |normDiffProb ℓ κ δ - 1| ≤ 12 * ℓ ^ 2 / κ := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hr_pos : 0 < resetProb 1 ℓ κ δ := resetProb_pos zero_lt_one hℓ hκ_pos hδ0 hδ1
  have hr_le : resetProb 1 ℓ κ δ ≤ 12 * ℓ ^ 2 / κ := by
    rw [resetProb_def, resetProb1_def, resetProb2_def,
      resetProb_eq_integral_diffDensity_mul_mfpt 1 hℓ hκ_pos hδ0 hδ1]
    have hpd : ContinuousOn (diffDensity (1 : ℝ) ℓ) (Set.Icc 0 ℓ) :=
      (continuous_diffDensity (1 : ℝ) ℓ).continuousOn
    have hmfpt := continuousOn_dimlessMFPT hℓ hκ_pos hδ0
    have hint1 : IntervalIntegrable (fun x ↦ diffDensity 1 ℓ x * dimlessMFPT ℓ κ δ x)
        volume 0 ℓ := (hpd.mul hmfpt).intervalIntegrable_of_Icc hℓ.le
    have hint2 : IntervalIntegrable (fun x ↦ diffDensity 1 ℓ x * (12 * ℓ ^ 2 / κ))
        volume 0 ℓ := (hpd.mul continuousOn_const).intervalIntegrable_of_Icc hℓ.le
    have hle := intervalIntegral.integral_mono_on hℓ.le hint1 hint2 fun x hx ↦
      mul_le_mul_of_nonneg_left (dimlessMFPT_le_of_one_le hℓ hκ hδ0 hδ1 hx)
        (diffDensity_pos zero_lt_one hℓ x).le
    rwa [intervalIntegral.integral_mul_const, integral_diffDensity 1 ℓ hℓ.ne', one_mul] at hle
  have hp_mem := normDiffProb_mem_Ioo hℓ hκ_pos hδ0 hδ1
  rw [abs_of_neg (sub_neg.mpr hp_mem.2), neg_sub, normDiffProb_def]
  have hden : 1 ≤ 1 + resetProb 1 ℓ κ δ := by linarith
  calc 1 - 1 / (1 + resetProb 1 ℓ κ δ)
      = resetProb 1 ℓ κ δ / (1 + resetProb 1 ℓ κ δ) := by
          field_simp [(by linarith : 1 + resetProb 1 ℓ κ δ ≠ 0)]; ring
    _ ≤ resetProb 1 ℓ κ δ / 1 := div_le_div_of_nonneg_left hr_pos.le zero_lt_one hden
    _ = resetProb 1 ℓ κ δ := div_one _
    _ ≤ 12 * ℓ ^ 2 / κ := hr_le

/-! ### Instantaneous resetting limit `κ → ∞` (`Eqs. (24)–(25)`) -/

/-- Instantaneous stochastic resetting limit `eq:CurrentInstantaneousResetting` (Eq. `(24)`):
$\tilde{J}_\infty(\ell, \delta) = \frac{\sinh((1 - 2\delta)\ell / 2)}{2 \sinh(\ell / 2)}$. -/
noncomputable def instResetCurrentLimit (ℓ δ : ℝ) : ℝ :=
  Real.sinh ((1 - 2 * δ) * ℓ / 2) / (2 * Real.sinh (ℓ / 2))

theorem instResetCurrentLimit_def (ℓ δ : ℝ) :
    instResetCurrentLimit ℓ δ =
      Real.sinh ((1 - 2 * δ) * ℓ / 2) / (2 * Real.sinh (ℓ / 2)) := by rfl

theorem instResetCurrentLimit_reflect (ℓ δ : ℝ) :
    instResetCurrentLimit ℓ (1 - δ) = -instResetCurrentLimit ℓ δ := by
  rw [instResetCurrentLimit_def, instResetCurrentLimit_def,
    show (1 - 2 * (1 - δ)) * ℓ / 2 = -((1 - 2 * δ) * ℓ / 2) by ring, Real.sinh_neg, neg_div]

private lemma normNetCurrentKernel_deriv (ℓ δ t : ℝ) :
    HasDerivAt (normNetCurrentKernel ℓ δ)
      (-(δ * ℓ) ^ 2 * Real.cosh (ℓ / 2 - δ * ℓ * t) +
        ((1 - δ) * ℓ) ^ 2 * Real.cosh (ℓ / 2 - (1 - δ) * ℓ * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ℓ / 2 - δ * ℓ * s) (-(δ * ℓ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (δ * ℓ)).const_sub (ℓ / 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ ℓ / 2 - (1 - δ) * ℓ * s) (-((1 - δ) * ℓ)) t := by
    simpa using ((hasDerivAt_id t).const_mul ((1 - δ) * ℓ)).const_sub (ℓ / 2)
  have hd := (h1.sinh.const_mul (δ * ℓ)).sub (h2.sinh.const_mul ((1 - δ) * ℓ))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    dsimp only [Pi.sub_apply]; rw [normNetCurrentKernel_def])).congr_deriv ?_
  ring

private lemma abs_normNetCurrentKernel_le {ℓ δ t : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |normNetCurrentKernel ℓ δ t| ≤ ℓ * Real.sinh (ℓ / 2) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have h_a_nonneg : 0 ≤ δ * ℓ * t := mul_nonneg (mul_pos hδ0 hℓ).le ht.1
  have h_a_le : δ * ℓ * t ≤ ℓ :=
    (mul_le_of_le_one_right (mul_pos hδ0 hℓ).le ht.2).trans (mul_le_of_le_one_left hℓ.le hδ1.le)
  have h_b_nonneg : 0 ≤ (1 - δ) * ℓ * t := mul_nonneg (mul_pos h1δ hℓ).le ht.1
  have h_b_le : (1 - δ) * ℓ * t ≤ ℓ :=
    (mul_le_of_le_one_right (mul_pos h1δ hℓ).le ht.2).trans
      (mul_le_of_le_one_left hℓ.le (by linarith))
  have habs_a : |ℓ / 2 - δ * ℓ * t| ≤ ℓ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_b : |ℓ / 2 - (1 - δ) * ℓ * t| ≤ ℓ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsa : |Real.sinh (ℓ / 2 - δ * ℓ * t)| ≤ Real.sinh (ℓ / 2) := by
    rw [abs_le, ← Real.sinh_neg]
    exact ⟨Real.sinh_le_sinh.mpr (abs_le.mp habs_a).1,
      Real.sinh_le_sinh.mpr (abs_le.mp habs_a).2⟩
  have hsb : |Real.sinh (ℓ / 2 - (1 - δ) * ℓ * t)| ≤ Real.sinh (ℓ / 2) := by
    rw [abs_le, ← Real.sinh_neg]
    exact ⟨Real.sinh_le_sinh.mpr (abs_le.mp habs_b).1,
      Real.sinh_le_sinh.mpr (abs_le.mp habs_b).2⟩
  rw [normNetCurrentKernel_def]
  calc |δ * ℓ * Real.sinh (ℓ / 2 - δ * ℓ * t) -
          (1 - δ) * ℓ * Real.sinh (ℓ / 2 - (1 - δ) * ℓ * t)|
      ≤ |δ * ℓ * Real.sinh (ℓ / 2 - δ * ℓ * t)| +
          |(1 - δ) * ℓ * Real.sinh (ℓ / 2 - (1 - δ) * ℓ * t)| := abs_sub _ _
    _ = (δ * ℓ) * |Real.sinh (ℓ / 2 - δ * ℓ * t)| +
          ((1 - δ) * ℓ) * |Real.sinh (ℓ / 2 - (1 - δ) * ℓ * t)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hδ0, abs_of_pos hℓ, abs_of_pos h1δ]
    _ ≤ (δ * ℓ) * Real.sinh (ℓ / 2) + ((1 - δ) * ℓ) * Real.sinh (ℓ / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hsa (mul_pos hδ0 hℓ).le)
          (mul_le_mul_of_nonneg_left hsb (mul_pos h1δ hℓ).le)
    _ = ℓ * Real.sinh (ℓ / 2) := by ring

/-- Quantitative rate bound for $\tilde{J}(\ell, \kappa, \delta) \to
\tilde{J}_\infty(\ell, \delta)$ as $\kappa \to \infty$, uniform in $\delta \in (0, 1)$. -/
theorem normNetCurrent_sub_instReset_bound {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 1 ≤ κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    |normNetCurrent ℓ κ δ - instResetCurrentLimit ℓ δ| ≤
      24 * ℓ ^ 2 / κ +
        (2 * Real.exp (-κ) + 2 * ℓ * Real.cosh (ℓ / 2) / (κ * Real.sinh (ℓ / 2))) := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hS : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.mpr (half_pos hℓ)
  have h1mek : 0 < 1 - Real.exp (-κ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  let H' : ℝ → ℝ := fun t ↦
    -(δ * ℓ) ^ 2 * Real.cosh (ℓ / 2 - δ * ℓ * t) +
      ((1 - δ) * ℓ) ^ 2 * Real.cosh (ℓ / 2 - (1 - δ) * ℓ * t)
  have hH'_cont : Continuous H' := by dsimp only [H']; continuity
  have hH'_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |H' t| ≤ 2 * ℓ ^ 2 * Real.cosh (ℓ / 2) :=
    fun t ht ↦ by
      have ha0 : 0 ≤ δ * ℓ * t := mul_nonneg (mul_pos hδ0 hℓ).le ht.1
      have ha1 : δ * ℓ * t ≤ ℓ :=
        (mul_le_of_le_one_right (mul_pos hδ0 hℓ).le ht.2).trans (mul_le_of_le_one_left hℓ.le hδ1.le)
      have hb0 : 0 ≤ (1 - δ) * ℓ * t := mul_nonneg (mul_pos h1δ hℓ).le ht.1
      have hb1 : (1 - δ) * ℓ * t ≤ ℓ :=
        (mul_le_of_le_one_right (mul_pos h1δ hℓ).le ht.2).trans
          (mul_le_of_le_one_left hℓ.le (by linarith))
      have habs_a : |ℓ / 2 - δ * ℓ * t| ≤ ℓ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have habs_b : |ℓ / 2 - (1 - δ) * ℓ * t| ≤ ℓ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hca : Real.cosh (ℓ / 2 - δ * ℓ * t) ≤ Real.cosh (ℓ / 2) :=
        Real.cosh_le_cosh.mpr (habs_a.trans_eq (abs_of_pos (half_pos hℓ)).symm)
      have hcb : Real.cosh (ℓ / 2 - (1 - δ) * ℓ * t) ≤ Real.cosh (ℓ / 2) :=
        Real.cosh_le_cosh.mpr (habs_b.trans_eq (abs_of_pos (half_pos hℓ)).symm)
      dsimp only [H']
      calc |-(δ * ℓ) ^ 2 * Real.cosh (ℓ / 2 - δ * ℓ * t) +
              ((1 - δ) * ℓ) ^ 2 * Real.cosh (ℓ / 2 - (1 - δ) * ℓ * t)|
          ≤ |-(δ * ℓ) ^ 2 * Real.cosh (ℓ / 2 - δ * ℓ * t)| +
              |((1 - δ) * ℓ) ^ 2 * Real.cosh (ℓ / 2 - (1 - δ) * ℓ * t)| := abs_add_le _ _
        _ = (δ * ℓ) ^ 2 * Real.cosh (ℓ / 2 - δ * ℓ * t) +
              ((1 - δ) * ℓ) ^ 2 * Real.cosh (ℓ / 2 - (1 - δ) * ℓ * t) := by
            rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.cosh_pos _),
              abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.cosh_pos _)]
        _ ≤ ℓ ^ 2 * Real.cosh (ℓ / 2) + ℓ ^ 2 * Real.cosh (ℓ / 2) := by
            have hsq1 : (δ * ℓ) ^ 2 ≤ ℓ ^ 2 :=
              sq_le_sq' (by nlinarith) (mul_le_of_le_one_left hℓ.le hδ1.le)
            have hsq2 : ((1 - δ) * ℓ) ^ 2 ≤ ℓ ^ 2 :=
              sq_le_sq' (by nlinarith) (mul_le_of_le_one_left hℓ.le (by linarith))
            exact add_le_add
              (mul_le_mul hsq1 hca (Real.cosh_pos _).le (sq_nonneg _))
              (mul_le_mul hsq2 hcb (Real.cosh_pos _).le (sq_nonneg _))
        _ = 2 * ℓ ^ 2 * Real.cosh (ℓ / 2) := by ring
  have he_deriv : ∀ t, HasDerivAt (fun s : ℝ ↦ Real.exp (-κ * (1 - s)))
      (κ * Real.exp (-κ * (1 - t))) t := fun t ↦ by
    have hd := (((hasDerivAt_id t).const_sub 1).const_mul (-κ)).exp
    refine hd.congr_deriv ?_; simp [mul_comm]
  have he_cont : Continuous (fun s : ℝ ↦ Real.exp (-κ * (1 - s))) := by continuity
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun s ↦ Real.exp (-κ * (1 - s))) (u' := fun s ↦ κ * Real.exp (-κ * (1 - s)))
    (v := normNetCurrentKernel ℓ δ) (v' := H')
    he_cont.continuousOn (continuous_normNetCurrentKernel ℓ δ).continuousOn
    (fun t _ ↦ he_deriv t) (fun t _ ↦ normNetCurrentKernel_deriv ℓ δ t)
    ((continuous_const.mul he_cont).intervalIntegrable 0 1)
    (hH'_cont.intervalIntegrable 0 1)
  have hker_int_eq : κ * Real.exp (-κ) * ∫ t in (0 : ℝ)..1,
        Real.exp (κ * t) * normNetCurrentKernel ℓ δ t =
      normNetCurrentKernel ℓ δ 1 - Real.exp (-κ) * normNetCurrentKernel ℓ δ 0 -
        ∫ t in (0 : ℝ)..1, Real.exp (-κ * (1 - t)) * H' t := by
    have hcongr : ∫ t in (0 : ℝ)..1, (κ * Real.exp (-κ * (1 - t))) * normNetCurrentKernel ℓ δ t =
        κ * Real.exp (-κ) * ∫ t in (0 : ℝ)..1, Real.exp (κ * t) * normNetCurrentKernel ℓ δ t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show -κ * (1 - t) = -κ + κ * t by ring, Real.exp_add]
      ring
    rw [← hcongr]
    rw [sub_self, mul_zero, Real.exp_zero, one_mul, sub_zero, mul_one] at hibp
    linarith
  have hrem_bound : |∫ t in (0 : ℝ)..1, Real.exp (-κ * (1 - t)) * H' t| ≤
      2 * ℓ ^ 2 * Real.cosh (ℓ / 2) * ((1 - Real.exp (-κ)) / κ) := by
    have he_int_val : ∫ t in (0 : ℝ)..1, Real.exp (-κ * (1 - t)) * (2 * ℓ ^ 2 * Real.cosh (ℓ / 2)) =
        2 * ℓ ^ 2 * Real.cosh (ℓ / 2) * ((1 - Real.exp (-κ)) / κ) := by
      rw [intervalIntegral.integral_mul_const]
      let G : ℝ → ℝ := fun s ↦ (1 / κ) * Real.exp (-κ * (1 - s))
      have hG : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (Real.exp (-κ * (1 - t))) t := fun t _ ↦
        ((he_deriv t).const_mul (1 / κ)).congr_deriv (by field_simp [hκ_pos.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (he_cont.intervalIntegrable 0 1)]
      dsimp only [G]
      rw [sub_self, mul_zero, Real.exp_zero, sub_zero, mul_one]
      field_simp [hκ_pos.ne']
    have hmono := intervalIntegral.norm_integral_le_of_norm_le
      (a := (0 : ℝ)) (b := 1) (μ := volume) (f := fun t ↦ Real.exp (-κ * (1 - t)) * H' t)
      (g := fun t ↦ Real.exp (-κ * (1 - t)) * (2 * ℓ ^ 2 * Real.cosh (ℓ / 2)))
      zero_le_one ?_ ((he_cont.mul continuous_const).intervalIntegrable 0 1)
    · rw [Real.norm_eq_abs, he_int_val] at hmono
      exact hmono
    · filter_upwards with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hH'_bound t ⟨ht.1.le, ht.2⟩) (Real.exp_pos _).le
  set err : ℝ := -Real.exp (-κ) * normNetCurrentKernel ℓ δ 0 -
    ∫ t in (0 : ℝ)..1, Real.exp (-κ * (1 - t)) * H' t
  have hcur_split : normNetCurrent ℓ κ δ =
      normDiffProb ℓ κ δ * ((instResetCurrentLimit ℓ δ / (1 - Real.exp (-κ))) +
        err / (2 * ℓ * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2))) := by
    rw [normNetCurrent_eq_integral hℓ hκ_pos hδ0 hδ1, instResetCurrentLimit_def]
    have hmul := congrArg (· / (2 * ℓ * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2))) hker_int_eq
    rw [normNetCurrentKernel_one] at hmul
    have hleft :
        (κ * Real.exp (-κ) * ∫ t in (0 : ℝ)..1, Real.exp (κ * t) * normNetCurrentKernel ℓ δ t) /
          (2 * ℓ * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2)) =
        (κ / ℓ) * (Real.exp (-κ) / (2 * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2))) *
          ∫ t in (0 : ℝ)..1, Real.exp (κ * t) * normNetCurrentKernel ℓ δ t := by
      field_simp [hℓ.ne', h1mek.ne', hS.ne']
    have hright :
        (ℓ * Real.sinh ((1 - 2 * δ) * ℓ / 2) - Real.exp (-κ) * normNetCurrentKernel ℓ δ 0 -
          ∫ t in (0 : ℝ)..1, Real.exp (-κ * (1 - t)) * H' t) /
          (2 * ℓ * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2)) =
        (Real.sinh ((1 - 2 * δ) * ℓ / 2) / (2 * Real.sinh (ℓ / 2))) / (1 - Real.exp (-κ)) +
          err / (2 * ℓ * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2)) := by
      dsimp only [err]
      field_simp [hℓ.ne', h1mek.ne', hS.ne']
      ring
    rw [hleft, hright] at hmul
    calc normDiffProb ℓ κ δ * (κ / ℓ) *
          (Real.exp (-κ) / (2 * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2))) *
          ∫ t in (0 : ℝ)..1, Real.exp (κ * t) * normNetCurrentKernel ℓ δ t
        = normDiffProb ℓ κ δ * ((κ / ℓ) *
            (Real.exp (-κ) / (2 * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2))) *
            ∫ t in (0 : ℝ)..1, Real.exp (κ * t) * normNetCurrentKernel ℓ δ t) := by ring
      _ = _ := by rw [hmul]
  have himg_abs : |instResetCurrentLimit ℓ δ| ≤ 1 / 2 := by
    rw [instResetCurrentLimit_def, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sinh (ℓ / 2))]
    have hsh : |Real.sinh ((1 - 2 * δ) * ℓ / 2)| ≤ Real.sinh (ℓ / 2) := by
      rw [abs_le, ← Real.sinh_neg]
      have harg_le : |(1 - 2 * δ) * ℓ / 2| ≤ ℓ / 2 := by
        rw [abs_le]
        exact ⟨by nlinarith, by nlinarith⟩
      exact ⟨Real.sinh_le_sinh.mpr (abs_le.mp harg_le).1,
        Real.sinh_le_sinh.mpr (abs_le.mp harg_le).2⟩
    calc |Real.sinh ((1 - 2 * δ) * ℓ / 2)| / (2 * Real.sinh (ℓ / 2))
        ≤ Real.sinh (ℓ / 2) / (2 * Real.sinh (ℓ / 2)) :=
          div_le_div_of_nonneg_right hsh (by positivity)
      _ = 1 / 2 := by field_simp [hS.ne']
  have hpD_mem := normDiffProb_mem_Ioo hℓ hκ_pos hδ0 hδ1
  have hpD_sub := normDiffProb_sub_one_abs_le hℓ hκ hδ0 hδ1
  have h1mek_ge : 1 / 2 ≤ 1 - Real.exp (-κ) := by
    have : Real.exp (-κ) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp κ]
    linarith
  have hq1_bound :
      |normDiffProb ℓ κ δ * (instResetCurrentLimit ℓ δ / (1 - Real.exp (-κ))) -
          instResetCurrentLimit ℓ δ| ≤
        24 * ℓ ^ 2 / κ + Real.exp (-κ) := by
    have hdec :
        normDiffProb ℓ κ δ * (instResetCurrentLimit ℓ δ / (1 - Real.exp (-κ))) -
          instResetCurrentLimit ℓ δ =
        ((normDiffProb ℓ κ δ - 1) * instResetCurrentLimit ℓ δ +
          instResetCurrentLimit ℓ δ * Real.exp (-κ)) / (1 - Real.exp (-κ)) := by
      field_simp [h1mek.ne']
      ring
    rw [hdec, abs_div, abs_of_pos h1mek]
    have hnum_le :
        |(normDiffProb ℓ κ δ - 1) * instResetCurrentLimit ℓ δ +
          instResetCurrentLimit ℓ δ * Real.exp (-κ)| ≤
        (12 * ℓ ^ 2 / κ) * (1 / 2) + (1 / 2) * Real.exp (-κ) := by
      calc |(normDiffProb ℓ κ δ - 1) * instResetCurrentLimit ℓ δ +
            instResetCurrentLimit ℓ δ * Real.exp (-κ)|
          ≤ |normDiffProb ℓ κ δ - 1| * |instResetCurrentLimit ℓ δ| +
              |instResetCurrentLimit ℓ δ| * |Real.exp (-κ)| := by
            simpa [abs_mul] using abs_add_le
              ((normDiffProb ℓ κ δ - 1) * instResetCurrentLimit ℓ δ)
              (instResetCurrentLimit ℓ δ * Real.exp (-κ))
        _ ≤ (12 * ℓ ^ 2 / κ) * (1 / 2) + (1 / 2) * Real.exp (-κ) := by
            rw [abs_of_pos (Real.exp_pos (-κ))]
            exact add_le_add (mul_le_mul hpD_sub himg_abs (abs_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_right himg_abs (Real.exp_pos (-κ)).le)
    calc |(normDiffProb ℓ κ δ - 1) * instResetCurrentLimit ℓ δ +
            instResetCurrentLimit ℓ δ * Real.exp (-κ)| / (1 - Real.exp (-κ))
        ≤ ((12 * ℓ ^ 2 / κ) * (1 / 2) + (1 / 2) * Real.exp (-κ)) / (1 - Real.exp (-κ)) :=
          div_le_div_of_nonneg_right hnum_le h1mek.le
      _ ≤ ((12 * ℓ ^ 2 / κ) * (1 / 2) + (1 / 2) * Real.exp (-κ)) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h1mek_ge
      _ = 12 * ℓ ^ 2 / κ + Real.exp (-κ) := by ring
      _ ≤ 24 * ℓ ^ 2 / κ + Real.exp (-κ) := by
          gcongr
          norm_num
  have herr_bound :
      |normDiffProb ℓ κ δ * (err / (2 * ℓ * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2)))| ≤
        Real.exp (-κ) + 2 * ℓ * Real.cosh (ℓ / 2) / (κ * Real.sinh (ℓ / 2)) := by
    have hk0 : |normNetCurrentKernel ℓ δ 0| ≤ ℓ * Real.sinh (ℓ / 2) :=
      abs_normNetCurrentKernel_le hℓ hδ0 hδ1 ⟨le_rfl, zero_le_one⟩
    have herr_abs : |err| ≤
        Real.exp (-κ) * (ℓ * Real.sinh (ℓ / 2)) +
          2 * ℓ ^ 2 * Real.cosh (ℓ / 2) * ((1 - Real.exp (-κ)) / κ) := by
      dsimp only [err]
      calc |-Real.exp (-κ) * normNetCurrentKernel ℓ δ 0 -
              ∫ t in (0 : ℝ)..1, Real.exp (-κ * (1 - t)) * H' t|
          ≤ |-Real.exp (-κ) * normNetCurrentKernel ℓ δ 0| +
              |∫ t in (0 : ℝ)..1, Real.exp (-κ * (1 - t)) * H' t| := abs_sub _ _
        _ = Real.exp (-κ) * |normNetCurrentKernel ℓ δ 0| +
              |∫ t in (0 : ℝ)..1, Real.exp (-κ * (1 - t)) * H' t| := by
            rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos (-κ))]
        _ ≤ Real.exp (-κ) * (ℓ * Real.sinh (ℓ / 2)) +
              2 * ℓ ^ 2 * Real.cosh (ℓ / 2) * ((1 - Real.exp (-κ)) / κ) :=
            add_le_add (mul_le_mul_of_nonneg_left hk0 (Real.exp_pos _).le) hrem_bound
    have hden_pos : 0 < 2 * ℓ * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2) := by positivity
    rw [abs_mul, abs_of_pos hpD_mem.1, abs_div, abs_of_pos hden_pos]
    calc normDiffProb ℓ κ δ * (|err| / (2 * ℓ * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2)))
        ≤ 1 * (|err| / (2 * ℓ * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2))) :=
          mul_le_mul_of_nonneg_right hpD_mem.2.le (by positivity)
      _ = |err| / (2 * ℓ * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2)) := one_mul _
      _ ≤ (Real.exp (-κ) * (ℓ * Real.sinh (ℓ / 2)) +
            2 * ℓ ^ 2 * Real.cosh (ℓ / 2) * ((1 - Real.exp (-κ)) / κ)) /
            (2 * ℓ * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2)) :=
          div_le_div_of_nonneg_right herr_abs hden_pos.le
      _ = Real.exp (-κ) / (2 * (1 - Real.exp (-κ))) +
            ℓ * Real.cosh (ℓ / 2) / (κ * Real.sinh (ℓ / 2)) := by
          field_simp [hℓ.ne', h1mek.ne', hS.ne']
      _ ≤ Real.exp (-κ) / (2 * (1 / 2)) + ℓ * Real.cosh (ℓ / 2) / (κ * Real.sinh (ℓ / 2)) := by
          gcongr
      _ = Real.exp (-κ) + ℓ * Real.cosh (ℓ / 2) / (κ * Real.sinh (ℓ / 2)) := by ring
      _ ≤ Real.exp (-κ) + 2 * ℓ * Real.cosh (ℓ / 2) / (κ * Real.sinh (ℓ / 2)) :=
          add_le_add le_rfl (div_le_div_of_nonneg_right
            (by nlinarith [Real.cosh_pos (ℓ / 2)]) (by positivity))
  rw [hcur_split, mul_add]
  calc |normDiffProb ℓ κ δ * (instResetCurrentLimit ℓ δ / (1 - Real.exp (-κ))) +
          normDiffProb ℓ κ δ * (err / (2 * ℓ * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2))) -
          instResetCurrentLimit ℓ δ|
      = |(normDiffProb ℓ κ δ * (instResetCurrentLimit ℓ δ / (1 - Real.exp (-κ))) -
            instResetCurrentLimit ℓ δ) +
          normDiffProb ℓ κ δ * (err / (2 * ℓ * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2)))| := by
        ring_nf
    _ ≤ |normDiffProb ℓ κ δ * (instResetCurrentLimit ℓ δ / (1 - Real.exp (-κ))) -
            instResetCurrentLimit ℓ δ| +
          |normDiffProb ℓ κ δ * (err / (2 * ℓ * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2)))| :=
        abs_add_le _ _
    _ ≤ (24 * ℓ ^ 2 / κ + Real.exp (-κ)) +
          (Real.exp (-κ) + 2 * ℓ * Real.cosh (ℓ / 2) / (κ * Real.sinh (ℓ / 2))) :=
        add_le_add hq1_bound herr_bound
    _ = 24 * ℓ ^ 2 / κ +
          (2 * Real.exp (-κ) + 2 * ℓ * Real.cosh (ℓ / 2) / (κ * Real.sinh (ℓ / 2))) := by ring

/-- Instantaneous stochastic resetting limit `eq:CurrentInstantaneousResetting` (Eq. `(24)`):
$\lim_{\kappa \to \infty} \tilde{J}(\ell, \kappa, \delta) =
\frac{\sinh((1 - 2\delta)\ell/2)}{2\sinh(\ell/2)}$. -/
theorem tendsto_normNetCurrent_kappa_atTop {ℓ δ : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun κ ↦ normNetCurrent ℓ κ δ) atTop (𝓝 (instResetCurrentLimit ℓ δ)) := by
  have hS : Real.sinh (ℓ / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hℓ)).ne'
  have hlim_bound : Tendsto (fun κ : ℝ ↦
      24 * ℓ ^ 2 / κ +
        (2 * Real.exp (-κ) + 2 * ℓ * Real.cosh (ℓ / 2) / (κ * Real.sinh (ℓ / 2))))
      atTop (𝓝 (0 + (2 * 0 + 0))) := by
    refine (tendsto_const_nhds.div_atTop tendsto_id).add ?_
    refine ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2).add ?_
    have hmul : Tendsto (fun κ : ℝ ↦ κ * Real.sinh (ℓ / 2)) atTop atTop :=
      tendsto_id.atTop_mul_const (Real.sinh_pos_iff.mpr (half_pos hℓ))
    exact tendsto_const_nhds.div_atTop hmul
  rw [add_zero, mul_zero, add_zero] at hlim_bound
  rw [Metric.tendsto_atTop] at hlim_bound ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hlim_bound ε hε
  refine ⟨max K 1, fun κ hκ ↦ ?_⟩
  have hκ1 : 1 ≤ κ := (le_max_right K 1).trans hκ
  have hκK : K ≤ κ := (le_max_left K 1).trans hκ
  have h1 := normNetCurrent_sub_instReset_bound hℓ hκ1 hδ0 hδ1
  have h2 := hK κ hκK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity :
    0 ≤ 24 * ℓ ^ 2 / κ +
      (2 * Real.exp (-κ) + 2 * ℓ * Real.cosh (ℓ / 2) / (κ * Real.sinh (ℓ / 2))))] at h2
  rw [Real.dist_eq]
  exact lt_of_le_of_lt h1 h2

/-- Jump-distance derivation `eq:CurrentInstantaneousResettingMotivation` (Eq. `(25)`):
$\frac{1}{\ell} \int_{\delta\ell}^\ell (\ell - y) \tilde{P}_D(1, y)\,dy -
\frac{1}{\ell} \int_0^{\delta\ell} y \tilde{P}_D(1, y)\,dy = \tilde{J}_\infty(\ell, \delta)$. -/
theorem instResetCurrentLimit_motivation {ℓ δ : ℝ} (hℓ : ℓ ≠ 0) :
    (1 / ℓ) * (∫ y in (δ * ℓ)..ℓ, (ℓ - y) * diffDensity 1 ℓ y) -
        (1 / ℓ) * (∫ y in (0 : ℝ)..(δ * ℓ), y * diffDensity 1 ℓ y) =
      instResetCurrentLimit ℓ δ := by
  have hS : Real.sinh (ℓ / 2) ≠ 0 := Real.sinh_ne_zero.mpr (div_ne_zero hℓ two_ne_zero)
  let F₂ : ℝ → ℝ := fun y ↦
    ((ℓ - y) * Real.sinh (y - ℓ / 2) + Real.cosh (y - ℓ / 2)) / (2 * Real.sinh (ℓ / 2))
  let F₁ : ℝ → ℝ := fun y ↦
    (y * Real.sinh (y - ℓ / 2) - Real.cosh (y - ℓ / 2)) / (2 * Real.sinh (ℓ / 2))
  have hF₂ : ∀ y ∈ Set.uIcc (δ * ℓ) ℓ, HasDerivAt F₂ ((ℓ - y) * diffDensity 1 ℓ y) y := by
    intro y _
    have hly : HasDerivAt (fun t : ℝ ↦ ℓ - t) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub ℓ
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sinh (t - ℓ / 2)) (Real.cosh (y - ℓ / 2) * 1) y :=
      ((hasDerivAt_id y).sub_const (ℓ / 2)).sinh
    have hc : HasDerivAt (fun t : ℝ ↦ Real.cosh (t - ℓ / 2)) (Real.sinh (y - ℓ / 2) * 1) y :=
      ((hasDerivAt_id y).sub_const (ℓ / 2)).cosh
    refine (((hly.mul hs).fun_add hc).div_const (2 * Real.sinh (ℓ / 2))).congr_deriv ?_
    rw [diffDensity_def]; ring
  have hF₁ : ∀ y ∈ Set.uIcc (0 : ℝ) (δ * ℓ), HasDerivAt F₁ (y * diffDensity 1 ℓ y) y := by
    intro y _
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sinh (t - ℓ / 2)) (Real.cosh (y - ℓ / 2) * 1) y :=
      ((hasDerivAt_id y).sub_const (ℓ / 2)).sinh
    have hc : HasDerivAt (fun t : ℝ ↦ Real.cosh (t - ℓ / 2)) (Real.sinh (y - ℓ / 2) * 1) y :=
      ((hasDerivAt_id y).sub_const (ℓ / 2)).cosh
    refine (((hasDerivAt_id y).mul hs).fun_sub hc |>.div_const
      (2 * Real.sinh (ℓ / 2))).congr_deriv ?_
    rw [diffDensity_def]; simp only [id_eq]; ring
  have hc₂ : Continuous (fun y ↦ (ℓ - y) * diffDensity 1 ℓ y) :=
    (continuous_const.sub continuous_id).mul (continuous_diffDensity 1 ℓ)
  have hc₁ : Continuous (fun y ↦ y * diffDensity 1 ℓ y) :=
    continuous_id.mul (continuous_diffDensity 1 ℓ)
  have hI2 : ∫ y in (δ * ℓ)..ℓ, (ℓ - y) * diffDensity 1 ℓ y = F₂ ℓ - F₂ (δ * ℓ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂ (hc₂.intervalIntegrable (δ * ℓ) ℓ)
  have hI1 : ∫ y in (0 : ℝ)..(δ * ℓ), y * diffDensity 1 ℓ y = F₁ (δ * ℓ) - F₁ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁ (hc₁.intervalIntegrable 0 (δ * ℓ))
  rw [hI2, hI1]
  dsimp only [F₂, F₁]
  rw [sub_self, zero_mul, zero_add, zero_sub, zero_mul, zero_sub,
    show ℓ - ℓ / 2 = ℓ / 2 by ring,
    show δ * ℓ - ℓ / 2 = -((1 - 2 * δ) * ℓ / 2) by ring,
    Real.cosh_neg, Real.sinh_neg, Real.cosh_neg, instResetCurrentLimit_def]
  field_simp [hℓ, hS]
  ring

private lemma sinh_mul_lt_mul_sinh {c t : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ht : 0 < t) :
    Real.sinh (c * t) < c * Real.sinh t := by
  let g : ℝ → ℝ := fun x ↦ Real.sinh (c * x) - c * Real.sinh x
  have hcont : Continuous g := by dsimp only [g]; continuity
  have hanti : StrictAntiOn g (Set.Icc 0 t) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t) hcont.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    have hdc : HasDerivAt (fun s : ℝ ↦ Real.sinh (c * s)) (Real.cosh (c * x) * c) x :=
      (((hasDerivAt_id x).const_mul c).sinh).congr_deriv (by simp)
    have hdg : HasDerivAt g (Real.cosh (c * x) * c - c * Real.cosh x) x :=
      hdc.sub ((Real.hasDerivAt_sinh x).const_mul c)
    rw [hdg.deriv]
    have hlt_abs : |c * x| < |x| := by
      rw [abs_of_pos (mul_pos hc0 hx.1), abs_of_pos hx.1]
      nlinarith [hx.1]
    have hch : Real.cosh (c * x) < Real.cosh x := Real.cosh_lt_cosh.mpr hlt_abs
    nlinarith
  have h0 : g t < g 0 := hanti (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht
  dsimp only [g] at h0
  rw [mul_zero, Real.sinh_zero, mul_zero, sub_zero] at h0
  linarith

theorem instResetCurrentLimit_bounds_left {ℓ δ : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) :
    0 < instResetCurrentLimit ℓ δ ∧ instResetCurrentLimit ℓ δ < 1 / 2 - δ := by
  have hS : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.mpr (half_pos hℓ)
  have hc0 : 0 < 1 - 2 * δ := by linarith
  have hc1 : 1 - 2 * δ < 1 := by linarith
  rw [instResetCurrentLimit_def]
  refine ⟨div_pos (Real.sinh_pos_iff.mpr (by positivity)) (by positivity), ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have hsh := sinh_mul_lt_mul_sinh hc0 hc1 (half_pos hℓ)
  rw [show (1 - 2 * δ) * (ℓ / 2) = (1 - 2 * δ) * ℓ / 2 by ring] at hsh
  linarith

theorem instResetCurrentLimit_bounds_right {ℓ δ : ℝ}
    (hℓ : 0 < ℓ) (hδ_half : 1 / 2 < δ) (hδ1 : δ < 1) :
    1 / 2 - δ < instResetCurrentLimit ℓ δ ∧ instResetCurrentLimit ℓ δ < 0 := by
  have h := instResetCurrentLimit_bounds_left hℓ (sub_pos.mpr hδ1)
    (by linarith : 1 - δ < 1 / 2)
  rw [instResetCurrentLimit_reflect] at h
  exact ⟨by linarith, by linarith⟩

theorem instResetCurrentLimit_strictAntiOn_left {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) :
    StrictAntiOn (fun ℓ ↦ instResetCurrentLimit ℓ δ) (Set.Ioi 0) := by
  have hc0 : 0 < 1 - 2 * δ := by linarith
  have hc1 : 1 - 2 * δ < 1 := by linarith
  set c : ℝ := 1 - 2 * δ
  let q : ℝ → ℝ := fun u ↦ Real.sinh (c * u) / Real.sinh u
  have hq_cont : ContinuousOn q (Set.Ioi 0) := by
    refine ContinuousOn.div ?_ Real.continuous_sinh.continuousOn
      (fun u hu ↦ (Real.sinh_pos_iff.mpr hu).ne')
    exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn
  have hq_anti : StrictAntiOn q (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hq_cont ?_
    intro u hu
    rw [interior_Ioi] at hu
    have hs : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
    have hsc : 0 < Real.sinh (c * u) := Real.sinh_pos_iff.mpr (mul_pos hc0 hu)
    let D : ℝ → ℝ := fun t ↦ c * Real.cosh (c * t) * Real.sinh t - Real.sinh (c * t) * Real.cosh t
    have hD_neg : D u < 0 := by
      have hD_cont : Continuous D := by dsimp only [D]; continuity
      have hD_anti : StrictAntiOn D (Set.Icc 0 u) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 u) hD_cont.continuousOn ?_
        intro t ht
        rw [interior_Icc] at ht
        have hc1' : HasDerivAt (fun s : ℝ ↦ Real.cosh (c * s)) (Real.sinh (c * t) * c) t :=
          (((hasDerivAt_id t).const_mul c).cosh).congr_deriv (by simp)
        have hs1' : HasDerivAt (fun s : ℝ ↦ Real.sinh (c * s)) (Real.cosh (c * t) * c) t :=
          (((hasDerivAt_id t).const_mul c).sinh).congr_deriv (by simp)
        have hdD : HasDerivAt D ((c ^ 2 - 1) * Real.sinh (c * t) * Real.sinh t) t := by
          have hd := ((hc1'.const_mul c).mul (Real.hasDerivAt_sinh t)).sub
            (hs1'.mul (Real.hasDerivAt_cosh t))
          refine hd.congr_deriv ?_; ring
        rw [hdD.deriv]
        have hneg : c ^ 2 - 1 < 0 := by nlinarith
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg
          (Real.sinh_pos_iff.mpr (mul_pos hc0 ht.1))) (Real.sinh_pos_iff.mpr ht.1)
      have h0 : D u < D 0 := hD_anti (Set.left_mem_Icc.mpr hu.le)
        (Set.right_mem_Icc.mpr hu.le) hu
      dsimp only [D] at h0
      rw [mul_zero, Real.sinh_zero, mul_zero, zero_mul, sub_zero] at h0
      exact h0
    have hd_num : HasDerivAt (fun t : ℝ ↦ Real.sinh (c * t)) (Real.cosh (c * u) * c) u :=
      (((hasDerivAt_id u).const_mul c).sinh).congr_deriv (by simp)
    have hdq : HasDerivAt q (D u / Real.sinh u ^ 2) u := by
      have hd := hd_num.div (Real.hasDerivAt_sinh u) hs.ne'
      refine hd.congr_deriv ?_; dsimp only [D]; ring
    rw [hdq.deriv]
    exact div_neg_of_neg_of_pos hD_neg (sq_pos_of_pos hs)
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hlt
  dsimp only
  rw [instResetCurrentLimit_def, instResetCurrentLimit_def]
  have h1 : Real.sinh ((1 - 2 * δ) * ℓ₁ / 2) / (2 * Real.sinh (ℓ₁ / 2)) =
      (1 / 2) * q (ℓ₁ / 2) := by
    dsimp only [q, c]; ring_nf
  have h2 : Real.sinh ((1 - 2 * δ) * ℓ₂ / 2) / (2 * Real.sinh (ℓ₂ / 2)) =
      (1 / 2) * q (ℓ₂ / 2) := by
    dsimp only [q, c]; ring_nf
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left
    (hq_anti (half_pos hℓ₁) (half_pos hℓ₂) (div_lt_div_of_pos_right hlt two_pos)) (by norm_num)

theorem tendsto_instResetCurrentLimit_atTop {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun ℓ ↦ instResetCurrentLimit ℓ δ) atTop (𝓝 0) := by
  have he1 : Tendsto (fun ℓ : ℝ ↦ Real.exp (-δ * ℓ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -δ < 0))
  have he2 : Tendsto (fun ℓ : ℝ ↦ Real.exp (-(1 - δ) * ℓ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -(1 - δ) < 0))
  have he3 : Tendsto (fun ℓ : ℝ ↦ Real.exp (-ℓ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hlim : Tendsto (fun ℓ : ℝ ↦
      ((Real.exp (-δ * ℓ) - Real.exp (-(1 - δ) * ℓ)) / 2) / (1 - Real.exp (-ℓ)))
      atTop (𝓝 (((0 - 0) / 2) / (1 - 0))) :=
    ((he1.sub he2).div_const 2).div (tendsto_const_nhds.sub he3) (by norm_num)
  rw [sub_self, zero_div, zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
  rw [instResetCurrentLimit_def, Real.sinh_eq, Real.sinh_eq]
  have hex : Real.exp (ℓ / 2) ≠ 0 := Real.exp_ne_zero _
  have hS : Real.exp (ℓ / 2) - Real.exp (-(ℓ / 2)) ≠ 0 := by
    have := Real.sinh_pos_iff.mpr (half_pos hℓ)
    rw [Real.sinh_eq] at this; linarith
  have h1m : 1 - Real.exp (-ℓ) ≠ 0 := by
    have := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hℓ))
    linarith
  have ha1 : Real.exp ((1 - 2 * δ) * ℓ / 2) / Real.exp (ℓ / 2) = Real.exp (-δ * ℓ) := by
    rw [← Real.exp_sub]; congr 1; ring
  have ha2 : Real.exp (-((1 - 2 * δ) * ℓ / 2)) / Real.exp (ℓ / 2) = Real.exp (-(1 - δ) * ℓ) := by
    rw [← Real.exp_sub]; congr 1; ring
  have ha3 : Real.exp (-(ℓ / 2)) / Real.exp (ℓ / 2) = Real.exp (-ℓ) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [← ha1, ← ha2, ← ha3]
  field_simp [hex, hS, h1m]

/-! ### Weak-potential limit `κ → 0+` (`main.tex:429`) -/

/-- Weak-potential limit $\lim_{\kappa \to 0^+} \tilde{J}(\ell, \kappa, \delta) = 0$
(`main.tex:429`). -/
theorem tendsto_normNetCurrent_kappa_zero {ℓ δ : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun κ ↦ normNetCurrent ℓ κ δ) (𝓝[>] 0) (𝓝 0) := by
  have hS : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.mpr (half_pos hℓ)
  have hlim : Tendsto (fun κ : ℝ ↦ (Real.exp κ - 1) * (1 / 2)) (𝓝[>] 0)
      (𝓝 ((Real.exp 0 - 1) * (1 / 2))) :=
    (((Real.continuous_exp.sub continuous_const).mul continuous_const).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [Real.exp_zero, sub_self, zero_mul] at hlim
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨r, hr_pos, hr⟩ := hlim ε hε
  refine ⟨min r 1, lt_min hr_pos zero_lt_one, fun κ hκ_mem hκ_dist ↦ ?_⟩
  have hκ_pos : 0 < κ := hκ_mem
  have hκ_r : dist κ 0 < r := lt_of_lt_of_le hκ_dist (min_le_left _ _)
  have hpD_mem := normDiffProb_mem_Ioo hℓ hκ_pos hδ0 hδ1
  have h1mek_pos : 0 < 1 - Real.exp (-κ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hfac_le : κ * Real.exp (-κ) / (1 - Real.exp (-κ)) ≤ 1 := by
    rw [div_le_one h1mek_pos]
    have h1 : 1 + κ ≤ Real.exp κ := by linarith [Real.add_one_le_exp κ]
    have hmul : (1 + κ) * Real.exp (-κ) ≤ Real.exp κ * Real.exp (-κ) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-κ)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hsub_int : ∫ t in (0 : ℝ)..1, Real.exp (κ * t) * normNetCurrentKernel ℓ δ t =
      ∫ t in (0 : ℝ)..1, (Real.exp (κ * t) - 1) * normNetCurrentKernel ℓ δ t := by
    have hcongr : (fun t ↦ (Real.exp (κ * t) - 1) * normNetCurrentKernel ℓ δ t) =
        fun t ↦ Real.exp (κ * t) * normNetCurrentKernel ℓ δ t - normNetCurrentKernel ℓ δ t :=
      funext fun t ↦ by ring
    have he1 : IntervalIntegrable (fun t ↦ Real.exp (κ * t) * normNetCurrentKernel ℓ δ t)
        volume 0 1 :=
      (((continuous_const.mul continuous_id).rexp).mul
        (continuous_normNetCurrentKernel ℓ δ)).intervalIntegrable 0 1
    rw [hcongr, intervalIntegral.integral_sub he1
      ((continuous_normNetCurrentKernel ℓ δ).intervalIntegrable 0 1),
      integral_normNetCurrentKernel, sub_zero]
  have hint_bound : |∫ t in (0 : ℝ)..1, Real.exp (κ * t) * normNetCurrentKernel ℓ δ t| ≤
      (Real.exp κ - 1) * (ℓ * Real.sinh (ℓ / 2)) := by
    rw [hsub_int]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ (Real.exp (κ * t) - 1) * normNetCurrentKernel ℓ δ t)
      (C := (Real.exp κ - 1) * (ℓ * Real.sinh (ℓ / 2))) fun t ht ↦ ?_
    · rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hnorm; exact hnorm
    · rw [Set.uIoc_of_le zero_le_one] at ht
      have hkt0 : 0 ≤ κ * t := mul_nonneg hκ_pos.le ht.1.le
      have hkt1 : κ * t ≤ κ := mul_le_of_le_one_right hκ_pos.le ht.2
      have hex_abs : |Real.exp (κ * t) - 1| ≤ Real.exp κ - 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hkt0))]
        linarith [Real.exp_le_exp.mpr hkt1]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hex_abs (abs_normNetCurrentKernel_le hℓ hδ0 hδ1 ⟨ht.1.le, ht.2⟩)
        (abs_nonneg _) (sub_nonneg.mpr (Real.one_le_exp hκ_pos.le))
  have hcur_abs : |normNetCurrent ℓ κ δ| ≤ (Real.exp κ - 1) * (1 / 2) := by
    rw [normNetCurrent_eq_integral hℓ hκ_pos hδ0 hδ1]
    have hsplit : normDiffProb ℓ κ δ * (κ / ℓ) *
          (Real.exp (-κ) / (2 * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2))) *
          ∫ t in (0 : ℝ)..1, Real.exp (κ * t) * normNetCurrentKernel ℓ δ t =
        normDiffProb ℓ κ δ * (κ * Real.exp (-κ) / (1 - Real.exp (-κ))) *
          ((∫ t in (0 : ℝ)..1, Real.exp (κ * t) * normNetCurrentKernel ℓ δ t) /
            (2 * ℓ * Real.sinh (ℓ / 2))) := by
      field_simp [hℓ.ne', hS.ne', h1mek_pos.ne']
    rw [hsplit, abs_mul, abs_mul, abs_of_pos hpD_mem.1,
      abs_of_pos (div_pos (mul_pos hκ_pos (Real.exp_pos _)) h1mek_pos),
      abs_div, abs_of_pos (by positivity : 0 < 2 * ℓ * Real.sinh (ℓ / 2))]
    calc normDiffProb ℓ κ δ * (κ * Real.exp (-κ) / (1 - Real.exp (-κ))) *
          (|∫ t in (0 : ℝ)..1, Real.exp (κ * t) * normNetCurrentKernel ℓ δ t| /
            (2 * ℓ * Real.sinh (ℓ / 2)))
        ≤ 1 * 1 * ((Real.exp κ - 1) * (ℓ * Real.sinh (ℓ / 2)) /
            (2 * ℓ * Real.sinh (ℓ / 2))) :=
          mul_le_mul (mul_le_mul hpD_mem.2.le hfac_le (by positivity) zero_le_one)
            (div_le_div_of_nonneg_right hint_bound (by positivity)) (by positivity) (by norm_num)
      _ = (Real.exp κ - 1) * (1 / 2) := by
          field_simp [hℓ.ne', hS.ne']
  have hr_bd := hr hκ_mem hκ_r
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hκ_pos.le)) (by norm_num))] at hr_bd
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt hcur_abs hr_bd

end

end Papers.arxiv_2405_10698
