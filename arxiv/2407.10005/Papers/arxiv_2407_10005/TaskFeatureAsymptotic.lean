module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Ankit Singh Rawat, Samet
   Oymak, "Fine-grained Analysis of In-context Linear Estimation: Data, Architecture, and
   Beyond", arXiv:2407.10005 (v1), https://arxiv.org/abs/2407.10005. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10005.TaskFeatureOpt

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Non-Asymptotic Bounds, Theorem 3, and TFA Witness

Derives non-asymptotic approximation bounds (`tfa_approx_nonasymptotic_bounds`), the large-dimension
asymptotic limits of **Theorem 3** (`\label{thm:feature}`, `\eqref{formula task feature}`,
`\eqref{formula task feature app 2}`), and a non-degenerate `d = 2, n = 2` intended-domain witness
(`tfa_witness_dim2`) for `IsTfaLinearData`.

## Main declarations

* `Papers.arxiv_2407_10005.tfa_approx_nonasymptotic_bounds`.
* `Papers.arxiv_2407_10005.thm_feature_asymptotic`,
  `Papers.arxiv_2407_10005.thm_feature_asymptotic_proportional`.
* `Papers.arxiv_2407_10005.tfa_witness_dim2`.

## Source correspondence

* `sec/main.tex`: lines 84–92 (`\label{thm:feature}`,
  `\eqref{formula task feature}`).
* `app/proof_feature.tex`: lines 46–52 (`\label{thm:feature app}`,
  `\eqref{formula task feature app 2}`), lines 206–217.

## Formalization Notes

* Uses the repaired denominator `tfaOptDenomDiv` (`tfaDelta4True`) inside
  `tfa_approx_nonasymptotic_bounds`; the `O(κ² / d)` asymptotic scaling in Theorem 3 holds
  identically.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2407_10005

/-! ### 1. Non-asymptotic bounds and Theorem 3 -/

section TfaAsymptoticTheorems

private lemma tfaOptNumer_sub_kappa_sq {d : ℕ} (hd : 1 ≤ d) (α : ℝ) :
    let κ := α ^ 2 * (d : ℝ) + 1
    0 ≤ tfaOptNumer d α - κ ^ 2 ∧
    tfaOptNumer d α - κ ^ 2 ≤ (18 / (d : ℝ)) * κ ^ 2 := by
  dsimp only
  let κ := α ^ 2 * (d : ℝ) + 1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ_ge1 : 1 ≤ κ := by dsimp [κ]; linarith [mul_nonneg (sq_nonneg α) hd_pos.le]
  have hid : tfaOptNumer d α - κ ^ 2 = (6 * (d : ℝ) + 8) * α ^ 4 + 4 * α ^ 2 := by
    rw [tfaOptNumer_def, tfaDelta0_def, tfaDelta1_def]; dsimp [κ]; ring
  rw [hid]
  refine ⟨by positivity, ?_⟩
  have hκ2 : κ ^ 2 = α ^ 4 * (d : ℝ) ^ 2 + 2 * α ^ 2 * (d : ℝ) + 1 := by dsimp [κ]; ring
  have ha_d_le : α ^ 2 * (d : ℝ) ≤ κ := by dsimp [κ]; linarith
  have ha4_d2_le : α ^ 4 * (d : ℝ) ^ 2 ≤ κ ^ 2 := by
    calc α ^ 4 * (d : ℝ) ^ 2 = (α ^ 2 * (d : ℝ)) ^ 2 := by ring
      _ ≤ κ ^ 2 := pow_le_pow_left₀ (by positivity) ha_d_le 2
  have hκ_le_sq : κ ≤ κ ^ 2 := by nlinarith
  have h68 : (6 * (d : ℝ) + 8) ≤ 14 * (d : ℝ) := by linarith
  have hmul : ((6 * (d : ℝ) + 8) * α ^ 4 + 4 * α ^ 2) * (d : ℝ) ≤ 18 * κ ^ 2 := by
    calc ((6 * (d : ℝ) + 8) * α ^ 4 + 4 * α ^ 2) * (d : ℝ)
        ≤ (14 * (d : ℝ) * α ^ 4 + 4 * α ^ 2) * (d : ℝ) := by gcongr
      _ = 14 * (α ^ 4 * (d : ℝ) ^ 2) + 4 * (α ^ 2 * (d : ℝ)) := by ring
      _ ≤ 14 * κ ^ 2 + 4 * κ ^ 2 := add_le_add (by gcongr) (mul_le_mul_of_nonneg_left
          (ha_d_le.trans hκ_le_sq) (by norm_num))
      _ = 18 * κ ^ 2 := by ring
  calc (6 * (d : ℝ) + 8) * α ^ 4 + 4 * α ^ 2
      = ((6 * (d : ℝ) + 8) * α ^ 4 + 4 * α ^ 2) * (d : ℝ) / (d : ℝ) := by
          field_simp [hd_pos.ne']
    _ ≤ (18 * κ ^ 2) / (d : ℝ) := by gcongr
    _ = (18 / (d : ℝ)) * κ ^ 2 := by ring

private lemma tfaOptDenomDiv_sub_D0 {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {α γ : ℝ} (hγ : γ ^ 2 = 1 / (α ^ 2 * (d : ℝ) + 1)) (σ : ℝ) :
    let κ := α ^ 2 * (d : ℝ) + 1
    let D0 := κ ^ 3 * (n : ℝ) + κ * (d : ℝ) + κ * σ ^ 2
    0 ≤ tfaOptDenomDiv n d α γ σ - D0 ∧
    tfaOptDenomDiv n d α γ σ - D0 ≤ ((5 * κ ^ 2 + 60 * κ + 170) / (d : ℝ)) * D0 := by
  dsimp only
  let κ := α ^ 2 * (d : ℝ) + 1
  let D0 := κ ^ 3 * (n : ℝ) + κ * (d : ℝ) + κ * σ ^ 2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ_ge1 : 1 ≤ κ := by dsimp [κ]; linarith [mul_nonneg (sq_nonneg α) hd_pos.le]
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ_ge1
  have hκ_le_sq : κ ≤ κ ^ 2 := by nlinarith
  have hκ_le_cu : κ ≤ κ ^ 3 := by nlinarith
  have hκ2_le_cu : κ ^ 2 ≤ κ ^ 3 := by nlinarith
  have ha_d_le : α ^ 2 * (d : ℝ) ≤ κ := by dsimp [κ]; linarith
  have ha4_d2_le : α ^ 4 * (d : ℝ) ^ 2 ≤ κ ^ 2 := by
    calc α ^ 4 * (d : ℝ) ^ 2 = (α ^ 2 * (d : ℝ)) ^ 2 := by ring
      _ ≤ κ ^ 2 := pow_le_pow_left₀ (by positivity) ha_d_le 2
  have ha6_d3_le : α ^ 6 * (d : ℝ) ^ 3 ≤ κ ^ 3 := by
    calc α ^ 6 * (d : ℝ) ^ 3 = (α ^ 2 * (d : ℝ)) ^ 3 := by ring
      _ ≤ κ ^ 3 := pow_le_pow_left₀ (by positivity) ha_d_le 3
  have ha2_d2_le : α ^ 2 * (d : ℝ) ^ 2 ≤ κ * (d : ℝ) := by
    calc α ^ 2 * (d : ℝ) ^ 2 = (α ^ 2 * (d : ℝ)) * (d : ℝ) := by ring
      _ ≤ (α ^ 2 * (d : ℝ) + 1) * (d : ℝ) := by gcongr
  have hid : tfaOptDenomDiv n d α γ σ - D0 =
      (12 * (d : ℝ) ^ 2 + 44 * (d : ℝ) + 48) * (n : ℝ) * α ^ 6 +
        (18 * (d : ℝ) + 24) * (n : ℝ) * α ^ 4 +
        (4 * (d : ℝ) ^ 2 + 24 * (d : ℝ) + 32) * α ^ 4 +
        (7 * (d : ℝ) + 6 * (n : ℝ) + 10) * α ^ 2 + 1 +
        κ * σ ^ 2 * ((d + 2 : ℝ) * α ^ 4 + 2 * α ^ 2) := by
    rw [tfaOptDenomDiv_def, hγ, one_div, div_inv_eq_mul, tfaDelta0_def, tfaDelta2_def,
      tfaDelta3_def, tfaDelta4True_def]
    dsimp [D0, κ]
    ring
  rw [hid]
  refine ⟨by positivity, ?_⟩
  have h1 : (12 * (d : ℝ) ^ 2 + 44 * (d : ℝ) + 48) * (n : ℝ) * α ^ 6 ≤
      (104 / (d : ℝ)) * (κ ^ 3 * (n : ℝ)) := by
    have hc : 12 * (d : ℝ) ^ 2 + 44 * (d : ℝ) + 48 ≤ 104 * (d : ℝ) ^ 2 := by
      have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      linarith
    have hm : ((12 * (d : ℝ) ^ 2 + 44 * (d : ℝ) + 48) * (n : ℝ) * α ^ 6) * (d : ℝ) ≤
        104 * (κ ^ 3 * (n : ℝ)) := by
      calc ((12 * (d : ℝ) ^ 2 + 44 * (d : ℝ) + 48) * (n : ℝ) * α ^ 6) * (d : ℝ)
          ≤ (104 * (d : ℝ) ^ 2 * (n : ℝ) * α ^ 6) * (d : ℝ) := by gcongr
        _ = 104 * (α ^ 6 * (d : ℝ) ^ 3) * (n : ℝ) := by ring
        _ ≤ 104 * κ ^ 3 * (n : ℝ) := by gcongr
        _ = 104 * (κ ^ 3 * (n : ℝ)) := by ring
    calc (12 * (d : ℝ) ^ 2 + 44 * (d : ℝ) + 48) * (n : ℝ) * α ^ 6
        = ((12 * (d : ℝ) ^ 2 + 44 * (d : ℝ) + 48) * (n : ℝ) * α ^ 6) * (d : ℝ) / (d : ℝ) := by
            field_simp [hd_pos.ne']
      _ ≤ (104 * (κ ^ 3 * (n : ℝ))) / (d : ℝ) := by gcongr
      _ = (104 / (d : ℝ)) * (κ ^ 3 * (n : ℝ)) := by ring
  have h2 : (18 * (d : ℝ) + 24) * (n : ℝ) * α ^ 4 ≤ (42 / (d : ℝ)) * (κ ^ 3 * (n : ℝ)) := by
    have hc : 18 * (d : ℝ) + 24 ≤ 42 * (d : ℝ) := by linarith
    have hm : ((18 * (d : ℝ) + 24) * (n : ℝ) * α ^ 4) * (d : ℝ) ≤ 42 * (κ ^ 3 * (n : ℝ)) := by
      calc ((18 * (d : ℝ) + 24) * (n : ℝ) * α ^ 4) * (d : ℝ)
          ≤ (42 * (d : ℝ) * (n : ℝ) * α ^ 4) * (d : ℝ) := by gcongr
        _ = 42 * (α ^ 4 * (d : ℝ) ^ 2) * (n : ℝ) := by ring
        _ ≤ 42 * κ ^ 3 * (n : ℝ) := by gcongr; exact ha4_d2_le.trans hκ2_le_cu
        _ = 42 * (κ ^ 3 * (n : ℝ)) := by ring
    calc (18 * (d : ℝ) + 24) * (n : ℝ) * α ^ 4
        = ((18 * (d : ℝ) + 24) * (n : ℝ) * α ^ 4) * (d : ℝ) / (d : ℝ) := by
            field_simp [hd_pos.ne']
      _ ≤ (42 * (κ ^ 3 * (n : ℝ))) / (d : ℝ) := by gcongr
      _ = (42 / (d : ℝ)) * (κ ^ 3 * (n : ℝ)) := by ring
  have h3 : (4 * (d : ℝ) ^ 2 + 24 * (d : ℝ) + 32) * α ^ 4 ≤
      ((60 * κ) / (d : ℝ)) * (κ * (d : ℝ)) := by
    have hc : 4 * (d : ℝ) ^ 2 + 24 * (d : ℝ) + 32 ≤ 60 * (d : ℝ) ^ 2 := by
      have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      linarith
    have hm : ((4 * (d : ℝ) ^ 2 + 24 * (d : ℝ) + 32) * α ^ 4) * (d : ℝ) ≤
        60 * κ * (κ * (d : ℝ)) := by
      calc ((4 * (d : ℝ) ^ 2 + 24 * (d : ℝ) + 32) * α ^ 4) * (d : ℝ)
          ≤ (60 * (d : ℝ) ^ 2 * α ^ 4) * (d : ℝ) := by gcongr
        _ = 60 * (α ^ 2 * (d : ℝ)) * (α ^ 2 * (d : ℝ) ^ 2) := by ring
        _ ≤ 60 * κ * (κ * (d : ℝ)) := by gcongr
    calc (4 * (d : ℝ) ^ 2 + 24 * (d : ℝ) + 32) * α ^ 4
        = ((4 * (d : ℝ) ^ 2 + 24 * (d : ℝ) + 32) * α ^ 4) * (d : ℝ) / (d : ℝ) := by
            field_simp [hd_pos.ne']
      _ ≤ (60 * κ * (κ * (d : ℝ))) / (d : ℝ) := by gcongr
      _ = ((60 * κ) / (d : ℝ)) * (κ * (d : ℝ)) := by ring
  have h4 : (7 * (d : ℝ) + 6 * (n : ℝ) + 10) * α ^ 2 + 1 ≤
      (6 / (d : ℝ)) * (κ ^ 3 * (n : ℝ)) + (18 / (d : ℝ)) * (κ * (d : ℝ)) := by
    have hm1 : 6 * (n : ℝ) * α ^ 2 * (d : ℝ) ≤ 6 * (κ ^ 3 * (n : ℝ)) := by
      calc 6 * (n : ℝ) * α ^ 2 * (d : ℝ) = 6 * (α ^ 2 * (d : ℝ)) * (n : ℝ) := by ring
        _ ≤ 6 * κ ^ 3 * (n : ℝ) := by gcongr; exact ha_d_le.trans hκ_le_cu
        _ = 6 * (κ ^ 3 * (n : ℝ)) := by ring
    have hm2 : ((7 * (d : ℝ) + 10) * α ^ 2 + 1) * (d : ℝ) ≤ 18 * (κ * (d : ℝ)) := by
      have hc : (7 * (d : ℝ) + 10) * α ^ 2 * (d : ℝ) ≤ 17 * (κ * (d : ℝ)) := by
        calc (7 * (d : ℝ) + 10) * α ^ 2 * (d : ℝ) ≤ (17 * (d : ℝ)) * α ^ 2 * (d : ℝ) := by
                gcongr; linarith
          _ = 17 * (α ^ 2 * (d : ℝ) ^ 2) := by ring
          _ ≤ 17 * (κ * (d : ℝ)) := by gcongr
      have h1d : (d : ℝ) ≤ κ * (d : ℝ) := le_mul_of_one_le_left hd_pos.le hκ_ge1
      linarith
    calc (7 * (d : ℝ) + 6 * (n : ℝ) + 10) * α ^ 2 + 1
        = ((6 * (n : ℝ) * α ^ 2 * (d : ℝ)) + (((7 * (d : ℝ) + 10) * α ^ 2 + 1) * (d : ℝ))) /
            (d : ℝ) := by field_simp [hd_pos.ne']; ring
      _ ≤ (6 * (κ ^ 3 * (n : ℝ)) + 18 * (κ * (d : ℝ))) / (d : ℝ) := by gcongr
      _ = (6 / (d : ℝ)) * (κ ^ 3 * (n : ℝ)) + (18 / (d : ℝ)) * (κ * (d : ℝ)) := by ring
  have h5 : κ * σ ^ 2 * ((d + 2 : ℝ) * α ^ 4 + 2 * α ^ 2) ≤
      ((5 * κ ^ 2) / (d : ℝ)) * (κ * σ ^ 2) := by
    have hm : ((d + 2 : ℝ) * α ^ 4 + 2 * α ^ 2) * (d : ℝ) ≤ 5 * κ ^ 2 := by
      have hd3 : (d + 2 : ℝ) ≤ 3 * (d : ℝ) := by linarith
      calc ((d + 2 : ℝ) * α ^ 4 + 2 * α ^ 2) * (d : ℝ)
          ≤ (3 * (d : ℝ) * α ^ 4 + 2 * α ^ 2) * (d : ℝ) := by gcongr
        _ = 3 * (α ^ 4 * (d : ℝ) ^ 2) + 2 * (α ^ 2 * (d : ℝ)) := by ring
        _ ≤ 3 * κ ^ 2 + 2 * κ ^ 2 := add_le_add (by gcongr) (mul_le_mul_of_nonneg_left
            (ha_d_le.trans hκ_le_sq) (by norm_num))
        _ = 5 * κ ^ 2 := by ring
    have hdiv : (d + 2 : ℝ) * α ^ 4 + 2 * α ^ 2 ≤ (5 * κ ^ 2) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]; exact hm
    calc κ * σ ^ 2 * ((d + 2 : ℝ) * α ^ 4 + 2 * α ^ 2)
        ≤ κ * σ ^ 2 * ((5 * κ ^ 2) / (d : ℝ)) := by gcongr
      _ = ((5 * κ ^ 2) / (d : ℝ)) * (κ * σ ^ 2) := by ring
  have hD0_n : κ ^ 3 * (n : ℝ) ≤ D0 := by
    dsimp [D0]; linarith [show 0 ≤ κ * (d : ℝ) by positivity, show 0 ≤ κ * σ ^ 2 by positivity]
  have hD0_d : κ * (d : ℝ) ≤ D0 := by
    dsimp [D0]; linarith [show 0 ≤ κ ^ 3 * (n : ℝ) by positivity, show 0 ≤ κ * σ ^ 2 by positivity]
  have hD0_s : κ * σ ^ 2 ≤ D0 := by
    dsimp [D0]
    linarith [show 0 ≤ κ ^ 3 * (n : ℝ) by positivity, show 0 ≤ κ * (d : ℝ) by positivity]
  have hsum := add_le_add (add_le_add (add_le_add h1 h2) (add_le_add h3 h4)) h5
  have ha : (152 / (d : ℝ)) * (κ ^ 3 * (n : ℝ)) ≤ (152 / (d : ℝ)) * D0 := by gcongr
  have hb : ((60 * κ + 18) / (d : ℝ)) * (κ * (d : ℝ)) ≤ ((60 * κ + 18) / (d : ℝ)) * D0 := by
    gcongr
  have hc : ((5 * κ ^ 2) / (d : ℝ)) * (κ * σ ^ 2) ≤ ((5 * κ ^ 2) / (d : ℝ)) * D0 := by
    gcongr
  calc (12 * (d : ℝ) ^ 2 + 44 * (d : ℝ) + 48) * (n : ℝ) * α ^ 6 +
        (18 * (d : ℝ) + 24) * (n : ℝ) * α ^ 4 +
        (4 * (d : ℝ) ^ 2 + 24 * (d : ℝ) + 32) * α ^ 4 +
        (7 * (d : ℝ) + 6 * (n : ℝ) + 10) * α ^ 2 + 1 +
        κ * σ ^ 2 * ((d + 2 : ℝ) * α ^ 4 + 2 * α ^ 2)
      = (12 * (d : ℝ) ^ 2 + 44 * (d : ℝ) + 48) * (n : ℝ) * α ^ 6 +
        (18 * (d : ℝ) + 24) * (n : ℝ) * α ^ 4 +
        ((4 * (d : ℝ) ^ 2 + 24 * (d : ℝ) + 32) * α ^ 4 +
          ((7 * (d : ℝ) + 6 * (n : ℝ) + 10) * α ^ 2 + 1)) +
        κ * σ ^ 2 * ((d + 2 : ℝ) * α ^ 4 + 2 * α ^ 2) := by ring
    _ ≤ (104 / (d : ℝ)) * (κ ^ 3 * (n : ℝ)) + (42 / (d : ℝ)) * (κ ^ 3 * (n : ℝ)) +
        (((60 * κ) / (d : ℝ)) * (κ * (d : ℝ)) +
          ((6 / (d : ℝ)) * (κ ^ 3 * (n : ℝ)) + (18 / (d : ℝ)) * (κ * (d : ℝ)))) +
        ((5 * κ ^ 2) / (d : ℝ)) * (κ * σ ^ 2) := hsum
    _ = (152 / (d : ℝ)) * (κ ^ 3 * (n : ℝ)) +
        ((60 * κ + 18) / (d : ℝ)) * (κ * (d : ℝ)) +
        ((5 * κ ^ 2) / (d : ℝ)) * (κ * σ ^ 2) := by ring
    _ ≤ (152 / (d : ℝ)) * D0 + ((60 * κ + 18) / (d : ℝ)) * D0 +
        ((5 * κ ^ 2) / (d : ℝ)) * D0 := add_le_add (add_le_add ha hb) hc
    _ = ((5 * κ ^ 2 + 60 * κ + 170) / (d : ℝ)) * D0 := by ring

/-- Non-asymptotic task-feature alignment approximation bounds: when `1 ≤ d`, `1 ≤ n`, and
`γ² = 1 / κ` (`κ = α² d + 1`), the exact weight ratio `tfaOptScalar / tfaApproxScalar` differs
from `1` by `O(κ² / d)` and the exact risk `tfaOptRisk` differs from `tfaApproxRisk` by at most
`5 κ² + 60 κ + 532` (so `(tfaOptRisk - tfaApproxRisk) / d = O(κ² / d)`). -/
theorem tfa_approx_nonasymptotic_bounds {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {α γ : ℝ} (hγ : γ ^ 2 = 1 / (α ^ 2 * (d : ℝ) + 1)) (σ : ℝ) :
    let κ := α ^ 2 * (d : ℝ) + 1
    |tfaOptScalar n d α γ σ / tfaApproxScalar n d α σ - 1| ≤
      (5 * κ ^ 2 + 60 * κ + 188) / (d : ℝ) ∧
    |tfaOptRisk n d α γ σ - tfaApproxRisk n d α σ| ≤ 5 * κ ^ 2 + 60 * κ + 532 ∧
    |(tfaOptRisk n d α γ σ - tfaApproxRisk n d α σ) / (d : ℝ)| ≤
      (5 * κ ^ 2 + 60 * κ + 532) / (d : ℝ) := by
  dsimp only
  let κ := α ^ 2 * (d : ℝ) + 1
  let D0 := κ ^ 3 * (n : ℝ) + κ * (d : ℝ) + κ * σ ^ 2
  let D1 := tfaOptDenomDiv n d α γ σ
  let Pκ := 5 * κ ^ 2 + 60 * κ + 170
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ_ge1 : 1 ≤ κ := by dsimp [κ]; linarith [mul_nonneg (sq_nonneg α) hd_pos.le]
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ_ge1
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have hpos : (0 : ℝ) < 1 / (α ^ 2 * (d : ℝ) + 1) := by positivity
    rw [← hγ, h0, zero_pow two_ne_zero] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨hN_nn, hN_le⟩ := tfaOptNumer_sub_kappa_sq hd α
  obtain ⟨hD_nn, hD_le⟩ := tfaOptDenomDiv_sub_D0 (n := n) hd hn hγ σ
  have hD0_pos : 0 < D0 := by dsimp [D0]; positivity
  have hD1_ge_D0 : D0 ≤ D1 := by dsimp [D1]; linarith
  have hD1_pos : 0 < D1 := lt_of_lt_of_le hD0_pos hD1_ge_D0
  have hA_pos : 0 < κ * (n : ℝ) + ((d : ℝ) + σ ^ 2) / κ := by positivity
  have hA_eq : κ * (n : ℝ) + ((d : ℝ) + σ ^ 2) / κ = D0 / κ ^ 2 := by
    dsimp [D0]; field_simp [hκ_pos.ne']; ring
  have hsc_id : tfaOptScalar n d α γ σ / tfaApproxScalar n d α σ - 1 =
      ((tfaOptNumer d α - κ ^ 2) * D0 - κ ^ 2 * (D1 - D0)) / (κ ^ 2 * D1) := by
    rw [tfaOptScalar_eq_div hγ_ne, tfaApproxScalar_def]
    change (tfaOptNumer d α / D1) / (1 / (κ * (n : ℝ) + ((d : ℝ) + σ ^ 2) / κ)) - 1 = _
    rw [hA_eq]
    field_simp [hκ_pos.ne', hD0_pos.ne', hD1_pos.ne']
    ring
  have hsc_bd : |tfaOptScalar n d α γ σ / tfaApproxScalar n d α σ - 1| ≤
      (5 * κ ^ 2 + 60 * κ + 188) / (d : ℝ) := by
    rw [hsc_id, abs_div, abs_of_pos (mul_pos (pow_pos hκ_pos 2) hD1_pos)]
    have hnum_le : |(tfaOptNumer d α - κ ^ 2) * D0 - κ ^ 2 * (D1 - D0)| ≤
        ((Pκ + 18) / (d : ℝ)) * (κ ^ 2 * D0) := by
      calc |(tfaOptNumer d α - κ ^ 2) * D0 - κ ^ 2 * (D1 - D0)|
          ≤ |(tfaOptNumer d α - κ ^ 2) * D0| + |κ ^ 2 * (D1 - D0)| := abs_sub _ _
        _ = (tfaOptNumer d α - κ ^ 2) * D0 + κ ^ 2 * (D1 - D0) := by
            rw [abs_of_nonneg (mul_nonneg hN_nn hD0_pos.le),
              abs_of_nonneg (mul_nonneg (sq_nonneg κ) hD_nn)]
        _ ≤ ((18 / (d : ℝ)) * κ ^ 2) * D0 + κ ^ 2 * ((Pκ / (d : ℝ)) * D0) := by gcongr
        _ = ((Pκ + 18) / (d : ℝ)) * (κ ^ 2 * D0) := by ring
    refine (div_le_div_of_nonneg_right hnum_le (mul_pos (pow_pos hκ_pos 2) hD1_pos).le).trans ?_
    have hkD0 : κ ^ 2 * D0 ≤ κ ^ 2 * D1 := mul_le_mul_of_nonneg_left hD1_ge_D0 (sq_nonneg κ)
    calc (((Pκ + 18) / (d : ℝ)) * (κ ^ 2 * D0)) / (κ ^ 2 * D1)
        ≤ (((Pκ + 18) / (d : ℝ)) * (κ ^ 2 * D0)) / (κ ^ 2 * D0) := by gcongr
      _ = (5 * κ ^ 2 + 60 * κ + 188) / (d : ℝ) := by
          have hkD : κ ^ 2 * D0 ≠ 0 := by positivity
          field_simp [hkD]; dsimp [Pκ]; ring
  have hrk_id : tfaOptRisk n d α γ σ - tfaApproxRisk n d α σ =
      (2 * (d : ℝ) * α ^ 2 / κ) -
        (n : ℝ) * (d : ℝ) * ((tfaOptNumer d α ^ 2 - κ ^ 4) * D0 - κ ^ 4 * (D1 - D0)) /
          (κ * D0 * D1) := by
    rw [tfaOptRisk_def, tfaOptScalar_eq_div hγ_ne, tfaApproxRisk_def, tfaDelta0_def]
    change (d : ℝ) * γ ^ 2 * ((d + 2 : ℝ) * α ^ 2 + 1) + σ ^ 2 -
        (tfaOptNumer d α / D1) * (n : ℝ) * (d : ℝ) * γ ^ 2 * tfaOptNumer d α -
      ((d : ℝ) + σ ^ 2 - κ * (n : ℝ) * (d : ℝ) / (κ * (n : ℝ) + ((d : ℝ) + σ ^ 2) / κ)) = _
    rw [hA_eq, hγ]
    field_simp [hκ_pos.ne', hD0_pos.ne', hD1_pos.ne']
    ring
  have hN_upper : tfaOptNumer d α ≤ 19 * κ ^ 2 := by
    have h18 : (18 / (d : ℝ)) * κ ^ 2 ≤ 18 * κ ^ 2 := by
      have hd1 : (18 / (d : ℝ)) ≤ 18 := by rw [div_le_iff₀ hd_pos]; linarith
      exact mul_le_mul_of_nonneg_right hd1 (sq_nonneg κ)
    linarith
  have hN_sq_nn : 0 ≤ tfaOptNumer d α ^ 2 - κ ^ 4 := by
    have hfac : tfaOptNumer d α ^ 2 - κ ^ 4 =
        (tfaOptNumer d α - κ ^ 2) * (tfaOptNumer d α + κ ^ 2) := by ring
    rw [hfac]
    exact mul_nonneg hN_nn (by rw [tfaOptNumer_def, tfaDelta0_def, tfaDelta1_def]; positivity)
  have hN_sq_le : tfaOptNumer d α ^ 2 - κ ^ 4 ≤ (360 / (d : ℝ)) * κ ^ 4 := by
    have hfac : tfaOptNumer d α ^ 2 - κ ^ 4 =
        (tfaOptNumer d α - κ ^ 2) * (tfaOptNumer d α + κ ^ 2) := by ring
    rw [hfac]
    calc (tfaOptNumer d α - κ ^ 2) * (tfaOptNumer d α + κ ^ 2)
        ≤ ((18 / (d : ℝ)) * κ ^ 2) * (20 * κ ^ 2) :=
          mul_le_mul hN_le (by linarith)
            (by rw [tfaOptNumer_def, tfaDelta0_def, tfaDelta1_def]; positivity) (by positivity)
      _ = (360 / (d : ℝ)) * κ ^ 4 := by ring
  have hD1_n : κ ^ 3 * (n : ℝ) ≤ D1 := by
    have h0 : κ ^ 3 * (n : ℝ) ≤ D0 := by
      dsimp [D0]; linarith [show 0 ≤ κ * (d : ℝ) by positivity, show 0 ≤ κ * σ ^ 2 by positivity]
    exact h0.trans hD1_ge_D0
  have ht0 : |2 * (d : ℝ) * α ^ 2 / κ| ≤ 2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hκ_pos]
    dsimp [κ]; nlinarith
  have ht1 : (n : ℝ) * (d : ℝ) * ((tfaOptNumer d α ^ 2 - κ ^ 4) * D0) / (κ * D0 * D1) ≤ 360 := by
    calc (n : ℝ) * (d : ℝ) * ((tfaOptNumer d α ^ 2 - κ ^ 4) * D0) / (κ * D0 * D1)
        ≤ (n : ℝ) * (d : ℝ) * (((360 / (d : ℝ)) * κ ^ 4) * D0) /
            (κ * D0 * (κ ^ 3 * (n : ℝ))) := by gcongr
      _ = 360 := by
          have hk0 : κ ≠ 0 := hκ_pos.ne'
          field_simp [hd_pos.ne', hn_pos.ne', hk0, hD0_pos.ne']
  have ht2 : (n : ℝ) * (d : ℝ) * (κ ^ 4 * (D1 - D0)) / (κ * D0 * D1) ≤ Pκ := by
    calc (n : ℝ) * (d : ℝ) * (κ ^ 4 * (D1 - D0)) / (κ * D0 * D1)
        ≤ (n : ℝ) * (d : ℝ) * (κ ^ 4 * ((Pκ / (d : ℝ)) * D0)) /
            (κ * D0 * (κ ^ 3 * (n : ℝ))) := by gcongr
      _ = Pκ := by
          have hk0 : κ ≠ 0 := hκ_pos.ne'
          field_simp [hd_pos.ne', hn_pos.ne', hk0, hD0_pos.ne']
  have hrk_bd : |tfaOptRisk n d α γ σ - tfaApproxRisk n d α σ| ≤ 5 * κ ^ 2 + 60 * κ + 532 := by
    rw [hrk_id]
    have hsplit : (n : ℝ) * (d : ℝ) * ((tfaOptNumer d α ^ 2 - κ ^ 4) * D0 - κ ^ 4 * (D1 - D0)) /
        (κ * D0 * D1) =
        (n : ℝ) * (d : ℝ) * ((tfaOptNumer d α ^ 2 - κ ^ 4) * D0) / (κ * D0 * D1) -
          (n : ℝ) * (d : ℝ) * (κ ^ 4 * (D1 - D0)) / (κ * D0 * D1) := by ring
    calc |2 * (d : ℝ) * α ^ 2 / κ -
          (n : ℝ) * (d : ℝ) * ((tfaOptNumer d α ^ 2 - κ ^ 4) * D0 - κ ^ 4 * (D1 - D0)) /
            (κ * D0 * D1)|
        ≤ |2 * (d : ℝ) * α ^ 2 / κ| +
          |(n : ℝ) * (d : ℝ) * ((tfaOptNumer d α ^ 2 - κ ^ 4) * D0) / (κ * D0 * D1) -
            (n : ℝ) * (d : ℝ) * (κ ^ 4 * (D1 - D0)) / (κ * D0 * D1)| := by
          rw [← hsplit]; exact abs_sub _ _
      _ ≤ |2 * (d : ℝ) * α ^ 2 / κ| +
          (|(n : ℝ) * (d : ℝ) * ((tfaOptNumer d α ^ 2 - κ ^ 4) * D0) / (κ * D0 * D1)| +
            |(n : ℝ) * (d : ℝ) * (κ ^ 4 * (D1 - D0)) / (κ * D0 * D1)|) :=
          add_le_add le_rfl (abs_sub _ _)
      _ = |2 * (d : ℝ) * α ^ 2 / κ| +
          ((n : ℝ) * (d : ℝ) * ((tfaOptNumer d α ^ 2 - κ ^ 4) * D0) / (κ * D0 * D1) +
            (n : ℝ) * (d : ℝ) * (κ ^ 4 * (D1 - D0)) / (κ * D0 * D1)) := by
          have ha1 : 0 ≤ (n : ℝ) * (d : ℝ) *
              ((tfaOptNumer d α ^ 2 - κ ^ 4) * D0) / (κ * D0 * D1) :=
            div_nonneg (mul_nonneg (by positivity) (mul_nonneg hN_sq_nn hD0_pos.le)) (by positivity)
          have ha2 : 0 ≤ (n : ℝ) * (d : ℝ) *
              (κ ^ 4 * (D1 - D0)) / (κ * D0 * D1) :=
            div_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) hD_nn))
              (by positivity)
          rw [abs_of_nonneg ha1, abs_of_nonneg ha2]
      _ ≤ 2 + (360 + Pκ) := add_le_add ht0 (add_le_add ht1 ht2)
      _ = 5 * κ ^ 2 + 60 * κ + 532 := by dsimp [Pκ]; ring
  have hrk_norm : |(tfaOptRisk n d α γ σ - tfaApproxRisk n d α σ) / (d : ℝ)| ≤
      (5 * κ ^ 2 + 60 * κ + 532) / (d : ℝ) := by
    rw [abs_div, abs_of_pos hd_pos]
    exact div_le_div_of_nonneg_right hrk_bd hd_pos.le
  exact ⟨hsc_bd, hrk_bd, hrk_norm⟩

/-- In the large-dimension scaling regime `d k → ∞`, `n k ≥ 1`, `α = O(1 / √d)`, and
`γ k ^ 2 = 1 / (α k ^ 2 * d k + 1)`, let `W_opt k = tfaOptScalar ... • 1` and
`W_approx k = tfaApproxScalar ... • 1`. Each `W_opt k` minimizes `tfaScaledRisk` and `pgdRisk`
with `optPgdRisk = optAttRisk = optSsmRisk`, `tfaOptScalar / tfaApproxScalar → 1`,
`‖W_opt - W_approx‖ / ‖W_approx‖ → 0`, `|optPgdRisk - tfaApproxRisk| = O(1)`, and
`(optPgdRisk - tfaApproxRisk) / d → 0`. -/
theorem thm_feature_asymptotic {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {n d : ℕ → ℕ} {α γ : ℕ → ℝ} {σ : ℝ}
    {X : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (d k)) ℝ}
    {x β : ∀ k, Ω k → Fin (d k) → ℝ}
    {ξ : ∀ k, Ω k → Fin (n k) → ℝ}
    {ξ_query : ∀ k, Ω k → ℝ}
    (hd_top : Tendsto (fun k ↦ (d k : ℝ)) atTop atTop)
    (hn_pos : ∀ᶠ k in atTop, 1 ≤ n k)
    (hα_bigO : Asymptotics.IsBigO atTop α (fun k ↦ 1 / Real.sqrt (d k : ℝ)))
    (hγ : ∀ᶠ k in atTop, (γ k) ^ 2 = 1 / ((α k) ^ 2 * (d k : ℝ) + 1))
    (h_tfa : ∀ k, IsTfaLinearData (P k) (α k) σ (X k) (x k) (β k) (ξ k) (ξ_query k)) :
    let W_opt (k : ℕ) :=
      tfaOptScalar (n k) (d k) (α k) (γ k) σ • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
    let W_approx (k : ℕ) :=
      tfaApproxScalar (n k) (d k) (α k) σ • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (∀ k, IsMinOn (tfaScaledRisk (P k) (γ k) (X k) (x k) (β k) (ξ k) (ξ_query k)) Set.univ
        (W_opt k) ∧
      IsMinOn (pgdRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k)) Set.univ
        (W_opt k) ∧
      optAttRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) =
        optPgdRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) ∧
      optSsmRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) =
        optPgdRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k)) ∧
    Tendsto (fun k ↦ tfaOptScalar (n k) (d k) (α k) (γ k) σ /
        tfaApproxScalar (n k) (d k) (α k) σ) atTop (𝓝 1) ∧
    Tendsto (fun k ↦ ‖W_opt k - W_approx k‖ / ‖W_approx k‖) atTop (𝓝 0) ∧
    (∃ C : ℝ, ∀ᶠ k in atTop,
      |optPgdRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) -
        tfaApproxRisk (n k) (d k) (α k) σ| ≤ C) ∧
    Tendsto (fun k ↦
      (optPgdRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) -
        tfaApproxRisk (n k) (d k) (α k) σ) / (d k : ℝ)) atTop (𝓝 0) := by
  dsimp only
  let W_opt (k : ℕ) :=
    tfaOptScalar (n k) (d k) (α k) (γ k) σ • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
  let W_approx (k : ℕ) :=
    tfaApproxScalar (n k) (d k) (α k) σ • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
  obtain ⟨c_bound, hc_ev⟩ := Asymptotics.isBigO_iff.mp hα_bigO
  let M_α : ℝ := max c_bound 0
  have hM_nn : 0 ≤ M_α := le_max_right _ _
  have hα_sq_d_bdd : ∀ᶠ k in atTop, (α k) ^ 2 * (d k : ℝ) ≤ M_α ^ 2 := by
    filter_upwards [hc_ev, hd_top.eventually_gt_atTop 0] with k hk hdk
    have hk_abs : |α k| ≤ M_α / Real.sqrt (d k : ℝ) := by
      have hsq_pos : 0 < Real.sqrt (d k : ℝ) := Real.sqrt_pos.mpr hdk
      have hnorm : |α k| ≤ c_bound * (1 / Real.sqrt (d k : ℝ)) := by
        simpa [Real.norm_eq_abs, abs_of_pos hsq_pos] using hk
      calc |α k| ≤ c_bound * (1 / Real.sqrt (d k : ℝ)) := hnorm
        _ ≤ M_α * (1 / Real.sqrt (d k : ℝ)) := by gcongr; exact le_max_left _ _
        _ = M_α / Real.sqrt (d k : ℝ) := by ring
    have hsq : (α k) ^ 2 ≤ M_α ^ 2 / (d k : ℝ) := by
      calc (α k) ^ 2 = |α k| ^ 2 := (sq_abs _).symm
        _ ≤ (M_α / Real.sqrt (d k : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hk_abs 2
        _ = M_α ^ 2 / (Real.sqrt (d k : ℝ)) ^ 2 := div_pow _ _ _
        _ = M_α ^ 2 / (d k : ℝ) := by rw [Real.sq_sqrt hdk.le]
    calc (α k) ^ 2 * (d k : ℝ) ≤ (M_α ^ 2 / (d k : ℝ)) * (d k : ℝ) := by gcongr
      _ = M_α ^ 2 := div_mul_cancel₀ _ hdk.ne'
  let Kmax : ℝ := M_α ^ 2 + 1
  have hκ_bdd : ∀ᶠ k in atTop, (α k) ^ 2 * (d k : ℝ) + 1 ≤ Kmax := by
    filter_upwards [hα_sq_d_bdd] with k hk
    dsimp [Kmax]; linarith
  have hKmax_nn : 0 ≤ Kmax := by dsimp [Kmax]; positivity
  have hev_bds : ∀ᶠ k in atTop,
      |tfaOptScalar (n k) (d k) (α k) (γ k) σ / tfaApproxScalar (n k) (d k) (α k) σ - 1| ≤
        (5 * Kmax ^ 2 + 60 * Kmax + 188) / (d k : ℝ) ∧
      |tfaOptRisk (n k) (d k) (α k) (γ k) σ - tfaApproxRisk (n k) (d k) (α k) σ| ≤
        5 * Kmax ^ 2 + 60 * Kmax + 532 ∧
      |(tfaOptRisk (n k) (d k) (α k) (γ k) σ - tfaApproxRisk (n k) (d k) (α k) σ) /
        (d k : ℝ)| ≤ (5 * Kmax ^ 2 + 60 * Kmax + 532) / (d k : ℝ) := by
    have hd_ge1 : ∀ᶠ k in atTop, 1 ≤ d k := by
      filter_upwards [hd_top.eventually_ge_atTop 1] with k hk
      exact_mod_cast hk
    filter_upwards [hd_ge1, hn_pos, hγ, hκ_bdd] with k hk_d hk_n hk_γ hk_κ
    have hd_pos : (0 : ℝ) < d k := Nat.cast_pos.mpr hk_d
    have hκ_nn : 0 ≤ (α k) ^ 2 * (d k : ℝ) + 1 := by positivity
    have hsq : ((α k) ^ 2 * (d k : ℝ) + 1) ^ 2 ≤ Kmax ^ 2 :=
      pow_le_pow_left₀ hκ_nn hk_κ 2
    obtain ⟨b1, b2, b3⟩ := tfa_approx_nonasymptotic_bounds hk_d hk_n hk_γ σ
    refine ⟨b1.trans (div_le_div_of_nonneg_right (by linarith) hd_pos.le),
      b2.trans (by linarith),
      b3.trans (div_le_div_of_nonneg_right (by linarith) hd_pos.le)⟩
  have h_sc_tendsto : Tendsto (fun k ↦ tfaOptScalar (n k) (d k) (α k) (γ k) σ /
      tfaApproxScalar (n k) (d k) (α k) σ) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k ↦ (5 * Kmax ^ 2 + 60 * Kmax + 188) / (d k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hd_top
    have hsub : Tendsto (fun k ↦ tfaOptScalar (n k) (d k) (α k) (γ k) σ /
        tfaApproxScalar (n k) (d k) (α k) σ - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [hev_bds] with k hk
      simpa [Real.norm_eq_abs] using hk.1
    simpa using hsub.add (tendsto_const_nhds (x := (1 : ℝ)))
  have h_mat_tendsto : Tendsto (fun k ↦ ‖W_opt k - W_approx k‖ / ‖W_approx k‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ (5 * Kmax ^ 2 + 60 * Kmax + 188) / (d k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hd_top
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hev_bds, hd_top.eventually_ge_atTop 1] with k hk hdk1
    have happrox_pos : 0 < tfaApproxScalar (n k) (d k) (α k) σ := by
      rw [tfaApproxScalar_def]
      have hκ : 0 < (α k) ^ 2 * (d k : ℝ) + 1 := by positivity
      positivity
    have h1_pos : (0 : ℝ) < ‖(1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)‖ := by
      have hk_d : 1 ≤ d k := by exact_mod_cast hdk1
      have hne : (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) ≠ 0 := by
        intro hzero
        have h00 := congrArg (fun M : Matrix (Fin (d k)) (Fin (d k)) ℝ ↦ M ⟨0, hk_d⟩ ⟨0, hk_d⟩)
          hzero
        simp at h00
      exact norm_pos_iff.mpr hne
    have hdiff : W_opt k - W_approx k =
        (tfaOptScalar (n k) (d k) (α k) (γ k) σ - tfaApproxScalar (n k) (d k) (α k) σ) •
          (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) := by
      dsimp [W_opt, W_approx]; rw [sub_smul]
    have hnorm_eq : ‖W_opt k - W_approx k‖ / ‖W_approx k‖ =
        |tfaOptScalar (n k) (d k) (α k) (γ k) σ / tfaApproxScalar (n k) (d k) (α k) σ - 1| := by
      rw [hdiff, norm_smul, show ‖W_approx k‖ =
            ‖tfaApproxScalar (n k) (d k) (α k) σ‖ * ‖(1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)‖
          from norm_smul _ _,
        mul_div_mul_right _ _ h1_pos.ne', Real.norm_eq_abs, Real.norm_eq_abs, ← abs_div,
        sub_div, div_self happrox_pos.ne']
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)), hnorm_eq]
    exact hk.1
  have hopt_all (k : ℕ) :
      IsMinOn (tfaScaledRisk (P k) (γ k) (X k) (x k) (β k) (ξ k) (ξ_query k)) Set.univ
        (W_opt k) ∧
      IsMinOn (pgdRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k)) Set.univ
        (W_opt k) ∧
      optAttRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) =
        optPgdRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) ∧
      optSsmRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) =
        optPgdRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) := by
    have hex := thm_feature_exact (h_tfa k) (γ k)
    exact ⟨hex.1, hex.2.1, hex.2.2.2.2.1.trans hex.2.2.2.1.symm,
      hex.2.2.2.2.2.trans hex.2.2.2.1.symm⟩
  have hopt_eq (k : ℕ) :
      optPgdRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) =
        tfaOptRisk (n k) (d k) (α k) (γ k) σ := (thm_feature_exact (h_tfa k) (γ k)).2.2.2.1
  have h_rk_bdd : ∃ C : ℝ, ∀ᶠ k in atTop,
      |optPgdRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) -
        tfaApproxRisk (n k) (d k) (α k) σ| ≤ C := by
    refine ⟨5 * Kmax ^ 2 + 60 * Kmax + 532, ?_⟩
    filter_upwards [hev_bds] with k hk
    simpa [hopt_eq k] using hk.2.1
  have h_rk_tendsto : Tendsto (fun k ↦
      (optPgdRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) -
        tfaApproxRisk (n k) (d k) (α k) σ) / (d k : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ (5 * Kmax ^ 2 + 60 * Kmax + 532) / (d k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hd_top
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hev_bds, hd_top.eventually_gt_atTop 0] with k hk hdk
    simpa [Real.norm_eq_abs, hopt_eq k, abs_div, abs_of_pos hdk] using hk.2.2
  exact ⟨hopt_all, h_sc_tendsto, h_mat_tendsto, h_rk_bdd, h_rk_tendsto⟩

/-- In the proportional scaling regime of Theorem 3 (`d k → ∞`, `1 ≤ n k`, `n k ≤ C * d k`,
`α = O(1 / √d)`, `γ² = 1 / (α² d + 1)`, `sec/main.tex:85`, `app/proof_feature.tex:46-50`),
the optimal risk ratio `optPgdRisk / tfaApproxRisk` converges to `1`. -/
theorem thm_feature_asymptotic_proportional {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {n d : ℕ → ℕ} {α γ : ℕ → ℝ} {σ : ℝ}
    {X : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (d k)) ℝ}
    {x β : ∀ k, Ω k → Fin (d k) → ℝ}
    {ξ : ∀ k, Ω k → Fin (n k) → ℝ}
    {ξ_query : ∀ k, Ω k → ℝ}
    (hd_top : Tendsto (fun k ↦ (d k : ℝ)) atTop atTop)
    (hn_pos : ∀ᶠ k in atTop, 1 ≤ n k)
    (hc_n : ∃ C : ℝ, ∀ᶠ k in atTop, (n k : ℝ) ≤ C * (d k : ℝ))
    (hα_bigO : Asymptotics.IsBigO atTop α (fun k ↦ 1 / Real.sqrt (d k : ℝ)))
    (hγ : ∀ᶠ k in atTop, (γ k) ^ 2 = 1 / ((α k) ^ 2 * (d k : ℝ) + 1))
    (h_tfa : ∀ k, IsTfaLinearData (P k) (α k) σ (X k) (x k) (β k) (ξ k) (ξ_query k)) :
    Tendsto (fun k ↦
      optPgdRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) /
        tfaApproxRisk (n k) (d k) (α k) σ) atTop (𝓝 1) := by
  have h_asy := thm_feature_asymptotic hd_top hn_pos hα_bigO hγ h_tfa
  obtain ⟨c_bound, hc_ev⟩ := Asymptotics.isBigO_iff.mp hα_bigO
  let M_α : ℝ := max c_bound 0
  let Kmax : ℝ := M_α ^ 2 + 1
  have hα_sq_d_bdd : ∀ᶠ k in atTop, (α k) ^ 2 * (d k : ℝ) ≤ M_α ^ 2 := by
    filter_upwards [hc_ev, hd_top.eventually_gt_atTop 0] with k hk hdk
    have hk_abs : |α k| ≤ M_α / Real.sqrt (d k : ℝ) := by
      have hsq_pos : 0 < Real.sqrt (d k : ℝ) := Real.sqrt_pos.mpr hdk
      have hnorm : |α k| ≤ c_bound * (1 / Real.sqrt (d k : ℝ)) := by
        simpa [Real.norm_eq_abs, abs_of_pos hsq_pos] using hk
      calc |α k| ≤ c_bound * (1 / Real.sqrt (d k : ℝ)) := hnorm
        _ ≤ M_α * (1 / Real.sqrt (d k : ℝ)) := by gcongr; exact le_max_left _ _
        _ = M_α / Real.sqrt (d k : ℝ) := by ring
    have hsq : (α k) ^ 2 ≤ M_α ^ 2 / (d k : ℝ) := by
      calc (α k) ^ 2 = |α k| ^ 2 := (sq_abs _).symm
        _ ≤ (M_α / Real.sqrt (d k : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hk_abs 2
        _ = M_α ^ 2 / (Real.sqrt (d k : ℝ)) ^ 2 := div_pow _ _ _
        _ = M_α ^ 2 / (d k : ℝ) := by rw [Real.sq_sqrt hdk.le]
    calc (α k) ^ 2 * (d k : ℝ) ≤ (M_α ^ 2 / (d k : ℝ)) * (d k : ℝ) := by gcongr
      _ = M_α ^ 2 := div_mul_cancel₀ _ hdk.ne'
  obtain ⟨C0, hC0⟩ := hc_n
  let C_hi : ℝ := max C0 1
  have hC_pos : 0 < C_hi := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_pos : 0 < Kmax := by dsimp [Kmax]; positivity
  let δ : ℝ := 1 / (Kmax ^ 2 * C_hi + 2)
  have hδ_pos : 0 < δ := by positivity
  have h_approx_lb : ∀ᶠ k in atTop, δ * (d k : ℝ) ≤ tfaApproxRisk (n k) (d k) (α k) σ := by
    filter_upwards [hα_sq_d_bdd, hC0, hd_top.eventually_ge_atTop (max 1 (σ ^ 2))]
      with k hκ hnk hd_ge
    have hdk : 1 ≤ (d k : ℝ) := (le_max_left _ _).trans hd_ge
    have hσ_le_d : σ ^ 2 ≤ (d k : ℝ) := (le_max_right _ _).trans hd_ge
    have hn_le : (n k : ℝ) ≤ C_hi * (d k : ℝ) := hnk.trans (by gcongr; exact le_max_left _ _)
    let κ := (α k) ^ 2 * (d k : ℝ) + 1
    have hκ_le : κ ≤ Kmax := by dsimp [κ, Kmax]; linarith
    have hκ_ge1 : 1 ≤ κ := by
      dsimp [κ]; linarith [mul_nonneg (sq_nonneg (α k)) (by linarith : 0 ≤ (d k : ℝ))]
    have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ_ge1
    have hκ2_le : κ ^ 2 ≤ Kmax ^ 2 := pow_le_pow_left₀ hκ_pos.le hκ_le 2
    have hden_pos : 0 < κ ^ 2 * (n k : ℝ) + (d k : ℝ) + σ ^ 2 := by positivity
    have hden_div_pos : 0 < κ * (n k : ℝ) + ((d k : ℝ) + σ ^ 2) / κ := by positivity
    have happrox_eq : tfaApproxRisk (n k) (d k) (α k) σ =
        (d k : ℝ) * ((d k : ℝ) + σ ^ 2) / (κ ^ 2 * (n k : ℝ) + (d k : ℝ) + σ ^ 2) + σ ^ 2 := by
      rw [tfaApproxRisk_def]
      change (d k : ℝ) + σ ^ 2 -
          κ * (n k : ℝ) * (d k : ℝ) / (κ * (n k : ℝ) + ((d k : ℝ) + σ ^ 2) / κ) = _
      field_simp [hκ_pos.ne', hden_div_pos.ne', hden_pos.ne']
      ring
    have hden_ub :
        κ ^ 2 * (n k : ℝ) + (d k : ℝ) + σ ^ 2 ≤ (Kmax ^ 2 * C_hi + 2) * (d k : ℝ) := by
      have h1 : κ ^ 2 * (n k : ℝ) ≤ Kmax ^ 2 * (C_hi * (d k : ℝ)) :=
        mul_le_mul hκ2_le hn_le (Nat.cast_nonneg _) (sq_nonneg Kmax)
      linarith
    have hnum_lb : (d k : ℝ) ^ 2 ≤ (d k : ℝ) * ((d k : ℝ) + σ ^ 2) := by
      nlinarith [sq_nonneg σ]
    rw [happrox_eq]
    calc δ * (d k : ℝ) = (d k : ℝ) ^ 2 / ((Kmax ^ 2 * C_hi + 2) * (d k : ℝ)) := by
          dsimp [δ]; field_simp [(by linarith : (d k : ℝ) ≠ 0)]
      _ ≤ (d k : ℝ) * ((d k : ℝ) + σ ^ 2) / (κ ^ 2 * (n k : ℝ) + (d k : ℝ) + σ ^ 2) := by
          gcongr
      _ ≤ (d k : ℝ) * ((d k : ℝ) + σ ^ 2) / (κ ^ 2 * (n k : ℝ) + (d k : ℝ) + σ ^ 2) + σ ^ 2 :=
          le_add_of_nonneg_right (sq_nonneg σ)
  have hsub : Tendsto (fun k ↦
      optPgdRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) /
        tfaApproxRisk (n k) (d k) (α k) σ - 1) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ (1 / δ) *
        |(optPgdRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) -
          tfaApproxRisk (n k) (d k) (α k) σ) / (d k : ℝ)|) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 1 / δ)).mul h_asy.2.2.2.2.abs
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [h_approx_lb, hd_top.eventually_gt_atTop 0] with k hk_lb hdk
    have hk_pos : 0 < tfaApproxRisk (n k) (d k) (α k) σ :=
      lt_of_lt_of_le (mul_pos hδ_pos hdk) hk_lb
    rw [Real.norm_eq_abs, div_sub_one hk_pos.ne', abs_div, abs_of_pos hk_pos]
    calc |optPgdRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) -
            tfaApproxRisk (n k) (d k) (α k) σ| / tfaApproxRisk (n k) (d k) (α k) σ
        ≤ |optPgdRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) -
            tfaApproxRisk (n k) (d k) (α k) σ| / (δ * (d k : ℝ)) := by gcongr
      _ = (1 / δ) * |(optPgdRisk (P k) (X k) (x k) (fun ω ↦ γ k • β k ω) (ξ k) (ξ_query k) -
            tfaApproxRisk (n k) (d k) (α k) σ) / (d k : ℝ)| := by
          rw [abs_div, abs_of_pos hdk]; ring
  simpa [sub_add_cancel] using hsub.add (tendsto_const_nhds (x := (1 : ℝ)))

/-! ### 2. Non-degenerate `d = 2, n = 2` intended-domain witness -/

/-- Two-dimensional task-feature alignment witness (`d = 2, n = 2`, `α = 1/2`, `γ² = 2/3`,
`σ = 1/2`) jointly satisfying `IsTfaLinearData`, `HasZeroOddDataMoments`,
`HasIndependentZeroOddNoise`, demonstration exchangeability, strong convexity, unique optimal
weight matrix `tfaOptScalar • 1`, and `optPgdRisk = optAttRisk = optSsmRisk`. -/
theorem tfa_witness_dim2 :
    let α : ℝ := 1 / 2
    let γ : ℝ := Real.sqrt (2 / 3)
    let σ : ℝ := 1 / 2
    let P := tfaCanonicalMeasure 2 2 σ
    let X : _ → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ (tfaSignalMap (n := 2) (d := 2) α ω.1).1
    let x : _ → Fin 2 → ℝ := fun ω ↦ (tfaSignalMap (n := 2) (d := 2) α ω.1).2.1
    let β : _ → Fin 2 → ℝ := fun ω ↦ (tfaSignalMap (n := 2) (d := 2) α ω.1).2.2
    let ξ : _ → Fin 2 → ℝ := fun ω i ↦ ω.2 i.castSucc
    let ξ_query : _ → ℝ := fun ω ↦ ω.2 (Fin.last 2)
    let W_opt := tfaOptScalar 2 2 α γ σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    γ ^ 2 = 1 / (α ^ 2 * (2 : ℝ) + 1) ∧
    IsTfaLinearData P α σ X x β ξ ξ_query ∧
    HasZeroOddDataMoments P X x (fun ω ↦ γ • β ω) ∧
    HasIndependentZeroOddNoise P X x (fun ω ↦ γ • β ω) ξ ξ_query ∧
    HasExchangeableDemos P X x (fun ω ↦ γ • β ω) ξ ξ_query ∧
    (∃ m > 0, StrongConvexOn (Set.univ : Set (Matrix (Fin 2) (Fin 2) ℝ)) m
      (pgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query)) ∧
    IsMinOn (tfaScaledRisk P γ X x β ξ ξ_query) Set.univ W_opt ∧
    (∀ W, IsMinOn (tfaScaledRisk P γ X x β ξ ξ_query) Set.univ W → W = W_opt) ∧
    optPgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query = tfaOptRisk 2 2 α γ σ ∧
    optAttRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query = tfaOptRisk 2 2 α γ σ ∧
    optSsmRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query = tfaOptRisk 2 2 α γ σ := by
  dsimp only
  have hγ_sq : (Real.sqrt (2 / 3) : ℝ) ^ 2 = 1 / ((1 / 2 : ℝ) ^ 2 * (2 : ℝ) + 1) := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hγ_ne : (Real.sqrt (2 / 3) : ℝ) ≠ 0 := by positivity
  have h_tfa := isTfaLinearData_canonical 2 2 (1 / 2) (1 / 2)
  have h_sc := pgdRisk_strongConvexOn_tfa (by decide : 0 < 2) hγ_ne h_tfa
  have h_ex := thm_feature_exact h_tfa (Real.sqrt (2 / 3))
  have h_un := thm_feature_exact_unique (by decide : 0 < 2) hγ_ne h_tfa
  exact ⟨hγ_sq, h_tfa, hasZeroOddDataMoments_tfa h_tfa _,
    hasIndependentZeroOddNoise_tfa h_tfa _, hasExchangeableDemos_tfa h_tfa _,
    ⟨_, h_sc.1, h_sc.2⟩, h_ex.1, h_un.1, h_ex.2.2.2.1, h_ex.2.2.2.2.1, h_ex.2.2.2.2.2⟩

end TfaAsymptoticTheorems

end Papers.arxiv_2407_10005
