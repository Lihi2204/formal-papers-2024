module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Alfaya, L. A. Calvo, A. Martínez de
   Guinea, J. Rodrigo, A. Srinivasan, "A classification of Markoff-Fibonacci m-triples",
   arXiv:2405.08509, https://arxiv.org/abs/2405.08509. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08509.FibonacciBounds
public import Papers.arxiv_2405_08509.Positivity
public import Papers.arxiv_2405_08509.KaramataBounds
public import Papers.arxiv_2405_08509.IndexGap

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Equal-Maximum Uniqueness, Small-Index Verification, and Main Classification

Formalizes the equal-maximum-index uniqueness lemma, the finite
verification for `c < 20`, the uniqueness classification of
minimal Markoff--Fibonacci $m$-triples, and the main classification
theorem of D. Alfaya, L. A. Calvo, A. Martínez de Guinea, J. Rodrigo, and
A. Srinivasan, *A classification of Markoff-Fibonacci $m$-triples* (`arXiv:2405.08509`):

- Index-sum equality `add_eq_add_of_c_eq_c'` (`a + b = a' + b'`) and full equal-maximum uniqueness
  `eq_of_c_eq_c'` via Vajda's identity and `fib_add_le_three_mul`.
- Exhaustive kernel-decidable verification `computationalCheck_under_twenty` for all ordered
  Markoff--Fibonacci index triples with `c' ≤ c < 20`.
- Minimal classification: `minimal_markoffFibIndices_unique_except_21`,
  `minimal_markoffFibIndices_21_iff`, `minimal_markoffFibTriple_unique_except_21`, and
  `minimal_markoffFibTriple_21_iff`.
- Complete classification: `markoffFibTriple_two_iff`,
  `markoffFibTriple_21_iff`, `markoffFibTriple_unique_and_minimal_of_ne`,
  `infinite_unique_minimal_markoffFib_m`, and `classification_markoffFib_triples`.

## Main declarations

- `add_eq_add_of_c_eq_c'`, `eq_of_c_eq_c'`.
- `computationalCheck_under_twenty`.
- `minimal_markoffFibIndices_unique_except_21`, `minimal_markoffFibIndices_21_iff`,
  `minimal_markoffFibTriple_unique_except_21`, `minimal_markoffFibTriple_21_iff`.
- `markoffFibTriple_two_iff`, `markoffFibTriple_21_iff`,
  `markoffFibTriple_unique_and_minimal_of_ne`, `infinite_unique_minimal_markoffFib_m`,
  `classification_markoffFib_triples`.

## Source correspondence

- `main.tex` (`arXiv:2405.08509`):
  - Lemma `\label{lemma:computationalCheck}`: `computationalCheck_under_twenty`.
  - Lemma `\label{lemma:a+b=a'+b'}`: `add_eq_add_of_c_eq_c'`.
  - Proposition `\label{prop:minimal}`: `eq_of_c_eq_c'`,
    `minimal_markoffFibIndices_unique_except_21`, `minimal_markoffFibIndices_21_iff`,
    `minimal_markoffFibTriple_unique_except_21`, `minimal_markoffFibTriple_21_iff`.
  - Theorem `\label{thm:intro}`: `markoffFibTriple_two_iff`, `markoffFibTriple_21_iff`,
    `markoffFibTriple_unique_and_minimal_of_ne`, `infinite_unique_minimal_markoffFib_m`,
    `classification_markoffFib_triples`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_08509

local notation "φ" => Real.goldenRatio
local notation "ψ" => Real.goldenConj

/-! ### Sum of smaller indices when `c = c'` -/

private lemma goldenRatio_one_lt : (1 : ℝ) < φ := by
  linarith [goldenRatio_gt]

private lemma goldenRatio_pos : (0 : ℝ) < φ := by
  linarith [goldenRatio_gt]

private lemma zpow_le_zpow_goldenRatio {i j : ℤ} (hij : i ≤ j) : φ ^ i ≤ φ ^ j :=
  zpow_le_zpow_right₀ goldenRatio_one_lt.le hij

private lemma goldenConj_pow_eq (n : ℕ) :
    ψ ^ n = (-1 : ℝ) ^ n * φ ^ (-(n : ℤ)) := by
  have hψ : ψ = (-1 : ℝ) * φ⁻¹ := by
    have hmul : φ * ψ = -1 := Real.goldenRatio_mul_goldenConj
    have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
    calc
      ψ = (φ * ψ) * φ⁻¹ := by rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = (-1 : ℝ) * φ⁻¹ := by rw [hmul]
  rw [hψ, mul_pow, inv_pow, zpow_neg, zpow_natCast]

private lemma sqrt_five_mul_fib_bounds (n : ℕ) :
    φ ^ (n : ℤ) - φ ^ (-(n : ℤ)) ≤ √5 * (Nat.fib n : ℝ) ∧
      √5 * (Nat.fib n : ℝ) ≤ φ ^ (n : ℤ) + φ ^ (-(n : ℤ)) := by
  rw [binet_fib, mul_div_cancel₀ _ (by positivity : (√5 : ℝ) ≠ 0),
    goldenConj_pow_eq n, zpow_natCast]
  have hpos : 0 < φ ^ (-(n : ℤ)) := zpow_pos goldenRatio_pos _
  rcases Nat.even_or_odd n with hev | hodd
  · rw [hev.neg_one_pow]
    constructor <;> linarith
  · rw [hodd.neg_one_pow]
    constructor <;> linarith

private lemma fib_lhs_pos_of_lt {a b a' b' : ℕ} (ha : 2 ≤ a) (haa' : a < a')
    (ha'b' : a' ≤ b') (hb'b : b' < b) :
    (0 : ℤ) < (Nat.fib a : ℤ) ^ 2 + (Nat.fib b : ℤ) ^ 2 -
      (Nat.fib a' : ℤ) ^ 2 - (Nat.fib b' : ℤ) ^ 2 := by
  have hb4 : 4 ≤ b := by omega
  have h2sq : 2 * Nat.fib (b - 1) ^ 2 < Nat.fib b ^ 2 := by
    have h := two_mul_fib_sq_lt_fib_succ_sq (show 2 ≤ b - 1 by omega)
    have hb1 : b - 1 + 1 = b := by omega
    rwa [hb1] at h
  have hfa' : Nat.fib a' ≤ Nat.fib (b - 1) := Nat.fib_mono (by omega)
  have hfb' : Nat.fib b' ≤ Nat.fib (b - 1) := Nat.fib_mono (by omega)
  have hfa_pos : 0 < Nat.fib a := Nat.fib_pos.mpr (by omega)
  have hsq_a' : Nat.fib a' ^ 2 ≤ Nat.fib (b - 1) ^ 2 := Nat.pow_le_pow_left hfa' 2
  have hsq_b' : Nat.fib b' ^ 2 ≤ Nat.fib (b - 1) ^ 2 := Nat.pow_le_pow_left hfb' 2
  have hsq_a : 1 ≤ Nat.fib a ^ 2 := Nat.one_le_pow 2 _ hfa_pos
  have hnat : Nat.fib a' ^ 2 + Nat.fib b' ^ 2 < Nat.fib a ^ 2 + Nat.fib b ^ 2 := by omega
  zify at hnat
  linarith

private lemma fib_prod_gt_of_add_lt {a b a' b' : ℕ} (ha : 2 ≤ a) (haa' : a < a')
    (ha'b' : a' ≤ b') (hb'b : b' < b) (hsum : a + b < a' + b') :
    Nat.fib a * Nat.fib b < Nat.fib a' * Nat.fib b' := by
  have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have ha'3 : 3 ≤ a' := by omega
  have hb'3 : 3 ≤ b' := by omega
  have hb4 : 4 ≤ b := by omega
  have hlo_a' := (sqrt_five_mul_fib_bounds a').1
  have hlo_b' := (sqrt_five_mul_fib_bounds b').1
  have hhi_a := (sqrt_five_mul_fib_bounds a).2
  have hhi_b := (sqrt_five_mul_fib_bounds b).2
  have hpos_a' : 0 ≤ φ ^ (a' : ℤ) - φ ^ (-(a' : ℤ)) :=
    sub_nonneg.mpr (zpow_le_zpow_goldenRatio (by omega))
  have hpos_b' : 0 ≤ φ ^ (b' : ℤ) - φ ^ (-(b' : ℤ)) :=
    sub_nonneg.mpr (zpow_le_zpow_goldenRatio (by omega))
  have hpos_fa : 0 ≤ √5 * (Nat.fib a : ℝ) := by positivity
  have hprod_lo :
      (φ ^ (a' : ℤ) - φ ^ (-(a' : ℤ))) * (φ ^ (b' : ℤ) - φ ^ (-(b' : ℤ))) ≤
        5 * ((Nat.fib a' : ℝ) * (Nat.fib b' : ℝ)) := by
    have hmul := mul_le_mul hlo_a' hlo_b' hpos_b' (hpos_a'.trans hlo_a')
    have h5 : (√5 : ℝ) * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    calc
      (φ ^ (a' : ℤ) - φ ^ (-(a' : ℤ))) * (φ ^ (b' : ℤ) - φ ^ (-(b' : ℤ)))
          ≤ √5 * (Nat.fib a' : ℝ) * (√5 * (Nat.fib b' : ℝ)) := hmul
      _ = (√5 * √5) * ((Nat.fib a' : ℝ) * (Nat.fib b' : ℝ)) := by ring
      _ = 5 * ((Nat.fib a' : ℝ) * (Nat.fib b' : ℝ)) := by rw [h5]
  have hprod_hi :
      5 * ((Nat.fib a : ℝ) * (Nat.fib b : ℝ)) ≤
        (φ ^ (a : ℤ) + φ ^ (-(a : ℤ))) * (φ ^ (b : ℤ) + φ ^ (-(b : ℤ))) := by
    have hmul := mul_le_mul hhi_a hhi_b (by positivity) (hpos_fa.trans hhi_a)
    have h5 : (√5 : ℝ) * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    calc
      5 * ((Nat.fib a : ℝ) * (Nat.fib b : ℝ))
          = (√5 * √5) * ((Nat.fib a : ℝ) * (Nat.fib b : ℝ)) := by rw [h5]
      _ = √5 * (Nat.fib a : ℝ) * (√5 * (Nat.fib b : ℝ)) := by ring
      _ ≤ (φ ^ (a : ℤ) + φ ^ (-(a : ℤ))) * (φ ^ (b : ℤ) + φ ^ (-(b : ℤ))) := hmul
  have hexp_lo :
      (φ ^ (a' : ℤ) - φ ^ (-(a' : ℤ))) * (φ ^ (b' : ℤ) - φ ^ (-(b' : ℤ))) =
        φ ^ ((a' : ℤ) + (b' : ℤ)) *
          (1 - φ ^ (-2 * (a' : ℤ)) - φ ^ (-2 * (b' : ℤ)) +
            φ ^ (-2 * (a' : ℤ) - 2 * (b' : ℤ))) := by
    have e1 : ((a' : ℤ) + (b' : ℤ)) + 0 = (a' : ℤ) + (b' : ℤ) := by ring
    have e2 : ((a' : ℤ) + (b' : ℤ)) + (-2 * (a' : ℤ)) = -(a' : ℤ) + (b' : ℤ) := by ring
    have e3 : ((a' : ℤ) + (b' : ℤ)) + (-2 * (b' : ℤ)) = (a' : ℤ) + -(b' : ℤ) := by ring
    have e4 : ((a' : ℤ) + (b' : ℤ)) + (-2 * (a' : ℤ) - 2 * (b' : ℤ)) =
        -(a' : ℤ) + -(b' : ℤ) := by ring
    calc
      (φ ^ (a' : ℤ) - φ ^ (-(a' : ℤ))) * (φ ^ (b' : ℤ) - φ ^ (-(b' : ℤ)))
          = φ ^ (a' : ℤ) * φ ^ (b' : ℤ) - φ ^ (-(a' : ℤ)) * φ ^ (b' : ℤ) -
              φ ^ (a' : ℤ) * φ ^ (-(b' : ℤ)) + φ ^ (-(a' : ℤ)) * φ ^ (-(b' : ℤ)) := by ring
      _ = φ ^ ((a' : ℤ) + (b' : ℤ)) - φ ^ (-(a' : ℤ) + (b' : ℤ)) -
            φ ^ ((a' : ℤ) + -(b' : ℤ)) + φ ^ (-(a' : ℤ) + -(b' : ℤ)) := by
          simp only [← zpow_add₀ hne]
      _ = _ := by
          rw [mul_add, mul_sub, mul_sub, mul_one, ← zpow_add₀ hne, ← zpow_add₀ hne,
            ← zpow_add₀ hne, e2, e3, e4]
  have hexp_hi :
      (φ ^ (a : ℤ) + φ ^ (-(a : ℤ))) * (φ ^ (b : ℤ) + φ ^ (-(b : ℤ))) =
        φ ^ ((a : ℤ) + (b : ℤ)) *
          (1 + φ ^ (-2 * (a : ℤ)) + φ ^ (-2 * (b : ℤ)) +
            φ ^ (-2 * (a : ℤ) - 2 * (b : ℤ))) := by
    have e2 : ((a : ℤ) + (b : ℤ)) + (-2 * (a : ℤ)) = -(a : ℤ) + (b : ℤ) := by ring
    have e3 : ((a : ℤ) + (b : ℤ)) + (-2 * (b : ℤ)) = (a : ℤ) + -(b : ℤ) := by ring
    have e4 : ((a : ℤ) + (b : ℤ)) + (-2 * (a : ℤ) - 2 * (b : ℤ)) =
        -(a : ℤ) + -(b : ℤ) := by ring
    calc
      (φ ^ (a : ℤ) + φ ^ (-(a : ℤ))) * (φ ^ (b : ℤ) + φ ^ (-(b : ℤ)))
          = φ ^ (a : ℤ) * φ ^ (b : ℤ) + φ ^ (-(a : ℤ)) * φ ^ (b : ℤ) +
              φ ^ (a : ℤ) * φ ^ (-(b : ℤ)) + φ ^ (-(a : ℤ)) * φ ^ (-(b : ℤ)) := by ring
      _ = φ ^ ((a : ℤ) + (b : ℤ)) + φ ^ (-(a : ℤ) + (b : ℤ)) +
            φ ^ ((a : ℤ) + -(b : ℤ)) + φ ^ (-(a : ℤ) + -(b : ℤ)) := by
          simp only [← zpow_add₀ hne]
      _ = _ := by
          rw [mul_add, mul_add, mul_add, mul_one, ← zpow_add₀ hne, ← zpow_add₀ hne,
            ← zpow_add₀ hne, e2, e3, e4]
  have hfac_lo : φ ^ (1 : ℤ) * (1 - 2 * φ ^ (-6 : ℤ)) <
      φ ^ ((a' : ℤ) + (b' : ℤ) - ((a : ℤ) + (b : ℤ))) *
        (1 - φ ^ (-2 * (a' : ℤ)) - φ ^ (-2 * (b' : ℤ)) +
          φ ^ (-2 * (a' : ℤ) - 2 * (b' : ℤ))) := by
    have h1 : φ ^ (-2 * (a' : ℤ)) ≤ φ ^ (-6 : ℤ) := zpow_le_zpow_goldenRatio (by omega)
    have h2 : φ ^ (-2 * (b' : ℤ)) ≤ φ ^ (-6 : ℤ) := zpow_le_zpow_goldenRatio (by omega)
    have h3 : 0 < φ ^ (-2 * (a' : ℤ) - 2 * (b' : ℤ)) := zpow_pos goldenRatio_pos _
    have h4 : φ ^ (1 : ℤ) ≤ φ ^ ((a' : ℤ) + (b' : ℤ) - ((a : ℤ) + (b : ℤ))) :=
      zpow_le_zpow_goldenRatio (by omega)
    have hpos_const : 0 < 1 - 2 * φ ^ (-6 : ℤ) := by
      rw [goldenRatio_zpow (-6)]
      norm_num [Int.fib, Int.even_iff]
      linarith [goldenRatio_gt, goldenRatio_lt]
    have hpos_φ1 : 0 < φ ^ (1 : ℤ) := zpow_pos goldenRatio_pos _
    nlinarith
  have hfac_hi :
      1 + φ ^ (-2 * (a : ℤ)) + φ ^ (-2 * (b : ℤ)) + φ ^ (-2 * (a : ℤ) - 2 * (b : ℤ)) ≤
        1 + φ ^ (-4 : ℤ) + φ ^ (-8 : ℤ) + φ ^ (-12 : ℤ) := by
    have h1 : φ ^ (-2 * (a : ℤ)) ≤ φ ^ (-4 : ℤ) := zpow_le_zpow_goldenRatio (by omega)
    have h2 : φ ^ (-2 * (b : ℤ)) ≤ φ ^ (-8 : ℤ) := zpow_le_zpow_goldenRatio (by omega)
    have h3 : φ ^ (-2 * (a : ℤ) - 2 * (b : ℤ)) ≤ φ ^ (-12 : ℤ) :=
      zpow_le_zpow_goldenRatio (by omega)
    linarith
  have hnum_cmp :
      1 + φ ^ (-4 : ℤ) + φ ^ (-8 : ℤ) + φ ^ (-12 : ℤ) <
        φ ^ (1 : ℤ) * (1 - 2 * φ ^ (-6 : ℤ)) := by
    have hp : φ ^ (1 : ℤ) * φ ^ (-6 : ℤ) = φ ^ (-5 : ℤ) := by
      rw [← zpow_add₀ hne]; norm_num
    have hexp : φ ^ (1 : ℤ) * (1 - 2 * φ ^ (-6 : ℤ)) = φ ^ (1 : ℤ) - 2 * φ ^ (-5 : ℤ) := by
      calc
        φ ^ (1 : ℤ) * (1 - 2 * φ ^ (-6 : ℤ)) = φ ^ (1 : ℤ) - 2 * (φ ^ (1 : ℤ) * φ ^ (-6 : ℤ)) := by
          ring
        _ = φ ^ (1 : ℤ) - 2 * φ ^ (-5 : ℤ) := by rw [hp]
    rw [hexp, goldenRatio_zpow 1, goldenRatio_zpow (-4), goldenRatio_zpow (-5),
      goldenRatio_zpow (-8), goldenRatio_zpow (-12)]
    norm_num [Int.fib, Int.even_iff]
    linarith [goldenRatio_gt, goldenRatio_lt]
  have hpos_s : 0 < φ ^ ((a : ℤ) + (b : ℤ)) := zpow_pos goldenRatio_pos _
  have hpow_split :
      φ ^ ((a' : ℤ) + (b' : ℤ)) =
        φ ^ ((a : ℤ) + (b : ℤ)) * φ ^ ((a' : ℤ) + (b' : ℤ) - ((a : ℤ) + (b : ℤ))) := by
    rw [← zpow_add₀ hne]
    ring_nf
  have hstrict :
      5 * ((Nat.fib a : ℝ) * (Nat.fib b : ℝ)) < 5 * ((Nat.fib a' : ℝ) * (Nat.fib b' : ℝ)) := by
    rw [hexp_hi] at hprod_hi
    rw [hexp_lo, hpow_split, mul_assoc] at hprod_lo
    have hmid :
        φ ^ ((a : ℤ) + (b : ℤ)) *
            (1 + φ ^ (-2 * (a : ℤ)) + φ ^ (-2 * (b : ℤ)) +
              φ ^ (-2 * (a : ℤ) - 2 * (b : ℤ))) <
          φ ^ ((a : ℤ) + (b : ℤ)) *
            (φ ^ ((a' : ℤ) + (b' : ℤ) - ((a : ℤ) + (b : ℤ))) *
              (1 - φ ^ (-2 * (a' : ℤ)) - φ ^ (-2 * (b' : ℤ)) +
                φ ^ (-2 * (a' : ℤ) - 2 * (b' : ℤ)))) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt hfac_hi (lt_trans hnum_cmp hfac_lo)) hpos_s
    linarith
  have hreal : (Nat.fib a : ℝ) * (Nat.fib b : ℝ) < (Nat.fib a' : ℝ) * (Nat.fib b' : ℝ) := by
    linarith
  exact_mod_cast hreal

private lemma nine_mul_fib_prod_lt_of_add_gt {a b a' b' : ℕ} (ha : 2 ≤ a) (haa' : a < a')
    (ha'b' : a' ≤ b') (hsum : a' + b' < a + b) :
    9 * (Nat.fib a' * Nat.fib b') < 8 * (Nat.fib a * Nat.fib b) := by
  have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have ha'3 : 3 ≤ a' := by omega
  have hb'3 : 3 ≤ b' := by omega
  have hb4 : 4 ≤ b := by omega
  have hhi_a' := (sqrt_five_mul_fib_bounds a').2
  have hhi_b' := (sqrt_five_mul_fib_bounds b').2
  have hlo_a := (sqrt_five_mul_fib_bounds a).1
  have hlo_b := (sqrt_five_mul_fib_bounds b).1
  have hpos_a : 0 ≤ φ ^ (a : ℤ) - φ ^ (-(a : ℤ)) :=
    sub_nonneg.mpr (zpow_le_zpow_goldenRatio (by omega))
  have hpos_b : 0 ≤ φ ^ (b : ℤ) - φ ^ (-(b : ℤ)) :=
    sub_nonneg.mpr (zpow_le_zpow_goldenRatio (by omega))
  have hpos_fa' : 0 ≤ √5 * (Nat.fib a' : ℝ) := by positivity
  have hprod_hi :
      5 * ((Nat.fib a' : ℝ) * (Nat.fib b' : ℝ)) ≤
        (φ ^ (a' : ℤ) + φ ^ (-(a' : ℤ))) * (φ ^ (b' : ℤ) + φ ^ (-(b' : ℤ))) := by
    have hmul := mul_le_mul hhi_a' hhi_b' (by positivity) (hpos_fa'.trans hhi_a')
    have h5 : (√5 : ℝ) * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    calc
      5 * ((Nat.fib a' : ℝ) * (Nat.fib b' : ℝ))
          = (√5 * √5) * ((Nat.fib a' : ℝ) * (Nat.fib b' : ℝ)) := by rw [h5]
      _ = √5 * (Nat.fib a' : ℝ) * (√5 * (Nat.fib b' : ℝ)) := by ring
      _ ≤ (φ ^ (a' : ℤ) + φ ^ (-(a' : ℤ))) * (φ ^ (b' : ℤ) + φ ^ (-(b' : ℤ))) := hmul
  have hprod_lo :
      (φ ^ (a : ℤ) - φ ^ (-(a : ℤ))) * (φ ^ (b : ℤ) - φ ^ (-(b : ℤ))) ≤
        5 * ((Nat.fib a : ℝ) * (Nat.fib b : ℝ)) := by
    have hmul := mul_le_mul hlo_a hlo_b hpos_b (hpos_a.trans hlo_a)
    have h5 : (√5 : ℝ) * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    calc
      (φ ^ (a : ℤ) - φ ^ (-(a : ℤ))) * (φ ^ (b : ℤ) - φ ^ (-(b : ℤ)))
          ≤ √5 * (Nat.fib a : ℝ) * (√5 * (Nat.fib b : ℝ)) := hmul
      _ = (√5 * √5) * ((Nat.fib a : ℝ) * (Nat.fib b : ℝ)) := by ring
      _ = 5 * ((Nat.fib a : ℝ) * (Nat.fib b : ℝ)) := by rw [h5]
  have hexp_hi :
      (φ ^ (a' : ℤ) + φ ^ (-(a' : ℤ))) * (φ ^ (b' : ℤ) + φ ^ (-(b' : ℤ))) =
        φ ^ ((a' : ℤ) + (b' : ℤ)) *
          (1 + φ ^ (-2 * (a' : ℤ)) + φ ^ (-2 * (b' : ℤ)) +
            φ ^ (-2 * (a' : ℤ) - 2 * (b' : ℤ))) := by
    have e2 : ((a' : ℤ) + (b' : ℤ)) + (-2 * (a' : ℤ)) = -(a' : ℤ) + (b' : ℤ) := by ring
    have e3 : ((a' : ℤ) + (b' : ℤ)) + (-2 * (b' : ℤ)) = (a' : ℤ) + -(b' : ℤ) := by ring
    have e4 : ((a' : ℤ) + (b' : ℤ)) + (-2 * (a' : ℤ) - 2 * (b' : ℤ)) =
        -(a' : ℤ) + -(b' : ℤ) := by ring
    calc
      (φ ^ (a' : ℤ) + φ ^ (-(a' : ℤ))) * (φ ^ (b' : ℤ) + φ ^ (-(b' : ℤ)))
          = φ ^ (a' : ℤ) * φ ^ (b' : ℤ) + φ ^ (-(a' : ℤ)) * φ ^ (b' : ℤ) +
              φ ^ (a' : ℤ) * φ ^ (-(b' : ℤ)) + φ ^ (-(a' : ℤ)) * φ ^ (-(b' : ℤ)) := by ring
      _ = φ ^ ((a' : ℤ) + (b' : ℤ)) + φ ^ (-(a' : ℤ) + (b' : ℤ)) +
            φ ^ ((a' : ℤ) + -(b' : ℤ)) + φ ^ (-(a' : ℤ) + -(b' : ℤ)) := by
          simp only [← zpow_add₀ hne]
      _ = _ := by
          rw [mul_add, mul_add, mul_add, mul_one, ← zpow_add₀ hne, ← zpow_add₀ hne,
            ← zpow_add₀ hne, e2, e3, e4]
  have hexp_lo :
      (φ ^ (a : ℤ) - φ ^ (-(a : ℤ))) * (φ ^ (b : ℤ) - φ ^ (-(b : ℤ))) =
        φ ^ ((a : ℤ) + (b : ℤ)) *
          (1 - φ ^ (-2 * (a : ℤ)) - φ ^ (-2 * (b : ℤ)) +
            φ ^ (-2 * (a : ℤ) - 2 * (b : ℤ))) := by
    have e2 : ((a : ℤ) + (b : ℤ)) + (-2 * (a : ℤ)) = -(a : ℤ) + (b : ℤ) := by ring
    have e3 : ((a : ℤ) + (b : ℤ)) + (-2 * (b : ℤ)) = (a : ℤ) + -(b : ℤ) := by ring
    have e4 : ((a : ℤ) + (b : ℤ)) + (-2 * (a : ℤ) - 2 * (b : ℤ)) =
        -(a : ℤ) + -(b : ℤ) := by ring
    calc
      (φ ^ (a : ℤ) - φ ^ (-(a : ℤ))) * (φ ^ (b : ℤ) - φ ^ (-(b : ℤ)))
          = φ ^ (a : ℤ) * φ ^ (b : ℤ) - φ ^ (-(a : ℤ)) * φ ^ (b : ℤ) -
              φ ^ (a : ℤ) * φ ^ (-(b : ℤ)) + φ ^ (-(a : ℤ)) * φ ^ (-(b : ℤ)) := by ring
      _ = φ ^ ((a : ℤ) + (b : ℤ)) - φ ^ (-(a : ℤ) + (b : ℤ)) -
            φ ^ ((a : ℤ) + -(b : ℤ)) + φ ^ (-(a : ℤ) + -(b : ℤ)) := by
          simp only [← zpow_add₀ hne]
      _ = _ := by
          rw [mul_add, mul_sub, mul_sub, mul_one, ← zpow_add₀ hne, ← zpow_add₀ hne,
            ← zpow_add₀ hne, e2, e3, e4]
  have hfac_hi :
      φ ^ ((a' : ℤ) + (b' : ℤ) - ((a : ℤ) + (b : ℤ))) *
          (1 + φ ^ (-2 * (a' : ℤ)) + φ ^ (-2 * (b' : ℤ)) +
            φ ^ (-2 * (a' : ℤ) - 2 * (b' : ℤ))) ≤
        φ ^ (-1 : ℤ) * (1 + 2 * φ ^ (-6 : ℤ) + φ ^ (-12 : ℤ)) := by
    have h1 : φ ^ (-2 * (a' : ℤ)) ≤ φ ^ (-6 : ℤ) := zpow_le_zpow_goldenRatio (by omega)
    have h2 : φ ^ (-2 * (b' : ℤ)) ≤ φ ^ (-6 : ℤ) := zpow_le_zpow_goldenRatio (by omega)
    have h3 : φ ^ (-2 * (a' : ℤ) - 2 * (b' : ℤ)) ≤ φ ^ (-12 : ℤ) :=
      zpow_le_zpow_goldenRatio (by omega)
    have h4 : φ ^ ((a' : ℤ) + (b' : ℤ) - ((a : ℤ) + (b : ℤ))) ≤ φ ^ (-1 : ℤ) :=
      zpow_le_zpow_goldenRatio (by omega)
    have hpos1 : 0 ≤ 1 + φ ^ (-2 * (a' : ℤ)) + φ ^ (-2 * (b' : ℤ)) +
        φ ^ (-2 * (a' : ℤ) - 2 * (b' : ℤ)) := by
      have := zpow_pos goldenRatio_pos (-2 * (a' : ℤ))
      have := zpow_pos goldenRatio_pos (-2 * (b' : ℤ))
      have := zpow_pos goldenRatio_pos (-2 * (a' : ℤ) - 2 * (b' : ℤ))
      linarith
    have hpos2 : 0 ≤ φ ^ (-1 : ℤ) := zpow_nonneg goldenRatio_pos.le _
    exact mul_le_mul h4 (by linarith) hpos1 hpos2
  have hfac_lo :
      1 - φ ^ (-4 : ℤ) - φ ^ (-8 : ℤ) <
        1 - φ ^ (-2 * (a : ℤ)) - φ ^ (-2 * (b : ℤ)) + φ ^ (-2 * (a : ℤ) - 2 * (b : ℤ)) := by
    have h1 : φ ^ (-2 * (a : ℤ)) ≤ φ ^ (-4 : ℤ) := zpow_le_zpow_goldenRatio (by omega)
    have h2 : φ ^ (-2 * (b : ℤ)) ≤ φ ^ (-8 : ℤ) := zpow_le_zpow_goldenRatio (by omega)
    have h3 : 0 < φ ^ (-2 * (a : ℤ) - 2 * (b : ℤ)) := zpow_pos goldenRatio_pos _
    linarith
  have hnum_cmp :
      9 * (φ ^ (-1 : ℤ) * (1 + 2 * φ ^ (-6 : ℤ) + φ ^ (-12 : ℤ))) <
        8 * (1 - φ ^ (-4 : ℤ) - φ ^ (-8 : ℤ)) := by
    have hp1 : φ ^ (-1 : ℤ) * φ ^ (-6 : ℤ) = φ ^ (-7 : ℤ) := by
      rw [← zpow_add₀ hne]; norm_num
    have hp2 : φ ^ (-1 : ℤ) * φ ^ (-12 : ℤ) = φ ^ (-13 : ℤ) := by
      rw [← zpow_add₀ hne]; norm_num
    have hexp :
        9 * (φ ^ (-1 : ℤ) * (1 + 2 * φ ^ (-6 : ℤ) + φ ^ (-12 : ℤ))) =
          9 * φ ^ (-1 : ℤ) + 18 * φ ^ (-7 : ℤ) + 9 * φ ^ (-13 : ℤ) := by
      calc
        9 * (φ ^ (-1 : ℤ) * (1 + 2 * φ ^ (-6 : ℤ) + φ ^ (-12 : ℤ)))
            = 9 * φ ^ (-1 : ℤ) + 18 * (φ ^ (-1 : ℤ) * φ ^ (-6 : ℤ)) +
                9 * (φ ^ (-1 : ℤ) * φ ^ (-12 : ℤ)) := by ring
        _ = 9 * φ ^ (-1 : ℤ) + 18 * φ ^ (-7 : ℤ) + 9 * φ ^ (-13 : ℤ) := by rw [hp1, hp2]
    rw [hexp, goldenRatio_zpow (-1), goldenRatio_zpow (-4), goldenRatio_zpow (-7),
      goldenRatio_zpow (-8), goldenRatio_zpow (-13)]
    norm_num [Int.fib, Int.even_iff]
    linarith [goldenRatio_gt, goldenRatio_lt]
  have hpos_s : 0 < φ ^ ((a : ℤ) + (b : ℤ)) := zpow_pos goldenRatio_pos _
  have hpow_split :
      φ ^ ((a' : ℤ) + (b' : ℤ)) =
        φ ^ ((a : ℤ) + (b : ℤ)) * φ ^ ((a' : ℤ) + (b' : ℤ) - ((a : ℤ) + (b : ℤ))) := by
    rw [← zpow_add₀ hne]
    ring_nf
  have hstrict :
      9 * (5 * ((Nat.fib a' : ℝ) * (Nat.fib b' : ℝ))) <
        8 * (5 * ((Nat.fib a : ℝ) * (Nat.fib b : ℝ))) := by
    rw [hexp_hi, hpow_split, mul_assoc] at hprod_hi
    rw [hexp_lo] at hprod_lo
    have h1 :
        9 * (φ ^ ((a : ℤ) + (b : ℤ)) *
            (φ ^ ((a' : ℤ) + (b' : ℤ) - ((a : ℤ) + (b : ℤ))) *
              (1 + φ ^ (-2 * (a' : ℤ)) + φ ^ (-2 * (b' : ℤ)) +
                φ ^ (-2 * (a' : ℤ) - 2 * (b' : ℤ))))) ≤
          φ ^ ((a : ℤ) + (b : ℤ)) *
            (9 * (φ ^ (-1 : ℤ) * (1 + 2 * φ ^ (-6 : ℤ) + φ ^ (-12 : ℤ)))) := by
      have hm1 := mul_le_mul_of_nonneg_left hfac_hi (by norm_num : (0 : ℝ) ≤ 9)
      have hm2 := mul_le_mul_of_nonneg_left hm1 hpos_s.le
      linarith only [hm2]
    have h2 :
        φ ^ ((a : ℤ) + (b : ℤ)) *
            (9 * (φ ^ (-1 : ℤ) * (1 + 2 * φ ^ (-6 : ℤ) + φ ^ (-12 : ℤ)))) <
          φ ^ ((a : ℤ) + (b : ℤ)) * (8 * (1 - φ ^ (-4 : ℤ) - φ ^ (-8 : ℤ))) :=
      mul_lt_mul_of_pos_left hnum_cmp hpos_s
    have h3 :
        φ ^ ((a : ℤ) + (b : ℤ)) * (8 * (1 - φ ^ (-4 : ℤ) - φ ^ (-8 : ℤ))) <
          8 * (φ ^ ((a : ℤ) + (b : ℤ)) *
            (1 - φ ^ (-2 * (a : ℤ)) - φ ^ (-2 * (b : ℤ)) +
              φ ^ (-2 * (a : ℤ) - 2 * (b : ℤ)))) := by
      have hm1 := mul_lt_mul_of_pos_left hfac_lo (by norm_num : (0 : ℝ) < 8)
      have hm2 := mul_lt_mul_of_pos_left hm1 hpos_s
      linarith only [hm2]
    linarith only [hprod_hi, hprod_lo, h1, h2, h3]
  have hreal :
      9 * ((Nat.fib a' : ℝ) * (Nat.fib b' : ℝ)) <
        8 * ((Nat.fib a : ℝ) * (Nat.fib b : ℝ)) := by
    linarith only [hstrict]
  exact_mod_cast hreal

/-- If two ordered minimal Markoff--Fibonacci `m`-triples have the same maximum index `c` and
interlaced smaller indices `a < a' ≤ b' < b`, then `a + b = a' + b'`. -/
theorem add_eq_add_of_c_eq_c' {m a b c a' b' : ℕ}
    (h1 : IsMinimalMarkoffFibIndices m a b c) (h2 : IsMinimalMarkoffFibIndices m a' b' c)
    (haa' : a < a') (ha'b' : a' ≤ b') (hb'b : b' < b) :
    a + b = a' + b' := by
  obtain ⟨⟨_, ha, _, _, heq1⟩, hmin1⟩ := h1
  obtain ⟨⟨_, _, _, _, heq2⟩, _⟩ := h2
  have hrel :
      (Nat.fib a : ℤ) ^ 2 + (Nat.fib b : ℤ) ^ 2 -
        (Nat.fib a' : ℤ) ^ 2 - (Nat.fib b' : ℤ) ^ 2 =
      3 * (Nat.fib c : ℤ) *
        ((Nat.fib a : ℤ) * (Nat.fib b : ℤ) - (Nat.fib a' : ℤ) * (Nat.fib b' : ℤ)) := by
    have hm : markoffFibM a b c = markoffFibM a' b' c := by rw [heq1, heq2]
    rw [markoffFibM_def, markoffFibM_def] at hm
    linarith only [hm]
  have hlhs_pos := fib_lhs_pos_of_lt ha haa' ha'b' hb'b
  rcases lt_trichotomy (a + b) (a' + b') with hlt | heq | hgt
  · have hprod := fib_prod_gt_of_add_lt ha haa' ha'b' hb'b hlt
    have hprodZ : (Nat.fib a : ℤ) * (Nat.fib b : ℤ) < (Nat.fib a' : ℤ) * (Nat.fib b' : ℤ) := by
      exact_mod_cast hprod
    have hfc_pos : 0 < (Nat.fib c : ℤ) := by
      exact_mod_cast Nat.fib_pos.mpr (by omega)
    have hmul_neg :
        3 * (Nat.fib c : ℤ) *
          ((Nat.fib a : ℤ) * (Nat.fib b : ℤ) - (Nat.fib a' : ℤ) * (Nat.fib b' : ℤ)) < 0 :=
      mul_neg_of_pos_of_neg (by linarith only [hfc_pos]) (sub_neg.mpr hprodZ)
    linarith only [hrel, hlhs_pos, hmul_neg]
  · exact heq
  · have hnine := nine_mul_fib_prod_lt_of_add_gt ha haa' ha'b' hgt
    have hnineZ :
        9 * ((Nat.fib a' : ℤ) * (Nat.fib b' : ℤ)) <
          8 * ((Nat.fib a : ℤ) * (Nat.fib b : ℤ)) := by
      exact_mod_cast hnine
    have hdiffZ :
        (Nat.fib a : ℤ) * (Nat.fib b : ℤ) <
          9 * ((Nat.fib a : ℤ) * (Nat.fib b : ℤ) - (Nat.fib a' : ℤ) * (Nat.fib b' : ℤ)) := by
      linarith only [hnineZ]
    have hminZ : 3 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ) ≤ (Nat.fib c : ℤ) := by
      exact_mod_cast hmin1
    have hfa_pos : 1 ≤ (Nat.fib a : ℤ) := by
      exact_mod_cast Nat.fib_pos.mpr (by omega)
    have hfb_pos : 1 ≤ (Nat.fib b : ℤ) := by
      exact_mod_cast Nat.fib_pos.mpr (by omega)
    have hfab_pos : 1 ≤ (Nat.fib a : ℤ) * (Nat.fib b : ℤ) := by
      nlinarith only [hfa_pos, hfb_pos]
    have hdiff_pos :
        0 < (Nat.fib a : ℤ) * (Nat.fib b : ℤ) - (Nat.fib a' : ℤ) * (Nat.fib b' : ℤ) := by
      linarith only [hdiffZ, hfab_pos]
    have hstep1 :
        ((Nat.fib a : ℤ) * (Nat.fib b : ℤ)) * ((Nat.fib a : ℤ) * (Nat.fib b : ℤ)) <
          (9 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ)) *
            ((Nat.fib a : ℤ) * (Nat.fib b : ℤ) - (Nat.fib a' : ℤ) * (Nat.fib b' : ℤ)) := by
      have hm := mul_lt_mul_of_pos_left hdiffZ
        (show (0 : ℤ) < (Nat.fib a : ℤ) * (Nat.fib b : ℤ) by linarith only [hfab_pos])
      have hring :
          (Nat.fib a : ℤ) * (Nat.fib b : ℤ) *
              (9 * ((Nat.fib a : ℤ) * (Nat.fib b : ℤ) - (Nat.fib a' : ℤ) * (Nat.fib b' : ℤ))) =
            (9 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ)) *
              ((Nat.fib a : ℤ) * (Nat.fib b : ℤ) - (Nat.fib a' : ℤ) * (Nat.fib b' : ℤ)) := by
        ring
      linarith only [hm, hring]
    have hstep2 :
        (9 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ)) *
            ((Nat.fib a : ℤ) * (Nat.fib b : ℤ) - (Nat.fib a' : ℤ) * (Nat.fib b' : ℤ)) ≤
          (3 * (Nat.fib c : ℤ)) *
            ((Nat.fib a : ℤ) * (Nat.fib b : ℤ) - (Nat.fib a' : ℤ) * (Nat.fib b' : ℤ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hminZ]) hdiff_pos.le
    have hfb_sq_le :
        (Nat.fib b : ℤ) ^ 2 ≤
          ((Nat.fib a : ℤ) * (Nat.fib b : ℤ)) * ((Nat.fib a : ℤ) * (Nat.fib b : ℤ)) := by
      have hfa_sq : 1 ≤ (Nat.fib a : ℤ) ^ 2 := by nlinarith only [hfa_pos]
      have hfb_sq : 0 ≤ (Nat.fib b : ℤ) ^ 2 := sq_nonneg _
      have hid :
          ((Nat.fib a : ℤ) * (Nat.fib b : ℤ)) * ((Nat.fib a : ℤ) * (Nat.fib b : ℤ)) =
            (Nat.fib a : ℤ) ^ 2 * (Nat.fib b : ℤ) ^ 2 := by ring
      rw [hid]
      nlinarith only [hfa_sq, hfb_sq]
    have hfa_lt : (Nat.fib a : ℤ) ^ 2 < (Nat.fib a' : ℤ) ^ 2 := by
      have hlt_fib : Nat.fib a < Nat.fib a' :=
        (fib_lt_fib_iff_of_two_le ha (by omega)).mpr haa'
      have hlt_fibZ : (Nat.fib a : ℤ) < (Nat.fib a' : ℤ) := by exact_mod_cast hlt_fib
      nlinarith only [hfa_pos, hlt_fibZ]
    have hfb'_nonneg : 0 ≤ (Nat.fib b' : ℤ) ^ 2 := sq_nonneg _
    linarith only [hrel, hstep1, hstep2, hfb_sq_le, hfa_lt, hfb'_nonneg]

/-! ### Uniqueness for equal maximal indices (`c = c'`) -/

private lemma not_minimal_of_c_eq_c'_lt {m a b c a' b' : ℕ}
    (h1 : IsMinimalMarkoffFibIndices m a b c) (h2 : IsMinimalMarkoffFibIndices m a' b' c)
    (haa' : a < a') (ha'b' : a' ≤ b') (hb'b : b' < b) : False := by
  have hsum : a + b = a' + b' := add_eq_add_of_c_eq_c' h1 h2 haa' ha'b' hb'b
  obtain ⟨⟨_, ha, _, _, heq1⟩, hmin1⟩ := h1
  obtain ⟨⟨_, _, _, _, heq2⟩, _⟩ := h2
  have hrel :
      (Nat.fib a : ℤ) ^ 2 + (Nat.fib b : ℤ) ^ 2 -
        (Nat.fib a' : ℤ) ^ 2 - (Nat.fib b' : ℤ) ^ 2 =
      3 * (Nat.fib c : ℤ) *
        ((Nat.fib a : ℤ) * (Nat.fib b : ℤ) - (Nat.fib a' : ℤ) * (Nat.fib b' : ℤ)) := by
    have hm : markoffFibM a b c = markoffFibM a' b' c := by rw [heq1, heq2]
    rw [markoffFibM_def, markoffFibM_def] at hm
    linarith only [hm]
  have hlhs_pos := fib_lhs_pos_of_lt ha haa' ha'b' hb'b
  have hvajda := vajda_fib a (b' - a) (b - b')
  have h1_idx : a + (b' - a) = b' := by omega
  have h2_idx : a + (b - b') = a' := by omega
  have h3_idx : a + (b' - a) + (b - b') = b := by omega
  rw [h3_idx, h1_idx, h2_idx] at hvajda
  have hfc_pos : (0 : ℤ) < (Nat.fib c : ℤ) := by
    exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hprod_eq :
      (Nat.fib a : ℤ) * (Nat.fib b : ℤ) - (Nat.fib a' : ℤ) * (Nat.fib b' : ℤ) =
        (Nat.fib (b' - a) : ℤ) * (Nat.fib (b - b') : ℤ) := by
    rcases Nat.even_or_odd a with hev | hodd
    · rw [hev.neg_one_pow] at hvajda
      have hnn : (0 : ℤ) ≤ (Nat.fib (b' - a) : ℤ) * (Nat.fib (b - b') : ℤ) := by positivity
      have hle :
          (Nat.fib a : ℤ) * (Nat.fib b : ℤ) - (Nat.fib a' : ℤ) * (Nat.fib b' : ℤ) ≤ 0 := by
        linarith only [hvajda, hnn]
      have hmul_le :
          3 * (Nat.fib c : ℤ) *
            ((Nat.fib a : ℤ) * (Nat.fib b : ℤ) - (Nat.fib a' : ℤ) * (Nat.fib b' : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith only [hfc_pos]) hle
      linarith only [hrel, hlhs_pos, hmul_le]
    · rw [hodd.neg_one_pow] at hvajda
      linarith only [hvajda]
  have hfb1 : Nat.fib b ≤ 3 * Nat.fib b' * Nat.fib (b - b') := by
    have h := fib_add_le_three_mul (a := b') (b := b - b') (by omega) (by omega)
    rwa [show b' + (b - b') = b by omega] at h
  have hfb' : Nat.fib b' ≤ 3 * Nat.fib a * Nat.fib (b' - a) := by
    have h := fib_add_le_three_mul (a := a) (b := b' - a) (by omega) (by omega)
    rwa [show a + (b' - a) = b' by omega] at h
  have hfb_le : Nat.fib b ≤ 9 * Nat.fib a * Nat.fib (b' - a) * Nat.fib (b - b') := by
    have hmul := Nat.mul_le_mul_right (Nat.fib (b - b')) (Nat.mul_le_mul_left 3 hfb')
    calc
      Nat.fib b ≤ 3 * Nat.fib b' * Nat.fib (b - b') := hfb1
      _ ≤ 3 * (3 * Nat.fib a * Nat.fib (b' - a)) * Nat.fib (b - b') := hmul
      _ = 9 * Nat.fib a * Nat.fib (b' - a) * Nat.fib (b - b') := by ring
  have hfb_sq : Nat.fib b ^ 2 ≤ 3 * Nat.fib c * Nat.fib (b' - a) * Nat.fib (b - b') := by
    have hmul1 := Nat.mul_le_mul_right (Nat.fib b) hfb_le
    have hmul2 :
        (3 * Nat.fib a * Nat.fib b) * (3 * Nat.fib (b' - a) * Nat.fib (b - b')) ≤
          Nat.fib c * (3 * Nat.fib (b' - a) * Nat.fib (b - b')) :=
      Nat.mul_le_mul_right _ hmin1
    calc
      Nat.fib b ^ 2 = Nat.fib b * Nat.fib b := sq _
      _ ≤ 9 * Nat.fib a * Nat.fib (b' - a) * Nat.fib (b - b') * Nat.fib b := hmul1
      _ = (3 * Nat.fib a * Nat.fib b) * (3 * Nat.fib (b' - a) * Nat.fib (b - b')) := by ring
      _ ≤ Nat.fib c * (3 * Nat.fib (b' - a) * Nat.fib (b - b')) := hmul2
      _ = 3 * Nat.fib c * Nat.fib (b' - a) * Nat.fib (b - b') := by ring
  have hfb_sqZ :
      (Nat.fib b : ℤ) ^ 2 ≤
        3 * (Nat.fib c : ℤ) * ((Nat.fib (b' - a) : ℤ) * (Nat.fib (b - b') : ℤ)) := by
    have hz :
        (Nat.fib b : ℤ) ^ 2 ≤
          3 * (Nat.fib c : ℤ) * (Nat.fib (b' - a) : ℤ) * (Nat.fib (b - b') : ℤ) := by
      exact_mod_cast hfb_sq
    linarith only [hz]
  have hfa_lt : (Nat.fib a : ℤ) ^ 2 < (Nat.fib a' : ℤ) ^ 2 := by
    have hlt_fib : Nat.fib a < Nat.fib a' :=
      (fib_lt_fib_iff_of_two_le ha (by omega)).mpr haa'
    have hlt_fibZ : (Nat.fib a : ℤ) < (Nat.fib a' : ℤ) := by exact_mod_cast hlt_fib
    have hfa_nn : (0 : ℤ) ≤ (Nat.fib a : ℤ) := Nat.cast_nonneg _
    nlinarith only [hfa_nn, hlt_fibZ]
  have hfb'_nn : (0 : ℤ) ≤ (Nat.fib b' : ℤ) ^ 2 := sq_nonneg _
  rw [hprod_eq] at hrel
  linarith only [hrel, hfb_sqZ, hfa_lt, hfb'_nn]

/-- Two ordered minimal Markoff--Fibonacci `m`-triples with the same largest index `c` coincide. -/
theorem eq_of_c_eq_c' {m a b c a' b' : ℕ}
    (h1 : IsMinimalMarkoffFibIndices m a b c) (h2 : IsMinimalMarkoffFibIndices m a' b' c) :
    a = a' ∧ b = b' := by
  have hm : markoffFibM a' b' c = markoffFibM a b c := by
    rw [h1.1.2.2.2.2, h2.1.2.2.2.2]
  have ha : 2 ≤ a := h1.1.2.1
  have hab : a ≤ b := h1.1.2.2.1
  have hbc : b ≤ c := h1.1.2.2.2.1
  have ha' : 2 ≤ a' := h2.1.2.1
  have ha'b' : a' ≤ b' := h2.1.2.2.1
  have hb'c : b' ≤ c := h2.1.2.2.2.1
  rcases le_total a a' with haa' | ha'a
  · rcases le_total b b' with hbb' | hb'b
    · exact (markoffFibM_anti_left_right ha (ha.trans hab) haa' (ha'b'.trans hb'c)
        hbb' hb'c).2.mp hm
    · rcases eq_or_lt_of_le haa' with rfl | ha_lt
      · obtain ⟨_, hbeq⟩ :=
          (markoffFibM_anti_left_right ha (ha.trans ha'b') le_rfl (hab.trans hbc) hb'b hbc).2.mp
            hm.symm
        exact ⟨rfl, hbeq.symm⟩
      · rcases eq_or_lt_of_le hb'b with rfl | hb_lt
        · exact (markoffFibM_anti_left_right ha (ha.trans hab) haa' (ha'b'.trans hb'c)
            le_rfl hbc).2.mp hm
        · exact False.elim (not_minimal_of_c_eq_c'_lt h1 h2 ha_lt ha'b' hb_lt)
  · rcases le_total b' b with hb'b | hbb'
    · obtain ⟨h1', h2'⟩ :=
        (markoffFibM_anti_left_right ha' (ha'.trans ha'b') ha'a (hab.trans hbc) hb'b hbc).2.mp
          hm.symm
      exact ⟨h1'.symm, h2'.symm⟩
    · rcases eq_or_lt_of_le ha'a with rfl | ha'_lt
      · exact (markoffFibM_anti_left_right ha (ha.trans hab) le_rfl (ha'b'.trans hb'c)
          hbb' hb'c).2.mp hm
      · rcases eq_or_lt_of_le hbb' with rfl | hb'_lt
        · obtain ⟨h1', h2'⟩ :=
            (markoffFibM_anti_left_right ha' (ha'.trans ha'b') ha'a (hab.trans hbc)
              le_rfl hbc).2.mp hm.symm
          exact ⟨h1'.symm, h2'.symm⟩
        · exact False.elim (not_minimal_of_c_eq_c'_lt h2 h1 ha'_lt hab hb'_lt)

/-! ### Finite verification for `c < 20` -/

private def fib20 : ℕ → ℤ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3
  | 5 => 5 | 6 => 8 | 7 => 13 | 8 => 21 | 9 => 34
  | 10 => 55 | 11 => 89 | 12 => 144 | 13 => 233 | 14 => 377
  | 15 => 610 | 16 => 987 | 17 => 1597 | 18 => 2584 | 19 => 4181
  | _ => 0

private lemma fib20_eq : ∀ {n : ℕ}, n < 20 → fib20 n = (Nat.fib n : ℤ)
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, h => by
    have h1 := fib20_eq (n := n) (by omega)
    have h2 := fib20_eq (n := n + 1) (by omega)
    have hrec : (Nat.fib (n + 2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two
    rw [hrec, ← h1, ← h2]
    have hn : n < 18 := by omega
    interval_cases n <;> rfl

private def markoffFibM20 (a b c : ℕ) : ℤ :=
  fib20 a ^ 2 + fib20 b ^ 2 + fib20 c ^ 2 - 3 * fib20 a * fib20 b * fib20 c

private lemma markoffFibM20_eq {a b c : ℕ} (ha : a < 20) (hb : b < 20) (hc : c < 20) :
    markoffFibM20 a b c = markoffFibM a b c := by
  rw [markoffFibM20, markoffFibM_def, fib20_eq ha, fib20_eq hb, fib20_eq hc]

private def checkUnder10 : Bool :=
  (List.range 10).all fun c ↦
    (List.range c).all fun b ↦
      (List.range (b + 1)).all fun a ↦
        if 2 ≤ a ∧ a + b + 1 ≤ c then
          (List.range c).all fun c' ↦
            (List.range c').all fun b' ↦
              (List.range (b' + 1)).all fun a' ↦
                if 2 ≤ a' ∧ a' + b' + 1 ≤ c' then
                  decide (markoffFibM20 a b c ≠ markoffFibM20 a' b' c' ∨
                    (a = 3 ∧ b = 3 ∧ c = 7 ∧ a' = 2 ∧ b' = 3 ∧ c' = 6))
                else true
        else true

private lemma checkUnder10_eq_true : checkUnder10 = true := by decide

private lemma minimal_lt_ten_unique {a b c a' b' c' : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (habc : a + b + 1 ≤ c) (hc10 : c < 10)
    (ha' : 2 ≤ a') (ha'b' : a' ≤ b') (ha'b'c' : a' + b' + 1 ≤ c') (hc'c : c' < c)
    (heq : markoffFibM a b c = markoffFibM a' b' c') :
    a = 3 ∧ b = 3 ∧ c = 7 ∧ a' = 2 ∧ b' = 3 ∧ c' = 6 := by
  have h := checkUnder10_eq_true
  unfold checkUnder10 at h
  have h1 := List.all_eq_true.mp h c (List.mem_range.mpr hc10)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 a (List.mem_range.mpr (by omega))
  simp only [ha, habc, and_self, ↓reduceIte] at h3
  have h4 := List.all_eq_true.mp h3 c' (List.mem_range.mpr hc'c)
  have h5 := List.all_eq_true.mp h4 b' (List.mem_range.mpr (by omega))
  have h6 := List.all_eq_true.mp h5 a' (List.mem_range.mpr (by omega))
  simp only [ha', ha'b'c', and_self, ↓reduceIte] at h6
  rcases of_decide_eq_true h6 with hne | h21
  · exfalso
    rw [markoffFibM20_eq (by omega) (by omega) (by omega),
      markoffFibM20_eq (by omega) (by omega) (by omega)] at hne
    exact hne heq
  · exact h21

private def checkStep (c : ℕ) : Bool :=
  (List.range c).all fun a ↦
    if 2 ≤ a ∧ 2 * a ≤ c - 1 then
      (List.range (c - 1)).all fun b' ↦
        (List.range (b' + 1)).all fun a' ↦
          if 2 ≤ a' ∧ a' + b' + 1 ≤ c - 1 then
            decide (markoffFibM20 a (c - 1 - a) c ≠ markoffFibM20 a' b' (c - 1))
          else true
    else true

private def checkTenToNineteen : Bool :=
  (List.range 10).all fun k ↦ checkStep (k + 10)

private lemma checkTenToNineteen_eq_true : checkTenToNineteen = true := by decide

private lemma minimal_ten_to_nineteen_ne {a b c a' b' c' : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hab_eq : a + b = c - 1) (hc10 : 10 ≤ c) (hc20 : c < 20)
    (ha' : 2 ≤ a') (ha'b' : a' ≤ b') (ha'b'c' : a' + b' + 1 ≤ c') (hc' : c' = c - 1) :
    markoffFibM a b c ≠ markoffFibM a' b' c' := by
  have h := checkTenToNineteen_eq_true
  unfold checkTenToNineteen at h
  have hstep := List.all_eq_true.mp h (c - 10) (List.mem_range.mpr (by omega))
  rw [show c - 10 + 10 = c by omega] at hstep
  unfold checkStep at hstep
  have h1 := List.all_eq_true.mp hstep a (List.mem_range.mpr (by omega))
  have ha_cond : 2 ≤ a ∧ 2 * a ≤ c - 1 := ⟨ha, by omega⟩
  simp only [ha_cond] at h1
  have h2 := List.all_eq_true.mp h1 b' (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 a' (List.mem_range.mpr (by omega))
  have ha'_cond : 2 ≤ a' ∧ a' + b' + 1 ≤ c - 1 := ⟨ha', by omega⟩
  simp only [ha'_cond] at h3
  have hne := of_decide_eq_true h3
  rw [show c - 1 - a = b by omega, ← hc',
    markoffFibM20_eq (by omega) (by omega) hc20,
    markoffFibM20_eq (by omega) (by omega) (by omega)] at hne
  exact hne

private lemma not_markoffFibM_eq_two_of_add_add_one_le {a b c : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (habc : a + b + 1 ≤ c) (heq : markoffFibM a b c = 2) : False := by
  have hmin : IsMinimalMarkoffFibIndices 2 a b c :=
    (isMinimalMarkoffFibIndices_cases_iff (by omega) ha hab (by omega)).mpr ⟨heq, Or.inl habc⟩
  have htri : IsMinimalMarkoffTriple 2 (Nat.fib a) (Nat.fib b) (Nat.fib c) :=
    (isMinimalMarkoffFibTriple_of_indices hmin).1
  obtain ⟨hfa, hfb, hfc⟩ := isMinimalMarkoffTriple_two_iff.mp htri
  have htuple : (Nat.fib a, Nat.fib b, Nat.fib c) = (Nat.fib 2, Nat.fib 2, Nat.fib 4) := by
    simp only [Prod.mk.injEq]
    exact ⟨hfa, hfb, hfc⟩
  obtain ⟨ha2, hb2, hc4⟩ :=
    fib_triple_inj ha (ha.trans hab) (by omega) le_rfl le_rfl (by omega) htuple
  omega

/-- Exhaustive classification of ordered Markoff--Fibonacci `m`-triples (`m > 0`) with
largest index `c' ≤ c < 20`: either the two index triples coincide, `(m, a, b, c, a', b', c')`
is `(21, 3, 3, 7, 2, 3, 6)`, or `m = 2` and both triples belong to the even family
`(2, b, b + 2)`. -/
theorem computationalCheck_under_twenty {m a b c a' b' c' : ℕ}
    (h1 : IsMarkoffFibIndices m a b c) (h2 : IsMarkoffFibIndices m a' b' c')
    (hcc' : c' ≤ c) (hc20 : c < 20) :
    (a = a' ∧ b = b' ∧ c = c') ∨
      (m = 21 ∧ a = 3 ∧ b = 3 ∧ c = 7 ∧ a' = 2 ∧ b' = 3 ∧ c' = 6) ∨
      (m = 2 ∧ a = 2 ∧ c = b + 2 ∧ Even b ∧ a' = 2 ∧ c' = b' + 2 ∧ Even b') := by
  obtain ⟨hm, ha, hab, hbc, heq1⟩ := h1
  obtain ⟨_, ha', hab', hbc', heq2⟩ := h2
  have hcases1 := ((isMarkoffFibIndices_pos_cases_iff hm ha hab hbc).mp
    ⟨hm, ha, hab, hbc, heq1⟩).2
  have hcases2 := ((isMarkoffFibIndices_pos_cases_iff hm ha' hab' hbc').mp
    ⟨hm, ha', hab', hbc', heq2⟩).2
  rcases hcases1 with hmin1 | ⟨rfl, rfl, hev1⟩
  · rcases hcases2 with hmin2 | ⟨rfl, rfl, hev2⟩
    · have hm1 : IsMinimalMarkoffFibIndices m a b c :=
        (isMinimalMarkoffFibIndices_cases_iff hm ha hab hbc).mpr ⟨heq1, Or.inl hmin1⟩
      have hm2 : IsMinimalMarkoffFibIndices m a' b' c' :=
        (isMinimalMarkoffFibIndices_cases_iff hm ha' hab' hbc').mpr ⟨heq2, Or.inl hmin2⟩
      rcases eq_or_lt_of_le hcc' with rfl | hc_lt
      · obtain ⟨rfl, rfl⟩ := eq_of_c_eq_c' hm1 hm2
        exact Or.inl ⟨rfl, rfl, rfl⟩
      · by_cases hc10 : c < 10
        · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
            minimal_lt_ten_unique ha hab hmin1 hc10 ha' hab' hmin2 hc_lt (by rw [heq1, heq2])
          have hm21 : (m : ℤ) = 21 := by
            rw [← heq1, ← markoffFibM20_eq (by omega) (by omega) (by omega)]
            rfl
          exact Or.inr (Or.inl ⟨by omega, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        · have hc10' : 10 ≤ c := by omega
          rcases c_eq_or_sub_one_of_ten_le hm1 hm2 hcc' hc10' with hc_eq | hc_sub
          · omega
          · have hab_eq : a + b = c - 1 :=
              add_eq_sub_one_of_c_eq_sub_one hm1 hm2 hc_sub (by omega)
            have hne :=
              minimal_ten_to_nineteen_ne ha hab hab_eq hc10' hc20 ha' hab' hmin2 hc_sub
            exact False.elim (hne (by rw [heq1, heq2]))
    · have hm2 : (m : ℤ) = 2 := by rw [← heq2, markoffFibM_two_add_two_even hev2]
      exact False.elim (not_markoffFibM_eq_two_of_add_add_one_le ha hab hmin1 (heq1.trans hm2))
  · have hm2 : (m : ℤ) = 2 := by rw [← heq1, markoffFibM_two_add_two_even hev1]
    rcases hcases2 with hmin2 | ⟨rfl, rfl, hev2⟩
    · exact False.elim (not_markoffFibM_eq_two_of_add_add_one_le ha' hab' hmin2 (heq2.trans hm2))
    · exact Or.inr (Or.inr ⟨by omega, rfl, rfl, hev1, rfl, rfl, hev2⟩)

/-! ### Minimal Markoff--Fibonacci classification -/

private lemma minimal_markoffFibIndices_21_examples :
    IsMinimalMarkoffFibIndices 21 2 3 6 ∧ IsMinimalMarkoffFibIndices 21 3 3 7 := by
  have hm1 : markoffFibM 2 3 6 = 21 := by
    rw [← markoffFibM20_eq (by omega) (by omega) (by omega)]; rfl
  have hm2 : markoffFibM 3 3 7 = 21 := by
    rw [← markoffFibM20_eq (by omega) (by omega) (by omega)]; rfl
  exact ⟨(isMinimalMarkoffFibIndices_cases_iff (by omega) le_rfl (by omega) (by omega)).mpr
      ⟨hm1, Or.inl (by omega)⟩,
    (isMinimalMarkoffFibIndices_cases_iff (by omega) (by omega) le_rfl (by omega)).mpr
      ⟨hm2, Or.inl (by omega)⟩⟩

private lemma minimal_indices_eq_of_le {m a b c a' b' c' : ℕ}
    (hm21 : m ≠ 21) (h1 : IsMinimalMarkoffFibIndices m a b c)
    (h2 : IsMinimalMarkoffFibIndices m a' b' c') (hcc' : c' ≤ c) :
    a = a' ∧ b = b' ∧ c = c' := by
  by_cases hc20 : 20 ≤ c
  · have hc_eq : c = c' := c_eq_c'_of_twenty_le h1 h2 hcc' hc20
    subst hc_eq
    obtain ⟨rfl, rfl⟩ := eq_of_c_eq_c' h1 h2
    exact ⟨rfl, rfl, rfl⟩
  · rcases computationalCheck_under_twenty h1.1 h2.1 hcc' (by omega) with
      heq | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact heq
    · exact False.elim (hm21 rfl)
    · obtain ⟨hfa, hfb, hfc⟩ :=
        isMinimalMarkoffTriple_two_iff.mp (isMinimalMarkoffFibTriple_of_indices h1).1
      obtain ⟨hfa', hfb', hfc'⟩ :=
        isMinimalMarkoffTriple_two_iff.mp (isMinimalMarkoffFibTriple_of_indices h2).1
      have htuple : (Nat.fib a, Nat.fib b, Nat.fib c) = (Nat.fib a', Nat.fib b', Nat.fib c') := by
        simp only [Prod.mk.injEq]
        exact ⟨hfa.trans hfa'.symm, hfb.trans hfb'.symm, hfc.trans hfc'.symm⟩
      exact fib_triple_inj h1.1.2.1 (h1.1.2.1.trans h1.1.2.2.1)
        ((h1.1.2.1.trans h1.1.2.2.1).trans h1.1.2.2.2.1)
        h2.1.2.1 (h2.1.2.1.trans h2.1.2.2.1)
        ((h2.1.2.1.trans h2.1.2.2.1).trans h2.1.2.2.2.1)
        htuple

/-- For `m > 0` with `m ≠ 21`, there exists at most one ordered minimal Markoff--Fibonacci
index triple `(a, b, c)` for `m`. -/
theorem minimal_markoffFibIndices_unique_except_21 {m a b c a' b' c' : ℕ}
    (hm21 : m ≠ 21)
    (h1 : IsMinimalMarkoffFibIndices m a b c) (h2 : IsMinimalMarkoffFibIndices m a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  rcases le_total c' c with hcc' | hcc'
  · exact minimal_indices_eq_of_le hm21 h1 h2 hcc'
  · obtain ⟨h1', h2', h3'⟩ := minimal_indices_eq_of_le hm21 h2 h1 hcc'
    exact ⟨h1'.symm, h2'.symm, h3'.symm⟩

/-- The ordered minimal Markoff--Fibonacci `21`-index triples are precisely `(2, 3, 6)` and
`(3, 3, 7)`. -/
theorem minimal_markoffFibIndices_21_iff {a b c : ℕ} :
    IsMinimalMarkoffFibIndices 21 a b c ↔
      (a = 2 ∧ b = 3 ∧ c = 6) ∨ (a = 3 ∧ b = 3 ∧ c = 7) := by
  constructor
  · intro h
    have h337 := minimal_markoffFibIndices_21_examples.2
    by_cases hc20 : 20 ≤ c
    · have hc_eq : c = 7 := c_eq_c'_of_twenty_le h h337 (by omega) hc20
      omega
    · rcases le_total 7 c with hc7 | hc7
      · rcases computationalCheck_under_twenty h.1 h337.1 hc7 (by omega) with
          ⟨rfl, rfl, rfl⟩ | ⟨_, _, _, _, _, _, h6⟩ | ⟨h21, _⟩
        · exact Or.inr ⟨rfl, rfl, rfl⟩
        · omega
        · omega
      · rcases computationalCheck_under_twenty h337.1 h.1 hc7 (by omega) with
          ⟨h1, h2, h3⟩ | ⟨_, _, _, _, rfl, rfl, rfl⟩ | ⟨h21, _⟩
        · exact Or.inr ⟨h1.symm, h2.symm, h3.symm⟩
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact minimal_markoffFibIndices_21_examples.1
    · exact minimal_markoffFibIndices_21_examples.2

/-- **Proposition (`\label{prop:minimal}`, uniqueness for `m ≠ 21`)**: For each `m > 0` with
`m ≠ 21`, there exists at most one ordered minimal Markoff--Fibonacci `m`-triple. -/
theorem minimal_markoffFibTriple_unique_except_21 {m x y z x' y' z' : ℕ}
    (hm21 : m ≠ 21)
    (h1 : IsMinimalMarkoffFibTriple m x y z) (h2 : IsMinimalMarkoffFibTriple m x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨a, b, c, hidx1, rfl, rfl, rfl⟩ := isMinimalMarkoffFibTriple_iff_exists_indices.mp h1
  obtain ⟨a', b', c', hidx2, rfl, rfl, rfl⟩ := isMinimalMarkoffFibTriple_iff_exists_indices.mp h2
  obtain ⟨rfl, rfl, rfl⟩ := minimal_markoffFibIndices_unique_except_21 hm21 hidx1 hidx2
  exact ⟨rfl, rfl, rfl⟩

/-- **Proposition (`\label{prop:minimal}`, `m = 21`)**: The ordered minimal Markoff--Fibonacci
`21`-triples are precisely `(1, 2, 8) = (F(2), F(3), F(6))` and
`(2, 2, 13) = (F(3), F(3), F(7))`. -/
theorem minimal_markoffFibTriple_21_iff {x y z : ℕ} :
    IsMinimalMarkoffFibTriple 21 x y z ↔
      (x = 1 ∧ y = 2 ∧ z = 8) ∨ (x = 2 ∧ y = 2 ∧ z = 13) := by
  rw [isMinimalMarkoffFibTriple_iff_exists_indices]
  constructor
  · rintro ⟨a, b, c, hidx, rfl, rfl, rfl⟩
    rcases minimal_markoffFibIndices_21_iff.mp hidx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨2, 3, 6, minimal_markoffFibIndices_21_examples.1, rfl, rfl, rfl⟩
    · exact ⟨3, 3, 7, minimal_markoffFibIndices_21_examples.2, rfl, rfl, rfl⟩

/-! ### Main classification theorem -/

/-- Complete classification of ordered Markoff--Fibonacci `2`-triples: they are precisely
`(1, F(b), F(b + 2))` for even `b ≥ 2`. -/
theorem markoffFibTriple_two_iff {x y z : ℕ} :
    IsMarkoffFibTriple 2 x y z ↔
      ∃ b : ℕ, 2 ≤ b ∧ Even b ∧ x = 1 ∧ y = Nat.fib b ∧ z = Nat.fib (b + 2) := by
  constructor
  · intro h
    by_cases hmin : IsMinimalMarkoffTriple 2 x y z
    · obtain ⟨rfl, rfl, rfl⟩ := isMinimalMarkoffTriple_two_iff.mp hmin
      exact ⟨2, le_rfl, even_two, rfl, rfl, rfl⟩
    · obtain ⟨_, b, hb2, hev, rfl, rfl, rfl⟩ := isNonMinimalMarkoffFib_iff.mp ⟨h, hmin⟩
      exact ⟨b, hb2.le, hev, rfl, rfl, rfl⟩
  · rintro ⟨b, hb2, hev, rfl, rfl, rfl⟩
    rcases eq_or_lt_of_le hb2 with rfl | hb_gt
    · exact markoffFibM_minimal_two.1.isMarkoffFibTriple
    · exact (isNonMinimalMarkoffFib_iff.mpr ⟨rfl, b, hb_gt, hev, rfl, rfl, rfl⟩).1

/-- Complete classification of ordered Markoff--Fibonacci `21`-triples: they are precisely the
minimal triples `(1, 2, 8)` and `(2, 2, 13)`. -/
theorem markoffFibTriple_21_iff {x y z : ℕ} :
    IsMarkoffFibTriple 21 x y z ↔
      (x = 1 ∧ y = 2 ∧ z = 8) ∨ (x = 2 ∧ y = 2 ∧ z = 13) := by
  constructor
  · intro h
    have hmin : IsMinimalMarkoffTriple 21 x y z := by
      by_contra hnon
      obtain ⟨h2, _⟩ := isNonMinimalMarkoffFib_iff.mp ⟨h, hnon⟩
      omega
    exact minimal_markoffFibTriple_21_iff.mp ⟨hmin, h.2⟩
  · intro h
    exact (minimal_markoffFibTriple_21_iff.mpr h).isMarkoffFibTriple

/-- For `m ≠ 2` and `m ≠ 21`, every ordered Markoff--Fibonacci `m`-triple is minimal, and there
exists at most one such triple. -/
theorem markoffFibTriple_unique_and_minimal_of_ne {m : ℕ} (hm2 : m ≠ 2) (hm21 : m ≠ 21) :
    (∀ x y z : ℕ, IsMarkoffFibTriple m x y z → IsMinimalMarkoffFibTriple m x y z) ∧
      (∀ x y z x' y' z' : ℕ,
        IsMarkoffFibTriple m x y z → IsMarkoffFibTriple m x' y' z' →
          x = x' ∧ y = y' ∧ z = z') := by
  have hmin : ∀ x y z : ℕ, IsMarkoffFibTriple m x y z → IsMinimalMarkoffFibTriple m x y z := by
    intro x y z h
    have hm : IsMinimalMarkoffTriple m x y z := by
      by_contra hnon
      obtain ⟨h2, _⟩ := isNonMinimalMarkoffFib_iff.mp ⟨h, hnon⟩
      exact hm2 h2
    exact ⟨hm, h.2⟩
  refine ⟨hmin, fun x y z x' y' z' h1 h2 ↦ ?_⟩
  exact minimal_markoffFibTriple_unique_except_21 hm21 (hmin _ _ _ h1) (hmin _ _ _ h2)

/-- There exist infinitely many `m > 0` admitting a unique ordered Markoff--Fibonacci `m`-triple,
and every such triple is minimal. -/
theorem infinite_unique_minimal_markoffFib_m :
    {m : ℕ | 0 < m ∧
      (∃! t : ℕ × ℕ × ℕ, IsMarkoffFibTriple m t.1 t.2.1 t.2.2) ∧
      ∀ x y z : ℕ, IsMarkoffFibTriple m x y z → IsMinimalMarkoffFibTriple m x y z}.Infinite := by
  have hinf :
      ({m : ℕ | 0 < m ∧ ∃ x y z : ℕ, IsMinimalMarkoffFibTriple m x y z} \
        ({2, 21} : Set ℕ)).Infinite :=
    infinite_markoffFib_m.sdiff (Set.toFinite _)
  refine hinf.mono ?_
  rintro m ⟨⟨hm, x, y, z, hmin⟩, hnot⟩
  have hm2 : m ≠ 2 := fun h ↦ hnot (by simp [h])
  have hm21 : m ≠ 21 := fun h ↦ hnot (by simp [h])
  obtain ⟨hall_min, huniq⟩ := markoffFibTriple_unique_and_minimal_of_ne hm2 hm21
  refine ⟨hm, ⟨(x, y, z), hmin.isMarkoffFibTriple, ?_⟩, hall_min⟩
  rintro ⟨x', y', z'⟩ h'
  obtain ⟨rfl, rfl, rfl⟩ := huniq x' y' z' x y z h' hmin.isMarkoffFibTriple
  rfl

/-- **Theorem (`\label{thm:intro}`, Classification of Markoff--Fibonacci `m`-triples)**:
For every positive integer `m > 0`:
1. If `m = 2`, the ordered Markoff--Fibonacci `2`-triples are precisely `(1, F(b), F(b + 2))`
   for even `b ≥ 2`.
2. If `m = 21`, the ordered Markoff--Fibonacci `21`-triples are precisely the minimal triples
   `(1, 2, 8)` and `(2, 2, 13)`.
3. If `m ≠ 2` and `m ≠ 21`, every ordered Markoff--Fibonacci `m`-triple is minimal and there
   exists at most one such triple.
4. There exist infinitely many `m > 0` admitting a unique ordered Markoff--Fibonacci `m`-triple,
   and every such triple is minimal. -/
theorem classification_markoffFib_triples :
    (∀ x y z : ℕ, IsMarkoffFibTriple 2 x y z ↔
      ∃ b : ℕ, 2 ≤ b ∧ Even b ∧ x = 1 ∧ y = Nat.fib b ∧ z = Nat.fib (b + 2)) ∧
    (∀ x y z : ℕ, IsMarkoffFibTriple 21 x y z ↔
      (x = 1 ∧ y = 2 ∧ z = 8) ∨ (x = 2 ∧ y = 2 ∧ z = 13)) ∧
    (IsMinimalMarkoffFibTriple 21 1 2 8 ∧ IsMinimalMarkoffFibTriple 21 2 2 13) ∧
    (∀ m : ℕ, 0 < m → m ≠ 2 → m ≠ 21 →
      (∀ x y z : ℕ, IsMarkoffFibTriple m x y z → IsMinimalMarkoffFibTriple m x y z) ∧
      (∀ x y z x' y' z' : ℕ,
        IsMarkoffFibTriple m x y z → IsMarkoffFibTriple m x' y' z' →
          x = x' ∧ y = y' ∧ z = z')) ∧
    {m : ℕ | 0 < m ∧
      (∃! t : ℕ × ℕ × ℕ, IsMarkoffFibTriple m t.1 t.2.1 t.2.2) ∧
      ∀ x y z : ℕ, IsMarkoffFibTriple m x y z → IsMinimalMarkoffFibTriple m x y z}.Infinite :=
  ⟨fun _ _ _ ↦ markoffFibTriple_two_iff,
    fun _ _ _ ↦ markoffFibTriple_21_iff,
    ⟨minimal_markoffFibTriple_21_iff.mpr (Or.inl ⟨rfl, rfl, rfl⟩),
      minimal_markoffFibTriple_21_iff.mpr (Or.inr ⟨rfl, rfl, rfl⟩)⟩,
    fun _ _ hm2 hm21 ↦ markoffFibTriple_unique_and_minimal_of_ne hm2 hm21,
    infinite_unique_minimal_markoffFib_m⟩

end Papers.arxiv_2405_08509
