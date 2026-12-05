/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Filipovski, "A partial proof of
   the Brouwer's conjecture", arXiv:2412.12952, https://arxiv.org/abs/2412.12952, DOI:
   https://doi.org/10.1016/j.laa.2026.05.024. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12952.DenseRegime

/-!
# Dense-Regime `100`-Vertex Table, `m = 2100` Note, and Witnesses (`arXiv:2412.12952`)

Formalization under standard Lean axioms of Remark 8, the `m = 2100` integer-interval rounding
discrepancy, and intended-domain regime-extension witnesses of Slobodan Filipovski,
*A partial proof of the Brouwer's conjecture* (`arXiv:2412.12952`):

1. **Exact `100`-vertex threshold and `k`-interval table (Remark 8)**:
   - Proves $L(100, m) < U(100, m) \iff 1468 \le m$ (`dense_edge_threshold_fin_hundred_iff`,
     `sqrt_lower_lt_upper_fin_hundred_iff`).
   - Proves `sqrt_fin_hundred_interval_iff` and verifies all six exact rows
     $m \in \{1500, 1600, 1700, 1800, 1900, 2000\}$ (`dense_table_fin_hundred_interval_iff`,
     `satisfiesBrouwerBound_fin_hundred_of_dense_table`).
   - Resolves the $m = 2100$ table rounding note (`[84, 100]` vs `[83, 100]`) both numerically and
     on a connected non-degenerate `SimpleGraph (Fin 100)`
     (`dense_interval_fin_hundred_2100_mem_83`, `not_dense_interval_fin_hundred_2100_iff_84`,
     `dense_interval_fin_hundred_2100_iff_83`, `satisfiesBrouwerBound_fin_hundred_2100`,
     `exists_connected_nondeg_fin_hundred_2100_erratum_witness`).
2. **Intended-domain non-vacuity & regime-extension witnesses**:
   - Proves `exists_connected_nondeg_fin_hundred_dense_table_witness` across all seven rows
     $m \in \{1500, \dots, 2100\}$ on connected, non-edgeless, non-complete, non-star graphs.
   - Proves `exists_connected_nondeg_fin_hundred_beyond_sparse_regime` ($m = 2000 >
     \frac{\sqrt{3} - 1}{4} \cdot 100 \cdot 99 \approx 1811.83$, strictly beyond Theorem 5).

## Main declarations

- `Papers.arxiv_2412_12952.dense_edge_threshold_fin_hundred_iff`
- `Papers.arxiv_2412_12952.sqrt_lower_lt_upper_fin_hundred_iff`
- `Papers.arxiv_2412_12952.sqrt_fin_hundred_interval_iff`
- `Papers.arxiv_2412_12952.dense_table_fin_hundred_interval_iff`
- `Papers.arxiv_2412_12952.satisfiesBrouwerBound_fin_hundred_of_dense_table`
- `Papers.arxiv_2412_12952.dense_interval_fin_hundred_2100_mem_83`
- `Papers.arxiv_2412_12952.not_dense_interval_fin_hundred_2100_iff_84`
- `Papers.arxiv_2412_12952.dense_interval_fin_hundred_2100_iff_83`
- `Papers.arxiv_2412_12952.satisfiesBrouwerBound_fin_hundred_2100`
- `Papers.arxiv_2412_12952.exists_connected_nondeg_fin_hundred_dense_table_witness`
- `Papers.arxiv_2412_12952.exists_connected_nondeg_fin_hundred_2100_erratum_witness`
- `Papers.arxiv_2412_12952.exists_connected_nondeg_fin_hundred_beyond_sparse_regime`

## Source correspondence

Corresponds to `main.tex` (lines 252, 277–303):
- Remark 8 (`main.tex` lines 277–303):
  - $n = 100$ edge threshold $m \ge 1468$ (lines 277–278):
    `dense_edge_threshold_fin_hundred_iff`, `sqrt_lower_lt_upper_fin_hundred_iff`.
  - Exact integer $k$-intervals for $m \in \{1500, 1600, 1700, 1800, 1900, 2000\}$ (lines 285–295):
    `sqrt_fin_hundred_interval_iff`, `dense_table_fin_hundred_interval_iff`,
    `satisfiesBrouwerBound_fin_hundred_of_dense_table`.
  - Repaired $m = 2100$ row `[83, 100]` (line 297):
    `dense_interval_fin_hundred_2100_mem_83`, `not_dense_interval_fin_hundred_2100_iff_84`,
    `dense_interval_fin_hundred_2100_iff_83`, `satisfiesBrouwerBound_fin_hundred_2100`,
    `exists_connected_nondeg_fin_hundred_2100_erratum_witness`.
- Regime-extension note (`main.tex` line 252) & intended-domain witnesses:
  `exists_connected_nondeg_fin_hundred_dense_table_witness`,
  `exists_connected_nondeg_fin_hundred_beyond_sparse_regime`.

## Formalization notes

In `main.tex` line 297 (the final row $m = 2100$ of the $n = 100$
table in Remark 8), the paper lists the integer interval of admissible indices $k \le 100$ in
Theorem 7's interval $[L(100, 2100), U(100, 2100)]$ as `[84, 100]`. Evaluating the endpoints gives
$L(100, 2100) = \sqrt{-4000 + 2\sqrt{29610000}} \approx 82.963934 < 83$ (as $4 \cdot 29610000 =
118440000 < 118570321 = (83^2 + 4000)^2$) and $U(100, 2100) = \frac{1327}{11} \approx 120.636364$.
Hence $k = 83$ already satisfies Theorem 7's hypotheses (`dense_interval_fin_hundred_2100_mem_83`),
refuting `[84, 100]` as the exact integer characterization both numerically
(`not_dense_interval_fin_hundred_2100_iff_84`) and on a connected non-degenerate `SimpleGraph
(Fin 100)` (`exists_connected_nondeg_fin_hundred_2100_erratum_witness`). The sharp integer interval
is `[83, 100]` (`dense_interval_fin_hundred_2100_iff_83`), and Brouwer's bound holds for every
$83 \le k \le 100$ (`satisfiesBrouwerBound_fin_hundred_2100`).
-/

public section

namespace Papers.arxiv_2412_12952

open SimpleGraph
open scoped Finset

/-! ### 1. `100`-Vertex Threshold, Table Intervals, and the `m = 2100` Rounding Discrepancy -/

section HundredVertexDenseTableAndErratum

private lemma le_sqrt_of_sq_le {x y : ℝ} (hx : 0 ≤ x) (hsq : x ^ 2 ≤ y) :
    x ≤ Real.sqrt y := by
  calc
    x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt y := Real.sqrt_le_sqrt hsq

private lemma sqrt_lt_of_lt_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hsq : x < y ^ 2) :
    Real.sqrt x < y := by
  calc
    Real.sqrt x < Real.sqrt (y ^ 2) := Real.sqrt_lt_sqrt hx hsq
    _ = y := Real.sqrt_sq hy

private lemma le_of_sq_le_sq {x y : ℝ} (hy : 0 ≤ y) (hsq : x ^ 2 ≤ y ^ 2) :
    x ≤ y := by
  by_contra hlt
  have hpow : y ^ 2 < x ^ 2 := pow_lt_pow_left₀ (lt_of_not_ge hlt) hy (by decide)
  linarith

private lemma sqrt_rad_hundred_sub_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b - a ≤
      Real.sqrt (2 * b ^ 2 + b * 100 * 99) - Real.sqrt (2 * a ^ 2 + a * 100 * 99) := by
  set Sa : ℝ := Real.sqrt (2 * a ^ 2 + a * 100 * 99)
  set Sb : ℝ := Real.sqrt (2 * b ^ 2 + b * 100 * 99)
  have hb_nn : 0 ≤ b := ha.trans hab
  have hSa_ge : a ≤ Sa := le_sqrt_of_sq_le ha (by nlinarith)
  have hSb_ge : b ≤ Sb := le_sqrt_of_sq_le hb_nn (by nlinarith)
  have hSa_sq : Sa ^ 2 = 2 * a ^ 2 + a * 100 * 99 := Real.sq_sqrt (by positivity)
  have hSb_sq : Sb ^ 2 = 2 * b ^ 2 + b * 100 * 99 := Real.sq_sqrt (by positivity)
  have hSb_ge_Sa : Sa ≤ Sb :=
    Real.sqrt_le_sqrt (by
      have hab_sq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
      linarith)
  by_cases hsum : Sb + Sa = 0
  · have hSb_nn : 0 ≤ Sb := Real.sqrt_nonneg _
    have hSa_nn : 0 ≤ Sa := Real.sqrt_nonneg _
    linarith
  · have hsum_pos : 0 < Sb + Sa :=
      lt_of_le_of_ne (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hsum)
    have hprod_eq : (Sb - Sa) * (Sb + Sa) = (b - a) * (2 * (b + a) + 9900) := by nlinarith
    have hsum_le : Sb + Sa ≤ 2 * (b + a) + 9900 := by
      have hSa_hi : Sa ≤ 2 * a + 4950 := le_of_sq_le_sq (by linarith) (by nlinarith)
      have hSb_hi : Sb ≤ 2 * b + 4950 := le_of_sq_le_sq (by linarith) (by nlinarith)
      linarith
    have hprod_ge : (b - a) * (Sb + Sa) ≤ (Sb - Sa) * (Sb + Sa) := by
      rw [hprod_eq]
      exact mul_le_mul_of_nonneg_left hsum_le (by linarith)
    nlinarith

private lemma sqrt_lower_hundred_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.sqrt (200 - 2 * a + 2 * Real.sqrt (2 * a ^ 2 + a * 100 * 99)) ≤
      Real.sqrt (200 - 2 * b + 2 * Real.sqrt (2 * b ^ 2 + b * 100 * 99)) := by
  have hdiff := sqrt_rad_hundred_sub_ge ha hab
  exact Real.sqrt_le_sqrt (by linarith)

private lemma upper_hundred_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    1 + 8 * a ^ 2 / (100 ^ 2 * 99) + 4 * a / 100 ≤
      1 + 8 * b ^ 2 / (100 ^ 2 * 99) + 4 * b / 100 := by
  have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
  linarith

private lemma upper_sub_sqrt_lower_hundred_mono {a b : ℝ} (ha : 1350 ≤ a) (hab : a ≤ b) :
    (1 + 8 * a ^ 2 / (100 ^ 2 * 99) + 4 * a / 100) -
        Real.sqrt (200 - 2 * a + 2 * Real.sqrt (2 * a ^ 2 + a * 100 * 99)) ≤
      (1 + 8 * b ^ 2 / (100 ^ 2 * 99) + 4 * b / 100) -
        Real.sqrt (200 - 2 * b + 2 * Real.sqrt (2 * b ^ 2 + b * 100 * 99)) := by
  set Sa : ℝ := Real.sqrt (2 * a ^ 2 + a * 100 * 99)
  set Sb : ℝ := Real.sqrt (2 * b ^ 2 + b * 100 * 99)
  have ha_nn : 0 ≤ a := by linarith
  have hb_nn : 0 ≤ b := by linarith
  have hSa_ge : a + 1650 ≤ Sa := le_sqrt_of_sq_le (by linarith) (by nlinarith)
  have hSb_ge : b + 1650 ≤ Sb := le_sqrt_of_sq_le (by linarith) (by nlinarith)
  have hSa_sq : Sa ^ 2 = 2 * a ^ 2 + a * 100 * 99 := Real.sq_sqrt (by positivity)
  have hSb_sq : Sb ^ 2 = 2 * b ^ 2 + b * 100 * 99 := Real.sq_sqrt (by positivity)
  have hS_diff_le : Sb - Sa ≤ 3 * (b - a) := by
    have hsum_pos : 0 < Sb + Sa := by linarith
    have hprod_eq : (Sb - Sa) * (Sb + Sa) = (b - a) * (2 * (b + a) + 9900) := by nlinarith
    have hlin_sum : 2 * (b + a) + 9900 ≤ 3 * (Sb + Sa) := by linarith
    have hprod_le : (Sb - Sa) * (Sb + Sa) ≤ 3 * (b - a) * (Sb + Sa) := by
      rw [hprod_eq]
      have hmul := mul_le_mul_of_nonneg_left hlin_sum (by linarith : 0 ≤ b - a)
      linarith
    nlinarith
  set La : ℝ := Real.sqrt (200 - 2 * a + 2 * Sa)
  set Lb : ℝ := Real.sqrt (200 - 2 * b + 2 * Sb)
  have hL1350 : (75 : ℝ) ≤
      Real.sqrt
        (200 - 2 * (1350 : ℝ) +
          2 * Real.sqrt (2 * (1350 : ℝ) ^ 2 + (1350 : ℝ) * 100 * 99)) := by
    have hS1350 : (4063 : ℝ) ≤ Real.sqrt (2 * (1350 : ℝ) ^ 2 + (1350 : ℝ) * 100 * 99) :=
      le_sqrt_of_sq_le (by norm_num) (by norm_num)
    exact le_sqrt_of_sq_le (by norm_num) (by linarith)
  have hLa_ge : 75 ≤ La := hL1350.trans (sqrt_lower_hundred_mono (by norm_num) ha)
  have hLb_ge : La ≤ Lb := sqrt_lower_hundred_mono ha_nn hab
  have hLa_rad_nn : 0 ≤ 200 - 2 * a + 2 * Sa := by linarith
  have hLb_rad_nn : 0 ≤ 200 - 2 * b + 2 * Sb := by linarith
  have hLa_sq : La ^ 2 = 200 - 2 * a + 2 * Sa := Real.sq_sqrt hLa_rad_nn
  have hLb_sq : Lb ^ 2 = 200 - 2 * b + 2 * Sb := Real.sq_sqrt hLb_rad_nn
  have hL_diff_le : Lb - La ≤ 4 / 100 * (b - a) := by
    have hprod_le : (Lb - La) * (Lb + La) ≤ 4 * (b - a) := by nlinarith
    have h150 : 150 * (Lb - La) ≤ (Lb - La) * (Lb + La) := by nlinarith
    linarith
  have hsq_ab : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha_nn hab 2
  linarith

/-- For natural numbers `m`, the strict dense-regime interval non-emptiness inequality at `n = 100`
$$\sqrt{200 - 2m + 2\sqrt{2m^2 + 9900m}} < 1 + \frac{8m^2}{990000} + \frac{4m}{100}$$
holds if and only if `1468 ≤ m`. -/
theorem dense_edge_threshold_fin_hundred_iff (m : ℕ) :
    Real.sqrt
        (200 - 2 * (m : ℝ) +
          2 * Real.sqrt (2 * (m : ℝ) ^ 2 + (m : ℝ) * 100 * 99)) <
      1 + 8 * (m : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (m : ℝ) / 100 ↔
      1468 ≤ m := by
  have h1468 :
      Real.sqrt
          (200 - 2 * (1468 : ℝ) +
             2 * Real.sqrt (2 * (1468 : ℝ) ^ 2 + (1468 : ℝ) * 100 * 99)) <
        1 + 8 * (1468 : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (1468 : ℝ) / 100 := by
    set S : ℝ := Real.sqrt (2 * (1468 : ℝ) ^ 2 + (1468 : ℝ) * 100 * 99)
    set U : ℝ := 1 + 8 * (1468 : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (1468 : ℝ) / 100
    have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
    have hS_sq : S ^ 2 = 2 * (1468 : ℝ) ^ 2 + (1468 : ℝ) * 100 * 99 :=
      Real.sq_sqrt (by norm_num)
    have hD_nn : 0 ≤ U ^ 2 - (200 - 2 * (1468 : ℝ)) := by
      dsimp [U]; norm_num
    have hD_sq : 4 * S ^ 2 < (U ^ 2 - (200 - 2 * (1468 : ℝ))) ^ 2 := by
      rw [hS_sq]; dsimp [U]; norm_num
    have h2S_lt : 2 * S < U ^ 2 - (200 - 2 * (1468 : ℝ)) := by nlinarith
    have hrad_nn : 0 ≤ 200 - 2 * (1468 : ℝ) + 2 * S := by
      have hS_ge : (4340 : ℝ) ≤ S := le_sqrt_of_sq_le (by norm_num) (by norm_num)
      linarith
    have hU_nn : 0 ≤ U := by dsimp [U]; norm_num
    exact sqrt_lt_of_lt_sq hrad_nn hU_nn (by linarith)
  constructor
  · intro hlt
    by_contra hnot
    have hm1467 : m ≤ 1467 := by omega
    by_cases hm200 : m ≤ 200
    · have hm_real : (m : ℝ) ≤ 200 := by exact_mod_cast hm200
      have hU_le : 1 + 8 * (m : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (m : ℝ) / 100 ≤
          1 + 8 * (200 : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (200 : ℝ) / 100 :=
        upper_hundred_mono (Nat.cast_nonneg m) hm_real
      have hU_lt : 1 + 8 * (200 : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (200 : ℝ) / 100 < 10 := by
        norm_num
      have hL0 : (14 : ℝ) ≤
          Real.sqrt
            (200 - 2 * (0 : ℝ) +
              2 * Real.sqrt (2 * (0 : ℝ) ^ 2 + (0 : ℝ) * 100 * 99)) :=
        le_sqrt_of_sq_le (by norm_num) (by
          have h0 : 0 ≤ Real.sqrt (2 * (0 : ℝ) ^ 2 + (0 : ℝ) * 100 * 99) := Real.sqrt_nonneg _
          linarith)
      have hL_ge := hL0.trans (sqrt_lower_hundred_mono le_rfl (Nat.cast_nonneg m))
      linarith
    · by_cases hm900 : m ≤ 900
      · have hm_lo : (200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 200 ≤ m)
        have hm_hi : (m : ℝ) ≤ 900 := by exact_mod_cast hm900
        have hU_le := upper_hundred_mono (Nat.cast_nonneg m) hm_hi
        have hU_lt : 1 + 8 * (900 : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (900 : ℝ) / 100 < 44 := by
          norm_num
        have hL200 : (51 : ℝ) ≤
            Real.sqrt
              (200 - 2 * (200 : ℝ) +
                2 * Real.sqrt (2 * (200 : ℝ) ^ 2 + (200 : ℝ) * 100 * 99)) := by
          have hS200 : (1435 : ℝ) ≤ Real.sqrt (2 * (200 : ℝ) ^ 2 + (200 : ℝ) * 100 * 99) :=
            le_sqrt_of_sq_le (by norm_num) (by norm_num)
          exact le_sqrt_of_sq_le (by norm_num) (by linarith)
        have hL_ge := hL200.trans (sqrt_lower_hundred_mono (by norm_num) hm_lo)
        linarith
      · by_cases hm1350 : m ≤ 1350
        · have hm_lo : (900 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 900 ≤ m)
          have hm_hi : (m : ℝ) ≤ 1350 := by exact_mod_cast hm1350
          have hU_le := upper_hundred_mono (Nat.cast_nonneg m) hm_hi
          have hU_lt :
              1 + 8 * (1350 : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (1350 : ℝ) / 100 < 698 / 10 := by
            norm_num
          have hL900 : (699 / 10 : ℝ) ≤
              Real.sqrt
                (200 - 2 * (900 : ℝ) +
                  2 * Real.sqrt (2 * (900 : ℝ) ^ 2 + (900 : ℝ) * 100 * 99)) := by
            have hS900 : (32449 / 10 : ℝ) ≤
                Real.sqrt (2 * (900 : ℝ) ^ 2 + (900 : ℝ) * 100 * 99) :=
              le_sqrt_of_sq_le (by norm_num) (by norm_num)
            exact le_sqrt_of_sq_le (by norm_num) (by linarith)
          have hL_ge := hL900.trans (sqrt_lower_hundred_mono (by norm_num) hm_lo)
          linarith
        · have hm_lo : (1350 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1350 ≤ m)
          have hm_hi : (m : ℝ) ≤ 1467 := by exact_mod_cast hm1467
          have hmono := upper_sub_sqrt_lower_hundred_mono hm_lo hm_hi
          have h1467 :
              1 + 8 * (1467 : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (1467 : ℝ) / 100 ≤
                Real.sqrt
                  (200 - 2 * (1467 : ℝ) +
                    2 * Real.sqrt (2 * (1467 : ℝ) ^ 2 + (1467 : ℝ) * 100 * 99)) := by
            set S : ℝ := Real.sqrt (2 * (1467 : ℝ) ^ 2 + (1467 : ℝ) * 100 * 99)
            set U : ℝ := 1 + 8 * (1467 : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (1467 : ℝ) / 100
            have hS_sq : S ^ 2 = 2 * (1467 : ℝ) ^ 2 + (1467 : ℝ) * 100 * 99 :=
              Real.sq_sqrt (by norm_num)
            have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
            have hD_sq : (U ^ 2 - (200 - 2 * (1467 : ℝ))) ^ 2 ≤ 4 * S ^ 2 := by
              rw [hS_sq]; dsimp [U]; norm_num
            have hD_le : U ^ 2 - (200 - 2 * (1467 : ℝ)) ≤ 2 * S := by nlinarith
            have hU_nn : 0 ≤ U := by dsimp [U]; norm_num
            exact le_sqrt_of_sq_le hU_nn (by linarith)
          linarith
  · intro hm
    have hm_real : (1468 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmono := upper_sub_sqrt_lower_hundred_mono (by norm_num : (1350 : ℝ) ≤ 1468) hm_real
    linarith

/-- On `SimpleGraph (Fin 100)`, the strict dense-regime interval non-emptiness condition holds if
and only if `1468 ≤ #G.edgeFinset`. -/
theorem sqrt_lower_lt_upper_fin_hundred_iff
    (G : SimpleGraph (Fin 100)) [DecidableRel G.Adj] :
    Real.sqrt
        (2 * (Fintype.card (Fin 100) : ℝ) - 2 * (#G.edgeFinset : ℝ) +
          2 * Real.sqrt
            (2 * (#G.edgeFinset : ℝ) ^ 2 +
              (#G.edgeFinset : ℝ) * (Fintype.card (Fin 100) : ℝ) *
                ((Fintype.card (Fin 100) : ℝ) - 1))) <
      1 + 8 * (#G.edgeFinset : ℝ) ^ 2 /
          ((Fintype.card (Fin 100) : ℝ) ^ 2 * ((Fintype.card (Fin 100) : ℝ) - 1)) +
        4 * (#G.edgeFinset : ℝ) / (Fintype.card (Fin 100) : ℝ) ↔
      1468 ≤ #G.edgeFinset := by
  rw [Fintype.card_fin]
  have h1 : (2 : ℝ) * ((100 : ℕ) : ℝ) = 200 := by norm_num
  have h2 : (((100 : ℕ) : ℝ) - 1) = 99 := by norm_num
  have h3 : ((100 : ℕ) : ℝ) = 100 := by norm_num
  rw [h1, h2, h3]
  exact dense_edge_threshold_fin_hundred_iff #G.edgeFinset

/-- General integer-interval characterization for the `100`-vertex dense-regime `k`-interval:
under polynomial certificate bounds on `(m, k_min, k_max)` (`100 ≤ m`, `1 ≤ k_min`, `k_max ≤ 100`),
a natural number `k` satisfies `k ≤ 100` and lies in
`[sqrt(200 - 2m + 2 sqrt(2m^2 + 9900m)), 1 + 8m^2 / 990000 + 4m / 100]` if and only if
`k_min ≤ k ≤ k_max`. -/
theorem sqrt_fin_hundred_interval_iff {m k_min k_max k : ℕ}
    (hm : 100 ≤ m) (hk_min : 1 ≤ k_min) (hk_max : k_max ≤ 100)
    (hlo_lt : ((k_min - 1) ^ 2 + 2 * m - 200) ^ 2 < 4 * (2 * m ^ 2 + 9900 * m))
    (hlo_le : 4 * (2 * m ^ 2 + 9900 * m) ≤ (k_min ^ 2 + 2 * m - 200) ^ 2)
    (hhi_le : 990000 * k_max ≤ 990000 + 8 * m ^ 2 + 39600 * m)
    (hhi_lt : k_max = 100 ∨ 990000 + 8 * m ^ 2 + 39600 * m < 990000 * (k_max + 1)) :
    (k ≤ 100 ∧
      Real.sqrt
        (200 - 2 * (m : ℝ) +
          2 * Real.sqrt (2 * (m : ℝ) ^ 2 + (m : ℝ) * 100 * 99)) ≤ (k : ℝ) ∧
      (k : ℝ) ≤ 1 + 8 * (m : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (m : ℝ) / 100) ↔
      k_min ≤ k ∧ k ≤ k_max := by
  set S : ℝ := Real.sqrt (2 * (m : ℝ) ^ 2 + (m : ℝ) * 100 * 99)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = 2 * (m : ℝ) ^ 2 + (m : ℝ) * 100 * 99 := Real.sq_sqrt (by positivity)
  have hm_real : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlo_iff :
      Real.sqrt (200 - 2 * (m : ℝ) + 2 * S) ≤ (k : ℝ) ↔
        4 * (2 * m ^ 2 + 9900 * m) ≤ (k ^ 2 + 2 * m - 200) ^ 2 := by
    rw [Real.sqrt_le_iff]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h4S_cast :
        ((4 * (2 * m ^ 2 + 9900 * m) : ℕ) : ℝ) = 4 * S ^ 2 := by
      rw [hS_sq]
      push_cast
      ring
    have hshift_cast :
        (((k ^ 2 + 2 * m - 200) ^ 2 : ℕ) : ℝ) = ((k : ℝ) ^ 2 + 2 * (m : ℝ) - 200) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_sub (by omega : 200 ≤ k ^ 2 + 2 * m)]
      push_cast
      ring
    constructor
    · rintro ⟨_, hsq⟩
      have h2S : 2 * S ≤ (k : ℝ) ^ 2 + 2 * (m : ℝ) - 200 := by linarith
      have h4S_le : 4 * S ^ 2 ≤ ((k : ℝ) ^ 2 + 2 * (m : ℝ) - 200) ^ 2 := by
        have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * S) h2S 2
        linarith
      have hcast_le :
          ((4 * (2 * m ^ 2 + 9900 * m) : ℕ) : ℝ) ≤ (((k ^ 2 + 2 * m - 200) ^ 2 : ℕ) : ℝ) := by
        rw [h4S_cast, hshift_cast]
        exact h4S_le
      exact Nat.cast_le.mp hcast_le
    · intro hnat
      refine ⟨hk_nn, ?_⟩
      have hcast_le :
          ((4 * (2 * m ^ 2 + 9900 * m) : ℕ) : ℝ) ≤ (((k ^ 2 + 2 * m - 200) ^ 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      rw [h4S_cast, hshift_cast] at hcast_le
      have hshift_nn : 0 ≤ (k : ℝ) ^ 2 + 2 * (m : ℝ) - 200 := by
        have hk2_nn : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
        linarith
      have h2S_sq : (2 * S) ^ 2 ≤ ((k : ℝ) ^ 2 + 2 * (m : ℝ) - 200) ^ 2 := by
        calc
          (2 * S) ^ 2 = 4 * S ^ 2 := by ring
          _ ≤ ((k : ℝ) ^ 2 + 2 * (m : ℝ) - 200) ^ 2 := hcast_le
      have h2S : 2 * S ≤ (k : ℝ) ^ 2 + 2 * (m : ℝ) - 200 := le_of_sq_le_sq hshift_nn h2S_sq
      linarith
  have hhi_iff :
      (k : ℝ) ≤ 1 + 8 * (m : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (m : ℝ) / 100 ↔
        990000 * k ≤ 990000 + 8 * m ^ 2 + 39600 * m := by
    have hmul :
        (k : ℝ) ≤ 1 + 8 * (m : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (m : ℝ) / 100 ↔
          ((990000 * k : ℕ) : ℝ) ≤
            990000 * (1 + 8 * (m : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (m : ℝ) / 100) := by
      rw [Nat.cast_mul, show ((990000 : ℕ) : ℝ) = 990000 by norm_num]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hrhs :
        990000 * (1 + 8 * (m : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (m : ℝ) / 100) =
          ((990000 + 8 * m ^ 2 + 39600 * m : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hmul, hrhs, Nat.cast_le]
  rw [hlo_iff, hhi_iff]
  constructor
  · rintro ⟨hk100, hlo_k, hhi_k⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt_min
      have hk_le_pred : k ≤ k_min - 1 := by omega
      have hsq_le : k ^ 2 ≤ (k_min - 1) ^ 2 := Nat.pow_le_pow_left hk_le_pred 2
      have hsub_le : k ^ 2 + 2 * m - 200 ≤ (k_min - 1) ^ 2 + 2 * m - 200 := by omega
      have hpow_le : (k ^ 2 + 2 * m - 200) ^ 2 ≤ ((k_min - 1) ^ 2 + 2 * m - 200) ^ 2 :=
        Nat.pow_le_pow_left hsub_le 2
      omega
    · rcases hhi_lt with rfl | hlt_succ
      · exact hk100
      · omega
  · rintro ⟨hge_min, hle_max⟩
    refine ⟨by omega, ?_, by omega⟩
    have hsq_ge : k_min ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hge_min 2
    have hsub_ge : k_min ^ 2 + 2 * m - 200 ≤ k ^ 2 + 2 * m - 200 := by omega
    exact hlo_le.trans (Nat.pow_le_pow_left hsub_ge 2)

private lemma dense_table_fin_hundred_bounds {m k_min k_max : ℕ}
    (hmem : (m, k_min, k_max) ∈
      ({(1500, 78, 79), (1600, 79, 85), (1700, 80, 92), (1800, 81, 99),
        (1900, 82, 100), (2000, 83, 100)} : Finset (ℕ × ℕ × ℕ))) :
    1500 ≤ m ∧ m ≤ 2000 ∧ 78 ≤ k_min ∧ k_min ≤ 83 ∧ k_min ≤ k_max ∧ k_max ≤ 100 ∧
      ((k_min - 1) ^ 2 + 2 * m - 200) ^ 2 < 4 * (2 * m ^ 2 + 9900 * m) ∧
      4 * (2 * m ^ 2 + 9900 * m) ≤ (k_min ^ 2 + 2 * m - 200) ^ 2 ∧
      990000 * k_max ≤ 990000 + 8 * m ^ 2 + 39600 * m ∧
      (k_max = 100 ∨ 990000 + 8 * m ^ 2 + 39600 * m < 990000 * (k_max + 1)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num

/-- Exact integer `k`-interval characterization across the six exact rows
`(m, k_min, k_max) ∈ {(1500, 78, 79), (1600, 79, 85), (1700, 80, 92), (1800, 81, 99),
(1900, 82, 100), (2000, 83, 100)}` of the `100`-vertex dense-regime table. -/
theorem dense_table_fin_hundred_interval_iff {m k_min k_max k : ℕ}
    (hmem : (m, k_min, k_max) ∈
      ({(1500, 78, 79), (1600, 79, 85), (1700, 80, 92), (1800, 81, 99),
        (1900, 82, 100), (2000, 83, 100)} : Finset (ℕ × ℕ × ℕ))) :
    (k ≤ 100 ∧
      Real.sqrt
        (200 - 2 * (m : ℝ) +
          2 * Real.sqrt (2 * (m : ℝ) ^ 2 + (m : ℝ) * 100 * 99)) ≤ (k : ℝ) ∧
      (k : ℝ) ≤ 1 + 8 * (m : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (m : ℝ) / 100) ↔
      k_min ≤ k ∧ k ≤ k_max := by
  obtain ⟨hm1500, _, hk78, _, _, hk100, hlo_lt, hlo_le, hhi_le, hhi_lt⟩ :=
    dense_table_fin_hundred_bounds hmem
  exact sqrt_fin_hundred_interval_iff (by omega) (by omega) hk100 hlo_lt hlo_le hhi_le hhi_lt

private lemma graph_fin_hundred_interval_congr
    (G : SimpleGraph (Fin 100)) [DecidableRel G.Adj] {m : ℕ} (hm : #G.edgeFinset = m) (k : ℕ) :
    (k ≤ Fintype.card (Fin 100) ∧
      Real.sqrt
        (2 * (Fintype.card (Fin 100) : ℝ) - 2 * (#G.edgeFinset : ℝ) +
          2 * Real.sqrt
            (2 * (#G.edgeFinset : ℝ) ^ 2 +
              (#G.edgeFinset : ℝ) * (Fintype.card (Fin 100) : ℝ) *
                ((Fintype.card (Fin 100) : ℝ) - 1))) ≤ (k : ℝ) ∧
      (k : ℝ) ≤
        1 + 8 * (#G.edgeFinset : ℝ) ^ 2 /
            ((Fintype.card (Fin 100) : ℝ) ^ 2 * ((Fintype.card (Fin 100) : ℝ) - 1)) +
          4 * (#G.edgeFinset : ℝ) / (Fintype.card (Fin 100) : ℝ)) ↔
    (k ≤ 100 ∧
      Real.sqrt
        (200 - 2 * (m : ℝ) +
          2 * Real.sqrt (2 * (m : ℝ) ^ 2 + (m : ℝ) * 100 * 99)) ≤ (k : ℝ) ∧
      (k : ℝ) ≤ 1 + 8 * (m : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (m : ℝ) / 100) := by
  rw [hm, Fintype.card_fin]
  have h1 : (2 : ℝ) * ((100 : ℕ) : ℝ) = 200 := by norm_num
  have h2 : (((100 : ℕ) : ℝ) - 1) = 99 := by norm_num
  have h3 : ((100 : ℕ) : ℝ) = 100 := by norm_num
  rw [h1, h2, h3]

/-- Graph-level `k`-interval equivalence and Brouwer-bound verification on `SimpleGraph (Fin 100)`
across all six rows `(m, k_min, k_max)` in
`{(1500, 78, 79), (1600, 79, 85), (1700, 80, 92), (1800, 81, 99), (1900, 82, 100),
(2000, 83, 100)}`. -/
theorem satisfiesBrouwerBound_fin_hundred_of_dense_table {m k_min k_max : ℕ}
    (hmem : (m, k_min, k_max) ∈
      ({(1500, 78, 79), (1600, 79, 85), (1700, 80, 92), (1800, 81, 99),
        (1900, 82, 100), (2000, 83, 100)} : Finset (ℕ × ℕ × ℕ)))
    (G : SimpleGraph (Fin 100)) [DecidableRel G.Adj] (hm : #G.edgeFinset = m) :
    (∀ k : ℕ,
      (k ≤ Fintype.card (Fin 100) ∧
        Real.sqrt
          (2 * (Fintype.card (Fin 100) : ℝ) - 2 * (#G.edgeFinset : ℝ) +
            2 * Real.sqrt
               (2 * (#G.edgeFinset : ℝ) ^ 2 +
                 (#G.edgeFinset : ℝ) * (Fintype.card (Fin 100) : ℝ) *
                   ((Fintype.card (Fin 100) : ℝ) - 1))) ≤ (k : ℝ) ∧
        (k : ℝ) ≤
          1 + 8 * (#G.edgeFinset : ℝ) ^ 2 /
              ((Fintype.card (Fin 100) : ℝ) ^ 2 * ((Fintype.card (Fin 100) : ℝ) - 1)) +
            4 * (#G.edgeFinset : ℝ) / (Fintype.card (Fin 100) : ℝ)) ↔
        k_min ≤ k ∧ k ≤ k_max) ∧
    (∀ k : ℕ, k_min ≤ k → k ≤ k_max → G.SatisfiesBrouwerBound k) := by
  have hiff : ∀ k : ℕ,
      (k ≤ Fintype.card (Fin 100) ∧
        Real.sqrt
          (2 * (Fintype.card (Fin 100) : ℝ) - 2 * (#G.edgeFinset : ℝ) +
            2 * Real.sqrt
              (2 * (#G.edgeFinset : ℝ) ^ 2 +
                (#G.edgeFinset : ℝ) * (Fintype.card (Fin 100) : ℝ) *
                  ((Fintype.card (Fin 100) : ℝ) - 1))) ≤ (k : ℝ) ∧
        (k : ℝ) ≤
          1 + 8 * (#G.edgeFinset : ℝ) ^ 2 /
              ((Fintype.card (Fin 100) : ℝ) ^ 2 * ((Fintype.card (Fin 100) : ℝ) - 1)) +
            4 * (#G.edgeFinset : ℝ) / (Fintype.card (Fin 100) : ℝ)) ↔
        k_min ≤ k ∧ k ≤ k_max := fun k ↦
    (graph_fin_hundred_interval_congr G hm k).trans (dense_table_fin_hundred_interval_iff hmem)
  refine ⟨hiff, fun k hk_min hk_max ↦ ?_⟩
  obtain ⟨hkn, hk_lo, hk_hi⟩ := (hiff k).mpr ⟨hk_min, hk_max⟩
  exact satisfiesBrouwerBound_of_sqrt_interval G (by decide : 2 ≤ Fintype.card (Fin 100))
    hkn hk_lo hk_hi

/-- Explicit numerical witness at `n = 100`, `m = 2100`, `k = 83`: the dense-regime lower endpoint
is strictly less than `83` (`L(100, 2100) ≈ 82.9639 < 83`), while `83` lies below the upper
endpoint (`83 ≤ 1327 / 11 ≈ 120.6364`). -/
theorem dense_interval_fin_hundred_2100_mem_83 :
    Real.sqrt (200 - 2 * 2100 + 2 * Real.sqrt (2 * 2100 ^ 2 + 2100 * 100 * 99)) < 83 ∧
      (83 : ℝ) ≤ 1 + 8 * (2100 : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (2100 : ℝ) / 100 := by
  refine ⟨?_, by norm_num⟩
  set S : ℝ := Real.sqrt (2 * 2100 ^ 2 + 2100 * 100 * 99)
  have hS_sq : S ^ 2 = 2 * 2100 ^ 2 + 2100 * 100 * 99 := Real.sq_sqrt (by norm_num)
  have h4S : 4 * S ^ 2 < ((83 : ℝ) ^ 2 + 2 * 2100 - 200) ^ 2 := by
    rw [hS_sq]; norm_num
  have h2S : 2 * S < (83 : ℝ) ^ 2 + 2 * 2100 - 200 := by nlinarith
  have hrad_nn : 0 ≤ 200 - 2 * 2100 + 2 * S := by
    have hS_ge : (2100 : ℝ) ≤ S := le_sqrt_of_sq_le (by norm_num) (by norm_num)
    linarith
  exact sqrt_lt_of_lt_sq hrad_nn (by norm_num) (by linarith)

/-- Disproof of the unadjusted `[84, 100]` characterization at `n = 100`, `m = 2100`: the set of
natural numbers `k ≤ 100` in the dense-regime interval at `m = 2100` is not `[84, 100]`, because
`k = 83` already belongs to the interval. -/
theorem not_dense_interval_fin_hundred_2100_iff_84 :
    ¬ (∀ k : ℕ,
      (k ≤ 100 ∧
        Real.sqrt
          (200 - 2 * (2100 : ℝ) +
            2 * Real.sqrt (2 * (2100 : ℝ) ^ 2 + (2100 : ℝ) * 100 * 99)) ≤ (k : ℝ) ∧
        (k : ℝ) ≤ 1 + 8 * (2100 : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (2100 : ℝ) / 100) ↔
        (84 ≤ k ∧ k ≤ 100)) := by
  intro h
  obtain ⟨hlo83, hhi83⟩ := dense_interval_fin_hundred_2100_mem_83
  have h84 : 84 ≤ 83 ∧ 83 ≤ 100 :=
    (h 83).mp ⟨by omega, by simpa using hlo83.le, by simpa using hhi83⟩
  omega

/-- Sharp corrected integer `k`-interval characterization at `n = 100`, `m = 2100`: a natural
number `k` satisfies `k ≤ 100` and lies in the dense-regime interval at `m = 2100` if and only if
`83 ≤ k ≤ 100`. -/
theorem dense_interval_fin_hundred_2100_iff_83 :
    ∀ k : ℕ,
      (k ≤ 100 ∧
        Real.sqrt
          (200 - 2 * (2100 : ℝ) +
            2 * Real.sqrt (2 * (2100 : ℝ) ^ 2 + (2100 : ℝ) * 100 * 99)) ≤ (k : ℝ) ∧
        (k : ℝ) ≤ 1 + 8 * (2100 : ℝ) ^ 2 / (100 ^ 2 * 99) + 4 * (2100 : ℝ) / 100) ↔
        (83 ≤ k ∧ k ≤ 100) := fun k ↦ by
  simpa using sqrt_fin_hundred_interval_iff (m := 2100) (k_min := 83) (k_max := 100) (k := k)
    (by omega) (by omega) le_rfl (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)

/-- For every simple graph `G` on `Fin 100` with `#G.edgeFinset = 2100` and every natural number
`k` satisfying `83 ≤ k ≤ 100`, Brouwer's bound `G.SatisfiesBrouwerBound k` holds. -/
theorem satisfiesBrouwerBound_fin_hundred_2100
    (G : SimpleGraph (Fin 100)) [DecidableRel G.Adj] (hm : #G.edgeFinset = 2100)
    {k : ℕ} (hk_lo : 83 ≤ k) (hk_hi : k ≤ 100) :
    G.SatisfiesBrouwerBound k := by
  have hmem :
      k ≤ Fintype.card (Fin 100) ∧
        Real.sqrt
          (2 * (Fintype.card (Fin 100) : ℝ) - 2 * (#G.edgeFinset : ℝ) +
            2 * Real.sqrt
              (2 * (#G.edgeFinset : ℝ) ^ 2 +
                (#G.edgeFinset : ℝ) * (Fintype.card (Fin 100) : ℝ) *
                  ((Fintype.card (Fin 100) : ℝ) - 1))) ≤ (k : ℝ) ∧
        (k : ℝ) ≤
          1 + 8 * (#G.edgeFinset : ℝ) ^ 2 /
              ((Fintype.card (Fin 100) : ℝ) ^ 2 * ((Fintype.card (Fin 100) : ℝ) - 1)) +
            4 * (#G.edgeFinset : ℝ) / (Fintype.card (Fin 100) : ℝ) := by
    rw [graph_fin_hundred_interval_congr G hm k]
    simpa using (dense_interval_fin_hundred_2100_iff_83 k).mpr ⟨hk_lo, hk_hi⟩
  exact satisfiesBrouwerBound_of_sqrt_interval G (by decide : 2 ≤ Fintype.card (Fin 100))
    hmem.1 hmem.2.1 hmem.2.2

end HundredVertexDenseTableAndErratum

/-! ### 2. Joint Intended-Domain Non-Vacuity and Regime-Extension Witnesses -/

section NonVacuityAndRegimeExtension

/-- Joint intended-domain non-vacuity witness across all seven `100`-vertex dense-regime rows
`(m, k_min, k_max) ∈ {(1500, 78, 79), (1600, 79, 85), (1700, 80, 92), (1800, 81, 99),
(1900, 82, 100), (2000, 83, 100), (2100, 83, 100)}`: constructs a connected, non-edgeless,
non-complete, non-star graph `G : SimpleGraph (Fin 100)` with `#G.edgeFinset = m` satisfying the
strict dense-regime interval inequality and `G.SatisfiesBrouwerBound k` for all
`k_min ≤ k ≤ k_max` (including interior indices `78 ≤ k_min ≤ 83 < 97`). -/
theorem exists_connected_nondeg_fin_hundred_dense_table_witness {m k_min k_max : ℕ}
    (hmem : (m, k_min, k_max) ∈
      ({(1500, 78, 79), (1600, 79, 85), (1700, 80, 92), (1800, 81, 99),
        (1900, 82, 100), (2000, 83, 100), (2100, 83, 100)} : Finset (ℕ × ℕ × ℕ))) :
    ∃ (G : SimpleGraph (Fin 100)) (_ : DecidableRel G.Adj),
      G.Connected ∧
      #G.edgeFinset = m ∧
      G ≠ ⊥ ∧
      G ≠ ⊤ ∧
      (∀ r : Fin 100, G ≠ starGraph r) ∧
      Real.sqrt
          (2 * (Fintype.card (Fin 100) : ℝ) - 2 * (#G.edgeFinset : ℝ) +
            2 * Real.sqrt
              (2 * (#G.edgeFinset : ℝ) ^ 2 +
                (#G.edgeFinset : ℝ) * (Fintype.card (Fin 100) : ℝ) *
                  ((Fintype.card (Fin 100) : ℝ) - 1))) <
        1 + 8 * (#G.edgeFinset : ℝ) ^ 2 /
            ((Fintype.card (Fin 100) : ℝ) ^ 2 * ((Fintype.card (Fin 100) : ℝ) - 1)) +
          4 * (#G.edgeFinset : ℝ) / (Fintype.card (Fin 100) : ℝ) ∧
      78 ≤ k_min ∧ k_min ≤ 83 ∧ k_min ≤ k_max ∧ k_max ≤ 100 ∧
      (∀ k : ℕ, k_min ≤ k → k ≤ k_max → G.SatisfiesBrouwerBound k) := by
  have hch : (100 : ℕ).choose 2 = 4950 := by decide
  have hcases :
      (m, k_min, k_max) ∈
          ({(1500, 78, 79), (1600, 79, 85), (1700, 80, 92), (1800, 81, 99),
            (1900, 82, 100), (2000, 83, 100)} : Finset (ℕ × ℕ × ℕ)) ∨
        (m = 2100 ∧ k_min = 83 ∧ k_max = 100) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (Or.inl h2))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6)))))
    · simp only [Prod.mk.injEq] at h7
      exact Or.inr h7
  have hbounds : 1500 ≤ m ∧ m ≤ 2100 ∧ 78 ≤ k_min ∧ k_min ≤ 83 ∧ k_min ≤ k_max ∧ k_max ≤ 100 := by
    rcases hcases with hmem6 | ⟨rfl, rfl, rfl⟩
    · obtain ⟨hm1, hm2, hk1, hk2, hk3, hk4, _, _, _, _⟩ := dense_table_fin_hundred_bounds hmem6
      exact ⟨hm1, by omega, hk1, hk2, hk3, hk4⟩
    · omega
  obtain ⟨G, instG, hconn, hm, hbot, htop, hstar⟩ :=
    exists_connected_nondeg_simpleGraph_fin_card_edgeFinset (n := 100) (m := m)
      (by omega) (by omega) (by omega)
  have hbrouwer : ∀ k : ℕ, k_min ≤ k → k ≤ k_max → G.SatisfiesBrouwerBound k := by
    rcases hcases with hmem6 | ⟨rfl, rfl, rfl⟩
    · exact (satisfiesBrouwerBound_fin_hundred_of_dense_table hmem6 G hm).2
    · exact fun k hk_lo hk_hi ↦ satisfiesBrouwerBound_fin_hundred_2100 G hm hk_lo hk_hi
  exact ⟨G, instG, hconn, hm, hbot, htop, hstar,
    (sqrt_lower_lt_upper_fin_hundred_iff G).mpr (by omega),
    hbounds.2.2.1, hbounds.2.2.2.1, hbounds.2.2.2.2.1, hbounds.2.2.2.2.2, hbrouwer⟩

/-- Graph-level witness for the `m = 2100` rounding discrepancy on a connected, non-edgeless,
non-complete, non-star graph `G : SimpleGraph (Fin 100)` with `#G.edgeFinset = 2100`: `G` satisfies
the strict dense-regime endpoint hypothesis, `k = 83` already lies in the dense-regime interval for
`G` (refuting `[84, 100]` as the exact integer characterization on `G`), the exact integer interval
is `[83, 100]`, and `G.SatisfiesBrouwerBound k` holds for every `83 ≤ k ≤ 100`. -/
theorem exists_connected_nondeg_fin_hundred_2100_erratum_witness :
    ∃ (G : SimpleGraph (Fin 100)) (_ : DecidableRel G.Adj),
      G.Connected ∧
      #G.edgeFinset = 2100 ∧
      G ≠ ⊥ ∧
      G ≠ ⊤ ∧
      (∀ r : Fin 100, G ≠ starGraph r) ∧
      Real.sqrt
          (2 * (Fintype.card (Fin 100) : ℝ) - 2 * (#G.edgeFinset : ℝ) +
            2 * Real.sqrt
              (2 * (#G.edgeFinset : ℝ) ^ 2 +
                (#G.edgeFinset : ℝ) * (Fintype.card (Fin 100) : ℝ) *
                  ((Fintype.card (Fin 100) : ℝ) - 1))) <
        1 + 8 * (#G.edgeFinset : ℝ) ^ 2 /
            ((Fintype.card (Fin 100) : ℝ) ^ 2 * ((Fintype.card (Fin 100) : ℝ) - 1)) +
          4 * (#G.edgeFinset : ℝ) / (Fintype.card (Fin 100) : ℝ) ∧
      ¬ (∀ k : ℕ,
        (k ≤ Fintype.card (Fin 100) ∧
          Real.sqrt
            (2 * (Fintype.card (Fin 100) : ℝ) - 2 * (#G.edgeFinset : ℝ) +
              2 * Real.sqrt
                (2 * (#G.edgeFinset : ℝ) ^ 2 +
                  (#G.edgeFinset : ℝ) * (Fintype.card (Fin 100) : ℝ) *
                    ((Fintype.card (Fin 100) : ℝ) - 1))) ≤ (k : ℝ) ∧
          (k : ℝ) ≤
            1 + 8 * (#G.edgeFinset : ℝ) ^ 2 /
                ((Fintype.card (Fin 100) : ℝ) ^ 2 * ((Fintype.card (Fin 100) : ℝ) - 1)) +
              4 * (#G.edgeFinset : ℝ) / (Fintype.card (Fin 100) : ℝ)) ↔
          (84 ≤ k ∧ k ≤ 100)) ∧
      (∀ k : ℕ,
        (k ≤ Fintype.card (Fin 100) ∧
          Real.sqrt
            (2 * (Fintype.card (Fin 100) : ℝ) - 2 * (#G.edgeFinset : ℝ) +
              2 * Real.sqrt
                (2 * (#G.edgeFinset : ℝ) ^ 2 +
                  (#G.edgeFinset : ℝ) * (Fintype.card (Fin 100) : ℝ) *
                    ((Fintype.card (Fin 100) : ℝ) - 1))) ≤ (k : ℝ) ∧
          (k : ℝ) ≤
            1 + 8 * (#G.edgeFinset : ℝ) ^ 2 /
                ((Fintype.card (Fin 100) : ℝ) ^ 2 * ((Fintype.card (Fin 100) : ℝ) - 1)) +
              4 * (#G.edgeFinset : ℝ) / (Fintype.card (Fin 100) : ℝ)) ↔
          (83 ≤ k ∧ k ≤ 100)) ∧
      (∀ k : ℕ, 83 ≤ k → k ≤ 100 → G.SatisfiesBrouwerBound k) := by
  have hmem :
      ((2100 : ℕ), (83 : ℕ), (100 : ℕ)) ∈
        ({(1500, 78, 79), (1600, 79, 85), (1700, 80, 92), (1800, 81, 99),
          (1900, 82, 100), (2000, 83, 100), (2100, 83, 100)} : Finset (ℕ × ℕ × ℕ)) := by
    simp
  obtain ⟨G, instG, hconn, hm, hbot, htop, hstar, hlt, _, _, _, _, hbrouwer⟩ :=
    exists_connected_nondeg_fin_hundred_dense_table_witness hmem
  refine ⟨G, instG, hconn, hm, hbot, htop, hstar, hlt, ?_, ?_, hbrouwer⟩
  · intro h84
    exact not_dense_interval_fin_hundred_2100_iff_84 fun k ↦
      (graph_fin_hundred_interval_congr G hm k).symm.trans (h84 k)
  · intro k
    exact (graph_fin_hundred_interval_congr G hm k).trans (dense_interval_fin_hundred_2100_iff_83 k)

/-- Regime-extension witness on `SimpleGraph (Fin 100)`: constructs a connected, non-edgeless,
non-complete, non-star graph `G` with `#G.edgeFinset = 2000` that lies strictly outside the
sparse-regime edge-count bound `|E(G)| ≤ (\sqrt{3} - 1) / 4 * (|V| - 1) * |V|`, yet satisfies the
strict dense-regime interval condition and `G.SatisfiesBrouwerBound k` for every `83 ≤ k ≤ 100`. -/
theorem exists_connected_nondeg_fin_hundred_beyond_sparse_regime :
    ∃ (G : SimpleGraph (Fin 100)) (_ : DecidableRel G.Adj),
      G.Connected ∧
      #G.edgeFinset = 2000 ∧
      G ≠ ⊥ ∧
      G ≠ ⊤ ∧
      (∀ r : Fin 100, G ≠ starGraph r) ∧
      ¬ ((#G.edgeFinset : ℝ) ≤
          (Real.sqrt 3 - 1) / 4 *
            ((Fintype.card (Fin 100) : ℝ) - 1) * (Fintype.card (Fin 100) : ℝ)) ∧
      Real.sqrt
          (2 * (Fintype.card (Fin 100) : ℝ) - 2 * (#G.edgeFinset : ℝ) +
            2 * Real.sqrt
              (2 * (#G.edgeFinset : ℝ) ^ 2 +
                (#G.edgeFinset : ℝ) * (Fintype.card (Fin 100) : ℝ) *
                  ((Fintype.card (Fin 100) : ℝ) - 1))) <
        1 + 8 * (#G.edgeFinset : ℝ) ^ 2 /
            ((Fintype.card (Fin 100) : ℝ) ^ 2 * ((Fintype.card (Fin 100) : ℝ) - 1)) +
          4 * (#G.edgeFinset : ℝ) / (Fintype.card (Fin 100) : ℝ) ∧
      (∀ k : ℕ, 83 ≤ k → k ≤ 100 → G.SatisfiesBrouwerBound k) := by
  have hmem :
      ((2000 : ℕ), (83 : ℕ), (100 : ℕ)) ∈
        ({(1500, 78, 79), (1600, 79, 85), (1700, 80, 92), (1800, 81, 99),
          (1900, 82, 100), (2000, 83, 100), (2100, 83, 100)} : Finset (ℕ × ℕ × ℕ)) := by
    simp
  obtain ⟨G, instG, hconn, hm, hbot, htop, hstar, hlt, _, _, _, _, hbrouwer⟩ :=
    exists_connected_nondeg_fin_hundred_dense_table_witness hmem
  refine ⟨G, instG, hconn, hm, hbot, htop, hstar, ?_, hlt, hbrouwer⟩
  intro hsparse
  rw [hm, Fintype.card_fin] at hsparse
  have hlin : (4475 : ℝ) ≤ 2475 * Real.sqrt 3 := by
    norm_num at hsparse
    linarith
  have hsq : (4475 : ℝ) ^ 2 ≤ (2475 * Real.sqrt 3) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hlin 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end NonVacuityAndRegimeExtension

end Papers.arxiv_2412_12952
