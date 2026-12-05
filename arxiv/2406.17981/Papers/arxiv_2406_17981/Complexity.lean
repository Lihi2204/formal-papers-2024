/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Siron, Sean Molesky, "A Split
   Fast Fourier Transform Algorithm for Block Toeplitz Matrix-Vector Multiplication",
   arXiv:2406.17981 (v1), https://arxiv.org/abs/2406.17981. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Operational Complexity and Peak Memory Usage of Split-FFT Block Toeplitz Multiplication

Analytic operational complexity, peak memory consumption, asymptotic speed-up ratios as
`n → ∞`, and Table I rational benchmarks for the split-FFT block Toeplitz matrix-vector
multiplication algorithm compared with standard multilevel circulant embedding.

## Main declarations

- `Papers.arxiv_2406_17981.tensorSize`: total vector size `s = n ^ d`.
- `Papers.arxiv_2406_17981.embedComplexity`: standard circulant-embedding operation count
  `C_embed(n, d) = 2 ^ (d + 1) * s * logb 2 (2 ^ d * s) + 2 ^ d * s`.
- `Papers.arxiv_2406_17981.splitComplexitySum` and `splitComplexity`: split-FFT operation count
  and its closed-form evaluation `2 * (2 ^ d - 1) * s * (2 * logb 2 n + 1) + 2 ^ d * s`.
- `Papers.arxiv_2406_17981.complexityRatio` and `asymptoticComplexityRatio`: ratio
  `R_c(n, d) = C_embed / C_split` and its limit `d / (2 - 2 ^ (1 - (d : ℤ)))` as `n → ∞`.
- `Papers.arxiv_2406_17981.memoryRatio` and `symmetricMemoryRatio`: general peak memory ratio
  `R_m(d) = 2 / ((d + 1) * 2 ^ (-(d : ℤ)) + 1)` and symmetric/skew-symmetric peak memory ratio
  `R_{m,sym}(d) = (2 ^ d + 1) / (d + 2)`.
- `Papers.arxiv_2406_17981.errata_eq408_counterexample`: counterexample at `n = 2, d = 1` to
  the simplified intermediate ratio expression in Eq. (1) omitting factors of `2`.

## Source correspondence

- `toeMul.tex` (`arXiv:2406.17981v1`, Section II.C,
  lines 383–480; Section IV, lines 509–511):
  - Section II.C (unnumbered display, line 390): `embedComplexity`.
  - Section II.C (unnumbered display, lines 397–399): `splitComplexitySum_eq_splitComplexity`.
  - Section II.C, Eq. (1) & line 411: `complexityRatio_eq`, `tendsto_complexityRatio_atTop`,
    `errata_eq408_counterexample`.
  - Section II.C, Eq. (2): `embedMemory_div_splitMemory`.
  - Section II.C, Eq. (3): `symmetricMemory_div_eq`.
  - Table I (lines 465–480) & Section IV (`d = 3`, lines 510–511): `table_d2_values`,
    `table_d3_values`, `table_d4_values`, `table_d5_values`, `table_d6_values`.
-/

public section

open scoped BigOperators
open Filter Topology Real

namespace Papers.arxiv_2406_17981

/-! ### 1. Operational complexity and asymptotic ratio -/

/-- Total number of entries `s = n ^ d` of a `d`-dimensional vector with side length `n`. -/
def tensorSize (n d : ℕ) : ℝ := (n : ℝ) ^ d

theorem tensorSize_def (n d : ℕ) : tensorSize n d = (n : ℝ) ^ d := by
  unfold tensorSize; rfl

lemma tensorSize_pos {n : ℕ} (hn : 0 < n) (d : ℕ) : 0 < tensorSize n d := by
  unfold tensorSize; exact pow_pos (Nat.cast_pos.mpr hn) d

/-- Operational complexity `C_embed(n, d)` of standard multilevel circulant embedding:
`2 ^ (d + 1) * s * log₂(2 ^ d * s) + 2 ^ d * s` with `s = n ^ d`. -/
noncomputable def embedComplexity (n d : ℕ) : ℝ :=
  (2 : ℝ) ^ (d + 1) * tensorSize n d * Real.logb 2 ((2 : ℝ) ^ d * tensorSize n d) +
    (2 : ℝ) ^ d * tensorSize n d

theorem embedComplexity_def (n d : ℕ) :
    embedComplexity n d =
      (2 : ℝ) ^ (d + 1) * tensorSize n d * Real.logb 2 ((2 : ℝ) ^ d * tensorSize n d) +
        (2 : ℝ) ^ d * tensorSize n d := by
  unfold embedComplexity; rfl

/-- Level-by-level operational complexity sum `C_split(n, d)` of Algorithm 1:
`2 * ∑ l ∈ Icc 1 d, 2 ^ l * s * log₂(n) + 2 ^ d * s + 2 * ∑ l ∈ range d, 2 ^ l * s`. -/
noncomputable def splitComplexitySum (n d : ℕ) : ℝ :=
  2 * ∑ l ∈ Finset.Icc 1 d, (2 : ℝ) ^ l * tensorSize n d * Real.logb 2 n +
    (2 : ℝ) ^ d * tensorSize n d +
    2 * ∑ l ∈ Finset.range d, (2 : ℝ) ^ l * tensorSize n d

/-- Closed-form operational complexity `C_split(n, d)` of Algorithm 1:
`2 * (2 ^ d - 1) * s * (2 * log₂(n) + 1) + 2 ^ d * s`. -/
noncomputable def splitComplexity (n d : ℕ) : ℝ :=
  2 * ((2 : ℝ) ^ d - 1) * tensorSize n d * (2 * Real.logb 2 n + 1) +
    (2 : ℝ) ^ d * tensorSize n d

theorem splitComplexity_def (n d : ℕ) :
    splitComplexity n d =
      2 * ((2 : ℝ) ^ d - 1) * tensorSize n d * (2 * Real.logb 2 n + 1) +
        (2 : ℝ) ^ d * tensorSize n d := by
  unfold splitComplexity; rfl

private lemma geom_two_range (d : ℕ) :
    ∑ l ∈ Finset.range d, (2 : ℝ) ^ l = (2 : ℝ) ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma geom_two_Icc_one (d : ℕ) :
    ∑ l ∈ Finset.Icc 1 d, (2 : ℝ) ^ l = 2 * ((2 : ℝ) ^ d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : d + 1 ∉ Finset.Icc 1 d := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, ih, pow_succ]
    ring

/-- The level-by-level operation sum `splitComplexitySum n d` simplifies to the closed form
`splitComplexity n d`. -/
theorem splitComplexitySum_eq_splitComplexity (n d : ℕ) :
    splitComplexitySum n d = splitComplexity n d := by
  unfold splitComplexitySum splitComplexity
  have h1 : ∑ l ∈ Finset.Icc 1 d, (2 : ℝ) ^ l * tensorSize n d * Real.logb 2 n =
      (∑ l ∈ Finset.Icc 1 d, (2 : ℝ) ^ l) * (tensorSize n d * Real.logb 2 n) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have h2 : ∑ l ∈ Finset.range d, (2 : ℝ) ^ l * tensorSize n d =
      (∑ l ∈ Finset.range d, (2 : ℝ) ^ l) * tensorSize n d := by
    rw [Finset.sum_mul]
  rw [h1, h2, geom_two_Icc_one, geom_two_range]
  ring

/-- Operational complexity ratio `R_c(n, d) = C_embed(n, d) / C_split(n, d)`. -/
noncomputable def complexityRatio (n d : ℕ) : ℝ :=
  embedComplexity n d / splitComplexity n d

/-- Asymptotic operational complexity speed-up factor `d / (2 - 2 ^ (1 - d))` as `n → ∞`. -/
noncomputable def asymptoticComplexityRatio (d : ℕ) : ℝ :=
  (d : ℝ) / (2 - (2 : ℝ) ^ (1 - (d : ℤ)))

theorem asymptoticComplexityRatio_def (d : ℕ) :
    asymptoticComplexityRatio d = (d : ℝ) / (2 - (2 : ℝ) ^ (1 - (d : ℤ))) := by
  unfold asymptoticComplexityRatio; rfl

/-- Exact reduced form of `complexityRatio n d` after dividing numerator and denominator by
`2 ^ d * n ^ d` (valid for `n ≥ 1` and `d ≥ 1`). -/
theorem complexityRatio_eq {n d : ℕ} (hn : 1 ≤ n) (_hd : 1 ≤ d) :
    complexityRatio n d =
      (2 * (d : ℝ) * Real.logb 2 (2 * (n : ℝ)) + 1) /
        (2 * (1 - (2 : ℝ) ^ (-(d : ℤ))) * (2 * Real.logb 2 n + 1) + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < tensorSize n d := tensorSize_pos (by omega) d
  have h2d_ne : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  have hs_ne : tensorSize n d ≠ 0 := hs_pos.ne'
  have hcommon_ne : (2 : ℝ) ^ d * tensorSize n d ≠ 0 := mul_ne_zero h2d_ne hs_ne
  have hlog_prod : Real.logb 2 ((2 : ℝ) ^ d * tensorSize n d) =
      (d : ℝ) * Real.logb 2 (2 * (n : ℝ)) := by
    rw [tensorSize_def, ← mul_pow, Real.logb_pow]
  have h2d_inv : ((2 : ℝ) ^ d - 1) / (2 : ℝ) ^ d = 1 - (2 : ℝ) ^ (-(d : ℤ)) := by
    rw [sub_div, div_self h2d_ne, one_div, ← zpow_natCast, ← zpow_neg]
  unfold complexityRatio embedComplexity splitComplexity
  rw [hlog_prod]
  have hnum : (2 : ℝ) ^ (d + 1) * tensorSize n d * ((d : ℝ) * Real.logb 2 (2 * (n : ℝ))) +
      (2 : ℝ) ^ d * tensorSize n d =
      ((2 : ℝ) ^ d * tensorSize n d) * (2 * (d : ℝ) * Real.logb 2 (2 * (n : ℝ)) + 1) := by
    rw [pow_succ']
    ring
  have hden : 2 * ((2 : ℝ) ^ d - 1) * tensorSize n d * (2 * Real.logb 2 n + 1) +
      (2 : ℝ) ^ d * tensorSize n d =
      ((2 : ℝ) ^ d * tensorSize n d) *
        (2 * (((2 : ℝ) ^ d - 1) / (2 : ℝ) ^ d) * (2 * Real.logb 2 n + 1) + 1) := by
    field_simp [h2d_ne, hs_ne]
  rw [hnum, hden, mul_div_mul_left _ _ hcommon_ne, h2d_inv]

/-- Counterexample at `n = 2, d = 1` showing that the intermediate formula
`(d * log₂(2n) + 1) / ((1 - 2 ^ (-d)) * (2 * log₂(n) + 1) + 1)` printed in Section II.C,
Eq. (1) (line 408; which omits factors of `2` in numerator and denominator) does not equal
`complexityRatio 2 1 = 5 / 4`. -/
theorem errata_eq408_counterexample :
    complexityRatio 2 1 = 5 / 4 ∧
      ((1 : ℝ) * Real.logb 2 (2 * (2 : ℝ)) + 1) /
        ((1 - (2 : ℝ) ^ (-(1 : ℤ))) * (2 * Real.logb 2 2 + 1) + 1) = 6 / 5 ∧
      complexityRatio 2 1 ≠
        ((1 : ℝ) * Real.logb 2 (2 * (2 : ℝ)) + 1) /
          ((1 - (2 : ℝ) ^ (-(1 : ℤ))) * (2 * Real.logb 2 2 + 1) + 1) := by
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, hlog2]
    norm_num
  have hcr : complexityRatio 2 1 = 5 / 4 := by
    rw [complexityRatio_eq (by omega) (by omega)]
    norm_num [hlog4, hlog2]
  have hbad : ((1 : ℝ) * Real.logb 2 (2 * (2 : ℝ)) + 1) /
      ((1 - (2 : ℝ) ^ (-(1 : ℤ))) * (2 * Real.logb 2 2 + 1) + 1) = 6 / 5 := by
    norm_num [hlog4, hlog2]
  exact ⟨hcr, hbad, by rw [hcr, hbad]; norm_num⟩

/-- As the per-dimension size `n → ∞` (for any fixed dimension `d ≥ 1`), the operational
complexity ratio `R_c(n, d)` converges to `d / (2 - 2 ^ (1 - d))`. -/
theorem tendsto_complexityRatio_atTop {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ complexityRatio n d) atTop (nhds (asymptoticComplexityRatio d)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have htwo_pow_lt : (2 : ℝ) ^ (-(d : ℤ)) < 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by omega))
  have hc_pos : 0 < 1 - (2 : ℝ) ^ (-(d : ℤ)) := sub_pos.mpr htwo_pow_lt
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop := by
    have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hpos_log2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    simpa [Real.logb] using Tendsto.atTop_div_const hpos_log2 hlog_nat
  have hinv_log : Tendsto (fun n : ℕ ↦ (Real.logb 2 (n : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlog_atTop
  have hnum_tendsto :
      Tendsto (fun n : ℕ ↦ 2 * (d : ℝ) * (1 + (Real.logb 2 (n : ℝ))⁻¹) + (Real.logb 2 (n : ℝ))⁻¹)
        atTop (nhds (2 * (d : ℝ))) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + (Real.logb 2 (n : ℝ))⁻¹) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hinv_log
    have h2 := (tendsto_const_nhds (x := 2 * (d : ℝ))).mul h1
    simpa using h2.add hinv_log
  have hden_lim : 4 * (1 - (2 : ℝ) ^ (-(d : ℤ))) ≠ 0 := by linarith
  have hden_tendsto :
      Tendsto (fun n : ℕ ↦ 2 * (1 - (2 : ℝ) ^ (-(d : ℤ))) * (2 + (Real.logb 2 (n : ℝ))⁻¹) +
        (Real.logb 2 (n : ℝ))⁻¹) atTop (nhds (4 * (1 - (2 : ℝ) ^ (-(d : ℤ))))) := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 + (Real.logb 2 (n : ℝ))⁻¹) atTop (nhds (2 + 0)) :=
      tendsto_const_nhds.add hinv_log
    have h2 := (tendsto_const_nhds (x := 2 * (1 - (2 : ℝ) ^ (-(d : ℤ))))).mul h1
    convert h2.add hinv_log using 2
    ring
  have hquot :
      Tendsto (fun n : ℕ ↦
        (2 * (d : ℝ) * (1 + (Real.logb 2 (n : ℝ))⁻¹) + (Real.logb 2 (n : ℝ))⁻¹) /
          (2 * (1 - (2 : ℝ) ^ (-(d : ℤ))) * (2 + (Real.logb 2 (n : ℝ))⁻¹) +
            (Real.logb 2 (n : ℝ))⁻¹))
        atTop (nhds ((2 * (d : ℝ)) / (4 * (1 - (2 : ℝ) ^ (-(d : ℤ)))))) :=
    hnum_tendsto.div hden_tendsto hden_lim
  have hlim_eq :
      (2 * (d : ℝ)) / (4 * (1 - (2 : ℝ) ^ (-(d : ℤ)))) = asymptoticComplexityRatio d := by
    rw [asymptoticComplexityRatio_def]
    have hzpow : 2 * (1 - (2 : ℝ) ^ (-(d : ℤ))) = 2 - (2 : ℝ) ^ (1 - (d : ℤ)) := by
      rw [sub_eq_add_neg 1 (d : ℤ), zpow_add₀ two_ne_zero, zpow_one]
      ring
    calc
      (2 * (d : ℝ)) / (4 * (1 - (2 : ℝ) ^ (-(d : ℤ))))
          = (2 * (d : ℝ)) / (2 * (2 * (1 - (2 : ℝ) ^ (-(d : ℤ))))) := by ring
      _ = (d : ℝ) / (2 * (1 - (2 : ℝ) ^ (-(d : ℤ)))) := by
        rw [mul_div_mul_left _ _ two_ne_zero]
      _ = (d : ℝ) / (2 - (2 : ℝ) ^ (1 - (d : ℤ))) := by rw [hzpow]
  rw [← hlim_eq]
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n))
  have hlog_ne : Real.logb 2 (n : ℝ) ≠ 0 := hlog_pos.ne'
  rw [complexityRatio_eq (by omega) hd, Real.logb_mul two_ne_zero hn_pos.ne',
    Real.logb_self_eq_one one_lt_two]
  field_simp [hlog_ne]
  ring

/-! ### 2. Peak memory usage and symmetry reductions -/

/-- Total peak memory (in scalar elements) for standard circulant embedding:
`M_{v,embed} + M_{T,embed} = 2 ^ d * s + 2 ^ d * s`. -/
def embedMemory (n d : ℕ) : ℝ :=
  (2 : ℝ) ^ d * tensorSize n d + (2 : ℝ) ^ d * tensorSize n d

/-- Total peak memory (in scalar elements) for the split-FFT algorithm:
`M_{v,split} + M_{T,split} = (d + 1) * s + 2 ^ d * s`. -/
def splitMemory (n d : ℕ) : ℝ :=
  ((d : ℝ) + 1) * tensorSize n d + (2 : ℝ) ^ d * tensorSize n d

/-- General peak memory reduction ratio `R_m(d) = 2 / ((d + 1) * 2 ^ (-d) + 1)`. -/
noncomputable def memoryRatio (d : ℕ) : ℝ :=
  2 / (((d : ℝ) + 1) * (2 : ℝ) ^ (-(d : ℤ)) + 1)

/-- Symmetric or skew-symmetric peak memory reduction ratio
`R_{m,sym}(d) = (2 ^ d + 1) / (d + 2)`. -/
noncomputable def symmetricMemoryRatio (d : ℕ) : ℝ :=
  ((2 : ℝ) ^ d + 1) / ((d : ℝ) + 2)

/-- General peak memory ratio `embedMemory n d / splitMemory n d` is independent of `n ≥ 1` and
equals `memoryRatio d`. -/
theorem embedMemory_div_splitMemory {n d : ℕ} (hn : 1 ≤ n) :
    embedMemory n d / splitMemory n d = memoryRatio d := by
  have hs_ne : tensorSize n d ≠ 0 := (tensorSize_pos (by omega) d).ne'
  have h2d_ne : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  unfold embedMemory splitMemory memoryRatio
  have hnum : (2 : ℝ) ^ d * tensorSize n d + (2 : ℝ) ^ d * tensorSize n d =
      ((2 : ℝ) ^ d * tensorSize n d) * 2 := by ring
  have hden : ((d : ℝ) + 1) * tensorSize n d + (2 : ℝ) ^ d * tensorSize n d =
      ((2 : ℝ) ^ d * tensorSize n d) * (((d : ℝ) + 1) * (2 : ℝ) ^ (-(d : ℤ)) + 1) := by
    rw [zpow_neg, zpow_natCast]
    field_simp [h2d_ne, hs_ne]
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero h2d_ne hs_ne)]

/-- Symmetric / skew-symmetric peak memory ratio `(2 ^ d * s + s) / ((d + 1) * s + s)` equals
`symmetricMemoryRatio d = (2 ^ d + 1) / (d + 2)`. -/
theorem symmetricMemory_div_eq {n d : ℕ} (hn : 1 ≤ n) :
    ((2 : ℝ) ^ d * tensorSize n d + tensorSize n d) /
      (((d : ℝ) + 1) * tensorSize n d + tensorSize n d) = symmetricMemoryRatio d := by
  have hs_ne : tensorSize n d ≠ 0 := (tensorSize_pos (by omega) d).ne'
  unfold symmetricMemoryRatio
  have hnum : (2 : ℝ) ^ d * tensorSize n d + tensorSize n d =
      tensorSize n d * ((2 : ℝ) ^ d + 1) := by ring
  have hden : ((d : ℝ) + 1) * tensorSize n d + tensorSize n d =
      tensorSize n d * ((d : ℝ) + 2) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hs_ne]

/-! ### 3. Exact rational Table I benchmark values (`d = 2, 3, 4, 5, 6`) -/

/-- Exact rational values in Table I for `d = 2`: `R_c → 4/3`, `R_m = 8/7`, `R_{m,sym} = 5/4`. -/
theorem table_d2_values :
    asymptoticComplexityRatio 2 = 4 / 3 ∧
      memoryRatio 2 = 8 / 7 ∧
      symmetricMemoryRatio 2 = 5 / 4 := by
  unfold asymptoticComplexityRatio memoryRatio symmetricMemoryRatio
  norm_num

/-- Exact rational values in Table I and Section IV for `d = 3`:
`R_c → 12/7`, `R_m = 4/3`, `R_{m,sym} = 9/5`. -/
theorem table_d3_values :
    asymptoticComplexityRatio 3 = 12 / 7 ∧
      memoryRatio 3 = 4 / 3 ∧
      symmetricMemoryRatio 3 = 9 / 5 := by
  unfold asymptoticComplexityRatio memoryRatio symmetricMemoryRatio
  norm_num

/-- Exact rational values in Table I for `d = 4`: `R_c → 32/15`, `R_m = 32/21`,
`R_{m,sym} = 17/6`. -/
theorem table_d4_values :
    asymptoticComplexityRatio 4 = 32 / 15 ∧
      memoryRatio 4 = 32 / 21 ∧
      symmetricMemoryRatio 4 = 17 / 6 := by
  unfold asymptoticComplexityRatio memoryRatio symmetricMemoryRatio
  norm_num

/-- Exact rational values in Table I for `d = 5`: `R_c → 80/31`, `R_m = 64/38`,
`R_{m,sym} = 33/7`. -/
theorem table_d5_values :
    asymptoticComplexityRatio 5 = 80 / 31 ∧
      memoryRatio 5 = 64 / 38 ∧
      symmetricMemoryRatio 5 = 33 / 7 := by
  unfold asymptoticComplexityRatio memoryRatio symmetricMemoryRatio
  norm_num

/-- Exact rational values in Table I for `d = 6`: `R_c → 192/63`, `R_m = 128/71`,
`R_{m,sym} = 65/8`. -/
theorem table_d6_values :
    asymptoticComplexityRatio 6 = 192 / 63 ∧
      memoryRatio 6 = 128 / 71 ∧
      symmetricMemoryRatio 6 = 65 / 8 := by
  unfold asymptoticComplexityRatio memoryRatio symmetricMemoryRatio
  norm_num

end Papers.arxiv_2406_17981
