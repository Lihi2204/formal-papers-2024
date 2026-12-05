module

/- Source paper attribution (adapted work):
Authors: Fernanda Gutiérrez and Bernardo Subercaseaux
Title: Assortment Optimization for Conference Goodies with Indifferent Attendees
Source: arXiv:2403.03330v1 (https://arxiv.org/abs/2403.03330v1)
Copyright © 2024 Fernanda Gutiérrez and Bernardo Subercaseaux.
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
Provided without warranties (see Section 5 of CC BY 4.0).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2403_03330.AsymptoticBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration

/-!
# Witness Counterexamples for Source Statement Discrepancies

This module records compiling counterexample witnesses on Model $\mathcal{M}$, the infinite-supply
uniform draw coupling, `Bin(n, p)`, and `boundedColorCount` for statement and proof discrepancies
in Gutiérrez and Subercaseaux, *Assortment Optimization for Conference Goodies with Indifferent
Attendees* (`arXiv:2403.03330`):

1. **Chernoff–Hoeffding lemma (`chernof-stuff.tex`, `\label{lemma:chernoff-hoeffding}`)**:
   - Sign reversal `0 ≥ δ ≥ chernoffError K n_m` (`erratum_chernoff_delta_unsatisfiable`);
   - Small-`n_m` / large-`K` failure outside `12 * ln K ≤ n_m` even when `δ ≤ 0` is omitted
     (`erratum_chernoff_bound_false`);
   - Failure of the unrestricted two-sided bound `\label{eq:chernoff-hoeffding}` and line 110
     outside `d ≤ μ` (`erratum_chernoff_two_sided_without_upper_cond`,
     `erratum_chernoff_line110_false`);
   - Floor-rounding inequality `⌊K * n_m - x⌋ * (1 - 2 / K) ≥ (K - 2) * n_m - x * (1 - 2 / K)`
     at non-integer `K * n_m - x` (`erratum_chernoff_floor_rounding`).
2. **Wald proof strict-inequality indicator (`appendix.tex`, lines 24–34)**:
   - Non-factorization of `E[indepDraw 0 0 * 1_{1 < tauDraw}]` vs
     `E[indepDraw 0 0] * P[1 < tauDraw]` on `![1, 2]` (`erratum_wald_strict_gt_indicator`)
     alongside the corrected pre-step identity (`wald_pre_step_indicator`,
     `wald_pre_step_indicator_zero`).
3. **Binomial coefficient in `\label{hypLemmaFer}` (`appendix.tex`, lines 133–134, 158–171)**:
   - Discrepancy between `(t - n₁).choose n₂` and `(t - n₁ - 1).choose n₂` in applying
     `\label{i-xLemaFer}`, and equality of the corrected binomial products
     `choose_sub_sub_one_mul_choose` rather than strict ratio `(t - n₁) / (t - n₂)`
     (`erratum_n1vn2_hypLemmaFer`, `erratum_n1vn2_hypLemmaFer_three`).

## Main declarations

- `Papers.arxiv_2403_03330.erratum_chernoff_delta_unsatisfiable`
- `Papers.arxiv_2403_03330.erratum_chernoff_bound_false`
- `Papers.arxiv_2403_03330.erratum_chernoff_two_sided_without_upper_cond`
- `Papers.arxiv_2403_03330.erratum_chernoff_line110_false`
- `Papers.arxiv_2403_03330.erratum_chernoff_floor_rounding`
- `Papers.arxiv_2403_03330.erratum_wald_strict_gt_indicator`
- `Papers.arxiv_2403_03330.wald_pre_step_indicator`
- `Papers.arxiv_2403_03330.wald_pre_step_indicator_zero`
- `Papers.arxiv_2403_03330.erratum_n1vn2_hypLemmaFer`
- `Papers.arxiv_2403_03330.erratum_n1vn2_hypLemmaFer_three`

## Source correspondence

Compiled TeX references in `arXiv:2403.03330`:
- `chernof-stuff.tex` (lines 72–141): `\label{lemma:chernoff-hoeffding}` and
  `\label{eq:chernoff-hoeffding}`.
- `appendix.tex` (lines 24–34): proof of `\label{lemma:wald}`.
- `appendix.tex` (lines 133–134, 158–171): `\label{hypLemmaFer}` in the proof of
  `\label{lemma:n1vn2}`.

## Formalization notes

Each declaration in this module explicitly witnesses one of the source discrepancies summarized
above using positive-stock Model $\mathcal{M}$, coupling, binomial, and coloring instances.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2403_03330

/-! ### Chernoff–Hoeffding lemma witnesses (`chernof-stuff.tex`) -/

/-- Counterexample to the condition `0 ≥ δ ≥ chernoffError K n_m` in
`\label{lemma:chernoff-hoeffding}` (`chernof-stuff.tex` lines 78–79): at `K = 3` and
`n₀ = ![1, 1, 1]` (`∀ c, 0 < n₀ c`), no real `δ` satisfies
`chernoffError 3 (minStock _ n₀) ≤ δ ∧ δ ≤ 0`. -/
theorem erratum_chernoff_delta_unsatisfiable :
    let n₀ : Fin 3 → ℕ := ![1, 1, 1]
    (∀ c : Fin 3, 0 < n₀ c) ∧
      ¬ ∃ δ : ℝ, chernoffError 3 (minStock (by omega : 0 < 3) n₀) ≤ δ ∧ δ ≤ 0 := by
  dsimp only
  refine ⟨fun c ↦ by fin_cases c <;> decide, ?_⟩
  have hmin : minStock (by omega : 0 < 3) ![1, 1, 1] = 1 := by
    refine le_antisymm (minStock_le _ _ 0) ((le_minStock_iff _ _ _).mpr fun c ↦ ?_)
    fin_cases c <;> decide
  have hpos := chernoffError_pos (K := 3) (n_m := 1) (by omega) (by omega)
  rw [hmin]
  rintro ⟨δ, h1, h2⟩
  linarith

private lemma sqrt_sub_lt_of_lt_fifteen {L : ℝ} (hL0 : 0 < L) (hL15 : L < 15) :
    Real.sqrt (L * (2 + L)) - L < 49 / 50 := by
  have hsq : L * (2 + L) < (L + 49 / 50) ^ 2 := by nlinarith
  have hrt : Real.sqrt (L * (2 + L)) < L + 49 / 50 :=
    (Real.sqrt_lt' (by linarith)).mpr hsq
  linarith

/-- Counterexample to `\label{lemma:chernoff-hoeffding}` (`chernof-stuff.tex` lines 72–81) when
the `δ ≤ 0` restriction is omitted outside `12 * log K ≤ min_c n₀ c`: at `K = 60` and
`n₀ = fun _ ↦ 1` (`∀ c, 0 < n₀ c`), `expectedFirstEmptyTime n₀ = 1`, whereas
`((60 : ℝ) - 2) * minStock _ n₀ - chernoffError 60 (minStock _ n₀) > 1`. -/
theorem erratum_chernoff_bound_false :
    let n₀ : Fin 60 → ℕ := fun _ ↦ 1
    (∀ c : Fin 60, 0 < n₀ c) ∧
      expectedFirstEmptyTime n₀ = 1 ∧
      1 < ((60 : ℝ) - 2) * (minStock (by omega : 0 < 60) n₀ : ℝ) -
        chernoffError 60 (minStock (by omega : 0 < 60) n₀) ∧
      ¬ (((60 : ℝ) - 2) * (minStock (by omega : 0 < 60) n₀ : ℝ) -
          chernoffError 60 (minStock (by omega : 0 < 60) n₀) ≤
        expectedFirstEmptyTime n₀) := by
  dsimp only
  have hpos : ∀ c : Fin 60, 0 < (fun _ : Fin 60 ↦ (1 : ℕ)) c := fun _ ↦ Nat.one_pos
  have hmin : minStock (by omega : 0 < 60) (fun _ ↦ 1) = 1 :=
    le_antisymm (minStock_le _ _ 0) ((le_minStock_iff _ _ _).mpr fun _ ↦ le_rfl)
  have hexp_eq : expectedFirstEmptyTime (fun _ : Fin 60 ↦ 1) = 1 := by
    rw [expectedFirstEmptyTime_eq_integral_tauDraw (by omega : 1 < 60) hpos]
    have htau : ∀ ω : ℕ → Fin 60, tauDraw (fun _ ↦ 1) ω = 1 := fun ω ↦ by
      refine le_antisymm ?_ (one_le_tauDraw (by omega : 0 < 60) hpos ω)
      simpa using tauDraw_le_one_add_sum_sub_one (fun _ : Fin 60 ↦ 1) ω
    simp [htau]
  have hgt :
      1 < ((60 : ℝ) - 2) * (minStock (by omega : 0 < 60) (fun _ ↦ 1) : ℝ) -
        chernoffError 60 (minStock (by omega : 0 < 60) (fun _ ↦ 1)) := by
    rw [hmin, chernoffError_def]
    have hlog_pos : 0 < Real.log (60 : ℝ) := Real.log_pos (by norm_num)
    have hL_pos : 0 < 3 * Real.log (60 : ℝ) := by linarith
    have hexp5 : (60 : ℝ) < Real.exp 5 := by
      have h5 : (60 : ℝ) < (2.7 : ℝ) ^ 5 := by norm_num
      have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by gcongr
      have he5 : (Real.exp 1) ^ 5 = Real.exp 5 := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    have hlog_lt : Real.log (60 : ℝ) < 5 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp5
    have hL_lt : 3 * Real.log (60 : ℝ) < 15 := by linarith
    have hsub_lt := sqrt_sub_lt_of_lt_fifteen hL_pos hL_lt
    simp only [Nat.cast_one, mul_one, Nat.cast_ofNat]
    linarith
  exact ⟨hpos, hexp_eq, hgt, by linarith⟩

/-- Counterexample to the unrestricted two-sided Chernoff inequality
`\label{eq:chernoff-hoeffding}` (`chernof-stuff.tex` line 88) and the resulting `2 / K^2`
binomial bound (line 110) outside `d ≤ μ`: on `Bin(1, 1 / 20)` (`K = 20, n = 1, μ = 1 / 20,
d = 19 / 20`), both `2 * exp (-(19 / 20)^2 / (3 * (1 / 20)))` and `(2 : ℝ) / 20 ^ 2` are
strictly less than the corresponding tail probabilities. -/
theorem erratum_chernoff_two_sided_without_upper_cond :
    let p : unitInterval := ⟨1 / 20, by norm_num, by norm_num⟩
    2 * Real.exp (-(19 / 20 : ℝ) ^ 2 / (3 * (1 / 20))) <
        Bin(1, p).real {k : ℕ | (19 / 20 : ℝ) ≤ |(k : ℝ) - 1 / 20|} ∧
      (2 : ℝ) / 20 ^ 2 < Bin(1, p).real {k : ℕ | 1 ≤ k} := by
  dsimp only
  let p : unitInterval := ⟨1 / 20, by norm_num, by norm_num⟩
  have hbin1 : Bin(1, p).real {1} = 1 / 20 := by
    rw [binomial_real_singleton]
    norm_num [p]
  have htail1 : (1 / 20 : ℝ) ≤ Bin(1, p).real {k : ℕ | (19 / 20 : ℝ) ≤ |(k : ℝ) - 1 / 20|} := by
    rw [← hbin1]
    exact measureReal_mono fun k hk ↦ by
      rw [Set.mem_singleton_iff.mp hk]
      norm_num
  have htail2 : (1 / 20 : ℝ) ≤ Bin(1, p).real {k : ℕ | 1 ≤ k} := by
    rw [← hbin1]
    exact measureReal_mono fun k hk ↦ by
      rw [Set.mem_singleton_iff.mp hk]
      decide
  have hexp_lt : 2 * Real.exp (-(19 / 20 : ℝ) ^ 2 / (3 * (1 / 20))) < 1 / 20 := by
    have hpow : (80 : ℝ) < (Real.exp 1) ^ 6 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (80 : ℝ) < (2.7 : ℝ) ^ 6 := by norm_num
      have h3 : (2.7 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := by gcongr
      linarith
    have he6 : (Real.exp 1) ^ 6 = Real.exp 6 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hexp6 : Real.exp (-6) < 1 / 40 := by
      rw [Real.exp_neg, ← he6]
      rw [inv_lt_comm₀ (pow_pos (Real.exp_pos 1) 6) (by norm_num)]
      norm_num
      linarith
    have harg : -(19 / 20 : ℝ) ^ 2 / (3 * (1 / 20)) ≤ -6 := by norm_num
    have hle := Real.exp_le_exp.mpr harg
    linarith
  exact ⟨lt_of_lt_of_le hexp_lt htail1, by linarith⟩

/-- At `K = 20`, `n₀ = fun _ ↦ 1`, `n = 1`, and `x = 19`, `x` satisfies `\label{eq:x-solutions}`
(`chernof-stuff.tex` line 104), yet the actual Model $\mathcal{M}$ probability
`P[firstEmptyType = 0 ∧ firstEmptyTime ≤ 1]` equals `1 / 20 > 2 / 20 ^ 2`, witnessing the
failure of line 110 outside `d ≤ μ`. -/
theorem erratum_chernoff_line110_false :
    let n₀ : Fin 20 → ℕ := fun _ ↦ 1
    (∀ c : Fin 20, 0 < n₀ c) ∧
      2 * Real.log (20 : ℝ) < (19 : ℝ) ^ 2 / (3 * 20 * (20 * 1 - 19)) ∧
      (2 : ℝ) / 20 ^ 2 <
        (assortmentLaw n₀).real
          {ω | firstEmptyType (by omega : 0 < 20) ω = 0 ∧ firstEmptyTime ω ≤ 1} := by
  dsimp only
  have hpos : ∀ c : Fin 20, 0 < (fun _ : Fin 20 ↦ (1 : ℕ)) c := fun _ ↦ Nat.one_pos
  have hlog20 : 2 * Real.log (20 : ℝ) < (19 : ℝ) ^ 2 / (3 * 20 * (20 * 1 - 19)) := by
    have hexp3 : (20 : ℝ) < Real.exp 3 := by
      have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (20 : ℝ) < (2.718 : ℝ) ^ 3 := by norm_num
      have h3 : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
      have he3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    have hlt3 : Real.log (20 : ℝ) < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp3
    norm_num
    linarith
  have hprob_eq :
      (assortmentLaw (fun _ : Fin 20 ↦ 1)).real
          {ω | firstEmptyType (by omega : 0 < 20) ω = 0 ∧ firstEmptyTime ω = 1} =
        1 / 20 := by
    rw [assortmentLaw_real_firstEmptyType_and_firstEmptyTime (by omega : 1 < 20) hpos 1 0,
      firstEmptyPathCount_def]
    simp only [le_refl, ↓reduceIte, Nat.sub_self, boundedColorCount_zero_left,
      Nat.choose_zero_right, mul_one, pow_one]
    simp
  have hmono :
      (assortmentLaw (fun _ : Fin 20 ↦ 1)).real
          {ω | firstEmptyType (by omega : 0 < 20) ω = 0 ∧ firstEmptyTime ω = 1} ≤
        (assortmentLaw (fun _ : Fin 20 ↦ 1)).real
          {ω | firstEmptyType (by omega : 0 < 20) ω = 0 ∧ firstEmptyTime ω ≤ 1} :=
    measureReal_mono fun _ h ↦ ⟨h.1, h.2.le⟩
  refine ⟨hpos, hlog20, by linarith⟩

/-- Concrete witness showing that `n := ⌊K * n_m - x⌋` can fail
`n * (1 - 2 / K) ≥ (K - 2) * n_m - x * (1 - 2 / K)` (`chernof-stuff.tex` lines 92, 129–131)
when `K * n_m - x` is non-integer: at `K = 3`, `n_m = 14`, and `x = 21.5`, `x` satisfies both
`3 * (√(3 ln 3 * (28 + 3 ln 3)) - 3 ln 3) ≤ x` and `x ≤ 3 * 14`, yet
`(Nat.floor ((3 : ℝ) * 14 - x) : ℝ) * (1 - 2 / 3) < ((3 : ℝ) - 2) * 14 - x * (1 - 2 / 3)`. -/
theorem erratum_chernoff_floor_rounding :
    let x : ℝ := 21.5
    3 * (Real.sqrt (3 * Real.log 3 * (28 + 3 * Real.log 3)) - 3 * Real.log 3) ≤ x ∧
      x ≤ (3 : ℝ) * 14 ∧
      (Nat.floor ((3 : ℝ) * 14 - x) : ℝ) * (1 - 2 / 3) <
        ((3 : ℝ) - 2) * 14 - x * (1 - 2 / 3) := by
  dsimp only
  have hlog3 : Real.log 3 ≤ 7 / 6 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 3)]
    have h16 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
    calc
      (3 : ℝ) ≤ 2.7182818283 * (7 / 6 : ℝ) := by norm_num
      _ ≤ Real.exp 1 * Real.exp (1 / 6 : ℝ) :=
          mul_le_mul Real.exp_one_gt_d9.le h16 (by norm_num) (Real.exp_pos _).le
      _ = Real.exp (7 / 6 : ℝ) := by
          rw [← Real.exp_add]
          norm_num
  set L : ℝ := 3 * Real.log 3
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  have hL_le : L ≤ 7 / 2 := by dsimp [L]; linarith
  have hsq : L * (28 + L) ≤ (L + 7) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (L * (28 + L)) ≤ L + 7 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩
  have hfloor : Nat.floor ((3 : ℝ) * 14 - 21.5) = 20 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  refine ⟨by linarith, by norm_num, ?_⟩
  rw [hfloor]
  norm_num

/-! ### Wald proof strict-inequality indicator witnesses (`appendix.tex`) -/

private lemma one_lt_tauDraw_iff_eval_zero_eq_one (ω : ℕ → Fin 2) :
    1 < tauDraw ![1, 2] ω ↔ ω 0 = 1 := by
  have hpos : ∀ c : Fin 2, 0 < (![1, 2] : Fin 2 → ℕ) c := fun c ↦ by fin_cases c <;> decide
  constructor
  · intro hgt
    have hlt0 := drawCount_lt_of_lt_tauDraw hgt 0
    have h0 : drawCount 0 1 ω = 0 := by
      simpa using hlt0
    rw [drawCount_succ, drawCount_zero, zero_add] at h0
    have hne : ω 0 ≠ 0 := by
      intro heq
      rw [ite_eq_left heq] at h0
      exact Nat.one_ne_zero h0
    match hω : ω 0 with
    | 0 => exact absurd hω hne
    | 1 => rfl
  · intro hω0
    have hge1 := one_le_tauDraw (by omega : 0 < 2) hpos ω
    have hne1 : tauDraw ![1, 2] ω ≠ 1 := by
      intro heq
      have hself := drawCount_tauDraw_eq_self (by omega : 0 < 2) hpos ω
      rw [heq, Nat.sub_self, hω0] at hself
      have hle := drawCount_le (1 : Fin 2) 1 ω
      change drawCount 1 1 ω = 2 at hself
      omega
    omega

/-- Counterexample to `E[X^{(c)}_n * 1_{τ > n}] = E[X^{(c)}_n] * P[τ > n]` in the proof of
`\label{lemma:wald}` (`appendix.tex` lines 24–34): on `uniformDraws (by omega : 0 < 2)` with
`n₀ = ![1, 2]` (`∀ c, 0 < n₀ c`) and first step `indepDraw (0 : Fin 2) 0`,
`∫ ω, (if 1 < tauDraw ![1, 2] ω then indepDraw 0 0 ω else 0) = 0` while
`(∫ ω, indepDraw 0 0 ω) * P.real {ω | 1 < tauDraw ![1, 2] ω} = 1 / 4`. -/
theorem erratum_wald_strict_gt_indicator :
    let n₀ : Fin 2 → ℕ := ![1, 2]
    let P := uniformDraws (by omega : 0 < 2)
    (∀ c : Fin 2, 0 < n₀ c) ∧
      ∫ ω, (if 1 < tauDraw n₀ ω then indepDraw (0 : Fin 2) 0 ω else 0) ∂P = 0 ∧
      (∫ ω, indepDraw (0 : Fin 2) 0 ω ∂P) * P.real {ω | 1 < tauDraw n₀ ω} = 1 / 4 ∧
      ∫ ω, (if 1 < tauDraw n₀ ω then indepDraw (0 : Fin 2) 0 ω else 0) ∂P ≠
        (∫ ω, indepDraw (0 : Fin 2) 0 ω ∂P) * P.real {ω | 1 < tauDraw n₀ ω} := by
  dsimp only
  have hpos : ∀ c : Fin 2, 0 < (![1, 2] : Fin 2 → ℕ) c := fun c ↦ by fin_cases c <;> decide
  have hint_zero :
      ∫ ω, (if 1 < tauDraw ![1, 2] ω then indepDraw (0 : Fin 2) 0 ω else 0)
        ∂(uniformDraws (by omega : 0 < 2)) = 0 := by
    have hpt :
        ∀ ω : ℕ → Fin 2,
          (if 1 < tauDraw ![1, 2] ω then indepDraw (0 : Fin 2) 0 ω else 0) = 0 := by
      intro ω
      split_ifs with hgt
      · have hω0 := (one_lt_tauDraw_iff_eval_zero_eq_one ω).mp hgt
        rw [indepDraw_def, ite_eq_right]
        rw [hω0]
        decide
      · rfl
    simp [hpt]
  have hprod :
      (∫ ω, indepDraw (0 : Fin 2) 0 ω ∂(uniformDraws (by omega : 0 < 2))) *
        (uniformDraws (by omega : 0 < 2)).real {ω | 1 < tauDraw ![1, 2] ω} = 1 / 4 := by
    rw [integral_indepDraw (by omega : 0 < 2) (0 : Fin 2) 0]
    have hset : {ω : ℕ → Fin 2 | 1 < tauDraw ![1, 2] ω} =
        {ω | ∀ i : Fin 1, ω i.1 = (fun _ : Fin 1 ↦ (1 : Fin 2)) i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, one_lt_tauDraw_iff_eval_zero_eq_one]
      exact ⟨fun h i ↦ by simpa [Fin.eq_zero i] using h, fun h ↦ by simpa using h 0⟩
    have hprob : (uniformDraws (by omega : 0 < 2)).real {ω | 1 < tauDraw ![1, 2] ω} = 1 / 2 := by
      rw [hset, measureReal_def,
        uniformDraws_prefix_eq (by omega : 0 < 2) (fun _ : Fin 1 ↦ (1 : Fin 2)), pow_one]
      norm_num
    rw [hprob]
    norm_num
  refine ⟨hpos, hint_zero, hprod, ?_⟩
  rw [hint_zero, hprod]
  norm_num

/-- Corrected pre-step factorization (`k < tauDraw n₀ ω`) for any `0 < K`, `n₀ : Fin K → ℕ`,
type `c : Fin K`, and 0-indexed step `k : ℕ`: the pre-step event `{ω | k < tauDraw n₀ ω}`
is independent of `indepDraw c k`, so the stopped indicator expectation factors cleanly. -/
theorem wald_pre_step_indicator {K : ℕ} (hK : 0 < K) (n₀ : Fin K → ℕ) (c : Fin K) (k : ℕ) :
    ∫ ω, (if k < tauDraw n₀ ω then indepDraw c k ω else 0) ∂(uniformDraws hK) =
      (∫ ω, indepDraw c k ω ∂(uniformDraws hK)) *
        (uniformDraws hK).real {ω | k < tauDraw n₀ ω} := by
  let Y : ℕ → (ℕ → Fin K) → Fin K := fun m ω ↦ ω m
  have hY : ∀ m, Measurable (Y m) := fun m ↦ measurable_pi_apply m
  let ℱ := prefixFiltration Y hY
  have hindep_fil : Indep (ℱ k) (MeasurableSpace.comap (Y k) inferInstance) (uniformDraws hK) :=
    (iIndepFun_eval_uniformDraws hK).indep_prefixFiltration hY k
  have hτ := isStoppingTime_tauDrawStoppingTime hK n₀
  let A : Set (ℕ → Fin K) := {ω : ℕ → Fin K | k < tauDraw n₀ ω}
  have hgt_meas : MeasurableSet[ℱ k] A := by
    have heq : A = {ω : ℕ → Fin K | (k : WithTop ℕ) < tauDrawStoppingTime n₀ ω} := by
      ext ω
      simp [A, tauDrawStoppingTime_def]
    rw [heq]
    exact hτ.measurableSet_gt k
  let f : Fin K → ℝ := fun x ↦ if x = c then 1 else 0
  have hcomp : indepDraw c k = fun ω ↦ f (Y k ω) := by
    ext ω
    simp [f, Y, indepDraw_def]
  have hind : (fun ω ↦ if k < tauDraw n₀ ω then indepDraw c k ω else 0) =
      A.indicator (indepDraw c k) := by
    ext ω
    simp [A, Set.indicator_apply]
  rw [hind, integral_indicator (ℱ.le k A hgt_meas), hcomp]
  exact (Indep.setIntegral_eq_mul (ℱ.le k) hindep_fil (hY k).aemeasurable hgt_meas
    (measurable_of_countable f).aestronglyMeasurable).trans (mul_comm _ _)

/-- Specialization of the corrected pre-step identity to `n₀ = ![1, 2]` and `k = 0`
(`0 < tauDraw ![1, 2] ω`), contrasting with `erratum_wald_strict_gt_indicator`. -/
theorem wald_pre_step_indicator_zero :
    let n₀ : Fin 2 → ℕ := ![1, 2]
    let P := uniformDraws (by omega : 0 < 2)
    ∫ ω, (if 0 < tauDraw n₀ ω then indepDraw (0 : Fin 2) 0 ω else 0) ∂P =
      (∫ ω, indepDraw (0 : Fin 2) 0 ω ∂P) * P.real {ω | 0 < tauDraw n₀ ω} :=
  wald_pre_step_indicator (by omega : 0 < 2) ![1, 2] 0 0

/-! ### Binomial coefficient witnesses in `\label{hypLemmaFer}` (`appendix.tex`) -/

private lemma boundedColorCount_fin1 (i a : ℕ) :
    boundedColorCount i ![a] = if i < a then 1 else 0 := by
  have heq : (![a] : Fin 1 → ℕ) = Fin.cons a finZeroElim := by
    ext k
    fin_cases k
    rfl
  rw [heq, boundedColorCount_cons]
  have hterm : ∀ r : ℕ, boundedColorCount (i - r) finZeroElim * i.choose r =
      if r = i then 1 else 0 := by
    intro r
    rw [boundedColorCount_zero_colors]
    rcases lt_trichotomy r i with hlt | rfl | hgt
    · have hnz : i - r ≠ 0 := by omega
      simp [hnz, hlt.ne]
    · simp
    · rw [Nat.choose_eq_zero_of_lt hgt, mul_zero, ite_eq_right hgt.ne']
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range]

private lemma boundedColorCount_two_fin2 (b c : ℕ) :
    boundedColorCount 2 ![b, c] =
      ∑ r ∈ Finset.range b, (if 2 - r < c then 1 else 0) * (2 : ℕ).choose r := by
  have heq : (![b, c] : Fin 2 → ℕ) = Fin.cons b ![c] := by
    ext k
    fin_cases k <;> rfl
  rw [heq, boundedColorCount_cons]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [boundedColorCount_fin1]

/-- Counterexample to the binomial factor `(t - n₁).choose n₂` in `\label{hypLemmaFer}`
(`appendix.tex` lines 133–134) and the strict ratio `(t - n₁) / (t - n₂)` (lines 158–171):
at `K = 3, n₁ = 1, n₂ = 2, n₃ = 2, t = 4` (`0 < n₁, 0 < n₂, 0 < n₃`),
`boundedColorCount (4 - (1 + 1)) ![2 + 1, 2] = 3` while the source formula using
`(4 - 1).choose 2` gives `5 ≠ 3` (and the corrected `boundedColorCount_cons_succ` using
`(4 - 1 - 1).choose 2` gives `3`). Meanwhile `choose_sub_sub_one_mul_choose 4 1 2` yields
equality `3 = 3` instead of the asserted ratio `3 / 2`. -/
theorem erratum_n1vn2_hypLemmaFer :
    boundedColorCount (4 - (1 + 1)) ![2 + 1, 2] = 3 ∧
      boundedColorCount (4 - 1 - 1) ![2, 2] +
          boundedColorCount (4 - 1 - 1 - 2) ![2] * (4 - 1).choose 2 = 5 ∧
      boundedColorCount (4 - 1 - 1) ![2, 2] +
          boundedColorCount (4 - 1 - 1 - 2) ![2] * (4 - 1 - 1).choose 2 = 3 ∧
      (4 - 1).choose 2 * (4 - 1).choose 1 = 9 ∧
      (4 - 2).choose 1 * (4 - 1).choose 2 = 6 ∧
      (4 - 1 - 1).choose 2 * (4 - 1).choose 1 = (4 - 2 - 1).choose 1 * (4 - 1).choose 2 ∧
      (4 - 1 - 1).choose 2 * (4 - 1).choose 1 = 3 := by
  have h1 : boundedColorCount (4 - (1 + 1)) ![2 + 1, 2] = 3 := by
    rw [show 4 - (1 + 1) = 2 by omega, show 2 + 1 = 3 by omega, boundedColorCount_two_fin2]
    decide
  have h2 : boundedColorCount (4 - 1 - 1) ![2, 2] = 2 := by
    rw [show 4 - 1 - 1 = 2 by omega, boundedColorCount_two_fin2]
    decide
  have h0 : boundedColorCount (4 - 1 - 1 - 2) ![2] = 1 := by
    rw [show 4 - 1 - 1 - 2 = 0 by omega, boundedColorCount_fin1]
    decide
  refine ⟨h1, ?_, ?_, by decide, by decide, choose_sub_sub_one_mul_choose 4 1 2, by decide⟩
  · rw [h2, h0]
    decide
  · rw [h2, h0]
    decide

/-- Companion witness for `\label{hypLemmaFer}` at `K = 3, n₁ = 1, n₂ = 2, n₃ = 3, t = 4`,
where the true `boundedColorCount 2 ![2 + 1, 3]` equals `4`, the source expression with
`(4 - 1).choose 2` gives `6 ≠ 4`, and `boundedColorCount_cons_succ` gives `4`. -/
theorem erratum_n1vn2_hypLemmaFer_three :
    boundedColorCount (4 - (1 + 1)) ![2 + 1, 3] = 4 ∧
      boundedColorCount (4 - 1 - 1) ![2, 3] +
          boundedColorCount (4 - 1 - 1 - 2) ![3] * (4 - 1).choose 2 = 6 ∧
      boundedColorCount (4 - 1 - 1) ![2, 3] +
          boundedColorCount (4 - 1 - 1 - 2) ![3] * (4 - 1 - 1).choose 2 = 4 := by
  have h1 : boundedColorCount (4 - (1 + 1)) ![2 + 1, 3] = 4 := by
    rw [show 4 - (1 + 1) = 2 by omega, show 2 + 1 = 3 by omega, boundedColorCount_two_fin2]
    decide
  have h2 : boundedColorCount (4 - 1 - 1) ![2, 3] = 3 := by
    rw [show 4 - 1 - 1 = 2 by omega, boundedColorCount_two_fin2]
    decide
  have h0 : boundedColorCount (4 - 1 - 1 - 2) ![3] = 1 := by
    rw [show 4 - 1 - 1 - 2 = 0 by omega, boundedColorCount_fin1]
    decide
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, h0]
    decide
  · rw [h2, h0]
    decide

end Papers.arxiv_2403_03330
