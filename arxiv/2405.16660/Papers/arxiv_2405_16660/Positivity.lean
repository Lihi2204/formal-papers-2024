module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Segert, "A proof that HT is more
   likely to outnumber HH than vice versa in a sequence of n coin flips", arXiv:2405.16660,
   https://arxiv.org/abs/2405.16660v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16660.Basic
public import Papers.arxiv_2405_16660.GeneratingFunction
public import Papers.arxiv_2405_16660.LatticePaths
public import Papers.arxiv_2405_16660.Samo

import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Positivity of Coin-Flip Win-Probability Differences

This module connects the generating-function identity from `GeneratingFunction.lean` with the two
independent positivity proofs in `Samo.lean` and `LatticePaths.lean` for Simon Segert's preprint
`arXiv:2405.16660v1` (*"A proof that HT is more likely to outnumber HH than vice versa in a
sequence of n coin flips"*):

1. **Taylor coefficients of `genFuncReal` and `genFunc`**: `hasFPowerSeriesAt_genFuncReal`,
   `taylorCoeff_genFuncReal`, `hasFPowerSeriesAt_genFunc`, and `taylorCoeff_genFunc`.
2. **First proof of positivity (strictly independent of `LatticePaths`)**:
   `taylorCoeff_genFuncReal_pos` and `positivity_first_proof`, combining
   `GeneratingFunction.hasSum_genFuncReal` with `Samo.forall_ge_three_taylorCoeff_genFuncReal_pos`
   without referencing any declaration from `LatticePaths`.
3. **Second proof of positivity (strictly independent of `Samo`)**:
   `lattice_thm`, `two_pow_add_one_mul_winProbDiff_eq_latticePathCount`,
   `two_mul_dSeq_eq_latticePathCount`, and `positivity_second_proof`, comparing the power series
   coefficients of `hasFPowerSeriesAt_genFunc` and `LatticePaths.hasFPowerSeriesAt_genFunc_lattice`
   and applying `LatticePaths.three_le_latticePathCount_segert` without referencing any declaration
   from `Samo`.
4. **Canonical positivity API**: `winProbDiff_pos`, `bobWinProb_gt_aliceWinProb`, and
   `winProbDiff_nonneg`.

## Main declarations

- `Papers.arxiv_2405_16660.hasFPowerSeriesAt_genFuncReal`,
  `Papers.arxiv_2405_16660.taylorCoeff_genFuncReal`,
  `Papers.arxiv_2405_16660.hasFPowerSeriesAt_genFunc`,
  `Papers.arxiv_2405_16660.taylorCoeff_genFunc`
- `Papers.arxiv_2405_16660.taylorCoeff_genFuncReal_pos`,
  `Papers.arxiv_2405_16660.positivity_first_proof` (uses `GeneratingFunction` and `Samo` only;
  independent of `LatticePaths`)
- `Papers.arxiv_2405_16660.lattice_thm`,
  `Papers.arxiv_2405_16660.two_pow_add_one_mul_winProbDiff_eq_latticePathCount`,
  `Papers.arxiv_2405_16660.two_mul_dSeq_eq_latticePathCount`,
  `Papers.arxiv_2405_16660.positivity_second_proof` (uses `GeneratingFunction` and `LatticePaths`
  only; independent of `Samo`)
- `Papers.arxiv_2405_16660.bobWinProb_gt_aliceWinProb`,
  `Papers.arxiv_2405_16660.winProbDiff_pos`,
  `Papers.arxiv_2405_16660.winProbDiff_nonneg`

## Source correspondence

- `main.tex` (`arXiv:2405.16660v1`):
  - Section 3.2: `taylorCoeff_genFuncReal`,
    `taylorCoeff_genFuncReal_pos`, `positivity_first_proof`, `bobWinProb_gt_aliceWinProb`.
  - Section 3.3: `lattice_thm`,
    `two_pow_add_one_mul_winProbDiff_eq_latticePathCount`, `two_mul_dSeq_eq_latticePathCount`,
    `positivity_second_proof`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_16660

section TaylorCoefficients

private theorem taylorCoeff_eq_of_hasFPowerSeriesAt_ofScalars {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜] {f : 𝕜 → 𝕜} {c : ℕ → 𝕜}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars 𝕜 c) 0) (n : ℕ) :
    iteratedDeriv n f 0 / (n.factorial : 𝕜) = c n := by
  have heq := hf.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hf
  have hcoeff := congrArg (fun p : FormalMultilinearSeries 𝕜 𝕜 𝕜 ↦ p.coeff n) heq
  simpa [FormalMultilinearSeries.coeff_ofScalars] using hcoeff

/-- Formal power series expansion of `genFuncReal` at `0` with coefficients
`2 ^ n * winProbDiff n`. -/
theorem hasFPowerSeriesAt_genFuncReal :
    HasFPowerSeriesAt genFuncReal
      (FormalMultilinearSeries.ofScalars ℝ (fun n ↦ (2 : ℝ) ^ n * winProbDiff n)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have hlt : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
  simpa [zero_add, smul_eq_mul, mul_pow, mul_comm, mul_left_comm, mul_assoc] using
    hasSum_genFuncReal hlt

/-- The `n`-th Taylor coefficient of `genFuncReal` at `0` equals `2 ^ n * winProbDiff n`. -/
theorem taylorCoeff_genFuncReal (n : ℕ) :
    iteratedDeriv n genFuncReal 0 / (n.factorial : ℝ) = (2 : ℝ) ^ n * winProbDiff n :=
  taylorCoeff_eq_of_hasFPowerSeriesAt_ofScalars hasFPowerSeriesAt_genFuncReal n

/-- Formal power series expansion of `genFunc` at `0` with coefficients
`(winProbDiff n : ℂ) * 2 ^ n`. -/
theorem hasFPowerSeriesAt_genFunc :
    HasFPowerSeriesAt genFunc
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (winProbDiff n : ℂ) * (2 : ℂ) ^ n)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have hlt : ‖t‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
  simpa [zero_add, smul_eq_mul, mul_pow, mul_comm, mul_left_comm, mul_assoc] using
    gen_func_thm hlt

/-- The `n`-th Taylor coefficient of `genFunc` at `0` equals `(winProbDiff n : ℂ) * 2 ^ n`. -/
theorem taylorCoeff_genFunc (n : ℕ) :
    iteratedDeriv n genFunc 0 / (n.factorial : ℂ) = (winProbDiff n : ℂ) * (2 : ℂ) ^ n :=
  taylorCoeff_eq_of_hasFPowerSeriesAt_ofScalars hasFPowerSeriesAt_genFunc n

end TaylorCoefficients

section FirstProof

/-- Every `n`-th Taylor coefficient of `genFuncReal` at `0` is strictly positive for `n ≥ 3`.
Independent of the lattice-path proof. -/
theorem taylorCoeff_genFuncReal_pos (n : ℕ) (hn : 3 ≤ n) :
    0 < iteratedDeriv n genFuncReal 0 / (n.factorial : ℝ) :=
  forall_ge_three_taylorCoeff_genFuncReal_pos n hn

/-- First proof of positivity: for every `n ≥ 3`, `0 < winProbDiff n`, proved solely from the
real generating function and strict absolute monotonicity (`Samo`) without referencing
`LatticePaths`. -/
theorem positivity_first_proof {n : ℕ} (hn : 3 ≤ n) : 0 < winProbDiff n := by
  have hpos : 0 < (2 : ℝ) ^ n * winProbDiff n := by
    rw [← taylorCoeff_genFuncReal n]
    exact taylorCoeff_genFuncReal_pos n hn
  exact pos_of_mul_pos_right hpos (by positivity)

end FirstProof

section SecondProof

/-- Lattice-path formula for `winProbDiff n`:
`winProbDiff n = (latticePathCount segertStepSet segertColor n n - 1) / 2 ^ (n + 1)`.
Proved by comparing Taylor coefficients of `genFunc` without referencing `Samo`. -/
theorem lattice_thm (n : ℕ) :
    winProbDiff n =
      ((latticePathCount segertStepSet segertColor n n : ℝ) - 1) / (2 : ℝ) ^ (n + 1) := by
  have hser := hasFPowerSeriesAt_genFunc.eq_formalMultilinearSeries
    hasFPowerSeriesAt_genFunc_lattice
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) hser
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hcoeff
  have hreal : winProbDiff n * (2 : ℝ) ^ n =
      ((latticePathCount segertStepSet segertColor n n : ℝ) - 1) / 2 := by
    apply Complex.ofReal_inj.mp
    push_cast
    exact hcoeff
  rw [eq_div_iff (by positivity : (2 : ℝ) ^ (n + 1) ≠ 0),
    show winProbDiff n * (2 : ℝ) ^ (n + 1) = (winProbDiff n * (2 : ℝ) ^ n) * 2 by
      rw [pow_succ]; ring,
    hreal, div_mul_cancel₀ _ two_ne_zero]

/-- Cleared-denominator lattice-path identity:
`2 ^ (n + 1) * winProbDiff n = latticePathCount segertStepSet segertColor n n - 1`. -/
theorem two_pow_add_one_mul_winProbDiff_eq_latticePathCount (n : ℕ) :
    (2 : ℝ) ^ (n + 1) * winProbDiff n =
      (latticePathCount segertStepSet segertColor n n : ℝ) - 1 := by
  rw [lattice_thm n]
  have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  field_simp [h2]

/-- Identity relating the shifted sequence `dSeq n` to the colored lattice path count:
`2 * dSeq n = latticePathCount segertStepSet segertColor n n`. -/
theorem two_mul_dSeq_eq_latticePathCount (n : ℕ) :
    2 * dSeq n = (latticePathCount segertStepSet segertColor n n : ℝ) := by
  rw [dSeq_def, show (2 : ℝ) * ((2 : ℝ) ^ n * winProbDiff n + 1 / 2) =
      (2 : ℝ) ^ (n + 1) * winProbDiff n + 1 by rw [pow_succ']; ring,
    two_pow_add_one_mul_winProbDiff_eq_latticePathCount n]
  ring

/-- Second proof of positivity: for every `n ≥ 3`, `0 < winProbDiff n`, proved from `lattice_thm`
and the combinatorial lower bound `three_le_latticePathCount_segert` without referencing `Samo`.
-/
theorem positivity_second_proof {n : ℕ} (hn : 3 ≤ n) : 0 < winProbDiff n := by
  rw [lattice_thm n]
  have h3 : (3 : ℝ) ≤ (latticePathCount segertStepSet segertColor n n : ℝ) := by
    exact_mod_cast three_le_latticePathCount_segert hn
  exact div_pos (by linarith) (by positivity)

end SecondProof

section MainPositivity

/-- For every `n ≥ 3`, `0 < winProbDiff n`. -/
theorem winProbDiff_pos {n : ℕ} (hn : 3 ≤ n) : 0 < winProbDiff n :=
  positivity_first_proof hn

/-- Main theorem: for every `n ≥ 3`, Bob's `HT`-win probability strictly exceeds Alice's `HH`-win
probability. -/
theorem bobWinProb_gt_aliceWinProb {n : ℕ} (hn : 3 ≤ n) : aliceWinProb n < bobWinProb n :=
  sub_pos.mp (winProbDiff_def n ▸ winProbDiff_pos hn)

/-- For every `n : ℕ`, `0 ≤ winProbDiff n` (`0` for `n ≤ 2` and strictly positive for `n ≥ 3`). -/
theorem winProbDiff_nonneg (n : ℕ) : 0 ≤ winProbDiff n := by
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp
  · exact (winProbDiff_pos (by omega)).le

end MainPositivity

end Papers.arxiv_2405_16660
