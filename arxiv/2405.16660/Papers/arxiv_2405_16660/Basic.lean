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

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Fair Coin-Flip Scores, Win-Probability Differences, and Generating Functions

This module establishes the core probability space and generating-function definitions for
Simon Segert's preprint `arXiv:2405.16660v1` (*"A proof that HT is more likely to outnumber HH
than vice versa in a sequence of n coin flips"*):

1. **Coin-flip space and scores**: uniform probability measure `coinFlipMeasure n` on
   `Fin n → Bool` (with `true` representing Heads `H` and `false` representing Tails `T`),
   Bob's `HT`-pattern score `bobScore n ω`, Alice's `HH`-pattern score `aliceScore n ω`, and
   signed score difference `scoreDiff n ω = aliceScore n ω - bobScore n ω` ($Y_n$).
2. **Win probabilities and differences**: `bobWinProb n` ($P_n(\mathrm{Bob})$),
   `aliceWinProb n` ($P_n(\mathrm{Alice})$), and `winProbDiff n` ($\Delta_n$), together with
   bounds `|winProbDiff n| ≤ 1` and exact values for $n = 0, 1, 2, 3, 4$.
3. **Generating functions and shifted sequence**: `genFunc` ($f(t)$ on $\mathbb{C}$),
   `genFuncReal` ($f(t)$ on $\mathbb{R}$), `fTilde` ($\tilde{f}(t)$ on $\mathbb{C}$),
   `fTildeReal` ($\tilde{f}(t)$ on $\mathbb{R}$), and `dSeq n = 2^n * winProbDiff n + 1/2` ($d_n$).

## Main declarations

- `Papers.arxiv_2405_16660.coinFlipMeasure`
- `Papers.arxiv_2405_16660.bobScore`, `Papers.arxiv_2405_16660.aliceScore`,
  `Papers.arxiv_2405_16660.scoreDiff`
- `Papers.arxiv_2405_16660.bobWinProb`, `Papers.arxiv_2405_16660.aliceWinProb`,
  `Papers.arxiv_2405_16660.winProbDiff`
- `Papers.arxiv_2405_16660.genFunc`, `Papers.arxiv_2405_16660.genFuncReal`,
  `Papers.arxiv_2405_16660.fTilde`, `Papers.arxiv_2405_16660.fTildeReal`,
  `Papers.arxiv_2405_16660.dSeq`

## Source correspondence

- `main.tex` (`arXiv:2405.16660v1`):
  - Section 1 & Section 2: `bobScore`, `aliceScore`, `scoreDiff`,
    `bobWinProb`, `aliceWinProb`, `winProbDiff`, `genFunc`, `genFuncReal`.
  - Section 4.1 (`d_n` and `\tilde{f}`): `dSeq`, `fTilde`, `fTildeReal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_16660

open MeasureTheory
open scoped BigOperators

section Probability

/-- Uniform probability measure on `Fin n → Bool` for `n` fair coin flips, where `true`
represents Heads (`H`) and `false` represents Tails (`T`). -/
noncomputable def coinFlipMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))

/-- `coinFlipMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureCoinFlipMeasure (n : ℕ) :
    IsProbabilityMeasure (coinFlipMeasure n) := by
  refine ⟨?_⟩
  rw [coinFlipMeasure, MeasureTheory.Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_pi,
    Fintype.card_bool, Finset.prod_const, Fintype.card_fin]
  have hne : ((2 ^ n : ℕ) : ENNReal) ≠ 0 := by positivity
  exact ENNReal.div_self hne (by simp)

/-- Real measure of a decidable predicate event under `coinFlipMeasure n`. -/
theorem coinFlipMeasure_real_setOf (n : ℕ) (p : (Fin n → Bool) → Prop) [DecidablePred p] :
    (coinFlipMeasure n).real {ω | p ω} =
      (((Finset.univ : Finset (Fin n → Bool)).filter p).card : ℝ) / (2 : ℝ) ^ n := by
  change (coinFlipMeasure n {ω | p ω}).toReal = _
  rw [coinFlipMeasure, MeasureTheory.Measure.uniformOfFinset_apply]
  simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Fintype.card_fin]
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hcard :
      (@Finset.filter (Fin n → Bool) (fun x ↦ x ∈ {ω | p ω})
          (fun x ↦ Classical.propDecidable (x ∈ {ω | p ω})) Finset.univ).card =
        (Finset.univ.filter p).card := by
    refine Finset.card_bij (fun ω _ ↦ ω) (fun ω hω ↦ ?_) (fun _ _ _ _ h ↦ h) (fun ω hω ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
      exact hω
    · refine ⟨ω, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
      exact hω
  rw [hcard]
  push_cast
  rfl

/-- Real measure of any event under `coinFlipMeasure n` equals its `Set.ncard` divided by `2 ^ n`.
-/
theorem coinFlipMeasure_real_apply (n : ℕ) (s : Set (Fin n → Bool)) :
    (coinFlipMeasure n).real s = (s.ncard : ℝ) / (2 : ℝ) ^ n := by
  classical
  have h := coinFlipMeasure_real_setOf n (fun ω ↦ ω ∈ s)
  have hset : {ω | ω ∈ s} = s := by ext ω; simp
  rw [hset] at h
  rw [h]
  congr 2
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext ω
  simp

/-- Bob's score on a sequence `ω : Fin n → Bool` of `n` coin flips: the number of adjacent
occurrences of `HT` (`true` followed by `false`). -/
def bobScore (n : ℕ) (ω : Fin n → Bool) : ℕ :=
  ∑ i : Fin (n - 1), if ω ⟨i.1, by omega⟩ = true ∧ ω ⟨i.1 + 1, by omega⟩ = false then 1 else 0

/-- Alice's score on a sequence `ω : Fin n → Bool` of `n` coin flips: the number of adjacent
occurrences of `HH` (`true` followed by `true`). -/
def aliceScore (n : ℕ) (ω : Fin n → Bool) : ℕ :=
  ∑ i : Fin (n - 1), if ω ⟨i.1, by omega⟩ = true ∧ ω ⟨i.1 + 1, by omega⟩ = true then 1 else 0

/-- Definitional unfolding of `bobScore`. -/
theorem bobScore_def (n : ℕ) (ω : Fin n → Bool) :
    bobScore n ω =
      ∑ i : Fin (n - 1),
        if ω ⟨i.1, by omega⟩ = true ∧ ω ⟨i.1 + 1, by omega⟩ = false then 1 else 0 := rfl

/-- Definitional unfolding of `aliceScore`. -/
theorem aliceScore_def (n : ℕ) (ω : Fin n → Bool) :
    aliceScore n ω =
      ∑ i : Fin (n - 1),
        if ω ⟨i.1, by omega⟩ = true ∧ ω ⟨i.1 + 1, by omega⟩ = true then 1 else 0 := rfl

/-- Signed score difference `Y_n = aliceScore n ω - bobScore n ω`. -/
def scoreDiff (n : ℕ) (ω : Fin n → Bool) : ℤ :=
  (aliceScore n ω : ℤ) - (bobScore n ω : ℤ)

/-- Definitional unfolding of `scoreDiff`. -/
theorem scoreDiff_def (n : ℕ) (ω : Fin n → Bool) :
    scoreDiff n ω = (aliceScore n ω : ℤ) - (bobScore n ω : ℤ) := rfl

/-- Bob's score on `n` flips is at most `n - 1`. -/
theorem bobScore_le (n : ℕ) (ω : Fin n → Bool) : bobScore n ω ≤ n - 1 := by
  rw [bobScore_def]
  calc ∑ i : Fin (n - 1),
        (if ω ⟨i.1, by omega⟩ = true ∧ ω ⟨i.1 + 1, by omega⟩ = false then 1 else 0)
      ≤ ∑ _ : Fin (n - 1), 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs <;> omega
    _ = n - 1 := by simp

/-- Alice's score on `n` flips is at most `n - 1`. -/
theorem aliceScore_le (n : ℕ) (ω : Fin n → Bool) : aliceScore n ω ≤ n - 1 := by
  rw [aliceScore_def]
  calc ∑ i : Fin (n - 1),
        (if ω ⟨i.1, by omega⟩ = true ∧ ω ⟨i.1 + 1, by omega⟩ = true then 1 else 0)
      ≤ ∑ _ : Fin (n - 1), 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs <;> omega
    _ = n - 1 := by simp

/-- On `n` flips, `|scoreDiff n ω| ≤ (n - 1 : ℤ)`. -/
theorem abs_scoreDiff_le (n : ℕ) (ω : Fin n → Bool) :
    |scoreDiff n ω| ≤ ((n - 1 : ℕ) : ℤ) := by
  rw [scoreDiff_def, abs_le]
  have hb := Int.ofNat_le.mpr (bobScore_le n ω)
  have ha := Int.ofNat_le.mpr (aliceScore_le n ω)
  omega

/-- Probability `P_n(Bob)` that Bob's `HT` score strictly exceeds Alice's `HH` score. -/
noncomputable def bobWinProb (n : ℕ) : ℝ :=
  (coinFlipMeasure n).real {ω | aliceScore n ω < bobScore n ω}

/-- Probability `P_n(Alice)` that Alice's `HH` score strictly exceeds Bob's `HT` score. -/
noncomputable def aliceWinProb (n : ℕ) : ℝ :=
  (coinFlipMeasure n).real {ω | bobScore n ω < aliceScore n ω}

/-- Difference in win probabilities `Δ_n = P_n(Bob) - P_n(Alice)`. -/
noncomputable def winProbDiff (n : ℕ) : ℝ :=
  bobWinProb n - aliceWinProb n

/-- Definitional unfolding of `bobWinProb`. -/
theorem bobWinProb_def (n : ℕ) :
    bobWinProb n = (coinFlipMeasure n).real {ω | aliceScore n ω < bobScore n ω} := rfl

/-- Definitional unfolding of `aliceWinProb`. -/
theorem aliceWinProb_def (n : ℕ) :
    aliceWinProb n = (coinFlipMeasure n).real {ω | bobScore n ω < aliceScore n ω} := rfl

/-- Definitional unfolding of `winProbDiff`. -/
theorem winProbDiff_def (n : ℕ) : winProbDiff n = bobWinProb n - aliceWinProb n := rfl

/-- Cardinality formula for `bobWinProb n`. -/
theorem bobWinProb_eq_card_div (n : ℕ) :
    bobWinProb n =
      (((Finset.univ : Finset (Fin n → Bool)).filter
        (fun ω ↦ aliceScore n ω < bobScore n ω)).card : ℝ) / (2 : ℝ) ^ n := by
  rw [bobWinProb_def, coinFlipMeasure_real_setOf]

/-- Cardinality formula for `aliceWinProb n`. -/
theorem aliceWinProb_eq_card_div (n : ℕ) :
    aliceWinProb n =
      (((Finset.univ : Finset (Fin n → Bool)).filter
        (fun ω ↦ bobScore n ω < aliceScore n ω)).card : ℝ) / (2 : ℝ) ^ n := by
  rw [aliceWinProb_def, coinFlipMeasure_real_setOf]

/-- `bobWinProb n` is nonnegative. -/
theorem bobWinProb_nonneg (n : ℕ) : 0 ≤ bobWinProb n := by
  rw [bobWinProb_eq_card_div]; positivity

/-- `aliceWinProb n` is nonnegative. -/
theorem aliceWinProb_nonneg (n : ℕ) : 0 ≤ aliceWinProb n := by
  rw [aliceWinProb_eq_card_div]; positivity

/-- `bobWinProb n ≤ 1`. -/
theorem bobWinProb_le_one (n : ℕ) : bobWinProb n ≤ 1 := by
  rw [bobWinProb_eq_card_div, div_le_one (by positivity)]
  have hle : ((Finset.univ : Finset (Fin n → Bool)).filter
      (fun ω ↦ aliceScore n ω < bobScore n ω)).card ≤
      (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp [Fintype.card_pi]
  exact_mod_cast hle.trans_eq hcard

/-- `aliceWinProb n ≤ 1`. -/
theorem aliceWinProb_le_one (n : ℕ) : aliceWinProb n ≤ 1 := by
  rw [aliceWinProb_eq_card_div, div_le_one (by positivity)]
  have hle : ((Finset.univ : Finset (Fin n → Bool)).filter
      (fun ω ↦ bobScore n ω < aliceScore n ω)).card ≤
      (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp [Fintype.card_pi]
  exact_mod_cast hle.trans_eq hcard

/-- `|winProbDiff n| ≤ 1` for every `n : ℕ`. -/
theorem abs_winProbDiff_le_one (n : ℕ) : |winProbDiff n| ≤ 1 := by
  rw [winProbDiff_def, abs_le]
  constructor <;> linarith [bobWinProb_nonneg n, bobWinProb_le_one n,
    aliceWinProb_nonneg n, aliceWinProb_le_one n]

/-- Exact base value `winProbDiff 0 = 0`. -/
@[simp]
theorem winProbDiff_zero : winProbDiff 0 = 0 := by
  rw [winProbDiff_def, bobWinProb_eq_card_div, aliceWinProb_eq_card_div]
  have hb : ∀ ω : Fin 0 → Bool, ¬ (aliceScore 0 ω < bobScore 0 ω) := fun ω ↦ by
    simp [aliceScore, bobScore]
  have ha : ∀ ω : Fin 0 → Bool, ¬ (bobScore 0 ω < aliceScore 0 ω) := fun ω ↦ by
    simp [aliceScore, bobScore]
  simp [hb, ha]

/-- Exact base value `winProbDiff 1 = 0`. -/
@[simp]
theorem winProbDiff_one : winProbDiff 1 = 0 := by
  rw [winProbDiff_def, bobWinProb_eq_card_div, aliceWinProb_eq_card_div]
  have hb : ∀ ω : Fin 1 → Bool, ¬ (aliceScore 1 ω < bobScore 1 ω) := fun ω ↦ by
    simp [aliceScore, bobScore]
  have ha : ∀ ω : Fin 1 → Bool, ¬ (bobScore 1 ω < aliceScore 1 ω) := fun ω ↦ by
    simp [aliceScore, bobScore]
  simp [hb, ha]

/-- Exact value `winProbDiff 2 = 0` (`HT` and `HH` each occur once among 4 outcomes). -/
@[simp]
theorem winProbDiff_two : winProbDiff 2 = 0 := by
  rw [winProbDiff_def, bobWinProb_eq_card_div, aliceWinProb_eq_card_div]
  have h1 : ((Finset.univ : Finset (Fin 2 → Bool)).filter
      (fun ω ↦ aliceScore 2 ω < bobScore 2 ω)).card = 1 := by decide
  have h2 : ((Finset.univ : Finset (Fin 2 → Bool)).filter
      (fun ω ↦ bobScore 2 ω < aliceScore 2 ω)).card = 1 := by decide
  rw [h1, h2]; norm_num

/-- Exact value `winProbDiff 3 = 1 / 8`. -/
@[simp]
theorem winProbDiff_three : winProbDiff 3 = 1 / 8 := by
  rw [winProbDiff_def, bobWinProb_eq_card_div, aliceWinProb_eq_card_div]
  have h1 : ((Finset.univ : Finset (Fin 3 → Bool)).filter
      (fun ω ↦ aliceScore 3 ω < bobScore 3 ω)).card = 3 := by decide
  have h2 : ((Finset.univ : Finset (Fin 3 → Bool)).filter
      (fun ω ↦ bobScore 3 ω < aliceScore 3 ω)).card = 2 := by decide
  rw [h1, h2]; norm_num

/-- Exact value `winProbDiff 4 = 1 / 8`. -/
@[simp]
theorem winProbDiff_four : winProbDiff 4 = 1 / 8 := by
  rw [winProbDiff_def, bobWinProb_eq_card_div, aliceWinProb_eq_card_div]
  have h1 : ((Finset.univ : Finset (Fin 4 → Bool)).filter
      (fun ω ↦ aliceScore 4 ω < bobScore 4 ω)).card = 6 := by decide
  have h2 : ((Finset.univ : Finset (Fin 4 → Bool)).filter
      (fun ω ↦ bobScore 4 ω < aliceScore 4 ω)).card = 4 := by decide
  rw [h1, h2]; norm_num

end Probability

section GeneratingFunctions

/-- Complex generating function `f(t) = 1 / (2 * √((1 - t)(1 - 2t)(2t² + t + 1))) - 1 / (2(1 - t))`.
-/
noncomputable def genFunc (t : ℂ) : ℂ :=
  1 / (2 * Complex.sqrt ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1))) - 1 / (2 * (1 - t))

/-- Real generating function `f(t) = 1 / (2 * √((1 - t)(1 - 2t)(2t² + t + 1))) - 1 / (2(1 - t))`. -/
noncomputable def genFuncReal (t : ℝ) : ℝ :=
  1 / (2 * Real.sqrt ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1))) - 1 / (2 * (1 - t))

/-- Modified complex generating function `\tilde{f}(t) = 1 / (2 * √((1 - t)(1 - 2t)(2t² + t + 1)))`.
-/
noncomputable def fTilde (t : ℂ) : ℂ :=
  1 / (2 * Complex.sqrt ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1)))

/-- Modified real generating function `\tilde{f}(t) = 1 / (2 * √((1 - t)(1 - 2t)(2t² + t + 1)))`. -/
noncomputable def fTildeReal (t : ℝ) : ℝ :=
  1 / (2 * Real.sqrt ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1)))

/-- Shifted sequence `d_n = 2^n * Δ_n + 1/2`. -/
noncomputable def dSeq (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * winProbDiff n + 1 / 2

/-- Definitional unfolding of `genFunc`. -/
theorem genFunc_def (t : ℂ) :
    genFunc t =
      1 / (2 * Complex.sqrt ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1))) - 1 / (2 * (1 - t)) :=
  rfl

/-- Definitional unfolding of `genFuncReal`. -/
theorem genFuncReal_def (t : ℝ) :
    genFuncReal t =
      1 / (2 * Real.sqrt ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1))) - 1 / (2 * (1 - t)) :=
  rfl

/-- Definitional unfolding of `fTilde`. -/
theorem fTilde_def (t : ℂ) :
    fTilde t = 1 / (2 * Complex.sqrt ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1))) := rfl

/-- Definitional unfolding of `fTildeReal`. -/
theorem fTildeReal_def (t : ℝ) :
    fTildeReal t = 1 / (2 * Real.sqrt ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1))) := rfl

/-- Definitional unfolding of `dSeq`. -/
theorem dSeq_def (n : ℕ) : dSeq n = (2 : ℝ) ^ n * winProbDiff n + 1 / 2 := rfl

/-- Decomposition `f(t) = \tilde{f}(t) - 1 / (2(1 - t))` on `ℂ`. -/
theorem genFunc_eq_fTilde_sub (t : ℂ) : genFunc t = fTilde t - 1 / (2 * (1 - t)) := rfl

/-- Decomposition `f(t) = \tilde{f}(t) - 1 / (2(1 - t))` on `ℝ`. -/
theorem genFuncReal_eq_fTildeReal_sub (t : ℝ) :
    genFuncReal t = fTildeReal t - 1 / (2 * (1 - t)) := rfl

/-- For nonnegative real `x`, `Complex.sqrt (x : ℂ)` equals `(Real.sqrt x : ℂ)`. -/
theorem complex_sqrt_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, Complex.ofReal_re,
    Complex.ofReal_im, le_refl, ↓reduceIte, one_mul, sub_self, zero_div, Real.sqrt_zero,
    Complex.ofReal_zero, zero_mul, add_zero]
  congr 1
  ring_nf

/-- For `|t| < 1 / 2`, the polynomial `(1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1)` is strictly
positive on `ℝ`. -/
theorem radicand_pos_of_abs_lt_half {t : ℝ} (ht : |t| < 1 / 2) :
    0 < (1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1) := by
  have h1 : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have h2 : 0 < 1 - 2 * t := by linarith [(abs_lt.mp ht).2]
  have h3 : 0 < 2 * t ^ 2 + t + 1 := by nlinarith
  positivity

/-- On `|t| < 1 / 2`, `(genFuncReal t : ℂ) = genFunc (t : ℂ)`. -/
theorem ofReal_genFuncReal {t : ℝ} (ht : |t| < 1 / 2) :
    (genFuncReal t : ℂ) = genFunc (t : ℂ) := by
  rw [genFuncReal_def, genFunc_def]
  have hpos : 0 < (1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1) := radicand_pos_of_abs_lt_half ht
  have hsq : Complex.sqrt ((1 - (t : ℂ)) * (1 - 2 * (t : ℂ)) * (2 * (t : ℂ) ^ 2 + t + 1)) =
      (Real.sqrt ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1)) : ℂ) := by
    rw [← complex_sqrt_ofReal_of_nonneg hpos.le]
    push_cast
    rfl
  rw [hsq]
  push_cast
  rfl

/-- On `|t| < 1 / 2`, `(fTildeReal t : ℂ) = fTilde (t : ℂ)`. -/
theorem ofReal_fTildeReal {t : ℝ} (ht : |t| < 1 / 2) :
    (fTildeReal t : ℂ) = fTilde (t : ℂ) := by
  rw [fTildeReal_def, fTilde_def]
  have hpos : 0 < (1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1) := radicand_pos_of_abs_lt_half ht
  have hsq : Complex.sqrt ((1 - (t : ℂ)) * (1 - 2 * (t : ℂ)) * (2 * (t : ℂ) ^ 2 + t + 1)) =
      (Real.sqrt ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1)) : ℂ) := by
    rw [← complex_sqrt_ofReal_of_nonneg hpos.le]
    push_cast
    rfl
  rw [hsq]
  push_cast
  rfl

end GeneratingFunctions

end Papers.arxiv_2405_16660
