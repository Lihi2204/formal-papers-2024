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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2405_16660.Basic
public import TauCeti.Analysis.Contour.Residue.Cycle
public import TauCeti.Analysis.Contour.Residue.Quotient
public import TauCeti.Analysis.Contour.Residue.Theorem
public import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Contour.NullHomologous

/-!
# Generating Function for Coin-Flip Pattern Differences

This module formalizes Section 3.1 and Appendix Sections
5.1–5.2 of `arXiv:2405.16660v1` (*"A proof that HT is more likely to outnumber HH than vice
versa in a sequence of n coin flips"*): conditional score probabilities and recurrences,
probability generating functions and transfer matrix `stepMatrix`, contour integral formulas
`complex_lemma_circle` and `complex_lemma`, resolvent expansion `expand_inverse_eqn`,
residue verification `residue_sum_eq_genFunc`, and the main generating function theorem
`gen_func_thm` / `hasSum_genFuncReal` on $|t| < 1/2$.

## Main declarations

- `Papers.arxiv_2405_16660.condScoreProbT`, `Papers.arxiv_2405_16660.condScoreProbH`
- `Papers.arxiv_2405_16660.pgfT`, `Papers.arxiv_2405_16660.pgfH`,
  `Papers.arxiv_2405_16660.pgf`, `Papers.arxiv_2405_16660.stepMatrix`,
  `Papers.arxiv_2405_16660.onesVec`
- `Papers.arxiv_2405_16660.complex_lemma_circle`, `Papers.arxiv_2405_16660.complex_lemma`
- `Papers.arxiv_2405_16660.integrand_identity`, `Papers.arxiv_2405_16660.expand_inverse_eqn`
- `Papers.arxiv_2405_16660.gen_func_thm`, `Papers.arxiv_2405_16660.hasSum_genFuncReal`

## Source correspondence

- `main.tex` (`arXiv:2405.16660v1`): Section 3.1 and Appendix
  Sections 5.1–5.2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_16660

open MeasureTheory Complex Metric Filter Set Topology
open scoped BigOperators Real Matrix

section ConditionalProbabilities

/-- Conditional probability `P(Y_n = k | X_n = T)` given last flip `false` (`0` when `n = 0`). -/
noncomputable def condScoreProbT (n : ℕ) (k : ℤ) : ℝ :=
  if hn : 0 < n then
    (coinFlipMeasure n).real {ω | scoreDiff n ω = k ∧ ω ⟨n - 1, by omega⟩ = false} /
      (coinFlipMeasure n).real {ω | ω ⟨n - 1, by omega⟩ = false}
  else 0

/-- Conditional probability `P(Y_n = k | X_n = H)` given last flip `true` (`0` when `n = 0`). -/
noncomputable def condScoreProbH (n : ℕ) (k : ℤ) : ℝ :=
  if hn : 0 < n then
    (coinFlipMeasure n).real {ω | scoreDiff n ω = k ∧ ω ⟨n - 1, by omega⟩ = true} /
      (coinFlipMeasure n).real {ω | ω ⟨n - 1, by omega⟩ = true}
  else 0

theorem condScoreProbT_def (n : ℕ) (k : ℤ) : condScoreProbT n k = if hn : 0 < n then
    (coinFlipMeasure n).real {ω | scoreDiff n ω = k ∧ ω ⟨n - 1, by omega⟩ = false} /
      (coinFlipMeasure n).real {ω | ω ⟨n - 1, by omega⟩ = false} else 0 := rfl
theorem condScoreProbH_def (n : ℕ) (k : ℤ) : condScoreProbH n k = if hn : 0 < n then
    (coinFlipMeasure n).real {ω | scoreDiff n ω = k ∧ ω ⟨n - 1, by omega⟩ = true} /
      (coinFlipMeasure n).real {ω | ω ⟨n - 1, by omega⟩ = true} else 0 := rfl
private def extendFlip (n : ℕ) (ω : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  fun i ↦ if hi : i.1 < n then ω ⟨i.1, hi⟩ else b
private theorem extendFlip_last (n : ℕ) (ω : Fin n → Bool) (b : Bool) :
    extendFlip n ω b ⟨n, Nat.lt_succ_self n⟩ = b := by simp [extendFlip]
private theorem extendFlip_lt (n : ℕ) (ω : Fin n → Bool) (b : Bool) {i : ℕ} (hi : i < n) :
    extendFlip n ω b ⟨i, Nat.lt_succ_of_lt hi⟩ = ω ⟨i, hi⟩ := by simp [extendFlip, hi]
private theorem extendFlip_injective (n : ℕ) (b : Bool) :
    Function.Injective (fun ω ↦ extendFlip n ω b) := fun _ _ h ↦
  funext fun i ↦ by simpa [extendFlip, i.isLt] using congrFun h i.castSucc
private theorem extendFlip_eq_last_iff {n : ℕ} (ω : Fin (n + 1) → Bool) (b : Bool) :
    ω ⟨n, Nat.lt_succ_self n⟩ = b ↔ ∃ ω₀ : Fin n → Bool, extendFlip n ω₀ b = ω := by
  refine ⟨fun hb ↦ ⟨fun i ↦ ω i.castSucc, funext fun i ↦ ?_⟩, fun ⟨ω₀, h⟩ ↦ h ▸ extendFlip_last ..⟩
  by_cases hi : i.1 < n
  · simp [extendFlip, hi]
  · have : i = ⟨n, Nat.lt_succ_self n⟩ :=
      Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp hi))
    rw [this, extendFlip_last, hb]

/-- For `0 < n`, the event that the last flip equals `b` has probability `1 / 2`. -/
theorem coinFlipMeasure_last_eq {n : ℕ} (hn : 0 < n) (b : Bool) :
    (coinFlipMeasure n).real {ω | ω ⟨n - 1, by omega⟩ = b} = 1 / 2 := by
  classical
  rw [coinFlipMeasure_real_setOf]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; simp only [Nat.succ_sub_one]
  have hbij : ((Finset.univ : Finset (Fin (m + 1) → Bool)).filter
      (fun ω ↦ ω ⟨m, Nat.lt_succ_self m⟩ = b)).card = (Finset.univ : Finset (Fin m → Bool)).card :=
    (Finset.card_bij (fun ω _ ↦ extendFlip m ω b) (fun ω _ ↦ by simp [extendFlip_last])
      (fun _ _ _ _ h ↦ extendFlip_injective m b h) (fun ω hω ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
        obtain ⟨ω₀, rfl⟩ := (extendFlip_eq_last_iff ω b).mp hω
        exact ⟨ω₀, Finset.mem_univ _, rfl⟩)).symm
  rw [hbij]; simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Fintype.card_fin]
  push_cast; rw [pow_succ']
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp
private theorem condProb_eq_div_half_aux (b : Bool) {n : ℕ} (hn : 0 < n) (k : ℤ) :
    (if _hn' : 0 < n then (coinFlipMeasure n).real {ω | scoreDiff n ω = k ∧
      ω ⟨n - 1, by omega⟩ = b} / (coinFlipMeasure n).real {ω | ω ⟨n - 1, by omega⟩ = b} else 0) =
      (coinFlipMeasure n).real {ω | scoreDiff n ω = k ∧ ω ⟨n - 1, by omega⟩ = b} / (1 / 2) := by
  rw [dite_eq_left hn, coinFlipMeasure_last_eq hn b]
private theorem condProb_eq_card_div_aux (b : Bool) {n : ℕ} (hn : 0 < n) (k : ℤ) :
    (coinFlipMeasure n).real {ω | scoreDiff n ω = k ∧ ω ⟨n - 1, by omega⟩ = b} / (1 / 2) =
      (((Finset.univ : Finset (Fin n → Bool)).filter (fun ω ↦ scoreDiff n ω = k ∧
        ω ⟨n - 1, by omega⟩ = b)).card : ℝ) / (2 : ℝ) ^ (n - 1) := by
  rw [coinFlipMeasure_real_setOf]; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one, pow_succ']; have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp
theorem condScoreProbT_eq_div_half {n : ℕ} (hn : 0 < n) (k : ℤ) : condScoreProbT n k =
    (coinFlipMeasure n).real {ω | scoreDiff n ω = k ∧ ω ⟨n - 1, by omega⟩ = false} / (1 / 2) :=
  condProb_eq_div_half_aux false hn k
theorem condScoreProbH_eq_div_half {n : ℕ} (hn : 0 < n) (k : ℤ) : condScoreProbH n k =
    (coinFlipMeasure n).real {ω | scoreDiff n ω = k ∧ ω ⟨n - 1, by omega⟩ = true} / (1 / 2) :=
  condProb_eq_div_half_aux true hn k
theorem condScoreProbT_eq_card_div {n : ℕ} (hn : 0 < n) (k : ℤ) : condScoreProbT n k =
    (((Finset.univ : Finset (Fin n → Bool)).filter (fun ω ↦ scoreDiff n ω = k ∧
      ω ⟨n - 1, by omega⟩ = false)).card : ℝ) / (2 : ℝ) ^ (n - 1) :=
  (condScoreProbT_eq_div_half hn k).trans (condProb_eq_card_div_aux false hn k)
theorem condScoreProbH_eq_card_div {n : ℕ} (hn : 0 < n) (k : ℤ) : condScoreProbH n k =
    (((Finset.univ : Finset (Fin n → Bool)).filter (fun ω ↦ scoreDiff n ω = k ∧
      ω ⟨n - 1, by omega⟩ = true)).card : ℝ) / (2 : ℝ) ^ (n - 1) :=
  (condScoreProbH_eq_div_half hn k).trans (condProb_eq_card_div_aux true hn k)
@[simp] theorem condScoreProbT_zero (k : ℤ) : condScoreProbT 0 k = 0 := by simp [condScoreProbT_def]
@[simp] theorem condScoreProbH_zero (k : ℤ) : condScoreProbH 0 k = 0 := by simp [condScoreProbH_def]
private theorem card_div_one_aux (b : Bool) (k : ℤ) :
    (((Finset.univ : Finset (Fin 1 → Bool)).filter (fun ω ↦ scoreDiff 1 ω = k ∧
      ω ⟨0, Nat.one_pos⟩ = b)).card : ℝ) / (2 : ℝ) ^ (1 - 1) = if k = 0 then 1 else 0 := by
  have hs : ∀ ω : Fin 1 → Bool, scoreDiff 1 ω = 0 := fun ω ↦ by
    simp [scoreDiff_def, aliceScore_def, bobScore_def]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [ite_eq_left rfl, Finset.card_eq_one.mpr ⟨fun _ ↦ b, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨by simp [hs], fun ω hω ↦ funext fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
        rw [Fin.eq_zero i]; exact hω.2⟩⟩]; norm_num
  · rw [ite_eq_right hk, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun ω _ hω ↦
      hk (hs ω ▸ hω.1.symm))]; norm_num
@[simp] theorem condScoreProbT_one (k : ℤ) : condScoreProbT 1 k = if k = 0 then 1 else 0 :=
  (condScoreProbT_eq_card_div Nat.one_pos k).trans (card_div_one_aux false k)
@[simp] theorem condScoreProbH_one (k : ℤ) : condScoreProbH 1 k = if k = 0 then 1 else 0 :=
  (condScoreProbH_eq_card_div Nat.one_pos k).trans (card_div_one_aux true k)
private theorem card_div_eq_zero_of_lt_aux (b : Bool) {n : ℕ} (hn : 0 < n) {k : ℤ}
    (hk : ((n - 1 : ℕ) : ℤ) < |k|) : (((Finset.univ : Finset (Fin n → Bool)).filter (fun ω ↦
      scoreDiff n ω = k ∧ ω ⟨n - 1, by omega⟩ = b)).card : ℝ) / (2 : ℝ) ^ (n - 1) = 0 := by
  rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun ω _ hω ↦ by
    have hle := abs_scoreDiff_le n ω; rw [hω.1] at hle; omega)]; simp
theorem condScoreProbT_eq_zero_of_lt {n : ℕ} {k : ℤ} (hk : ((n - 1 : ℕ) : ℤ) < |k|) :
    condScoreProbT n k = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact condScoreProbT_zero k
  exact (condScoreProbT_eq_card_div hn k).trans (card_div_eq_zero_of_lt_aux false hn hk)
theorem condScoreProbH_eq_zero_of_lt {n : ℕ} {k : ℤ} (hk : ((n - 1 : ℕ) : ℤ) < |k|) :
    condScoreProbH n k = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact condScoreProbH_zero k
  exact (condScoreProbH_eq_card_div hn k).trans (card_div_eq_zero_of_lt_aux true hn hk)
theorem measure_scoreDiff_eq_zero_of_lt {n : ℕ} {k : ℤ} (hk : ((n - 1 : ℕ) : ℤ) < |k|) :
    (coinFlipMeasure n).real {ω | scoreDiff n ω = k} = 0 := by
  classical
  rw [coinFlipMeasure_real_setOf, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
    fun ω _ hω ↦ by have hle := abs_scoreDiff_le n ω; rw [hω] at hle; omega)]; simp
/-- Law of total probability decomposing `P(Y_n = k)` by the final coin flip. -/
theorem measure_scoreDiff_eq_half_add {n : ℕ} (hn : 0 < n) (k : ℤ) :
    (coinFlipMeasure n).real {ω | scoreDiff n ω = k} =
      (1 / 2) * condScoreProbT n k + (1 / 2) * condScoreProbH n k := by
  classical
  rw [condScoreProbT_eq_div_half hn k, condScoreProbH_eq_div_half hn k]
  have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12, coinFlipMeasure_real_setOf,
    coinFlipMeasure_real_setOf, coinFlipMeasure_real_setOf]
  have hpart : ((Finset.univ : Finset (Fin n → Bool)).filter (fun ω ↦ scoreDiff n ω = k)) =
      ((Finset.univ : Finset (Fin n → Bool)).filter (fun ω ↦ scoreDiff n ω = k ∧
        ω ⟨n - 1, by omega⟩ = false)) ∪ ((Finset.univ : Finset (Fin n → Bool)).filter
        (fun ω ↦ scoreDiff n ω = k ∧ ω ⟨n - 1, by omega⟩ = true)) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases ω ⟨n - 1, by omega⟩ <;> simp
  have hdisj : Disjoint ((Finset.univ : Finset (Fin n → Bool)).filter
      (fun ω ↦ scoreDiff n ω = k ∧ ω ⟨n - 1, by omega⟩ = false))
      ((Finset.univ : Finset (Fin n → Bool)).filter (fun ω ↦ scoreDiff n ω = k ∧
        ω ⟨n - 1, by omega⟩ = true)) := Finset.disjoint_left.mpr fun ω h1 h2 ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.2] at h2; exact Bool.false_ne_true h2.2
  rw [hpart, Finset.card_union_of_disjoint hdisj]; push_cast; ring
private theorem scoreDiff_extendFlip (m : ℕ) (ω : Fin (m + 1) → Bool) (b : Bool) :
    scoreDiff (m + 2) (extendFlip (m + 1) ω b) = scoreDiff (m + 1) ω +
      if ω ⟨m, Nat.lt_succ_self m⟩ = true then (if b then 1 else -1) else 0 := by
  have hsum : ∀ c : Bool, (∑ i : Fin (m + 1),
      if extendFlip (m + 1) ω b ⟨i.1, Nat.lt_trans i.isLt (Nat.lt_succ_self (m + 1))⟩ = true ∧
          extendFlip (m + 1) ω b ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩ = c then (1 : ℤ) else 0) =
      (∑ i : Fin m, if ω ⟨i.1, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩ = true ∧
          ω ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩ = c then 1 else 0) +
        (if ω ⟨m, Nat.lt_succ_self m⟩ = true ∧ b = c then 1 else 0) := fun c ↦ by
    rw [Fin.sum_univ_castSucc]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Fin.val_castSucc, extendFlip_lt (m + 1) ω b
          (Nat.lt_trans i.isLt (Nat.lt_succ_self m)),
          extendFlip_lt (m + 1) ω b (Nat.succ_lt_succ i.isLt)]
    · simp only [Fin.val_last, extendFlip_lt (m + 1) ω b (Nat.lt_succ_self m), extendFlip_last]
  have hb : bobScore (m + 2) (extendFlip (m + 1) ω b) = bobScore (m + 1) ω +
      (if ω ⟨m, Nat.lt_succ_self m⟩ = true ∧ b = false then 1 else 0) := by
    rw [bobScore_def, bobScore_def]; exact_mod_cast hsum false
  have ha : aliceScore (m + 2) (extendFlip (m + 1) ω b) = aliceScore (m + 1) ω +
      (if ω ⟨m, Nat.lt_succ_self m⟩ = true ∧ b = true then 1 else 0) := by
    rw [aliceScore_def, aliceScore_def]; exact_mod_cast hsum true
  rw [scoreDiff_def, scoreDiff_def, ha, hb]
  cases b <;> cases ω ⟨m, Nat.lt_succ_self m⟩ <;> simp <;> omega
private theorem card_div_succ_aux (b : Bool) (m : ℕ) (k : ℤ) :
    (((Finset.univ : Finset (Fin (m + 2) → Bool)).filter (fun ω ↦ scoreDiff (m + 2) ω = k ∧
      ω ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = b)).card : ℝ) / (2 : ℝ) ^ (m + 1) =
      (1 / 2) * ((((Finset.univ : Finset (Fin (m + 1) → Bool)).filter (fun ω ↦
        scoreDiff (m + 1) ω = k ∧ ω ⟨m, Nat.lt_succ_self m⟩ = false)).card : ℝ) / (2 : ℝ) ^ m) +
      (1 / 2) * ((((Finset.univ : Finset (Fin (m + 1) → Bool)).filter (fun ω ↦
        scoreDiff (m + 1) ω = k - (if b then 1 else -1) ∧
          ω ⟨m, Nat.lt_succ_self m⟩ = true)).card : ℝ) / (2 : ℝ) ^ m) := by
  let S := (Finset.univ : Finset (Fin (m + 2) → Bool)).filter
    (fun ω ↦ scoreDiff (m + 2) ω = k ∧ ω ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = b)
  let S_T := (Finset.univ : Finset (Fin (m + 1) → Bool)).filter
    (fun ω ↦ scoreDiff (m + 1) ω = k ∧ ω ⟨m, Nat.lt_succ_self m⟩ = false)
  let S_H := (Finset.univ : Finset (Fin (m + 1) → Bool)).filter
    (fun ω ↦ scoreDiff (m + 1) ω = k - (if b then 1 else -1) ∧ ω ⟨m, Nat.lt_succ_self m⟩ = true)
  have hbij : S.card = (S_T ∪ S_H).card := (Finset.card_bij (fun ω _ ↦ extendFlip (m + 1) ω b)
    (fun ω hω ↦ by
      simp only [S, S_T, S_H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hω ⊢
      refine ⟨?_, extendFlip_last (m + 1) ω b⟩
      rw [scoreDiff_extendFlip]; rcases hω with ⟨hs, hf⟩ | ⟨hs, ht⟩ <;> simp [*])
    (fun _ _ _ _ h ↦ extendFlip_injective (m + 1) b h)
    (fun ω hω ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      obtain ⟨ω₀, rfl⟩ := (extendFlip_eq_last_iff ω b).mp hω.2; refine ⟨ω₀, ?_, rfl⟩
      simp only [S_T, S_H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hs := hω.1; rw [scoreDiff_extendFlip] at hs; cases hlast : ω₀ ⟨m, Nat.lt_succ_self m⟩
      · left; simp only [hlast, Bool.false_eq_true, ↓reduceIte, add_zero] at hs; exact ⟨hs, rfl⟩
      · right; simp only [hlast, ↓reduceIte] at hs; exact ⟨by omega, rfl⟩)).symm
  have hdisj : Disjoint S_T S_H := Finset.disjoint_left.mpr fun ω h1 h2 ↦ by
    simp only [S_T, S_H, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.2] at h2; exact Bool.false_ne_true h2.2
  change (S.card : ℝ) / (2 : ℝ) ^ (m + 1) =
    (1 / 2) * ((S_T.card : ℝ) / (2 : ℝ) ^ m) + (1 / 2) * ((S_H.card : ℝ) / (2 : ℝ) ^ m)
  rw [hbij, Finset.card_union_of_disjoint hdisj]; push_cast; rw [pow_succ']; ring
/-- One-step recurrence for `condScoreProbT`. -/
theorem condScoreProbT_succ {n : ℕ} (hn : 1 ≤ n) (k : ℤ) : condScoreProbT (n + 1) k =
    (1 / 2) * condScoreProbT n k + (1 / 2) * condScoreProbH n (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [condScoreProbT_eq_card_div (by omega) k, condScoreProbT_eq_card_div (by omega) k,
    condScoreProbH_eq_card_div (by omega) (k + 1)]
  simpa [Nat.add_sub_cancel] using card_div_succ_aux false m k
/-- One-step recurrence for `condScoreProbH`. -/
theorem condScoreProbH_succ {n : ℕ} (hn : 1 ≤ n) (k : ℤ) : condScoreProbH (n + 1) k =
    (1 / 2) * condScoreProbT n k + (1 / 2) * condScoreProbH n (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [condScoreProbH_eq_card_div (by omega) k, condScoreProbT_eq_card_div (by omega) k,
    condScoreProbH_eq_card_div (by omega) (k - 1)]
  simpa [Nat.add_sub_cancel] using card_div_succ_aux true m k
end ConditionalProbabilities
section MatrixPGF
/-- Conditional probability generating function `\phi_{n,T}(z)` given last flip Tails. -/
noncomputable def pgfT (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (condScoreProbT n k : ℂ) * z ^ k
/-- Conditional probability generating function `\phi_{n,H}(z)` given last flip Heads. -/
noncomputable def pgfH (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (condScoreProbH n k : ℂ) * z ^ k
/-- Probability generating function `\phi_n(z)` of the score difference `Y_n`. -/
noncomputable def pgf (n : ℕ) (z : ℂ) : ℂ := ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
  ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ) * z ^ k
theorem pgfT_def (n : ℕ) (z : ℂ) :
    pgfT n z = ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (condScoreProbT n k : ℂ) * z ^ k := rfl
theorem pgfH_def (n : ℕ) (z : ℂ) :
    pgfH n z = ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (condScoreProbH n k : ℂ) * z ^ k := rfl
theorem pgf_def (n : ℕ) (z : ℂ) : pgf n z = ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ) * z ^ k := rfl
private theorem abs_gt_pred_of_notMem_Icc {n : ℕ} {k : ℤ}
    (hk : k ∉ Finset.Icc (-(n : ℤ)) (n : ℤ)) : ((n - 1 : ℕ) : ℤ) < |k| := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rcases abs_cases k with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
theorem hasSum_pgfT (n : ℕ) (z : ℂ) :
    HasSum (fun k : ℤ ↦ (condScoreProbT n k : ℂ) * z ^ k) (pgfT n z) := by
  classical
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
    rw [condScoreProbT_eq_zero_of_lt (abs_gt_pred_of_notMem_Icc hk), Complex.ofReal_zero, zero_mul]
theorem hasSum_pgfH (n : ℕ) (z : ℂ) :
    HasSum (fun k : ℤ ↦ (condScoreProbH n k : ℂ) * z ^ k) (pgfH n z) := by
  classical
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
    rw [condScoreProbH_eq_zero_of_lt (abs_gt_pred_of_notMem_Icc hk), Complex.ofReal_zero, zero_mul]
theorem hasSum_pgf (n : ℕ) (z : ℂ) : HasSum (fun k : ℤ ↦
    ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ) * z ^ k) (pgf n z) := by
  classical
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
    rw [measure_scoreDiff_eq_zero_of_lt (abs_gt_pred_of_notMem_Icc hk), Complex.ofReal_zero,
      zero_mul]
@[simp] theorem pgfT_one (z : ℂ) : pgfT 1 z = 1 := by
  rw [pgfT_def, Nat.cast_one, Finset.sum_eq_single_of_mem 0 (by simp)] <;> simp +contextual
@[simp] theorem pgfH_one (z : ℂ) : pgfH 1 z = 1 := by
  rw [pgfH_def, Nat.cast_one, Finset.sum_eq_single_of_mem 0 (by simp)] <;> simp +contextual

/-- Average relation `\phi_n(z) = (1/2) \phi_{n,T}(z) + (1/2) \phi_{n,H}(z)` for `1 ≤ n`. -/
theorem pgf_eq_half_add {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    pgf n z = (1 / 2 : ℂ) * pgfT n z + (1 / 2 : ℂ) * pgfH n z := by
  rw [pgf_def, pgfT_def, pgfH_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [measure_scoreDiff_eq_half_add hn k]; push_cast; ring

/-- One-step recurrence for `\phi_{n+1,T}(z)` when `1 ≤ n` and `z ≠ 0`. -/
theorem pgfT_succ {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    pgfT (n + 1) z = (1 / 2 : ℂ) * (pgfT n z + z⁻¹ * pgfH n z) := by
  have hshift : HasSum (fun k : ℤ ↦ (condScoreProbH n (k + 1) : ℂ) * z ^ k) (z⁻¹ * pgfH n z) := by
    rw [← (Equiv.subRight (1 : ℤ)).hasSum_iff]
    refine ((hasSum_pgfH n z).mul_left z⁻¹).congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, Equiv.subRight_apply, sub_add_cancel, zpow_sub_one₀ hz m]; ring
  exact (hasSum_pgfT (n + 1) z).unique
    ((((hasSum_pgfT n z).add hshift).mul_left (1 / 2 : ℂ)).congr_fun fun k ↦ by
      rw [condScoreProbT_succ hn k]; push_cast; ring)

/-- One-step recurrence for `\phi_{n+1,H}(z)` when `1 ≤ n` and `z ≠ 0`. -/
theorem pgfH_succ {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    pgfH (n + 1) z = (1 / 2 : ℂ) * (pgfT n z + z * pgfH n z) := by
  have hshift : HasSum (fun k : ℤ ↦ (condScoreProbH n (k - 1) : ℂ) * z ^ k) (z * pgfH n z) := by
    rw [← (Equiv.addRight (1 : ℤ)).hasSum_iff]
    refine ((hasSum_pgfH n z).mul_left z).congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right,
      zpow_add_one₀ hz m]; ring
  exact (hasSum_pgfH (n + 1) z).unique
    ((((hasSum_pgfT n z).add hshift).mul_left (1 / 2 : ℂ)).congr_fun fun k ↦ by
      rw [condScoreProbH_succ hn k]; push_cast; ring)

/-- The `2 × 2` transfer matrix `A(z) = [[1, 1/z], [1, z]]`. -/
noncomputable def stepMatrix (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => z⁻¹ | 1, 0 => 1 | 1, 1 => z

/-- The all-ones vector `1 ∈ ℂ²`. -/
def onesVec : Fin 2 → ℂ := fun _ ↦ 1
theorem stepMatrix_def (z : ℂ) : stepMatrix z =
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => z⁻¹ | 1, 0 => 1 | 1, 1 => z := rfl
theorem onesVec_def : onesVec = fun _ : Fin 2 ↦ (1 : ℂ) := rfl
@[simp] theorem stepMatrix_apply_00 (z : ℂ) : stepMatrix z 0 0 = 1 := rfl
@[simp] theorem stepMatrix_apply_01 (z : ℂ) : stepMatrix z 0 1 = z⁻¹ := rfl
@[simp] theorem stepMatrix_apply_10 (z : ℂ) : stepMatrix z 1 0 = 1 := rfl
@[simp] theorem stepMatrix_apply_11 (z : ℂ) : stepMatrix z 1 1 = z := rfl
@[simp] theorem onesVec_apply (i : Fin 2) : onesVec i = 1 := rfl
private theorem stepMatrix_mulVec (z : ℂ) (v : Fin 2 → ℂ) :
    stepMatrix z *ᵥ v = ![v 0 + z⁻¹ * v 1, v 0 + z * v 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Matrix power representation `A(z)^(n - 1) *ᵥ 1 = 2^(n - 1) • ![φ_{n,T}(z), φ_{n,H}(z)]`. -/
theorem stepMatrix_pow_mulVec_onesVec {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    stepMatrix z ^ (n - 1) *ᵥ onesVec = (2 : ℂ) ^ (n - 1) • ![pgfT n z, pgfH n z] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one]
  induction m with
  | zero => ext i; fin_cases i <;> simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), Matrix.mulVec_smul, stepMatrix_mulVec]
    have hT := pgfT_succ (Nat.succ_pos m) hz; have hH := pgfH_succ (Nat.succ_pos m) hz
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> [rw [hT, pow_succ']; rw [hH, pow_succ']] <;>
      ring

/-- Matrix formula `\phi_n(z) = 2^(-n) * 1ᵀ A(z)^(n - 1) 1` for `1 ≤ n` and `z ≠ 0`. -/
theorem pgf_eq_dotProduct_stepMatrix {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    pgf n z = (2 : ℂ) ^ (-(n : ℤ)) * dotProduct onesVec ((stepMatrix z ^ (n - 1)) *ᵥ onesVec) := by
  rw [stepMatrix_pow_mulVec_onesVec hn hz, dotProduct_smul, smul_eq_mul,
    dotProduct, Fin.sum_univ_two, pgf_eq_half_add hn z]
  simp only [onesVec_apply, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have h2pow : (2 : ℂ) ^ (-(n : ℤ)) * (2 : ℂ) ^ (n - 1) = (1 / 2 : ℂ) := by
    rw [← zpow_natCast (2 : ℂ) (n - 1), ← zpow_add₀ (two_ne_zero : (2 : ℂ) ≠ 0),
      show -(n : ℤ) + ((n - 1 : ℕ) : ℤ) = -1 by omega, zpow_neg_one, one_div]
  calc (1 / 2 : ℂ) * pgfT n z + (1 / 2 : ℂ) * pgfH n z
      = ((2 : ℂ) ^ (-(n : ℤ)) * (2 : ℂ) ^ (n - 1)) * (pgfT n z + pgfH n z) := by rw [h2pow]; ring
    _ = _ := by ring

end MatrixPGF

section ComplexLemma

private theorem scoreDiff_filter_sum (n : ℕ) (I : Finset ℤ) (P : (Fin n → Bool) → Prop)
    [DecidablePred P] (hP : ∀ ω : Fin n → Bool, P ω ↔ scoreDiff n ω ∈ I) :
    ((((((Finset.univ : Finset (Fin n → Bool)).filter P).card : ℝ) / (2 : ℝ) ^ n : ℝ)) : ℂ) =
      ∑ k ∈ I, ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ) := by
  classical
  have hpart : ((Finset.univ : Finset (Fin n → Bool)).filter P) = I.biUnion (fun k ↦
      (Finset.univ : Finset (Fin n → Bool)).filter (fun ω ↦ scoreDiff n ω = k)) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h ↦ ⟨scoreDiff n ω, (hP ω).mp h, rfl⟩, fun ⟨k, hk, hω⟩ ↦ (hP ω).mpr (hω ▸ hk)⟩
  have hdisj : Set.PairwiseDisjoint (I : Set ℤ) (fun k ↦
      (Finset.univ : Finset (Fin n → Bool)).filter (fun ω ↦ scoreDiff n ω = k)) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [Complex.ofReal_div, hpart, Finset.card_biUnion hdisj]; push_cast; rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coinFlipMeasure_real_setOf]; push_cast; rfl

/-- `winProbDiff n` expressed as `∑_{k = 1}^{n} (P(Y_n = -k) - P(Y_n = k))`. -/
theorem winProbDiff_eq_sum_Ioc (n : ℕ) : (winProbDiff n : ℂ) = ∑ k ∈ Finset.Ioc 0 (n : ℤ),
    (((coinFlipMeasure n).real {ω | scoreDiff n ω = -k} : ℂ) -
      ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ)) := by
  have hbob : (bobWinProb n : ℂ) = ∑ k ∈ Finset.Ico (-(n : ℤ)) 0,
      ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ) := by
    rw [bobWinProb_eq_card_div]; refine scoreDiff_filter_sum n _ _ fun ω ↦ ?_
    have hle := abs_scoreDiff_le n ω; rw [abs_le, scoreDiff_def] at hle
    rw [scoreDiff_def, Finset.mem_Ico]; omega
  have halice : (aliceWinProb n : ℂ) = ∑ k ∈ Finset.Ioc 0 (n : ℤ),
      ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ) := by
    rw [aliceWinProb_eq_card_div]; refine scoreDiff_filter_sum n _ _ fun ω ↦ ?_
    have hle := abs_scoreDiff_le n ω; rw [abs_le, scoreDiff_def] at hle
    rw [scoreDiff_def, Finset.mem_Ioc]; omega
  rw [winProbDiff_def, Complex.ofReal_sub, hbob, halice]
  have hbij : (∑ k ∈ Finset.Ico (-(n : ℤ)) 0,
      ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ)) =
      ∑ k ∈ Finset.Ioc 0 (n : ℤ), ((coinFlipMeasure n).real {ω | scoreDiff n ω = -k} : ℂ) :=
    Finset.sum_bij (fun k _ ↦ -k)
      (fun k hk ↦ by simp only [Finset.mem_Ico, Finset.mem_Ioc] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨-k, by simp only [Finset.mem_Ioc, Finset.mem_Ico] at hk ⊢; omega, by simp⟩)
      (fun _ _ ↦ by simp)
  rw [hbij, ← Finset.sum_sub_distrib]
private theorem residue_zpow_zero (j : ℤ) :
    TauCeti.Contour.residue (fun z : ℂ ↦ z ^ j) 0 = if j = -1 then 1 else 0 := by
  rcases eq_or_ne j (-1) with rfl | hj
  · rw [ite_eq_left rfl, show (fun z : ℂ ↦ z ^ (-1 : ℤ)) = fun z ↦ (1 : ℂ) / (z - 0) ^ (0 + 1)
      from funext fun z ↦ by simp, TauCeti.Contour.residue_const_div_sub_pow]; simp
  · rw [ite_eq_right hj]; rcases le_or_gt 0 j with hj0 | hj0
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
      exact TauCeti.Contour.residue_eq_zero_of_analyticAt
        (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ z ^ (m : ℤ)) 0)
    · have hk : 1 ≤ (-1 - j).toNat := by omega
      have heq : (fun z : ℂ ↦ z ^ j) = fun z ↦ (1 : ℂ) / (z - 0) ^ ((-1 - j).toNat + 1) := by
        ext z; have hexp : -((((-1 - j).toNat + 1 : ℕ) : ℤ)) = j := by omega
        rw [sub_zero, one_div, ← zpow_natCast, ← zpow_neg, hexp]
      rw [heq, TauCeti.Contour.residue_const_div_sub_pow]; simp [Nat.ne_of_gt hk]
private theorem analyticAt_pgf (n : ℕ) {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (pgf n) z := by
  change AnalyticAt ℂ (fun w ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ) * w ^ k) z
  exact Finset.analyticAt_fun_sum _ fun k _ ↦
    analyticAt_const.mul (AnalyticAt.fun_zpow (by fun_prop) hz)

/-- Residue-theorem extraction of `P(Y_n = k)` from `\phi_n(z)`. -/
theorem measure_scoreDiff_eq_circleIntegral (n : ℕ) (k : ℤ) {r : ℝ} (hr : 0 < r) :
    ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, r), z ^ (-1 - k) * pgf n z := by
  let f : ℂ → ℂ := fun z ↦ z ^ (-1 - k) * pgf n z
  have hf_mero : MeromorphicOn f (Metric.closedBall 0 r) := fun z _ ↦ by dsimp [f, pgf]; fun_prop
  have hS : (({0} : Finset ℂ) : Set ℂ) ⊆ Metric.ball 0 r := by
    intro z hz; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz; subst hz
    exact Metric.mem_ball_self hr
  have hres_th := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    hr {0} hf_mero hS (fun z _ hlt ↦ by
      by_contra hz0; simp only [Finset.mem_singleton] at hz0
      exact (((AnalyticAt.fun_zpow (by fun_prop) hz0).mul
        (analyticAt_pgf n hz0)).meromorphicOrderAt_nonneg.not_gt hlt).elim)
  simp only [Finset.sum_singleton] at hres_th
  have hres0 : TauCeti.Contour.residue f 0 =
      ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ) := by
    have hger : f =ᶠ[𝓝[≠] 0] (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        fun z ↦ ((coinFlipMeasure n).real {ω | scoreDiff n ω = j} : ℂ) * z ^ (-1 - k + j)) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [f, pgf_def, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← mul_assoc, mul_comm (z ^ (-1 - k)), mul_assoc, ← zpow_add₀ hz]
    rw [TauCeti.Contour.residue_congr_nhdsNE hger,
      TauCeti.Contour.residue_sum _ fun j _ ↦ by fun_prop]
    have hterm : ∀ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), TauCeti.Contour.residue (fun z ↦
        ((coinFlipMeasure n).real {ω | scoreDiff n ω = j} : ℂ) * z ^ (-1 - k + j)) 0 =
        if j = k then ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ) else 0 := by
      intro j _; rw [TauCeti.Contour.residue_const_mul, residue_zpow_zero]
      rcases eq_or_ne j k with rfl | hjk
      · simp
      · have hne : -1 - k + j ≠ -1 := by omega;
        simp [hne, hjk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · rw [measure_scoreDiff_eq_zero_of_lt (abs_gt_pred_of_notMem_Icc hk), Complex.ofReal_zero]
  rw [hres_th, hres0, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

/-- Laurent-polynomial form of `(\phi_n(z) - \phi_n(1/z)) / (1 - z)` with `z = 1` resolved. -/
noncomputable def laurentIntegrand (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Ioc 0 (n : ℤ), (((coinFlipMeasure n).real {ω | scoreDiff n ω = -k} : ℂ) -
    ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ)) * ∑ j ∈ Finset.Ico (-k) k, z ^ j
theorem laurentIntegrand_def (n : ℕ) (z : ℂ) : laurentIntegrand n z = ∑ k ∈ Finset.Ioc 0 (n : ℤ),
    (((coinFlipMeasure n).real {ω | scoreDiff n ω = -k} : ℂ) -
      ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ)) *
      ∑ j ∈ Finset.Ico (-k) k, z ^ j := rfl
private theorem laurentIntegrand_eq_sum (n : ℕ) :
    laurentIntegrand n = ∑ k ∈ Finset.Ioc 0 (n : ℤ), fun z : ℂ ↦
      (((coinFlipMeasure n).real {ω | scoreDiff n ω = -k} : ℂ) -
        ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ)) *
        ∑ j ∈ Finset.Ico (-k) k, z ^ j := by ext z; simp [laurentIntegrand_def]
private theorem one_sub_mul_sum_Ico_zpow {z : ℂ} (hz : z ≠ 0) {k : ℤ} (hk : 0 ≤ k) :
    (1 - z) * ∑ j ∈ Finset.Ico (-k) k, z ^ j = z ^ (-k) - z ^ k := by
  rw [sub_mul, one_mul, Finset.mul_sum]
  have hshift : (∑ j ∈ Finset.Ico (-k) k, z * z ^ j) =
      ∑ j ∈ Finset.Ico (-k + 1) (k + 1), z ^ j :=
    Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ by simp only [Finset.mem_Ico] at hj ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, by simp only [Finset.mem_Ico] at hj ⊢; omega, by omega⟩)
      (fun j _ ↦ by rw [mul_comm, ← zpow_add_one₀ hz])
  rw [hshift]; rcases eq_or_lt_of_le hk with rfl | hkpos
  · simp
  · have h1 : Finset.Ico (-k) k = insert (-k) (Finset.Ico (-k + 1) k) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h2 : Finset.Ico (-k + 1) (k + 1) = insert k (Finset.Ico (-k + 1) k) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring

/-- Outside `{0, 1}`, `laurentIntegrand n z` equals `(\phi_n(z) - \phi_n(1/z)) / (1 - z)`. -/
theorem laurentIntegrand_eq_pgf_div (n : ℕ) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    laurentIntegrand n z = (pgf n z - pgf n z⁻¹) / (1 - z) := by
  rw [eq_div_iff (sub_ne_zero.mpr hz1.symm), mul_comm, laurentIntegrand_def, Finset.mul_sum]
  have hLHS : (∑ k ∈ Finset.Ioc 0 (n : ℤ), (1 - z) *
        ((((coinFlipMeasure n).real {ω | scoreDiff n ω = -k} : ℂ) -
          ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ)) *
          ∑ j ∈ Finset.Ico (-k) k, z ^ j)) =
      ∑ k ∈ Finset.Ioc 0 (n : ℤ), (((coinFlipMeasure n).real {ω | scoreDiff n ω = -k} : ℂ) -
        ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ)) * (z ^ (-k) - z ^ k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [← mul_assoc, mul_comm (1 - z), mul_assoc,
        one_sub_mul_sum_Ico_zpow hz0 (le_of_lt (Finset.mem_Ioc.mp hk).1)]
  rw [hLHS, pgf_def, pgf_def, ← Finset.sum_sub_distrib]
  have hpart : Finset.Icc (-(n : ℤ)) (n : ℤ) =
      Finset.Ico (-(n : ℤ)) 0 ∪ insert 0 (Finset.Ioc 0 (n : ℤ)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_Ioc]; omega
  have hdisj1 : Disjoint (Finset.Ico (-(n : ℤ)) 0) (insert 0 (Finset.Ioc 0 (n : ℤ))) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc] at hk1 hk2; omega
  rw [hpart, Finset.sum_union hdisj1, Finset.sum_insert (by simp)]
  have hneg : (∑ k ∈ Finset.Ico (-(n : ℤ)) 0,
      (((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ) * z ^ k -
        ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ) * (z⁻¹) ^ k)) =
      ∑ k ∈ Finset.Ioc 0 (n : ℤ),
        ((coinFlipMeasure n).real {ω | scoreDiff n ω = -k} : ℂ) * (z ^ (-k) - z ^ k) :=
    Finset.sum_bij (fun k _ ↦ -k)
      (fun k hk ↦ by simp only [Finset.mem_Ico, Finset.mem_Ioc] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨-k, by simp only [Finset.mem_Ioc, Finset.mem_Ico] at hk ⊢; omega, by simp⟩)
      (fun k _ ↦ by rw [inv_zpow, ← zpow_neg, neg_neg]; ring)
  have hpos : (∑ k ∈ Finset.Ioc 0 (n : ℤ),
      (((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ) * z ^ k -
        ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ) * (z⁻¹) ^ k)) =
      ∑ k ∈ Finset.Ioc 0 (n : ℤ),
        (-((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ)) * (z ^ (-k) - z ^ k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [inv_zpow, ← zpow_neg]; ring
  rw [hneg, hpos]; simp only [zpow_zero, mul_one, sub_self, zero_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
private theorem analyticAt_laurentIntegrand (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (laurentIntegrand n) z := by
  change AnalyticAt ℂ (fun w ↦ ∑ k ∈ Finset.Ioc 0 (n : ℤ),
    (((coinFlipMeasure n).real {ω | scoreDiff n ω = -k} : ℂ) -
      ((coinFlipMeasure n).real {ω | scoreDiff n ω = k} : ℂ)) *
      ∑ j ∈ Finset.Ico (-k) k, w ^ j) z
  exact Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul
    (Finset.analyticAt_fun_sum _ fun j _ ↦ AnalyticAt.fun_zpow (by fun_prop) hz)
private theorem meromorphicAt_laurentIntegrand (n : ℕ) (z : ℂ) :
    MeromorphicAt (laurentIntegrand n) z := by rw [laurentIntegrand_eq_sum]; fun_prop
private theorem residue_laurentIntegrand_zero (n : ℕ) :
    TauCeti.Contour.residue (laurentIntegrand n) 0 = (winProbDiff n : ℂ) := by
  rw [laurentIntegrand_eq_sum, TauCeti.Contour.residue_sum _ fun k _ ↦ by fun_prop,
    winProbDiff_eq_sum_Ioc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [TauCeti.Contour.residue_const_mul, show (fun z : ℂ ↦ ∑ j ∈ Finset.Ico (-k) k, z ^ j) =
      ∑ j ∈ Finset.Ico (-k) k, fun z : ℂ ↦ z ^ j from funext fun z ↦ by simp,
    TauCeti.Contour.residue_sum _ fun j _ ↦ by fun_prop]
  have hkpos : 0 < k := (Finset.mem_Ioc.mp hk).1
  have hm1 : (-1 : ℤ) ∈ Finset.Ico (-k) k := by simp only [Finset.mem_Ico]; omega
  rw [Finset.sum_congr rfl fun j _ ↦ residue_zpow_zero j,
    Finset.sum_eq_single_of_mem (-1) hm1 (fun j _ hj ↦ ite_eq_right hj), ite_eq_left rfl, mul_one]
private theorem laurentIntegrand_eq_matrix_div {n : ℕ} (hn : 0 < n) {z : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) : laurentIntegrand n z = (2 : ℂ) ^ (-(n : ℤ)) * dotProduct onesVec
      ((stepMatrix z ^ (n - 1) - stepMatrix z⁻¹ ^ (n - 1)) *ᵥ onesVec) / (1 - z) := by
  rw [laurentIntegrand_eq_pgf_div n hz0 hz1, pgf_eq_dotProduct_stepMatrix hn hz0,
    pgf_eq_dotProduct_stepMatrix hn (inv_ne_zero hz0), Matrix.sub_mulVec, dotProduct_sub]; ring
private theorem circleMap_ne_one_of_Ioo {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) : circleMap 0 r θ ≠ 1 := by
  intro h1; have hr1 : r = 1 := by simpa [abs_of_pos hr] using congrArg norm h1
  subst hr1; have hre := congrArg Complex.re h1; have him := congrArg Complex.im h1
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I_re,
    Complex.one_re, Complex.exp_ofReal_mul_I_im, Complex.one_im] at hre him
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp him
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (by nlinarith [Real.pi_pos, hθ.1] : 0 < (k : ℝ))
  have hk2 : k < (2 : ℤ) := by exact_mod_cast (by nlinarith [Real.pi_pos, hθ.2] : (k : ℝ) < 2)
  have hk1 : k = 1 := by omega
  subst hk1; simp only [Int.cast_one, one_mul] at hk; rw [← hk, Real.cos_pi] at hre; norm_num at hre

/-- Circle-contour integral formula for `\Delta_n` on `C(0, r)`. -/
theorem complex_lemma_circle {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    (winProbDiff n : ℂ) =
      (2 : ℂ) ^ (-(n : ℤ)) * (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, r),
        dotProduct onesVec ((stepMatrix z ^ (n - 1) - stepMatrix z⁻¹ ^ (n - 1)) *ᵥ onesVec) /
          (1 - z) := by
  have hS : (({0} : Finset ℂ) : Set ℂ) ⊆ Metric.ball 0 r := by
    intro z hz; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz; subst hz
    exact Metric.mem_ball_self hr
  have hcirc := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    hr {0} (fun z _ ↦ meromorphicAt_laurentIntegrand n z) hS (fun z _ hlt ↦ by
      by_contra hz0; simp only [Finset.mem_singleton] at hz0
      exact ((analyticAt_laurentIntegrand n hz0).meromorphicOrderAt_nonneg.not_gt hlt).elim)
  simp only [Finset.sum_singleton, residue_laurentIntegrand_zero] at hcirc
  have hcongr : circleIntegral (laurentIntegrand n) 0 r =
      circleIntegral (fun z ↦ (2 : ℂ) ^ (-(n : ℤ)) * dotProduct onesVec
        ((stepMatrix z ^ (n - 1) - stepMatrix z⁻¹ ^ (n - 1)) *ᵥ onesVec) / (1 - z)) 0 r := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ θ : ℝ, θ ≠ 2 * Real.pi := by rw [ae_iff]; simp [measure_singleton _]
    filter_upwards [hne] with θ hθ2 hmem
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at hmem; simp only [smul_eq_mul]; congr 1
    exact laurentIntegrand_eq_matrix_div hn (circleMap_ne_center hr.ne')
      (circleMap_ne_one_of_Ioo hr ⟨hmem.1, lt_of_le_of_ne hmem.2 hθ2⟩)
  have hconst : circleIntegral (fun z ↦ (2 : ℂ) ^ (-(n : ℤ)) * dotProduct onesVec
        ((stepMatrix z ^ (n - 1) - stepMatrix z⁻¹ ^ (n - 1)) *ᵥ onesVec) / (1 - z)) 0 r =
      (2 : ℂ) ^ (-(n : ℤ)) * circleIntegral (fun z ↦ dotProduct onesVec
        ((stepMatrix z ^ (n - 1) - stepMatrix z⁻¹ ^ (n - 1)) *ᵥ onesVec) / (1 - z)) 0 r := by
    rw [← circleIntegral.integral_const_mul]
    exact circleIntegral.integral_congr hr.le fun z _ ↦ by ring
  rw [hcongr, hconst] at hcirc
  rw [show (winProbDiff n : ℂ) = (2 * Real.pi * Complex.I)⁻¹ * (2 * Real.pi * Complex.I *
    (winProbDiff n : ℂ)) by rw [← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul],
    ← hcirc]; ring

/-- General simple-contour integral formula for `\Delta_n`. -/
theorem complex_lemma {n : ℕ} (hn : 0 < n) {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (h0 : ∀ t ∈ Set.uIcc a b, γ t ≠ 0) (hinj : Set.InjOn γ (Set.Ioo a b))
    (hwind : TauCeti.Contour.windingNumber γ a b 0 = 1) :
    (winProbDiff n : ℂ) =
      (2 : ℂ) ^ (-(n : ℤ)) * (2 * Real.pi * Complex.I)⁻¹ * ∫ t in a..b, deriv γ t *
        (dotProduct onesVec
          ((stepMatrix (γ t) ^ (n - 1) - stepMatrix (γ t)⁻¹ ^ (n - 1)) *ᵥ onesVec) /
          (1 - γ t)) := by
  have hdiff : DifferentiableOn ℂ (laurentIntegrand n)
      (Set.univ \ (({0} : Finset ℂ) : Set ℂ)) := fun z hz ↦
    (analyticAt_laurentIntegrand n (by simpa using hz.2)).differentiableAt.differentiableWithinAt
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous isOpen_univ hdiff
    (fun s _ _ ↦ meromorphicAt_laurentIntegrand n s) hγ (fun _ _ ↦ Set.mem_univ _) hclosed
    (fun t ht hmem ↦ h0 t ht (by simpa using hmem))
    (TauCeti.Contour.isNullHomologous_univ γ a b)
  simp only [Finset.sum_singleton, hwind, one_mul, residue_laurentIntegrand_zero,
    smul_eq_mul] at hres
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → deriv γ t * laurentIntegrand n (γ t) =
      deriv γ t * ((2 : ℂ) ^ (-(n : ℤ)) * dotProduct onesVec ((stepMatrix (γ t) ^ (n - 1) -
        stepMatrix (γ t)⁻¹ ^ (n - 1)) *ᵥ onesVec) / (1 - γ t)) := by
    have hfin : ({t ∈ Set.Ioo a b | γ t = 1}).Finite :=
      Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ hinj ht₁.1 ht₂.1 (ht₁.2.trans ht₂.2.symm)
    have hfin_ioc : ({t ∈ Set.uIoc a b | γ t = 1}).Finite := (hfin.insert b).subset fun t ht ↦ by
      rw [Set.uIoc_of_le hab] at ht; rcases eq_or_lt_of_le ht.1.2 with rfl | htb
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨⟨ht.1.1, htb⟩, ht.2⟩
    have hne1 : ∀ᵐ t ∂volume, t ∉ {t ∈ Set.uIoc a b | γ t = 1} := by
      rw [ae_iff]; simpa using hfin_ioc.measure_zero volume
    filter_upwards [hne1] with t ht1 hmem; congr 1
    exact laurentIntegrand_eq_matrix_div hn (h0 t (Set.uIoc_subset_uIcc hmem))
      fun heq ↦ ht1 ⟨hmem, heq⟩
  have hconst : (∫ t in a..b, deriv γ t * ((2 : ℂ) ^ (-(n : ℤ)) * dotProduct onesVec
        ((stepMatrix (γ t) ^ (n - 1) - stepMatrix (γ t)⁻¹ ^ (n - 1)) *ᵥ onesVec) /
        (1 - γ t))) = (2 : ℂ) ^ (-(n : ℤ)) * ∫ t in a..b, deriv γ t * (dotProduct onesVec
        ((stepMatrix (γ t) ^ (n - 1) - stepMatrix (γ t)⁻¹ ^ (n - 1)) *ᵥ onesVec) /
        (1 - γ t)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [intervalIntegral.integral_congr_ae hae, hconst] at hres
  rw [show (winProbDiff n : ℂ) = (2 * Real.pi * Complex.I)⁻¹ * (2 * Real.pi * Complex.I *
    (winProbDiff n : ℂ)) by rw [← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul],
    ← hres]; ring

end ComplexLemma

section ResolventAndResidues

/-- Numerator polynomial `P(t, z) = t^3 (z^3 - z^2 - z + 1)` of the resolvent integrand. -/
def genPolyNum (t z : ℂ) : ℂ := t ^ 3 * (z ^ 3 - z ^ 2 - z + 1)
/-- First quadratic factor `t^2 z^2 + (t - 1) z + (t - t^2)` of the resolvent denominator. -/
def genPolyDen₁ (t z : ℂ) : ℂ := t ^ 2 * z ^ 2 + (t - 1) * z + (t - t ^ 2)
/-- Second quadratic factor `(t^2 - t) z^2 + (1 - t) z - t^2` of the resolvent denominator. -/
def genPolyDen₂ (t z : ℂ) : ℂ := (t ^ 2 - t) * z ^ 2 + (1 - t) * z - t ^ 2
/-- Denominator product `Q(t, z) = genPolyDen₁ t z * genPolyDen₂ t z` of the resolvent. -/
def genPolyDen (t z : ℂ) : ℂ := genPolyDen₁ t z * genPolyDen₂ t z
/-- Common discriminant `Δ(t) = 4 t^4 - 4 t^3 + t^2 - 2 t + 1`. -/
def discrimPoly (t : ℂ) : ℂ := 4 * t ^ 4 - 4 * t ^ 3 + t ^ 2 - 2 * t + 1
theorem genPolyNum_def (t z : ℂ) : genPolyNum t z = t ^ 3 * (z ^ 3 - z ^ 2 - z + 1) := rfl
theorem genPolyDen₁_def (t z : ℂ) :
    genPolyDen₁ t z = t ^ 2 * z ^ 2 + (t - 1) * z + (t - t ^ 2) := rfl
theorem genPolyDen₂_def (t z : ℂ) :
    genPolyDen₂ t z = (t ^ 2 - t) * z ^ 2 + (1 - t) * z - t ^ 2 := rfl
theorem genPolyDen_def (t z : ℂ) : genPolyDen t z = genPolyDen₁ t z * genPolyDen₂ t z := rfl
theorem discrimPoly_def (t : ℂ) :
    discrimPoly t = 4 * t ^ 4 - 4 * t ^ 3 + t ^ 2 - 2 * t + 1 := rfl
theorem discrimPoly_eq_factored (t : ℂ) :
    discrimPoly t = (1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1) := by rw [discrimPoly_def]; ring
private theorem dotProduct_onesVec_inv_fin_two {M : Matrix (Fin 2) (Fin 2) ℂ} (hdet : M.det ≠ 0) :
    dotProduct onesVec (M⁻¹ *ᵥ onesVec) = (M 1 1 - M 0 1 - M 1 0 + M 0 0) / M.det := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  rw [Matrix.nonsing_inv_apply M hu, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.adjugate_fin_two, dotProduct, Fin.sum_univ_two, Units.val_inv_eq_inv_val, hu.unit_spec]
  simp only [onesVec_apply, one_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_one,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val']; ring
theorem det_one_sub_smul_stepMatrix (t : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (1 - t • stepMatrix z).det = genPolyDen₂ t z / z := by
  rw [Matrix.det_fin_two]; simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.smul_apply, smul_eq_mul,
    stepMatrix_apply_00, stepMatrix_apply_01, stepMatrix_apply_10, stepMatrix_apply_11,
    genPolyDen₂_def]; field_simp; ring
theorem det_one_sub_smul_stepMatrix_inv (t : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (1 - t • stepMatrix z⁻¹).det = -(genPolyDen₁ t z / z) := by
  rw [Matrix.det_fin_two]; simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.smul_apply, smul_eq_mul,
    stepMatrix_apply_00, stepMatrix_apply_01, stepMatrix_apply_10, stepMatrix_apply_11, inv_inv,
    genPolyDen₁_def]; field_simp; ring

/-- Rational algebraic identity simplifying the resolvent difference integrand. -/
theorem integrand_identity {t z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hq1 : genPolyDen₁ t z ≠ 0) (hq2 : genPolyDen₂ t z ≠ 0) :
    t * (dotProduct onesVec
        (((1 - t • stepMatrix z)⁻¹ - (1 - t • stepMatrix z⁻¹)⁻¹) *ᵥ onesVec)) / (1 - z) =
      genPolyNum t z / genPolyDen t z := by
  have hdet2 : (1 - t • stepMatrix z).det ≠ 0 := by
    rw [det_one_sub_smul_stepMatrix t hz0]; exact div_ne_zero hq2 hz0
  have hdet1 : (1 - t • stepMatrix z⁻¹).det ≠ 0 := by
    rw [det_one_sub_smul_stepMatrix_inv t hz0]; exact neg_ne_zero.mpr (div_ne_zero hq1 hz0)
  rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_onesVec_inv_fin_two hdet2,
    dotProduct_onesVec_inv_fin_two hdet1, det_one_sub_smul_stepMatrix t hz0,
    det_one_sub_smul_stepMatrix_inv t hz0]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.smul_apply, smul_eq_mul,
    stepMatrix_apply_00, stepMatrix_apply_01, stepMatrix_apply_10, stepMatrix_apply_11, inv_inv,
    genPolyNum_def, genPolyDen_def]
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  field_simp [genPolyDen₁_def, genPolyDen₂_def]; rw [genPolyDen₁_def, genPolyDen₂_def]; ring

/-- Inner root `(-t + 1 - √Δ(t)) / (2t^2)` of `genPolyDen₁`. -/
noncomputable def pole₁ (t : ℂ) : ℂ := (-t + 1 - Complex.sqrt (discrimPoly t)) / (2 * t ^ 2)
/-- Outer root `(-t + 1 + √Δ(t)) / (2t^2)` of `genPolyDen₁`. -/
noncomputable def pole₁Out (t : ℂ) : ℂ := (-t + 1 + Complex.sqrt (discrimPoly t)) / (2 * t ^ 2)
/-- Inner root `(t - 1 + √Δ(t)) / (2t^2 - 2t)` of `genPolyDen₂`. -/
noncomputable def pole₂ (t : ℂ) : ℂ := (t - 1 + Complex.sqrt (discrimPoly t)) / (2 * t ^ 2 - 2 * t)
/-- Outer root `(t - 1 - √Δ(t)) / (2t^2 - 2t)` of `genPolyDen₂`. -/
noncomputable def pole₂Out (t : ℂ) : ℂ :=
  (t - 1 - Complex.sqrt (discrimPoly t)) / (2 * t ^ 2 - 2 * t)
theorem pole₁_def (t : ℂ) : pole₁ t = (-t + 1 - Complex.sqrt (discrimPoly t)) / (2 * t ^ 2) := rfl
theorem pole₁Out_def (t : ℂ) :
    pole₁Out t = (-t + 1 + Complex.sqrt (discrimPoly t)) / (2 * t ^ 2) := rfl
theorem pole₂_def (t : ℂ) :
    pole₂ t = (t - 1 + Complex.sqrt (discrimPoly t)) / (2 * t ^ 2 - 2 * t) := rfl
theorem pole₂Out_def (t : ℂ) :
    pole₂Out t = (t - 1 - Complex.sqrt (discrimPoly t)) / (2 * t ^ 2 - 2 * t) := rfl
private theorem two_sq_sub_ne_zero {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) : 2 * t ^ 2 - 2 * t ≠ 0 := by
  rw [show 2 * t ^ 2 - 2 * t = 2 * t * (t - 1) by ring]
  exact mul_ne_zero (mul_ne_zero two_ne_zero ht0) (sub_ne_zero.mpr ht1)
private theorem norm_one_sub_add_sqrt_gt {t : ℂ} (ht : ‖t‖ < 1 / 8) :
    (7 / 8 : ℝ) < ‖1 - t + Complex.sqrt (discrimPoly t)‖ := by
  have hre : (7 / 8 : ℝ) < (1 - t + Complex.sqrt (discrimPoly t)).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re]
    linarith [Complex.sqrt_re_nonneg (discrimPoly t), Complex.re_le_norm t]
  exact hre.trans_le (Complex.re_le_norm _)
private theorem norm_one_sub_bounds {t : ℂ} (ht : ‖t‖ < 1 / 8) :
    (7 / 8 : ℝ) < ‖1 - t‖ ∧ ‖1 - t‖ < 9 / 8 :=
  ⟨by have h := norm_sub_norm_le (1 : ℂ) t; rw [norm_one] at h; linarith,
   (norm_sub_le (1 : ℂ) t).trans_lt (by rw [norm_one]; linarith)⟩
private theorem pole₁_eq_rat {t : ℂ} (ht0 : t ≠ 0)
    (hs : 1 - t + Complex.sqrt (discrimPoly t) ≠ 0) :
    pole₁ t = 2 * t * (1 - t) / (1 - t + Complex.sqrt (discrimPoly t)) := by
  rw [pole₁_def, div_eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht0)) hs]
  have hsq : Complex.sqrt (discrimPoly t) ^ 2 = discrimPoly t := Complex.sq_sqrt _
  calc (-t + 1 - Complex.sqrt (discrimPoly t)) * (1 - t + Complex.sqrt (discrimPoly t))
      = (1 - t) ^ 2 - Complex.sqrt (discrimPoly t) ^ 2 := by ring
    _ = 2 * t * (1 - t) * (2 * t ^ 2) := by rw [hsq, discrimPoly_def]; ring
private theorem pole₂_eq_rat {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (hs : 1 - t + Complex.sqrt (discrimPoly t) ≠ 0) :
    pole₂ t = 2 * t ^ 2 / (1 - t + Complex.sqrt (discrimPoly t)) := by
  rw [pole₂_def, div_eq_div_iff (two_sq_sub_ne_zero ht0 ht1) hs]
  have hsq : Complex.sqrt (discrimPoly t) ^ 2 = discrimPoly t := Complex.sq_sqrt _
  calc (t - 1 + Complex.sqrt (discrimPoly t)) * (1 - t + Complex.sqrt (discrimPoly t))
      = Complex.sqrt (discrimPoly t) ^ 2 - (1 - t) ^ 2 := by ring
    _ = 2 * t ^ 2 * (2 * t ^ 2 - 2 * t) := by rw [hsq, discrimPoly_def]; ring
private theorem norm_pole₁_lt {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1 / 8) : ‖pole₁ t‖ < 1 / 2 := by
  have hs7 := norm_one_sub_add_sqrt_gt ht
  have hsne : 1 - t + Complex.sqrt (discrimPoly t) ≠ 0 := norm_pos_iff.mp (by linarith)
  have h1t := (norm_one_sub_bounds ht).2; have htp : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have hnum : 2 * ‖t‖ * ‖1 - t‖ < 2 * (1 / 8) * (9 / 8) := by nlinarith [norm_nonneg (1 - t)]
  rw [pole₁_eq_rat ht0 hsne, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
    div_lt_iff₀ (by linarith)]; nlinarith
private theorem norm_pole₂_lt {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1 / 8) : ‖pole₂ t‖ < 1 / 2 := by
  have ht1 : t ≠ 1 := fun h ↦ by subst h; norm_num at ht
  have hs7 := norm_one_sub_add_sqrt_gt ht
  have hsne : 1 - t + Complex.sqrt (discrimPoly t) ≠ 0 := norm_pos_iff.mp (by linarith)
  have hnum : 2 * ‖t‖ ^ 2 < 2 * (1 / 8 : ℝ) ^ 2 := by nlinarith [norm_nonneg t]
  rw [pole₂_eq_rat ht0 ht1 hsne, norm_div, norm_mul, Complex.norm_ofNat, norm_pow,
    div_lt_iff₀ (by linarith)]; nlinarith
private theorem norm_pole₁Out_gt {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1 / 8) :
    1 / 2 < ‖pole₁Out t‖ := by
  have hs7 := norm_one_sub_add_sqrt_gt ht; have hden : 0 < 2 * ‖t‖ ^ 2 := by positivity
  have hden_lt : 2 * ‖t‖ ^ 2 < 2 * (1 / 8 : ℝ) ^ 2 := by nlinarith [norm_nonneg t]
  rw [pole₁Out_def, show -t + 1 + Complex.sqrt (discrimPoly t) =
    1 - t + Complex.sqrt (discrimPoly t) by ring, norm_div, norm_mul, Complex.norm_ofNat, norm_pow,
    lt_div_iff₀ hden]; nlinarith
private theorem norm_pole₂Out_gt {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1 / 8) :
    1 / 2 < ‖pole₂Out t‖ := by
  have hs7 := norm_one_sub_add_sqrt_gt ht; have ⟨h1t_pos, h1t_lt⟩ := norm_one_sub_bounds ht
  have htp : 0 < ‖t‖ := norm_pos_iff.mpr ht0; have hden : 0 < 2 * ‖t‖ * ‖1 - t‖ := by positivity
  have hden_lt : 2 * ‖t‖ * ‖1 - t‖ < 2 * (1 / 8) * (9 / 8) := by nlinarith
  have heq : pole₂Out t = (1 - t + Complex.sqrt (discrimPoly t)) / (2 * t * (1 - t)) := by
    rw [pole₂Out_def]; calc (t - 1 - Complex.sqrt (discrimPoly t)) / (2 * t ^ 2 - 2 * t)
        = (-(1 - t + Complex.sqrt (discrimPoly t))) / (-(2 * t * (1 - t))) := by ring
      _ = _ := neg_div_neg_eq _ _
  rw [heq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, lt_div_iff₀ hden]; nlinarith
private theorem pole₁_ne_pole₂ {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1 / 8) : pole₁ t ≠ pole₂ t := by
  have ht1 : t ≠ 1 := fun h ↦ by subst h; norm_num at ht
  have hs7 := norm_one_sub_add_sqrt_gt ht
  have hsne : 1 - t + Complex.sqrt (discrimPoly t) ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [pole₁_eq_rat ht0 hsne, pole₂_eq_rat ht0 ht1 hsne]; intro heq
  have hmul := congrArg (· * (1 - t + Complex.sqrt (discrimPoly t))) heq
  simp only [div_mul_cancel₀ _ hsne] at hmul
  have h2t1 : 2 * t = 1 := by
    rcases mul_eq_zero.mp (show 2 * t * (1 - 2 * t) = 0 by linear_combination hmul) with h | h
    · exact absurd h (mul_ne_zero two_ne_zero ht0)
    · linear_combination -h
  have hn : ‖(2 : ℂ) * t‖ = 1 := by rw [h2t1, norm_one]
  rw [norm_mul, Complex.norm_ofNat] at hn; linarith

/-- Factorization of `genPolyDen₁ t z` into linear factors. -/
theorem genPolyDen₁_eq_factorized {t : ℂ} (ht0 : t ≠ 0) (z : ℂ) :
    genPolyDen₁ t z = t ^ 2 * (z - pole₁ t) * (z - pole₁Out t) := by
  have h2t : 2 * t ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 ht0)
  rw [genPolyDen₁_def, pole₁_def, pole₁Out_def]
  have hsq : Complex.sqrt (discrimPoly t) ^ 2 = discrimPoly t := Complex.sq_sqrt _
  have hden : 4 * t ^ 4 ≠ 0 := by rw [show 4 * t ^ 4 = (2 * t ^ 2) ^ 2 by ring]; positivity
  rw [mul_assoc, show (z - (-t + 1 - Complex.sqrt (discrimPoly t)) / (2 * t ^ 2)) *
      (z - (-t + 1 + Complex.sqrt (discrimPoly t)) / (2 * t ^ 2)) = ((2 * t ^ 2 * z + t - 1) ^ 2 -
        Complex.sqrt (discrimPoly t) ^ 2) / (4 * t ^ 4) by field_simp; ring,
    hsq, discrimPoly_def]; field_simp; ring

/-- Factorization of `genPolyDen₂ t z` into linear factors. -/
theorem genPolyDen₂_eq_factorized {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (z : ℂ) :
    genPolyDen₂ t z = (t ^ 2 - t) * (z - pole₂ t) * (z - pole₂Out t) := by
  have hden := two_sq_sub_ne_zero ht0 ht1; rw [genPolyDen₂_def, pole₂_def, pole₂Out_def]
  have hsq : Complex.sqrt (discrimPoly t) ^ 2 = discrimPoly t := Complex.sq_sqrt _
  rw [mul_assoc, show (z - (t - 1 + Complex.sqrt (discrimPoly t)) / (2 * t ^ 2 - 2 * t)) *
      (z - (t - 1 - Complex.sqrt (discrimPoly t)) / (2 * t ^ 2 - 2 * t)) =
      ((2 * (t ^ 2 - t) * z + 1 - t) ^ 2 - Complex.sqrt (discrimPoly t) ^ 2) /
        (2 * t ^ 2 - 2 * t) ^ 2 by field_simp; ring, hsq, discrimPoly_def]; field_simp; ring

private theorem hasDerivAt_genPolyDen (t z : ℂ) :
    HasDerivAt (genPolyDen t) ((2 * t ^ 2 * z + (t - 1)) * genPolyDen₂ t z +
      genPolyDen₁ t z * (2 * (t ^ 2 - t) * z + (1 - t))) z := by
  have hid : HasDerivAt (fun w : ℂ ↦ w) 1 z := hasDerivAt_id z
  have hd1 : HasDerivAt (genPolyDen₁ t) (2 * t ^ 2 * z + (t - 1)) z := by
    convert (((hid.pow 2).const_mul (t ^ 2)).add (hid.const_mul (t - 1))).add_const (t - t ^ 2)
      using 1 <;> [ext w; ring]; simp [genPolyDen₁_def]
  have hd2 : HasDerivAt (genPolyDen₂ t) (2 * (t ^ 2 - t) * z + (1 - t)) z := by
    convert (((hid.pow 2).const_mul (t ^ 2 - t)).add (hid.const_mul (1 - t))).sub_const (t ^ 2)
      using 1 <;> [ext w; ring]; simp [genPolyDen₂_def]
  convert hd1.mul hd2 using 1; ext w; simp [genPolyDen_def]
private theorem deriv_genPolyDen_pole₁ {t : ℂ} (ht0 : t ≠ 0) :
    deriv (genPolyDen t) (pole₁ t) = -Complex.sqrt (discrimPoly t) * genPolyDen₂ t (pole₁ t) := by
  have h2t : 2 * t ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 ht0)
  have hp : genPolyDen₁ t (pole₁ t) = 0 := by
    rw [genPolyDen₁_eq_factorized ht0, sub_self, mul_zero, zero_mul]
  rw [(hasDerivAt_genPolyDen t (pole₁ t)).deriv, hp, zero_mul, add_zero]
  congr 1; rw [pole₁_def]; field_simp; ring
private theorem deriv_genPolyDen_pole₂ {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    deriv (genPolyDen t) (pole₂ t) = Complex.sqrt (discrimPoly t) * genPolyDen₁ t (pole₂ t) := by
  have hden := two_sq_sub_ne_zero ht0 ht1
  have hp : genPolyDen₂ t (pole₂ t) = 0 := by
    rw [genPolyDen₂_eq_factorized ht0 ht1, sub_self, mul_zero, zero_mul]
  rw [(hasDerivAt_genPolyDen t (pole₂ t)).deriv, hp, mul_zero, zero_add,
    mul_comm (genPolyDen₁ t (pole₂ t))]
  congr 1; rw [pole₂_def]; field_simp; ring
private theorem genPolyDen₂_pole₁_ne_zero {t : ℂ} (ht0 : t ≠ 0) (h2t : 2 * t - 1 ≠ 0) :
    genPolyDen₂ t (pole₁ t) ≠ 0 := by
  have h2t2 : 2 * t ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 ht0)
  set s := Complex.sqrt (discrimPoly t)
  have hs : s ^ 2 = 4 * t ^ 4 - 4 * t ^ 3 + t ^ 2 - 2 * t + 1 := by simp [s, discrimPoly_def]
  have hs4 : s ^ 4 = (4 * t ^ 4 - 4 * t ^ 3 + t ^ 2 - 2 * t + 1) ^ 2 := by rw [← hs]; ring
  have hprod : t ^ 2 * genPolyDen₂ t (pole₁ t) * genPolyDen₂ t (pole₁Out t) = (2 * t - 1) ^ 3 := by
    rw [genPolyDen₂_def, genPolyDen₂_def, pole₁_def, pole₁Out_def]
    change t ^ 2 * ((t ^ 2 - t) * ((-t + 1 - s) / (2 * t ^ 2)) ^ 2 + (1 - t) *
        ((-t + 1 - s) / (2 * t ^ 2)) - t ^ 2) * ((t ^ 2 - t) * ((-t + 1 + s) / (2 * t ^ 2)) ^ 2 +
        (1 - t) * ((-t + 1 + s) / (2 * t ^ 2)) - t ^ 2) = (2 * t - 1) ^ 3
    field_simp; ring_nf; simp only [hs, hs4]; ring
  intro h0; rw [h0, mul_zero, zero_mul] at hprod; exact h2t (eq_zero_of_pow_eq_zero hprod.symm)
private theorem genPolyDen₁_pole₂_ne_zero {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (h2t : 2 * t - 1 ≠ 0) : genPolyDen₁ t (pole₂ t) ≠ 0 := by
  have hden := two_sq_sub_ne_zero ht0 ht1; set s := Complex.sqrt (discrimPoly t)
  have hs : s ^ 2 = 4 * t ^ 4 - 4 * t ^ 3 + t ^ 2 - 2 * t + 1 := by simp [s, discrimPoly_def]
  have hs4 : s ^ 4 = (4 * t ^ 4 - 4 * t ^ 3 + t ^ 2 - 2 * t + 1) ^ 2 := by rw [← hs]; ring
  have hprod : (t - 1) ^ 2 * genPolyDen₁ t (pole₂ t) * genPolyDen₁ t (pole₂Out t) =
      (2 * t - 1) ^ 3 := by
    rw [genPolyDen₁_def, genPolyDen₁_def, pole₂_def, pole₂Out_def]
    change (t - 1) ^ 2 * (t ^ 2 * ((t - 1 + s) / (2 * t ^ 2 - 2 * t)) ^ 2 + (t - 1) *
        ((t - 1 + s) / (2 * t ^ 2 - 2 * t)) + (t - t ^ 2)) * (t ^ 2 * ((t - 1 - s) /
        (2 * t ^ 2 - 2 * t)) ^ 2 + (t - 1) * ((t - 1 - s) / (2 * t ^ 2 - 2 * t)) +
        (t - t ^ 2)) = (2 * t - 1) ^ 3
    field_simp; ring_nf; simp only [hs, hs4]; ring
  intro h0; rw [h0, mul_zero, zero_mul] at hprod; exact h2t (eq_zero_of_pow_eq_zero hprod.symm)

/-- Algebraic residue identity: the sum of residues at the two inner poles equals `genFunc t`. -/
theorem residue_sum_eq_genFunc {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (h2t : 2 * t - 1 ≠ 0)
    (hdisc : discrimPoly t ≠ 0) :
    genPolyNum t (pole₁ t) / deriv (genPolyDen t) (pole₁ t) +
      genPolyNum t (pole₂ t) / deriv (genPolyDen t) (pole₂ t) = genFunc t := by
  set s := Complex.sqrt (discrimPoly t)
  have hsne : s ≠ 0 := fun h ↦ hdisc (by
    rw [← Complex.sq_sqrt (discrimPoly t), show Complex.sqrt (discrimPoly t) = s from rfl, h]; ring)
  have hq2ne := genPolyDen₂_pole₁_ne_zero ht0 h2t
  have hq1ne := genPolyDen₁_pole₂_ne_zero ht0 ht1 h2t
  rw [deriv_genPolyDen_pole₁ ht0, deriv_genPolyDen_pole₂ ht0 ht1, genFunc_def,
    ← discrimPoly_eq_factored]
  change genPolyNum t (pole₁ t) / (-s * genPolyDen₂ t (pole₁ t)) +
      genPolyNum t (pole₂ t) / (s * genPolyDen₁ t (pole₂ t)) = 1 / (2 * s) - 1 / (2 * (1 - t))
  have h2t2 : 2 * t ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 ht0)
  have h2tt : 2 * t ^ 2 - 2 * t ≠ 0 := two_sq_sub_ne_zero ht0 ht1
  have hneg2 : -2 * t ^ 2 ≠ 0 := by
    rw [show -2 * t ^ 2 = -(2 * t ^ 2) by ring]; exact neg_ne_zero.mpr h2t2
  set P₁ := (-t + 1 - s) ^ 3 - 2 * t ^ 2 * (-t + 1 - s) ^ 2 -
    (2 * t ^ 2) ^ 2 * (-t + 1 - s) + (2 * t ^ 2) ^ 3
  set D₁ := (t ^ 2 - t) * (-t + 1 - s) ^ 2 + (1 - t) * (2 * t ^ 2) * (-t + 1 - s) -
    t ^ 2 * (2 * t ^ 2) ^ 2
  set P₂ := (t - 1 + s) ^ 3 - (2 * t ^ 2 - 2 * t) * (t - 1 + s) ^ 2 -
    (2 * t ^ 2 - 2 * t) ^ 2 * (t - 1 + s) + (2 * t ^ 2 - 2 * t) ^ 3
  set D₂ := t ^ 2 * (t - 1 + s) ^ 2 + (t - 1) * (2 * t ^ 2 - 2 * t) * (t - 1 + s) +
    (t - t ^ 2) * (2 * t ^ 2 - 2 * t) ^ 2
  have hD1 : D₁ ≠ 0 := fun h ↦ hq2ne (by
    rw [genPolyDen₂_def, pole₁_def, show (t ^ 2 - t) * ((-t + 1 - s) / (2 * t ^ 2)) ^ 2 +
      (1 - t) * ((-t + 1 - s) / (2 * t ^ 2)) - t ^ 2 = D₁ / (2 * t ^ 2) ^ 2 by
      dsimp [D₁]; field_simp, h, zero_div])
  have hD2 : D₂ ≠ 0 := fun h ↦ hq1ne (by
    rw [genPolyDen₁_def, pole₂_def, show t ^ 2 * ((t - 1 + s) / (2 * t ^ 2 - 2 * t)) ^ 2 +
      (t - 1) * ((t - 1 + s) / (2 * t ^ 2 - 2 * t)) + (t - t ^ 2) =
      D₂ / (2 * t ^ 2 - 2 * t) ^ 2 by dsimp [D₂]; field_simp, h, zero_div])
  have hF1 : genPolyNum t (pole₁ t) / (-s * genPolyDen₂ t (pole₁ t)) =
      (t ^ 3 * P₁) / (-2 * t ^ 2 * s * D₁) := by
    rw [genPolyNum_def, genPolyDen₂_def, pole₁_def,
      show t ^ 3 * (((-t + 1 - s) / (2 * t ^ 2)) ^ 3 - ((-t + 1 - s) / (2 * t ^ 2)) ^ 2 -
        (-t + 1 - s) / (2 * t ^ 2) + 1) = (t ^ 3 * P₁) / (2 * t ^ 2) ^ 3 by dsimp [P₁]; field_simp,
      show -s * ((t ^ 2 - t) * ((-t + 1 - s) / (2 * t ^ 2)) ^ 2 + (1 - t) *
        ((-t + 1 - s) / (2 * t ^ 2)) - t ^ 2) = (-s * D₁) / (2 * t ^ 2) ^ 2 by
        dsimp [D₁]; field_simp,
      div_div_div_eq, div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 h2t2)
        (mul_ne_zero (neg_ne_zero.mpr hsne) hD1)) (mul_ne_zero (mul_ne_zero hneg2 hsne) hD1)]
    ring
  have hF2 : genPolyNum t (pole₂ t) / (s * genPolyDen₁ t (pole₂ t)) =
      (t ^ 3 * P₂) / ((2 * t ^ 2 - 2 * t) * s * D₂) := by
    rw [genPolyNum_def, genPolyDen₁_def, pole₂_def,
      show t ^ 3 * (((t - 1 + s) / (2 * t ^ 2 - 2 * t)) ^ 3 - ((t - 1 + s) /
        (2 * t ^ 2 - 2 * t)) ^ 2 - (t - 1 + s) / (2 * t ^ 2 - 2 * t) + 1) =
        (t ^ 3 * P₂) / (2 * t ^ 2 - 2 * t) ^ 3 by dsimp [P₂]; field_simp,
      show s * (t ^ 2 * ((t - 1 + s) / (2 * t ^ 2 - 2 * t)) ^ 2 + (t - 1) *
        ((t - 1 + s) / (2 * t ^ 2 - 2 * t)) + (t - t ^ 2)) =
        (s * D₂) / (2 * t ^ 2 - 2 * t) ^ 2 by dsimp [D₂]; field_simp,
      div_div_div_eq, div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 h2tt) (mul_ne_zero hsne hD2))
        (mul_ne_zero (mul_ne_zero h2tt hsne) hD2)]
    ring
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hdA : -2 * t ^ 2 * s * D₁ ≠ 0 := mul_ne_zero (mul_ne_zero hneg2 hsne) hD1
  have hdB : (2 * t ^ 2 - 2 * t) * s * D₂ ≠ 0 := mul_ne_zero (mul_ne_zero h2tt hsne) hD2
  rw [hF1, hF2, div_add_div _ _ hdA hdB,
    div_sub_div _ _ (mul_ne_zero two_ne_zero hsne) (mul_ne_zero two_ne_zero h1t),
    div_eq_div_iff (mul_ne_zero hdA hdB)
      (mul_ne_zero (mul_ne_zero two_ne_zero hsne) (mul_ne_zero two_ne_zero h1t))]
  have hs2 : s ^ 2 = 4 * t ^ 4 - 4 * t ^ 3 + t ^ 2 - 2 * t + 1 := by simp [s, discrimPoly_def]
  have hs3 : s ^ 3 = s * (4 * t ^ 4 - 4 * t ^ 3 + t ^ 2 - 2 * t + 1) := by rw [← hs2]; ring
  have hs4 : s ^ 4 = (4 * t ^ 4 - 4 * t ^ 3 + t ^ 2 - 2 * t + 1) ^ 2 := by rw [← hs2]; ring
  have hs5 : s ^ 5 = s * (4 * t ^ 4 - 4 * t ^ 3 + t ^ 2 - 2 * t + 1) ^ 2 := by rw [← hs4]; ring
  have hs6 : s ^ 6 = (4 * t ^ 4 - 4 * t ^ 3 + t ^ 2 - 2 * t + 1) ^ 3 := by rw [← hs2]; ring
  have hs7 : s ^ 7 = s * (4 * t ^ 4 - 4 * t ^ 3 + t ^ 2 - 2 * t + 1) ^ 3 := by rw [← hs6]; ring
  dsimp only [P₁, D₁, P₂, D₂]; ring_nf; simp only [hs2, hs3, hs4, hs5, hs6, hs7]; ring
private theorem matrix_pow_norm_le (B : Matrix (Fin 2) (Fin 2) ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hB : ∀ i j, ‖B i j‖ ≤ C) : ∀ m i j, ‖(B ^ m) i j‖ ≤ (2 * C) ^ m
  | 0, i, j => by fin_cases i <;> fin_cases j <;> simp
  | m + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    calc ‖(B ^ m) i 0 * B 0 j + (B ^ m) i 1 * B 1 j‖
        ≤ ‖(B ^ m) i 0‖ * ‖B 0 j‖ + ‖(B ^ m) i 1‖ * ‖B 1 j‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (2 * C) ^ m * C + (2 * C) ^ m * C := add_le_add
          (mul_le_mul (matrix_pow_norm_le B hC hB m i 0) (hB 0 j) (norm_nonneg _) (by positivity))
          (mul_le_mul (matrix_pow_norm_le B hC hB m i 1) (hB 1 j) (norm_nonneg _) (by positivity))
      _ = (2 * C) ^ m * (2 * C) := by ring
private theorem inv_one_sub_sub_sum_range (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : (1 - B).det ≠ 0) (N : ℕ) :
    (1 - B)⁻¹ - ∑ m ∈ Finset.range N, B ^ m = (1 - B)⁻¹ * B ^ N := by
  have hgeom : (1 - B) * ∑ m ∈ Finset.range N, B ^ m = 1 - B ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
  have hinv : (1 - B)⁻¹ * (1 - B) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  calc (1 - B)⁻¹ - ∑ m ∈ Finset.range N, B ^ m
      = (1 - B)⁻¹ * (1 - (1 - B) * ∑ m ∈ Finset.range N, B ^ m) := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
    _ = (1 - B)⁻¹ * B ^ N := by rw [hgeom, sub_sub_cancel]
private theorem genPolyDen_ne_zero_on_sphere {t z : ℂ} (ht : ‖t‖ < 1 / 8)
    (hz : z ∈ Metric.sphere (0 : ℂ) (1 / 2)) : genPolyDen₁ t z ≠ 0 ∧ genPolyDen₂ t z ≠ 0 := by
  have hnz : ‖z‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  rcases eq_or_ne t 0 with rfl | ht0
  · exact ⟨by simpa [genPolyDen₁_def] using hz0, by simpa [genPolyDen₂_def] using hz0⟩
  · have ht1 : t ≠ 1 := fun h ↦ by subst h; norm_num at ht
    have htc : t ^ 2 - t ≠ 0 := by
      rw [show t ^ 2 - t = t * (t - 1) by ring]; exact mul_ne_zero ht0 (sub_ne_zero.mpr ht1)
    refine ⟨?_, ?_⟩
    · rw [genPolyDen₁_eq_factorized ht0]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ht0)
        (sub_ne_zero.mpr fun h ↦ by linarith [norm_pole₁_lt ht0 ht, h ▸ hnz]))
        (sub_ne_zero.mpr fun h ↦ by linarith [norm_pole₁Out_gt ht0 ht, h ▸ hnz])
    · rw [genPolyDen₂_eq_factorized ht0 ht1]; exact mul_ne_zero (mul_ne_zero htc
        (sub_ne_zero.mpr fun h ↦ by linarith [norm_pole₂_lt ht0 ht, h ▸ hnz]))
        (sub_ne_zero.mpr fun h ↦ by linarith [norm_pole₂Out_gt ht0 ht, h ▸ hnz])
private theorem inv_stepMatrix_entry_norm_le {t w : ℂ} (ht : ‖t‖ < 1 / 8)
    (hw : ‖w‖ ≤ 2) (hwi : ‖w⁻¹‖ ≤ 2) (i j : Fin 2) : ‖(1 - t • stepMatrix w)⁻¹ i j‖ ≤ 5 / 2 := by
  let M := 1 - t • stepMatrix w
  have h00 : ‖M 0 0‖ ≤ 5 / 4 := by
    simp only [M, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
      stepMatrix_apply_00, mul_one]
    exact (norm_sub_le (1 : ℂ) t).trans (by simp [norm_one]; linarith)
  have h11 : ‖M 1 1‖ ≤ 5 / 4 := by
    simp only [M, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
      stepMatrix_apply_11]
    exact (norm_sub_le (1 : ℂ) (t * w)).trans
      (by simp [norm_one]; nlinarith [norm_nonneg t])
  have h01 : ‖M 0 1‖ ≤ 5 / 4 := by
    simp only [M, Matrix.sub_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      zero_sub, norm_neg, Matrix.smul_apply, smul_eq_mul, stepMatrix_apply_01, norm_mul]
    nlinarith [norm_nonneg t]
  have h10 : ‖M 1 0‖ ≤ 5 / 4 := by
    simp only [M, Matrix.sub_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      zero_sub, norm_neg, Matrix.smul_apply, smul_eq_mul, stepMatrix_apply_10, mul_one]; linarith
  have hdet : (1 / 2 : ℝ) ≤ ‖M.det‖ := by
    rw [Matrix.det_fin_two]; simp only [M, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_sub, Matrix.smul_apply, smul_eq_mul,
      stepMatrix_apply_00, stepMatrix_apply_01, stepMatrix_apply_10, stepMatrix_apply_11, mul_one]
    have h1t : (7 / 8 : ℝ) ≤ ‖1 - t‖ := by
      have h := norm_sub_norm_le (1 : ℂ) t; rw [norm_one] at h; linarith
    have h1tw : (3 / 4 : ℝ) ≤ ‖1 - t * w‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (t * w); rw [norm_one, norm_mul] at h
      nlinarith [norm_nonneg t]
    have hprod : (21 / 32 : ℝ) ≤ ‖(1 - t) * (1 - t * w)‖ := by rw [norm_mul]; nlinarith
    have ht2 : ‖t‖ * ‖t‖ ≤ (1 / 8) ^ 2 := by nlinarith [norm_nonneg t]
    have hoff : ‖-(t * w⁻¹) * -t‖ ≤ 1 / 32 := by
      rw [neg_mul_neg, norm_mul, norm_mul]
      calc ‖t‖ * ‖w⁻¹‖ * ‖t‖ = ‖t‖ * ‖t‖ * ‖w⁻¹‖ := by ring
        _ ≤ (1 / 8) ^ 2 * 2 := mul_le_mul ht2 hwi (norm_nonneg _) (by positivity)
        _ = 1 / 32 := by norm_num
    linarith [norm_sub_norm_le ((1 - t) * (1 - t * w)) (-(t * w⁻¹) * -t)]
  have hu := isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (by linarith) : M.det ≠ 0)
  change ‖M⁻¹ i j‖ ≤ 5 / 2; rw [Matrix.nonsing_inv_apply M hu, Matrix.smul_apply, smul_eq_mul,
    Units.val_inv_eq_inv_val, hu.unit_spec, norm_mul, norm_inv]
  have hadj : ‖M.adjugate i j‖ ≤ 5 / 4 := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, h00, h01, h10, h11]
  calc ‖M.det‖⁻¹ * ‖M.adjugate i j‖ ≤ (1 / 2 : ℝ)⁻¹ * (5 / 4) := by gcongr
    _ = 5 / 2 := by norm_num
private theorem dotProduct_inv_mul_pow_le {t w : ℂ} (ht : ‖t‖ < 1 / 8)
    (hw : ‖w‖ ≤ 2) (hwi : ‖w⁻¹‖ ≤ 2) (N : ℕ) : ‖dotProduct onesVec
      (((1 - t • stepMatrix w)⁻¹ * (t • stepMatrix w) ^ N) *ᵥ onesVec)‖ ≤ 20 * (4 * ‖t‖) ^ N := by
  have hB : ∀ i j : Fin 2, ‖(t • stepMatrix w) i j‖ ≤ 2 * ‖t‖ := fun i j ↦ by
    dsimp only [stepMatrix]; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, norm_mul] <;>
      nlinarith [norm_nonneg t, (norm_one : ‖(1 : ℂ)‖ = 1)]
  have hpow : ∀ i j : Fin 2, ‖((t • stepMatrix w) ^ N) i j‖ ≤ (4 * ‖t‖) ^ N := fun i j ↦ by
    simpa [show 2 * (2 * ‖t‖) = 4 * ‖t‖ by ring] using
      matrix_pow_norm_le (t • stepMatrix w) (by positivity) hB N i j
  have hinv := inv_stepMatrix_entry_norm_le ht hw hwi
  have hentry : ∀ i j : Fin 2,
      ‖((1 - t • stepMatrix w)⁻¹ * (t • stepMatrix w) ^ N) i j‖ ≤ 5 * (4 * ‖t‖) ^ N := fun i j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    calc ‖(1 - t • stepMatrix w)⁻¹ i 0 * ((t • stepMatrix w) ^ N) 0 j +
          (1 - t • stepMatrix w)⁻¹ i 1 * ((t • stepMatrix w) ^ N) 1 j‖
        ≤ ‖(1 - t • stepMatrix w)⁻¹ i 0‖ * ‖((t • stepMatrix w) ^ N) 0 j‖ +
          ‖(1 - t • stepMatrix w)⁻¹ i 1‖ * ‖((t • stepMatrix w) ^ N) 1 j‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (5 / 2) * (4 * ‖t‖) ^ N + (5 / 2) * (4 * ‖t‖) ^ N := add_le_add
          (mul_le_mul (hinv i 0) (hpow 0 j) (norm_nonneg _) (by norm_num))
          (mul_le_mul (hinv i 1) (hpow 1 j) (norm_nonneg _) (by norm_num))
      _ = 5 * (4 * ‖t‖) ^ N := by ring
  simp only [dotProduct, Fin.sum_univ_two, onesVec_apply, one_mul, Matrix.mulVec, mul_one]
  calc ‖((1 - t • stepMatrix w)⁻¹ * (t • stepMatrix w) ^ N) 0 0 +
        ((1 - t • stepMatrix w)⁻¹ * (t • stepMatrix w) ^ N) 0 1 +
        (((1 - t • stepMatrix w)⁻¹ * (t • stepMatrix w) ^ N) 1 0 +
        ((1 - t • stepMatrix w)⁻¹ * (t • stepMatrix w) ^ N) 1 1)‖
      ≤ (5 * (4 * ‖t‖) ^ N + 5 * (4 * ‖t‖) ^ N) +
        (5 * (4 * ‖t‖) ^ N + 5 * (4 * ‖t‖) ^ N) := (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (hentry 0 0) (hentry 0 1)))
          ((norm_add_le _ _).trans (add_le_add (hentry 1 0) (hentry 1 1))))
    _ = 20 * (4 * ‖t‖) ^ N := by ring
private theorem continuousOn_stepMatrix_pow_sphere (t : ℂ) (m : ℕ) (i j : Fin 2) :
    ContinuousOn (fun z ↦ ((t • stepMatrix z) ^ m) i j) (Metric.sphere 0 (1 / 2)) ∧
      ContinuousOn (fun z ↦ ((t • stepMatrix z⁻¹) ^ m) i j) (Metric.sphere 0 (1 / 2)) := by
  have hz : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2), z ≠ 0 := fun z h ↦
    norm_pos_iff.mp (by rw [Metric.mem_sphere, dist_zero_right] at h; linarith)
  have hstep : ∀ a c : Fin 2, ContinuousOn (fun z ↦ (t • stepMatrix z) a c)
      (Metric.sphere 0 (1 / 2)) ∧ ContinuousOn (fun z ↦ (t • stepMatrix z⁻¹) a c)
        (Metric.sphere 0 (1 / 2)) := by
    intro a c; dsimp only [stepMatrix]; fin_cases a <;> fin_cases c <;>
      dsimp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    · exact ⟨continuousOn_const, continuousOn_const⟩
    · exact ⟨continuousOn_const.mul (continuousOn_id.inv₀ hz),
        continuousOn_const.mul (continuousOn_id.congr fun z _ ↦ inv_inv z)⟩
    · exact ⟨continuousOn_const, continuousOn_const⟩
    · exact ⟨continuousOn_const.mul continuousOn_id,
        continuousOn_const.mul (continuousOn_id.inv₀ hz)⟩
  induction m generalizing i j with
  | zero => simp only [pow_zero]; exact ⟨continuousOn_const, continuousOn_const⟩
  | succ m ih =>
    simp only [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨((ih i 0).1.mul (hstep 0 j).1).add ((ih i 1).1.mul (hstep 1 j).1),
      ((ih i 0).2.mul (hstep 0 j).2).add ((ih i 1).2.mul (hstep 1 j).2)⟩
private theorem summable_winProbDiff_mul {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    Summable (fun n : ℕ ↦ (winProbDiff n : ℂ) * (2 * z) ^ n) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (r := 2 * ‖z‖)
    (by positivity) (by linarith)) fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul, Complex.norm_ofNat]
  exact mul_le_of_le_one_left (pow_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) _)
    (abs_winProbDiff_le_one n)

/-- Resolvent series expansion on `‖t‖ < 1 / 8`. -/
theorem expand_inverse_eqn {t : ℂ} (ht : ‖t‖ < 1 / 8) :
    (∑' n : ℕ, (winProbDiff n : ℂ) * (2 * t) ^ n) =
      t * (2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C(0, 1 / 2), dotProduct onesVec
          (((1 - t • stepMatrix z)⁻¹ - (1 - t • stepMatrix z⁻¹)⁻¹) *ᵥ onesVec) / (1 - z) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn]), winProbDiff_zero]; simp
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have h1z_ne : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2), 1 - z ≠ 0 := fun z hz ↦ sub_ne_zero.mpr fun h ↦
    by rw [Metric.mem_sphere, dist_zero_right, ← h, norm_one] at hz; norm_num at hz
  have hz_ne : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2), z ≠ 0 := fun z hz ↦
    norm_pos_iff.mp (by rw [Metric.mem_sphere, dist_zero_right] at hz; linarith)
  have hsum_term : ∀ m : ℕ, (winProbDiff (m + 1) : ℂ) * (2 * t) ^ (m + 1) =
      t * (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1 / 2), dotProduct onesVec
        (((t • stepMatrix z) ^ m - (t • stepMatrix z⁻¹) ^ m) *ᵥ onesVec) / (1 - z)) := fun m ↦ by
    have hcl := complex_lemma_circle (Nat.succ_pos m) hr; simp only [Nat.succ_sub_one] at hcl
    have h2pow : (2 : ℂ) ^ (m + 1) * (2 : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) = 1 := by
      rw [← zpow_natCast (2 : ℂ) (m + 1), ← zpow_add₀ (two_ne_zero : (2 : ℂ) ≠ 0),
        add_neg_cancel, zpow_zero]
    have hconst : t ^ m * (∮ z in C(0, 1 / 2), dotProduct onesVec ((stepMatrix z ^ m -
        stepMatrix z⁻¹ ^ m) *ᵥ onesVec) / (1 - z)) = (∮ z in C(0, 1 / 2), dotProduct onesVec
          (((t • stepMatrix z) ^ m - (t • stepMatrix z⁻¹) ^ m) *ᵥ onesVec) / (1 - z)) := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hr.le fun z _ ↦ ?_
      rw [← smul_eq_mul (t ^ m), smul_pow, smul_pow, ← smul_sub, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul]; ring
    calc (winProbDiff (m + 1) : ℂ) * (2 * t) ^ (m + 1)
        = (2 : ℂ) ^ (m + 1) * t * t ^ m * (winProbDiff (m + 1) : ℂ) := by ring
      _ = t * (2 * Real.pi * Complex.I)⁻¹ * ((2 : ℂ) ^ (m + 1) * (2 : ℂ) ^ (-((m + 1 : ℕ) : ℤ))) *
          (t ^ m * (∮ z in C(0, 1 / 2), dotProduct onesVec
            ((stepMatrix z ^ m - stepMatrix z⁻¹ ^ m) *ᵥ onesVec) / (1 - z))) := by rw [hcl]; ring
      _ = _ := by rw [h2pow, mul_one, hconst]
  have hint_term : ∀ m : ℕ, CircleIntegrable (fun z ↦ dotProduct onesVec
      (((t • stepMatrix z) ^ m - (t • stepMatrix z⁻¹) ^ m) *ᵥ onesVec) / (1 - z)) 0 (1 / 2) := by
    intro m; refine ContinuousOn.circleIntegrable hr.le ?_
    have hc : ∀ i j : Fin 2, ContinuousOn (fun z ↦ ((t • stepMatrix z) ^ m) i j -
        ((t • stepMatrix z⁻¹) ^ m) i j) (Metric.sphere 0 (1 / 2)) := fun i j ↦
      (continuousOn_stepMatrix_pow_sphere t m i j).1.sub
        (continuousOn_stepMatrix_pow_sphere t m i j).2
    have hdot : ContinuousOn (fun z ↦ dotProduct onesVec (((t • stepMatrix z) ^ m -
        (t • stepMatrix z⁻¹) ^ m) *ᵥ onesVec)) (Metric.sphere 0 (1 / 2)) := by
      simp only [dotProduct, Fin.sum_univ_two, onesVec_apply, one_mul, Matrix.mulVec,
        Matrix.sub_apply, mul_one]; exact ((hc 0 0).add (hc 0 1)).add ((hc 1 0).add (hc 1 1))
    exact hdot.div (continuousOn_const.sub continuousOn_id) h1z_ne
  have hint_lim : CircleIntegrable (fun z ↦ dotProduct onesVec (((1 - t • stepMatrix z)⁻¹ -
      (1 - t • stepMatrix z⁻¹)⁻¹) *ᵥ onesVec) / (1 - z)) 0 (1 / 2) := by
    refine ContinuousOn.circleIntegrable hr.le
      (ContinuousOn.congr (f := fun z ↦ genPolyNum t z / (t * genPolyDen t z)) ?_ fun z hz ↦ ?_)
    · refine ContinuousOn.div
        (by change ContinuousOn (fun z ↦ t ^ 3 * (z ^ 3 - z ^ 2 - z + 1)) _; fun_prop)
        (by change ContinuousOn (fun z ↦ t * ((t ^ 2 * z ^ 2 + (t - 1) * z + (t - t ^ 2)) *
              ((t ^ 2 - t) * z ^ 2 + (1 - t) * z - t ^ 2))) _; fun_prop) fun z hz ↦ by
        have hq := genPolyDen_ne_zero_on_sphere ht hz
        rw [genPolyDen_def]; exact mul_ne_zero ht0 (mul_ne_zero hq.1 hq.2)
    · have hq := genPolyDen_ne_zero_on_sphere ht hz
      have hq12 : genPolyDen t z ≠ 0 := by rw [genPolyDen_def]; exact mul_ne_zero hq.1 hq.2
      have hid := integrand_identity (hz_ne z hz) (fun h ↦ h1z_ne z hz (by rw [h, sub_self]))
        hq.1 hq.2
      rw [eq_div_iff (mul_ne_zero ht0 hq12)]
      calc dotProduct onesVec (((1 - t • stepMatrix z)⁻¹ -
              (1 - t • stepMatrix z⁻¹)⁻¹) *ᵥ onesVec) / (1 - z) * (t * genPolyDen t z)
          = (t * (dotProduct onesVec (((1 - t • stepMatrix z)⁻¹ -
              (1 - t • stepMatrix z⁻¹)⁻¹) *ᵥ onesVec)) / (1 - z)) * genPolyDen t z := by ring
        _ = genPolyNum t z := by rw [hid, div_mul_cancel₀ _ hq12]
  have herr : ∀ N : ℕ, ‖(2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1 / 2), dotProduct onesVec
        (((1 - t • stepMatrix z)⁻¹ - (1 - t • stepMatrix z⁻¹)⁻¹) *ᵥ onesVec) / (1 - z)) -
      ∑ m ∈ Finset.range N, (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1 / 2), dotProduct onesVec
        (((t • stepMatrix z) ^ m - (t • stepMatrix z⁻¹) ^ m) *ᵥ onesVec) / (1 - z))‖ ≤
      40 * (4 * ‖t‖) ^ N := fun N ↦ by
    have hint_sum : CircleIntegrable (fun z ↦ ∑ m ∈ Finset.range N, dotProduct onesVec
        (((t • stepMatrix z) ^ m - (t • stepMatrix z⁻¹) ^ m) *ᵥ onesVec) / (1 - z)) 0 (1 / 2) := by
      convert CircleIntegrable.sum (Finset.range N) (fun m _ ↦ hint_term m) using 1; ext z; simp
    rw [← Finset.mul_sum, ← circleIntegral.integral_fun_sum (fun m _ ↦ hint_term m),
      ← mul_sub (2 * Real.pi * Complex.I)⁻¹, ← circleIntegral.integral_sub hint_lim hint_sum]
    have hnorm_sub : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2), ‖dotProduct onesVec
        (((1 - t • stepMatrix z)⁻¹ - (1 - t • stepMatrix z⁻¹)⁻¹) *ᵥ onesVec) / (1 - z) -
        ∑ m ∈ Finset.range N, dotProduct onesVec (((t • stepMatrix z) ^ m -
          (t • stepMatrix z⁻¹) ^ m) *ᵥ onesVec) / (1 - z)‖ ≤ 80 * (4 * ‖t‖) ^ N := fun z hz ↦ by
      have hnz : ‖z‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hnzi : ‖z⁻¹‖ = 2 := by rw [norm_inv, hnz]; norm_num
      have hq := genPolyDen_ne_zero_on_sphere ht hz
      have hrem1 := inv_one_sub_sub_sum_range (t • stepMatrix z) (by
        rw [det_one_sub_smul_stepMatrix t (hz_ne z hz)]; exact div_ne_zero hq.2 (hz_ne z hz)) N
      have hrem2 := inv_one_sub_sub_sum_range (t • stepMatrix z⁻¹) (by
        rw [det_one_sub_smul_stepMatrix_inv t (hz_ne z hz)]
        exact neg_ne_zero.mpr (div_ne_zero hq.1 (hz_ne z hz))) N
      have hsum_dp : (∑ m ∈ Finset.range N, dotProduct onesVec (((t • stepMatrix z) ^ m -
          (t • stepMatrix z⁻¹) ^ m) *ᵥ onesVec) / (1 - z)) = dotProduct onesVec
          (((∑ m ∈ Finset.range N, (t • stepMatrix z) ^ m) -
            (∑ m ∈ Finset.range N, (t • stepMatrix z⁻¹) ^ m)) *ᵥ onesVec) / (1 - z) := by
        rw [← Finset.sum_div]; simp only [dotProduct, Fin.sum_univ_two, onesVec_apply, one_mul,
          Matrix.mulVec, Matrix.sub_apply, Matrix.sum_apply, mul_one, Finset.sum_add_distrib,
          Finset.sum_sub_distrib]
      have hrem_eq : dotProduct onesVec (((1 - t • stepMatrix z)⁻¹ -
            (1 - t • stepMatrix z⁻¹)⁻¹) *ᵥ onesVec) / (1 - z) - ∑ m ∈ Finset.range N,
            dotProduct onesVec (((t • stepMatrix z) ^ m - (t • stepMatrix z⁻¹) ^ m) *ᵥ onesVec) /
              (1 - z) = dotProduct onesVec (((1 - t • stepMatrix z)⁻¹ * (t • stepMatrix z) ^ N -
            (1 - t • stepMatrix z⁻¹)⁻¹ * (t • stepMatrix z⁻¹) ^ N) *ᵥ onesVec) / (1 - z) := by
        rw [hsum_dp, ← sub_div, ← dotProduct_sub, ← Matrix.sub_mulVec]; congr 3
        rw [← hrem1, ← hrem2]; abel
      have h1z_ge : (1 / 2 : ℝ) ≤ ‖1 - z‖ := by
        have h := norm_sub_norm_le (1 : ℂ) z; rw [norm_one, hnz] at h; linarith
      rw [hrem_eq, Matrix.sub_mulVec, dotProduct_sub, norm_div]
      have hnum_le : ‖dotProduct onesVec (((1 - t • stepMatrix z)⁻¹ * (t • stepMatrix z) ^ N) *ᵥ
          onesVec) - dotProduct onesVec (((1 - t • stepMatrix z⁻¹)⁻¹ *
          (t • stepMatrix z⁻¹) ^ N) *ᵥ onesVec)‖ ≤ 40 * (4 * ‖t‖) ^ N := by
        calc _ ≤ _ + _ := norm_sub_le _ _
          _ ≤ 20 * (4 * ‖t‖) ^ N + 20 * (4 * ‖t‖) ^ N := add_le_add
              (dotProduct_inv_mul_pow_le ht (by linarith) (by linarith) N)
              (dotProduct_inv_mul_pow_le ht (by linarith) (by rw [inv_inv, hnz]; norm_num) N)
          _ = 40 * (4 * ‖t‖) ^ N := by ring
      calc ‖_‖ / ‖1 - z‖ ≤ (40 * (4 * ‖t‖) ^ N) / (1 / 2) :=
            div_le_div₀ (by positivity) hnum_le (by norm_num) h1z_ge
        _ = 80 * (4 * ‖t‖) ^ N := by ring
    have hci := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hnorm_sub
    rw [smul_eq_mul] at hci; linarith
  have htend_part : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
      (winProbDiff (m + 1) : ℂ) * (2 * t) ^ (m + 1)) atTop
      (𝓝 (t * (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1 / 2), dotProduct onesVec
        (((1 - t • stepMatrix z)⁻¹ - (1 - t • stepMatrix z⁻¹)⁻¹) *ᵥ onesVec) / (1 - z)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun N : ℕ ↦ ‖t‖ * 40 * (4 * ‖t‖) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 4 * ‖t‖) (by positivity)
        (by linarith)).const_mul (‖t‖ * 40)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim
    have hrewrite : (∑ m ∈ Finset.range N, (winProbDiff (m + 1) : ℂ) * (2 * t) ^ (m + 1)) -
        t * (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1 / 2), dotProduct onesVec
          (((1 - t • stepMatrix z)⁻¹ - (1 - t • stepMatrix z⁻¹)⁻¹) *ᵥ onesVec) / (1 - z)) =
        -(t * ((2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1 / 2), dotProduct onesVec
          (((1 - t • stepMatrix z)⁻¹ - (1 - t • stepMatrix z⁻¹)⁻¹) *ᵥ onesVec) / (1 - z)) -
          ∑ m ∈ Finset.range N, (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1 / 2), dotProduct
            onesVec (((t • stepMatrix z) ^ m - (t • stepMatrix z⁻¹) ^ m) *ᵥ onesVec) /
              (1 - z)))) := by simp_rw [hsum_term, ← Finset.mul_sum]; ring
    rw [hrewrite, norm_neg, norm_mul]
    calc ‖t‖ * _ ≤ ‖t‖ * (40 * (4 * ‖t‖) ^ N) := mul_le_mul_of_nonneg_left (herr N) (norm_nonneg _)
      _ = ‖t‖ * 40 * (4 * ‖t‖) ^ N := by ring
  exact tendsto_nhds_unique (((summable_winProbDiff_mul (by linarith)).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).congr fun N ↦ by
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_succ', winProbDiff_zero, Complex.ofReal_zero, zero_mul, add_zero])
    htend_part

/-- On `‖t‖ < 1 / 2`, the discriminant polynomial `discrimPoly t` lies in `Complex.slitPlane`. -/
theorem discrimPoly_mem_slitPlane_of_norm_lt_half {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    discrimPoly t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have hns : t.re ^ 2 + t.im ^ 2 < 1 / 4 := by
    have h : t.re ^ 2 + t.im ^ 2 = ‖t‖ ^ 2 := by
      simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq t
    rw [h]; nlinarith [norm_nonneg t]
  have hre : (discrimPoly t).re = 4 * (t.re ^ 4 - 6 * t.re ^ 2 * t.im ^ 2 + t.im ^ 4) -
      4 * (t.re ^ 3 - 3 * t.re * t.im ^ 2) + (t.re ^ 2 - t.im ^ 2) - 2 * t.re + 1 := by
    rw [discrimPoly_def, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re]; ring
  rcases le_or_gt 0 t.re with htr | htr
  · let u := 1 - 2 * t.re; let v := 4 * t.im ^ 2
    have hu : 0 < u := by nlinarith [sq_nonneg t.im]
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hv : v < 2 * u - u ^ 2 := by dsimp [u, v]; nlinarith
    have h4 : 4 * (discrimPoly t).re =
        4 * u + u ^ 2 * (u - 1) ^ 2 + (-1 + 6 * u * (1 - u)) * v + v ^ 2 := by
      rw [hre]; dsimp [u, v]; ring
    have h6 : 0 ≤ 6 * u * (1 - u) * v := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu.le)
      (sub_nonneg.mpr hu1)) (by dsimp [v]; positivity)
    nlinarith [sq_nonneg (u * (u - 1)), sq_nonneg v]
  · let a := -t.re; have ha : 0 < a := neg_pos.mpr htr
    have hav : 4 * t.im ^ 2 < 1 - 4 * a ^ 2 := by dsimp [a]; nlinarith
    have h4 : 4 * (discrimPoly t).re = 4 * (1 + 2 * a + a ^ 2 + 4 * a ^ 3 + 4 * a ^ 4) -
        (4 * t.im ^ 2) * (1 + 12 * a + 24 * a ^ 2) + 16 * t.im ^ 4 := by rw [hre]; dsimp [a]; ring
    have h12 : 0 < 1 + 12 * a + 24 * a ^ 2 := by positivity
    have hpoly : 4 * (1 + 2 * a + a ^ 2 + 4 * a ^ 3 + 4 * a ^ 4) -
        (1 - 4 * a ^ 2) * (1 + 12 * a + 24 * a ^ 2) =
        (3 + 8 * a) * (1 - 2 * a) ^ 2 + 4 * a ^ 2 + 32 * a ^ 3 + 112 * a ^ 4 := by ring
    nlinarith [sq_nonneg (1 - 2 * a), sq_nonneg (t.im ^ 2)]

/-- Generating function identity on the smaller disc `‖t‖ < 1 / 8` via residues. -/
theorem tsum_eq_genFunc_of_norm_lt_eighth {t : ℂ} (ht : ‖t‖ < 1 / 8) :
    (∑' n : ℕ, (winProbDiff n : ℂ) * (2 * t) ^ n) = genFunc t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn]), winProbDiff_zero]; simp [genFunc_def]
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have ht1 : t ≠ 1 := fun h ↦ by subst h; norm_num at ht
  have h2t : 2 * t - 1 ≠ 0 := fun h ↦ by
    have hn : ‖(2 : ℂ) * t‖ = 1 := by rw [sub_eq_zero.mp h, norm_one]
    rw [norm_mul, Complex.norm_ofNat] at hn; linarith
  have hdisc_slit := discrimPoly_mem_slitPlane_of_norm_lt_half (t := t) (by linarith)
  have hdisc : discrimPoly t ≠ 0 := Complex.slitPlane_ne_zero hdisc_slit
  have hsne : Complex.sqrt (discrimPoly t) ≠ 0 := fun h ↦
    hdisc (by rw [← Complex.sq_sqrt (discrimPoly t), h, sq, mul_zero])
  have hnumA : ∀ z : ℂ, AnalyticAt ℂ (genPolyNum t) z := fun z ↦ by
    change AnalyticAt ℂ (fun w ↦ t ^ 3 * (w ^ 3 - w ^ 2 - w + 1)) z; fun_prop
  have hdenA : ∀ z : ℂ, AnalyticAt ℂ (genPolyDen t) z := fun z ↦ by
    change AnalyticAt ℂ (fun w ↦ (t ^ 2 * w ^ 2 + (t - 1) * w + (t - t ^ 2)) *
      ((t ^ 2 - t) * w ^ 2 + (1 - t) * w - t ^ 2)) z; fun_prop
  have hcongr : t * (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1 / 2), dotProduct onesVec
        (((1 - t • stepMatrix z)⁻¹ - (1 - t • stepMatrix z⁻¹)⁻¹) *ᵥ onesVec) / (1 - z)) =
      (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1 / 2), genPolyNum t z / genPolyDen t z) := by
    rw [mul_comm t _, mul_assoc]; congr 1; rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hr.le fun z hz ↦ ?_
    have hnz : ‖z‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖z‖)
    have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hnz; norm_num at hnz
    have hq := genPolyDen_ne_zero_on_sphere ht hz
    rw [← mul_div_assoc, integrand_identity hz0 hz1 hq.1 hq.2]
  have hf_mero : MeromorphicOn (fun z ↦ genPolyNum t z / genPolyDen t z)
      (Metric.closedBall 0 (1 / 2)) := fun z _ ↦ (hnumA z).meromorphicAt.div (hdenA z).meromorphicAt
  have hS : (({pole₁ t, pole₂ t} : Finset ℂ) : Set ℂ) ⊆ Metric.ball 0 (1 / 2) := by
    intro z hz; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · simpa [Metric.mem_ball, dist_zero_right] using norm_pole₁_lt ht0 ht
    · simpa [Metric.mem_ball, dist_zero_right] using norm_pole₂_lt ht0 ht
  have hsupp : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2),
      meromorphicOrderAt (fun w ↦ genPolyNum t w / genPolyDen t w) z < 0 →
        z ∈ ({pole₁ t, pole₂ t} : Finset ℂ) := by
    intro z hz hlt; by_contra hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    have hnz : ‖z‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hq1 : genPolyDen₁ t z ≠ 0 := by
      rw [genPolyDen₁_eq_factorized ht0]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ht0) (sub_ne_zero.mpr hmem.1))
        (sub_ne_zero.mpr fun h ↦ by linarith [norm_pole₁Out_gt ht0 ht, h ▸ hnz])
    have hq2 : genPolyDen₂ t z ≠ 0 := by
      rw [genPolyDen₂_eq_factorized ht0 ht1]
      have htc : t ^ 2 - t ≠ 0 := by
        rw [show t ^ 2 - t = t * (t - 1) by ring]; exact mul_ne_zero ht0 (sub_ne_zero.mpr ht1)
      exact mul_ne_zero (mul_ne_zero htc (sub_ne_zero.mpr hmem.2))
        (sub_ne_zero.mpr fun h ↦ by linarith [norm_pole₂Out_gt ht0 ht, h ▸ hnz])
    exact (((hnumA z).div (hdenA z) (by rw [genPolyDen_def]; exact mul_ne_zero hq1 hq2)
      ).meromorphicOrderAt_nonneg.not_gt hlt).elim
  have hres := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    hr {pole₁ t, pole₂ t} hf_mero hS hsupp
  rw [Finset.sum_pair (pole₁_ne_pole₂ ht0 ht)] at hres
  have hres1 : TauCeti.Contour.residue (fun z ↦ genPolyNum t z / genPolyDen t z) (pole₁ t) =
      genPolyNum t (pole₁ t) / deriv (genPolyDen t) (pole₁ t) :=
    TauCeti.Contour.residue_div_of_zero_deriv_ne_zero (hnumA _) (hdenA _) (by
      rw [genPolyDen_def, genPolyDen₁_eq_factorized ht0, sub_self, mul_zero, zero_mul, zero_mul])
      (by rw [deriv_genPolyDen_pole₁ ht0]
          exact mul_ne_zero (neg_ne_zero.mpr hsne) (genPolyDen₂_pole₁_ne_zero ht0 h2t))
  have hres2 : TauCeti.Contour.residue (fun z ↦ genPolyNum t z / genPolyDen t z) (pole₂ t) =
      genPolyNum t (pole₂ t) / deriv (genPolyDen t) (pole₂ t) :=
    TauCeti.Contour.residue_div_of_zero_deriv_ne_zero (hnumA _) (hdenA _) (by
      rw [genPolyDen_def, genPolyDen₂_eq_factorized ht0 ht1, sub_self, mul_zero, zero_mul,
        mul_zero])
      (by rw [deriv_genPolyDen_pole₂ ht0 ht1]
          exact mul_ne_zero hsne (genPolyDen₁_pole₂_ne_zero ht0 ht1 h2t))
  rw [expand_inverse_eqn ht, hcongr, hres, ← mul_assoc,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul, hres1, hres2,
    residue_sum_eq_genFunc ht0 ht1 h2t hdisc]

end ResolventAndResidues

section MainGeneratingFunction

/-- `genFunc` is analytic on the open disc `Metric.ball 0 (1 / 2)`. -/
theorem analyticOnNhd_genFunc_ball_half : AnalyticOnNhd ℂ genFunc (Metric.ball 0 (1 / 2)) := by
  refine DifferentiableOn.analyticOnNhd (fun t ht ↦ ?_) Metric.isOpen_ball
  have hnt : ‖t‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have hslit := discrimPoly_mem_slitPlane_of_norm_lt_half hnt
  have hpoly : DifferentiableAt ℂ discrimPoly t := by
    change DifferentiableAt ℂ (fun w ↦ 4 * w ^ 4 - 4 * w ^ 3 + w ^ 2 - 2 * w + 1) t; fun_prop
  have hsqrt : DifferentiableAt ℂ (fun w ↦ Complex.sqrt (discrimPoly w)) t :=
    (Complex.differentiableAt_sqrt hslit).comp t hpoly
  have hsne : Complex.sqrt (discrimPoly t) ≠ 0 := fun h ↦
    Complex.slitPlane_ne_zero hslit (by rw [← Complex.sq_sqrt (discrimPoly t), h, sq, mul_zero])
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (fun h ↦ by subst h; norm_num at hnt)
  have heq : genFunc = fun w ↦ 1 / (2 * Complex.sqrt (discrimPoly w)) - 1 / (2 * (1 - w)) := by
    ext w; rw [genFunc_def, ← discrimPoly_eq_factored]
  rw [heq]; exact (((differentiableAt_const (1 : ℂ)).div (hsqrt.const_mul 2)
    (mul_ne_zero two_ne_zero hsne)).sub ((differentiableAt_const (1 : ℂ)).div
    (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_mul 2)
    (mul_ne_zero two_ne_zero h1t))).differentiableWithinAt

private theorem analyticOnNhd_tsum_ball_half :
    AnalyticOnNhd ℂ (fun t : ℂ ↦ ∑' n : ℕ, (winProbDiff n : ℂ) * (2 * t) ^ n)
      (Metric.ball 0 (1 / 2)) := by
  intro t ht
  have hnt : ‖t‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
  let r : ℝ := (‖t‖ + 1 / 2) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg t]
  have htr : ‖t‖ < r := by dsimp [r]; linarith
  have hr_half : r < 1 / 2 := by dsimp [r]; linarith
  let rNN : NNReal := ⟨r, hr0.le⟩
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ ↦ (winProbDiff n : ℂ) * (2 : ℂ) ^ n)
  have hsumm_r : Summable (fun n : ℕ ↦ ‖p n‖ * (rNN : ℝ) ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (by positivity : 0 ≤ 2 * r) (by linarith))
    simp only [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_pow, Complex.norm_ofNat]
    change |winProbDiff n| * (2 : ℝ) ^ n * r ^ n ≤ (2 * r) ^ n
    calc |winProbDiff n| * (2 : ℝ) ^ n * r ^ n ≤ 1 * ((2 : ℝ) ^ n * r ^ n) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (abs_winProbDiff_le_one n) (by positivity)
      _ = (2 * r) ^ n := by rw [one_mul, ← mul_pow]
  have hrad : ENNReal.ofReal r ≤ p.radius := by
    rw [show r = (rNN : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
    exact p.le_radius_of_summable_norm hsumm_r
  have hfps : HasFPowerSeriesOnBall (fun w : ℂ ↦ ∑' n : ℕ, (winProbDiff n : ℂ) * (2 * w) ^ n)
      p 0 (ENNReal.ofReal r) := by
    refine ⟨hrad, by positivity, fun {y} hy ↦ ?_⟩
    have hyr : ‖y‖ < r := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff hr0] at hy; exact hy
    rw [zero_add]; refine (summable_winProbDiff_mul (by linarith)).hasSum.congr_fun fun n ↦ ?_
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_pow]; ring
  refine hfps.analyticAt_of_mem ?_
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hr0]
  exact htr

/-- **Generating function theorem**: for all complex `t` with `‖t‖ < 1 / 2`, the series
`∑' n, Δ_n (2t)^n` converges to `genFunc t`. -/
theorem gen_func_thm {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ (winProbDiff n : ℂ) * (2 * t) ^ n) (genFunc t) := by
  have heq : (fun w : ℂ ↦ ∑' n : ℕ, (winProbDiff n : ℂ) * (2 * w) ^ n) =ᶠ[𝓝 0] genFunc :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8)) fun w hw ↦
      tsum_eq_genFunc_of_norm_lt_eighth (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have hid := analyticOnNhd_tsum_ball_half.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_genFunc_ball_half (convex_ball 0 (1 / 2)).isPreconnected
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)) heq
  rw [← hid (by simpa [Metric.mem_ball, dist_zero_right] using ht)]
  exact (summable_winProbDiff_mul ht).hasSum

/-- `tsum` form of `gen_func_thm` on `‖t‖ < 1 / 2`. -/
theorem tsum_genFunc_eq {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    (∑' n : ℕ, (winProbDiff n : ℂ) * (2 * t) ^ n) = genFunc t := (gen_func_thm ht).tsum_eq

/-- Real generating function identity: for `|t| < 1 / 2`, `∑' n, Δ_n (2t)^n` converges to
`genFuncReal t`. -/
theorem hasSum_genFuncReal {t : ℝ} (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ winProbDiff n * (2 * t) ^ n) (genFuncReal t) := by
  have hc := gen_func_thm (t := (t : ℂ)) (by simpa [Complex.norm_real, Real.norm_eq_abs] using ht)
  have hcast : HasSum (fun n : ℕ ↦ ((winProbDiff n * (2 * t) ^ n : ℝ) : ℂ))
      ((genFuncReal t : ℝ) : ℂ) := by
    rw [ofReal_genFuncReal ht]; exact hc.congr_fun fun n ↦ by push_cast; rfl
  exact Complex.hasSum_ofReal.mp hcast

/-- `tsum` form of the real generating function identity on `|t| < 1 / 2`. -/
theorem tsum_genFuncReal_eq {t : ℝ} (ht : |t| < 1 / 2) :
    (∑' n : ℕ, winProbDiff n * (2 * t) ^ n) = genFuncReal t := (hasSum_genFuncReal ht).tsum_eq

end MainGeneratingFunction

end Papers.arxiv_2405_16660
