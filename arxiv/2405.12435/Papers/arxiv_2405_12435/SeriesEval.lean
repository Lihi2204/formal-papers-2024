module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Avoidance
   of vincular patterns by Catalan words", arXiv:2405.12435 (v2),
   https://arxiv.org/abs/2405.12435. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2405_12435.Basic

import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Maximum-Letter Statistics and Convergent Real Evaluation of Formal Power Series

This module provides shared combinatorics and analytic generating-function infrastructure for
Toufik Mansour and Mark Shattuck, *"Avoidance of vincular patterns by Catalan words"*
(`arXiv:2405.12435v2`), proved under standard Lean axioms:

- **Maximum-letter statistic** (`maxLetter`) on `List ℕ`, together with membership, monotonicity,
  and Catalan-word range bounds (`1 ≤ maxLetter w ≤ w.length`, discrete intermediate-value
  coverage `{1, …, maxLetter w}`).
- **Exponential growth bounds** (`c12_le_four_pow`, `c21_le_four_pow`) bounding all vincular
  avoidance counts by `catalan n ≤ 4 ^ n`.
- **Convergent real evaluation of `ℚ⟦X⟧`** (`AbsSummableAt`, `evalAt`), preserving ring
  operations (`1`, `X`, `+`, `-`, `*`, `^`), multiplicative inverses (`evalAt_inverse`),
  formal positive square roots (`evalAt_posSqrt`), and dominated `HasSum` decompositions
  (`hasSum_evalAt_of_summable_norm`), plus convergence of `catalanAvoid12Series` and
  `catalanAvoid21Series` on `|t| < 1 / 4`.

## Main declarations

- `Papers.arxiv_2405_12435.maxLetter`
- `Papers.arxiv_2405_12435.c12_le_four_pow`, `Papers.arxiv_2405_12435.c21_le_four_pow`
- `Papers.arxiv_2405_12435.AbsSummableAt`, `Papers.arxiv_2405_12435.evalAt`
- `Papers.arxiv_2405_12435.evalAt_mul`, `Papers.arxiv_2405_12435.evalAt_inverse`
- `Papers.arxiv_2405_12435.evalAt_posSqrt`
- `Papers.arxiv_2405_12435.hasSum_evalAt_of_summable_norm`
- `Papers.arxiv_2405_12435.hasSum_catalanAvoid12Series_real`
- `Papers.arxiv_2405_12435.hasSum_catalanAvoid21Series_real`

## Source correspondence

- `main.tex`, Sections 1–3: largest-letter parameter refinements
  and ordinary generating function evaluations `∑_{n ≥ 1} c_n(τ) t^n` for `|t|` sufficiently
  small.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_12435

open Finset
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Maximum letter of a word and Catalan word bounds -/

/-- Largest entry of a word `w : List ℕ` (`0` on the empty word `[]`). -/
def maxLetter (w : List ℕ) : ℕ :=
  w.foldr max 0

theorem maxLetter_def (w : List ℕ) : maxLetter w = w.foldr max 0 := by
  unfold maxLetter; rfl

@[simp, grind =]
theorem maxLetter_nil : maxLetter [] = 0 := by
  unfold maxLetter; rfl

@[simp, grind =]
theorem maxLetter_cons (a : ℕ) (w : List ℕ) : maxLetter (a :: w) = max a (maxLetter w) := by
  unfold maxLetter; rfl

theorem maxLetter_singleton (a : ℕ) : maxLetter [a] = a := by
  simp

@[simp]
theorem maxLetter_append (u v : List ℕ) : maxLetter (u ++ v) = max (maxLetter u) (maxLetter v) := by
  induction u with
  | nil => simp
  | cons a us ih => simp [ih, max_assoc]

theorem le_maxLetter_of_mem {w : List ℕ} {x : ℕ} (hx : x ∈ w) : x ≤ maxLetter w := by
  induction w with
  | nil => simp at hx
  | cons a ws ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · simp
    · exact (ih h).trans (by simp)

@[simp]
theorem maxLetter_le_iff {w : List ℕ} {m : ℕ} : maxLetter w ≤ m ↔ ∀ x ∈ w, x ≤ m := by
  induction w with
  | nil => simp
  | cons a ws ih =>
    simp only [maxLetter_cons, max_le_iff, ih, List.mem_cons]
    exact ⟨fun ⟨ha, hws⟩ x hx ↦ hx.elim (· ▸ ha) (hws x),
      fun h ↦ ⟨h a (Or.inl rfl), fun x hx ↦ h x (Or.inr hx)⟩⟩

theorem maxLetter_mem {w : List ℕ} (hw : w ≠ []) : maxLetter w ∈ w := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons a ws ih =>
    cases ws with
    | nil => simp
    | cons b bs =>
      rw [maxLetter_cons]
      rcases le_total a (maxLetter (b :: bs)) with h | h
      · rw [max_eq_right h]
        exact List.mem_cons_of_mem a (ih (List.cons_ne_nil b bs))
      · rw [max_eq_left h]
        exact List.mem_cons_self

theorem one_le_maxLetter_of_isCatalanWord {w : List ℕ} (hw : IsCatalanWord w) (hne : w ≠ []) :
    1 ≤ maxLetter w :=
  hw.1.1 _ (maxLetter_mem hne)

theorem maxLetter_le_length_of_isCatalanWord {w : List ℕ} (hw : IsCatalanWord w) :
    maxLetter w ≤ w.length :=
  maxLetter_le_iff.mpr fun _ hx ↦ (mem_Icc_of_isCatalanWord hw hx).2

/-- Every integer in `{1, …, maxLetter w}` occurs in a Catalan word `w`. -/
theorem mem_of_le_maxLetter_of_isCatalanWord {w : List ℕ} (hw : IsCatalanWord w)
    {x : ℕ} (hx1 : 1 ≤ x) (hxm : x ≤ maxLetter w) : x ∈ w := by
  have hne : w ≠ [] := by
    rintro rfl
    simp at hxm
    omega
  obtain ⟨k, hk, hwk⟩ := List.getElem_of_mem (maxLetter_mem hne)
  have hstep : ∀ j : ℕ, (hj : j < w.length) → ∀ y, 1 ≤ y → y ≤ w[j] → y ∈ w := by
    intro j
    induction j with
    | zero =>
      intro hj y hy1 hy0
      have hw0 : w[0] = 1 := by simpa [List.head_eq_getElem] using hw.2 hne
      have hy : y = w[0] := by omega
      exact hy ▸ List.getElem_mem hj
    | succ j ih =>
      intro hj y hy1 hyj
      by_cases hle : y ≤ w[j]'(Nat.lt_of_succ_lt hj)
      · exact ih (Nat.lt_of_succ_lt hj) y hy1 hle
      · have hs := hw.1.2 j hj
        have hy : y = w[j + 1] := by omega
        exact hy ▸ List.getElem_mem hj
  exact hstep k hk x hx1 (hwk ▸ hxm)

/-- Avoidance counts `c_n(p₁-p₂p₃)` are bounded by `catalan n`. -/
theorem c12_le_catalan (p₁ p₂ p₃ n : ℕ) : c12 p₁ p₂ p₃ n ≤ catalan n := by
  change (catalanAvoid12 p₁ p₂ p₃ n).card ≤ catalan n
  rw [← card_catalanWords_eq_catalan]
  exact Finset.card_le_card fun w hw ↦
    mem_catalanWords_iff.mpr ⟨(mem_catalanAvoid12_iff.mp hw).1,
      (mem_catalanAvoid12_iff.mp hw).2.1⟩

/-- Avoidance counts `c_n(p₁p₂-p₃)` are bounded by `catalan n`. -/
theorem c21_le_catalan (p₁ p₂ p₃ n : ℕ) : c21 p₁ p₂ p₃ n ≤ catalan n := by
  change (catalanAvoid21 p₁ p₂ p₃ n).card ≤ catalan n
  rw [← card_catalanWords_eq_catalan]
  exact Finset.card_le_card fun w hw ↦
    mem_catalanWords_iff.mpr ⟨(mem_catalanAvoid21_iff.mp hw).1,
      (mem_catalanAvoid21_iff.mp hw).2.1⟩

/-- Exponential bound `c_n(p₁-p₂p₃) ≤ 4 ^ n`. -/
theorem c12_le_four_pow (p₁ p₂ p₃ n : ℕ) : c12 p₁ p₂ p₃ n ≤ 4 ^ n :=
  (c12_le_catalan p₁ p₂ p₃ n).trans (Nat.catalan_le_four_pow n)

/-- Exponential bound `c_n(p₁p₂-p₃) ≤ 4 ^ n`. -/
theorem c21_le_four_pow (p₁ p₂ p₃ n : ℕ) : c21 p₁ p₂ p₃ n ≤ 4 ^ n :=
  (c21_le_catalan p₁ p₂ p₃ n).trans (Nat.catalan_le_four_pow n)

/-! ### Convergent real evaluation of `ℚ⟦X⟧` -/

/-- Absolute summability of a rational formal power series `F : ℚ⟦X⟧` at `t : ℝ`. -/
def AbsSummableAt (F : ℚ⟦X⟧) (t : ℝ) : Prop :=
  Summable fun n : ℕ ↦ |((PowerSeries.coeff (R := ℚ) n F) : ℝ) * t ^ n|

theorem absSummableAt_def (F : ℚ⟦X⟧) (t : ℝ) :
    AbsSummableAt F t ↔
      Summable fun n : ℕ ↦ |((PowerSeries.coeff (R := ℚ) n F) : ℝ) * t ^ n| := by
  unfold AbsSummableAt; rfl

/-- Real evaluation `∑' n, (coeff n F : ℝ) * t ^ n` of `F : ℚ⟦X⟧` at `t : ℝ`. -/
noncomputable def evalAt (F : ℚ⟦X⟧) (t : ℝ) : ℝ :=
  ∑' n : ℕ, ((PowerSeries.coeff (R := ℚ) n F) : ℝ) * t ^ n

theorem evalAt_def (F : ℚ⟦X⟧) (t : ℝ) :
    evalAt F t = ∑' n : ℕ, ((PowerSeries.coeff (R := ℚ) n F) : ℝ) * t ^ n := by
  unfold evalAt; rfl

theorem AbsSummableAt.norm {F : ℚ⟦X⟧} {t : ℝ} (hF : AbsSummableAt F t) :
    Summable fun n : ℕ ↦ ‖((PowerSeries.coeff (R := ℚ) n F) : ℝ) * t ^ n‖ := by
  rw [absSummableAt_def] at hF
  simpa only [Real.norm_eq_abs] using hF

theorem AbsSummableAt.summable {F : ℚ⟦X⟧} {t : ℝ} (hF : AbsSummableAt F t) :
    Summable fun n : ℕ ↦ ((PowerSeries.coeff (R := ℚ) n F) : ℝ) * t ^ n :=
  hF.norm.of_norm

theorem AbsSummableAt.hasSum {F : ℚ⟦X⟧} {t : ℝ} (hF : AbsSummableAt F t) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff (R := ℚ) n F) : ℝ) * t ^ n) (evalAt F t) := by
  rw [evalAt_def]
  exact hF.summable.hasSum

/-- Exponential coefficient bound implies `AbsSummableAt F t` whenever `|t| * R < 1`. -/
theorem absSummableAt_of_coeff_le_pow {F : ℚ⟦X⟧} {t C R : ℝ}
    (hR : 0 ≤ R) (htR : |t| * R < 1)
    (hbound : ∀ n : ℕ, |((PowerSeries.coeff (R := ℚ) n F) : ℝ)| ≤ C * R ^ n) :
    AbsSummableAt F t := by
  rw [absSummableAt_def]
  have hgeom : Summable fun n : ℕ ↦ C * (|t| * R) ^ n :=
    (summable_geometric_of_lt_one (mul_nonneg (abs_nonneg t) hR) htR).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hgeom
  rw [abs_mul, abs_pow]
  calc |((PowerSeries.coeff (R := ℚ) n F) : ℝ)| * |t| ^ n
      ≤ (C * R ^ n) * |t| ^ n :=
        mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg (abs_nonneg t) n)
    _ = C * (|t| * R) ^ n := by rw [mul_pow]; ring

@[simp]
theorem absSummableAt_zero (t : ℝ) : AbsSummableAt 0 t := by
  simp [absSummableAt_def]

@[simp]
theorem evalAt_zero (t : ℝ) : evalAt 0 t = 0 := by
  simp [evalAt_def]

@[simp]
theorem evalAt_at_zero (F : ℚ⟦X⟧) :
    evalAt F 0 = ((PowerSeries.constantCoeff (R := ℚ) F) : ℝ) := by
  rw [evalAt_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

@[simp]
theorem absSummableAt_C (q : ℚ) (t : ℝ) : AbsSummableAt (PowerSeries.C q) t := by
  rw [absSummableAt_def]
  refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
  rw [Finset.mem_singleton] at hn
  simp [PowerSeries.coeff_C, hn]

@[simp]
theorem evalAt_C (q : ℚ) (t : ℝ) : evalAt (PowerSeries.C q) t = (q : ℝ) := by
  rw [evalAt_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [PowerSeries.coeff_C, hn]

@[simp]
theorem absSummableAt_one (t : ℝ) : AbsSummableAt 1 t := by
  simpa using absSummableAt_C 1 t

@[simp]
theorem evalAt_one (t : ℝ) : evalAt 1 t = 1 := by
  simpa using evalAt_C 1 t

@[simp]
theorem absSummableAt_X_pow (k : ℕ) (t : ℝ) : AbsSummableAt (PowerSeries.X ^ k) t := by
  rw [absSummableAt_def]
  refine summable_of_ne_finset_zero (s := {k}) fun n hn ↦ ?_
  rw [Finset.mem_singleton] at hn
  simp [PowerSeries.coeff_X_pow, hn]

@[simp]
theorem evalAt_X_pow (k : ℕ) (t : ℝ) : evalAt (PowerSeries.X ^ k) t = t ^ k := by
  rw [evalAt_def, tsum_eq_single k]
  · simp [PowerSeries.coeff_X_pow]
  · intro n hn
    simp [PowerSeries.coeff_X_pow, hn]

@[simp]
theorem absSummableAt_X (t : ℝ) : AbsSummableAt PowerSeries.X t := by
  simpa using absSummableAt_X_pow 1 t

@[simp]
theorem evalAt_X (t : ℝ) : evalAt PowerSeries.X t = t := by
  simpa using evalAt_X_pow 1 t

theorem AbsSummableAt.add {F G : ℚ⟦X⟧} {t : ℝ}
    (hF : AbsSummableAt F t) (hG : AbsSummableAt G t) : AbsSummableAt (F + G) t := by
  rw [absSummableAt_def] at hF hG ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (Summable.add hF hG)
  rw [map_add, Rat.cast_add, add_mul]
  exact abs_add_le _ _

theorem evalAt_add {F G : ℚ⟦X⟧} {t : ℝ}
    (hF : AbsSummableAt F t) (hG : AbsSummableAt G t) :
    evalAt (F + G) t = evalAt F t + evalAt G t := by
  simp only [evalAt_def, map_add, Rat.cast_add, add_mul]
  exact hF.summable.tsum_add hG.summable

theorem AbsSummableAt.neg {F : ℚ⟦X⟧} {t : ℝ} (hF : AbsSummableAt F t) :
    AbsSummableAt (-F) t := by
  rw [absSummableAt_def] at hF ⊢
  simpa [neg_mul, abs_neg] using hF

@[simp]
theorem evalAt_neg (F : ℚ⟦X⟧) (t : ℝ) : evalAt (-F) t = -evalAt F t := by
  simp [evalAt_def, neg_mul, tsum_neg]

theorem AbsSummableAt.sub {F G : ℚ⟦X⟧} {t : ℝ}
    (hF : AbsSummableAt F t) (hG : AbsSummableAt G t) : AbsSummableAt (F - G) t := by
  rw [sub_eq_add_neg]
  exact hF.add hG.neg

theorem evalAt_sub {F G : ℚ⟦X⟧} {t : ℝ}
    (hF : AbsSummableAt F t) (hG : AbsSummableAt G t) :
    evalAt (F - G) t = evalAt F t - evalAt G t := by
  rw [sub_eq_add_neg, evalAt_add hF hG.neg, evalAt_neg, sub_eq_add_neg]

/-- Cauchy product of absolutely summable formal power series evaluates to the product of their
evaluations. -/
theorem AbsSummableAt.mul {F G : ℚ⟦X⟧} {t : ℝ}
    (hF : AbsSummableAt F t) (hG : AbsSummableAt G t) : AbsSummableAt (F * G) t := by
  rw [absSummableAt_def] at hF hG ⊢
  let a : ℕ → ℝ := fun i ↦ |((PowerSeries.coeff (R := ℚ) i F) : ℝ) * t ^ i|
  let b : ℕ → ℝ := fun j ↦ |((PowerSeries.coeff (R := ℚ) j G) : ℝ) * t ^ j|
  have hprod : Summable (fun p : ℕ × ℕ ↦ a p.1 * b p.2) :=
    hF.mul_of_nonneg hG (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  let e : (Σ n : ℕ, {x : ℕ × ℕ // x ∈ Finset.antidiagonal n}) ≃ ℕ × ℕ :=
    { toFun := fun p ↦ p.2.1
      invFun := fun xy ↦ ⟨xy.1 + xy.2, ⟨xy, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨n, ⟨xy, hxy⟩⟩ ↦ by
        have hn : xy.1 + xy.2 = n := Finset.mem_antidiagonal.mp hxy
        subst hn; rfl
      right_inv := fun _ ↦ rfl }
  have hsigma : Summable (fun p : Σ n : ℕ, {x : ℕ × ℕ // x ∈ Finset.antidiagonal n} ↦
      a p.2.1.1 * b p.2.1.2) := e.summable_iff.mpr hprod
  have hanti : Summable (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) := by
    have hs := hsigma.sigma
    convert hs using 1
    ext n
    dsimp
    rw [tsum_fintype]
    exact (Finset.sum_coe_sort (Finset.antidiagonal n) (fun p ↦ a p.1 * b p.2)).symm
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hanti
  rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  rw [← Finset.mem_antidiagonal.mp hp, pow_add, Rat.cast_mul]
  have heq : ((PowerSeries.coeff (R := ℚ) p.1 F) : ℝ) *
      ((PowerSeries.coeff (R := ℚ) p.2 G) : ℝ) * (t ^ p.1 * t ^ p.2) =
      (((PowerSeries.coeff (R := ℚ) p.1 F) : ℝ) * t ^ p.1) *
        (((PowerSeries.coeff (R := ℚ) p.2 G) : ℝ) * t ^ p.2) := by
    ring
  rw [heq, abs_mul]

theorem evalAt_mul {F G : ℚ⟦X⟧} {t : ℝ}
    (hF : AbsSummableAt F t) (hG : AbsSummableAt G t) :
    evalAt (F * G) t = evalAt F t * evalAt G t := by
  let f : ℕ → ℝ := fun i ↦ ((PowerSeries.coeff (R := ℚ) i F) : ℝ) * t ^ i
  let g : ℕ → ℝ := fun j ↦ ((PowerSeries.coeff (R := ℚ) j G) : ℝ) * t ^ j
  have hprod : Summable (fun p : ℕ × ℕ ↦ f p.1 * g p.2) :=
    summable_mul_of_summable_norm hF.norm hG.norm
  have hmul : evalAt F t * evalAt G t = ∑' p : ℕ × ℕ, f p.1 * g p.2 := by
    rw [evalAt_def, evalAt_def]
    exact tsum_mul_tsum_of_summable_norm hF.norm hG.norm
  let e : (Σ n : ℕ, {x : ℕ × ℕ // x ∈ Finset.antidiagonal n}) ≃ ℕ × ℕ :=
    { toFun := fun p ↦ p.2.1
      invFun := fun xy ↦ ⟨xy.1 + xy.2, ⟨xy, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨n, ⟨xy, hxy⟩⟩ ↦ by
        have hn : xy.1 + xy.2 = n := Finset.mem_antidiagonal.mp hxy
        subst hn; rfl
      right_inv := fun _ ↦ rfl }
  have hsig : Summable (fun p : Σ n : ℕ, {x : ℕ × ℕ // x ∈ Finset.antidiagonal n} ↦
      f p.2.1.1 * g p.2.1.2) := e.summable_iff.mpr hprod
  rw [hmul, ← e.tsum_eq]
  change evalAt (F * G) t =
    ∑' (p : Σ n : ℕ, {x : ℕ × ℕ // x ∈ Finset.antidiagonal n}), f p.2.1.1 * g p.2.1.2
  rw [hsig.tsum_sigma, evalAt_def]
  congr 1
  ext n
  dsimp
  rw [tsum_fintype, Finset.sum_coe_sort (Finset.antidiagonal n) (fun p ↦ f p.1 * g p.2),
    PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hp, pow_add, Rat.cast_mul]
  ring

theorem AbsSummableAt.pow {F : ℚ⟦X⟧} {t : ℝ} (hF : AbsSummableAt F t) (k : ℕ) :
    AbsSummableAt (F ^ k) t := by
  induction k with
  | zero => exact absSummableAt_one t
  | succ k ih => rw [pow_succ]; exact ih.mul hF

theorem evalAt_pow {F : ℚ⟦X⟧} {t : ℝ} (hF : AbsSummableAt F t) (k : ℕ) :
    evalAt (F ^ k) t = evalAt F t ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, evalAt_mul (hF.pow k) hF, ih, pow_succ]

theorem absSummableAt_sum {ι : Type*} (s : Finset ι) {F : ι → ℚ⟦X⟧} {t : ℝ}
    (hF : ∀ i ∈ s, AbsSummableAt (F i) t) : AbsSummableAt (∑ i ∈ s, F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

theorem evalAt_sum {ι : Type*} (s : Finset ι) {F : ι → ℚ⟦X⟧} {t : ℝ}
    (hF : ∀ i ∈ s, AbsSummableAt (F i) t) :
    evalAt (∑ i ∈ s, F i) t = ∑ i ∈ s, evalAt (F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' := hF a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, AbsSummableAt (F i) t := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, evalAt_add ha' (absSummableAt_sum s hs'),
      Finset.sum_insert ha, ih hs']

theorem absSummableAt_prod {ι : Type*} (s : Finset ι) {F : ι → ℚ⟦X⟧} {t : ℝ}
    (hF : ∀ i ∈ s, AbsSummableAt (F i) t) : AbsSummableAt (∏ i ∈ s, F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

theorem evalAt_prod {ι : Type*} (s : Finset ι) {F : ι → ℚ⟦X⟧} {t : ℝ}
    (hF : ∀ i ∈ s, AbsSummableAt (F i) t) :
    evalAt (∏ i ∈ s, F i) t = ∏ i ∈ s, evalAt (F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' := hF a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, AbsSummableAt (F i) t := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, evalAt_mul ha' (absSummableAt_prod s hs'),
      Finset.prod_insert ha, ih hs']

/-- Evaluation of `Ring.inverse U` when both `U` and `Ring.inverse U` are absolutely summable. -/
theorem evalAt_inverse {U : ℚ⟦X⟧} {t : ℝ} (hu : IsUnit U)
    (hU : AbsSummableAt U t) (hInv : AbsSummableAt (Ring.inverse U) t) :
    evalAt U t ≠ 0 ∧ evalAt (Ring.inverse U) t = (evalAt U t)⁻¹ := by
  have h1 : evalAt U t * evalAt (Ring.inverse U) t = 1 := by
    rw [← evalAt_mul hU hInv, Ring.mul_inverse_cancel U hu, evalAt_one]
  have hne : evalAt U t ≠ 0 := left_ne_zero_of_mul_eq_one h1
  exact ⟨hne, mul_left_cancel₀ hne (h1.trans (mul_inv_cancel₀ hne).symm)⟩

/-- Evaluation of `PowerSeries.posSqrt F` when non-negative on `t`. -/
theorem evalAt_posSqrt {F : ℚ⟦X⟧} {t : ℝ} (hc : PowerSeries.constantCoeff F = 1)
    (hS : AbsSummableAt (PowerSeries.posSqrt F) t)
    (hpos : 0 ≤ evalAt (PowerSeries.posSqrt F) t) :
    evalAt (PowerSeries.posSqrt F) t = Real.sqrt (evalAt F t) := by
  have hsq : evalAt (PowerSeries.posSqrt F) t ^ 2 = evalAt F t := by
    rw [← evalAt_pow hS 2, PowerSeries.posSqrt_sq hc]
  rw [← hsq, Real.sqrt_sq hpos]

/-- Dominated interchange between formal `HasSum` in `ℚ⟦X⟧` and real `HasSum` of `evalAt`. -/
theorem hasSum_evalAt_of_summable_norm {G : ℕ → ℚ⟦X⟧} {F : ℚ⟦X⟧} {t : ℝ}
    (hformal : HasSum G F)
    (hG : ∀ i : ℕ, AbsSummableAt (G i) t)
    (hdom : Summable fun i : ℕ ↦ ∑' n : ℕ, |((PowerSeries.coeff (R := ℚ) n (G i)) : ℝ) * t ^ n|) :
    AbsSummableAt F t ∧ HasSum (fun i : ℕ ↦ evalAt (G i) t) (evalAt F t) := by
  let u : ℕ × ℕ → ℝ := fun p ↦ ((PowerSeries.coeff (R := ℚ) p.2 (G p.1)) : ℝ) * t ^ p.2
  have hu_norm : Summable fun p : ℕ × ℕ ↦ ‖u p‖ := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun i ↦ ?_, ?_⟩
    · simpa only [u] using (hG i).norm
    · simpa only [u, Real.norm_eq_abs] using hdom
  have hu : Summable u := hu_norm.of_norm
  have hcoeff : ∀ n : ℕ,
      HasSum (fun i : ℕ ↦ u (i, n)) (((PowerSeries.coeff (R := ℚ) n F) : ℝ) * t ^ n) := by
    intro n
    have hc : HasSum (fun i : ℕ ↦ PowerSeries.coeff (R := ℚ) n (G i))
        (PowerSeries.coeff (R := ℚ) n F) :=
      (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℚ).mp hformal n
    have hcr : HasSum (fun i : ℕ ↦ ((PowerSeries.coeff (R := ℚ) n (G i)) : ℝ))
        ((PowerSeries.coeff (R := ℚ) n F) : ℝ) :=
      hc.map (Rat.castHom ℝ) (by fun_prop)
    exact hcr.mul_right (t ^ n)
  have hF_abs : AbsSummableAt F t := by
    rw [absSummableAt_def]
    have hswap := (summable_prod_of_nonneg fun p : ℕ × ℕ ↦ norm_nonneg (u (p.2, p.1))).mp
      hu_norm.prod_symm
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hswap.2
    have htsum_eq : ((PowerSeries.coeff (R := ℚ) n F) : ℝ) * t ^ n = ∑' i : ℕ, u (i, n) :=
      (hcoeff n).tsum_eq.symm
    rw [htsum_eq, ← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm (hswap.1 n)
  refine ⟨hF_abs, ?_⟩
  have h1 : HasSum (fun i : ℕ ↦ ∑' n : ℕ, u (i, n)) (∑' p : ℕ × ℕ, u p) :=
    hu.hasSum.prod_fiberwise fun i ↦ (hG i).summable.hasSum
  have h2 : ∑' p : ℕ × ℕ, u p = ∑' n : ℕ, ∑' i : ℕ, u (i, n) := by
    calc ∑' p : ℕ × ℕ, u p
        = ∑' p : ℕ × ℕ, u (p.2, p.1) := ((Equiv.prodComm ℕ ℕ).tsum_eq u).symm
      _ = ∑' n : ℕ, ∑' i : ℕ, u (i, n) := hu.prod_symm.tsum_prod
  have h3 : ∑' n : ℕ, ∑' i : ℕ, u (i, n) = evalAt F t := by
    rw [evalAt_def]
    congr 1; ext n; exact (hcoeff n).tsum_eq
  have h1' : HasSum (fun i : ℕ ↦ evalAt (G i) t) (∑' p : ℕ × ℕ, u p) := by
    simpa only [evalAt_def, u] using h1
  rwa [h2, h3] at h1'

/-! ### Convergence of `catalanAvoid12Series` and `catalanAvoid21Series` on `|t| < 1 / 4` -/

theorem absSummableAt_catalanAvoid12Series (p₁ p₂ p₃ : ℕ) {t : ℝ} (ht : |t| < 1 / 4) :
    AbsSummableAt (catalanAvoid12Series ℚ p₁ p₂ p₃) t := by
  refine absSummableAt_of_coeff_le_pow (C := 1) (R := 4) (by norm_num) (by linarith) fun n ↦ ?_
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_catalanAvoid12Series_succ, Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _),
      one_mul]
    exact_mod_cast c12_le_four_pow p₁ p₂ p₃ (n + 1)

theorem hasSum_catalanAvoid12Series_real (p₁ p₂ p₃ : ℕ) {t : ℝ} (ht : |t| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (c12 p₁ p₂ p₃ (n + 1) : ℝ) * t ^ (n + 1))
      (evalAt (catalanAvoid12Series ℚ p₁ p₂ p₃) t) := by
  have hs := (absSummableAt_catalanAvoid12Series p₁ p₂ p₃ ht).hasSum
  rw [← hasSum_nat_add_iff' 1] at hs
  simpa using hs

theorem absSummableAt_catalanAvoid21Series (p₁ p₂ p₃ : ℕ) {t : ℝ} (ht : |t| < 1 / 4) :
    AbsSummableAt (catalanAvoid21Series ℚ p₁ p₂ p₃) t := by
  refine absSummableAt_of_coeff_le_pow (C := 1) (R := 4) (by norm_num) (by linarith) fun n ↦ ?_
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_catalanAvoid21Series_succ, Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _),
      one_mul]
    exact_mod_cast c21_le_four_pow p₁ p₂ p₃ (n + 1)

theorem hasSum_catalanAvoid21Series_real (p₁ p₂ p₃ : ℕ) {t : ℝ} (ht : |t| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (c21 p₁ p₂ p₃ (n + 1) : ℝ) * t ^ (n + 1))
      (evalAt (catalanAvoid21Series ℚ p₁ p₂ p₃) t) := by
  have hs := (absSummableAt_catalanAvoid21Series p₁ p₂ p₃ ht).hasSum
  rw [← hasSum_nat_add_iff' 1] at hs
  simpa using hs

end Papers.arxiv_2405_12435
