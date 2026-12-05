module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shay Golan, Arseny M. Shur, "Expected
   Density of Random Minimizers", arXiv:2410.16968, https://arxiv.org/abs/2410.16968. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.PrimitiveCount
public import Papers.arxiv_2410_16968.SmallWFormula

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horizontal Deviation Difference and Small-Window Positivity ($w \le k$)

Formalizes the horizontal deviation step $\Delta_\sigma(w) = \mathrm{dev}_\sigma(w + 1) -
\mathrm{dev}_\sigma(w)$, its closed representation via primitive-word counts, Möbius evaluations of
$\mathrm{prim}_\sigma(p)$, explicit rational polynomial formulas for $\Delta_\sigma(1), \ldots,
\Delta_\sigma(10)$, and strict positivity of $\Delta_\sigma(w)$ for $1 \le w \le \min\{10, k - 1\}$
and $\sigma \ge 2$, from Section 3.3 (first part) of Shay Golan and Arseny M. Shur, *Expected
Density of Random Minimizers* (`arXiv:2410.16968v1`, `CC BY 4.0`), under standard Lean axioms.

## Main declarations

- `deltaDev`, `deltaDev_def`, `deltaDev_zero`, `deltaDev_eq_deviation_sub`,
  `devFormula_eq_sum_deltaDev`:
  horizontal deviation difference $\Delta_\sigma(w)$ and telescoping sum for `devFormula`.
- `deltaSum1`, `deltaSum1_def`, `deltaSum1_eq_sum_Icc`, `deltaSum2`,
  `deltaSum2_def`, `deltaSum2_eq_sum_Icc`, `tildeDelta`, `tildeDelta_def`.
- `deltaSum1_add_deltaSum2_eq_tildeDelta`, `deltaDev_eq_tildeDelta_div`,
  `deltaDev_eq_s1_add_s2_div`, `deviation_succ_sub_eq_s1_add_s2_div`.
- `card_primitiveWords_fin_eq_moebius_sum`, `primCount_eq_one_eval`, `primCount_two_eq`,
  `primCount_three_eq`, `primCount_four_eq`, `primCount_five_eq`, `primCount_six_eq`,
  `primCount_seven_eq`, `primCount_eight_eq`, `primCount_nine_eq`, `primCount_ten_eq`,
  `primCount_eleven_eq`, `primCount_sixty_eq`.
- `deltaDev_one_eq`, `deltaDev_two_eq`, `deltaDev_three_eq`, `deltaDev_four_eq`,
  `deltaDev_five_eq`, `deltaDev_six_eq`, `deltaDev_seven_eq`,
  `deltaDev_seven_ne_paper_display`, `deltaDev_eight_eq`, `deltaDev_nine_eq`, `deltaDev_ten_eq`.
- `deltaDev_pos_of_le_ten`, `deviation_succ_sub_pos_of_le_ten`,
  `devFormula_pos_of_two_le_le_eleven`.

## Source correspondence

Corresponds to `arxiv.tex` (Section 3.3, lines 459–536,
`arXiv:2410.16968v1`): `\label{l:delta_dev}`, and `\label{l:delta_smallw}`.

## Formalization Notes

In the proof display of `\label{l:delta_smallw}` (`arxiv.tex`, line 528, `arXiv:2410.16968v1`),
the polynomial for $\Delta_\sigma(7)$ is printed as
$\frac{1}{72}(2\sigma^7 - \sigma^6 + 3\sigma^5 + 6\sigma^4 - 11\sigma^3 + 10\sigma^2 - 5\sigma)$,
with linear coefficient $-5\sigma$. Unwrapping `\eqref{e:s1}` and `\eqref{e:s2}` (or
`\eqref{e:s1s2_wrapped}`) at $w = 7$, the $p = 7$ term $(\sigma^7 - \sigma)(-5\sigma + 7)$ yields
linear coefficient $-7\sigma$, so the exact value is
$\frac{1}{72}(2\sigma^7 - \sigma^6 + 3\sigma^5 + 6\sigma^4 - 11\sigma^3 + 10\sigma^2 - 7\sigma)$
(`deltaDev_seven_eq`). At $\sigma = 2, k = 8, w = 7$, the true step is $161 / 36$ whereas the
printed polynomial evaluates to $163 / 36$ (`deltaDev_seven_ne_paper_display`). The corrected
polynomial remains strictly positive for all $\sigma \ge 2$ (`deltaDev_pos_of_le_ten`).
-/

public section

namespace Papers.arxiv_2410_16968

open scoped ArithmeticFunction.Moebius

section HorizontalDeviationFormula

/-- Horizontal deviation step $\Delta_\sigma(w) = \mathrm{dev}_\sigma(w + 1) -
\mathrm{dev}_\sigma(w)$ in the $k$-independent short-window regime. -/
def deltaDev (σ w : ℕ) : ℚ :=
  devFormula σ (w + 1) - devFormula σ w

/-- Definitional unfolding of `deltaDev`. -/
theorem deltaDev_def (σ w : ℕ) :
    deltaDev σ w = devFormula σ (w + 1) - devFormula σ w := by rfl

/-- At $w = 0$, both `devFormula σ 1` and `devFormula σ 0` vanish, so `deltaDev σ 0 = 0`. -/
@[simp]
theorem deltaDev_zero (σ : ℕ) : deltaDev σ 0 = 0 := by
  rw [deltaDev_def, devFormula_one, devFormula_zero, sub_zero]

/-- For $1 \le \sigma$ and $w + 1 \le k$, `deltaDev σ w` equals the actual deviation step
`deviation σ k (w + 1) - deviation σ k w`. -/
theorem deltaDev_eq_deviation_sub {σ k w : ℕ} (hσ : 1 ≤ σ) (hwk : w + 1 ≤ k) :
    deltaDev σ w = deviation σ k (w + 1) - deviation σ k w := by
  rw [deltaDev_def, deviation_eq_devFormula hσ hwk, deviation_eq_devFormula hσ (by omega)]

/-- Telescoping representation of `devFormula σ w` for $1 \le w$ as the sum of horizontal steps
`deltaDev σ j` over $1 \le j < w$. -/
theorem devFormula_eq_sum_deltaDev (σ : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    devFormula σ w = ∑ j ∈ Finset.Ico 1 w, deltaDev σ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hw
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      ← ih (by omega), deltaDev_def]
    ring

/-- First numerator sum $S_1$ in the horizontal deviation difference formula:
$\sum_{j=0}^w (2j - w)\, \sigma^j\, \mathrm{prim}_\sigma(w + 1 - j)$. -/
def deltaSum1 (σ w : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (w + 1),
    (2 * (j : ℚ) - (w : ℚ)) * (σ : ℚ) ^ j * (List.primCount σ (w + 1 - j) : ℚ)

/-- Definitional unfolding of `deltaSum1`. -/
theorem deltaSum1_def (σ w : ℕ) :
    deltaSum1 σ w = ∑ j ∈ Finset.range (w + 1),
      (2 * (j : ℚ) - (w : ℚ)) * (σ : ℚ) ^ j * (List.primCount σ (w + 1 - j) : ℚ) := by rfl

/-- Reindexing `deltaSum1 σ w` by period $p = w + 1 - j \in \{1, \ldots, w + 1\}$. -/
theorem deltaSum1_eq_sum_Icc (σ w : ℕ) :
    deltaSum1 σ w = ∑ p ∈ Finset.Icc 1 (w + 1),
      ((w : ℚ) + 2 - 2 * (p : ℚ)) * (σ : ℚ) ^ (w + 1 - p) * (List.primCount σ p : ℚ) := by
  rw [deltaSum1_def]
  refine Finset.sum_bij (fun j _ ↦ w + 1 - j)
    (fun j hj ↦ by have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
    (fun p hp ↦ by
      rcases Finset.mem_Icc.mp hp with ⟨_, _⟩
      exact ⟨w + 1 - p, Finset.mem_range.mpr (by omega), by omega⟩)
    fun j hj ↦ by
      have hj_le : j ≤ w + 1 := Nat.le_of_lt (Finset.mem_range.mp hj)
      rw [show w + 1 - (w + 1 - j) = j by omega, Nat.cast_sub hj_le]; push_cast; ring

/-- Second numerator sum $S_2$ in the horizontal deviation difference formula:
$\sum_{j=0}^{w-1} (w - 2j)\, \sigma^j\, \mathrm{prim}_\sigma(w - j)$. -/
def deltaSum2 (σ w : ℕ) : ℚ :=
  ∑ j ∈ Finset.range w,
    ((w : ℚ) - 2 * (j : ℚ)) * (σ : ℚ) ^ j * (List.primCount σ (w - j) : ℚ)

/-- Definitional unfolding of `deltaSum2`. -/
theorem deltaSum2_def (σ w : ℕ) :
    deltaSum2 σ w = ∑ j ∈ Finset.range w,
      ((w : ℚ) - 2 * (j : ℚ)) * (σ : ℚ) ^ j * (List.primCount σ (w - j) : ℚ) := by rfl

/-- Reindexing `deltaSum2 σ w` by period $p = w - j \in \{1, \ldots, w\}$. -/
theorem deltaSum2_eq_sum_Icc (σ w : ℕ) :
    deltaSum2 σ w = ∑ p ∈ Finset.Icc 1 w,
      (2 * (p : ℚ) - (w : ℚ)) * (σ : ℚ) ^ (w - p) * (List.primCount σ p : ℚ) := by
  rw [deltaSum2_def]
  refine Finset.sum_bij (fun j _ ↦ w - j)
    (fun j hj ↦ by have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
    (fun p hp ↦ by
      rcases Finset.mem_Icc.mp hp with ⟨_, _⟩
      exact ⟨w - p, Finset.mem_range.mpr (by omega), by omega⟩)
    fun j hj ↦ by
      have hj_le : j ≤ w := Nat.le_of_lt (Finset.mem_range.mp hj)
      rw [show w - (w - j) = j by omega, Nat.cast_sub hj_le]; ring

/-- Wrapped numerator $\tilde{\Delta}_\sigma(w) = -w\,\mathrm{prim}_\sigma(w + 1) +
\sum_{p=1}^w \mathrm{prim}_\sigma(p)\,\sigma^{w-p}((w - 2p + 2)\sigma - w + 2p)$. -/
def tildeDelta (σ w : ℕ) : ℚ :=
  -(w : ℚ) * (List.primCount σ (w + 1) : ℚ) +
    ∑ p ∈ Finset.Icc 1 w, (List.primCount σ p : ℚ) * (σ : ℚ) ^ (w - p) *
      (((w : ℚ) - 2 * (p : ℚ) + 2) * (σ : ℚ) - (w : ℚ) + 2 * (p : ℚ))

/-- Definitional unfolding of `tildeDelta`. -/
theorem tildeDelta_def (σ w : ℕ) :
    tildeDelta σ w = -(w : ℚ) * (List.primCount σ (w + 1) : ℚ) +
      ∑ p ∈ Finset.Icc 1 w, (List.primCount σ p : ℚ) * (σ : ℚ) ^ (w - p) *
        (((w : ℚ) - 2 * (p : ℚ) + 2) * (σ : ℚ) - (w : ℚ) + 2 * (p : ℚ)) := by rfl

/-- Unwrapping `tildeDelta σ w` yields identically `deltaSum1 σ w + deltaSum2 σ w`. -/
theorem deltaSum1_add_deltaSum2_eq_tildeDelta (σ w : ℕ) :
    deltaSum1 σ w + deltaSum2 σ w = tildeDelta σ w := by
  rw [deltaSum1_eq_sum_Icc, deltaSum2_eq_sum_Icc, tildeDelta_def,
    show Finset.Icc 1 (w + 1) = insert (w + 1) (Finset.Icc 1 w) by
      ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp)]
  have htop : ((w : ℚ) + 2 - 2 * ((w + 1 : ℕ) : ℚ)) * (σ : ℚ) ^ (w + 1 - (w + 1)) *
      (List.primCount σ (w + 1) : ℚ) = -(w : ℚ) * (List.primCount σ (w + 1) : ℚ) := by
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_add, Nat.cast_one]; ring
  rw [htop, add_assoc, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpw : p ≤ w := (Finset.mem_Icc.mp hp).2
  have hpow : (σ : ℚ) ^ (w + 1 - p) = (σ : ℚ) ^ (w - p) * (σ : ℚ) := by
    rw [← pow_succ]; congr 1; omega
  rw [hpow]; ring

/-- Closed rational expression for `deltaDev σ w` in terms of `tildeDelta σ w` when $1 \le \sigma$:
$\Delta_\sigma(w) = \tilde{\Delta}_\sigma(w) / ((w + 1)(w + 2))$. -/
theorem deltaDev_eq_tildeDelta_div {σ : ℕ} (hσ : 1 ≤ σ) (w : ℕ) :
    deltaDev σ w = tildeDelta σ w / (((w : ℚ) + 1) * ((w : ℚ) + 2)) := by
  have hIcc : Finset.Icc 1 (w + 1) = insert (w + 1) (Finset.Icc 1 w) := by
    ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotMem : w + 1 ∉ Finset.Icc 1 w := by simp
  rw [deltaDev_def, devFormula_def, devFormula_def, hIcc, Finset.sum_insert hnotMem,
    Finset.sum_insert hnotMem]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, Nat.cast_add, Nat.cast_one,
    sub_self, zero_div, sub_zero, zero_add]
  have hΔ : ∀ A B C D : ℚ, (A + B - C) - (B - D) = A - C + D := fun _ _ _ _ ↦ by ring
  rw [hΔ]
  have hσ_ne : (σ : ℚ) ≠ 0 := by positivity
  have hw1_ne : (w : ℚ) + 1 ≠ 0 := by positivity
  have hw2_ne : (w : ℚ) + 1 + 1 ≠ 0 := by positivity
  have hw2'_ne : (w : ℚ) + 2 ≠ 0 := by positivity
  have hlead : (1 / ((w : ℚ) + 1)) * (List.primCount σ (w + 1) : ℚ) -
      (2 / ((w : ℚ) + 1 + 1)) * (List.primCount σ (w + 1) : ℚ) =
      (-(w : ℚ) * (List.primCount σ (w + 1) : ℚ)) / (((w : ℚ) + 1) * ((w : ℚ) + 2)) := by
    rw [show (w : ℚ) + 1 + 1 = (w : ℚ) + 2 by ring]
    field_simp
    ring
  have hterm : ∀ p ∈ Finset.Icc 1 w,
      (1 / ((w : ℚ) + 1)) * ((List.primCount σ p : ℚ) * (σ : ℚ) ^ (w + 1 - p) *
        (2 * ((w : ℚ) + 1) - 2 * (p : ℚ) + 1 -
          (4 * ((w : ℚ) + 1) - 4 * (p : ℚ) - 1) / (σ : ℚ) +
          (2 * ((w : ℚ) + 1) - 2 * (p : ℚ) - 2) / (σ : ℚ) ^ 2)) -
      (2 / ((w : ℚ) + 1 + 1)) * ((List.primCount σ p : ℚ) * (σ : ℚ) ^ (w + 1 - p) *
        ((w : ℚ) + 1 - (p : ℚ) + 1 - ((w : ℚ) + 1 - (p : ℚ)) / (σ : ℚ))) +
      (2 / ((w : ℚ) + 1)) * ((List.primCount σ p : ℚ) * (σ : ℚ) ^ (w - p) *
        ((w : ℚ) - (p : ℚ) + 1 - ((w : ℚ) - (p : ℚ)) / (σ : ℚ))) =
      ((List.primCount σ p : ℚ) * (σ : ℚ) ^ (w - p) *
        (((w : ℚ) - 2 * (p : ℚ) + 2) * (σ : ℚ) - (w : ℚ) + 2 * (p : ℚ))) /
        (((w : ℚ) + 1) * ((w : ℚ) + 2)) := fun p hp ↦ by
    have hpw : p ≤ w := (Finset.mem_Icc.mp hp).2
    have hpow : (σ : ℚ) ^ (w + 1 - p) = (σ : ℚ) ^ (w - p) * (σ : ℚ) := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow, show (w : ℚ) + 1 + 1 = (w : ℚ) + 2 by ring]
    field_simp
    ring
  have hsplit : ∀ P S₁ S₂ S₃ : ℚ,
      (1 / ((w : ℚ) + 1)) * (P + S₁) - (2 / ((w : ℚ) + 1 + 1)) * (P + S₂) +
        (2 / ((w : ℚ) + 1)) * S₃ =
      ((1 / ((w : ℚ) + 1)) * P - (2 / ((w : ℚ) + 1 + 1)) * P) +
        ((1 / ((w : ℚ) + 1)) * S₁ - (2 / ((w : ℚ) + 1 + 1)) * S₂ + (2 / ((w : ℚ) + 1)) * S₃) :=
    fun _ _ _ _ ↦ by ring
  rw [hsplit, hlead, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl hterm, ← Finset.sum_div, ← add_div,
    tildeDelta_def]

/-- Horizontal deviation difference formula in terms of $S_1 + S_2$ for $\sigma \ge 2$:
$\Delta_\sigma(w) = (S_1 + S_2) / ((w + 1)(w + 2))$. -/
theorem deltaDev_eq_s1_add_s2_div {σ : ℕ} (hσ : 2 ≤ σ) (w : ℕ) :
    deltaDev σ w = (deltaSum1 σ w + deltaSum2 σ w) / (((w : ℚ) + 1) * ((w : ℚ) + 2)) := by
  rw [deltaSum1_add_deltaSum2_eq_tildeDelta, deltaDev_eq_tildeDelta_div (by omega) w]

/-- Horizontal deviation step for `deviation σ k` when $2 \le \sigma$, $1 \le k$, and
$w \le k - 1$:
$\mathrm{dev}_\sigma(k, w + 1) - \mathrm{dev}_\sigma(k, w) = \frac{S_1 + S_2}{(w + 1)(w + 2)}$. -/
theorem deviation_succ_sub_eq_s1_add_s2_div {σ k w : ℕ} (hσ : 2 ≤ σ) (hk : 1 ≤ k)
    (hwk : w ≤ k - 1) :
    deviation σ k (w + 1) - deviation σ k w =
      (deltaSum1 σ w + deltaSum2 σ w) / (((w : ℚ) + 1) * ((w : ℚ) + 2)) := by
  rw [← deltaDev_eq_deviation_sub (by omega) (by omega), deltaDev_eq_s1_add_s2_div hσ w]

end HorizontalDeviationFormula

section MoebiusPrimitiveEvaluations

/-- Möbius divisor-sum formula for the number of $\sigma$-ary primitive words of length $p \ge 1$:
$|\mathrm{primitiveWords}(\mathrm{Fin}\ \sigma, p)| = \sum_{d \mid p} \mu(d)\,\sigma^{p / d}$. -/
theorem card_primitiveWords_fin_eq_moebius_sum (σ : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ((List.primitiveWords (Fin σ) p).card : ℤ) =
      ∑ d ∈ p.divisors, μ d * (σ : ℤ) ^ (p / d) := by
  have h := List.card_primitiveWords_eq_primCount (α := Fin σ) (p := p) hp
  rwa [Fintype.card_fin, List.primCount_def] at h

private lemma primCount_eq_pow_sub_properDivisors' (σ : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    List.primCount σ p = (σ : ℤ) ^ p - ∑ d ∈ p.properDivisors, List.primCount σ d := by
  have hsum := List.sum_card_primitiveWords_divisors (α := Fin σ) (n := p) hp
  rw [Fintype.card_fin, ← Nat.insert_self_properDivisors (by omega),
    Finset.sum_insert Nat.self_notMem_properDivisors] at hsum
  have hz : ((List.primitiveWords (Fin σ) p).card : ℤ) +
      ∑ d ∈ p.properDivisors, ((List.primitiveWords (Fin σ) d).card : ℤ) = (σ : ℤ) ^ p := by
    exact_mod_cast hsum
  have hp_prim : ((List.primitiveWords (Fin σ) p).card : ℤ) = List.primCount σ p := by
    have h := List.card_primitiveWords_eq_primCount (α := Fin σ) (p := p) hp
    rwa [Fintype.card_fin] at h
  have hd_prim : ∑ d ∈ p.properDivisors, ((List.primitiveWords (Fin σ) d).card : ℤ) =
      ∑ d ∈ p.properDivisors, List.primCount σ d :=
    Finset.sum_congr rfl fun d hd ↦ by
      have h := List.card_primitiveWords_eq_primCount (α := Fin σ)
        (Nat.pos_of_mem_properDivisors hd)
      rwa [Fintype.card_fin] at h
  rw [hp_prim, hd_prim] at hz
  linarith

/-- Evaluation $\mathrm{prim}_\sigma(1) = \sigma$. -/
theorem primCount_eq_one_eval (σ : ℕ) : List.primCount σ 1 = (σ : ℤ) :=
  List.primCount_one σ

/-- Evaluation $\mathrm{prim}_\sigma(2) = \sigma^2 - \sigma$. -/
theorem primCount_two_eq (σ : ℕ) : List.primCount σ 2 = (σ : ℤ) ^ 2 - (σ : ℤ) :=
  List.primCount_prime σ (by decide)

/-- Evaluation $\mathrm{prim}_\sigma(3) = \sigma^3 - \sigma$. -/
theorem primCount_three_eq (σ : ℕ) : List.primCount σ 3 = (σ : ℤ) ^ 3 - (σ : ℤ) :=
  List.primCount_prime σ (by decide)

/-- Evaluation $\mathrm{prim}_\sigma(4) = \sigma^4 - \sigma^2$. -/
theorem primCount_four_eq (σ : ℕ) : List.primCount σ 4 = (σ : ℤ) ^ 4 - (σ : ℤ) ^ 2 := by
  rw [primCount_eq_pow_sub_properDivisors' σ (by decide),
    show (4 : ℕ).properDivisors = {1, 2} by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton, primCount_eq_one_eval, primCount_two_eq]; ring

/-- Evaluation $\mathrm{prim}_\sigma(5) = \sigma^5 - \sigma$. -/
theorem primCount_five_eq (σ : ℕ) : List.primCount σ 5 = (σ : ℤ) ^ 5 - (σ : ℤ) :=
  List.primCount_prime σ (by decide)

/-- Evaluation $\mathrm{prim}_\sigma(6) = \sigma^6 - \sigma^3 - \sigma^2 + \sigma$. -/
theorem primCount_six_eq (σ : ℕ) :
    List.primCount σ 6 = (σ : ℤ) ^ 6 - (σ : ℤ) ^ 3 - (σ : ℤ) ^ 2 + (σ : ℤ) := by
  rw [primCount_eq_pow_sub_properDivisors' σ (by decide),
    show (6 : ℕ).properDivisors = {1, 2, 3} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, primCount_eq_one_eval, primCount_two_eq, primCount_three_eq]; ring

/-- Evaluation $\mathrm{prim}_\sigma(7) = \sigma^7 - \sigma$. -/
theorem primCount_seven_eq (σ : ℕ) : List.primCount σ 7 = (σ : ℤ) ^ 7 - (σ : ℤ) :=
  List.primCount_prime σ (by decide)

/-- Evaluation $\mathrm{prim}_\sigma(8) = \sigma^8 - \sigma^4$. -/
theorem primCount_eight_eq (σ : ℕ) : List.primCount σ 8 = (σ : ℤ) ^ 8 - (σ : ℤ) ^ 4 := by
  rw [primCount_eq_pow_sub_properDivisors' σ (by decide),
    show (8 : ℕ).properDivisors = {1, 2, 4} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, primCount_eq_one_eval, primCount_two_eq, primCount_four_eq]; ring

/-- Evaluation $\mathrm{prim}_\sigma(9) = \sigma^9 - \sigma^3$. -/
theorem primCount_nine_eq (σ : ℕ) : List.primCount σ 9 = (σ : ℤ) ^ 9 - (σ : ℤ) ^ 3 := by
  rw [primCount_eq_pow_sub_properDivisors' σ (by decide),
    show (9 : ℕ).properDivisors = {1, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton, primCount_eq_one_eval, primCount_three_eq]; ring

/-- Evaluation $\mathrm{prim}_\sigma(10) = \sigma^{10} - \sigma^5 - \sigma^2 + \sigma$. -/
theorem primCount_ten_eq (σ : ℕ) :
    List.primCount σ 10 = (σ : ℤ) ^ 10 - (σ : ℤ) ^ 5 - (σ : ℤ) ^ 2 + (σ : ℤ) := by
  rw [primCount_eq_pow_sub_properDivisors' σ (by decide),
    show (10 : ℕ).properDivisors = {1, 2, 5} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, primCount_eq_one_eval, primCount_two_eq, primCount_five_eq]; ring

/-- Evaluation $\mathrm{prim}_\sigma(11) = \sigma^{11} - \sigma$. -/
theorem primCount_eleven_eq (σ : ℕ) : List.primCount σ 11 = (σ : ℤ) ^ 11 - (σ : ℤ) :=
  List.primCount_prime σ (by decide)

private lemma primCount_twelve_eq (σ : ℕ) :
    List.primCount σ 12 = (σ : ℤ) ^ 12 - (σ : ℤ) ^ 6 - (σ : ℤ) ^ 4 + (σ : ℤ) ^ 2 := by
  rw [primCount_eq_pow_sub_properDivisors' σ (by decide),
    show (12 : ℕ).properDivisors = {1, 2, 3, 4, 6} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, primCount_eq_one_eval, primCount_two_eq, primCount_three_eq,
    primCount_four_eq, primCount_six_eq]; ring

private lemma primCount_fifteen_eq (σ : ℕ) :
    List.primCount σ 15 = (σ : ℤ) ^ 15 - (σ : ℤ) ^ 5 - (σ : ℤ) ^ 3 + (σ : ℤ) := by
  rw [primCount_eq_pow_sub_properDivisors' σ (by decide),
    show (15 : ℕ).properDivisors = {1, 3, 5} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, primCount_eq_one_eval, primCount_three_eq, primCount_five_eq]; ring

private lemma primCount_twenty_eq (σ : ℕ) :
    List.primCount σ 20 = (σ : ℤ) ^ 20 - (σ : ℤ) ^ 10 - (σ : ℤ) ^ 4 + (σ : ℤ) ^ 2 := by
  rw [primCount_eq_pow_sub_properDivisors' σ (by decide),
    show (20 : ℕ).properDivisors = {1, 2, 4, 5, 10} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, primCount_eq_one_eval, primCount_two_eq, primCount_four_eq,
    primCount_five_eq, primCount_ten_eq]; ring

private lemma primCount_thirty_eq (σ : ℕ) :
    List.primCount σ 30 = (σ : ℤ) ^ 30 - (σ : ℤ) ^ 15 - (σ : ℤ) ^ 10 - (σ : ℤ) ^ 6 +
      (σ : ℤ) ^ 5 + (σ : ℤ) ^ 3 + (σ : ℤ) ^ 2 - (σ : ℤ) := by
  rw [primCount_eq_pow_sub_properDivisors' σ (by decide),
    show (30 : ℕ).properDivisors = {1, 2, 3, 5, 6, 10, 15} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, primCount_eq_one_eval, primCount_two_eq, primCount_three_eq,
    primCount_five_eq, primCount_six_eq, primCount_ten_eq, primCount_fifteen_eq]; ring

/-- Inline Möbius example $\mathrm{prim}_\sigma(60) = \sigma^{60} - \sigma^{30} - \sigma^{20} -
\sigma^{12} + \sigma^{10} + \sigma^6 + \sigma^4 - \sigma^2$. -/
theorem primCount_sixty_eq (σ : ℕ) :
    List.primCount σ 60 = (σ : ℤ) ^ 60 - (σ : ℤ) ^ 30 - (σ : ℤ) ^ 20 - (σ : ℤ) ^ 12 +
      (σ : ℤ) ^ 10 + (σ : ℤ) ^ 6 + (σ : ℤ) ^ 4 - (σ : ℤ) ^ 2 := by
  rw [primCount_eq_pow_sub_properDivisors' σ (by decide),
    show (60 : ℕ).properDivisors = {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, primCount_eq_one_eval, primCount_two_eq, primCount_three_eq,
    primCount_four_eq, primCount_five_eq, primCount_six_eq, primCount_ten_eq, primCount_twelve_eq,
    primCount_fifteen_eq, primCount_twenty_eq, primCount_thirty_eq]; ring

end MoebiusPrimitiveEvaluations

section SmallWindowPolynomialsAndPositivity

private lemma sum_Icc_one (n : ℕ) (f : ℕ → ℚ) :
    ∑ p ∈ Finset.Icc 1 (n + 1), f p = (∑ p ∈ Finset.Icc 1 n, f p) + f (n + 1) :=
  Finset.sum_Icc_succ_top (Nat.le_add_left 1 n) f

/-- Polynomial evaluation $\Delta_\sigma(1) = \sigma / 3$ for $1 \le \sigma$. -/
theorem deltaDev_one_eq {σ : ℕ} (hσ : 1 ≤ σ) : deltaDev σ 1 = (σ : ℚ) / 3 := by
  rw [deltaDev_eq_tildeDelta_div hσ 1, tildeDelta_def, Finset.Icc_self, Finset.sum_singleton]
  norm_num only; rw [primCount_two_eq, primCount_eq_one_eval]; push_cast; ring

/-- Polynomial evaluation $\Delta_\sigma(2) = \sigma^2 / 6$ for $1 \le \sigma$. -/
theorem deltaDev_two_eq {σ : ℕ} (hσ : 1 ≤ σ) : deltaDev σ 2 = (σ : ℚ) ^ 2 / 6 := by
  rw [deltaDev_eq_tildeDelta_div hσ 2, tildeDelta_def]
  simp only [sum_Icc_one, Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty]
  norm_num only; rw [primCount_three_eq, primCount_two_eq, primCount_eq_one_eval]; push_cast; ring

/-- Polynomial evaluation $\Delta_\sigma(3) = (2\sigma^3 + 3\sigma^2 - 3\sigma) / 20$ for
$1 \le \sigma$. -/
theorem deltaDev_three_eq {σ : ℕ} (hσ : 1 ≤ σ) :
    deltaDev σ 3 = (2 * (σ : ℚ) ^ 3 + 3 * (σ : ℚ) ^ 2 - 3 * (σ : ℚ)) / 20 := by
  rw [deltaDev_eq_tildeDelta_div hσ 3, tildeDelta_def]
  simp only [sum_Icc_one, Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty]
  norm_num only
  rw [primCount_four_eq, primCount_three_eq, primCount_two_eq, primCount_eq_one_eval]
  push_cast; ring

/-- Polynomial evaluation $\Delta_\sigma(4) = (2\sigma^4 + 2\sigma^3 - 6\sigma^2 + 4\sigma) / 30$
for $1 \le \sigma$. -/
theorem deltaDev_four_eq {σ : ℕ} (hσ : 1 ≤ σ) :
    deltaDev σ 4 = (2 * (σ : ℚ) ^ 4 + 2 * (σ : ℚ) ^ 3 - 6 * (σ : ℚ) ^ 2 + 4 * (σ : ℚ)) / 30 := by
  rw [deltaDev_eq_tildeDelta_div hσ 4, tildeDelta_def]
  simp only [sum_Icc_one, Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty]
  norm_num only
  rw [primCount_five_eq, primCount_four_eq, primCount_three_eq, primCount_two_eq,
    primCount_eq_one_eval]; push_cast; ring

/-- Polynomial evaluation $\Delta_\sigma(5) =
(2\sigma^5 + \sigma^4 + \sigma^3 + 8\sigma^2 - 10\sigma) / 42$ for $1 \le \sigma$. -/
theorem deltaDev_five_eq {σ : ℕ} (hσ : 1 ≤ σ) :
    deltaDev σ 5 =
      (2 * (σ : ℚ) ^ 5 + (σ : ℚ) ^ 4 + (σ : ℚ) ^ 3 + 8 * (σ : ℚ) ^ 2 - 10 * (σ : ℚ)) / 42 := by
  rw [deltaDev_eq_tildeDelta_div hσ 5, tildeDelta_def]
  simp only [sum_Icc_one, Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty]
  norm_num only
  rw [primCount_six_eq, primCount_five_eq, primCount_four_eq, primCount_three_eq, primCount_two_eq,
    primCount_eq_one_eval]; push_cast; ring

/-- Polynomial evaluation $\Delta_\sigma(6) = (2\sigma^6 + 2\sigma^4 - 14\sigma^2 + 12\sigma) / 56$
for $1 \le \sigma$. -/
theorem deltaDev_six_eq {σ : ℕ} (hσ : 1 ≤ σ) :
    deltaDev σ 6 =
      (2 * (σ : ℚ) ^ 6 + 2 * (σ : ℚ) ^ 4 - 14 * (σ : ℚ) ^ 2 + 12 * (σ : ℚ)) / 56 := by
  rw [deltaDev_eq_tildeDelta_div hσ 6, tildeDelta_def]
  simp only [sum_Icc_one, Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty]
  norm_num only
  rw [primCount_seven_eq, primCount_six_eq, primCount_five_eq, primCount_four_eq,
    primCount_three_eq, primCount_two_eq, primCount_eq_one_eval]; push_cast; ring

/-- Exact polynomial evaluation $\Delta_\sigma(7) =
(2\sigma^7 - \sigma^6 + 3\sigma^5 + 6\sigma^4 - 11\sigma^3 + 10\sigma^2 - 7\sigma) / 72$ for
$1 \le \sigma$ (with linear coefficient $-7\sigma$). -/
theorem deltaDev_seven_eq {σ : ℕ} (hσ : 1 ≤ σ) :
    deltaDev σ 7 = (2 * (σ : ℚ) ^ 7 - (σ : ℚ) ^ 6 + 3 * (σ : ℚ) ^ 5 + 6 * (σ : ℚ) ^ 4 -
      11 * (σ : ℚ) ^ 3 + 10 * (σ : ℚ) ^ 2 - 7 * (σ : ℚ)) / 72 := by
  rw [deltaDev_eq_tildeDelta_div hσ 7, tildeDelta_def]
  simp only [sum_Icc_one, Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty]
  norm_num only
  rw [primCount_eight_eq, primCount_seven_eq, primCount_six_eq, primCount_five_eq,
    primCount_four_eq, primCount_three_eq, primCount_two_eq, primCount_eq_one_eval]
  push_cast; ring

/-- Genuine-carrier counterexample to the $-5\sigma$ linear term printed for $\Delta_\sigma(7)$:
at $\sigma = 2, k = 8, w = 7 \le \min(10, k - 1)$, both `deltaDev 2 7` and
`deviation 2 8 8 - deviation 2 8 7` equal $161 / 36$, whereas the printed polynomial evaluates to
$163 / 36$. -/
theorem deltaDev_seven_ne_paper_display :
    deltaDev 2 7 = 161 / 36 ∧
      deviation 2 8 8 - deviation 2 8 7 = 161 / 36 ∧
      deviation 2 8 8 - deviation 2 8 7 ≠
        (2 * (2 : ℚ) ^ 7 - (2 : ℚ) ^ 6 + 3 * (2 : ℚ) ^ 5 + 6 * (2 : ℚ) ^ 4 -
          11 * (2 : ℚ) ^ 3 + 10 * (2 : ℚ) ^ 2 - 5 * (2 : ℚ)) / 72 := by
  have hd : deltaDev 2 7 = 161 / 36 := by rw [deltaDev_seven_eq (by decide)]; norm_num
  have hdev : deviation 2 8 8 - deviation 2 8 7 = 161 / 36 := by
    rw [← deltaDev_eq_deviation_sub (by decide) (by decide), hd]
  refine ⟨hd, hdev, ?_⟩
  rw [hdev]; norm_num

/-- Polynomial evaluation $\Delta_\sigma(8) =
(2\sigma^8 - 2\sigma^7 + 4\sigma^6 + 4\sigma^5 - 16\sigma^4 + 16\sigma^3 - 6\sigma^2) / 90$ for
$1 \le \sigma$. -/
theorem deltaDev_eight_eq {σ : ℕ} (hσ : 1 ≤ σ) :
    deltaDev σ 8 = (2 * (σ : ℚ) ^ 8 - 2 * (σ : ℚ) ^ 7 + 4 * (σ : ℚ) ^ 6 + 4 * (σ : ℚ) ^ 5 -
      16 * (σ : ℚ) ^ 4 + 16 * (σ : ℚ) ^ 3 - 6 * (σ : ℚ) ^ 2) / 90 := by
  rw [deltaDev_eq_tildeDelta_div hσ 8, tildeDelta_def]
  simp only [sum_Icc_one, Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty]
  norm_num only
  rw [primCount_nine_eq, primCount_eight_eq, primCount_seven_eq, primCount_six_eq,
    primCount_five_eq, primCount_four_eq, primCount_three_eq, primCount_two_eq,
    primCount_eq_one_eval]; push_cast; ring

/-- Polynomial evaluation $\Delta_\sigma(9) =
(2\sigma^9 - 3\sigma^8 + 5\sigma^7 + 2\sigma^6 - 3\sigma^5 + 13\sigma^4 - 14\sigma^3 + 9\sigma^2
- 9\sigma) / 110$ for $1 \le \sigma$. -/
theorem deltaDev_nine_eq {σ : ℕ} (hσ : 1 ≤ σ) :
    deltaDev σ 9 = (2 * (σ : ℚ) ^ 9 - 3 * (σ : ℚ) ^ 8 + 5 * (σ : ℚ) ^ 7 + 2 * (σ : ℚ) ^ 6 -
      3 * (σ : ℚ) ^ 5 + 13 * (σ : ℚ) ^ 4 - 14 * (σ : ℚ) ^ 3 + 9 * (σ : ℚ) ^ 2 -
      9 * (σ : ℚ)) / 110 := by
  rw [deltaDev_eq_tildeDelta_div hσ 9, tildeDelta_def]
  simp only [sum_Icc_one, Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty]
  norm_num only
  rw [primCount_ten_eq, primCount_nine_eq, primCount_eight_eq, primCount_seven_eq,
    primCount_six_eq, primCount_five_eq, primCount_four_eq, primCount_three_eq, primCount_two_eq,
    primCount_eq_one_eval]; push_cast; ring

/-- Polynomial evaluation $\Delta_\sigma(10) =
(2\sigma^{10} - 4\sigma^9 + 6\sigma^8 - 12\sigma^4 + 8\sigma^3 - 18\sigma^2 + 20\sigma) / 132$ for
$1 \le \sigma$. -/
theorem deltaDev_ten_eq {σ : ℕ} (hσ : 1 ≤ σ) :
    deltaDev σ 10 = (2 * (σ : ℚ) ^ 10 - 4 * (σ : ℚ) ^ 9 + 6 * (σ : ℚ) ^ 8 - 12 * (σ : ℚ) ^ 4 +
      8 * (σ : ℚ) ^ 3 - 18 * (σ : ℚ) ^ 2 + 20 * (σ : ℚ)) / 132 := by
  rw [deltaDev_eq_tildeDelta_div hσ 10, tildeDelta_def]
  simp only [sum_Icc_one, Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty]
  norm_num only
  rw [primCount_eleven_eq, primCount_ten_eq, primCount_nine_eq, primCount_eight_eq,
    primCount_seven_eq, primCount_six_eq, primCount_five_eq, primCount_four_eq, primCount_three_eq,
    primCount_two_eq, primCount_eq_one_eval]; push_cast; ring

/-- Strict positivity of $\Delta_\sigma(w)$ for all $\sigma \ge 2$ and $1 \le w \le 10$. -/
theorem deltaDev_pos_of_le_ten {σ w : ℕ} (hσ : 2 ≤ σ) (hw1 : 1 ≤ w) (hw10 : w ≤ 10) :
    0 < deltaDev σ w := by
  have hσ1 : 1 ≤ σ := by omega
  let t : ℚ := (σ : ℚ) - 2
  have ht : 0 ≤ t := by
    have h2 : (2 : ℚ) ≤ (σ : ℚ) := by exact_mod_cast hσ
    dsimp only [t]; linarith
  have hs : (σ : ℚ) = t + 2 := by dsimp only [t]; ring
  interval_cases w
  · rw [deltaDev_one_eq hσ1, hs]; positivity
  · rw [deltaDev_two_eq hσ1, hs]; positivity
  · have h : deltaDev σ 3 = (2 * t ^ 3 + 15 * t ^ 2 + 33 * t + 22) / 20 := by
      rw [deltaDev_three_eq hσ1, hs]; ring
    rw [h]; positivity
  · have h : deltaDev σ 4 = (2 * t ^ 4 + 18 * t ^ 3 + 54 * t ^ 2 + 68 * t + 32) / 30 := by
      rw [deltaDev_four_eq hσ1, hs]; ring
    rw [h]; positivity
  · have h : deltaDev σ 5 =
        (2 * t ^ 5 + 21 * t ^ 4 + 89 * t ^ 3 + 198 * t ^ 2 + 226 * t + 100) / 42 := by
      rw [deltaDev_five_eq hσ1, hs]; ring
    rw [h]; positivity
  · have h : deltaDev σ 6 =
        (2 * t ^ 6 + 24 * t ^ 5 + 122 * t ^ 4 + 336 * t ^ 3 + 514 * t ^ 2 + 404 * t + 128) / 56 :=
      by rw [deltaDev_six_eq hσ1, hs]; ring
    rw [h]; positivity
  · have h : deltaDev σ 7 = (2 * t ^ 7 + 27 * t ^ 6 + 159 * t ^ 5 + 536 * t ^ 4 + 1117 * t ^ 3 +
        1432 * t ^ 2 + 1037 * t + 322) / 72 := by rw [deltaDev_seven_eq hσ1, hs]; ring
    rw [h]; positivity
  · have h : deltaDev σ 8 = (2 * t ^ 8 + 30 * t ^ 7 + 200 * t ^ 6 + 780 * t ^ 5 + 1944 * t ^ 4 +
        3152 * t ^ 3 + 3226 * t ^ 2 + 1896 * t + 488) / 90 := by
      rw [deltaDev_eight_eq hσ1, hs]; ring
    rw [h]; positivity
  · have h : deltaDev σ 9 = (2 * t ^ 9 + 33 * t ^ 8 + 245 * t ^ 7 + 1080 * t ^ 6 + 3129 * t ^ 5 +
        6207 * t ^ 4 + 8466 * t ^ 3 + 7677 * t ^ 2 + 4195 * t + 1042) / 110 := by
      rw [deltaDev_nine_eq hσ1, hs]; ring
    rw [h]; positivity
  · have h : deltaDev σ 10 = (2 * t ^ 10 + 36 * t ^ 9 + 294 * t ^ 8 + 1440 * t ^ 7 +
        4704 * t ^ 6 + 10752 * t ^ 5 + 17460 * t ^ 4 + 19880 * t ^ 3 + 15102 * t ^ 2 +
        6828 * t + 1376) / 132 := by rw [deltaDev_ten_eq hσ1, hs]; ring
    rw [h]; positivity

/-- For every $\sigma \ge 2$, $1 \le k$, and $1 \le w \le \min\{10, k - 1\}$, the horizontal
deviation step `deviation σ k (w + 1) - deviation σ k w` is strictly positive. -/
theorem deviation_succ_sub_pos_of_le_ten {σ k w : ℕ} (hσ : 2 ≤ σ) (hw1 : 1 ≤ w) (hk : 1 ≤ k)
    (hw : w ≤ min 10 (k - 1)) :
    0 < deviation σ k (w + 1) - deviation σ k w := by
  have hw10 : w ≤ 10 := le_trans hw (Nat.min_le_left _ _)
  have hwk : w ≤ k - 1 := le_trans hw (Nat.min_le_right _ _)
  rw [← deltaDev_eq_deviation_sub (by omega) (by omega)]
  exact deltaDev_pos_of_le_ten hσ hw1 hw10

/-- Strict positivity of `devFormula σ w` for all $\sigma \ge 2$ and $2 \le w \le 11$. -/
theorem devFormula_pos_of_two_le_le_eleven {σ w : ℕ} (hσ : 2 ≤ σ) (hw2 : 2 ≤ w) (hw11 : w ≤ 11) :
    0 < devFormula σ w := by
  rw [devFormula_eq_sum_deltaDev σ (by omega)]
  refine Finset.sum_pos (fun j hj ↦ ?_) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hw2⟩⟩
  rcases Finset.mem_Ico.mp hj with ⟨hj1, hjw⟩
  exact deltaDev_pos_of_le_ten hσ hj1 (by omega)

end SmallWindowPolynomialsAndPositivity

end Papers.arxiv_2410_16968
